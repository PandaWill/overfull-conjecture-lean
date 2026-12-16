import OverfullExplicit.Leaves.RepairAHall

/-!
# The amplified repair (rectangular form)

`RepairRect u λ ε Δ₁` is the repair proposition `RepairThmAt` with three tolerances: at most `u Δ`
exceptional vertices, labelled degree at most `λ Δ`, at most `ε Δ²` edges.  `RepairThmAt α Δ₁` is
`RepairRect α α α Δ₁`.

This module holds the definition and the shared home-link lemmas (`lnk`, `home`, `Lh`, `card_links`, ...).
The repair itself, `repairRectC` (generic switching constant `C`) and its instances `repairRect_P2`,
`repairRect_P3`, is in `RepairA2`: it derives `RepairRect` from the verified 4B repair `RepairD.R2r4`
by (1) detaching the home links of the exceptional vertices to private leaves (`Det.JdL`), (2) merging
labels along the marked pairs and repairing the merged instance, (3) undoing the merges with the
switching lemma, (4) balancing and reattaching the home links by Hall (`Det.reattach_all`).
-/

namespace OverfullExplicit.Leaves.RepairA

open Finset Classical
open OverfullExplicit.Leaves.B1.B1
open OverfullExplicit.Leaves.Repair
open OverfullExplicit.Leaves.Repair.RepairD (cnt Good Near CutOdd CutEven deg_eq_ncard
  card_filter_eq_ncard ncard_cov cov_of_deg sum_cnt)

noncomputable section

/-- The repair proposition with three tolerances (exceptional set `u Δ`, labelled degree `λ Δ`,
edges `ε Δ²`). `RepairThmAt α Δ₁` is `RepairRect α α α Δ₁`. -/
def RepairRect (uU lL eE : ℝ) (Δ₁ : ℕ) : Prop :=
  ∀ (Δ : ℕ), Δ₁ ≤ Δ →
  ∀ (W : Type) [Fintype W] (J : SimpleGraph W) [DecidableRel J.Adj]
    (part : W → Option (Fin 4)) (p : Fin 4 → ℕ),
  let col : (W → W → Fin Δ) → Prop := fun f => (∀ v w, J.Adj v w → f v w = f w v) ∧
    ∀ v w w', J.Adj v w → J.Adj v w' → f v w = f v w' → w = w'
  let cov : (W → W → Fin Δ) → Fin Δ → W → Prop := fun f c v => ∃ w, J.Adj v w ∧ f v w = c
  let good : (W → W → Fin Δ) → Fin Δ → Prop := fun f c => (∀ u, part u = none → cov f c u) ∧
    ∀ i, ({v | part v = some i ∧ cov f c v}.ncard + p i) % 2 = 0
  (∀ x y, J.Adj x y → part x = none ∨ part y = none ∨ part x ≠ part y) →
  (∀ u, part u = none → J.degree u = Δ) → ({u | part u = none}.ncard : ℝ) ≤ uU * Δ →
  (∀ v, part v ≠ none → (J.degree v : ℝ) ≤ lL * Δ) → (J.edgeFinset.card : ℝ) ≤ eE * Δ ^ 2 →
  (∀ i, (∑ v, if part v = some i then J.degree v else 0) % 2 = Δ * p i % 2) →
  (∃ f, col f ∧ {c | ¬ good f c}.ncard ≤ 2) →
  (∀ (S : Finset W) (I : Finset (Fin 4)), (∀ v i, part v = some i → (v ∈ S ↔ i ∈ I)) →
    let d : W → ℕ := fun v => {w | J.Adj v w ∧ (v ∈ S ↔ w ∉ S)}.ncard
    ({v | v ∈ S ∧ part v = none}.ncard + ∑ i ∈ I, p i) % 2 = 1 → Δ ≤ ∑ v ∈ S, d v) →
  (∀ (S : Finset W) (I : Finset (Fin 4)), (∀ v i, part v = some i → (v ∈ S ↔ i ∈ I)) →
    let d : W → ℕ := fun v => {w | J.Adj v w ∧ (v ∈ S ↔ w ∉ S)}.ncard
    ({v | v ∈ S ∧ part v = none}.ncard + ∑ i ∈ I, p i) % 2 = 0 → ∀ v, 2 * d v ≤ ∑ v ∈ S, d v) →
  ∃ f, col f ∧ ∀ c, good f c

section Home

variable {W : Type} [Fintype W] (J : SimpleGraph W) (part : W → Option (Fin 4))

/-- the size of the link of `u` into the label `l` -/
def lnk (u : W) (l : Fin 4) : ℕ := (univ.filter fun w => J.Adj u w ∧ part w = some l).card

/-- the home label: the largest link -/
def home (u : W) : Fin 4 :=
  (exists_max_image (univ : Finset (Fin 4)) (lnk J part u) univ_nonempty).choose

lemma lnk_le_home (u : W) (l : Fin 4) : lnk J part u l ≤ lnk J part u (home J part u) :=
  (exists_max_image (univ : Finset (Fin 4)) (lnk J part u) univ_nonempty).choose_spec.2 l (mem_univ _)

/-- the home links -/
def Lh : Set (W × W) := {e | part e.1 = none ∧ J.Adj e.1 e.2 ∧ part e.2 = some (home J part e.1)}

/-- the labels of the detached graph read with the home labels on the exceptional vertices -/
def lamd : Det.WdL (Lh J part) → Fin 4
  | Sum.inl v => (part v).getD (home J part v)
  | Sum.inr e => (part e.1.2).getD 0

variable {J part}

lemma Lh_spec : ∀ e ∈ Lh J part, part e.1 = none ∧ J.Adj e.1 e.2 ∧ part e.2 ≠ none := by
  intro e he; exact ⟨he.1, he.2.1, by rw [he.2.2]; simp⟩

lemma Lh_same : ∀ e ∈ Lh J part, ∀ e' ∈ Lh J part, e.1 = e'.1 → part e.2 = part e'.2 := by
  intro e he e' he' h; rw [he.2.2, he'.2.2, h]

lemma lamd_spec : ∀ a l, Det.partdL part (Lh J part) a = some l → lamd J part a = l := by
  intro a l h
  rcases a with v | e
  · have h' : part v = some l := h
    simp [lamd, h']
  · have h' : part e.1.2 = some l := h
    simp [lamd, h']

/-- a vertex of full degree has a home link of at least a quarter of its labelled neighbours -/
lemma home_big {u : W} :
    J.degree u ≤ 4 * lnk J part u (home J part u) + (univ.filter fun w => part w = none).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsplit : J.neighborFinset u ⊆ (univ.filter fun w => part w = none) ∪
      (univ : Finset (Fin 4)).biUnion (fun l => univ.filter fun w => J.Adj u w ∧ part w = some l) := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    cases hpw : part w with
    | none => exact mem_union_left _ (by simp [hpw])
    | some l => exact mem_union_right _ (mem_biUnion.2 ⟨l, mem_univ _, by simp [hw, hpw]⟩)
  refine (card_le_card hsplit).trans ((card_union_le _ _).trans ?_)
  have := card_biUnion_le (s := (univ : Finset (Fin 4)))
    (t := fun l => univ.filter fun w => J.Adj u w ∧ part w = some l)
  have h2 : ∑ l : Fin 4, (univ.filter fun w => J.Adj u w ∧ part w = some l).card ≤
      ∑ _l : Fin 4, lnk J part u (home J part u) := sum_le_sum (fun l _ => lnk_le_home J part u l)
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
  omega

/-- the leaves of `u` in the detached graph -/
lemma card_links (u : W) (hu : part u = none) :
    (univ.filter fun w => (u, w) ∈ Lh J part).card = lnk J part u (home J part u) := by
  unfold lnk; congr 1; ext w; simp [Lh, hu]

end Home

section Main

variable {W : Type} [Fintype W] {J : SimpleGraph W} [DecidableRel J.Adj]
  {part : W → Option (Fin 4)}

/-- the private leaves of `u` in the detached graph -/
lemma card_priv {u : W} (hu : part u = none) :
    lnk J part u (home J part u) ≤ (univ.filter (Priv (Det.JdL J (Lh J part))
      (Det.partdL part (Lh J part)) (lamd J part) (Sum.inl u))).card := by
  rw [← card_links u hu]
  apply card_le_card_of_injOn (fun w => if h : (u, w) ∈ Lh J part then
    (Sum.inr ⟨(u, w), h⟩ : Det.WdL (Lh J part)) else Sum.inl u)
  · intro w hw
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hw ⊢
    rw [dif_pos hw]
    refine ⟨(rfl : u = u), ?_, ?_⟩
    · intro b hb
      rcases b with y | e'
      · have : u = y := hb; rw [this]
      · exact absurd hb id
    · show part w = some ((part u).getD (home J part u))
      rw [hu, Option.getD_none]; exact hw.2.2
  · intro w hw w' hw' h
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hw hw'
    simp only [dif_pos hw, dif_pos hw'] at h
    have := congrArg Subtype.val (Sum.inr.inj h)
    exact (Prod.mk.inj this).2

lemma card_pend {u : W} (hu : part u = none) :
    lnk J part u (home J part u) ≤ (univ.filter fun w => (Det.JdL J (Lh J part)).Adj (Sum.inl u) w ∧
      Det.partdL part (Lh J part) w = some (lamd J part (Sum.inl u)) ∧
      (Det.JdL J (Lh J part)).degree w = 1).card := by
  refine (card_priv hu).trans (card_le_card ?_)
  intro a ha
  simp only [mem_filter, mem_univ, true_and] at ha ⊢
  refine ⟨ha.1, ha.2.2, ?_⟩
  rw [deg_eq_ncard]
  have : {b | (Det.JdL J (Lh J part)).Adj a b} = {Sum.inl u} := by
    ext b
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    exact ⟨fun hb => ha.2.1 b hb, fun hb => hb ▸ ha.1.symm⟩
  rw [this, Set.ncard_singleton]

end Main

end

end OverfullExplicit.Leaves.RepairA
