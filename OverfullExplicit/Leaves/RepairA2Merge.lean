import OverfullExplicit.Leaves.RepairAHall
import OverfullExplicit.Leaves.RepairA2Gen

/-!
# Amplified repair: the merged instance with a free switching constant

The merged instance with the marked pairs `MkC` (more than `C Δ` darts, `MarkC`), `|Q| ≤ 12C·2^36` and
the threshold `Δ ≥ 48C·2^70` (the description below is for `C = 2^20`).

Labels are merged along the *marked* pairs (more than `2^20 Δ` darts, `RepairA.Mk`); `grp v` is the
group of the home label `lam v`.  `Q` is the set of vertices with more than `Δ/2^36` neighbours
across groups (`|Q| ≤ 3·2^58`).

* `JS` (`J*`): the graph with a pendant leaf at every labelled `q ∈ Q` for each colour missing at
  `q` in the near colouring `f`, so that `Q` has full degree `Δ`.
* `JP` (`J'`): `J*` without the edges inside a group between two vertices outside `Q`.  With the
  exceptional set `Q`, the group labels and the targets `pP`, it is an instance of `R2r4`.

The repaired colouring of `J'` is extended greedily (`U`–`U` edges first, then the edges without a
pendant end, then the pendant edges) to `J*` and restricted to the original graph.
-/

namespace OverfullExplicit.Leaves.RepairA.MrgC

open Finset Classical
open OverfullExplicit.Leaves.B1.B1
open OverfullExplicit.Leaves.Repair
open OverfullExplicit.Leaves.Repair.RepairD (cnt Good Near CutOdd CutEven deg_eq_ncard
  card_filter_eq_ncard ncard_cov cov_of_deg sum_cnt)
open OverfullExplicit.Leaves.RepairA

noncomputable section

variable [MarkC]

section Defs

variable {V : Type} [Fintype V] (G : SimpleGraph V) (part : V → Option (Fin 4)) (lam : V → Fin 4)
  (Δ : ℕ)

/-- the group of a vertex -/
def grp (v : V) : Fin 4 := RepairD.rep (MkC G lam Δ) (lam v)

/-- the neighbours across groups -/
def crossN (v : V) : Finset V := univ.filter fun y => G.Adj v y ∧ grp G lam Δ y ≠ grp G lam Δ v

/-- the vertices with many neighbours across groups -/
def Qs : Finset V := univ.filter fun v => Δ < 2 ^ 36 * (crossN G lam Δ v).card

/-- the padding leaves: a leaf `(q, c)` at a labelled `q ∈ Q` for each colour `c` missing at `q` -/
abbrev LfT (f : V → V → Fin Δ) : Type :=
  {x : V × Fin Δ // x.1 ∈ Qs G lam Δ ∧ part x.1 ≠ none ∧ ¬ Cov G f x.2 x.1}

/-- the vertex type of `J*` -/
abbrev VS (f : V → V → Fin Δ) : Type := V ⊕ LfT G part lam Δ f

/-- `J*` -/
def JS (f : V → V → Fin Δ) : SimpleGraph (VS G part lam Δ f) where
  Adj a b := match a, b with
    | Sum.inl x, Sum.inl y => G.Adj x y
    | Sum.inl x, Sum.inr l => l.1.1 = x
    | Sum.inr l, Sum.inl x => l.1.1 = x
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    intro a b h
    rcases a with x | e <;> rcases b with y | e' <;> first | exact h.symm | exact h⟩
  loopless := ⟨by
    intro a h
    rcases a with x | e
    · exact h.ne rfl
    · exact h⟩

/-- an edge kept in `J'` -/
def Kept (x y : V) : Prop := x ∈ Qs G lam Δ ∨ y ∈ Qs G lam Δ ∨ grp G lam Δ x ≠ grp G lam Δ y

/-- `J'` -/
def JP (f : V → V → Fin Δ) : SimpleGraph (VS G part lam Δ f) where
  Adj a b := match a, b with
    | Sum.inl x, Sum.inl y => G.Adj x y ∧ Kept G lam Δ x y
    | Sum.inl x, Sum.inr l => l.1.1 = x
    | Sum.inr l, Sum.inl x => l.1.1 = x
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    intro a b h
    rcases a with x | e <;> rcases b with y | e' <;>
      first | exact ⟨h.1.symm, by unfold Kept at h ⊢; tauto⟩ | exact h⟩
  loopless := ⟨by
    intro a h
    rcases a with x | e
    · exact h.1.ne rfl
    · exact h⟩

/-- the labels of `J'`: `Q` is exceptional, every other vertex carries its group -/
def partP (f : V → V → Fin Δ) : VS G part lam Δ f → Option (Fin 4)
  | Sum.inl v => if v ∈ Qs G lam Δ then none else some (grp G lam Δ v)
  | Sum.inr l => some (grp G lam Δ l.1.1)

/-- the vertices that change exceptional status (`U ∖ Q` and the labelled part of `Q`) -/
def Chg (v : V) : Prop := (part v = none ↔ v ∉ Qs G lam Δ)

/-- the targets of `J'` -/
def pP (p : Fin 4 → ℕ) (r : Fin 4) : ℕ :=
  (∑ i ∈ univ.filter (fun i => RepairD.rep (MkC G lam Δ) i = r), p i) +
    (univ.filter fun v => Chg G part lam Δ v ∧ grp G lam Δ v = r).card

end Defs

section Basic

variable {V : Type} [Fintype V] {G : SimpleGraph V} {part : V → Option (Fin 4)} {lam : V → Fin 4}
  {Δ : ℕ} {f : V → V → Fin Δ}

lemma js_rr {l l' : LfT G part lam Δ f} : ¬ (JS G part lam Δ f).Adj (Sum.inr l) (Sum.inr l') := id

lemma jp_le : JP G part lam Δ f ≤ JS G part lam Δ f := by
  intro a b h
  rcases a with x | e <;> rcases b with y | e'
  · exact h.1
  · exact h
  · exact h
  · exact h

lemma lf_Q (l : LfT G part lam Δ f) : l.1.1 ∈ Qs G lam Δ := l.2.1
lemma lf_lab (l : LfT G part lam Δ f) : part l.1.1 ≠ none := l.2.2.1

lemma kept_Q {x y : V} (hx : x ∈ Qs G lam Δ) : Kept G lam Δ x y := Or.inl hx

/-- the neighbours of `inl v` in `J*` -/
lemma js_nbr_inl (v : V) : {b | (JS G part lam Δ f).Adj (Sum.inl v) b} =
    Sum.inl '' {y | G.Adj v y} ∪ Sum.inr '' {l : LfT G part lam Δ f | l.1.1 = v} := by
  ext b
  rcases b with y | l
  · simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_image, Sum.inl.injEq, exists_eq_right,
      reduceCtorEq, and_false, exists_false, or_false]
    exact Iff.rfl
  · simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_image, reduceCtorEq, and_false,
      exists_false, Sum.inr.injEq, exists_eq_right, false_or]
    exact Iff.rfl

lemma ncard_leaves (hf : Col G f) {v : V} (hv : v ∈ Qs G lam Δ) (hlab : part v ≠ none) :
    {l : LfT G part lam Δ f | l.1.1 = v}.ncard + G.degree v = Δ := by
  have h1 : {l : LfT G part lam Δ f | l.1.1 = v}.ncard =
      (univ.filter fun c : Fin Δ => ¬ Cov G f c v).card := by
    rw [← card_filter_eq_ncard]
    apply card_bij (fun l _ => l.1.2)
    · intro l hl
      simp only [mem_filter, mem_univ, true_and] at hl ⊢
      have := l.2.2.2; rw [hl] at this; exact this
    · intro l hl l' hl' he
      simp only [mem_filter, mem_univ, true_and] at hl hl'
      exact Subtype.ext (Prod.ext (hl.trans hl'.symm) he)
    · intro c hc
      simp only [mem_filter, mem_univ, true_and] at hc
      exact ⟨⟨(v, c), hv, hlab, hc⟩, by simp, rfl⟩
  rw [h1]
  have h2 := ncard_cov G hf v
  rw [← card_filter_eq_ncard] at h2
  have := card_filter_add_card_filter_not (s := (univ : Finset (Fin Δ))) (fun c => Cov G f c v)
  rw [card_univ, Fintype.card_fin] at this
  omega

lemma ncard_leaves_U {v : V} (hv : part v = none) :
    {l : LfT G part lam Δ f | l.1.1 = v}.ncard = 0 := by
  rw [Set.ncard_eq_zero]
  ext l
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  intro h
  exact lf_lab l (h ▸ hv)

/-- degree of `inl v` in `J*` -/
lemma deg_js_inl (v : V) : (JS G part lam Δ f).degree (Sum.inl v) =
    G.degree v + {l : LfT G part lam Δ f | l.1.1 = v}.ncard := by
  rw [deg_eq_ncard, js_nbr_inl, Set.ncard_union_eq, Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective, deg_eq_ncard]
  · rw [Set.disjoint_left]; rintro _ ⟨y, -, rfl⟩ ⟨l, -, h⟩; exact absurd h (by simp)

lemma deg_js_inr (l : LfT G part lam Δ f) : (JS G part lam Δ f).degree (Sum.inr l) = 1 := by
  rw [deg_eq_ncard]
  have : {b | (JS G part lam Δ f).Adj (Sum.inr l) b} = {Sum.inl l.1.1} := by
    ext b
    rcases b with y | l'
    · simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, Sum.inl.injEq]
      exact ⟨fun h => (show l.1.1 = y from h).symm, fun h => (show l.1.1 = y from h.symm)⟩
    · simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, reduceCtorEq, iff_false]
      exact js_rr
  rw [this, Set.ncard_singleton]

/-- in `J'`, the neighbours of `inl q` for `q ∈ Q` are those in `J*` -/
lemma jp_adj_Q {q : V} (hq : q ∈ Qs G lam Δ) (b : VS G part lam Δ f) :
    (JP G part lam Δ f).Adj (Sum.inl q) b ↔ (JS G part lam Δ f).Adj (Sum.inl q) b := by
  rcases b with y | l
  · exact ⟨fun h => h.1, fun h => ⟨h, kept_Q hq⟩⟩
  · exact Iff.rfl

lemma deg_jp_Q {q : V} (hq : q ∈ Qs G lam Δ) :
    (JP G part lam Δ f).degree (Sum.inl q) = (JS G part lam Δ f).degree (Sum.inl q) := by
  rw [deg_eq_ncard, deg_eq_ncard]
  congr 1; ext b; exact jp_adj_Q hq b

lemma deg_jp_inr (l : LfT G part lam Δ f) : (JP G part lam Δ f).degree (Sum.inr l) = 1 := by
  rw [← deg_js_inr l, deg_eq_ncard, deg_eq_ncard]
  congr 1; ext b
  rcases b with y | l'
  · exact Iff.rfl
  · exact Iff.rfl

end Basic

section QBound

variable {V : Type} [Fintype V] {G : SimpleGraph V} {part : V → Option (Fin 4)} {lam : V → Fin 4}
  {Δ : ℕ}

lemma cross_darts :
    (univ.filter fun d : V × V => G.Adj d.1 d.2 ∧ grp G lam Δ d.2 ≠ grp G lam Δ d.1).card ≤
      12 * (MarkC.C * Δ) := by
  set Dc := univ.filter fun d : V × V => G.Adj d.1 d.2 ∧ grp G lam Δ d.2 ≠ grp G lam Δ d.1
  rw [card_eq_sum_card_fiberwise (f := fun d : V × V => (lam d.1, lam d.2)) (t := univ)
    (fun _ _ => mem_univ _)]
  have hfib : ∀ τ : Fin 4 × Fin 4, (Dc.filter fun d => (lam d.1, lam d.2) = τ).card ≤
      if τ.1 = τ.2 then 0 else MarkC.C * Δ := by
    rintro ⟨i, j⟩
    by_cases hr : RepairD.rep (MkC G lam Δ) i = RepairD.rep (MkC G lam Δ) j
    · have : (Dc.filter fun d => (lam d.1, lam d.2) = (i, j)) = ∅ := by
        rw [filter_eq_empty_iff]
        intro d hd he
        simp only [Dc, mem_filter, mem_univ, true_and] at hd
        simp only [Prod.mk.injEq] at he
        apply hd.2
        simp only [grp, he.1, he.2, hr]
      rw [this]; simp
    · have hij : i ≠ j := fun h => hr (by rw [h])
      have hmk : ¬ MkC G lam Δ i j := fun h => hr (RepairD.rep_eq_of_eqv _ (Relation.EqvGen.rel _ _ h))
      simp only [hij, if_false]
      have hle : (Dc.filter fun d => (lam d.1, lam d.2) = (i, j)) ⊆ darts G lam i j := by
        intro d hd
        simp only [Dc, mem_filter, mem_univ, true_and, Prod.mk.injEq] at hd
        simp only [darts, mem_filter, mem_univ, true_and]
        exact ⟨hd.1.1, hd.2.1, hd.2.2⟩
      refine (card_le_card hle).trans ?_
      by_contra hlt
      exact hmk ⟨hij, by omega⟩
  calc ∑ τ : Fin 4 × Fin 4, (Dc.filter fun d => (lam d.1, lam d.2) = τ).card
      ≤ ∑ τ : Fin 4 × Fin 4, (if τ.1 = τ.2 then 0 else MarkC.C * Δ) := sum_le_sum (fun τ _ => hfib τ)
    _ = 12 * (MarkC.C * Δ) := by
      rw [← sum_filter_add_sum_filter_not univ (fun τ : Fin 4 × Fin 4 => τ.1 = τ.2)]
      rw [sum_congr rfl (fun τ hτ => if_pos (mem_filter.1 hτ).2),
        sum_congr rfl (fun τ hτ => if_neg (mem_filter.1 hτ).2)]
      simp only [sum_const_zero, sum_const, smul_eq_mul, zero_add]
      congr 1

lemma sum_crossN :
    ∑ v, (crossN G lam Δ v).card =
      (univ.filter fun d : V × V => G.Adj d.1 d.2 ∧ grp G lam Δ d.2 ≠ grp G lam Δ d.1).card := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro v _
  apply card_bij (fun y _ => (v, y))
  · intro y hy
    simp only [crossN, mem_filter, mem_univ, true_and] at hy ⊢
    exact ⟨hy, trivial⟩
  · intro y _ y' _ h; exact (Prod.mk.inj h).2
  · intro d hd
    simp only [mem_filter, mem_univ, true_and] at hd
    refine ⟨d.2, ?_, ?_⟩
    · simp only [crossN, mem_filter, mem_univ, true_and]; rw [← hd.2]; exact hd.1
    · exact Prod.ext hd.2.symm rfl

/-- `|Q| ≤ 3·2^58` -/
lemma card_Qs (hΔ : 0 < Δ) : (Qs G lam Δ).card ≤ 12 * MarkC.C * 2 ^ 36 := by
  have h1 : (Qs G lam Δ).card * Δ ≤ ∑ v ∈ Qs G lam Δ, 2 ^ 36 * (crossN G lam Δ v).card := by
    rw [card_eq_sum_ones, sum_mul, one_mul]
    apply sum_le_sum
    intro v hv
    exact (mem_filter.1 hv).2.le
  have h2 : ∑ v ∈ Qs G lam Δ, 2 ^ 36 * (crossN G lam Δ v).card ≤ 2 ^ 36 * (12 * (MarkC.C * Δ)) := by
    rw [← mul_sum]
    apply Nat.mul_le_mul_left
    calc ∑ v ∈ Qs G lam Δ, (crossN G lam Δ v).card ≤ ∑ v, (crossN G lam Δ v).card :=
          sum_le_sum_of_subset (subset_univ _)
      _ ≤ _ := by rw [sum_crossN]; exact cross_darts
  have : (Qs G lam Δ).card * Δ ≤ (12 * MarkC.C * 2 ^ 36) * Δ := by
    have := h1.trans h2
    calc (Qs G lam Δ).card * Δ ≤ 2 ^ 36 * (12 * (MarkC.C * Δ)) := this
      _ = (12 * MarkC.C * 2 ^ 36) * Δ := by ring
  exact Nat.le_of_mul_le_mul_right this hΔ

end QBound

section Restr

variable {X : Type} [Fintype X] {Δ : ℕ}

/-- removing edges inside the classes of `q` keeps the parity of the `q`-count -/
lemma restr_par {K K' : SimpleGraph X} (hle : K' ≤ K) {h : X → X → Fin Δ} (hc : Col K h)
    (q : X → Prop) (hq : ∀ a b, K.Adj a b → ¬ K'.Adj a b → (q a ↔ q b)) (c : Fin Δ) :
    cnt K' h c q % 2 = cnt K h c q % 2 := by
  have hcov' : ∀ a, Cov K' h c a → Cov K h c a := fun a ⟨b, hb, hbc⟩ => ⟨b, hle hb, hbc⟩
  set S := univ.filter fun a => q a ∧ Cov K h c a
  set S' := univ.filter fun a => q a ∧ Cov K' h c a
  have hsub : S' ⊆ S := by
    intro a ha; simp only [S, S', mem_filter, mem_univ, true_and] at ha ⊢
    exact ⟨ha.1, hcov' a ha.2⟩
  -- the partner along the `c`-edge
  let pt : X → X := fun a => if hh : Cov K h c a then hh.choose else a
  have hpt : ∀ a, Cov K h c a → K.Adj a (pt a) ∧ h a (pt a) = c := by
    intro a ha; simp only [pt, dif_pos ha]; exact ha.choose_spec
  have hD : Even (S \ S').card := by
    apply RepairD.even_of_invol (S \ S') pt
    · intro a ha
      simp only [S, S', mem_sdiff, mem_filter, mem_univ, true_and, not_and] at ha ⊢
      obtain ⟨⟨hqa, hca⟩, hna⟩ := ha
      obtain ⟨hadj, hcol⟩ := hpt a hca
      have hnK' : ¬ K'.Adj a (pt a) := fun h' => hna hqa ⟨pt a, h', hcol⟩
      have hqb := (hq a (pt a) hadj hnK').1 hqa
      refine ⟨⟨hqb, ⟨a, hadj.symm, by rw [hc.1 _ _ hadj.symm]; exact hcol⟩⟩, fun _ ⟨b, hb, hbc⟩ => ?_⟩
      have := hc.2 (pt a) b a (hle hb) hadj.symm (by rw [hbc, hc.1 _ _ hadj.symm, hcol])
      rw [this] at hb
      exact hnK' hb.symm
    · intro a ha
      simp only [S, S', mem_sdiff, mem_filter, mem_univ, true_and] at ha
      obtain ⟨hadj, hcol⟩ := hpt a ha.1.2
      have hcb : Cov K h c (pt a) := ⟨a, hadj.symm, by rw [hc.1 _ _ hadj.symm]; exact hcol⟩
      obtain ⟨hadj2, hcol2⟩ := hpt (pt a) hcb
      exact hc.2 (pt a) _ a hadj2 hadj.symm (by rw [hcol2, hc.1 _ _ hadj.symm, hcol])
    · intro a ha h'
      simp only [S, S', mem_sdiff, mem_filter, mem_univ, true_and] at ha
      have := (hpt a ha.1.2).1
      rw [h'] at this
      exact this.ne rfl
  have e1 : cnt K h c q = S.card := by
    unfold cnt; rw [← card_filter_eq_ncard]; congr 1; ext a; simp [S]
  have e2 : cnt K' h c q = S'.card := by
    unfold cnt; rw [← card_filter_eq_ncard]; congr 1; ext a; simp [S']
  rw [e1, e2, ← card_sdiff_add_card_eq_card hsub]
  obtain ⟨k, hk⟩ := hD
  omega

end Restr

section Cong

variable {V : Type} [Fintype V] {G : SimpleGraph V} {part : V → Option (Fin 4)} {lam : V → Fin 4}
  {Δ : ℕ} {f : V → V → Fin Δ}

/-- the colouring of the original graph inside a colouring of `J*` -/
def rst (h : VS G part lam Δ f → VS G part lam Δ f → Fin Δ) : V → V → Fin Δ :=
  fun x y => h (Sum.inl x) (Sum.inl y)

lemma rst_col {h : VS G part lam Δ f → VS G part lam Δ f → Fin Δ} (hh : Col (JS G part lam Δ f) h) :
    Col G (rst h) :=
  ⟨fun v w hvw => hh.1 (Sum.inl v) (Sum.inl w) hvw,
    fun v w w' h1 h2 he => Sum.inl.inj (hh.2 (Sum.inl v) (Sum.inl w) (Sum.inl w') h1 h2 he)⟩

lemma js_cov_inl_nQ {h : VS G part lam Δ f → VS G part lam Δ f → Fin Δ} {v : V}
    (hv : v ∉ Qs G lam Δ) (c : Fin Δ) :
    Cov (JS G part lam Δ f) h c (Sum.inl v) ↔ Cov G (rst h) c v := by
  constructor
  · rintro ⟨b, hb, hbc⟩
    rcases b with y | l
    · exact ⟨y, hb, hbc⟩
    · exfalso; have : l.1.1 = v := hb; exact hv (this ▸ lf_Q l)
  · rintro ⟨y, hy, hc⟩; exact ⟨Sum.inl y, hy, hc⟩

lemma lam_of_part (hlam : ∀ v l, part v = some l → lam v = l) {v : V} {i : Fin 4}
    (h : part v = some i) : grp G lam Δ v = RepairD.rep (MkC G lam Δ) i := by
  simp only [grp, hlam v i h]

/-- the number of leaves of `q` carrying the colour `c` -/
lemma leafcount (hf : Col G f) {h : VS G part lam Δ f → VS G part lam Δ f → Fin Δ}
    (hh : Col (JS G part lam Δ f) h) {q : V} (hq : q ∈ Qs G lam Δ) (hlab : part q ≠ none)
    (c : Fin Δ) :
    (univ.filter fun l : LfT G part lam Δ f => l.1.1 = q ∧ h (Sum.inl q) (Sum.inr l) = c).card =
      if Cov G (rst h) c q then 0 else 1 := by
  have hdeg : (JS G part lam Δ f).degree (Sum.inl q) = Δ := by
    rw [deg_js_inl, add_comm]; exact ncard_leaves hf hq hlab
  obtain ⟨b, hb, hbc⟩ := cov_of_deg (JS G part lam Δ f) hh hdeg c
  have huniq : ∀ b', (JS G part lam Δ f).Adj (Sum.inl q) b' → h (Sum.inl q) b' = c → b' = b :=
    fun b' hb' he => hh.2 _ _ _ hb' hb (he.trans hbc.symm)
  rcases b with y | l0
  · have hcov : Cov G (rst h) c q := ⟨y, hb, hbc⟩
    rw [if_pos hcov, card_eq_zero, filter_eq_empty_iff]
    rintro l - ⟨hl, hlc⟩
    have := huniq (Sum.inr l) (show l.1.1 = q from hl) hlc
    exact absurd this (by simp)
  · have hcov : ¬ Cov G (rst h) c q := by
      rintro ⟨y, hy, hyc⟩
      have := huniq (Sum.inl y) hy hyc
      exact absurd this (by simp)
    rw [if_neg hcov, card_eq_one]
    refine ⟨l0, ?_⟩
    ext l
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨hl, hlc⟩
      exact Sum.inr.inj (huniq (Sum.inr l) (show l.1.1 = q from hl) hlc)
    · rintro rfl; exact ⟨hb, hbc⟩

/-- **The congruence** between the group counts of `J*` and the fine counts of the original graph -/
lemma cong (hf : Col G f) (hlam : ∀ v l, part v = some l → lam v = l)
    (hU : ∀ u, part u = none → G.degree u = Δ)
    {h : VS G part lam Δ f → VS G part lam Δ f → Fin Δ} (hh : Col (JS G part lam Δ f) h)
    (c : Fin Δ) (r : Fin 4) :
    cnt (JS G part lam Δ f) h c (fun a => partP G part lam Δ f a = some r) % 2 =
      ((∑ i ∈ univ.filter (fun i => RepairD.rep (MkC G lam Δ) i = r),
          cnt G (rst h) c (fun v => part v = some i)) +
        (univ.filter fun v => Chg G part lam Δ v ∧ grp G lam Δ v = r).card) % 2 := by
  have hg := rst_col hh
  -- the left side as a sum over the original vertices
  have hL : cnt (JS G part lam Δ f) h c (fun a => partP G part lam Δ f a = some r) =
      ∑ v, ((if v ∉ Qs G lam Δ ∧ grp G lam Δ v = r ∧ Cov G (rst h) c v then 1 else 0) +
        (if grp G lam Δ v = r then
          (univ.filter fun l : LfT G part lam Δ f => l.1.1 = v ∧ h (Sum.inl v) (Sum.inr l) = c).card
          else 0)) := by
    rw [RepairD.cnt_eq_sum, Fintype.sum_sum_type, sum_add_distrib]
    congr 1
    · apply sum_congr rfl; intro v _
      by_cases hv : v ∈ Qs G lam Δ
      · simp [partP, hv]
      · simp only [partP, if_neg hv, Option.some.injEq]
        rw [js_cov_inl_nQ hv]
        by_cases h1 : grp G lam Δ v = r <;> by_cases h2 : Cov G (rst h) c v <;> simp [h1, h2, hv]
    · rw [← sum_fiberwise_of_maps_to (g := fun l : LfT G part lam Δ f => l.1.1) (t := univ)
        (fun _ _ => mem_univ _)]
      apply sum_congr rfl; intro v _
      have hcov : ∀ l : LfT G part lam Δ f, l.1.1 = v →
          (Cov (JS G part lam Δ f) h c (Sum.inr l) ↔ h (Sum.inl v) (Sum.inr l) = c) := by
        intro l hl
        constructor
        · rintro ⟨b, hb, hbc⟩
          rcases b with y | l'
          · have hy : l.1.1 = y := hb
            have hvy : y = v := hy.symm.trans hl
            subst hvy
            rw [← hbc]
            exact hh.1 _ _ (show (JS G part lam Δ f).Adj (Sum.inl y) (Sum.inr l) from hy)
          · exact absurd hb id
        · intro he
          refine ⟨Sum.inl v, show l.1.1 = v from hl, ?_⟩
          rw [hh.1 _ _ (show (JS G part lam Δ f).Adj (Sum.inr l) (Sum.inl v) from hl)]; exact he
      by_cases h1 : grp G lam Δ v = r
      · rw [if_pos h1, card_filter, sum_filter]
        apply sum_congr rfl; intro l _
        by_cases hl : l.1.1 = v
        · rw [if_pos hl]
          simp only [partP, hl, h1, true_and]
          by_cases h2 : h (Sum.inl v) (Sum.inr l) = c
          · rw [if_pos ((hcov l hl).2 h2), if_pos h2]
          · rw [if_neg (fun h' => h2 ((hcov l hl).1 h')), if_neg h2]
        · rw [if_neg hl, if_neg (fun h' => hl h'.1)]
      · rw [if_neg h1]
        apply sum_eq_zero; intro l hl
        simp only [mem_filter, mem_univ, true_and] at hl
        simp only [partP, hl, Option.some.injEq, h1, false_and, if_false]
  -- the right side as a sum over the original vertices
  have hR : (∑ i ∈ univ.filter (fun i => RepairD.rep (MkC G lam Δ) i = r),
        cnt G (rst h) c (fun v => part v = some i)) +
      (univ.filter fun v => Chg G part lam Δ v ∧ grp G lam Δ v = r).card =
      ∑ v, ((if part v ≠ none ∧ grp G lam Δ v = r ∧ Cov G (rst h) c v then 1 else 0) +
        (if Chg G part lam Δ v ∧ grp G lam Δ v = r then 1 else 0)) := by
    rw [sum_add_distrib, card_filter]
    congr 1
    simp only [RepairD.cnt_eq_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro v _
    cases hpv : part v with
    | none => simp
    | some k =>
      have hk := lam_of_part (G := G) (Δ := Δ) hlam hpv
      rw [hk]
      by_cases hc : Cov G (rst h) c v
      · simp only [hc, and_true, Option.some.injEq]
        rw [Finset.sum_ite_eq]
        simp
      · simp [hc]
  rw [hL, hR, Finset.sum_nat_mod]
  conv_rhs => rw [Finset.sum_nat_mod]
  congr 1
  apply sum_congr rfl
  intro v _
  have hzero : (v ∉ Qs G lam Δ ∨ part v = none) →
      (univ.filter fun l : LfT G part lam Δ f => l.1.1 = v ∧ h (Sum.inl v) (Sum.inr l) = c).card = 0 := by
    intro hv
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro l - ⟨hl, -⟩
    rcases hv with hv | hv
    · exact hv (hl ▸ lf_Q l)
    · exact lf_lab l (hl ▸ hv)
  by_cases hgv : grp G lam Δ v = r
  · by_cases hQ : v ∈ Qs G lam Δ
    · by_cases hp : part v = none
      · rw [hzero (Or.inr hp)]
        simp [hgv, hQ, hp, Chg]
      · rw [leafcount hf hh hQ hp c]
        by_cases hc : Cov G (rst h) c v <;> simp [hgv, hQ, hp, hc, Chg]
    · rw [hzero (Or.inl hQ)]
      by_cases hp : part v = none
      · have hc : Cov G (rst h) c v := cov_of_deg G hg (hU v hp) c
        simp [hgv, hQ, hp, hc, Chg]
      · by_cases hc : Cov G (rst h) c v <;> simp [hgv, hQ, hp, hc, Chg]
  · simp [hgv]

end Cong

section Hyps

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {part : V → Option (Fin 4)} {lam : V → Fin 4} {Δ : ℕ} {f : V → V → Fin Δ}

/-- the near colouring of `J*`: a padding leaf gets its missing colour -/
def fS (f : V → V → Fin Δ) : VS G part lam Δ f → VS G part lam Δ f → Fin Δ
  | Sum.inl x, Sum.inl y => f x y
  | Sum.inl _, Sum.inr l => l.1.2
  | Sum.inr l, _ => l.1.2

lemma fS_col (hf : Col G f) : Col (JS G part lam Δ f) (fS f) := by
  constructor
  · intro a b hab
    rcases a with x | l <;> rcases b with y | l'
    · exact hf.1 x y hab
    · rfl
    · rfl
    · exact absurd hab id
  · intro a b b' hb hb' he
    rcases a with x | l
    · rcases b with y | l1 <;> rcases b' with y' | l2
      · exact congrArg Sum.inl (hf.2 x y y' hb hb' he)
      · exfalso
        have h2 : l2.1.1 = x := hb'
        have : ¬ Cov G f l2.1.2 x := h2 ▸ l2.2.2.2
        exact this ⟨y, hb, he⟩
      · exfalso
        have h1 : l1.1.1 = x := hb
        have : ¬ Cov G f l1.1.2 x := h1 ▸ l1.2.2.2
        exact this ⟨y', hb', he.symm⟩
      · have h1 : l1.1.1 = x := hb
        have h2 : l2.1.1 = x := hb'
        exact congrArg Sum.inr (Subtype.ext (Prod.ext (h1.trans h2.symm) he))
    · rcases b with y | l1 <;> rcases b' with y' | l2
      · have h1 : l.1.1 = y := hb
        have h2 : l.1.1 = y' := hb'
        rw [← h1, ← h2]
      all_goals exact absurd ‹_› id

lemma col_restr {X : Type} {K K' : SimpleGraph X} (hle : K' ≤ K) {h : X → X → Fin Δ} (hc : Col K h) :
    Col K' h := ⟨fun a b hab => hc.1 a b (hle hab), fun a b b' h1 h2 he => hc.2 a b b' (hle h1) (hle h2) he⟩

/-- the classes of `partP` are closed under the dropped edges -/
lemma dropped_closed (r : Fin 4) : ∀ a b, (JS G part lam Δ f).Adj a b → ¬ (JP G part lam Δ f).Adj a b →
    (partP G part lam Δ f a = some r ↔ partP G part lam Δ f b = some r) := by
  intro a b hab hnab
  rcases a with x | l <;> rcases b with y | l'
  · have hk : ¬ Kept G lam Δ x y := fun hk => hnab ⟨hab, hk⟩
    simp only [Kept, not_or, not_not] at hk
    simp only [partP, if_neg hk.1, if_neg hk.2.1, hk.2.2]
  · exact absurd hab hnab
  · exact absurd hab hnab
  · exact absurd hab id

lemma deg_js_Q (hf : Col G f) (hU : ∀ u, part u = none → G.degree u = Δ) {q : V}
    (hq : q ∈ Qs G lam Δ) : (JS G part lam Δ f).degree (Sum.inl q) = Δ := by
  rw [deg_js_inl]
  by_cases hp : part q = none
  · rw [ncard_leaves_U hp, hU q hp]; rfl
  · rw [add_comm]; exact ncard_leaves hf hq hp

/-- **The merged parity congruence on `J'`** for any proper colouring of `J*` -/
lemma cong_JP (hf : Col G f) (hlam : ∀ v l, part v = some l → lam v = l)
    (hU : ∀ u, part u = none → G.degree u = Δ)
    {h : VS G part lam Δ f → VS G part lam Δ f → Fin Δ} (hh : Col (JS G part lam Δ f) h)
    (c : Fin Δ) (r : Fin 4) :
    cnt (JP G part lam Δ f) h c (fun a => partP G part lam Δ f a = some r) % 2 =
      ((∑ i ∈ univ.filter (fun i => RepairD.rep (MkC G lam Δ) i = r),
          cnt G (rst h) c (fun v => part v = some i)) +
        (univ.filter fun v => Chg G part lam Δ v ∧ grp G lam Δ v = r).card) % 2 := by
  rw [restr_par jp_le hh _ (dropped_closed r) c]
  exact cong hf hlam hU hh c r

lemma sum_good_mod {p : Fin 4 → ℕ} {g : V → V → Fin Δ} {c : Fin Δ}
    (hgood : ∀ i, (cnt G g c (fun v => part v = some i) + p i) % 2 = 0) (r : Fin 4) :
    ((∑ i ∈ univ.filter (fun i => RepairD.rep (MkC G lam Δ) i = r),
        cnt G g c (fun v => part v = some i)) +
      ∑ i ∈ univ.filter (fun i => RepairD.rep (MkC G lam Δ) i = r), p i) % 2 = 0 := by
  rw [← sum_add_distrib, Finset.sum_nat_mod]
  rw [sum_congr rfl (fun i _ => hgood i)]
  simp

/-- the near colouring transfers to `J'` -/
lemma near_JP (hf : Col G f) (hlam : ∀ v l, part v = some l → lam v = l)
    (hU : ∀ u, part u = none → G.degree u = Δ) {p : Fin 4 → ℕ}
    (hbad : {c | ¬ Good G part p f c}.ncard ≤ 2) :
    Col (JP G part lam Δ f) (fS f) ∧
      {c | ¬ Good (JP G part lam Δ f) (partP G part lam Δ f) (pP G part lam Δ p) (fS f) c}.ncard ≤ 2 := by
  have hcS := fS_col hf (part := part) (lam := lam)
  refine ⟨col_restr jp_le hcS, le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) hbad⟩
  intro c hc
  simp only [Set.mem_setOf_eq] at hc ⊢
  intro hgood
  apply hc
  refine ⟨fun a ha => ?_, fun r => ?_⟩
  · rcases a with q | l
    · have hq : q ∈ Qs G lam Δ := by
        by_contra hq; simp [partP, hq] at ha
      apply cov_of_deg _ (col_restr jp_le hcS)
      rw [deg_jp_Q hq, deg_js_Q hf hU hq]
    · simp [partP] at ha
  · have h1 := cong_JP hf hlam hU hcS c r
    have h2 := sum_good_mod (lam := lam) (Δ := Δ) hgood.2 r
    show (cnt (JP G part lam Δ f) (fS f) c (fun a => partP G part lam Δ f a = some r) +
      pP G part lam Δ p r) % 2 = 0
    rw [Nat.add_mod, h1, pP]
    have e : rst (G := G) (part := part) (lam := lam) (fS f) = f := rfl
    rw [e]
    omega

/-- degree parity on `J'` -/
lemma hyp6_JP (hf : Col G f) (hlam : ∀ v l, part v = some l → lam v = l)
    (hU : ∀ u, part u = none → G.degree u = Δ) {p : Fin 4 → ℕ}
    (h6 : ∀ i, (∑ v, if part v = some i then G.degree v else 0) % 2 = Δ * p i % 2) (r : Fin 4) :
    (∑ a, if partP G part lam Δ f a = some r then (JP G part lam Δ f).degree a else 0) % 2 =
      Δ * pP G part lam Δ p r % 2 := by
  have hcS := fS_col hf (part := part) (lam := lam)
  have hcP := col_restr jp_le hcS
  have hs := sum_cnt (JP G part lam Δ f) hcP (fun a => partP G part lam Δ f a = some r)
  rw [← hs, Finset.sum_nat_mod]
  rw [sum_congr rfl (fun c _ => cong_JP hf hlam hU hcS c r)]
  rw [← Finset.sum_nat_mod, sum_add_distrib, sum_comm]
  have e : rst (G := G) (part := part) (lam := lam) (fS f) = f := rfl
  rw [e]
  simp only [sum_cnt G hf, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [Nat.add_mod, Finset.sum_nat_mod, sum_congr rfl (fun i _ => h6 i), ← Finset.sum_nat_mod,
    ← mul_sum, ← Nat.add_mod, ← mul_add, pP]

end Hyps

section Hyps2

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {part : V → Option (Fin 4)} {lam : V → Fin 4} {Δ : ℕ} {f : V → V → Fin Δ}

lemma hyp1_JP : ∀ a b, (JP G part lam Δ f).Adj a b → partP G part lam Δ f a = none ∨
    partP G part lam Δ f b = none ∨ partP G part lam Δ f a ≠ partP G part lam Δ f b := by
  intro a b hab
  rcases a with x | l <;> rcases b with y | l'
  · by_cases hx : x ∈ Qs G lam Δ
    · left; simp [partP, hx]
    · by_cases hy : y ∈ Qs G lam Δ
      · right; left; simp [partP, hy]
      · right; right
        have hk := hab.2
        simp only [Kept, hx, hy, false_or] at hk
        simp only [partP, if_neg hx, if_neg hy, ne_eq, Option.some.injEq]
        exact hk
  · left
    have h : l'.1.1 = x := hab
    simp [partP, ← h, lf_Q l']
  · right; left
    have h : l.1.1 = y := hab
    simp [partP, ← h, lf_Q l]
  · exact absurd hab id

lemma partP_none {a : VS G part lam Δ f} (h : partP G part lam Δ f a = none) :
    ∃ q, q ∈ Qs G lam Δ ∧ a = Sum.inl q := by
  rcases a with q | l
  · by_cases hq : q ∈ Qs G lam Δ
    · exact ⟨q, hq, rfl⟩
    · simp [partP, hq] at h
  · simp [partP] at h

lemma hyp2_JP (hf : Col G f) (hU : ∀ u, part u = none → G.degree u = Δ) :
    ∀ a, partP G part lam Δ f a = none → (JP G part lam Δ f).degree a = Δ := by
  intro a ha
  obtain ⟨q, hq, rfl⟩ := partP_none ha
  rw [deg_jp_Q hq, deg_js_Q hf hU hq]

lemma hyp3_JP (hΔ : 48 * MarkC.C * 2 ^ 70 ≤ Δ) :
    ({a | partP G part lam Δ f a = none}.ncard : ℝ) ≤ 1 / 2 ^ 35 * Δ := by
  have hC1 : 1 ≤ MarkC.C := MarkC.hC
  have hset : {a | partP G part lam Δ f a = none} = Sum.inl '' (Qs G lam Δ : Set V) := by
    ext a
    rcases a with q | l
    · by_cases hq : q ∈ Qs G lam Δ <;> simp [partP, hq]
    · simp [partP]
  rw [hset, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_coe_finset]
  have hQ := card_Qs (G := G) (lam := lam) (Δ := Δ) (by omega)
  have h1 : 2 ^ 35 * (Qs G lam Δ).card ≤ Δ := by
    calc 2 ^ 35 * (Qs G lam Δ).card ≤ 2 ^ 35 * (12 * MarkC.C * 2 ^ 36) := Nat.mul_le_mul_left _ hQ
      _ ≤ Δ := by norm_num at hΔ ⊢; omega
  have h2 : (2 : ℝ) ^ 35 * (Qs G lam Δ).card ≤ Δ := by exact_mod_cast h1
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  linarith

/-- the neighbours of `inl v` in `J'`, for `v ∉ Q` -/
lemma jp_nbr_nQ {v : V} (hv : v ∉ Qs G lam Δ) :
    {b | (JP G part lam Δ f).Adj (Sum.inl v) b} ⊆
      Sum.inl '' ((Qs G lam Δ : Set V) ∪ (crossN G lam Δ v : Set V)) := by
  intro b hb
  rcases b with y | l
  · have hb' := hb.2
    refine ⟨y, ?_, rfl⟩
    simp only [Kept, hv, false_or] at hb'
    rcases hb' with hy | hy
    · left; exact hy
    · right
      simp only [crossN, coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
      exact ⟨hb.1, Ne.symm hy⟩
  · exfalso; have h : l.1.1 = v := hb; exact hv (h ▸ lf_Q l)

lemma deg_jp_nQ_le {v : V} (hv : v ∉ Qs G lam Δ) :
    (JP G part lam Δ f).degree (Sum.inl v) ≤ (Qs G lam Δ).card + (crossN G lam Δ v).card := by
  rw [deg_eq_ncard]
  refine (Set.ncard_le_ncard (jp_nbr_nQ hv) (Set.toFinite _)).trans ?_
  rw [Set.ncard_image_of_injective _ Sum.inl_injective]
  refine (Set.ncard_union_le _ _).trans ?_
  rw [Set.ncard_coe_finset, Set.ncard_coe_finset]

lemma hyp4_JP (hΔ : 48 * MarkC.C * 2 ^ 70 ≤ Δ) :
    ∀ a, partP G part lam Δ f a ≠ none → ((JP G part lam Δ f).degree a : ℝ) ≤ 1 / 2 ^ 35 * Δ := by
  have hC1 : 1 ≤ MarkC.C := MarkC.hC
  intro a ha
  have hkey : 2 ^ 35 * (JP G part lam Δ f).degree a ≤ Δ := by
    rcases a with v | l
    · have hv : v ∉ Qs G lam Δ := by
        intro hv; apply ha; simp [partP, hv]
      have h1 := deg_jp_nQ_le (part := part) (f := f) hv
      have h2 : ¬ Δ < 2 ^ 36 * (crossN G lam Δ v).card := by
        intro h; exact hv (mem_filter.2 ⟨mem_univ _, h⟩)
      have hQ := card_Qs (G := G) (lam := lam) (Δ := Δ) (by omega)
      have : 2 ^ 36 * (JP G part lam Δ f).degree (Sum.inl v) ≤ 2 ^ 36 * (12 * MarkC.C * 2 ^ 36) + Δ := by
        calc 2 ^ 36 * (JP G part lam Δ f).degree (Sum.inl v)
            ≤ 2 ^ 36 * ((Qs G lam Δ).card + (crossN G lam Δ v).card) := Nat.mul_le_mul_left _ h1
          _ = 2 ^ 36 * (Qs G lam Δ).card + 2 ^ 36 * (crossN G lam Δ v).card := by ring
          _ ≤ 2 ^ 36 * (12 * MarkC.C * 2 ^ 36) + Δ := by
            have := Nat.mul_le_mul_left (2 ^ 36) hQ
            omega
      norm_num at this hΔ ⊢
      omega
    · rw [deg_jp_inr]; norm_num at hΔ ⊢; omega
  have h2 : (2 : ℝ) ^ 35 * ((JP G part lam Δ f).degree a : ℝ) ≤ Δ := by exact_mod_cast hkey
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  linarith

lemma card_LfT : Fintype.card (LfT G part lam Δ f) ≤ (Qs G lam Δ).card * Δ := by
  have : Fintype.card (LfT G part lam Δ f) ≤ Fintype.card {x : V × Fin Δ // x.1 ∈ Qs G lam Δ} := by
    apply Fintype.card_le_of_injective (fun l => (⟨l.1, l.2.1⟩ : {x : V × Fin Δ // x.1 ∈ Qs G lam Δ}))
    intro a b h
    have := congrArg Subtype.val h
    exact Subtype.ext this
  refine this.trans (le_of_eq ?_)
  rw [Fintype.card_subtype]
  rw [show (univ.filter fun x : V × Fin Δ => x.1 ∈ Qs G lam Δ) = Qs G lam Δ ×ˢ univ by
    ext x; simp]
  rw [card_product, card_univ, Fintype.card_fin]

lemma deg_jp_nQ_le' {v : V} (hv : v ∉ Qs G lam Δ) :
    (JP G part lam Δ f).degree (Sum.inl v) ≤
      (univ.filter fun y => y ∈ Qs G lam Δ ∧ G.Adj v y).card + (crossN G lam Δ v).card := by
  rw [deg_eq_ncard]
  have hsub : {b | (JP G part lam Δ f).Adj (Sum.inl v) b} ⊆
      Sum.inl '' (((univ.filter fun y => y ∈ Qs G lam Δ ∧ G.Adj v y) : Finset V) ∪
        (crossN G lam Δ v : Set V)) := by
    intro b hb
    rcases b with y | l
    · have hb' := hb.2
      refine ⟨y, ?_, rfl⟩
      simp only [Kept, hv, false_or] at hb'
      rcases hb' with hy | hy
      · left; simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]; exact ⟨hy, hb.1⟩
      · right
        simp only [crossN, coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
        exact ⟨hb.1, Ne.symm hy⟩
    · exfalso; have h : l.1.1 = v := hb; exact hv (h ▸ lf_Q l)
  refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
  rw [Set.ncard_image_of_injective _ Sum.inl_injective]
  refine (Set.ncard_union_le _ _).trans ?_
  rw [Set.ncard_coe_finset, Set.ncard_coe_finset]

lemma hyp5_JP (hΔ : 48 * MarkC.C * 2 ^ 70 ≤ Δ) (hdeg : ∀ v, G.degree v ≤ Δ) (hf : Col G f)
    (hU : ∀ u, part u = none → G.degree u = Δ) :
    ((JP G part lam Δ f).edgeFinset.card : ℝ) ≤ 1 / 2 ^ 35 * Δ ^ 2 := by
  have hC1 : 1 ≤ MarkC.C := MarkC.hC
  have hQ := card_Qs (G := G) (lam := lam) (Δ := Δ) (by omega)
  set Qn : V → ℕ := fun v => (univ.filter fun y => y ∈ Qs G lam Δ ∧ G.Adj v y).card with hQn
  have hdv : ∀ v, (JP G part lam Δ f).degree (Sum.inl v) ≤
      (crossN G lam Δ v).card + Qn v + (if v ∈ Qs G lam Δ then Δ else 0) := by
    intro v
    by_cases hv : v ∈ Qs G lam Δ
    · rw [if_pos hv, deg_jp_Q hv, deg_js_Q hf hU hv]; omega
    · rw [if_neg hv]
      have := deg_jp_nQ_le' (part := part) (f := f) hv
      simp only [hQn]; omega
  have hsumQn : ∑ v, Qn v ≤ (Qs G lam Δ).card * Δ := by
    have : ∑ v, Qn v = ∑ y ∈ Qs G lam Δ, G.degree y := by
      simp only [hQn, card_filter]
      rw [sum_comm]
      rw [← sum_filter_add_sum_filter_not univ (fun y => y ∈ Qs G lam Δ)]
      have h0 : ∑ y ∈ univ.filter (fun y => y ∉ Qs G lam Δ),
          ∑ v, (if y ∈ Qs G lam Δ ∧ G.Adj v y then 1 else 0) = 0 := by
        apply sum_eq_zero; intro y hy
        simp only [mem_filter, mem_univ, true_and] at hy
        simp [hy]
      rw [h0, add_zero]
      have hfilt : univ.filter (fun y => y ∈ Qs G lam Δ) = Qs G lam Δ := by ext; simp
      rw [hfilt]
      apply sum_congr rfl; intro y hy
      simp only [hy, true_and]
      rw [← card_filter, ← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext v; simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
    rw [this]
    calc ∑ y ∈ Qs G lam Δ, G.degree y ≤ ∑ _y ∈ Qs G lam Δ, Δ := sum_le_sum (fun y _ => hdeg y)
      _ = (Qs G lam Δ).card * Δ := by rw [sum_const, smul_eq_mul]
  have hsum : 2 * (JP G part lam Δ f).edgeFinset.card ≤ 12 * (MarkC.C * Δ) + 3 * ((Qs G lam Δ).card * Δ) := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges, Fintype.sum_sum_type]
    have h1 : ∑ v, (JP G part lam Δ f).degree (Sum.inl v) ≤
        ∑ v, ((crossN G lam Δ v).card + Qn v + (if v ∈ Qs G lam Δ then Δ else 0)) :=
      sum_le_sum (fun v _ => hdv v)
    rw [sum_add_distrib, sum_add_distrib, sum_crossN] at h1
    have h2 : ∑ v, (if v ∈ Qs G lam Δ then Δ else 0) = (Qs G lam Δ).card * Δ := by
      rw [← sum_filter, sum_const, smul_eq_mul]
      congr 2; ext; simp
    have h3 : ∑ l : LfT G part lam Δ f, (JP G part lam Δ f).degree (Sum.inr l) ≤
        (Qs G lam Δ).card * Δ := by
      rw [sum_congr rfl (fun l _ => deg_jp_inr l), sum_const, card_univ, smul_eq_mul, mul_one]
      exact card_LfT
    have h4 := cross_darts (G := G) (lam := lam) (Δ := Δ)
    omega
  have hkey : 2 ^ 35 * (JP G part lam Δ f).edgeFinset.card ≤ Δ ^ 2 := by
    have h5 : 2 * (2 ^ 35 * (JP G part lam Δ f).edgeFinset.card) ≤
        2 ^ 35 * (12 * (MarkC.C * Δ) + 3 * ((12 * MarkC.C * 2 ^ 36) * Δ)) := by
      have := Nat.mul_le_mul_left (2 ^ 35) hsum
      have h6 : 3 * ((Qs G lam Δ).card * Δ) ≤ 3 * ((12 * MarkC.C * 2 ^ 36) * Δ) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hQ)
      calc 2 * (2 ^ 35 * (JP G part lam Δ f).edgeFinset.card)
          = 2 ^ 35 * (2 * (JP G part lam Δ f).edgeFinset.card) := by ring
        _ ≤ 2 ^ 35 * (12 * (MarkC.C * Δ) + 3 * ((Qs G lam Δ).card * Δ)) := this
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    have h7 : 2 ^ 35 * (12 * (MarkC.C * Δ) + 3 * ((12 * MarkC.C * 2 ^ 36) * Δ)) ≤ 2 * Δ ^ 2 := by
      have : 2 ^ 35 * (12 * (MarkC.C * Δ) + 3 * ((12 * MarkC.C * 2 ^ 36) * Δ)) =
          (3 * 2 ^ 37 * MarkC.C + 9 * 2 ^ 73 * MarkC.C) * Δ := by ring
      rw [this, sq]
      have : 3 * 2 ^ 37 * MarkC.C + 9 * 2 ^ 73 * MarkC.C ≤ 2 * Δ := by norm_num at hΔ ⊢; omega
      nlinarith
    omega
  have h2 : (2 : ℝ) ^ 35 * ((JP G part lam Δ f).edgeFinset.card : ℝ) ≤ (Δ : ℝ) ^ 2 := by
    exact_mod_cast hkey
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  linarith

end Hyps2

section CutGen

variable {X : Type} [Fintype X] (K : SimpleGraph X)

/-- the size of the cut of `S` (as in `CutOdd`) -/
def ec (S : Finset X) : ℕ := ∑ v ∈ S, {w | K.Adj v w ∧ (v ∈ S ↔ w ∉ S)}.ncard

/-- the crossing degree of `a` -/
def dS (S : Finset X) (a : X) : ℕ := {w | K.Adj a w ∧ (a ∈ S ↔ w ∉ S)}.ncard

/-- the crossing darts from `S` -/
def drt (S : Finset X) : Finset (X × X) := univ.filter fun q => q.1 ∈ S ∧ K.Adj q.1 q.2 ∧ q.2 ∉ S

variable {K}

lemma ec_eq (S : Finset X) : ec K S = (drt K S).card := by
  unfold ec drt
  rw [RepairD.sum_ncard_eq, ← card_filter_eq_ncard]
  congr 1
  ext q
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, h3.1 h1⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, ⟨fun _ => h3, fun _ => h1⟩⟩

lemma deg_split2 (S : Finset X) (a : X) :
    (univ.filter fun w => K.Adj a w ∧ w ∈ S).card + (univ.filter fun w => K.Adj a w ∧ w ∉ S).card =
      K.degree a := by
  rw [← card_union_of_disjoint, ← SimpleGraph.card_neighborFinset_eq_degree]
  · congr 1; ext w; simp only [mem_union, mem_filter, mem_univ, true_and,
      SimpleGraph.mem_neighborFinset]
    tauto
  · rw [Finset.disjoint_left]; intro w h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2; exact h2.2 h1.2

lemma card_drt_tgt (S : Finset X) (a : X) :
    ((drt K S).filter fun q => q.2 = a).card = if a ∈ S then 0 else
      (univ.filter fun w => K.Adj a w ∧ w ∈ S).card := by
  split_ifs with ha
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro q hq he
    simp only [drt, mem_filter, mem_univ, true_and] at hq
    exact hq.2.2 (he ▸ ha)
  · apply card_bij (fun q _ => q.1)
    · intro q hq
      simp only [drt, mem_filter, mem_univ, true_and] at hq ⊢
      exact ⟨by rw [← hq.2]; exact hq.1.2.1.symm, hq.1.1⟩
    · intro q hq q' hq' he
      simp only [drt, mem_filter, mem_univ, true_and] at hq hq'
      exact Prod.ext he (hq.2.trans hq'.2.symm)
    · intro w hw
      simp only [mem_filter, mem_univ, true_and] at hw
      exact ⟨(w, a), by simp only [drt, mem_filter, mem_univ, true_and]; exact ⟨⟨hw.2, hw.1.symm, ha⟩, trivial⟩, rfl⟩

lemma card_drt_src (S : Finset X) (a : X) :
    ((drt K S).filter fun q => q.1 = a).card = if a ∈ S then
      (univ.filter fun w => K.Adj a w ∧ w ∉ S).card else 0 := by
  split_ifs with ha
  · apply card_bij (fun q _ => q.2)
    · intro q hq
      simp only [drt, mem_filter, mem_univ, true_and] at hq ⊢
      exact ⟨by rw [← hq.2]; exact hq.1.2.1, hq.1.2.2⟩
    · intro q hq q' hq' he
      simp only [drt, mem_filter, mem_univ, true_and] at hq hq'
      exact Prod.ext (hq.2.trans hq'.2.symm) he
    · intro w hw
      simp only [mem_filter, mem_univ, true_and] at hw
      exact ⟨(a, w), by simp only [drt, mem_filter, mem_univ, true_and]; exact ⟨⟨ha, hw.1, hw.2⟩, trivial⟩, rfl⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro q hq he
    simp only [drt, mem_filter, mem_univ, true_and] at hq
    exact ha (he ▸ hq.1)

/-- toggling one vertex changes the cut by `deg a - 2 d_S(a)` -/
lemma ec_toggle (S : Finset X) (a : X) :
    ec K (if a ∈ S then S.erase a else insert a S) + 2 * dS K S a = ec K S + K.degree a := by
  rw [ec_eq, ec_eq]
  have hd := deg_split2 (K := K) S a
  by_cases ha : a ∈ S
  · rw [if_pos ha]
    have hdS : dS K S a = (univ.filter fun w => K.Adj a w ∧ w ∉ S).card := by
      unfold dS; rw [← card_filter_eq_ncard]; congr 1; ext w; simp [ha]
    -- split the darts of `S` at the source `a`, those of `S.erase a` at the target `a`
    have e1 := card_filter_add_card_filter_not (s := drt K S) (fun q => q.1 = a)
    have e2 := card_filter_add_card_filter_not (s := drt K (S.erase a)) (fun q => q.2 = a)
    have e3 : (drt K S).filter (fun q => ¬ q.1 = a) = (drt K (S.erase a)).filter (fun q => ¬ q.2 = a) := by
      ext q
      simp only [drt, mem_filter, mem_univ, true_and, mem_erase]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        exact ⟨⟨⟨h4, h1⟩, h2, fun h => h3 h.2⟩, fun h => h3 (h ▸ ha)⟩
      · rintro ⟨⟨⟨h1, h1'⟩, h2, h3⟩, h4⟩
        exact ⟨⟨h1', h2, fun h => h3 ⟨h4, h⟩⟩, h1⟩
    have e4 := card_drt_src (K := K) S a
    rw [if_pos ha] at e4
    have e5 := card_drt_tgt (K := K) (S.erase a) a
    rw [if_neg (by simp)] at e5
    have e6 : (univ.filter fun w => K.Adj a w ∧ w ∈ S.erase a).card =
        (univ.filter fun w => K.Adj a w ∧ w ∈ S).card := by
      congr 1; ext w; simp only [mem_filter, mem_univ, true_and, mem_erase]
      constructor
      · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, (K.ne_of_adj h1).symm, h2⟩
    rw [e3] at e1
    omega
  · rw [if_neg ha]
    have hdS : dS K S a = (univ.filter fun w => K.Adj a w ∧ w ∈ S).card := by
      unfold dS; rw [← card_filter_eq_ncard]; congr 1; ext w; simp [ha]
    have e1 := card_filter_add_card_filter_not (s := drt K S) (fun q => q.2 = a)
    have e2 := card_filter_add_card_filter_not (s := drt K (insert a S)) (fun q => q.1 = a)
    have e3 : (drt K S).filter (fun q => ¬ q.2 = a) = (drt K (insert a S)).filter (fun q => ¬ q.1 = a) := by
      ext q
      simp only [drt, mem_filter, mem_univ, true_and, mem_insert, not_or]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        exact ⟨⟨Or.inr h1, h2, h4, h3⟩, fun h => ha (h ▸ h1)⟩
      · rintro ⟨⟨h1, h2, h3, h3'⟩, h4⟩
        exact ⟨⟨h1.resolve_left h4, h2, h3'⟩, h3⟩
    have e4 := card_drt_tgt (K := K) S a
    rw [if_neg ha] at e4
    have e5 := card_drt_src (K := K) (insert a S) a
    rw [if_pos (mem_insert_self _ _)] at e5
    have e6 : (univ.filter fun w => K.Adj a w ∧ w ∉ insert a S).card =
        (univ.filter fun w => K.Adj a w ∧ w ∉ S).card := by
      congr 1; ext w; simp only [mem_filter, mem_univ, true_and, mem_insert, not_or]
      constructor
      · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, (K.ne_of_adj h1).symm, h2⟩
    rw [e3] at e1
    omega

lemma ec_toggle' (S T : Finset X) (a : X) (hT : ∀ b, b ∈ T ↔ (b ∈ S ↔ b ≠ a)) :
    ec K T + 2 * dS K S a = ec K S + K.degree a := by
  have : T = (if a ∈ S then S.erase a else insert a S) := by
    ext b
    rw [hT b]
    split_ifs with ha
    · simp only [mem_erase]
      by_cases hb : b = a
      · subst hb; simp [ha]
      · simp [hb]
    · simp only [mem_insert]
      by_cases hb : b = a
      · subst hb; simp [ha]
      · simp [hb]
  rw [this]; exact ec_toggle S a

lemma dS_le_deg (S : Finset X) (a : X) : dS K S a ≤ K.degree a := by
  unfold dS; rw [deg_eq_ncard]
  exact Set.ncard_le_ncard (fun w hw => hw.1) (Set.toFinite _)

end CutGen

section CutT

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {part : V → Option (Fin 4)} {lam : V → Fin 4} {Δ : ℕ} {f : V → V → Fin Δ}

/-- the labelled part of `Q` -/
def Ql (G : SimpleGraph V) (part : V → Option (Fin 4)) (lam : V → Fin 4) (Δ : ℕ) (v : V) : Prop :=
  v ∈ Qs G lam Δ ∧ part v ≠ none

/-- the original set of a cut of `J'` -/
def Sof (f : V → V → Fin Δ) (S' : Finset (VS G part lam Δ f)) (I' : Finset (Fin 4)) : Finset V :=
  univ.filter fun v => if Ql G part lam Δ v then grp G lam Δ v ∈ I' else (Sum.inl v : VS G part lam Δ f) ∈ S'

/-- the original label set -/
def Iof (G : SimpleGraph V) (lam : V → Fin 4) (Δ : ℕ) (I' : Finset (Fin 4)) : Finset (Fin 4) :=
  univ.filter fun i => RepairD.rep (MkC G lam Δ) i ∈ I'

/-- the moved vertices -/
def Mof (f : V → V → Fin Δ) (S' : Finset (VS G part lam Δ f)) (I' : Finset (Fin 4)) : Finset V :=
  univ.filter fun q => Ql G part lam Δ q ∧ ¬ (((Sum.inl q : VS G part lam Δ f) ∈ S') ↔ grp G lam Δ q ∈ I')

/-- the unmoved cut of `J'` -/
def S2of (f : V → V → Fin Δ) (S' : Finset (VS G part lam Δ f)) (I' : Finset (Fin 4)) :
    Finset (VS G part lam Δ f) :=
  univ.filter fun a => match a with
    | Sum.inl v => v ∈ Sof f S' I'
    | Sum.inr l => grp G lam Δ l.1.1 ∈ I'

variable (hlam : ∀ v l, part v = some l → lam v = l)
  {S' : Finset (VS G part lam Δ f)} {I' : Finset (Fin 4)}
  (hcp : ∀ a r, partP G part lam Δ f a = some r → (a ∈ S' ↔ r ∈ I'))
include hlam hcp

lemma mem_S_nQ {v : V} (hv : v ∉ Qs G lam Δ) : v ∈ Sof f S' I' ↔ grp G lam Δ v ∈ I' := by
  have hnq : ¬ Ql G part lam Δ v := fun h => hv h.1
  simp only [Sof, mem_filter, mem_univ, true_and, if_neg hnq]
  exact hcp (Sum.inl v) _ (by simp [partP, hv])

lemma mem_S_Ql {v : V} (hv : Ql G part lam Δ v) : v ∈ Sof f S' I' ↔ grp G lam Δ v ∈ I' := by
  simp only [Sof, mem_filter, mem_univ, true_and, if_pos hv]

lemma compat_S : ∀ v i, part v = some i → (v ∈ Sof f S' I' ↔ i ∈ Iof G lam Δ I') := by
  intro v i hv
  have hg : grp G lam Δ v = RepairD.rep (MkC G lam Δ) i := lam_of_part hlam hv
  simp only [Iof, mem_filter, mem_univ, true_and, ← hg]
  by_cases hQ : v ∈ Qs G lam Δ
  · exact mem_S_Ql hlam hcp ⟨hQ, by rw [hv]; simp⟩
  · exact mem_S_nQ hlam hcp hQ

/-- the dropped edges do not cross `S` -/
lemma kept_of_cross {x y : V} (hxy : G.Adj x y) (hx : x ∈ Sof f S' I') (hy : y ∉ Sof f S' I') :
    Kept G lam Δ x y := by
  by_contra hk
  simp only [Kept, not_or, not_not] at hk
  apply hy
  rw [mem_S_nQ hlam hcp hk.2.1, ← hk.2.2, ← mem_S_nQ hlam hcp hk.1]
  exact hx

lemma mem_S2_inl (v : V) : (Sum.inl v : VS G part lam Δ f) ∈ S2of f S' I' ↔ v ∈ Sof f S' I' := by
  simp [S2of]

lemma mem_S2_inr (l : LfT G part lam Δ f) :
    (Sum.inr l : VS G part lam Δ f) ∈ S2of f S' I' ↔ grp G lam Δ l.1.1 ∈ I' := by
  simp [S2of]

/-- (C4) the unmoved cut of `J'` is the cut of `S` -/
lemma ec_S2 : ec (JP G part lam Δ f) (S2of f S' I') = ec G (Sof f S' I') := by
  rw [ec_eq, ec_eq]
  symm
  apply card_bij (fun q _ => ((Sum.inl q.1 : VS G part lam Δ f), (Sum.inl q.2 : VS G part lam Δ f)))
  · intro q hq
    simp only [drt, mem_filter, mem_univ, true_and] at hq ⊢
    refine ⟨(mem_S2_inl hlam hcp q.1).2 hq.1, ⟨hq.2.1, kept_of_cross hlam hcp hq.2.1 hq.1 hq.2.2⟩,
      fun h => hq.2.2 ((mem_S2_inl hlam hcp q.2).1 h)⟩
  · intro q _ q' _ h
    simp only [Prod.mk.injEq, Sum.inl.injEq] at h
    exact Prod.ext h.1 h.2
  · rintro ⟨a, b⟩ hab
    simp only [drt, mem_filter, mem_univ, true_and] at hab
    obtain ⟨ha, hadj, hb⟩ := hab
    rcases a with x | l <;> rcases b with y | l'
    · refine ⟨(x, y), ?_, rfl⟩
      simp only [drt, mem_filter, mem_univ, true_and]
      exact ⟨(mem_S2_inl hlam hcp x).1 ha, hadj.1, fun h => hb ((mem_S2_inl hlam hcp y).2 h)⟩
    · exfalso
      have h' : l'.1.1 = x := hadj
      have hql : Ql G part lam Δ x := h' ▸ ⟨lf_Q l', lf_lab l'⟩
      apply hb
      rw [mem_S2_inr hlam hcp, h', ← mem_S_Ql hlam hcp hql, ← mem_S2_inl hlam hcp]
      exact ha
    · exfalso
      have h' : l.1.1 = y := hadj
      have hql : Ql G part lam Δ y := h' ▸ ⟨lf_Q l, lf_lab l⟩
      apply hb
      rw [mem_S2_inl hlam hcp, mem_S_Ql hlam hcp hql, ← h', ← mem_S2_inr hlam hcp]
      exact ha
    · exact absurd hadj id

/-- (C5) the cut of `J'` is the unmoved cut with the moved vertices toggled -/
lemma mem_S'_iff (a : VS G part lam Δ f) :
    a ∈ S' ↔ (a ∈ S2of f S' I' ↔ ∀ q, a = Sum.inl q → q ∉ Mof f S' I') := by
  rcases a with v | l
  · rw [mem_S2_inl hlam hcp]
    by_cases hql : Ql G part lam Δ v
    · rw [mem_S_Ql hlam hcp hql]
      simp only [Mof, mem_filter, mem_univ, true_and, Sum.inl.injEq, forall_eq', hql, true_and,
        not_not]
      tauto
    · have hM : v ∉ Mof f S' I' := by simp [Mof, hql]
      simp only [Sof, mem_filter, mem_univ, true_and, if_neg hql, Sum.inl.injEq, forall_eq', hM,
        not_false_eq_true, iff_true]
  · rw [mem_S2_inr hlam hcp]
    simp only [reduceCtorEq, false_implies, implies_true, iff_true]
    exact hcp (Sum.inr l) _ rfl

lemma S'_eq_S2 (hM : Mof f S' I' = ∅) : S' = S2of f S' I' := by
  ext a
  rw [mem_S'_iff hlam hcp a]
  simp [hM]

lemma S'_eq_toggle {q : V} (hM : Mof f S' I' = {q}) :
    ∀ b, b ∈ S' ↔ (b ∈ S2of f S' I' ↔ b ≠ Sum.inl q) := by
  intro a
  rw [mem_S'_iff hlam hcp a, hM]
  by_cases ha : a = Sum.inl q
  · subst ha; simp
  · have : ∀ q', a = Sum.inl q' → q' ∉ ({q} : Finset V) := by
      rintro q' rfl; simp only [mem_singleton]; rintro rfl; exact ha rfl
    have e : (∀ q', a = Sum.inl q' → q' ∉ ({q} : Finset V)) ↔ True := iff_true_intro this
    rw [e]; simp [ha]

/-- (C6) the crossing degree of a labelled `q ∈ Q` -/
lemma dS_S2_Ql {q : V} (hq : Ql G part lam Δ q) :
    dS (JP G part lam Δ f) (S2of f S' I') (Sum.inl q) = dS G (Sof f S' I') q := by
  unfold dS
  have : {w | (JP G part lam Δ f).Adj (Sum.inl q) w ∧
      ((Sum.inl q : VS G part lam Δ f) ∈ S2of f S' I' ↔ w ∉ S2of f S' I')} =
      Sum.inl '' {w | G.Adj q w ∧ (q ∈ Sof f S' I' ↔ w ∉ Sof f S' I')} := by
    ext b
    rcases b with y | l
    · simp only [Set.mem_setOf_eq, Set.mem_image, Sum.inl.injEq, exists_eq_right,
        mem_S2_inl hlam hcp]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, kept_Q hq.1⟩, h.2⟩⟩
    · simp only [Set.mem_setOf_eq, Set.mem_image, reduceCtorEq, and_false, exists_false, iff_false]
      rintro ⟨hadj, hc⟩
      have h' : l.1.1 = q := hadj
      rw [mem_S2_inl hlam hcp, mem_S2_inr hlam hcp, h', mem_S_Ql hlam hcp hq] at hc
      tauto
  rw [this, Set.ncard_image_of_injective _ Sum.inl_injective]

/-- (C8) crossing degrees outside `Q` -/
lemma dS_S2_nQ {v : V} (hv : v ∉ Qs G lam Δ) :
    dS (JP G part lam Δ f) (S2of f S' I') (Sum.inl v) ≤ dS G (Sof f S' I') v := by
  unfold dS
  apply Set.ncard_le_ncard_of_injOn (fun b : VS G part lam Δ f => match b with
    | Sum.inl y => y | Sum.inr l => l.1.1)
  · intro b hb
    rcases b with y | l
    · simp only [Set.mem_setOf_eq, mem_S2_inl hlam hcp] at hb ⊢
      exact ⟨hb.1.1, hb.2⟩
    · exfalso; have h' : l.1.1 = v := hb.1; exact hv (h' ▸ lf_Q l)
  · intro b hb b' hb' he
    rcases b with y | l <;> rcases b' with y' | l'
    · simp only at he; rw [he]
    · exfalso; have h' : l'.1.1 = v := hb'.1; exact hv (h' ▸ lf_Q l')
    · exfalso; have h' : l.1.1 = v := hb.1; exact hv (h' ▸ lf_Q l)
    · exfalso; have h' : l.1.1 = v := hb.1; exact hv (h' ▸ lf_Q l)

/-- (C7) the leaves of the moved vertices cross -/
lemma ec_ge_leaves : (univ.filter fun l : LfT G part lam Δ f => l.1.1 ∈ Mof f S' I').card ≤
    ec (JP G part lam Δ f) S' := by
  rw [ec_eq]
  apply card_le_card_of_injOn (fun l : LfT G part lam Δ f =>
    if (Sum.inl l.1.1 : VS G part lam Δ f) ∈ S' then ((Sum.inl l.1.1 : VS G part lam Δ f), Sum.inr l)
    else (Sum.inr l, Sum.inl l.1.1))
  · intro l hl
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hl
    simp only [Mof, mem_filter, mem_univ, true_and] at hl
    have hr : (Sum.inr l : VS G part lam Δ f) ∈ S' ↔ grp G lam Δ l.1.1 ∈ I' :=
      hcp (Sum.inr l) _ rfl
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, drt]
    split_ifs with h
    · exact ⟨h, (rfl : l.1.1 = l.1.1), fun h' => hl.2 (by tauto)⟩
    · exact ⟨by tauto, (rfl : l.1.1 = l.1.1), h⟩
  · intro l _ l' _ he
    simp only at he
    split_ifs at he with h1 h2 h2
    · exact Sum.inr.inj (Prod.mk.inj he).2
    · exact absurd (Prod.mk.inj he).1 (by simp)
    · exact absurd (Prod.mk.inj he).1 (by simp)
    · exact Sum.inr.inj (Prod.mk.inj he).1

end CutT

section CutPar

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {part : V → Option (Fin 4)} {lam : V → Fin 4} {Δ : ℕ} {f : V → V → Fin Δ}

lemma sum_over_groups {β : Type} [AddCommMonoid β] (I' : Finset (Fin 4)) (F : Fin 4 → β) :
    ∑ r ∈ I', ∑ i ∈ univ.filter (fun i => RepairD.rep (MkC G lam Δ) i = r), F i =
      ∑ i ∈ Iof G lam Δ I', F i := by
  rw [← sum_fiberwise_of_maps_to (s := Iof G lam Δ I') (t := I') (g := RepairD.rep (MkC G lam Δ))
    (fun i hi => (mem_filter.1 hi).2)]
  apply sum_congr rfl; intro r hr
  apply sum_congr _ (fun _ _ => rfl)
  ext i; simp only [Iof, mem_filter, mem_univ, true_and]
  constructor
  · intro h; exact ⟨h ▸ hr, h⟩
  · intro h; exact h.2

variable (hlam : ∀ v l, part v = some l → lam v = l)
  {S' : Finset (VS G part lam Δ f)} {I' : Finset (Fin 4)}
  (hcp : ∀ a r, partP G part lam Δ f a = some r → (a ∈ S' ↔ r ∈ I'))
include hlam hcp

/-- (C3) the parity of a cut of `J'` is the parity of `S` plus the number of moved vertices -/
lemma par_eq (p : Fin 4 → ℕ) :
    ({a | a ∈ S' ∧ partP G part lam Δ f a = none}.ncard + ∑ r ∈ I', pP G part lam Δ p r) % 2 =
      ({v | v ∈ Sof f S' I' ∧ part v = none}.ncard + ∑ i ∈ Iof G lam Δ I', p i +
        (Mof f S' I').card) % 2 := by
  have hA : {a | a ∈ S' ∧ partP G part lam Δ f a = none}.ncard =
      ∑ v, (if v ∈ Qs G lam Δ ∧ (Sum.inl v : VS G part lam Δ f) ∈ S' then 1 else 0) := by
    have : {a | a ∈ S' ∧ partP G part lam Δ f a = none} =
        Sum.inl '' {v | v ∈ Qs G lam Δ ∧ (Sum.inl v : VS G part lam Δ f) ∈ S'} := by
      ext a
      rcases a with v | l
      · by_cases hv : v ∈ Qs G lam Δ <;> simp [partP, hv, and_comm]
      · simp [partP]
    rw [this, Set.ncard_image_of_injective _ Sum.inl_injective, ← card_filter_eq_ncard, card_filter]
    exact sum_congr rfl (fun _ _ => by split_ifs <;> rfl)
  have hB : {v | v ∈ Sof f S' I' ∧ part v = none}.ncard =
      ∑ v, (if v ∈ Sof f S' I' ∧ part v = none then 1 else 0) := by
    rw [← card_filter_eq_ncard, card_filter]
    exact sum_congr rfl (fun _ _ => by split_ifs <;> rfl)
  have hp' : ∑ r ∈ I', pP G part lam Δ p r = ∑ i ∈ Iof G lam Δ I', p i +
      ∑ v, (if Chg G part lam Δ v ∧ grp G lam Δ v ∈ I' then 1 else 0) := by
    unfold pP
    rw [sum_add_distrib, sum_over_groups]
    congr 1
    rw [← card_filter]
    rw [card_eq_sum_card_fiberwise (f := grp G lam Δ) (t := I')
      (fun v hv => (mem_filter.1 hv).2.2)]
    apply sum_congr rfl; intro r hr
    congr 1; ext v; simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hr⟩, h2⟩
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
  have hM : (Mof f S' I').card = ∑ v, (if v ∈ Mof f S' I' then 1 else 0) := by
    rw [← card_filter]; congr 1; ext; simp
  rw [hA, hB, hp', hM]
  have key : (∑ v, (if v ∈ Qs G lam Δ ∧ (Sum.inl v : VS G part lam Δ f) ∈ S' then 1 else 0) +
      ∑ v, (if Chg G part lam Δ v ∧ grp G lam Δ v ∈ I' then 1 else 0)) % 2 =
      (∑ v, (if v ∈ Sof f S' I' ∧ part v = none then 1 else 0) +
        ∑ v, (if v ∈ Mof f S' I' then 1 else 0)) % 2 := by
    rw [← sum_add_distrib, ← sum_add_distrib, Finset.sum_nat_mod]
    conv_rhs => rw [Finset.sum_nat_mod]
    congr 1; apply sum_congr rfl; intro v _
    by_cases hQ : v ∈ Qs G lam Δ
    · by_cases hp : part v = none
      · have hnql : ¬ Ql G part lam Δ v := fun h => h.2 hp
        have hS : v ∈ Sof f S' I' ↔ (Sum.inl v : VS G part lam Δ f) ∈ S' := by
          simp [Sof, hnql]
        have hnm : v ∉ Mof f S' I' := by simp [Mof, hnql]
        by_cases h1 : (Sum.inl v : VS G part lam Δ f) ∈ S' <;> simp [hQ, hp, Chg, hS, h1, hnm]
      · have hql : Ql G part lam Δ v := ⟨hQ, hp⟩
        have hS := mem_S_Ql (f := f) hlam hcp hql
        have hm : v ∈ Mof f S' I' ↔ ¬ ((Sum.inl v : VS G part lam Δ f) ∈ S' ↔ grp G lam Δ v ∈ I') := by
          simp [Mof, hql]
        by_cases h1 : (Sum.inl v : VS G part lam Δ f) ∈ S' <;>
          by_cases h2 : grp G lam Δ v ∈ I' <;> simp [hQ, hp, Chg, hS, h1, h2, hm]
    · have hS := mem_S_nQ (f := f) hlam hcp hQ
      have hnm : v ∉ Mof f S' I' := by rw [Mof, mem_filter]; intro h; exact hQ h.2.1.1
      by_cases hp : part v = none
      · by_cases h2 : grp G lam Δ v ∈ I' <;> simp [hQ, hp, Chg, hS, h2, hnm]
      · simp [hQ, hp, Chg, hnm]
  omega

end CutPar

section CutMain

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {part : V → Option (Fin 4)} {lam : V → Fin 4} {Δ : ℕ} {f : V → V → Fin Δ}

/-- the leaves of a labelled `q ∈ Q` -/
lemma card_leaves_q (hf : Col G f) (hlab4 : ∀ v, part v ≠ none → 4 * G.degree v ≤ Δ) {q : V}
    (hq : Ql G part lam Δ q) :
    3 * Δ ≤ 4 * (univ.filter fun l : LfT G part lam Δ f => l.1.1 = q).card := by
  have h1 := ncard_leaves (part := part) (lam := lam) hf hq.1 hq.2
  rw [← card_filter_eq_ncard] at h1
  have h2 := hlab4 q hq.2
  omega

lemma leaves_M_one (hf : Col G f) (hlab4 : ∀ v, part v ≠ none → 4 * G.degree v ≤ Δ)
    {M : Finset V} (hM : ∀ q ∈ M, Ql G part lam Δ q) (hne : M.Nonempty) :
    3 * Δ ≤ 4 * (univ.filter fun l : LfT G part lam Δ f => l.1.1 ∈ M).card := by
  obtain ⟨q1, hq1⟩ := hne
  have hsub1 : (univ.filter fun l : LfT G part lam Δ f => l.1.1 = q1) ⊆
      univ.filter fun l : LfT G part lam Δ f => l.1.1 ∈ M := by
    intro l hl; simp only [mem_filter, mem_univ, true_and] at hl ⊢; rw [hl]; exact hq1
  exact (card_leaves_q (f := f) hf hlab4 (hM q1 hq1)).trans (Nat.mul_le_mul_left 4 (card_le_card hsub1))

lemma leaves_M_two (hf : Col G f) (hlab4 : ∀ v, part v ≠ none → 4 * G.degree v ≤ Δ)
    {M : Finset V} (hM : ∀ q ∈ M, Ql G part lam Δ q) (h2 : 2 ≤ M.card) :
    2 * (3 * Δ) ≤ 4 * (univ.filter fun l : LfT G part lam Δ f => l.1.1 ∈ M).card := by
  obtain ⟨q1, hq1⟩ : M.Nonempty := by rw [← card_pos]; omega
  obtain ⟨q2, hq2, hne⟩ := exists_mem_ne (by omega : 1 < M.card) q1
  have hsub2 : (univ.filter fun l : LfT G part lam Δ f => l.1.1 = q1) ∪
      (univ.filter fun l : LfT G part lam Δ f => l.1.1 = q2) ⊆
      univ.filter fun l : LfT G part lam Δ f => l.1.1 ∈ M := by
    intro l hl
    simp only [mem_union, mem_filter, mem_univ, true_and] at hl ⊢
    rcases hl with h | h <;> rw [h]
    · exact hq1
    · exact hq2
  have hdisj : Disjoint (univ.filter fun l : LfT G part lam Δ f => l.1.1 = q1)
      (univ.filter fun l : LfT G part lam Δ f => l.1.1 = q2) := by
    rw [Finset.disjoint_left]; intro l h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    exact hne (h2.symm.trans h1)
  have h3 := card_le_card hsub2
  rw [card_union_of_disjoint hdisj] at h3
  have c1 := card_leaves_q (f := f) hf hlab4 (hM q1 hq1)
  have c2 := card_leaves_q (f := f) hf hlab4 (hM q2 hq2)
  calc 2 * (3 * Δ) = 3 * Δ + 3 * Δ := by ring
    _ ≤ 4 * (univ.filter fun l : LfT G part lam Δ f => l.1.1 = q1).card +
        4 * (univ.filter fun l : LfT G part lam Δ f => l.1.1 = q2).card := add_le_add c1 c2
    _ = 4 * ((univ.filter fun l : LfT G part lam Δ f => l.1.1 = q1).card +
        (univ.filter fun l : LfT G part lam Δ f => l.1.1 = q2).card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 4 h3

/-- **CutOdd for `J'`** -/
theorem cutOdd_JP (hf : Col G f) (hlam : ∀ v l, part v = some l → lam v = l)
    (hU : ∀ u, part u = none → G.degree u = Δ)
    (hlab4 : ∀ v, part v ≠ none → 4 * G.degree v ≤ Δ) {p : Fin 4 → ℕ}
    (hco : CutOdd Δ G part p) (hce : CutEven Δ G part p) :
    CutOdd Δ (JP G part lam Δ f) (partP G part lam Δ f) (pP G part lam Δ p) := by
  intro S' I' hcp hpar
  rw [par_eq hlam hcp p] at hpar
  have hcS := compat_S (f := f) hlam hcp
  have hMQ : ∀ q ∈ Mof f S' I', Ql G part lam Δ q := fun q hq => (mem_filter.1 hq).2.1
  have hge := ec_ge_leaves hlam hcp
  show Δ ≤ ec (JP G part lam Δ f) S'
  rcases Nat.lt_or_ge (Mof f S' I').card 1 with h0 | h1
  · have hM0 : Mof f S' I' = ∅ := card_eq_zero.1 (by omega)
    rw [hM0, card_empty, add_zero] at hpar
    rw [S'_eq_S2 hlam hcp hM0, ec_S2 hlam hcp]
    exact hco _ _ hcS hpar
  rcases Nat.lt_or_ge (Mof f S' I').card 2 with h2 | h2
  · obtain ⟨q, hq⟩ := card_eq_one.1 (by omega : (Mof f S' I').card = 1)
    have hql := hMQ q (by rw [hq]; exact mem_singleton_self q)
    rw [hq, card_singleton] at hpar
    have hev : ({v | v ∈ Sof f S' I' ∧ part v = none}.ncard + ∑ i ∈ Iof G lam Δ I', p i) % 2 = 0 := by
      omega
    have hc := hce _ _ hcS hev q
    have ht := ec_toggle' (K := JP G part lam Δ f) (S2of f S' I') S' (Sum.inl q)
      (S'_eq_toggle hlam hcp hq)
    rw [dS_S2_Ql hlam hcp hql, ec_S2 hlam hcp,
      deg_jp_Q hql.1, deg_js_Q hf hU hql.1] at ht
    change 2 * dS G (Sof f S' I') q ≤ ec G (Sof f S' I') at hc
    omega
  · have hlv := leaves_M_two (f := f) hf hlab4 hMQ h2
    omega

/-- **CutEven for `J'`** -/
theorem cutEven_JP (hf : Col G f) (hlam : ∀ v l, part v = some l → lam v = l)
    (hU : ∀ u, part u = none → G.degree u = Δ)
    (hlab4 : ∀ v, part v ≠ none → 4 * G.degree v ≤ Δ) (hΔ : 48 * MarkC.C * 2 ^ 70 ≤ Δ) {p : Fin 4 → ℕ}
    (hco : CutOdd Δ G part p) (hce : CutEven Δ G part p) :
    CutEven Δ (JP G part lam Δ f) (partP G part lam Δ f) (pP G part lam Δ p) := by
  have hC1 : 1 ≤ MarkC.C := MarkC.hC
  intro S' I' hcp hpar a
  show 2 * dS (JP G part lam Δ f) S' a ≤ ec (JP G part lam Δ f) S'
  have hMQ : ∀ q ∈ Mof f S' I', Ql G part lam Δ q := fun q hq => (mem_filter.1 hq).2.1
  have hge := ec_ge_leaves hlam hcp
  -- a moved vertex makes the cut large
  have hbig : (Mof f S' I').Nonempty → 3 * Δ ≤ 4 * ec (JP G part lam Δ f) S' := by
    intro hne
    have := leaves_M_one (f := f) hf hlab4 hMQ hne
    omega
  rcases a with v | l
  · by_cases hvQ : v ∈ Qs G lam Δ
    · -- an exceptional vertex: toggle it and use CutOdd
      set T' := if (Sum.inl v : VS G part lam Δ f) ∈ S' then S'.erase (Sum.inl v) else insert (Sum.inl v) S'
      have hnone : partP G part lam Δ f (Sum.inl v) = none := by simp [partP, hvQ]
      have hcpT : ∀ b r, partP G part lam Δ f b = some r → (b ∈ T' ↔ r ∈ I') := by
        intro b r hb
        have hbv : b ≠ Sum.inl v := by rintro rfl; rw [hnone] at hb; exact absurd hb (by simp)
        simp only [T']
        split_ifs <;> simp [hbv, hcp b r hb]
      have hparT : ({b | b ∈ T' ∧ partP G part lam Δ f b = none}.ncard + ∑ r ∈ I', pP G part lam Δ p r) % 2 = 1 := by
        have e1 : {b | b ∈ T' ∧ partP G part lam Δ f b = none}.ncard =
            (T'.filter fun b => partP G part lam Δ f b = none).card := by
          rw [← card_filter_eq_ncard]; congr 1; ext; simp
        have e2 : {b | b ∈ S' ∧ partP G part lam Δ f b = none}.ncard =
            (S'.filter fun b => partP G part lam Δ f b = none).card := by
          rw [← card_filter_eq_ncard]; congr 1; ext; simp
        rw [e1]; rw [e2] at hpar
        simp only [T']
        split_ifs with hm
        · rw [filter_erase, card_erase_of_mem (mem_filter.2 ⟨hm, hnone⟩)]
          have : 0 < (S'.filter fun b => partP G part lam Δ f b = none).card :=
            card_pos.2 ⟨_, mem_filter.2 ⟨hm, hnone⟩⟩
          omega
        · rw [filter_insert, if_pos hnone, card_insert_of_notMem (fun h => hm (mem_filter.1 h).1)]
          omega
      have hodd := cutOdd_JP hf hlam hU hlab4 hco hce T' I' hcpT hparT
      change Δ ≤ ec (JP G part lam Δ f) T' at hodd
      have hTm : ∀ b, b ∈ T' ↔ (b ∈ S' ↔ b ≠ Sum.inl v) := by
        intro b
        simp only [T']
        split_ifs with hm
        · rw [mem_erase]
          by_cases hb : b = Sum.inl v
          · subst hb; simp [hm]
          · simp [hb]
        · rw [mem_insert]
          by_cases hb : b = Sum.inl v
          · subst hb; simp [hm]
          · simp [hb]
      have ht := ec_toggle' (K := JP G part lam Δ f) S' T' (Sum.inl v) hTm
      rw [deg_jp_Q hvQ, deg_js_Q hf hU hvQ] at ht
      omega
    · rcases (Mof f S' I').eq_empty_or_nonempty with hM0 | hne
      · rw [par_eq hlam hcp p, hM0, card_empty, add_zero] at hpar
        have hc := hce _ _ (compat_S (f := f) hlam hcp) hpar v
        change 2 * dS G (Sof f S' I') v ≤ ec G (Sof f S' I') at hc
        have h1 := dS_S2_nQ (f := f) hlam hcp hvQ
        rw [S'_eq_S2 hlam hcp hM0, ec_S2 hlam hcp]
        omega
      · have h1 := hbig hne
        have h2 := dS_le_deg (K := JP G part lam Δ f) S' (Sum.inl v)
        have h3 : 2 ^ 35 * (JP G part lam Δ f).degree (Sum.inl v) ≤ Δ := by
          have := hyp4_JP (G := G) (part := part) (lam := lam) (f := f) hΔ (Sum.inl v)
            (by simp only [partP, if_neg hvQ]; exact Option.some_ne_none _)
          have h' : (2 : ℝ) ^ 35 * ((JP G part lam Δ f).degree (Sum.inl v) : ℝ) ≤ Δ := by
            rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at this; linarith
          exact_mod_cast h'
        omega
  · -- a leaf
    have h2 := dS_le_deg (K := JP G part lam Δ f) S' (Sum.inr l)
    rw [deg_jp_inr] at h2
    by_cases h0 : dS (JP G part lam Δ f) S' (Sum.inr l) = 0
    · omega
    · -- the leaf crosses, so its owner moved
      have hcross : ∃ b, (JP G part lam Δ f).Adj (Sum.inr l) b ∧ ((Sum.inr l : VS G part lam Δ f) ∈ S' ↔ b ∉ S') := by
        by_contra hno
        push Not at hno
        apply h0
        unfold dS
        rw [Set.ncard_eq_zero]
        ext b; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hb, hc⟩
        exact (hno b hb).elim (fun h => by tauto) (fun h => by tauto)
      obtain ⟨b, hb, hbc⟩ := hcross
      rcases b with q | l'
      · have hq : l.1.1 = q := hb
        have hql : Ql G part lam Δ q := hq ▸ ⟨lf_Q l, lf_lab l⟩
        have hr : (Sum.inr l : VS G part lam Δ f) ∈ S' ↔ grp G lam Δ l.1.1 ∈ I' := hcp (Sum.inr l) _ rfl
        have hqM : q ∈ Mof f S' I' := by
          simp only [Mof, mem_filter, mem_univ, true_and]
          refine ⟨hql, ?_⟩
          rw [hq] at hr
          tauto
        have := hbig ⟨q, hqM⟩
        have : 100 ≤ Δ := by omega
        omega
      · exact absurd hb id

end CutMain

section Post

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {part : V → Option (Fin 4)} {lam : V → Fin 4} {Δ : ℕ} {f : V → V → Fin Δ}

/-- a dropped edge -/
def Dr (G : SimpleGraph V) (lam : V → Fin 4) (Δ : ℕ) (x y : V) : Prop :=
  G.Adj x y ∧ x ∉ Qs G lam Δ ∧ y ∉ Qs G lam Δ ∧ grp G lam Δ x = grp G lam Δ y

lemma Dr_symm {x y : V} (h : Dr G lam Δ x y) : Dr G lam Δ y x :=
  ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.symm⟩

/-- the extra edges of a phase: dropped edges with a property `P` -/
def Ex (G : SimpleGraph V) (part : V → Option (Fin 4)) (lam : V → Fin 4) (Δ : ℕ)
    (f : V → V → Fin Δ) (P : V → V → Prop) (hP : ∀ x y, P x y → P y x) :
    SimpleGraph (VS G part lam Δ f) where
  Adj a b := ∃ x y, a = Sum.inl x ∧ b = Sum.inl y ∧ Dr G lam Δ x y ∧ P x y
  symm := ⟨fun a b ⟨x, y, ha, hb, hd, hp⟩ => ⟨y, x, hb, ha, Dr_symm hd, hP x y hp⟩⟩
  loopless := ⟨fun a ⟨x, y, ha, hb, hd, _⟩ => by
    rw [ha] at hb; exact hd.1.ne (Sum.inl.inj hb)⟩

/-- phase 1: the `U`–`U` edges -/
def P1 (part : V → Option (Fin 4)) (x y : V) : Prop := part x = none ∧ part y = none
/-- phase 2: the edges without a pendant end -/
def P2 (G : SimpleGraph V) (x y : V) : Prop := G.degree x ≠ 1 ∧ G.degree y ≠ 1

def J1 (G : SimpleGraph V) (part : V → Option (Fin 4)) (lam : V → Fin 4) (Δ : ℕ)
    (f : V → V → Fin Δ) : SimpleGraph (VS G part lam Δ f) :=
  JP G part lam Δ f ⊔ Ex G part lam Δ f (P1 part) (fun _ _ h => ⟨h.2, h.1⟩)

def J2 (G : SimpleGraph V) (part : V → Option (Fin 4)) (lam : V → Fin 4) (Δ : ℕ)
    (f : V → V → Fin Δ) : SimpleGraph (VS G part lam Δ f) :=
  J1 G part lam Δ f ⊔ Ex G part lam Δ f (P2 G) (fun _ _ h => ⟨h.2, h.1⟩)

lemma ex_le {P : V → V → Prop} {hP : ∀ x y, P x y → P y x} :
    Ex G part lam Δ f P hP ≤ JS G part lam Δ f := by
  rintro a b ⟨x, y, rfl, rfl, hd, -⟩; exact hd.1

lemma J2_le : J2 G part lam Δ f ≤ JS G part lam Δ f :=
  sup_le (sup_le jp_le ex_le) ex_le

lemma closed_ex {P : V → V → Prop} {hP : ∀ x y, P x y → P y x} (r : Fin 4) :
    ∀ a b, (Ex G part lam Δ f P hP).Adj a b →
      (partP G part lam Δ f a = some r ↔ partP G part lam Δ f b = some r) := by
  rintro a b ⟨x, y, rfl, rfl, hd, -⟩
  simp only [partP, if_neg hd.2.1, if_neg hd.2.2.1, hd.2.2.2]

/-- the greedy extension with the parity of the groups -/
lemma greedy_step {J J' : SimpleGraph (VS G part lam Δ f)} (hle : J ≤ J') {g : VS G part lam Δ f → VS G part lam Δ f → Fin Δ}
    (hg : Col J g)
    (hdeg : ∀ u v, J'.Adj u v → ¬ J.Adj u v → {w | J'.Adj u w}.ncard + {w | J'.Adj v w}.ncard ≤ Δ + 1)
    (hcl : ∀ r a b, J'.Adj a b → ¬ J.Adj a b →
      (partP G part lam Δ f a = some r ↔ partP G part lam Δ f b = some r)) :
    ∃ g', Col J' g' ∧ ∀ c r, cnt J' g' c (fun a => partP G part lam Δ f a = some r) % 2 =
      cnt J g c (fun a => partP G part lam Δ f a = some r) % 2 := by
  obtain ⟨g', h1, -, -, h4⟩ := RepairD.greedy _ J J' g rfl hle hg hdeg
  exact ⟨g', h1, fun c r => h4 _ (hcl r) c⟩

lemma nbr_JS_nQ {x : V} (hx : x ∉ Qs G lam Δ) :
    {w | (JS G part lam Δ f).Adj (Sum.inl x) w} = Sum.inl '' {y | G.Adj x y} := by
  rw [js_nbr_inl]
  have : {l : LfT G part lam Δ f | l.1.1 = x} = ∅ := by
    ext l; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    intro h; exact hx (h ▸ lf_Q l)
  rw [this, Set.image_empty, Set.union_empty]

lemma nQ_of_deg1 (hΔ : 2 ^ 36 ≤ Δ) {y : V} (hy : G.degree y = 1) : y ∉ Qs G lam Δ := by
  intro hq
  have h1 := (mem_filter.1 hq).2
  have h2 : (crossN G lam Δ y).card ≤ G.degree y := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    apply card_le_card
    intro w hw; simp only [crossN, mem_filter, mem_univ, true_and] at hw
    exact (SimpleGraph.mem_neighborFinset _ _ _).2 hw.1
  rw [hy] at h2
  have : 2 ^ 36 * (crossN G lam Δ y).card ≤ 2 ^ 36 := by
    calc 2 ^ 36 * (crossN G lam Δ y).card ≤ 2 ^ 36 * 1 := Nat.mul_le_mul_left _ h2
      _ = 2 ^ 36 := by ring
  omega

end Post

section Post2

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {part : V → Option (Fin 4)} {lam : V → Fin 4} {Δ : ℕ} {f : V → V → Fin Δ}

lemma jp_deg_nat (hΔ : 48 * MarkC.C * 2 ^ 70 ≤ Δ) {v : V} (hv : v ∉ Qs G lam Δ) :
    2 ^ 35 * (JP G part lam Δ f).degree (Sum.inl v) ≤ Δ := by
  have hC1 : 1 ≤ MarkC.C := MarkC.hC
  have h1 := deg_jp_nQ_le (part := part) (f := f) hv
  have h2 : ¬ Δ < 2 ^ 36 * (crossN G lam Δ v).card := by
    intro h; exact hv (mem_filter.2 ⟨mem_univ _, h⟩)
  have hQ := card_Qs (G := G) (lam := lam) (Δ := Δ) (by omega)
  have : 2 ^ 36 * (JP G part lam Δ f).degree (Sum.inl v) ≤ 2 ^ 36 * (12 * MarkC.C * 2 ^ 36) + Δ := by
    calc 2 ^ 36 * (JP G part lam Δ f).degree (Sum.inl v)
        ≤ 2 ^ 36 * ((Qs G lam Δ).card + (crossN G lam Δ v).card) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ 36 * (Qs G lam Δ).card + 2 ^ 36 * (crossN G lam Δ v).card := by ring
      _ ≤ 2 ^ 36 * (12 * MarkC.C * 2 ^ 36) + Δ := by
        have := Nat.mul_le_mul_left (2 ^ 36) hQ
        omega
  norm_num at this hΔ ⊢
  omega

lemma not_kept_of_Dr {x y : V} (h : Dr G lam Δ x y) : ¬ Kept G lam Δ x y := by
  simp only [Kept, not_or, not_not]; exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

lemma Dr_of_not_kept {x y : V} (hxy : G.Adj x y) (h : ¬ Kept G lam Δ x y) : Dr G lam Δ x y := by
  simp only [Kept, not_or, not_not] at h; exact ⟨hxy, h.1, h.2.1, h.2.2⟩

/-- **Post-repair**: a merged-good colouring of `J'` extends to the original graph -/
theorem post_repair (hf : Col G f) (hlam : ∀ v l, part v = some l → lam v = l)
    (hU : ∀ u, part u = none → G.degree u = Δ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (hlab4 : ∀ v, part v ≠ none → 4 * G.degree v ≤ Δ)
    (hUc : 4 * (univ.filter fun u => part u = none).card ≤ Δ)
    (hpend : ∀ u, part u = none → ∀ y, part y ≠ none →
      G.degree y ≤ (univ.filter fun w => G.Adj u w ∧ part w = some (lam u) ∧ G.degree w = 1).card)
    (hΔ : 48 * MarkC.C * 2 ^ 70 ≤ Δ) {p : Fin 4 → ℕ} {g'' : VS G part lam Δ f → VS G part lam Δ f → Fin Δ}
    (hg : Col (JP G part lam Δ f) g'')
    (hgood : ∀ c, Good (JP G part lam Δ f) (partP G part lam Δ f) (pP G part lam Δ p) g'' c) :
    ∃ g : V → V → Fin Δ, Col G g ∧ MergedGood G part (MkC G lam Δ) p g := by
  have hC1 : 1 ≤ MarkC.C := MarkC.hC
  have hΔ36 : 2 ^ 36 ≤ Δ := by norm_num at hΔ ⊢; omega
  -- phase 1
  obtain ⟨g1, hg1, hp1⟩ := greedy_step (J := JP G part lam Δ f) (J' := J1 G part lam Δ f) le_sup_left hg
    (by
      rintro a b hab hnab
      rcases hab with hab | ⟨x, y, rfl, rfl, hd, hu⟩
      · exact absurd hab hnab
      have hb : ∀ z, z ∉ Qs G lam Δ → {w | (J1 G part lam Δ f).Adj (Sum.inl z) w}.ncard ≤
          (JP G part lam Δ f).degree (Sum.inl z) + (univ.filter fun u => part u = none).card := by
        intro z hz
        have hsub : {w | (J1 G part lam Δ f).Adj (Sum.inl z) w} ⊆ {w | (JP G part lam Δ f).Adj (Sum.inl z) w} ∪
            Sum.inl '' ((univ.filter fun u => part u = none : Finset V) : Set V) := by
          rintro w (hw | ⟨x', y', hx', rfl, -, hP⟩)
          · left; exact hw
          · right; exact ⟨y', by simp [hP.2], rfl⟩
        refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ((Set.ncard_union_le _ _).trans ?_)
        rw [Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_coe_finset, deg_eq_ncard]
      have h1 := hb x hd.2.1
      have h2 := hb y hd.2.2.1
      have h3 := jp_deg_nat (part := part) (f := f) hΔ hd.2.1
      have h4 := jp_deg_nat (part := part) (f := f) hΔ hd.2.2.1
      omega)
    (fun r a b hab hnab => by
      rcases hab with hab | hab
      · exact absurd hab hnab
      · exact closed_ex r a b hab)
  -- phase 2
  obtain ⟨g2, hg2, hp2⟩ := greedy_step (J := J1 G part lam Δ f) (J' := J2 G part lam Δ f) le_sup_left hg1
    (by
      rintro a b hab hnab
      rcases hab with hab | ⟨x, y, rfl, rfl, hd, hP⟩
      · exact absurd hab hnab
      have hnU : ¬ (part x = none ∧ part y = none) := by
        intro h; exact hnab (Or.inr ⟨x, y, rfl, rfl, hd, h⟩)
      -- the neighbours of `inl z` in `J2` avoid the pendant edges
      have hsub : ∀ z, z ∉ Qs G lam Δ → {w | (J2 G part lam Δ f).Adj (Sum.inl z) w} ⊆
          Sum.inl '' {y | G.Adj z y ∧ ¬ (Dr G lam Δ z y ∧ G.degree y = 1)} := by
        intro z hz w hw
        have hwS : w ∈ {w | (JS G part lam Δ f).Adj (Sum.inl z) w} := J2_le hw
        rw [nbr_JS_nQ hz] at hwS
        obtain ⟨y', hy', rfl⟩ := hwS
        refine ⟨y', ⟨hy', fun ⟨hd', hdeg1⟩ => ?_⟩, rfl⟩
        rcases hw with (hw | ⟨x'', y'', hx'', hy'', hd'', hP''⟩) | ⟨x'', y'', hx'', hy'', hd'', hP''⟩
        · exact not_kept_of_Dr hd' hw.2
        · have : y'' = y' := (Sum.inl.inj hy'').symm
          subst this
          have := hU y'' hP''.2
          omega
        · have : y'' = y' := (Sum.inl.inj hy'').symm
          subst this
          exact hP''.2 hdeg1
      have hcard : ∀ z, z ∉ Qs G lam Δ → {w | (J2 G part lam Δ f).Adj (Sum.inl z) w}.ncard ≤ G.degree z := by
        intro z hz
        refine (Set.ncard_le_ncard (hsub z hz) (Set.toFinite _)).trans ?_
        rw [Set.ncard_image_of_injective _ Sum.inl_injective, deg_eq_ncard]
        exact Set.ncard_le_ncard (fun w hw => hw.1) (Set.toFinite _)
      have hcardU : ∀ z, z ∉ Qs G lam Δ → part z = none →
          {w | (J2 G part lam Δ f).Adj (Sum.inl z) w}.ncard +
            (univ.filter fun w => G.Adj z w ∧ part w = some (lam z) ∧ G.degree w = 1).card ≤ Δ := by
        intro z hz hu
        set Pd := univ.filter fun w => G.Adj z w ∧ part w = some (lam z) ∧ G.degree w = 1
        have hsplit : {y | G.Adj z y ∧ ¬ (Dr G lam Δ z y ∧ G.degree y = 1)} ∪ (Pd : Set V) ⊆
            {y | G.Adj z y} := by
          rintro y (hy | hy)
          · exact hy.1
          · simp only [Pd, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hy; exact hy.1
        have hdisj : Disjoint {y | G.Adj z y ∧ ¬ (Dr G lam Δ z y ∧ G.degree y = 1)} (Pd : Set V) := by
          rw [Set.disjoint_left]
          rintro y ⟨hy1, hy2⟩ hy
          simp only [Pd, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hy
          apply hy2
          refine ⟨⟨hy1, hz, nQ_of_deg1 hΔ36 hy.2.2, ?_⟩, hy.2.2⟩
          simp only [grp, hlam y _ hy.2.1]
        have h1 := Set.ncard_le_ncard hsplit (Set.toFinite _)
        rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), Set.ncard_coe_finset,
          ← deg_eq_ncard, hU z hu] at h1
        have h2 := Set.ncard_le_ncard (hsub z hz) (Set.toFinite _)
        rw [Set.ncard_image_of_injective _ Sum.inl_injective] at h2
        omega
      have hx := hd.2.1
      have hy := hd.2.2.1
      by_cases hux : part x = none
      · have hly : part y ≠ none := fun h => hnU ⟨hux, h⟩
        have := hcardU x hx hux
        have := hcard y hy
        have := hpend x hux y hly
        omega
      · by_cases huy : part y = none
        · have := hcardU y hy huy
          have := hcard x hx
          have := hpend y huy x hux
          omega
        · have := hcard x hx
          have := hcard y hy
          have := hlab4 x hux
          have := hlab4 y huy
          omega)
    (fun r a b hab hnab => by
      rcases hab with hab | hab
      · exact absurd hab hnab
      · exact closed_ex r a b hab)
  -- phase 3
  obtain ⟨g3, hg3, hp3⟩ := greedy_step (J := J2 G part lam Δ f) (J' := JS G part lam Δ f) J2_le hg2
    (by
      rintro a b hab hnab
      rcases a with x | l <;> rcases b with y | l'
      · have hnk : ¬ Kept G lam Δ x y := fun hk => hnab (Or.inl (Or.inl ⟨hab, hk⟩))
        have hd := Dr_of_not_kept (G := G) (lam := lam) (Δ := Δ) (show G.Adj x y from hab) hnk
        have hp2 : ¬ P2 G x y := fun h => hnab (Or.inr ⟨x, y, rfl, rfl, hd, h⟩)
        have e1 : {w | (JS G part lam Δ f).Adj (Sum.inl x) w}.ncard = G.degree x := by
          rw [nbr_JS_nQ hd.2.1, Set.ncard_image_of_injective _ Sum.inl_injective, deg_eq_ncard]
        have e2 : {w | (JS G part lam Δ f).Adj (Sum.inl y) w}.ncard = G.degree y := by
          rw [nbr_JS_nQ hd.2.2.1, Set.ncard_image_of_injective _ Sum.inl_injective, deg_eq_ncard]
        rw [e1, e2]
        simp only [P2, not_and_or, not_not] at hp2
        have := hdeg x
        have := hdeg y
        omega
      · exact absurd (Or.inl (Or.inl hab)) hnab
      · exact absurd (Or.inl (Or.inl hab)) hnab
      · exact absurd hab id)
    (fun r a b hab hnab => by
      rcases a with x | l <;> rcases b with y | l'
      · have hnk : ¬ Kept G lam Δ x y := fun hk => hnab (Or.inl (Or.inl ⟨hab, hk⟩))
        have hd := Dr_of_not_kept (G := G) (lam := lam) (Δ := Δ) (show G.Adj x y from hab) hnk
        simp only [partP, if_neg hd.2.1, if_neg hd.2.2.1, hd.2.2.2]
      · exact absurd (Or.inl (Or.inl hab)) hnab
      · exact absurd (Or.inl (Or.inl hab)) hnab
      · exact absurd hab id)
  -- the merged parity
  refine ⟨rst g3, rst_col hg3, fun c r => ?_⟩
  have hc := cong hf hlam hU hg3 c r
  rw [hp3, hp2, hp1] at hc
  have hgd := (hgood c).2 r
  have hsum := sum_add_distrib (s := univ.filter (fun i => RepairD.rep (MkC G lam Δ) i = r))
    (f := fun i => cnt G (rst g3) c (fun v => part v = some i)) (g := p)
  rw [hsum]
  unfold pP at hgd
  change (cnt (JP G part lam Δ f) g'' c (fun a => partP G part lam Δ f a = some r) +
    ((∑ i ∈ univ.filter (fun i => RepairD.rep (MkC G lam Δ) i = r), p i) +
      (univ.filter fun v => Chg G part lam Δ v ∧ grp G lam Δ v = r).card)) % 2 = 0 at hgd
  omega

end Post2

section Main

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {part : V → Option (Fin 4)} {lam : V → Fin 4} {Δ : ℕ}

/-- **The merged repair.** -/
theorem merge_main (hR : RepairD.R2r4) (hlam : ∀ v l, part v = some l → lam v = l)
    (hU : ∀ u, part u = none → G.degree u = Δ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (hlab4 : ∀ v, part v ≠ none → 4 * G.degree v ≤ Δ)
    (hUc : 4 * (univ.filter fun u => part u = none).card ≤ Δ)
    (hpend : ∀ u, part u = none → ∀ y, part y ≠ none →
      G.degree y ≤ (univ.filter fun w => G.Adj u w ∧ part w = some (lam u) ∧ G.degree w = 1).card)
    (hΔ : 48 * MarkC.C * 2 ^ 70 ≤ Δ) {p : Fin 4 → ℕ}
    (h6 : ∀ i, (∑ v, if part v = some i then G.degree v else 0) % 2 = Δ * p i % 2)
    (hco : CutOdd Δ G part p) (hce : CutEven Δ G part p) (hnear : Near Δ G part p) :
    ∃ g : V → V → Fin Δ, Col G g ∧ MergedGood G part (MkC G lam Δ) p g := by
  have hC1 : 1 ≤ MarkC.C := MarkC.hC
  obtain ⟨f, hf, hbad⟩ := hnear
  obtain ⟨hcolP, hbadP⟩ := near_JP (lam := lam) hf hlam hU hbad
  have h51 : 2 ^ 51 ≤ Δ := by norm_num at hΔ ⊢; omega
  obtain ⟨g'', hg'', hgood⟩ := hR Δ h51 (VS G part lam Δ f) (JP G part lam Δ f) (partP G part lam Δ f)
    (pP G part lam Δ p) hyp1_JP (hyp2_JP hf hU) (hyp3_JP hΔ) (hyp4_JP hΔ) (hyp5_JP hΔ hdeg hf hU)
    (hyp6_JP hf hlam hU h6) ⟨fS f, hcolP, hbadP⟩ (cutOdd_JP hf hlam hU hlab4 hco hce)
    (cutEven_JP hf hlam hU hlab4 hΔ hco hce)
  exact post_repair hf hlam hU hdeg hlab4 hUc hpend hΔ hg'' hgood

end Main

end

end OverfullExplicit.Leaves.RepairA.MrgC
