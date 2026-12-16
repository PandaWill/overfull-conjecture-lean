import OverfullExplicit.Partition.PartE

/-!
# The direct partition

From the critical graph, with
`U₀ = {d < (1 - θ)Δ}` removed at once:

* **one cell**: the whole cover (minus `U₀`) is tested at `τ₁Δ²` with shores `Δ/4`;
* if a cut `S` with `cut(S) < τ₁Δ²` exists, put `A = S ∩ σS`, `B = S̄ ∩ σS̄`. The P2 refinement
  along `S` and its pruning are computed; if `A` and `B` both keep survivors, the cheaper of `A`,
  `B` is **isolated** (a σ-invariant split charging `cut(A') ≤ cut(S)` split pairs, by
  submodularity, i.e. `τ₁Δ²/2` original edges), giving **two invariant cells**, tested at `τ₂Δ²`;
  a failing test is followed by one P2 split, giving **three cells** with the automatic cut;
* otherwise the P2 refinement itself is kept: the **exchanged pair** `C`, `σC` (each `≤ n < 3Δ`) and
  at most one further cell, all with the automatic cut (here it is simply the branch `OutE … τP τ₁ uP`).

After every refinement the vertices of split degree `> ρΔ` are pruned (`prune`); the bookkeeping is
`InvA`. The four branches are exported as `OutE` (`partitionE`).
-/

namespace OverfullExplicit.Partition
namespace EPart

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset SparsePartition

variable {V : Type*} [Fintype V] [DecidableEq V]

section Helpers

variable {H : SimpleGraph V} [DecidableRel H.Adj] {I : Type*} [DecidableEq I] {c : V × Bool → I}

theorem stab_const : Stab (fun _ : V × Bool => ()) := fun _ _ _ => rfl

theorem Z2_const (R : Finset V) : Z2 H (fun _ : V × Bool => ()) R = 0 := by
  unfold Z2 sZ
  apply sum_eq_zero
  intro w _
  rw [card_eq_zero, filter_eq_empty_iff]
  intro v _ h
  exact h.2.2 rfl

/-- survivors remain in a large enough set of survivors after a prune step -/
theorem exists_surv {R R' : Finset V} (S : Finset (V × Bool))
    (hS : ∀ z ∈ S, z.1 ∉ R) (hcard : 2 * ((R' \ R).card : ℝ) < S.card) : ∃ z ∈ S, z.1 ∉ R' := by
  by_contra hcon
  push Not at hcon
  have hsub : S ⊆ (R' \ R) ×ˢ (univ : Finset Bool) := by
    intro z hz
    rw [mem_product, mem_sdiff]
    exact ⟨⟨hcon z hz, hS z hz⟩, mem_univ _⟩
  have := card_le_card hsub
  rw [card_product, card_univ, Fintype.card_bool] at this
  have : (S.card : ℝ) ≤ ((R' \ R).card : ℝ) * 2 := by exact_mod_cast this
  linarith

/-- a coarser labelling (on survivors) has smaller split degrees -/
theorem sZ_coarse {J : Type*} [DecidableEq J] {c' : V × Bool → J} (R : Finset V)
    (hco : ∀ x y : V × Bool, x.1 ∉ R → y.1 ∉ R → c' x = c' y → c x = c y) (w : V) (hw : w ∉ R) :
    sZ H c R w ≤ sZ H c' R w := by
  unfold sZ
  apply card_le_card
  intro v hv
  simp only [mem_filter, mem_univ, true_and] at hv ⊢
  exact ⟨hv.1, hv.2.1, fun h => hv.2.2 (hco _ _ hw hv.1 h)⟩

theorem prune_coarse {J : Type*} [DecidableEq J] {c' : V × Bool → J} (R : Finset V) (a : ℝ)
    (hco : ∀ x y : V × Bool, x.1 ∉ R → y.1 ∉ R → c' x = c' y → c x = c y) :
    prune H c R a ⊆ prune H c' R a := by
  intro w hw
  rw [prune_eq, mem_union] at hw ⊢
  rcases hw with h | h
  · exact Or.inl h
  · right
    obtain ⟨-, h1, h2⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨mem_univ _, h1, lt_of_lt_of_le h2 ?_⟩
    exact_mod_cast sZ_coarse (H := H) R hco w h1

/-- survivors' internal degree at a state -/
theorem idegS_state (hst : Stab c) {U0 R : Finset V} (hUR : U0 ⊆ R) {a Δ θ : ℝ}
    (hsurv : ∀ w, w ∉ R → (sZ H c R w : ℝ) ≤ a)
    (hdU0 : ∀ w, w ∉ U0 → (1 - θ) * Δ ≤ (H.degree w : ℝ)) (z : V × Bool) (hz : z.1 ∉ R) :
    (1 - θ) * Δ - R.card - a ≤ (idegS H c R z : ℝ) := by
  have h1 := idegS_ge (H := H) hst R z.1 z.2
  have h2 := hsurv z.1 hz
  have h3 := hdU0 z.1 (fun h => hz (hUR h))
  have : (z.1, z.2) = z := rfl
  rw [this] at h1
  linarith

/-- a cell disjoint from its flip has at most `n` cover vertices -/
theorem card_cell_le_flip (R : Finset V) (i : I)
    (h : ∀ z ∈ cellS c R i, flipE V z ∉ cellS c R i) :
    ((cellS c R i).card : ℝ) ≤ Fintype.card V := by
  have hdisj : Disjoint (cellS c R i) ((cellS c R i).image (flipE V)) := by
    rw [disjoint_left]
    intro z hz hz'
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz'
    exact h y hy hz
  have h1 := card_le_univ ((cellS c R i) ∪ (cellS c R i).image (flipE V))
  rw [card_union_of_disjoint hdisj, card_image_of_injective _ (flipE V).injective,
    Fintype.card_prod, Fintype.card_bool] at h1
  have : ((cellS c R i).card : ℝ) + (cellS c R i).card ≤ (Fintype.card V : ℝ) * 2 := by
    exact_mod_cast h1
  linarith

/-- a cell next to two other cells with survivors has at most `2n - 4δ` cover vertices -/
theorem card_cell_le_two (R : Finset V) {i j k : I} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {δ : ℝ} (hδ : 0 < δ) (hdeg : ∀ z : V × Bool, z.1 ∉ R → δ ≤ (idegS H c R z : ℝ))
    {zj zk : V × Bool} (hzj : zj ∈ cellS c R j) (hzk : zk ∈ cellS c R k) :
    ((cellS c R i).card : ℝ) ≤ 2 * Fintype.card V - 4 * δ := by
  have hd : ∀ l, ∀ z ∈ cellS c R l, δ ≤ (idegS H c R z : ℝ) :=
    fun l z hz => hdeg z (mem_cellS.mp hz).1
  have hj := two_delta_le_card (H := H) R j hδ (hd j) hzj
  have hk := two_delta_le_card (H := H) R k hδ (hd k) hzk
  have disj : ∀ l l' : I, l ≠ l' → Disjoint (cellS c R l) (cellS c R l') := by
    intro l l' hl
    rw [disjoint_left]
    intro z h h'
    exact hl ((mem_cellS.mp h).2.symm.trans (mem_cellS.mp h').2)
  have hu := card_le_univ (cellS c R i ∪ cellS c R j ∪ cellS c R k)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨disj i k hik, disj j k hjk⟩),
    card_union_of_disjoint (disj i j hij), Fintype.card_prod, Fintype.card_bool] at hu
  have : ((cellS c R i).card : ℝ) + (cellS c R j).card + (cellS c R k).card ≤
      (Fintype.card V : ℝ) * 2 := by exact_mod_cast hu
  linarith

/-- concavity on an interval: `s(δ - s/2) ≥ T` at both ends gives it inside -/
theorem concave_quad {s lo hi δ T : ℝ} (hs1 : lo ≤ s) (hs2 : s ≤ hi)
    (hlo : T ≤ lo * δ - lo ^ 2 / 2) (hhi : T ≤ hi * δ - hi ^ 2 / 2) : T ≤ s * δ - s ^ 2 / 2 := by
  rcases eq_or_lt_of_le (hs1.trans hs2) with h | h
  · have : s = lo := le_antisymm (h ▸ hs2) hs1
    rw [this]; exact hlo
  · have key : (hi - lo) * (s * δ - s ^ 2 / 2) = (hi - s) * (lo * δ - lo ^ 2 / 2) +
        (s - lo) * (hi * δ - hi ^ 2 / 2) + (s - lo) * (hi - s) * (hi - lo) / 2 := by ring
    have t1 := mul_le_mul_of_nonneg_left hlo (by linarith : (0:ℝ) ≤ hi - s)
    have t2 := mul_le_mul_of_nonneg_left hhi (by linarith : (0:ℝ) ≤ s - lo)
    have t3 : 0 ≤ (s - lo) * (hi - s) * (hi - lo) / 2 := by
      have := mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ s - lo) (by linarith : (0:ℝ) ≤ hi - s))
        (by linarith : (0:ℝ) ≤ hi - lo)
      linarith
    have : (hi - lo) * T ≤ (hi - lo) * (s * δ - s ^ 2 / 2) := by rw [key]; linarith
    exact le_of_mul_le_mul_left this (by linarith)

/-- **The automatic balance**: a cell whose survivors have internal degree `≥ δ` and with at most
`Wm` cover vertices is balanced at shores `b` and cut `T`, when `s(δ - s/2) ≥ T` at `s = b` and
`s = Wm/2`. -/
theorem balB_auto (R : Finset V) (i : I) {δ b Wm T : ℝ}
    (hdeg : ∀ z ∈ cellS c R i, δ ≤ (idegS H c R z : ℝ)) (hW : ((cellS c R i).card : ℝ) ≤ Wm)
    (hlo : T ≤ b * δ - b ^ 2 / 2) (hhi : T ≤ Wm / 2 * δ - (Wm / 2) ^ 2 / 2) :
    BalB H (cellS c R i) b T := by
  intro X hX h1 h2
  set W := cellS c R i
  have hsum : (X.card : ℝ) + (W \ X).card = W.card := by
    rw [card_sdiff_of_subset hX]
    have := card_le_card hX
    push_cast [this]; ring
  by_cases hle : (X.card : ℝ) ≤ (W \ X).card
  · have hc := auto_cut (H := H) R i hdeg X hX
    have hq := concave_quad (s := (X.card : ℝ)) h1 (by linarith) hlo hhi
    linarith
  · have hY : W \ X ⊆ W := sdiff_subset
    have hc := auto_cut (H := H) R i hdeg (W \ X) hY
    have e : W \ (W \ X) = X := Finset.sdiff_sdiff_eq_self hX
    rw [e, ← cutC_comm] at hc
    have hq := concave_quad (s := ((W \ X).card : ℝ)) h2 (by linarith) hlo hhi
    linarith

/-- cuts as double sums over a common ground set `W` -/
theorem cutC_sum {W X Y : Finset (V × Bool)} (hX : X ⊆ W) (hY : Y ⊆ W) :
    (cutC H X Y : ℝ) = ∑ p ∈ W, ∑ q ∈ W,
      if (cover H).Adj p q ∧ p ∈ X ∧ q ∈ Y then (1 : ℝ) else 0 := by
  unfold cutC
  have e : (X ×ˢ Y).filter (fun pq => (cover H).Adj pq.1 pq.2) =
      (W ×ˢ W).filter (fun pq => (cover H).Adj pq.1 pq.2 ∧ pq.1 ∈ X ∧ pq.2 ∈ Y) := by
    ext pq
    simp only [mem_filter, mem_product]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨hX h1, hY h2⟩, h3, h1, h2⟩
    · rintro ⟨-, h3, h1, h2⟩; exact ⟨⟨h1, h2⟩, h3⟩
  rw [e, card_filter, sum_product]
  push_cast
  rfl

theorem sum_flip {W : Finset (V × Bool)} (hW : ∀ z, flipE V z ∈ W ↔ z ∈ W) (f : V × Bool → ℝ) :
    ∑ p ∈ W, f (flipE V p) = ∑ p ∈ W, f p :=
  sum_nbij' (flipE V) (flipE V) (fun a ha => (hW a).mpr ha) (fun a ha => (hW a).mpr ha)
    (fun a _ => flipE_flipE a) (fun a _ => flipE_flipE a) (fun _ _ => rfl)

/-- **Submodularity**: with `A = S ∩ σS` and `B = W ∖ (S ∪ σS)` in a
σ-invariant cell `W`, `cut(A) + cut(B) ≤ 2 cut(S)`. -/
theorem cut_submod {W S : Finset (V × Bool)} (hW : ∀ z, flipE V z ∈ W ↔ z ∈ W) (hS : S ⊆ W) :
    (cutC H (S.filter fun z => flipE V z ∈ S) (W \ S.filter fun z => flipE V z ∈ S) : ℝ) +
      cutC H (W.filter fun z => z ∉ S ∧ flipE V z ∉ S) (W \ W.filter fun z => z ∉ S ∧ flipE V z ∉ S) ≤
      2 * cutC H S (W \ S) := by
  set A := S.filter fun z => flipE V z ∈ S with hA
  set B := W.filter fun z => z ∉ S ∧ flipE V z ∉ S with hB
  have hAW : A ⊆ W := (filter_subset _ _).trans hS
  have hBW : B ⊆ W := filter_subset _ _
  rw [cutC_comm (H := H) B]
  rw [cutC_sum hAW sdiff_subset, cutC_sum sdiff_subset hBW, cutC_sum hS sdiff_subset]
  -- the flipped copy of `cut(S)`
  have hflip : (∑ p ∈ W, ∑ q ∈ W, if (cover H).Adj p q ∧ p ∈ S ∧ q ∈ W \ S then (1 : ℝ) else 0) =
      ∑ p ∈ W, ∑ q ∈ W, if (cover H).Adj p q ∧ flipE V p ∈ S ∧ flipE V q ∈ W \ S then (1 : ℝ) else 0 := by
    rw [← sum_flip hW]
    apply sum_congr rfl; intro p _
    rw [← sum_flip hW]
    apply sum_congr rfl; intro q _
    simp only [(cover_flip_adj H p q).symm]
  rw [two_mul]
  nth_rewrite 2 [hflip]
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum; intro p hp
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum; intro q hq
  have hpW : flipE V p ∈ W := (hW p).mpr hp
  have hqW : flipE V q ∈ W := (hW q).mpr hq
  have mA : ∀ z, z ∈ A ↔ z ∈ S ∧ flipE V z ∈ S := fun z => by rw [hA, mem_filter]
  have mB : ∀ z, z ∈ W → (z ∈ B ↔ z ∉ S ∧ flipE V z ∉ S) := fun z hz => by
    rw [hB, mem_filter]; tauto
  have mWA : q ∈ W \ A ↔ ¬ (q ∈ S ∧ flipE V q ∈ S) := by rw [mem_sdiff, mA]; tauto
  have mWB : p ∈ W \ B ↔ ¬ (p ∉ S ∧ flipE V p ∉ S) := by rw [mem_sdiff, mB p hp]; tauto
  have mWS : q ∈ W \ S ↔ q ∉ S := by rw [mem_sdiff]; exact and_iff_right hq
  have mWS' : flipE V q ∈ W \ S ↔ flipE V q ∉ S := by rw [mem_sdiff]; exact and_iff_right hqW
  simp only [mA, mWA, mWB, mB q hq, mWS, mWS']
  by_cases ha : (cover H).Adj p q <;> by_cases s1 : p ∈ S <;> by_cases s2 : flipE V p ∈ S <;>
    by_cases t1 : q ∈ S <;> by_cases t2 : flipE V q ∈ S <;>
    simp only [ha, s1, s2, t1, t2, true_and, and_true, false_and, and_false, not_true, not_false_eq_true,
      if_true, if_false, and_self, not_and, imp_false] <;> norm_num

end Helpers

section Out

variable (H : SimpleGraph V) [DecidableRel H.Adj]

/-- **What the direct partition hands to the repair and the palette** (one branch): `U = {part = none}`
contains `U₀ = {d < (1-θ)Δ}` and has `|U| ≤ (x₀ + u)Δ`; parted vertices have labelled degree
`≥ Δ - ((θ + σ)Δ + |U|)` (`σ = 0` on the one-cell branch, else `σ = ρ`, the pruning level); the deficiency is `≤ 2∑(Δ - d) + (1 - 2ρ)|U|Δ + (2ρx₀ + 2m)Δ²` (the
sharp count, `m` the split edges in units `Δ²`); the shore cut is `≥ τΔ²` for
shores `≥ Δ/4`. -/
structure OutE (part : V → Option (Fin 5)) (bip : Fin 5 → Bool) (side : V → Bool)
    (Δ θ σ ρ x0 τ m u : ℝ) : Prop where
  low : ∀ v, (H.degree v : ℝ) < (1 - θ) * Δ → part v = none
  hU : (({v | part v = none} : Set V).ncard : ℝ) ≤ (x0 + u) * Δ
  hne : ∃ v, part v ≠ none
  hdeg : ∀ v, part v ≠ none →
    Δ - ((θ + σ) * Δ + (({v | part v = none} : Set V).ncard : ℝ)) ≤ ∑ w, Amat H part bip side v w
  hdef : (∑ v ∈ univ.filter (fun v => part v ≠ none), (Δ - ∑ w, Amat H part bip side v w)) +
      ∑ v, (Δ - (H.degree v : ℝ)) ≤
    2 * ∑ v, (Δ - (H.degree v : ℝ)) + (1 - 2 * ρ) * (({v | part v = none} : Set V).ncard : ℝ) * Δ +
      (2 * ρ * x0 + 2 * m) * Δ ^ 2
  hcut : ∀ (i : Fin 5) (X : Finset (V × Bool)),
    X ⊆ univ.filter (fun p => part p.1 = some i ∧ (bip i = true → p.2 = side p.1)) →
    Δ / 4 ≤ X.card →
    Δ / 4 ≤ ((univ.filter (fun p => part p.1 = some i ∧ (bip i = true → p.2 = side p.1))) \ X).card →
    τ * Δ ^ 2 ≤ ((X ×ˢ ((univ.filter (fun p => part p.1 = some i ∧
      (bip i = true → p.2 = side p.1))) \ X)).filter
      (fun pq => H.Adj pq.1.1 pq.2.1 ∧ pq.1.2 ≠ pq.2.2)).card
  /-- the survivor-charged deficiency: `hdef` with `2∑(Δ - d)` over the parted
  vertices only -/
  hdefS : (∑ v ∈ univ.filter (fun v => part v ≠ none), (Δ - ∑ w, Amat H part bip side v w)) +
      ∑ v, (Δ - (H.degree v : ℝ)) ≤
    2 * ∑ v ∈ univ.filter (fun v => part v ≠ none), (Δ - (H.degree v : ℝ)) +
      (1 - 2 * ρ) * (({v | part v = none} : Set V).ncard : ℝ) * Δ + (2 * ρ * x0 + 2 * m) * Δ ^ 2

variable {H} {I : Type*} [DecidableEq I] {c : V × Bool → I}

/-- the low-degree set `U₀ = {d < (1-θ)Δ}` -/
noncomputable def lowSet (H : SimpleGraph V) [DecidableRel H.Adj] (θ Δ : ℝ) : Finset V :=
  univ.filter fun v => (H.degree v : ℝ) < (1 - θ) * Δ

theorem not_lowSet {θ Δ : ℝ} {v : V} (hv : v ∉ lowSet H θ Δ) : (1 - θ) * Δ ≤ (H.degree v : ℝ) := by
  simp only [lowSet, mem_filter, mem_univ, true_and, not_lt] at hv; exact hv

/-- **A final state gives the branch output.** -/
theorem out_of_state (hst : Stab c) {R : Finset V} {Δ θ σ ρ x0 τ m u M2 Sg : ℝ}
    (hΔ : (H.maxDegree : ℝ) = Δ) (hΔ0 : 0 < Δ) (hρ : 0 ≤ ρ) (hσ0 : 0 ≤ σ) (hσρ : σ ≤ ρ)
    (hn : (Fintype.card V : ℝ) < 3 * Δ)
    (hU0 : ((lowSet H θ Δ).card : ℝ) ≤ x0 * Δ)
    (hI : InvA H (lowSet H θ Δ) (ρ * Δ) c R M2 Sg)
    (hsurv : ∀ w, w ∉ R → (sZ H c R w : ℝ) ≤ σ * Δ)
    (hY : ((R \ lowSet H θ Δ).card : ℝ) ≤ u * Δ) (hM : M2 ≤ 2 * m * Δ ^ 2)
    (hsmall : θ + ρ + x0 + u ≤ 1 / 2) (hu1 : x0 + u < 1)
    (hcut : ∀ i, BalB H (cellS c R i) (Δ / 4) (τ * Δ ^ 2))
    (L : Finset I) (hL : ∀ l ∈ L, ∃ z : V × Bool, z.1 ∉ R ∧ c z = l) :
    ∃ part bip side, OutE H part bip side Δ θ σ ρ x0 τ m u ∧ L.card ≤ wcount part bip := by
  set U0 := lowSet H θ Δ with hU0def
  have hR : (R.card : ℝ) ≤ (x0 + u) * Δ := by
    have h1 : R.card = (R \ U0).card + U0.card := by
      rw [card_sdiff_of_subset hI.sub]
      have := card_le_card hI.sub
      omega
    have : (R.card : ℝ) = (R \ U0).card + U0.card := by exact_mod_cast h1
    linarith
  have hne : Nonempty V := by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    have : H.maxDegree = 0 := by simp [SimpleGraph.maxDegree]
    rw [this] at hΔ; simp at hΔ; linarith
  have hΔn : Δ < Fintype.card V := by
    rw [← hΔ]; exact_mod_cast H.maxDegree_lt_card_verts
  have hRn : (R.card : ℝ) < Fintype.card V := by linarith [mul_le_mul_of_nonneg_right hu1.le hΔ0.le]
  have hbig : (Fintype.card V : ℝ) / 6 < (1 - θ) * Δ - R.card - σ * Δ := by linarith [mul_le_mul_of_nonneg_right hσρ hΔ0.le, mul_le_mul_of_nonneg_right hsmall hΔ0.le]
  obtain ⟨part, bip, side, h1, h2, h3, h4S, h5, h6⟩ := export_partS (H := H) hst (U0 := U0) (θ := θ)
    hI hsurv (fun w hw => not_lowSet hw) hΔ hbig hRn (by positivity) hcut
  have hdegH : ∀ v, (H.degree v : ℝ) ≤ Δ := by
    intro v; rw [← hΔ]; exact_mod_cast H.degree_le_maxDegree v
  have hfilt : univ.filter (fun v => part v ≠ none) = univ.filter (fun v => v ∉ R) := by
    ext v; simp [h1]
  have hsplit : ∑ v, (Δ - (H.degree v : ℝ)) =
      ∑ v ∈ univ.filter (fun v => v ∉ R), (Δ - (H.degree v : ℝ)) +
      ∑ v ∈ univ.filter (fun v => ¬ (v ∉ R)), (Δ - (H.degree v : ℝ)) :=
    (sum_filter_add_sum_filter_not univ (fun v : V => v ∉ R) _).symm
  have hR0 : 0 ≤ ∑ v ∈ univ.filter (fun v => ¬ (v ∉ R)), (Δ - (H.degree v : ℝ)) :=
    sum_nonneg fun v _ => by linarith [hdegH v]
  have h4 : (∑ v ∈ univ.filter (fun v => part v ≠ none), (Δ - ∑ w, Amat H part bip side v w)) +
      ∑ v, (Δ - (H.degree v : ℝ)) ≤
      2 * ∑ v, (Δ - (H.degree v : ℝ)) + R.card * Δ + M2 - 2 * (ρ * Δ) * (R \ U0).card := by
    linarith
  have hUn : (({v | part v = none} : Set V).ncard : ℝ) = R.card := by
    have : ({v | part v = none} : Set V) = ↑R := by ext v; simp [h1]
    rw [this, Set.ncard_coe_finset]
  refine ⟨part, bip, side, ⟨?_, ?_, h2, ?_, ?_, ?_, ?_⟩, h6 L hL⟩
  · intro v hv
    rw [h1]; apply hI.sub
    simp only [hU0def, lowSet, mem_filter, mem_univ, true_and]; exact hv
  · rw [hUn]; exact hR
  · intro v hv
    have := h3 v hv
    rw [hUn]; linarith
  · rw [hUn]
    have hRU : ((R \ U0).card : ℝ) = R.card - U0.card := by
      rw [card_sdiff_of_subset hI.sub]
      have := card_le_card hI.sub
      push_cast [this]; ring
    rw [hRU] at h4
    have hx := mul_le_mul_of_nonneg_left hU0 (by positivity : (0 : ℝ) ≤ 2 * ρ * Δ)
    linarith
  · intro i X hX hX1 hX2
    exact h5 i X hX hX1 hX2
  · rw [hUn, hfilt]
    have hRU : ((R \ U0).card : ℝ) = R.card - U0.card := by
      rw [card_sdiff_of_subset hI.sub]
      have := card_le_card hI.sub
      push_cast [this]; ring
    rw [hRU] at h4S
    rw [hfilt] at h4S
    have hx := mul_le_mul_of_nonneg_left hU0 (by positivity : (0 : ℝ) ≤ 2 * ρ * Δ)
    linarith

/-- `out_of_state` with a guaranteed weighted cell count `k` (cut hypothesis last) -/
theorem out_of_state_k (L : Finset I) (hL : ∀ l ∈ L, ∃ z : V × Bool, z.1 ∉ R ∧ c z = l)
    {k : ℕ} (hk : k ≤ L.card) (hst : Stab c) {Δ θ σ ρ x0 τ m u M2 Sg : ℝ}
    (hΔ : (H.maxDegree : ℝ) = Δ) (hΔ0 : 0 < Δ) (hρ : 0 ≤ ρ) (hσ0 : 0 ≤ σ) (hσρ : σ ≤ ρ)
    (hn : (Fintype.card V : ℝ) < 3 * Δ)
    (hU0 : ((lowSet H θ Δ).card : ℝ) ≤ x0 * Δ)
    (hI : InvA H (lowSet H θ Δ) (ρ * Δ) c R M2 Sg)
    (hsurv : ∀ w, w ∉ R → (sZ H c R w : ℝ) ≤ σ * Δ)
    (hY : ((R \ lowSet H θ Δ).card : ℝ) ≤ u * Δ) (hM : M2 ≤ 2 * m * Δ ^ 2)
    (hsmall : θ + ρ + x0 + u ≤ 1 / 2) (hu1 : x0 + u < 1)
    (hcut : ∀ i, BalB H (cellS c R i) (Δ / 4) (τ * Δ ^ 2)) :
    ∃ part bip side, OutE H part bip side Δ θ σ ρ x0 τ m u ∧ k ≤ wcount part bip := by
  obtain ⟨p, b, s, h, hc⟩ := out_of_state hst hΔ hΔ0 hρ hσ0 hσρ hn hU0 hI hsurv hY hM hsmall hu1
    hcut L hL
  exact ⟨p, b, s, h, hk.trans hc⟩

end Out

section Main

variable {H : SimpleGraph V} [DecidableRel H.Adj] {I : Type*} [DecidableEq I] {c : V × Bool → I}

theorem card_R_le {U0 R : Finset V} (hUR : U0 ⊆ R) {x0 u Δ : ℝ} (hU0 : (U0.card : ℝ) ≤ x0 * Δ)
    (hY : ((R \ U0).card : ℝ) ≤ u * Δ) : (R.card : ℝ) ≤ (x0 + u) * Δ := by
  have h1 : R.card = (R \ U0).card + U0.card := by
    rw [card_sdiff_of_subset hUR]; have := card_le_card hUR; omega
  have : (R.card : ℝ) = (R \ U0).card + U0.card := by exact_mod_cast h1
  linarith

theorem card_sdiff_le_of {U0 R R' : Finset V} (h1 : U0 ⊆ R) : (R' \ R).card ≤ (R' \ U0).card :=
  card_le_card (sdiff_subset_sdiff (subset_refl _) h1)

/-- survivors' internal degree from the state bounds -/
theorem ideg_bound (hst : Stab c) {U0 R : Finset V} (hUR : U0 ⊆ R) {θ ρ x0 u Δ : ℝ}
    (hsurv : ∀ w, w ∉ R → (sZ H c R w : ℝ) ≤ ρ * Δ)
    (hdU0 : ∀ w, w ∉ U0 → (1 - θ) * Δ ≤ (H.degree w : ℝ))
    (hU0 : (U0.card : ℝ) ≤ x0 * Δ) (hY : ((R \ U0).card : ℝ) ≤ u * Δ) (z : V × Bool) (hz : z.1 ∉ R) :
    (1 - θ - ρ - x0 - u) * Δ ≤ (idegS H c R z : ℝ) := by
  have h1 := idegS_state (H := H) hst hUR hsurv hdU0 z hz
  have h2 := card_R_le hUR hU0 hY
  linarith

/-- three distinct labels: every label misses two of them -/
theorem two_others {J : Type*} {a b d : J} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) (j : J) :
    ∃ k l, (k = a ∨ k = b ∨ k = d) ∧ (l = a ∨ l = b ∨ l = d) ∧ k ≠ l ∧ j ≠ k ∧ j ≠ l := by
  by_cases hja : j = a
  · subst hja; exact ⟨b, d, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hbd, hab, had⟩
  · by_cases hjb : j = b
    · subst hjb; exact ⟨a, d, Or.inl rfl, Or.inr (Or.inr rfl), had, Ne.symm hab, hbd⟩
    · exact ⟨a, b, Or.inl rfl, Or.inr (Or.inl rfl), hab, hja, hjb⟩

/-- The numeric conditions of the direct partition's first stage (`stage_one`), in units of `Δ`: the one-cell
branch, the exchanged pair at `τP`, `uP`, and the isolation of a σ-invariant cell at `τ₁/2`, `u₂`;
`u₃` only bounds `u₂`, `uP` and the shore. -/
structure EConOne (θ ρ x0 τ1 τP u2 uP u3 : ℝ) : Prop where
  θ0 : 0 ≤ θ
  ρ0 : 0 < ρ
  x00 : 0 ≤ x0
  τ10 : 0 < τ1
  u20 : 0 ≤ u2
  uP0 : 0 ≤ uP
  u2le : u2 ≤ u3
  uPle : uP ≤ u3
  q2 : τ1 < ρ ^ 2
  qP : 2 * τ1 < ρ ^ 2
  r2 : τ1 / 2 < ρ * u2 - u2 ^ 2 / 2
  rP : τ1 < ρ * uP - uP ^ 2 / 2
  small : θ + ρ + x0 + u3 ≤ 1 / 2
  shore : 8 * u3 < 1
  dP : 3 / 4 ≤ 1 - θ - ρ - x0 - uP
  cP1 : τP ≤ 1 / 4 * (1 - θ - ρ - x0 - uP) - (1 / 4) ^ 2 / 2
  cP2 : τP ≤ 3 / 2 * (1 - θ - ρ - x0 - uP) - (3 / 2) ^ 2 / 2

/-- The numeric conditions of the direct partition, in units of `Δ` (`δP`, `δ3` are the survivors'
minimum degrees on the exchanged-pair and the three-cell branches). -/
structure ECon (θ ρ x0 τ1 τ2 τP τ3 u2 uP u3 : ℝ) : Prop where
  θ0 : 0 ≤ θ
  ρ0 : 0 < ρ
  x00 : 0 ≤ x0
  τ10 : 0 < τ1
  τ20 : 0 < τ2
  u20 : 0 ≤ u2
  uP0 : 0 ≤ uP
  u2le : u2 ≤ u3
  uPle : uP ≤ u3
  q2 : τ1 < ρ ^ 2
  qP : 2 * τ1 < ρ ^ 2
  q3 : 2 * (τ1 / 2 + τ2) < ρ ^ 2
  r2 : τ1 / 2 < ρ * u2 - u2 ^ 2 / 2
  rP : τ1 < ρ * uP - uP ^ 2 / 2
  r3 : τ1 / 2 + τ2 < ρ * u3 - u3 ^ 2 / 2
  small : θ + ρ + x0 + u3 ≤ 1 / 2
  shore : 8 * u3 < 1
  dP : 3 / 4 ≤ 1 - θ - ρ - x0 - uP
  cP1 : τP ≤ 1 / 4 * (1 - θ - ρ - x0 - uP) - (1 / 4) ^ 2 / 2
  cP2 : τP ≤ 3 / 2 * (1 - θ - ρ - x0 - uP) - (3 / 2) ^ 2 / 2
  c31 : τ3 ≤ 1 / 4 * (1 - θ - ρ - x0 - u3) - (1 / 4) ^ 2 / 2
  c32 : τ3 ≤ (3 - 2 * (1 - θ - ρ - x0 - u3)) * (1 - θ - ρ - x0 - u3) -
    (3 - 2 * (1 - θ - ρ - x0 - u3)) ^ 2 / 2

/-- the first-stage fields of `ECon` -/
theorem ECon.one {θ ρ x0 τ1 τ2 τP τ3 u2 uP u3 : ℝ} (hc : ECon θ ρ x0 τ1 τ2 τP τ3 u2 uP u3) :
    EConOne θ ρ x0 τ1 τP u2 uP u3 :=
  ⟨hc.θ0, hc.ρ0, hc.x00, hc.τ10, hc.u20, hc.uP0, hc.u2le, hc.uPle, hc.q2, hc.qP, hc.r2, hc.rP,
    hc.small, hc.shore, hc.dP, hc.cP1, hc.cP2⟩

/-- the automatic balance in units of `Δ` -/
theorem balB_auto_units (R : Finset V) (i : I) {Δ δ w T : ℝ} (hΔ : 0 < Δ)
    (hdeg : ∀ z ∈ cellS c R i, δ * Δ ≤ (idegS H c R z : ℝ)) (hW : ((cellS c R i).card : ℝ) ≤ w * Δ)
    (hlo : T ≤ 1 / 4 * δ - (1 / 4) ^ 2 / 2) (hhi : T ≤ w / 2 * δ - (w / 2) ^ 2 / 2) :
    BalB H (cellS c R i) (Δ / 4) (T * Δ ^ 2) := by
  apply balB_auto (H := H) R i hdeg hW
  · have := mul_le_mul_of_nonneg_right hlo (by positivity : (0:ℝ) ≤ Δ ^ 2)
    linarith
  · have := mul_le_mul_of_nonneg_right hhi (by positivity : (0:ℝ) ≤ Δ ^ 2)
    linarith

set_option maxHeartbeats 1000000 in
/-- **the direct partition, first stage**: the one-cell branch, the exchanged pair, or the state after
the isolation of a σ-invariant cell (two cells with survivors, split edges `≤ τ₁Δ²/2`, pruned
`≤ u₂Δ`). -/
theorem stage_one {θ ρ x0 τ1 τP u2 uP u3 : ℝ} (hc : EConOne θ ρ x0 τ1 τP u2 uP u3)
    (hΔ0 : 0 < H.maxDegree) (hn : (Fintype.card V : ℝ) < 3 * H.maxDegree)
    (hU0 : ((lowSet H θ H.maxDegree).card : ℝ) ≤ x0 * H.maxDegree) :
    (∃ part bip side, OutE H part bip side H.maxDegree θ 0 ρ x0 τ1 0 0) ∨
    (∃ part bip side, OutE H part bip side H.maxDegree θ ρ ρ x0 τP τ1 uP ∧ 2 ≤ wcount part bip) ∨
    ∃ (c1 : V × Bool → Unit × Bool × Bool) (R1 : Finset V) (M2 Sg : ℝ) (zA zB : V × Bool),
      Stab c1 ∧ InvA H (lowSet H θ H.maxDegree) (ρ * H.maxDegree) c1 R1 M2 Sg ∧
      (∀ w, w ∉ R1 → (sZ H c1 R1 w : ℝ) ≤ ρ * H.maxDegree) ∧
      ((R1 \ lowSet H θ H.maxDegree).card : ℝ) ≤ u2 * H.maxDegree ∧
      M2 ≤ 2 * (τ1 / 2) * (H.maxDegree : ℝ) ^ 2 ∧
      zA.1 ∉ R1 ∧ zB.1 ∉ R1 ∧ c1 zA ≠ c1 zB ∧ (∀ z, c1 z = c1 zA ∨ c1 z = c1 zB) ∧
      (∀ z, c1 (flipE V z) = c1 z) := by
  classical
  set Δ : ℝ := (H.maxDegree : ℝ) with hΔdef
  have hΔ : (H.maxDegree : ℝ) = Δ := rfl
  have hΔp : 0 < Δ := by rw [hΔdef]; exact_mod_cast hΔ0
  set U0 := lowSet H θ Δ with hU0def
  have hdU0 : ∀ w, w ∉ U0 → (1 - θ) * Δ ≤ (H.degree w : ℝ) := fun w hw => not_lowSet hw
  have hρ := hc.ρ0
  set a := ρ * Δ with ha
  have ha0 : 0 ≤ a := by positivity
  -- stage 0
  let c0 : V × Bool → Unit := fun _ => ()
  have hst0 : Stab c0 := stab_const
  have hI0 : InvA H U0 a c0 U0 0 0 := by
    refine ⟨subset_refl _, by simp, ?_, ?_⟩
    · rw [Z2_const]; simp
    · rw [Z2_const]; simp
  have hsurv0 : ∀ w, w ∉ U0 → (sZ H c0 U0 w : ℝ) ≤ a := by
    intro w _
    have : sZ H c0 U0 w = 0 := by
      unfold sZ; rw [card_eq_zero, filter_eq_empty_iff]; intro v _ h; exact h.2.2 rfl
    rw [this]; simpa using ha0
  set W0 := cellS c0 U0 () with hW0
  have hW0m : ∀ z, z ∈ W0 ↔ z.1 ∉ U0 := fun z => by rw [hW0, mem_cellS]; simp
  have hW0f : ∀ z, flipE V z ∈ W0 ↔ z ∈ W0 := fun z => by rw [hW0m, hW0m]; simp
  have hsm := hc.small
  have hx0 := hc.x00
  have hθ := hc.θ0
  have hu2 := hc.u20
  have huP := hc.uP0
  have hu3 : 0 ≤ u3 := hu2.trans hc.u2le
  have hu1 : x0 + u3 < 1 := by linarith
  by_cases hB0 : BalB H W0 (Δ / 4) (τ1 * Δ ^ 2)
  · -- one cell
    left
    have hsurv00 : ∀ w, w ∉ U0 → (sZ H c0 U0 w : ℝ) ≤ 0 * Δ := by
      intro w _
      have : sZ H c0 U0 w = 0 := by
        unfold sZ; rw [card_eq_zero, filter_eq_empty_iff]; intro v _ h; exact h.2.2 rfl
      rw [this]; simp
    refine (fun h => by obtain ⟨p, b, s, h, -⟩ := h; exact ⟨p, b, s, h⟩)
      (out_of_state_k (c := c0) (σ := 0) (m := 0) (τ := τ1) (k := 0) ∅ (fun l hl => absurd hl (Finset.notMem_empty l))
        (Nat.zero_le _) hst0 hΔ hΔp hρ.le le_rfl hρ.le hn hU0 hI0 hsurv00 (u := 0)
      (by rw [hU0def, Finset.sdiff_self]; simp) (by simp) (by linarith) (by linarith) ?_)
    intro i
    have : i = () := rfl
    rw [this]; exact hB0
  right
  -- a sparse cut `S` of the cover
  obtain ⟨S, hS, hS1, hS2, hS3⟩ : ∃ S ⊆ W0, Δ / 4 ≤ (S.card : ℝ) ∧ Δ / 4 ≤ ((W0 \ S).card : ℝ) ∧
      (cutC H S (W0 \ S) : ℝ) < τ1 * Δ ^ 2 := by
    unfold BalB at hB0; push Not at hB0; exact hB0
  -- the P2 refinement along `S`, pruned
  set cP := refineS c0 S with hcP
  have hstP : Stab cP := stab_refineS hst0 S
  have nP := (new_refineS_le (H := H) hst0 U0 () S hS).1
  have hIP' := hI0.refine (K := ((newSet H c0 cP U0).card : ℝ)) (Z2_le_new (H := H) (c := c0) cP U0)
  set RP := prune H cP U0 a with hRP
  have hIP := hIP'.prune hstP
  have hsurvP : ∀ w, w ∉ RP → (sZ H cP RP w : ℝ) ≤ a := fun w hw => sZ_prune_le U0 a w hw
  have hMP : 0 + ((newSet H c0 cP U0).card : ℝ) ≤ 2 * τ1 * Δ ^ 2 := by linarith
  have hYP : ((RP \ U0).card : ℝ) ≤ uP * Δ := by
    obtain ⟨r1, r2⟩ := hIP.root_ineq
    exact root_le_abs (M := (0 + ((newSet H c0 cP U0).card : ℝ)) / 2) hΔp hρ hc.τ10 hc.qP hc.rP
      (by linarith [hMP])
      (by linarith [r1, show ρ * Δ * ((RP \ U0).card : ℝ) = a * ((RP \ U0).card : ℝ) from rfl])
      (by linarith [r2, show ρ * Δ * ((RP \ U0).card : ℝ) = a * ((RP \ U0).card : ℝ) from rfl])
  have hY3P : ((RP \ U0).card : ℝ) ≤ u3 * Δ := hYP.trans (by linarith [mul_le_mul_of_nonneg_right hc.uPle hΔp.le])
  -- survivors of `S` and of `W0 ∖ S` after pruning
  have hsh : 2 * ((RP \ U0).card : ℝ) < Δ / 4 := by linarith [mul_lt_mul_of_pos_right hc.shore hΔp]
  obtain ⟨x, hxS, hxR⟩ := exists_surv (R := U0) (R' := RP) S
    (fun z hz => (hW0m z).mp (hS hz)) (by linarith)
  obtain ⟨y, hyS, hyR⟩ := exists_surv (R := U0) (R' := RP) (W0 \ S)
    (fun z hz => (hW0m z).mp (mem_sdiff.mp hz).1) (by linarith)
  set A := S.filter fun z => flipE V z ∈ S with hA
  set B := W0.filter fun z => z ∉ S ∧ flipE V z ∉ S with hB
  by_cases hAB : (∃ z ∈ A, z.1 ∉ RP) ∧ (∃ z ∈ B, z.1 ∉ RP)
  · -- isolation of the cheaper of `A`, `B`
    obtain ⟨⟨zA, hzA, hzAR⟩, ⟨zB, hzB, hzBR⟩⟩ := hAB
    have hsub := cut_submod (H := H) hW0f hS
    have hAW : A ⊆ W0 := (filter_subset _ _).trans hS
    have hBW : B ⊆ W0 := filter_subset _ _
    have mA : ∀ z, z ∈ A ↔ z ∈ S ∧ flipE V z ∈ S := fun z => by rw [hA, mem_filter]
    have mB : ∀ z, z ∈ B ↔ z ∈ W0 ∧ z ∉ S ∧ flipE V z ∉ S := fun z => by rw [hB, mem_filter]
    have hAinv : ∀ z, flipE V z ∈ A ↔ z ∈ A := by
      intro z; rw [mA, mA, flipE_flipE]; tauto
    have hBinv : ∀ z, flipE V z ∈ B ↔ z ∈ B := by
      intro z; rw [mB, mB, flipE_flipE, hW0f]; tauto
    have hzAS : zA ∈ S := ((mA zA).mp hzA).1
    have hzBS : zB ∉ S := ((mB zB).mp hzB).2.1
    obtain ⟨A', hA'W, hA'inv, hA'cut, hsep, hdet⟩ : ∃ A' : Finset (V × Bool), A' ⊆ W0 ∧
        (∀ z, flipE V z ∈ A' ↔ z ∈ A') ∧ (cutC H A' (W0 \ A') : ℝ) ≤ cutC H S (W0 \ S) ∧
        ((zA ∈ A' ∧ zB ∉ A') ∨ (zA ∉ A' ∧ zB ∈ A')) ∧
        (∀ p q : V × Bool, p ∈ W0 → q ∈ W0 → (p ∈ S ↔ q ∈ S) → (flipE V p ∈ S ↔ flipE V q ∈ S) →
          (p ∈ A' ↔ q ∈ A')) := by
      by_cases hcmp : cutC H A (W0 \ A) ≤ cutC H B (W0 \ B)
      · refine ⟨A, hAW, hAinv, ?_, Or.inl ⟨hzA, fun h => hzBS ((mA zB).mp h).1⟩, ?_⟩
        · have : (cutC H A (W0 \ A) : ℝ) ≤ cutC H B (W0 \ B) := by exact_mod_cast hcmp
          linarith
        · intro p q _ _ h1 h2; rw [mA, mA, h1, h2]
      · refine ⟨B, hBW, hBinv, ?_, Or.inr ⟨fun h => ((mB zA).mp h).2.1 hzAS, hzB⟩, ?_⟩
        · have : (cutC H B (W0 \ B) : ℝ) ≤ cutC H A (W0 \ A) := by
            push Not at hcmp; exact_mod_cast hcmp.le
          linarith
        · intro p q hp hq h1 h2; rw [mB, mB, h1, h2]; tauto
    -- the two invariant cells
    set c1 := refineS c0 A' with hc1
    have hst1 : Stab c1 := stab_refineS hst0 A'
    have n1 := (new_refineS_le (H := H) hst0 U0 () A' hA'W).2 hA'inv
    have hI1' := hI0.refine (K := ((newSet H c0 c1 U0).card : ℝ)) (Z2_le_new (H := H) (c := c0) c1 U0)
    set R1 := prune H c1 U0 a with hR1
    have hI1 := hI1'.prune hst1
    have hsurv1 : ∀ w, w ∉ R1 → (sZ H c1 R1 w : ℝ) ≤ a := fun w hw => sZ_prune_le U0 a w hw
    have hM1 : 0 + ((newSet H c0 c1 U0).card : ℝ) ≤ 2 * (τ1 / 2) * Δ ^ 2 := by linarith
    have hY1 : ((R1 \ U0).card : ℝ) ≤ u2 * Δ := by
      obtain ⟨r1, r2⟩ := hI1.root_ineq
      exact root_le_abs (M := (0 + ((newSet H c0 c1 U0).card : ℝ)) / 2) hΔp hρ (by linarith [hc.τ10])
        (by linarith [hc.q2]) hc.r2 (by linarith [hM1])
        (by linarith [r1, show ρ * Δ * ((R1 \ U0).card : ℝ) = a * ((R1 \ U0).card : ℝ) from rfl])
        (by linarith [r2, show ρ * Δ * ((R1 \ U0).card : ℝ) = a * ((R1 \ U0).card : ℝ) from rfl])
    -- `c1` is coarser than `cP` on survivors, so its pruned set is smaller
    have hco : ∀ p q : V × Bool, p.1 ∉ U0 → q.1 ∉ U0 → cP p = cP q → c1 p = c1 q := by
      intro p q hp hq h
      have hpW := (hW0m p).mpr hp
      have hqW := (hW0m q).mpr hq
      simp only [hcP, refineS, Prod.mk.injEq, decide_eq_decide] at h
      obtain ⟨-, h1, h2⟩ := h
      have e1 := hdet p q hpW hqW h1 h2
      show ((), decide (p ∈ A'), decide (flipE V p ∈ A')) = ((), decide (q ∈ A'), decide (flipE V q ∈ A'))
      simp only [hA'inv, Prod.mk.injEq, decide_eq_decide, true_and]
      exact ⟨e1, e1⟩
    have hR1P : R1 ⊆ RP := prune_coarse (H := H) U0 a hco
    have hzAR1 : zA.1 ∉ R1 := fun h => hzAR (hR1P h)
    have hzBR1 : zB.1 ∉ R1 := fun h => hzBR (hR1P h)
    have hlab1 : c1 zA ≠ c1 zB := by
      intro h
      have h' : ((), decide (zA ∈ A'), decide (flipE V zA ∈ A')) =
          ((), decide (zB ∈ A'), decide (flipE V zB ∈ A')) := h
      simp only [Prod.mk.injEq, decide_eq_decide] at h'
      rcases hsep with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2 (h'.2.1.mp h1)
      · exact h1 (h'.2.1.mpr h2)
    have hkey : ∀ z, c1 z = ((), decide (z ∈ A'), decide (z ∈ A')) := by
      intro z
      show ((), decide (z ∈ A'), decide (flipE V z ∈ A')) = _
      simp only [hA'inv]
    have htwo : ∀ z : V × Bool, c1 z = c1 zA ∨ c1 z = c1 zB := by
      intro z
      rw [hkey, hkey, hkey]
      rcases hsep with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> by_cases hz : z ∈ A' <;> simp [hz, h1, h2]
    have hflip : ∀ z, c1 (flipE V z) = c1 z := by
      intro z; rw [hkey, hkey]; simp only [hA'inv]
    exact Or.inr ⟨c1, R1, _, _, zA, zB, hst1, hI1, hsurv1, hY1, hM1, hzAR1, hzBR1, hlab1, htwo, hflip⟩
  · -- the exchanged pair
    left
    have lab : ∀ z, cP z = ((), decide (z ∈ S), decide (flipE V z ∈ S)) := fun z => rfl
    -- a survivor of `C = S ∩ σS̄`
    obtain ⟨xC, hxCR, hxCS, hxCf⟩ : ∃ z : V × Bool, z.1 ∉ RP ∧ z ∈ S ∧ flipE V z ∉ S := by
      rcases not_and_or.mp hAB with hnA | hnB
      · refine ⟨x, hxR, hxS, fun h => hnA ⟨x, mem_filter.mpr ⟨hxS, h⟩, hxR⟩⟩
      · have hyS' := mem_sdiff.mp hyS
        have hfy : flipE V y ∈ S := by
          by_contra h; exact hnB ⟨y, mem_filter.mpr ⟨hyS'.1, hyS'.2, h⟩, hyR⟩
        refine ⟨flipE V y, by simpa using hyR, hfy, ?_⟩
        rw [flipE_flipE]; exact hyS'.2
    set lC : Unit × Bool × Bool := ((), true, false) with hlC
    set lD : Unit × Bool × Bool := ((), false, true) with hlD
    have hxCl : cP xC = lC := by rw [lab, decide_eq_true hxCS, decide_eq_false hxCf]
    have hfxCl : cP (flipE V xC) = lD := by
      rw [lab, flipE_flipE, decide_eq_false hxCf, decide_eq_true hxCS]
    have hxCc : xC ∈ cellS cP RP lC := mem_cellS.mpr ⟨hxCR, hxCl⟩
    have hfxCc : flipE V xC ∈ cellS cP RP lD := mem_cellS.mpr ⟨by simpa using hxCR, hfxCl⟩
    have hdegP : ∀ z : V × Bool, z.1 ∉ RP → (1 - θ - ρ - x0 - uP) * Δ ≤ (idegS H cP RP z : ℝ) :=
      ideg_bound hstP hIP.sub hsurvP hdU0 hU0 hYP
    have hdP := hc.dP
    have hδP : 0 < (1 - θ - ρ - x0 - uP) * Δ := mul_pos (by linarith) hΔp
    have hCD : lC ≠ lD := by simp [hlC, hlD]
    refine out_of_state_k (c := cP) {lC, lD} (by
      intro l hl
      simp only [mem_insert, mem_singleton] at hl
      rcases hl with rfl | rfl
      · exact ⟨xC, hxCR, hxCl⟩
      · exact ⟨flipE V xC, by simpa using hxCR, hfxCl⟩) (by rw [card_pair hCD]) hstP hΔ hΔp hρ.le hρ.le le_rfl hn hU0 hIP hsurvP hYP hMP
      (by linarith [hc.uPle]) (by linarith [hc.uPle]) ?_
    intro j
    apply balB_auto_units (H := H) RP j (δ := 1 - θ - ρ - x0 - uP) (w := 3) hΔp
      (fun z hz => hdegP z (mem_cellS.mp hz).1) ?_ hc.cP1 (by have := hc.cP2; norm_num at this ⊢; linarith)
    by_cases hjC : j = lC
    · rw [hjC]
      have := card_cell_le_flip (c := cP) RP lC (by
        intro z hz hz'
        have h1 := (mem_cellS.mp hz).2
        have h2 := (mem_cellS.mp hz').2
        rw [lab, hlC] at h1
        rw [lab, flipE_flipE, hlC] at h2
        simp only [Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2
        exact h1.2.2 h2.2.1)
      linarith
    · by_cases hjD : j = lD
      · rw [hjD]
        have := card_cell_le_flip (c := cP) RP lD (by
          intro z hz hz'
          have h1 := (mem_cellS.mp hz).2
          have h2 := (mem_cellS.mp hz').2
          rw [lab, hlD] at h1
          rw [lab, flipE_flipE, hlD] at h2
          simp only [Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2
          exact h1.2.1 h2.2.2)
        linarith
      · have := card_cell_le_two (H := H) (c := cP) RP hjC hjD hCD hδP hdegP hxCc hfxCc
        linarith [mul_le_mul_of_nonneg_right hdP hΔp.le]

/-- a cell next to one other cell with survivors has at most `2n - 2δ` cover vertices -/
theorem card_cell_le_one (R : Finset V) {i j : I} (hij : i ≠ j)
    {δ : ℝ} (hδ : 0 < δ) (hdeg : ∀ z : V × Bool, z.1 ∉ R → δ ≤ (idegS H c R z : ℝ))
    {zj : V × Bool} (hzj : zj ∈ cellS c R j) :
    ((cellS c R i).card : ℝ) ≤ 2 * Fintype.card V - 2 * δ := by
  have hj := two_delta_le_card (H := H) R j hδ (fun z hz => hdeg z (mem_cellS.mp hz).1) hzj
  have hd : Disjoint (cellS c R i) (cellS c R j) := by
    rw [disjoint_left]
    intro z h h'
    exact hij ((mem_cellS.mp h).2.symm.trans (mem_cellS.mp h').2)
  have hu := card_le_univ (cellS c R i ∪ cellS c R j)
  rw [card_union_of_disjoint hd, Fintype.card_prod, Fintype.card_bool] at hu
  have : ((cellS c R i).card : ℝ) + (cellS c R j).card ≤ (Fintype.card V : ℝ) * 2 := by
    exact_mod_cast hu
  linarith

set_option maxHeartbeats 1000000 in
/-- **The dense second stage**: when `2n ≤ (w + 2δ₂)Δ` (`δ₂ = 1 - θ - ρ - x₀ - u₂`), both invariant
cells have at most `wΔ` cover vertices and get the automatic cut `τA`: no test, no third cell. -/
theorem two_auto {θ ρ x0 τ1 τ2 τP τ3 u2 uP u3 τA w : ℝ} (hc : ECon θ ρ x0 τ1 τ2 τP τ3 u2 uP u3)
    (hΔ0 : 0 < H.maxDegree) (hn : (Fintype.card V : ℝ) < 3 * H.maxDegree)
    (hU0 : ((lowSet H θ H.maxDegree).card : ℝ) ≤ x0 * H.maxDegree)
    (hdn : 2 * (Fintype.card V : ℝ) ≤ (w + 2 * (1 - θ - ρ - x0 - u2)) * H.maxDegree) (hw : 0 ≤ w)
    (hA1 : τA ≤ 1 / 4 * (1 - θ - ρ - x0 - u2) - (1 / 4) ^ 2 / 2)
    (hA2 : τA ≤ w / 2 * (1 - θ - ρ - x0 - u2) - (w / 2) ^ 2 / 2)
    {c1 : V × Bool → Unit × Bool × Bool} {R1 : Finset V} {M2 Sg : ℝ} {zA zB : V × Bool}
    (hst1 : Stab c1) (hI1 : InvA H (lowSet H θ H.maxDegree) (ρ * H.maxDegree) c1 R1 M2 Sg)
    (hsurv1 : ∀ w, w ∉ R1 → (sZ H c1 R1 w : ℝ) ≤ ρ * H.maxDegree)
    (hY1 : ((R1 \ lowSet H θ H.maxDegree).card : ℝ) ≤ u2 * H.maxDegree)
    (hM1 : M2 ≤ 2 * (τ1 / 2) * (H.maxDegree : ℝ) ^ 2)
    (hzAR1 : zA.1 ∉ R1) (hzBR1 : zB.1 ∉ R1) (hlab1 : c1 zA ≠ c1 zB)
    (htwo : ∀ z, c1 z = c1 zA ∨ c1 z = c1 zB) :
    ∃ part bip side, OutE H part bip side H.maxDegree θ ρ ρ x0 τA (τ1 / 2) u2 ∧ 2 ≤ wcount part bip := by
  classical
  set Δ : ℝ := (H.maxDegree : ℝ) with hΔdef
  have hΔ : (H.maxDegree : ℝ) = Δ := rfl
  have hΔp : 0 < Δ := by rw [hΔdef]; exact_mod_cast hΔ0
  set U0 := lowSet H θ Δ with hU0def
  have hdU0 : ∀ w, w ∉ U0 → (1 - θ) * Δ ≤ (H.degree w : ℝ) := fun w hw => not_lowSet hw
  have hρ := hc.ρ0
  have hsm := hc.small
  have hu2 := hc.u20
  have hu23 := hc.u2le
  have hθ := hc.θ0
  have hx0 := hc.x00
  set δ2 := 1 - θ - ρ - x0 - u2 with hδ2
  have hdn' : 2 * (Fintype.card V : ℝ) ≤ w * Δ + 2 * (δ2 * Δ) := by
    have := hdn; rw [add_mul] at this; linarith
  have hdeg1 : ∀ z : V × Bool, z.1 ∉ R1 → δ2 * Δ ≤ (idegS H c1 R1 z : ℝ) :=
    ideg_bound hst1 hI1.sub hsurv1 hdU0 hU0 hY1
  have hδp : 0 < δ2 * Δ := by
    have : (1 : ℝ) / 2 ≤ δ2 := by rw [hδ2]; linarith
    exact mul_pos (by linarith) hΔp
  refine out_of_state_k (c := c1) {c1 zA, c1 zB} (by
      intro l hl
      simp only [mem_insert, mem_singleton] at hl
      rcases hl with rfl | rfl
      · exact ⟨zA, hzAR1, rfl⟩
      · exact ⟨zB, hzBR1, rfl⟩) (by rw [card_pair hlab1]) hst1 hΔ hΔp hρ.le hρ.le le_rfl hn hU0 hI1
    hsurv1 hY1 hM1 (by linarith) (by linarith) ?_
  intro j
  apply balB_auto_units (H := H) R1 j (δ := δ2) (w := w) hΔp
    (fun z hz => hdeg1 z (mem_cellS.mp hz).1) ?_ hA1 hA2
  have hzAc : zA ∈ cellS c1 R1 (c1 zA) := mem_cellS.mpr ⟨hzAR1, rfl⟩
  have hzBc : zB ∈ cellS c1 R1 (c1 zB) := mem_cellS.mpr ⟨hzBR1, rfl⟩
  by_cases hjA : j = c1 zA
  · rw [hjA]
    have := card_cell_le_one (H := H) R1 hlab1 hδp hdeg1 hzBc
    linarith
  · by_cases hjB : j = c1 zB
    · rw [hjB]
      have := card_cell_le_one (H := H) R1 (Ne.symm hlab1) hδp hdeg1 hzAc
      linarith
    · have : cellS c1 R1 j = ∅ := by
        apply eq_empty_of_forall_notMem
        intro z hz
        rcases htwo z with h | h
        · exact hjA ((mem_cellS.mp hz).2.symm.trans h)
        · exact hjB ((mem_cellS.mp hz).2.symm.trans h)
      rw [this, card_empty, Nat.cast_zero]
      positivity

/-- **the direct partition, dense form** (`2n ≤ (w + 2δ₂)Δ`, e.g. the 1-factorization case
`n ≤ 2Δ + 2`): one cell at `τ₁`, two invariant cells with the automatic cut `τA`, or the exchanged
pair. -/
theorem partitionE_dense {θ ρ x0 τ1 τ2 τP τ3 u2 uP u3 τA w : ℝ}
    (hc : ECon θ ρ x0 τ1 τ2 τP τ3 u2 uP u3)
    (hΔ0 : 0 < H.maxDegree) (hn : (Fintype.card V : ℝ) < 3 * H.maxDegree)
    (hU0 : ((lowSet H θ H.maxDegree).card : ℝ) ≤ x0 * H.maxDegree)
    (hdn : 2 * (Fintype.card V : ℝ) ≤ (w + 2 * (1 - θ - ρ - x0 - u2)) * H.maxDegree) (hw : 0 ≤ w)
    (hA1 : τA ≤ 1 / 4 * (1 - θ - ρ - x0 - u2) - (1 / 4) ^ 2 / 2)
    (hA2 : τA ≤ w / 2 * (1 - θ - ρ - x0 - u2) - (w / 2) ^ 2 / 2) :
    (∃ part bip side, OutE H part bip side H.maxDegree θ 0 ρ x0 τ1 0 0) ∨
    (∃ part bip side, OutE H part bip side H.maxDegree θ ρ ρ x0 τA (τ1 / 2) u2 ∧ 2 ≤ wcount part bip) ∨
    (∃ part bip side, OutE H part bip side H.maxDegree θ ρ ρ x0 τP τ1 uP ∧ 2 ≤ wcount part bip) := by
  rcases stage_one hc.one hΔ0 hn hU0 with h | h |
    ⟨c1, R1, M2, Sg, zA, zB, hst1, hI1, hsurv1, hY1, hM1, hzA, hzB, hlab1, htwo, -⟩
  · exact Or.inl h
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl (two_auto hc hΔ0 hn hU0 hdn hw hA1 hA2 hst1 hI1 hsurv1 hY1 hM1 hzA hzB
      hlab1 htwo))

end Main

end EPart
end OverfullExplicit.Partition
