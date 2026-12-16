import OverfullExplicit.Partition.Partition

/-!
# The partition framework in `Δ²` units

A partition is a σ-stable labelling `c : V × Bool → I` of the double cover together with a
removed set `R ⊆ V` (the exceptional vertices: the low-degree set `U₀` and the pruned vertices).
Cells are the surviving parts `cellS c R i = {z | z.1 ∉ R, c z = i}`; shores are `≥ Δ/4`; cuts
are counted in cover edges (`cutC`).

* split degree `sZ c R w` (cross-cell edges at `w` among survivors), `Z2 = ∑ sZ` (twice the
  number of split edges), `e2 Y = 2 e(Y)`;
* the pruning invariant `InvA` (`ρΔ|R ∖ U₀| ≤ Σ`, `2Σ + Z2 ≤ M2 + e2(R ∖ U₀)`, `Σ + Z2 ≤ M2`),
  kept by a prune step (`prune`) and by a refinement step (`InvA.refine`);
* the root bound `root_bound` (smaller root of `ρy - y²/2 = m`, no square roots);
* the automatic cut `auto_cut` of a bipartite cell from its minimum degree;
* surviving cells have `≥ 2δ` cover vertices (`two_delta_le_card`);
* the export `export_part`: parts, bipartition data, the labelled degree, the deficiency in the
  sharp form `2∑(Δ-d) + |R|Δ + M2 - 2ρΔ|R ∖ U₀|`, and the shore cut.
-/

namespace OverfullExplicit.Partition
namespace EPart

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset SparsePartition

variable {V : Type*} [Fintype V] [DecidableEq V]

section Defs

variable (H : SimpleGraph V) [DecidableRel H.Adj] {I : Type*} [DecidableEq I]

/-- σ-stability of a cover labelling. -/
def Stab (c : V × Bool → I) : Prop := ∀ p q, c p = c q → c (flipE V p) = c (flipE V q)

/-- Split degree: neighbours `v ∉ R` of `w` with `c (w,0) ≠ c (v,1)`. -/
noncomputable def sZ (c : V × Bool → I) (R : Finset V) (w : V) : ℕ :=
  (univ.filter fun v => v ∉ R ∧ H.Adj w v ∧ c (w, false) ≠ c (v, true)).card

/-- Twice the number of split edges among survivors. -/
noncomputable def Z2 (c : V × Bool → I) (R : Finset V) : ℕ :=
  ∑ w ∈ univ.filter (fun w => w ∉ R), sZ H c R w

/-- `e2 Y = 2 e(Y)`. -/
noncomputable def e2 (Y : Finset V) : ℕ := ∑ w ∈ Y, (Y.filter (H.Adj w)).card

/-- The surviving part of the cell `i`. -/
def cellS (c : V × Bool → I) (R : Finset V) (i : I) : Finset (V × Bool) :=
  univ.filter fun z => z.1 ∉ R ∧ c z = i

/-- Cover edges from `X` to `Y`. -/
def cutC (X Y : Finset (V × Bool)) : ℕ :=
  ((X ×ˢ Y).filter fun pq => (cover H).Adj pq.1 pq.2).card

/-- `W` is balanced at shores `b` and cut `τ`. -/
def BalB (W : Finset (V × Bool)) (b τ : ℝ) : Prop :=
  ∀ X ⊆ W, b ≤ (X.card : ℝ) → b ≤ ((W \ X).card : ℝ) → τ ≤ (cutC H X (W \ X) : ℝ)

/-- Internal degree among survivors. -/
noncomputable def idegS (c : V × Bool → I) (R : Finset V) (z : V × Bool) : ℕ :=
  (univ.filter fun y : V × Bool => y.1 ∉ R ∧ (cover H).Adj z y ∧ c y = c z).card

/-- The prune step: remove the survivors of split degree `> a`. -/
noncomputable def prune (c : V × Bool → I) (R : Finset V) (a : ℝ) : Finset V :=
  R ∪ univ.filter fun w => w ∉ R ∧ a < (sZ H c R w : ℝ)

/-- Newly pruned vertices. -/
noncomputable def newP (c : V × Bool → I) (R : Finset V) (a : ℝ) : Finset V :=
  univ.filter fun w => w ∉ R ∧ a < (sZ H c R w : ℝ)

end Defs

section Basic

variable {H : SimpleGraph V} [DecidableRel H.Adj] {I : Type*} [DecidableEq I] {c : V × Bool → I}

theorem split_symm (hst : Stab c) {w v : V} : c (w, false) ≠ c (v, true) ↔ c (v, false) ≠ c (w, true) := by
  constructor
  · intro h h'
    apply h
    have := hst _ _ h'
    simpa [eq_comm] using this
  · intro h h'
    apply h
    have := hst _ _ h'
    simpa [eq_comm] using this

theorem prune_eq (R : Finset V) (a : ℝ) : prune H c R a = R ∪ newP H c R a := rfl

theorem sZ_anti (c : V × Bool → I) {R R' : Finset V} (h : R ⊆ R') (w : V) :
    sZ H c R' w ≤ sZ H c R w := by
  unfold sZ
  apply card_le_card
  intro v hv
  simp only [mem_filter, mem_univ, true_and] at hv ⊢
  exact ⟨fun h' => hv.1 (h h'), hv.2⟩

/-- after a prune step every survivor has split degree `≤ a` -/
theorem sZ_prune_le (R : Finset V) (a : ℝ) (w : V) (hw : w ∉ prune H c R a) :
    (sZ H c (prune H c R a) w : ℝ) ≤ a := by
  have hwR : w ∉ R := fun h => hw (mem_union_left _ h)
  have h1 : ¬ a < (sZ H c R w : ℝ) := fun h =>
    hw (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hwR, h⟩))
  have h2 : (sZ H c (prune H c R a) w : ℝ) ≤ sZ H c R w := by
    exact_mod_cast sZ_anti c subset_union_left w
  push Not at h1
  linarith

theorem e2_le_sq (Y : Finset V) : (e2 H Y : ℝ) ≤ (Y.card : ℝ) ^ 2 := by
  unfold e2
  have : ∑ w ∈ Y, (Y.filter (H.Adj w)).card ≤ ∑ _w ∈ Y, Y.card :=
    sum_le_sum fun w _ => card_filter_le _ _
  rw [sum_const, smul_eq_mul] at this
  have h : (∑ w ∈ Y, ((Y.filter (H.Adj w)).card : ℝ)) ≤ (Y.card : ℝ) * Y.card := by
    exact_mod_cast this
  push_cast
  nlinarith

/-- `e2` is superadditive on disjoint sets. -/
theorem e2_union {Y N : Finset V} (h : Disjoint Y N) : e2 H Y + e2 H N ≤ e2 H (Y ∪ N) := by
  unfold e2
  rw [sum_union h]
  apply add_le_add
  · apply sum_le_sum; intro w _; apply card_le_card; intro v hv
    simp only [mem_filter, mem_union] at hv ⊢; exact ⟨Or.inl hv.1, hv.2⟩
  · apply sum_le_sum; intro w _; apply card_le_card; intro v hv
    simp only [mem_filter, mem_union] at hv ⊢; exact ⟨Or.inr hv.1, hv.2⟩

theorem e2_mono {Y Y' : Finset V} (h : Y ⊆ Y') : e2 H Y ≤ e2 H Y' := by
  unfold e2
  calc ∑ w ∈ Y, (Y.filter (H.Adj w)).card ≤ ∑ w ∈ Y, (Y'.filter (H.Adj w)).card :=
        sum_le_sum fun w _ => card_le_card (filter_subset_filter _ h)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

end Basic

section Inv

variable {H : SimpleGraph V} [DecidableRel H.Adj] {I : Type*} [DecidableEq I] {c : V × Bool → I}

/-- The pruning invariant, in ordered counts (`M2 = 2M` bounds twice the split edges, `Z2` is twice
the split edges among survivors, `e2 = 2e`, `Sg` is the split degree accumulated by the pruned
vertices at their pruning times, `a = ρΔ` is the pruning level). -/
structure InvA (H : SimpleGraph V) [DecidableRel H.Adj] (U0 : Finset V) (a : ℝ) (c : V × Bool → I)
    (R : Finset V) (M2 Sg : ℝ) : Prop where
  sub : U0 ⊆ R
  j1 : a * ((R \ U0).card : ℝ) ≤ Sg
  j2 : 2 * Sg + (Z2 H c R : ℝ) ≤ M2 + (e2 H (R \ U0) : ℝ)
  j3 : Sg + (Z2 H c R : ℝ) ≤ M2

theorem Z2_eq (R : Finset V) : (Z2 H c R : ℝ) =
    ∑ w, ∑ v, if w ∉ R ∧ v ∉ R ∧ (H.Adj w v ∧ c (w, false) ≠ c (v, true)) then (1 : ℝ) else 0 := by
  unfold Z2 sZ
  push_cast
  rw [sum_filter]
  apply sum_congr rfl
  intro w _
  rw [card_filter]
  push_cast
  by_cases hw : w ∈ R <;> simp [hw]

theorem sum_mem_eq (N : Finset V) (f : V → ℝ) : ∑ w ∈ N, f w = ∑ w, if w ∈ N then f w else 0 := by
  rw [← sum_filter]; congr 1; ext w; simp

theorem sum_sZ_eq (R N : Finset V) : (∑ w ∈ N, (sZ H c R w : ℝ)) =
    ∑ w, ∑ v, if w ∈ N ∧ v ∉ R ∧ (H.Adj w v ∧ c (w, false) ≠ c (v, true)) then (1 : ℝ) else 0 := by
  rw [sum_mem_eq]
  apply sum_congr rfl
  intro w _
  by_cases hw : w ∈ N
  · simp only [hw, if_true, true_and, sZ]
    rw [card_filter]; push_cast; rfl
  · simp [hw]

theorem e2_eq (N : Finset V) : (e2 H N : ℝ) =
    ∑ w, ∑ v, if w ∈ N ∧ v ∈ N ∧ H.Adj w v then (1 : ℝ) else 0 := by
  unfold e2
  push_cast
  rw [sum_mem_eq]
  apply sum_congr rfl
  intro w _
  by_cases hw : w ∈ N
  · simp only [hw, if_true, true_and]
    rw [card_filter]; push_cast; rw [sum_mem_eq]
    apply sum_congr rfl; intro v _; by_cases hv : v ∈ N <;> simp [hv]
  · simp [hw]

/-- The prune step keeps the invariant, and accumulates the split degrees of the pruned vertices. -/
theorem InvA.prune {U0 : Finset V} {a : ℝ} {R : Finset V} {M2 Sg : ℝ} (hI : InvA H U0 a c R M2 Sg)
    (hst : Stab c) :
    InvA H U0 a c (EPart.prune H c R a) M2 (Sg + ∑ w ∈ newP H c R a, (sZ H c R w : ℝ)) := by
  set N := newP H c R a with hN
  set R' := EPart.prune H c R a with hR'
  have hNR : ∀ w, w ∈ N → w ∉ R := fun w hw => (mem_filter.mp hw).2.1
  have hR'm : ∀ w, w ∈ R' ↔ w ∈ R ∨ w ∈ N := fun w => by rw [hR', prune_eq, mem_union]
  have tri : ∀ x, (x ∈ R ∧ x ∈ R' ∧ x ∉ N) ∨ (x ∉ R ∧ x ∈ R' ∧ x ∈ N) ∨ (x ∉ R ∧ x ∉ R' ∧ x ∉ N) := by
    intro x
    by_cases h1 : x ∈ R
    · exact Or.inl ⟨h1, (hR'm x).mpr (Or.inl h1), fun h => hNR x h h1⟩
    · by_cases h2 : x ∈ N
      · exact Or.inr (Or.inl ⟨h1, (hR'm x).mpr (Or.inr h2), h2⟩)
      · exact Or.inr (Or.inr ⟨h1, fun h => ((hR'm x).mp h).elim h1 h2, h2⟩)
  have spsymm : ∀ w v, (H.Adj w v ∧ c (w, false) ≠ c (v, true)) ↔
      (H.Adj v w ∧ c (v, false) ≠ c (w, true)) := by
    intro w v
    rw [split_symm hst, H.adj_comm]
  -- the four sums
  set X2 : ℝ := ∑ w, ∑ v, if w ∈ N ∧ v ∉ R' ∧ (H.Adj w v ∧ c (w, false) ≠ c (v, true))
    then (1 : ℝ) else 0 with hX2
  set X1 : ℝ := ∑ w, ∑ v, if w ∉ R' ∧ v ∈ N ∧ (H.Adj w v ∧ c (w, false) ≠ c (v, true))
    then (1 : ℝ) else 0 with hX1
  set XN : ℝ := ∑ w, ∑ v, if w ∈ N ∧ v ∈ N ∧ (H.Adj w v ∧ c (w, false) ≠ c (v, true))
    then (1 : ℝ) else 0 with hXN
  have h12 : X1 = X2 := by
    rw [hX1, hX2, sum_comm]
    apply sum_congr rfl; intro w _; apply sum_congr rfl; intro v _
    by_cases h : v ∉ R' ∧ w ∈ N ∧ (H.Adj v w ∧ c (v, false) ≠ c (w, true))
    · rw [if_pos h, if_pos ⟨h.2.1, h.1, (spsymm v w).mp h.2.2⟩]
    · rw [if_neg h, if_neg]; rintro ⟨h1, h2, h3⟩; exact h ⟨h2, h1, (spsymm w v).mp h3⟩
  have hZ : (Z2 H c R : ℝ) = (Z2 H c R' : ℝ) + X1 + X2 + XN := by
    rw [Z2_eq, Z2_eq, hX1, hX2, hXN, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl; intro w _
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl; intro v _
    rcases tri w with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;>
    rcases tri v with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ <;>
    by_cases h : (H.Adj w v ∧ c (w, false) ≠ c (v, true)) <;>
    simp [a1, a2, a3, b1, b2, b3, h]
  have hS : (∑ w ∈ N, (sZ H c R w : ℝ)) = X2 + XN := by
    rw [sum_sZ_eq, hX2, hXN, ← sum_add_distrib]
    apply sum_congr rfl; intro w _
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro v _
    rcases tri w with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;>
    rcases tri v with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ <;>
    by_cases h : (H.Adj w v ∧ c (w, false) ≠ c (v, true)) <;>
    simp [a1, a2, a3, b1, b2, b3, h]
  have hXNe : XN ≤ (e2 H N : ℝ) := by
    rw [e2_eq, hXN]
    apply sum_le_sum; intro w _; apply sum_le_sum; intro v _
    by_cases h : w ∈ N ∧ v ∈ N ∧ (H.Adj w v ∧ c (w, false) ≠ c (v, true))
    · rw [if_pos h, if_pos ⟨h.1, h.2.1, h.2.2.1⟩]
    · rw [if_neg h]; split_ifs <;> norm_num
  have hX20 : 0 ≤ X2 := sum_nonneg fun w _ => sum_nonneg fun v _ => by split_ifs <;> norm_num
  have hdisj : Disjoint (R \ U0) N := by
    rw [disjoint_left]; intro w hw hwN; exact hNR w hwN (mem_sdiff.mp hw).1
  have hsplit : R' \ U0 = (R \ U0) ∪ N := by
    ext w
    simp only [mem_sdiff, mem_union, hR'm]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr h1
    · rintro (⟨h1, h2⟩ | h1)
      · exact ⟨Or.inl h1, h2⟩
      · exact ⟨Or.inr h1, fun h => hNR w h1 (hI.sub h)⟩
  have he : (e2 H (R \ U0) : ℝ) + e2 H N ≤ e2 H (R' \ U0) := by
    rw [hsplit]; exact_mod_cast e2_union hdisj
  have hc : ((R' \ U0).card : ℝ) = ((R \ U0).card : ℝ) + N.card := by
    rw [hsplit, card_union_of_disjoint hdisj]; push_cast; ring
  have hN1 : a * (N.card : ℝ) ≤ ∑ w ∈ N, (sZ H c R w : ℝ) := by
    have := card_nsmul_le_sum N (fun w => (sZ H c R w : ℝ)) a
      (fun w hw => (mem_filter.mp hw).2.2.le)
    rw [nsmul_eq_mul] at this; linarith
  refine ⟨hI.sub.trans (fun w hw => (hR'm w).mpr (Or.inl hw)), ?_, ?_, ?_⟩
  · rw [hc]; have := hI.j1; nlinarith
  · have := hI.j2; rw [hS]; linarith
  · have := hI.j3; rw [hS]; linarith

/-- A refinement step: the split count grows by `K`. -/
theorem InvA.refine {U0 : Finset V} {a : ℝ} {R : Finset V} {M2 Sg : ℝ} (hI : InvA H U0 a c R M2 Sg)
    {J : Type*} [DecidableEq J] {c' : V × Bool → J} {K : ℝ}
    (hK : (Z2 H c' R : ℝ) ≤ Z2 H c R + K) : InvA H U0 a c' R (M2 + K) Sg :=
  ⟨hI.sub, hI.j1, by have := hI.j2; linarith, by have := hI.j3; linarith⟩

/-- the ordered pairs of survivors that are split by `c'` but not by `c` -/
noncomputable def newSet (H : SimpleGraph V) [DecidableRel H.Adj] (c : V × Bool → I)
    {J : Type*} [DecidableEq J] (c' : V × Bool → J) (R : Finset V) : Finset (V × V) :=
  univ.filter fun wv => wv.1 ∉ R ∧ wv.2 ∉ R ∧ H.Adj wv.1 wv.2 ∧ c (wv.1, false) = c (wv.2, true) ∧
    c' (wv.1, false) ≠ c' (wv.2, true)

theorem Z2_le_new {J : Type*} [DecidableEq J] (c' : V × Bool → J) (R : Finset V) :
    (Z2 H c' R : ℝ) ≤ Z2 H c R + (newSet H c c' R).card := by
  rw [Z2_eq, Z2_eq]
  have e : ((newSet H c c' R).card : ℝ) = ∑ w, ∑ v, if w ∉ R ∧ v ∉ R ∧ H.Adj w v ∧
      c (w, false) = c (v, true) ∧ c' (w, false) ≠ c' (v, true) then (1 : ℝ) else 0 := by
    unfold newSet
    rw [card_filter]; push_cast
    rw [← Fintype.sum_prod_type']
  rw [e, ← sum_add_distrib]
  apply sum_le_sum; intro w _
  rw [← sum_add_distrib]
  apply sum_le_sum; intro v _
  by_cases hw : w ∈ R <;> by_cases hv : v ∈ R <;> by_cases ha : H.Adj w v <;>
    by_cases h2 : c (w, false) = c (v, true) <;> by_cases h3 : c' (w, false) = c' (v, true) <;>
    simp [hw, hv, ha, h2, h3]

/-- the P2 refinement along `S` (labels `(c x, x ∈ S, σ x ∈ S)`) -/
def refineS (c : V × Bool → I) (S : Finset (V × Bool)) : V × Bool → I × Bool × Bool :=
  fun x => (c x, decide (x ∈ S), decide (flipE V x ∈ S))

theorem stab_refineS (hst : Stab c) (S : Finset (V × Bool)) : Stab (refineS c S) := by
  intro p q h
  simp only [refineS, Prod.mk.injEq, decide_eq_decide] at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨hst p q h1, ?_, ?_⟩
  · simpa using h3
  · simpa using h2

/-- one sheet of the new split pairs injects into the cut of `S` -/
theorem new_sheet_le (R : Finset V) (i : I) (S : Finset (V × Bool))
    (hS : S ⊆ cellS c R i) (b : Bool) :
    ((univ.filter fun wv : V × V => wv.1 ∉ R ∧ wv.2 ∉ R ∧ H.Adj wv.1 wv.2 ∧
      c (wv.1, b) = c (wv.2, !b) ∧ ((wv.1, b) ∈ S ↔ (wv.2, !b) ∉ S)).card) ≤
      cutC H S (cellS c R i \ S) := by
  unfold cutC
  have hSi : ∀ x ∈ S, x.1 ∉ R ∧ c x = i := fun x hx => by
    have := hS hx; simp only [cellS, mem_filter, mem_univ, true_and] at this; exact this
  let f : V × V → (V × Bool) × (V × Bool) := fun wv =>
    if (wv.1, b) ∈ S then ((wv.1, b), (wv.2, !b)) else ((wv.2, !b), (wv.1, b))
  apply card_le_card_of_injOn f
  · intro wv hwv
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hwv
    obtain ⟨h1, h2, h3, h4, h5⟩ := hwv
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq, cover_adj_iff, mem_sdiff, cellS,
      mem_filter, mem_univ, true_and, f]
    by_cases hw : (wv.1, b) ∈ S
    · rw [if_pos hw]
      have hv := h5.mp hw
      have := (hSi _ hw).2
      refine ⟨⟨hw, ⟨h2, ?_⟩, hv⟩, h3, by cases b <;> simp⟩
      rw [← h4]; exact this
    · rw [if_neg hw]
      have hv : (wv.2, !b) ∈ S := by by_contra hv; exact hw (h5.mpr hv)
      have := (hSi _ hv).2
      refine ⟨⟨hv, ⟨h1, ?_⟩, hw⟩, h3.symm, by cases b <;> simp⟩
      rw [h4]; exact this
  · intro x hx y hy hxy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    simp only [f] at hxy
    by_cases hx1 : (x.1, b) ∈ S <;> by_cases hy1 : (y.1, b) ∈ S <;>
      simp only [hx1, hy1, if_true, if_false, Prod.mk.injEq] at hxy
    · exact Prod.ext hxy.1.1 hxy.2.1
    · cases b <;> simp at hxy
    · cases b <;> simp at hxy
    · exact Prod.ext hxy.2.1 hxy.1.1

/-- P2 in split counts: the new split pairs number at most `2 cut(S)`, and at most `cut(S)` for a
σ-invariant `S`. -/
theorem new_refineS_le (hst : Stab c) (R : Finset V) (i : I) (S : Finset (V × Bool))
    (hS : S ⊆ cellS c R i) :
    ((newSet H c (refineS c S) R).card : ℝ) ≤ 2 * cutC H S (cellS c R i \ S) ∧
    ((∀ x, flipE V x ∈ S ↔ x ∈ S) →
      ((newSet H c (refineS c S) R).card : ℝ) ≤ cutC H S (cellS c R i \ S)) := by
  have h0 := new_sheet_le (H := H) (c := c) R i S hS false
  have h1 := new_sheet_le (H := H) (c := c) R i S hS true
  set A0 := (univ.filter fun wv : V × V => wv.1 ∉ R ∧ wv.2 ∉ R ∧ H.Adj wv.1 wv.2 ∧
      c (wv.1, false) = c (wv.2, !false) ∧ ((wv.1, false) ∈ S ↔ (wv.2, !false) ∉ S)) with hA0
  set A1 := (univ.filter fun wv : V × V => wv.1 ∉ R ∧ wv.2 ∉ R ∧ H.Adj wv.1 wv.2 ∧
      c (wv.1, true) = c (wv.2, !true) ∧ ((wv.1, true) ∈ S ↔ (wv.2, !true) ∉ S)) with hA1
  have hsub : newSet H c (refineS c S) R ⊆ A0 ∪ A1 := by
    intro wv hwv
    simp only [newSet, refineS, mem_filter, mem_univ, true_and, ne_eq, Prod.mk.injEq,
      decide_eq_decide, not_and] at hwv
    obtain ⟨h1, h2, h3, h4, h5⟩ := hwv
    have h4' : c (wv.1, true) = c (wv.2, false) := by
      have := hst _ _ h4; simpa using this
    simp only [hA0, hA1, mem_union, mem_filter, mem_univ, true_and, Bool.not_false, Bool.not_true]
    by_cases e : ((wv.1, false) ∈ S ↔ (wv.2, true) ∈ S)
    · right
      refine ⟨h1, h2, h3, h4', ?_⟩
      have := h5 h4 e
      simp only [flipE_apply, Bool.not_false, Bool.not_true] at this
      tauto
    · left
      exact ⟨h1, h2, h3, h4, by tauto⟩
  refine ⟨?_, ?_⟩
  · have := (card_le_card hsub).trans (card_union_le A0 A1)
    have h' : ((newSet H c (refineS c S) R).card : ℝ) ≤ A0.card + A1.card := by exact_mod_cast this
    have h0' : (A0.card : ℝ) ≤ cutC H S (cellS c R i \ S) := by exact_mod_cast h0
    have h1' : (A1.card : ℝ) ≤ cutC H S (cellS c R i \ S) := by exact_mod_cast h1
    linarith
  · intro hinv
    have hsub' : newSet H c (refineS c S) R ⊆ A0 := by
      intro wv hwv
      rcases mem_union.mp (hsub hwv) with h | h
      · exact h
      · simp only [hA0, hA1, mem_filter, mem_univ, true_and, Bool.not_false, Bool.not_true] at h ⊢
        obtain ⟨h1, h2, h3, h4, h5⟩ := h
        refine ⟨h1, h2, h3, ?_, ?_⟩
        · have := hst _ _ h4; simpa using this
        · have e1 := hinv (wv.1, false)
          have e2 := hinv (wv.2, true)
          simp only [flipE_apply, Bool.not_false, Bool.not_true] at e1 e2
          rw [← e1, ← e2]; exact h5
    have := card_le_card hsub'
    have h' : ((newSet H c (refineS c S) R).card : ℝ) ≤ A0.card := by exact_mod_cast this
    have h0' : (A0.card : ℝ) ≤ cutC H S (cellS c R i \ S) := by exact_mod_cast h0
    linarith

end Inv

section Root

/-- **The root bound** (without square roots). If `ρ y ≤ m + y²/2` and the
crude bound `ρ y ≤ 2m` hold, and `u` lies strictly above the smaller root of `ρu - u²/2 = m`
(`ρ u - u²/2 > m`) with `2m < ρ²` (the crude bound lies below the larger root), then `y ≤ u`. -/
theorem root_le {ρ m u y : ℝ} (hρ : 0 < ρ) (hm : 0 < m) (hmρ : 2 * m < ρ ^ 2)
    (hu : m < ρ * u - u ^ 2 / 2) (h1 : ρ * y ≤ m + y ^ 2 / 2) (h2 : ρ * y ≤ 2 * m) : y ≤ u := by
  by_contra hyu
  push Not at hyu
  -- `yc = 2m/ρ`, and `f(yc) = m - 2m²/ρ² > 0`
  set yc := 2 * m / ρ with hyc
  have hyyc : y ≤ yc := by rw [hyc, le_div_iff₀ hρ]; linarith
  have hfyc : m < ρ * yc - yc ^ 2 / 2 := by
    rw [hyc]
    have e : ρ * (2 * m / ρ) - (2 * m / ρ) ^ 2 / 2 = 2 * m - 2 * m ^ 2 / ρ ^ 2 := by
      field_simp
    rw [e]
    have : 2 * m ^ 2 / ρ ^ 2 < m := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  -- concavity: `(yc - u) f(y) = (yc - y) f(u) + (y - u) f(yc) + (y - u)(yc - y)(yc - u)/2`
  have key : (yc - u) * (ρ * y - y ^ 2 / 2 - m) = (yc - y) * (ρ * u - u ^ 2 / 2 - m) +
      (y - u) * (ρ * yc - yc ^ 2 / 2 - m) + (y - u) * (yc - y) * (yc - u) / 2 := by ring
  have t1 : 0 ≤ (yc - y) * (ρ * u - u ^ 2 / 2 - m) := mul_nonneg (by linarith) (by linarith)
  have t2 : 0 < (y - u) * (ρ * yc - yc ^ 2 / 2 - m) := mul_pos (by linarith) (by linarith)
  have t3 : 0 ≤ (y - u) * (yc - y) * (yc - u) / 2 := by
    have := mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ y - u) (by linarith : (0:ℝ) ≤ yc - y))
      (by linarith : (0:ℝ) ≤ yc - u)
    linarith
  have hpos : 0 < (yc - u) * (ρ * y - y ^ 2 / 2 - m) := by rw [key]; linarith
  have hneg : (yc - u) * (ρ * y - y ^ 2 / 2 - m) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  linarith

/-- The root bound in absolute units: `ρΔ Y ≤ M + Y²/2`, `ρΔ Y ≤ 2M`, `M ≤ mΔ²` give `Y ≤ uΔ`. -/
theorem root_le_abs {ρ m u Y M Δ : ℝ} (hΔ : 0 < Δ) (hρ : 0 < ρ) (hm : 0 < m) (hmρ : 2 * m < ρ ^ 2)
    (hu : m < ρ * u - u ^ 2 / 2) (hM : M ≤ m * Δ ^ 2)
    (h1 : ρ * Δ * Y ≤ M + Y ^ 2 / 2) (h2 : ρ * Δ * Y ≤ 2 * M) : Y ≤ u * Δ := by
  have hy := root_le (y := Y / Δ) hρ hm hmρ hu ?_ ?_
  · rwa [div_le_iff₀ hΔ] at hy
  · have e : ρ * (Y / Δ) = (ρ * Δ * Y) / Δ ^ 2 := by field_simp
    have e2 : m + (Y / Δ) ^ 2 / 2 = (m * Δ ^ 2 + Y ^ 2 / 2) / Δ ^ 2 := by field_simp
    rw [e, e2]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  · have e : ρ * (Y / Δ) = (ρ * Δ * Y) / Δ ^ 2 := by field_simp
    have e2 : 2 * m = (2 * (m * Δ ^ 2)) / Δ ^ 2 := by field_simp
    rw [e, e2]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith

/-- The invariant gives the root inequalities for `Y = |R ∖ U₀|` (`M = M2/2`). -/
theorem InvA.root_ineq {H : SimpleGraph V} [DecidableRel H.Adj] {I : Type*} [DecidableEq I]
    {c : V × Bool → I} {U0 R : Finset V} {a M2 Sg : ℝ} (hI : InvA H U0 a c R M2 Sg) :
    a * ((R \ U0).card : ℝ) ≤ M2 / 2 + ((R \ U0).card : ℝ) ^ 2 / 2 ∧
    a * ((R \ U0).card : ℝ) ≤ M2 := by
  have h1 := hI.j1
  have h2 := hI.j2
  have h3 := hI.j3
  have he := e2_le_sq (H := H) (R \ U0)
  have hZ : (0 : ℝ) ≤ Z2 H c R := Nat.cast_nonneg _
  constructor <;> linarith

end Root

section Cells

variable {H : SimpleGraph V} [DecidableRel H.Adj] {I : Type*} [DecidableEq I] {c : V × Bool → I}

theorem mem_cellS {R : Finset V} {i : I} {z : V × Bool} : z ∈ cellS c R i ↔ z.1 ∉ R ∧ c z = i := by
  simp [cellS]

/-- `idegS (v,0) + sZ v = |N(v) ∖ R|` -/
theorem idegS_add_sZ (R : Finset V) (v : V) :
    idegS H c R (v, false) + sZ H c R v = (univ.filter fun u => u ∉ R ∧ H.Adj v u).card := by
  have e1 : idegS H c R (v, false) =
      ((univ.filter fun u => u ∉ R ∧ H.Adj v u).filter fun u => c (u, true) = c (v, false)).card := by
    unfold idegS
    apply card_bij (fun y _ => y.1)
    · intro y hy
      simp only [mem_filter, mem_univ, true_and, cover_adj_iff] at hy ⊢
      have hy2 : y.2 = true := by cases h : y.2 <;> simp_all
      refine ⟨⟨hy.1, hy.2.1.1⟩, ?_⟩
      have : y = (y.1, true) := Prod.ext rfl hy2
      rw [← this]; exact hy.2.2
    · intro y hy y' hy' h
      simp only [mem_filter, mem_univ, true_and, cover_adj_iff] at hy hy'
      have h2 : y.2 = true := by cases h : y.2 <;> simp_all
      have h2' : y'.2 = true := by cases h : y'.2 <;> simp_all
      exact Prod.ext h (h2.trans h2'.symm)
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu
      refine ⟨(u, true), ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and, cover_adj_iff]
      exact ⟨hu.1.1, ⟨hu.1.2, by simp⟩, hu.2⟩
  have e2 : sZ H c R v =
      ((univ.filter fun u => u ∉ R ∧ H.Adj v u).filter fun u => ¬ c (u, true) = c (v, false)).card := by
    unfold sZ
    congr 1; ext u; simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, fun h => h3 h.symm⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, fun h => h3 h.symm⟩
  rw [e1, e2, card_filter_add_card_filter_not]

theorem idegS_flip (hst : Stab c) (R : Finset V) (z : V × Bool) :
    idegS H c R (flipE V z) = idegS H c R z := by
  have key : ∀ z, idegS H c R (flipE V z) ≤ idegS H c R z := by
    intro z
    unfold idegS
    apply card_le_card_of_injOn (flipE V)
    · intro y hy
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
      refine ⟨by simpa using hy.1, ?_, ?_⟩
      · have := (cover_flip_adj H (flipE V z) y).mp hy.2.1
        rwa [flipE_flipE] at this
      · have := hst _ _ hy.2.2
        rwa [flipE_flipE] at this
    · intro y _ y' _ h
      exact (flipE V).injective h
  apply le_antisymm (key z)
  have := key (flipE V z)
  rwa [flipE_flipE] at this

theorem idegS_eq_false (hst : Stab c) (R : Finset V) (v : V) (b : Bool) :
    idegS H c R (v, b) = idegS H c R (v, false) := by
  cases b
  · rfl
  · have := idegS_flip (H := H) hst R (v, false)
    simpa using this

/-- Survivors' internal degree: `idegS (v,b) ≥ d(v) - |R| - sZ v`. -/
theorem idegS_ge (hst : Stab c) (R : Finset V) (v : V) (b : Bool) :
    (H.degree v : ℝ) - R.card - sZ H c R v ≤ idegS H c R (v, b) := by
  rw [idegS_eq_false hst]
  have h1 := idegS_add_sZ (H := H) (c := c) R v
  have h2 : H.degree v = (univ.filter fun u => u ∉ R ∧ H.Adj v u).card +
      (univ.filter fun u => u ∈ R ∧ H.Adj v u).card := by
    rw [← card_union_of_disjoint]
    · rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext u
      simp only [SimpleGraph.mem_neighborFinset, mem_union, mem_filter, mem_univ, true_and]; tauto
    · rw [disjoint_left]; intro u h h'
      exact (mem_filter.mp h).2.1 (mem_filter.mp h').2.1
  have h3 : (univ.filter fun u => u ∈ R ∧ H.Adj v u).card ≤ R.card :=
    card_le_card fun u hu => (mem_filter.mp hu).2.1
  have h1' : (idegS H c R (v, false) : ℝ) + sZ H c R v =
      (univ.filter fun u => u ∉ R ∧ H.Adj v u).card := by exact_mod_cast h1
  have h2' : (H.degree v : ℝ) = (univ.filter fun u => u ∉ R ∧ H.Adj v u).card +
      (univ.filter fun u => u ∈ R ∧ H.Adj v u).card := by exact_mod_cast h2
  have h3' : ((univ.filter fun u => u ∈ R ∧ H.Adj v u).card : ℝ) ≤ R.card := by exact_mod_cast h3
  linarith

/-- the neighbours counted in `idegS` lie in the cell, on the other sheet -/
theorem idegS_le_sheet (R : Finset V) (i : I) (z : V × Bool) (hz : z ∈ cellS c R i) :
    idegS H c R z ≤ ((cellS c R i).filter fun y => y.2 = !z.2).card := by
  unfold idegS
  apply card_le_card
  intro y hy
  simp only [mem_filter, mem_univ, true_and, cover_adj_iff, mem_cellS] at hy hz ⊢
  refine ⟨⟨hy.1, by rw [hy.2.2, hz.2]⟩, ?_⟩
  have := hy.2.1.2
  cases h : z.2 <;> cases h' : y.2 <;> simp_all

/-- A cell whose survivors have internal degree `≥ δ > 0` has at least `2δ` cover vertices. -/
theorem two_delta_le_card (R : Finset V) (i : I) {δ : ℝ} (hδ : 0 < δ)
    (hdeg : ∀ z ∈ cellS c R i, δ ≤ (idegS H c R z : ℝ)) {z0 : V × Bool} (hz0 : z0 ∈ cellS c R i) :
    2 * δ ≤ ((cellS c R i).card : ℝ) := by
  have h0 := hdeg z0 hz0
  have hpos : 0 < idegS H c R z0 := by
    have : (0 : ℝ) < idegS H c R z0 := lt_of_lt_of_le hδ h0
    exact_mod_cast this
  obtain ⟨y, hy⟩ := card_pos.mp hpos
  have hy' := hy
  simp only [idegS, mem_filter, mem_univ, true_and, cover_adj_iff] at hy'
  have hz0' := mem_cellS.mp hz0
  have hyc : y ∈ cellS c R i := mem_cellS.mpr ⟨hy'.1, by rw [hy'.2.2, hz0'.2]⟩
  have hy2 : y.2 = !z0.2 := by
    have := hy'.2.1.2
    cases h : z0.2 <;> cases h' : y.2 <;> simp_all
  have a1 := idegS_le_sheet (H := H) R i z0 hz0
  have a2 := idegS_le_sheet (H := H) R i y hyc
  rw [hy2, Bool.not_not] at a2
  have hsplit := card_filter_add_card_filter_not (s := cellS c R i) (fun y => y.2 = !z0.2)
  have e : ((cellS c R i).filter fun y => ¬ y.2 = !z0.2) = (cellS c R i).filter fun y => y.2 = z0.2 := by
    ext x; simp only [mem_filter]; cases x.2 <;> cases z0.2 <;> simp
  rw [e] at hsplit
  have b1 : δ ≤ (((cellS c R i).filter fun y => y.2 = !z0.2).card : ℝ) :=
    h0.trans (by exact_mod_cast a1)
  have b2 : δ ≤ (((cellS c R i).filter fun y' => y'.2 = z0.2).card : ℝ) :=
    (hdeg y hyc).trans (by exact_mod_cast a2)
  have : (((cellS c R i).filter fun y => y.2 = !z0.2).card : ℝ) +
      ((cellS c R i).filter fun y => y.2 = z0.2).card = (cellS c R i).card := by exact_mod_cast hsplit
  linarith

/-- `cut(X, W ∖ X) = ∑_{x ∈ X} |N(x) ∩ (W ∖ X)|` -/
theorem cutC_eq (X Y : Finset (V × Bool)) :
    cutC H X Y = ∑ x ∈ X, (Y.filter ((cover H).Adj x)).card := by
  unfold cutC
  rw [card_filter, sum_product]
  apply sum_congr rfl; intro x _
  rw [card_filter]

theorem cutC_comm (X Y : Finset (V × Bool)) : cutC H X Y = cutC H Y X := by
  unfold cutC
  apply card_bij (fun pq _ => pq.swap)
  · intro pq h
    simp only [mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at h ⊢
    exact ⟨⟨h.1.2, h.1.1⟩, h.2.symm⟩
  · intro a _ b _ h; exact Prod.swap_injective h
  · intro pq h
    refine ⟨pq.swap, ?_, by simp⟩
    simp only [mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at h ⊢
    exact ⟨⟨h.1.2, h.1.1⟩, h.2.symm⟩

/-- **The automatic cut**: in a cell whose survivors have internal degree `≥ δ`, a shore `X` has
`cut(X, W ∖ X) ≥ |X| δ - |X|²/2` (the cover is bipartite). -/
theorem auto_cut (R : Finset V) (i : I) {δ : ℝ}
    (hdeg : ∀ z ∈ cellS c R i, δ ≤ (idegS H c R z : ℝ)) (X : Finset (V × Bool))
    (hX : X ⊆ cellS c R i) :
    (X.card : ℝ) * δ - (X.card : ℝ) ^ 2 / 2 ≤ cutC H X (cellS c R i \ X) := by
  set W := cellS c R i with hW
  rw [cutC_eq]
  have hx : ∀ x ∈ X, (idegS H c R x : ℝ) ≤ ((W \ X).filter ((cover H).Adj x)).card +
      (X.filter ((cover H).Adj x)).card := by
    intro x hxX
    have hxW := mem_cellS.mp (hX hxX)
    have : idegS H c R x ≤ ((W \ X).filter ((cover H).Adj x) ∪ X.filter ((cover H).Adj x)).card := by
      unfold idegS
      apply card_le_card
      intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      have hyW : y ∈ W := mem_cellS.mpr ⟨hy.1, by rw [hy.2.2, hxW.2]⟩
      simp only [mem_union, mem_filter, mem_sdiff]
      by_cases hyX : y ∈ X
      · exact Or.inr ⟨hyX, hy.2.1⟩
      · exact Or.inl ⟨⟨hyW, hyX⟩, hy.2.1⟩
    have h2 := card_union_le ((W \ X).filter ((cover H).Adj x)) (X.filter ((cover H).Adj x))
    exact_mod_cast this.trans h2
  -- the internal sum is at most `2|X₀||X₁| ≤ |X|²/2`
  set X0 := X.filter (fun y => y.2 = false) with hX0
  set X1 := X.filter (fun y => ¬ y.2 = false) with hX1
  have hinner : ∀ x ∈ X, (X.filter ((cover H).Adj x)).card ≤ if x.2 = false then X1.card else X0.card := by
    intro x _
    split_ifs with hx2
    · apply card_le_card; intro y hy
      simp only [hX1, mem_filter, cover_adj_iff] at hy ⊢
      refine ⟨hy.1, ?_⟩; have := hy.2.2; rw [hx2] at this; simpa using this.symm
    · apply card_le_card; intro y hy
      simp only [hX0, mem_filter, cover_adj_iff] at hy ⊢
      refine ⟨hy.1, ?_⟩; have := hy.2.2
      cases h : x.2 <;> cases h' : y.2 <;> simp_all
  have hsum : (∑ x ∈ X, ((X.filter ((cover H).Adj x)).card : ℝ)) ≤ 2 * ((X0.card : ℝ) * X1.card) := by
    calc (∑ x ∈ X, ((X.filter ((cover H).Adj x)).card : ℝ))
        ≤ ∑ x ∈ X, ((if x.2 = false then X1.card else X0.card : ℕ) : ℝ) :=
          sum_le_sum fun x hx => by exact_mod_cast hinner x hx
      _ = ∑ x ∈ X0, (X1.card : ℝ) + ∑ x ∈ X1, (X0.card : ℝ) := by
          rw [← sum_filter_add_sum_filter_not X (fun y => y.2 = false)]
          congr 1
          · apply sum_congr rfl; intro x hx; rw [(mem_filter.mp hx).2]; simp
          · apply sum_congr rfl; intro x hx; rw [if_neg (mem_filter.mp hx).2]
      _ = 2 * ((X0.card : ℝ) * X1.card) := by rw [sum_const, sum_const]; simp; ring
  have hcard : (X0.card : ℝ) + X1.card = X.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := X) (fun y => y.2 = false)
  have hdegsum : (X.card : ℝ) * δ ≤ ∑ x ∈ X, (idegS H c R x : ℝ) := by
    have := card_nsmul_le_sum X (fun x => (idegS H c R x : ℝ)) δ (fun x hx => hdeg x (hX hx))
    rwa [nsmul_eq_mul] at this
  have hsplit : (∑ x ∈ X, (idegS H c R x : ℝ)) ≤ (∑ x ∈ X, (((W \ X).filter ((cover H).Adj x)).card : ℝ)) +
      ∑ x ∈ X, ((X.filter ((cover H).Adj x)).card : ℝ) := by
    rw [← sum_add_distrib]; exact sum_le_sum hx
  push_cast
  nlinarith [sq_nonneg ((X0.card : ℝ) - X1.card)]

end Cells

/-- the weighted number of used parts: a bipartite part counts twice (it holds two cover cells) -/
noncomputable def wcount (part : V → Option (Fin 5)) (bip : Fin 5 → Bool) : ℕ :=
  ∑ i ∈ univ.filter (fun i : Fin 5 => ∃ v, part v = some i), if bip i = true then 2 else 1

section Export

variable {H : SimpleGraph V} [DecidableRel H.Adj] {I : Type*} [DecidableEq I] {c : V × Bool → I}
  {lt : I → I → Prop}

/-- a class (smaller cell) of a survivor has at least `idegS` survivors -/
theorem class_big (hst : Stab c) (htri : ∀ a b : I, a ≠ b → lt a b ∨ lt b a)
    (hasy : ∀ a b, lt a b → ¬ lt b a) (R : Finset V) (v : V) :
    idegS H c R (v, sidef lt c v) ≤
      (univ.filter fun w => w ∉ R ∧ mcell lt c w = mcell lt c v).card := by
  unfold idegS
  apply card_le_card_of_injOn Prod.fst
  · intro y hy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
    refine ⟨hy.1, ?_⟩
    exact mcell_eq htri hasy hst (s := y.2) (s' := sidef lt c v) hy.2.2
  · intro y hy y' hy' h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy hy'
    have := bool_eq_of_ne_of_ne (Ne.symm ((cover_adj_iff H _ y).mp hy.2.1).2)
      (Ne.symm ((cover_adj_iff H _ y').mp hy'.2.1).2)
    exact Prod.ext h this

/-- at most five classes when every class has more than `n/6` survivors -/
theorem labels5 (hst : Stab c) (htri : ∀ a b : I, a ≠ b → lt a b ∨ lt b a)
    (hasy : ∀ a b, lt a b → ¬ lt b a) (R : Finset V) {δ : ℝ}
    (hδ : (Fintype.card V : ℝ) / 6 < δ) (hdeg : ∀ v, v ∉ R → δ ≤ (idegS H c R (v, sidef lt c v) : ℝ)) :
    ∃ lab : V → Fin 5, ∀ u v, u ∉ R → v ∉ R → (lab u = lab v ↔ mcell lt c u = mcell lt c v) := by
  classical
  set Mset : Finset I := (univ.filter fun v => v ∉ R).image (mcell lt c) with hM
  have hMcard : Mset.card ≤ 5 := by
    by_contra hcon
    push Not at hcon
    have hsum := Finset.card_eq_sum_card_image (mcell lt c) (univ.filter fun v => v ∉ R)
    rw [← hM] at hsum
    have hle : (univ.filter fun v => v ∉ R).card ≤ Fintype.card V := card_le_univ _
    have hge : ∀ i ∈ Mset, δ ≤
        (((univ.filter fun v => v ∉ R).filter fun x => mcell lt c x = i).card : ℝ) := by
      intro i hi
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hi
      have hv' := (mem_filter.mp hv).2
      refine (hdeg v hv').trans ?_
      have := class_big (H := H) hst htri hasy R v
      refine (Nat.cast_le.mpr this).trans (le_of_eq ?_)
      congr 2
      ext w
      simp only [mem_filter, mem_univ, true_and]
    have h1 : (Mset.card : ℝ) * δ ≤ ((univ.filter fun v => v ∉ R).card : ℝ) := by
      rw [hsum]
      push_cast
      calc (Mset.card : ℝ) * δ = ∑ _i ∈ Mset, δ := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := sum_le_sum hge
    have h2 : ((univ.filter fun v => v ∉ R).card : ℝ) ≤ Fintype.card V := by exact_mod_cast hle
    have h3 : (6 : ℝ) ≤ Mset.card := by exact_mod_cast hcon
    have hn0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
    nlinarith
  refine ⟨fun v => if h : mcell lt c v ∈ Mset then Fin.castLE hMcard (Mset.equivFin ⟨mcell lt c v, h⟩)
    else 0, ?_⟩
  intro u v hu hv
  have hu' : mcell lt c u ∈ Mset := mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, hu⟩, rfl⟩
  have hv' : mcell lt c v ∈ Mset := mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩, rfl⟩
  simp only [hu', hv', dite_true]
  constructor
  · intro h
    have := (Mset.equivFin).injective (Fin.castLE_injective hMcard h)
    exact congrArg Subtype.val this
  · intro h
    congr 2
    exact Subtype.ext h

/-- **Export**: a σ-stable partition with removed set `R`, the pruning invariant, survivors of
split degree `≤ a`, and balanced cells gives the parts, the labelled degree
`≥ Δ - (θΔ + |R| + a)`, the sharp deficiency `2∑(Δ - d) + |R|Δ + M2 - 2a|R ∖ U₀|`, and the
shore cut.  Sharp form: the deficiency charges `2∑(Δ - d)` over the survivors
`v ∉ R` only (`export_part` is the old form). -/
theorem export_partS (hst : Stab c) {U0 R : Finset V} {a s M2 Sg Δ θ b τ : ℝ}
    (hI : InvA H U0 a c R M2 Sg) (hsurv : ∀ w, w ∉ R → (sZ H c R w : ℝ) ≤ s)
    (hdU0 : ∀ w, w ∉ U0 → (1 - θ) * Δ ≤ (H.degree w : ℝ)) (hΔ : (H.maxDegree : ℝ) = Δ)
    (hbig : (Fintype.card V : ℝ) / 6 < (1 - θ) * Δ - R.card - s)
    (hRn : (R.card : ℝ) < Fintype.card V)
    (hb : 0 < b) (hcut : ∀ i, BalB H (cellS c R i) b τ) :
    ∃ (part : V → Option (Fin 5)) (bip : Fin 5 → Bool) (side : V → Bool),
      (∀ v, part v = none ↔ v ∈ R) ∧ (∃ v, part v ≠ none) ∧
      (∀ v, part v ≠ none → Δ - (θ * Δ + R.card + s) ≤ ∑ w, Amat H part bip side v w) ∧
      (∑ v ∈ univ.filter (fun v => part v ≠ none), (Δ - ∑ w, Amat H part bip side v w)) +
          ∑ v, (Δ - (H.degree v : ℝ)) ≤
        2 * ∑ v ∈ univ.filter (fun v => v ∉ R), (Δ - (H.degree v : ℝ)) + R.card * Δ + M2 -
          2 * a * (R \ U0).card ∧
      (∀ (i : Fin 5) (X : Finset (V × Bool)),
        X ⊆ univ.filter (fun p => part p.1 = some i ∧ (bip i = true → p.2 = side p.1)) →
        b ≤ X.card →
        b ≤ ((univ.filter (fun p => part p.1 = some i ∧ (bip i = true → p.2 = side p.1))) \ X).card →
        τ ≤ ((X ×ˢ ((univ.filter (fun p => part p.1 = some i ∧
          (bip i = true → p.2 = side p.1))) \ X)).filter
          (fun pq => H.Adj pq.1.1 pq.2.1 ∧ pq.1.2 ≠ pq.2.2)).card) ∧
      ∀ L : Finset I, (∀ l ∈ L, ∃ z : V × Bool, z.1 ∉ R ∧ c z = l) → L.card ≤ wcount part bip := by
  classical
  let lt : I → I → Prop := WellOrderingRel
  have htri : ∀ a b : I, a ≠ b → lt a b ∨ lt b a := by
    intro a b hne
    rcases trichotomous_of WellOrderingRel a b with h | h | h
    · exact Or.inl h
    · exact absurd h hne
    · exact Or.inr h
  have hasy : ∀ a b : I, lt a b → ¬ lt b a := fun a b h => asymm h
  have hdegH : ∀ v, (H.degree v : ℝ) ≤ Δ := by
    intro v; rw [← hΔ]; exact_mod_cast H.degree_le_maxDegree v
  -- survivors' internal degree
  have hideg : ∀ v, v ∉ R → ∀ t : Bool, (1 - θ) * Δ - R.card - s ≤ (idegS H c R (v, t) : ℝ) := by
    intro v hv t
    have h1 := idegS_ge (H := H) hst R v t
    have h2 := hsurv v hv
    have h3 := hdU0 v (fun h => hv (hI.sub h))
    linarith
  obtain ⟨lab, hlab⟩ := labels5 (H := H) (lt := lt) hst htri hasy R hbig
    (fun v hv => hideg v hv _)
  obtain ⟨part, hpn, hps⟩ : ∃ part : V → Option (Fin 5), (∀ v, part v = none ↔ v ∈ R) ∧
      (∀ v i, part v = some i ↔ v ∉ R ∧ lab v = i) := by
    refine ⟨fun v => if v ∈ R then none else some (lab v), ?_, ?_⟩
    · intro v; by_cases h : v ∈ R <;> simp [h]
    · intro v i; by_cases h : v ∈ R <;> simp [h]
  obtain ⟨bip, hbip⟩ : ∃ bip : Fin 5 → Bool, ∀ i, bip i = true ↔
      ∃ v, v ∉ R ∧ lab v = i ∧ c (v, false) ≠ c (v, true) :=
    ⟨fun i => decide (∃ v, v ∉ R ∧ lab v = i ∧ c (v, false) ≠ c (v, true)), by simp⟩
  have F3 : ∀ p q : V × Bool, p.1 ∉ R → q.1 ∉ R → c p = mcell lt c p.1 → c q = c p →
      (cover H).Adj p q → Amat H part bip (sidef lt c) p.1 q.1 = 1 := by
    intro p q hpU hqU hcp hcq hadj
    have hm : mcell lt c q.1 = mcell lt c p.1 := mcell_eq htri hasy hst (s := q.2) (s' := p.2) hcq
    have hl : lab p.1 = lab q.1 := (hlab _ _ hpU hqU).mpr hm.symm
    unfold Amat
    rw [if_pos]
    refine ⟨((cover_adj_iff H p q).mp hadj).1, ?_, ?_, ?_⟩
    · rw [(hps _ _).mpr ⟨hpU, rfl⟩, (hps _ _).mpr ⟨hqU, hl.symm⟩]
    · rw [(hps _ _).mpr ⟨hpU, rfl⟩]; simp
    · intro i hi hbi
      obtain ⟨hpU', hli⟩ := (hps _ _).mp hi
      obtain ⟨w, hwU, hlw, hcw⟩ := (hbip i).mp hbi
      have hmw : mcell lt c w = mcell lt c p.1 := (hlab _ _ hwU hpU).mp (by rw [hlw, hli])
      have hbp : c (p.1, false) ≠ c (p.1, true) := (bip_iff htri hasy hst hmw).mp hcw
      have hbq : c (q.1, false) ≠ c (q.1, true) := (bip_iff htri hasy hst hm).mpr hbp
      have e1 : p.2 = sidef lt c p.1 := sidef_eq_of_bip hbp (by rw [← hcp])
      have e2 : q.2 = sidef lt c q.1 := sidef_eq_of_bip hbq (by rw [hm, ← hcp]; exact hcq)
      rw [← e1, ← e2]
      exact ((cover_adj_iff H p q).mp hadj).2
  have hdegA : ∀ v, v ∉ R → (idegS H c R (v, false) : ℝ) ≤ ∑ w, Amat H part bip (sidef lt c) v w := by
    intro v hvU
    set z : V × Bool := (v, sidef lt c v) with hz
    have hcz : c z = mcell lt c z.1 := c_sidef v
    set N := (univ.filter fun y : V × Bool => y.1 ∉ R ∧ (cover H).Adj z y ∧ c y = c z) with hN
    have hinj : Set.InjOn Prod.fst (N : Set (V × Bool)) := by
      intro y hy y' hy' h
      simp only [hN, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy hy'
      have := bool_eq_of_ne_of_ne (Ne.symm ((cover_adj_iff H z y).mp hy.2.1).2)
        (Ne.symm ((cover_adj_iff H z y').mp hy'.2.1).2)
      exact Prod.ext h this
    have hid : idegS H c R z = idegS H c R (v, false) := idegS_eq_false (H := H) hst R v _
    have hNA : (N.card : ℝ) ≤ ∑ w, Amat H part bip (sidef lt c) v w := by
      calc (N.card : ℝ) = ∑ y ∈ N, Amat H part bip (sidef lt c) v y.1 := by
            rw [Finset.card_eq_sum_ones]; push_cast
            apply sum_congr rfl
            intro y hy
            simp only [hN, mem_filter, mem_univ, true_and] at hy
            exact (F3 z y hvU hy.1 hcz hy.2.2 hy.2.1).symm
        _ = ∑ w ∈ N.image Prod.fst, Amat H part bip (sidef lt c) v w := by
            rw [sum_image hinj]
        _ ≤ ∑ w, Amat H part bip (sidef lt c) v w :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun w _ _ => Amat_nonneg _ _ _ _ _)
    have : (N.card : ℝ) = idegS H c R (v, false) := by rw [← hid]; rfl
    linarith
  have hpU : ∀ v, part v ≠ none ↔ v ∉ R := fun v => by rw [ne_eq, hpn]
  refine ⟨part, bip, sidef lt c, hpn, ?_, ?_, ?_, ?_, ?_⟩
  · -- a survivor
    by_contra hcon
    push Not at hcon
    have hall : R = univ := by
      ext v; simp only [mem_univ, iff_true]; exact (hpn v).mp (hcon v)
    rw [hall, card_univ] at hRn
    exact lt_irrefl _ hRn
  · -- labelled degree
    intro v hv
    have hvU := (hpU v).mp hv
    have h1 := hdegA v hvU
    have h2 := hideg v hvU false
    linarith
  · -- the deficiency
    have hA : ∑ v ∈ univ.filter (fun v => part v ≠ none), (Δ - ∑ w, Amat H part bip (sidef lt c) v w) ≤
        ∑ v ∈ univ.filter (fun v => v ∉ R), (Δ - (idegS H c R (v, false) : ℝ)) := by
      have e : univ.filter (fun v => part v ≠ none) = univ.filter (fun v => v ∉ R) := by
        ext v; simp [hpU]
      rw [e]
      apply sum_le_sum
      intro v hv
      have := hdegA v (mem_filter.mp hv).2
      linarith
    -- `Δ - idegS = (Δ - d) + |N(v) ∩ R| + sZ`
    have hloc : ∀ v, (Δ - (idegS H c R (v, false) : ℝ)) = (Δ - H.degree v) +
        ((univ.filter fun u => u ∈ R ∧ H.Adj v u).card : ℝ) + sZ H c R v := by
      intro v
      have h1 := idegS_add_sZ (H := H) (c := c) R v
      have h2 : H.degree v = (univ.filter fun u => u ∉ R ∧ H.Adj v u).card +
          (univ.filter fun u => u ∈ R ∧ H.Adj v u).card := by
        rw [← card_union_of_disjoint]
        · rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext u
          simp only [SimpleGraph.mem_neighborFinset, mem_union, mem_filter, mem_univ, true_and]; tauto
        · rw [disjoint_left]; intro u h h'
          exact (mem_filter.mp h).2.1 (mem_filter.mp h').2.1
      have h1' : (idegS H c R (v, false) : ℝ) + sZ H c R v =
          (univ.filter fun u => u ∉ R ∧ H.Adj v u).card := by exact_mod_cast h1
      have h2' : (H.degree v : ℝ) = (univ.filter fun u => u ∉ R ∧ H.Adj v u).card +
          (univ.filter fun u => u ∈ R ∧ H.Adj v u).card := by exact_mod_cast h2
      linarith
    set P := univ.filter (fun v : V => v ∉ R) with hP
    have hsumP : ∑ v ∈ P, (Δ - (idegS H c R (v, false) : ℝ)) = ∑ v ∈ P, (Δ - (H.degree v : ℝ)) +
        ∑ v ∈ P, ((univ.filter fun u => u ∈ R ∧ H.Adj v u).card : ℝ) + (Z2 H c R : ℝ) := by
      rw [sum_congr rfl (fun v _ => hloc v), sum_add_distrib, sum_add_distrib]
      unfold Z2; push_cast; rfl
    -- edges from the survivors to `R`: `∑_{u ∈ R} d(u) - e2 R`
    have hPR : ∑ v ∈ P, ((univ.filter fun u => u ∈ R ∧ H.Adj v u).card : ℝ) =
        ∑ u ∈ R, ((univ.filter fun v => v ∉ R ∧ H.Adj u v).card : ℝ) := by
      have : ∑ v ∈ P, (univ.filter fun u => u ∈ R ∧ H.Adj v u).card =
          ∑ u ∈ R, (univ.filter fun v => v ∉ R ∧ H.Adj u v).card := by
        have e1 : ∀ v, (univ.filter fun u => u ∈ R ∧ H.Adj v u).card = (R.filter (H.Adj v)).card := by
          intro v; congr 1; ext u; simp
        have e2 : ∀ u, (univ.filter fun v => v ∉ R ∧ H.Adj u v).card = (P.filter (H.Adj u)).card := by
          intro u; congr 1; ext v; simp [hP]
        simp only [e1, e2, card_filter]
        rw [sum_comm]
        apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _
        simp [H.adj_comm]
      exact_mod_cast this
    have hRd : ∀ u, ((univ.filter fun v => v ∉ R ∧ H.Adj u v).card : ℝ) =
        H.degree u - (R.filter (H.Adj u)).card := by
      intro u
      have h2 : H.degree u = (univ.filter fun v => v ∉ R ∧ H.Adj u v).card + (R.filter (H.Adj u)).card := by
        rw [← card_union_of_disjoint]
        · rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext v
          simp only [SimpleGraph.mem_neighborFinset, mem_union, mem_filter, mem_univ, true_and]; tauto
        · rw [disjoint_left]; intro v h h'
          exact (mem_filter.mp h).2.1 (mem_filter.mp h').1
      have : (H.degree u : ℝ) = (univ.filter fun v => v ∉ R ∧ H.Adj u v).card +
          (R.filter (H.Adj u)).card := by exact_mod_cast h2
      linarith
    have he2R : ∑ u ∈ R, ((R.filter (H.Adj u)).card : ℝ) = (e2 H R : ℝ) := by
      unfold e2; push_cast; rfl
    have hsplitall : ∑ v, (Δ - (H.degree v : ℝ)) = ∑ v ∈ P, (Δ - (H.degree v : ℝ)) +
        ∑ v ∈ R, (Δ - (H.degree v : ℝ)) := by
      rw [hP, ← sum_filter_add_sum_filter_not univ (fun v : V => v ∉ R)]
      congr 1
      apply sum_congr _ (fun _ _ => rfl)
      ext v; simp
    have hRsum : ∑ u ∈ R, ((univ.filter fun v => v ∉ R ∧ H.Adj u v).card : ℝ) =
        ∑ u ∈ R, (H.degree u : ℝ) - (e2 H R : ℝ) := by
      rw [sum_congr rfl (fun u _ => hRd u), sum_sub_distrib, he2R]
    have hRΔ : ∑ u ∈ R, (H.degree u : ℝ) ≤ R.card * Δ := by
      have := sum_le_sum (s := R) (fun u _ => hdegH u)
      rwa [sum_const, nsmul_eq_mul] at this
    have hRΔ' : 0 ≤ ∑ u ∈ R, (Δ - (H.degree u : ℝ)) := sum_nonneg fun u _ => by linarith [hdegH u]
    have hRe : (e2 H (R \ U0) : ℝ) ≤ e2 H R := by exact_mod_cast e2_mono (H := H) sdiff_subset
    have j1 := hI.j1
    have j2 := hI.j2
    have hRexp : ∑ v ∈ R, (Δ - (H.degree v : ℝ)) = R.card * Δ - ∑ v ∈ R, (H.degree v : ℝ) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    linarith
  · -- the shore cut, from the balanced cells
    intro i X hX h1 h2
    set Wi : Finset (V × Bool) :=
      univ.filter (fun p => part p.1 = some i ∧ (bip i = true → p.2 = sidef lt c p.1)) with hWi
    by_cases hi : ∃ u, part u = some i
    swap
    · exfalso
      push Not at hi
      have hX0 : X = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro p hp
        have := (mem_filter.mp (hX hp)).2.1
        exact hi p.1 this
      rw [hX0] at h1
      simp only [card_empty, Nat.cast_zero] at h1
      linarith
    obtain ⟨u, hu⟩ := hi
    obtain ⟨huU, hlu⟩ := (hps _ _).mp hu
    set i0 := mcell lt c u with hi0
    have hW : Wi = cellS c R i0 := by
      ext p
      rw [mem_cellS]
      simp only [hWi, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hp, hb⟩
        obtain ⟨hpU, hlp⟩ := (hps _ _).mp hp
        have hm : mcell lt c p.1 = i0 := (hlab _ _ hpU huU).mp (by rw [hlp, hlu])
        refine ⟨hpU, ?_⟩
        by_cases hB : bip i = true
        · have e := hb hB
          have : p = (p.1, sidef lt c p.1) := Prod.ext rfl e
          rw [this, c_sidef (lt := lt) (c := c), hm]
        · have hne : c (p.1, false) = c (p.1, true) := by
            by_contra hne
            exact hB ((hbip i).mpr ⟨p.1, hpU, hlp, hne⟩)
          rw [← hm, ← c_sidef (lt := lt) (c := c) p.1]
          have : p = (p.1, p.2) := rfl
          rw [this]
          cases p.2 <;> cases sidef lt c p.1 <;> simp [hne]
      · rintro ⟨hpU, hcp⟩
        have hm : mcell lt c p.1 = mcell lt c u :=
          mcell_eq htri hasy hst (s := p.2) (s' := sidef lt c u)
            (by rw [c_sidef (lt := lt) (c := c) u]; exact hcp)
        have hl : lab p.1 = i := by rw [(hlab _ _ hpU huU).mpr hm, hlu]
        refine ⟨(hps _ _).mpr ⟨hpU, hl⟩, fun hB => ?_⟩
        obtain ⟨w, hwU, hlw, hcw⟩ := (hbip i).mp hB
        have hmw : mcell lt c w = mcell lt c p.1 := (hlab _ _ hwU hpU).mp (by rw [hlw, hl])
        have hbp : c (p.1, false) ≠ c (p.1, true) := (bip_iff htri hasy hst hmw).mp hcw
        exact sidef_eq_of_bip hbp (by rw [hm]; exact hcp)
    rw [hW] at hX h2 ⊢
    exact hcut i0 X hX h1 h2

  · -- the weighted count of the surviving cover cells
    intro L hL
    have hpart : ∀ v, v ∉ R → part v = some (lab v) := fun v hv => (hps v _).mpr ⟨hv, rfl⟩
    let f : I → Fin 5 := fun l =>
      if h : ∃ z : V × Bool, z.1 ∉ R ∧ c z = l then lab h.choose.1 else 0
    have hf : ∀ l ∈ L, ∃ z : V × Bool, z.1 ∉ R ∧ c z = l ∧ f l = lab z.1 := by
      intro l hl
      have h := hL l hl
      exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2, by simp only [f, dif_pos h]⟩
    have hmaps : ∀ l ∈ L, f l ∈ univ.filter (fun i : Fin 5 => ∃ v, part v = some i) := by
      intro l hl
      obtain ⟨z, hz, -, hfz⟩ := hf l hl
      exact mem_filter.mpr ⟨mem_univ _, z.1, by rw [hpart z.1 hz, hfz]⟩
    rw [card_eq_sum_card_fiberwise hmaps, wcount]
    apply sum_le_sum
    intro i hi
    obtain ⟨w, hw⟩ := (mem_filter.mp hi).2
    have hwR : w ∉ R := ((hps w i).mp hw).1
    have hwl : lab w = i := ((hps w i).mp hw).2
    -- every label of the fibre is one of the two cells of `w`
    have hsub : L.filter (fun l => f l = i) ⊆ {c (w, false), c (w, true)} := by
      intro l hl
      obtain ⟨hlL, hfl⟩ := mem_filter.mp hl
      obtain ⟨z, hz, hcz, hfz⟩ := hf l hlL
      have hm : mcell lt c z.1 = mcell lt c w := (hlab _ _ hz hwR).mp (by rw [← hfz, hfl, hwl])
      obtain ⟨s1, s2, hs⟩ := exists_lift htri hasy hst hm
      rw [← hcz]
      have hz' : z = (z.1, z.2) := rfl
      by_cases hs12 : z.2 = s1
      · rw [hz', hs12, hs]; cases s2 <;> simp
      · have hz2 : z.2 = !s1 := by
          revert hs12; cases z.2 <;> cases s1 <;> simp
        have hf2 := hst _ _ hs
        simp only [flipE_apply] at hf2
        rw [hz', hz2, hf2]; cases s2 <;> simp
    by_cases hb : bip i = true
    · rw [if_pos hb]
      exact (card_le_card hsub).trans (card_le_two)
    · rw [if_neg hb]
      have he : c (w, false) = c (w, true) := by
        by_contra hne; exact hb ((hbip i).mpr ⟨w, hwR, hwl, hne⟩)
      have : ({c (w, false), c (w, true)} : Finset I) = {c (w, false)} := by rw [he]; simp
      rw [this] at hsub
      exact (card_le_card hsub).trans (by simp)

end Export

end EPart
end OverfullExplicit.Partition
