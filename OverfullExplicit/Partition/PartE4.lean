import OverfullExplicit.Partition.PartENum

/-!
# The direct partition with the sequential last prune

* `InvA.pruneN`: pruning any set `N` of survivors of split degree `≥ a` keeps `InvA`, and
  `2Sg + Z2` grows by at most `e2 N` (`0` for a singleton);
* `prune_seq`: pruning one vertex at a time until every survivor has split degree `≤ a` keeps
  `InvA` and any bound `2Sg + Z2 ≤ B`;

The survivor-charged deficiency is `OutE.hdefS` (all branches).
-/

namespace OverfullExplicit.Partition
namespace EPart

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset SparsePartition

variable {V : Type*} [Fintype V] [DecidableEq V]

section Seq

variable {H : SimpleGraph V} [DecidableRel H.Adj] {I : Type*} [DecidableEq I] {c : V × Bool → I}

set_option maxHeartbeats 1000000 in
/-- **Pruning a set `N` of survivors** of split degree `≥ a`: `InvA` is kept, and `2Sg + Z2` grows by
at most `e2 N`. -/
theorem InvA.pruneN {U0 : Finset V} {a : ℝ} {R : Finset V} {M2 Sg : ℝ} (hI : InvA H U0 a c R M2 Sg)
    (hst : Stab c) (N : Finset V) (hNR : ∀ w, w ∈ N → w ∉ R)
    (hNa : ∀ w, w ∈ N → a ≤ (sZ H c R w : ℝ)) :
    InvA H U0 a c (R ∪ N) M2 (Sg + ∑ w ∈ N, (sZ H c R w : ℝ)) ∧
    2 * (Sg + ∑ w ∈ N, (sZ H c R w : ℝ)) + (Z2 H c (R ∪ N) : ℝ) ≤
      2 * Sg + (Z2 H c R : ℝ) + (e2 H N : ℝ) := by
  set R' := R ∪ N with hR'
  have hR'm : ∀ w, w ∈ R' ↔ w ∈ R ∨ w ∈ N := fun w => by rw [hR', mem_union]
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
    have := card_nsmul_le_sum N (fun w => (sZ H c R w : ℝ)) a (fun w hw => hNa w hw)
    rw [nsmul_eq_mul] at this; linarith
  refine ⟨⟨hI.sub.trans (fun w hw => (hR'm w).mpr (Or.inl hw)), ?_, ?_, ?_⟩, ?_⟩
  · rw [hc]; have := hI.j1; nlinarith
  · have := hI.j2; rw [hS]; linarith
  · have := hI.j3; rw [hS]; linarith
  · rw [hS]; linarith

theorem e2_singleton (v : V) : e2 H {v} = 0 := by
  simp [e2]

/-- **Sequential pruning**: prune one survivor of split degree `> a` at a time. -/
theorem prune_seq (hst : Stab c) {U0 : Finset V} {a : ℝ} (B : ℝ) :
    ∀ (n : ℕ) (R : Finset V) (M2 Sg : ℝ), (univ \ R).card = n → InvA H U0 a c R M2 Sg →
      2 * Sg + (Z2 H c R : ℝ) ≤ B →
      ∃ (R' : Finset V) (Sg' : ℝ), R ⊆ R' ∧ InvA H U0 a c R' M2 Sg' ∧
        2 * Sg' + (Z2 H c R' : ℝ) ≤ B ∧ ∀ w, w ∉ R' → (sZ H c R' w : ℝ) ≤ a := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro R M2 Sg hn hI hQ
    by_cases hex : ∃ v, v ∉ R ∧ a < (sZ H c R v : ℝ)
    · obtain ⟨v, hvR, hva⟩ := hex
      obtain ⟨hI', hQ'⟩ := hI.pruneN hst {v} (fun w hw => by rw [mem_singleton] at hw; rw [hw]; exact hvR)
        (fun w hw => by rw [mem_singleton] at hw; rw [hw]; exact hva.le)
      rw [e2_singleton] at hQ'
      have hlt : (univ \ (R ∪ {v})).card < n := by
        rw [← hn]
        apply card_lt_card
        refine ⟨sdiff_subset_sdiff subset_rfl subset_union_left, ?_⟩
        intro h
        have hv : v ∈ univ \ R := mem_sdiff.mpr ⟨mem_univ _, hvR⟩
        have := (mem_sdiff.mp (h hv)).2
        exact this (mem_union_right _ (mem_singleton_self v))
      obtain ⟨R', Sg', hRR', hI'', hQ'', hs⟩ := ih _ hlt (R ∪ {v}) M2 _ rfl hI' (by push_cast at hQ'; linarith)
      exact ⟨R', Sg', subset_union_left.trans hRR', hI'', hQ'', hs⟩
    · push Not at hex
      exact ⟨R, Sg, subset_rfl, hI, hQ, fun w hw => hex w hw⟩

end Seq

end EPart
end OverfullExplicit.Partition
