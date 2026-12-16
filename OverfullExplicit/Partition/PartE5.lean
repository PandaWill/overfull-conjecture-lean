import OverfullExplicit.Partition.PartE4

/-!
# The rounded second cut

Combinatorics of a sparse cut `S` of a flip-invariant cover set `W`:

* `crossN W S z`: the cover neighbours of `z` in `W` across `S`; `sum_crossN`: they sum to
  `2 cut(S)`;
* `pair_cross`: `deg_W z ≤ cross z + cross σz + deg_K z` for the pattern class `K` of `z`
  (`pattern = (z ∈ S, σz ∈ S)`);
* `bip_sum`: `∑_{z ∈ K} deg_K z ≤ |K|²/2` (the cover is bipartite);
* `class_cross`: `∑_{z ∈ K} (cross z + cross σz) ≥ |K|δ - |K|²/2` when every `deg_W ≥ δ`.
-/

namespace OverfullExplicit.Partition
namespace EPart

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset SparsePartition

variable {V : Type*} [Fintype V] [DecidableEq V]

section Cross

variable (H : SimpleGraph V) [DecidableRel H.Adj]

/-- the cover neighbours of `z` in `W` on the other side of `S` -/
noncomputable def crossN (W S : Finset (V × Bool)) (z : V × Bool) : ℕ :=
  (W.filter fun y => (cover H).Adj z y ∧ (z ∈ S ↔ y ∉ S)).card

variable {H}

theorem sum_crossN {W S : Finset (V × Bool)} (hS : S ⊆ W) :
    (∑ z ∈ W, (crossN H W S z : ℝ)) = 2 * cutC H S (W \ S) := by
  have h1 := cutC_sum (H := H) hS (sdiff_subset (s := W) (t := S))
  have h2 := cutC_sum (H := H) (sdiff_subset (s := W) (t := S)) hS
  have hc : (cutC H S (W \ S) : ℝ) = cutC H (W \ S) S := by exact_mod_cast cutC_comm (H := H) S (W \ S)
  rw [two_mul]
  nth_rewrite 2 [hc]
  rw [h1, h2, ← sum_add_distrib]
  apply sum_congr rfl; intro p hp
  rw [← sum_add_distrib]
  unfold crossN
  rw [card_filter]; push_cast
  apply sum_congr rfl; intro q hq
  by_cases ha : (cover H).Adj p q <;> by_cases s1 : p ∈ S <;> by_cases s2 : q ∈ S <;>
    simp [ha, s1, s2, hp, hq]

/-- the degree in `W` splits into crossings at `z`, at `σz`, and same-pattern neighbours -/
theorem pair_cross {W S K : Finset (V × Bool)} (hW : ∀ y, flipE V y ∈ W ↔ y ∈ W) (z : V × Bool)
    (hK : ∀ y ∈ W, (y ∈ S ↔ z ∈ S) → (flipE V y ∈ S ↔ flipE V z ∈ S) → y ∈ K) :
    ((W.filter fun y => (cover H).Adj z y).card : ℝ) ≤
      crossN H W S z + crossN H W S (flipE V z) + (K.filter fun y => (cover H).Adj z y).card := by
  set X1 := W.filter fun y => (cover H).Adj z y ∧ (z ∈ S ↔ y ∉ S) with hX1
  set X2 := W.filter fun y => (cover H).Adj (flipE V z) y ∧ (flipE V z ∈ S ↔ y ∉ S) with hX2
  have hsub : (W.filter fun y => (cover H).Adj z y) ⊆
      (X1 ∪ X2.image (flipE V)) ∪ K.filter fun y => (cover H).Adj z y := by
    intro y hy
    rw [mem_filter] at hy
    obtain ⟨hyW, hadj⟩ := hy
    by_cases c1 : (z ∈ S ↔ y ∉ S)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hyW, hadj, c1⟩))
    · by_cases c2 : (flipE V z ∈ S ↔ flipE V y ∉ S)
      · refine mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨flipE V y, ?_, flipE_flipE y⟩))
        exact mem_filter.mpr ⟨(hW y).mpr hyW, (cover_flip_adj H z y).mp hadj, c2⟩
      · refine mem_union_right _ (mem_filter.mpr ⟨hK y hyW ?_ ?_, hadj⟩)
        · tauto
        · tauto
  have a1 := card_le_card hsub
  have a2 := card_union_le (X1 ∪ X2.image (flipE V)) (K.filter fun y => (cover H).Adj z y)
  have a3 := card_union_le X1 (X2.image (flipE V))
  have a4 : (X2.image (flipE V)).card ≤ X2.card := card_image_le
  unfold crossN
  rw [← hX1, ← hX2]
  have : (W.filter fun y => (cover H).Adj z y).card ≤
      X1.card + X2.card + (K.filter fun y => (cover H).Adj z y).card := by omega
  exact_mod_cast this

/-- bipartite: a set `K` of cover vertices spans at most `|K|²/2` ordered adjacent pairs -/
theorem bip_sum (K : Finset (V × Bool)) :
    (∑ z ∈ K, ((K.filter fun y => (cover H).Adj z y).card : ℝ)) ≤ (K.card : ℝ) ^ 2 / 2 := by
  set K1 := K.filter fun y => y.2 = true with hK1
  set K0 := K.filter fun y => ¬ (y.2 = true) with hK0
  have hcard : K1.card + K0.card = K.card := card_filter_add_card_filter_not _
  have hsplit := sum_filter_add_sum_filter_not K (fun y : V × Bool => y.2 = true)
    (fun z => ((K.filter fun y => (cover H).Adj z y).card : ℝ))
  rw [← hsplit]
  have b1 : ∑ z ∈ K1, ((K.filter fun y => (cover H).Adj z y).card : ℝ) ≤ ∑ _z ∈ K1, (K0.card : ℝ) := by
    apply sum_le_sum; intro z hz
    have hz2 := (mem_filter.mp hz).2
    have : (K.filter fun y => (cover H).Adj z y) ⊆ K0 := by
      intro y hy
      rw [mem_filter] at hy ⊢
      refine ⟨hy.1, ?_⟩
      have := ((cover_adj_iff H z y).mp hy.2).2
      rw [hz2] at this
      intro h; exact this h.symm
    exact_mod_cast card_le_card this
  have b0 : ∑ z ∈ K0, ((K.filter fun y => (cover H).Adj z y).card : ℝ) ≤ ∑ _z ∈ K0, (K1.card : ℝ) := by
    apply sum_le_sum; intro z hz
    have hz2 := (mem_filter.mp hz).2
    have : (K.filter fun y => (cover H).Adj z y) ⊆ K1 := by
      intro y hy
      rw [mem_filter] at hy ⊢
      refine ⟨hy.1, ?_⟩
      have := ((cover_adj_iff H z y).mp hy.2).2
      cases hz : z.2 <;> cases hy2 : y.2 <;> simp_all
    exact_mod_cast card_le_card this
  rw [sum_const, nsmul_eq_mul] at b1 b0
  have hc : (K1.card : ℝ) + K0.card = K.card := by exact_mod_cast hcard
  have e : (∑ z ∈ K.filter (fun y : V × Bool => y.2 = true), ((K.filter fun y => (cover H).Adj z y).card : ℝ)) +
      ∑ z ∈ K.filter (fun y : V × Bool => ¬ (y.2 = true)), ((K.filter fun y => (cover H).Adj z y).card : ℝ) ≤
      2 * (K1.card * K0.card) := by
    rw [← hK1, ← hK0]; linarith
  have hc2 : ((K1.card : ℝ) + K0.card) ^ 2 = (K.card : ℝ) ^ 2 := by rw [hc]
  linarith [sq_nonneg ((K1.card : ℝ) - K0.card)]

/-- **A pattern class**: `∑_{z ∈ K} (cross z + cross σz) ≥ |K|δ - |K|²/2` -/
theorem class_cross {W S K : Finset (V × Bool)} (hW : ∀ y, flipE V y ∈ W ↔ y ∈ W) {δ : ℝ}
    (hdeg : ∀ z ∈ K, δ ≤ ((W.filter fun y => (cover H).Adj z y).card : ℝ))
    (hK : ∀ z ∈ K, ∀ y ∈ W, (y ∈ S ↔ z ∈ S) → (flipE V y ∈ S ↔ flipE V z ∈ S) → y ∈ K) :
    (K.card : ℝ) * δ - (K.card : ℝ) ^ 2 / 2 ≤
      ∑ z ∈ K, ((crossN H W S z : ℝ) + crossN H W S (flipE V z)) := by
  have h1 : ∀ z ∈ K, δ - ((K.filter fun y => (cover H).Adj z y).card : ℝ) ≤
      (crossN H W S z : ℝ) + crossN H W S (flipE V z) := by
    intro z hz
    have := pair_cross (H := H) (S := S) hW z (hK z hz)
    linarith [hdeg z hz]
  have h2 := sum_le_sum h1
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at h2
  have h3 := bip_sum (H := H) K
  linarith

end Cross

section Round

variable {H : SimpleGraph V} [DecidableRel H.Adj] {I : Type*} [DecidableEq I] {c : V × Bool → I}

/-- **the rounded cut**: one clone of every vertex of `W`; the clone in `S` when exactly one clone is
in `S`, else the clone of orientation `o` -/
def roundS (W S : Finset (V × Bool)) (o : Bool) : Finset (V × Bool) :=
  W.filter fun z => (z ∈ S ∧ flipE V z ∉ S) ∨ ((z ∈ S ↔ flipE V z ∈ S) ∧ z.2 = o)

theorem mem_roundS {W S : Finset (V × Bool)} {o : Bool} {z : V × Bool} :
    z ∈ roundS W S o ↔ z ∈ W ∧ ((z ∈ S ∧ flipE V z ∉ S) ∨ ((z ∈ S ↔ flipE V z ∈ S) ∧ z.2 = o)) := by
  unfold roundS; rw [mem_filter]

theorem roundS_xor {W S : Finset (V × Bool)} (hW : ∀ y, flipE V y ∈ W ↔ y ∈ W) (o : Bool)
    {z : V × Bool} (hz : z ∈ W) : z ∈ roundS W S o ↔ flipE V z ∉ roundS W S o := by
  have hz' := (hW z).mpr hz
  unfold roundS
  simp only [mem_filter, hz, hz', true_and, flipE_flipE]
  obtain ⟨x, b⟩ := z
  simp only [flipE_apply]
  cases b <;> by_cases h1 : (x, false) ∈ S <;> by_cases h2 : (x, true) ∈ S <;> cases o <;>
    simp [h1, h2]

/-- the predicate of `newSet` -/
abbrev newP2 (H : SimpleGraph V) [DecidableRel H.Adj] (c : V × Bool → I) {J : Type*} [DecidableEq J]
    (c' : V × Bool → J) (R : Finset V) (w v : V) : Prop :=
  w ∉ R ∧ v ∉ R ∧ H.Adj w v ∧ c (w, false) = c (v, true) ∧ c' (w, false) ≠ c' (v, true)

theorem newSet_card_eq {J : Type*} [DecidableEq J] (c' : V × Bool → J) (R : Finset V) :
    ((newSet H c c' R).card : ℝ) = ∑ w, ∑ v, if newP2 H c c' R w v then (1 : ℝ) else 0 := by
  unfold newSet newP2
  rw [card_filter]; push_cast
  rw [← Fintype.sum_prod_type']

/-- the cut as a sum over ordered vertex pairs -/
theorem cut_pairs (X Y : Finset (V × Bool)) :
    (cutC H X Y : ℝ) = ∑ w, ∑ v, ∑ b : Bool, ∑ b' : Bool,
      if (cover H).Adj (w, b) (v, b') ∧ (w, b) ∈ X ∧ (v, b') ∈ Y then (1 : ℝ) else 0 := by
  rw [cutC_sum (W := univ) (subset_univ X) (subset_univ Y)]
  simp only [Fintype.sum_prod_type]
  apply sum_congr rfl; intro w _
  exact sum_comm

/-- **the pointwise rounding count** -/
theorem round_pt (hinv : ∀ z, c (flipE V z) = c z) (R : Finset V) (i : I) {S : Finset (V × Bool)}
    (hS : S ⊆ cellS c R i) (w v : V) :
    (if newP2 H c (refineS c (roundS (cellS c R i) S false)) R w v then (1 : ℝ) else 0) +
      (if newP2 H c (refineS c (roundS (cellS c R i) S true)) R w v then (1 : ℝ) else 0) ≤
    (∑ b : Bool, ∑ b' : Bool,
      ((if (cover H).Adj (w, b) (v, b') ∧ (w, b) ∈ S ∧ (v, b') ∈ cellS c R i \ S then (1 : ℝ) else 0) +
        (if (cover H).Adj (w, b) (v, b') ∧ (w, b) ∈ cellS c R i \ S ∧ (v, b') ∈ S then (1 : ℝ) else 0))) +
    2 * ((if (w, false) ∈ S ∧ (w, true) ∈ S ∧ (v, false) ∈ S ∧ (v, true) ∈ S then (1 : ℝ) else 0) +
      (if (w, false) ∈ cellS c R i ∧ (w, false) ∉ S ∧ (w, true) ∉ S ∧ (v, false) ∈ cellS c R i ∧
        (v, false) ∉ S ∧ (v, true) ∉ S then (1 : ℝ) else 0)) := by
  set W := cellS c R i with hWdef
  have hcT : ∀ x, c (x, true) = c (x, false) := fun x => hinv (x, false)
  have mW : ∀ x b, (x, b) ∈ W ↔ x ∉ R ∧ c (x, false) = i := by
    intro x b; rw [hWdef, mem_cellS]; cases b <;> simp [hcT]
  have hR0 : 0 ≤ ∑ b : Bool, ∑ b' : Bool,
      ((if (cover H).Adj (w, b) (v, b') ∧ (w, b) ∈ S ∧ (v, b') ∈ W \ S then (1 : ℝ) else 0) +
        (if (cover H).Adj (w, b) (v, b') ∧ (w, b) ∈ W \ S ∧ (v, b') ∈ S then (1 : ℝ) else 0)) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  have hQ0 : 0 ≤ 2 * ((if (w, false) ∈ S ∧ (w, true) ∈ S ∧ (v, false) ∈ S ∧ (v, true) ∈ S then (1 : ℝ) else 0) +
      (if (w, false) ∈ W ∧ (w, false) ∉ S ∧ (w, true) ∉ S ∧ (v, false) ∈ W ∧
        (v, false) ∉ S ∧ (v, true) ∉ S then (1 : ℝ) else 0)) := by positivity
  by_cases hm : w ∉ R ∧ v ∉ R ∧ H.Adj w v ∧ c (w, false) = i ∧ c (v, false) = i
  · obtain ⟨hw, hv, ha, hwi, hvi⟩ := hm
    have mS : ∀ x b, (x, b) ∈ S → (x, b) ∈ W := fun x b h => hS h
    have hwW : ∀ b, (w, b) ∈ W := fun b => (mW w b).mpr ⟨hw, hwi⟩
    have hvW : ∀ b, (v, b) ∈ W := fun b => (mW v b).mpr ⟨hv, hvi⟩
    by_cases s1 : (w, false) ∈ S <;> by_cases s2 : (w, true) ∈ S <;> by_cases s3 : (v, false) ∈ S <;>
      by_cases s4 : (v, true) ∈ S <;>
      simp only [newP2, refineS, Prod.mk.injEq, ne_eq, mem_roundS, flipE_apply, hwW, hvW,
        Bool.not_true, Bool.not_false, s1, s2, s3, s4] <;>
      simp [ hwW, hvW, cover_adj_iff, Fintype.sum_bool, ha, hw, hv, hwi, hvi, hcT,
        s1, s2, s3, s4] <;> norm_num
  · have h0 : ∀ o, ¬ newP2 H c (refineS c (roundS W S o)) R w v := by
      intro o hn
      obtain ⟨hw, hv, ha, heq, hne⟩ := hn
      apply hne
      have hcv : c (v, true) = c (v, false) := hcT v
      by_cases hwi : c (w, false) = i
      · exact absurd ⟨hw, hv, ha, hwi, by rw [← hcv, ← heq, hwi]⟩ hm
      · have hnW : ∀ x, (x = w ∨ x = v) → ∀ b, (x, b) ∉ W := by
          rintro x (rfl | rfl) b hx
          · exact hwi ((mW x b).mp hx).2
          · exact hwi (by rw [heq, hcv]; exact ((mW x b).mp hx).2)
        have hr : ∀ x, (x = w ∨ x = v) → ∀ b, (x, b) ∉ roundS W S o := by
          intro x hx b h; exact hnW x hx b (mem_filter.mp h).1
        simp only [refineS, flipE_apply, Prod.mk.injEq]
        refine ⟨heq, ?_, ?_⟩ <;> simp [hr w (Or.inl rfl), hr v (Or.inr rfl)]
    rw [if_neg (h0 false), if_neg (h0 true)]
    linarith

theorem card_filter_fst (P : V → Prop) [DecidablePred P] :
    ((univ : Finset (V × Bool)).filter (fun z => P z.1)).card = 2 * (univ.filter P).card := by
  have e : ((univ : Finset (V × Bool)).filter (fun z => P z.1)) = (univ.filter P) ×ˢ (univ : Finset Bool) := by
    ext z; simp
  rw [e, card_product, card_univ, Fintype.card_bool, mul_comm]

theorem sum_sq_ind (P : V → Prop) [DecidablePred P] :
    (∑ w, ∑ v, if P w ∧ P v then (1 : ℝ) else 0) = ((univ.filter P).card : ℝ) ^ 2 := by
  have : ∀ w v, (if P w ∧ P v then (1 : ℝ) else 0) = (if P w then 1 else 0) * (if P v then 1 else 0) := by
    intro w v; by_cases h1 : P w <;> by_cases h2 : P v <;> simp [h1, h2]
  simp only [this, ← mul_sum, ← sum_mul]
  rw [card_filter]; push_cast; ring

/-- **the two roundings together**: `N₀ + N₁ ≤ 2 cut(S) + 2(|A|² + |B|²)` (`A`, `B` the vertices with both
clones in `S`, resp. both outside) -/
theorem round_new (hinv : ∀ z, c (flipE V z) = c z) (R : Finset V) (i : I) {S : Finset (V × Bool)}
    (hS : S ⊆ cellS c R i) :
    ((newSet H c (refineS c (roundS (cellS c R i) S false)) R).card : ℝ) +
      (newSet H c (refineS c (roundS (cellS c R i) S true)) R).card ≤
    2 * cutC H S (cellS c R i \ S) +
      2 * (((univ.filter fun w => (w, false) ∈ S ∧ (w, true) ∈ S).card : ℝ) ^ 2 +
        ((univ.filter fun w => (w, false) ∈ cellS c R i ∧ (w, false) ∉ S ∧ (w, true) ∉ S).card : ℝ) ^ 2) := by
  set W := cellS c R i with hWdef
  have hc : (cutC H S (W \ S) : ℝ) = cutC H (W \ S) S := by exact_mod_cast cutC_comm (H := H) S (W \ S)
  rw [newSet_card_eq, newSet_card_eq, two_mul (cutC H S (W \ S) : ℝ)]
  nth_rewrite 2 [hc]
  rw [cut_pairs, cut_pairs, ← sum_sq_ind, ← sum_sq_ind]
  have hpt := round_pt (H := H) hinv R i hS
  rw [← hWdef] at hpt
  simp only [← sum_add_distrib, mul_sum]
  apply sum_le_sum; intro w _
  apply sum_le_sum; intro v _
  refine (hpt w v).trans (le_of_eq ?_)
  simp only [sum_add_distrib]
  simp only [and_assoc]

end Round

section Num

/-- concavity of `y(δ - y/2)` between two points -/
theorem conc_f {δ T y0 y1 y : ℝ} (h0 : T ≤ y0 * (δ - y0 / 2)) (h1 : T ≤ y1 * (δ - y1 / 2))
    (hy0 : y0 ≤ y) (hy1 : y ≤ y1) : T ≤ y * (δ - y / 2) := by
  rcases eq_or_lt_of_le (hy0.trans hy1) with he | hlt
  · have : y = y0 := le_antisymm (hy1.trans (le_of_eq he.symm)) hy0
    rw [this]; exact h0
  · have key : (y1 - y0) * (y * (δ - y / 2)) = (y1 - y) * (y0 * (δ - y0 / 2)) +
        (y - y0) * (y1 * (δ - y1 / 2)) + (y1 - y0) * (y - y0) * (y1 - y) / 2 := by ring
    have p1 : (y1 - y) * T ≤ (y1 - y) * (y0 * (δ - y0 / 2)) := mul_le_mul_of_nonneg_left h0 (by linarith)
    have p2 : (y - y0) * T ≤ (y - y0) * (y1 * (δ - y1 / 2)) := mul_le_mul_of_nonneg_left h1 (by linarith)
    have p3 : 0 ≤ (y1 - y0) * (y - y0) * (y1 - y) / 2 := by
      have := mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ y1 - y0) (by linarith : (0:ℝ) ≤ y - y0))
        (by linarith : (0:ℝ) ≤ y1 - y)
      linarith
    have : (y1 - y0) * T ≤ (y1 - y0) * (y * (δ - y / 2)) := by linarith
    exact le_of_mul_le_mul_left this (by linarith)

/-- `z(δ - z) ≥ zs(δ - zs)` on `[zs, δ - zs]` -/
theorem conc_g {δ zs z : ℝ} (h1 : zs ≤ z) (h2 : z ≤ δ - zs) : zs * (δ - zs) ≤ z * (δ - z) := by
  linarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

/-- **The rounding numerics** (with the crossing counts at both ends,
cover units `kA = 2|A|`, `kB = 2|B|`, `d = |C|`): when one of `A`, `B` is small, both are, and
`|A| + |B| < zs`. -/
theorem round_num {δ τ2 t zs kA kB d xA xB xC : ℝ}
    (hzs : 2 * τ2 ≤ zs * (δ - zs)) (h3z : 3 * zs ≤ δ) (htz : t ≤ δ - zs)
    (hymin : 2 * τ2 ≤ (1 / 4 - 2 * t) * (δ - (1 / 4 - 2 * t) / 2))
    (hcU : 2 * τ2 ≤ (3 - 2 * δ + zs) * (δ - (3 - 2 * δ + zs) / 2))
    (hkA : 0 ≤ kA) (hkB : 0 ≤ kB)
    (hxA0 : 0 ≤ xA) (hxA : (kA * δ - kA ^ 2 / 2) / 2 ≤ xA)
    (hxB0 : 0 ≤ xB) (hxB : (kB * δ - kB ^ 2 / 2) / 2 ≤ xB)
    (hxC0 : 0 ≤ xC) (hxC : d * δ - d ^ 2 / 2 ≤ xC)
    (hsum : xA + xB + xC < 2 * τ2)
    (h1 : 1 / 4 ≤ kA + d) (h2 : 1 / 4 ≤ kB + d) (hW : kA + kB + 2 * d ≤ 6 - 2 * δ)
    (hcase : kA < 2 * t ∨ kB < 2 * t) : kA + kB < 2 * zs := by
  have hfC : ∀ y, 1 / 4 - 2 * t ≤ y → y ≤ 3 - 2 * δ + zs → 2 * τ2 ≤ y * (δ - y / 2) :=
    fun y a b => conc_f hymin hcU a b
  have eA : (kA * δ - kA ^ 2 / 2) / 2 = (kA / 2) * (δ - kA / 2) := by ring
  have eB : (kB * δ - kB ^ 2 / 2) / 2 = (kB / 2) * (δ - kB / 2) := by ring
  have hA : kA < 2 * zs := by
    by_contra hc
    push Not at hc
    by_cases hle : kA / 2 ≤ δ - zs
    · have := conc_g (δ := δ) (by linarith : zs ≤ kA / 2) hle
      linarith
    · have hBs : kB < 2 * t := by
        rcases hcase with h | h
        · linarith
        · exact h
      have := hfC d (by linarith) (by linarith)
      linarith
  have hB : kB < 2 * zs := by
    by_contra hc
    push Not at hc
    by_cases hle : kB / 2 ≤ δ - zs
    · have := conc_g (δ := δ) (by linarith : zs ≤ kB / 2) hle
      linarith
    · have hAs : kA < 2 * t := by
        rcases hcase with h | h
        · exact h
        · linarith
      have := hfC d (by linarith) (by linarith)
      linarith
  by_contra hc
  push Not at hc
  have hs := conc_g (δ := δ) (zs := zs) (z := kA / 2 + kB / 2) (by linarith) (by linarith)
  have hab : 0 ≤ (kA / 2) * (kB / 2) := by positivity
  linarith

/-- `round_num` in absolute units (`Δ > 0`) -/
theorem round_numΔ {Δ δ τ2 t zs KA KB D XA XB XC : ℝ} (hΔ : 0 < Δ)
    (hzs : 2 * τ2 ≤ zs * (δ - zs)) (h3z : 3 * zs ≤ δ) (htz : t ≤ δ - zs)
    (hymin : 2 * τ2 ≤ (1 / 4 - 2 * t) * (δ - (1 / 4 - 2 * t) / 2))
    (hcU : 2 * τ2 ≤ (3 - 2 * δ + zs) * (δ - (3 - 2 * δ + zs) / 2))
    (hkA : 0 ≤ KA) (hkB : 0 ≤ KB)
    (hxA0 : 0 ≤ XA) (hxA : (KA * (δ * Δ) - KA ^ 2 / 2) / 2 ≤ XA)
    (hxB0 : 0 ≤ XB) (hxB : (KB * (δ * Δ) - KB ^ 2 / 2) / 2 ≤ XB)
    (hxC0 : 0 ≤ XC) (hxC : D * (δ * Δ) - D ^ 2 / 2 ≤ XC)
    (hsum : XA + XB + XC < 2 * τ2 * Δ ^ 2)
    (h1 : Δ / 4 ≤ KA + D) (h2 : Δ / 4 ≤ KB + D) (hW : KA + KB + 2 * D ≤ (6 - 2 * δ) * Δ)
    (hcase : KA < 2 * t * Δ ∨ KB < 2 * t * Δ) : KA + KB < 2 * zs * Δ := by
  have hΔ2 : 0 < Δ ^ 2 := by positivity
  have r := round_num (kA := KA / Δ) (kB := KB / Δ) (d := D / Δ) (xA := XA / Δ ^ 2) (xB := XB / Δ ^ 2)
    (xC := XC / Δ ^ 2) hzs h3z htz hymin hcU (by positivity) (by positivity) (by positivity)
    (by rw [le_div_iff₀ hΔ2]; field_simp; field_simp at hxA; linarith)
    (by positivity)
    (by rw [le_div_iff₀ hΔ2]; field_simp; field_simp at hxB; linarith)
    (by positivity)
    (by rw [le_div_iff₀ hΔ2]; field_simp; linarith)
    (by rw [← add_div, ← add_div, div_lt_iff₀ hΔ2]; linarith)
    (by rw [← add_div, le_div_iff₀ hΔ]; linarith)
    (by rw [← add_div, le_div_iff₀ hΔ]; linarith)
    (by rw [show KA / Δ + KB / Δ + 2 * (D / Δ) = (KA + KB + 2 * D) / Δ by field_simp, div_le_iff₀ hΔ];
        linarith)
    (by rcases hcase with h | h
        · left; rw [div_lt_iff₀ hΔ]; linarith
        · right; rw [div_lt_iff₀ hΔ]; linarith)
  rw [← add_div, div_lt_iff₀ hΔ] at r
  linarith

end Num

/-- **the direct partition's constants with the rounded second cut**: `ECon4`'s three-cell
fields with the split cost `m₃ ≥ τ₁/2 + τ₂/2 + zs²/2` (`hm3`), the linear root `m₃ + u₂²/2 ≤ ρu₃`,
and the rounding numerics at `δ₂ = 1 - θ - ρ - x₀ - u₂` (block threshold `t > u₃`, `zs`, the two
endpoints `1/4 - 2t` and `3 - 2δ₂ + zs` of the `C`-interval). `one` holds the first-stage
conditions (`EConOne`, read by `stage_one`). -/
structure ECon5 (θ ρ x0 τ1 τ2 τP τ3 u2 uP u3 m3 t zs : ℝ) : Prop where
  one : EConOne θ ρ x0 τ1 τP u2 uP u3
  u2le : u2 ≤ u3
  uPle : uP ≤ u3
  small : θ + ρ + x0 + u3 ≤ 1 / 2
  shore : 8 * u3 < 1
  c31 : τ3 ≤ 1 / 4 * (1 - θ - ρ - x0 - u3) - (1 / 4) ^ 2 / 2
  c32 : τ3 ≤ (3 - 2 * (1 - θ - ρ - x0 - u3)) * (1 - θ - ρ - x0 - u3) -
    (3 - 2 * (1 - θ - ρ - x0 - u3)) ^ 2 / 2
  r3s : m3 + u2 ^ 2 / 2 ≤ ρ * u3
  hm3 : τ1 / 2 + τ2 / 2 + zs ^ 2 / 2 ≤ m3
  htu : u3 < t
  hzs0 : 0 ≤ zs
  hzs : 2 * τ2 ≤ zs * ((1 - θ - ρ - x0 - u2) - zs)
  h3z : 3 * zs ≤ 1 - θ - ρ - x0 - u2
  htz : t ≤ (1 - θ - ρ - x0 - u2) - zs
  hymin : 2 * τ2 ≤ (1 / 4 - 2 * t) * ((1 - θ - ρ - x0 - u2) - (1 / 4 - 2 * t) / 2)
  hcU : 2 * τ2 ≤ (3 - 2 * (1 - θ - ρ - x0 - u2) + zs) *
    ((1 - θ - ρ - x0 - u2) - (3 - 2 * (1 - θ - ρ - x0 - u2) + zs) / 2)

section Main5

variable {H : SimpleGraph V} [DecidableRel H.Adj]

set_option maxHeartbeats 1000000 in
/-- **The end of the three-cell branch**: a refinement `c₂` of the two-cell state with split budget
`M₂ ≤ 2m₃Δ²`, and three labels surviving any prune of `≤ u₃Δ` further vertices, gives the
three-cell output (sequential prune, linear root, automatic cut). -/
theorem finish3 {θ ρ x0 τ1 τ2 τP τ3 u2 uP u3 m3 t zs : ℝ}
    (hc5 : ECon5 θ ρ x0 τ1 τ2 τP τ3 u2 uP u3 m3 t zs)
    (hΔ0 : 0 < H.maxDegree) (hn : (Fintype.card V : ℝ) < 3 * H.maxDegree)
    (hU0 : ((lowSet H θ H.maxDegree).card : ℝ) ≤ x0 * H.maxDegree)
    {J : Type*} [DecidableEq J] {c2 : V × Bool → J} (hst2 : Stab c2) {R1 : Finset V} {M2 Sg : ℝ}
    (hI2' : InvA H (lowSet H θ H.maxDegree) (ρ * H.maxDegree) c2 R1 M2 Sg)
    (hY1 : ((R1 \ lowSet H θ H.maxDegree).card : ℝ) ≤ u2 * H.maxDegree)
    (hM : M2 ≤ 2 * m3 * (H.maxDegree : ℝ) ^ 2)
    (hlab : ∀ R2 : Finset V, R1 ⊆ R2 → ((R2 \ R1).card : ℝ) ≤ u3 * H.maxDegree →
      ∃ x y z : V × Bool, x.1 ∉ R2 ∧ y.1 ∉ R2 ∧ z.1 ∉ R2 ∧ c2 x ≠ c2 y ∧ c2 x ≠ c2 z ∧ c2 y ≠ c2 z) :
    ∃ part bip side, OutE H part bip side H.maxDegree θ ρ ρ x0 τ3 m3 u3 ∧ 3 ≤ wcount part bip := by
  classical
  set Δ : ℝ := (H.maxDegree : ℝ) with hΔdef
  have hΔ : (H.maxDegree : ℝ) = Δ := rfl
  have hΔp : 0 < Δ := by rw [hΔdef]; exact_mod_cast hΔ0
  set U0 := lowSet H θ Δ with hU0def
  have hdU0 : ∀ w, w ∉ U0 → (1 - θ) * Δ ≤ (H.degree w : ℝ) := fun w hw => not_lowSet hw
  have hc := hc5.one
  have hρ := hc.ρ0
  set a := ρ * Δ with ha
  have hsm := hc5.small
  have hx0 := hc.x00
  have hθ := hc.θ0
  have hu2 := hc.u20
  have hu3 : 0 ≤ u3 := hu2.trans hc5.u2le
  have hu1 : x0 + u3 < 1 := by linarith
  obtain ⟨R2, Sg2, hR12, hI2, hQ2, hsurv2⟩ := prune_seq (H := H) hst2
    (M2 + (e2 H (R1 \ U0) : ℝ)) _ R1 _ _ rfl hI2' hI2'.j2
  have hY2 : ((R2 \ U0).card : ℝ) ≤ u3 * Δ := by
    have j1 := hI2.j1
    have hZ0 : (0 : ℝ) ≤ Z2 H c2 R2 := Nat.cast_nonneg _
    have he := e2_le_sq (H := H) (R1 \ U0)
    have hY10 : (0 : ℝ) ≤ ((R1 \ U0).card : ℝ) := Nat.cast_nonneg _
    have hYsq : ((R1 \ U0).card : ℝ) ^ 2 ≤ (u2 * Δ) ^ 2 := pow_le_pow_left₀ hY10 hY1 2
    have hlin : ρ * Δ * ((R2 \ U0).card : ℝ) ≤ ρ * u3 * Δ ^ 2 := by
      have h3s := hc5.r3s
      have : ρ * Δ * ((R2 \ U0).card : ℝ) ≤ (m3 + u2 ^ 2 / 2) * Δ ^ 2 := by
        have e : (u2 * Δ) ^ 2 = u2 ^ 2 * Δ ^ 2 := by ring
        linarith
      have := mul_le_mul_of_nonneg_right h3s (sq_nonneg Δ)
      linarith
    have hρΔ : 0 < ρ * Δ := by positivity
    have e : ρ * u3 * Δ ^ 2 = ρ * Δ * (u3 * Δ) := by ring
    rw [e] at hlin
    exact le_of_mul_le_mul_left hlin hρΔ
  have hU0R1 : U0 ⊆ R1 := hI2'.sub
  have hd12 : ((R2 \ R1).card : ℝ) ≤ u3 * Δ := by
    have : ((R2 \ R1).card : ℝ) ≤ (R2 \ U0).card := by exact_mod_cast card_sdiff_le_of hU0R1
    linarith
  obtain ⟨x2, y2, z3, hx2R, hy2R, hz3R, d12, d13, d23⟩ := hlab R2 hR12 hd12
  set δ3 := 1 - θ - ρ - x0 - u3 with hδ3
  have hdeg2 : ∀ z : V × Bool, z.1 ∉ R2 → δ3 * Δ ≤ (idegS H c2 R2 z : ℝ) :=
    ideg_bound hst2 hI2.sub hsurv2 hdU0 hU0 hY2
  have hδ3p : 0 < δ3 * Δ := by
    have : (1 : ℝ) / 2 ≤ δ3 := by rw [hδ3]; linarith
    exact mul_pos (by linarith) hΔp
  have hsurvk : ∀ k, (k = c2 x2 ∨ k = c2 y2 ∨ k = c2 z3) → ∃ z, z ∈ cellS c2 R2 k := by
    rintro k (rfl | rfl | rfl)
    · exact ⟨x2, mem_cellS.mpr ⟨hx2R, rfl⟩⟩
    · exact ⟨y2, mem_cellS.mpr ⟨hy2R, rfl⟩⟩
    · exact ⟨z3, mem_cellS.mpr ⟨hz3R, rfl⟩⟩
  refine out_of_state_k (c := c2) {c2 x2, c2 y2, c2 z3} (by
    intro l hl
    simp only [mem_insert, mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact ⟨x2, hx2R, rfl⟩
    · exact ⟨y2, hy2R, rfl⟩
    · exact ⟨z3, hz3R, rfl⟩) (by rw [card_eq_three.mpr ⟨_, _, _, d12, d13, d23, rfl⟩])
    hst2 hΔ hΔp hρ.le hρ.le le_rfl hn hU0 hI2 hsurv2 hY2 hM hsm hu1 ?_
  intro j
  obtain ⟨k, l, hk, hl, hkl, hjk, hjl⟩ := two_others d12 d13 d23 j
  obtain ⟨zk, hzk⟩ := hsurvk k hk
  obtain ⟨zl, hzl⟩ := hsurvk l hl
  have hcj := card_cell_le_two (H := H) (c := c2) R2 hjk hjl hkl hδ3p hdeg2 hzk hzl
  have e : 2 * (3 - 2 * δ3) / 2 = 3 - 2 * δ3 := by ring
  apply balB_auto_units (H := H) R2 j (δ := δ3) (w := 2 * (3 - 2 * δ3)) hΔp
    (fun z hz => hdeg2 z (mem_cellS.mp hz).1) (by linarith) hc5.c31
  rw [e]; exact hc5.c32

theorem sum_flip_map {K K' : Finset (V × Bool)} (hKK : ∀ z, flipE V z ∈ K' ↔ z ∈ K) (f : V × Bool → ℝ) :
    ∑ z ∈ K, f (flipE V z) = ∑ z ∈ K', f z :=
  sum_nbij' (flipE V) (flipE V) (fun a ha => (hKK a).mpr ha)
    (fun a ha => by rw [← hKK, flipE_flipE]; exact ha)
    (fun a _ => flipE_flipE a) (fun a _ => flipE_flipE a) (fun _ _ => rfl)

theorem card_flip_map {K K' : Finset (V × Bool)} (hKK : ∀ z, flipE V z ∈ K' ↔ z ∈ K) :
    K.card = K'.card := by
  have := sum_flip_map (V := V) hKK (fun _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at this
  exact_mod_cast this

variable {I : Type*} [DecidableEq I] {c : V × Bool → I}

set_option maxHeartbeats 4000000 in
/-- **the direct partition, second stage, with the rounded second cut**: as
`two_stage4`, the three-cell branch at split cost `m₃` (`ECon5`). The failing cell `i` (flip-invariant,
since `c₁` is) has a sparse cut `S'`. If both blocks `A` (both clones in `S'`) and `B` (none) have
`≥ tΔ` vertices, the cheaper is isolated (`≤ cut(S')` new split pairs); otherwise `|A| + |B| < zs Δ`
(`round_numΔ`) and the cheaper rounding `roundS` costs `≤ cut(S') + |A|² + |B|²` (`round_new`). -/
theorem two_stage5 {θ ρ x0 τ1 τ2 τP τ3 u2 uP u3 m3 t zs : ℝ}
    (hc5 : ECon5 θ ρ x0 τ1 τ2 τP τ3 u2 uP u3 m3 t zs)
    (hΔ0 : 0 < H.maxDegree) (hn : (Fintype.card V : ℝ) < 3 * H.maxDegree)
    (hU0 : ((lowSet H θ H.maxDegree).card : ℝ) ≤ x0 * H.maxDegree)
    {c1 : V × Bool → Unit × Bool × Bool} {R1 : Finset V} {M2 Sg : ℝ} {zA zB : V × Bool}
    (hst1 : Stab c1) (hI1 : InvA H (lowSet H θ H.maxDegree) (ρ * H.maxDegree) c1 R1 M2 Sg)
    (hsurv1 : ∀ w, w ∉ R1 → (sZ H c1 R1 w : ℝ) ≤ ρ * H.maxDegree)
    (hY1 : ((R1 \ lowSet H θ H.maxDegree).card : ℝ) ≤ u2 * H.maxDegree)
    (hM1 : M2 ≤ 2 * (τ1 / 2) * (H.maxDegree : ℝ) ^ 2)
    (hzAR1 : zA.1 ∉ R1) (hzBR1 : zB.1 ∉ R1) (hlab1 : c1 zA ≠ c1 zB)
    (hflip1 : ∀ z, c1 (flipE V z) = c1 z) :
    (∃ part bip side, OutE H part bip side H.maxDegree θ ρ ρ x0 τ2 (τ1 / 2) u2 ∧ 2 ≤ wcount part bip) ∨
    (∃ part bip side, OutE H part bip side H.maxDegree θ ρ ρ x0 τ3 m3 u3 ∧ 3 ≤ wcount part bip) := by
  classical
  set Δ : ℝ := (H.maxDegree : ℝ) with hΔdef
  have hΔ : (H.maxDegree : ℝ) = Δ := rfl
  have hΔp : 0 < Δ := by rw [hΔdef]; exact_mod_cast hΔ0
  set U0 := lowSet H θ Δ with hU0def
  have hdU0 : ∀ w, w ∉ U0 → (1 - θ) * Δ ≤ (H.degree w : ℝ) := fun w hw => not_lowSet hw
  have hc := hc5.one
  have hρ := hc.ρ0
  have hsm := hc5.small
  have hx0 := hc.x00
  have hθ := hc.θ0
  have hu2 := hc.u20
  have hu3 : 0 ≤ u3 := hu2.trans hc5.u2le
  by_cases hB1 : ∀ i, BalB H (cellS c1 R1 i) (Δ / 4) (τ2 * Δ ^ 2)
  · left
    exact out_of_state_k (c := c1) {c1 zA, c1 zB} (by
      intro l hl
      simp only [mem_insert, mem_singleton] at hl
      rcases hl with rfl | rfl
      · exact ⟨zA, hzAR1, rfl⟩
      · exact ⟨zB, hzBR1, rfl⟩) (by rw [card_pair hlab1]) hst1 hΔ hΔp hρ.le hρ.le le_rfl hn hU0 hI1
      hsurv1 hY1 hM1 (by linarith [hc5.u2le]) (by linarith [hc5.u2le]) hB1
  right
  push Not at hB1
  obtain ⟨i, hi⟩ := hB1
  obtain ⟨S', hS', hS'1, hS'2, hS'3⟩ : ∃ S' ⊆ cellS c1 R1 i, Δ / 4 ≤ (S'.card : ℝ) ∧
      Δ / 4 ≤ ((cellS c1 R1 i \ S').card : ℝ) ∧ (cutC H S' (cellS c1 R1 i \ S') : ℝ) < τ2 * Δ ^ 2 := by
    unfold BalB at hi; push Not at hi; exact hi
  set W := cellS c1 R1 i with hWdef
  have hWm : ∀ z, z ∈ W ↔ z.1 ∉ R1 ∧ c1 z = i := fun z => by rw [hWdef, mem_cellS]
  have hWf : ∀ y, flipE V y ∈ W ↔ y ∈ W := by
    intro y; rw [hWm, hWm, hflip1]; simp
  have hU0R1 : U0 ⊆ R1 := hI1.sub
  set δ2 := 1 - θ - ρ - x0 - u2 with hδ2
  have hdeg1 : ∀ z : V × Bool, z.1 ∉ R1 → δ2 * Δ ≤ (idegS H c1 R1 z : ℝ) :=
    ideg_bound hst1 hU0R1 hsurv1 hdU0 hU0 hY1
  have hδ2h : (1 : ℝ) / 2 ≤ δ2 := by rw [hδ2]; linarith [hc5.u2le]
  have hδ2p : 0 < δ2 * Δ := mul_pos (by linarith) hΔp
  have hu3δ : u3 < δ2 := by linarith [hc5.shore]
  -- the other cell
  obtain ⟨z0, hz0R, hz0i⟩ : ∃ z0 : V × Bool, z0.1 ∉ R1 ∧ c1 z0 ≠ i := by
    by_cases h : c1 zA = i
    · exact ⟨zB, hzBR1, fun h' => hlab1 (h.trans h'.symm)⟩
    · exact ⟨zA, hzAR1, h⟩
  set Wj := cellS c1 R1 (c1 z0) with hWj
  have hz0c : z0 ∈ Wj := mem_cellS.mpr ⟨hz0R, rfl⟩
  have hcardj := two_delta_le_card (H := H) R1 (c1 z0) hδ2p
    (fun z hz => hdeg1 z (mem_cellS.mp hz).1) hz0c
  -- a survivor of the other cell after any further prune of `≤ u₃Δ`
  have hz3 : ∀ R2 : Finset V, ((R2 \ R1).card : ℝ) ≤ u3 * Δ → ∃ z3 ∈ Wj, z3.1 ∉ R2 := by
    intro R2 hd
    exact exists_surv (R := R1) (R' := R2) Wj (fun z hz => (mem_cellS.mp hz).1) (by linarith [mul_lt_mul_of_pos_right hu3δ hΔp])
  -- the classes of `W` by pattern
  set KA := S'.filter fun z => flipE V z ∈ S' with hKA
  set K10 := S'.filter fun z => ¬ (flipE V z ∈ S') with hK10
  set KB := (W \ S').filter fun z => ¬ (flipE V z ∈ S') with hKB
  set K01 := (W \ S').filter fun z => flipE V z ∈ S' with hK01
  have hS'c : KA.card + K10.card = S'.card := card_filter_add_card_filter_not _
  have hWSc : K01.card + KB.card = (W \ S').card := card_filter_add_card_filter_not _
  have hmA : ∀ z, z ∈ KA ↔ z ∈ S' ∧ flipE V z ∈ S' := fun z => by rw [hKA, mem_filter]
  have hm10 : ∀ z, z ∈ K10 ↔ z ∈ S' ∧ flipE V z ∉ S' := fun z => by rw [hK10, mem_filter]
  have hmB : ∀ z, z ∈ KB ↔ z ∈ W ∧ z ∉ S' ∧ flipE V z ∉ S' := fun z => by
    rw [hKB, mem_filter, mem_sdiff, and_assoc]
  have hm01 : ∀ z, z ∈ K01 ↔ z ∈ W ∧ z ∉ S' ∧ flipE V z ∈ S' := fun z => by
    rw [hK01, mem_filter, mem_sdiff, and_assoc]
  have h1001 : ∀ z, flipE V z ∈ K01 ↔ z ∈ K10 := by
    intro z; rw [hm01, hm10, flipE_flipE, hWf]
    exact ⟨fun ⟨_, h2, h3⟩ => ⟨h3, h2⟩, fun ⟨h1, h2⟩ => ⟨hS' h1, h2, h1⟩⟩
  have hc1001 : K10.card = K01.card := card_flip_map (V := V) h1001
  have hAinv : ∀ z, flipE V z ∈ KA ↔ z ∈ KA := by intro z; rw [hmA, hmA, flipE_flipE]; tauto
  have hBinv : ∀ z, flipE V z ∈ KB ↔ z ∈ KB := by intro z; rw [hmB, hmB, flipE_flipE, hWf]; tauto
  have hAW : KA ⊆ W := fun z hz => hS' ((hmA z).mp hz).1
  have hBW : KB ⊆ W := fun z hz => ((hmB z).mp hz).1
  have hAB : Disjoint KA KB :=
    disjoint_left.mpr (fun z h1 h2 => ((hmB z).mp h2).2.1 ((hmA z).mp h1).1)
  have hm3 := hc5.hm3
  have hm3Δ := mul_le_mul_of_nonneg_right hm3 (sq_nonneg Δ)
  have hzs2 : 0 ≤ zs ^ 2 * Δ ^ 2 := by positivity
  have hcutS : (cutC H S' (W \ S') : ℝ) < τ2 * Δ ^ 2 := hS'3
  have htuΔ : u3 * Δ < t * Δ := mul_lt_mul_of_pos_right hc5.htu hΔp
  by_cases hbig : 2 * t * Δ ≤ (KA.card : ℝ) ∧ 2 * t * Δ ≤ (KB.card : ℝ)
  · -- Case 1: isolate the cheaper block
    obtain ⟨hA2, hB2⟩ := hbig
    have hBeq : W.filter (fun z => z ∉ S' ∧ flipE V z ∉ S') = KB := by
      ext z; rw [mem_filter, hmB]
    have hsub := cut_submod (H := H) hWf hS'
    rw [← hKA, hBeq] at hsub
    obtain ⟨A', hA'W, hA'inv, hA'cut, hA'1, hA'2⟩ : ∃ A' : Finset (V × Bool), A' ⊆ W ∧
        (∀ z, flipE V z ∈ A' ↔ z ∈ A') ∧ (cutC H A' (W \ A') : ℝ) ≤ cutC H S' (W \ S') ∧
        2 * t * Δ ≤ (A'.card : ℝ) ∧ 2 * t * Δ ≤ ((W \ A').card : ℝ) := by
      by_cases hcmp : cutC H KA (W \ KA) ≤ cutC H KB (W \ KB)
      · refine ⟨KA, hAW, hAinv, ?_, hA2, ?_⟩
        · have : (cutC H KA (W \ KA) : ℝ) ≤ cutC H KB (W \ KB) := by exact_mod_cast hcmp
          linarith
        · have h' : KB ⊆ W \ KA := fun z hz => mem_sdiff.mpr ⟨hBW hz, disjoint_right.mp hAB hz⟩
          have : (KB.card : ℝ) ≤ (W \ KA).card := by exact_mod_cast card_le_card h'
          linarith
      · refine ⟨KB, hBW, hBinv, ?_, hB2, ?_⟩
        · have : (cutC H KB (W \ KB) : ℝ) ≤ cutC H KA (W \ KA) := by
            push Not at hcmp; exact_mod_cast hcmp.le
          linarith
        · have h' : KA ⊆ W \ KB := fun z hz => mem_sdiff.mpr ⟨hAW hz, disjoint_left.mp hAB hz⟩
          have : (KA.card : ℝ) ≤ (W \ KB).card := by exact_mod_cast card_le_card h'
          linarith
    set c2 := refineS c1 A' with hc2
    have hst2 : Stab c2 := stab_refineS hst1 A'
    have n2 := (new_refineS_le (H := H) hst1 R1 i A' hA'W).2 hA'inv
    have hI2' := hI1.refine (K := ((newSet H c1 c2 R1).card : ℝ)) (Z2_le_new (H := H) (c := c1) c2 R1)
    refine finish3 hc5 hΔ0 hn hU0 hst2 hI2' hY1 (by linarith) ?_
    intro R2 hR12 hd
    obtain ⟨x2, hx2A, hx2R⟩ := exists_surv (R := R1) (R' := R2) A'
      (fun z hz => ((hWm z).mp (hA'W hz)).1) (by linarith)
    obtain ⟨y2, hy2A, hy2R⟩ := exists_surv (R := R1) (R' := R2) (W \ A')
      (fun z hz => ((hWm z).mp (mem_sdiff.mp hz).1).1) (by linarith)
    obtain ⟨z3, hz3c, hz3R⟩ := hz3 R2 hd
    have lab2 : ∀ z, c2 z = (c1 z, decide (z ∈ A'), decide (flipE V z ∈ A')) := fun z => rfl
    have hx2i : c1 x2 = i := ((hWm x2).mp (hA'W hx2A)).2
    have hy2i : c1 y2 = i := ((hWm y2).mp (mem_sdiff.mp hy2A).1).2
    have hy2A' : y2 ∉ A' := (mem_sdiff.mp hy2A).2
    have hz3i : c1 z3 = c1 z0 := (mem_cellS.mp hz3c).2
    refine ⟨x2, y2, z3, hx2R, hy2R, hz3R, ?_, ?_, ?_⟩
    · rw [lab2, lab2, decide_eq_true hx2A, decide_eq_false hy2A']; simp
    · rw [lab2, lab2, hx2i, hz3i]; intro h; exact hz0i (Prod.mk.inj h).1.symm
    · rw [lab2, lab2, hy2i, hz3i]; intro h; exact hz0i (Prod.mk.inj h).1.symm
  · -- Case 2: round
    have hcase : (KA.card : ℝ) < 2 * t * Δ ∨ (KB.card : ℝ) < 2 * t * Δ := by
      by_contra h
      push Not at h
      exact hbig h
    have hdegW : ∀ z ∈ W, δ2 * Δ ≤ ((W.filter fun y => (cover H).Adj z y).card : ℝ) := by
      intro z hz
      have hzi := ((hWm z).mp hz).2
      have e : (W.filter fun y => (cover H).Adj z y) =
          univ.filter (fun y => y.1 ∉ R1 ∧ (cover H).Adj z y ∧ c1 y = c1 z) := by
        ext y; simp only [mem_filter, mem_univ, true_and, hWm, hzi]; exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, c, b⟩, fun ⟨a, c, b⟩ => ⟨⟨a, b⟩, c⟩⟩
      rw [e]; exact hdeg1 z ((hWm z).mp hz).1
    have hsumW := sum_crossN (H := H) hS'
    have hsplit : ∑ z ∈ W, (crossN H W S' z : ℝ) = ∑ z ∈ KA, (crossN H W S' z : ℝ) +
        ∑ z ∈ K10, (crossN H W S' z : ℝ) + (∑ z ∈ K01, (crossN H W S' z : ℝ) +
        ∑ z ∈ KB, (crossN H W S' z : ℝ)) := by
      rw [← sum_sdiff hS', add_comm, ← sum_filter_add_sum_filter_not S' (fun z => flipE V z ∈ S'),
        ← sum_filter_add_sum_filter_not (W \ S') (fun z => flipE V z ∈ S')]
    have cA := class_cross (H := H) (S := S') (K := KA) hWf (fun z hz => hdegW z (hAW hz)) (by
      intro z hz y hy h1 h2; rw [hmA] at hz ⊢; exact ⟨h1.mpr hz.1, h2.mpr hz.2⟩)
    rw [sum_add_distrib, sum_flip_map (V := V) hAinv (fun z => (crossN H W S' z : ℝ))] at cA
    have cB := class_cross (H := H) (S := S') (K := KB) hWf (fun z hz => hdegW z (hBW hz)) (by
      intro z hz y hy h1 h2; rw [hmB] at hz ⊢
      exact ⟨hy, fun h => hz.2.1 (h1.mp h), fun h => hz.2.2 (h2.mp h)⟩)
    rw [sum_add_distrib, sum_flip_map (V := V) hBinv (fun z => (crossN H W S' z : ℝ))] at cB
    have h10W : K10 ⊆ W := fun z hz => hS' ((hm10 z).mp hz).1
    have cC := class_cross (H := H) (S := S') (K := K10) hWf (fun z hz => hdegW z (h10W hz)) (by
      intro z hz y hy h1 h2; rw [hm10] at hz ⊢
      exact ⟨h1.mpr hz.1, fun h => hz.2 (h2.mp h)⟩)
    rw [sum_add_distrib, sum_flip_map (V := V) h1001 (fun z => (crossN H W S' z : ℝ))] at cC
    have n0 : ∀ K : Finset (V × Bool), 0 ≤ ∑ z ∈ K, (crossN H W S' z : ℝ) :=
      fun K => sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hS'c' : (KA.card : ℝ) + K10.card = S'.card := by exact_mod_cast hS'c
    have hWSc' : (K01.card : ℝ) + KB.card = (W \ S').card := by exact_mod_cast hWSc
    have hc1001' : (K10.card : ℝ) = K01.card := by exact_mod_cast hc1001
    have hWcard : ((W \ S').card : ℝ) + S'.card = W.card := by
      exact_mod_cast card_sdiff_add_card_eq_card hS'
    have hdisj : Disjoint W Wj := disjoint_left.mpr (fun z h1 h2 =>
      hz0i (((mem_cellS.mp h2).2).symm.trans ((hWm z).mp h1).2))
    have htot : ((W ∪ Wj).card : ℝ) ≤ 2 * Fintype.card V := by
      have := card_le_univ (W ∪ Wj)
      rw [Fintype.card_prod, Fintype.card_bool, mul_comm] at this
      exact_mod_cast this
    rw [card_union_of_disjoint hdisj] at htot
    push_cast at htot
    have hsmall := round_numΔ (Δ := Δ) (δ := δ2) (KA := KA.card) (KB := KB.card) (D := K10.card)
      (XA := ∑ z ∈ KA, (crossN H W S' z : ℝ)) (XB := ∑ z ∈ KB, (crossN H W S' z : ℝ))
      (XC := ∑ z ∈ K10, (crossN H W S' z : ℝ) + ∑ z ∈ K01, (crossN H W S' z : ℝ))
      hΔp hc5.hzs hc5.h3z hc5.htz hc5.hymin hc5.hcU (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (n0 _) (by linarith) (n0 _) (by linarith) (by linarith [n0 K10, n0 K01]) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) hcase
    -- the rounding
    have hr := round_new (H := H) hflip1 R1 i hS'
    rw [← hWdef] at hr
    have eA : KA = (univ : Finset (V × Bool)).filter
        (fun z => (fun w => (w, false) ∈ S' ∧ (w, true) ∈ S') z.1) := by
      ext ⟨x, b⟩; rw [hmA]; cases b <;> simp [and_comm]
    have eB : KB = (univ : Finset (V × Bool)).filter
        (fun z => (fun w => (w, false) ∈ W ∧ (w, false) ∉ S' ∧ (w, true) ∉ S') z.1) := by
      ext ⟨x, b⟩; rw [hmB]
      cases b
      · simp
      · have := hWf (x, true); simp only [flipE_apply, Bool.not_true] at this
        simp [this]; exact fun _ => and_comm
    have cA2 := card_filter_fst (V := V) (fun w => (w, false) ∈ S' ∧ (w, true) ∈ S')
    have cB2 := card_filter_fst (V := V) (fun w => (w, false) ∈ W ∧ (w, false) ∉ S' ∧ (w, true) ∉ S')
    rw [← eA] at cA2
    rw [← eB] at cB2
    have cA3 : (KA.card : ℝ) = 2 * (univ.filter fun w => (w, false) ∈ S' ∧ (w, true) ∈ S').card := by
      exact_mod_cast cA2
    have cB3 : (KB.card : ℝ) = 2 * (univ.filter fun w =>
        (w, false) ∈ W ∧ (w, false) ∉ S' ∧ (w, true) ∉ S').card := by exact_mod_cast cB2
    have hKA0 : (0 : ℝ) ≤ KA.card := Nat.cast_nonneg _
    have hKB0 : (0 : ℝ) ≤ KB.card := Nat.cast_nonneg _
    have hsq : ((KA.card : ℝ) + KB.card) ^ 2 < (2 * zs * Δ) ^ 2 := by
      have := add_nonneg hKA0 hKB0
      exact pow_lt_pow_left₀ hsmall this (by norm_num)
    have hNsum : ((newSet H c1 (refineS c1 (roundS W S' false)) R1).card : ℝ) +
        (newSet H c1 (refineS c1 (roundS W S' true)) R1).card < 2 * (τ2 * Δ ^ 2 + zs ^ 2 * Δ ^ 2) := by
      have hsq' := hsq
      have hAB0 := mul_nonneg hKA0 hKB0
      rw [cA3, cB3] at hsq' hAB0
      linarith
    obtain ⟨o, ho⟩ : ∃ o : Bool,
        ((newSet H c1 (refineS c1 (roundS W S' o)) R1).card : ℝ) < τ2 * Δ ^ 2 + zs ^ 2 * Δ ^ 2 := by
      by_cases hle : ((newSet H c1 (refineS c1 (roundS W S' false)) R1).card : ℝ) ≤
          (newSet H c1 (refineS c1 (roundS W S' true)) R1).card
      · exact ⟨false, by linarith⟩
      · exact ⟨true, by push Not at hle; linarith⟩
    set c2 := refineS c1 (roundS W S' o) with hc2
    have hst2 : Stab c2 := stab_refineS hst1 _
    have hI2' := hI1.refine (K := ((newSet H c1 c2 R1).card : ℝ)) (Z2_le_new (H := H) (c := c1) c2 R1)
    refine finish3 hc5 hΔ0 hn hU0 hst2 hI2' hY1 (by linarith) ?_
    intro R2 hR12 hd
    have hWbig : 2 * ((R2 \ R1).card : ℝ) < W.card := by linarith [mul_lt_mul_of_pos_right hc5.shore hΔp]
    obtain ⟨x, hxW, hxR⟩ := exists_surv (R := R1) (R' := R2) W
      (fun z hz => ((hWm z).mp hz).1) hWbig
    obtain ⟨z3, hz3c, hz3R⟩ := hz3 R2 hd
    have hxi : c1 x = i := ((hWm x).mp hxW).2
    have hz3i : c1 z3 = c1 z0 := (mem_cellS.mp hz3c).2
    have lab2 : ∀ z, c2 z = (c1 z, decide (z ∈ roundS W S' o), decide (flipE V z ∈ roundS W S' o)) :=
      fun z => rfl
    have hxor := roundS_xor hWf o (S := S') hxW
    refine ⟨x, flipE V x, z3, hxR, by simpa using hxR, hz3R, ?_, ?_, ?_⟩
    · rw [lab2, lab2]; intro h
      have h2 := congrArg (fun p => p.2.1) h
      simp only [decide_eq_decide] at h2
      exact iff_not_self (h2.symm.trans hxor)
    · rw [lab2, lab2, hxi, hz3i]; intro h; exact hz0i (Prod.mk.inj h).1.symm
    · rw [lab2, lab2, hflip1, hxi, hz3i]; intro h; exact hz0i (Prod.mk.inj h).1.symm

/-- **the direct partition with the rounded second cut and the sequential last prune** -/
theorem partitionE5 {θ ρ x0 τ1 τ2 τP τ3 u2 uP u3 m3 t zs : ℝ}
    (hc5 : ECon5 θ ρ x0 τ1 τ2 τP τ3 u2 uP u3 m3 t zs)
    (hΔ0 : 0 < H.maxDegree) (hn : (Fintype.card V : ℝ) < 3 * H.maxDegree)
    (hU0 : ((lowSet H θ H.maxDegree).card : ℝ) ≤ x0 * H.maxDegree) :
    (∃ part bip side, OutE H part bip side H.maxDegree θ 0 ρ x0 τ1 0 0) ∨
    (∃ part bip side, OutE H part bip side H.maxDegree θ ρ ρ x0 τ2 (τ1 / 2) u2 ∧ 2 ≤ wcount part bip) ∨
    (∃ part bip side, OutE H part bip side H.maxDegree θ ρ ρ x0 τP τ1 uP ∧ 2 ≤ wcount part bip) ∨
    (∃ part bip side, OutE H part bip side H.maxDegree θ ρ ρ x0 τ3 m3 u3 ∧ 3 ≤ wcount part bip) := by
  rcases stage_one hc5.one hΔ0 hn hU0 with h | h |
    ⟨c1, R1, M2, Sg, zA, zB, hst1, hI1, hsurv1, hY1, hM1, hzA, hzB, hlab1, -, hflip⟩
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h))
  · rcases two_stage5 hc5 hΔ0 hn hU0 hst1 hI1 hsurv1 hY1 hM1 hzA hzB hlab1 hflip with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))

end Main5

/-- **the direct partition lemma, weighted counts, three-cell split cost `m₃`** (`PartitionThmEw` with
`m₃` a parameter) -/
def PartitionThmEw5 (θ ρ x0 τ1 τ2 τP τ3 u2 uP u3 m3 : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj],
    0 < H.maxDegree → (Fintype.card V : ℝ) < 3 * H.maxDegree →
    ((lowSet H θ H.maxDegree).card : ℝ) ≤ x0 * H.maxDegree →
    (∃ part bip side, OutE H part bip side H.maxDegree θ 0 ρ x0 τ1 0 0) ∨
    (∃ part bip side, OutE H part bip side H.maxDegree θ ρ ρ x0 τ2 (τ1 / 2) u2 ∧ 2 ≤ wcount part bip) ∨
    (∃ part bip side, OutE H part bip side H.maxDegree θ ρ ρ x0 τP τ1 uP ∧ 2 ≤ wcount part bip) ∨
    (∃ part bip side, OutE H part bip side H.maxDegree θ ρ ρ x0 τ3 m3 u3 ∧ 3 ≤ wcount part bip)

theorem partitionThmEw5 {θ ρ x0 τ1 τ2 τP τ3 u2 uP u3 m3 t zs : ℝ}
    (hc5 : ECon5 θ ρ x0 τ1 τ2 τP τ3 u2 uP u3 m3 t zs) :
    PartitionThmEw5 θ ρ x0 τ1 τ2 τP τ3 u2 uP u3 m3 :=
  fun _ _ _ _ _ hΔ0 hn hU0 => partitionE5 hc5 hΔ0 hn hU0

end EPart
end OverfullExplicit.Partition
