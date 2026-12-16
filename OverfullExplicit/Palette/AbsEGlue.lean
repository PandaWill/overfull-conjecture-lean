import OverfullExplicit.Palette.MainE
import OverfullExplicit.Palette.BridgeL4
import OverfullExplicit.Palette.T4FSet

/-!
# Glue: the direct-partition absorber `Cut.AbsEBn` from E4's `t8Ps`

* `P9V.expG_of_cutΔ`: the cover of `H - D - Z` is an `ExpG` expander, from the shore cut in `Δ`
  units (`ShoreCutΔ τ`, shores `≥ Δ/4`), with the sharp losses `T` (deleted edges, one cover edge per
  ordered pair) and `|Z| Δ` (deleted vertices, cheaper-shore placement).
* `P9V.pathP2_of_cutΔ`: hence `PathP2` (E3's `ExpG.path_backB` with `n` blocks, `L ≥ 4n+2`).
* `AbsGlue.side_le_of_bal`: each side of a balanced cell has `≤ sΔ/(2-δ)` vertices.
* the flow absorber's export enters as `FExpA` (Palette/T4FSet, `fExpA`), with the arc premise `nA ≤ aΔ²`.
* `AbsGlue.GlueC`: the per-branch numerics, as coefficient inequalities.
* `AbsGlue.absEBn_of_glue`: `GlueC + FExpA ⇒ Cut.AbsEBn` (E4's per-side `t8Ps`).
* `AbsGlue.absEB_b0 … absEB_b3`, `absEB_d0 … absEB_d2`: the overfull and dense branches.
-/

namespace OverfullExplicit.Palette.P9V

open Finset
open OverfullExplicit.Palette.P9G

section GlueE
open scoped Classical
open OverfullExplicit.Palette.T8
variable {V : Type} [Fintype V]

/-- cover edges from `X` to a disjoint `Y` over a symmetric `D` number at most `tot D`
(one cover edge per ordered pair of `D`) -/
lemma dpairs_le (D : SimpleGraph V) (X Y : Finset (V × Bool)) (hXY : Disjoint X Y) :
    (∑ p ∈ X, (#(Y.filter fun q => D.Adj p.1 q.1 ∧ q.2 ≠ p.2) : ℝ)) ≤ (tot D.Adj : ℝ) := by
  have e : ∑ p ∈ X, #(Y.filter fun q => D.Adj p.1 q.1 ∧ q.2 ≠ p.2) =
      #((X ×ˢ Y).filter fun pq : (V × Bool) × (V × Bool) => D.Adj pq.1.1 pq.2.1 ∧ pq.2.2 ≠ pq.1.2) := by
    rw [card_filter, sum_product]
    exact sum_congr rfl fun p _ => by rw [card_filter]
  have key : #((X ×ˢ Y).filter fun pq : (V × Bool) × (V × Bool) => D.Adj pq.1.1 pq.2.1 ∧ pq.2.2 ≠ pq.1.2)
      ≤ tot D.Adj := by
    unfold tot
    refine card_le_card_of_injOn
      (fun pq : (V × Bool) × (V × Bool) => if pq.1.2 then (pq.1.1, pq.2.1) else (pq.2.1, pq.1.1)) ?_ ?_
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h
      simp only [coe_filter, mem_product, Set.mem_setOf_eq] at h
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
      cases b
      · simpa using h.2.1.symm
      · simpa using h.2.1
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ h' he
      simp only [coe_filter, mem_product, Set.mem_setOf_eq] at h h'
      obtain ⟨⟨hx, hy⟩, -, hne⟩ := h
      obtain ⟨⟨hx', hy'⟩, -, hne'⟩ := h'
      cases b <;> cases b' <;> cases d <;> cases d' <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, ne_eq, not_true_eq_false,
          Bool.true_eq_false, not_false_eq_true] at he hne hne' ⊢
      · exact ⟨⟨he.2, trivial⟩, he.1, trivial⟩
      · obtain ⟨rfl, rfl⟩ := he
        exact absurd hy (disjoint_left.mp hXY hx')
      · obtain ⟨rfl, rfl⟩ := he
        exact absurd hy' (disjoint_left.mp hXY hx)
      · exact ⟨⟨he.1, trivial⟩, he.2, trivial⟩
  rw [← e] at key
  exact_mod_cast key

lemma covAdj_card_le (H : SimpleGraph V) (z : V × Bool) (Y : Finset (V × Bool)) :
    #(Y.filter fun q => Cut.CovAdj H z q) ≤ H.degree z.1 := by
  have h1 : Y.filter (fun q => Cut.CovAdj H z q) ⊆
      univ.filter (fun q : V × Bool => H.Adj z.1 q.1 ∧ q.2 ≠ z.2) := by
    intro q hq
    rw [mem_filter] at hq
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨hq.2.1, fun e => hq.2.2 e.symm⟩
  have h2 := card_fst_le (Q := fun q : V × Bool => H.Adj z.1 q.1 ∧ q.2 ≠ z.2) (P := H.Adj z.1) z.2
    (fun q h => h)
  have e : #(univ.filter (H.Adj z.1)) = H.degree z.1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext; simp
  rw [e] at h2
  exact (card_le_card h1).trans h2

lemma eC_sum (H : SimpleGraph V) (A B : Finset (V × Bool)) :
    (Cut.eC H A B : ℝ) = ∑ p ∈ A, (#(B.filter fun q => Cut.CovAdj H p q) : ℝ) := by
  unfold Cut.eC
  rw [card_filter, sum_product]
  push_cast
  refine sum_congr rfl fun p _ => ?_
  rw [card_filter]
  push_cast
  rfl

lemma eC_swap (H : SimpleGraph V) (A B : Finset (V × Bool)) :
    ∑ p ∈ A, (#(B.filter fun q => Cut.CovAdj H p q) : ℝ) =
      ∑ q ∈ B, (#(A.filter fun p => Cut.CovAdj H q p) : ℝ) := by
  simp only [card_filter]
  push_cast
  rw [sum_comm]
  refine sum_congr rfl fun q _ => sum_congr rfl fun p _ => ?_
  have : Cut.CovAdj H p q ↔ Cut.CovAdj H q p :=
    ⟨fun h => ⟨h.1.symm, fun e => h.2 e.symm⟩, fun h => ⟨h.1.symm, fun e => h.2 e.symm⟩⟩
  simp only [this]

/-- **the deleted cover is an `ExpG` expander, from the shore cut in `Δ` units**:
minimum degree `dH − δD − δZ`, cut `τΔ² − T − δZ Δ` on shores `≥ Δ/4`. -/
lemma expG_of_cutΔ (H D : SimpleGraph V) (bip : Bool) (side : V → Bool)
    (hbip : bip = true → ∀ u v, H.Adj u v → side u ≠ side v) (Δ τ m dH δD T δZ d cv : ℝ) (Z : Finset V)
    (hcut : Cut.ShoreCutΔ H bip side Δ τ) (hΔ0 : 0 ≤ Δ)
    (hmin : ∀ v, dH ≤ H.degree v) (hmax : ∀ v, (H.degree v : ℝ) ≤ Δ)
    (hside : ∀ b, (#(univ.filter fun v => bip = true → side v = b) : ℝ) ≤ m) (hm : 0 < m)
    (hD : ∀ v, (D.degree v : ℝ) ≤ δD) (hT : ((tot D.Adj : ℕ) : ℝ) ≤ T) (hZ : (#Z : ℝ) ≤ δZ)
    (hd : d ≤ dH - δD - δZ) (hcv : cv ≤ τ * Δ ^ 2 - T - δZ * Δ) :
    ExpG (cA H D bip side Z) (cW bip side Z) Prod.snd m d (Δ / 4) cv := by
  have hcA01 : ∀ p q, cA H D bip side Z p q = 0 ∨ cA H D bip side Z p q = 1 := by
    intro p q; unfold cA; split_ifs <;> simp
  have hDn' : ∀ p : V × Bool, #(univ.filter fun q : V × Bool => D.Adj p.1 q.1 ∧ q.2 ≠ p.2) ≤
      D.degree p.1 := by
    intro p
    have := card_fst_le (Q := fun q : V × Bool => D.Adj p.1 q.1 ∧ q.2 ≠ p.2) (P := D.Adj p.1) p.2
      (fun q h => h)
    have e : #(univ.filter (D.Adj p.1)) = D.degree p.1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext; simp
    rw [e] at this
    exact this
  have hDn : ∀ p : V × Bool, (#(univ.filter fun q : V × Bool => D.Adj p.1 q.1 ∧ q.2 ≠ p.2) : ℝ) ≤ δD :=
    fun p => le_trans (by exact_mod_cast hDn' p) (hD p.1)
  have hZn : ∀ p : V × Bool, (#(univ.filter fun q : V × Bool => q.1 ∈ Z ∧ q.2 ≠ p.2) : ℝ) ≤ δZ := by
    intro p
    have := card_fst_le (Q := fun q : V × Bool => q.1 ∈ Z ∧ q.2 ≠ p.2) (P := fun v => v ∈ Z) p.2
      (fun q h => h)
    have h3 := le_trans this (card_le_card (fun v hv => by simpa using hv) : _ ≤ #Z)
    exact le_trans (by exact_mod_cast h3) hZ
  have hδZ0 : 0 ≤ δZ := le_trans (Nat.cast_nonneg _) hZ
  have hsideW : ∀ b, ((((cW bip side Z).filter fun x => x.2 = b).card : ℕ) : ℝ) ≤ m := by
    intro b
    refine le_trans ?_ (hside b)
    have : (cW bip side Z).filter (fun x => x.2 = b) ⊆
        univ.filter (fun q : V × Bool => (bip = true → side q.1 = b) ∧ q.2 ≠ !b) := by
      intro q hq
      simp only [cW, mem_filter, mem_univ, true_and] at hq ⊢
      refine ⟨fun hb => by rw [← hq.2, ← hq.1.1 hb], by rw [hq.2]; cases b <;> simp⟩
    have h2 := card_fst_le (Q := fun q : V × Bool => (bip = true → side q.1 = b) ∧ q.2 ≠ !b)
      (P := fun v => bip = true → side v = b) (!b) (fun q h => h)
    exact_mod_cast (card_le_card this).trans h2
  refine ⟨hcA01, ?_, ?_, hsideW, ?_, hm, ?_⟩
  · intro p q; unfold cA
    have : cAdj H D bip side Z p q ↔ cAdj H D bip side Z q p :=
      ⟨cAdj_symm, cAdj_symm⟩
    simp only [this]
  · intro p q h
    have h' : cAdj H D bip side Z p q := by
      by_contra hc; apply h; unfold cA; simp [hc]
    exact ⟨h'.1, h'.2.1, h'.2.2.2.2⟩
  · intro p hp
    have hpW := hp
    simp only [cW, mem_filter, mem_univ, true_and] at hp
    rw [cA_sum]
    have hsub : (univ.filter (H.Adj p.1)).image (fun w => (w, !p.2)) ⊆
        (univ.filter fun q : V × Bool => cAdj H D bip side Z p q) ∪
        (univ.filter fun q : V × Bool => D.Adj p.1 q.1 ∧ q.2 ≠ p.2) ∪
        (univ.filter fun q : V × Bool => q.1 ∈ Z ∧ q.2 ≠ p.2) := by
      intro q hq
      simp only [mem_image, mem_filter, mem_univ, true_and] at hq
      obtain ⟨w, hw, rfl⟩ := hq
      have hne : (!p.2) ≠ p.2 := by cases p.2 <;> simp
      simp only [mem_union, mem_filter, mem_univ, true_and]
      by_cases hd : D.Adj p.1 w
      · exact Or.inl (Or.inr ⟨hd, hne⟩)
      by_cases hz : w ∈ Z
      · exact Or.inr ⟨hz, hne⟩
      left; left
      refine ⟨hpW, ?_, hw, hd, hne.symm⟩
      simp only [cW, mem_filter, mem_univ, true_and]
      refine ⟨fun hb => ?_, hz⟩
      have := hbip hb _ _ hw
      rw [← hp.1 hb] at this
      revert this; cases p.2 <;> cases side w <;> simp
    have c1 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    rw [card_image_of_injective _ (fun a b h => by simpa using h)] at c1
    have e : #(univ.filter (H.Adj p.1)) = H.degree p.1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext; simp
    rw [e] at c1
    have c2 : (H.degree p.1 : ℝ) ≤ #(univ.filter fun q : V × Bool => cAdj H D bip side Z p q) +
        #(univ.filter fun q : V × Bool => D.Adj p.1 q.1 ∧ q.2 ≠ p.2) +
        #(univ.filter fun q : V × Bool => q.1 ∈ Z ∧ q.2 ≠ p.2) := by exact_mod_cast c1
    have := hmin p.1; have := hDn p; have := hZn p
    linarith
  · -- the cut, with the cheaper-shore placement of the deleted vertices
    intro X hX h1 h2
    set C := Cut.CovW bip side with hCdef
    set Zc := C.filter (fun p => p.1 ∈ Z) with hZcdef
    set Y := cW bip side Z \ X with hYdef
    have hWC : cW bip side Z ⊆ C := by
      intro q hq
      simp only [cW, hCdef, Cut.CovW, mem_filter, mem_univ, true_and] at hq ⊢
      exact hq.1
    have hXC : X ⊆ C := hX.trans hWC
    have hXZ : Disjoint X Zc := by
      rw [disjoint_left]; intro q hq hq'
      have := hX hq
      simp only [cW, mem_filter, mem_univ, true_and] at this
      simp only [hZcdef, mem_filter] at hq'
      exact this.2 hq'.2
    have hYZ : Disjoint Y Zc := by
      rw [disjoint_left]; intro q hq hq'
      have := (mem_sdiff.mp hq).1
      simp only [cW, mem_filter, mem_univ, true_and] at this
      simp only [hZcdef, mem_filter] at hq'
      exact this.2 hq'.2
    have hXY : Disjoint X Y := by
      rw [disjoint_left]; intro q hq hq'; exact (mem_sdiff.mp hq').2 hq
    have e1 : C \ (X ∪ Zc) = Y := by
      ext q
      have hqX : q ∈ X → (bip = true → q.2 = side q.1) ∧ q.1 ∉ Z := fun h => by
        have := hX h; simpa [cW] using this
      simp only [hYdef, hZcdef, hCdef, Cut.CovW, cW, mem_sdiff, mem_union, mem_filter, mem_univ,
        true_and]
      by_cases hz : q.1 ∈ Z <;> by_cases hx : q ∈ X <;> simp [hz, hx, hqX]
    have e2 : C \ X = Y ∪ Zc := by
      ext q
      have hqX : q ∈ X → (bip = true → q.2 = side q.1) ∧ q.1 ∉ Z := fun h => by
        have := hX h; simpa [cW] using this
      simp only [hYdef, hZcdef, hCdef, Cut.CovW, cW, mem_sdiff, mem_union, mem_filter, mem_univ,
        true_and]
      by_cases hz : q.1 ∈ Z <;> by_cases hx : q ∈ X <;> simp [hz, hx, hqX] <;> exact absurd hz (hqX hx).2
    have hc1 := hcut (X ∪ Zc) (union_subset hXC (filter_subset _ _))
      (h1.trans (by exact_mod_cast card_le_card subset_union_left)) (by rw [e1]; exact h2)
    have hc2 := hcut X hXC h1 (h2.trans (by rw [e2]; exact_mod_cast card_le_card subset_union_left))
    rw [e1, eC_sum, sum_union hXZ] at hc1
    rw [e2, eC_sum] at hc2
    have hsplit : ∀ p, (#((Y ∪ Zc).filter fun q => Cut.CovAdj H p q) : ℝ) =
        #(Y.filter fun q => Cut.CovAdj H p q) + #(Zc.filter fun q => Cut.CovAdj H p q) := by
      intro p
      rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hYZ)]; push_cast; rfl
    simp only [hsplit] at hc2
    rw [sum_add_distrib, eC_swap H X Zc] at hc2
    -- the deleted vertices see at most `Δ` each, and there are `≤ 2|Z|` of them in the cover
    have hZloss : ∑ q ∈ Zc, ((#(Y.filter fun p => Cut.CovAdj H q p) : ℝ) +
        #(X.filter fun p => Cut.CovAdj H q p)) ≤ 2 * δZ * Δ := by
      have hq : ∀ q ∈ Zc, ((#(Y.filter fun p => Cut.CovAdj H q p) : ℝ) +
          #(X.filter fun p => Cut.CovAdj H q p)) ≤ Δ := by
        intro q _
        have := covAdj_card_le H q (Y ∪ X)
        rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hXY.symm)] at this
        have h' : ((#(Y.filter fun p => Cut.CovAdj H q p) : ℕ) : ℝ) +
            #(X.filter fun p => Cut.CovAdj H q p) ≤ H.degree q.1 := by exact_mod_cast this
        exact h'.trans (hmax q.1)
      have hZc : (#Zc : ℝ) ≤ 2 * δZ := by
        have : Zc ⊆ Z ×ˢ (univ : Finset Bool) := by
          intro q hq; simp only [hZcdef, mem_filter] at hq; simp [hq.2]
        have h3 := card_le_card this
        rw [card_product, card_univ, Fintype.card_bool] at h3
        have : (#Zc : ℝ) ≤ #Z * 2 := by exact_mod_cast h3
        linarith
      calc _ ≤ ∑ _q ∈ Zc, Δ := sum_le_sum hq
        _ = #Zc * Δ := by rw [sum_const, nsmul_eq_mul]
        _ ≤ 2 * δZ * Δ := mul_le_mul_of_nonneg_right hZc hΔ0
    have hcut2 : τ * Δ ^ 2 - δZ * Δ ≤ ∑ p ∈ X, (#(Y.filter fun q => Cut.CovAdj H p q) : ℝ) := by
      have := sum_add_distrib (s := Zc) (f := fun q => (#(Y.filter fun p => Cut.CovAdj H q p) : ℝ))
        (g := fun q => (#(X.filter fun p => Cut.CovAdj H q p) : ℝ))
      linarith
    -- the deleted edges
    have hloss : ∀ p ∈ X, (#(Y.filter fun q => Cut.CovAdj H p q) : ℝ) ≤
        ∑ q ∈ Y, cA H D bip side Z p q + #(Y.filter fun q => D.Adj p.1 q.1 ∧ q.2 ≠ p.2) := by
      intro p hp
      rw [cA_sum]
      have hsub : Y.filter (fun q => Cut.CovAdj H p q) ⊆
          Y.filter (fun q => cAdj H D bip side Z p q) ∪
          Y.filter (fun q => D.Adj p.1 q.1 ∧ q.2 ≠ p.2) := by
        intro q hq
        rw [mem_filter] at hq
        simp only [mem_union, mem_filter]
        by_cases hd : D.Adj p.1 q.1
        · exact Or.inr ⟨hq.1, hd, fun e => hq.2.2 e.symm⟩
        · exact Or.inl ⟨hq.1, hX hp, (mem_sdiff.mp hq.1).1, hq.2.1, hd, hq.2.2⟩
      have := (card_le_card hsub).trans (card_union_le _ _)
      exact_mod_cast this
    have hDt := dpairs_le D X Y hXY
    have := sum_le_sum hloss
    rw [sum_add_distrib] at this
    linarith

/-- **`PathP2` from the shore cut in `Δ` units** (E3's `path_backB` with `n` blocks). -/
theorem pathP2_of_cutΔ (S : Setting V) (Δ τ m dH δD T δZ d cv θ Es kcs : ℝ) (n L Wmax : ℕ)
    (hcut : Cut.ShoreCutΔ S.H S.bip S.side Δ τ) (hΔ0 : 0 ≤ Δ)
    (hmin : ∀ v, dH ≤ S.H.degree v) (hmax : ∀ v, (S.H.degree v : ℝ) ≤ Δ)
    (hside : ∀ b, (#(univ.filter fun v => S.bip = true → S.side v = b) : ℝ) ≤ m) (hm : 0 < m)
    (hd : d ≤ dH - δD - δZ) (hcv : cv ≤ τ * Δ ^ 2 - T - δZ * Δ)
    (hθ0 : 0 < θ) (hEs0 : 0 < Es) (hEs : Es + 2 * θ * m ≤ cv) (hdθ : θ + Δ / 4 ≤ d) (hd0 : 0 ≤ d)
    (hk0 : 0 ≤ kcs) (hkc : kcs ^ 2 ≤ 4 * d ^ 2 - 8 * θ * m) (hsh : Δ / 4 ≤ kcs)
    (hcov : 2 * m < kcs + n * (2 * (d - θ) - Δ * (2 * θ * m) / Es) + (d - θ))
    (hL : Odd L) (hLn : 4 * n + 2 ≤ L) (hW : (Wmax : ℝ) + L + 1 < θ) :
    PathP2 S L δD T δZ Wmax := by
  intro D Z Wf hD hT hZ hWf u v huv hu hv hs
  have E := expG_of_cutΔ S.H D S.bip S.side S.bip_adj Δ τ m dH δD T δZ d cv Z hcut hΔ0 hmin hmax
    hside hm hD hT hZ hd hcv
  have hx : ((u, true) : V × Bool) ∈ cW S.bip S.side Z := by
    simp only [cW, mem_filter, mem_univ, true_and]
    exact ⟨fun hb => (hs hb).1.symm, hu⟩
  have hy : ((v, false) : V × Bool) ∈ cW S.bip S.side Z := by
    simp only [cW, mem_filter, mem_univ, true_and]
    exact ⟨fun hb => (hs hb).2.symm, hv⟩
  have hadj : ∀ p q, cA S.H D S.bip S.side Z p q ≠ 0 → cAdj S.H D S.bip S.side Z p q := by
    intro p q h
    by_contra hc; apply h; unfold cA; simp [hc]
  have hinj : ∀ p q q', cA S.H D S.bip S.side Z p q ≠ 0 → cA S.H D S.bip S.side Z p q' ≠ 0 →
      q.1 = q'.1 → q = q' := by
    intro p q q' h1 h2 he
    have a1 := (hadj p q h1).2.2.2.2
    have a2 := (hadj p q' h2).2.2.2.2
    refine Prod.ext he ?_
    revert a1 a2; cases p.2 <;> cases q.2 <;> cases q'.2 <;> simp
  have hΔ : ∀ p : V × Bool, ∑ y, cA S.H D S.bip S.side Z p y ≤ Δ := by
    intro p
    rw [cA_sum]
    have h1 : univ.filter (fun q => cAdj S.H D S.bip S.side Z p q) ⊆
        univ.filter (fun q => Cut.CovAdj S.H p q) := by
      intro q hq
      rw [mem_filter] at hq
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨hq.2.2.2.1, hq.2.2.2.2.2⟩
    have h2 := (card_le_card h1).trans (covAdj_card_le S.H p univ)
    exact le_trans (by exact_mod_cast h2) (hmax p.1)
  have hWf' : ((Wf.card : ℕ) : ℝ) + L + 1 < θ := by
    have : ((Wf.card : ℕ) : ℝ) ≤ Wmax := by exact_mod_cast hWf
    linarith
  obtain ⟨q, hq0, hqL, hqa, hqi, hqF⟩ := E.path_backB Prod.fst hinj hθ0 hΔ hΔ0 hEs0 hEs
    (by linarith) hd0 hk0 hkc hsh n hcov L hL hLn (u, true) (v, false) hx hy (by simp) huv Wf hWf'
  have hqadj : ∀ i < L, cAdj S.H D S.bip S.side Z (q i) (q (i + 1)) :=
    fun i hi => hadj _ _ (by rw [hqa i hi]; norm_num)
  refine ⟨fun i => (q i).1, fun i hi => (hqadj i hi).2.2.1, by simp [hq0], by simp [hqL],
    fun i j hi hj h => hqi i j hi hj h, fun i hi => (hqadj i hi).2.2.2.1,
    fun i h0 hi => hqF i h0 hi, ?_⟩
  intro i h0 hi
  have := (hqadj i hi).1
  simp only [cW, mem_filter, mem_univ, true_and] at this
  exact this.2

end GlueE

end OverfullExplicit.Palette.P9V

namespace OverfullExplicit.Palette.AbsGlue

open Finset
open scoped Classical
open OverfullExplicit.Palette.T8

noncomputable section

/-! ### The coefficient numerics -/

/-- the slack coefficient `ε = 2⁻⁴⁰` (absorbs every `O(1)` term once `Δ ≥ 2⁸⁰`) -/
def epsG : ℝ := 1 / 2 ^ 40

/-- the work coefficient: `T ≤ tG Δ²` with `T = 4LP + 10 n_R + 2N` -/
def tG (L : ℕ) (g eR eP : ℝ) : ℝ := 4 * L * eP + 10 * eR + 3 * g

/-- the deleted-vertex coefficient: `|Z| ≤ zG Δ`, `Z = T/θ_V + 2(a_c + cap_C)` -/
def zG (L : ℕ) (γ g eR eP cv cc : ℝ) : ℝ := tG L g eR eP / (cv - epsG) + 4 * γ + 2 * cc

/-- the minimum degree coefficient of the deleted cover -/
def dG (L : ℕ) (δ γ g eR eP cv cc : ℝ) : ℝ := 1 - δ - cv - zG L γ g eR eP cv cc

/-- **the per-branch numerics of the glue**, as coefficient inequalities (`Δ` units).
Parameters: `μ` (F's multiplicity), `L` (path length), `n` (blocks, `L ≥ 4n+2`), the cell data
`δ τ γ s`, F's export coefficients `g` (reserve degree `gD Δ ≤ gΔ`), `eX` (`B_X ≤ eX Δ`), `eB`
(`B ≤ eB Δ`), `eR` (`n_R ≤ eR Δ²`), `eP` (`P ≤ eP Δ²`), and the choices `cv` (`cap_V = cv Δ`), `cc`
(`cap_C = cc Δ`), `hs` (`h* = hs Δ`), `ℓ` (`λ = ℓ Δ`), `ms` (side bound `ms Δ`). -/
structure GlueC (μ L n : ℕ) (δ τ γ s g eX eB eR eP cv cc hs ℓ ms : ℝ) : Prop where
  hμ : μ ≤ 64
  hL : Odd L
  hL3 : 3 ≤ L
  hL15 : L ≤ 15
  hLn : 4 * n + 2 ≤ L
  hδ0 : 0 ≤ δ
  hδ1 : δ < 1
  hδℓ : δ ≤ ℓ
  hs0 : 0 < hs
  hsℓ : hs ≤ ℓ
  hγ0 : 0 ≤ γ
  hg0 : 0 ≤ g
  heX : 0 ≤ eX
  heB : 0 ≤ eB
  heR : 0 ≤ eR
  heP : 0 ≤ eP
  hs0' : 0 ≤ s
  hms : s ≤ ms * (2 - δ)
  hms0 : 0 < ms
  hms8 : ms ≤ 8
  kV : epsG < cv - g
  kC : epsG < cc - g
  fixV : (1 + μ) * (2 * eX + eB) + g ≤ cv
  fixC : (1 + μ * (((L : ℝ) - 1) / 2)) * eX + g ≤ cc
  psi : (2 * μ + 1) * eB < 1 - δ - γ / hs
  numV : tG L g eR eP / (cv - g - epsG) + γ / hs + epsG + 2 * eX + max cv cc < 1 - δ - γ
  numC : tG L g eR eP / (2 * (cc - g - epsG)) + epsG + 2 * eX + max cv cc < 1 - 2 * ℓ
  c0 : epsG + 2 * ℓ + 8 * hs + 5 * (cv + g + 2 * eX + eB) + tG L g eR eP / (2 * (cc - epsG)) < 1
  es : 1 / 2 ^ 25 ≤ τ - tG L g eR eP - zG L γ g eR eP cv cc - epsG
  hdθ : 1 / 4 + epsG ≤ dG L δ γ g eR eP cv cc
  hcov : 2 * ms + 12 * epsG < (3 + 2 * n) * dG L δ γ g eR eP cv cc

lemma epsG_pos : 0 < epsG := by unfold epsG; positivity

lemma epsG_D {D : ℝ} (hD : 2 ^ 80 ≤ D) : 2 ^ 40 ≤ epsG * D := by
  unfold epsG
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  norm_num at hD ⊢; linarith

/-- `a/b ≤ (x/y) D` from `a ≤ x D²`, `y D ≤ b` -/
lemma div_le_coef {a b x y D : ℝ} (hD : 0 < D) (hy : 0 < y) (ha : a ≤ x * D ^ 2) (hb : y * D ≤ b)
    (hx : 0 ≤ x) : a / b ≤ x / y * D := by
  have h1 : a / b ≤ (x * D ^ 2) / (y * D) := div_le_div₀ (by positivity) ha (by positivity) hb
  have h2 : (x * D ^ 2) / (y * D) = x / y * D := by field_simp
  linarith

section Num
variable {μ L n : ℕ} {δ τ γ s g eX eB eR eP cv cc hs ℓ ms : ℝ}
variable (hC : GlueC μ L n δ τ γ s g eX eB eR eP cv cc hs ℓ ms)
variable {D gd : ℝ} (hD : 2 ^ 80 ≤ D) (hgd0 : 0 ≤ gd) (hgd : gd ≤ g * D)
include hC hD hgd0 hgd

lemma n_fixV : (1 + (μ : ℝ)) * (2 * (eX * D) + eB * D) ≤ cv * D - gd := by
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have := mul_le_mul_of_nonneg_right hC.fixV hD0.le
  linarith

lemma n_fixC : (1 + (μ : ℝ) * (((L : ℝ) - 1) / 2)) * (eX * D) ≤ cc * D - gd := by
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have := mul_le_mul_of_nonneg_right hC.fixC hD0.le
  linarith

lemma n_markov : D * (γ * D) / (hs * D) = γ / hs * D := by
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have := hC.hs0
  field_simp

lemma n_psi : 2 * (μ : ℝ) * (eB * D) + eB * D < (1 - δ) * D - D * (γ * D) / (hs * D) := by
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  rw [n_markov hC hD hgd0 hgd]
  have := mul_lt_mul_of_pos_right hC.psi hD0
  linarith

lemma n_tG (hL3 : 3 ≤ L) : 6 * eP + 10 * eR ≤ tG L g eR eP ∧
    3 * (((L : ℝ) - 1) / 2) * eP + 5 * eR ≤ tG L g eR eP / 2 := by
  have hL : (3 : ℝ) ≤ L := by exact_mod_cast hL3
  have := hC.heP; have := hC.heR; have := hC.hg0
  unfold tG
  constructor <;> linarith [mul_le_mul_of_nonneg_right hL hC.heP]

lemma n_mu : (μ : ℝ) ≤ 64 := by exact_mod_cast hC.hμ

lemma n_Lr : (3 : ℝ) ≤ L ∧ (L : ℝ) ≤ 15 :=
  ⟨by exact_mod_cast hC.hL3, by exact_mod_cast hC.hL15⟩

lemma n_num6 : E4.Num6 μ (((L : ℝ) - 1) / 2) (hs * D) (cv * D - gd) (cc * D - gd)
    ((1 - δ) * D - γ * D) (D - 2 * (ℓ * D)) (eX * D) (6 * (eP * D ^ 2) + 10 * (eR * D ^ 2))
    (3 * (((L : ℝ) - 1) / 2) * (eP * D ^ 2) + 5 * (eR * D ^ 2)) (D * (γ * D) / (hs * D)) := by
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hε := epsG_D hD
  have hμ := n_mu hC hD hgd0 hgd
  have hμ0 : (0 : ℝ) ≤ μ := Nat.cast_nonneg _
  obtain ⟨hL3, hL15⟩ := n_Lr hC hD hgd0 hgd
  obtain ⟨hSV, hSC⟩ := n_tG hC hD hgd0 hgd hC.hL3
  have hω0 : 0 ≤ ((L : ℝ) - 1) / 2 := by linarith
  have hμω : (μ : ℝ) * (((L : ℝ) - 1) / 2) ≤ 64 * 7 := by
    have : ((L : ℝ) - 1) / 2 ≤ 7 := by linarith
    exact mul_le_mul hμ this hω0 (by norm_num)
  have kV := hC.kV; have kC := hC.kC
  have hgD : g * D - gd ≥ 0 := by linarith
  have hdenV : (cv - g - epsG) * D ≤ cv * D - gd - 2 * (1 + μ) := by linarith
  have hdenC : (cc - g - epsG) * D ≤ cc * D - gd - 2 * (1 + μ * (((L : ℝ) - 1) / 2)) := by linarith
  have hmax : max (cv * D - gd) (cc * D - gd) ≤ max cv cc * D := by
    apply max_le
    · linarith [mul_le_mul_of_nonneg_right (le_max_left cv cc) hD0.le]
    · linarith [mul_le_mul_of_nonneg_right (le_max_right cv cc) hD0.le]
  have ht0 : 0 ≤ tG L g eR eP := le_trans (by have := hC.heP; have := hC.heR; positivity) hSV
  rw [n_markov hC hD hgd0 hgd]
  refine ⟨by linarith, by linarith [mul_le_mul_of_nonneg_right kV.le hD0.le], by linarith [mul_le_mul_of_nonneg_right kC.le hD0.le, hμω], ?_, ?_⟩
  · have h1 : (6 * (eP * D ^ 2) + 10 * (eR * D ^ 2)) / (cv * D - gd - 2 * (1 + μ)) ≤
        tG L g eR eP / (cv - g - epsG) * D :=
      div_le_coef hD0 (by linarith) (by linarith [mul_le_mul_of_nonneg_right hSV (sq_nonneg D)]) hdenV ht0
    have h2 := mul_lt_mul_of_pos_right hC.numV hD0
    linarith
  · have h1 : (3 * (((L : ℝ) - 1) / 2) * (eP * D ^ 2) + 5 * (eR * D ^ 2)) /
        (cc * D - gd - 2 * (1 + μ * (((L : ℝ) - 1) / 2))) ≤ tG L g eR eP / 2 / (cc - g - epsG) * D :=
      div_le_coef hD0 (by linarith) (by linarith [mul_le_mul_of_nonneg_right hSC (sq_nonneg D)]) hdenC (by linarith)
    have e : tG L g eR eP / 2 / (cc - g - epsG) = tG L g eR eP / (2 * (cc - g - epsG)) := by
      rw [div_div]
    rw [e] at h1
    have h2 := mul_lt_mul_of_pos_right hC.numC hD0
    linarith

lemma n_c0 {Tb : ℝ} (hT : Tb ≤ tG L g eR eP * D ^ 2) (hT0 : 0 ≤ Tb) :
    (10 : ℝ) + (2 * (ℓ * D) + 8 * (hs * D)) + 10 * ((cv * D + (gd + (2 * (eX * D) + eB * D))) / 2) +
      (Tb / 2) / (cc * D - ((L : ℝ) + 1) * (10 / 2)) < D := by
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hε := epsG_D hD
  obtain ⟨hL3, hL15⟩ := n_Lr hC hD hgd0 hgd
  have kC := hC.kC; have := hC.hg0
  have ht0 : 0 ≤ tG L g eR eP := by
    unfold tG; have := hC.heP; have := hC.heR; positivity
  have h1 : (Tb / 2) / (cc * D - ((L : ℝ) + 1) * (10 / 2)) ≤ (tG L g eR eP / 2) / (cc - epsG) * D := by
    have := div_le_coef (a := Tb / 2) (x := tG L g eR eP / 2) hD0 (by linarith) (by linarith)
      (show (cc - epsG) * D ≤ cc * D - ((L : ℝ) + 1) * (10 / 2) by linarith) (by positivity)
    exact this
  have e : (tG L g eR eP / 2) / (cc - epsG) = tG L g eR eP / (2 * (cc - epsG)) := by
    rw [div_div, mul_comm]
  rw [e] at h1
  have h2 := mul_lt_mul_of_pos_right hC.c0 hD0
  linarith

lemma n_path {V : Type} [Fintype V] (S : Setting V) {Tb : ℝ} (hT : Tb ≤ tG L g eR eP * D ^ 2)
    (hT0 : 0 ≤ Tb)
    (hcut : Cut.ShoreCutΔ S.H S.bip S.side D τ) (hmin : ∀ v, (1 - δ) * D ≤ S.H.degree v)
    (hmax : ∀ v, (S.H.degree v : ℝ) ≤ D)
    (hside : ∀ b, (#(univ.filter fun v => S.bip = true → S.side v = b) : ℝ) ≤ ms * D) :
    PathP2 S L (cv * D) Tb (Tb / (cv * D - 4) + 2 * (2 * (γ * D) + cc * D)) (10 * (L + 2)) := by
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hε := epsG_D hD
  have hε0 := epsG_pos
  obtain ⟨hL3, hL15⟩ := n_Lr hC hD hgd0 hgd
  have kV := hC.kV; have hg0 := hC.hg0
  have ht0 : 0 ≤ tG L g eR eP := by
    unfold tG; have := hC.heP; have := hC.heR; positivity
  set t := tG L g eR eP with ht
  set z := zG L γ g eR eP cv cc with hz
  set dc := dG L δ γ g eR eP cv cc with hdc
  have hzdef : z = t / (cv - epsG) + 4 * γ + 2 * cc := rfl
  have hdcdef : dc = 1 - δ - cv - z := rfl
  set δZ := Tb / (cv * D - 4) + 2 * (2 * (γ * D) + cc * D) with hδZ
  have hZ1 : Tb / (cv * D - 4) ≤ t / (cv - epsG) * D :=
    div_le_coef hD0 (by linarith) hT (by linarith) ht0
  have hδZ_le : δZ ≤ z * D := by rw [hδZ, hzdef]; linarith
  set θ : ℝ := 11 * L + 22 with hθ
  have hθ0 : 0 < θ := by positivity
  have hθε : θ ≤ epsG * D := by linarith
  have hms0 := hC.hms0; have hms8 := hC.hms8
  have h2θm : 2 * θ * ms ≤ epsG * D := by linarith [mul_le_mul (by linarith : θ ≤ 187) hms8 hms0.le (by norm_num)]
  have h8θm : 8 * θ * ms ≤ epsG * D := by linarith [mul_le_mul (by linarith : θ ≤ 187) hms8 hms0.le (by norm_num)]
  have hes := hC.es
  rw [← ht, ← hz] at hes
  have hes0 : 0 < τ - t - z - epsG := lt_of_lt_of_le (by positivity) hes
  have hdθ := hC.hdθ
  rw [← hdc] at hdθ
  have hcov := hC.hcov
  rw [← hdc] at hcov
  have hn3 : (n : ℝ) ≤ 3 := by
    have := hC.hLn; have := hC.hL15
    have : n ≤ 3 := by omega
    exact_mod_cast this
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hQ : D * (2 * θ * (ms * D)) / ((τ - t - z - epsG) * D ^ 2) ≤ epsG * D := by
    have e : D * (2 * θ * (ms * D)) / ((τ - t - z - epsG) * D ^ 2) =
        2 * θ * ms / (τ - t - z - epsG) := by field_simp
    rw [e, div_le_iff₀ hes0]
    have h1 : 2 * θ * ms ≤ 2 * 187 * 8 := by
      have : θ ≤ 187 := by linarith
      linarith [mul_le_mul this hms8 hms0.le (by norm_num)]
    have h2 : (2 : ℝ) ^ 40 * (1 / 2 ^ 25) ≤ epsG * D * (τ - t - z - epsG) := by
      apply mul_le_mul hε hes (by positivity) (by positivity)
    norm_num at h2
    linarith
  refine P9V.pathP2_of_cutΔ S D τ (ms * D) ((1 - δ) * D) (cv * D) Tb δZ (dc * D)
    ((τ - t - z) * D ^ 2) θ ((τ - t - z - epsG) * D ^ 2) ((2 * dc - epsG) * D) n L (10 * (L + 2))
    hcut hD0.le hmin hmax hside (by positivity) ?_ ?_ hθ0 (by positivity) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    hC.hL hC.hLn ?_
  · have h := mul_le_mul_of_nonneg_right hδZ_le hD0.le
    rw [hdcdef]; linarith
  · have h := mul_le_mul_of_nonneg_right hδZ_le hD0.le
    have h' := mul_le_mul_of_nonneg_right hT (le_refl (0:ℝ))
    linarith
  · have h := mul_le_mul_of_nonneg_right h2θm hD0.le
    linarith
  · have h := mul_le_mul_of_nonneg_right hdθ hD0.le
    linarith
  · exact mul_nonneg (by linarith) hD0.le
  · exact mul_nonneg (by linarith) hD0.le
  · -- the core size
    have h1 : epsG ≤ epsG * (4 * dc - epsG) := by linarith [mul_le_mul_of_nonneg_left (by linarith : (1:ℝ) ≤ 4 * dc - epsG) hε0.le]
    have h5 := mul_le_mul_of_nonneg_right h1 (sq_nonneg D)
    have h2 := mul_le_mul_of_nonneg_right h8θm hD0.le
    have e1 : ((2 * dc - epsG) * D) ^ 2 = 4 * (dc * D) ^ 2 - epsG * (4 * dc - epsG) * D ^ 2 := by ring
    rw [e1]
    have e2 : epsG * D * D = epsG * D ^ 2 := by ring
    linarith
  · have h := mul_le_mul_of_nonneg_right (show 1 / 4 ≤ 2 * dc - epsG by linarith) hD0.le
    linarith
  · -- the cover
    have hblock : (2 * dc - 3 * epsG) * D ≤
        2 * (dc * D - θ) - D * (2 * θ * (ms * D)) / ((τ - t - z - epsG) * D ^ 2) := by
      linarith only [hQ, hθε]
    have hnb : (n : ℝ) * ((2 * dc - 3 * epsG) * D) ≤
        n * (2 * (dc * D - θ) - D * (2 * θ * (ms * D)) / ((τ - t - z - epsG) * D ^ 2)) :=
      mul_le_mul_of_nonneg_left hblock hn0
    have h3 : (2 * ms + 12 * epsG) * D < ((3 + 2 * n) * dc) * D := mul_lt_mul_of_pos_right hcov hD0
    have h4 : (n : ℝ) * epsG ≤ 3 * epsG := mul_le_mul_of_nonneg_right hn3 hε0.le
    have h4' := mul_le_mul_of_nonneg_right h4 hD0.le
    linarith only [hnb, h3, h4', hθε, hε]
  · push_cast; linarith

end Num

/-! ### The side bound of a balanced cell -/

section Side
variable {V : Type} [Fintype V]

lemma sum_card_side (S : Setting V) (b : Bool) :
    ∑ v ∈ univ.filter (fun v => S.side v = b), ((S.P v).card : ℝ) =
      ∑ c, (#(univ.filter fun v => S.side v = b ∧ c ∈ S.P v) : ℝ) := by
  have e1 : ∀ v, ((S.P v).card : ℝ) = ∑ c : Fin S.Δ, if c ∈ S.P v then (1 : ℝ) else 0 := by
    intro v
    rw [sum_boole]
    congr 2; ext c; simp
  simp only [e1]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_filter]

/-- each side of a balanced cell with cover `≤ sΔ` has `≤ ms Δ` vertices, `ms (2 - δ) ≥ s` -/
lemma side_le_of_bal (S : Setting V) {δ s ms : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hs0 : 0 ≤ s)
    (hms : s ≤ ms * (2 - δ))
    (hbal : S.Bal S.H.Adj (fun v c => c ∈ S.P v))
    (hP : ∀ v, (S.Δ : ℝ) ≤ (S.P v).card + δ * S.Δ)
    (hcov : ((Cut.CovW S.bip S.side).card : ℝ) ≤ s * S.Δ) :
    ∀ b, (#(univ.filter fun v => S.bip = true → S.side v = b) : ℝ) ≤ ms * S.Δ := by
  have hD0 : (0 : ℝ) ≤ S.Δ := Nat.cast_nonneg _
  have hms0 : 0 ≤ ms := by
    by_contra h; push Not at h
    have : ms * (2 - δ) < 0 := mul_neg_of_neg_of_pos h (by linarith)
    linarith
  have hs2 : s ≤ 2 * ms := by nlinarith
  intro b
  cases hb : S.bip
  · -- ordinary: both sides are `V`, the cover is `V × Bool`
    have e0 : univ.filter (fun v => false = true → S.side v = b) = univ := by
      ext v; simp
    rw [e0, card_univ]
    have hc : (Cut.CovW S.bip S.side).card = Fintype.card V * 2 := by
      unfold Cut.CovW
      rw [hb]
      simp
    rw [hc] at hcov
    push_cast at hcov
    have := mul_le_mul_of_nonneg_right hs2 hD0
    nlinarith
  · -- bipartite: the two sides carry the same palette mass
    simp only [forall_const]
    have hc : (Cut.CovW S.bip S.side).card = Fintype.card V := by
      unfold Cut.CovW
      rw [hb]
      simp only [forall_const]
      refine card_bij (fun p _ => p.1) (fun _ _ => mem_univ _) ?_ ?_
      · intro p hp q hq he
        simp only [mem_filter, mem_univ, true_and] at hp hq
        exact Prod.ext he (by rw [hp, hq, he])
      · intro v _
        exact ⟨(v, S.side v), by simp, rfl⟩
    rw [hc] at hcov
    have hcol : ∀ c, #(univ.filter fun v => S.side v = true ∧ c ∈ S.P v) =
        #(univ.filter fun v => S.side v = false ∧ c ∈ S.P v) := by
      intro c; have := hbal.2 c; rw [hb] at this; simpa using this
    have hmass : ∑ v ∈ univ.filter (fun v => S.side v = true), ((S.P v).card : ℝ) =
        ∑ v ∈ univ.filter (fun v => S.side v = false), ((S.P v).card : ℝ) := by
      rw [sum_card_side, sum_card_side]
      exact sum_congr rfl fun c _ => by rw [hcol c]
    have hup : ∀ b', ∑ v ∈ univ.filter (fun v => S.side v = b'), ((S.P v).card : ℝ) ≤
        #(univ.filter fun v => S.side v = b') * (S.Δ : ℝ) := by
      intro b'
      have : ∀ v, ((S.P v).card : ℝ) ≤ S.Δ := fun v => by
        have := card_le_univ (S.P v); rw [Fintype.card_fin] at this; exact_mod_cast this
      calc _ ≤ ∑ _v ∈ univ.filter (fun v => S.side v = b'), (S.Δ : ℝ) := sum_le_sum fun v _ => this v
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    have hlo : ∀ b', #(univ.filter fun v => S.side v = b') * ((1 - δ) * S.Δ) ≤
        ∑ v ∈ univ.filter (fun v => S.side v = b'), ((S.P v).card : ℝ) := by
      intro b'
      calc _ = ∑ _v ∈ univ.filter (fun v => S.side v = b'), ((1 - δ) * (S.Δ : ℝ)) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := sum_le_sum fun v _ => by have := hP v; linarith
    have htot : (#(univ.filter fun v => S.side v = true) : ℝ) +
        #(univ.filter fun v => S.side v = false) = Fintype.card V := by
      have := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun v => S.side v = true)
      have e : (univ : Finset V).filter (fun v => ¬ S.side v = true) =
          univ.filter (fun v => S.side v = false) := by ext v; simp
      rw [e, card_univ] at this
      exact_mod_cast this
    have key : ∀ b', (#(univ.filter fun v => S.side v = b') : ℝ) * ((2 - δ) * S.Δ) ≤
        Fintype.card V * S.Δ := by
      intro b'
      have h1 := hup true; have h2 := hup false; have h3 := hlo true; have h4 := hlo false
      cases b' <;> nlinarith
    have hV : (Fintype.card V : ℝ) * S.Δ ≤ ms * (2 - δ) * S.Δ * S.Δ := by
      have := mul_le_mul_of_nonneg_right (hcov.trans (mul_le_mul_of_nonneg_right hms hD0)) hD0
      linarith
    rcases hD0.lt_or_eq with hpos | hzero
    · have h := (key b).trans hV
      have h' : (#(univ.filter fun v => S.side v = b) : ℝ) * ((2 - δ) * S.Δ) ≤
          (ms * S.Δ) * ((2 - δ) * S.Δ) := by linarith
      exact le_of_mul_le_mul_right h' (mul_pos (by linarith) hpos)
    · rw [← hzero] at hcov ⊢
      have : (#(univ.filter fun v => S.side v = b) : ℝ) ≤ Fintype.card V := by
        exact_mod_cast card_le_univ _
      nlinarith

end Side

/-! ### The flow absorber's export (hypothesis) and the glue -/

/-- raise the numbers of an export record -/
def relaxX {V : Type} [Fintype V] {S : Setting V} {E : V → V → Prop} {C' : V → Fin S.Δ → Prop}
    (X : E4.AbsExport S E C') (B BX nR P : ℝ) (hB : X.B ≤ B) (hBX : X.BX ≤ BX) (hnR : X.nR ≤ nR)
    (hP : X.P ≤ P) : E4.AbsExport S E C' where
  c := X.c
  μ := X.μ
  m := X.m
  β := X.β
  C := X.C
  hG := X.hG
  hμ1 := X.hμ1
  B := B
  BX := BX
  nR := nR
  P := P
  hBX := fun x => (X.hBX x).trans hBX
  hBX0 := X.hBX0.trans hBX
  hB := fun w => (X.hB w).trans hB
  hnW := X.hnW.trans hB
  hnR := X.hnR.trans hnR
  hP := X.hP.trans (by linarith)

lemma tG_nonneg {μ L n : ℕ} {δ τ γ s g eX eB eR eP cv cc hs ℓ ms : ℝ}
    (hC : GlueC μ L n δ τ γ s g eX eB eR eP cv cc hs ℓ ms) : 0 ≤ tG L g eR eP := by
  unfold tG; have := hC.heP; have := hC.heR; have := hC.hg0; positivity

set_option maxHeartbeats 1000000 in
/-- **The glue**: `GlueC` and the flow absorber's export give the direct-partition absorber `Cut.AbsEB`, with vertex
degree `cv Δ`, colour degree `cc Δ` and `#R ≤ tG Δ²`. -/
theorem absEBn_of_glue {N μ L n : ℕ} {δ τ γ s g eX eB eR eP cv cc hs ℓ ms a : ℝ}
    {gD nA : ℕ → ℝ}
    (hN : 80 ≤ N) (hC : GlueC μ L n δ τ γ s g eX eB eR eP cv cc hs ℓ ms)
    (hg : ∀ Δ : ℕ, 2 ^ N ≤ Δ → 0 ≤ gD Δ ∧ gD Δ ≤ g * Δ)
    (hnA : ∀ Δ : ℕ, 2 ^ N ≤ Δ → nA Δ ≤ a * (Δ : ℝ) ^ 2)
    (hF : T4FSet.FExpA N gD a μ eB eX eR eP) :
    Cut.AbsEBn N δ τ γ s gD nA (fun Δ => cv * Δ) (fun Δ => cc * Δ)
      (fun Δ => tG L g eR eP * (Δ : ℝ) ^ 2) := by
  intro V _ deq H inst Δ P bip side hΔN hV hbip hcut hcovs hbalH hP hPc De Dc hDe hDc hDg hDbal
    hArc
  have hinst : inst = fun a c => Classical.propDecidable (H.Adj a c) := Subsingleton.elim _ _
  subst hinst
  have hdeq : deq = fun a c => Classical.propDecidable (a = c) := Subsingleton.elim _ _
  subst hdeq
  have hD : (2 : ℝ) ^ 80 ≤ (Δ : ℝ) := by
    have : 2 ^ 80 ≤ Δ := le_trans (Nat.pow_le_pow_right (by norm_num) hN) hΔN
    exact_mod_cast this
  have hD0 : (0 : ℝ) < Δ := lt_of_lt_of_le (by positivity) hD
  have ht0 := tG_nonneg hC
  have hcc0 : 0 < cc := by have := hC.kC; have := hC.hg0; have := epsG_pos; linarith
  obtain ⟨hgd0, hgd⟩ := hg Δ hΔN
  by_cases hVe : IsEmpty V
  · refine ⟨fun _ _ => False, fun _ _ => False, by simp, by simp, ⟨fun v => isEmptyElim v, ?_⟩,
      fun v => isEmptyElim v, fun c => ?_, ?_, ?_⟩
    · intro c; cases bip <;> simp
    · simp only [Set.setOf_false, Set.ncard_empty, Nat.cast_zero]; positivity
    · simp only [Set.setOf_false, Set.ncard_empty, Nat.cast_zero]; positivity
    · intro Je Jc hJe hJc _
      exact ⟨fun u => isEmptyElim u, fun u => isEmptyElim u, fun u => isEmptyElim u,
        fun v => isEmptyElim v⟩
  obtain ⟨v0⟩ : Nonempty V := not_isEmpty_iff.mp hVe
  let S : Setting V := ⟨H, Δ, P, bip, side, hbip⟩
  have hbalI : ∀ E C, Bridges.Pal.Bal bip side E C ↔ S.Bal E C := by
    intro E C
    simp only [Bridges.Pal.Bal, Setting.Bal, T2.ncard_filter]
    rfl
  have hSub : S.Sub De Dc := ⟨fun u v h => ⟨(hDe u v h).2, (hDe u v h).1⟩, hDc⟩
  have hDgS : S.Dg De Dc (gD Δ) := by
    simp only [Bridges.Pal.Dg, T2.ncard_filter] at hDg
    exact hDg
  have hArc' : ((#(univ.filter fun p : V × V => De p.1 p.2) +
      #(univ.filter fun q : V × Fin S.Δ => Dc q.1 q.2) : ℕ) : ℝ) ≤ a * (S.Δ : ℝ) ^ 2 := by
    have h1 := hnA Δ hΔN
    unfold Cut.arcs at hArc
    push_cast
    exact hArc.trans h1
  obtain ⟨X, hXμ, hXB, hXBX, hXnR, hXP⟩ :=
    hF V S De Dc hΔN hV hSub ((hbalI _ _).1 hDbal) hDgS hArc'
  set D : ℝ := (Δ : ℝ) with hDdef
  set gd := gD Δ with hgddef
  set X' := relaxX X (eB * D) (eX * D) (eR * D ^ 2) (eP * D ^ 2) hXB hXBX hXnR hXP with hX'
  have hX'μ : X'.μ = μ := hXμ
  set Tb := E4.budT X' L (3 / 2 * D * gd) with hTbdef
  have hTb : Tb = 4 * L * (eP * D ^ 2) + 10 * (eR * D ^ 2) + 2 * (3 / 2 * D * gd) := rfl
  have hL3 : (3 : ℝ) ≤ L := by exact_mod_cast hC.hL3
  have hTb0 : 0 ≤ Tb := by
    rw [hTb]; have := hC.heP; have := hC.heR; positivity
  have hTbt : Tb ≤ tG L g eR eP * D ^ 2 := by
    rw [hTb]; unfold tG
    have := mul_le_mul_of_nonneg_left hgd hD0.le
    linarith
  -- palette facts
  have hdegP : ∀ v, H.degree v = (P v).card := fun v => (hP v).1.symm
  have hdeg : ∀ v, (1 - δ) * D ≤ S.H.degree v := by
    intro v
    show (1 - δ) * D ≤ H.degree v
    rw [hdegP]; have := (hP v).2; linarith
  have hmax : ∀ v, (S.H.degree v : ℝ) ≤ D := by
    intro v
    show (H.degree v : ℝ) ≤ Δ
    rw [hdegP]
    have := card_le_univ (P v); rw [Fintype.card_fin] at this; exact_mod_cast this
  have hside := side_le_of_bal S hC.hδ0 hC.hδ1 hC.hs0' hC.hms ((hbalI _ _).1 hbalH)
    (fun v => (hP v).2) hcovs
  have hpath := n_path hC hD hgd0 hgd S hTbt hTb0 hcut hdeg hmax hside
  -- the budget
  have hcA : (1 - δ) * D ≤ (#(univ.filter fun u => S.inA u) : ℝ) := by
    have hδ1 := hC.hδ1
    obtain ⟨u, hu⟩ : ∃ u, bip = false ∨ side u = false := by
      by_cases h1 : bip = false
      · exact ⟨v0, Or.inl h1⟩
      by_cases h2 : side v0 = false
      · exact ⟨v0, Or.inr h2⟩
      have hpos : 0 < H.degree v0 := by
        have := hdeg v0
        have : (0 : ℝ) < H.degree v0 := lt_of_lt_of_le (by nlinarith) this
        exact_mod_cast this
      obtain ⟨w, hw⟩ := (H.degree_pos_iff_exists_adj v0).mp hpos
      have hb : bip = true := by simpa using h1
      have := hbip hb v0 w hw
      refine ⟨w, Or.inr ?_⟩
      revert this h2; cases side v0 <;> cases side w <;> simp
    have hsub : univ.filter (H.Adj u) ⊆ univ.filter fun u => S.inA u := by
      intro w hw
      simp only [mem_filter, mem_univ, true_and] at hw ⊢
      show bip = false ∨ side w = true
      rcases hu with h | h
      · exact Or.inl h
      · cases hb : bip
        · exact Or.inl rfl
        · have := hbip hb u w hw
          rw [h] at this
          exact Or.inr (by simpa using this)
    have e : #(univ.filter (H.Adj u)) = H.degree u := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext; simp
    have h1 := card_le_card hsub
    rw [e] at h1
    have h2 := hdeg u
    have h3 : (H.degree u : ℝ) ≤ #(univ.filter fun u => S.inA u) := by exact_mod_cast h1
    exact h2.trans h3
  have hacs : ∀ k, (#(univ.filter fun v => S.inA v ∧ k ∉ S.P v) : ℝ) ≤ γ * D ∧
      (#(univ.filter fun v => S.inB v ∧ k ∉ S.P v) : ℝ) ≤ γ * D := by
    intro k
    have h := hPc k
    simp only [T2.ncard_filter] at h
    have e1 : univ.filter (fun v => S.inA v ∧ k ∉ S.P v) =
        univ.filter (fun v => (bip = true → side v = true) ∧ k ∉ P v) := by
      ext v; simp only [mem_filter, mem_univ, true_and]
      cases hb : bip <;> simp [Setting.inA, S, hb]
    have e2 : univ.filter (fun v => S.inB v ∧ k ∉ S.P v) =
        univ.filter (fun v => (bip = true → side v = false) ∧ k ∉ P v) := by
      ext v; simp only [mem_filter, mem_univ, true_and]
      cases hb : bip <;> simp [Setting.inB, S, hb]
    rw [e1, e2]
    exact h
  have hlam : ∀ v, E4.hdef S v ≤ ℓ * D := by
    intro v
    unfold E4.hdef
    have e := card_filter_add_card_filter_not (s := (univ : Finset (Fin Δ))) (fun k => k ∈ P v)
    have e2 : (univ : Finset (Fin Δ)).filter (fun k => k ∈ P v) = P v := by ext; simp
    rw [e2, card_univ, Fintype.card_fin] at e
    have e3 : (#(univ.filter fun k => k ∉ S.P v) : ℝ) = Δ - (P v).card := by
      have : (#(univ.filter fun k => k ∉ P v) : ℝ) + (P v).card = Δ := by exact_mod_cast (by omega : _)
      show (#(univ.filter fun k => k ∉ P v) : ℝ) = Δ - (P v).card
      linarith
    rw [e3]
    have := (hP v).2
    have := mul_le_mul_of_nonneg_right hC.hδℓ hD0.le
    linarith
  have hε := epsG_D hD
  have hε0 := epsG_pos
  have hb : E4.BudgetE4s S X' L gd gd (3 / 2 * D * gd) (cv * D) (cc * D) (cv * D - 4)
      (cc * D - ((L : ℝ) + 1) * (10 / 2)) (hs * D) (ℓ * D) (γ * D) ((1 - δ) * D) :=
    { hL := hC.hL
      hL3 := hC.hL3
      hdeg := hdeg
      hcA := hcA
      hacs := hacs
      hlam := hlam
      hs0 := mul_pos hC.hs0 hD0
      hac0 := by have := hC.hγ0; positivity
      hgD := hgd0
      hsl := mul_le_mul_of_nonneg_right hC.hsℓ hD0.le
      fixV := by rw [hX'μ]; exact n_fixV hC hD hgd0 hgd
      fixC := by rw [hX'μ]; exact n_fixC hC hD hgd0 hgd
      psi := by rw [hX'μ]; exact n_psi hC hD hgd0 hgd
      num6 := by rw [hX'μ]; exact n_num6 hC hD hgd0 hgd
      θV0 := by have := hC.kV; have := hC.hg0; linarith [mul_le_mul_of_nonneg_right (by linarith : epsG ≤ cv) hD0.le, epsG_D hD]
      θC0 := by
        have := hC.kC; have := hC.hg0; have := hC.hL15
        have : (L : ℝ) ≤ 15 := by exact_mod_cast hC.hL15
        linarith [mul_le_mul_of_nonneg_right (by linarith : epsG ≤ cc) hD0.le, epsG_D hD]
      capVθ := by linarith
      capCθ := by linarith
      c0 := n_c0 hC hD hgd0 hgd hTbt hTb0
      path := hpath }
  -- the reserve's sizes
  have hDv : ∀ v, (T8.deg8 S De Dc v : ℝ) ≤ gd := by
    intro v; unfold T8.deg8; push_cast; exact hDgS.1 v
  have hDc' : ∀ k, (T8.cdeg8 S Dc k : ℝ) ≤ gd := fun k => hDgS.2 k
  have hsumE : tot De = ∑ v, #(univ.filter fun w => De v w) := by
    unfold tot; rw [Finset.card_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun v _ => ?_
    rw [Finset.card_filter]
  have hsumC : #(univ.filter fun p : V × Fin S.Δ => Dc p.1 p.2) =
      ∑ v, #(univ.filter fun c : Fin S.Δ => Dc v c) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun v _ => ?_
    rw [Finset.card_filter]
  have hsumC' : #(univ.filter fun p : V × Fin S.Δ => Dc p.1 p.2) =
      ∑ c : Fin S.Δ, #(univ.filter fun v => Dc v c) := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun c _ => ?_
    rw [Finset.card_filter]
  have hDt : ((tot De : ℕ) : ℝ) + #(univ.filter fun p : V × Fin S.Δ => Dc p.1 p.2) ≤
      2 * (3 / 2 * D * gd) := by
    rw [hsumE, hsumC]
    push_cast
    rw [← sum_add_distrib]
    calc ∑ v, ((#(univ.filter fun w => De v w) : ℝ) + #(univ.filter fun c : Fin S.Δ => Dc v c))
        ≤ ∑ _v : V, gd := sum_le_sum fun v _ => hDgS.1 v
      _ = Fintype.card V * gd := by simp
      _ ≤ 3 * D * gd := mul_le_mul_of_nonneg_right hV.le hgd0
      _ = 2 * (3 / 2 * D * gd) := by ring
  have hDcN : (#(univ.filter fun p : V × Fin S.Δ => Dc p.1 p.2) : ℝ) ≤ 3 / 2 * D * gd := by
    rw [hsumC']
    push_cast
    calc ∑ c : Fin S.Δ, (#(univ.filter fun v => Dc v c) : ℝ) ≤ ∑ _c : Fin S.Δ, gd :=
          sum_le_sum fun c _ => hDgS.2 c
      _ = D * gd := by simp [D]; exact Or.inl rfl
      _ ≤ 3 / 2 * D * gd := by linarith [mul_nonneg hD0.le hgd0]
  obtain ⟨Re, Rc, hRs, hRb, hRe, hRc, hRd, hRt, hRJ⟩ :=
    E4.t8Ps S X' L hb hSub hDv hDc' hDt hDcN
  refine ⟨Re, Rc, fun u v h => ⟨(hRs.1 u v h).2, (hRs.1 u v h).1, hRe u v h⟩,
    fun v c h => ⟨hRs.2 v c h, hRc v c h⟩, (hbalI _ _).2 hRb, ?_, ?_, ?_, ?_⟩
  · intro v
    simp only [T2.ncard_filter]
    exact hRd.1 v
  · intro c
    simp only [T2.ncard_filter]
    exact hRd.2 c
  · have e : ({p : V × V | Re p.1 p.2}.ncard : ℝ) = (tot Re : ℝ) := by
      unfold tot; rw [T2.ncard_filter]
    rw [e]
    exact hRt.trans hTbt
  · intro Je Jc hJ1 hJ2 hJb
    exact hRJ Je Jc ⟨fun u v h => ⟨(hDe u v (hJ1 u v h).2).2, (hJ1 u v h).1⟩,
      fun v c h => hDc v c (hJ2 v c h)⟩ ((hbalI _ _).1 hJb) (fun u v h => (hJ1 u v h).2) hJ2

/-! ### Box numerics: `GlueC` from its values at the extremes -/

/-- the coefficient conditions at the extreme values `δm, γm, τm, sm` (cell) and `gm, Xm, Bm, tm`
(F's export: `g`, `eX`, `eB`, the work `tG`) -/
structure BoxC (μ L n : ℕ) (δm τm γm sm gm Xm Bm tm cv cc hs ℓ ms : ℝ) : Prop where
  hμ : μ ≤ 64
  hL : Odd L
  hL3 : 3 ≤ L
  hL15 : L ≤ 15
  hLn : 4 * n + 2 ≤ L
  hδ1 : δm < 1
  hδℓ : δm ≤ ℓ
  hs0 : 0 < hs
  hsℓ : hs ≤ ℓ
  hms : sm ≤ ms * (2 - δm)
  hms0 : 0 < ms
  hms8 : ms ≤ 8
  kV : epsG < cv - gm
  kC : epsG < cc - gm
  fixV : (1 + μ) * (2 * Xm + Bm) + gm ≤ cv
  fixC : (1 + μ * (((L : ℝ) - 1) / 2)) * Xm + gm ≤ cc
  psi : (2 * μ + 1) * Bm < 1 - δm - γm / hs
  numV : tm / (cv - gm - epsG) + γm / hs + epsG + 2 * Xm + max cv cc < 1 - δm - γm
  numC : tm / (2 * (cc - gm - epsG)) + epsG + 2 * Xm + max cv cc < 1 - 2 * ℓ
  c0 : epsG + 2 * ℓ + 8 * hs + 5 * (cv + gm + 2 * Xm + Bm) + tm / (2 * (cc - epsG)) < 1
  es : 1 / 2 ^ 25 ≤ τm - tm - (tm / (cv - epsG) + 4 * γm + 2 * cc) - epsG
  hdθ : 1 / 4 + epsG ≤ 1 - δm - cv - (tm / (cv - epsG) + 4 * γm + 2 * cc)
  hcov : 2 * ms + 12 * epsG < (3 + 2 * n) * (1 - δm - cv - (tm / (cv - epsG) + 4 * γm + 2 * cc))

theorem glueC_of_box {μ L n : ℕ} {δ τ γ s g eX eB eR eP δm τm γm sm gm Xm Bm tm cv cc hs ℓ ms : ℝ}
    (hB : BoxC μ L n δm τm γm sm gm Xm Bm tm cv cc hs ℓ ms)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ δm) (hτ : τm ≤ τ) (hγ0 : 0 ≤ γ) (hγ : γ ≤ γm) (hss0 : 0 ≤ s)
    (hss : s ≤ sm) (hg0 : 0 ≤ g) (hg : g ≤ gm) (hX0 : 0 ≤ eX) (hX : eX ≤ Xm) (hB0 : 0 ≤ eB)
    (hBm : eB ≤ Bm) (hR0 : 0 ≤ eR) (hP0 : 0 ≤ eP) (ht : tG L g eR eP ≤ tm) :
    GlueC μ L n δ τ γ s g eX eB eR eP cv cc hs ℓ ms := by
  have hε := epsG_pos
  have ht0 : 0 ≤ tG L g eR eP := by unfold tG; positivity
  have htm : 0 ≤ tm := ht0.trans ht
  have hμ0 : (0 : ℝ) ≤ μ := Nat.cast_nonneg _
  have hL3 : (3 : ℝ) ≤ L := by exact_mod_cast hB.hL3
  have kV := hB.kV; have kC := hB.kC; have hs1 := hB.hs0
  have hγs : γ / hs ≤ γm / hs := div_le_div_of_nonneg_right (by linarith) hs1.le
  have hzV : tG L g eR eP / (cv - epsG) ≤ tm / (cv - epsG) :=
    div_le_div_of_nonneg_right ht (by linarith)
  have hz : zG L γ g eR eP cv cc ≤ tm / (cv - epsG) + 4 * γm + 2 * cc := by
    unfold zG; linarith
  have hd : 1 - δm - cv - (tm / (cv - epsG) + 4 * γm + 2 * cc) ≤ dG L δ γ g eR eP cv cc := by
    unfold dG; linarith
  have hn0 : (0 : ℝ) ≤ 3 + 2 * n := by positivity
  refine ⟨hB.hμ, hB.hL, hB.hL3, hB.hL15, hB.hLn, hδ0, by linarith [hB.hδ1], by linarith [hB.hδℓ],
    hs1, hB.hsℓ, hγ0, hg0, hX0, hB0, hR0, hP0, hss0, ?_, hB.hms0, hB.hms8, by linarith,
    by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by linarith [hB.hdθ], ?_⟩
  · have := hB.hms; have := hB.hms0; linarith [mul_le_mul_of_nonneg_left hδ (le_of_lt hB.hms0)]
  · have := hB.fixV; linarith [mul_le_mul_of_nonneg_left hX hμ0, mul_le_mul_of_nonneg_left hBm hμ0]
  · have := hB.fixC
    have : (0 : ℝ) ≤ 1 + μ * (((L : ℝ) - 1) / 2) := by
      have : (0 : ℝ) ≤ ((L : ℝ) - 1) / 2 := by linarith
      positivity
    linarith [mul_le_mul_of_nonneg_left hX this]
  · have := hB.psi; linarith [mul_le_mul_of_nonneg_left hBm hμ0]
  · have h1 : tG L g eR eP / (cv - g - epsG) ≤ tm / (cv - gm - epsG) :=
      div_le_div₀ htm ht (by linarith) (by linarith)
    have := hB.numV; linarith
  · have h1 : tG L g eR eP / (2 * (cc - g - epsG)) ≤ tm / (2 * (cc - gm - epsG)) :=
      div_le_div₀ htm ht (by linarith) (by linarith)
    have := hB.numC; linarith
  · have h1 : tG L g eR eP / (2 * (cc - epsG)) ≤ tm / (2 * (cc - epsG)) :=
      div_le_div_of_nonneg_right ht (by linarith)
    have := hB.c0; linarith
  · have := hB.es; linarith
  · have := hB.hcov
    have := mul_le_mul_of_nonneg_left hd hn0
    linarith

/-- `AbsEBn` is monotone in its outputs -/
theorem absEBn_mono {N : ℕ} {δ τ γ s : ℝ} {gD nA rV rC rT rV' rC' rT' : ℕ → ℝ}
    (h : Cut.AbsEBn N δ τ γ s gD nA rV rC rT) (hV : ∀ Δ, rV Δ ≤ rV' Δ) (hC : ∀ Δ, rC Δ ≤ rC' Δ)
    (hT : ∀ Δ, rT Δ ≤ rT' Δ) : Cut.AbsEBn N δ τ γ s gD nA rV' rC' rT' := by
  intro V _ _ H _ Δ P bip side h1 h2 h3 h4 h5 h6 h7 h8 De Dc h9 h10 h11 h12 h13
  obtain ⟨Re, Rc, a1, a2, a3, a4, a5, a6, a7⟩ :=
    h V H Δ P bip side h1 h2 h3 h4 h5 h6 h7 h8 De Dc h9 h10 h11 h12 h13
  exact ⟨Re, Rc, a1, a2, a3, fun v => (a4 v).trans (hV Δ), fun c => (a5 c).trans (hC Δ),
    a6.trans (hT Δ), a7⟩

/-! ### The direct-partition branches (`t8Ps`, per-side misses; `μ = 24`, `eX ≤ 10 g_max`; per branch the
reserve fraction `g ≤ g_max`, `eB ≤ .0023`, the work `tG L g eR eP ≤ t_max`).
Overfull `k = 2^24`, dense `k = 2^18`.  All vertex caps are `.06Δ`. -/

end

end OverfullExplicit.Palette.AbsGlue
