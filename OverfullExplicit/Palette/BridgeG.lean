import OverfullExplicit.Partition.Partition

/-!
# Parametric backwards path lemma

`BridgeH1.Exp32` (min degree `63m/200`, shores `m/40`, cut `t m²/2`, core `31m/50`, six triples, `L ≥ 19`)
with all numerical constants turned into hypotheses.

`ExpG a W side m d sh cv`: a 0/1 symmetric bipartite weight on `W` (sides `≤ m`, minimum degree `d`) with
cut `≥ cv` between any `X, W \ X` with `|X|, |W \ X| ≥ sh`.

* `ExpG.full_of_small` needs `θ + sh ≤ d`;
* `ExpG.core`: `4d² − 8θm ≤ |K|²` (so `|K| ≥ 2√(d² − 2θm)`);
* `ExpG.triple`: needs `8θm ≤ cv`, `0 < θ`; gives `3(d − θ) ≤ 4|S \ P|`;
* `ExpG.fullN`: `n` triples (`3n` layers) cover `W` when `2m < kcs + n·3(d − θ)/4`;
* `ExpG.path_back`: paths of every odd length `L ≥ 3n + 1`, interior keys avoiding `Fb`, `|Fb| + L + 1 < θ`.

For `Exp32`: `sh = m/40`, `cv = t m²/2`, `θ = t m/16`, `kcs = 31m/50`, `n = 6`.
-/

namespace OverfullExplicit.Palette.P9G

open Finset
open OverfullExplicit.Partition.SparsePartition

section P9G

variable {V : Type*} [Fintype V] [DecidableEq V]

structure ExpG (a : V → V → ℝ) (W : Finset V) (side : V → Bool) (m d sh cv : ℝ) : Prop where
  a01 : ∀ x y, a x y = 0 ∨ a x y = 1
  symm : ∀ x y, a x y = a y x
  supp : ∀ x y, a x y ≠ 0 → x ∈ W ∧ y ∈ W ∧ side x ≠ side y
  side_le : ∀ b, ((W.filter fun x => side x = b).card : ℝ) ≤ m
  degL : ∀ v ∈ W, d ≤ ∑ y, a v y
  m0 : 0 < m
  cut : ∀ X ⊆ W, sh ≤ X.card → sh ≤ (W \ X).card → cv ≤ ∑ p ∈ X, ∑ q ∈ W \ X, a p q

variable {a : V → V → ℝ} {W : Finset V} {side : V → Bool} {m d sh cv : ℝ}

theorem ExpG.a0 (E : ExpG a W side m d sh cv) (x y : V) : 0 ≤ a x y := by
  rcases E.a01 x y with h | h <;> rw [h] <;> norm_num

theorem ExpG.a1 (E : ExpG a W side m d sh cv) (x y : V) : a x y ≤ 1 := by
  rcases E.a01 x y with h | h <;> rw [h] <;> norm_num

/-- all the weight at a vertex of side `!b` goes to side `b`. -/
theorem ExpG.sum_to_side (E : ExpG a W side m d sh cv) (b : Bool) (p : V)
    (hp : side p = !b) :
    ∑ q ∈ W.filter (fun x => side x = b), a p q = ∑ q, a p q := by
  apply sum_subset (subset_univ _)
  intro q _ hq
  by_contra hne
  apply hq
  obtain ⟨_, hq1, hs⟩ := E.supp p q hne
  rw [mem_filter]
  refine ⟨hq1, ?_⟩
  rw [hp] at hs
  revert hs; cases b <;> cases side q <;> simp

theorem ExpG.Tset_sub (E : ExpG a W side m d sh cv) {θ : ℝ} (hθ : 0 < θ) (R : Finset V) :
    Tset a θ R ⊆ W := by
  intro y hy
  have hy' : θ ≤ ∑ z ∈ R, a y z := (mem_filter.mp hy).2
  obtain ⟨z, _, hz⟩ : ∃ z ∈ R, a y z ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [sum_eq_zero hcon] at hy'
    linarith
  exact (E.supp y z hz).1

theorem ExpG.Kseq_sub (E : ExpG a W side m d sh cv) {θ : ℝ} (hθ : 0 < θ) {K : Finset V}
    (hK : K ⊆ W) (i : ℕ) : Kseq a θ K i ⊆ W := by
  induction i with
  | zero => exact hK
  | succ i ih => exact union_subset ih (E.Tset_sub hθ _)

theorem ExpG.card_W (E : ExpG a W side m d sh cv) : (W.card : ℝ) ≤ 2 * m := by
  have h1 : W ⊆ W.filter (fun x => side x = true) ∪ W.filter (fun x => side x = false) := by
    intro x hx
    cases hs : side x <;> simp [hx, hs]
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  have h3 : (W.card : ℝ) ≤ (W.filter (fun x => side x = true)).card +
      (W.filter (fun x => side x = false)).card := by exact_mod_cast h2
  have := E.side_le true
  have := E.side_le false
  linarith

/-- the weight from `v` to vertices outside `R` is at most `|W \ R|` -/
theorem ExpG.sum_compl_le (E : ExpG a W side m d sh cv) (v : V) (R : Finset V) :
    ∑ z ∈ univ \ R, a v z ≤ ((W \ R).card : ℝ) := by
  calc ∑ z ∈ univ \ R, a v z = ∑ z ∈ W \ R, a v z := by
        symm
        apply sum_subset
        · intro z hz; exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hz).2⟩
        · intro z hz hzW
          by_contra hne
          exact hzW (mem_sdiff.mpr ⟨(E.supp v z hne).2.1, (mem_sdiff.mp hz).2⟩)
    _ ≤ ∑ _z ∈ W \ R, (1 : ℝ) := sum_le_sum fun z _ => E.a1 v z
    _ = (W \ R).card := by simp

/-- the weight into a set is at most its size -/
theorem ExpG.sum_le_card (E : ExpG a W side m d sh cv) (v : V) (R : Finset V) :
    ∑ z ∈ R, a v z ≤ (R.card : ℝ) := by
  calc ∑ z ∈ R, a v z ≤ ∑ _z ∈ R, (1 : ℝ) := sum_le_sum fun z _ => E.a1 v z
    _ = R.card := by simp

/-- if fewer than `sh` vertices of `W` are outside `R` and `θ + sh ≤ d`, then every vertex of `W` is in `Tset R` -/
theorem ExpG.full_of_small (E : ExpG a W side m d sh cv) {θ : ℝ} (hθ : θ + sh ≤ d)
    (R : Finset V) (hR : ((W \ R).card : ℝ) < sh) : W ⊆ Tset a θ R := by
  intro v hv
  rw [Tset, mem_filter]
  refine ⟨mem_univ _, ?_⟩
  have hsplit : ∑ z ∈ univ \ R, a v z + ∑ z ∈ R, a v z = ∑ z, a v z := sum_sdiff (subset_univ R)
  have := E.sum_compl_le v R
  have := E.degL v hv
  linarith

/-- bipartite bound: `2 e(K, K) ≤ |K|²` -/
theorem ExpG.two_sum_le_sq (E : ExpG a W side m d sh cv) (K : Finset V) :
    2 * ∑ p ∈ K, ∑ q ∈ K, a p q ≤ (K.card : ℝ) ^ 2 := by
  set K1 := K.filter (fun q => side q = true) with hK1
  set K2 := K.filter (fun q => ¬ side q = true) with hK2
  have hc : K1.card + K2.card = K.card := card_filter_add_card_filter_not _
  have hdeg : ∀ p ∈ K, ∑ q ∈ K, a p q ≤ ((K.filter fun q => side q ≠ side p).card : ℝ) := by
    intro p _
    rw [← sum_filter_of_ne (p := fun q => side q ≠ side p)]
    · exact E.sum_le_card p _
    · intro q _ hne hs; exact (E.supp p q hne).2.2 hs.symm
  rw [← sum_filter_add_sum_filter_not K (fun p => side p = true)]
  have s1 : ∑ p ∈ K1, ∑ q ∈ K, a p q ≤ ∑ _p ∈ K1, (K2.card : ℝ) := by
    apply sum_le_sum; intro p hp
    have hps := (mem_filter.mp hp).2
    refine (hdeg p (mem_filter.mp hp).1).trans (le_of_eq ?_)
    congr 2
    ext q; simp [K2, hps]
  have s2 : ∑ p ∈ K2, ∑ q ∈ K, a p q ≤ ∑ _p ∈ K2, (K1.card : ℝ) := by
    apply sum_le_sum; intro p hp
    have hps := (mem_filter.mp hp).2
    refine (hdeg p (mem_filter.mp hp).1).trans (le_of_eq ?_)
    congr 2
    ext q; simp only [K1, mem_filter]
    revert hps; cases side p <;> cases side q <;> simp
  rw [sum_const, nsmul_eq_mul] at s1 s2
  have hc' : (K1.card : ℝ) + K2.card = K.card := by exact_mod_cast hc
  rw [← hc']
  nlinarith [sq_nonneg ((K1.card : ℝ) - K2.card)]

/-- **Parametric core**: a set `K` with `4d² − 8θm ≤ |K|²`, each vertex with `≥ θ` weight into `K`, whose
vertices on the side opposite to `x` are neighbours of `x`. -/
theorem ExpG.core (E : ExpG a W side m d sh cv) {θ : ℝ} (hθ0 : 0 ≤ θ) (hd0 : 0 ≤ d)
    (x : V) (hx : x ∈ W) :
    ∃ K ⊆ W, (∀ v ∈ K, θ ≤ ∑ u ∈ K, a v u) ∧ 4 * d ^ 2 - 8 * θ * m ≤ (K.card : ℝ) ^ 2 ∧
      ∀ v ∈ K, side v ≠ side x → a x v = 1 := by
  set N := W.filter (fun v => a x v ≠ 0) with hN
  set Cs := W.filter (fun v => side v = side x) with hCs
  set C := W.filter (fun v => side v = side x ∨ a x v ≠ 0) with hC
  set f : Finset V → ℝ := fun S => ∑ p ∈ S, ∑ q ∈ S, a p q - 2 * θ * S.card with hf
  obtain ⟨K, hKC, hKmax⟩ := exists_max_image C.powerset f ⟨C, mem_powerset_self C⟩
  rw [mem_powerset] at hKC
  have hKW : K ⊆ W := hKC.trans (filter_subset _ _)
  have hm := E.m0
  refine ⟨K, hKW, ?_, ?_, ?_⟩
  · -- closure
    intro v hv
    have h1 := hKmax (K.erase v) (mem_powerset.mpr ((erase_subset v K).trans hKC))
    have hvv : a v v = 0 := by
      rcases E.a01 v v with h | h
      · exact h
      · exact absurd rfl (E.supp v v (by rw [h]; norm_num)).2.2
    have e1 : ∑ q ∈ K, a v q + ∑ p ∈ K.erase v, ∑ q ∈ K, a p q = ∑ p ∈ K, ∑ q ∈ K, a p q :=
      add_sum_erase K (fun p => ∑ q ∈ K, a p q) hv
    have e3 : ∑ p ∈ K.erase v, a p v = ∑ q ∈ K, a v q := by
      rw [← add_sum_erase K (fun q => a v q) hv, hvv, zero_add]
      exact sum_congr rfl fun p _ => E.symm p v
    have e4 : ∑ p ∈ K.erase v, ∑ q ∈ K, a p q =
        ∑ p ∈ K.erase v, a p v + ∑ p ∈ K.erase v, ∑ q ∈ K.erase v, a p q := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun p _ => (add_sum_erase K (fun q => a p q) hv).symm
    have hc : ((K.erase v).card : ℝ) = K.card - 1 := by
      rw [card_erase_of_mem hv, Nat.cast_sub (card_pos.mpr ⟨v, hv⟩)]; simp
    simp only [hf] at h1
    rw [hc] at h1
    linarith
  · -- size
    have hfK := hKmax C (mem_powerset_self C)
    simp only [hf] at hfK
    -- the degree of `x`
    have hNcard : d ≤ (N.card : ℝ) := by
      have e1 : ∑ z, a x z = ∑ z ∈ N, a x z := by
        symm
        apply sum_subset (subset_univ _)
        intro z _ hz
        by_contra hne
        exact hz (mem_filter.mpr ⟨(E.supp x z hne).2.1, hne⟩)
      have := E.degL x hx
      have := E.sum_le_card x N
      linarith
    have hX : (N.card : ℝ) * (d) ≤ ∑ p ∈ N, ∑ q ∈ Cs, a p q := by
      have : ∑ _p ∈ N, (d) ≤ ∑ p ∈ N, ∑ q ∈ Cs, a p q := by
        apply sum_le_sum; intro p hp
        have hpN := mem_filter.mp hp
        have hs : side p = !side x := by
          have := (E.supp x p hpN.2).2.2
          revert this; cases side x <;> cases side p <;> simp
        rw [hCs, E.sum_to_side (side x) p hs]
        exact E.degL p hpN.1
      rw [sum_const, nsmul_eq_mul] at this; linarith
    have hNC : N ⊆ C := fun v hv => by
      have := mem_filter.mp hv; exact mem_filter.mpr ⟨this.1, Or.inr this.2⟩
    have hCsC : Cs ⊆ C := fun v hv => by
      have := mem_filter.mp hv; exact mem_filter.mpr ⟨this.1, Or.inl this.2⟩
    have hdisj : Disjoint N Cs := by
      rw [disjoint_left]; intro v hv hv'
      exact (E.supp x v (mem_filter.mp hv).2).2.2 (mem_filter.mp hv').2.symm
    have hE : 2 * ∑ p ∈ N, ∑ q ∈ Cs, a p q ≤ ∑ p ∈ C, ∑ q ∈ C, a p q := by
      have i1 : ∑ p ∈ N ∪ Cs, ∑ q ∈ C, a p q ≤ ∑ p ∈ C, ∑ q ∈ C, a p q :=
        sum_le_sum_of_subset_of_nonneg (union_subset hNC hCsC)
          fun p _ _ => sum_nonneg fun q _ => E.a0 p q
      rw [sum_union hdisj] at i1
      have i2 : ∑ p ∈ N, ∑ q ∈ Cs, a p q ≤ ∑ p ∈ N, ∑ q ∈ C, a p q :=
        sum_le_sum fun p _ => sum_le_sum_of_subset_of_nonneg hCsC fun q _ _ => E.a0 p q
      have i3 : ∑ p ∈ Cs, ∑ q ∈ N, a p q ≤ ∑ p ∈ Cs, ∑ q ∈ C, a p q :=
        sum_le_sum fun p _ => sum_le_sum_of_subset_of_nonneg hNC fun q _ _ => E.a0 p q
      have i4 : ∑ p ∈ Cs, ∑ q ∈ N, a p q = ∑ p ∈ N, ∑ q ∈ Cs, a p q := by
        rw [sum_comm]
        exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => E.symm q p
      linarith
    have hCW : (C.card : ℝ) ≤ 2 * m := by
      have : C.card ≤ W.card := card_le_card (filter_subset _ _)
      have : (C.card : ℝ) ≤ W.card := by exact_mod_cast this
      linarith [E.card_W]
    have hK2 := E.two_sum_le_sq K
    have hNX : (d) * (d) ≤ N.card * (d) :=
      mul_le_mul_of_nonneg_right hNcard hd0
    have hθC : θ * C.card ≤ θ * (2 * m) := mul_le_mul_of_nonneg_left hCW hθ0
    have hθK : 0 ≤ θ * K.card := by positivity
    nlinarith
  · intro v hv hs
    have := (mem_filter.mp (hKC hv)).2
    rcases this with h | h
    · exact absurd h hs
    · rcases E.a01 x v with h' | h'
      · exact absurd h' h
      · exact h'

/-- every vertex of the layer `j + 1` has weight `≥ θ` into the layer `j` -/
theorem layer_back (ha : ∀ x y, 0 ≤ a x y) {θ : ℝ} {K : Finset V}
    (hcl : ∀ v ∈ K, θ ≤ ∑ u ∈ K, a v u) (j : ℕ) :
    ∀ v ∈ Kseq a θ K (j + 1), θ ≤ ∑ u ∈ Kseq a θ K j, a v u := by
  induction j with
  | zero =>
    intro v hv
    rcases mem_union.mp hv with h | h
    · exact hcl v h
    · exact (mem_filter.mp h).2
  | succ j ih =>
    intro v hv
    rcases mem_union.mp hv with h | h
    · refine (ih v h).trans ?_
      exact sum_le_sum_of_subset_of_nonneg (Kseq_mono a θ K (Nat.le_succ j))
        fun u _ _ => ha v u
    · exact (mem_filter.mp h).2

omit [DecidableEq V] in
/-- a choice avoiding a key set smaller than `θ`, when keys separate the neighbours -/
theorem choose_avoid {β : Type*} [DecidableEq β] (ha01 : ∀ x y, a x y = 0 ∨ a x y = 1)
    (π : V → β) (p : V) (hinj : ∀ u u', a p u ≠ 0 → a p u' ≠ 0 → π u = π u' → u = u')
    {θ : ℝ} (R : Finset V) (hR : θ ≤ ∑ u ∈ R, a p u) (Fk : Finset β) (hF : (Fk.card : ℝ) < θ) :
    ∃ u ∈ R, a p u = 1 ∧ π u ∉ Fk := by
  by_contra hcon
  push Not at hcon
  have hsum : ∑ u ∈ R, a p u = ((R.filter fun u => a p u = 1).card : ℝ) := by
    rw [card_filter]; push_cast
    refine sum_congr rfl fun u _ => ?_
    rcases ha01 p u with h | h <;> simp [h]
  have hsub : ((R.filter fun u => a p u = 1).card) ≤ Fk.card := by
    refine card_le_card_of_injOn π ?_ ?_
    · intro u hu
      have hu' := mem_filter.mp hu
      exact hcon u hu'.1 hu'.2
    · intro u hu u' hu' h
      have h1 := (mem_filter.mp hu).2
      have h2 := (mem_filter.mp hu').2
      exact hinj u u' (by rw [h1]; norm_num) (by rw [h2]; norm_num) h
  have : ((R.filter fun u => a p u = 1).card : ℝ) ≤ Fk.card := by exact_mod_cast hsub
  linarith

/-- **Parametric backwards path lemma.**  Given a closed core `K` (every vertex of `K` has `≥ θ` weight into
`K`), whose vertices opposite to `x` are neighbours of `x`, and `W ⊆ Kseq a θ K Lf` with `Lf + 1 ≤ L`, any
`y ∈ W` opposite to `x` with a different key is joined to `x` by a path of odd length `L` with distinct keys,
the interior keys avoiding `Fb` with `|Fb| + L + 1 < θ`. -/
theorem ExpG.path_back_of (E : ExpG a W side m d sh cv) {β : Type*} [DecidableEq β] (π : V → β)
    (hinj : ∀ p u u', a p u ≠ 0 → a p u' ≠ 0 → π u = π u' → u = u')
    {θ : ℝ} (hθ0 : 0 < θ) {K : Finset V} (hcl : ∀ v ∈ K, θ ≤ ∑ u ∈ K, a v u)
    (L : ℕ) (hL : Odd L) (Lf : ℕ) (hLf : Lf + 1 ≤ L) (hfull : W ⊆ Kseq a θ K Lf)
    (x y : V) (hloc : ∀ v ∈ K, side v ≠ side x → a x v = 1)
    (hxy : side x ≠ side y) (hπxy : π x ≠ π y) (Fb : Finset β)
    (hF : (Fb.card : ℝ) + L + 1 < θ) (hy : y ∈ W) :
    ∃ q : ℕ → V, q 0 = x ∧ q L = y ∧ (∀ i < L, a (q i) (q (i + 1)) = 1) ∧
      (∀ i j, i ≤ L → j ≤ L → π (q i) = π (q j) → i = j) ∧
      ∀ i, 0 < i → i < L → π (q i) ∉ Fb := by
  have hback := layer_back E.a0 hcl
  -- the invariant of the backwards construction
  have key : ∀ k, k + 1 ≤ L → ∃ r : ℕ → V, r 0 = y ∧ (∀ j ≤ k, r j ∈ Kseq a θ K (L - 1 - j)) ∧
      (∀ j < k, a (r (j + 1)) (r j) = 1) ∧
      (∀ j ≤ k, side (r j) = if Even j then side y else !side y) ∧
      (∀ i j, i ≤ k → j ≤ k → π (r i) = π (r j) → i = j) ∧
      (∀ j ≤ k, π (r j) ≠ π x) ∧ (∀ j, 0 < j → j ≤ k → π (r j) ∉ Fb) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => y, rfl, ?_, fun j hj => absurd hj (by omega), ?_, ?_, ?_, ?_⟩
      · intro j hj
        have : j = 0 := by omega
        subst this
        exact Kseq_mono a θ K (by omega) (hfull hy)
      · intro j hj
        have : j = 0 := by omega
        subst this; simp
      · intro i j hi hj _; omega
      · intro j _; exact fun h => hπxy h.symm
      · intro j h0 hj; omega
    | succ k ih =>
      intro hk
      obtain ⟨r, hr0, hrK, hra, hrs, hri, hrx, hrF⟩ := ih (by omega)
      -- the layer of `r k`
      have hlay : r k ∈ Kseq a θ K ((L - 2 - k) + 1) := by
        have := hrK k le_rfl
        rwa [show L - 1 - k = (L - 2 - k) + 1 by omega] at this
      have hw := hback (L - 2 - k) (r k) hlay
      set Fk : Finset β := (Fb ∪ (range (k + 1)).image (fun j => π (r j))) ∪ {π x} with hFk
      have hFkc : (Fk.card : ℝ) < θ := by
        have h1 : Fk.card ≤ Fb.card + (k + 1) + 1 := by
          refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
            (Nat.add_le_add_left ((card_image_le).trans (by simp)) _)) (by simp))
        have h2 : (Fk.card : ℝ) ≤ Fb.card + (k + 1) + 1 := by exact_mod_cast h1
        have h3 : ((k : ℝ) + 1) ≤ L := by exact_mod_cast (by omega : k + 1 ≤ L)
        linarith
      obtain ⟨u, huR, hau, huF⟩ := choose_avoid E.a01 π (r k) (hinj (r k)) _ hw Fk hFkc
      simp only [hFk, mem_union, mem_image, mem_range, mem_singleton, not_or, not_exists,
        not_and] at huF
      obtain ⟨⟨huFb, huold⟩, hux⟩ := huF
      have hsu : side (r k) ≠ side u := (E.supp (r k) u (by rw [hau]; norm_num)).2.2
      refine ⟨fun j => if j = k + 1 then u else r j, by simp [hr0], ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj
        by_cases hjk : j = k + 1
        · simp only [hjk, if_true]
          have : L - 1 - (k + 1) = L - 2 - k := by omega
          rw [this]; exact huR
        · simp only [hjk, if_false]; exact hrK j (by omega)
      · intro j hj
        by_cases hjk : j = k
        · subst hjk; simp only [if_true, show j ≠ j + 1 by omega, if_false]
          rw [E.symm]; exact hau
        · simp only [show j + 1 ≠ k + 1 by omega, show j ≠ k + 1 by omega, if_false]
          exact hra j (by omega)
      · intro j hj
        by_cases hjk : j = k + 1
        · simp only [hjk, if_true]
          have hk' := hrs k le_rfl
          have hpar : Even (k + 1) ↔ ¬ Even k := Nat.even_add_one
          by_cases he : Even k
          · rw [if_pos he] at hk'
            rw [if_neg (by rw [hpar]; exact not_not.mpr he)]
            revert hsu; rw [hk']; cases side u <;> cases side y <;> simp
          · rw [if_neg he] at hk'
            rw [if_pos (hpar.mpr he)]
            revert hsu; rw [hk']; cases side u <;> cases side y <;> simp
        · simp only [hjk, if_false]; exact hrs j (by omega)
      · intro i j hi hj h
        by_cases hik : i = k + 1 <;> by_cases hjk : j = k + 1
        · omega
        · simp only [hik, hjk, if_true, if_false] at h
          exact absurd h.symm (huold j (by omega))
        · simp only [hik, hjk, if_true, if_false] at h
          exact absurd h (huold i (by omega))
        · simp only [hik, hjk, if_false] at h
          exact hri i j (by omega) (by omega) h
      · intro j hj
        by_cases hjk : j = k + 1
        · simp only [hjk, if_true]; exact hux
        · simp only [hjk, if_false]; exact hrx j (by omega)
      · intro j h0 hj
        by_cases hjk : j = k + 1
        · simp only [hjk, if_true]; exact huFb
        · simp only [hjk, if_false]; exact hrF j h0 (by omega)
  obtain ⟨r, hr0, hrK, hra, hrs, hri, hrx, hrF⟩ := key (L - 1) (by omega)
  -- the last vertex lies in the core, opposite to `x`
  have hlast : r (L - 1) ∈ K := by
    have := hrK (L - 1) le_rfl
    rwa [show L - 1 - (L - 1) = 0 by omega] at this
  have hev : Even (L - 1) := by
    rcases hL with ⟨s, hs⟩; exact ⟨s, by omega⟩
  have hside : side (r (L - 1)) ≠ side x := by
    have := hrs (L - 1) le_rfl
    rw [if_pos hev] at this
    rw [this]; exact fun h => hxy h.symm
  have hax : a x (r (L - 1)) = 1 := hloc _ hlast hside
  refine ⟨fun i => if i = 0 then x else r (L - i), by simp, ?_, ?_, ?_, ?_⟩
  · simp only [show L ≠ 0 by omega, if_false, Nat.sub_self]; exact hr0
  · intro i hi
    by_cases h0 : i = 0
    · subst h0; simp only [if_true, show (0 : ℕ) + 1 ≠ 0 by omega, if_false]
      simpa using hax
    · simp only [h0, if_false, show i + 1 ≠ 0 by omega]
      have := hra (L - (i + 1)) (by omega)
      rwa [show L - (i + 1) + 1 = L - i by omega] at this
  · intro i j hi hj h
    by_cases h0 : i = 0 <;> by_cases h0' : j = 0
    · omega
    · simp only [h0, h0', if_true, if_false] at h
      exact absurd h.symm (hrx (L - j) (by omega))
    · simp only [h0, h0', if_true, if_false] at h
      exact absurd h (hrx (L - i) (by omega))
    · simp only [h0, h0', if_false] at h
      have := hri (L - i) (L - j) (by omega) (by omega) h
      omega
  · intro i h0 hi
    simp only [show i ≠ 0 by omega, if_false]
    exact hrF (L - i) (by omega) (by omega)

end P9G

end OverfullExplicit.Palette.P9G
