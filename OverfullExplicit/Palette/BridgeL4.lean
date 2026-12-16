import OverfullExplicit.Palette.BridgeG
import OverfullExplicit.Palette.BridgeH1

/-!
# Four-layer lemma and `path_back` with blocks and a terminal

Builds on `P9G.ExpG` (`BridgeG.lean`).  Layers `R i = Kseq a θ K i`.

* `ExpG.block`: for a chain `P ⊆ Q ⊆ R ⊆ S ⊆ T` of closed threshold neighbourhoods
  (`Tset P ⊆ Q`, ..., `Tset S ⊆ T`) such that the cut applies at `R`,
  `2 (d - θ) - Δ (2 θ m) / Es ≤ |T \ P|`, where `Δ` bounds the weighted degrees and
  `Es + 2 θ m ≤ cv`, `0 < Es`.
* `ExpG.terminal`: if `W ⊄ Tset R` then `d - θ ≤ |W \ R|`.
* `ExpG.fullB`: core of size `≥ kcs`, `n` blocks and a terminal cover `W` with `4 n + 1` layers when
  `2 m < kcs + n (2 (d - θ) - Δ (2 θ m)/Es) + (d - θ)`.
* `ExpG.path_backB`: paths of every odd length `L ≥ 4 n + 2` (`L = 11, 7, 3` for `n = 2, 1, 0`).
* `Exp32.toExpG` and the numerical consistency of the existing `Exp32` instance.
-/

namespace OverfullExplicit.Palette.P9G

open Finset
open OverfullExplicit.Partition.SparsePartition

section P9G

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {a : V → V → ℝ} {W : Finset V} {side : V → Bool} {m d sh cv t : ℝ}

theorem ExpG.cross_le (E : ExpG a W side m d sh cv) {θ : ℝ} {X Y : Finset V}
    (h : ∀ q ∈ Y, ∑ p ∈ X, a q p ≤ θ) : ∑ p ∈ X, ∑ q ∈ Y, a p q ≤ θ * Y.card := by
  rw [sum_comm]
  calc ∑ q ∈ Y, ∑ p ∈ X, a p q = ∑ q ∈ Y, ∑ p ∈ X, a q p :=
        sum_congr rfl fun q _ => sum_congr rfl fun p _ => E.symm p q
    _ ≤ ∑ _q ∈ Y, θ := sum_le_sum h
    _ = θ * Y.card := by rw [sum_const, nsmul_eq_mul]; ring

theorem ExpG.sum_compl_eq (E : ExpG a W side m d sh cv) (v : V) (T : Finset V) :
    ∑ u ∈ univ \ T, a v u = ∑ u ∈ W \ T, a v u := by
  symm
  apply sum_subset
  · intro z hz; exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hz).2⟩
  · intro z hz hzW
    by_contra hne
    exact hzW (mem_sdiff.mpr ⟨(E.supp v z hne).2.1, (mem_sdiff.mp hz).2⟩)

theorem ExpG.deg_split (E : ExpG a W side m d sh cv) {P T : Finset V} (hPT : P ⊆ T) {v : V}
    (hv : v ∈ W) :
    d ≤ ∑ u ∈ P, a v u + ∑ u ∈ T \ P, a v u + ∑ u ∈ W \ T, a v u := by
  have e1 : ∑ u ∈ T \ P, a v u + ∑ u ∈ P, a v u = ∑ u ∈ T, a v u := sum_sdiff hPT
  have e2 : ∑ u ∈ univ \ T, a v u + ∑ u ∈ T, a v u = ∑ u, a v u := sum_sdiff (subset_univ T)
  have e3 := E.sum_compl_eq v T
  have := E.degL v hv
  linarith

/-- the terminal estimate -/
theorem ExpG.terminal (E : ExpG a W side m d sh cv) {θ : ℝ} (R : Finset V)
    (hnot : ¬ W ⊆ Tset a θ R) : d - θ ≤ ((W \ R).card : ℝ) := by
  rw [Finset.not_subset] at hnot
  obtain ⟨z, hzW, hz⟩ := hnot
  have hlt := lt_of_not_mem_Tset hz
  have hsplit : ∑ u ∈ univ \ R, a z u + ∑ u ∈ R, a z u = ∑ u, a z u := sum_sdiff (subset_univ R)
  have := E.sum_compl_le z R
  have := E.degL z hzW
  linarith

/-- **The four-layer lemma.** -/
theorem ExpG.block (E : ExpG a W side m d sh cv) {θ Δ Es : ℝ} (hθ0 : 0 < θ)
    (hΔ : ∀ v, ∑ y, a v y ≤ Δ) (hΔ0 : 0 ≤ Δ) (hEs0 : 0 < Es) (hEs : Es + 2 * θ * m ≤ cv)
    {P Q R S T : Finset V} (hPQ : P ⊆ Q) (hQR : Q ⊆ R) (hRS : R ⊆ S) (hST : S ⊆ T)
    (hTW : T ⊆ W)
    (hTP : Tset a θ P ⊆ Q) (hTQ : Tset a θ Q ⊆ R) (hTR : Tset a θ R ⊆ S)
    (hTS : Tset a θ S ⊆ T)
    (h1 : sh ≤ R.card) (h2 : sh ≤ (W \ R).card) :
    2 * (d - θ) - Δ * (2 * θ * m) / Es ≤ ((T \ P).card : ℝ) := by
  have hm := E.m0
  have hSW : S ⊆ W := hST.trans hTW
  have hRW : R ⊆ W := hRS.trans hSW
  have hWc := E.card_W
  set A := R \ Q with hA
  set B := S \ R with hB
  have hdisjAB : Disjoint A B := by
    rw [disjoint_left]; intro q h1 h2
    exact (mem_sdiff.mp h2).2 (mem_sdiff.mp h1).1
  -- (1) edges between A and B
  have hsplitW : W \ R = B ∪ (W \ S) := by
    ext q; simp only [hB, mem_sdiff, mem_union]
    constructor
    · rintro ⟨hqW, hqR⟩
      by_cases hqS : q ∈ S
      · exact Or.inl ⟨hqS, hqR⟩
      · exact Or.inr ⟨hqW, hqS⟩
    · rintro (⟨hqS, hqR⟩ | ⟨hqW, hqS⟩)
      · exact ⟨hSW hqS, hqR⟩
      · exact ⟨hqW, fun h => hqS (hRS h)⟩
  have hdisjW : Disjoint B (W \ S) := by
    rw [disjoint_left]; intro q h1 h2; exact (mem_sdiff.mp h2).2 (mem_sdiff.mp h1).1
  have hcardW : ((B.card : ℝ)) + (W \ S).card ≤ 2 * m := by
    have e : B.card + (W \ S).card = (W \ R).card := by
      rw [hsplitW, card_union_of_disjoint hdisjW]
    have : (W \ R).card ≤ W.card := card_le_card sdiff_subset
    have : ((B.card : ℝ)) + (W \ S).card ≤ W.card := by exact_mod_cast e ▸ this
    linarith
  have hcut := E.cut R hRW h1 h2
  rw [hsplitW] at hcut
  have hsumU : ∑ p ∈ R, ∑ q ∈ B ∪ (W \ S), a p q =
      ∑ p ∈ R, ∑ q ∈ B, a p q + ∑ p ∈ R, ∑ q ∈ W \ S, a p q := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun p _ => sum_union hdisjW
  rw [hsumU] at hcut
  have hRB : ∑ p ∈ A, ∑ q ∈ B, a p q + ∑ p ∈ Q, ∑ q ∈ B, a p q = ∑ p ∈ R, ∑ q ∈ B, a p q :=
    sum_sdiff hQR (f := fun p => ∑ q ∈ B, a p q)
  have hc1 : ∑ p ∈ R, ∑ q ∈ W \ S, a p q ≤ θ * (W \ S).card :=
    E.cross_le fun q hq => (lt_of_not_mem_Tset fun h => (mem_sdiff.mp hq).2 (hTR h)).le
  have hc2 : ∑ p ∈ Q, ∑ q ∈ B, a p q ≤ θ * B.card :=
    E.cross_le fun q hq => (lt_of_not_mem_Tset fun h => (mem_sdiff.mp hq).2 (hTQ h)).le
  have hθc : θ * (B.card + (W \ S).card) ≤ θ * (2 * m) :=
    mul_le_mul_of_nonneg_left hcardW hθ0.le
  have hSAB : Es ≤ ∑ p ∈ A, ∑ q ∈ B, a p q := by nlinarith
  -- (2) leakage
  set Λ : V → ℝ := fun v => ∑ u ∈ W \ T, a v u with hΛ
  have hΛ0 : ∀ v, 0 ≤ Λ v := fun v => sum_nonneg fun u _ => E.a0 v u
  have hleak : ∑ v ∈ S, Λ v ≤ θ * (2 * m) := by
    have h := E.cross_le (X := S) (Y := W \ T) (θ := θ)
      fun q hq => (lt_of_not_mem_Tset fun h => (mem_sdiff.mp hq).2 (hTS h)).le
    have hc : ((W \ T).card : ℝ) ≤ 2 * m := by
      have : (W \ T).card ≤ W.card := card_le_card sdiff_subset
      have : ((W \ T).card : ℝ) ≤ W.card := by exact_mod_cast this
      linarith
    have := mul_le_mul_of_nonneg_left hc hθ0.le
    simp only [hΛ]; linarith
  have hleakAB : ∑ x ∈ A, Λ x + ∑ y ∈ B, Λ y ≤ θ * (2 * m) := by
    rw [← sum_union hdisjAB]
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ => hΛ0 v) hleak
    exact union_subset (sdiff_subset.trans hRS) sdiff_subset
  -- (3) averaging
  set F := (A ×ˢ B).filter (fun p => a p.1 p.2 = 1) with hF
  have hconv : ∀ h : V × V → ℝ, ∑ p ∈ F, h p = ∑ x ∈ A, ∑ y ∈ B, a x y * h (x, y) := by
    intro h
    rw [hF, sum_filter, sum_product]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rcases E.a01 x y with h' | h' <;> simp [h']
  have hFcard : (F.card : ℝ) = ∑ x ∈ A, ∑ y ∈ B, a x y := by
    have := hconv (fun _ => 1)
    simp only [sum_const, nsmul_eq_mul, mul_one] at this
    rw [← this]
  have hFpos : (0 : ℝ) < F.card := by rw [hFcard]; linarith
  have hFne : F.Nonempty := by
    rw [← card_pos]; exact_mod_cast hFpos
  have hFsum : ∑ p ∈ F, (Λ p.1 + Λ p.2) ≤ Δ * (θ * (2 * m)) := by
    rw [hconv]
    have e : ∑ x ∈ A, ∑ y ∈ B, a x y * (Λ x + Λ y) =
        ∑ x ∈ A, Λ x * ∑ y ∈ B, a x y + ∑ y ∈ B, Λ y * ∑ x ∈ A, a y x := by
      simp only [mul_add, sum_add_distrib]
      congr 1
      · exact sum_congr rfl fun x _ => by rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
      · rw [sum_comm]
        exact sum_congr rfl fun y _ => by
          rw [mul_sum]; exact sum_congr rfl fun x _ => by rw [E.symm y x]; ring
    rw [e]
    have hb1 : ∀ x, ∑ y ∈ B, a x y ≤ Δ := fun x =>
      (sum_le_sum_of_subset_of_nonneg (subset_univ B) fun y _ _ => E.a0 x y).trans (hΔ x)
    have hb2 : ∀ y, ∑ x ∈ A, a y x ≤ Δ := fun y =>
      (sum_le_sum_of_subset_of_nonneg (subset_univ A) fun x _ _ => E.a0 y x).trans (hΔ y)
    have t1 : ∑ x ∈ A, Λ x * ∑ y ∈ B, a x y ≤ ∑ x ∈ A, Λ x * Δ :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hb1 x) (hΛ0 x)
    have t2 : ∑ y ∈ B, Λ y * ∑ x ∈ A, a y x ≤ ∑ y ∈ B, Λ y * Δ :=
      sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hb2 y) (hΛ0 y)
    rw [← sum_mul] at t1 t2
    nlinarith
  have hgsum : ∑ p ∈ F, (Δ * (θ * (2 * m)) / F.card) = Δ * (θ * (2 * m)) := by
    rw [sum_const, nsmul_eq_mul]; field_simp
  obtain ⟨⟨x, y⟩, hp, hle⟩ := exists_le_of_sum_le hFne (hFsum.trans hgsum.ge)
  simp only [hF, mem_filter, mem_product] at hp
  obtain ⟨⟨hxA, hyB⟩, hxy1⟩ := hp
  simp only at hxy1 hle
  have hΛle : Λ x + Λ y ≤ Δ * (2 * θ * m) / Es := by
    refine hle.trans ?_
    have h0 : 0 ≤ Δ * (θ * (2 * m)) := by positivity
    calc Δ * (θ * (2 * m)) / F.card ≤ Δ * (θ * (2 * m)) / Es :=
          div_le_div_of_nonneg_left h0 hEs0 (hFcard ▸ hSAB)
      _ = Δ * (2 * θ * m) / Es := by ring_nf
  -- (4) the two neighbourhoods
  have hxR := (mem_sdiff.mp hxA).1
  have hxQ := (mem_sdiff.mp hxA).2
  have hyS := (mem_sdiff.mp hyB).1
  have hyR := (mem_sdiff.mp hyB).2
  have hxW : x ∈ W := hRW hxR
  have hyW : y ∈ W := hSW hyS
  have hsxy : side x ≠ side y := (E.supp x y (by rw [hxy1]; norm_num)).2.2
  have hxP : ∑ u ∈ P, a x u < θ := lt_of_not_mem_Tset fun h => hxQ (hTP h)
  have hyP : ∑ u ∈ P, a y u < θ := by
    have := lt_of_not_mem_Tset (fun h => hyR (hTQ h) : y ∉ Tset a θ Q)
    exact lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg hPQ fun u _ _ => E.a0 y u) this
  have hPT : P ⊆ T := hPQ.trans (hQR.trans (hRS.trans hST))
  have dx := E.deg_split hPT hxW
  have dy := E.deg_split hPT hyW
  have hpt : ∑ u ∈ T \ P, a x u + ∑ u ∈ T \ P, a y u ≤ ((T \ P).card : ℝ) := by
    rw [← sum_add_distrib]
    calc ∑ u ∈ T \ P, (a x u + a y u) ≤ ∑ _u ∈ T \ P, (1 : ℝ) := by
          refine sum_le_sum fun u _ => ?_
          rcases E.a01 x u with h | h <;> rcases E.a01 y u with h' | h'
          · rw [h, h']; norm_num
          · rw [h, h']; norm_num
          · rw [h, h']; norm_num
          · exfalso
            have s1 := (E.supp x u (by rw [h]; norm_num)).2.2
            have s2 := (E.supp y u (by rw [h']; norm_num)).2.2
            revert hsxy s1 s2
            cases side x <;> cases side y <;> cases side u <;> simp
      _ = (T \ P).card := by simp
  simp only [hΛ] at hΛle
  linarith

/-- **Cover with `n` four-layer blocks and a terminal layer.** -/
theorem ExpG.fullB (E : ExpG a W side m d sh cv) {θ Δ Es : ℝ} (hθ0 : 0 < θ)
    (hΔ : ∀ v, ∑ y, a v y ≤ Δ) (hΔ0 : 0 ≤ Δ) (hEs0 : 0 < Es) (hEs : Es + 2 * θ * m ≤ cv)
    (hdθ : θ + sh ≤ d) {K : Finset V} (hKW : K ⊆ W) {kcs : ℝ} (hKc : kcs ≤ K.card)
    (hsh : sh ≤ kcs) (n : ℕ)
    (hcov : 2 * m < kcs + n * (2 * (d - θ) - Δ * (2 * θ * m) / Es) + (d - θ)) :
    W ⊆ Kseq a θ K (4 * n + 1) := by
  have hm := E.m0
  set R := Kseq a θ K with hR
  have hRW : ∀ i, R i ⊆ W := E.Kseq_sub hθ0 hKW
  have hKR : ∀ i, K ⊆ R i := fun i => Kseq_mono a θ K (Nat.zero_le i)
  have hTR : ∀ i, Tset a θ (R i) ⊆ R (i + 1) := Tset_Kseq a θ K
  have hRm : ∀ {i j}, i ≤ j → R i ⊆ R j := fun hij => Kseq_mono a θ K hij
  set β : ℝ := 2 * (d - θ) - Δ * (2 * θ * m) / Es with hβ
  have P : ∀ n : ℕ, W ⊆ R (4 * n) ∨ (kcs : ℝ) + n * β ≤ (R (4 * n)).card := by
    intro n
    induction n with
    | zero => right; simp [hR, Kseq]; exact hKc
    | succ n ih =>
      rcases ih with hW | hc
      · left; exact hW.trans (hRm (by omega))
      · by_cases hs : ((W \ R (4 * n + 2)).card : ℝ) < sh
        · left
          have := (E.full_of_small hdθ _ hs).trans (hTR (4 * n + 2))
          exact this.trans (hRm (by omega))
        · right
          push Not at hs
          have hK2 : sh ≤ ((R (4 * n + 2)).card : ℝ) := by
            have : K.card ≤ (R (4 * n + 2)).card := card_le_card (hKR _)
            have : (K.card : ℝ) ≤ (R (4 * n + 2)).card := by exact_mod_cast this
            linarith
          have hb := E.block hθ0 hΔ hΔ0 hEs0 hEs (hRm (by omega : 4 * n ≤ 4 * n + 1))
            (hRm (by omega : 4 * n + 1 ≤ 4 * n + 2)) (hRm (by omega : 4 * n + 2 ≤ 4 * n + 3))
            (hRm (by omega : 4 * n + 3 ≤ 4 * n + 4)) (hRW _)
            (hTR _) (hTR _) (hTR _) (hTR _) hK2 hs
          have hsd : (R (4 * n + 4) \ R (4 * n)).card + (R (4 * n)).card =
              (R (4 * n + 4)).card := card_sdiff_add_card_eq_card (hRm (by omega))
          have hsd' : ((R (4 * n + 4) \ R (4 * n)).card : ℝ) + (R (4 * n)).card =
              (R (4 * n + 4)).card := by exact_mod_cast hsd
          have e : 4 * (n + 1) = 4 * n + 4 := by ring
          rw [e]
          push_cast
          linarith
  rcases P n with hW | hc
  · exact hW.trans (hRm (by omega))
  · by_contra hn
    have hnot : ¬ W ⊆ Tset a θ (R (4 * n)) := fun h => hn (h.trans (hTR (4 * n)))
    have ht := E.terminal (R (4 * n)) hnot
    have hsd : (W \ R (4 * n)).card + (R (4 * n)).card = W.card :=
      card_sdiff_add_card_eq_card (hRW _)
    have hsd' : ((W \ R (4 * n)).card : ℝ) + (R (4 * n)).card = W.card := by exact_mod_cast hsd
    have := E.card_W
    linarith

/-- **`path_back` with `n` blocks and a terminal**: odd lengths `L ≥ 4 n + 2`
(`n = 2, 1, 0` give `L = 11, 7, 3`; layers `4 n + 1`). -/
theorem ExpG.path_backB (E : ExpG a W side m d sh cv) {β : Type*} [DecidableEq β] (π : V → β)
    (hinj : ∀ p u u', a p u ≠ 0 → a p u' ≠ 0 → π u = π u' → u = u')
    {θ Δ Es : ℝ} (hθ0 : 0 < θ) (hΔ : ∀ v, ∑ y, a v y ≤ Δ) (hΔ0 : 0 ≤ Δ) (hEs0 : 0 < Es)
    (hEs : Es + 2 * θ * m ≤ cv) (hdθ : θ + sh ≤ d) (hd0 : 0 ≤ d)
    {kcs : ℝ} (hk0 : 0 ≤ kcs) (hkc : kcs ^ 2 ≤ 4 * d ^ 2 - 8 * θ * m) (hsh : sh ≤ kcs)
    (n : ℕ) (hcov : 2 * m < kcs + n * (2 * (d - θ) - Δ * (2 * θ * m) / Es) + (d - θ))
    (L : ℕ) (hL : Odd L) (hLn : 4 * n + 2 ≤ L) (x y : V) (hx : x ∈ W) (hy : y ∈ W)
    (hxy : side x ≠ side y) (hπxy : π x ≠ π y) (Fb : Finset β)
    (hF : (Fb.card : ℝ) + L + 1 < θ) :
    ∃ q : ℕ → V, q 0 = x ∧ q L = y ∧ (∀ i < L, a (q i) (q (i + 1)) = 1) ∧
      (∀ i j, i ≤ L → j ≤ L → π (q i) = π (q j) → i = j) ∧
      ∀ i, 0 < i → i < L → π (q i) ∉ Fb := by
  obtain ⟨K, hKW, hcl, hKsq, hloc⟩ := E.core hθ0.le hd0 x hx
  have hKc : kcs ≤ K.card := by
    by_contra hcon
    push Not at hcon
    have h0 : (0 : ℝ) ≤ K.card := Nat.cast_nonneg _
    have : (K.card : ℝ) ^ 2 < kcs ^ 2 := pow_lt_pow_left₀ hcon h0 two_ne_zero
    linarith
  have hfull := E.fullB hθ0 hΔ hΔ0 hEs0 hEs hdθ hKW hKc hsh n hcov
  exact E.path_back_of π hinj hθ0 hcl L hL (4 * n + 1) (by omega) hfull x y hloc hxy hπxy Fb hF hy

end P9G

end OverfullExplicit.Palette.P9G

namespace OverfullExplicit.Palette.P9V

open OverfullExplicit.Palette.P9G
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {a : V → V → ℝ} {W : Finset V} {side : V → Bool} {m d t : ℝ}

/-! ### The existing `Exp32` is an `ExpG` instance -/

end OverfullExplicit.Palette.P9V
