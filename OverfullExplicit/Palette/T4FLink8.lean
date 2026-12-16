import OverfullExplicit.Palette.PermCount8
import OverfullExplicit.Palette.T4FLink

/-!
# Flow absorber, part F5 (Hall8): the eight-permutation link gadget (`μ = 16`)

The 8/8/8 Hall gadget for a link with `M ≥ 12` names per direction.
Slots on each side are `Fin M ⊕ Fin M` (`inl` terminals = names, `inr` permanents).  Three
blocks of eight permutations of `Fin M` give the digons
* `ρ`: true terminal `ρ_j x` — false permanent `x`;
* `τ`: true permanent `a` — false terminal `τ_j a`;
* `κ`: true permanent `a` — false permanent `κ_j a`;
so `≤ 24M` digons, every terminal in `≤ 8` digons and every permanent in `≤ 16`.

`exists_hall8` (for every `M ≥ 12`): good 8-tuples exist, hence (`HallGadget.exists_pm_delete`,
generic in the digon set) a perfect matching after deleting any equal numbers of terminals.

**Counting** (exact fractions `#{σ : σ(S) ⊆ Y}/M! = C(|Y|,|S|)/C(M,|S|)`, `card_mapsub_mul`).
Per side, with `x = t/M`, `u = M − t`, `y = u/M`:
* E1 (`10t ≤ 3M`): `A_t = C(M,t) C(M,2t−1) [C(2t−1,t)/C(M,t)]^8
    ≤ 2x e^{−3+1/(2t−1)−1/(2t)} (64x⁵e^{1+1.5x})^t ≤ 0.06 (0.7)^t` (`small_bound`);
* E2 (`10t > 3M`): `B_u = C(M,u) Σ_{z₁+z₂=u+1} C(M,z₁)C(M,z₂)[C(u,z₁)/C(M,z₁)]^8[C(u,z₂)/C(M,z₂)]^8
    ≤ 2y⁷e^{y/4+2/u}(2y⁶e^{1.25y})^u`, so `≤ 0.39 (0.57)^u` for `u ≥ 3` and `≤ 10⁻³` for
  `u ≤ 2` (`large_bound`, `large_num`).
Per side `Σ ≤ 0.2 + 0.171 < 0.38` (`sum_bound`), both sides `< 0.76 < 1`.
-/

namespace OverfullExplicit.Palette.T4FLink8

open Finset PermCount HallGadget

section Pair

variable {M : ℕ}

/-- an 8-tuple of permutations of `Fin M` -/
abbrev Tup (M : ℕ) := Fin 8 → Equiv.Perm (Fin M)

/-- pointwise inverse of a tuple -/
def tinv (α : Tup M) : Tup M := fun j => (α j)⁻¹

lemma tinv_tinv (α : Tup M) : tinv (tinv α) = α := by funext j; simp [tinv]

/-- union of the images of `X` under the eight permutations -/
def img (α : Tup M) (X : Finset (Fin M)) : Finset (Fin M) :=
  univ.biUnion fun j => X.map (α j).toEmbedding

lemma map_sub_img (α : Tup M) (X : Finset (Fin M)) (j : Fin 8) :
    X.map (α j).toEmbedding ⊆ img α X := fun _ hy => mem_biUnion.mpr ⟨j, mem_univ _, hy⟩

/-- expansion of one side: `≥ 2|X|` images under `α`, or `≥ M + |X|` images in all -/
def GoodPair (α β : Tup M) : Prop :=
  ∀ X : Finset (Fin M), 2 * #X ≤ #(img α X) ∨ M + #X ≤ #(img α X) + #(img β X)

/-- permutations whose inverse maps `S` into `Y` -/
def invsub (S Y : Finset (Fin M)) : Finset (Equiv.Perm (Fin M)) :=
  univ.filter fun σ => S.map σ⁻¹.toEmbedding ⊆ Y

/-- the E1 event for `(X, Y)` -/
def E1set (X Y : Finset (Fin M)) : Finset (Tup M × Tup M) :=
  (Fintype.piFinset fun _ => mapsub X Y) ×ˢ univ

/-- the E2 event for `(X, Z₁, Z₂)` -/
def E2set (X Z1 Z2 : Finset (Fin M)) : Finset (Tup M × Tup M) :=
  (Fintype.piFinset fun _ => invsub Z1 Xᶜ) ×ˢ (Fintype.piFinset fun _ => invsub Z2 Xᶜ)

/-- all bad events attached to `X` -/
def badW (X : Finset (Fin M)) : Finset (Tup M × Tup M) :=
  if 10 * #X ≤ 3 * M then (powersetCard (2 * #X - 1) univ).biUnion (E1set X)
  else (antidiagonal (M - #X + 1)).biUnion fun q =>
    (powersetCard q.1 univ).biUnion fun Z1 => (powersetCard q.2 univ).biUnion fun Z2 =>
      E2set X Z1 Z2

lemma card_fin (U : Finset (Fin M)) : #U ≤ M := by simpa using card_le_univ U

open scoped Classical in
/-- a bad pair has a witness event -/
lemma bad_sub :
    univ.filter (fun ab : Tup M × Tup M => ¬ GoodPair ab.1 ab.2) ⊆
      (univ.filter fun X : Finset (Fin M) => 1 ≤ #X).biUnion badW := by
  intro ab hab
  rw [mem_filter] at hab
  have hab := hab.2
  unfold GoodPair at hab
  push Not at hab
  obtain ⟨X, h1, h2⟩ := hab
  have hX : 1 ≤ #X := by
    rcases Nat.eq_zero_or_pos #X with h | h
    · rw [h] at h1; omega
    · exact h
  refine mem_biUnion.mpr ⟨X, mem_filter.mpr ⟨mem_univ _, hX⟩, ?_⟩
  unfold badW
  split_ifs with hsmall
  · -- E1: a superset `Y` of the images of size `2|X| − 1`
    have hM : 2 * #X - 1 ≤ #(univ : Finset (Fin M)) := by rw [card_univ, Fintype.card_fin]; omega
    obtain ⟨Y, hY1, -, hY3⟩ := exists_subsuperset_card_eq (subset_univ (img ab.1 X))
      (by omega) hM
    refine mem_biUnion.mpr ⟨Y, mem_powersetCard.mpr ⟨subset_univ _, hY3⟩, ?_⟩
    simp only [E1set, mem_product, Fintype.mem_piFinset, mem_univ, and_true]
    intro j
    simp only [mapsub, mem_filter, mem_univ, true_and]
    exact (map_sub_img _ _ j).trans hY1
  · -- E2: sets avoided by all images
    set L := img ab.1 X
    set R := img ab.2 X
    have hL := card_compl L
    have hR := card_compl R
    simp only [Fintype.card_fin] at hL hR
    have hLM := card_fin L
    have hRM := card_fin R
    set q1 := min #Lᶜ (M - #X + 1)
    have hq1 : q1 ≤ #Lᶜ := min_le_left _ _
    have hXM := card_fin X
    have hsum : M - #X + 1 ≤ #Lᶜ + #Rᶜ := by omega
    have hq2 : M - #X + 1 - q1 ≤ #Rᶜ := by
      simp only [q1, min_def]; split_ifs <;> omega
    obtain ⟨Z1, -, hZ1, hZ1c⟩ := exists_subsuperset_card_eq (empty_subset Lᶜ) (by simp) hq1
    obtain ⟨Z2, -, hZ2, hZ2c⟩ := exists_subsuperset_card_eq (empty_subset Rᶜ) (by simp) hq2
    refine mem_biUnion.mpr ⟨(q1, M - #X + 1 - q1), ?_, ?_⟩
    · rw [HasAntidiagonal.mem_antidiagonal]; simp only [q1, min_def]; split_ifs <;> omega
    refine mem_biUnion.mpr ⟨Z1, mem_powersetCard.mpr ⟨subset_univ _, hZ1c⟩, ?_⟩
    refine mem_biUnion.mpr ⟨Z2, mem_powersetCard.mpr ⟨subset_univ _, hZ2c⟩, ?_⟩
    simp only [E2set, mem_product, Fintype.mem_piFinset]
    have key : ∀ (α : Tup M) (Z : Finset (Fin M)), Z ⊆ (img α X)ᶜ → ∀ j,
        Z.map (α j)⁻¹.toEmbedding ⊆ Xᶜ := by
      intro α Z hZ j y hy
      obtain ⟨z, hz, rfl⟩ := mem_map.mp hy
      rw [mem_compl]
      intro hx
      have : z ∈ img α X := map_sub_img α X j (mem_map.mpr ⟨_, hx, by simp⟩)
      exact (mem_compl.mp (hZ hz)) this
    refine ⟨fun j => ?_, fun j => ?_⟩
    · simp only [invsub, mem_filter, mem_univ, true_and]; exact key _ _ hZ1 j
    · simp only [invsub, mem_filter, mem_univ, true_and]; exact key _ _ hZ2 j

lemma card_tup : Fintype.card (Tup M) = (M.factorial) ^ 8 := by
  simp [Tup, Fintype.card_perm]

/-- the exact hypergeometric count `#{σ : σ(S) ⊆ Y} = M! · C(|Y|,|S|)/C(M,|S|)` -/
lemma card_mapsub_eq (S Y : Finset (Fin M)) :
    (#(mapsub S Y) : ℝ) = M.factorial * (((#Y).choose #S : ℝ) / M.choose #S) := by
  have h := card_mapsub_mul S Y
  simp only [Fintype.card_fin] at h
  have hC : (0 : ℝ) < M.choose #S := by exact_mod_cast Nat.choose_pos (card_fin S)
  have hR : (#(mapsub S Y) : ℝ) * M.choose #S = (#Y).choose #S * M.factorial := by exact_mod_cast h
  rw [mul_div_assoc', eq_div_iff hC.ne', hR, mul_comm]

lemma card_E1 (X Y : Finset (Fin M)) :
    (#(E1set X Y) : ℝ) = (M.factorial : ℝ) ^ 16 * (((#Y).choose #X : ℝ) / M.choose #X) ^ 8 := by
  simp only [E1set, card_product, Fintype.card_piFinset, prod_const, card_univ, card_tup,
    Fintype.card_fin]
  push_cast
  rw [card_mapsub_eq]
  ring

lemma card_E2 (X Z1 Z2 : Finset (Fin M)) :
    (#(E2set X Z1 Z2) : ℝ) = (M.factorial : ℝ) ^ 16 *
      (((#Xᶜ).choose #Z1 : ℝ) / M.choose #Z1) ^ 8 * (((#Xᶜ).choose #Z2 : ℝ) / M.choose #Z2) ^ 8 := by
  simp only [E2set, card_product, Fintype.card_piFinset, prod_const, card_univ,
    Fintype.card_fin, invsub, card_mapsub_inv]
  push_cast
  rw [card_mapsub_eq, card_mapsub_eq]
  ring

/-- the per-`X` union bound with the exact fractions, as a function of `t = |X|` -/
noncomputable def gt (M t : ℕ) : ℝ :=
  if 10 * t ≤ 3 * M then
    (M.choose (2 * t - 1) : ℝ) * (((2 * t - 1).choose t : ℝ) / M.choose t) ^ 8
  else ∑ q ∈ antidiagonal (M - t + 1), (M.choose q.1 : ℝ) * M.choose q.2 *
    (((M - t).choose q.1 : ℝ) / M.choose q.1) ^ 8 * (((M - t).choose q.2 : ℝ) / M.choose q.2) ^ 8

lemma gt_nonneg (M t : ℕ) : 0 ≤ gt M t := by unfold gt; split_ifs <;> positivity

lemma card_badW (X : Finset (Fin M)) :
    (#(badW X) : ℝ) ≤ (M.factorial : ℝ) ^ 16 * gt M #X := by
  unfold badW gt
  split_ifs with hsmall
  · refine (Nat.cast_le.mpr card_biUnion_le).trans (le_of_eq ?_)
    push_cast
    have : ∀ Y ∈ powersetCard (2 * #X - 1) (univ : Finset (Fin M)), (#(E1set X Y) : ℝ) =
        (M.factorial : ℝ) ^ 16 * (((2 * #X - 1).choose #X : ℝ) / M.choose #X) ^ 8 := by
      intro Y hY; rw [card_E1, (mem_powersetCard.mp hY).2]
    rw [sum_congr rfl this, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · have hXc : #Xᶜ = M - #X := by rw [card_compl, Fintype.card_fin]
    refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
    push_cast
    rw [mul_sum]
    refine sum_le_sum fun q _ => ?_
    refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
    push_cast
    calc ∑ Z1 ∈ powersetCard q.1 (univ : Finset (Fin M)),
          (#((powersetCard q.2 univ).biUnion fun Z2 => E2set X Z1 Z2) : ℝ)
        ≤ ∑ Z1 ∈ powersetCard q.1 (univ : Finset (Fin M)),
            ∑ Z2 ∈ powersetCard q.2 (univ : Finset (Fin M)),
              (M.factorial : ℝ) ^ 16 * (((M - #X).choose q.1 : ℝ) / M.choose q.1) ^ 8 *
                (((M - #X).choose q.2 : ℝ) / M.choose q.2) ^ 8 := by
          refine sum_le_sum fun Z1 hZ1 => (Nat.cast_le.mpr card_biUnion_le).trans ?_
          push_cast
          refine sum_le_sum fun Z2 hZ2 => le_of_eq ?_
          rw [card_E2, (mem_powersetCard.mp hZ1).2, (mem_powersetCard.mp hZ2).2, hXc]
      _ = _ := by
          rw [sum_const, sum_const, card_powersetCard, card_powersetCard, card_univ,
            Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
          ring

end Pair

section Analysis

open Real PermCount8

lemma exp_one_le : exp 1 ≤ 2.7182818286 := exp_one_lt_d9.le

lemma exp_one_ge : 2.7182818283 ≤ exp 1 := exp_one_gt_d9.le

/-- `e^{9/20} ≤ 1.5687` -/
lemma exp_920 : exp (9 / 20) ≤ 15687 / 10000 := by
  have h := exp_bound' (x := 9 / 20) (by norm_num) (by norm_num) (n := 4) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- `e^{17/20} ≤ 2.3398` -/
lemma exp_1720 : exp (17 / 20) ≤ 23398 / 10000 := by
  have h := exp_bound' (x := 17 / 20) (by norm_num) (by norm_num) (n := 5) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- `e^{7/8} ≤ 2.3991` -/
lemma exp_78 : exp (7 / 8) ≤ 23991 / 10000 := by
  have h := exp_bound' (x := 7 / 8) (by norm_num) (by norm_num) (n := 5) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- `e^{5/2} ≥ 10` -/
lemma exp_52 : 10 ≤ exp (5 / 2) := by
  have h1 := exp_one_ge
  have h2 := add_one_le_exp (1 / 2 : ℝ)
  rw [show (5 / 2 : ℝ) = 1 + 1 + 1 / 2 by norm_num, exp_add, exp_add]
  have h3 : (0 : ℝ) ≤ exp 1 := (exp_pos 1).le
  nlinarith [mul_le_mul h1 h1 (by norm_num) h3]

/-- `e^3 ≤ 20.1` -/
lemma exp_3 : exp 3 ≤ 201 / 10 := by
  have h1 := exp_one_le
  have h0 : (0 : ℝ) ≤ exp 1 := (exp_pos 1).le
  rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, exp_add, exp_add]
  have h2 : exp 1 * exp 1 ≤ 2.7182818286 * 2.7182818286 := mul_le_mul h1 h1 h0 (by norm_num)
  have h3 : exp 1 * exp 1 * exp 1 ≤ 2.7182818286 * 2.7182818286 * 2.7182818286 :=
    mul_le_mul h2 h1 h0 (by norm_num)
  linarith

/-- **the E1 analytic bound** (exact fractions, (W1), (W2)):
`C(M,t) C(M,2t−1) [C(2t−1,t)/C(M,t)]^8 ≤ 2x e^{−3 + 1/(2t−1) − 1/(2t)} (64 x⁵ e^{1+1.5x})^t`
with `x = t/M ≤ 0.3`, hence `≤ 0.06 (0.7)^t` for every `t ≥ 1`. -/
lemma small_bound (M t : ℕ) (hM : 12 ≤ M) (ht : 1 ≤ t) (hs : 10 * t ≤ 3 * M) :
    (M.choose t : ℝ) * ((M.choose (2 * t - 1) : ℝ) *
      (((2 * t - 1).choose t : ℝ) / M.choose t) ^ 8) ≤ 6 / 100 * (7 / 10) ^ t := by
  set m := 2 * t - 1 with hm
  have hm1 : 1 ≤ m := by omega
  have hmM : m ≤ M := by omega
  have h8 : 8 * t = m + (6 * t + 1) := by omega
  have hMR : (12 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hT : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hmR : (m : ℝ) = 2 * t - 1 := by rw [hm, Nat.cast_sub (by omega)]; push_cast; ring
  have hm0 : (0 : ℝ) < m := by rw [hmR]; linarith
  set x : ℝ := (t : ℝ) / M with hx
  have hx0 : 0 < x := by positivity
  have hx3 : x ≤ 3 / 10 := by
    rw [hx, div_le_iff₀ hM0]
    have : (10 * t : ℝ) ≤ 3 * M := by exact_mod_cast hs
    linarith
  -- (W1) for `C(M,t)`
  have c1 : (M.choose t : ℝ) ≤ (1 / x) ^ t * exp (t - (t : ℝ) * (t - 1) / (2 * M)) := by
    have h := choose_mul_pow_le M t (by omega)
    have hTt : (0 : ℝ) < (t : ℝ) ^ t := by positivity
    rw [show (1 / x) ^ t = (M : ℝ) ^ t / (t : ℝ) ^ t by rw [hx, one_div_div, div_pow],
      div_mul_eq_mul_div, le_div_iff₀ hTt]
    exact h
  -- (W1) for `C(M,m)`, times `(m/M)^m`
  have c2 : (M.choose m : ℝ) * ((m : ℝ) / M) ^ m ≤ exp (m - (m : ℝ) * (m - 1) / (2 * M)) := by
    have h := choose_mul_pow_le M m (by omega)
    have hMm : (0 : ℝ) < (M : ℝ) ^ m := by positivity
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ hMm]
    linarith [h]
  -- (W2) to the 8th power
  have c3 : ((m.choose t : ℝ) / M.choose t) ^ 8 ≤
      ((m : ℝ) / M) ^ (8 * t) * exp (-(4 * (1 / (m : ℝ) - 1 / M) * ((t : ℝ) * (t - 1)))) := by
    have h := choose_ratio_le m M t hm1 hmM
    have h0 : (0 : ℝ) ≤ (m.choose t : ℝ) / M.choose t := by positivity
    calc ((m.choose t : ℝ) / M.choose t) ^ 8
        ≤ (((m : ℝ) / M) ^ t * exp (-((1 / (m : ℝ) - 1 / M) * ((t : ℝ) * (t - 1) / 2)))) ^ 8 :=
          pow_le_pow_left₀ h0 h 8
      _ = _ := by
          rw [mul_pow, ← pow_mul, mul_comm t 8, ← exp_nat_mul]
          congr 2
          push_cast
          try ring
  -- `(m/M)^{6t+1} ≤ (2x)^{6t+1} e^{−(6t+1)/(2t)}`
  have c4 : ((m : ℝ) / M) ^ (6 * t + 1) ≤
      (2 * x) ^ (6 * t + 1) * exp (-(((6 * t + 1 : ℕ) : ℝ) * (1 / (2 * t)))) := by
    have e : (m : ℝ) / M = 2 * x * (1 - 1 / (2 * t)) := by
      rw [hmR, hx]; field_simp
      try ring
    rw [e, mul_pow]
    refine mul_le_mul_of_nonneg_left (one_sub_pow_le _ ?_ _) (by positivity)
    rw [div_le_one (by positivity)]; linarith
  -- assemble
  have key : (M.choose t : ℝ) * ((M.choose m : ℝ) * ((m.choose t : ℝ) / M.choose t) ^ 8) ≤
      (1 / x) ^ t * exp (t - (t : ℝ) * (t - 1) / (2 * M)) *
        (exp (m - (m : ℝ) * (m - 1) / (2 * M)) *
          ((2 * x) ^ (6 * t + 1) * exp (-(((6 * t + 1 : ℕ) : ℝ) * (1 / (2 * t))))) *
          exp (-(4 * (1 / (m : ℝ) - 1 / M) * ((t : ℝ) * (t - 1))))) := by
    have hB : (M.choose m : ℝ) * ((m.choose t : ℝ) / M.choose t) ^ 8 ≤
        exp (m - (m : ℝ) * (m - 1) / (2 * M)) *
          ((2 * x) ^ (6 * t + 1) * exp (-(((6 * t + 1 : ℕ) : ℝ) * (1 / (2 * t))))) *
          exp (-(4 * (1 / (m : ℝ) - 1 / M) * ((t : ℝ) * (t - 1)))) := by
      calc (M.choose m : ℝ) * ((m.choose t : ℝ) / M.choose t) ^ 8
          ≤ (M.choose m : ℝ) * (((m : ℝ) / M) ^ (8 * t) *
              exp (-(4 * (1 / (m : ℝ) - 1 / M) * ((t : ℝ) * (t - 1))))) :=
            mul_le_mul_of_nonneg_left c3 (by positivity)
        _ = ((M.choose m : ℝ) * ((m : ℝ) / M) ^ m) * ((m : ℝ) / M) ^ (6 * t + 1) *
              exp (-(4 * (1 / (m : ℝ) - 1 / M) * ((t : ℝ) * (t - 1)))) := by
            rw [h8, pow_add]; ring
        _ ≤ _ := by gcongr
    exact mul_le_mul c1 hB (by positivity) (by positivity)
  -- the exponent
  have hexp : (t - (t : ℝ) * (t - 1) / (2 * M)) + (m - (m : ℝ) * (m - 1) / (2 * M)) +
      (-(((6 * t + 1 : ℕ) : ℝ) * (1 / (2 * t)))) +
      (-(4 * (1 / (m : ℝ) - 1 / M) * ((t : ℝ) * (t - 1)))) ≤ t * (1 + 3 / 2 * x) - 5 / 2 := by
    have e1 : 4 * (1 / (m : ℝ) - 1 / M) * ((t : ℝ) * (t - 1)) =
        m - 1 / m - 4 * (t : ℝ) * (t - 1) / M := by
      rw [hmR]; field_simp; ring
    have e2 : ((6 * t + 1 : ℕ) : ℝ) * (1 / (2 * t)) = 3 + 1 / (2 * t) := by
      push_cast; field_simp; ring
    have e3 : (t : ℝ) * (1 + 3 / 2 * x) - ((t : ℝ) - (t : ℝ) * (t - 1) / (2 * M) -
        (m : ℝ) * (m - 1) / (2 * M) + 4 * (t : ℝ) * (t - 1) / M) = ((t : ℝ) + 2) / (2 * M) := by
      rw [hmR, hx]; field_simp; ring
    have e4 : 1 / (m : ℝ) - 1 / (2 * t) ≤ 1 / 2 := by
      rw [hmR, div_sub_div _ _ (by linarith) (by linarith), div_le_div_iff₀ (by nlinarith) (by norm_num)]
      nlinarith
    have e5 : 0 ≤ ((t : ℝ) + 2) / (2 * M) := by positivity
    rw [e1, e2]; linarith
  have hpow : (1 / x) ^ t * (2 * x) ^ (6 * t + 1) = 2 * x * (2 ^ 6 * x ^ 5) ^ t := by
    rw [pow_succ, pow_mul, ← mul_assoc, ← mul_pow,
      show 1 / x * (2 * x) ^ 6 = 2 ^ 6 * x ^ 5 by field_simp]
    ring
  -- the numbers
  have hb : 2 ^ 6 * x ^ 5 * exp (1 + 3 / 2 * x) ≤ 7 / 10 := by
    calc 2 ^ 6 * x ^ 5 * exp (1 + 3 / 2 * x) ≤ 2 ^ 6 * (3 / 10) ^ 5 * exp (1 + 3 / 2 * (3 / 10)) := by
          gcongr
      _ = 2 ^ 6 * (3 / 10) ^ 5 * (exp 1 * exp (9 / 20)) := by rw [← exp_add]; norm_num
      _ ≤ 2 ^ 6 * (3 / 10) ^ 5 * (2.7182818286 * (15687 / 10000)) := by
          gcongr
          · exact exp_one_le
          · exact exp_920
      _ ≤ 7 / 10 := by norm_num
  have ha : 2 * x * exp (-(5 / 2)) ≤ 6 / 100 := by
    have h1 : exp (-(5 / 2)) ≤ 1 / 10 := by
      rw [exp_neg, inv_eq_one_div, div_le_div_iff₀ (exp_pos _) (by norm_num)]
      linarith [exp_52]
    have h2 : 0 ≤ exp (-(5 / 2) : ℝ) := (exp_pos _).le
    nlinarith
  calc _ ≤ _ := key
    _ = 2 * x * (2 ^ 6 * x ^ 5) ^ t * exp ((t - (t : ℝ) * (t - 1) / (2 * M)) +
          (m - (m : ℝ) * (m - 1) / (2 * M)) + (-(((6 * t + 1 : ℕ) : ℝ) * (1 / (2 * t)))) +
          (-(4 * (1 / (m : ℝ) - 1 / M) * ((t : ℝ) * (t - 1))))) := by
        rw [exp_add, exp_add, exp_add, ← hpow]; ring
    _ ≤ 2 * x * (2 ^ 6 * x ^ 5) ^ t * exp (t * (1 + 3 / 2 * x) - 5 / 2) := by gcongr
    _ = (2 * x * exp (-(5 / 2))) * (2 ^ 6 * x ^ 5 * exp (1 + 3 / 2 * x)) ^ t := by
        rw [show (t : ℝ) * (1 + 3 / 2 * x) - 5 / 2 = t * (1 + 3 / 2 * x) + -(5 / 2) by ring,
          exp_add, mul_pow, exp_nat_mul]
        ring
    _ ≤ 6 / 100 * (7 / 10) ^ t :=
        mul_le_mul ha (pow_le_pow_left₀ (by positivity) hb t) (by positivity) (by norm_num)

/-- **the E2 analytic bound** (exact fractions, Vandermonde, (W1), (W2)):
`C(M,u) Σ_{z₁+z₂=u+1} C(M,z₁)C(M,z₂) [C(u,z₁)/C(M,z₁)]^8 [C(u,z₂)/C(M,z₂)]^8
  ≤ 2y⁷ e^{y/4 + 2/u} (2y⁶ e^{1.25y})^u` with `y = u/M`. -/
lemma large_bound (M u : ℕ) (hM : 12 ≤ M) (hu1 : 1 ≤ u) (hu : 10 * u < 7 * M) :
    (M.choose u : ℝ) * ∑ q ∈ antidiagonal (u + 1), (M.choose q.1 : ℝ) * M.choose q.2 *
      ((u.choose q.1 : ℝ) / M.choose q.1) ^ 8 * ((u.choose q.2 : ℝ) / M.choose q.2) ^ 8 ≤
    2 * ((u : ℝ) / M) ^ 7 * exp ((u : ℝ) / M / 4 + 2 / u) *
      (2 * ((u : ℝ) / M) ^ 6 * exp (5 / 4 * ((u : ℝ) / M))) ^ u := by
  have huM : u ≤ M := by omega
  have hMR : (12 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hU : (1 : ℝ) ≤ u := by exact_mod_cast hu1
  have hU0 : (0 : ℝ) < u := by linarith
  have hUM : (u : ℝ) ≤ M := by exact_mod_cast huM
  set y : ℝ := (u : ℝ) / M with hy
  have hy0 : 0 < y := by positivity
  have hd : 0 ≤ 1 / (u : ℝ) - 1 / M := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le hU0 hUM
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = y ^ (8 * (u + 1)) * exp (-(2 * (1 / (u : ℝ) - 1 / M) * ((u : ℝ) ^ 2 - 1))) :=
    ⟨_, rfl⟩
  -- the fractions
  have hf : ∀ q ∈ antidiagonal (u + 1), ((u.choose q.1 : ℝ) / M.choose q.1) ^ 8 *
      ((u.choose q.2 : ℝ) / M.choose q.2) ^ 8 ≤ K := by
    intro q hq
    rw [HasAntidiagonal.mem_antidiagonal] at hq
    have h1 := choose_ratio_le u M q.1 hu1 huM
    have h2 := choose_ratio_le u M q.2 hu1 huM
    have hq' : (q.1 : ℝ) + q.2 = u + 1 := by exact_mod_cast hq
    have hS : (u : ℝ) ^ 2 - 1 ≤ 2 * ((q.1 : ℝ) * (q.1 - 1) + (q.2 : ℝ) * (q.2 - 1)) := by
      nlinarith [sq_nonneg ((q.1 : ℝ) - q.2)]
    calc ((u.choose q.1 : ℝ) / M.choose q.1) ^ 8 * ((u.choose q.2 : ℝ) / M.choose q.2) ^ 8
        ≤ (y ^ q.1 * exp (-((1 / (u : ℝ) - 1 / M) * ((q.1 : ℝ) * (q.1 - 1) / 2)))) ^ 8 *
          (y ^ q.2 * exp (-((1 / (u : ℝ) - 1 / M) * ((q.2 : ℝ) * (q.2 - 1) / 2)))) ^ 8 := by
          gcongr
      _ = y ^ (8 * (u + 1)) * exp (-(4 * (1 / (u : ℝ) - 1 / M) *
            ((q.1 : ℝ) * (q.1 - 1) + (q.2 : ℝ) * (q.2 - 1)))) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← exp_nat_mul, ← exp_nat_mul, ← hq,
            show 8 * (q.1 + q.2) = q.1 * 8 + q.2 * 8 by ring, pow_add,
            show -(4 * (1 / (u : ℝ) - 1 / M) * ((q.1 : ℝ) * (q.1 - 1) + (q.2 : ℝ) * (q.2 - 1))) =
              ((8 : ℕ) : ℝ) * -((1 / (u : ℝ) - 1 / M) * ((q.1 : ℝ) * (q.1 - 1) / 2)) +
              ((8 : ℕ) : ℝ) * -((1 / (u : ℝ) - 1 / M) * ((q.2 : ℝ) * (q.2 - 1) / 2)) by push_cast; ring,
            exp_add]
          ring
      _ ≤ K := by
          rw [hK]
          refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
          nlinarith [mul_le_mul_of_nonneg_left hS hd]
  -- Vandermonde
  have hsum : ∑ q ∈ antidiagonal (u + 1), (M.choose q.1 : ℝ) * M.choose q.2 *
      ((u.choose q.1 : ℝ) / M.choose q.1) ^ 8 * ((u.choose q.2 : ℝ) / M.choose q.2) ^ 8 ≤
      ((2 * M).choose (u + 1) : ℝ) * K := by
    calc _ ≤ ∑ q ∈ antidiagonal (u + 1), (M.choose q.1 : ℝ) * M.choose q.2 * K := by
          refine sum_le_sum fun q hq => ?_
          rw [mul_assoc _ (((u.choose q.1 : ℝ) / M.choose q.1) ^ 8)]
          exact mul_le_mul_of_nonneg_left (hf q hq) (by positivity)
      _ = ((2 * M).choose (u + 1) : ℝ) * K := by
          rw [← sum_mul, two_mul, Nat.add_choose_eq]; push_cast; ring
  -- (W1) for `C(M,u)`
  have b1 : (M.choose u : ℝ) ≤ (1 / y) ^ u * exp (u - (u : ℝ) * (u - 1) / (2 * M)) := by
    have h := choose_mul_pow_le M u (by omega)
    have hUu : (0 : ℝ) < (u : ℝ) ^ u := by positivity
    rw [show (1 / y) ^ u = (M : ℝ) ^ u / (u : ℝ) ^ u by rw [hy, one_div_div, div_pow],
      div_mul_eq_mul_div, le_div_iff₀ hUu]
    exact h
  -- (W1) for `C(2M,u+1)` and `(u/(u+1))^{u+1} ≤ e^{−1}`
  have b2 : ((2 * M).choose (u + 1) : ℝ) ≤
      2 ^ (u + 1) * (1 / y) ^ (u + 1) * exp (u - ((u : ℝ) + 1) * u / (4 * M)) := by
    have h := choose_mul_pow_le (2 * M) (u + 1) (by omega)
    push_cast at h
    have hU1 : (0 : ℝ) < ((u : ℝ) + 1) ^ (u + 1) := by positivity
    have hr : (u : ℝ) ^ (u + 1) ≤ exp (-1) * ((u : ℝ) + 1) ^ (u + 1) := by
      have h3 := one_sub_pow_le (1 / ((u : ℝ) + 1)) (by rw [div_le_one (by positivity)]; linarith) (u + 1)
      have e1 : 1 - 1 / ((u : ℝ) + 1) = u / (u + 1) := by field_simp; ring
      have e2 : -(((u + 1 : ℕ) : ℝ) * (1 / ((u : ℝ) + 1))) = -1 := by push_cast; field_simp
      rw [e1, e2, div_pow, div_le_iff₀ hU1] at h3
      linarith
    rw [← mul_le_mul_iff_of_pos_right hU1]
    calc ((2 * M).choose (u + 1) : ℝ) * ((u : ℝ) + 1) ^ (u + 1)
        ≤ (2 * (M : ℝ)) ^ (u + 1) * exp ((u : ℝ) + 1 - ((u : ℝ) + 1) * ((u : ℝ) + 1 - 1) / (2 * (2 * M))) := h
      _ = 2 ^ (u + 1) * (1 / y) ^ (u + 1) * (u : ℝ) ^ (u + 1) * (exp 1 *
            exp (u - ((u : ℝ) + 1) * u / (4 * M))) := by
          rw [← exp_add, show (1 : ℝ) + (u - ((u : ℝ) + 1) * u / (4 * M)) =
            (u : ℝ) + 1 - ((u : ℝ) + 1) * ((u : ℝ) + 1 - 1) / (2 * (2 * M)) by ring, hy,
            one_div_div, div_pow, mul_pow]
          field_simp
      _ ≤ 2 ^ (u + 1) * (1 / y) ^ (u + 1) * (exp (-1) * ((u : ℝ) + 1) ^ (u + 1)) * (exp 1 *
            exp (u - ((u : ℝ) + 1) * u / (4 * M))) := by gcongr
      _ = _ := by
          rw [show exp (-1) = (exp 1)⁻¹ from exp_neg 1]
          field_simp
  -- assemble
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hy' : y ≠ 0 := hy0.ne'
  have hpow : (1 / y) ^ u * (2 ^ (u + 1) * (1 / y) ^ (u + 1)) * y ^ (8 * (u + 1)) =
      2 * y ^ 7 * (2 * y ^ 6) ^ u := by
    rw [one_div_pow, one_div_pow]
    field_simp
    ring
  have hexp : ((u : ℝ) - (u : ℝ) * (u - 1) / (2 * M)) + ((u : ℝ) - ((u : ℝ) + 1) * u / (4 * M)) +
      (-(2 * (1 / (u : ℝ) - 1 / M) * ((u : ℝ) ^ 2 - 1))) ≤ y / 4 + 2 / u + u * (5 / 4 * y) := by
    have e : y / 4 + 2 / u + u * (5 / 4 * y) - (((u : ℝ) - (u : ℝ) * (u - 1) / (2 * M)) +
        ((u : ℝ) - ((u : ℝ) + 1) * u / (4 * M)) + (-(2 * (1 / (u : ℝ) - 1 / M) * ((u : ℝ) ^ 2 - 1)))) =
        2 / M := by
      rw [hy]; field_simp; ring
    have : 0 ≤ 2 / (M : ℝ) := by positivity
    linarith
  calc (M.choose u : ℝ) * ∑ q ∈ antidiagonal (u + 1), (M.choose q.1 : ℝ) * M.choose q.2 *
        ((u.choose q.1 : ℝ) / M.choose q.1) ^ 8 * ((u.choose q.2 : ℝ) / M.choose q.2) ^ 8
      ≤ ((1 / y) ^ u * exp (u - (u : ℝ) * (u - 1) / (2 * M))) *
          ((2 ^ (u + 1) * (1 / y) ^ (u + 1) * exp (u - ((u : ℝ) + 1) * u / (4 * M))) * K) :=
        mul_le_mul b1 (hsum.trans (mul_le_mul_of_nonneg_right b2 hK0))
          (sum_nonneg fun q _ => by positivity) (by positivity)
    _ = ((1 / y) ^ u * (2 ^ (u + 1) * (1 / y) ^ (u + 1)) * y ^ (8 * (u + 1))) *
          (exp ((u : ℝ) - (u : ℝ) * (u - 1) / (2 * M)) *
            exp ((u : ℝ) - ((u : ℝ) + 1) * u / (4 * M)) *
            exp (-(2 * (1 / (u : ℝ) - 1 / M) * ((u : ℝ) ^ 2 - 1)))) := by
        rw [hK]; ring
    _ = 2 * y ^ 7 * (2 * y ^ 6) ^ u * exp (((u : ℝ) - (u : ℝ) * (u - 1) / (2 * M)) +
          ((u : ℝ) - ((u : ℝ) + 1) * u / (4 * M)) +
          (-(2 * (1 / (u : ℝ) - 1 / M) * ((u : ℝ) ^ 2 - 1)))) := by
        rw [hpow, ← exp_add, ← exp_add]
    _ ≤ 2 * y ^ 7 * (2 * y ^ 6) ^ u * exp (y / 4 + 2 / u + u * (5 / 4 * y)) := by gcongr
    _ = _ := by
        rw [exp_add, mul_pow, mul_pow, ← exp_nat_mul]; ring

/-- the E1 term bound -/
noncomputable def fA (t : ℕ) : ℝ := 6 / 100 * (7 / 10) ^ t

/-- the E2 term bound -/
noncomputable def fB (u : ℕ) : ℝ := if u ≤ 2 then 1 / 1000 else 39 / 100 * (57 / 100) ^ u

lemma fA_nonneg (t : ℕ) : 0 ≤ fA t := by unfold fA; positivity
lemma fB_nonneg (u : ℕ) : 0 ≤ fB u := by unfold fB; split_ifs <;> positivity

/-- the E2 bound in numbers: `≤ 0.39 (0.57)^u` for `u ≥ 3`, `≤ 10⁻³` for `u ≤ 2` -/
lemma large_num (M u : ℕ) (hM : 12 ≤ M) (hu1 : 1 ≤ u) (hu : 10 * u < 7 * M) :
    2 * ((u : ℝ) / M) ^ 7 * exp ((u : ℝ) / M / 4 + 2 / u) *
      (2 * ((u : ℝ) / M) ^ 6 * exp (5 / 4 * ((u : ℝ) / M))) ^ u ≤ fB u := by
  have hMR : (12 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hU : (1 : ℝ) ≤ u := by exact_mod_cast hu1
  set y : ℝ := (u : ℝ) / M with hy
  have hy0 : 0 < y := by positivity
  have hy7 : y ≤ 7 / 10 := by
    rw [hy, div_le_iff₀ hM0]
    have : (10 * u : ℝ) < 7 * M := by exact_mod_cast hu
    linarith
  unfold fB
  split_ifs with h2
  · have hy6 : y ≤ 1 / 6 := by
      rw [hy, div_le_iff₀ hM0]
      have : (u : ℝ) ≤ 2 := by exact_mod_cast h2
      linarith
    have hbase : 2 * y ^ 6 * exp (5 / 4 * y) ≤ 1 := by
      calc 2 * y ^ 6 * exp (5 / 4 * y) ≤ 2 * (1 / 6) ^ 6 * exp 1 := by
            gcongr; linarith
        _ ≤ 2 * (1 / 6) ^ 6 * 2.7182818286 := by gcongr; exact exp_one_le
        _ ≤ 1 := by norm_num
    have hpre : 2 * y ^ 7 * exp (y / 4 + 2 / u) ≤ 1 / 1000 := by
      have h2u : 2 / (u : ℝ) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      calc 2 * y ^ 7 * exp (y / 4 + 2 / u) ≤ 2 * (1 / 6) ^ 7 * exp 3 := by
            gcongr; linarith
        _ ≤ 2 * (1 / 6) ^ 7 * (201 / 10) := by gcongr; exact exp_3
        _ ≤ 1 / 1000 := by norm_num
    calc 2 * y ^ 7 * exp (y / 4 + 2 / u) * (2 * y ^ 6 * exp (5 / 4 * y)) ^ u ≤ 1 / 1000 * 1 ^ u :=
          mul_le_mul hpre (pow_le_pow_left₀ (by positivity) hbase u) (by positivity) (by norm_num)
      _ = 1 / 1000 := by simp
  · have hu3 : (3 : ℝ) ≤ u := by
      have : 3 ≤ u := by omega
      exact_mod_cast this
    have hbase : 2 * y ^ 6 * exp (5 / 4 * y) ≤ 57 / 100 := by
      calc 2 * y ^ 6 * exp (5 / 4 * y) ≤ 2 * (7 / 10) ^ 6 * exp (7 / 8) := by
            gcongr; linarith
        _ ≤ 2 * (7 / 10) ^ 6 * (23991 / 10000) := by gcongr; exact exp_78
        _ ≤ 57 / 100 := by norm_num
    have hpre : 2 * y ^ 7 * exp (y / 4 + 2 / u) ≤ 39 / 100 := by
      have h2u : 2 / (u : ℝ) ≤ 2 / 3 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      calc 2 * y ^ 7 * exp (y / 4 + 2 / u) ≤ 2 * (7 / 10) ^ 7 * exp (17 / 20) := by
            gcongr; linarith
        _ ≤ 2 * (7 / 10) ^ 7 * (23398 / 10000) := by gcongr; exact exp_1720
        _ ≤ 39 / 100 := by norm_num
    exact mul_le_mul hpre (pow_le_pow_left₀ (by positivity) hbase u) (by positivity) (by norm_num)

end Analysis

section Main

variable {M : ℕ}

lemma geom_le (q : ℝ) (h0 : 0 ≤ q) (h1 : q < 1) (n : ℕ) :
    ∑ i ∈ range n, q ^ i ≤ 1 / (1 - q) := by
  rw [geom_sum_eq h1.ne n]
  have e : (q ^ n - 1) / (q - 1) = (1 - q ^ n) / (1 - q) := by
    rw [div_eq_div_iff (by linarith) (by linarith)]; ring
  rw [e]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg h0 n]) (by linarith)

/-- **the per-side total**: `Σ_t A_t + Σ_u B_u ≤ 0.2 + 0.171 < 0.38` -/
lemma sum_bound (M : ℕ) : ∑ t ∈ Icc 1 M, (fA t + fB (M - t)) ≤ 38 / 100 := by
  rw [sum_add_distrib]
  have hA : ∑ t ∈ Icc 1 M, fA t ≤ 6 / 100 * (10 / 3) := by
    unfold fA
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc ∑ t ∈ Icc 1 M, (7 / 10 : ℝ) ^ t ≤ ∑ t ∈ range (M + 1), (7 / 10 : ℝ) ^ t := by
          refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => by positivity
          simp only [mem_Icc] at hx; simp only [mem_range]; omega
      _ ≤ 1 / (1 - 7 / 10) := geom_le _ (by norm_num) (by norm_num) _
      _ = 10 / 3 := by norm_num
  have hB : ∑ t ∈ Icc 1 M, fB (M - t) ≤ 3 / 1000 + 39 / 100 * (57 / 100) ^ 3 * (100 / 43) := by
    have hinj : ∀ x ∈ Icc 1 M, ∀ y ∈ Icc 1 M, M - x = M - y → x = y := by
      intro x hx y hy h; simp only [mem_Icc] at hx hy; omega
    rw [← sum_image (f := fB) hinj]
    calc ∑ i ∈ (Icc 1 M).image (fun t => M - t), fB i ≤ ∑ i ∈ range (3 + M), fB i := by
          refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun i _ _ => fB_nonneg i
          obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
          simp only [mem_Icc] at ht; simp only [mem_range]; omega
      _ = ∑ i ∈ range 3, fB i + ∑ i ∈ range M, fB (3 + i) := sum_range_add _ _ _
      _ ≤ 3 / 1000 + 39 / 100 * (57 / 100) ^ 3 * (100 / 43) := by
          have h1 : ∑ i ∈ range 3, fB i = 3 / 1000 := by
            simp [Finset.sum_range_succ, fB]; norm_num
          have h2 : ∑ i ∈ range M, fB (3 + i) ≤ 39 / 100 * (57 / 100) ^ 3 * (100 / 43) := by
            have e : ∀ i ∈ range M, fB (3 + i) = 39 / 100 * (57 / 100) ^ 3 * (57 / 100 : ℝ) ^ i := by
              intro i _
              unfold fB
              rw [if_neg (by omega), pow_add]; ring
            rw [sum_congr rfl e, ← mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            calc ∑ i ∈ range M, (57 / 100 : ℝ) ^ i ≤ 1 / (1 - 57 / 100) :=
                  geom_le _ (by norm_num) (by norm_num) _
              _ = 100 / 43 := by norm_num
          rw [h1]; linarith
  calc ∑ t ∈ Icc 1 M, fA t + ∑ t ∈ Icc 1 M, fB (M - t)
      ≤ 6 / 100 * (10 / 3) + (3 / 1000 + 39 / 100 * (57 / 100) ^ 3 * (100 / 43)) := add_le_add hA hB
    _ ≤ 38 / 100 := by norm_num

lemma term_bound (hM : 12 ≤ M) (t : ℕ) (ht : t ∈ Icc 1 M) :
    (M.choose t : ℝ) * gt M t ≤ fA t + fB (M - t) := by
  simp only [mem_Icc] at ht
  have hA0 := fA_nonneg t
  have hB0 := fB_nonneg (M - t)
  unfold gt
  split_ifs with hs
  · have := small_bound M t hM ht.1 hs
    unfold fA; linarith
  · rcases Nat.eq_zero_or_pos (M - t) with hu0 | hu0
    · -- `X` is everything: the events are empty
      rw [hu0]
      have : ∑ q ∈ antidiagonal (0 + 1), (M.choose q.1 : ℝ) * M.choose q.2 *
          (((0 : ℕ).choose q.1 : ℝ) / M.choose q.1) ^ 8 *
          (((0 : ℕ).choose q.2 : ℝ) / M.choose q.2) ^ 8 = 0 := by
        simp [Finset.Nat.antidiagonal_succ]
      have h0 := fB_nonneg 0
      rw [this, mul_zero]; linarith
    · have hl := large_bound M (M - t) hM hu0 (by omega)
      have hn := large_num M (M - t) hM hu0 (by omega)
      rw [Nat.choose_symm ht.2] at hl
      linarith
open scoped Classical in
/-- **one side**: fewer than half of all pairs of 8-tuples are bad -/
theorem card_badPair (hM : 12 ≤ M) :
    2 * #(univ.filter fun ab : Tup M × Tup M => ¬ GoodPair ab.1 ab.2) < (M.factorial) ^ 16 := by
  set Xs := univ.filter fun X : Finset (Fin M) => 1 ≤ #X
  set F : ℝ := (M.factorial : ℝ) ^ 16
  have hF : 0 < F := by positivity
  have h1 : (#(univ.filter fun ab : Tup M × Tup M => ¬ GoodPair ab.1 ab.2) : ℝ) ≤
      ∑ X ∈ Xs, F * gt M #X := by
    have := (card_le_card (bad_sub (M := M))).trans card_biUnion_le
    refine (Nat.cast_le.mpr this).trans ?_
    push_cast
    exact sum_le_sum fun X _ => card_badW X
  have hmaps : Set.MapsTo (fun X : Finset (Fin M) => #X) ↑Xs ↑(Icc 1 M) := by
    intro X hX
    simp only [Xs, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hX
    simp only [coe_Icc, Set.mem_Icc]; exact ⟨hX, card_fin X⟩
  have h2 : ∑ X ∈ Xs, F * gt M #X ≤ ∑ t ∈ Icc 1 M, F * ((M.choose t : ℝ) * gt M t) := by
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_le_sum fun t ht => ?_
    have hfib : ∀ X ∈ Xs.filter (fun X => #X = t), F * gt M #X = F * gt M t := by
      intro X hX; rw [(mem_filter.mp hX).2]
    rw [sum_congr rfl hfib, sum_const, nsmul_eq_mul]
    have hc : #(Xs.filter fun X => #X = t) ≤ M.choose t := by
      calc #(Xs.filter fun X => #X = t) ≤ #(powersetCard t (univ : Finset (Fin M))) := by
            refine card_le_card fun X hX => ?_
            exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hX).2⟩
        _ = M.choose t := by rw [card_powersetCard, card_univ, Fintype.card_fin]
    have hcR : (#(Xs.filter fun X => #X = t) : ℝ) ≤ M.choose t := by exact_mod_cast hc
    have := gt_nonneg M t
    calc (#(Xs.filter fun X => #X = t) : ℝ) * (F * gt M t) ≤ (M.choose t : ℝ) * (F * gt M t) :=
          mul_le_mul_of_nonneg_right hcR (by positivity)
      _ = F * ((M.choose t : ℝ) * gt M t) := by ring
  have h3 : ∑ t ∈ Icc 1 M, F * ((M.choose t : ℝ) * gt M t) ≤ F * (38 / 100) := by
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hF.le
    exact (sum_le_sum fun t ht => term_bound hM t ht).trans (sum_bound M)
  have h4 : (2 * #(univ.filter fun ab : Tup M × Tup M => ¬ GoodPair ab.1 ab.2) : ℝ) <
      ((M.factorial ^ 16 : ℕ) : ℝ) := by
    push_cast
    have := h1.trans (h2.trans h3)
    change _ < F
    linarith
  exact_mod_cast h4

/-- a triple of 8-tuples `(ρ, τ, κ)` -/
abbrev Trip (M : ℕ) := Tup M × Tup M × Tup M

/-- both sides expand -/
def GoodTrip (w : Trip M) : Prop := GoodPair w.1 (tinv w.2.2) ∧ GoodPair w.2.1 w.2.2

open scoped Classical in
theorem exists_goodTrip (hM : 12 ≤ M) : ∃ w : Trip M, GoodTrip w := by
  set bad := univ.filter fun ab : Tup M × Tup M => ¬ GoodPair ab.1 ab.2
  have hb := card_badPair hM
  set A := univ.filter fun w : Trip M => ¬ GoodPair w.1 (tinv w.2.2)
  set B := univ.filter fun w : Trip M => ¬ GoodPair w.2.1 w.2.2
  have hB : B = (univ : Finset (Tup M)) ×ˢ bad := by
    ext w; simp [B, bad]
  have hA : A ⊆ (bad ×ˢ (univ : Finset (Tup M))).image
      (fun v : (Tup M × Tup M) × Tup M => (v.1.1, v.2, tinv v.1.2)) := by
    intro w hw
    simp only [A, mem_filter, mem_univ, true_and] at hw
    refine mem_image.mpr ⟨((w.1, tinv w.2.2), w.2.1), ?_, ?_⟩
    · simp [bad, hw]
    · simp [tinv_tinv]
  have hcA : #A ≤ #bad * (M.factorial) ^ 8 := by
    refine (card_le_card hA).trans (card_image_le.trans (le_of_eq ?_))
    rw [card_product, card_univ, card_tup]
  have hcB : #B = (M.factorial) ^ 8 * #bad := by
    rw [hB, card_product, card_univ, card_tup]
  have hsub : univ.filter (fun w : Trip M => ¬ GoodTrip w) ⊆ A ∪ B := by
    intro w hw
    simp only [mem_filter, mem_univ, true_and, GoodTrip, not_and_or] at hw
    rcases hw with h | h
    · exact mem_union_left _ (by simp [A, h])
    · exact mem_union_right _ (by simp [B, h])
  have hlt : #(univ.filter fun w : Trip M => ¬ GoodTrip w) < Fintype.card (Trip M) := by
    have hcard : Fintype.card (Trip M) = (M.factorial) ^ 8 * ((M.factorial) ^ 8 *
        (M.factorial) ^ 8) := by
      simp only [Trip, Fintype.card_prod, card_tup]
    rw [hcard]
    calc #(univ.filter fun w : Trip M => ¬ GoodTrip w) ≤ #(A ∪ B) := card_le_card hsub
      _ ≤ #A + #B := card_union_le _ _
      _ ≤ #bad * (M.factorial) ^ 8 + (M.factorial) ^ 8 * #bad := by rw [hcB]; omega
      _ = (2 * #bad) * (M.factorial) ^ 8 := by ring
      _ < (M.factorial) ^ 16 * (M.factorial) ^ 8 :=
          Nat.mul_lt_mul_of_pos_right hb (pow_pos (Nat.factorial_pos M) 8)
      _ = (M.factorial) ^ 8 * ((M.factorial) ^ 8 * (M.factorial) ^ 8) := by ring
  obtain ⟨w, hw⟩ := exists_not_of_card_lt _ hlt
  exact ⟨w, not_not.mp hw⟩

/-- the 8/8/8 gadget of the permutation blocks `ρ, τ, κ` -/
def E8 (ρ τ κ : Tup M) : Finset (Slot M × Slot M) :=
  (univ.image fun p : Fin 8 × Fin M => ((Sum.inl (ρ p.1 p.2) : Slot M), (Sum.inr p.2 : Slot M))) ∪
  (univ.image fun p : Fin 8 × Fin M => ((Sum.inr p.2 : Slot M), (Sum.inl (τ p.1 p.2) : Slot M))) ∪
  (univ.image fun p : Fin 8 × Fin M => ((Sum.inr p.2 : Slot M), (Sum.inr (κ p.1 p.2) : Slot M)))

lemma card_slotset (U : Finset (Slot M)) : #U = #U.toLeft + #U.toRight :=
  card_toLeft_add_card_toRight.symm

theorem exp_E8 (ρ τ κ : Tup M) (h1 : GoodPair ρ (tinv κ)) (h2 : GoodPair τ κ) :
    Exp (E8 ρ τ κ) := by
  constructor
  · intro X
    have hL : img ρ X ⊆ (nT (E8 ρ τ κ) X).toLeft := by
      intro a ha
      obtain ⟨j, -, hj⟩ := mem_biUnion.mp ha
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hj
      rw [mem_toLeft]
      simp only [nT, mem_filter, mem_univ, true_and]
      refine ⟨x, hx, ?_⟩
      simp only [E8, mem_union, mem_image, mem_univ, true_and]
      exact Or.inl (Or.inl ⟨(j, x), rfl⟩)
    have hR : img (tinv κ) X ⊆ (nT (E8 ρ τ κ) X).toRight := by
      intro a ha
      obtain ⟨j, -, hj⟩ := mem_biUnion.mp ha
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hj
      rw [mem_toRight]
      simp only [nT, mem_filter, mem_univ, true_and]
      refine ⟨x, hx, ?_⟩
      simp only [E8, mem_union, mem_image, mem_univ, true_and]
      exact Or.inr ⟨(j, (tinv κ j) x), by simp [tinv]⟩
    rcases h1 X with h | h
    · exact Or.inl (h.trans (card_le_card hL))
    · right
      rw [card_slotset]
      have := card_le_card hL
      have := card_le_card hR
      omega
  · intro X
    have hL : img τ X ⊆ (nF (E8 ρ τ κ) X).toLeft := by
      intro a ha
      obtain ⟨j, -, hj⟩ := mem_biUnion.mp ha
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hj
      rw [mem_toLeft]
      simp only [nF, mem_filter, mem_univ, true_and]
      refine ⟨x, hx, ?_⟩
      simp only [E8, mem_union, mem_image, mem_univ, true_and]
      exact Or.inl (Or.inr ⟨(j, x), rfl⟩)
    have hR : img κ X ⊆ (nF (E8 ρ τ κ) X).toRight := by
      intro a ha
      obtain ⟨j, -, hj⟩ := mem_biUnion.mp ha
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hj
      rw [mem_toRight]
      simp only [nF, mem_filter, mem_univ, true_and]
      refine ⟨x, hx, ?_⟩
      simp only [E8, mem_union, mem_image, mem_univ, true_and]
      exact Or.inr ⟨(j, x), rfl⟩
    rcases h2 X with h | h
    · exact Or.inl (h.trans (card_le_card hL))
    · right
      rw [card_slotset]
      have := card_le_card hL
      have := card_le_card hR
      omega

lemma card_E8 (ρ τ κ : Tup M) : #(E8 ρ τ κ) ≤ 24 * M := by
  unfold E8
  refine (card_union_le _ _).trans ?_
  have h1 := card_image_le (s := (univ : Finset (Fin 8 × Fin M)))
    (f := fun p => ((Sum.inl (ρ p.1 p.2) : Slot M), (Sum.inr p.2 : Slot M)))
  have h2 := card_image_le (s := (univ : Finset (Fin 8 × Fin M)))
    (f := fun p => ((Sum.inr p.2 : Slot M), (Sum.inl (τ p.1 p.2) : Slot M)))
  have h3 := card_image_le (s := (univ : Finset (Fin 8 × Fin M)))
    (f := fun p => ((Sum.inr p.2 : Slot M), (Sum.inr (κ p.1 p.2) : Slot M)))
  have h12 := card_union_le
    (univ.image fun p : Fin 8 × Fin M => ((Sum.inl (ρ p.1 p.2) : Slot M), (Sum.inr p.2 : Slot M)))
    (univ.image fun p : Fin 8 × Fin M => ((Sum.inr p.2 : Slot M), (Sum.inl (τ p.1 p.2) : Slot M)))
  simp only [card_univ, Fintype.card_prod, Fintype.card_fin] at h1 h2 h3
  omega

/-- a set of digons through one slot, given by one per index `j` -/
lemma card_le_of_sub_image {α : Type*} [DecidableEq α] {S : Finset α} (k : ℕ) (f g : Fin k → α)
    (h : S ⊆ univ.image f ∪ univ.image g) : #S ≤ 2 * k := by
  refine (card_le_card h).trans ((card_union_le _ _).trans ?_)
  have := card_image_le (s := (univ : Finset (Fin k))) (f := f)
  have := card_image_le (s := (univ : Finset (Fin k))) (f := g)
  simp only [card_univ, Fintype.card_fin] at *
  omega

/-- every slot lies in at most 16 digons -/
lemma deg_E8 (ρ τ κ : Tup M) (p : Slot M) :
    #((E8 ρ τ κ).filter fun e => e.1 = p) ≤ 16 ∧ #((E8 ρ τ κ).filter fun e => e.2 = p) ≤ 16 := by
  constructor
  · rcases p with a | a
    · refine (card_le_of_sub_image 8 (fun j => ((Sum.inl a : Slot M), (Sum.inr ((ρ j)⁻¹ a) : Slot M)))
        (fun j => ((Sum.inl a : Slot M), (Sum.inr ((ρ j)⁻¹ a) : Slot M))) ?_)
      intro e he
      simp only [E8, mem_filter, mem_union, mem_image, mem_univ, true_and] at he
      obtain ⟨⟨⟨⟨j, x⟩, rfl⟩ | ⟨⟨j, x⟩, rfl⟩⟩ | ⟨⟨j, x⟩, rfl⟩, h⟩ := he
      · simp only [Sum.inl.injEq] at h
        refine mem_union_left _ (mem_image.mpr ⟨j, mem_univ _, ?_⟩)
        subst h; simp
      · simp at h
      · simp at h
    · refine card_le_of_sub_image 8 (fun j => ((Sum.inr a : Slot M), (Sum.inl (τ j a) : Slot M)))
        (fun j => ((Sum.inr a : Slot M), (Sum.inr (κ j a) : Slot M))) ?_
      intro e he
      simp only [E8, mem_filter, mem_union, mem_image, mem_univ, true_and] at he
      obtain ⟨⟨⟨⟨j, x⟩, rfl⟩ | ⟨⟨j, x⟩, rfl⟩⟩ | ⟨⟨j, x⟩, rfl⟩, h⟩ := he
      · simp at h
      · simp only [Sum.inr.injEq] at h
        subst h
        exact mem_union_left _ (mem_image.mpr ⟨j, mem_univ _, rfl⟩)
      · simp only [Sum.inr.injEq] at h
        subst h
        exact mem_union_right _ (mem_image.mpr ⟨j, mem_univ _, rfl⟩)
  · rcases p with b | b
    · refine card_le_of_sub_image 8 (fun j => ((Sum.inr ((τ j)⁻¹ b) : Slot M), (Sum.inl b : Slot M)))
        (fun j => ((Sum.inr ((τ j)⁻¹ b) : Slot M), (Sum.inl b : Slot M))) ?_
      intro e he
      simp only [E8, mem_filter, mem_union, mem_image, mem_univ, true_and] at he
      obtain ⟨⟨⟨⟨j, x⟩, rfl⟩ | ⟨⟨j, x⟩, rfl⟩⟩ | ⟨⟨j, x⟩, rfl⟩, h⟩ := he
      · simp at h
      · simp only [Sum.inl.injEq] at h
        refine mem_union_left _ (mem_image.mpr ⟨j, mem_univ _, ?_⟩)
        subst h; simp
      · simp at h
    · refine card_le_of_sub_image 8 (fun j => ((Sum.inl (ρ j b) : Slot M), (Sum.inr b : Slot M)))
        (fun j => ((Sum.inr ((κ j)⁻¹ b) : Slot M), (Sum.inr b : Slot M))) ?_
      intro e he
      simp only [E8, mem_filter, mem_union, mem_image, mem_univ, true_and] at he
      obtain ⟨⟨⟨⟨j, x⟩, rfl⟩ | ⟨⟨j, x⟩, rfl⟩⟩ | ⟨⟨j, x⟩, rfl⟩, h⟩ := he
      · simp only [Sum.inr.injEq] at h
        subst h
        exact mem_union_left _ (mem_image.mpr ⟨j, mem_univ _, rfl⟩)
      · simp at h
      · simp only [Sum.inr.injEq] at h
        refine mem_union_right _ (mem_image.mpr ⟨j, mem_univ _, ?_⟩)
        subst h; simp

/-- terminals lie in at most 8 digons -/
lemma deg_E8_term (ρ τ κ : Tup M) (a : Fin M) :
    #((E8 ρ τ κ).filter fun e => e.1 = Sum.inl a) ≤ 8 ∧
      #((E8 ρ τ κ).filter fun e => e.2 = Sum.inl a) ≤ 8 := by
  constructor
  · refine (card_le_card ?_).trans (card_image_le (s := (univ : Finset (Fin 8)))
      (f := fun j => ((Sum.inl a : Slot M), (Sum.inr ((ρ j)⁻¹ a) : Slot M)))) |>.trans (by simp)
    intro e he
    simp only [E8, mem_filter, mem_union, mem_image, mem_univ, true_and] at he
    obtain ⟨⟨⟨⟨j, x⟩, rfl⟩ | ⟨⟨j, x⟩, rfl⟩⟩ | ⟨⟨j, x⟩, rfl⟩, h⟩ := he
    · simp only [Sum.inl.injEq] at h
      refine mem_image.mpr ⟨j, mem_univ _, ?_⟩
      subst h; simp
    · simp at h
    · simp at h
  · refine (card_le_card ?_).trans (card_image_le (s := (univ : Finset (Fin 8)))
      (f := fun j => ((Sum.inr ((τ j)⁻¹ a) : Slot M), (Sum.inl a : Slot M)))) |>.trans (by simp)
    intro e he
    simp only [E8, mem_filter, mem_union, mem_image, mem_univ, true_and] at he
    obtain ⟨⟨⟨⟨j, x⟩, rfl⟩ | ⟨⟨j, x⟩, rfl⟩⟩ | ⟨⟨j, x⟩, rfl⟩, h⟩ := he
    · simp at h
    · simp only [Sum.inl.injEq] at h
      refine mem_image.mpr ⟨j, mem_univ _, ?_⟩
      subst h; simp
    · simp at h

/-- **F5, the 8/8/8 Hall gadget** for a link with `M ≥ 12` names per direction: at most
`24M` digons, every slot in at most 16 digons and every terminal (name) slot in at most 8,
and a perfect matching of the remaining slots after deleting any equal numbers of terminals
on the two sides. -/
theorem exists_hall8 (hM : 12 ≤ M) :
    ∃ E : Finset (Slot M × Slot M), #E ≤ 24 * M ∧
      (∀ p, #(E.filter fun e => e.1 = p) ≤ 16 ∧ #(E.filter fun e => e.2 = p) ≤ 16) ∧
      (∀ a, #(E.filter fun e => e.1 = Sum.inl a) ≤ 8 ∧ #(E.filter fun e => e.2 = Sum.inl a) ≤ 8) ∧
      ∀ DT DF : Finset (Fin M), #DT = #DF → ∃ G, IsPM E (rest DT) (rest DF) G := by
  obtain ⟨⟨ρ, τ, κ⟩, h1, h2⟩ := exists_goodTrip hM
  exact ⟨E8 ρ τ κ, card_E8 ρ τ κ, deg_E8 ρ τ κ, deg_E8_term ρ τ κ,
    fun DT DF hs => exists_pm_delete _ (exp_E8 ρ τ κ h1 h2) DT DF hs⟩

end Main

end OverfullExplicit.Palette.T4FLink8
