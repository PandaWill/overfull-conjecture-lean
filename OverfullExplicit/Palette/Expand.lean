import OverfullExplicit.Palette.PermCount
import OverfullExplicit.Palette.Flow

/-!
# Flow absorber, part F3: out-expansion of six permutations

There are six permutations `π₀, …, π₅` of any finite set `V` (`H = |V|`) such that every
`S ⊆ V` with `2|S| ≤ H` has at least `|S|` out-arcs `z → π i z` (`z ∈ S`, `π i z ∉ S`).
No lower bound on `H` is needed.

**Counting proof.** Fix `S`, `|S| = s ≥ 1`, `m = H − s`.  A tuple is *bad for `S`* if it has
`< s` out-arcs.  The images `T i = π i (S)` determine the out-arc count
`Σ |T i ∖ S|`; a tuple of images with `c < s` out-arcs is determined by the pair
`A = {(i,x) : x ∈ T i ∖ S}`, `B = {(i,x) : x ∈ S ∖ T i}` with `|A| = |B| = c`
(`A ⊆ Fin 6 × Sᶜ`, `B ⊆ Fin 6 × S`), and every image tuple has exactly `(H!/C(H,s))⁶`
preimages (`PermCount.card_fib_mul`).  Hence
`#bad(S) · C(H,s)⁶ ≤ (H!)⁶ · Σ_{c<s} C(6m,c) C(6s,c) ≤ (H!)⁶ · s C(6m,s−1) C(6s,s−1)`.
Summing over the `C(H,s)` sets of size `s`, the bad fraction is `≤ Σ_s e(s,H)` with
`e(s,H) = s C(6(H−s),s−1) C(6s,s−1) / C(H,s)⁵`.

**Analysis.** `e(s,H)` is antitone in `H ≥ 2s` (`eb_succ_le`: one step costs
`((6m+1)/(6m+2−s))⁶ ≤ ((H+1)/(m+1))⁵`), so `e(s,H) ≤ e(s,2s) = s C(6s,s−1)²/C(2s,s)⁵`,
and `e(s,2s) ≤ (1/8)(4/5)^s` (`eb_two_mul_le`: base cases `s ≤ 3`, then the ratio is
`≤ (4/3)(54432/3125)²(2/7)⁵ < 4/5`).  So the bad fraction is `≤ 5/8 < 1`.

This replaces a Chernoff/KL estimate (exponent `−0.069 s`) by the
decoupling `Σ_comp Π ≤ C(6m,c) C(6s,c)`, which is exponentially *better* (worst ratio
`≈ 0.218^s` at `t = 1/2`) and needs no `H ≥ 400`.
-/

namespace OverfullExplicit.Palette.Expand

open Finset PermCount

section Count

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- number of out-arcs of `S` in the union of the permutations `π i` -/
def outc {k : ℕ} (π : Fin k → Equiv.Perm V) (S : Finset V) : ℕ :=
  ∑ i, #(S.map (π i).toEmbedding \ S)

/-- the image tuple of `S` -/
def imgs {k : ℕ} (S : Finset V) (π : Fin k → Equiv.Perm V) : Fin k → Finset V :=
  fun i => S.map (π i).toEmbedding

/-- the `A` part of the code of an image tuple -/
def codeA {k : ℕ} (S : Finset V) (T : Fin k → Finset V) : Finset (Fin k × V) :=
  (univ ×ˢ Sᶜ).filter fun p => p.2 ∈ T p.1

/-- the `B` part of the code of an image tuple -/
def codeB {k : ℕ} (S : Finset V) (T : Fin k → Finset V) : Finset (Fin k × V) :=
  (univ ×ˢ S).filter fun p => p.2 ∉ T p.1

lemma card_codeA {k : ℕ} (S : Finset V) (T : Fin k → Finset V) :
    #(codeA S T) = ∑ i, #(T i \ S) := by
  unfold codeA
  rw [card_filter, sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← card_filter]
  congr 1
  ext x; simp [and_comm]

omit [Fintype V] in
lemma card_codeB {k : ℕ} (S : Finset V) (T : Fin k → Finset V) :
    #(codeB S T) = ∑ i, #(S \ T i) := by
  unfold codeB
  rw [card_filter, sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← card_filter]
  congr 1
  ext x; simp

omit [Fintype V] in
lemma card_sdiff_symm {S T : Finset V} (h : #T = #S) : #(T \ S) = #(S \ T) := by
  have h1 := card_sdiff_add_card_inter T S
  have h2 := card_sdiff_add_card_inter S T
  rw [inter_comm] at h2
  omega

lemma code_inj {k : ℕ} (S : Finset V) {T T' : Fin k → Finset V}
    (hA : codeA S T = codeA S T') (hB : codeB S T = codeB S T') : T = T' := by
  funext i
  ext x
  by_cases hx : x ∈ S
  · have := congrArg (fun F => (i, x) ∈ F) hB
    simp only [codeB, mem_filter, mem_product, mem_univ, true_and, eq_iff_iff] at this
    have := this
    tauto
  · have := congrArg (fun F => (i, x) ∈ F) hA
    simp only [codeA, mem_filter, mem_product, mem_univ, true_and, mem_compl,
      eq_iff_iff] at this
    tauto

/-- **counting bound** for one set `S`: the tuples with fewer than `|S|` out-arcs -/
theorem card_bad_le (k : ℕ) (S : Finset V) :
    #(univ.filter fun π : Fin k → Equiv.Perm V => outc π S < #S) *
        ((Fintype.card V).choose #S) ^ k ≤
      ((Fintype.card V).factorial) ^ k *
        ∑ c ∈ range #S, (k * (Fintype.card V - #S)).choose c * (k * #S).choose c := by
  set Bd := univ.filter fun π : Fin k → Equiv.Perm V => outc π S < #S with hBd
  set f := #(fib S S) with hf
  have hfib : ∀ T : Finset V, #T = #S → #(fib S T) = f := fun T hT => card_fib_eq S T S hT
  -- step 1: fibres of the image map
  have h1 : #Bd ≤ f ^ k * #(Bd.image (imgs S)) := by
    refine Finset.card_le_mul_card_image Bd _ fun T hT => ?_
    have hsub : Bd.filter (fun π => imgs S π = T) ⊆ Fintype.piFinset fun i => fib S (T i) := by
      intro π hπ
      simp only [mem_filter] at hπ
      rw [Fintype.mem_piFinset]
      intro i
      rw [mem_fib, ← hπ.2]
      rfl
    refine (card_le_card hsub).trans (le_of_eq ?_)
    rw [Fintype.card_piFinset]
    have : ∀ i, #(fib S (T i)) = f := by
      intro i
      obtain ⟨π, _, rfl⟩ := mem_image.mp hT
      exact hfib _ (card_map _)
    simp [this]
  -- step 2: the code of an image tuple
  have h2 : #(Bd.image (imgs S)) ≤
      #(pairs (univ ×ˢ Sᶜ : Finset (Fin k × V)) (univ ×ˢ S) #S) := by
    refine Finset.card_le_card_of_injOn (fun T => (codeA S T, codeB S T)) ?_ ?_
    · intro T hT
      obtain ⟨π, hπ, rfl⟩ := mem_image.mp (mem_coe.mp hT)
      simp only [hBd, mem_filter, mem_univ, true_and] at hπ
      refine mem_pairs (filter_subset _ _) (filter_subset _ _) ?_ ?_
      · rw [card_codeA, card_codeB]
        refine Finset.sum_congr rfl fun i _ => card_sdiff_symm (card_map _)
      · rw [card_codeA]; exact hπ
    · intro T _ T' _ h
      simp only [Prod.mk.injEq] at h
      exact code_inj S h.1 h.2
  have h3 := card_pairs_le (univ ×ˢ Sᶜ : Finset (Fin k × V)) (univ ×ˢ S) #S
  rw [card_product, card_product, card_univ, Fintype.card_fin, card_compl] at h3
  have h4 : f * (Fintype.card V).choose #S = (Fintype.card V).factorial := card_fib_mul S S rfl
  calc #Bd * ((Fintype.card V).choose #S) ^ k
      ≤ f ^ k * #(Bd.image (imgs S)) * ((Fintype.card V).choose #S) ^ k :=
        Nat.mul_le_mul_right _ h1
    _ = (f * (Fintype.card V).choose #S) ^ k * #(Bd.image (imgs S)) := by ring
    _ ≤ ((Fintype.card V).factorial) ^ k *
          ∑ c ∈ range #S, (k * (Fintype.card V - #S)).choose c * (k * #S).choose c := by
        rw [h4]; exact Nat.mul_le_mul_left _ (h2.trans h3)

end Count

section Analysis

/-- the per-size bound `e(s,H) = s C(6(H−s),s−1) C(6s,s−1) / C(H,s)⁵` -/
noncomputable def eb (s H : ℕ) : ℝ :=
  (s : ℝ) * ((6 * (H - s)).choose (s - 1) * (6 * s).choose (s - 1) : ℕ) / ((H.choose s : ℝ) ^ 5)

/-- one step of `n ↦ C(n,k)` with the ratio frozen at its first value -/
lemma choose_step (n j k : ℕ) (hk : k ≤ n) :
    (n + j + 1).choose k * (n + 1 - k) ≤ (n + j).choose k * (n + 1) := by
  have hid := Nat.choose_mul_succ_eq (n + j) k
  -- C(n+j,k)(n+j+1) = C(n+j+1,k)(n+j+1-k)
  obtain ⟨a, ha⟩ : ∃ a, n + 1 - k = a := ⟨_, rfl⟩
  have hn1 : n + 1 = a + k := by omega
  have hnj : n + j + 1 - k = a + j := by omega
  rw [hnj] at hid
  rw [ha, hn1]
  have hpos : 0 < a + j := by omega
  refine Nat.le_of_mul_le_mul_right (c := a + j) ?_ hpos
  calc (n + j + 1).choose k * a * (a + j) = (n + j + 1).choose k * (a + j) * a := by ring
    _ = (n + j).choose k * (n + j + 1) * a := by rw [hid]
    _ ≤ (n + j).choose k * (a + k) * (a + j) := by
        rw [mul_assoc, mul_assoc]
        refine Nat.mul_le_mul_left _ ?_
        have : n + j + 1 = a + k + j := by omega
        rw [this]; nlinarith

lemma choose_steps (n k : ℕ) (hk : k ≤ n) (j : ℕ) :
    (n + j).choose k * (n + 1 - k) ^ j ≤ n.choose k * (n + 1) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := choose_step n j k hk
    calc (n + (j + 1)).choose k * (n + 1 - k) ^ (j + 1)
        = ((n + j + 1).choose k * (n + 1 - k)) * (n + 1 - k) ^ j := by
          rw [← add_assoc]; ring
      _ ≤ ((n + j).choose k * (n + 1)) * (n + 1 - k) ^ j := Nat.mul_le_mul_right _ this
      _ = ((n + j).choose k * (n + 1 - k) ^ j) * (n + 1) := by ring
      _ ≤ (n.choose k * (n + 1) ^ j) * (n + 1) := Nat.mul_le_mul_right _ ih
      _ = n.choose k * (n + 1) ^ (j + 1) := by ring

/-- the scalar inequality `(1 + y/3)⁶ ≤ (1 + y)⁵` on `[0,1]` -/
lemma pow_six_le (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1) : (1 + y / 3) ^ 6 ≤ (1 + y) ^ 5 := by
  have h3 : (1 + y / 3) ^ 3 ≤ (1 + y) ^ 2 := by nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) h0]
  have hA : 0 ≤ (1 + y / 3) ^ 3 := by positivity
  calc (1 + y / 3) ^ 6 = ((1 + y / 3) ^ 3) ^ 2 := by ring
    _ ≤ ((1 + y) ^ 2) ^ 2 := pow_le_pow_left₀ hA h3 2
    _ = (1 + y) ^ 4 * 1 := by ring
    _ ≤ (1 + y) ^ 4 * (1 + y) := by
        refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (1 + y) ^ 5 := by ring

/-- the polynomial inequality behind one step in `H` -/
lemma step_ineq (m s : ℕ) (hs : 1 ≤ s) (hsm : s ≤ m) :
    ((6 * m + 1 : ℕ) : ℝ) ^ 6 * ((m + 1 : ℕ) : ℝ) ^ 5 ≤
      ((6 * m + 1 - (s - 1) : ℕ) : ℝ) ^ 6 * ((m + s + 1 : ℕ) : ℝ) ^ 5 := by
  have ha : ((6 * m + 1 - (s - 1) : ℕ) : ℝ) = 6 * m + 2 - s := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub hs]; push_cast; ring_nf
  rw [ha]
  push_cast
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast (le_trans hs hsm)
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsm' : (s : ℝ) ≤ m := by exact_mod_cast hsm
  set y : ℝ := s / (m + 1) with hy
  have hapos : (0 : ℝ) < 6 * m + 2 - s := by linarith
  have hm1 : (0 : ℝ) < m + 1 := by linarith
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 := by rw [hy, div_le_one hm1]; linarith
  -- (6m+1)/(6m+2-s) ≤ 1 + y/3
  have hu : (6 * m + 1 : ℝ) ≤ (6 * m + 2 - s) * (1 + y / 3) := by
    have e : (6 * m + 2 - s) * (1 + y / 3) = (6 * m + 2 - s) * (3 * (m + 1) + s) / (3 * (m + 1)) := by
      rw [hy]; field_simp; try ring
    rw [e, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ s) (by linarith : (0:ℝ) ≤ m - s)]
  have hv : (m + s + 1 : ℝ) = (m + 1) * (1 + y) := by
    rw [hy]; field_simp; ring
  rw [hv, mul_pow]
  have hP := pow_six_le y hy0 hy1
  calc (6 * (m : ℝ) + 1) ^ 6 * (m + 1) ^ 5
      ≤ ((6 * m + 2 - s) * (1 + y / 3)) ^ 6 * (m + 1) ^ 5 := by
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu 6) (by positivity)
    _ = (6 * m + 2 - s) ^ 6 * (m + 1) ^ 5 * (1 + y / 3) ^ 6 := by ring
    _ ≤ (6 * m + 2 - s) ^ 6 * (m + 1) ^ 5 * (1 + y) ^ 5 :=
        mul_le_mul_of_nonneg_left hP (by positivity)
    _ = (6 * m + 2 - s) ^ 6 * ((m + 1) ^ 5 * (1 + y) ^ 5) := by ring

/-- `e(s, ·)` is antitone on `H ≥ 2s` -/
lemma eb_succ_le (s H : ℕ) (hs : 1 ≤ s) (hH : 2 * s ≤ H) : eb s (H + 1) ≤ eb s H := by
  obtain ⟨m, rfl⟩ : ∃ m, H = m + s := ⟨H - s, by omega⟩
  have hsm : s ≤ m := by omega
  unfold eb
  have e1 : m + s + 1 - s = m + 1 := by omega
  have e2 : m + s - s = m := by omega
  rw [e1, e2]
  have hn : 6 * (m + 1) = 6 * m + 6 := by ring
  rw [hn]
  -- the two binomial recursions
  have hstep := choose_steps (6 * m) (s - 1) (by omega) 6
  have hH := Nat.choose_mul_succ_eq (m + s) s
  rw [show m + s + 1 - s = m + 1 by omega] at hH
  have hC0 : 0 < (m + s).choose s := Nat.choose_pos (by omega)
  have hC1 : 0 < (m + s + 1).choose s := Nat.choose_pos (by omega)
  have hn0 : 0 < 6 * m + 1 - (s - 1) := by omega
  -- cast everything
  have hstepR : ((6 * m + 6).choose (s - 1) : ℝ) * ((6 * m + 1 - (s - 1) : ℕ) : ℝ) ^ 6 ≤
      ((6 * m).choose (s - 1) : ℝ) * ((6 * m + 1 : ℕ) : ℝ) ^ 6 := by exact_mod_cast hstep
  have hHR : ((m + s).choose s : ℝ) * ((m + s + 1 : ℕ) : ℝ) =
      ((m + s + 1).choose s : ℝ) * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hH
  have hineq := step_ineq m s hs hsm
  set a : ℝ := ((6 * m + 1 - (s - 1) : ℕ) : ℝ)
  set b : ℝ := ((6 * m + 1 : ℕ) : ℝ)
  set u : ℝ := ((m + 1 : ℕ) : ℝ)
  set v : ℝ := ((m + s + 1 : ℕ) : ℝ)
  set C0 : ℝ := ((m + s).choose s : ℝ)
  set C1 : ℝ := ((m + s + 1).choose s : ℝ)
  set X : ℝ := ((6 * m + 6).choose (s - 1) : ℝ)
  set Y : ℝ := ((6 * m).choose (s - 1) : ℝ)
  set Z : ℝ := ((6 * s).choose (s - 1) : ℝ)
  have ha : 0 < a := by simp only [a]; exact_mod_cast hn0
  have hu : 0 < u := by simp only [u]; exact_mod_cast (Nat.succ_pos m)
  have hC0' : 0 < C0 := by simp only [C0]; exact_mod_cast hC0
  have hC1' : 0 < C1 := by simp only [C1]; exact_mod_cast hC1
  have hZ : 0 ≤ Z := by positivity
  have hX : 0 ≤ X := by positivity
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  -- X C0^5 ≤ Y C1^5
  have key : X * C0 ^ 5 ≤ Y * C1 ^ 5 := by
    -- multiply by a^6 u^5 > 0
    have hpos : 0 < a ^ 6 * u ^ 5 := by positivity
    refine le_of_mul_le_mul_right ?_ hpos
    have hC1u : C1 * u = C0 * v := by rw [← hHR]
    calc X * C0 ^ 5 * (a ^ 6 * u ^ 5) = (X * a ^ 6) * (C0 ^ 5 * u ^ 5) := by ring
      _ ≤ (Y * b ^ 6) * (C0 ^ 5 * u ^ 5) :=
          mul_le_mul_of_nonneg_right hstepR (by positivity)
      _ = Y * C0 ^ 5 * (b ^ 6 * u ^ 5) := by ring
      _ ≤ Y * C0 ^ 5 * (a ^ 6 * v ^ 5) :=
          mul_le_mul_of_nonneg_left hineq (by positivity)
      _ = Y * a ^ 6 * (C0 * v) ^ 5 := by ring
      _ = Y * C1 ^ 5 * (a ^ 6 * u ^ 5) := by rw [← hC1u]; ring
  calc (s : ℝ) * (X * Z) * C0 ^ 5 = (s : ℝ) * Z * (X * C0 ^ 5) := by ring
    _ ≤ (s : ℝ) * Z * (Y * C1 ^ 5) := mul_le_mul_of_nonneg_left key (by positivity)
    _ = (s : ℝ) * (Y * Z) * C1 ^ 5 := by ring

lemma eb_le_two_mul (s H : ℕ) (hs : 1 ≤ s) (hH : 2 * s ≤ H) : eb s H ≤ eb s (2 * s) := by
  induction H, hH using Nat.le_induction with
  | base => exact le_rfl
  | succ H hH ih => exact (eb_succ_le s H hs hH).trans ih

/-- one step `n → n+1` of `C(·,k)` costs at most a factor `6/5` while `5(n+1) ≤ 6(n+1−k)` -/
lemma choose_succ_le_six_fifths (n k : ℕ) (hk : k ≤ n) (h : 5 * (n + 1) ≤ 6 * (n + 1 - k)) :
    5 * (n + 1).choose k ≤ 6 * n.choose k := by
  have hid := Nat.choose_mul_succ_eq n k
  have hpos : 0 < n + 1 - k := by omega
  refine Nat.le_of_mul_le_mul_right (c := n + 1 - k) ?_ hpos
  calc 5 * (n + 1).choose k * (n + 1 - k) = 5 * (n.choose k * (n + 1)) := by rw [hid]; ring
    _ = n.choose k * (5 * (n + 1)) := by ring
    _ ≤ n.choose k * (6 * (n + 1 - k)) := Nat.mul_le_mul_left _ h
    _ = 6 * n.choose k * (n + 1 - k) := by ring

/-- `15625 C(6t+12, t+1) ≤ 279936 C(6t+6, t)`, i.e. the diagonal ratio is `≤ 6⁷/5⁶` -/
lemma choose_diag_step (t : ℕ) :
    15625 * (6 * t + 12).choose (t + 1) ≤ 279936 * (6 * t + 6).choose t := by
  have hk := Nat.choose_succ_right_eq (6 * t + 6) t
  rw [show 6 * t + 6 - t = 5 * t + 6 by omega] at hk
  -- C(6t+6,t+1) (t+1) = C(6t+6,t) (5t+6) ≤ 6 C(6t+6,t) (t+1)
  have h0 : (6 * t + 6).choose (t + 1) ≤ 6 * (6 * t + 6).choose t := by
    refine Nat.le_of_mul_le_mul_right (c := t + 1) ?_ (Nat.succ_pos t)
    rw [hk]; nlinarith
  have s0 : 5 * (6 * t + 6 + 1).choose (t + 1) ≤ 6 * (6 * t + 6).choose (t + 1) :=
    choose_succ_le_six_fifths _ _ (by omega) (by omega)
  have s1 : 5 * (6 * t + 6 + 1 + 1).choose (t + 1) ≤ 6 * (6 * t + 6 + 1).choose (t + 1) :=
    choose_succ_le_six_fifths _ _ (by omega) (by omega)
  have s2 : 5 * (6 * t + 6 + 1 + 1 + 1).choose (t + 1) ≤
      6 * (6 * t + 6 + 1 + 1).choose (t + 1) :=
    choose_succ_le_six_fifths _ _ (by omega) (by omega)
  have s3 : 5 * (6 * t + 6 + 1 + 1 + 1 + 1).choose (t + 1) ≤
      6 * (6 * t + 6 + 1 + 1 + 1).choose (t + 1) :=
    choose_succ_le_six_fifths _ _ (by omega) (by omega)
  have s4 : 5 * (6 * t + 6 + 1 + 1 + 1 + 1 + 1).choose (t + 1) ≤
      6 * (6 * t + 6 + 1 + 1 + 1 + 1).choose (t + 1) :=
    choose_succ_le_six_fifths _ _ (by omega) (by omega)
  have s5 : 5 * (6 * t + 6 + 1 + 1 + 1 + 1 + 1 + 1).choose (t + 1) ≤
      6 * (6 * t + 6 + 1 + 1 + 1 + 1 + 1).choose (t + 1) :=
    choose_succ_le_six_fifths _ _ (by omega) (by omega)
  rw [show 6 * t + 12 = 6 * t + 6 + 1 + 1 + 1 + 1 + 1 + 1 by ring]
  omega

/-- `7 C(2s,s) ≤ 2 C(2s+2,s+1)` for `s ≥ 3` -/
lemma central_step (s : ℕ) (hs : 3 ≤ s) :
    7 * (2 * s).choose s ≤ 2 * (2 * s + 2).choose (s + 1) := by
  have h := Nat.succ_mul_centralBinom_succ s
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose,
    show 2 * (s + 1) = 2 * s + 2 by ring] at h
  refine Nat.le_of_mul_le_mul_right (c := s + 1) ?_ (Nat.succ_pos s)
  calc 7 * (2 * s).choose s * (s + 1) = (2 * s).choose s * (7 * (s + 1)) := by ring
    _ ≤ (2 * s).choose s * (2 * (2 * (2 * s + 1))) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * ((s + 1) * (2 * s + 2).choose (s + 1)) := by rw [h]; ring
    _ = 2 * (2 * s + 2).choose (s + 1) * (s + 1) := by ring

lemma eb_two_mul_eq (s : ℕ) :
    eb s (2 * s) = (s : ℝ) * (((6 * s).choose (s - 1) : ℝ) * ((6 * s).choose (s - 1) : ℝ)) /
      (((2 * s).choose s : ℝ) ^ 5) := by
  unfold eb
  rw [show 2 * s - s = s by omega]
  push_cast; ring

/-- the diagonal bound `e(s,2s) ≤ (1/8)(4/5)^s` -/
lemma eb_two_mul_le (s : ℕ) (hs : 1 ≤ s) : eb s (2 * s) ≤ (1 / 8) * (4 / 5) ^ s := by
  induction s, hs using Nat.le_induction with
  | base => rw [eb_two_mul_eq]; norm_num [Nat.choose]
  | succ s hs ih =>
    rcases Nat.lt_or_ge s 4 with hlt | hge
    · interval_cases s <;> rw [eb_two_mul_eq] <;> norm_num [Nat.choose]
    · obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
      have hX := choose_diag_step t
      have hB := central_step (t + 1) (by omega)
      rw [eb_two_mul_eq] at ih ⊢
      simp only [show t + 1 - 1 = t by omega, show t + 1 + 1 - 1 = t + 1 by omega,
        show 6 * (t + 1 + 1) = 6 * t + 12 by ring, show 6 * (t + 1) = 6 * t + 6 by ring,
        show 2 * (t + 1 + 1) = 2 * (t + 1) + 2 by ring] at ih ⊢
      set X : ℝ := ((6 * t + 6).choose t : ℝ)
      set X' : ℝ := ((6 * t + 12).choose (t + 1) : ℝ)
      set B : ℝ := ((2 * (t + 1)).choose (t + 1) : ℝ)
      set B' : ℝ := ((2 * (t + 1) + 2).choose (t + 1 + 1) : ℝ)
      have hXR : 15625 * X' ≤ 279936 * X := by simp only [X, X']; exact_mod_cast hX
      have hBR : 7 * B ≤ 2 * B' := by simp only [B, B']; exact_mod_cast hB
      have hBpos : 0 < B := by simp only [B]; exact_mod_cast Nat.choose_pos (by omega)
      have hB'pos : 0 < B' := by linarith
      have hX'0 : 0 ≤ X' := by positivity
      have hX0 : 0 ≤ X := by positivity
      have ht : (3 : ℝ) ≤ t := by exact_mod_cast (show 3 ≤ t by omega)
      clear_value X X' B B'
      -- the ratio bound
      have hratio : ((t + 1 + 1 : ℕ) : ℝ) * (X' * X') / B' ^ 5 ≤
          (4 / 5) * (((t + 1 : ℕ) : ℝ) * (X * X) / B ^ 5) := by
        rw [div_le_iff₀ (by positivity),
          show 4 / 5 * (((t + 1 : ℕ) : ℝ) * (X * X) / B ^ 5) * B' ^ 5 =
            4 / 5 * (((t + 1 : ℕ) : ℝ) * (X * X)) * B' ^ 5 / B ^ 5 by ring,
          le_div_iff₀ (by positivity)]
        push_cast
        have h1 : X' * X' ≤ (279936 / 15625) ^ 2 * (X * X) := by
          have : X' ≤ 279936 / 15625 * X := by linarith
          nlinarith
        have h2 : B ^ 5 ≤ (2 / 7) ^ 5 * B' ^ 5 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ hBpos.le (by linarith) 5
        have h3 : (t : ℝ) + 1 + 1 ≤ 5 / 4 * (t + 1) := by linarith
        calc ((t : ℝ) + 1 + 1) * (X' * X') * B ^ 5
            ≤ (5 / 4 * (t + 1)) * ((279936 / 15625) ^ 2 * (X * X)) * ((2 / 7) ^ 5 * B' ^ 5) := by
              have hT : (0 : ℝ) ≤ t + 1 + 1 := by linarith
              have hXX : 0 ≤ X' * X' := mul_nonneg hX'0 hX'0
              exact mul_le_mul (mul_le_mul h3 h1 hXX (by linarith)) h2 (by positivity)
                (by positivity)
          _ = ((5 / 4) * (279936 / 15625) ^ 2 * (2 / 7) ^ 5) * ((t + 1) * (X * X) * B' ^ 5) := by
              ring
          _ ≤ (4 / 5) * ((t + 1) * (X * X) * B' ^ 5) := by
              refine mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = 4 / 5 * ((t + 1) * (X * X)) * B' ^ 5 := by ring
      calc ((t + 1 + 1 : ℕ) : ℝ) * (X' * X') / B' ^ 5
          ≤ (4 / 5) * (((t + 1 : ℕ) : ℝ) * (X * X) / B ^ 5) := hratio
        _ ≤ (4 / 5) * ((1 / 8) * (4 / 5) ^ (t + 1)) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = 1 / 8 * (4 / 5) ^ (t + 1 + 1) := by ring

end Analysis

section Main

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma card_bad_le_real (S : Finset V) (hs : 1 ≤ #S) (hH : 2 * #S ≤ Fintype.card V) :
    (#(univ.filter fun π : Fin 6 → Equiv.Perm V => outc π S < #S) : ℝ) ≤
      ((Fintype.card V).factorial : ℝ) ^ 6 * eb #S (Fintype.card V) /
        ((Fintype.card V).choose #S : ℝ) := by
  set H := Fintype.card V
  set s := #S
  have h := card_bad_le 6 S
  have h2 := sum_choose_mul_le (a := 6 * (H - s)) (b := 6 * s) hs (by omega) (by omega)
  have hC : 0 < H.choose s := Nat.choose_pos (by omega)
  have hCR : (0 : ℝ) < (H.choose s : ℝ) := by exact_mod_cast hC
  have h3 : #(univ.filter fun π : Fin 6 → Equiv.Perm V => outc π S < s) * (H.choose s) ^ 6 ≤
      H.factorial ^ 6 * (s * ((6 * (H - s)).choose (s - 1) * (6 * s).choose (s - 1))) :=
    h.trans (Nat.mul_le_mul_left _ h2)
  have h3R : (#(univ.filter fun π : Fin 6 → Equiv.Perm V => outc π S < s) : ℝ) *
      (H.choose s : ℝ) ^ 6 ≤ (H.factorial : ℝ) ^ 6 * ((s : ℝ) *
        (((6 * (H - s)).choose (s - 1) * (6 * s).choose (s - 1) : ℕ) : ℝ)) := by
    exact_mod_cast h3
  unfold eb
  rw [le_div_iff₀ hCR]
  calc (#(univ.filter fun π : Fin 6 → Equiv.Perm V => outc π S < s) : ℝ) * (H.choose s : ℝ)
      = (#(univ.filter fun π : Fin 6 → Equiv.Perm V => outc π S < s) : ℝ) *
          (H.choose s : ℝ) ^ 6 / (H.choose s : ℝ) ^ 5 := by
        field_simp
    _ ≤ (H.factorial : ℝ) ^ 6 * ((s : ℝ) *
          (((6 * (H - s)).choose (s - 1) * (6 * s).choose (s - 1) : ℕ) : ℝ)) /
          (H.choose s : ℝ) ^ 5 := by gcongr
    _ = (H.factorial : ℝ) ^ 6 * ((s : ℝ) *
          (((6 * (H - s)).choose (s - 1) * (6 * s).choose (s - 1) : ℕ) : ℝ) /
          (H.choose s : ℝ) ^ 5) := by ring

lemma geom_le_five (n : ℕ) : ∑ s ∈ Icc 1 n, (1 / 8 : ℝ) * (4 / 5) ^ s ≤ 5 / 8 := by
  have hsub : Icc 1 n ⊆ range (n + 1) := by
    intro x hx; simp only [mem_Icc] at hx; simp only [mem_range]; omega
  calc ∑ s ∈ Icc 1 n, (1 / 8 : ℝ) * (4 / 5) ^ s
      ≤ ∑ s ∈ range (n + 1), (1 / 8 : ℝ) * (4 / 5) ^ s :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = (1 / 8) * ∑ s ∈ range (n + 1), (4 / 5 : ℝ) ^ s := by rw [mul_sum]
    _ ≤ (1 / 8) * 5 := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [geom_sum_eq (by norm_num)]
        have : (0 : ℝ) ≤ (4 / 5) ^ (n + 1) := by positivity
        rw [div_le_iff_of_neg (by norm_num)]
        linarith
    _ = 5 / 8 := by norm_num

/-- **F3, counting form**: six permutations such that every `S` with `2|S| ≤ |V|` has at
least `|S|` out-arcs. -/
theorem exists_perm6 :
    ∃ π : Fin 6 → Equiv.Perm V, ∀ S : Finset V, 2 * #S ≤ Fintype.card V → #S ≤ outc π S := by
  set H := Fintype.card V
  let Sset : Finset (Finset V) := univ.filter fun S => 1 ≤ #S ∧ 2 * #S ≤ H
  let P : (Fin 6 → Equiv.Perm V) → Prop := fun π => ∃ S ∈ Sset, outc π S < #S
  have hsub : univ.filter P ⊆
      Sset.biUnion fun S => univ.filter fun π : Fin 6 → Equiv.Perm V => outc π S < #S := by
    intro π hπ
    simp only [mem_filter, mem_univ, true_and, P] at hπ
    obtain ⟨S, hS, h⟩ := hπ
    exact mem_biUnion.mpr ⟨S, hS, by simp [h]⟩
  have hcard : (#(univ.filter P) : ℝ) ≤
      ∑ S ∈ Sset, ((H.factorial : ℝ) ^ 6 * eb #S H / (H.choose #S : ℝ)) := by
    have := (card_le_card hsub).trans card_biUnion_le
    have hR : (#(univ.filter P) : ℝ) ≤
        ∑ S ∈ Sset, (#(univ.filter fun π : Fin 6 → Equiv.Perm V => outc π S < #S) : ℝ) := by
      exact_mod_cast this
    refine hR.trans (Finset.sum_le_sum fun S hS => ?_)
    simp only [Sset, mem_filter, mem_univ, true_and] at hS
    exact card_bad_le_real S hS.1 hS.2
  have hmaps : Set.MapsTo (fun S : Finset V => #S) ↑Sset ↑(Icc 1 (H / 2)) := by
    intro S hS
    simp only [Sset, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hS
    simp only [coe_Icc, Set.mem_Icc]; omega
  have hgroup : ∑ S ∈ Sset, ((H.factorial : ℝ) ^ 6 * eb #S H / (H.choose #S : ℝ)) ≤
      ∑ s ∈ Icc 1 (H / 2), (H.factorial : ℝ) ^ 6 * ((1 / 8) * (4 / 5) ^ s) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun s hs => ?_
    simp only [mem_Icc] at hs
    have hfib : ∀ S ∈ Sset.filter (fun S => #S = s),
        (H.factorial : ℝ) ^ 6 * eb #S H / (H.choose #S : ℝ) =
          (H.factorial : ℝ) ^ 6 * eb s H / (H.choose s : ℝ) := by
      intro S hS; rw [(mem_filter.mp hS).2]
    rw [Finset.sum_congr rfl hfib, sum_const, nsmul_eq_mul]
    have hcardS : #(Sset.filter fun S => #S = s) ≤ H.choose s := by
      calc #(Sset.filter fun S => #S = s) ≤ #(powersetCard s (univ : Finset V)) := by
            refine card_le_card fun S hS => ?_
            simp only [mem_filter] at hS
            exact mem_powersetCard.mpr ⟨subset_univ _, hS.2⟩
        _ = H.choose s := by rw [card_powersetCard, card_univ]
    have hC : (0 : ℝ) < (H.choose s : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have heb : eb s H ≤ (1 / 8) * (4 / 5) ^ s :=
      (eb_le_two_mul s H hs.1 (by omega)).trans (eb_two_mul_le s hs.1)
    have heb0 : 0 ≤ eb s H := by unfold eb; positivity
    calc (#(Sset.filter fun S => #S = s) : ℝ) * ((H.factorial : ℝ) ^ 6 * eb s H /
          (H.choose s : ℝ))
        ≤ (H.choose s : ℝ) * ((H.factorial : ℝ) ^ 6 * eb s H / (H.choose s : ℝ)) := by
          gcongr
      _ = (H.factorial : ℝ) ^ 6 * eb s H := by field_simp; try ring
      _ ≤ (H.factorial : ℝ) ^ 6 * ((1 / 8) * (4 / 5) ^ s) := by gcongr
  have htot : (#(univ.filter P) : ℝ) < (Fintype.card (Fin 6 → Equiv.Perm V) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_perm, Fintype.card_fin]
    have hF : (1 : ℝ) ≤ (H.factorial : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero H)
    have hsum := geom_le_five (H / 2)
    calc (#(univ.filter P) : ℝ)
        ≤ ∑ s ∈ Icc 1 (H / 2), (H.factorial : ℝ) ^ 6 * ((1 / 8) * (4 / 5) ^ s) :=
          hcard.trans hgroup
      _ = (H.factorial : ℝ) ^ 6 * ∑ s ∈ Icc 1 (H / 2), (1 / 8 : ℝ) * (4 / 5) ^ s := by
          rw [mul_sum]
      _ ≤ (H.factorial : ℝ) ^ 6 * (5 / 8) := by gcongr
      _ < (H.factorial : ℝ) ^ 6 := by
          have : (0 : ℝ) < (H.factorial : ℝ) ^ 6 := by positivity
          linarith
      _ = ((H.factorial ^ 6 : ℕ) : ℝ) := by push_cast; ring
  have hlt : #(univ.filter P) < Fintype.card (Fin 6 → Equiv.Perm V) := by exact_mod_cast htot
  obtain ⟨π, hπ⟩ := exists_not_of_card_lt P hlt
  refine ⟨π, fun S hS => ?_⟩
  by_contra hcon
  push Not at hcon
  have h1 : 1 ≤ #S := by
    rcases Nat.eq_zero_or_pos #S with h0 | h0
    · rw [h0] at hcon; exact absurd hcon (Nat.not_lt_zero _)
    · exact h0
  exact hπ ⟨S, mem_filter.mpr ⟨mem_univ _, h1, hS⟩, hcon⟩

/-- the out-arc count is the cut of the permutation skeleton -/
lemma outc_eq_cut {k : ℕ} (π : Fin k → Equiv.Perm V) (S : Finset V) :
    Flow.cut (fun p : Fin k × V => p.2) (fun p => π p.1 p.2) univ S = (outc π S : ℤ) := by
  rw [Flow.cut_eq_card]
  congr 1
  unfold outc
  rw [← univ_product_univ, card_filter, sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← card_filter]
  have : S.map (π i).toEmbedding \ S = (S.filter fun z => π i z ∉ S).map (π i).toEmbedding := by
    ext y
    simp only [mem_sdiff, mem_map, mem_filter, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hy⟩; exact ⟨a, ⟨ha, hy⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hy⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, hy⟩
  rw [this, card_map]
  congr 1
  ext z; simp

/-- **F3** in the form of the `route_expander` hypotheses: six permutations of `V`
whose loopless skeleton (`α = Fin 6 × V`, `tl (i,z) = z`, `hd (i,z) = π i z`) is Eulerian and
out-expanding on every set of at most half the vertices. -/
theorem exists_skeleton6 :
    ∃ π : Fin 6 → Equiv.Perm V,
      (∀ z, Flow.net (fun p : Fin 6 × V => p.2) (fun p => π p.1 p.2)
          (univ.filter fun p : Fin 6 × V => p.2 ≠ π p.1 p.2) z = 0) ∧
      ∀ S : Finset V, 2 * S.card ≤ Fintype.card V →
        (S.card : ℤ) ≤ Flow.cut (fun p : Fin 6 × V => p.2) (fun p => π p.1 p.2)
          (univ.filter fun p : Fin 6 × V => p.2 ≠ π p.1 p.2) S := by
  obtain ⟨π, hπ⟩ := exists_perm6 (V := V)
  refine ⟨π, fun z => ?_, fun S hS => ?_⟩
  · rw [Flow.net_filter_loop (fun p : Fin 6 × V => p.2) (fun p => π p.1 p.2)]
    exact Flow.perm_net_zero π z
  · rw [Flow.cut_filter_loop (fun p : Fin 6 × V => p.2) (fun p => π p.1 p.2), outc_eq_cut]
    exact_mod_cast hπ S hS

end Main

end OverfullExplicit.Palette.Expand
