/-
Fourth-power Cao-Chen, part 2: the upper middle with
the triple counting.

Part of the Cao-Chen formalisation of this project (bespoke code, Apache-2.0 compatible).
-/
import OverfullExplicit.CaoChen.QPay

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

/-!
# The upper middle

* `switch_iter_agree`: the joint complementary switch at `x` agrees with each single
  `kempeSwapCompl c (α j) (θ j) x` off the other pairs;
* `fan_contra`: `n` colour-disjoint successful triples in one good row, with `(n+1)ρ ≥ 1`, give a
  multifan that is too large;
* `um_count`: the triple count over all rows (success defined through `c` and its complementary
  switch; `t ≠ x`; `card_blocked_le` once per `(a, θ)`);
* `um_income`: every `x` with `Δ/8 < d(x) < (1-ρ)Δ` receives at least `1/ρ` for the cutoff
  `(1-ρ)Δ`, under an explicit arithmetic hypothesis.
-/

namespace Caochen.Q4

open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset Overfull Caochen

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### The joint switch and its agreement with each single switch -/

/-- The colours of the pairs other than `j`. -/
def pairsOff {k : ℕ} (α θ : ℕ → Fin k) (n j : ℕ) : Finset (Fin k) :=
  ((range n).erase j).image α ∪ ((range n).erase j).image θ

/-- **`switch_iter` with agreement.** The joint complementary switch `c'` at `x` for the pairs
`(α_i, θ_i)` keeps the edges at `x`, agrees with `c` off all pairs, keeps the good rows, and for
every `j` agrees with the single switch `kempeSwapCompl c (α j) (θ j) x` off the other pairs. -/
theorem switch_iter_agree {k : ℕ} (c : PEC G (Fin k)) (x : V) (T : Finset (Fin k)) (Z : Finset V)
    (hZ : ∀ z ∈ Z, GoodRow c T x z) (α θ : ℕ → Fin k) (n : ℕ)
    (hT : ∀ i < n, α i ∉ T ∧ θ i ∉ T)
    (hdisj : ∀ i < n, ∀ j < n, i ≠ j → α i ≠ α j ∧ θ i ≠ θ j ∧ α i ≠ θ j) :
    ∃ c' : PEC G (Fin k), (∀ v, c'.col x v = c.col x v) ∧
      AgreeOff ((range n).image α ∪ (range n).image θ) c c' ∧ (∀ z ∈ Z, GoodRow c' T x z) ∧
      ∀ j < n, AgreeOff (pairsOff α θ n j) (kempeSwapCompl c (α j) (θ j) x) c' := by
  induction n with
  | zero => exact ⟨c, fun _ => rfl, AgreeOff.refl _ _, hZ, fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨c', hx', hag', hZ', hsingle⟩ := ih (fun i hi => hT i (by omega))
      (fun i hi j hj hij => hdisj i (by omega) j (by omega) hij)
    set U := (range n).image α ∪ (range n).image θ
    have hαU : α n ∉ U := by
      simp only [U, mem_union, mem_image, mem_range, not_or, not_exists, not_and]
      exact ⟨fun i hi h => (hdisj i (by omega) n (by omega) (by omega)).1 h,
        fun i hi h => (hdisj n (by omega) i (by omega) (by omega)).2.2 h.symm⟩
    have hθU : θ n ∉ U := by
      simp only [U, mem_union, mem_image, mem_range, not_or, not_exists, not_and]
      exact ⟨fun i hi h => (hdisj i (by omega) n (by omega) (by omega)).2.2 h,
        fun i hi h => (hdisj i (by omega) n (by omega) (by omega)).2.1 h⟩
    have hsw := agreeOff_kempeSwapCompl c' (α n) (θ n) x
    refine ⟨kempeSwapCompl c' (α n) (θ n) x, fun v => ?_, ?_, ?_, ?_⟩
    · rw [kempeSwapCompl_col_of_reachable c' _ _ (Reachable.refl x) v]; exact hx' v
    · refine (hag'.mono ?_).trans (hsw.mono ?_)
      · intro γ; simp only [U, mem_union, mem_image, mem_range]
        rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
        · exact Or.inl ⟨i, by omega, rfl⟩
        · exact Or.inr ⟨i, by omega, rfl⟩
      · intro γ; simp only [mem_insert, mem_singleton, mem_union, mem_image, mem_range]
        rintro (rfl | rfl)
        · exact Or.inl ⟨n, by omega, rfl⟩
        · exact Or.inr ⟨n, by omega, rfl⟩
    · intro z hz
      obtain ⟨ψ, hψ, hag⟩ := hZ' z hz
      exact ⟨kempeSwapCompl ψ (α n) (θ n) x, hψ.kempeSwapCompl _ _ _,
        hag.kempeSwapCompl (hT n (by omega)).1 (hT n (by omega)).2 x⟩
    · intro j hj
      by_cases hjn : j = n
      · subst hjn
        refine (hag'.kempeSwapCompl hαU hθU x).mono ?_
        intro γ; simp only [U, pairsOff, mem_union, mem_image, mem_range, mem_erase]
        rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
        · exact Or.inl ⟨i, ⟨by omega, by omega⟩, rfl⟩
        · exact Or.inr ⟨i, ⟨by omega, by omega⟩, rfl⟩
      · refine ((hsingle j (by omega)).mono ?_).trans (hsw.mono ?_)
        · intro γ; simp only [pairsOff, mem_union, mem_image, mem_range, mem_erase]
          rintro (⟨i, ⟨hij, hi⟩, rfl⟩ | ⟨i, ⟨hij, hi⟩, rfl⟩)
          · exact Or.inl ⟨i, ⟨hij, by omega⟩, rfl⟩
          · exact Or.inr ⟨i, ⟨hij, by omega⟩, rfl⟩
        · intro γ; simp only [pairsOff, mem_insert, mem_singleton, mem_union, mem_image,
            mem_range, mem_erase]
          rintro (rfl | rfl)
          · exact Or.inl ⟨n, ⟨fun h => hjn h.symm, by omega⟩, rfl⟩
          · exact Or.inr ⟨n, ⟨fun h => hjn h.symm, by omega⟩, rfl⟩

/-! ### A colour-disjoint family of successful triples gives a contradiction -/

/-- **The multifan at a row.** `n` successful triples `(t_j, a_j, θ_j)` in a good row `z` for
`(c, T)` (`β_j = c(z t_j)`), with all `3n` colours distinct and outside `T`, and `(n+1)ρ ≥ 1`,
are impossible. Success: `t_j` is not on `P_x(a_j, θ_j)` in `c`, and `t_j` is not on
`P_x(a_j, β_j)` in `kempeSwapCompl c a_j θ_j x`. -/
theorem fan_contra (hG : IsClassTwo G) {ρ q : ℝ} (hq : q = (1 - ρ) * G.maxDegree)
    {c : PEC G (Fin G.maxDegree)} {x y : V} (hcm : IsColMinus c x y) (hx : (G.degree x : ℝ) < q)
    {T : Finset (Fin G.maxDegree)} {z : V} (hgood : GoodRow c T x z) (n : ℕ)
    (hn : 1 ≤ ((n : ℝ) + 1) * ρ) (a θ β : ℕ → Fin G.maxDegree) (t : ℕ → V)
    (hT : ∀ j < n, a j ∉ T ∧ θ j ∉ T ∧ β j ∉ T)
    (hdisj : ∀ i < n, ∀ j < n, i ≠ j → a i ≠ a j ∧ θ i ≠ θ j ∧ β i ≠ β j ∧ a i ≠ θ j ∧
      a i ≠ β j ∧ θ i ≠ β j)
    (hdist : ∀ j < n, a j ≠ β j ∧ θ j ≠ β j)
    (hcol : ∀ j < n, c.col z (t j) = some (β j))
    (hlow : ∀ j < n, (G.degree (t j) : ℝ) < q) (htx : ∀ j < n, t j ≠ x)
    (ha : ∀ j < n, c.IsFree x (a j))
    (h2 : ∀ j < n, ¬ ((kempeSwapCompl c (a j) (θ j) x).kempeGraph (a j) (β j)).Reachable x (t j)) :
    False := by
  obtain ⟨c', hc'x, hagU, hZ', hsingle⟩ := switch_iter_agree c x T {z}
    (fun z' hz' => by rw [mem_singleton] at hz'; subst hz'; exact hgood) a θ n
    (fun i hi => ⟨(hT i hi).1, (hT i hi).2.1⟩)
    (fun i hi j hj hij => ⟨(hdisj i hi j hj hij).1, (hdisj i hi j hj hij).2.1,
      (hdisj i hi j hj hij).2.2.2.1⟩)
  have hβU : ∀ j < n, β j ∉ (range n).image a ∪ (range n).image θ := by
    intro j hj
    simp only [mem_union, mem_image, mem_range, not_or, not_exists, not_and]
    refine ⟨fun i hi h => ?_, fun i hi h => ?_⟩
    · by_cases hij : i = j
      · subst hij; exact (hdist i hi).1 h
      · exact (hdisj i hi j hj hij).2.2.2.2.1 h
    · by_cases hij : i = j
      · subst hij; exact (hdist i hi).2 h
      · exact (hdisj i hi j hj hij).2.2.2.2.2 h
  have hcol' : ∀ j < n, c'.col z (t j) = some (β j) := fun j hj =>
    (hagU z (t j) _ (hβU j hj)).1 (hcol j hj)
  have hoff : ∀ j < n, a j ∉ pairsOff a θ n j ∧ β j ∉ pairsOff a θ n j := by
    intro j hj
    simp only [pairsOff, mem_union, mem_image, mem_range, mem_erase, not_or, not_exists, not_and]
    refine ⟨⟨fun i hi h => (hdisj i hi.2 j hj hi.1).1 h, fun i hi h =>
      (hdisj j hj i hi.2 (Ne.symm hi.1)).2.2.2.1 h.symm⟩,
      ⟨fun i hi h => (hdisj i hi.2 j hj hi.1).2.2.2.2.1 h,
        fun i hi h => (hdisj i hi.2 j hj hi.1).2.2.2.2.2 h⟩⟩
  have hunbl : ∀ j < n, ¬ (c'.kempeGraph (a j) (β j)).Reachable (t j) x := by
    intro j hj hr
    rw [← (hsingle j hj).kempeGraph_eq (hoff j hj).1 (hoff j hj).2] at hr
    exact h2 j hj hr.symm
  obtain ⟨ψ, hψ, hagψ⟩ := hZ' z (mem_singleton_self z)
  have haT : ∀ j < n, a j ∉ T := fun j hj => (hT j hj).1
  obtain ⟨ψ', hψ', hψ'x, -, hψ'col⟩ := fan_build hψ hagψ a β t n haT
    (fun j hj => (hT j hj).2.2)
    (fun i hi j hj hij => ⟨(hdisj i hi j hj hij).1, (hdisj i hi j hj hij).2.2.1,
      (hdisj i hi j hj hij).2.2.2.2.1⟩) hcol' hunbl
  have htinj : ∀ i < n, ∀ j < n, t i = t j → i = j := by
    intro i hi j hj h
    by_contra hij
    have h1 := hcol i hi
    rw [h, hcol j hj] at h1
    exact (hdisj i hi j hj hij).2.2.1 (Option.some_injective _ h1).symm
  set W := (range n).image t
  have hxW : x ∉ W := by
    simp only [W, mem_image, mem_range, not_exists, not_and]
    exact fun i hi h => htx i hi h
  have hc'free : ∀ j < n, c'.IsFree x (a j) := fun j hj =>
    (isFree_iff_of_col_eq hc'x (a j)).2 (ha j hj)
  have hW : ∀ w ∈ W, ∃ γ, ψ'.col z w = some γ ∧ ψ'.IsFree x γ := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hw
    rw [mem_range] at hi
    refine ⟨a i, hψ'col i hi, ?_⟩
    rw [isFree_iff_of_col_eq hψ'x]
    exact (hagψ.isFree_iff (haT i hi) x).1 (hc'free i hi)
  have hstar := star_multifan_bound hG hψ'.symm W hxW hW
  have hWcard : #W = n := by
    rw [card_image_of_injOn, card_range]
    intro i hi j hj h; exact htinj i (mem_range.1 hi) j (mem_range.1 hj) h
  have hWm : ∀ w ∈ W, ρ * G.maxDegree < #(missing ψ' w) := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hw
    exact low_card_missing' hq hψ' (hlow i (mem_range.1 hi))
  have hxm' := low_card_missing_left hq hψ' hx
  have hsumW : (n : ℝ) * (ρ * G.maxDegree) ≤ ∑ w ∈ W, (#(missing ψ' w) : ℝ) := by
    rw [← hWcard, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun w hw => (hWm w hw).le
  have hstar' : (#(missing ψ' z) : ℝ) + #(missing ψ' x) + ∑ w ∈ W, (#(missing ψ' w) : ℝ) ≤
      G.maxDegree := by exact_mod_cast hstar
  have : (0 : ℝ) ≤ #(missing ψ' z) := Nat.cast_nonneg _
  have hΔ0 : (0 : ℝ) ≤ G.maxDegree := Nat.cast_nonneg _
  have : (G.maxDegree : ℝ) ≤ ((n : ℝ) + 1) * ρ * G.maxDegree := by nlinarith
  nlinarith

/-! ### Triples, success and maximal families -/

/-- The colour of `z t` (with a default). -/
noncomputable def ecol {k : ℕ} (c : PEC G (Fin k)) (d0 : Fin k) (z t : V) : Fin k :=
  (c.col z t).getD d0

/-- The three colours of a triple `(t, a, θ)` in row `z`. -/
noncomputable def col3 {k : ℕ} (c : PEC G (Fin k)) (d0 : Fin k) (z : V) (p : V × Fin k × Fin k) :
    Finset (Fin k) :=
  {p.2.1, p.2.2, ecol c d0 z p.1}

/-- A successful triple `(t, a, θ)` of row `z`. -/
def Succ {k : ℕ} (c : PEC G (Fin k)) (d0 : Fin k) (x z : V) (T : Finset (Fin k)) (S : Finset V)
    (p : V × Fin k × Fin k) : Prop :=
  p.1 ∈ S ∧ c.IsFree x p.2.1 ∧ c.IsFree p.1 p.2.2 ∧ p.2.1 ∉ T ∧ p.2.2 ∉ T ∧ p.2.1 ≠ p.2.2 ∧
    p.2.1 ≠ ecol c d0 z p.1 ∧ ¬ (c.kempeGraph p.2.1 p.2.2).Reachable x p.1 ∧
    ¬ ((kempeSwapCompl c p.2.1 p.2.2 x).kempeGraph p.2.1 (ecol c d0 z p.1)).Reachable x p.1

/-- **Maximal families.** In a good row `z` whose candidate ends `S` are low, `≠ x`, with edges
`z t` coloured outside `T`, a maximal colour-disjoint family of successful triples has fewer
than `n` members (`fan_contra`), so its colour set `R` has at most `3(n-1)` colours, and every
successful triple meets `R`. -/
theorem row_family (hG : IsClassTwo G) {ρ q : ℝ} (hq : q = (1 - ρ) * G.maxDegree)
    {c : PEC G (Fin G.maxDegree)} {x y : V} (hcm : IsColMinus c x y) (hx : (G.degree x : ℝ) < q)
    {T : Finset (Fin G.maxDegree)} {z : V} (hgood : GoodRow c T x z) (S : Finset V)
    (hS : ∀ t ∈ S, t ≠ x ∧ (G.degree t : ℝ) < q ∧ ∃ β, c.col z t = some β ∧ β ∉ T)
    (n : ℕ) (hn : 1 ≤ ((n : ℝ) + 1) * ρ) (d0 : Fin G.maxDegree) :
    ∃ R : Finset (Fin G.maxDegree), #R ≤ 3 * (n - 1) ∧
      ∀ p, Succ c d0 x z T S p → ¬ Disjoint (col3 c d0 z p) R := by
  classical
  set Fam := (univ : Finset (V × Fin G.maxDegree × Fin G.maxDegree)).powerset.filter fun F =>
    (∀ p ∈ F, Succ c d0 x z T S p) ∧
      ∀ p ∈ F, ∀ p' ∈ F, p ≠ p' → Disjoint (col3 c d0 z p) (col3 c d0 z p') with hFam
  have hne : Fam.Nonempty := ⟨∅, by simp [hFam]⟩
  obtain ⟨F, hF, hmax⟩ := exists_max_image Fam (fun F => #F) hne
  simp only [hFam, mem_filter, mem_powerset] at hF
  obtain ⟨-, hFs, hFd⟩ := hF
  have hecol : ∀ p : V × Fin G.maxDegree × Fin G.maxDegree, p.1 ∈ S → c.col z p.1 = some (ecol c d0 z p.1) ∧ ecol c d0 z p.1 ∉ T := by
    intro p hp
    obtain ⟨-, -, β, hβ, hβT⟩ := hS p.1 hp
    simp only [ecol, hβ, Option.getD_some]; exact ⟨trivial, hβT⟩
  -- a family of `n` members is impossible
  have hlt : #F < n ∨ n = 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨hnF, hn0⟩ := hcon
    set e := F.equivFin
    obtain ⟨p0⟩ : Nonempty (V × Fin G.maxDegree × Fin G.maxDegree) := ⟨(x, d0, d0)⟩
    set f : ℕ → V × Fin G.maxDegree × Fin G.maxDegree := fun j =>
      if h : j < #F then (e.symm ⟨j, h⟩ : V × Fin G.maxDegree × Fin G.maxDegree) else p0 with hf
    have hfF : ∀ j < n, f j ∈ F := fun j hj => by
      simp only [hf, dif_pos (show j < #F by omega)]; exact (e.symm _).2
    have hfinj : ∀ i < n, ∀ j < n, i ≠ j → f i ≠ f j := by
      intro i hi j hj hij h
      simp only [hf, dif_pos (show i < #F by omega), dif_pos (show j < #F by omega)] at h
      have := e.symm.injective (Subtype.ext h)
      exact hij (by simpa using this)
    have hsucc : ∀ j < n, Succ c d0 x z T S (f j) := fun j hj => hFs _ (hfF j hj)
    have hdj : ∀ i < n, ∀ j < n, i ≠ j → Disjoint (col3 c d0 z (f i)) (col3 c d0 z (f j)) :=
      fun i hi j hj hij => hFd _ (hfF i hi) _ (hfF j hj) (hfinj i hi j hj hij)
    have hmem : ∀ j, (f j).2.1 ∈ col3 c d0 z (f j) ∧ (f j).2.2 ∈ col3 c d0 z (f j) ∧
        ecol c d0 z (f j).1 ∈ col3 c d0 z (f j) := fun j => by simp [col3]
    have hne' : ∀ i < n, ∀ j < n, i ≠ j → ∀ u v, u ∈ col3 c d0 z (f i) →
        v ∈ col3 c d0 z (f j) → u ≠ v := by
      intro i hi j hj hij u v hu hv huv
      subst huv
      exact disjoint_left.1 (hdj i hi j hj hij) hu hv
    refine fan_contra hG hq hcm hx hgood n hn (fun j => (f j).2.1) (fun j => (f j).2.2)
      (fun j => ecol c d0 z (f j).1) (fun j => (f j).1) (fun j hj => ?_)
      (fun i hi j hj hij => ?_) (fun j hj => ?_) (fun j hj => (hecol _ (hsucc j hj).1).1)
      (fun j hj => (hS _ (hsucc j hj).1).2.1) (fun j hj => (hS _ (hsucc j hj).1).1)
      (fun j hj => (hsucc j hj).2.1) (fun j hj => (hsucc j hj).2.2.2.2.2.2.2.2)
    · exact ⟨(hsucc j hj).2.2.2.1, (hsucc j hj).2.2.2.2.1, (hecol _ (hsucc j hj).1).2⟩
    · have h := hne' i hi j hj hij
      exact ⟨h _ _ (hmem i).1 (hmem j).1, h _ _ (hmem i).2.1 (hmem j).2.1,
        h _ _ (hmem i).2.2 (hmem j).2.2, h _ _ (hmem i).1 (hmem j).2.1,
        h _ _ (hmem i).1 (hmem j).2.2, h _ _ (hmem i).2.1 (hmem j).2.2⟩
    · refine ⟨(hsucc j hj).2.2.2.2.2.2.1, fun h => ?_⟩
      have h1 := (hecol _ (hsucc j hj).1).1
      rw [← h] at h1
      exact (hsucc j hj).2.2.1 z (by rw [c.col_symm]; exact h1)
  refine ⟨F.biUnion (col3 c d0 z), ?_, fun p hp hdis => ?_⟩
  · refine card_biUnion_le.trans ?_
    have h3 : ∀ p ∈ F, #(col3 c d0 z p) ≤ 3 := fun p _ => card_le_three
    have := sum_le_sum h3
    rw [sum_const, smul_eq_mul] at this
    rcases hlt with h | h
    · have : #F ≤ n - 1 := by omega
      nlinarith
    · subst h
      have : F = ∅ := by
        by_contra hF0
        obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.2 hF0
        -- with `n = 0` the single triple already contradicts `fan_contra`
        exact fan_contra hG hq hcm hx hgood 0 hn (fun _ => d0) (fun _ => d0) (fun _ => d0)
          (fun _ => x) (fun j hj => by omega) (fun i hi => by omega) (fun j hj => by omega)
          (fun j hj => by omega) (fun j hj => by omega) (fun j hj => by omega)
          (fun j hj => by omega) (fun j hj => by omega)
      subst this; simp
  · have hpF : p ∉ F := by
      intro hpF
      have : p.2.1 ∈ F.biUnion (col3 c d0 z) := mem_biUnion.2 ⟨p, hpF, by simp [col3]⟩
      exact disjoint_left.1 hdis (by simp [col3]) this
    have hins : insert p F ∈ Fam := by
      simp only [hFam, mem_filter, mem_powerset]
      refine ⟨subset_univ _, fun p' hp' => ?_, fun p1 h1 p2 h2 h12 => ?_⟩
      · rw [mem_insert] at hp'
        rcases hp' with rfl | hp'
        · exact hp
        · exact hFs p' hp'
      · rw [mem_insert] at h1 h2
        have hsub : ∀ p' ∈ F, col3 c d0 z p' ⊆ F.biUnion (col3 c d0 z) :=
          fun p' hp' => subset_biUnion_of_mem _ hp'
        rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
        · exact absurd rfl h12
        · exact Disjoint.mono_right (hsub p2 h2) hdis
        · exact (Disjoint.mono_right (hsub p1 h1) hdis).symm
        · exact hFd p1 h1 p2 h2 h12
    have := hmax _ hins
    rw [card_insert_of_notMem hpF] at this
    omega

/-! ### The triple count -/

/-- The candidate triples of a row: colours avoiding `T ∪ R`, pairwise distinct. -/
def Good3 {k : ℕ} (c : PEC G (Fin k)) (T R : Finset (Fin k)) (β : V → Fin k) (t : V)
    (a θ : Fin k) : Prop :=
  β t ∉ R ∧ a ∉ T ∧ a ∉ R ∧ a ≠ β t ∧ c.IsFree t θ ∧ θ ∉ T ∧ θ ∉ R ∧ θ ≠ a

open Classical in
/-- **The triple count.** For rows `z ∈ Z` with candidate sets `S z` (ends `≠ x`, edges `z t`
coloured) and colour sets `R z` met by every successful triple, the candidate triples number at
most `|Z| |A| Δ` (first-switch failures, `not_three_linked`) plus `|A| Δ²` (second-switch
failures, `card_blocked_le` once per `(a, θ)`), where `A = φ̄(x)`. -/
theorem um_count {c : PEC G (Fin G.maxDegree)} {x : V} (d0 : Fin G.maxDegree) (Z : Finset V)
    (Tf R : V → Finset (Fin G.maxDegree)) (S : V → Finset V)
    (hS : ∀ z ∈ Z, ∀ t ∈ S z, t ≠ x ∧ c.col z t = some (ecol c d0 z t))
    (hR : ∀ z ∈ Z, ∀ p, Succ c d0 x z (Tf z) (S z) p → ¬ Disjoint (col3 c d0 z p) (R z)) :
    ∑ z ∈ Z, ∑ t ∈ S z, ∑ a ∈ missing c x,
        #((univ : Finset (Fin G.maxDegree)).filter fun θ => Good3 c (Tf z) (R z) (ecol c d0 z) t a θ) ≤
      #Z * #(missing c x) * G.maxDegree + #(missing c x) * G.maxDegree * G.maxDegree := by
  set A := missing c x
  set far : Fin G.maxDegree → Fin G.maxDegree → Finset V := fun a θ =>
    univ.filter fun t => t ≠ x ∧ c.IsFree t θ ∧ (c.kempeGraph a θ).Reachable x t with hfar
  set K : Fin G.maxDegree → Fin G.maxDegree → PEC G (Fin G.maxDegree) := fun a θ =>
    kempeSwapCompl c a θ x with hK
  set Bl : Fin G.maxDegree → Fin G.maxDegree → V → Finset V := fun a θ z =>
    ((S z).filter fun t => (K a θ).IsFree t a).filter fun t =>
      ∃ β, (K a θ).col z t = some β ∧ ((K a θ).kempeGraph a β).Reachable x t with hBl
  have hfar1 : ∀ a ∈ A, ∀ θ, #(far a θ) ≤ 1 := by
    intro a ha θ
    rw [card_le_one]
    intro u hu v hv
    simp only [hfar, mem_filter, mem_univ, true_and] at hu hv
    by_contra huv
    exact not_three_linked c hu.1.symm hv.1.symm huv (Or.inl (mem_missing.1 ha))
      (Or.inr hu.2.1) (Or.inr hv.2.1) hu.2.2 hv.2.2
  have hKx : ∀ a θ, ∀ v, (K a θ).col x v = c.col x v := fun a θ v =>
    kempeSwapCompl_col_of_reachable c a θ (Reachable.refl x) v
  have hBl1 : ∀ a ∈ A, ∀ θ, ∑ z ∈ Z, #(Bl a θ z) ≤ G.maxDegree := by
    intro a ha θ
    have hxa : (K a θ).IsFree x a := (isFree_iff_of_col_eq (hKx a θ) a).2 (mem_missing.1 ha)
    exact card_blocked_le (K a θ) x Z (fun z => (S z).filter fun t => (K a θ).IsFree t a) a hxa
      (fun z hz t ht => ⟨(hS z hz t (mem_filter.1 ht).1).1, (mem_filter.1 ht).2⟩)
  -- each candidate triple fails at the first or the second switch
  have hsplit : ∀ z ∈ Z, ∀ t ∈ S z, ∀ a ∈ A,
      #((univ : Finset (Fin G.maxDegree)).filter fun θ => Good3 c (Tf z) (R z) (ecol c d0 z) t a θ) ≤
        #((univ : Finset (Fin G.maxDegree)).filter fun θ => t ∈ far a θ) +
          #((univ : Finset (Fin G.maxDegree)).filter fun θ => t ∈ Bl a θ z) := by
    intro z hz t ht a ha
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro θ hθ
    simp only [mem_filter, mem_univ, true_and] at hθ
    obtain ⟨hβR, haT, haR, haβ, hθt, hθT, hθR, hθa⟩ := hθ
    obtain ⟨htx, hcol⟩ := hS z hz t ht
    have hns : ¬ Succ c d0 x z (Tf z) (S z) (t, a, θ) := by
      intro hsucc
      apply hR z hz _ hsucc
      simp only [col3]
      rw [Finset.disjoint_left]
      intro γ hγ
      simp only [mem_insert, mem_singleton] at hγ
      rcases hγ with rfl | rfl | rfl
      · exact haR
      · exact hθR
      · exact hβR
    simp only [Succ, not_and, not_not] at hns
    have hr := hns ht (mem_missing.1 ha) hθt haT hθT (Ne.symm hθa) haβ
    simp only [mem_union, mem_filter, mem_univ, true_and]
    by_cases h1 : (c.kempeGraph a θ).Reachable x t
    · left; simp only [hfar, mem_filter, mem_univ, true_and]; exact ⟨htx, hθt, h1⟩
    · right
      have hβa : ecol c d0 z t ≠ a := Ne.symm haβ
      have hβθ : ecol c d0 z t ≠ θ := by
        intro h; rw [h] at hcol; exact hθt z (by rw [c.col_symm]; exact hcol)
      have hKcol : (K a θ).col z t = some (ecol c d0 z t) :=
        (agreeOff_kempeSwapCompl c a θ x z t _ (by simp [hβa, hβθ])).1 hcol
      simp only [hBl, mem_filter]
      exact ⟨⟨ht, kempeSwapCompl_isFree_swap c h1 hθt⟩, ecol c d0 z t, hKcol, hr h1⟩
  have hsum1 : ∑ z ∈ Z, ∑ t ∈ S z, ∑ a ∈ A,
      #((univ : Finset (Fin G.maxDegree)).filter fun θ => t ∈ far a θ) ≤ #Z * #A * G.maxDegree := by
    have : ∀ z ∈ Z, ∑ t ∈ S z, ∑ a ∈ A,
        #((univ : Finset (Fin G.maxDegree)).filter fun θ => t ∈ far a θ) ≤ #A * G.maxDegree := by
      intro z hz
      rw [Finset.sum_comm]
      calc ∑ a ∈ A, ∑ t ∈ S z, #((univ : Finset (Fin G.maxDegree)).filter fun θ => t ∈ far a θ)
          = ∑ a ∈ A, ∑ θ : Fin G.maxDegree, #((S z).filter fun t => t ∈ far a θ) :=
            sum_congr rfl fun a _ => sum_card_filter_comm _ _ _
        _ ≤ ∑ a ∈ A, ∑ _θ : Fin G.maxDegree, 1 := sum_le_sum fun a ha => sum_le_sum fun θ _ =>
            (card_le_card (fun t ht => (mem_filter.1 ht).2)).trans (hfar1 a ha θ)
        _ = #A * G.maxDegree := by simp
    calc _ ≤ ∑ _z ∈ Z, #A * G.maxDegree := sum_le_sum this
      _ = #Z * #A * G.maxDegree := by rw [sum_const, smul_eq_mul]; ring
  have hsum2 : ∑ z ∈ Z, ∑ t ∈ S z, ∑ a ∈ A,
      #((univ : Finset (Fin G.maxDegree)).filter fun θ => t ∈ Bl a θ z) ≤
        #A * G.maxDegree * G.maxDegree := by
    have e1 : ∀ z, ∑ t ∈ S z, ∑ a ∈ A,
        #((univ : Finset (Fin G.maxDegree)).filter fun θ => t ∈ Bl a θ z) =
          ∑ a ∈ A, ∑ θ : Fin G.maxDegree, #(Bl a θ z) := by
      intro z
      rw [Finset.sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_card_filter_comm]
      refine sum_congr rfl fun θ _ => ?_
      congr 1
      ext t
      simp only [hBl, mem_filter]
      tauto
    simp only [e1]
    rw [Finset.sum_comm]
    calc ∑ a ∈ A, ∑ z ∈ Z, ∑ θ : Fin G.maxDegree, #(Bl a θ z)
        = ∑ a ∈ A, ∑ θ : Fin G.maxDegree, ∑ z ∈ Z, #(Bl a θ z) :=
          sum_congr rfl fun a _ => Finset.sum_comm
      _ ≤ ∑ a ∈ A, ∑ _θ : Fin G.maxDegree, G.maxDegree :=
          sum_le_sum fun a ha => sum_le_sum fun θ _ => hBl1 a ha θ
      _ = #A * G.maxDegree * G.maxDegree := by simp; ring
  calc _ ≤ ∑ z ∈ Z, ∑ t ∈ S z, ∑ a ∈ A,
        (#((univ : Finset (Fin G.maxDegree)).filter fun θ => t ∈ far a θ) +
          #((univ : Finset (Fin G.maxDegree)).filter fun θ => t ∈ Bl a θ z)) :=
        sum_le_sum fun z hz => sum_le_sum fun t ht => sum_le_sum fun a ha => hsplit z hz t ht a ha
    _ = _ := by simp only [sum_add_distrib]
    _ ≤ _ := add_le_add hsum1 hsum2

open Classical in
/-- **The lower bound for the candidate triples of one row.** -/
theorem cand_lower {k : ℕ} (c : PEC G (Fin k)) (S : Finset V) (A T R : Finset (Fin k))
    (β : V → Fin k) (hinj : Set.InjOn β S) (M : ℕ) (hM : ∀ t ∈ S, M ≤ #(missing c t)) :
    (#S - #R) * ((#A - (#T + #R + 1)) * (M - (#T + #R + 1))) ≤
      ∑ t ∈ S, ∑ a ∈ A, #((univ : Finset (Fin k)).filter fun θ => Good3 c T R β t a θ) := by
  set S' := S.filter fun t => β t ∉ R
  have hS' : #S - #R ≤ #S' := by
    have h1 : #(S.filter fun t => β t ∈ R) ≤ #R :=
      card_le_card_of_injOn β (fun t ht => (mem_filter.1 ht).2)
        (fun t ht t' ht' h => hinj (mem_filter.1 ht).1 (mem_filter.1 ht').1 h)
    have h2 := card_filter_add_card_filter_not (s := S) (fun t => β t ∈ R)
    simp only [S'] at *
    omega
  have hrow : ∀ t ∈ S', (#A - (#T + #R + 1)) * (M - (#T + #R + 1)) ≤
      ∑ a ∈ A, #((univ : Finset (Fin k)).filter fun θ => Good3 c T R β t a θ) := by
    intro t ht
    obtain ⟨htS, hβR⟩ := mem_filter.1 ht
    set A' := A.filter fun a => a ∉ T ∧ a ∉ R ∧ a ≠ β t
    have hA' : #A - (#T + #R + 1) ≤ #A' := by
      have hsub : A ⊆ A' ∪ (T ∪ R ∪ {β t}) := by
        intro a ha
        by_cases h : a ∉ T ∧ a ∉ R ∧ a ≠ β t
        · exact mem_union_left _ (mem_filter.2 ⟨ha, h⟩)
        · refine mem_union_right _ ?_
          simp only [mem_union, mem_singleton]; tauto
      have h1 := (card_le_card hsub).trans (card_union_le _ _)
      have h2 := card_union_le (T ∪ R) {β t}
      have h3 := card_union_le T R
      rw [card_singleton] at h2
      omega
    have hθ : ∀ a ∈ A', M - (#T + #R + 1) ≤
        #((univ : Finset (Fin k)).filter fun θ => Good3 c T R β t a θ) := by
      intro a ha
      obtain ⟨-, haT, haR, haβ⟩ := mem_filter.1 ha
      have hsub : missing c t ⊆ ((univ : Finset (Fin k)).filter fun θ => Good3 c T R β t a θ) ∪
          (T ∪ R ∪ {a}) := by
        intro θ hθ
        by_cases h : θ ∉ T ∧ θ ∉ R ∧ θ ≠ a
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hβR, haT, haR, haβ,
            mem_missing.1 hθ, h⟩)
        · refine mem_union_right _ ?_
          simp only [mem_union, mem_singleton]; tauto
      have h1 := (card_le_card hsub).trans (card_union_le _ _)
      have h2 := card_union_le (T ∪ R) {a}
      have h3 := card_union_le T R
      rw [card_singleton] at h2
      have := hM t htS
      omega
    calc (#A - (#T + #R + 1)) * (M - (#T + #R + 1)) ≤ #A' * (M - (#T + #R + 1)) :=
          Nat.mul_le_mul_right _ hA'
      _ = ∑ _a ∈ A', (M - (#T + #R + 1)) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ a ∈ A', #((univ : Finset (Fin k)).filter fun θ => Good3 c T R β t a θ) :=
          sum_le_sum hθ
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
  calc (#S - #R) * ((#A - (#T + #R + 1)) * (M - (#T + #R + 1)))
      ≤ #S' * ((#A - (#T + #R + 1)) * (M - (#T + #R + 1))) := Nat.mul_le_mul_right _ hS'
    _ = ∑ _t ∈ S', (#A - (#T + #R + 1)) * (M - (#T + #R + 1)) := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ t ∈ S', ∑ a ∈ A, #((univ : Finset (Fin k)).filter fun θ => Good3 c T R β t a θ) :=
        sum_le_sum hrow
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _

/-! ### The upper middle -/

/-- **Upper middle, general form.** With the cutoff `q = (1-e)Δ`: every `x` with
`bΔ < d(x) < q` receives at least `1/ρ`, given `(n+1)e ≥ 1`, `⌈1/e⌉ ≤ n+1`, rows with few low neighbours (`≤ L₁`) paying
`1/L₁` with `L₁ ≤ ρ N₁`, and the arithmetic hypothesis `harith` (the triple count fails for every
admissible number `Zc` of rows with many low neighbours and every `|φ̄(x)| = A`). -/
theorem um_income_gen (hG : IsClassTwo G)
    (hcrit : ∀ u v, G.Adj u v → (G.deleteEdges {s(u, v)}).lineGraph.Colorable G.maxDegree)
    {ρ e b : ℝ} (hρ : 0 < ρ) (he : 0 < e) (hb : 0 ≤ b) (n : ℕ) (hn : 1 ≤ ((n : ℝ) + 1) * e)
    (hceil : ⌈1 / e⌉₊ ≤ n + 1) (L₁ N₁ : ℕ) (hL1 : 0 < L₁) (hLN : (L₁ : ℝ) ≤ ρ * N₁)
    (harith : ∀ Zc A : ℕ, ρ * (b * G.maxDegree) + 4 - 2 * ((n : ℝ) + 1) - N₁ < Zc →
      e * G.maxDegree + 1 < A →
      A * G.maxDegree * (Zc + G.maxDegree) < Zc * ((L₁ - 2 - 3 * (n - 1)) *
        ((A - (3 * (n - 1) + 4)) * (⌊e * G.maxDegree⌋₊ + 1 - (3 * (n - 1) + 4)))))
    {x : V} (hdx : b * G.maxDegree < G.degree x)
    (hx : (G.degree x : ℝ) < (1 - e) * G.maxDegree) :
    1 / ρ ≤ income G ((1 - e) * G.maxDegree) x := by
  classical
  set q : ℝ := (1 - e) * G.maxDegree with hq
  have hΔ0 : (0 : ℝ) ≤ G.maxDegree := Nat.cast_nonneg _
  have hd0R : (0 : ℝ) < G.degree x := lt_of_le_of_lt (by positivity) hdx
  have hd0 : 0 < G.degree x := by exact_mod_cast hd0R
  by_cases hA : ∀ z ∈ G.neighborFinset x, (#(lowNbrs G q z) : ℝ) ≤ ρ * G.degree x
  · exact income_caseA hρ hx hd0 hA
  push Not at hA
  obtain ⟨y, hy, hly⟩ := hA
  have hxy : G.Adj x y := (mem_neighborFinset _ _ _).1 hy
  obtain ⟨c, hcm⟩ := exists_colMinus_of_colorable hxy (hcrit x y hxy)
  obtain ⟨η, hη⟩ := hcm.exists_free_right
  set SS := SelStar c q x y
  have hS1 := card_Sel_ge hG he hq hcm hx
  have hS2 := card_Sel_le_SelStar (q := q) hcm hη
  have hS3 := card_stuck_lt hG he hq hcm hη
  have hcosty : (#(lowNbrs G q y) : ℝ) ≤ cost G q y := by
    unfold cost; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (G.maxDegree - G.degree y)]
  have hSS : (cost G q y : ℝ) + 3 ≤ #SS + 2 * ((n : ℝ) + 1) := by
    have hSSeq : #SS = #(SelStar c q x y) := rfl
    have : cost G q y + 3 ≤ #SS + 2 * (n + 1) := by omega
    exact_mod_cast this
  have hρd : ρ * (b * G.maxDegree) < ρ * G.degree x := mul_lt_mul_of_pos_left hdx hρ
  have hSSR : ρ * (b * G.maxDegree) + 3 - 2 * ((n : ℝ) + 1) < #SS := by linarith
  have hSSmem : ∀ z ∈ SS, z ∈ Sel c q x y ∧ ∃ T : Finset (Fin G.maxDegree), #T ≤ 3 ∧ GoodRow c T x z :=
    fun z hz => mem_SelStar.1 hz
  have hSSadj : ∀ z ∈ SS, z ≠ y ∧ G.Adj x z := fun z hz => by
    obtain ⟨h1, h2, -⟩ := mem_Sel.1 (hSSmem z hz).1; exact ⟨h1, h2⟩
  have hlpos : ∀ z ∈ SS, (0 : ℝ) < #(lowNbrs G q z) := fun z hz => by
    exact_mod_cast card_pos.2 ⟨x, mem_lowNbrs.2 ⟨(hSSadj z hz).2.symm, hx⟩⟩
  set Small := SS.filter fun z => #(lowNbrs G q z) ≤ L₁
  by_cases hsmall : N₁ ≤ #Small
  · -- the rows with few low neighbours pay enough
    have hL1R : (0 : ℝ) < L₁ := by exact_mod_cast hL1
    have hterm : ∀ z ∈ Small, 1 / (L₁ : ℝ) ≤ 1 / (#(lowNbrs G q z) : ℝ) := by
      intro z hz
      obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
      exact one_div_le_one_div_of_le (hlpos z hz1) (by exact_mod_cast hz2)
    calc 1 / ρ ≤ N₁ * (1 / (L₁ : ℝ)) := by
          rw [div_le_iff₀ hρ, mul_one_div, mul_comm, ← mul_div_assoc, le_div_iff₀ hL1R]; linarith
      _ ≤ #Small * (1 / (L₁ : ℝ)) := by
          apply mul_le_mul_of_nonneg_right (by exact_mod_cast hsmall) (by positivity)
      _ = ∑ _z ∈ Small, 1 / (L₁ : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ z ∈ Small, 1 / (#(lowNbrs G q z) : ℝ) := sum_le_sum hterm
      _ ≤ income G q x := income_ge_sum q Small fun z hz => (hSSadj z (mem_filter.1 hz).1).2
  exfalso
  push Not at hsmall
  set Z := SS.filter fun z => ¬ #(lowNbrs G q z) ≤ L₁
  have hZc : #Small + #Z = #SS := card_filter_add_card_filter_not _
  have hZR : ρ * (b * G.maxDegree) + 4 - 2 * ((n : ℝ) + 1) - N₁ < #Z := by
    have : #SS + 1 ≤ #Z + N₁ := by omega
    have : (#SS : ℝ) + 1 ≤ #Z + N₁ := by exact_mod_cast this
    linarith
  have hZSS : ∀ z ∈ Z, z ∈ SS := fun z hz => (mem_filter.1 hz).1
  have hAx : e * G.maxDegree + 1 < #(missing c x) := low_card_missing_left hq hcm hx
  -- rows: colour sets `T_z`, candidate ends `S_z`
  choose! Tf hTf using fun z (hz : z ∈ SS) => (hSSmem z hz).2
  have hzx : ∀ z ∈ Z, z ≠ x := fun z hz => (hSSadj z (hZSS z hz)).2.ne.symm
  have hlowOut : ∀ z ∈ Z, L₁ - 2 ≤ #(lowOut c q (Tf z) z) := by
    intro z hz
    have h1 := card_lowOut hcm q (Tf z) (hzx z hz) (hSSadj z (hZSS z hz)).1
    have h2 := (hTf z (hZSS z hz)).1
    have h3 := (mem_filter.1 hz).2
    omega
  choose! S hSsub hScard using fun z (hz : z ∈ Z) => exists_subset_card_eq (hlowOut z hz)
  have hSt : ∀ z ∈ Z, ∀ t ∈ S z, t ≠ x ∧ (G.degree t : ℝ) < q ∧
      ∃ β, c.col z t = some β ∧ β ∉ Tf z := by
    intro z hz t ht
    obtain ⟨hl, β, hβ, hβT⟩ := mem_lowOut.1 (hSsub z hz ht)
    refine ⟨?_, (mem_lowNbrs.1 hl).2, β, hβ, hβT⟩
    rintro rfl
    exact hβT ((hTf z (hZSS z hz)).2.col_mem (by rw [c.col_symm]; exact hβ))
  have hΔpos : 0 < G.maxDegree := lt_of_lt_of_le hd0 (G.degree_le_maxDegree x)
  set d0 : Fin G.maxDegree := ⟨0, hΔpos⟩
  have hfam := fun z (hz : z ∈ Z) => row_family hG hq hcm hx (hTf z (hZSS z hz)).2 (S z)
    (hSt z hz) n hn d0
  choose! R hRcard hR using hfam
  have hecol : ∀ z ∈ Z, ∀ t ∈ S z, c.col z t = some (ecol c d0 z t) := by
    intro z hz t ht
    obtain ⟨-, -, β, hβ, -⟩ := hSt z hz t ht
    simp only [ecol, hβ, Option.getD_some]
  have hup := um_count d0 Z Tf R S (fun z hz t ht => ⟨(hSt z hz t ht).1, hecol z hz t ht⟩) hR
  set M := ⌊e * G.maxDegree⌋₊ + 1
  set r := 3 * (n - 1)
  set A := missing c x
  have hlow : ∀ z ∈ Z, (L₁ - 2 - r) * ((#A - (r + 4)) * (M - (r + 4))) ≤
      ∑ t ∈ S z, ∑ a ∈ A, #((univ : Finset (Fin G.maxDegree)).filter fun θ =>
        Good3 c (Tf z) (R z) (ecol c d0 z) t a θ) := by
    intro z hz
    have hinj : Set.InjOn (ecol c d0 z) (S z) := by
      intro t ht t' ht' h
      have h1 := hecol z hz t ht
      rw [h, ← hecol z hz t' ht'] at h1
      obtain ⟨β, hβ⟩ : ∃ β, c.col z t' = some β := (hSt z hz t' ht').2.2.imp fun β h => h.1
      rw [hβ] at h1
      exact c.col_proper h1 hβ
    have hM : ∀ t ∈ S z, M ≤ #(missing c t) := by
      intro t ht
      have := low_card_missing' hq hcm (hSt z hz t ht).2.1
      have : ⌊e * G.maxDegree⌋₊ < #(missing c t) := (Nat.floor_lt (by positivity)).2 this
      omega
    have hc := cand_lower c (S z) A (Tf z) (R z) (ecol c d0 z) hinj M hM
    have hT3 := (hTf z (hZSS z hz)).1
    have hRr := hRcard z hz
    have e1 : #(Tf z) + #(R z) + 1 ≤ r + 4 := by omega
    refine le_trans ?_ hc
    rw [hScard z hz]
    exact Nat.mul_le_mul (Nat.sub_le_sub_left hRr _)
      (Nat.mul_le_mul (Nat.sub_le_sub_left e1 _) (Nat.sub_le_sub_left e1 _))
  have htot : #Z * ((L₁ - 2 - r) * ((#A - (r + 4)) * (M - (r + 4)))) ≤
      #Z * #A * G.maxDegree + #A * G.maxDegree * G.maxDegree := by
    refine le_trans ?_ hup
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum hlow
  have := harith #Z #A hZR hAx
  have e2 : #A * G.maxDegree * (#Z + G.maxDegree) =
      #Z * #A * G.maxDegree + #A * G.maxDegree * G.maxDegree := by ring
  omega

end Caochen.Q4
