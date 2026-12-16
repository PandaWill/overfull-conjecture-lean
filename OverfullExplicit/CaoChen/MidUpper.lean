/-
Caochen middle range, upper-middle regime: K9, UM1-UM6 (MID for e Delta / 2 < d < q).

Part of the Cao-Chen formalisation of this project (bespoke code, Apache-2.0 compatible).
Concatenation order for a single-file build: Toolkit.lean, Tools.lean, MidLower.lean,
MidUpper.lean (drop the import line and the set_option header of every file but the first).
-/
import OverfullExplicit.CaoChen.MidLower

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

/-!
# Caochen middle range, part 4: upper-middle regime

Rows are encoded abstractly: a row `z` is *good for `(c, T)`* if some colouring `ψ ∈ C(xz)`
agrees with `c` off the colour set `T` (`GoodRow`). UM1 produces such rows (`T = T_z`), UM2 is
`AgreeOff.mono`, UM3 is `um3_sum`, UM4 is `um4`.
-/

namespace Caochen

open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset Overfull

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### KT4 for the complementary switch -/

theorem AgreeOff.permCol {k : ℕ} {T : Finset (Fin k)} {c c' : PEC G (Fin k)} (h : AgreeOff T c c')
    {a b : Fin k} (ha : a ∉ T) (hb : b ∉ T) :
    AgreeOff T (permCol c (Equiv.swap a b)) (permCol c' (Equiv.swap a b)) := by
  intro u v γ hγ
  have hγ' : Equiv.swap a b γ ∉ T := by
    intro hT
    by_cases hga : γ = a
    · subst hga; rw [Equiv.swap_apply_left] at hT; exact hb hT
    by_cases hgb : γ = b
    · subst hgb; rw [Equiv.swap_apply_right] at hT; exact ha hT
    rw [Equiv.swap_apply_of_ne_of_ne hga hgb] at hT; exact hγ hT
  have key := h u v _ hγ'
  rw [permCol_col, permCol_col]
  have e1 : ∀ o : Option (Fin k), o.map (Equiv.swap a b) = some γ ↔ o = some (Equiv.swap a b γ) := by
    intro o; cases o <;> simp [Equiv.swap_apply_eq_iff]
  rw [e1, e1]; exact key

/-- **KT4** for `kempeSwapCompl`. -/
theorem AgreeOff.kempeSwapCompl {k : ℕ} {T : Finset (Fin k)} {c c' : PEC G (Fin k)}
    (h : AgreeOff T c c') {a b : Fin k} (ha : a ∉ T) (hb : b ∉ T) (w : V) :
    AgreeOff T (kempeSwapCompl c a b w) (kempeSwapCompl c' a b w) :=
  (h.permCol ha hb).kempeSwap ha hb w

/-! ### Good rows -/

/-- `z` is a good row for `(c, T)`: some colouring of `G - xz` agrees with `c` off `T`. -/
def GoodRow {k : ℕ} (c : PEC G (Fin k)) (T : Finset (Fin k)) (x z : V) : Prop :=
  ∃ ψ : PEC G (Fin k), IsColMinus ψ x z ∧ AgreeOff T c ψ

/-- The colour of `xz` lies in `T`. -/
theorem GoodRow.col_mem {k : ℕ} {c : PEC G (Fin k)} {T : Finset (Fin k)} {x z : V}
    (h : GoodRow c T x z) {γ : Fin k} (hγ : c.col x z = some γ) : γ ∈ T := by
  obtain ⟨ψ, h1, h2⟩ := h
  by_contra hT
  have := (h2 x z γ hT).1 hγ
  rw [h1.uncol] at this; cases this

/-! ### UM3: deficient rows -/

/-! ### UM1: row colourings -/

/-- **UM1 (b), type F.** -/
theorem um1_typeF {k : ℕ} {c : PEC G (Fin k)} {x y z : V} (hcm : IsColMinus c x y) (hzy : z ≠ y)
    {γ : Fin k} (hxz : c.col x z = some γ) (hy : c.IsFree y γ) : GoodRow c {γ} x z := by
  obtain ⟨ψ, hψ, -, hag, -⟩ := hole_shift hcm hxz hy hzy.symm
  exact ⟨ψ, hψ, hag⟩

/-- **UM1 (b), type L.** If `c(xz) = γ = c(yw)`, `η` is missing at `y`, `θ` is missing at `w`
and `P_w(θ, η)` does not reach `y`, then `z` is a good row for `{θ, η, γ}`. -/
theorem um1_typeL {k : ℕ} {c : PEC G (Fin k)} {x y z w : V} (hcm : IsColMinus c x y)
    (hzy : z ≠ y) (hwx : w ≠ x) {γ θ η : Fin k} (hxz : c.col x z = some γ)
    (hyw : c.col y w = some γ) (hη : c.IsFree y η) (hθ : c.IsFree w θ)
    (hny : ¬ (c.kempeGraph θ η).Reachable w y) : GoodRow c {θ, η, γ} x z := by
  have hxy : x ≠ y := hcm.adj.ne
  have hwy : w ≠ y := (c.col_adj hyw).ne.symm
  have hγθ : γ ≠ θ := by rintro rfl; exact hθ y (by rw [c.col_symm]; exact hyw)
  have hγη : γ ≠ η := by rintro rfl; exact hη w hyw
  set c₁ := c.kempeSwap θ η w with hc₁
  have hcm₁ : IsColMinus c₁ x y := hcm.kempeSwap θ η w
  have hw₁ : c₁.IsFree w η := by
    rw [hc₁, isFree_kempeSwap_of_reachable c θ η (Reachable.refl _), Equiv.swap_apply_right]
    exact hθ
  have hy₁ : c₁.IsFree y η := by
    rw [hc₁, isFree_kempeSwap_of_not_reachable c θ η hny]; exact hη
  have hyw₁ : c₁.col y w = some γ := kempeSwap_col_of_ne c θ η w y w hyw hγθ hγη
  have hxz₁ : c₁.col x z = some γ := kempeSwap_col_of_ne c θ η w x z hxz hγθ hγη
  have hadj : G.Adj y w := c.col_adj hyw
  set c₂ := c₁.setEdge η hadj hy₁ hw₁ with hc₂
  have hpair : ∀ u v, ¬ ((u = y ∧ v = w) ∨ (u = w ∧ v = y)) → c₂.col u v = c₁.col u v :=
    fun u v h => updFun_of_ne _ h
  have hc₂yw : c₂.col y w = some η := updFun_left _
  have hc₂wy : c₂.col w y = some η := updFun_right _
  have hcm₂ : IsColMinus c₂ x y := by
    refine ⟨hcm.adj, ?_, ?_⟩
    · rw [hpair x y (by tauto)]; exact hcm₁.uncol
    · intro u v huv hne
      by_cases hp : (u = y ∧ v = w) ∨ (u = w ∧ v = y)
      · rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hc₂yw]; exact Option.some_ne_none _
        · rw [hc₂wy]; exact Option.some_ne_none _
      · rw [hpair u v hp]; exact hcm₁.total u v huv hne
  have hagree₁ : AgreeOff {γ, η} c₁ c₂ := by
    refine AgreeOff.of_diff fun u v hne => ?_
    by_cases hp : (u = y ∧ v = w) ∨ (u = w ∧ v = y)
    · rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hyw₁, hc₂yw]
        exact ⟨fun δ h => by cases h; simp, fun δ h => by cases h; simp⟩
      · rw [c₁.col_symm, hyw₁, hc₂wy]
        exact ⟨fun δ h => by cases h; simp, fun δ h => by cases h; simp⟩
    · exact absurd (hpair u v hp).symm hne
  have hxz₂ : c₂.col x z = some γ := by rw [hpair x z (by tauto)]; exact hxz₁
  have hy₂ : c₂.IsFree y γ := isFree_setEdge_old c₁ η hadj hy₁ hw₁ hyw₁
  obtain ⟨ψ, hψ, -, hag, -⟩ := hole_shift hcm₂ hxz₂ hy₂ hzy.symm
  refine ⟨ψ, hψ, ?_⟩
  exact (((agreeOff_kempeSwap c θ η w).mono (by intro t; simp; tauto)).trans
    (hagree₁.mono (by intro t; simp; tauto))).trans (hag.mono (by intro t; simp; tauto))

/-- The stuck vertices (UM1): low neighbours `w ≠ x` of `y` such that `P_w(θ, η)` reaches `y`
for every colour `θ` missing at `w`. -/
noncomputable def stuck {k : ℕ} (c : PEC G (Fin k)) (q : ℝ) (x y : V) (η : Fin k) : Finset V :=
  by classical exact (lowNbrs G q y).filter fun w =>
    w ≠ x ∧ ∀ θ, c.IsFree w θ → (c.kempeGraph θ η).Reachable w y

/-- The good rows `Sel*` of UM1. -/
noncomputable def SelStar {k : ℕ} (c : PEC G (Fin k)) (q : ℝ) (x y : V) : Finset V :=
  by classical exact (Sel c q x y).filter fun z => ∃ T : Finset (Fin k), #T ≤ 3 ∧ GoodRow c T x z

theorem mem_SelStar {k : ℕ} {c : PEC G (Fin k)} {q : ℝ} {x y z : V} :
    z ∈ SelStar c q x y ↔ z ∈ Sel c q x y ∧ ∃ T : Finset (Fin k), #T ≤ 3 ∧ GoodRow c T x z := by
  classical
  unfold SelStar; rw [mem_filter]

/-- **UM1 (a).** Fewer than `⌈1/e⌉` vertices are stuck. -/
theorem card_stuck_lt (hG : IsClassTwo G) {e q : ℝ} (he : 0 < e)
    (hq : q = (1 - e) * G.maxDegree) {c : PEC G (Fin G.maxDegree)} {x y : V}
    (hcm : IsColMinus c x y) {η : Fin G.maxDegree} (hη : c.IsFree y η) :
    #(stuck c q x y η) < ⌈1 / e⌉₊ := by
  classical
  set S := stuck c q x y η
  have hmem : ∀ w ∈ S, w ∈ lowNbrs G q y ∧ w ≠ x ∧
      ∀ θ, c.IsFree w θ → (c.kempeGraph θ η).Reachable w y := by
    intro w hw; simp only [S, stuck, mem_filter] at hw; exact ⟨hw.1, hw.2⟩
  have hdisj : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∀ γ, c.IsFree u γ → ¬ c.IsFree v γ := by
    intro u hu v hv huv θ h1 h2
    obtain ⟨hu1, -, hu3⟩ := hmem u hu
    obtain ⟨hv1, -, hv3⟩ := hmem v hv
    have hyu : y ≠ u := (mem_lowNbrs.1 hu1).1.ne
    have hyv : y ≠ v := (mem_lowNbrs.1 hv1).1.ne
    exact not_three_linked c hyu hyv huv (Or.inr hη) (Or.inl h1) (Or.inl h2)
      (hu3 θ h1).symm (hv3 θ h2).symm
  have hsum := sum_card_missing_le c S hdisj
  have hlow : ∀ w ∈ S, e * G.maxDegree < #(missing c w) := by
    intro w hw
    obtain ⟨h1, h2, -⟩ := hmem w hw
    exact low_card_missing hq hcm h2 (mem_lowNbrs.1 h1).1.ne.symm (mem_lowNbrs.1 h1).2
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, card_empty]; exact Nat.ceil_pos.2 (by positivity)
  have hlt : (#S : ℝ) * (e * G.maxDegree) < G.maxDegree := by
    have h1 : (#S : ℝ) * (e * G.maxDegree) < ∑ w ∈ S, (#(missing c w) : ℝ) := by
      rw [← nsmul_eq_mul, ← sum_const]; exact sum_lt_sum_of_nonempty hS hlow
    have h2 : (∑ w ∈ S, (#(missing c w) : ℝ)) ≤ G.maxDegree := by exact_mod_cast hsum
    linarith
  have hΔ : (0 : ℝ) < G.maxDegree := by
    have : 0 < G.maxDegree := lt_of_lt_of_le (G.degree_pos_iff_exists_adj x |>.2 ⟨y, hcm.adj⟩)
      (G.degree_le_maxDegree x)
    exact_mod_cast this
  have : (#S : ℝ) < 1 / e := by
    rw [lt_div_iff₀ he]; nlinarith
  exact Nat.cast_lt.1 (lt_of_lt_of_le this (Nat.le_ceil _))

/-- **UM1, count.** `|Sel| ≤ |Sel*| + |stuck|`. -/
theorem card_Sel_le_SelStar {q : ℝ} {c : PEC G (Fin G.maxDegree)} {x y : V}
    (hcm : IsColMinus c x y) {η : Fin G.maxDegree} (hη : c.IsFree y η) :
    #(Sel c q x y) ≤ #(SelStar c q x y) + #(stuck c q x y η) := by
  classical
  set R := Sel c q x y \ SelStar c q x y
  have hR : #(Sel c q x y) ≤ #(SelStar c q x y) + #R := by
    have := card_sdiff_add_card_inter (Sel c q x y) (SelStar c q x y)
    have h2 : #(Sel c q x y ∩ SelStar c q x y) ≤ #(SelStar c q x y) :=
      card_le_card inter_subset_right
    simp only [R]; omega
  suffices h : #R ≤ #(stuck c q x y η) by omega
  have hsome : ∀ z ∈ R, (c.col x z).isSome := by
    intro z hz
    obtain ⟨-, -, γ, -, hγ⟩ := mem_Sel.1 (mem_sdiff.1 hz).1
    simp [hγ]
  calc #R ≤ #(univ.filter fun γ => ∃ t ∈ stuck c q x y η, c.col y t = some γ) := by
        refine Finset.card_le_card_of_injOn (fun z => (c.col x z).getD η) ?_ ?_
        · intro z hz
          have hz' := mem_sdiff.1 hz
          obtain ⟨hzy, hxz, γ, hγb, hγ⟩ := mem_Sel.1 hz'.1
          have hnot : ¬ ∃ T : Finset (Fin G.maxDegree), #T ≤ 3 ∧ GoodRow c T x z := fun h =>
            hz'.2 (mem_SelStar.2 ⟨hz'.1, h⟩)
          simp only [hγ, Option.getD_some, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
          rw [bad, mem_union] at hγb
          rcases hγb with hF | hL
          · exact absurd ⟨{γ}, by simp, um1_typeF hcm hzy hγ (mem_missing.1 hF)⟩ hnot
          simp only [mem_filter, mem_univ, true_and] at hL
          obtain ⟨w, hw, hyw⟩ := hL
          have hwx : w ≠ x := by rintro rfl; rw [c.col_symm, hcm.uncol] at hyw; cases hyw
          refine ⟨w, ?_, hyw⟩
          simp only [stuck, mem_filter]
          refine ⟨hw, hwx, fun θ hθ => ?_⟩
          by_contra hny
          exact hnot ⟨{θ, η, γ}, card_le_three, um1_typeL hcm hzy hwx hγ hyw hη hθ hny⟩
        · intro z1 h1 z2 h2 he
          obtain ⟨γ1, h1'⟩ := Option.isSome_iff_exists.1 (hsome z1 h1)
          obtain ⟨γ2, h2'⟩ := Option.isSome_iff_exists.1 (hsome z2 h2)
          simp only [h1', h2', Option.getD_some] at he
          subst he
          exact c.col_proper h1' h2'
    _ ≤ #(stuck c q x y η) := by rw [card_edgeColours]; exact card_filter_le _ _

/-! ### UM4, Step 1: incidence counting -/

/-! ### UM4, Step 2: switching all `(α_i, θ_i)`-chains except those at `x` -/

/-! ### UM4, Step 4: the multifan at a good row -/

/-- **UM4, Step 4.** In `ψ ∈ C(xz)` agreeing with `c` off `T`, swapping the chains
`P_{t_j}(α_j, β_j)` (pairwise disjoint colour pairs outside `T`, `c(z t_j) = β_j`, `x` not on the
chains) gives `ψ' ∈ C(xz)` with the same edges at `x` and `ψ'(z t_j) = α_j`. -/
theorem fan_build {k : ℕ} {c ψ : PEC G (Fin k)} {x z : V} {T : Finset (Fin k)}
    (hψ : IsColMinus ψ x z) (hag : AgreeOff T c ψ) (α β : ℕ → Fin k) (t : ℕ → V) (n : ℕ)
    (hαT : ∀ j < n, α j ∉ T) (hβT : ∀ j < n, β j ∉ T)
    (hdisj : ∀ i < n, ∀ j < n, i ≠ j → α i ≠ α j ∧ β i ≠ β j ∧ α i ≠ β j)
    (hcol : ∀ j < n, c.col z (t j) = some (β j))
    (hunbl : ∀ j < n, ¬ (c.kempeGraph (α j) (β j)).Reachable (t j) x) :
    ∃ ψ' : PEC G (Fin k), IsColMinus ψ' x z ∧ (∀ v, ψ'.col x v = ψ.col x v) ∧
      AgreeOff ((range n).image α ∪ (range n).image β) ψ ψ' ∧
      ∀ j < n, ψ'.col z (t j) = some (α j) := by
  induction n with
  | zero => exact ⟨ψ, hψ, fun _ => rfl, AgreeOff.refl _ _, fun j hj => by omega⟩
  | succ n ih =>
    obtain ⟨ψn, hψn, hxn, hagn, hcoln⟩ := ih (fun j hj => hαT j (by omega))
      (fun j hj => hβT j (by omega)) (fun i hi j hj hij => hdisj i (by omega) j (by omega) hij)
      (fun j hj => hcol j (by omega)) (fun j hj => hunbl j (by omega))
    set U := (range n).image α ∪ (range n).image β
    have hαU : α n ∉ U := by
      simp only [U, mem_union, mem_image, mem_range, not_or, not_exists, not_and]
      exact ⟨fun i hi h => (hdisj i (by omega) n (by omega) (by omega)).1 h,
        fun i hi h => (hdisj n (by omega) i (by omega) (by omega)).2.2 h.symm⟩
    have hβU : β n ∉ U := by
      simp only [U, mem_union, mem_image, mem_range, not_or, not_exists, not_and]
      exact ⟨fun i hi h => (hdisj i (by omega) n (by omega) (by omega)).2.2 h,
        fun i hi h => (hdisj i (by omega) n (by omega) (by omega)).2.1 h⟩
    have hK : ψn.kempeGraph (α n) (β n) = c.kempeGraph (α n) (β n) := by
      rw [← hagn.kempeGraph_eq hαU hβU, ← hag.kempeGraph_eq (hαT n (by omega)) (hβT n (by omega))]
    have hnr : ¬ (ψn.kempeGraph (α n) (β n)).Reachable (t n) x := by
      rw [hK]; exact hunbl n (by omega)
    have hsw := agreeOff_kempeSwap ψn (α n) (β n) (t n)
    refine ⟨ψn.kempeSwap (α n) (β n) (t n), hψn.kempeSwap _ _ _, fun v => ?_, ?_, fun j hj => ?_⟩
    · rw [kempeSwap_col, kempeSwapFun_of_not_reachable ψn _ _ hnr v]; exact hxn v
    · refine (hagn.mono ?_).trans (hsw.mono ?_)
      · intro γ; simp only [U, mem_union, mem_image, mem_range]
        rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
        · exact Or.inl ⟨i, by omega, rfl⟩
        · exact Or.inr ⟨i, by omega, rfl⟩
      · intro γ; simp only [mem_insert, mem_singleton, mem_union, mem_image, mem_range]
        rintro (rfl | rfl)
        · exact Or.inl ⟨n, by omega, rfl⟩
        · exact Or.inr ⟨n, by omega, rfl⟩
    · by_cases hjn : j = n
      · subst hjn
        have h1 : ψ.col z (t j) = some (β j) := (hag z (t j) (β j) (hβT j (by omega))).1 (hcol j hj)
        have h2 : ψn.col (t j) z = some (β j) := by
          rw [ψn.col_symm]; exact (hagn z (t j) (β j) hβU).1 h1
        rw [PEC.col_symm, kempeSwap_col, kempeSwapFun_of_reachable ψn _ _ (Reachable.refl _) z,
          h2]
        simp
      · have hne := hdisj j (by omega) n (by omega) hjn
        exact kempeSwap_col_of_ne ψn _ _ _ z (t j) (hcoln j (by omega)) hne.1 hne.2.2

/-! ### UM4, Step 3: blocked candidates and the top-`m` palette -/

open Classical in
/-- **UM4, Step 3 (blocking budget).** For a colour `a` missing at `x`, the pairs `(z, t)` with
`t ∈ C z` (`t ≠ x` missing `a`) such that `P_x(a, c(zt))` ends at `t` are determined by the
colour `c(zt)`: there are at most `k` of them. -/
theorem card_blocked_le {k : ℕ} (c : PEC G (Fin k)) (x : V) (Z : Finset V) (C : V → Finset V)
    (a : Fin k) (hx : c.IsFree x a) (hC : ∀ z ∈ Z, ∀ t ∈ C z, t ≠ x ∧ c.IsFree t a) :
    ∑ z ∈ Z, #((C z).filter fun t => ∃ β, c.col z t = some β ∧ (c.kempeGraph a β).Reachable x t)
      ≤ k := by
  set P := Z.sigma fun z => (C z).filter fun t =>
    ∃ β, c.col z t = some β ∧ (c.kempeGraph a β).Reachable x t with hP
  have hPk : #P ≤ k := by
    have := card_le_card_of_injOn (s := P) (t := (univ : Finset (Fin k)))
      (fun p => (c.col p.1 p.2).getD a) (fun _ _ => mem_coe.2 (mem_univ _)) ?_
    · simpa using this
    rintro ⟨z, t⟩ hp ⟨z', t'⟩ hp' he
    simp only [hP, mem_coe, mem_sigma, mem_filter] at hp hp'
    obtain ⟨hz, htC, β, hβ, hr⟩ := hp
    obtain ⟨hz', htC', β', hβ', hr'⟩ := hp'
    simp only [hβ, hβ', Option.getD_some] at he
    subst he
    obtain ⟨hxt, hft⟩ := hC z hz t htC
    obtain ⟨hxt', hft'⟩ := hC z' hz' t' htC'
    have htt : t = t' := by
      by_contra hne
      exact not_three_linked c hxt.symm hxt'.symm hne (Or.inl hx) (Or.inl hft) (Or.inl hft') hr hr'
    subst htt
    have hzz : z = z' := c.col_proper (by rw [c.col_symm]; exact hβ)
      (by rw [c.col_symm]; exact hβ')
    subst hzz; rfl
  rw [hP, card_sigma] at hPk
  exact hPk

/-! ### UM4: rows with many low neighbours -/

/-- A low vertex other than `x` misses more than `eΔ` colours in a colouring of `G - xy`. -/
theorem low_card_missing' {e q : ℝ} (hq : q = (1 - e) * G.maxDegree)
    {c : PEC G (Fin G.maxDegree)} {a b t : V} (hcm : IsColMinus c a b)
    (ht : (G.degree t : ℝ) < q) : e * G.maxDegree < #(missing c t) := by
  have h := card_missing_add_degree hcm t
  have h' : (G.maxDegree : ℝ) ≤ #(missing c t) + G.degree t := by
    have : G.maxDegree ≤ #(missing c t) + G.degree t := by rw [h]; omega
    exact_mod_cast this
  rw [hq] at ht; linarith

/-- The low neighbours `t` of `z` whose edge `zt` has a colour outside `T` (`T'_z` of UM4). -/
noncomputable def lowOut {k : ℕ} (c : PEC G (Fin k)) (q : ℝ) (T : Finset (Fin k)) (z : V) :
    Finset V :=
  by classical exact (lowNbrs G q z).filter fun t => ∃ β, c.col z t = some β ∧ β ∉ T

theorem mem_lowOut {k : ℕ} {c : PEC G (Fin k)} {q : ℝ} {T : Finset (Fin k)} {z t : V} :
    t ∈ lowOut c q T z ↔ t ∈ lowNbrs G q z ∧ ∃ β, c.col z t = some β ∧ β ∉ T := by
  classical
  unfold lowOut; rw [mem_filter]

theorem card_lowOut {k : ℕ} {c : PEC G (Fin k)} {x y : V} (hcm : IsColMinus c x y) (q : ℝ)
    (T : Finset (Fin k)) {z : V} (hzx : z ≠ x) (hzy : z ≠ y) :
    #(lowNbrs G q z) ≤ #(lowOut c q T z) + #T := by
  classical
  set X := (lowNbrs G q z).filter fun t => ∃ β, c.col z t = some β ∧ β ∈ T
  have hsub : lowNbrs G q z ⊆ lowOut c q T z ∪ X := by
    intro t ht
    have hadj := (mem_lowNbrs.1 ht).1
    have hne : c.col z t ≠ none := hcm.total z t hadj (by
      intro h; rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact hzx h1
      · exact hzy h1)
    obtain ⟨β, hβ⟩ := Option.ne_none_iff_exists'.1 hne
    by_cases hβT : β ∈ T
    · exact mem_union_right _ (mem_filter.2 ⟨ht, β, hβ, hβT⟩)
    · exact mem_union_left _ (mem_lowOut.2 ⟨ht, β, hβ, hβT⟩)
  have hX : #X ≤ #T := by
    have h1 := card_edgeColours c z X
    have h2 : X.filter (fun t => c.col z t ≠ none) = X := by
      apply filter_true_of_mem
      intro t ht; obtain ⟨-, β, hβ, -⟩ := mem_filter.1 ht; rw [hβ]; simp
    rw [h2] at h1
    rw [← h1]
    apply card_le_card
    intro γ hγ
    simp only [mem_filter, mem_univ, true_and] at hγ
    obtain ⟨t, ht, hct⟩ := hγ
    obtain ⟨-, β, hβ, hβT⟩ := mem_filter.1 ht
    rw [hβ] at hct; cases hct; exact hβT
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))

/-! ### UM5, UM6: Case B of the upper-middle regime (K9) -/

/-! ### MID, upper-middle regime -/

end Caochen
