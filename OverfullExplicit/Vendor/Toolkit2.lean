/-
Caochen toolkit, part 2: forks and the fork lemma (Cao-Chen 2020, Proposition B).

Attribution. This file is copied from Apache-2.0 licensed code by Juan Pablo Traverso Gianini
(Copyright (c) 2026), adapted to Lean v4.33.1 (module system headers removed, files concatenated):
* github.com/jtraverso/overfull-critical-graphs, commit b85da9ac66e0fb8b9873a8bea0c057f78c9d186c,
  files Overfull/ForkBasic, Fork56a, Fork56b, Fork56, Fork57a, Fork57b, Fork58, ForkFinal,
  ForkFinal2, Fork59, Fork.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
Modifications (c) 2026 PandaWill, also under Apache-2.0.
-/
import OverfullExplicit.Vendor.Toolkit

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

-- ===== source: jt-overfull-critical-graphs/Overfull/ForkBasic.lean =====

/-!
# Forks

A fork (Cao–Chen 2020, Definition 1; CCJS §2) on `a b u s₁ s₂ t₁ t₂` for a colouring `φ` of
`G − ab`: `φ(bu) = α ∈ φ̄(a)`, `φ(usᵢ) = βᵢ ∈ A`, `φ(sᵢtᵢ) = γᵢ ∈ A ∩ φ̄(t_{3−i})`, where
`A = φ̄(a) ∪ φ̄(b)`. This file sets up the definitions, the `1 ↔ 2` symmetry and the two kinds of
Kempe swaps that keep a fork.
-/

namespace Overfull

open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Seven distinct vertices. -/
structure Distinct7 (a b u s₁ s₂ t₁ t₂ : V) : Prop where
  ab : a ≠ b
  au : a ≠ u
  as₁ : a ≠ s₁
  as₂ : a ≠ s₂
  at₁ : a ≠ t₁
  at₂ : a ≠ t₂
  bu : b ≠ u
  bs₁ : b ≠ s₁
  bs₂ : b ≠ s₂
  bt₁ : b ≠ t₁
  bt₂ : b ≠ t₂
  us₁ : u ≠ s₁
  us₂ : u ≠ s₂
  ut₁ : u ≠ t₁
  ut₂ : u ≠ t₂
  s₁s₂ : s₁ ≠ s₂
  s₁t₁ : s₁ ≠ t₁
  s₁t₂ : s₁ ≠ t₂
  s₂t₁ : s₂ ≠ t₁
  s₂t₂ : s₂ ≠ t₂
  t₁t₂ : t₁ ≠ t₂

theorem Distinct7.swap {a b u s₁ s₂ t₁ t₂ : V} (h : Distinct7 a b u s₁ s₂ t₁ t₂) :
    Distinct7 a b u s₂ s₁ t₂ t₁ :=
  ⟨h.ab, h.au, h.as₂, h.as₁, h.at₂, h.at₁, h.bu, h.bs₂, h.bs₁, h.bt₂, h.bt₁, h.us₂, h.us₁, h.ut₂,
    h.ut₁, h.s₁s₂.symm, h.s₂t₂, h.s₂t₁, h.s₁t₂, h.s₁t₁, h.t₁t₂.symm⟩

/-- A fork with colours `α = φ(bu)`, `βᵢ = φ(usᵢ)`, `γᵢ = φ(sᵢtᵢ)`. -/
structure IsFork {k : ℕ} (c : PEC G (Fin k)) (a b u s₁ s₂ t₁ t₂ : V)
    (α β₁ β₂ γ₁ γ₂ : Fin k) : Prop where
  cm : IsColMinus c a b
  cbu : c.col b u = some α
  cus₁ : c.col u s₁ = some β₁
  cus₂ : c.col u s₂ = some β₂
  cst₁ : c.col s₁ t₁ = some γ₁
  cst₂ : c.col s₂ t₂ = some γ₂
  αa : c.IsFree a α
  β₁A : InA c a b β₁
  β₂A : InA c a b β₂
  γ₁A : InA c a b γ₁
  γ₂A : InA c a b γ₂
  γ₁t₂ : c.IsFree t₂ γ₁
  γ₂t₁ : c.IsFree t₁ γ₂

/-- Rainbow fork: the five colours are distinct (the other inequalities are automatic). -/
def Rainbow {k : ℕ} (α β₁ β₂ γ₁ γ₂ : Fin k) : Prop :=
  γ₁ ≠ α ∧ γ₁ ≠ β₂ ∧ γ₂ ≠ α ∧ γ₂ ≠ β₁

/-- The hypothesis of the fork lemma, in the form used by the proof: for every colouring of
`G − ab`, `A ∩ φ̄(t₁) ∩ φ̄(t₂)` has at least three colours and each `A ∩ φ̄(tᵢ)` at least five. -/
def ForkHyp (G : SimpleGraph V) [DecidableRel G.Adj] (a b t₁ t₂ : V) : Prop :=
  ∀ c : PEC G (Fin G.maxDegree), IsColMinus c a b →
    (∀ x y, ∃ θ, θ ≠ x ∧ θ ≠ y ∧ InA c a b θ ∧ c.IsFree t₁ θ ∧ c.IsFree t₂ θ) ∧
    (∀ x y z w, ∃ θ, θ ≠ x ∧ θ ≠ y ∧ θ ≠ z ∧ θ ≠ w ∧ InA c a b θ ∧ c.IsFree t₁ θ) ∧
    (∀ x y z w, ∃ θ, θ ≠ x ∧ θ ≠ y ∧ θ ≠ z ∧ θ ≠ w ∧ InA c a b θ ∧ c.IsFree t₂ θ)

theorem ForkHyp.swap {a b t₁ t₂ : V} (h : ForkHyp G a b t₁ t₂) : ForkHyp G a b t₂ t₁ := by
  intro c hcm
  obtain ⟨h1, h2, h3⟩ := h c hcm
  refine ⟨fun x y => ?_, h3, h2⟩
  obtain ⟨θ, hx, hy, hA, h₁, h₂⟩ := h1 x y
  exact ⟨θ, hx, hy, hA, h₂, h₁⟩

namespace IsFork

variable {k : ℕ} {c : PEC G (Fin k)} {a b u s₁ s₂ t₁ t₂ : V} {α β₁ β₂ γ₁ γ₂ : Fin k}

theorem swap (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂) :
    IsFork c a b u s₂ s₁ t₂ t₁ α β₂ β₁ γ₂ γ₁ :=
  ⟨h.cm, h.cbu, h.cus₂, h.cus₁, h.cst₂, h.cst₁, h.αa, h.β₂A, h.β₁A, h.γ₂A, h.γ₁A, h.γ₂t₁, h.γ₁t₂⟩

theorem cub (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂) : c.col u b = some α := by
  rw [c.col_symm]; exact h.cbu

theorem cs₁u (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂) : c.col s₁ u = some β₁ := by
  rw [c.col_symm]; exact h.cus₁

theorem cs₂u (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂) : c.col s₂ u = some β₂ := by
  rw [c.col_symm]; exact h.cus₂

theorem ct₁s (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂) : c.col t₁ s₁ = some γ₁ := by
  rw [c.col_symm]; exact h.cst₁

theorem ct₂s (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂) : c.col t₂ s₂ = some γ₂ := by
  rw [c.col_symm]; exact h.cst₂

variable (hd : Distinct7 a b u s₁ s₂ t₁ t₂)
include hd

theorem αβ₁ (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂) : α ≠ β₁ := by
  rintro rfl
  exact hd.bs₁ (c.col_proper h.cub h.cus₁)

theorem αβ₂ (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂) : α ≠ β₂ := by
  rintro rfl
  exact hd.bs₂ (c.col_proper h.cub h.cus₂)

theorem β₁β₂ (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂) : β₁ ≠ β₂ := by
  rintro rfl
  exact hd.s₁s₂ (c.col_proper h.cus₁ h.cus₂)

theorem β₁γ₁ (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂) : β₁ ≠ γ₁ := by
  rintro rfl
  exact hd.ut₁ (c.col_proper h.cs₁u h.cst₁)

theorem β₂γ₂ (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂) : β₂ ≠ γ₂ := by
  rintro rfl
  exact hd.ut₂ (c.col_proper h.cs₂u h.cst₂)

end IsFork

theorem IsFork.γ₁γ₂ {k : ℕ} {c : PEC G (Fin k)} {a b u s₁ s₂ t₁ t₂ : V}
    {α β₁ β₂ γ₁ γ₂ : Fin k} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂) : γ₁ ≠ γ₂ := by
  rintro rfl
  exact h.γ₁t₂ s₂ h.ct₂s

theorem IsFork.not_free_t₁ {k : ℕ} {c : PEC G (Fin k)} {a b u s₁ s₂ t₁ t₂ : V}
    {α β₁ β₂ γ₁ γ₂ : Fin k} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂) : ¬ c.IsFree t₁ γ₁ :=
  fun ht => ht s₁ h.ct₁s

theorem IsFork.not_free_t₂ {k : ℕ} {c : PEC G (Fin k)} {a b u s₁ s₂ t₁ t₂ : V}
    {α β₁ β₂ γ₁ γ₂ : Fin k} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂) : ¬ c.IsFree t₂ γ₂ :=
  fun ht => ht s₂ h.ct₂s

/-! ### Edge colours under swaps -/

theorem kcol_keep {k : ℕ} (c : PEC G (Fin k)) {θ η : Fin k} {w x y : V} {ε : Fin k}
    (hxy : c.col x y = some ε) (h : (ε ≠ θ ∧ ε ≠ η) ∨ ¬ (c.kempeGraph θ η).Reachable w x) :
    (c.kempeSwap θ η w).col x y = some ε := by
  rcases h with ⟨h1, h2⟩ | h
  · exact kempeSwap_col_of_ne c θ η w x y hxy h1 h2
  · rw [kempeSwap_col, kempeSwapFun_of_not_reachable c θ η h y, hxy]

theorem kcol_flip₁ {k : ℕ} (c : PEC G (Fin k)) {θ η : Fin k} {w x y : V}
    (hxy : c.col x y = some θ) (h : (c.kempeGraph θ η).Reachable w x) :
    (c.kempeSwap θ η w).col x y = some η := by
  rw [kempeSwap_col, kempeSwapFun_of_reachable c θ η h y, hxy]
  simp

theorem kcol_flip₂ {k : ℕ} (c : PEC G (Fin k)) {θ η : Fin k} {w x y : V}
    (hxy : c.col x y = some η) (h : (c.kempeGraph θ η).Reachable w x) :
    (c.kempeSwap θ η w).col x y = some θ := by
  rw [kempeSwap_col, kempeSwapFun_of_reachable c θ η h y, hxy]
  simp

theorem ccol_keep {k : ℕ} (c : PEC G (Fin k)) {θ η : Fin k} {w x y : V} {ε : Fin k}
    (hxy : c.col x y = some ε) (h : (ε ≠ θ ∧ ε ≠ η) ∨ (c.kempeGraph θ η).Reachable w x) :
    (kempeSwapCompl c θ η w).col x y = some ε := by
  by_cases hr : (c.kempeGraph θ η).Reachable w x
  · rw [kempeSwapCompl_col_of_reachable c θ η hr, hxy]
  · rcases h with ⟨h1, h2⟩ | h
    · rw [kempeSwapCompl_col_of_not_reachable c θ η hr, hxy]
      simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
    · exact absurd h hr

theorem ccol_flip₂ {k : ℕ} (c : PEC G (Fin k)) {θ η : Fin k} {w x y : V}
    (hxy : c.col x y = some η) (h : ¬ (c.kempeGraph θ η).Reachable w x) :
    (kempeSwapCompl c θ η w).col x y = some θ := by
  rw [kempeSwapCompl_col_of_not_reachable c θ η h, hxy]
  simp

/-- Off the kept chain, after the complementary switch, `w` misses `ε` iff it missed the swapped
colour. Specialised forms. -/
theorem cfree_of_ne {k : ℕ} (c : PEC G (Fin k)) {θ η : Fin k} {w v : V} {ε : Fin k}
    (h1 : ε ≠ θ) (h2 : ε ≠ η) : (kempeSwapCompl c θ η w).IsFree v ε ↔ c.IsFree v ε := by
  by_cases hr : (c.kempeGraph θ η).Reachable w v
  · exact kempeSwapCompl_isFree_of_reachable c θ η hr ε
  · rw [kempeSwapCompl_isFree_of_not_reachable c θ η hr, Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem cfree_flip₁ {k : ℕ} (c : PEC G (Fin k)) {θ η : Fin k} {w v : V}
    (h : ¬ (c.kempeGraph θ η).Reachable w v) :
    (kempeSwapCompl c θ η w).IsFree v η ↔ c.IsFree v θ := by
  rw [kempeSwapCompl_isFree_of_not_reachable c θ η h, Equiv.swap_apply_right]

theorem cfree_flip₂ {k : ℕ} (c : PEC G (Fin k)) {θ η : Fin k} {w v : V}
    (h : ¬ (c.kempeGraph θ η).Reachable w v) :
    (kempeSwapCompl c θ η w).IsFree v θ ↔ c.IsFree v η := by
  rw [kempeSwapCompl_isFree_of_not_reachable c θ η h, Equiv.swap_apply_left]

theorem kfree_of_ne {k : ℕ} (c : PEC G (Fin k)) {θ η : Fin k} {w v : V} {ε : Fin k}
    (h1 : ε ≠ θ) (h2 : ε ≠ η) : (c.kempeSwap θ η w).IsFree v ε ↔ c.IsFree v ε :=
  kempeSwap_isFree_of_ne c θ η w v h1 h2

theorem kfree_flip₁ {k : ℕ} (c : PEC G (Fin k)) {θ η : Fin k} {w v : V}
    (h : (c.kempeGraph θ η).Reachable w v) :
    (c.kempeSwap θ η w).IsFree v η ↔ c.IsFree v θ := by
  rw [isFree_kempeSwap_of_reachable c θ η h, Equiv.swap_apply_right]

theorem kfree_flip₂ {k : ℕ} (c : PEC G (Fin k)) {θ η : Fin k} {w v : V}
    (h : (c.kempeGraph θ η).Reachable w v) :
    (c.kempeSwap θ η w).IsFree v θ ↔ c.IsFree v η := by
  rw [isFree_kempeSwap_of_reachable c θ η h, Equiv.swap_apply_left]

theorem kfree_off {k : ℕ} (c : PEC G (Fin k)) {θ η : Fin k} {w v : V}
    (h : ¬ (c.kempeGraph θ η).Reachable w v) (ε : Fin k) :
    (c.kempeSwap θ η w).IsFree v ε ↔ c.IsFree v ε :=
  isFree_kempeSwap_of_not_reachable c θ η h ε

/-! ### Swapping the `a`–`b` chain -/

section AB

variable (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {a b : V} (hcm : IsColMinus c a b)
  {θ η : Fin G.maxDegree} (hθ : c.IsFree a θ) (hη : c.IsFree b η)
include hG hcm hθ hη

theorem ksAB_link : (c.kempeGraph θ η).Reachable a b := (hcm.ab_facts hG).2 θ η hθ hη

theorem ksAB_free_b : (c.kempeSwap θ η a).IsFree b θ := by
  rw [kfree_flip₂ c (ksAB_link hG hcm hθ hη)]; exact hη

theorem ksAB_free_other {w : V} (hwa : w ≠ a) (hwb : w ≠ b) (ε : Fin G.maxDegree) :
    (c.kempeSwap θ η a).IsFree w ε ↔ c.IsFree w ε :=
  isFree_kempeSwap_of_linked c (ksAB_link hG hcm hθ hη) (Or.inl hθ) (Or.inr hη) hwa hwb
    hcm.adj.ne ε

theorem ksAB_inA (ε : Fin G.maxDegree) : InA (c.kempeSwap θ η a) a b ε ↔ InA c a b ε := by
  unfold InA
  have hl := ksAB_link hG hcm hθ hη
  rw [isFree_kempeSwap_of_reachable c θ η (Reachable.refl a),
    isFree_kempeSwap_of_reachable c θ η hl]
  by_cases h1 : ε = θ
  · subst h1
    rw [Equiv.swap_apply_left]
    exact ⟨fun _ => Or.inl hθ, fun _ => Or.inr hη⟩
  by_cases h2 : ε = η
  · subst h2
    rw [Equiv.swap_apply_right]
    exact ⟨fun _ => Or.inr hη, fun _ => Or.inl hθ⟩
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem ksAB_free_a_of_ne {ε : Fin G.maxDegree} (h1 : ε ≠ θ) (h2 : ε ≠ η) :
    (c.kempeSwap θ η a).IsFree a ε ↔ c.IsFree a ε := kfree_of_ne c h1 h2

/-- A vertex `w ∉ {a, b}` missing `θ` or `η` is not on the `a`–`b` chain, nor is anything on its
chain. -/
theorem ksAB_not_reach {w x : V} (hw : c.IsFree w θ ∨ c.IsFree w η) (hwa : w ≠ a) (hwb : w ≠ b)
    (hx : (c.kempeGraph θ η).Reachable w x) : ¬ (c.kempeGraph θ η).Reachable a x := fun r =>
  not_three_linked c hcm.adj.ne hwa.symm hwb.symm (Or.inl hθ) (Or.inr hη) hw
    (ksAB_link hG hcm hθ hη) (r.trans hx.symm)

end AB

/-- A delta-colour: in `A ∩ φ̄(t₁) ∩ φ̄(t₂)` and different from `α, β₁, β₂`. -/
def IsDelta {k : ℕ} (c : PEC G (Fin k)) (a b t₁ t₂ : V) (α β₁ β₂ δ : Fin k) : Prop :=
  InA c a b δ ∧ c.IsFree t₁ δ ∧ c.IsFree t₂ δ ∧ δ ≠ α ∧ δ ≠ β₁ ∧ δ ≠ β₂

/-- Swapping an `F`-avoiding `a`–`b` chain keeps the fork with the same colours. -/
theorem IsFork.of_swapAB (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)}
    {a b u s₁ s₂ t₁ t₂ : V} (hd : Distinct7 a b u s₁ s₂ t₁ t₂)
    {α β₁ β₂ γ₁ γ₂ : Fin G.maxDegree} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂)
    {θ η : Fin G.maxDegree} (hθ : c.IsFree a θ) (hη : c.IsFree b η) (hαθ : α ≠ θ)
    (hbu : (c.kempeSwap θ η a).col b u = some α) (hus₁ : (c.kempeSwap θ η a).col u s₁ = some β₁)
    (hus₂ : (c.kempeSwap θ η a).col u s₂ = some β₂)
    (hst₁ : (c.kempeSwap θ η a).col s₁ t₁ = some γ₁)
    (hst₂ : (c.kempeSwap θ η a).col s₂ t₂ = some γ₂) :
    IsFork (c.kempeSwap θ η a) a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂ := by
  have hαη : α ≠ η := fun e => (h.cm.ab_facts hG).1 α h.αa (e ▸ hη)
  exact ⟨h.cm.kempeSwap θ η a, hbu, hus₁, hus₂, hst₁, hst₂,
    (ksAB_free_a_of_ne hG h.cm hθ hη hαθ hαη).2 h.αa, (ksAB_inA hG h.cm hθ hη β₁).2 h.β₁A,
    (ksAB_inA hG h.cm hθ hη β₂).2 h.β₂A, (ksAB_inA hG h.cm hθ hη γ₁).2 h.γ₁A,
    (ksAB_inA hG h.cm hθ hη γ₂).2 h.γ₂A,
    (ksAB_free_other hG h.cm hθ hη hd.at₂.symm hd.bt₂.symm γ₁).2 h.γ₁t₂,
    (ksAB_free_other hG h.cm hθ hη hd.at₁.symm hd.bt₁.symm γ₂).2 h.γ₂t₁⟩

/-- The delta property survives swapping an `a`–`b` chain. -/
theorem IsDelta.of_swapAB (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)}
    {a b t₁ t₂ : V} (hcm : IsColMinus c a b) (hat₁ : a ≠ t₁) (hat₂ : a ≠ t₂) (hbt₁ : b ≠ t₁)
    (hbt₂ : b ≠ t₂) {α β₁ β₂ δ : Fin G.maxDegree} (hδ : IsDelta c a b t₁ t₂ α β₁ β₂ δ)
    {θ η : Fin G.maxDegree} (hθ : c.IsFree a θ) (hη : c.IsFree b η) :
    IsDelta (c.kempeSwap θ η a) a b t₁ t₂ α β₁ β₂ δ := by
  obtain ⟨hA, h₁, h₂, h3, h4, h5⟩ := hδ
  exact ⟨(ksAB_inA hG hcm hθ hη δ).2 hA,
    (ksAB_free_other hG hcm hθ hη hat₁.symm hbt₁.symm δ).2 h₁,
    (ksAB_free_other hG hcm hθ hη hat₂.symm hbt₂.symm δ).2 h₂, h3, h4, h5⟩

end Overfull

-- ===== source: jt-overfull-critical-graphs/Overfull/Fork56a.lean =====

/-!
# Fork lemma, Claim 5.6: Cases 1 and 3 (`γ₁ = α`)

Cao–Chen (2020), proof of Claim 5.6, items (a1)–(a5). The hypothesis `hX` is what the earlier
cases provide: a fork with the same `α, β₁, β₂, γ₂` and `γ₁ = δ ∉ {α, β₁, β₂}` is impossible
(rainbow in Case 1, Case 2 with the indices exchanged in Case 3).
-/

namespace Overfull

open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {a b u s₁ s₂ t₁ t₂ : V} {α β₁ β₂ γ₂ : Fin G.maxDegree}

/-- (a1): a delta-colour is missing at `a`. -/
theorem case13_a1 (hG : IsClassTwo G) (hd : Distinct7 a b u s₁ s₂ t₁ t₂)
    (hX : ∀ (c' : PEC G (Fin G.maxDegree)) (δ' : Fin G.maxDegree),
      IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ δ' γ₂ → δ' ≠ α → δ' ≠ β₁ → δ' ≠ β₂ → False)
    {c : PEC G (Fin G.maxDegree)} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ α γ₂)
    {δ : Fin G.maxDegree} (hδA : InA c a b δ) (hδ₁ : c.IsFree t₁ δ) (hδ₂ : c.IsFree t₂ δ)
    (hδα : δ ≠ α) (hδβ₁ : δ ≠ β₁) (hδβ₂ : δ ≠ β₂) : c.IsFree a δ := by
  by_contra hδa
  have hδb : c.IsFree b δ := hδA.resolve_left hδa
  have hlink := ksAB_link hG h.cm h.αa hδb
  have hbr : ¬ (c.kempeGraph α δ).Reachable t₁ b := fun r =>
    ksAB_not_reach hG h.cm h.αa hδb (Or.inr hδ₁) hd.at₁.symm hd.bt₁.symm r hlink
  have hγ₂α : γ₂ ≠ α := h.γ₁γ₂.symm
  have hγ₂δ : γ₂ ≠ δ := fun e => h.not_free_t₂ (e ▸ hδ₂)
  have ht₂ : ¬ (c.kempeGraph α δ).Reachable t₁ t₂ := fun r =>
    hd.t₁t₂ (eq_of_reachable_of_free_both c h.γ₁t₂ hδ₂ r.symm)
  have hkeep := fun (z : V) (hz : z = a ∨ z = b) =>
    kempeSwap_keeps_ab hG h.cm (Or.inl h.αa) hδA (Or.inr hδ₁) hd.at₁.symm hd.bt₁.symm hz
  have hA := inA_kempeSwap_keeps hG h.cm (Or.inl h.αa) hδA (Or.inr hδ₁) hd.at₁.symm hd.bt₁.symm
  refine hX (c.kempeSwap α δ t₁) δ ⟨h.cm.kempeSwap α δ t₁, kcol_keep c h.cbu (Or.inr hbr),
    kcol_keep c h.cus₁ (Or.inl ⟨(h.αβ₁ hd).symm, hδβ₁.symm⟩),
    kcol_keep c h.cus₂ (Or.inl ⟨(h.αβ₂ hd).symm, hδβ₂.symm⟩), ?_,
    kcol_keep c h.cst₂ (Or.inl ⟨hγ₂α, hγ₂δ⟩), (hkeep a (Or.inl rfl) α).2 h.αa, (hA β₁).2 h.β₁A,
    (hA β₂).2 h.β₂A, (hA δ).2 hδA, (hA γ₂).2 h.γ₂A, (kfree_off c ht₂ δ).2 hδ₂,
    (kfree_of_ne c hγ₂α hγ₂δ).2 h.γ₂t₁⟩ hδα hδβ₁ hδβ₂
  rw [PEC.col_symm]
  exact kcol_flip₁ c h.ct₁s (Reachable.refl t₁)

/-- (a2): for `η ∈ φ̄(b)`, the chain `P_a(δ, η)` passes along `us₁` or `us₂`. -/
theorem case13_a2 (hG : IsClassTwo G) (hd : Distinct7 a b u s₁ s₂ t₁ t₂)
    (hX : ∀ (c' : PEC G (Fin G.maxDegree)) (δ' : Fin G.maxDegree),
      IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ δ' γ₂ → δ' ≠ α → δ' ≠ β₁ → δ' ≠ β₂ → False)
    {c : PEC G (Fin G.maxDegree)} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ α γ₂)
    {δ : Fin G.maxDegree} (hδA : InA c a b δ) (hδ₁ : c.IsFree t₁ δ) (hδ₂ : c.IsFree t₂ δ)
    (hδα : δ ≠ α) (hδβ₁ : δ ≠ β₁) (hδβ₂ : δ ≠ β₂) {η : Fin G.maxDegree} (hηb : c.IsFree b η)
    (h₁ : η ≠ β₁ ∨ ¬ (c.kempeGraph δ η).Reachable a s₁)
    (h₂ : η ≠ β₂ ∨ ¬ (c.kempeGraph δ η).Reachable a s₂) : False := by
  have hδa := case13_a1 hG hd hX h hδA hδ₁ hδ₂ hδα hδβ₁ hδβ₂
  obtain ⟨hdis, -⟩ := h.cm.ab_facts hG
  have hαη : α ≠ η := fun e => hdis α h.αa (e ▸ hηb)
  have hαδ : α ≠ δ := hδα.symm
  have hnr₂ : ¬ (c.kempeGraph δ η).Reachable a t₂ :=
    ksAB_not_reach hG h.cm hδa hηb (Or.inl hδ₂) hd.at₂.symm hd.bt₂.symm (Reachable.refl t₂)
  have hfork : IsFork (c.kempeSwap δ η a) a b u s₁ s₂ t₁ t₂ α β₁ β₂ α γ₂ := by
    refine ⟨h.cm.kempeSwap δ η a, kcol_keep c h.cbu (Or.inl ⟨hαδ, hαη⟩), ?_, ?_,
      kcol_keep c h.cst₁ (Or.inl ⟨hαδ, hαη⟩), ?_,
      (ksAB_free_a_of_ne hG h.cm hδa hηb hαδ hαη).2 h.αa, (ksAB_inA hG h.cm hδa hηb β₁).2 h.β₁A,
      (ksAB_inA hG h.cm hδa hηb β₂).2 h.β₂A, (ksAB_inA hG h.cm hδa hηb α).2 h.γ₁A,
      (ksAB_inA hG h.cm hδa hηb γ₂).2 h.γ₂A,
      (ksAB_free_other hG h.cm hδa hηb hd.at₂.symm hd.bt₂.symm α).2 h.γ₁t₂,
      (ksAB_free_other hG h.cm hδa hηb hd.at₁.symm hd.bt₁.symm γ₂).2 h.γ₂t₁⟩
    · rw [PEC.col_symm]
      exact kcol_keep c h.cs₁u (h₁.elim (fun hne => Or.inl ⟨hδβ₁.symm, hne.symm⟩) Or.inr)
    · rw [PEC.col_symm]
      exact kcol_keep c h.cs₂u (h₂.elim (fun hne => Or.inl ⟨hδβ₂.symm, hne.symm⟩) Or.inr)
    · rw [PEC.col_symm]
      exact kcol_keep c h.ct₂s (Or.inr hnr₂)
  have hδa' := case13_a1 hG hd hX hfork ((ksAB_inA hG h.cm hδa hηb δ).2 hδA)
    ((ksAB_free_other hG h.cm hδa hηb hd.at₁.symm hd.bt₁.symm δ).2 hδ₁)
    ((ksAB_free_other hG h.cm hδa hηb hd.at₂.symm hd.bt₂.symm δ).2 hδ₂) hδα hδβ₁ hδβ₂
  exact (hfork.cm.ab_facts hG).1 δ hδa' (ksAB_free_b hG h.cm hδa hηb)

/-- (a3): `β₁` is not missing at both `b` and `t₁`. -/
theorem case13_a3 (hd : Distinct7 a b u s₁ s₂ t₁ t₂) (hG : IsClassTwo G)
    {c : PEC G (Fin G.maxDegree)} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ α γ₂)
    (hb : c.IsFree b β₁) (ht : c.IsFree t₁ β₁) : False := by
  have hl := ksAB_link hG h.cm h.αa hb
  have r1 := reachable_of_col hl (Or.inl h.cbu)
  have r2 := reachable_of_col r1 (Or.inr h.cus₁)
  have r3 := reachable_of_col r2 (Or.inl h.cst₁)
  exact not_three_linked c h.cm.adj.ne hd.at₁ hd.bt₁ (Or.inl h.αa) (Or.inr hb) (Or.inr ht) hl r3

/-- (a4): `β₁ ∈ φ̄(b) ∖ φ̄(t₁)` with `P_a(δ, β₁)` through `s₁` is impossible. -/
theorem case13_a4 (hG : IsClassTwo G) (hd : Distinct7 a b u s₁ s₂ t₁ t₂)
    (hX : ∀ (c' : PEC G (Fin G.maxDegree)) (δ' : Fin G.maxDegree),
      IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ δ' γ₂ → δ' ≠ α → δ' ≠ β₁ → δ' ≠ β₂ → False)
    {c : PEC G (Fin G.maxDegree)} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ α γ₂)
    {δ : Fin G.maxDegree} (hδA : InA c a b δ) (hδ₁ : c.IsFree t₁ δ) (hδ₂ : c.IsFree t₂ δ)
    (hδα : δ ≠ α) (hδβ₁ : δ ≠ β₁) (hδβ₂ : δ ≠ β₂) (hb : c.IsFree b β₁) (ht : ¬ c.IsFree t₁ β₁)
    (hpass : (c.kempeGraph δ β₁).Reachable a s₁) : False := by
  have hδa := case13_a1 hG hd hX h hδA hδ₁ hδ₂ hδα hδβ₁ hδβ₂
  have hs₁ : ¬ (c.kempeGraph δ β₁).Reachable t₁ s₁ := fun r =>
    ksAB_not_reach hG h.cm hδa hb (Or.inl hδ₁) hd.at₁.symm hd.bt₁.symm r hpass
  have hγ₂β₁ : γ₂ ≠ β₁ := fun e => ht (e ▸ h.γ₂t₁)
  have hγ₂δ : γ₂ ≠ δ := fun e => h.not_free_t₂ (e ▸ hδ₂)
  have hαδ : α ≠ δ := hδα.symm
  have hαβ₁ : α ≠ β₁ := h.αβ₁ hd
  have hkeep := fun (z : V) (hz : z = a ∨ z = b) =>
    kempeSwap_keeps_ab hG h.cm hδA (Or.inr hb) (Or.inl hδ₁) hd.at₁.symm hd.bt₁.symm hz
  have hA := inA_kempeSwap_keeps hG h.cm hδA (Or.inr hb) (Or.inl hδ₁) hd.at₁.symm hd.bt₁.symm
  have hfork : IsFork (c.kempeSwap δ β₁ t₁) a b u s₁ s₂ t₁ t₂ α β₁ β₂ α γ₂ := by
    refine ⟨h.cm.kempeSwap δ β₁ t₁, kcol_keep c h.cbu (Or.inl ⟨hαδ, hαβ₁⟩), ?_,
      kcol_keep c h.cus₂ (Or.inl ⟨hδβ₂.symm, (h.β₁β₂ hd).symm⟩),
      kcol_keep c h.cst₁ (Or.inl ⟨hαδ, hαβ₁⟩), kcol_keep c h.cst₂ (Or.inl ⟨hγ₂δ, hγ₂β₁⟩),
      (hkeep a (Or.inl rfl) α).2 h.αa, (hA β₁).2 h.β₁A, (hA β₂).2 h.β₂A, (hA α).2 h.γ₁A,
      (hA γ₂).2 h.γ₂A, (kfree_of_ne c hαδ hαβ₁).2 h.γ₁t₂, (kfree_of_ne c hγ₂δ hγ₂β₁).2 h.γ₂t₁⟩
    rw [PEC.col_symm]
    exact kcol_keep c h.cs₁u (Or.inr hs₁)
  exact case13_a3 hd hG hfork ((hkeep b (Or.inr rfl) β₁).2 hb)
    ((kfree_flip₁ c (Reachable.refl t₁)).2 hδ₁)

/-- **Claim 5.6, Cases 1 and 3.** A fork with `γ₁ = α` is impossible, given `hX`. -/
theorem case13 (hG : IsClassTwo G) (hd : Distinct7 a b u s₁ s₂ t₁ t₂)
    (hH : ForkHyp G a b t₁ t₂)
    (hX : ∀ (c' : PEC G (Fin G.maxDegree)) (δ' : Fin G.maxDegree),
      IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ δ' γ₂ → δ' ≠ α → δ' ≠ β₁ → δ' ≠ β₂ → False)
    {c : PEC G (Fin G.maxDegree)} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ α γ₂) : False := by
  -- a delta-colour for any such fork
  have hdelta : ∀ {c' : PEC G (Fin G.maxDegree)},
      IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ α γ₂ → ∃ δ, InA c' a b δ ∧ c'.IsFree t₁ δ ∧
        c'.IsFree t₂ δ ∧ δ ≠ α ∧ δ ≠ β₁ ∧ δ ≠ β₂ := by
    intro c' h'
    obtain ⟨δ, h1, h2, hA, ht₁, ht₂⟩ := (hH c' h'.cm).1 β₁ β₂
    exact ⟨δ, hA, ht₁, ht₂, fun e => h'.not_free_t₁ (e ▸ ht₁), h1, h2⟩
  obtain ⟨δ, hδA, hδ₁, hδ₂, hδα, hδβ₁, hδβ₂⟩ := hdelta h
  have hδa := case13_a1 hG hd hX h hδA hδ₁ hδ₂ hδα hδβ₁ hδβ₂
  have hβ₁₂ := h.β₁β₂ hd
  -- every colour missing at `b` is `β₂`
  have hall : ∀ η, c.IsFree b η → η = β₂ := by
    intro η hη
    by_contra hne
    by_cases h1 : η = β₁
    · subst h1
      by_cases hp : (c.kempeGraph δ η).Reachable a s₁
      · by_cases ht : c.IsFree t₁ η
        · exact case13_a3 hd hG h hη ht
        · exact case13_a4 hG hd hX h hδA hδ₁ hδ₂ hδα hδβ₁ hδβ₂ hη ht hp
      · exact case13_a2 hG hd hX h hδA hδ₁ hδ₂ hδα hδβ₁ hδβ₂ hη (Or.inr hp) (Or.inl hne)
    · exact case13_a2 hG hd hX h hδA hδ₁ hδ₂ hδα hδβ₁ hδβ₂ hη (Or.inl h1) (Or.inl hne)
  obtain ⟨η, hη⟩ := h.cm.exists_free_right
  have hβ₂b : c.IsFree b β₂ := hall η hη ▸ hη
  have hpass₂ : (c.kempeGraph δ β₂).Reachable a s₂ := by
    by_contra hp
    exact case13_a2 hG hd hX h hδA hδ₁ hδ₂ hδα hδβ₁ hδβ₂ hβ₂b (Or.inl hβ₁₂.symm) (Or.inr hp)
  have hγ₂a : c.IsFree a γ₂ :=
    h.γ₂A.resolve_right fun hb => (h.β₂γ₂ hd) (hall γ₂ hb).symm
  -- switch `δ, β₂` on all chains except `P_a(δ, β₂)`
  have hl := ksAB_link hG h.cm hδa hβ₂b
  have hnr : ∀ {w}, (c.IsFree w δ ∨ c.IsFree w β₂) → w ≠ a → w ≠ b →
      ¬ (c.kempeGraph δ β₂).Reachable a w := fun hw hwa hwb =>
    ksAB_not_reach hG h.cm hδa hβ₂b hw hwa hwb (Reachable.refl _)
  have hta := fun ε => kempeSwapCompl_isFree_of_reachable c δ β₂ (Reachable.refl a) ε
  have htb := fun ε => kempeSwapCompl_isFree_of_reachable c δ β₂ hl ε
  have hA' : ∀ ε, InA (kempeSwapCompl c δ β₂ a) a b ε ↔ InA c a b ε := by
    intro ε; unfold InA; rw [hta, htb]
  have hαδ : α ≠ δ := hδα.symm
  have hαβ₂ : α ≠ β₂ := h.αβ₂ hd
  have hγ₂δ : γ₂ ≠ δ := fun e => h.not_free_t₂ (e ▸ hδ₂)
  have hγ₂β₂ : γ₂ ≠ β₂ := (h.β₂γ₂ hd).symm
  have hγ₂α : γ₂ ≠ α := h.γ₁γ₂.symm
  set c' := kempeSwapCompl c δ β₂ a with hc'
  have hβ₂t₁ : c'.IsFree t₁ β₂ := (cfree_flip₁ c (hnr (Or.inl hδ₁) hd.at₁.symm hd.bt₁.symm)).2 hδ₁
  have hβ₂t₂ : c'.IsFree t₂ β₂ := (cfree_flip₁ c (hnr (Or.inl hδ₂) hd.at₂.symm hd.bt₂.symm)).2 hδ₂
  have hf' : IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ α γ₂ := by
    refine ⟨h.cm.kempeSwapCompl δ β₂ a, ccol_keep c h.cbu (Or.inl ⟨hαδ, hαβ₂⟩),
      ccol_keep c h.cus₁ (Or.inl ⟨hδβ₁.symm, hβ₁₂⟩), ?_, ccol_keep c h.cst₁ (Or.inl ⟨hαδ, hαβ₂⟩),
      ccol_keep c h.cst₂ (Or.inl ⟨hγ₂δ, hγ₂β₂⟩), (hta α).2 h.αa, (hA' β₁).2 h.β₁A,
      (hA' β₂).2 h.β₂A, (hA' α).2 h.γ₁A, (hA' γ₂).2 h.γ₂A, (cfree_of_ne c hαδ hαβ₂).2 h.γ₁t₂,
      (cfree_of_ne c hγ₂δ hγ₂β₂).2 h.γ₂t₁⟩
    rw [PEC.col_symm]
    exact ccol_keep c h.cs₂u (Or.inr hpass₂)
  -- swap the F-avoiding chain `P_a(γ₂, β₂)`
  have hγ₂a' : c'.IsFree a γ₂ := (hta γ₂).2 hγ₂a
  have hβ₂b' : c'.IsFree b β₂ := (htb β₂).2 hβ₂b
  have hs₂r : (c'.kempeGraph γ₂ β₂).Reachable t₂ s₂ :=
    (kempeGraph_adj_of_col (Or.inl hf'.ct₂s)).reachable
  have hur : (c'.kempeGraph γ₂ β₂).Reachable t₂ u := reachable_of_col hs₂r (Or.inr hf'.cs₂u)
  have hnu : ¬ (c'.kempeGraph γ₂ β₂).Reachable a u :=
    ksAB_not_reach hG hf'.cm hγ₂a' hβ₂b' (Or.inr hβ₂t₂) hd.at₂.symm hd.bt₂.symm hur
  have hns₂ : ¬ (c'.kempeGraph γ₂ β₂).Reachable a s₂ :=
    ksAB_not_reach hG hf'.cm hγ₂a' hβ₂b' (Or.inr hβ₂t₂) hd.at₂.symm hd.bt₂.symm hs₂r
  have hf'' : IsFork (c'.kempeSwap γ₂ β₂ a) a b u s₁ s₂ t₁ t₂ α β₁ β₂ α γ₂ := by
    refine ⟨hf'.cm.kempeSwap γ₂ β₂ a, ?_, kcol_keep c' hf'.cus₁ (Or.inr hnu),
      kcol_keep c' hf'.cus₂ (Or.inr hnu), kcol_keep c' hf'.cst₁ (Or.inl ⟨hγ₂α.symm, hαβ₂⟩),
      kcol_keep c' hf'.cst₂ (Or.inr hns₂),
      (ksAB_free_a_of_ne hG hf'.cm hγ₂a' hβ₂b' hγ₂α.symm hαβ₂).2 hf'.αa,
      (ksAB_inA hG hf'.cm hγ₂a' hβ₂b' β₁).2 hf'.β₁A, (ksAB_inA hG hf'.cm hγ₂a' hβ₂b' β₂).2 hf'.β₂A,
      (ksAB_inA hG hf'.cm hγ₂a' hβ₂b' α).2 hf'.γ₁A, (ksAB_inA hG hf'.cm hγ₂a' hβ₂b' γ₂).2 hf'.γ₂A,
      (ksAB_free_other hG hf'.cm hγ₂a' hβ₂b' hd.at₂.symm hd.bt₂.symm α).2 hf'.γ₁t₂,
      (ksAB_free_other hG hf'.cm hγ₂a' hβ₂b' hd.at₁.symm hd.bt₁.symm γ₂).2 hf'.γ₂t₁⟩
    rw [PEC.col_symm]
    exact kcol_keep c' hf'.cub (Or.inr hnu)
  have hγ₂b'' : (c'.kempeSwap γ₂ β₂ a).IsFree b γ₂ := ksAB_free_b hG hf'.cm hγ₂a' hβ₂b'
  by_cases hγ₂β₁ : γ₂ = β₁
  · subst hγ₂β₁
    exact case13_a3 hd hG hf'' hγ₂b'' hf''.γ₂t₁
  · obtain ⟨δ'', hA'', h₁'', h₂'', hα'', hβ₁'', hβ₂''⟩ := hdelta hf''
    exact case13_a2 hG hd hX hf'' hA'' h₁'' h₂'' hα'' hβ₁'' hβ₂'' hγ₂b'' (Or.inl hγ₂β₁)
      (Or.inl hγ₂β₂)

end Overfull

-- ===== source: jt-overfull-critical-graphs/Overfull/Fork56b.lean =====

/-!
# Fork lemma, Claim 5.6: Cases 2 and 4 (`γ₁ = β₂`)

Cao–Chen (2020), proof of Claim 5.6, items (b1)–(b7). Hypotheses provided by the earlier cases:
`hY` (a fork with `γ₁ = δ' ∉ {α, β₁, β₂}` and the same other colours is impossible), `hZ` (a fork
with `γ₁ = α` and the same other colours is impossible), and, in Case 4 only, `hW` (Case 2 for
`γ₂ = δ'`).
-/

namespace Overfull

open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {a b u s₁ s₂ t₁ t₂ : V} {α β₁ β₂ γ₂ : Fin G.maxDegree}

/-- (b1): the `(δ, β₂)`-chain of `t₁` passes along `us₂`. -/
theorem case24_b1 (hG : IsClassTwo G) (hd : Distinct7 a b u s₁ s₂ t₁ t₂)
    (hY : ∀ (c' : PEC G (Fin G.maxDegree)) (δ' : Fin G.maxDegree),
      IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ δ' γ₂ → δ' ≠ α → δ' ≠ β₁ → δ' ≠ β₂ → False)
    {c : PEC G (Fin G.maxDegree)} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ β₂ γ₂)
    {δ : Fin G.maxDegree} (hδ : IsDelta c a b t₁ t₂ α β₁ β₂ δ) :
    (c.kempeGraph δ β₂).Reachable t₁ s₂ := by
  obtain ⟨hδA, hδ₁, hδ₂, hδα, hδβ₁, hδβ₂⟩ := hδ
  by_contra hn
  have hnu : ¬ (c.kempeGraph δ β₂).Reachable t₁ u := fun r =>
    hn (reachable_of_col r (Or.inr h.cus₂))
  have hγ₂δ : γ₂ ≠ δ := fun e => h.not_free_t₂ (e ▸ hδ₂)
  have hγ₂β₂ : γ₂ ≠ β₂ := (h.β₂γ₂ hd).symm
  have ht₂ : ¬ (c.kempeGraph δ β₂).Reachable t₁ t₂ := fun r =>
    hd.t₁t₂ (eq_of_reachable_of_free_both c hδ₂ h.γ₁t₂ r.symm)
  have hkeep := fun (z : V) (hz : z = a ∨ z = b) =>
    kempeSwap_keeps_ab hG h.cm hδA h.β₂A (Or.inl hδ₁) hd.at₁.symm hd.bt₁.symm hz
  have hA := inA_kempeSwap_keeps hG h.cm hδA h.β₂A (Or.inl hδ₁) hd.at₁.symm hd.bt₁.symm
  refine hY (c.kempeSwap δ β₂ t₁) δ ⟨h.cm.kempeSwap δ β₂ t₁,
    kcol_keep c h.cbu (Or.inl ⟨hδα.symm, h.αβ₂ hd⟩),
    kcol_keep c h.cus₁ (Or.inl ⟨hδβ₁.symm, h.β₁β₂ hd⟩), kcol_keep c h.cus₂ (Or.inr hnu), ?_,
    kcol_keep c h.cst₂ (Or.inl ⟨hγ₂δ, hγ₂β₂⟩), (hkeep a (Or.inl rfl) α).2 h.αa, (hA β₁).2 h.β₁A,
    (hA β₂).2 h.β₂A, (hA δ).2 hδA, (hA γ₂).2 h.γ₂A, (kfree_off c ht₂ δ).2 hδ₂,
    (kfree_of_ne c hγ₂δ hγ₂β₂).2 h.γ₂t₁⟩ hδα hδβ₁ hδβ₂
  rw [PEC.col_symm]
  exact kcol_flip₂ c h.ct₁s (Reachable.refl t₁)

/-- (b2): `β₂ ∈ φ̄(b)` and `α ∈ φ̄(t₁) ∩ φ̄(t₂)` is impossible. -/
theorem case24_b2 (hG : IsClassTwo G) (hd : Distinct7 a b u s₁ s₂ t₁ t₂)
    (hZ : ∀ c' : PEC G (Fin G.maxDegree), IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ α γ₂ → False)
    {c : PEC G (Fin G.maxDegree)} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ β₂ γ₂)
    (hγ₂α : γ₂ ≠ α) (hβ₂b : c.IsFree b β₂) (hα₁ : c.IsFree t₁ α) (hα₂ : c.IsFree t₂ α) :
    False := by
  have hl := ksAB_link hG h.cm h.αa hβ₂b
  have hub := reachable_of_col hl (Or.inl h.cbu)
  have hnu : ¬ (c.kempeGraph α β₂).Reachable t₁ u := fun r =>
    ksAB_not_reach hG h.cm h.αa hβ₂b (Or.inl hα₁) hd.at₁.symm hd.bt₁.symm r hub
  have ht₂ : ¬ (c.kempeGraph α β₂).Reachable t₁ t₂ := fun r =>
    hd.t₁t₂ (eq_of_reachable_of_free_both c hα₂ h.γ₁t₂ r.symm)
  have hγ₂β₂ : γ₂ ≠ β₂ := (h.β₂γ₂ hd).symm
  have hkeep := fun (z : V) (hz : z = a ∨ z = b) =>
    kempeSwap_keeps_ab hG h.cm (Or.inl h.αa) h.β₂A (Or.inl hα₁) hd.at₁.symm hd.bt₁.symm hz
  have hA := inA_kempeSwap_keeps hG h.cm (Or.inl h.αa) h.β₂A (Or.inl hα₁) hd.at₁.symm
    hd.bt₁.symm
  refine hZ (c.kempeSwap α β₂ t₁) ⟨h.cm.kempeSwap α β₂ t₁, ?_,
    kcol_keep c h.cus₁ (Or.inl ⟨(h.αβ₁ hd).symm, h.β₁β₂ hd⟩), kcol_keep c h.cus₂ (Or.inr hnu), ?_,
    kcol_keep c h.cst₂ (Or.inl ⟨hγ₂α, hγ₂β₂⟩), (hkeep a (Or.inl rfl) α).2 h.αa, (hA β₁).2 h.β₁A,
    (hA β₂).2 h.β₂A, (hA α).2 (Or.inl h.αa), (hA γ₂).2 h.γ₂A, (kfree_off c ht₂ α).2 hα₂,
    (kfree_of_ne c hγ₂α hγ₂β₂).2 h.γ₂t₁⟩
  · rw [PEC.col_symm]
    exact kcol_keep c h.cub (Or.inr hnu)
  · rw [PEC.col_symm]
    exact kcol_flip₂ c h.ct₁s (Reachable.refl t₁)

/-- (b3): `δ ∈ φ̄(b)` and `α ∈ φ̄(t₁) ∩ φ̄(t₂)` is impossible. -/
theorem case24_b3 (hG : IsClassTwo G) (hd : Distinct7 a b u s₁ s₂ t₁ t₂)
    (hY : ∀ (c' : PEC G (Fin G.maxDegree)) (δ' : Fin G.maxDegree),
      IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ δ' γ₂ → δ' ≠ α → δ' ≠ β₁ → δ' ≠ β₂ → False)
    (hZ : ∀ c' : PEC G (Fin G.maxDegree), IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ α γ₂ → False)
    {c : PEC G (Fin G.maxDegree)} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ β₂ γ₂)
    (hγ₂α : γ₂ ≠ α) {δ : Fin G.maxDegree} (hδ : IsDelta c a b t₁ t₂ α β₁ β₂ δ)
    (hδb : c.IsFree b δ) (hα₁ : c.IsFree t₁ α) (hα₂ : c.IsFree t₂ α) : False := by
  by_cases hβ₂b : c.IsFree b β₂
  · exact case24_b2 hG hd hZ h hγ₂α hβ₂b hα₁ hα₂
  have hβ₂a : c.IsFree a β₂ := h.β₂A.resolve_right hβ₂b
  have hb1 := case24_b1 hG hd hY h hδ
  obtain ⟨hδA, hδ₁, hδ₂, hδα, hδβ₁, hδβ₂⟩ := hδ
  rw [kempeGraph_comm] at hb1
  have hus : (c.kempeGraph β₂ δ).Reachable t₁ u := reachable_of_col hb1 (Or.inl h.cs₂u)
  have hnr : ∀ {x}, (c.kempeGraph β₂ δ).Reachable t₁ x → ¬ (c.kempeGraph β₂ δ).Reachable a x :=
    fun hx => ksAB_not_reach hG h.cm hβ₂a hδb (Or.inr hδ₁) hd.at₁.symm hd.bt₁.symm hx
  have hγ₂δ : γ₂ ≠ δ := fun e => h.not_free_t₂ (e ▸ hδ₂)
  have hf := h.of_swapAB hG hd hβ₂a hδb (h.αβ₂ hd)
    (kcol_keep c h.cbu (Or.inl ⟨h.αβ₂ hd, hδα.symm⟩))
    (kcol_keep c h.cus₁ (Or.inl ⟨h.β₁β₂ hd, hδβ₁.symm⟩)) (kcol_keep c h.cus₂ (Or.inr (hnr hus)))
    (by rw [PEC.col_symm]; exact kcol_keep c h.ct₁s (Or.inr (hnr (Reachable.refl t₁))))
    (kcol_keep c h.cst₂ (Or.inl ⟨(h.β₂γ₂ hd).symm, hγ₂δ⟩))
  exact case24_b2 hG hd hZ hf hγ₂α (ksAB_free_b hG h.cm hβ₂a hδb)
    ((ksAB_free_other hG h.cm hβ₂a hδb hd.at₁.symm hd.bt₁.symm α).2 hα₁)
    ((ksAB_free_other hG h.cm hβ₂a hδb hd.at₂.symm hd.bt₂.symm α).2 hα₂)

/-- A delta-colour exists for a fork with `γ₁ = β₂`. -/
theorem case24_delta (hH : ForkHyp G a b t₁ t₂) {c : PEC G (Fin G.maxDegree)}
    (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ β₂ γ₂) :
    ∃ δ, IsDelta c a b t₁ t₂ α β₁ β₂ δ := by
  obtain ⟨δ, h1, h2, hA, ht₁, ht₂⟩ := (hH c h.cm).1 α β₁
  exact ⟨δ, hA, ht₁, ht₂, h1, h2, fun e => h.not_free_t₁ (e ▸ ht₁)⟩

/-- (b4): a delta-colour is missing at `a`. -/
theorem case24_b4 (hG : IsClassTwo G) (hd : Distinct7 a b u s₁ s₂ t₁ t₂)
    (hH : ForkHyp G a b t₁ t₂)
    (hY : ∀ (c' : PEC G (Fin G.maxDegree)) (δ' : Fin G.maxDegree),
      IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ δ' γ₂ → δ' ≠ α → δ' ≠ β₁ → δ' ≠ β₂ → False)
    (hZ : ∀ c' : PEC G (Fin G.maxDegree), IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ α γ₂ → False)
    {c : PEC G (Fin G.maxDegree)} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ β₂ γ₂)
    (hγ₂α : γ₂ ≠ α) {δ : Fin G.maxDegree} (hδ : IsDelta c a b t₁ t₂ α β₁ β₂ δ) :
    c.IsFree a δ := by
  obtain ⟨hδA, hδ₁, hδ₂, hδα, hδβ₁, hδβ₂⟩ := hδ
  by_contra hδa
  have hδb : c.IsFree b δ := hδA.resolve_left hδa
  have hl := ksAB_link hG h.cm h.αa hδb
  have hnr : ∀ {w}, (c.IsFree w α ∨ c.IsFree w δ) → w ≠ a → w ≠ b →
      ¬ (c.kempeGraph α δ).Reachable a w := fun hw hwa hwb =>
    ksAB_not_reach hG h.cm h.αa hδb hw hwa hwb (Reachable.refl _)
  have hta := fun ε => kempeSwapCompl_isFree_of_reachable c α δ (Reachable.refl a) ε
  have htb := fun ε => kempeSwapCompl_isFree_of_reachable c α δ hl ε
  have hA' : ∀ ε, InA (kempeSwapCompl c α δ a) a b ε ↔ InA c a b ε := by
    intro ε; unfold InA; rw [hta, htb]
  have hγ₂δ : γ₂ ≠ δ := fun e => h.not_free_t₂ (e ▸ hδ₂)
  have hβ₁α := (h.αβ₁ hd).symm
  have hβ₂α := (h.αβ₂ hd).symm
  set c' := kempeSwapCompl c α δ a with hc'
  have hα₁ : c'.IsFree t₁ α := (cfree_flip₂ c (hnr (Or.inr hδ₁) hd.at₁.symm hd.bt₁.symm)).2 hδ₁
  have hα₂ : c'.IsFree t₂ α := (cfree_flip₂ c (hnr (Or.inr hδ₂) hd.at₂.symm hd.bt₂.symm)).2 hδ₂
  have hf : IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ β₂ γ₂ :=
    ⟨h.cm.kempeSwapCompl α δ a, ccol_keep c h.cbu (Or.inr hl),
      ccol_keep c h.cus₁ (Or.inl ⟨hβ₁α, hδβ₁.symm⟩), ccol_keep c h.cus₂ (Or.inl ⟨hβ₂α, hδβ₂.symm⟩),
      ccol_keep c h.cst₁ (Or.inl ⟨hβ₂α, hδβ₂.symm⟩), ccol_keep c h.cst₂ (Or.inl ⟨hγ₂α, hγ₂δ⟩),
      (hta α).2 h.αa, (hA' β₁).2 h.β₁A, (hA' β₂).2 h.β₂A, (hA' β₂).2 h.γ₁A, (hA' γ₂).2 h.γ₂A,
      (cfree_of_ne c hβ₂α hδβ₂.symm).2 h.γ₁t₂, (cfree_of_ne c hγ₂α hγ₂δ).2 h.γ₂t₁⟩
  have hδb' : c'.IsFree b δ := (htb δ).2 hδb
  obtain ⟨δ', hδ'⟩ := case24_delta hH hf
  by_cases hb' : c'.IsFree b δ'
  · exact case24_b3 hG hd hY hZ hf hγ₂α hδ' hb' hα₁ hα₂
  obtain ⟨hA'', h₁'', h₂'', hα'', hβ₁'', hβ₂''⟩ := hδ'
  have ha' : c'.IsFree a δ' := hA''.resolve_right hb'
  have hγ₂δ' : γ₂ ≠ δ' := fun e => hf.not_free_t₂ (e ▸ h₂'')
  have hf' := hf.of_swapAB hG hd ha' hδb' hα''.symm
    (kcol_keep c' hf.cbu (Or.inl ⟨hα''.symm, hδα.symm⟩))
    (kcol_keep c' hf.cus₁ (Or.inl ⟨hβ₁''.symm, hδβ₁.symm⟩))
    (kcol_keep c' hf.cus₂ (Or.inl ⟨hβ₂''.symm, hδβ₂.symm⟩))
    (kcol_keep c' hf.cst₁ (Or.inl ⟨hβ₂''.symm, hδβ₂.symm⟩))
    (kcol_keep c' hf.cst₂ (Or.inl ⟨hγ₂δ', hγ₂δ⟩))
  exact case24_b3 hG hd hY hZ hf' hγ₂α
    (IsDelta.of_swapAB hG hf.cm hd.at₁ hd.at₂ hd.bt₁ hd.bt₂
      ⟨hA'', h₁'', h₂'', hα'', hβ₁'', hβ₂''⟩ ha' hδb')
    (ksAB_free_b hG hf.cm ha' hδb')
    ((ksAB_free_other hG hf.cm ha' hδb' hd.at₁.symm hd.bt₁.symm α).2 hα₁)
    ((ksAB_free_other hG hf.cm ha' hδb' hd.at₂.symm hd.bt₂.symm α).2 hα₂)

/-- (b5): `β₂` is missing at `a`. -/
theorem case24_b5 (hG : IsClassTwo G) (hd : Distinct7 a b u s₁ s₂ t₁ t₂)
    (hH : ForkHyp G a b t₁ t₂)
    (hY : ∀ (c' : PEC G (Fin G.maxDegree)) (δ' : Fin G.maxDegree),
      IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ δ' γ₂ → δ' ≠ α → δ' ≠ β₁ → δ' ≠ β₂ → False)
    (hZ : ∀ c' : PEC G (Fin G.maxDegree), IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ α γ₂ → False)
    {c : PEC G (Fin G.maxDegree)} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ β₂ γ₂)
    (hγ₂α : γ₂ ≠ α) {δ : Fin G.maxDegree} (hδ : IsDelta c a b t₁ t₂ α β₁ β₂ δ)
    (hβ₂b : c.IsFree b β₂) : False := by
  have hδa := case24_b4 hG hd hH hY hZ h hγ₂α hδ
  have hb1 := case24_b1 hG hd hY h hδ
  have hδ' := hδ
  obtain ⟨hδA, hδ₁, hδ₂, hδα, hδβ₁, hδβ₂⟩ := hδ
  have hus : (c.kempeGraph δ β₂).Reachable t₁ u := reachable_of_col hb1 (Or.inr h.cs₂u)
  have hnr : ∀ {x}, (c.kempeGraph δ β₂).Reachable t₁ x → ¬ (c.kempeGraph δ β₂).Reachable a x :=
    fun hx => ksAB_not_reach hG h.cm hδa hβ₂b (Or.inl hδ₁) hd.at₁.symm hd.bt₁.symm hx
  have hγ₂δ : γ₂ ≠ δ := fun e => h.not_free_t₂ (e ▸ hδ₂)
  have hf := h.of_swapAB hG hd hδa hβ₂b hδα.symm
    (kcol_keep c h.cbu (Or.inl ⟨hδα.symm, h.αβ₂ hd⟩))
    (kcol_keep c h.cus₁ (Or.inl ⟨hδβ₁.symm, h.β₁β₂ hd⟩)) (kcol_keep c h.cus₂ (Or.inr (hnr hus)))
    (by rw [PEC.col_symm]; exact kcol_keep c h.ct₁s (Or.inr (hnr (Reachable.refl t₁))))
    (kcol_keep c h.cst₂ (Or.inl ⟨hγ₂δ, (h.β₂γ₂ hd).symm⟩))
  have hδb' := ksAB_free_b hG h.cm hδa hβ₂b
  have hδa' := case24_b4 hG hd hH hY hZ hf hγ₂α
    (IsDelta.of_swapAB hG h.cm hd.at₁ hd.at₂ hd.bt₁ hd.bt₂ hδ' hδa hβ₂b)
  exact (hf.cm.ab_facts hG).1 δ hδa' hδb'

/-- (b6): for `η ∈ φ̄(b)`, `P_a(δ, η)` passes along `us₁`. -/
theorem case24_b6 (hG : IsClassTwo G) (hd : Distinct7 a b u s₁ s₂ t₁ t₂)
    (hH : ForkHyp G a b t₁ t₂)
    (hY : ∀ (c' : PEC G (Fin G.maxDegree)) (δ' : Fin G.maxDegree),
      IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ δ' γ₂ → δ' ≠ α → δ' ≠ β₁ → δ' ≠ β₂ → False)
    (hZ : ∀ c' : PEC G (Fin G.maxDegree), IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ α γ₂ → False)
    {c : PEC G (Fin G.maxDegree)} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ β₂ γ₂)
    (hγ₂α : γ₂ ≠ α) {δ : Fin G.maxDegree} (hδ : IsDelta c a b t₁ t₂ α β₁ β₂ δ)
    (hβ₂a : c.IsFree a β₂) {η : Fin G.maxDegree} (hηb : c.IsFree b η)
    (hpass : η ≠ β₁ ∨ ¬ (c.kempeGraph δ η).Reachable a s₁) : False := by
  have hδa := case24_b4 hG hd hH hY hZ h hγ₂α hδ
  have hδ' := hδ
  obtain ⟨hδA, hδ₁, hδ₂, hδα, hδβ₁, hδβ₂⟩ := hδ
  obtain ⟨hdis, -⟩ := h.cm.ab_facts hG
  have hαη : α ≠ η := fun e => hdis α h.αa (e ▸ hηb)
  have hβ₂η : β₂ ≠ η := fun e => hdis β₂ hβ₂a (e ▸ hηb)
  have hnr₂ : ¬ (c.kempeGraph δ η).Reachable a t₂ :=
    ksAB_not_reach hG h.cm hδa hηb (Or.inl hδ₂) hd.at₂.symm hd.bt₂.symm (Reachable.refl t₂)
  have hf := h.of_swapAB hG hd hδa hηb hδα.symm (kcol_keep c h.cbu (Or.inl ⟨hδα.symm, hαη⟩))
    (by
      rw [PEC.col_symm]
      exact kcol_keep c h.cs₁u (hpass.elim (fun hne => Or.inl ⟨hδβ₁.symm, hne.symm⟩) Or.inr))
    (kcol_keep c h.cus₂ (Or.inl ⟨hδβ₂.symm, hβ₂η⟩))
    (kcol_keep c h.cst₁ (Or.inl ⟨hδβ₂.symm, hβ₂η⟩))
    (by rw [PEC.col_symm]; exact kcol_keep c h.ct₂s (Or.inr hnr₂))
  have hδa' := case24_b4 hG hd hH hY hZ hf hγ₂α
    (IsDelta.of_swapAB hG h.cm hd.at₁ hd.at₂ hd.bt₁ hd.bt₂ hδ' hδa hηb)
  exact (hf.cm.ab_facts hG).1 δ hδa' (ksAB_free_b hG h.cm hδa hηb)

/-- **Claim 5.6, Cases 2 and 4.** A fork with `γ₁ = β₂` and `γ₂ ≠ α` is impossible. -/
theorem case24 (hG : IsClassTwo G) (hd : Distinct7 a b u s₁ s₂ t₁ t₂)
    (hH : ForkHyp G a b t₁ t₂)
    (hY : ∀ (c' : PEC G (Fin G.maxDegree)) (δ' : Fin G.maxDegree),
      IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ δ' γ₂ → δ' ≠ α → δ' ≠ β₁ → δ' ≠ β₂ → False)
    (hZ : ∀ c' : PEC G (Fin G.maxDegree), IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ α γ₂ → False)
    (hW : γ₂ = β₁ → ∀ (c' : PEC G (Fin G.maxDegree)) (δ' : Fin G.maxDegree),
      IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ β₂ δ' → δ' ≠ α → δ' ≠ β₁ → δ' ≠ β₂ → False)
    {c : PEC G (Fin G.maxDegree)} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ β₂ γ₂)
    (hγ₂α : γ₂ ≠ α) : False := by
  obtain ⟨δ, hδ⟩ := case24_delta hH h
  have hδa := case24_b4 hG hd hH hY hZ h hγ₂α hδ
  have hβ₂a : c.IsFree a β₂ :=
    h.β₂A.resolve_right fun hb => case24_b5 hG hd hH hY hZ h hγ₂α hδ hb
  obtain ⟨η, hη⟩ := h.cm.exists_free_right
  have hηβ₁ : η = β₁ := by
    by_contra hne
    exact case24_b6 hG hd hH hY hZ h hγ₂α hδ hβ₂a hη (Or.inl hne)
  subst hηβ₁
  have hpass : (c.kempeGraph δ η).Reachable a s₁ := by
    by_contra hp
    exact case24_b6 hG hd hH hY hZ h hγ₂α hδ hβ₂a hη (Or.inr hp)
  have hδ' := hδ
  obtain ⟨hδA, hδ₁, hδ₂, hδα, hδβ₁, hδβ₂⟩ := hδ
  -- switch `δ, β₁` on all chains except `P_a(δ, β₁)`
  have hl := ksAB_link hG h.cm hδa hη
  have hnr : ∀ {w}, (c.IsFree w δ ∨ c.IsFree w η) → w ≠ a → w ≠ b →
      ¬ (c.kempeGraph δ η).Reachable a w := fun hw hwa hwb =>
    ksAB_not_reach hG h.cm hδa hη hw hwa hwb (Reachable.refl _)
  have hta := fun ε => kempeSwapCompl_isFree_of_reachable c δ η (Reachable.refl a) ε
  have htb := fun ε => kempeSwapCompl_isFree_of_reachable c δ η hl ε
  have hA' : ∀ ε, InA (kempeSwapCompl c δ η a) a b ε ↔ InA c a b ε := by
    intro ε; unfold InA; rw [hta, htb]
  have hnt₁ := hnr (Or.inl hδ₁) hd.at₁.symm hd.bt₁.symm
  have hnt₂ := hnr (Or.inl hδ₂) hd.at₂.symm hd.bt₂.symm
  have hαδ : α ≠ δ := hδα.symm
  have hαη : α ≠ η := h.αβ₁ hd
  have hβ₂δ : β₂ ≠ δ := hδβ₂.symm
  have hβ₂η : β₂ ≠ η := (h.β₁β₂ hd).symm
  have hγ₂δ : γ₂ ≠ δ := fun e => h.not_free_t₂ (e ▸ hδ₂)
  set c' := kempeSwapCompl c δ η a with hc'
  have hcbu : c'.col b u = some α := ccol_keep c h.cbu (Or.inl ⟨hαδ, hαη⟩)
  have hcus₁ : c'.col u s₁ = some η := by
    rw [PEC.col_symm]; exact ccol_keep c h.cs₁u (Or.inr hpass)
  have hcus₂ : c'.col u s₂ = some β₂ := ccol_keep c h.cus₂ (Or.inl ⟨hβ₂δ, hβ₂η⟩)
  have hcst₁ : c'.col s₁ t₁ = some β₂ := ccol_keep c h.cst₁ (Or.inl ⟨hβ₂δ, hβ₂η⟩)
  by_cases h4 : γ₂ = η
  · -- Case 4: `s₂t₂` becomes `δ`, giving Case 2
    subst h4
    have hcst₂ : c'.col s₂ t₂ = some δ := by
      rw [PEC.col_symm]; exact ccol_flip₂ c h.ct₂s hnt₂
    refine hW rfl c' δ ⟨h.cm.kempeSwapCompl δ γ₂ a, hcbu, hcus₁, hcus₂, hcst₁, hcst₂,
      (hta α).2 h.αa, (hA' γ₂).2 h.β₁A, (hA' β₂).2 h.β₂A, (hA' β₂).2 h.γ₁A, (hA' δ).2 hδA,
      (cfree_of_ne c hβ₂δ hβ₂η).2 h.γ₁t₂, (cfree_flip₂ c hnt₁).2 h.γ₂t₁⟩ hδα hδβ₁ hδβ₂
  · -- Case 2: then swap the `F`-avoiding chain `P_a(β₂, β₁)`
    have hcst₂ : c'.col s₂ t₂ = some γ₂ := ccol_keep c h.cst₂ (Or.inl ⟨hγ₂δ, h4⟩)
    have hf : IsFork c' a b u s₁ s₂ t₁ t₂ α η β₂ β₂ γ₂ :=
      ⟨h.cm.kempeSwapCompl δ η a, hcbu, hcus₁, hcus₂, hcst₁, hcst₂, (hta α).2 h.αa,
        (hA' η).2 h.β₁A, (hA' β₂).2 h.β₂A, (hA' β₂).2 h.γ₁A, (hA' γ₂).2 h.γ₂A,
        (cfree_of_ne c hβ₂δ hβ₂η).2 h.γ₁t₂, (cfree_of_ne c hγ₂δ h4).2 h.γ₂t₁⟩
    have hηt₁ : c'.IsFree t₁ η := (cfree_flip₁ c hnt₁).2 hδ₁
    have hβ₂a' : c'.IsFree a β₂ := (hta β₂).2 hβ₂a
    have hηb' : c'.IsFree b η := (htb η).2 hη
    have hs₁ : (c'.kempeGraph β₂ η).Reachable t₁ s₁ :=
      (kempeGraph_adj_of_col (Or.inl hf.ct₁s)).reachable
    have hu : (c'.kempeGraph β₂ η).Reachable t₁ u := reachable_of_col hs₁ (Or.inr hf.cs₁u)
    have hnr' : ∀ {x}, (c'.kempeGraph β₂ η).Reachable t₁ x →
        ¬ (c'.kempeGraph β₂ η).Reachable a x := fun hx =>
      ksAB_not_reach hG hf.cm hβ₂a' hηb' (Or.inr hηt₁) hd.at₁.symm hd.bt₁.symm hx
    have hf' := hf.of_swapAB hG hd hβ₂a' hηb' (h.αβ₂ hd)
      (kcol_keep c' hf.cbu (Or.inl ⟨h.αβ₂ hd, hαη⟩)) (kcol_keep c' hf.cus₁ (Or.inr (hnr' hu)))
      (kcol_keep c' hf.cus₂ (Or.inr (hnr' hu)))
      (by rw [PEC.col_symm]; exact kcol_keep c' hf.ct₁s (Or.inr (hnr' (Reachable.refl t₁))))
      (kcol_keep c' hf.cst₂ (Or.inl ⟨(h.β₂γ₂ hd).symm, h4⟩))
    obtain ⟨δ'', hδ''⟩ := case24_delta hH hf'
    exact case24_b5 hG hd hH hY hZ hf' hγ₂α hδ'' (ksAB_free_b hG hf.cm hβ₂a' hηb')

end Overfull

-- ===== source: jt-overfull-critical-graphs/Overfull/Fork56.lean =====

/-!
# Fork lemma, Claim 5.6

If no rainbow fork exists, then no fork exists (Cao–Chen 2020, Claim 5.6). The four cases are
proved in the order 1, 2, 3, 4, using the `1 ↔ 2` symmetry.
-/

namespace Overfull

open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {a b u s₁ s₂ t₁ t₂ : V}

theorem Rainbow.swap {k : ℕ} {α β₁ β₂ γ₁ γ₂ : Fin k} (r : Rainbow α β₁ β₂ γ₁ γ₂) :
    Rainbow α β₂ β₁ γ₂ γ₁ :=
  ⟨r.2.2.1, r.2.2.2, r.1, r.2.1⟩

/-- No rainbow fork on `a b u s₁ s₂ t₁ t₂`. -/
def NoRainbow (G : SimpleGraph V) [DecidableRel G.Adj] (a b u s₁ s₂ t₁ t₂ : V) : Prop :=
  ∀ (c : PEC G (Fin G.maxDegree)) (α β₁ β₂ γ₁ γ₂ : Fin G.maxDegree),
    IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂ → Rainbow α β₁ β₂ γ₁ γ₂ → False

theorem NoRainbow.swap (hR : NoRainbow G a b u s₁ s₂ t₁ t₂) : NoRainbow G a b u s₂ s₁ t₂ t₁ :=
  fun c _ _ _ _ _ h r => hR c _ _ _ _ _ h.swap r.swap

variable (hG : IsClassTwo G)
include hG

theorem fork_case1 (hd : Distinct7 a b u s₁ s₂ t₁ t₂) (hH : ForkHyp G a b t₁ t₂)
    (hR : NoRainbow G a b u s₁ s₂ t₁ t₂) {c : PEC G (Fin G.maxDegree)}
    {α β₁ β₂ γ₂ : Fin G.maxDegree} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ α γ₂)
    (hγ₂β₁ : γ₂ ≠ β₁) : False :=
  case13 hG hd hH (fun c' _ h' hα _ hβ₂ => hR c' _ _ _ _ _ h' ⟨hα, hβ₂, h.γ₁γ₂.symm, hγ₂β₁⟩) h

theorem fork_case2 (hd : Distinct7 a b u s₁ s₂ t₁ t₂) (hH : ForkHyp G a b t₁ t₂)
    (hR : NoRainbow G a b u s₁ s₂ t₁ t₂) {c : PEC G (Fin G.maxDegree)}
    {α β₁ β₂ γ₂ : Fin G.maxDegree} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ β₂ γ₂)
    (hγ₂α : γ₂ ≠ α) (hγ₂β₁ : γ₂ ≠ β₁) : False :=
  case24 hG hd hH (fun c' _ h' hα _ hβ₂ => hR c' _ _ _ _ _ h' ⟨hα, hβ₂, hγ₂α, hγ₂β₁⟩)
    (fun _ h' => fork_case1 hG hd hH hR h' hγ₂β₁) (fun e => absurd e hγ₂β₁) h hγ₂α

theorem fork_case3 (hd : Distinct7 a b u s₁ s₂ t₁ t₂) (hH : ForkHyp G a b t₁ t₂)
    (hR : NoRainbow G a b u s₁ s₂ t₁ t₂) {c : PEC G (Fin G.maxDegree)}
    {α β₁ β₂ : Fin G.maxDegree} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ α β₁) : False :=
  case13 hG hd hH
    (fun _ _ h' hα _ hβ₂ => fork_case2 hG hd.swap hH.swap hR.swap h'.swap hα hβ₂) h

theorem fork_case4 (hd : Distinct7 a b u s₁ s₂ t₁ t₂) (hH : ForkHyp G a b t₁ t₂)
    (hR : NoRainbow G a b u s₁ s₂ t₁ t₂) {c : PEC G (Fin G.maxDegree)}
    {α β₁ β₂ : Fin G.maxDegree} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ β₂ β₁) : False :=
  case24 hG hd hH
    (fun _ _ h' hα _ hβ₂ => fork_case2 hG hd.swap hH.swap hR.swap h'.swap hα hβ₂)
    (fun _ h' => fork_case3 hG hd hH hR h')
    (fun _ _ _ h' hα hβ₁ _ => fork_case2 hG hd hH hR h' hα hβ₁) h (h.αβ₁ hd).symm

/-- **Claim 5.6.** If there is no rainbow fork, there is no fork. -/
theorem claim56 (hd : Distinct7 a b u s₁ s₂ t₁ t₂) (hH : ForkHyp G a b t₁ t₂)
    (hR : NoRainbow G a b u s₁ s₂ t₁ t₂) (c : PEC G (Fin G.maxDegree))
    (α β₁ β₂ γ₁ γ₂ : Fin G.maxDegree) (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂) : False := by
  by_cases h1 : γ₁ = α
  · subst h1
    by_cases h2 : γ₂ = β₁
    · subst h2
      exact fork_case3 hG hd hH hR h
    · exact fork_case1 hG hd hH hR h h2
  by_cases h2 : γ₁ = β₂
  · subst h2
    by_cases h3 : γ₂ = β₁
    · subst h3
      exact fork_case4 hG hd hH hR h
    by_cases h4 : γ₂ = α
    · subst h4
      exact fork_case3 hG hd.swap hH.swap hR.swap h.swap
    · exact fork_case2 hG hd hH hR h h4 h3
  by_cases h3 : γ₂ = α
  · subst h3
    exact fork_case1 hG hd.swap hH.swap hR.swap h.swap h2
  by_cases h4 : γ₂ = β₁
  · subst h4
    exact fork_case2 hG hd.swap hH.swap hR.swap h.swap h1 h2
  exact hR c _ _ _ _ _ h ⟨h1, h2, h3, h4⟩

end Overfull

-- ===== source: jt-overfull-critical-graphs/Overfull/Fork57a.lean =====

/-!
# Fork lemma, Claim 5.7: setup and Case 1 (`α ∉ T`)

`T(φ) = {α, β₁, β₂} ∩ φ̄(t₁) ∩ φ̄(t₂)` and `tval` is its size. Cao–Chen pick `φ` with `t(φ)`
maximal; here this is an induction: `Up57 … k` says that colourings with `t > k` are impossible.
-/

namespace Overfull

open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {a b u s₁ s₂ t₁ t₂ : V}

/-- `x` is missing at both ends. -/
def Both {k : ℕ} (c : PEC G (Fin k)) (t₁ t₂ : V) (x : Fin k) : Prop :=
  c.IsFree t₁ x ∧ c.IsFree t₂ x

open Classical in
/-- `t(φ) = |{α, β₁, β₂} ∩ φ̄(t₁) ∩ φ̄(t₂)|`. -/
noncomputable def tval {k : ℕ} (c : PEC G (Fin k)) (t₁ t₂ : V) (α β₁ β₂ : Fin k) : ℕ :=
  (if Both c t₁ t₂ α then 1 else 0) + (if Both c t₁ t₂ β₁ then 1 else 0) +
    (if Both c t₁ t₂ β₂ then 1 else 0)

section tval

variable {k : ℕ} {c c' : PEC G (Fin k)} {α β₁ β₂ : Fin k}

open Classical

theorem ind_le {p q : Prop} (h : p → q) : (if p then 1 else 0) ≤ (if q then 1 else 0) := by
  by_cases hp : p
  · rw [if_pos hp, if_pos (h hp)]
  · rw [if_neg hp]; exact Nat.zero_le _

theorem ind_eq {p q : Prop} (h : p ↔ q) : (if p then 1 else 0) = (if q then 1 else 0) := by
  by_cases hp : p
  · rw [if_pos hp, if_pos (h.1 hp)]
  · rw [if_neg hp, if_neg (fun hq => hp (h.2 hq))]

theorem tval_swap : tval c t₂ t₁ α β₂ β₁ = tval c t₁ t₂ α β₁ β₂ := by
  unfold tval Both
  rw [ind_eq (and_comm (a := c.IsFree t₂ α)), ind_eq (and_comm (a := c.IsFree t₂ β₂)),
    ind_eq (and_comm (a := c.IsFree t₂ β₁))]
  omega

theorem tval_le_of (h0 : Both c t₁ t₂ α → Both c' t₁ t₂ α)
    (h1 : Both c t₁ t₂ β₁ → Both c' t₁ t₂ β₁) (h2 : Both c t₁ t₂ β₂ → Both c' t₁ t₂ β₂) :
    tval c t₁ t₂ α β₁ β₂ ≤ tval c' t₁ t₂ α β₁ β₂ := by
  unfold tval
  have := ind_le h0
  have := ind_le h1
  have := ind_le h2
  omega

theorem tval_eq_of (h0 : Both c' t₁ t₂ α ↔ Both c t₁ t₂ α)
    (h1 : Both c' t₁ t₂ β₁ ↔ Both c t₁ t₂ β₁) (h2 : Both c' t₁ t₂ β₂ ↔ Both c t₁ t₂ β₂) :
    tval c' t₁ t₂ α β₁ β₂ = tval c t₁ t₂ α β₁ β₂ := by
  unfold tval
  rw [ind_eq h0, ind_eq h1, ind_eq h2]

theorem tval_lt_α (h0 : ¬ Both c t₁ t₂ α) (h0' : Both c' t₁ t₂ α)
    (h1 : Both c t₁ t₂ β₁ → Both c' t₁ t₂ β₁) (h2 : Both c t₁ t₂ β₂ → Both c' t₁ t₂ β₂) :
    tval c t₁ t₂ α β₁ β₂ < tval c' t₁ t₂ α β₁ β₂ := by
  unfold tval
  rw [if_neg h0, if_pos h0']
  have := ind_le h1
  have := ind_le h2
  omega

theorem tval_lt_β₁ (h0 : Both c t₁ t₂ α → Both c' t₁ t₂ α) (h1 : ¬ Both c t₁ t₂ β₁)
    (h1' : Both c' t₁ t₂ β₁) (h2 : Both c t₁ t₂ β₂ → Both c' t₁ t₂ β₂) :
    tval c t₁ t₂ α β₁ β₂ < tval c' t₁ t₂ α β₁ β₂ := by
  unfold tval
  rw [if_neg h1, if_pos h1']
  have := ind_le h0
  have := ind_le h2
  omega

theorem tval_exchange (h0 : Both c t₁ t₂ α) (h0' : ¬ Both c' t₁ t₂ α) (h1 : ¬ Both c t₁ t₂ β₁)
    (h1' : Both c' t₁ t₂ β₁) (h2 : Both c' t₁ t₂ β₂ ↔ Both c t₁ t₂ β₂) :
    tval c' t₁ t₂ α β₁ β₂ = tval c t₁ t₂ α β₁ β₂ := by
  unfold tval
  rw [if_pos h0, if_neg h0', if_neg h1, if_pos h1', ind_eq h2, Nat.zero_add]

theorem all_of_tval (h : 3 ≤ tval c t₁ t₂ α β₁ β₂) :
    Both c t₁ t₂ α ∧ Both c t₁ t₂ β₁ ∧ Both c t₁ t₂ β₂ := by
  unfold tval at h
  by_cases h0 : Both c t₁ t₂ α <;> by_cases h1 : Both c t₁ t₂ β₁ <;>
    by_cases h2 : Both c t₁ t₂ β₂ <;> simp only [h0, h1, h2, if_true, if_false] at h <;>
    first | exact ⟨h0, h1, h2⟩ | omega

end tval

/-- Colourings with the same fork colours and `t > k` are impossible. -/
def Up57 (G : SimpleGraph V) [DecidableRel G.Adj] (a b u s₁ s₂ t₁ t₂ : V)
    (α β₁ β₂ γ₁ γ₂ : Fin G.maxDegree) (k : ℕ) : Prop :=
  ∀ c' : PEC G (Fin G.maxDegree), IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂ →
    k < tval c' t₁ t₂ α β₁ β₂ → False

theorem Up57.swap {α β₁ β₂ γ₁ γ₂ : Fin G.maxDegree} {k : ℕ}
    (h : Up57 G a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂ k) :
    Up57 G a b u s₂ s₁ t₂ t₁ α β₂ β₁ γ₂ γ₁ k := fun c' hf hk =>
  h c' hf.swap (by rw [tval_swap] at hk; exact hk)

/-- A delta-colour exists as soon as one of `α, β₁, β₂` is not in `T`. -/
theorem delta57 (hH : ForkHyp G a b t₁ t₂) {c : PEC G (Fin G.maxDegree)}
    {α β₁ β₂ γ₁ γ₂ : Fin G.maxDegree} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂)
    (hn : ¬ (Both c t₁ t₂ α ∧ Both c t₁ t₂ β₁ ∧ Both c t₁ t₂ β₂)) :
    ∃ δ, IsDelta c a b t₁ t₂ α β₁ β₂ δ := by
  by_cases h0 : Both c t₁ t₂ α
  · by_cases h1 : Both c t₁ t₂ β₁
    · obtain ⟨δ, e1, e2, hA, ht₁, ht₂⟩ := (hH c h.cm).1 α β₁
      exact ⟨δ, hA, ht₁, ht₂, e1, e2, fun e => hn ⟨h0, h1, e ▸ ⟨ht₁, ht₂⟩⟩⟩
    · obtain ⟨δ, e1, e2, hA, ht₁, ht₂⟩ := (hH c h.cm).1 α β₂
      exact ⟨δ, hA, ht₁, ht₂, e1, fun e => h1 (e ▸ ⟨ht₁, ht₂⟩), e2⟩
  · obtain ⟨δ, e1, e2, hA, ht₁, ht₂⟩ := (hH c h.cm).1 β₁ β₂
    exact ⟨δ, hA, ht₁, ht₂, fun e => h0 (e ▸ ⟨ht₁, ht₂⟩), e1, e2⟩

variable (hG : IsClassTwo G) (hd : Distinct7 a b u s₁ s₂ t₁ t₂)
  {α β₁ β₂ γ₁ γ₂ : Fin G.maxDegree} (hr : Rainbow α β₁ β₂ γ₁ γ₂) {k : ℕ}
  (hup : Up57 G a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂ k)
include hG hd hr hup

/-- Case 1 (a1): if `α ∉ T`, a delta-colour is missing at `a`. -/
theorem c57_a1 {c : PEC G (Fin G.maxDegree)} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂)
    (hk : k ≤ tval c t₁ t₂ α β₁ β₂) (hαT : ¬ Both c t₁ t₂ α) {δ : Fin G.maxDegree}
    (hδ : IsDelta c a b t₁ t₂ α β₁ β₂ δ) : c.IsFree a δ := by
  obtain ⟨hδA, hδ₁, hδ₂, hδα, hδβ₁, hδβ₂⟩ := hδ
  by_contra hδa
  have hδb : c.IsFree b δ := hδA.resolve_left hδa
  have hl := ksAB_link hG h.cm h.αa hδb
  have hnr : ∀ {w}, (c.IsFree w α ∨ c.IsFree w δ) → w ≠ a → w ≠ b →
      ¬ (c.kempeGraph α δ).Reachable a w := fun hw hwa hwb =>
    ksAB_not_reach hG h.cm h.αa hδb hw hwa hwb (Reachable.refl _)
  have hnt₁ := hnr (Or.inr hδ₁) hd.at₁.symm hd.bt₁.symm
  have hnt₂ := hnr (Or.inr hδ₂) hd.at₂.symm hd.bt₂.symm
  have hta := fun ε => kempeSwapCompl_isFree_of_reachable c α δ (Reachable.refl a) ε
  have htb := fun ε => kempeSwapCompl_isFree_of_reachable c α δ hl ε
  have hA' : ∀ ε, InA (kempeSwapCompl c α δ a) a b ε ↔ InA c a b ε := by
    intro ε; unfold InA; rw [hta, htb]
  have hγ₁δ : γ₁ ≠ δ := fun e => h.not_free_t₁ (e ▸ hδ₁)
  have hγ₂δ : γ₂ ≠ δ := fun e => h.not_free_t₂ (e ▸ hδ₂)
  have hβ₁α := (h.αβ₁ hd).symm
  have hβ₂α := (h.αβ₂ hd).symm
  set c' := kempeSwapCompl c α δ a with hc'
  have hf : IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂ :=
    ⟨h.cm.kempeSwapCompl α δ a, ccol_keep c h.cbu (Or.inr hl),
      ccol_keep c h.cus₁ (Or.inl ⟨hβ₁α, hδβ₁.symm⟩), ccol_keep c h.cus₂ (Or.inl ⟨hβ₂α, hδβ₂.symm⟩),
      ccol_keep c h.cst₁ (Or.inl ⟨hr.1, hγ₁δ⟩), ccol_keep c h.cst₂ (Or.inl ⟨hr.2.2.1, hγ₂δ⟩),
      (hta α).2 h.αa, (hA' β₁).2 h.β₁A, (hA' β₂).2 h.β₂A, (hA' γ₁).2 h.γ₁A, (hA' γ₂).2 h.γ₂A,
      (cfree_of_ne c hr.1 hγ₁δ).2 h.γ₁t₂, (cfree_of_ne c hr.2.2.1 hγ₂δ).2 h.γ₂t₁⟩
  refine hup c' hf (lt_of_le_of_lt hk (tval_lt_α hαT ⟨(cfree_flip₂ c hnt₁).2 hδ₁,
    (cfree_flip₂ c hnt₂).2 hδ₂⟩ (fun hb => ?_) (fun hb => ?_)))
  · exact ⟨(cfree_of_ne c hβ₁α hδβ₁.symm).2 hb.1, (cfree_of_ne c hβ₁α hδβ₁.symm).2 hb.2⟩
  · exact ⟨(cfree_of_ne c hβ₂α hδβ₂.symm).2 hb.1, (cfree_of_ne c hβ₂α hδβ₂.symm).2 hb.2⟩

/-- Case 1 (a2): for `η ∈ φ̄(b)`, `P_a(δ, η)` passes along `us₁` or `us₂`. -/
theorem c57_a2 {c : PEC G (Fin G.maxDegree)} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂)
    (hk : k ≤ tval c t₁ t₂ α β₁ β₂) (hαT : ¬ Both c t₁ t₂ α) {δ : Fin G.maxDegree}
    (hδ : IsDelta c a b t₁ t₂ α β₁ β₂ δ) {η : Fin G.maxDegree} (hηb : c.IsFree b η)
    (h₁ : η ≠ β₁ ∨ ¬ (c.kempeGraph δ η).Reachable a s₁)
    (h₂ : η ≠ β₂ ∨ ¬ (c.kempeGraph δ η).Reachable a s₂) : False := by
  have hδa := c57_a1 hG hd hr hup h hk hαT hδ
  have hδ' := hδ
  obtain ⟨hδA, hδ₁, hδ₂, hδα, hδβ₁, hδβ₂⟩ := hδ
  obtain ⟨hdis, -⟩ := h.cm.ab_facts hG
  have hαη : α ≠ η := fun e => hdis α h.αa (e ▸ hηb)
  have hnr : ∀ {w}, (c.IsFree w δ ∨ c.IsFree w η) → w ≠ a → w ≠ b →
      ¬ (c.kempeGraph δ η).Reachable a w := fun hw hwa hwb =>
    ksAB_not_reach hG h.cm hδa hηb hw hwa hwb (Reachable.refl _)
  have hf := h.of_swapAB hG hd hδa hηb hδα.symm (kcol_keep c h.cbu (Or.inl ⟨hδα.symm, hαη⟩))
    (by
      rw [PEC.col_symm]
      exact kcol_keep c h.cs₁u (h₁.elim (fun hne => Or.inl ⟨hδβ₁.symm, hne.symm⟩) Or.inr))
    (by
      rw [PEC.col_symm]
      exact kcol_keep c h.cs₂u (h₂.elim (fun hne => Or.inl ⟨hδβ₂.symm, hne.symm⟩) Or.inr))
    (by rw [PEC.col_symm]; exact kcol_keep c h.ct₁s (Or.inr (hnr (Or.inl hδ₁) hd.at₁.symm
      hd.bt₁.symm)))
    (by rw [PEC.col_symm]; exact kcol_keep c h.ct₂s (Or.inr (hnr (Or.inl hδ₂) hd.at₂.symm
      hd.bt₂.symm)))
  have hfree := fun {w} (hwa : w ≠ a) (hwb : w ≠ b) ε =>
    ksAB_free_other hG h.cm hδa hηb hwa hwb ε
  have hboth : ∀ x, Both (c.kempeSwap δ η a) t₁ t₂ x ↔ Both c t₁ t₂ x := fun x => by
    unfold Both; rw [hfree hd.at₁.symm hd.bt₁.symm, hfree hd.at₂.symm hd.bt₂.symm]
  have hδa' := c57_a1 hG hd hr hup hf
    (by rw [tval_eq_of (hboth α) (hboth β₁) (hboth β₂)]; exact hk)
    (fun hb => hαT ((hboth α).1 hb))
    (IsDelta.of_swapAB hG h.cm hd.at₁ hd.at₂ hd.bt₁ hd.bt₂ hδ' hδa hηb)
  exact (hf.cm.ab_facts hG).1 δ hδa' (ksAB_free_b hG h.cm hδa hηb)

/-- Case 1 (a3), with `β₁` missing at `b`. -/
theorem c57_a3 {c : PEC G (Fin G.maxDegree)} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂)
    (hH : ForkHyp G a b t₁ t₂) (hk : k ≤ tval c t₁ t₂ α β₁ β₂) (hαT : ¬ Both c t₁ t₂ α)
    {δ : Fin G.maxDegree} (hδ : IsDelta c a b t₁ t₂ α β₁ β₂ δ) (hβ₁b : c.IsFree b β₁) : False := by
  have hδa := c57_a1 hG hd hr hup h hk hαT hδ
  have hγ₁a : c.IsFree a γ₁ := h.γ₁A.resolve_right fun hb =>
    c57_a2 hG hd hr hup h hk hαT hδ hb (Or.inl (h.β₁γ₁ hd).symm) (Or.inl hr.2.1)
  have hpass : (c.kempeGraph δ β₁).Reachable a s₁ := by
    by_contra hp
    exact c57_a2 hG hd hr hup h hk hαT hδ hβ₁b (Or.inr hp) (Or.inl (h.β₁β₂ hd))
  obtain ⟨hδA, hδ₁, hδ₂, hδα, hδβ₁, hδβ₂⟩ := hδ
  -- switch `δ, β₁` on all chains except `P_a(δ, β₁)`
  have hl := ksAB_link hG h.cm hδa hβ₁b
  have hnr : ∀ {w}, (c.IsFree w δ ∨ c.IsFree w β₁) → w ≠ a → w ≠ b →
      ¬ (c.kempeGraph δ β₁).Reachable a w := fun hw hwa hwb =>
    ksAB_not_reach hG h.cm hδa hβ₁b hw hwa hwb (Reachable.refl _)
  have hnt₁ := hnr (Or.inl hδ₁) hd.at₁.symm hd.bt₁.symm
  have hnt₂ := hnr (Or.inl hδ₂) hd.at₂.symm hd.bt₂.symm
  have hta := fun ε => kempeSwapCompl_isFree_of_reachable c δ β₁ (Reachable.refl a) ε
  have htb := fun ε => kempeSwapCompl_isFree_of_reachable c δ β₁ hl ε
  have hA' : ∀ ε, InA (kempeSwapCompl c δ β₁ a) a b ε ↔ InA c a b ε := by
    intro ε; unfold InA; rw [hta, htb]
  have hγ₁δ : γ₁ ≠ δ := fun e => h.not_free_t₁ (e ▸ hδ₁)
  have hγ₂δ : γ₂ ≠ δ := fun e => h.not_free_t₂ (e ▸ hδ₂)
  have hαδ : α ≠ δ := hδα.symm
  have hαβ₁ := h.αβ₁ hd
  have hβ₂β₁ := (h.β₁β₂ hd).symm
  set c' := kempeSwapCompl c δ β₁ a with hc'
  have hf : IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂ :=
    ⟨h.cm.kempeSwapCompl δ β₁ a, ccol_keep c h.cbu (Or.inl ⟨hαδ, hαβ₁⟩),
      by rw [PEC.col_symm]; exact ccol_keep c h.cs₁u (Or.inr hpass),
      ccol_keep c h.cus₂ (Or.inl ⟨hδβ₂.symm, hβ₂β₁⟩),
      ccol_keep c h.cst₁ (Or.inl ⟨hγ₁δ, (h.β₁γ₁ hd).symm⟩),
      ccol_keep c h.cst₂ (Or.inl ⟨hγ₂δ, hr.2.2.2⟩), (hta α).2 h.αa, (hA' β₁).2 h.β₁A,
      (hA' β₂).2 h.β₂A, (hA' γ₁).2 h.γ₁A, (hA' γ₂).2 h.γ₂A,
      (cfree_of_ne c hγ₁δ (h.β₁γ₁ hd).symm).2 h.γ₁t₂, (cfree_of_ne c hγ₂δ hr.2.2.2).2 h.γ₂t₁⟩
  have hβ₁t₁ : c'.IsFree t₁ β₁ := (cfree_flip₁ c hnt₁).2 hδ₁
  have hboth_α : Both c' t₁ t₂ α ↔ Both c t₁ t₂ α := by
    unfold Both; rw [cfree_of_ne c hαδ hαβ₁, cfree_of_ne c hαδ hαβ₁]
  have hboth_β₂ : Both c' t₁ t₂ β₂ ↔ Both c t₁ t₂ β₂ := by
    unfold Both; rw [cfree_of_ne c hδβ₂.symm hβ₂β₁, cfree_of_ne c hδβ₂.symm hβ₂β₁]
  have hk' : k ≤ tval c' t₁ t₂ α β₁ β₂ := le_trans hk (tval_le_of hboth_α.2
    (fun _ => ⟨hβ₁t₁, (cfree_flip₁ c hnt₂).2 hδ₂⟩) hboth_β₂.2)
  have hαT' : ¬ Both c' t₁ t₂ α := fun hb => hαT (hboth_α.1 hb)
  -- swap the `F`-avoiding chain `P_a(γ₁, β₁)`
  have hγ₁a' : c'.IsFree a γ₁ := (hta γ₁).2 hγ₁a
  have hβ₁b' : c'.IsFree b β₁ := (htb β₁).2 hβ₁b
  have hs₁ : (c'.kempeGraph γ₁ β₁).Reachable t₁ s₁ :=
    (kempeGraph_adj_of_col (Or.inl hf.ct₁s)).reachable
  have hu : (c'.kempeGraph γ₁ β₁).Reachable t₁ u := reachable_of_col hs₁ (Or.inr hf.cs₁u)
  have hnr' : ∀ {x}, (c'.kempeGraph γ₁ β₁).Reachable t₁ x →
      ¬ (c'.kempeGraph γ₁ β₁).Reachable a x := fun hx =>
    ksAB_not_reach hG hf.cm hγ₁a' hβ₁b' (Or.inr hβ₁t₁) hd.at₁.symm hd.bt₁.symm hx
  have hf' := hf.of_swapAB hG hd hγ₁a' hβ₁b' hr.1.symm
    (kcol_keep c' hf.cbu (Or.inl ⟨hr.1.symm, hαβ₁⟩)) (kcol_keep c' hf.cus₁ (Or.inr (hnr' hu)))
    (kcol_keep c' hf.cus₂ (Or.inl ⟨hr.2.1.symm, hβ₂β₁⟩))
    (by rw [PEC.col_symm]; exact kcol_keep c' hf.ct₁s (Or.inr (hnr' (Reachable.refl t₁))))
    (kcol_keep c' hf.cst₂ (Or.inl ⟨h.γ₁γ₂.symm, hr.2.2.2⟩))
  have hfree := fun {w} (hwa : w ≠ a) (hwb : w ≠ b) ε =>
    ksAB_free_other hG hf.cm hγ₁a' hβ₁b' hwa hwb ε
  have hboth : ∀ x, Both (c'.kempeSwap γ₁ β₁ a) t₁ t₂ x ↔ Both c' t₁ t₂ x := fun x => by
    unfold Both; rw [hfree hd.at₁.symm hd.bt₁.symm, hfree hd.at₂.symm hd.bt₂.symm]
  have hk'' : k ≤ tval (c'.kempeSwap γ₁ β₁ a) t₁ t₂ α β₁ β₂ := by
    rw [tval_eq_of (hboth α) (hboth β₁) (hboth β₂)]; exact hk'
  have hαT'' : ¬ Both (c'.kempeSwap γ₁ β₁ a) t₁ t₂ α := fun hb => hαT' ((hboth α).1 hb)
  obtain ⟨δ'', hδ''⟩ := delta57 hH hf' (fun hall => hαT'' hall.1)
  exact c57_a2 hG hd hr hup hf' hk'' hαT'' hδ'' (ksAB_free_b hG hf.cm hγ₁a' hβ₁b')
    (Or.inl (h.β₁γ₁ hd).symm) (Or.inl hr.2.1)

end Overfull

-- ===== source: jt-overfull-critical-graphs/Overfull/Fork57b.lean =====

/-!
# Fork lemma, Claim 5.7: Case 2 and the induction on `t(φ)`

If no rainbow fork has `{α, β₁, β₂} ⊆ φ̄(t₁) ∩ φ̄(t₂)`, then no rainbow fork exists.
-/

namespace Overfull

open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {a b u s₁ s₂ t₁ t₂ : V}

theorem both_swap {k : ℕ} {c : PEC G (Fin k)} {x : Fin k} : Both c t₂ t₁ x ↔ Both c t₁ t₂ x :=
  and_comm

theorem IsDelta.swap {k : ℕ} {c : PEC G (Fin k)} {α β₁ β₂ δ : Fin k}
    (h : IsDelta c a b t₁ t₂ α β₁ β₂ δ) : IsDelta c a b t₂ t₁ α β₂ β₁ δ :=
  ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.1, h.2.2.2.2.2, h.2.2.2.2.1⟩

variable (hG : IsClassTwo G) (hd : Distinct7 a b u s₁ s₂ t₁ t₂) (hH : ForkHyp G a b t₁ t₂)
  {α β₁ β₂ γ₁ γ₂ : Fin G.maxDegree} (hr : Rainbow α β₁ β₂ γ₁ γ₂) {k : ℕ}
  (hup : Up57 G a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂ k)
include hG hd hH hr hup

/-- **Claim 5.7, Case 1.** `α ∉ T` is impossible. -/
theorem c57_case1 {c : PEC G (Fin G.maxDegree)} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂)
    (hk : k ≤ tval c t₁ t₂ α β₁ β₂) (hαT : ¬ Both c t₁ t₂ α) : False := by
  obtain ⟨δ, hδ⟩ := delta57 hH h (fun hall => hαT hall.1)
  obtain ⟨η, hη⟩ := h.cm.exists_free_right
  by_cases h1 : η = β₁
  · subst h1
    exact c57_a3 hG hd hr hup h hH hk hαT hδ hη
  by_cases h2 : η = β₂
  · subst h2
    exact c57_a3 hG hd.swap hr.swap hup.swap h.swap hH.swap (by rw [tval_swap]; exact hk)
      (fun hb => hαT (both_swap.1 hb)) hδ.swap hη
  exact c57_a2 hG hd hr hup h hk hαT hδ hη (Or.inl h1) (Or.inl h2)

/-- Case 2 (b1): if `α ∈ T` and `β₁ ∉ T`, then `β₁ ∈ φ̄(a)`. -/
theorem c57_b1 {c : PEC G (Fin G.maxDegree)} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂)
    (hk : k ≤ tval c t₁ t₂ α β₁ β₂) (hαT : Both c t₁ t₂ α) (hβ₁T : ¬ Both c t₁ t₂ β₁) :
    c.IsFree a β₁ := by
  by_contra hβ₁a
  have hβ₁b : c.IsFree b β₁ := h.β₁A.resolve_left hβ₁a
  have hl := ksAB_link hG h.cm h.αa hβ₁b
  have hu : (c.kempeGraph α β₁).Reachable a u := reachable_of_col hl (Or.inl h.cbu)
  have hnr : ∀ {w}, (c.IsFree w α ∨ c.IsFree w β₁) → w ≠ a → w ≠ b →
      ¬ (c.kempeGraph α β₁).Reachable a w := fun hw hwa hwb =>
    ksAB_not_reach hG h.cm h.αa hβ₁b hw hwa hwb (Reachable.refl _)
  have hnt₁ := hnr (Or.inl hαT.1) hd.at₁.symm hd.bt₁.symm
  have hnt₂ := hnr (Or.inl hαT.2) hd.at₂.symm hd.bt₂.symm
  have hta := fun ε => kempeSwapCompl_isFree_of_reachable c α β₁ (Reachable.refl a) ε
  have htb := fun ε => kempeSwapCompl_isFree_of_reachable c α β₁ hl ε
  have hA' : ∀ ε, InA (kempeSwapCompl c α β₁ a) a b ε ↔ InA c a b ε := by
    intro ε; unfold InA; rw [hta, htb]
  have hαβ₁ := h.αβ₁ hd
  have hβ₂α := (h.αβ₂ hd).symm
  have hβ₂β₁ := (h.β₁β₂ hd).symm
  have hγ₁β₁ := (h.β₁γ₁ hd).symm
  set c' := kempeSwapCompl c α β₁ a with hc'
  have hf : IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂ :=
    ⟨h.cm.kempeSwapCompl α β₁ a, ccol_keep c h.cbu (Or.inr hl), ccol_keep c h.cus₁ (Or.inr hu),
      ccol_keep c h.cus₂ (Or.inl ⟨hβ₂α, hβ₂β₁⟩), ccol_keep c h.cst₁ (Or.inl ⟨hr.1, hγ₁β₁⟩),
      ccol_keep c h.cst₂ (Or.inl ⟨hr.2.2.1, hr.2.2.2⟩), (hta α).2 h.αa, (hA' β₁).2 h.β₁A,
      (hA' β₂).2 h.β₂A, (hA' γ₁).2 h.γ₁A, (hA' γ₂).2 h.γ₂A,
      (cfree_of_ne c hr.1 hγ₁β₁).2 h.γ₁t₂, (cfree_of_ne c hr.2.2.1 hr.2.2.2).2 h.γ₂t₁⟩
  have hbα : Both c' t₁ t₂ α ↔ Both c t₁ t₂ β₁ := by
    unfold Both; rw [cfree_flip₂ c hnt₁, cfree_flip₂ c hnt₂]
  have hbβ₁ : Both c' t₁ t₂ β₁ ↔ Both c t₁ t₂ α := by
    unfold Both; rw [cfree_flip₁ c hnt₁, cfree_flip₁ c hnt₂]
  have hbβ₂ : Both c' t₁ t₂ β₂ ↔ Both c t₁ t₂ β₂ := by
    unfold Both; rw [cfree_of_ne c hβ₂α hβ₂β₁, cfree_of_ne c hβ₂α hβ₂β₁]
  have heq := tval_exchange hαT (fun hb => hβ₁T (hbα.1 hb)) hβ₁T (hbβ₁.2 hαT) hbβ₂
  exact c57_case1 hG hd hH hr hup hf (by rw [heq]; exact hk) (fun hb => hβ₁T (hbα.1 hb))

/-- Case 2 (b2): a delta-colour is missing at `a`. -/
theorem c57_b2 {c : PEC G (Fin G.maxDegree)} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂)
    (hk : k ≤ tval c t₁ t₂ α β₁ β₂) (hαT : Both c t₁ t₂ α) (hβ₁T : ¬ Both c t₁ t₂ β₁)
    {δ : Fin G.maxDegree} (hδ : IsDelta c a b t₁ t₂ α β₁ β₂ δ) : c.IsFree a δ := by
  have hβ₁a := c57_b1 hG hd hH hr hup h hk hαT hβ₁T
  have hδ' := hδ
  obtain ⟨hδA, hδ₁, hδ₂, hδα, hδβ₁, hδβ₂⟩ := hδ
  by_contra hδa
  have hδb : c.IsFree b δ := hδA.resolve_left hδa
  have hnr : ∀ {w}, (c.IsFree w β₁ ∨ c.IsFree w δ) → w ≠ a → w ≠ b →
      ¬ (c.kempeGraph β₁ δ).Reachable a w := fun hw hwa hwb =>
    ksAB_not_reach hG h.cm hβ₁a hδb hw hwa hwb (Reachable.refl _)
  have hnt₁ := hnr (Or.inr hδ₁) hd.at₁.symm hd.bt₁.symm
  have hnt₂ := hnr (Or.inr hδ₂) hd.at₂.symm hd.bt₂.symm
  have hαβ₁ := h.αβ₁ hd
  have hβ₂β₁ := (h.β₁β₂ hd).symm
  have hγ₁β₁ := (h.β₁γ₁ hd).symm
  have hγ₁δ : γ₁ ≠ δ := fun e => h.not_free_t₁ (e ▸ hδ₁)
  have hγ₂δ : γ₂ ≠ δ := fun e => h.not_free_t₂ (e ▸ hδ₂)
  by_cases hp : (c.kempeGraph β₁ δ).Reachable a s₁
  · -- switch `β₁, δ` on all other chains: `β₁` joins `T`
    have hl := ksAB_link hG h.cm hβ₁a hδb
    have hta := fun ε => kempeSwapCompl_isFree_of_reachable c β₁ δ (Reachable.refl a) ε
    have htb := fun ε => kempeSwapCompl_isFree_of_reachable c β₁ δ hl ε
    have hA' : ∀ ε, InA (kempeSwapCompl c β₁ δ a) a b ε ↔ InA c a b ε := by
      intro ε; unfold InA; rw [hta, htb]
    set c' := kempeSwapCompl c β₁ δ a with hc'
    have hf : IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂ :=
      ⟨h.cm.kempeSwapCompl β₁ δ a, ccol_keep c h.cbu (Or.inl ⟨hαβ₁, hδα.symm⟩),
        by rw [PEC.col_symm]; exact ccol_keep c h.cs₁u (Or.inr hp),
        ccol_keep c h.cus₂ (Or.inl ⟨hβ₂β₁, hδβ₂.symm⟩),
        ccol_keep c h.cst₁ (Or.inl ⟨hγ₁β₁, hγ₁δ⟩), ccol_keep c h.cst₂ (Or.inl ⟨hr.2.2.2, hγ₂δ⟩),
        (hta α).2 h.αa, (hA' β₁).2 h.β₁A, (hA' β₂).2 h.β₂A, (hA' γ₁).2 h.γ₁A, (hA' γ₂).2 h.γ₂A,
        (cfree_of_ne c hγ₁β₁ hγ₁δ).2 h.γ₁t₂, (cfree_of_ne c hr.2.2.2 hγ₂δ).2 h.γ₂t₁⟩
    refine hup c' hf (lt_of_le_of_lt hk (tval_lt_β₁ (fun hb => ⟨?_, ?_⟩) hβ₁T
      ⟨(cfree_flip₂ c hnt₁).2 hδ₁, (cfree_flip₂ c hnt₂).2 hδ₂⟩ (fun hb => ⟨?_, ?_⟩)))
    · exact (cfree_of_ne c hαβ₁ hδα.symm).2 hb.1
    · exact (cfree_of_ne c hαβ₁ hδα.symm).2 hb.2
    · exact (cfree_of_ne c hβ₂β₁ hδβ₂.symm).2 hb.1
    · exact (cfree_of_ne c hβ₂β₁ hδβ₂.symm).2 hb.2
  · -- the chain `P_a(β₁, δ)` avoids `F`: swapping it puts `β₁` at `b`
    have hf := h.of_swapAB hG hd hβ₁a hδb hαβ₁ (kcol_keep c h.cbu (Or.inl ⟨hαβ₁, hδα.symm⟩))
      (by rw [PEC.col_symm]; exact kcol_keep c h.cs₁u (Or.inr hp))
      (kcol_keep c h.cus₂ (Or.inl ⟨hβ₂β₁, hδβ₂.symm⟩))
      (by rw [PEC.col_symm]; exact kcol_keep c h.ct₁s (Or.inr hnt₁))
      (by rw [PEC.col_symm]; exact kcol_keep c h.ct₂s (Or.inr hnt₂))
    have hfree := fun {w} (hwa : w ≠ a) (hwb : w ≠ b) ε =>
      ksAB_free_other hG h.cm hβ₁a hδb hwa hwb ε
    have hboth : ∀ x, Both (c.kempeSwap β₁ δ a) t₁ t₂ x ↔ Both c t₁ t₂ x := fun x => by
      unfold Both; rw [hfree hd.at₁.symm hd.bt₁.symm, hfree hd.at₂.symm hd.bt₂.symm]
    have := c57_b1 hG hd hH hr hup hf (by rw [tval_eq_of (hboth α) (hboth β₁) (hboth β₂)]; exact hk)
      ((hboth α).2 hαT) (fun hb => hβ₁T ((hboth β₁).1 hb))
    exact (hf.cm.ab_facts hG).1 β₁ this (ksAB_free_b hG h.cm hβ₁a hδb)

/-- Case 2 (b3): every colour missing at `b` is `β₂`. -/
theorem c57_b3 {c : PEC G (Fin G.maxDegree)} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂)
    (hk : k ≤ tval c t₁ t₂ α β₁ β₂) (hαT : Both c t₁ t₂ α) (hβ₁T : ¬ Both c t₁ t₂ β₁)
    {η : Fin G.maxDegree} (hηb : c.IsFree b η) (hηβ₂ : η ≠ β₂) : False := by
  obtain ⟨δ, hδ⟩ := delta57 hH h (fun hall => hβ₁T hall.2.1)
  have hδa := c57_b2 hG hd hH hr hup h hk hαT hβ₁T hδ
  have hβ₁a := c57_b1 hG hd hH hr hup h hk hαT hβ₁T
  have hδ' := hδ
  obtain ⟨hδA, hδ₁, hδ₂, hδα, hδβ₁, hδβ₂⟩ := hδ
  obtain ⟨hdis, -⟩ := h.cm.ab_facts hG
  have hαη : α ≠ η := fun e => hdis α h.αa (e ▸ hηb)
  have hβ₁η : β₁ ≠ η := fun e => hdis β₁ hβ₁a (e ▸ hηb)
  have hnr : ∀ {w}, (c.IsFree w δ ∨ c.IsFree w η) → w ≠ a → w ≠ b →
      ¬ (c.kempeGraph δ η).Reachable a w := fun hw hwa hwb =>
    ksAB_not_reach hG h.cm hδa hηb hw hwa hwb (Reachable.refl _)
  have hf := h.of_swapAB hG hd hδa hηb hδα.symm (kcol_keep c h.cbu (Or.inl ⟨hδα.symm, hαη⟩))
    (kcol_keep c h.cus₁ (Or.inl ⟨hδβ₁.symm, hβ₁η⟩))
    (kcol_keep c h.cus₂ (Or.inl ⟨hδβ₂.symm, hηβ₂.symm⟩))
    (by rw [PEC.col_symm]; exact kcol_keep c h.ct₁s (Or.inr (hnr (Or.inl hδ₁) hd.at₁.symm
      hd.bt₁.symm)))
    (by rw [PEC.col_symm]; exact kcol_keep c h.ct₂s (Or.inr (hnr (Or.inl hδ₂) hd.at₂.symm
      hd.bt₂.symm)))
  have hfree := fun {w} (hwa : w ≠ a) (hwb : w ≠ b) ε =>
    ksAB_free_other hG h.cm hδa hηb hwa hwb ε
  have hboth : ∀ x, Both (c.kempeSwap δ η a) t₁ t₂ x ↔ Both c t₁ t₂ x := fun x => by
    unfold Both; rw [hfree hd.at₁.symm hd.bt₁.symm, hfree hd.at₂.symm hd.bt₂.symm]
  have := c57_b2 hG hd hH hr hup hf (by rw [tval_eq_of (hboth α) (hboth β₁) (hboth β₂)]; exact hk)
    ((hboth α).2 hαT) (fun hb => hβ₁T ((hboth β₁).1 hb))
    (IsDelta.of_swapAB hG h.cm hd.at₁ hd.at₂ hd.bt₁ hd.bt₂ hδ' hδa hηb)
  exact (hf.cm.ab_facts hG).1 δ this (ksAB_free_b hG h.cm hδa hηb)

/-- **Claim 5.7, Case 2.** `α ∈ T` and `β₁ ∉ T` is impossible. -/
theorem c57_case2 {c : PEC G (Fin G.maxDegree)} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂)
    (hk : k ≤ tval c t₁ t₂ α β₁ β₂) (hαT : Both c t₁ t₂ α) (hβ₁T : ¬ Both c t₁ t₂ β₁) :
    False := by
  obtain ⟨η, hη⟩ := h.cm.exists_free_right
  have hηβ₂ : η = β₂ := by
    by_contra hne
    exact c57_b3 hG hd hH hr hup h hk hαT hβ₁T hη hne
  subst hηβ₂
  have hγ₂a : c.IsFree a γ₂ := h.γ₂A.resolve_right fun hb =>
    c57_b3 hG hd hH hr hup h hk hαT hβ₁T hb (h.β₂γ₂ hd).symm
  have hβ₂T : Both c t₁ t₂ η := by
    by_contra hn
    have := c57_b1 hG hd.swap hH.swap hr.swap hup.swap h.swap (by rw [tval_swap]; exact hk)
      (both_swap.2 hαT) (fun hb => hn (both_swap.1 hb))
    exact (h.cm.ab_facts hG).1 η this hη
  -- swap the `F`-avoiding chain `P_a(γ₂, β₂)`
  have hs₂ : (c.kempeGraph γ₂ η).Reachable t₂ s₂ :=
    (kempeGraph_adj_of_col (Or.inl h.ct₂s)).reachable
  have hu : (c.kempeGraph γ₂ η).Reachable t₂ u := reachable_of_col hs₂ (Or.inr h.cs₂u)
  have hnr : ∀ {x}, (c.kempeGraph γ₂ η).Reachable t₂ x → ¬ (c.kempeGraph γ₂ η).Reachable a x :=
    fun hx => ksAB_not_reach hG h.cm hγ₂a hη (Or.inr hβ₂T.2) hd.at₂.symm hd.bt₂.symm hx
  have hαη := h.αβ₂ hd
  have hf := h.of_swapAB hG hd hγ₂a hη hr.2.2.1.symm
    (kcol_keep c h.cbu (Or.inl ⟨hr.2.2.1.symm, hαη⟩))
    (kcol_keep c h.cus₁ (Or.inl ⟨hr.2.2.2.symm, h.β₁β₂ hd⟩))
    (kcol_keep c h.cus₂ (Or.inr (hnr hu)))
    (kcol_keep c h.cst₁ (Or.inl ⟨h.γ₁γ₂, hr.2.1⟩))
    (by rw [PEC.col_symm]; exact kcol_keep c h.ct₂s (Or.inr (hnr (Reachable.refl t₂))))
  have hfree := fun {w} (hwa : w ≠ a) (hwb : w ≠ b) ε =>
    ksAB_free_other hG h.cm hγ₂a hη hwa hwb ε
  have hboth : ∀ x, Both (c.kempeSwap γ₂ η a) t₁ t₂ x ↔ Both c t₁ t₂ x := fun x => by
    unfold Both; rw [hfree hd.at₁.symm hd.bt₁.symm, hfree hd.at₂.symm hd.bt₂.symm]
  exact c57_b3 hG hd hH hr hup hf (by rw [tval_eq_of (hboth α) (hboth β₁) (hboth η)]; exact hk)
    ((hboth α).2 hαT) (fun hb => hβ₁T ((hboth β₁).1 hb)) (ksAB_free_b hG h.cm hγ₂a hη)
    (h.β₂γ₂ hd).symm

omit hup in
/-- **Claim 5.7.** If no rainbow fork (with these colours) has `{α, β₁, β₂} ⊆ T`, then no rainbow
fork with these colours exists. -/
theorem claim57
    (hT : ∀ c : PEC G (Fin G.maxDegree), IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂ →
      Both c t₁ t₂ α → Both c t₁ t₂ β₁ → Both c t₁ t₂ β₂ → False)
    (c : PEC G (Fin G.maxDegree)) (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂) : False := by
  suffices key : ∀ n (c : PEC G (Fin G.maxDegree)), IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂ →
      3 ≤ tval c t₁ t₂ α β₁ β₂ + n → False from key 3 c h (by omega)
  intro n
  induction n with
  | zero =>
    intro c h hc
    obtain ⟨h0, h1, h2⟩ := all_of_tval (by simpa using hc)
    exact hT c h h0 h1 h2
  | succ n ih =>
    intro c h hc
    have hup : Up57 G a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂ (tval c t₁ t₂ α β₁ β₂) :=
      fun c' hf hlt => ih c' hf (by omega)
    by_cases h0 : Both c t₁ t₂ α
    · by_cases h1 : Both c t₁ t₂ β₁
      · by_cases h2 : Both c t₁ t₂ β₂
        · exact hT c h h0 h1 h2
        · exact c57_case2 hG hd.swap hH.swap hr.swap hup.swap h.swap
            (by rw [tval_swap]) (both_swap.2 h0) (fun hb => h2 (both_swap.1 hb))
      · exact c57_case2 hG hd hH hr hup h le_rfl h0 h1
    · exact c57_case1 hG hd hH hr hup h le_rfl h0

end Overfull

-- ===== source: jt-overfull-critical-graphs/Overfull/Fork58.lean =====

/-!
# Fork lemma, Claim 5.8

For rainbow forks with `{α, β₁, β₂} ⊆ φ̄(t₁) ∩ φ̄(t₂)`, we may assume that `γ₁` or `γ₂` is missing
at `b`.
-/

namespace Overfull

open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {a b u s₁ s₂ t₁ t₂ : V}

/-- `{α, β₁, β₂} ⊆ φ̄(t₁) ∩ φ̄(t₂)`. -/
def TFull {k : ℕ} (c : PEC G (Fin k)) (t₁ t₂ : V) (α β₁ β₂ : Fin k) : Prop :=
  Both c t₁ t₂ α ∧ Both c t₁ t₂ β₁ ∧ Both c t₁ t₂ β₂

/-- After swapping an `a`–`b` chain the ends keep their missing colours, so `T` stays full. -/
theorem TFull.of_swapAB (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)}
    (hd : Distinct7 a b u s₁ s₂ t₁ t₂) (hcm : IsColMinus c a b) {α β₁ β₂ θ η : Fin G.maxDegree}
    (hθ : c.IsFree a θ) (hη : c.IsFree b η) (hT : TFull c t₁ t₂ α β₁ β₂) :
    TFull (c.kempeSwap θ η a) t₁ t₂ α β₁ β₂ := by
  have h1 := fun ε => ksAB_free_other hG hcm hθ hη hd.at₁.symm hd.bt₁.symm ε
  have h2 := fun ε => ksAB_free_other hG hcm hθ hη hd.at₂.symm hd.bt₂.symm ε
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := hT
  exact ⟨⟨(h1 _).2 a1, (h2 _).2 a2⟩, ⟨(h1 _).2 b1, (h2 _).2 b2⟩, ⟨(h1 _).2 c1, (h2 _).2 c2⟩⟩

variable (hG : IsClassTwo G) (hd : Distinct7 a b u s₁ s₂ t₁ t₂)
  {α β₁ β₂ γ₁ γ₂ : Fin G.maxDegree} (hr : Rainbow α β₁ β₂ γ₁ γ₂)
  (hT1 : ∀ c' : PEC G (Fin G.maxDegree), IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂ →
    TFull c' t₁ t₂ α β₁ β₂ → c'.IsFree b γ₁ → False)
include hG hd hr hT1

/-- Claim 5.8 (a2): a colour of `A ∩ φ̄(t₁)` outside the fork colours is missing at `a`. -/
theorem c58_a2 {c : PEC G (Fin G.maxDegree)} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂)
    (hT : TFull c t₁ t₂ α β₁ β₂) (hγ₁a : c.IsFree a γ₁) {δ : Fin G.maxDegree}
    (hδA : InA c a b δ) (hδ₁ : c.IsFree t₁ δ) (hδβ₁ : δ ≠ β₁) (hδβ₂ : δ ≠ β₂)
    (hδγ₂ : δ ≠ γ₂) : c.IsFree a δ := by
  by_contra hδa
  have hδb : c.IsFree b δ := hδA.resolve_left hδa
  obtain ⟨hdis, -⟩ := h.cm.ab_facts hG
  have hαδ : α ≠ δ := fun e => hdis α h.αa (e ▸ hδb)
  have hnt₁ : ¬ (c.kempeGraph γ₁ δ).Reachable a t₁ :=
    ksAB_not_reach hG h.cm hγ₁a hδb (Or.inr hδ₁) hd.at₁.symm hd.bt₁.symm (Reachable.refl t₁)
  have hf := h.of_swapAB hG hd hγ₁a hδb hr.1.symm
    (kcol_keep c h.cbu (Or.inl ⟨hr.1.symm, hαδ⟩))
    (kcol_keep c h.cus₁ (Or.inl ⟨h.β₁γ₁ hd, hδβ₁.symm⟩))
    (kcol_keep c h.cus₂ (Or.inl ⟨hr.2.1.symm, hδβ₂.symm⟩))
    (by rw [PEC.col_symm]; exact kcol_keep c h.ct₁s (Or.inr hnt₁))
    (kcol_keep c h.cst₂ (Or.inl ⟨h.γ₁γ₂.symm, hδγ₂.symm⟩))
  exact hT1 _ hf (hT.of_swapAB hG hd h.cm hγ₁a hδb) (ksAB_free_b hG h.cm hγ₁a hδb)

/-- **Claim 5.8.** Given that forks with `γ₁ ∈ φ̄(b)` or `γ₂ ∈ φ̄(b)` are impossible, every rainbow
fork with `T` full is impossible. -/
theorem claim58 (hH : ForkHyp G a b t₁ t₂)
    (hT2 : ∀ c' : PEC G (Fin G.maxDegree), IsFork c' a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂ →
      TFull c' t₁ t₂ α β₁ β₂ → c'.IsFree b γ₂ → False)
    {c : PEC G (Fin G.maxDegree)} (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂)
    (hT : TFull c t₁ t₂ α β₁ β₂) : False := by
  by_cases hγ₁b : c.IsFree b γ₁
  · exact hT1 c h hT hγ₁b
  by_cases hγ₂b : c.IsFree b γ₂
  · exact hT2 c h hT hγ₂b
  have hγ₁a : c.IsFree a γ₁ := h.γ₁A.resolve_right hγ₁b
  have hγ₂a : c.IsFree a γ₂ := h.γ₂A.resolve_right hγ₂b
  obtain ⟨hdis, -⟩ := h.cm.ab_facts hG
  -- (a1) `β₁, β₂ ∈ φ̄(a)`
  have hβ₁a : c.IsFree a β₁ := by
    by_contra hn
    have hb : c.IsFree b β₁ := h.β₁A.resolve_left hn
    have hs₁ : (c.kempeGraph γ₁ β₁).Reachable t₁ s₁ :=
      (kempeGraph_adj_of_col (Or.inl h.ct₁s)).reachable
    have hu : (c.kempeGraph γ₁ β₁).Reachable t₁ u := reachable_of_col hs₁ (Or.inr h.cs₁u)
    have hnr : ∀ {x}, (c.kempeGraph γ₁ β₁).Reachable t₁ x →
        ¬ (c.kempeGraph γ₁ β₁).Reachable a x := fun hx =>
      ksAB_not_reach hG h.cm hγ₁a hb (Or.inr hT.2.1.1) hd.at₁.symm hd.bt₁.symm hx
    have hf := h.of_swapAB hG hd hγ₁a hb hr.1.symm
      (kcol_keep c h.cbu (Or.inl ⟨hr.1.symm, h.αβ₁ hd⟩)) (kcol_keep c h.cus₁ (Or.inr (hnr hu)))
      (kcol_keep c h.cus₂ (Or.inl ⟨hr.2.1.symm, (h.β₁β₂ hd).symm⟩))
      (by rw [PEC.col_symm]; exact kcol_keep c h.ct₁s (Or.inr (hnr (Reachable.refl t₁))))
      (kcol_keep c h.cst₂ (Or.inl ⟨h.γ₁γ₂.symm, hr.2.2.2⟩))
    exact hT1 _ hf (hT.of_swapAB hG hd h.cm hγ₁a hb) (ksAB_free_b hG h.cm hγ₁a hb)
  have hβ₂a : c.IsFree a β₂ := by
    by_contra hn
    have hb : c.IsFree b β₂ := h.β₂A.resolve_left hn
    have hs₂ : (c.kempeGraph γ₂ β₂).Reachable t₂ s₂ :=
      (kempeGraph_adj_of_col (Or.inl h.ct₂s)).reachable
    have hu : (c.kempeGraph γ₂ β₂).Reachable t₂ u := reachable_of_col hs₂ (Or.inr h.cs₂u)
    have hnr : ∀ {x}, (c.kempeGraph γ₂ β₂).Reachable t₂ x →
        ¬ (c.kempeGraph γ₂ β₂).Reachable a x := fun hx =>
      ksAB_not_reach hG h.cm hγ₂a hb (Or.inr hT.2.2.2) hd.at₂.symm hd.bt₂.symm hx
    have hf := h.of_swapAB hG hd hγ₂a hb hr.2.2.1.symm
      (kcol_keep c h.cbu (Or.inl ⟨hr.2.2.1.symm, h.αβ₂ hd⟩))
      (kcol_keep c h.cus₁ (Or.inl ⟨hr.2.2.2.symm, h.β₁β₂ hd⟩))
      (kcol_keep c h.cus₂ (Or.inr (hnr hu))) (kcol_keep c h.cst₁ (Or.inl ⟨h.γ₁γ₂, hr.2.1⟩))
      (by rw [PEC.col_symm]; exact kcol_keep c h.ct₂s (Or.inr (hnr (Reachable.refl t₂))))
    exact hT2 _ hf (hT.of_swapAB hG hd h.cm hγ₂a hb) (ksAB_free_b hG h.cm hγ₂a hb)
  -- a colour `δ ∈ A ∩ φ̄(t₁)` outside the fork colours
  obtain ⟨δ, hδα, hδβ₁, hδβ₂, hδγ₂, hδA, hδ₁⟩ := (hH c h.cm).2.1 α β₁ β₂ γ₂
  have hδa := c58_a2 hG hd hr hT1 h hT hγ₁a hδA hδ₁ hδβ₁ hδβ₂ hδγ₂
  -- (a3) a colour missing at `b`
  obtain ⟨η, hηb⟩ := h.cm.exists_free_right
  have hne : ∀ {x}, c.IsFree a x → x ≠ η := fun hx e => hdis _ hx (e ▸ hηb)
  have hf := h.of_swapAB hG hd hδa hηb hδα.symm
    (kcol_keep c h.cbu (Or.inl ⟨hδα.symm, hne h.αa⟩))
    (kcol_keep c h.cus₁ (Or.inl ⟨hδβ₁.symm, hne hβ₁a⟩))
    (kcol_keep c h.cus₂ (Or.inl ⟨hδβ₂.symm, hne hβ₂a⟩))
    (kcol_keep c h.cst₁ (Or.inl ⟨fun e => h.not_free_t₁ (by rw [e]; exact hδ₁), hne hγ₁a⟩))
    (kcol_keep c h.cst₂ (Or.inl ⟨hδγ₂.symm, hne hγ₂a⟩))
  have hδa' := c58_a2 hG hd hr hT1 hf (hT.of_swapAB hG hd h.cm hδa hηb)
    ((ksAB_free_a_of_ne hG h.cm hδa hηb (fun e => h.not_free_t₁ (by rw [e]; exact hδ₁)) (hne hγ₁a)).2 hγ₁a)
    ((ksAB_inA hG h.cm hδa hηb δ).2 hδA)
    ((ksAB_free_other hG h.cm hδa hηb hd.at₁.symm hd.bt₁.symm δ).2 hδ₁) hδβ₁ hδβ₂ hδγ₂
  exact (hf.cm.ab_facts hG).1 δ hδa' (ksAB_free_b hG h.cm hδa hηb)

end Overfull

-- ===== source: jt-overfull-critical-graphs/Overfull/ForkFinal.lean =====

/-!
# Fork lemma: the final configuration

Cao–Chen (2020), end of §5.3. From the colouring `φ₂` of Claim 5.9 (`FinalCfg`), colour `ab` by
`α`, `bu` by `β₁` and uncolour `us₁`; after a few Kempe changes the whole graph gets coloured with
`Δ` colours, which is impossible for a class-two graph.
-/

namespace Overfull

open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {a b u s₁ s₂ t₁ t₂ : V}

/-- A colouring of `G − xy` with a colour missing at both `x` and `y` is impossible. -/
theorem close_uncol (hG : IsClassTwo G) {d : PEC G (Fin G.maxDegree)} {x y : V}
    (hcm : IsColMinus d x y) {θ : Fin G.maxDegree} (hx : d.IsFree x θ) (hy : d.IsFree y θ) :
    False := by
  refine not_total_of_classTwo hG (d.setEdge θ hcm.adj hx hy) fun p q hpq => ?_
  by_cases h : (p = x ∧ q = y) ∨ (p = y ∧ q = x)
  · rw [setEdge_col]
    unfold updFun
    rw [if_pos h]
    exact Option.some_ne_none _
  · refine extends_setEdge d θ hcm.adj hx hy p q (hcm.total p q hpq fun he => h ?_)
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

/-- Recolour `bu` (coloured `β`, with `β` missing at `s`) by a colour missing at `b` and `u`, then
colour `us` by `β`: impossible. -/
theorem close_bu (hG : IsClassTwo G) {d : PEC G (Fin G.maxDegree)} {b u s : V}
    (hcm : IsColMinus d u s) (hbs : b ≠ s) {β θ : Fin G.maxDegree} (hbu : d.col b u = some β)
    (hs : d.IsFree s β) (hb : d.IsFree b θ) (hu : d.IsFree u θ) : False := by
  have hadj : G.Adj u b := (d.col_adj hbu).symm
  have hub : d.col u b = some β := by rw [d.col_symm]; exact hbu
  set d' := d.setEdge θ hadj hu hb
  have hus : u ≠ s := hcm.adj.ne
  have hcm' : IsColMinus d' u s :=
    ⟨hcm.adj, by
      rw [setEdge_col, updFun_of_ne _ (by tauto)]
      exact hcm.uncol,
      fun p q hpq hne => extends_setEdge d θ hadj hu hb p q (hcm.total p q hpq hne)⟩
  exact close_uncol hG hcm' (isFree_setEdge_old d θ hadj hu hb hub)
    ((isFree_setEdge_of_ne d θ hadj hu hb hus.symm hbs.symm β).2 hs)

/-- Reachability passes to a colouring that agrees on all `α`/`β`-edges of the first one. -/
theorem reachable_mono_of_agree {k : ℕ} {d d' : PEC G (Fin k)} {α β : Fin k}
    (hag : ∀ x y, (d'.col x y = some α ∨ d'.col x y = some β) → d.col x y = d'.col x y) {p q : V}
    (h : (d'.kempeGraph α β).Reachable p q) : (d.kempeGraph α β).Reachable p q := by
  refine h.mono ?_
  intro x y hxy
  exact ⟨hxy.1, by rw [hag x y hxy.2]; exact hxy.2⟩

/-- **Claim 5.10 pattern.** For a colouring of `G − us₁` with `θ` missing at `u` and `β₁` missing at
`s₁` and `t₁`, and `s₁t₁` coloured `η`: `u` reaches `t₁` by a `(θ, η)`-chain. -/
theorem reach_t₁ (hG : IsClassTwo G) {d : PEC G (Fin G.maxDegree)} {u s₁ t₁ : V}
    (hcm : IsColMinus d u s₁) (hut₁ : u ≠ t₁) {θ η β : Fin G.maxDegree}
    (hst : d.col s₁ t₁ = some η) (hβη : β ≠ η) (hβθ : β ≠ θ) (hu : d.IsFree u θ)
    (hs : d.IsFree s₁ β) (ht : d.IsFree t₁ β) : (d.kempeGraph θ η).Reachable u t₁ := by
  have hadj : G.Adj s₁ t₁ := d.col_adj hst
  set d' := d.setEdge β hadj hs ht
  have hus : u ≠ s₁ := hcm.adj.ne
  have hcm' : IsColMinus d' u s₁ :=
    ⟨hcm.adj, by
      rw [setEdge_col, updFun_of_ne _ (by have := hadj.ne; tauto)]
      exact hcm.uncol,
      fun p q hpq hne => extends_setEdge d β hadj hs ht p q (hcm.total p q hpq hne)⟩
  have hu' : d'.IsFree u θ := (isFree_setEdge_of_ne d β hadj hs ht hus hut₁ θ).2 hu
  have hs' : d'.IsFree s₁ η := isFree_setEdge_old d β hadj hs ht hst
  have hl := (hcm'.ab_facts hG).2 θ η hu' hs'
  have hl' : (d.kempeGraph θ η).Reachable u s₁ := reachable_mono_of_agree (fun x y hxy => by
    by_cases hp : (x = s₁ ∧ y = t₁) ∨ (x = t₁ ∧ y = s₁)
    · exfalso
      rw [setEdge_col] at hxy
      unfold updFun at hxy
      rw [if_pos hp] at hxy
      rcases hxy with h | h <;> simp only [Option.some.injEq] at h
      · exact hβθ h
      · exact hβη h
    · rw [setEdge_col, updFun_of_ne _ hp]) hl
  exact reachable_of_col hl' (Or.inr hst)

/-- The colouring `φ₂` of Claim 5.9. -/
structure FinalCfg {k : ℕ} (c : PEC G (Fin k)) (a b u s₁ s₂ t₁ t₂ : V) (α β₁ β₂ γ₂ : Fin k) :
    Prop where
  cm : IsColMinus c a b
  cbu : c.col b u = some α
  cus₁ : c.col u s₁ = some β₁
  cus₂ : c.col u s₂ = some β₂
  cst₁ : c.col s₁ t₁ = some β₂
  cst₂ : c.col s₂ t₂ = some γ₂
  αa : c.IsFree a α
  β₁b : c.IsFree b β₁
  β₂A : InA c a b β₂
  γ₂A : InA c a b γ₂
  t₁α : c.IsFree t₁ α
  t₁β₁ : c.IsFree t₁ β₁
  t₁γ₂ : c.IsFree t₁ γ₂
  t₂α : c.IsFree t₂ α
  t₂β₁ : c.IsFree t₂ β₁
  t₂β₂ : c.IsFree t₂ β₂

set_option maxHeartbeats 1600000 in
/-- Moving the uncoloured edge: `ab := α`, `bu := β₁`, `us₁` uncoloured. -/
theorem FinalCfg.exists_psi {k : ℕ} {c : PEC G (Fin k)} {α β₁ β₂ γ₂ : Fin k}
    (hd : Distinct7 a b u s₁ s₂ t₁ t₂) (h : FinalCfg c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₂)
    (hαβ₁ : α ≠ β₁) :
    ∃ ψ : PEC G (Fin k), IsColMinus ψ u s₁ ∧ ψ.col a b = some α ∧ ψ.col b u = some β₁ ∧
      ψ.col u s₂ = some β₂ ∧ ψ.col s₁ t₁ = some β₂ ∧ ψ.col s₂ t₂ = some γ₂ ∧
      ψ.IsFree u α ∧ ψ.IsFree s₁ β₁ ∧ (∀ ε, ψ.IsFree t₁ ε ↔ c.IsFree t₁ ε) ∧
      (∀ ε, ψ.IsFree t₂ ε ↔ c.IsFree t₂ ε) ∧
      (∀ ε, ε ≠ α → ε ≠ β₁ → ((ψ.IsFree a ε ↔ c.IsFree a ε) ∧ (ψ.IsFree b ε ↔ c.IsFree b ε))) := by
  have hbu : b ≠ u := hd.bu
  have hus₁ : u ≠ s₁ := hd.us₁
  have hc1bu : (unsetEdge c u s₁).col b u = some α := by
    rw [unsetEdge_col_of_ne c (by have := hd.bs₁; tauto)]; exact h.cbu
  have ha2 : (unsetEdge (unsetEdge c u s₁) b u).IsFree a α :=
    (isFree_unsetEdge_of_ne _ hd.ab hd.au α).2 ((isFree_unsetEdge_of_ne c hd.au hd.as₁ α).2 h.αa)
  have hb2 : (unsetEdge (unsetEdge c u s₁) b u).IsFree b α :=
    (isFree_unsetEdge_left _ hbu hc1bu α).2 (Or.inl rfl)
  set c3 := (unsetEdge (unsetEdge c u s₁) b u).setEdge α h.cm.adj ha2 hb2
  have hb3 : c3.IsFree b β₁ := by
    intro w hw
    rw [setEdge_col] at hw
    unfold updFun at hw
    split_ifs at hw with hp
    · exact hαβ₁ (Option.some_injective _ hw)
    · have hb2' : (unsetEdge (unsetEdge c u s₁) b u).IsFree b β₁ :=
        (isFree_unsetEdge_left _ hbu hc1bu β₁).2
          (Or.inr ((isFree_unsetEdge_of_ne c hbu hd.bs₁ β₁).2 h.β₁b))
      exact hb2' w hw
  have hu3 : c3.IsFree u β₁ := by
    intro w hw
    rw [setEdge_col_of_ne_left _ α h.cm.adj ha2 hb2 hd.au.symm hbu.symm] at hw
    have hu1 : (unsetEdge c u s₁).IsFree u β₁ := (isFree_unsetEdge_left c hus₁ h.cus₁ β₁).2
      (Or.inl rfl)
    exact ((isFree_unsetEdge_right _ hbu hc1bu β₁).2 (Or.inr hu1)) w hw
  set ψ := c3.setEdge β₁ (c.col_adj h.cbu) hb3 hu3
  have hcol : ∀ x y, ψ.col x y = if (x = b ∧ y = u) ∨ (x = u ∧ y = b) then some β₁ else
      if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then some α else
      if (x = b ∧ y = u) ∨ (x = u ∧ y = b) then none else
      if (x = u ∧ y = s₁) ∨ (x = s₁ ∧ y = u) then none else c.col x y := fun x y => rfl
  have hoff : ∀ x y, ¬ ((x = b ∧ y = u) ∨ (x = u ∧ y = b)) → ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) →
      ¬ ((x = u ∧ y = s₁) ∨ (x = s₁ ∧ y = u)) → ψ.col x y = c.col x y := by
    intro x y h1 h2 h3
    rw [hcol, if_neg h1, if_neg h2, if_neg h1, if_neg h3]
  have hd' := hd
  obtain ⟨ab, au, as₁, as₂, at₁, at₂, bu, bs₁, bs₂, bt₁, bt₂, us₁, us₂, ut₁, ut₂, s₁s₂, s₁t₁,
    s₁t₂, s₂t₁, s₂t₂, t₁t₂⟩ := hd'
  -- vertices other than `a, b, u, s₁` keep all their edges
  have hfar : ∀ w, w ≠ a → w ≠ b → w ≠ u → w ≠ s₁ → ∀ ε, ψ.IsFree w ε ↔ c.IsFree w ε := by
    intro w h1 h2 h3 h4 ε
    constructor <;> intro hw x hx
    · exact hw x (by rw [hoff w x (by tauto) (by tauto) (by tauto)]; exact hx)
    · rw [hoff w x (by tauto) (by tauto) (by tauto)] at hx
      exact hw x hx
  refine ⟨ψ, ⟨c.col_adj h.cus₁, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hfar t₁ at₁.symm bt₁.symm ut₁.symm s₁t₁.symm, hfar t₂ at₂.symm bt₂.symm ut₂.symm s₁t₂.symm, ?_⟩
  · rw [hcol, if_neg (by tauto), if_neg (by tauto), if_neg (by tauto), if_pos (Or.inl ⟨rfl, rfl⟩)]
  · intro x y hxy hne
    rw [hcol]
    split_ifs with h1 h2 h3
    · exact Option.some_ne_none _
    · exact Option.some_ne_none _
    · exact absurd (by rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Sym2.eq_swap]) hne
    · refine h.cm.total x y hxy fun he => h2 ?_
      rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
  · rw [hcol, if_neg (by tauto), if_pos (Or.inl ⟨rfl, rfl⟩)]
  · rw [hcol, if_pos (Or.inl ⟨rfl, rfl⟩)]
  · rw [hoff u s₂ (by tauto) (by tauto) (by tauto)]; exact h.cus₂
  · rw [hoff s₁ t₁ (by tauto) (by tauto) (by tauto)]; exact h.cst₁
  · rw [hoff s₂ t₂ (by tauto) (by tauto) (by tauto)]; exact h.cst₂
  · intro w hw
    by_cases hwb : w = b
    · subst hwb
      rw [hcol, if_pos (Or.inr ⟨rfl, rfl⟩)] at hw
      exact hαβ₁ (Option.some_injective _ hw).symm
    by_cases hws : w = s₁
    · subst hws
      rw [hcol, if_neg (by tauto), if_neg (by tauto), if_neg (by tauto),
        if_pos (Or.inl ⟨rfl, rfl⟩)] at hw
      cases hw
    rw [hoff u w (by tauto) (by tauto) (by tauto)] at hw
    have hub : c.col u b = some α := by rw [c.col_symm]; exact h.cbu
    exact hwb (c.col_proper hw hub)
  · intro w hw
    by_cases hwu : w = u
    · subst hwu
      rw [hcol, if_neg (by tauto), if_neg (by tauto), if_neg (by tauto),
        if_pos (Or.inr ⟨rfl, rfl⟩)] at hw
      cases hw
    rw [hoff s₁ w (by tauto) (by tauto) (by tauto)] at hw
    have hsu : c.col s₁ u = some β₁ := by rw [c.col_symm]; exact h.cus₁
    exact hwu (c.col_proper hw hsu)
  · intro ε hεα hεβ₁
    constructor
    · constructor <;> intro hw x hx
      · by_cases hxb : x = b
        · subst hxb; rw [h.cm.uncol] at hx; cases hx
        · exact hw x (by rw [hoff a x (by tauto) (by tauto) (by tauto)]; exact hx)
      · by_cases hxb : x = b
        · subst hxb
          rw [hcol, if_neg (by tauto), if_pos (Or.inl ⟨rfl, rfl⟩)] at hx
          exact hεα (Option.some_injective _ hx).symm
        · rw [hoff a x (by tauto) (by tauto) (by tauto)] at hx
          exact hw x hx
    · constructor <;> intro hw x hx
      · by_cases hxu : x = u
        · subst hxu; rw [h.cbu] at hx; exact hεα (Option.some_injective _ hx).symm
        by_cases hxa : x = a
        · subst hxa; rw [c.col_symm, h.cm.uncol] at hx; cases hx
        exact hw x (by rw [hoff b x (by tauto) (by tauto) (by tauto)]; exact hx)
      · by_cases hxu : x = u
        · subst hxu
          rw [hcol, if_pos (Or.inl ⟨rfl, rfl⟩)] at hx
          exact hεβ₁ (Option.some_injective _ hx).symm
        by_cases hxa : x = a
        · subst hxa
          rw [hcol, if_neg (by tauto), if_pos (Or.inr ⟨rfl, rfl⟩)] at hx
          exact hεα (Option.some_injective _ hx).symm
        rw [hoff b x (by tauto) (by tauto) (by tauto)] at hx
        exact hw x hx

end Overfull

-- ===== source: jt-overfull-critical-graphs/Overfull/ForkFinal2.lean =====

/-!
# Fork lemma: the final contradiction

Cao–Chen (2020), Claim 5.10 and the two final cases.
-/

namespace Overfull

open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {a b u s₁ s₂ t₁ t₂ : V}

set_option maxHeartbeats 4000000 in
/-- **The final configuration is impossible.** -/
theorem FinalCfg.contra (hG : IsClassTwo G) (hd : Distinct7 a b u s₁ s₂ t₁ t₂)
    {c : PEC G (Fin G.maxDegree)} {α β₁ β₂ γ₂ : Fin G.maxDegree}
    (h : FinalCfg c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₂) (hγ₂α : γ₂ ≠ α) (hγ₂β₁ : γ₂ ≠ β₁) : False := by
  have hub : c.col u b = some α := by rw [c.col_symm]; exact h.cbu
  have hαβ₁ : α ≠ β₁ := by rintro rfl; exact hd.bs₁ (c.col_proper hub h.cus₁)
  have hαβ₂ : α ≠ β₂ := by rintro rfl; exact hd.bs₂ (c.col_proper hub h.cus₂)
  have hβ₁β₂ : β₁ ≠ β₂ := by rintro rfl; exact hd.s₁s₂ (c.col_proper h.cus₁ h.cus₂)
  have hβ₂γ₂ : β₂ ≠ γ₂ := by
    rintro rfl
    have : c.col s₂ u = some β₂ := by rw [c.col_symm]; exact h.cus₂
    exact hd.ut₂ (c.col_proper this h.cst₂)
  obtain ⟨ψ, hcm, hab, hbu, hus₂, hst₁, hst₂, hu, hs₁, ht₁, ht₂, hab'⟩ := h.exists_psi hd hαβ₁
  have ψt₁α := (ht₁ α).2 h.t₁α
  have ψt₁β₁ := (ht₁ β₁).2 h.t₁β₁
  have ψt₁γ₂ := (ht₁ γ₂).2 h.t₁γ₂
  have ψt₂α := (ht₂ α).2 h.t₂α
  have ψt₂β₁ := (ht₂ β₁).2 h.t₂β₁
  have ψt₂β₂ := (ht₂ β₂).2 h.t₂β₂
  have hβ₂ab : ψ.IsFree a β₂ ∨ ψ.IsFree b β₂ := by
    obtain ⟨h1, h2⟩ := hab' β₂ hαβ₂.symm hβ₁β₂.symm
    exact h.β₂A.elim (fun x => Or.inl (h1.2 x)) (fun x => Or.inr (h2.2 x))
  have hγ₂ab : ψ.IsFree a γ₂ ∨ ψ.IsFree b γ₂ := by
    obtain ⟨h1, h2⟩ := hab' γ₂ hγ₂α hγ₂β₁
    exact h.γ₂A.elim (fun x => Or.inl (h1.2 x)) (fun x => Or.inr (h2.2 x))
  -- Claim 5.10: `u` reaches `t₁` by an `(α, β₂)`-chain
  have hr10 : (ψ.kempeGraph α β₂).Reachable u t₁ :=
    reach_t₁ hG hcm hd.ut₁ hst₁ hβ₁β₂ hαβ₁.symm hu hs₁ ψt₁β₁
  have hlab : (ψ.kempeGraph α β₂).Reachable a b :=
    (kempeGraph_adj_of_col (Or.inl hab)).reachable
  have hnau : ¬ (ψ.kempeGraph α β₂).Reachable a u := by
    intro r
    rcases hβ₂ab with ha | hb
    · exact not_three_linked ψ hd.ut₁ hd.au.symm hd.at₁.symm (Or.inl hu) (Or.inl ψt₁α)
        (Or.inr ha) hr10 r.symm
    · exact not_three_linked ψ hd.ut₁ hd.bu.symm hd.bt₁.symm (Or.inl hu) (Or.inl ψt₁α)
        (Or.inr hb) hr10 (r.symm.trans hlab)
  -- `β₂` is missing at `a` (otherwise `G` gets coloured)
  have ha2 : ψ.IsFree a β₂ := by
    by_contra hna
    have hb := hβ₂ab.resolve_left hna
    exact close_bu hG (hcm.kempeSwap α β₂ a) hd.bs₁ (kcol_keep ψ hbu (Or.inl ⟨hαβ₁.symm, hβ₁β₂⟩))
      ((kfree_of_ne ψ hαβ₁.symm hβ₁β₂).2 hs₁) ((kfree_flip₂ ψ hlab).2 hb)
      ((kfree_off ψ hnau α).2 hu)
  -- `ψ₁`: swap the `(α, β₂)`-chain through `ab`
  have hnat₁ : ¬ (ψ.kempeGraph α β₂).Reachable a t₁ := fun r => hnau (r.trans hr10.symm)
  have hnas₁ : ¬ (ψ.kempeGraph α β₂).Reachable a s₁ := fun r =>
    hnat₁ (reachable_of_col r (Or.inr hst₁))
  have hnat₂ : ¬ (ψ.kempeGraph α β₂).Reachable a t₂ := fun r =>
    hd.at₂ (eq_of_reachable_of_free_both ψ ψt₂α ψt₂β₂ r.symm)
  set ψ1 := ψ.kempeSwap α β₂ a with hψ1
  have hcm1 : IsColMinus ψ1 u s₁ := hcm.kempeSwap α β₂ a
  have ψ1ab : ψ1.col a b = some β₂ := kcol_flip₁ ψ hab (Reachable.refl a)
  have ψ1bu : ψ1.col b u = some β₁ := kcol_keep ψ hbu (Or.inl ⟨hαβ₁.symm, hβ₁β₂⟩)
  have ψ1us₂ : ψ1.col u s₂ = some β₂ := kcol_keep ψ hus₂ (Or.inr hnau)
  have ψ1st₁ : ψ1.col s₁ t₁ = some β₂ := kcol_keep ψ hst₁ (Or.inr hnas₁)
  have ψ1st₂ : ψ1.col s₂ t₂ = some γ₂ := kcol_keep ψ hst₂ (Or.inl ⟨hγ₂α, hβ₂γ₂.symm⟩)
  have ψ1u : ψ1.IsFree u α := (kfree_off ψ hnau α).2 hu
  have ψ1s₁ : ψ1.IsFree s₁ β₁ := (kfree_of_ne ψ hαβ₁.symm hβ₁β₂).2 hs₁
  have ψ1t₁ := kfree_off ψ hnat₁
  have ψ1t₂ := kfree_off ψ hnat₂
  have ψ1aα : ψ1.IsFree a α := (kfree_flip₂ ψ (Reachable.refl a)).2 ha2
  have ψ1γ₂ : ψ1.IsFree a γ₂ ∨ ψ1.IsFree b γ₂ :=
    hγ₂ab.elim (fun x => Or.inl ((kfree_of_ne ψ hγ₂α hβ₂γ₂.symm).2 x))
      (fun x => Or.inr ((kfree_of_ne ψ hγ₂α hβ₂γ₂.symm).2 x))
  -- `ψ₂`: swap the `(α, β₁)`-chain of `a`
  have hl2 := (hcm1.ab_facts hG).2 α β₁ ψ1u ψ1s₁
  have hub2 : (ψ1.kempeGraph α β₁).Reachable u b :=
    (kempeGraph_adj_of_col (Or.inr (by rw [ψ1.col_symm]; exact ψ1bu))).reachable
  have hnau2 : ¬ (ψ1.kempeGraph α β₁).Reachable a u := fun r =>
    not_three_linked ψ1 hd.au hd.as₁ hd.us₁ (Or.inl ψ1aα) (Or.inl ψ1u) (Or.inr ψ1s₁) r
      (r.trans hl2)
  have hnab2 : ¬ (ψ1.kempeGraph α β₁).Reachable a b := fun r => hnau2 (r.trans hub2.symm)
  have hnas₁2 : ¬ (ψ1.kempeGraph α β₁).Reachable a s₁ := fun r => hnau2 (r.trans hl2.symm)
  have ψ1t₁α : ψ1.IsFree t₁ α := (ψ1t₁ α).2 ψt₁α
  have ψ1t₁β₁ : ψ1.IsFree t₁ β₁ := (ψ1t₁ β₁).2 ψt₁β₁
  have ψ1t₂α : ψ1.IsFree t₂ α := (ψ1t₂ α).2 ψt₂α
  have ψ1t₂β₁ : ψ1.IsFree t₂ β₁ := (ψ1t₂ β₁).2 ψt₂β₁
  have hnat₁2 : ¬ (ψ1.kempeGraph α β₁).Reachable a t₁ := fun r =>
    hd.at₁ (eq_of_reachable_of_free_both ψ1 ψ1t₁α ψ1t₁β₁ r.symm)
  have hnat₂2 : ¬ (ψ1.kempeGraph α β₁).Reachable a t₂ := fun r =>
    hd.at₂ (eq_of_reachable_of_free_both ψ1 ψ1t₂α ψ1t₂β₁ r.symm)
  set ψ2 := ψ1.kempeSwap α β₁ a with hψ2
  have hcm2 : IsColMinus ψ2 u s₁ := hcm1.kempeSwap α β₁ a
  have ψ2aβ₁ : ψ2.IsFree a β₁ := (kfree_flip₁ ψ1 (Reachable.refl a)).2 ψ1aα
  have ψ2ab : ψ2.col a b = some β₂ := kcol_keep ψ1 ψ1ab (Or.inl ⟨hαβ₂.symm, hβ₁β₂.symm⟩)
  have ψ2bu : ψ2.col b u = some β₁ := kcol_keep ψ1 ψ1bu (Or.inr hnab2)
  have ψ2us₂ : ψ2.col u s₂ = some β₂ := kcol_keep ψ1 ψ1us₂ (Or.inl ⟨hαβ₂.symm, hβ₁β₂.symm⟩)
  have ψ2st₁ : ψ2.col s₁ t₁ = some β₂ := kcol_keep ψ1 ψ1st₁ (Or.inl ⟨hαβ₂.symm, hβ₁β₂.symm⟩)
  have ψ2st₂ : ψ2.col s₂ t₂ = some γ₂ := kcol_keep ψ1 ψ1st₂ (Or.inl ⟨hγ₂α, hγ₂β₁⟩)
  have ψ2u : ψ2.IsFree u α := (kfree_off ψ1 hnau2 α).2 ψ1u
  have ψ2s₁ : ψ2.IsFree s₁ β₁ := (kfree_off ψ1 hnas₁2 β₁).2 ψ1s₁
  have ψ2t₁ := kfree_off ψ1 hnat₁2
  have ψ2t₂ := kfree_off ψ1 hnat₂2
  have ψ2t₁α : ψ2.IsFree t₁ α := (ψ2t₁ α).2 ψ1t₁α
  have ψ2t₁β₁ : ψ2.IsFree t₁ β₁ := (ψ2t₁ β₁).2 ψ1t₁β₁
  have ψ2t₁γ₂ : ψ2.IsFree t₁ γ₂ := (ψ2t₁ γ₂).2 ((ψ1t₁ γ₂).2 ψt₁γ₂)
  have ψ2t₂α : ψ2.IsFree t₂ α := (ψ2t₂ α).2 ψ1t₂α
  have ψ2t₂β₂ : ψ2.IsFree t₂ β₂ := (ψ2t₂ β₂).2 ((ψ1t₂ β₂).2 ψt₂β₂)
  have ψ2γ₂ : ψ2.IsFree a γ₂ ∨ ψ2.IsFree b γ₂ :=
    ψ1γ₂.elim (fun x => Or.inl ((kfree_of_ne ψ1 hγ₂α hγ₂β₁).2 x))
      (fun x => Or.inr ((kfree_of_ne ψ1 hγ₂α hγ₂β₁).2 x))
  by_cases hQ : ∃ z, (z = a ∨ z = b) ∧ (ψ2.kempeGraph α γ₂).Reachable u z ∧
      (ψ2.IsFree z α ∨ ψ2.IsFree z γ₂)
  · -- Case 2: the `(α, γ₂)`-chain of `u` ends at `a` or `b`
    obtain ⟨z, hz, hrz, hzf⟩ := hQ
    have hzu : z ≠ u := by rcases hz with rfl | rfl; exacts [hd.au, hd.bu]
    have hzt₂ : z ≠ t₂ := by rcases hz with rfl | rfl; exacts [hd.at₂, hd.bt₂]
    have hnut₂ : ¬ (ψ2.kempeGraph α γ₂).Reachable u t₂ := fun r =>
      not_three_linked ψ2 hzu.symm hd.ut₂ hzt₂ (Or.inl ψ2u) hzf (Or.inl ψ2t₂α) hrz r
    have ht₂s₂ : ψ2.col t₂ s₂ = some γ₂ := by rw [ψ2.col_symm]; exact ψ2st₂
    have hnt₁3 : ¬ (ψ2.kempeGraph α γ₂).Reachable t₂ t₁ := fun r =>
      hd.t₁t₂.symm (eq_of_reachable_of_free_both ψ2 ψ2t₁α ψ2t₁γ₂ r.symm)
    set ψ3 := ψ2.kempeSwap α γ₂ t₂ with hψ3
    have hcm3 : IsColMinus ψ3 u s₁ := hcm2.kempeSwap α γ₂ t₂
    have ψ3ts : ψ3.col t₂ s₂ = some α := kcol_flip₂ ψ2 ht₂s₂ (Reachable.refl t₂)
    have ψ3su : ψ3.col s₂ u = some β₂ := by
      rw [ψ3.col_symm]; exact kcol_keep ψ2 ψ2us₂ (Or.inl ⟨hαβ₂.symm, hβ₂γ₂⟩)
    have ψ3t₁s₁ : ψ3.col t₁ s₁ = some β₂ := by
      rw [ψ3.col_symm]; exact kcol_keep ψ2 ψ2st₁ (Or.inl ⟨hαβ₂.symm, hβ₂γ₂⟩)
    have ψ3u : ψ3.IsFree u α := (kfree_off ψ2 (fun r => hnut₂ r.symm) α).2 ψ2u
    have ψ3t₂β₂ : ψ3.IsFree t₂ β₂ := (kfree_of_ne ψ2 hαβ₂.symm hβ₂γ₂).2 ψ2t₂β₂
    have ψ3s₁ : ψ3.IsFree s₁ β₁ := (kfree_of_ne ψ2 hαβ₁.symm hγ₂β₁.symm).2 ψ2s₁
    have ψ3t₁β₁ : ψ3.IsFree t₁ β₁ := (kfree_of_ne ψ2 hαβ₁.symm hγ₂β₁.symm).2 ψ2t₁β₁
    have ψ3t₁α : ψ3.IsFree t₁ α := (kfree_off ψ2 hnt₁3 α).2 ψ2t₁α
    -- swap the path `t₂ s₂ u`
    have hts₂ : (ψ3.kempeGraph α β₂).Reachable t₂ s₂ :=
      (kempeGraph_adj_of_col (Or.inl ψ3ts)).reachable
    have htu : (ψ3.kempeGraph α β₂).Reachable t₂ u := reachable_of_col hts₂ (Or.inr ψ3su)
    have hnt₁ : ¬ (ψ3.kempeGraph α β₂).Reachable t₂ t₁ := fun r =>
      not_three_linked ψ3 hd.ut₂.symm hd.t₁t₂.symm hd.ut₁ (Or.inr ψ3t₂β₂) (Or.inl ψ3u)
        (Or.inl ψ3t₁α) htu r
    set ψ4 := ψ3.kempeSwap α β₂ t₂ with hψ4
    have hcm4 : IsColMinus ψ4 u s₁ := hcm3.kempeSwap α β₂ t₂
    have ψ4u : ψ4.IsFree u β₂ := (kfree_flip₁ ψ3 htu).2 ψ3u
    have ψ4st₁ : ψ4.col s₁ t₁ = some β₂ := by
      rw [ψ4.col_symm]; exact kcol_keep ψ3 ψ3t₁s₁ (Or.inr hnt₁)
    have ψ4s₁ : ψ4.IsFree s₁ β₁ := (kfree_of_ne ψ3 hαβ₁.symm hβ₁β₂).2 ψ3s₁
    have ψ4t₁ : ψ4.IsFree t₁ β₁ := (kfree_of_ne ψ3 hαβ₁.symm hβ₁β₂).2 ψ3t₁β₁
    -- recolour `s₁t₁` by `β₁` and colour `us₁` by `β₂`
    have hadj : G.Adj s₁ t₁ := ψ4.col_adj ψ4st₁
    set ψ5 := ψ4.setEdge β₁ hadj ψ4s₁ ψ4t₁
    have hcm5 : IsColMinus ψ5 u s₁ :=
      ⟨hcm4.adj, by
        rw [setEdge_col, updFun_of_ne _ (by have := hd.us₁; have := hd.ut₁; tauto)]
        exact hcm4.uncol,
        fun p q hpq hne => extends_setEdge ψ4 β₁ hadj ψ4s₁ ψ4t₁ p q (hcm4.total p q hpq hne)⟩
    exact close_uncol hG hcm5 ((isFree_setEdge_of_ne ψ4 β₁ hadj ψ4s₁ ψ4t₁ hd.us₁ hd.ut₁ β₂).2 ψ4u)
      (isFree_setEdge_old ψ4 β₁ hadj ψ4s₁ ψ4t₁ ψ4st₁)
  · -- Case 1: swap the `(α, γ₂)`-chain of `u`
    have hkeep : ∀ z, (z = a ∨ z = b) → ∀ ε,
        (ψ2.kempeSwap α γ₂ u).IsFree z ε ↔ ψ2.IsFree z ε := by
      intro z hz ε
      by_cases hr : (ψ2.kempeGraph α γ₂).Reachable u z
      · refine isFree_kempeSwap_of_neither ψ2 α γ₂ u (fun hf => hQ ⟨z, hz, hr, Or.inl hf⟩)
          (fun hf => hQ ⟨z, hz, hr, Or.inr hf⟩) ε
      · exact kfree_off ψ2 hr ε
    have hnut₁ : ¬ (ψ2.kempeGraph α γ₂).Reachable u t₁ := fun r =>
      hd.ut₁ (eq_of_reachable_of_free_both ψ2 ψ2t₁α ψ2t₁γ₂ r.symm)
    set ψ3 := ψ2.kempeSwap α γ₂ u with hψ3
    have hcm3 : IsColMinus ψ3 u s₁ := hcm2.kempeSwap α γ₂ u
    have ψ3u : ψ3.IsFree u γ₂ := (kfree_flip₁ ψ2 (Reachable.refl u)).2 ψ2u
    have ψ3t₁ := kfree_off ψ2 hnut₁
    have ψ3s₁ : ψ3.IsFree s₁ β₁ := (kfree_of_ne ψ2 hαβ₁.symm hγ₂β₁.symm).2 ψ2s₁
    have ψ3bu : ψ3.col b u = some β₁ := kcol_keep ψ2 ψ2bu (Or.inl ⟨hαβ₁.symm, hγ₂β₁.symm⟩)
    have ψ3ab : ψ3.col a b = some β₂ := kcol_keep ψ2 ψ2ab (Or.inl ⟨hαβ₂.symm, hβ₂γ₂⟩)
    have ψ3st₁ : ψ3.col s₁ t₁ = some β₂ := kcol_keep ψ2 ψ2st₁ (Or.inl ⟨hαβ₂.symm, hβ₂γ₂⟩)
    have ψ3aγ₂ : ψ3.IsFree a γ₂ := by
      by_contra hna
      have hb : ψ3.IsFree b γ₂ := by
        rcases ψ2γ₂ with x | x
        · exact absurd ((hkeep a (Or.inl rfl) γ₂).2 x) hna
        · exact (hkeep b (Or.inr rfl) γ₂).2 x
      exact close_bu hG hcm3 hd.bs₁ ψ3bu ψ3s₁ hb ψ3u
    have ψ3aβ₁ : ψ3.IsFree a β₁ := (hkeep a (Or.inl rfl) β₁).2 ψ2aβ₁
    have ψ3t₁β₁ : ψ3.IsFree t₁ β₁ := (ψ3t₁ β₁).2 ψ2t₁β₁
    have ψ3t₁γ₂ : ψ3.IsFree t₁ γ₂ := (ψ3t₁ γ₂).2 ψ2t₁γ₂
    -- as in Claim 5.10: `u` reaches `t₁` by a `(γ₂, β₂)`-chain
    have hr2 : (ψ3.kempeGraph γ₂ β₂).Reachable u t₁ :=
      reach_t₁ hG hcm3 hd.ut₁ ψ3st₁ hβ₁β₂ hγ₂β₁.symm ψ3u ψ3s₁ ψ3t₁β₁
    have hnau4 : ¬ (ψ3.kempeGraph γ₂ β₂).Reachable a u := fun r =>
      not_three_linked ψ3 hd.ut₁ hd.au.symm hd.at₁.symm (Or.inl ψ3u) (Or.inl ψ3t₁γ₂)
        (Or.inl ψ3aγ₂) hr2 r.symm
    set ψ4 := ψ3.kempeSwap γ₂ β₂ a with hψ4
    have hcm4 : IsColMinus ψ4 u s₁ := hcm3.kempeSwap γ₂ β₂ a
    have ψ4ab : ψ4.col a b = some γ₂ := kcol_flip₂ ψ3 ψ3ab (Reachable.refl a)
    have ψ4aβ₁ : ψ4.IsFree a β₁ := (kfree_of_ne ψ3 hγ₂β₁.symm hβ₁β₂).2 ψ3aβ₁
    have ψ4u : ψ4.IsFree u γ₂ := (kfree_off ψ3 hnau4 γ₂).2 ψ3u
    have ψ4bu : ψ4.col b u = some β₁ := kcol_keep ψ3 ψ3bu (Or.inl ⟨hγ₂β₁.symm, hβ₁β₂⟩)
    have ψ4s₁ : ψ4.IsFree s₁ β₁ := (kfree_of_ne ψ3 hγ₂β₁.symm hβ₁β₂).2 ψ3s₁
    -- switch `γ₂, β₁` on the path `a b u`, then colour `us₁` by `β₁`
    have hau5 : (ψ4.kempeGraph γ₂ β₁).Reachable a u :=
      reachable_of_col (kempeGraph_adj_of_col (Or.inl ψ4ab)).reachable (Or.inr ψ4bu)
    have ψ5u : (ψ4.kempeSwap γ₂ β₁ a).IsFree u β₁ := (kfree_flip₁ ψ4 hau5).2 ψ4u
    have hnas₁ : ¬ (ψ4.kempeGraph γ₂ β₁).Reachable a s₁ := fun r =>
      not_three_linked ψ4 hd.au hd.as₁ hd.us₁ (Or.inr ψ4aβ₁) (Or.inl ψ4u) (Or.inr ψ4s₁) hau5 r
    exact close_uncol hG (hcm4.kempeSwap γ₂ β₁ a) ψ5u ((kfree_off ψ4 hnas₁ β₁).2 ψ4s₁)

end Overfull

-- ===== source: jt-overfull-critical-graphs/Overfull/Fork59.lean =====

/-!
# Fork lemma, Claim 5.9

From a rainbow fork with `{α, β₁, β₂} ⊆ φ̄(t₁) ∩ φ̄(t₂)` and `γ₁ ∈ φ̄(b)`, reach the final
configuration `FinalCfg` (the colouring `φ₂` of Cao–Chen).
-/

namespace Overfull

open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {a b u s₁ s₂ t₁ t₂ : V}

/-- After recolouring `s₁t₁` by `α` (Claim 5.9 (a), first step). -/
structure Mid0 {k : ℕ} (c : PEC G (Fin k)) (a b u s₁ s₂ t₁ t₂ : V) (α β₁ β₂ γ₂ : Fin k) :
    Prop where
  cm : IsColMinus c a b
  cbu : c.col b u = some α
  cus₁ : c.col u s₁ = some β₁
  cus₂ : c.col u s₂ = some β₂
  cst₁ : c.col s₁ t₁ = some α
  cst₂ : c.col s₂ t₂ = some γ₂
  αa : c.IsFree a α
  β₁A : InA c a b β₁
  β₂A : InA c a b β₂
  γ₂A : InA c a b γ₂
  t₁β₁ : c.IsFree t₁ β₁
  t₁β₂ : c.IsFree t₁ β₂
  t₁γ₂ : c.IsFree t₁ γ₂
  t₂α : c.IsFree t₂ α
  t₂β₁ : c.IsFree t₂ β₁
  t₂β₂ : c.IsFree t₂ β₂

/-- Claim 5.9 (a), first step: swap `P_{t₁}(α, γ₁)`. -/
theorem mid0_of_fork (hG : IsClassTwo G) (hd : Distinct7 a b u s₁ s₂ t₁ t₂)
    {c : PEC G (Fin G.maxDegree)} {α β₁ β₂ γ₁ γ₂ : Fin G.maxDegree}
    (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂) (hr : Rainbow α β₁ β₂ γ₁ γ₂)
    (hT : TFull c t₁ t₂ α β₁ β₂) (hγ₁b : c.IsFree b γ₁) :
    ∃ d : PEC G (Fin G.maxDegree), Mid0 d a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₂ ∧ d.IsFree b γ₁ ∧
      d.IsFree t₂ γ₁ := by
  have hl := ksAB_link hG h.cm h.αa hγ₁b
  have hau := reachable_of_col hl (Or.inl h.cbu)
  have hnr : ∀ {x}, (c.kempeGraph α γ₁).Reachable t₁ x → ¬ (c.kempeGraph α γ₁).Reachable a x :=
    fun hx => ksAB_not_reach hG h.cm h.αa hγ₁b (Or.inl hT.1.1) hd.at₁.symm hd.bt₁.symm hx
  have hnu : ¬ (c.kempeGraph α γ₁).Reachable t₁ u := fun r => hnr r hau
  have hnt₂ : ¬ (c.kempeGraph α γ₁).Reachable t₁ t₂ := fun r =>
    hd.t₁t₂ (eq_of_reachable_of_free_both c hT.1.2 h.γ₁t₂ r.symm)
  have hkeep := fun (z : V) (hz : z = a ∨ z = b) =>
    kempeSwap_keeps_ab hG h.cm (Or.inl h.αa) (Or.inr hγ₁b) (Or.inl hT.1.1) hd.at₁.symm
      hd.bt₁.symm hz
  have hA := inA_kempeSwap_keeps hG h.cm (Or.inl h.αa) (Or.inr hγ₁b) (Or.inl hT.1.1)
    hd.at₁.symm hd.bt₁.symm
  have hβ₁γ₁ := h.β₁γ₁ hd
  have hβ₂γ₁ : β₂ ≠ γ₁ := hr.2.1.symm
  have hγ₂γ₁ : γ₂ ≠ γ₁ := h.γ₁γ₂.symm
  refine ⟨c.kempeSwap α γ₁ t₁, ⟨h.cm.kempeSwap α γ₁ t₁, ?_, kcol_keep c h.cus₁ (Or.inr hnu),
    kcol_keep c h.cus₂ (Or.inl ⟨(h.αβ₂ hd).symm, hβ₂γ₁⟩), ?_,
    kcol_keep c h.cst₂ (Or.inl ⟨hr.2.2.1, hγ₂γ₁⟩), (hkeep a (Or.inl rfl) α).2 h.αa,
    (hA β₁).2 h.β₁A, (hA β₂).2 h.β₂A, (hA γ₂).2 h.γ₂A,
    (kfree_of_ne c (h.αβ₁ hd).symm hβ₁γ₁).2 hT.2.1.1,
    (kfree_of_ne c (h.αβ₂ hd).symm hβ₂γ₁).2 hT.2.2.1,
    (kfree_of_ne c hr.2.2.1 hγ₂γ₁).2 h.γ₂t₁, (kfree_off c hnt₂ α).2 hT.1.2,
    (kfree_off c hnt₂ β₁).2 hT.2.1.2, (kfree_off c hnt₂ β₂).2 hT.2.2.2⟩,
    (hkeep b (Or.inr rfl) γ₁).2 hγ₁b, (kfree_off c hnt₂ γ₁).2 h.γ₁t₂⟩
  · rw [PEC.col_symm]; exact kcol_keep c h.cub (Or.inr hnu)
  · rw [PEC.col_symm]; exact kcol_flip₂ c h.ct₁s (Reachable.refl t₁)

/-- Claim 5.9 (a), rest: move `β₂` to `b`. -/
theorem mid1_of_mid0 (hG : IsClassTwo G) (hd : Distinct7 a b u s₁ s₂ t₁ t₂)
    {d : PEC G (Fin G.maxDegree)} {α β₁ β₂ γ₁ γ₂ : Fin G.maxDegree}
    (h : Mid0 d a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₂) (hγ₁b : d.IsFree b γ₁) (hγ₁t₂ : d.IsFree t₂ γ₁)
    (hαγ₂ : α ≠ γ₂) (hβ₁γ₂ : β₁ ≠ γ₂) (hαγ₁ : α ≠ γ₁) (hβ₁γ₁ : β₁ ≠ γ₁) (hβ₂γ₁ : β₂ ≠ γ₁)
    (hγ₂γ₁ : γ₂ ≠ γ₁) :
    ∃ d' : PEC G (Fin G.maxDegree), Mid0 d' a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₂ ∧ d'.IsFree b β₂ := by
  by_cases hβ₂b : d.IsFree b β₂
  · exact ⟨d, h, hβ₂b⟩
  have hβ₂a : d.IsFree a β₂ := h.β₂A.resolve_right hβ₂b
  have hub : d.col u b = some α := by rw [d.col_symm]; exact h.cbu
  have hαβ₂ : α ≠ β₂ := by rintro rfl; exact hd.bs₂ (d.col_proper hub h.cus₂)
  have hβ₁β₂ : β₁ ≠ β₂ := by rintro rfl; exact hd.s₁s₂ (d.col_proper h.cus₁ h.cus₂)
  have hβ₂γ₂ : β₂ ≠ γ₂ := by
    rintro rfl
    have : d.col s₂ u = some β₂ := by rw [d.col_symm]; exact h.cus₂
    exact hd.ut₂ (d.col_proper this h.cst₂)
  -- first get `γ₂ ∈ φ̄(b)`, keeping `β₂ ∈ φ̄(a)`
  have step : ∃ d₂ : PEC G (Fin G.maxDegree), Mid0 d₂ a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₂ ∧
      d₂.IsFree b γ₂ ∧ d₂.IsFree a β₂ := by
    by_cases hγ₂b : d.IsFree b γ₂
    · exact ⟨d, h, hγ₂b, hβ₂a⟩
    have hγ₂a : d.IsFree a γ₂ := h.γ₂A.resolve_right hγ₂b
    have hnt₂ : ¬ (d.kempeGraph γ₂ γ₁).Reachable a t₂ :=
      ksAB_not_reach hG h.cm hγ₂a hγ₁b (Or.inr hγ₁t₂) hd.at₂.symm hd.bt₂.symm (Reachable.refl t₂)
    have hfo := fun {w} (hwa : w ≠ a) (hwb : w ≠ b) ε =>
      ksAB_free_other hG h.cm hγ₂a hγ₁b hwa hwb ε
    refine ⟨d.kempeSwap γ₂ γ₁ a, ⟨h.cm.kempeSwap γ₂ γ₁ a,
      kcol_keep d h.cbu (Or.inl ⟨hαγ₂, hαγ₁⟩), kcol_keep d h.cus₁ (Or.inl ⟨hβ₁γ₂, hβ₁γ₁⟩),
      kcol_keep d h.cus₂ (Or.inl ⟨hβ₂γ₂, hβ₂γ₁⟩), kcol_keep d h.cst₁ (Or.inl ⟨hαγ₂, hαγ₁⟩),
      ?_, (ksAB_free_a_of_ne hG h.cm hγ₂a hγ₁b hαγ₂ hαγ₁).2 h.αa,
      (ksAB_inA hG h.cm hγ₂a hγ₁b β₁).2 h.β₁A, (ksAB_inA hG h.cm hγ₂a hγ₁b β₂).2 h.β₂A,
      (ksAB_inA hG h.cm hγ₂a hγ₁b γ₂).2 h.γ₂A,
      (hfo hd.at₁.symm hd.bt₁.symm β₁).2 h.t₁β₁, (hfo hd.at₁.symm hd.bt₁.symm β₂).2 h.t₁β₂,
      (hfo hd.at₁.symm hd.bt₁.symm γ₂).2 h.t₁γ₂, (hfo hd.at₂.symm hd.bt₂.symm α).2 h.t₂α,
      (hfo hd.at₂.symm hd.bt₂.symm β₁).2 h.t₂β₁, (hfo hd.at₂.symm hd.bt₂.symm β₂).2 h.t₂β₂⟩,
      ksAB_free_b hG h.cm hγ₂a hγ₁b, (ksAB_free_a_of_ne hG h.cm hγ₂a hγ₁b hβ₂γ₂ hβ₂γ₁).2 hβ₂a⟩
    have : d.col t₂ s₂ = some γ₂ := by rw [d.col_symm]; exact h.cst₂
    rw [PEC.col_symm]; exact kcol_keep d this (Or.inr hnt₂)
  obtain ⟨d₂, h₂, hγ₂b₂, hβ₂a₂⟩ := step
  -- then swap the `F`-avoiding chain `P_a(β₂, γ₂)`
  have ht₂s₂ : d₂.col t₂ s₂ = some γ₂ := by rw [d₂.col_symm]; exact h₂.cst₂
  have hs₂u : d₂.col s₂ u = some β₂ := by rw [d₂.col_symm]; exact h₂.cus₂
  have hs₂ : (d₂.kempeGraph β₂ γ₂).Reachable t₂ s₂ :=
    (kempeGraph_adj_of_col (Or.inr ht₂s₂)).reachable
  have hu : (d₂.kempeGraph β₂ γ₂).Reachable t₂ u := reachable_of_col hs₂ (Or.inl hs₂u)
  have hnr : ∀ {x}, (d₂.kempeGraph β₂ γ₂).Reachable t₂ x → ¬ (d₂.kempeGraph β₂ γ₂).Reachable a x :=
    fun hx => ksAB_not_reach hG h₂.cm hβ₂a₂ hγ₂b₂ (Or.inl h₂.t₂β₂) hd.at₂.symm hd.bt₂.symm hx
  have hfo := fun {w} (hwa : w ≠ a) (hwb : w ≠ b) ε =>
    ksAB_free_other hG h₂.cm hβ₂a₂ hγ₂b₂ hwa hwb ε
  refine ⟨d₂.kempeSwap β₂ γ₂ a, ⟨h₂.cm.kempeSwap β₂ γ₂ a,
    kcol_keep d₂ h₂.cbu (Or.inl ⟨hαβ₂, hαγ₂⟩), kcol_keep d₂ h₂.cus₁ (Or.inl ⟨hβ₁β₂, hβ₁γ₂⟩),
    kcol_keep d₂ h₂.cus₂ (Or.inr (hnr hu)), kcol_keep d₂ h₂.cst₁ (Or.inl ⟨hαβ₂, hαγ₂⟩), ?_,
    (ksAB_free_a_of_ne hG h₂.cm hβ₂a₂ hγ₂b₂ hαβ₂ hαγ₂).2 h₂.αa,
    (ksAB_inA hG h₂.cm hβ₂a₂ hγ₂b₂ β₁).2 h₂.β₁A, (ksAB_inA hG h₂.cm hβ₂a₂ hγ₂b₂ β₂).2 h₂.β₂A,
    (ksAB_inA hG h₂.cm hβ₂a₂ hγ₂b₂ γ₂).2 h₂.γ₂A,
    (hfo hd.at₁.symm hd.bt₁.symm β₁).2 h₂.t₁β₁, (hfo hd.at₁.symm hd.bt₁.symm β₂).2 h₂.t₁β₂,
    (hfo hd.at₁.symm hd.bt₁.symm γ₂).2 h₂.t₁γ₂, (hfo hd.at₂.symm hd.bt₂.symm α).2 h₂.t₂α,
    (hfo hd.at₂.symm hd.bt₂.symm β₁).2 h₂.t₂β₁, (hfo hd.at₂.symm hd.bt₂.symm β₂).2 h₂.t₂β₂⟩,
    ksAB_free_b hG h₂.cm hβ₂a₂ hγ₂b₂⟩
  rw [PEC.col_symm]; exact kcol_keep d₂ ht₂s₂ (Or.inr (hnr (Reachable.refl t₂)))

/-- Claim 5.9 (b): recolour `s₁t₁` by `β₂` and move `β₁` to `b`. -/
theorem final_of_mid1 (hG : IsClassTwo G) (hd : Distinct7 a b u s₁ s₂ t₁ t₂)
    {d : PEC G (Fin G.maxDegree)} {α β₁ β₂ γ₂ : Fin G.maxDegree}
    (h : Mid0 d a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₂) (hβ₂b : d.IsFree b β₂) (hαγ₂ : α ≠ γ₂)
    (hβ₁γ₂ : β₁ ≠ γ₂) :
    ∃ d' : PEC G (Fin G.maxDegree), FinalCfg d' a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₂ := by
  have hub : d.col u b = some α := by rw [d.col_symm]; exact h.cbu
  have hαβ₁ : α ≠ β₁ := by rintro rfl; exact hd.bs₁ (d.col_proper hub h.cus₁)
  have hαβ₂ : α ≠ β₂ := by rintro rfl; exact hd.bs₂ (d.col_proper hub h.cus₂)
  have hβ₁β₂ : β₁ ≠ β₂ := by rintro rfl; exact hd.s₁s₂ (d.col_proper h.cus₁ h.cus₂)
  have hβ₂γ₂ : β₂ ≠ γ₂ := by
    rintro rfl
    have : d.col s₂ u = some β₂ := by rw [d.col_symm]; exact h.cus₂
    exact hd.ut₂ (d.col_proper this h.cst₂)
  have hl := ksAB_link hG h.cm h.αa hβ₂b
  have hau := reachable_of_col hl (Or.inl h.cbu)
  have hnr : ∀ {x}, (d.kempeGraph α β₂).Reachable t₁ x → ¬ (d.kempeGraph α β₂).Reachable a x :=
    fun hx => ksAB_not_reach hG h.cm h.αa hβ₂b (Or.inr h.t₁β₂) hd.at₁.symm hd.bt₁.symm hx
  have hnu : ¬ (d.kempeGraph α β₂).Reachable t₁ u := fun r => hnr r hau
  have hnt₂ : ¬ (d.kempeGraph α β₂).Reachable t₁ t₂ := fun r =>
    hd.t₁t₂ (eq_of_reachable_of_free_both d h.t₂α h.t₂β₂ r.symm)
  have hkeep := fun (z : V) (hz : z = a ∨ z = b) =>
    kempeSwap_keeps_ab hG h.cm (Or.inl h.αa) (Or.inr hβ₂b) (Or.inr h.t₁β₂) hd.at₁.symm
      hd.bt₁.symm hz
  have hA := inA_kempeSwap_keeps hG h.cm (Or.inl h.αa) (Or.inr hβ₂b) (Or.inr h.t₁β₂)
    hd.at₁.symm hd.bt₁.symm
  set d' := d.kempeSwap α β₂ t₁ with hd'
  have hcm' : IsColMinus d' a b := h.cm.kempeSwap α β₂ t₁
  have c'bu : d'.col b u = some α := by rw [d'.col_symm]; exact kcol_keep d hub (Or.inr hnu)
  have c'us₁ : d'.col u s₁ = some β₁ := kcol_keep d h.cus₁ (Or.inl ⟨hαβ₁.symm, hβ₁β₂⟩)
  have c'us₂ : d'.col u s₂ = some β₂ := kcol_keep d h.cus₂ (Or.inr hnu)
  have c'st₁ : d'.col s₁ t₁ = some β₂ := by
    have : d.col t₁ s₁ = some α := by rw [d.col_symm]; exact h.cst₁
    rw [d'.col_symm]; exact kcol_flip₁ d this (Reachable.refl t₁)
  have c'st₂ : d'.col s₂ t₂ = some γ₂ := kcol_keep d h.cst₂ (Or.inl ⟨hαγ₂.symm, hβ₂γ₂.symm⟩)
  have c'αa : d'.IsFree a α := (hkeep a (Or.inl rfl) α).2 h.αa
  have c't₁α : d'.IsFree t₁ α := (kfree_flip₂ d (Reachable.refl t₁)).2 h.t₁β₂
  have c't₁β₁ : d'.IsFree t₁ β₁ := (kfree_of_ne d hαβ₁.symm hβ₁β₂).2 h.t₁β₁
  have c't₁γ₂ : d'.IsFree t₁ γ₂ := (kfree_of_ne d hαγ₂.symm hβ₂γ₂.symm).2 h.t₁γ₂
  have c't₂α : d'.IsFree t₂ α := (kfree_off d hnt₂ α).2 h.t₂α
  have c't₂β₁ : d'.IsFree t₂ β₁ := (kfree_off d hnt₂ β₁).2 h.t₂β₁
  have c't₂β₂ : d'.IsFree t₂ β₂ := (kfree_off d hnt₂ β₂).2 h.t₂β₂
  have c'β₂b : d'.IsFree b β₂ := (hkeep b (Or.inr rfl) β₂).2 hβ₂b
  have c'β₁A : InA d' a b β₁ := (hA β₁).2 h.β₁A
  have c'γ₂A : InA d' a b γ₂ := (hA γ₂).2 h.γ₂A
  by_cases hβ₁b : d'.IsFree b β₁
  · exact ⟨d', hcm', c'bu, c'us₁, c'us₂, c'st₁, c'st₂, c'αa, hβ₁b, Or.inr c'β₂b, c'γ₂A, c't₁α,
      c't₁β₁, c't₁γ₂, c't₂α, c't₂β₁, c't₂β₂⟩
  have hβ₁a : d'.IsFree a β₁ := c'β₁A.resolve_right hβ₁b
  -- swap the `F`-avoiding chain `P_a(β₁, β₂)`
  have ht₁s₁ : d'.col t₁ s₁ = some β₂ := by rw [d'.col_symm]; exact c'st₁
  have hs₁u : d'.col s₁ u = some β₁ := by rw [d'.col_symm]; exact c'us₁
  have hs₁ : (d'.kempeGraph β₁ β₂).Reachable t₁ s₁ :=
    (kempeGraph_adj_of_col (Or.inr ht₁s₁)).reachable
  have hu : (d'.kempeGraph β₁ β₂).Reachable t₁ u := reachable_of_col hs₁ (Or.inl hs₁u)
  have hnr' : ∀ {x}, (d'.kempeGraph β₁ β₂).Reachable t₁ x →
      ¬ (d'.kempeGraph β₁ β₂).Reachable a x := fun hx =>
    ksAB_not_reach hG hcm' hβ₁a c'β₂b (Or.inl c't₁β₁) hd.at₁.symm hd.bt₁.symm hx
  have hfo := fun {w} (hwa : w ≠ a) (hwb : w ≠ b) ε =>
    ksAB_free_other hG hcm' hβ₁a c'β₂b hwa hwb ε
  refine ⟨d'.kempeSwap β₁ β₂ a, hcm'.kempeSwap β₁ β₂ a,
    kcol_keep d' c'bu (Or.inl ⟨hαβ₁, hαβ₂⟩), kcol_keep d' c'us₁ (Or.inr (hnr' hu)),
    kcol_keep d' c'us₂ (Or.inr (hnr' hu)), ?_, kcol_keep d' c'st₂ (Or.inl ⟨hβ₁γ₂.symm,
      hβ₂γ₂.symm⟩), (ksAB_free_a_of_ne hG hcm' hβ₁a c'β₂b hαβ₁ hαβ₂).2 c'αa,
    ksAB_free_b hG hcm' hβ₁a c'β₂b, (ksAB_inA hG hcm' hβ₁a c'β₂b β₂).2 (Or.inr c'β₂b),
    (ksAB_inA hG hcm' hβ₁a c'β₂b γ₂).2 c'γ₂A,
    (hfo hd.at₁.symm hd.bt₁.symm α).2 c't₁α, (hfo hd.at₁.symm hd.bt₁.symm β₁).2 c't₁β₁,
    (hfo hd.at₁.symm hd.bt₁.symm γ₂).2 c't₁γ₂, (hfo hd.at₂.symm hd.bt₂.symm α).2 c't₂α,
    (hfo hd.at₂.symm hd.bt₂.symm β₁).2 c't₂β₁, (hfo hd.at₂.symm hd.bt₂.symm β₂).2 c't₂β₂⟩
  rw [PEC.col_symm]; exact kcol_keep d' ht₁s₁ (Or.inr (hnr' (Reachable.refl t₁)))

/-- **Claim 5.9 and the end of the proof.** A rainbow fork with `T` full and `γ₁ ∈ φ̄(b)` is
impossible. -/
theorem claim59 (hG : IsClassTwo G) (hd : Distinct7 a b u s₁ s₂ t₁ t₂)
    {c : PEC G (Fin G.maxDegree)} {α β₁ β₂ γ₁ γ₂ : Fin G.maxDegree}
    (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂) (hr : Rainbow α β₁ β₂ γ₁ γ₂)
    (hT : TFull c t₁ t₂ α β₁ β₂) (hγ₁b : c.IsFree b γ₁) : False := by
  obtain ⟨d, hm, hb, ht⟩ := mid0_of_fork hG hd h hr hT hγ₁b
  obtain ⟨d', hm', hβ₂b⟩ := mid1_of_mid0 hG hd hm hb ht hr.2.2.1.symm hr.2.2.2.symm hr.1.symm
    (h.β₁γ₁ hd) hr.2.1.symm h.γ₁γ₂.symm
  obtain ⟨d'', hf⟩ := final_of_mid1 hG hd hm' hβ₂b hr.2.2.1.symm hr.2.2.2.symm
  exact hf.contra hG hd hr.2.2.1 hr.2.2.2

end Overfull

-- ===== source: jt-overfull-critical-graphs/Overfull/Fork.lean =====

/-!
# The fork lemma (CCJS Lemma 2.6; Cao–Chen 2020, Proposition B)

Let `G` be `Δ`-critical and `ab ∈ E(G)`. If `Δ ≥ d(a) + d(t₁) + d(t₂) + 1`, then for no colouring
`φ` of `G − ab` with `Δ` colours is there a fork on `a b u s₁ s₂ t₁ t₂`.

`no_fork` proves this under the counting hypothesis `ForkHyp`, assembling Claims 5.6–5.10;
`forkHyp_of_degree` derives `ForkHyp` from the degree condition.
-/

namespace Overfull

open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {a b u s₁ s₂ t₁ t₂ : V}

theorem TFull.swap {k : ℕ} {c : PEC G (Fin k)} {α β₁ β₂ : Fin k}
    (h : TFull c t₁ t₂ α β₁ β₂) : TFull c t₂ t₁ α β₂ β₁ :=
  ⟨both_swap.2 h.1, both_swap.2 h.2.2, both_swap.2 h.2.1⟩

/-- **Fork lemma, counting form.** -/
theorem no_fork (hG : IsClassTwo G) (hd : Distinct7 a b u s₁ s₂ t₁ t₂)
    (hH : ForkHyp G a b t₁ t₂) (c : PEC G (Fin G.maxDegree))
    (α β₁ β₂ γ₁ γ₂ : Fin G.maxDegree) (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂) : False := by
  refine claim56 hG hd hH (fun c α β₁ β₂ γ₁ γ₂ h hr => ?_) c α β₁ β₂ γ₁ γ₂ h
  refine claim57 hG hd hH hr (fun c' h' h0 h1 h2 => ?_) c h
  exact claim58 hG hd hr (fun _ h'' hT hb => claim59 hG hd h'' hr hT hb) hH
    (fun _ h'' hT hb => claim59 hG hd.swap h''.swap hr.swap hT.swap hb) h' ⟨h0, h1, h2⟩

/-- At a vertex outside `{a, b}`, the colours present are exactly as many as its degree. -/
theorem card_compl_missing {c : PEC G (Fin G.maxDegree)} (hcm : IsColMinus c a b) {t : V}
    (hta : t ≠ a) (htb : t ≠ b) : #(univ \ missing c t) = G.degree t := by
  have h1 := card_missing_add_colNbrs c t
  have h2 := hcm.card_colNbrs t
  simp only [hta, htb, or_self, if_false, add_zero] at h2
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  omega

/-- **The degree condition gives the counting hypothesis.** -/
theorem forkHyp_of_degree (hG : IsClassTwo G)
    (hdeg : G.degree a + G.degree t₁ + G.degree t₂ + 1 ≤ G.maxDegree)
    (h₁ : 2 ≤ G.degree t₁) (h₂ : 2 ≤ G.degree t₂) (hat₁ : a ≠ t₁) (hbt₁ : b ≠ t₁)
    (hat₂ : a ≠ t₂) (hbt₂ : b ≠ t₂) : ForkHyp G a b t₁ t₂ := by
  intro c hcm
  obtain ⟨hdis, -⟩ := hcm.ab_facts hG
  set A := missing c a ∪ missing c b with hA
  have hAcard : #A = #(missing c a) + #(missing c b) := by
    refine card_union_of_disjoint (disjoint_left.2 fun θ ha hb => ?_)
    exact hdis θ (mem_missing.1 ha) (mem_missing.1 hb)
  have hma : #(missing c a) + G.degree a = G.maxDegree + 1 := by
    have e1 := card_missing_add_colNbrs c a
    have e2 := hcm.card_colNbrs a
    simp only [true_or, if_true] at e2
    omega
  have hmb : 1 ≤ #(missing c b) := by
    obtain ⟨η, hη⟩ := hcm.exists_free_right
    exact card_pos.2 ⟨η, mem_missing.2 hη⟩
  have hN₁ := card_compl_missing hcm hat₁.symm hbt₁.symm
  have hN₂ := card_compl_missing hcm hat₂.symm hbt₂.symm
  have hmemA : ∀ {θ}, θ ∈ A → InA c a b θ := fun hθ => by
    rcases mem_union.1 hθ with h | h
    · exact Or.inl (mem_missing.1 h)
    · exact Or.inr (mem_missing.1 h)
  -- `A ∩ φ̄(t₁) ∩ φ̄(t₂)` has at least three colours
  have hS : 3 ≤ #(A ∩ (missing c t₁ ∩ missing c t₂)) := by
    have hsub : A ⊆ (A ∩ (missing c t₁ ∩ missing c t₂)) ∪ (univ \ missing c t₁) ∪
        (univ \ missing c t₂) := by
      intro θ hθ
      by_cases e1 : θ ∈ missing c t₁
      · by_cases e2 : θ ∈ missing c t₂
        · exact mem_union_left _ (mem_union_left _ (mem_inter.2 ⟨hθ, mem_inter.2 ⟨e1, e2⟩⟩))
        · exact mem_union_right _ (mem_sdiff.2 ⟨mem_univ _, e2⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_sdiff.2 ⟨mem_univ _, e1⟩))
    have := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    omega
  have hSi : ∀ {t}, t ≠ a → t ≠ b → G.degree a + G.degree t + 3 ≤ G.maxDegree →
      5 ≤ #(A ∩ missing c t) := by
    intro t hta htb hle
    have hsub : A ⊆ (A ∩ missing c t) ∪ (univ \ missing c t) := by
      intro θ hθ
      by_cases e : θ ∈ missing c t
      · exact mem_union_left _ (mem_inter.2 ⟨hθ, e⟩)
      · exact mem_union_right _ (mem_sdiff.2 ⟨mem_univ _, e⟩)
    have := (card_le_card hsub).trans (card_union_le _ _)
    have hN := card_compl_missing hcm hta htb
    omega
  have hS₁ := hSi hat₁.symm hbt₁.symm (by omega)
  have hS₂ := hSi hat₂.symm hbt₂.symm (by omega)
  refine ⟨fun x y => ?_, fun x y z w => ?_, fun x y z w => ?_⟩
  · obtain ⟨θ, hθ, hn⟩ := exists_mem_notMem_of_card_lt_card
      (s := ({x, y} : Finset (Fin G.maxDegree))) ((card_le_two).trans_lt hS)
    simp only [mem_insert, mem_singleton, not_or] at hn
    obtain ⟨hθA, hθt⟩ := mem_inter.1 hθ
    exact ⟨θ, hn.1, hn.2, hmemA hθA, mem_missing.1 (mem_inter.1 hθt).1,
      mem_missing.1 (mem_inter.1 hθt).2⟩
  · obtain ⟨θ, hθ, hn⟩ := exists_mem_notMem_of_card_lt_card
      (s := ({x, y, z, w} : Finset (Fin G.maxDegree))) ((card_le_four).trans_lt hS₁)
    simp only [mem_insert, mem_singleton, not_or] at hn
    obtain ⟨hθA, hθt⟩ := mem_inter.1 hθ
    exact ⟨θ, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2, hmemA hθA, mem_missing.1 hθt⟩
  · obtain ⟨θ, hθ, hn⟩ := exists_mem_notMem_of_card_lt_card
      (s := ({x, y, z, w} : Finset (Fin G.maxDegree))) ((card_le_four).trans_lt hS₂)
    simp only [mem_insert, mem_singleton, not_or] at hn
    obtain ⟨hθA, hθt⟩ := mem_inter.1 hθ
    exact ⟨θ, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2, hmemA hθA, mem_missing.1 hθt⟩

end Overfull
