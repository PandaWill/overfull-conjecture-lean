import Mathlib

section T11file

open Finset Matrix

namespace T11

section Corr
variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
  {Δ : ℕ} (side : V → Bool)

/-- the two sides -/
abbrev SA : Finset V := univ.filter (fun v => side v = true)
abbrev SB : Finset V := univ.filter (fun v => side v = false)

noncomputable def sA (ρ : V → Fin Δ → ℝ) (c : Fin Δ) : ℝ := ∑ v ∈ SA side, ρ v c
noncomputable def sB (ρ : V → Fin Δ → ℝ) (c : Fin Δ) : ℝ := ∑ v ∈ SB side, ρ v c

variable {side}

end Corr

/-! ### Abstract iteration (replaces Banach's theorem: an approximate right inverse) -/

lemma norm_le_iff2 {V : Type*} [Fintype V] {Δ : ℕ} (f : V → Fin Δ → ℝ) (R : ℝ) (hR : 0 ≤ R) :
    ‖f‖ ≤ R ↔ ∀ v c, |f v c| ≤ R := by
  rw [pi_norm_le_iff_of_nonneg hR]
  refine forall_congr' fun v => ?_
  rw [pi_norm_le_iff_of_nonneg hR]; simp only [Real.norm_eq_abs]

lemma norm_le_iff3 {V : Type*} [Fintype V] {Δ : ℕ} (f : V → V → Fin Δ → ℝ) (R : ℝ) (hR : 0 ≤ R) :
    ‖f‖ ≤ R ↔ ∀ a b c, |f a b c| ≤ R := by
  rw [pi_norm_le_iff_of_nonneg hR]
  refine forall_congr' fun a => ?_
  rw [norm_le_iff2 _ R hR]

section Main
variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
  {Δ : ℕ} (P : V → Finset (Fin Δ)) (side : V → Bool)

/-- size of the common palette -/
noncomputable def nn (a b : V) : ℝ := ((P a ∩ P b).card : ℝ)

variable {H P side}
variable {L : ℕ} {m β γ ε : ℝ}

/-- the invariant: symmetric, supported on allowed triangles, unit sums at original edges -/
def Inv (H : SimpleGraph V) [DecidableRel H.Adj] (P : V → Finset (Fin Δ))
    (w : V → V → Fin Δ → ℝ) : Prop :=
  (∀ a b c, w a b c = w b a c) ∧
  (∀ a b c, ¬ (H.Adj a b ∧ c ∈ P a ∧ c ∈ P b) → w a b c = 0) ∧
  (∀ a b, H.Adj a b → ∑ c, w a b c = 1)

/-- residual at colour edges -/
noncomputable def res (P : V → Finset (Fin Δ)) (w : V → V → Fin Δ → ℝ) (v : V) (c : Fin Δ) : ℝ :=
  if c ∈ P v then 1 - ∑ u, w u v c else 0

lemma Inv.supp_right {w : V → V → Fin Δ → ℝ} (hw : Inv H P w) {a b : V} {c : Fin Δ}
    (hc : c ∉ P b) : w a b c = 0 :=
  hw.2.1 a b c (fun h => hc h.2.2)

lemma Inv.supp_adj {w : V → V → Fin Δ → ℝ} (hw : Inv H P w) {a b : V} {c : Fin Δ}
    (hc : ¬ H.Adj a b) : w a b c = 0 :=
  hw.2.1 a b c (fun h => hc h.1)

lemma Inv.res_eq {w : V → V → Fin Δ → ℝ} (hw : Inv H P w) (v : V) (c : Fin Δ) :
    res P w v c = (if c ∈ P v then 1 else 0) - ∑ u, w u v c := by
  unfold res
  by_cases hc : c ∈ P v
  · simp [hc]
  · simp [hc, hw.supp_right hc]

section Step
variable (H P side)

variable {H P side}

lemma nn_symm (a b : V) : nn P a b = nn P b a := by unfold nn; rw [Finset.inter_comm]

end Step

section Init
variable (H P)

/-- uniform initial weights on the allowed triangles of each original edge -/
noncomputable def w0 : V → V → Fin Δ → ℝ := fun a b c =>
  if (H.Adj a b ∧ c ∈ P a ∧ c ∈ P b) then 1 / nn P a b else 0

variable {H P}

end Init

lemma closed_imp {X : Type*} [TopologicalSpace X] (p : Prop) (S : Set X) (hS : IsClosed S) :
    IsClosed {x | p → x ∈ S} := by
  by_cases hp : p
  · simpa [hp] using hS
  · simp [hp]

lemma Inv_closed : IsClosed {w : V → V → Fin Δ → ℝ | Inv H P w} := by
  have h1 : IsClosed {w : V → V → Fin Δ → ℝ | ∀ a b c, w a b c = w b a c} := by
    have : {w : V → V → Fin Δ → ℝ | ∀ a b c, w a b c = w b a c}
        = ⋂ a, ⋂ b, ⋂ c, {w | w a b c = w b a c} := by ext; simp
    rw [this]
    exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun c =>
      isClosed_eq (by fun_prop) (by fun_prop)
  have h2 : IsClosed {w : V → V → Fin Δ → ℝ |
      ∀ a b c, ¬ (H.Adj a b ∧ c ∈ P a ∧ c ∈ P b) → w a b c = 0} := by
    have : {w : V → V → Fin Δ → ℝ | ∀ a b c, ¬ (H.Adj a b ∧ c ∈ P a ∧ c ∈ P b) → w a b c = 0}
        = ⋂ a, ⋂ b, ⋂ c, {w | ¬ (H.Adj a b ∧ c ∈ P a ∧ c ∈ P b) → w ∈ {w | w a b c = 0}} := by
      ext; simp
    rw [this]
    exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun c =>
      closed_imp _ _ (isClosed_eq (by fun_prop) (by fun_prop))
  have h3 : IsClosed {w : V → V → Fin Δ → ℝ | ∀ a b, H.Adj a b → ∑ c, w a b c = 1} := by
    have : {w : V → V → Fin Δ → ℝ | ∀ a b, H.Adj a b → ∑ c, w a b c = 1}
        = ⋂ a, ⋂ b, {w | H.Adj a b → w ∈ {w | ∑ c, w a b c = 1}} := by ext; simp
    rw [this]
    exact isClosed_iInter fun a => isClosed_iInter fun b =>
      closed_imp _ _ (isClosed_eq (by fun_prop) (by fun_prop))
  exact h1.inter (h2.inter h3)

lemma res_continuous : Continuous (res (V := V) (Δ := Δ) P) := by
  refine continuous_pi fun v => continuous_pi fun c => ?_
  by_cases hc : c ∈ P v
  · simp only [res, hc, if_true]; fun_prop
  · simp only [res, hc, if_false]; fun_prop

end Main

/-! ### Ordinary case through the bipartite double cover -/

section Cover
variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- bipartite double cover on `V × Bool` (the second coordinate is the side) -/
def cover : SimpleGraph (V × Bool) where
  Adj p q := H.Adj p.1 q.1 ∧ p.2 ≠ q.2
  symm := ⟨fun p q h => ⟨h.1.symm, fun e => h.2 e.symm⟩⟩
  loopless := ⟨fun p h => h.2 rfl⟩

instance : DecidableRel (cover H).Adj := fun p q => by unfold cover; infer_instance

lemma cnt_side (Q : V → Prop) [DecidablePred Q] (s : Bool) :
    (univ.filter (fun p : V × Bool => p.2 = s ∧ Q p.1)).card = (univ.filter Q).card := by
  refine Finset.card_nbij' (fun p => p.1) (fun v => (v, s)) ?_ ?_ ?_ ?_
  · intro p hp; simp at hp ⊢; exact hp.2
  · intro v hv; simp at hv ⊢; exact hv
  · intro p hp; simp at hp
    ext <;> simp [hp.1]
  · intro v hv; rfl

lemma cnt_adj (p : V × Bool) :
    (univ.filter ((cover H).Adj p)).card = (univ.filter (H.Adj p.1)).card := by
  refine Finset.card_nbij' (fun q => q.1) (fun v => (v, !p.2)) ?_ ?_ ?_ ?_
  · intro q hq
    have hq' : H.Adj p.1 q.1 ∧ p.2 ≠ q.2 := (mem_filter.mp hq).2
    exact mem_filter.mpr ⟨mem_univ _, hq'.1⟩
  · intro v hv
    have hv' : H.Adj p.1 v := (mem_filter.mp hv).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    show H.Adj p.1 v ∧ p.2 ≠ !p.2
    exact ⟨hv', by cases p.2 <;> simp⟩
  · intro q hq
    have hq' : H.Adj p.1 q.1 ∧ p.2 ≠ q.2 := (mem_filter.mp hq).2
    ext
    · rfl
    · have := hq'.2; cases h1 : p.2 <;> cases h2 : q.2 <;> simp_all
  · intro v hv; rfl

end Cover

end T11

end T11file
