import Mathlib
import OverfullExplicit.Palette.T11
import OverfullExplicit.Palette.Walks
import OverfullExplicit.Palette.Props

/-!
# T11Cut: cut-based fractional transport

Replaces the walk-count hypothesis of `T11.t11_core` / `T11.t11_ordinary` by an edge-expansion
hypothesis `κ · min(|S|, |S̄|) ≤ e(S, S̄)` on the bipartite transport graph.

* `flow_exists`: on a bipartite graph with edge expansion `κ`, every demand `ρ` with `|ρ| ≤ r` and
  equal side sums is the vertex-sum function of a symmetric edge weighting bounded by `r/κ`
  (least squares over the compact capacity box; a positive maximum of the unmet demand forces
  saturation of the boundary of its level set, contradicting the cut inequality).
* `t11_cut_core` (bipartite) and `t11_cut_ordinary` (via the double cover `T11.cover`): one flow per
  colour, computed with all colours on every edge, mean subtraction over colours, then erasure and
  redistribution as in `T11.stepw`; the contraction is `8εmR/κ` and `T11.approx_inverse` concludes.
* `cut_bip`, `cut_cover`: the interface `Cut.ExpCut` (on the side copy or on `V × Bool`) gives the
  expansion of the transport graph.
* `t11_cut : Cut.H4cut` (Palette/Props.lean): `η = t/2^20`, `t ≤ 1/40`, `Δ ≥ m/4`, `m ≤ n`,
  `ExpCut H bip side (t n/4)`. The contraction ratio is `64ηm/(tn) ≤ 2^-14`. The hypotheses
  `2^5000 ≤ m` (only `0 < m` is used), `n < 6m` and the minimum degree are not needed here.
-/

section T11Cutfile

open Finset

set_option linter.unusedSectionVars false

namespace T11Cut

/-! ### The signed flow -/

section Flow
variable {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
  (side : W → Bool)

/-- ordered count of edges from `S` to its complement -/
noncomputable def ecount (S : Finset W) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ Sᶜ, if G.Adj x y then (1 : ℝ) else 0

lemma ecount_compl (S : Finset W) : ecount G Sᶜ = ecount G S := by
  unfold ecount
  rw [compl_compl, Finset.sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [G.adj_comm]

/-- the sign of a side -/
noncomputable def sg (v : W) : ℝ := if side v then 1 else -1

lemma sg_sq (v : W) : sg side v * sg side v = 1 := by unfold sg; split_ifs <;> norm_num

lemma sg_abs (v : W) : |sg side v| = 1 := by unfold sg; split_ifs <;> norm_num

variable {G side}

lemma sg_adj (bip : ∀ u v, G.Adj u v → side u ≠ side v) {u v : W} (h : G.Adj u v) :
    sg side v = - sg side u := by
  have := bip u v h; unfold sg
  cases hu : side u <;> cases hv : side v <;> simp_all

lemma sg_sum (f : W → ℝ) :
    ∑ v, sg side v * f v = ∑ v ∈ T11.SA side, f v - ∑ v ∈ T11.SB side, f v := by
  simp only [T11.SA, T11.SB, Finset.sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  unfold sg; cases side v <;> simp

variable (G)

/-- a symmetric edge weighting bounded by `C` with vertex sums `ρ` -/
def FlowOK (ρ : W → ℝ) (C : ℝ) (g : W → W → ℝ) : Prop :=
  (∀ a b, g a b = g b a) ∧ (∀ a b, ¬ G.Adj a b → g a b = 0) ∧ (∀ a b, |g a b| ≤ C) ∧
    ∀ v, ∑ u, g u v = ρ v

/-- the capacity box -/
def box (C : ℝ) : Set (W → W → ℝ) :=
  {g | (∀ a b, g a b = g b a) ∧ (∀ a b, ¬ G.Adj a b → g a b = 0) ∧ ∀ a b, |g a b| ≤ C}

/-- squared unmet demand -/
noncomputable def Phi (ρ : W → ℝ) (g : W → W → ℝ) : ℝ := ∑ v, (ρ v - ∑ u, g u v) ^ 2

lemma norm_le_iff22 (f : W → W → ℝ) (R : ℝ) (hR : 0 ≤ R) : ‖f‖ ≤ R ↔ ∀ a b, |f a b| ≤ R := by
  rw [pi_norm_le_iff_of_nonneg hR]
  refine forall_congr' fun a => ?_
  rw [pi_norm_le_iff_of_nonneg hR]; simp only [Real.norm_eq_abs]

lemma box_compact (C : ℝ) (hC : 0 ≤ C) : IsCompact (box G C) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have h1 : IsClosed {g : W → W → ℝ | ∀ a b, g a b = g b a} := by
      have : {g : W → W → ℝ | ∀ a b, g a b = g b a} = ⋂ a, ⋂ b, {g | g a b = g b a} := by
        ext; simp
      rw [this]
      exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_eq (by fun_prop) (by fun_prop)
    have h2 : IsClosed {g : W → W → ℝ | ∀ a b, ¬ G.Adj a b → g a b = 0} := by
      have : {g : W → W → ℝ | ∀ a b, ¬ G.Adj a b → g a b = 0}
          = ⋂ a, ⋂ b, {g | ¬ G.Adj a b → g ∈ {g : W → W → ℝ | g a b = 0}} := by ext; simp
      rw [this]
      exact isClosed_iInter fun a => isClosed_iInter fun b =>
        T11.closed_imp _ _ (isClosed_eq (by fun_prop) (by fun_prop))
    have h3 : IsClosed {g : W → W → ℝ | ∀ a b, |g a b| ≤ C} := by
      have : {g : W → W → ℝ | ∀ a b, |g a b| ≤ C} = ⋂ a, ⋂ b, {g | |g a b| ≤ C} := by ext; simp
      rw [this]
      exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_le (by fun_prop) (by fun_prop)
    exact h1.inter (h2.inter h3)
  · refine (Metric.isBounded_closedBall (x := (0 : W → W → ℝ)) (r := C)).subset fun g hg => ?_
    rw [mem_closedBall_zero_iff]; exact (norm_le_iff22 g C hC).mpr hg.2.2

lemma Phi_cont (ρ : W → ℝ) : Continuous (Phi ρ) := by unfold Phi; fun_prop

variable {G}

lemma inner_zero (bip : ∀ u v, G.Adj u v → side u ≠ side v) (g : W → W → ℝ)
    (hs : ∀ a b, g a b = g b a) (hz : ∀ a b, ¬ G.Adj a b → g a b = 0) (S : Finset W) :
    ∑ v ∈ S, ∑ u ∈ S, sg side v * g u v = 0 := by
  have h1 : ∀ v u, sg side v * g u v = - (sg side u * g v u) := by
    intro v u
    by_cases h : G.Adj u v
    · rw [sg_adj bip h, hs u v]; ring
    · rw [hz u v h, hz v u (fun h' => h h'.symm)]; ring
  have h2 : ∑ v ∈ S, ∑ u ∈ S, sg side v * g u v = - ∑ v ∈ S, ∑ u ∈ S, sg side v * g u v := by
    calc _ = ∑ v ∈ S, ∑ u ∈ S, -(sg side u * g v u) :=
          sum_congr rfl fun v _ => sum_congr rfl fun u _ => h1 v u
      _ = - ∑ u ∈ S, ∑ v ∈ S, sg side u * g v u := by
          rw [Finset.sum_comm]; simp only [Finset.sum_neg_distrib]
  linarith

/-- the perturbation of `g` by `d` on the edge `vw` -/
lemma perturb_sum (g : W → W → ℝ) {v w : W} (hvw : v ≠ w) (d : ℝ) (x : W) :
    ∑ y, (g y x + (if (y = v ∧ x = w) ∨ (y = w ∧ x = v) then d else 0))
      = ∑ y, g y x + ((if x = w then d else 0) + (if x = v then d else 0)) := by
  rw [sum_add_distrib]; congr 1
  by_cases hxw : x = w
  · subst hxw
    have : x ≠ v := fun h => hvw h.symm
    simp [this]
  · by_cases hxv : x = v
    · subst hxv; simp [hxw]
    · simp [hxw, hxv]

/-- saturation of the edges leaving the top level set of a minimiser -/
lemma saturate (bip : ∀ u v, G.Adj u v → side u ≠ side v) (ρ : W → ℝ) (C : ℝ)
    {g : W → W → ℝ} (hg : g ∈ box G C) (hmin : ∀ g' ∈ box G C, Phi ρ g ≤ Phi ρ g')
    {v w : W} (hadj : G.Adj v w)
    (hlt : sg side w * (ρ w - ∑ u, g u w) < sg side v * (ρ v - ∑ u, g u v)) :
    sg side v * g w v = C := by
  obtain ⟨hs, hz, hb⟩ := hg
  have hvw : v ≠ w := hadj.ne
  have hsw : sg side w = - sg side v := sg_adj bip hadj
  have hsq := sg_sq side v
  have habs := sg_abs side v
  have hle : |sg side v * g w v| ≤ C := by rw [abs_mul, habs, one_mul]; exact hb w v
  rw [abs_le] at hle
  by_contra hne
  have hlt' : sg side v * g w v < C := lt_of_le_of_ne hle.2 hne
  set U : W → ℝ := fun x => ρ x - ∑ u, g u x with hU
  set D := sg side v * U v - sg side w * U w with hD
  have hD0 : 0 < D := by simp only [hD, hU]; linarith
  set δ := min (C - sg side v * g w v) (D / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ1 : δ ≤ C - sg side v * g w v := min_le_left _ _
  have hδ2 : δ ≤ D / 2 := min_le_right _ _
  set d := sg side v * δ with hd
  set g' : W → W → ℝ := fun a b => g a b + (if (a = v ∧ b = w) ∨ (a = w ∧ b = v) then d else 0)
    with hg'
  have hmem : g' ∈ box G C := by
    refine ⟨?_, ?_, ?_⟩
    · intro a b
      simp only [hg']
      rw [hs a b]
      congr 1
      by_cases h1 : a = v ∧ b = w
      · simp [h1]
      · by_cases h2 : a = w ∧ b = v
        · simp [h2]
        · have h3 : ¬ ((b = v ∧ a = w) ∨ (b = w ∧ a = v)) := by tauto
          rw [if_neg (by tauto), if_neg h3]
    · intro a b hab
      have h3 : ¬ ((a = v ∧ b = w) ∨ (a = w ∧ b = v)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hab hadj
        · exact hab hadj.symm
      simp only [hg', if_neg h3, add_zero]; exact hz a b hab
    · intro a b
      simp only [hg']
      split_ifs with h3
      · have hgab : g a b = g w v := by
          rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hs _ _
          · rfl
        rw [hgab]
        have : |g w v + d| = |sg side v * g w v + δ| := by
          rw [← one_mul (|g w v + d|), ← habs, ← abs_mul, hd]
          congr 1; rw [mul_add, ← mul_assoc, hsq, one_mul]
        rw [this, abs_le]; constructor <;> linarith
      · rw [add_zero]; exact hb a b
  have hPhi : Phi ρ g' = Phi ρ g + 2 * δ ^ 2 - 2 * δ * D := by
    unfold Phi
    have e1 : ∀ x, ρ x - ∑ u, g' u x = U x - ((if x = w then d else 0) + (if x = v then d else 0)) := by
      intro x; simp only [hg', hU]; rw [perturb_sum g hvw d x]; ring
    simp_rw [e1]
    have e2 : ∀ x, (U x - ((if x = w then d else 0) + (if x = v then d else 0))) ^ 2
        = U x ^ 2 + ((if x = w then d ^ 2 - 2 * d * U w else 0)
          + (if x = v then d ^ 2 - 2 * d * U v else 0)) := by
      intro x
      by_cases hxw : x = w
      · subst hxw; simp [hvw.symm]; ring
      · by_cases hxv : x = v
        · subst hxv; simp [hxw]; ring
        · simp [hxw, hxv]
    simp_rw [e2]
    rw [sum_add_distrib, sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [mem_univ, if_true]
    have hd2 : d ^ 2 = δ ^ 2 := by rw [hd, mul_pow, sq (sg side v), hsq, one_mul]
    rw [hd2, hD, hsw, hd]
    simp only [hU]; ring
  have := hmin g' hmem
  rw [hPhi] at this
  nlinarith

/-- **Signed flow.** On a bipartite graph with edge expansion `κ`, a demand bounded by `r` with
zero signed total is the vertex-sum function of a symmetric edge weighting bounded by `r/κ`. -/
theorem flow_exists (bip : ∀ u v, G.Adj u v → side u ≠ side v) (κ r : ℝ) (hκ : 0 < κ)
    (hr : 0 ≤ r) (cut : ∀ S : Finset W, κ * min (S.card : ℝ) (Sᶜ.card : ℝ) ≤ ecount G S)
    (ρ : W → ℝ) (hρ : ∀ v, |ρ v| ≤ r) (hs : ∑ v, sg side v * ρ v = 0) :
    ∃ g, FlowOK G ρ (r / κ) g := by
  set C := r / κ with hC
  have hC0 : 0 ≤ C := by positivity
  have hne : (box G C).Nonempty := ⟨0, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => by simp [hC0]⟩
  obtain ⟨g, hg, hmin⟩ := (box_compact G C hC0).exists_isMinOn hne (Phi_cont ρ).continuousOn
  have hmin' : ∀ g' ∈ box G C, Phi ρ g ≤ Phi ρ g' := fun g' h' => hmin h'
  obtain ⟨hgs, hgz, hgb⟩ := hg
  refine ⟨g, hgs, hgz, hgb, ?_⟩
  set U : W → ℝ := fun x => ρ x - ∑ u, g u x with hU
  set ut : W → ℝ := fun x => sg side x * U x with hut
  have htot : ∑ x, ut x = 0 := by
    simp only [hut, hU, mul_sub, sum_sub_distrib, hs, Finset.mul_sum]
    have := inner_zero bip g hgs hgz univ
    linarith
  by_contra hall
  push Not at hall
  obtain ⟨v0, hv0⟩ := hall
  have hut0 : ut v0 ≠ 0 := by
    simp only [hut, hU]
    exact mul_ne_zero (by unfold sg; split_ifs <;> norm_num) (sub_ne_zero.mpr hv0.symm)
  obtain ⟨x, -, hx⟩ := Finset.exists_max_image univ ut ⟨v0, mem_univ _⟩
  set M := ut x with hM
  have hM0 : 0 < M := by
    by_contra hle
    push Not at hle
    have hall : ∀ y ∈ (univ : Finset W), ut y ≤ 0 := fun y _ => (hx y (mem_univ _)).trans hle
    have := (Finset.sum_eq_zero_iff_of_nonpos hall).mp htot v0 (mem_univ _)
    exact hut0 this
  set S := univ.filter (fun y => ut y = M) with hS
  have hxS : x ∈ S := by simp [hS, hM]
  have hSc : (1 : ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.mpr ⟨x, hxS⟩
  have hsumS : ∑ y ∈ S, ut y = S.card * M := by
    rw [Finset.sum_congr rfl fun y hy => (mem_filter.mp hy).2, sum_const, nsmul_eq_mul]
  -- decomposition of the level-set sum
  have hsplit : ∑ y ∈ S, ut y = ∑ y ∈ S, sg side y * ρ y - C * ecount G S := by
    have e1 : ∑ y ∈ S, ut y = ∑ y ∈ S, sg side y * ρ y
        - ∑ y ∈ S, ∑ u, sg side y * g u y := by
      simp only [hut, hU, mul_sub, sum_sub_distrib, Finset.mul_sum]
    have e2 : ∀ y, ∑ u, sg side y * g u y
        = ∑ u ∈ S, sg side y * g u y + ∑ u ∈ Sᶜ, sg side y * g u y := fun y =>
      (sum_add_sum_compl S _).symm
    have e3 : ∑ y ∈ S, ∑ u ∈ Sᶜ, sg side y * g u y = C * ecount G S := by
      unfold ecount
      rw [Finset.mul_sum]
      refine sum_congr rfl fun y hy => ?_
      rw [Finset.mul_sum]
      refine sum_congr rfl fun u hu => ?_
      by_cases hadj : G.Adj y u
      · rw [if_pos hadj, mul_one]
        refine saturate bip ρ C ⟨hgs, hgz, hgb⟩ hmin' hadj ?_
        have h1 : ut y = M := (mem_filter.mp hy).2
        have h2 : ut u ≠ M := fun h => (mem_compl.mp hu) (by simp [hS, h])
        have h3 : ut u ≤ M := hx u (mem_univ _)
        have : ut u < ut y := by rw [h1]; exact lt_of_le_of_ne h3 h2
        simpa [hut, hU] using this
      · rw [if_neg hadj, mul_zero, hgz u y (fun h => hadj h.symm), mul_zero]
    rw [e1, sum_congr rfl fun y _ => e2 y, sum_add_distrib, inner_zero bip g hgs hgz S, e3]
    ring
  -- bound on the demand of the level set
  have hb1 : ∑ y ∈ S, sg side y * ρ y ≤ r * S.card := by
    calc _ ≤ ∑ y ∈ S, r := sum_le_sum fun y _ => by
            have := hρ y
            calc sg side y * ρ y ≤ |sg side y * ρ y| := le_abs_self _
              _ = |ρ y| := by rw [abs_mul, sg_abs, one_mul]
              _ ≤ r := this
      _ = r * S.card := by rw [sum_const, nsmul_eq_mul, mul_comm]
  have hb2 : ∑ y ∈ S, sg side y * ρ y ≤ r * Sᶜ.card := by
    have e : ∑ y ∈ S, sg side y * ρ y = - ∑ y ∈ Sᶜ, sg side y * ρ y := by
      have := sum_add_sum_compl S (fun y => sg side y * ρ y)
      rw [hs] at this; linarith
    rw [e]
    calc _ ≤ ∑ y ∈ Sᶜ, r := by
            rw [← Finset.sum_neg_distrib]
            refine sum_le_sum fun y _ => ?_
            have := hρ y
            calc -(sg side y * ρ y) ≤ |sg side y * ρ y| := neg_le_abs _
              _ = |ρ y| := by rw [abs_mul, sg_abs, one_mul]
              _ ≤ r := this
      _ = r * Sᶜ.card := by rw [sum_const, nsmul_eq_mul, mul_comm]
  have hbmin : ∑ y ∈ S, sg side y * ρ y ≤ r * min (S.card : ℝ) (Sᶜ.card : ℝ) := by
    rw [mul_min_of_nonneg _ _ hr]; exact le_min hb1 hb2
  have hcut : r * min (S.card : ℝ) (Sᶜ.card : ℝ) ≤ C * ecount G S := by
    have := cut S
    calc r * min (S.card : ℝ) (Sᶜ.card : ℝ) = C * (κ * min (S.card : ℝ) (Sᶜ.card : ℝ)) := by
          rw [hC]; field_simp
      _ ≤ C * ecount G S := mul_le_mul_of_nonneg_left this hC0
  have : (S.card : ℝ) * M ≤ 0 := by linarith
  nlinarith

end Flow

/-! ### Hypotheses of the bipartite core and the correction round -/

section Main
variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
  {Δ : ℕ} (P : V → Finset (Fin Δ)) (side : V → Bool)

variable {H P side}
variable {κ m ε : ℝ}

lemma nn_le' (a b : V) : T11.nn P a b ≤ Δ := by
  have : (P a ∩ P b).card ≤ Δ := by
    simpa using Finset.card_le_univ (P a ∩ P b)
  unfold T11.nn; exact_mod_cast this

end Main

/-! ### From the `ExpCut` interface to the expansion of the transport graph -/

section Bridge
open OverfullExplicit.Palette.Cut

section Gen
variable {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]

lemma eC_eq_sum (X Y : Finset (V × Bool)) :
    (eC H X Y : ℝ) = ∑ p ∈ X, ∑ q ∈ Y, if H.Adj p.1 q.1 ∧ p.2 ≠ q.2 then (1 : ℝ) else 0 := by
  classical
  unfold eC
  rw [Finset.card_filter, Finset.sum_product]
  push_cast
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  unfold CovAdj
  split_ifs <;> simp_all

open Classical in
lemma expcut_ext {bip : Bool} {side : V → Bool} {κ : ℝ} (hc : ExpCut H bip side κ)
    (X Y : Finset (V × Bool)) (hX : X ⊆ CovW bip side)
    (hY : ∀ p, p ∈ Y ↔ p ∈ CovW bip side ∧ p ∉ X) :
    κ * min (X.card : ℝ) (Y.card : ℝ) ≤ eC H X Y := by
  have := hc X hX
  have e : CovW bip side \ X = Y := Finset.ext fun p => by rw [mem_sdiff, hY]
  rw [e] at this; exact this

end Gen

variable {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- ordinary case: the cover expansion -/
lemma cut_cover (side : V → Bool) (κ : ℝ) (hc : ExpCut H false side κ) (S : Finset (V × Bool)) :
    κ * min (S.card : ℝ) (Sᶜ.card : ℝ) ≤ ecount (T11.cover H) S := by
  have := expcut_ext H hc S Sᶜ (fun p _ => by simp [CovW]) (fun p => by simp [CovW])
  rw [eC_eq_sum] at this
  refine this.trans (le_of_eq ?_)
  unfold ecount
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rfl

/-- bipartite case: the side copy `v ↦ (v, side v)` -/
lemma cut_bip (side : V → Bool) (hbip : ∀ u v, H.Adj u v → side u ≠ side v) (κ : ℝ)
    (hc : ExpCut H true side κ) (S : Finset V) :
    κ * min (S.card : ℝ) (Sᶜ.card : ℝ) ≤ ecount H S := by
  let f : V ↪ V × Bool := ⟨fun v => (v, side v), fun a b h => (Prod.ext_iff.mp h).1⟩
  have hf : ∀ v, f v = (v, side v) := fun _ => rfl
  have hsub : S.map f ⊆ CovW true side := by
    intro p hp
    obtain ⟨v, -, rfl⟩ := mem_map.mp hp
    simp [CovW, hf]
  have hdiff : ∀ p, p ∈ Sᶜ.map f ↔ (p ∈ CovW true side ∧ p ∉ S.map f) := by
    intro p
    simp only [CovW, mem_filter, mem_univ, true_and, mem_map, mem_compl, hf, forall_const]
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨rfl, ?_⟩
      rintro ⟨u, hu, he⟩
      have : u = v := (Prod.ext_iff.mp he).1
      exact hv (this ▸ hu)
    · rintro ⟨h1, h2⟩
      refine ⟨p.1, fun h => h2 ⟨p.1, h, by rw [← h1]⟩, by rw [← h1]⟩
  have := expcut_ext H hc (S.map f) (Sᶜ.map f) hsub hdiff
  rw [eC_eq_sum, card_map, card_map, sum_map] at this
  refine this.trans (le_of_eq ?_)
  unfold ecount
  refine sum_congr rfl fun v _ => ?_
  rw [sum_map]
  refine sum_congr rfl fun u _ => ?_
  simp only [hf]
  by_cases hadj : H.Adj v u
  · rw [if_pos ⟨hadj, hbip v u hadj⟩, if_pos hadj]
  · rw [if_neg (fun h => hadj h.1), if_neg hadj]

end Bridge

/-! ### The interface `H4cut` -/

end T11Cut

end T11Cutfile
