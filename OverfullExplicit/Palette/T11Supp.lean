import Mathlib
import OverfullExplicit.Palette.T11Asym

/-!
# T11Supp: transport on colour supports, general deficiency δ ≤ .16

Step E2.  For each colour `c` the flow is solved on the subgraph
induced by `{v | c ∈ P v}` (expansion `κ - r`), extended by zero; the correction on an edge is the
flow minus its mean over the common palette `P a ∩ P b`.  Constants (`q = r/κ`, `t = 1 - 2δ`):

* movement per round `≤ 2 ‖res‖/(κ - r)` (`step_move`),
* residual `‖res'‖ ≤ 2 r ‖res‖/(κ - r)` (`step_res`), contraction `2q/(1-q)`,
* initial residual `≤ r/(t Δ)` (`w0_res`),
* total movement `≤ 2 r/(t (κ - 3r) Δ)`, hence `0 ≤ w ≤ 2/Δ` iff
  `2 r ≤ t (κ - 3 r)` and `κ - r ≤ 2 t (κ - 3 r)`.
-/

section T11Suppfile

open Finset

set_option linter.unusedSectionVars false

namespace OverfullExplicit.Palette.Cut

/-- **Interface of T11 on colour supports**, parametric in the vertex deficiency `δ ≤ .16`
(`Δ ≤ |P v| + δΔ`), the expansion `κ` and the missing-colour tolerance `r`.  The numerical
hypotheses are `3r < κ`, `2r ≤ (1-2δ)(κ-3r)` and `κ - r ≤ 2(1-2δ)(κ-3r)`; see
`T11Supp.conds_of_le` for the monotone form `δ ≤ δ₀`, `r ≤ q₀ κ`. -/
def H4supp : Prop :=
  ∀ (δ κ r : ℝ), 0 ≤ δ → δ ≤ 4 / 25 → 0 < κ → 3 * r < κ →
  2 * r ≤ (1 - 2 * δ) * (κ - 3 * r) → κ - r ≤ 2 * (1 - 2 * δ) * (κ - 3 * r) →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (Δ : ℕ)
  (P : V → Finset (Fin Δ)) (bip : Bool) (side : V → Bool),
  let bal : (V → V → Prop) → (V → Fin Δ → Prop) → Prop := fun E C =>
  (∀ v, {w | E v w}.ncard = {c | C v c}.ncard) ∧ ∀ c, if bip then
  {v | side v ∧ C v c}.ncard = {v | side v = false ∧ C v c}.ncard else Even {v | C v c}.ncard
  (bip → ∀ u v, H.Adj u v → side u ≠ side v) →
  ExpCut H bip side κ →
  bal H.Adj (fun v c => c ∈ P v) →
  (∀ v, (Δ : ℝ) ≤ (P v).card + δ * Δ) →
  (∀ c, ({v | (bip → side v) ∧ c ∉ P v}.ncard : ℝ) ≤ r ∧
    ({v | (bip → side v = false) ∧ c ∉ P v}.ncard : ℝ) ≤ r) →
  ∃ w : V → V → Fin Δ → ℝ,
  (∀ u v c, 0 ≤ w u v c ∧ w u v c ≤ 2 / Δ ∧ w u v c = w v u c ∧
  (w u v c ≠ 0 → H.Adj u v ∧ c ∈ P u ∧ c ∈ P v)) ∧
  (∀ u v, H.Adj u v → ∑ c, w u v c = 1) ∧ ∀ v c, c ∈ P v → ∑ u, w u v c = 1

end OverfullExplicit.Palette.Cut

namespace T11Supp

open T11Cut T11Asym

section Main
variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
  {Δ : ℕ} (P : V → Finset (Fin Δ)) (side : V → Bool)

/-- Hypotheses of the supported bipartite core, vertex deficiency `δΔ`. -/
structure HypS (δ κ r : ℝ) : Prop where
  hδ0 : 0 ≤ δ
  hδ : δ ≤ 4 / 25
  hκ : 0 < κ
  Δpos : (0 : ℝ) < Δ
  bip : ∀ u v, H.Adj u v → side u ≠ side v
  cut : ∀ S : Finset V, κ * min (S.card : ℝ) (Sᶜ.card : ℝ) ≤ ecount H S
  deg : ∀ v, (univ.filter (H.Adj v)).card = (P v).card
  col : ∀ c, (univ.filter (fun v => side v = true ∧ c ∈ P v)).card
      = (univ.filter (fun v => side v = false ∧ c ∈ P v)).card
  PΔ : ∀ v, (Δ : ℝ) ≤ (P v).card + δ * Δ
  missA : ∀ c, ((univ.filter (fun v => side v = true ∧ c ∉ P v)).card : ℝ) ≤ r
  missB : ∀ c, ((univ.filter (fun v => side v = false ∧ c ∉ P v)).card : ℝ) ≤ r
  hr3 : 3 * r < κ

variable {H P side}
variable {δ κ r : ℝ}

lemma HypS.r0 (h : HypS H P side δ κ r) : 0 ≤ r := by
  have hΔ : 0 < Δ := by exact_mod_cast h.Δpos
  exact le_trans (Nat.cast_nonneg _) (h.missA ⟨0, hΔ⟩)

lemma HypS.t_pos (h : HypS H P side δ κ r) : 0 < 1 - 2 * δ := by
  have := h.hδ; linarith

lemma HypS.tΔ_pos (h : HypS H P side δ κ r) : 0 < (1 - 2 * δ) * Δ :=
  mul_pos h.t_pos h.Δpos

lemma HypS.Kpos (h : HypS H P side δ κ r) : 0 < κ - r := by
  have := h.r0; have := h.hr3; have := h.hκ; linarith

lemma HypS.d_ge (h : HypS H P side δ κ r) (v : V) : (1 - 2 * δ) * Δ ≤ (P v).card := by
  have := h.PΔ v; have := h.hδ0; have := h.Δpos
  nlinarith

lemma HypS.d_pos (h : HypS H P side δ κ r) (v : V) : (0 : ℝ) < (P v).card :=
  lt_of_lt_of_le h.tΔ_pos (h.d_ge v)

lemma HypS.nn_ge (h : HypS H P side δ κ r) (a b : V) :
    (1 - 2 * δ) * (Δ : ℝ) ≤ T11.nn P a b := by
  have h1 := Finset.card_union_add_card_inter (P a) (P b)
  have h2 : (P a ∪ P b).card ≤ Δ := by
    simpa using Finset.card_le_univ (P a ∪ P b)
  have h1' : ((P a).card : ℝ) + (P b).card = (P a ∪ P b).card + (P a ∩ P b).card := by
    exact_mod_cast h1.symm
  have h2' : ((P a ∪ P b).card : ℝ) ≤ Δ := by exact_mod_cast h2
  have := h.PΔ a; have := h.PΔ b
  unfold T11.nn; linarith

lemma HypS.nn_pos (h : HypS H P side δ κ r) (a b : V) : 0 < T11.nn P a b :=
  lt_of_lt_of_le h.tΔ_pos (h.nn_ge a b)

lemma nn_le_card (a b : V) : T11.nn P a b ≤ (P b).card := by
  unfold T11.nn; exact_mod_cast Finset.card_le_card Finset.inter_subset_right

lemma HypS.missing_card (h : HypS H P side δ κ r) (v : V) (c : Fin Δ) :
    (((univ : Finset V).filter (fun u => H.Adj u v ∧ c ∉ P u)).card : ℝ) ≤ r := by
  cases hv : side v
  · refine le_trans ?_ (h.missA c)
    refine Nat.cast_le.mpr (Finset.card_le_card fun u hu => ?_)
    simp only [mem_filter, mem_univ, true_and] at hu ⊢
    have := h.bip u v hu.1
    refine ⟨?_, hu.2⟩
    rw [hv] at this; simpa using this
  · refine le_trans ?_ (h.missB c)
    refine Nat.cast_le.mpr (Finset.card_le_card fun u hu => ?_)
    simp only [mem_filter, mem_univ, true_and] at hu ⊢
    have := h.bip u v hu.1
    refine ⟨?_, hu.2⟩
    rw [hv] at this; simpa using this

/-- double counting: `Σ_{u ∼ v} |P(v)∖P(u)| ≤ |P(v)|·r` -/
lemma HypS.sum_dcnt (h : HypS H P side δ κ r) (v : V) :
    ∑ u, (if H.Adj u v then (dcnt P u v : ℝ) else 0) ≤ (P v).card * r := by
  have e : ∀ u, (if H.Adj u v then (dcnt P u v : ℝ) else 0)
      = ∑ c ∈ P v, (if H.Adj u v ∧ c ∉ P u then (1 : ℝ) else 0) := by
    intro u
    unfold dcnt
    rw [Finset.card_filter]
    push_cast
    by_cases hu : H.Adj u v
    · simp [hu]
    · simp [hu]
  simp_rw [e]
  rw [Finset.sum_comm]
  calc ∑ c ∈ P v, ∑ u, (if H.Adj u v ∧ c ∉ P u then (1 : ℝ) else 0)
      ≤ ∑ c ∈ P v, r := sum_le_sum fun c _ => by
        rw [Finset.sum_boole]; exact h.missing_card v c
    _ = _ := by rw [sum_const, nsmul_eq_mul]

lemma HypS.inv_diff (h : HypS H P side δ κ r) (u v : V) :
    1 / T11.nn P u v - 1 / (P v).card = dcnt P u v / (T11.nn P u v * (P v).card) := by
  have hn := h.nn_pos u v
  have hd := h.d_pos v
  have := nn_add_dcnt (P := P) u v
  field_simp
  linarith

lemma HypS.inv_diff_nonneg (h : HypS H P side δ κ r) (u v : V) :
    0 ≤ 1 / T11.nn P u v - 1 / (P v).card := by
  rw [h.inv_diff]
  have hn := h.nn_pos u v
  have hd := h.d_pos v
  positivity

lemma HypS.inv_diff_le (h : HypS H P side δ κ r) (u v : V) :
    1 / T11.nn P u v - 1 / (P v).card ≤ dcnt P u v / ((1 - 2 * δ) * Δ * (P v).card) := by
  rw [h.inv_diff]
  have hn := h.nn_pos u v
  have hd := h.d_pos v
  have hng := h.nn_ge u v
  have hD : (0 : ℝ) ≤ dcnt P u v := Nat.cast_nonneg _
  have := h.tΔ_pos
  apply div_le_div_of_nonneg_left hD (by positivity)
  exact mul_le_mul_of_nonneg_right hng hd.le

lemma HypS.res_colsum {w : V → V → Fin Δ → ℝ} (h : HypS H P side δ κ r) (hw : T11.Inv H P w)
    (v : V) : ∑ c, T11.res P w v c = 0 := by
  unfold T11.res
  rw [← Finset.sum_filter, Finset.sum_sub_distrib]
  have e1 : ∑ x ∈ univ.filter (fun c => c ∈ P v), (1 : ℝ) = (P v).card := by
    have : univ.filter (fun c => c ∈ P v) = P v := by ext; simp
    simp [this]
  have e2 : ∑ c ∈ univ.filter (fun c => c ∈ P v), ∑ u, w u v c = (P v).card := by
    have : univ.filter (fun c => c ∈ P v) = P v := by ext; simp
    rw [this, Finset.sum_comm]
    have : ∀ u, ∑ c ∈ P v, w u v c = if H.Adj u v then 1 else 0 := by
      intro u
      by_cases hu : H.Adj u v
      · rw [if_pos hu, ← hw.2.2 u v hu]
        exact Finset.sum_subset (subset_univ _) fun c _ hc => hw.supp_right hc
      · rw [if_neg hu]
        exact sum_eq_zero fun c _ => hw.supp_adj hu
    simp only [this, Finset.sum_boole]
    have h2 : univ.filter (fun u => H.Adj u v) = univ.filter (H.Adj v) := by
      ext u; simp [H.adj_comm]
    rw [h2, h.deg v]
  rw [e1, e2, sub_self]

lemma HypS.res_sides {w : V → V → Fin Δ → ℝ} (h : HypS H P side δ κ r) (hw : T11.Inv H P w)
    (c : Fin Δ) : T11.sA side (T11.res P w) c = T11.sB side (T11.res P w) c := by
  unfold T11.sA T11.sB
  simp only [hw.res_eq, sum_sub_distrib]
  have e1 : ∑ v ∈ T11.SA side, (if c ∈ P v then (1:ℝ) else 0)
      = ((univ.filter (fun v => side v = true ∧ c ∈ P v)).card : ℝ) := by
    rw [Finset.sum_boole, Finset.filter_filter]
  have e2 : ∑ v ∈ T11.SB side, (if c ∈ P v then (1:ℝ) else 0)
      = ((univ.filter (fun v => side v = false ∧ c ∈ P v)).card : ℝ) := by
    rw [Finset.sum_boole, Finset.filter_filter]
  have cA : ∀ v ∈ T11.SA side, ∑ u, w u v c = ∑ u ∈ T11.SB side, w u v c := by
    intro v hv
    refine (Finset.sum_subset (subset_univ _) fun u _ hu => ?_).symm
    have hv' : side v = true := by simpa using hv
    have hu' : side u = true := by simpa using hu
    exact hw.supp_adj (fun hadj => h.bip u v hadj (by rw [hv', hu']))
  have cB : ∀ v ∈ T11.SB side, ∑ u, w u v c = ∑ u ∈ T11.SA side, w u v c := by
    intro v hv
    refine (Finset.sum_subset (subset_univ _) fun u _ hu => ?_).symm
    have hv' : side v = false := by simpa using hv
    have hu' : side u = false := by simpa using hu
    exact hw.supp_adj (fun hadj => h.bip u v hadj (by rw [hv', hu']))
  rw [e1, e2, sum_congr rfl cA, sum_congr rfl cB, h.col c]
  congr 1
  rw [Finset.sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => hw.1 _ _ _

/-! ### The support graph of a colour and the supported flow -/

section Supp

/-- the graph induced on the vertices admitting `c` -/
def suppG (H : SimpleGraph V) (P : V → Finset (Fin Δ)) (c : Fin Δ) :
    SimpleGraph {v : V // c ∈ P v} := H.comap Subtype.val

instance suppG_dec (c : Fin Δ) : DecidableRel (suppG H P c).Adj :=
  fun a b => inferInstanceAs (Decidable (H.Adj a.1 b.1))

/-- expansion of the support graph for the smaller side -/
lemma supp_cut_aux (h : HypS H P side δ κ r) (c : Fin Δ) (S : Finset {v : V // c ∈ P v})
    (hS : S.card ≤ Sᶜ.card) :
    (κ - r) * (S.card : ℝ) ≤ ecount (suppG H P c) S := by
  classical
  let emb : {v : V // c ∈ P v} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  set S' : Finset V := S.map emb with hS'
  have hcard : S'.card = S.card := Finset.card_map _
  have hsub : Sᶜ.map emb ⊆ S'ᶜ := by
    intro y hy
    simp only [mem_map, mem_compl, hS', emb] at hy ⊢
    obtain ⟨a, ha, rfl⟩ := hy
    rintro ⟨b, hb, hba⟩
    exact ha (by simpa [Subtype.ext hba] using hb)
  have hc2 : Sᶜ.card ≤ S'ᶜ.card := by
    calc Sᶜ.card = (Sᶜ.map emb).card := (Finset.card_map _).symm
      _ ≤ S'ᶜ.card := Finset.card_le_card hsub
  have hmin : min (S'.card : ℝ) (S'ᶜ.card : ℝ) = S.card := by
    rw [hcard]
    exact min_eq_left (by exact_mod_cast hS.trans hc2)
  have hcut := h.cut S'
  rw [hmin] at hcut
  -- split the inner sum
  have hfin : S'ᶜ.filter (fun y => c ∈ P y) = Sᶜ.map emb := by
    ext y
    simp only [mem_filter, mem_compl, mem_map, hS', emb]
    constructor
    · rintro ⟨hy, hcy⟩
      refine ⟨⟨y, hcy⟩, ?_, rfl⟩
      intro hyS
      exact hy ⟨⟨y, hcy⟩, hyS, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      refine ⟨?_, a.2⟩
      rintro ⟨b, hb, hba⟩
      exact ha (by simpa [Subtype.ext hba] using hb)
  have key : ecount H S' ≤ ecount (suppG H P c) S + r * S.card := by
    unfold ecount
    rw [hS', Finset.sum_map]
    have : ∀ x ∈ S, (∑ y ∈ (S.map emb)ᶜ, if H.Adj (emb x) y then (1 : ℝ) else 0)
        ≤ (∑ y ∈ Sᶜ, if (suppG H P c).Adj x y then (1 : ℝ) else 0) + r := by
      intro x _
      rw [← hS', ← Finset.sum_filter_add_sum_filter_not _ (fun y => c ∈ P y), hfin, Finset.sum_map]
      refine add_le_add (le_of_eq ?_) ?_
      · refine Finset.sum_congr rfl fun y _ => ?_
        rfl
      · rw [Finset.sum_boole]
        calc _ ≤ (((univ : Finset V).filter (fun u => H.Adj u x.1 ∧ c ∉ P u)).card : ℝ) := by
              refine Nat.cast_le.mpr (Finset.card_le_card fun y hy => ?_)
              simp only [mem_filter, mem_univ, true_and] at hy ⊢
              exact ⟨(H.adj_comm _ _).mp hy.2, hy.1.2⟩
          _ ≤ r := h.missing_card x.1 c
    calc _ ≤ ∑ x ∈ S, ((∑ y ∈ Sᶜ, if (suppG H P c).Adj x y then (1 : ℝ) else 0) + r) :=
          Finset.sum_le_sum this
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
  have hκS : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
  nlinarith

lemma supp_cut (h : HypS H P side δ κ r) (c : Fin Δ) (S : Finset {v : V // c ∈ P v}) :
    (κ - r) * min (S.card : ℝ) (Sᶜ.card : ℝ) ≤ ecount (suppG H P c) S := by
  have hK := h.Kpos
  by_cases hS : S.card ≤ Sᶜ.card
  · rw [min_eq_left (by exact_mod_cast hS)]
    exact supp_cut_aux h c S hS
  · push Not at hS
    rw [min_eq_right (by exact_mod_cast hS.le)]
    have := supp_cut_aux h c Sᶜ (by rw [compl_compl]; exact hS.le)
    rwa [ecount_compl] at this

/-- **Supported flow**: a flow on `{v | c ∈ P v}`, extended by zero. -/
lemma flow_supp (h : HypS H P side δ κ r) (c : Fin Δ) (R : ℝ) (hR : 0 ≤ R) (ρ : V → ℝ)
    (hρ0 : ∀ v, c ∉ P v → ρ v = 0) (hρ : ∀ v, |ρ v| ≤ R)
    (hs : ∑ v, sg side v * ρ v = 0) :
    ∃ g : V → V → ℝ, (∀ a b, g a b = g b a) ∧
      (∀ a b, ¬ (H.Adj a b ∧ c ∈ P a ∧ c ∈ P b) → g a b = 0) ∧
      (∀ a b, |g a b| ≤ R / (κ - r)) ∧ ∀ v, ∑ u, g u v = ρ v := by
  classical
  have hK := h.Kpos
  have hbip : ∀ u v : {v : V // c ∈ P v}, (suppG H P c).Adj u v → (side u.1) ≠ side v.1 :=
    fun u v huv => h.bip u.1 v.1 huv
  have hs' : ∑ x : {v : V // c ∈ P v}, sg (fun x : {v : V // c ∈ P v} => side x.1) x * ρ x.1 = 0 := by
    rw [← hs, ← Finset.sum_filter_add_sum_filter_not univ (fun v => c ∈ P v)
      (fun v => sg side v * ρ v)]
    have h0 : ∑ v ∈ univ.filter (fun v => ¬ c ∈ P v), sg side v * ρ v = 0 :=
      sum_eq_zero fun v hv => by
        have := (mem_filter.mp hv).2
        rw [hρ0 v this, mul_zero]
    rw [h0, add_zero]
    rw [Finset.sum_subtype (univ.filter (fun v => c ∈ P v)) (p := fun v => c ∈ P v)
      (by simp) (fun v => sg side v * ρ v)]
    rfl
  obtain ⟨g', hg1, hg2, hg3, hg4⟩ := flow_exists (G := suppG H P c)
    (side := fun x : {v : V // c ∈ P v} => side x.1) hbip (κ - r) R hK hR
    (supp_cut h c) (fun x => ρ x.1) (fun x => hρ x.1) hs'
  refine ⟨fun a b => if hab : c ∈ P a ∧ c ∈ P b then g' ⟨a, hab.1⟩ ⟨b, hab.2⟩ else 0,
    ?_, ?_, ?_, ?_⟩
  · intro a b
    by_cases hab : c ∈ P a ∧ c ∈ P b
    · have hba : c ∈ P b ∧ c ∈ P a := ⟨hab.2, hab.1⟩
      simp only [dif_pos hab, dif_pos hba]
      exact hg1 _ _
    · have hba : ¬ (c ∈ P b ∧ c ∈ P a) := fun hh => hab ⟨hh.2, hh.1⟩
      simp only [dif_neg hab, dif_neg hba]
  · intro a b hn
    by_cases hab : c ∈ P a ∧ c ∈ P b
    · simp only [dif_pos hab]
      refine hg2 _ _ ?_
      intro hadj
      exact hn ⟨hadj, hab⟩
    · simp only [dif_neg hab]
  · intro a b
    by_cases hab : c ∈ P a ∧ c ∈ P b
    · simp only [dif_pos hab]; exact hg3 _ _
    · simp only [dif_neg hab, abs_zero]; positivity
  · intro v
    by_cases hv : c ∈ P v
    · have e : ∀ u : V, (if hab : c ∈ P u ∧ c ∈ P v then g' ⟨u, hab.1⟩ ⟨v, hab.2⟩ else 0)
          = if hu : c ∈ P u then g' ⟨u, hu⟩ ⟨v, hv⟩ else 0 := by
        intro u
        by_cases hu : c ∈ P u
        · simp [hu, hv]
        · simp [hu]
      simp only [e]
      rw [← Finset.sum_filter_add_sum_filter_not univ (fun u => c ∈ P u)]
      have h0 : ∑ u ∈ univ.filter (fun u => ¬ c ∈ P u),
          (if hu : c ∈ P u then g' ⟨u, hu⟩ ⟨v, hv⟩ else 0) = 0 :=
        sum_eq_zero fun u hu => by
          have := (mem_filter.mp hu).2
          simp [this]
      rw [h0, add_zero]
      have : ∑ u, g' u ⟨v, hv⟩ = ρ v := hg4 ⟨v, hv⟩
      rw [← this]
      rw [Finset.sum_subtype (univ.filter (fun u => c ∈ P u)) (p := fun u => c ∈ P u)
        (by simp) (fun u => if hu : c ∈ P u then g' ⟨u, hu⟩ ⟨v, hv⟩ else 0)]
      refine sum_congr rfl fun u _ => ?_
      rw [dif_pos u.2]
    · rw [hρ0 v hv]
      exact sum_eq_zero fun u _ => by simp [hv]

end Supp

/-! ### The correction round -/

section Step
variable (H P)

/-- a symmetric edge function supported on the triangles `(a, b, c)`, bounded by `C`, with
vertex sums `ρc` -/
def FS (C : ℝ) (ρc : V → ℝ) (c : Fin Δ) (g : V → V → ℝ) : Prop :=
  (∀ a b, g a b = g b a) ∧ (∀ a b, ¬ (H.Adj a b ∧ c ∈ P a ∧ c ∈ P b) → g a b = 0) ∧
  (∀ a b, |g a b| ≤ C) ∧ ∀ v, ∑ u, g u v = ρc v

open Classical in
/-- the supported flow of colour `c` for the residual `ρ` (`K = κ - r`) -/
noncomputable def flowS (K : ℝ) (ρ : V → Fin Δ → ℝ) (c : Fin Δ) : V → V → ℝ :=
  if hh : ∃ g, FS H P (‖ρ‖ / K) (fun v => ρ v c) c g then hh.choose else 0

/-- the mean of the flows over the common palette -/
noncomputable def mS (K : ℝ) (ρ : V → Fin Δ → ℝ) (a b : V) : ℝ :=
  (∑ c ∈ P a ∩ P b, flowS H P K ρ c a b) / T11.nn P a b

/-- one correction round: flow minus its mean over the common palette -/
noncomputable def stepS (K : ℝ) (w : V → V → Fin Δ → ℝ) : V → V → Fin Δ → ℝ := fun a b c =>
  w a b c + if (H.Adj a b ∧ c ∈ P a ∧ c ∈ P b) then
    flowS H P K (T11.res P w) c a b - mS H P K (T11.res P w) a b else 0

variable {H P}

lemma HypS.flow_ex {w : V → V → Fin Δ → ℝ} (h : HypS H P side δ κ r) (hw : T11.Inv H P w)
    (c : Fin Δ) : ∃ g, FS H P (‖T11.res P w‖ / (κ - r)) (fun v => T11.res P w v c) c g := by
  have hρ := (T11.norm_le_iff2 (T11.res P w) _ (norm_nonneg _)).mp le_rfl
  refine flow_supp h c _ (norm_nonneg _) (fun v => T11.res P w v c) ?_ (fun v => hρ v c) ?_
  · intro v hv; simp [T11.res, hv]
  · rw [sg_sum]
    have := h.res_sides hw c
    unfold T11.sA T11.sB at this
    linarith

lemma HypS.spec {w : V → V → Fin Δ → ℝ} (h : HypS H P side δ κ r) (hw : T11.Inv H P w)
    (c : Fin Δ) : FS H P (‖T11.res P w‖ / (κ - r)) (fun v => T11.res P w v c) c
      (flowS H P (κ - r) (T11.res P w) c) := by
  unfold flowS
  rw [dif_pos (h.flow_ex hw c)]
  exact (h.flow_ex hw c).choose_spec

lemma HypS.mS_symm {w : V → V → Fin Δ → ℝ} (h : HypS H P side δ κ r) (hw : T11.Inv H P w)
    (a b : V) : mS H P (κ - r) (T11.res P w) a b = mS H P (κ - r) (T11.res P w) b a := by
  unfold mS
  rw [Finset.inter_comm (P a) (P b), T11.nn_symm (P := P) a b]
  congr 1
  exact sum_congr rfl fun c _ => (h.spec hw c).1 a b

lemma HypS.S_abs {w : V → V → Fin Δ → ℝ} (h : HypS H P side δ κ r) (hw : T11.Inv H P w)
    (a b : V) :
    |∑ c ∈ P a ∩ P b, flowS H P (κ - r) (T11.res P w) c a b|
      ≤ T11.nn P a b * (‖T11.res P w‖ / (κ - r)) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ c ∈ P a ∩ P b, ‖T11.res P w‖ / (κ - r) :=
        sum_le_sum fun c _ => (h.spec hw c).2.2.1 a b
    _ = _ := by rw [sum_const, nsmul_eq_mul]; rfl

lemma HypS.step_inv (h : HypS H P side δ κ r) {w : V → V → Fin Δ → ℝ} (hw : T11.Inv H P w) :
    T11.Inv H P (stepS H P (κ - r) w) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c
    simp only [stepS]
    rw [hw.1 a b c, (h.spec hw c).1 a b, h.mS_symm hw a b]
    have : (H.Adj a b ∧ c ∈ P a ∧ c ∈ P b) ↔ (H.Adj b a ∧ c ∈ P b ∧ c ∈ P a) := by
      rw [H.adj_comm]; tauto
    simp only [this]
  · intro a b c hc
    simp only [stepS, if_neg hc, hw.2.1 a b c hc, add_zero]
  · intro a b hab
    simp only [stepS, sum_add_distrib]
    rw [hw.2.2 a b hab]
    have hn := h.nn_pos a b
    set X : Fin Δ → ℝ := fun c => flowS H P (κ - r) (T11.res P w) c a b
      - mS H P (κ - r) (T11.res P w) a b with hX
    have e1 : ∀ c, (if (H.Adj a b ∧ c ∈ P a ∧ c ∈ P b) then X c else 0)
        = if c ∈ P a ∩ P b then X c else 0 := by
      intro c; simp [hab, Finset.mem_inter]
    simp only [hX] at e1 ⊢
    simp_rw [e1]
    rw [Finset.sum_ite_mem, univ_inter, sum_sub_distrib, sum_const, nsmul_eq_mul]
    have : ((P a ∩ P b).card : ℝ) * mS H P (κ - r) (T11.res P w) a b
        = ∑ c ∈ P a ∩ P b, flowS H P (κ - r) (T11.res P w) c a b := by
      unfold mS T11.nn at *
      field_simp
    rw [this]; ring

lemma HypS.step_move (h : HypS H P side δ κ r) {w : V → V → Fin Δ → ℝ} (hw : T11.Inv H P w)
    (a b : V) (c : Fin Δ) :
    |stepS H P (κ - r) w a b c - w a b c| ≤ 2 * (‖T11.res P w‖ / (κ - r)) := by
  have hK := h.Kpos
  have hB0 : 0 ≤ ‖T11.res P w‖ / (κ - r) := by positivity
  simp only [stepS, add_sub_cancel_left]
  split_ifs
  · have h1 := (h.spec hw c).2.2.1 a b
    have h2 : |mS H P (κ - r) (T11.res P w) a b| ≤ ‖T11.res P w‖ / (κ - r) := by
      unfold mS
      have hn := h.nn_pos a b
      rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]
      have := h.S_abs hw a b
      linarith
    have := abs_sub (flowS H P (κ - r) (T11.res P w) c a b) (mS H P (κ - r) (T11.res P w) a b)
    linarith
  · simp; positivity

end Step

/-- **The supported residual bound**: `‖res'‖ ≤ 2 r ‖res‖/(κ - r)`, contraction `2q/(1-q)`. -/
lemma HypS.step_res (h : HypS H P side δ κ r) {w : V → V → Fin Δ → ℝ} (hw : T11.Inv H P w)
    (v : V) (c : Fin Δ) :
    |T11.res P (stepS H P (κ - r) w) v c| ≤ 2 * r * (‖T11.res P w‖ / (κ - r)) := by
  have hK := h.Kpos
  have hr0 := h.r0
  set ρ := T11.res P w with hρdef
  set B := ‖ρ‖ / (κ - r) with hB
  have hB0 : 0 ≤ B := by positivity
  have hrB : 0 ≤ r * B := mul_nonneg hr0 hB0
  by_cases hc : c ∈ P v
  swap
  · simp only [T11.res, hc, if_false, abs_zero]; positivity
  have hsp := fun c' => h.spec hw c'
  set g : Fin Δ → V → V → ℝ := fun c' => flowS H P (κ - r) ρ c' with hg
  set S : V → ℝ := fun u => ∑ c' ∈ P u ∩ P v, g c' u v with hS
  set d : ℝ := ((P v).card : ℝ) with hd
  have hd0 : 0 < d := h.d_pos v
  have hS2 : ∀ u, S u = ∑ c' ∈ P v, g c' u v := by
    intro u
    refine Finset.sum_subset Finset.inter_subset_right (fun c' hc' hn => ?_)
    refine (hsp c').2.1 u v ?_
    rintro ⟨_, h1, h2⟩
    exact hn (Finset.mem_inter.mpr ⟨h1, h2⟩)
  have hSna : ∀ u, ¬ H.Adj u v → S u = 0 := fun u hu =>
    sum_eq_zero fun c' _ => (hsp c').2.1 u v (fun hh => hu hh.1)
  have hSsum : ∑ u, S u = 0 := by
    simp_rw [hS2]
    rw [Finset.sum_comm]
    have : ∀ c' ∈ P v, ∑ u, g c' u v = ρ v c' := fun c' _ => (hsp c').2.2.2 v
    rw [sum_congr rfl this]
    rw [← h.res_colsum hw v]
    exact Finset.sum_subset (subset_univ _) (fun c' _ hn => by simp [hρdef, T11.res, hn])
  have hSb : ∀ u, |S u| ≤ T11.nn P u v * B := fun u => h.S_abs hw u v
  have hnd : ∀ u, T11.nn P u v ≤ d := fun u => nn_le_card u v
  -- the residual identity
  have hmS : ∀ u, mS H P (κ - r) ρ u v = S u / T11.nn P u v := fun u => rfl
  have e1 : T11.res P (stepS H P (κ - r) w) v c
      = ∑ u, (if (H.Adj u v ∧ c ∈ P u) then S u / T11.nn P u v else 0) := by
    have r1 : T11.res P (stepS H P (κ - r) w) v c = 1 - ∑ u, stepS H P (κ - r) w u v c := by
      simp [T11.res, hc]
    have r2 : ρ v c = 1 - ∑ u, w u v c := by simp [hρdef, T11.res, hc]
    have r3 : ∑ u, stepS H P (κ - r) w u v c = ∑ u, w u v c +
        (∑ u, g c u v - ∑ u, (if (H.Adj u v ∧ c ∈ P u) then S u / T11.nn P u v else 0)) := by
      simp only [stepS, sum_add_distrib]
      congr 1
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun u _ => ?_
      by_cases hcu : H.Adj u v ∧ c ∈ P u
      · simp only [hcu, hc, and_self, if_true]
        rfl
      · have : ¬ (H.Adj u v ∧ c ∈ P u ∧ c ∈ P v) := fun hh => hcu ⟨hh.1, hh.2.1⟩
        simp only [hcu, this, if_false, sub_zero]
        exact ((hsp c).2.1 u v this).symm
    have r4 : ∑ u, g c u v = ρ v c := (hsp c).2.2.2 v
    rw [r1, r3, r4, r2]; ring
  -- split with the mean over `P v`
  have hA : ∑ u, (if (H.Adj u v ∧ c ∈ P u) then S u else 0)
      = - ∑ u, (if (H.Adj u v ∧ c ∉ P u) then S u else 0) := by
    have : ∀ u, S u = (if (H.Adj u v ∧ c ∈ P u) then S u else 0)
        + (if (H.Adj u v ∧ c ∉ P u) then S u else 0) := by
      intro u
      by_cases ha : H.Adj u v
      · by_cases hcu : c ∈ P u <;> simp [ha, hcu]
      · simp [ha, hSna u ha]
    have h2 := hSsum
    rw [sum_congr rfl fun u _ => this u, sum_add_distrib] at h2
    linarith
  have hsplit : ∑ u, (if (H.Adj u v ∧ c ∈ P u) then S u / T11.nn P u v else 0)
      = ∑ u, (if (H.Adj u v ∧ c ∈ P u) then S u * (1 / T11.nn P u v - 1 / d) else 0)
        - (1 / d) * ∑ u, (if (H.Adj u v ∧ c ∉ P u) then S u else 0) := by
    have : ∀ u, (if (H.Adj u v ∧ c ∈ P u) then S u / T11.nn P u v else 0)
        = (if (H.Adj u v ∧ c ∈ P u) then S u * (1 / T11.nn P u v - 1 / d) else 0)
          + (1 / d) * (if (H.Adj u v ∧ c ∈ P u) then S u else 0) := by
      intro u
      split_ifs
      · ring
      · ring
    rw [sum_congr rfl fun u _ => this u, sum_add_distrib, ← Finset.mul_sum, hA]
    ring
  -- bound `T1`
  have t1 : |∑ u, (if (H.Adj u v ∧ c ∈ P u) then S u * (1 / T11.nn P u v - 1 / d) else 0)|
      ≤ r * B := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have pt : ∀ u, |(if (H.Adj u v ∧ c ∈ P u) then S u * (1 / T11.nn P u v - 1 / d) else 0)|
        ≤ B / d * (if H.Adj u v then (dcnt P u v : ℝ) else 0) := by
      intro u
      by_cases hcu : H.Adj u v ∧ c ∈ P u
      · rw [if_pos hcu, if_pos hcu.1, abs_mul, abs_of_nonneg (h.inv_diff_nonneg u v), hd,
          h.inv_diff u v]
        have hn := h.nn_pos u v
        have hD : (0 : ℝ) ≤ dcnt P u v := Nat.cast_nonneg _
        calc |S u| * (dcnt P u v / (T11.nn P u v * (P v).card))
            ≤ (T11.nn P u v * B) * (dcnt P u v / (T11.nn P u v * (P v).card)) :=
              mul_le_mul_of_nonneg_right (hSb u) (by positivity)
          _ = B / d * dcnt P u v := by rw [hd]; field_simp
      · rw [if_neg hcu, abs_zero]
        have : (0 : ℝ) ≤ if H.Adj u v then (dcnt P u v : ℝ) else 0 := by
          split_ifs <;> simp
        positivity
    refine (sum_le_sum fun u _ => pt u).trans ?_
    rw [← Finset.mul_sum]
    calc B / d * ∑ u, (if H.Adj u v then (dcnt P u v : ℝ) else 0)
        ≤ B / d * (d * r) := mul_le_mul_of_nonneg_left (h.sum_dcnt v) (by positivity)
      _ = r * B := by field_simp
  -- bound `T2`
  have t2 : |(1 / d) * ∑ u, (if (H.Adj u v ∧ c ∉ P u) then S u else 0)| ≤ r * B := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have s : |∑ u, (if (H.Adj u v ∧ c ∉ P u) then S u else 0)| ≤ r * (d * B) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ u, (if u ∈ (univ : Finset V).filter (fun u => H.Adj u v ∧ c ∉ P u)
              then d * B else 0) := by
            refine sum_le_sum fun u _ => ?_
            by_cases hcu : H.Adj u v ∧ c ∉ P u
            · rw [if_pos hcu, if_pos (by simpa using hcu)]
              exact (hSb u).trans (mul_le_mul_of_nonneg_right (hnd u) hB0)
            · rw [if_neg hcu, if_neg (by simpa using hcu), abs_zero]
        _ = (((univ : Finset V).filter (fun u => H.Adj u v ∧ c ∉ P u)).card : ℝ) * (d * B) := by
            rw [Finset.sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
        _ ≤ r * (d * B) :=
            mul_le_mul_of_nonneg_right (h.missing_card v c) (by positivity)
    calc 1 / d * |∑ u, (if (H.Adj u v ∧ c ∉ P u) then S u else 0)|
        ≤ 1 / d * (r * (d * B)) := mul_le_mul_of_nonneg_left s (by positivity)
      _ = r * B := by field_simp
  rw [e1, hsplit]
  have := abs_sub (∑ u, (if (H.Adj u v ∧ c ∈ P u) then S u * (1 / T11.nn P u v - 1 / d) else 0))
    ((1 / d) * ∑ u, (if (H.Adj u v ∧ c ∉ P u) then S u else 0))
  linarith

/-! ### The initial residual -/

lemma HypS.w0_inv (h : HypS H P side δ κ r) : T11.Inv H P (T11.w0 H P) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c
    simp only [T11.w0, T11.nn_symm (P := P) a b]
    have : (H.Adj a b ∧ c ∈ P a ∧ c ∈ P b) ↔ (H.Adj b a ∧ c ∈ P b ∧ c ∈ P a) := by
      rw [H.adj_comm]; tauto
    simp only [this]
  · intro a b c hc; simp [T11.w0, hc]
  · intro a b hab
    have hn := h.nn_pos a b
    have e1 : ∑ c, T11.w0 H P a b c
        = ∑ c ∈ (univ : Finset (Fin Δ)).filter (fun c => c ∈ P a ∩ P b), 1 / T11.nn P a b := by
      rw [Finset.sum_filter]
      refine sum_congr rfl fun c _ => ?_
      simp [T11.w0, hab, Finset.mem_inter]
    rw [e1, sum_const, nsmul_eq_mul]
    have e2 : ((univ : Finset (Fin Δ)).filter (fun c => c ∈ P a ∩ P b)).card
        = (P a ∩ P b).card := by
      congr 1; ext c; simp
    rw [e2]; unfold T11.nn at hn ⊢; field_simp

/-- **Initial residual** `≤ r/(tΔ)`, `t = 1 - 2δ`. -/
lemma HypS.w0_res (h : HypS H P side δ κ r) (v : V) (c : Fin Δ) :
    |T11.res P (T11.w0 H P) v c| ≤ r / ((1 - 2 * δ) * Δ) := by
  have hΔ := h.Δpos
  have hr0 := h.r0
  have htΔ := h.tΔ_pos
  by_cases hc : c ∈ P v
  swap
  · simp only [T11.res, hc, if_false, abs_zero]; positivity
  set d : ℝ := ((P v).card : ℝ) with hd
  have hd0 : 0 < d := h.d_pos v
  have hdg : (1 - 2 * δ) * (Δ : ℝ) ≤ d := h.d_ge v
  have hone : ∑ u, (if H.Adj u v then 1 / d else 0) = 1 := by
    rw [← Finset.sum_filter, sum_const, nsmul_eq_mul]
    have h2 : univ.filter (fun u => H.Adj u v) = univ.filter (H.Adj v) := by
      ext u; simp [H.adj_comm]
    rw [h2, h.deg v, ← hd]; field_simp
  have e1 : T11.res P (T11.w0 H P) v c
      = ∑ u, (if (H.Adj u v ∧ c ∉ P u) then 1 / d else 0)
        - ∑ u, (if (H.Adj u v ∧ c ∈ P u) then 1 / T11.nn P u v - 1 / d else 0) := by
    have r1 : T11.res P (T11.w0 H P) v c = 1 - ∑ u, T11.w0 H P u v c := by
      simp [T11.res, hc]
    have r2 : (1:ℝ) - ∑ u, T11.w0 H P u v c
        = ∑ u, (if H.Adj u v then 1 / d else 0) - ∑ u, T11.w0 H P u v c := by rw [hone]
    rw [r1, r2, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun u _ => ?_
    by_cases ha : H.Adj u v
    · by_cases hcu : c ∈ P u
      · simp [T11.w0, ha, hcu, hc]
      · simp [T11.w0, ha, hcu]
    · simp [T11.w0, ha]
  set P1 := ∑ u, (if (H.Adj u v ∧ c ∉ P u) then 1 / d else 0) with hP1
  set P2 := ∑ u, (if (H.Adj u v ∧ c ∈ P u) then 1 / T11.nn P u v - 1 / d else 0)
  have p1a : 0 ≤ P1 := sum_nonneg fun u _ => by split_ifs <;> positivity
  have p1b : P1 ≤ r / ((1 - 2 * δ) * Δ) := by
    have : P1 = (((univ : Finset V).filter (fun u => H.Adj u v ∧ c ∉ P u)).card : ℝ) * (1 / d) := by
      rw [hP1, ← sum_filter, sum_const, nsmul_eq_mul]
    rw [this]
    calc _ ≤ r * (1 / d) := mul_le_mul_of_nonneg_right (h.missing_card v c) (by positivity)
      _ ≤ r / ((1 - 2 * δ) * Δ) := by
          rw [mul_one_div]
          exact div_le_div_of_nonneg_left hr0 htΔ hdg
  have p2a : 0 ≤ P2 := sum_nonneg fun u _ => by
    split_ifs
    · exact h.inv_diff_nonneg u v
    · exact le_rfl
  have p2b : P2 ≤ r / ((1 - 2 * δ) * Δ) := by
    have pt : ∀ u, (if (H.Adj u v ∧ c ∈ P u) then 1 / T11.nn P u v - 1 / d else 0)
        ≤ 1 / ((1 - 2 * δ) * Δ * d) * (if H.Adj u v then (dcnt P u v : ℝ) else 0) := by
      intro u
      by_cases hcu : H.Adj u v ∧ c ∈ P u
      · rw [if_pos hcu, if_pos hcu.1]
        refine (h.inv_diff_le u v).trans (le_of_eq ?_)
        rw [hd]; ring
      · rw [if_neg hcu]
        have : (0 : ℝ) ≤ if H.Adj u v then (dcnt P u v : ℝ) else 0 := by
          split_ifs <;> simp
        positivity
    refine (sum_le_sum fun u _ => pt u).trans ?_
    rw [← Finset.mul_sum]
    calc 1 / ((1 - 2 * δ) * Δ * d) * ∑ u, (if H.Adj u v then (dcnt P u v : ℝ) else 0)
        ≤ 1 / ((1 - 2 * δ) * Δ * d) * (d * r) :=
          mul_le_mul_of_nonneg_left (h.sum_dcnt v) (by positivity)
      _ = r / ((1 - 2 * δ) * Δ) := by field_simp
  rw [e1, abs_le]
  constructor <;> linarith

end Main

/-! ### Iteration with a general contraction ratio -/

section Iter

/-- Approximate right inverse with contraction ratio `ρ < 1` (the version of
`T11.approx_inverse` with `1/2` replaced by `ρ`); total movement `≤ K ‖res w0‖/(1 - ρ)`. -/
theorem approx_inverse_geo {E F : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    [NormedAddCommGroup F] (S : Set E) (hS : IsClosed S) (res : E → F)
    (hres : Continuous res) (step : E → E) (K ρ : ℝ) (hK : 0 ≤ K) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hstepS : ∀ w ∈ S, step w ∈ S)
    (hmove : ∀ w ∈ S, ‖step w - w‖ ≤ K * ‖res w‖)
    (hres' : ∀ w ∈ S, ‖res (step w)‖ ≤ ρ * ‖res w‖)
    (w0 : E) (h0 : w0 ∈ S) :
    ∃ w ∈ S, res w = 0 ∧ ‖w - w0‖ ≤ K * ‖res w0‖ / (1 - ρ) := by
  set u : ℕ → E := fun n => step^[n] w0 with hu
  have huS : ∀ n, u n ∈ S := by
    intro n; induction n with
    | zero => exact h0
    | succ n ih => simp only [hu, Function.iterate_succ_apply']; exact hstepS _ ih
  have hr : ∀ n, ‖res (u n)‖ ≤ ‖res w0‖ * ρ ^ n := by
    intro n; induction n with
    | zero => simp [hu]
    | succ n ih =>
      have := hres' _ (huS n)
      have e : u (n+1) = step (u n) := by simp only [hu, Function.iterate_succ_apply']
      rw [e, pow_succ]
      calc _ ≤ ρ * ‖res (u n)‖ := this
        _ ≤ ρ * (‖res w0‖ * ρ ^ n) := by gcongr
        _ = _ := by ring
  have hd : ∀ n, dist (u n) (u (n+1)) ≤ (K * ‖res w0‖) * ρ ^ n := by
    intro n
    have e : u (n+1) = step (u n) := by simp only [hu, Function.iterate_succ_apply']
    rw [dist_comm, dist_eq_norm, e]
    calc _ ≤ K * ‖res (u n)‖ := hmove _ (huS n)
      _ ≤ K * (‖res w0‖ * ρ ^ n) := by gcongr; exact hr n
      _ = _ := by ring
  have hc : CauchySeq u := cauchySeq_of_le_geometric ρ (K * ‖res w0‖) hρ1 hd
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hc
  have hwS : w ∈ S := hS.mem_of_tendsto hw (Filter.Eventually.of_forall huS)
  refine ⟨w, hwS, ?_, ?_⟩
  · have h1 : Filter.Tendsto (fun n => res (u n)) Filter.atTop (nhds (res w)) :=
      (hres.tendsto w).comp hw
    have h2 : Filter.Tendsto (fun n => ‖res (u n)‖) Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun n => norm_nonneg _) hr ?_
      have : Filter.Tendsto (fun n : ℕ => ‖res w0‖ * ρ ^ n) Filter.atTop (nhds (‖res w0‖ * 0)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul _
      simpa using this
    have h3 : Filter.Tendsto (fun n => ‖res (u n)‖) Filter.atTop (nhds ‖res w‖) := h1.norm
    exact norm_eq_zero.mp (tendsto_nhds_unique h3 h2)
  · have := dist_le_of_le_geometric_of_tendsto₀ ρ (K * ‖res w0‖) hρ1 hd hw
    rw [dist_comm, dist_eq_norm] at this
    simpa [hu] using this

end Iter

/-! ### The bipartite core -/

section Core
variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {Δ : ℕ} {P : V → Finset (Fin Δ)} {side : V → Bool} {δ κ r : ℝ}

/-- **T11 on colour supports, bipartite core**, at deficiency `δ ≤ .16`, tolerance `r`, expansion
`κ`.  The numerical hypotheses are `2r ≤ (1-2δ)(κ-3r)` (total movement `≤ 1/Δ`, nonnegativity)
and `κ - r ≤ 2(1-2δ)(κ-3r)` (upper weight `1/(1-2δ) + movement ≤ 2`). -/
theorem t11_supp_core (h : HypS H P side δ κ r)
    (hmv : 2 * r ≤ (1 - 2 * δ) * (κ - 3 * r))
    (hup : κ - r ≤ 2 * (1 - 2 * δ) * (κ - 3 * r)) :
    ∃ w : V → V → Fin Δ → ℝ,
      (∀ a b c, 0 ≤ w a b c ∧ w a b c ≤ 2 / Δ ∧ w a b c = w b a c ∧
        (w a b c ≠ 0 → H.Adj a b ∧ c ∈ P a ∧ c ∈ P b)) ∧
      (∀ a b, H.Adj a b → ∑ c, w a b c = 1) ∧
      ∀ v c, c ∈ P v → ∑ u, w u v c = 1 := by
  have hΔ := h.Δpos
  have hK := h.Kpos
  have hr0 := h.r0
  have ht := h.t_pos
  have hr3 := h.hr3
  have hκ3 : 0 < κ - 3 * r := by linarith
  have hκ3' : κ - 3 * r ≠ 0 := hκ3.ne'
  have ht' : 1 - 2 * δ ≠ 0 := ht.ne'
  have hK' : κ - r ≠ 0 := hK.ne'
  have hΔ' : (Δ : ℝ) ≠ 0 := hΔ.ne'
  have hρ0 : 0 ≤ 2 * r / (κ - r) := by positivity
  have hρ1 : 2 * r / (κ - r) < 1 := by
    rw [div_lt_one hK]; linarith
  obtain ⟨w, hwS, hres0, hdist⟩ := approx_inverse_geo (E := V → V → Fin Δ → ℝ)
    (F := V → Fin Δ → ℝ) {w | T11.Inv H P w} T11.Inv_closed (T11.res P) T11.res_continuous
    (stepS H P (κ - r)) (2 / (κ - r)) (2 * r / (κ - r)) (by positivity) hρ0 hρ1
    (fun w hw => h.step_inv hw)
    (fun w hw => by
      have hR := norm_nonneg (T11.res P w)
      rw [T11.norm_le_iff3 _ _ (by positivity)]
      intro a b c
      have := h.step_move hw a b c
      simp only [Pi.sub_apply]
      refine this.trans (le_of_eq ?_)
      ring)
    (fun w hw => by
      have hR := norm_nonneg (T11.res P w)
      rw [T11.norm_le_iff2 _ _ (by positivity)]
      intro v c
      refine (h.step_res hw v c).trans (le_of_eq ?_)
      ring)
    (T11.w0 H P) h.w0_inv
  have hn0 : ‖T11.res P (T11.w0 H P)‖ ≤ r / ((1 - 2 * δ) * Δ) :=
    (T11.norm_le_iff2 _ _ (by positivity)).mpr h.w0_res
  set M : ℝ := 2 * r / ((1 - 2 * δ) * (κ - 3 * r)) with hM
  have hM0 : 0 ≤ M := by positivity
  have hd2 : ‖w - T11.w0 H P‖ ≤ M / Δ := by
    refine hdist.trans ?_
    have e1 : 1 - 2 * r / (κ - r) = (κ - 3 * r) / (κ - r) := by
      field_simp; ring
    have hden : 0 < 1 - 2 * r / (κ - r) := by rw [e1]; positivity
    calc 2 / (κ - r) * ‖T11.res P (T11.w0 H P)‖ / (1 - 2 * r / (κ - r))
        ≤ 2 / (κ - r) * (r / ((1 - 2 * δ) * Δ)) / (1 - 2 * r / (κ - r)) := by gcongr
      _ = M / Δ := by
          rw [e1, hM]; field_simp
  have hpt := (T11.norm_le_iff3 _ _ (by positivity)).mp hd2
  have hM1 : M ≤ 1 := by
    rw [hM, div_le_one (by positivity)]; exact hmv
  have hM2 : 1 / (1 - 2 * δ) + M ≤ 2 := by
    have key : ∀ a : ℝ, a ≠ 0 → 1 / (1 - 2 * δ) + 2 * r / ((1 - 2 * δ) * a)
        = (a + 2 * r) / ((1 - 2 * δ) * a) := by
      intro a ha; field_simp
    have : 1 / (1 - 2 * δ) + M = (κ - r) / ((1 - 2 * δ) * (κ - 3 * r)) := by
      rw [hM, key _ hκ3']; congr 1; ring
    rw [this, div_le_iff₀ (by positivity)]
    nlinarith
  have hw : T11.Inv H P w := hwS
  refine ⟨w, ?_, hw.2.2, ?_⟩
  · intro a b c
    refine ⟨?_, ?_, hw.1 a b c, ?_⟩
    · by_cases hal : H.Adj a b ∧ c ∈ P a ∧ c ∈ P b
      · have h1 := hpt a b c
        have h2 : T11.w0 H P a b c = 1 / T11.nn P a b := by simp [T11.w0, hal]
        have h3 : 1 / (Δ : ℝ) ≤ 1 / T11.nn P a b :=
          one_div_le_one_div_of_le (h.nn_pos a b) (T11Cut.nn_le' a b)
        have h4 : M / (Δ : ℝ) ≤ 1 / Δ := div_le_div_of_nonneg_right hM1 hΔ.le
        simp only [Pi.sub_apply] at h1; rw [abs_le] at h1; rw [h2] at h1; linarith [h1.1]
      · rw [hw.2.1 a b c hal]
    · by_cases hal : H.Adj a b ∧ c ∈ P a ∧ c ∈ P b
      · have h1 := hpt a b c
        have h2 : T11.w0 H P a b c = 1 / T11.nn P a b := by simp [T11.w0, hal]
        have h3 : 1 / T11.nn P a b ≤ 1 / ((1 - 2 * δ) * Δ) :=
          one_div_le_one_div_of_le h.tΔ_pos (h.nn_ge a b)
        have h5 : 1 / ((1 - 2 * δ) * (Δ : ℝ)) + M / Δ ≤ 2 / Δ := by
          have : 1 / ((1 - 2 * δ) * (Δ : ℝ)) + M / Δ = (1 / (1 - 2 * δ) + M) / Δ := by
            field_simp
          rw [this]
          exact div_le_div_of_nonneg_right hM2 hΔ.le
        simp only [Pi.sub_apply] at h1; rw [abs_le] at h1; rw [h2] at h1; linarith [h1.2]
      · rw [hw.2.1 a b c hal]; positivity
    · intro hne
      by_contra hal
      exact hne (hw.2.1 a b c hal)
  · intro v c hc
    have := congrFun (congrFun hres0 v) c
    simp only [T11.res, hc, if_true, Pi.zero_apply] at this
    linarith

end Core

section Ordinary
variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
  {Δ : ℕ} {P : V → Finset (Fin Δ)} {δ κ r : ℝ}

theorem t11_supp_ordinary (hδ0 : 0 ≤ δ) (hδ : δ ≤ 4 / 25) (hκ : 0 < κ) (hΔ : (0 : ℝ) < Δ)
    (hr3 : 3 * r < κ)
    (cut : ∀ S : Finset (V × Bool), κ * min (S.card : ℝ) (Sᶜ.card : ℝ) ≤ ecount (T11.cover H) S)
    (deg : ∀ v, (univ.filter (H.Adj v)).card = (P v).card)
    (PΔ : ∀ v, (Δ : ℝ) ≤ (P v).card + δ * Δ)
    (miss : ∀ c, ((univ.filter (fun v => c ∉ P v)).card : ℝ) ≤ r)
    (hmv : 2 * r ≤ (1 - 2 * δ) * (κ - 3 * r))
    (hup : κ - r ≤ 2 * (1 - 2 * δ) * (κ - 3 * r)) :
    ∃ w : V → V → Fin Δ → ℝ,
      (∀ a b c, 0 ≤ w a b c ∧ w a b c ≤ 2 / Δ ∧ w a b c = w b a c ∧
        (w a b c ≠ 0 → H.Adj a b ∧ c ∈ P a ∧ c ∈ P b)) ∧
      (∀ a b, H.Adj a b → ∑ c, w a b c = 1) ∧
      ∀ v c, c ∈ P v → ∑ u, w u v c = 1 := by
  have hH : HypS (T11.cover H) (fun p : V × Bool => P p.1) (fun p => p.2) δ κ r :=
    { hδ0 := hδ0, hδ := hδ, hκ := hκ, Δpos := hΔ
      bip := fun u v h => h.2
      cut := cut
      deg := fun p => by rw [T11.cnt_adj, deg]
      col := fun c => by
        rw [T11.cnt_side (fun v => c ∈ P v) true, T11.cnt_side (fun v => c ∈ P v) false]
      PΔ := fun p => PΔ p.1
      missA := fun c => by
        have := T11.cnt_side (fun v => c ∉ P v) true
        exact le_trans (le_of_eq (by exact_mod_cast this)) (miss c)
      missB := fun c => by
        have := T11.cnt_side (fun v => c ∉ P v) false
        exact le_trans (le_of_eq (by exact_mod_cast this)) (miss c)
      hr3 := hr3 }
  obtain ⟨w', hw1, hw2, hw3⟩ := t11_supp_core hH hmv hup
  refine ⟨fun a b c => (w' (a, true) (b, false) c + w' (a, false) (b, true) c) / 2, ?_, ?_, ?_⟩
  · intro a b c
    obtain ⟨p1, p2, p3, p4⟩ := hw1 (a, true) (b, false) c
    obtain ⟨q1, q2, q3, q4⟩ := hw1 (a, false) (b, true) c
    have hs1 := (hw1 (b, false) (a, true) c).2.2.1
    have hs2 := (hw1 (b, true) (a, false) c).2.2.1
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · simp only
      rw [← hs1, ← hs2]; ring
    · intro hne
      simp only at hne
      by_cases h1 : w' (a, true) (b, false) c = 0
      · have h2 : w' (a, false) (b, true) c ≠ 0 := by
          intro h2; apply hne; rw [h1, h2]; norm_num
        obtain ⟨x, y, z⟩ := q4 h2
        exact ⟨x.1, y, z⟩
      · obtain ⟨x, y, z⟩ := p4 h1
        exact ⟨x.1, y, z⟩
  · intro a b hab
    have h1 := hw2 (a, true) (b, false) ⟨hab, by simp⟩
    have h2 := hw2 (a, false) (b, true) ⟨hab, by simp⟩
    simp only [← Finset.sum_div, sum_add_distrib, h1, h2]; norm_num
  · intro v c hc
    have h1 := hw3 (v, false) c hc
    have h2 := hw3 (v, true) c hc
    have k1 : ∑ u, w' (u, false) (v, false) c = 0 :=
      sum_eq_zero fun u _ => by
        by_contra hne
        exact (hw1 _ _ c).2.2.2 hne |>.1.2 rfl
    have k2 : ∑ u, w' (u, true) (v, true) c = 0 :=
      sum_eq_zero fun u _ => by
        by_contra hne
        exact (hw1 _ _ c).2.2.2 hne |>.1.2 rfl
    rw [Fintype.sum_prod_type] at h1 h2
    simp only [Fintype.sum_bool] at h1 h2
    simp only [← Finset.sum_div, sum_add_distrib]
    simp only [sum_add_distrib] at h1 h2
    rw [k1] at h1; rw [k2] at h2
    linarith

end Ordinary

/-! ### The interface `H4supp` -/

section Interface
open OverfullExplicit.Palette.Cut OverfullExplicit.Palette

/-- **T11 on colour supports, interface form.** -/
theorem t11_supp : H4supp := by
  intro δ κ r hδ0 hδ hκ hr3 hmv hup V _ _ H _ Δ P bip side bal hbip hcut hbal hPΔ hmiss
  obtain ⟨hdeg, hcol⟩ := hbal
  have hdeg' : ∀ v, (univ.filter (H.Adj v)).card = (P v).card := fun v => by
    rw [← T2.ncard_filter, hdeg v, T2.ncard_mem]
  rcases Nat.eq_zero_or_pos Δ with hΔz | hΔp
  · -- no colours, hence no edges
    subst hΔz
    have hnoadj : ∀ u v, ¬ H.Adj u v := by
      intro u v huv
      have h1 : (P u).card = 0 := by
        rw [Finset.card_eq_zero]; exact Finset.eq_empty_of_isEmpty _
      have h2 : v ∈ univ.filter (H.Adj u) := by simp [huv]
      have h3 := Finset.card_pos.mpr ⟨v, h2⟩
      rw [hdeg' u, h1] at h3
      exact absurd h3 (lt_irrefl 0)
    refine ⟨fun _ _ _ => 0, ?_, fun u v h => absurd h (hnoadj u v), fun v c => c.elim0⟩
    intro u v c; exact c.elim0
  have hΔ0 : (0 : ℝ) < Δ := by exact_mod_cast hΔp
  by_cases hb : bip = true
  · subst hb
    have hH : HypS H P side δ κ r :=
      { hδ0 := hδ0, hδ := hδ, hκ := hκ, Δpos := hΔ0
        bip := fun u v h => hbip rfl u v h
        cut := cut_bip H side (hbip rfl) _ hcut
        deg := hdeg'
        col := fun c => by simpa [T2.ncard_filter] using hcol c
        PΔ := fun v => hPΔ v
        missA := fun c => by have := (hmiss c).1; simpa [T2.ncard_filter] using this
        missB := fun c => by have := (hmiss c).2; simpa [T2.ncard_filter] using this
        hr3 := hr3 }
    exact t11_supp_core hH hmv hup
  · have hb' : bip = false := by simpa using hb
    subst hb'
    exact t11_supp_ordinary H hδ0 hδ hκ hΔ0 hr3 (cut_cover H side _ hcut) hdeg' (fun v => hPΔ v)
      (fun c => by have := (hmiss c).1; simpa [T2.ncard_filter] using this) hmv hup

end Interface

/-! ### Numerical conditions in monotone form -/

end T11Supp

end T11Suppfile
