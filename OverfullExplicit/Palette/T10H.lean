import OverfullExplicit.Palette.T9Eq

/-!
# T10H: the preliminary packing chain of the packing reserve

Steps H1 and H3 of the packing reserve.

The chain runs on the states `T9Eq.St` (live edges, discarded edges, packed triangles, clock),
with the events `T9Eq.Ev`, the update `T9Eq.nx` and the kernel constructors `T9Eq.evK`,
`T9.stopK`.  There are **no discards**: at a live state each triangle `f ∈ 𝒯` with `f ⊆ L` is
packed with probability `q * w f`, and otherwise the tick is idle.

* `PSys`: the abstract linear 3-uniform system (weights `w ≤ W`, `∑_{f ∋ e} w f = 1`,
  `nv2`, and the endpoint-star condition `endp`).  `Sys.toPSys` converts a `T9Eq.Sys`.
* `pP`, `KP`: the event distribution and the kernel stopped outside `G ∧ ck < T`
  (`G` any stop predicate, so H2/H3 can add stop rules by conjunction).
* `InvP`: reachable states have `disc = ∅`, an edge-disjoint packed family in `𝒯`, and
  `L = univ \ ⋃ packed`; dead edges number `3 * |packed|`, `|packed| ≤ clock`.
* `death_eq`, `hazard_le`, `hazard_ge`: the death probability of a live edge is `q * Aw L e`,
  hence `≤ q`, and `≥ q * (1 - 2 Δ W)` when each of the stars `N u`, `N v` meeting the
  triangles through `e` has at most `Δ` dead edges (`Δ = 4pD`, `W = 2/D`: `q (1 - 16 p)`).
* `pair_death`, `tick_star_le_two`: pair hits and star hits per tick (for the variance bounds).
-/

namespace OverfullExplicit.Palette.T10H

open Finset OverfullExplicit.Palette.T9 OverfullExplicit.Palette.T9Eq

section Sys
variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]

/-- The abstract system of the packing reserve: a linear 3-uniform family `𝒯` of edge sets with a fractional
decomposition `w` (`∑_{f ∋ e} w f = 1`), `w ≤ W`, vertex stars `N v` meeting each triangle in at
most 2 edges, and for every edge `e` two stars `N u`, `N v` containing the other edges of every
triangle through `e` (the endpoints of `e`). -/
structure PSys (𝒯 : Finset (Finset α)) (w : Finset α → ℝ) (N : ι → Finset α) (W : ℝ) : Prop where
  card3 : ∀ f ∈ 𝒯, f.card = 3
  lin : ∀ f ∈ 𝒯, ∀ f' ∈ 𝒯, ∀ g h, g ≠ h → g ∈ f → h ∈ f → g ∈ f' → h ∈ f' → f = f'
  w0 : ∀ f ∈ 𝒯, 0 ≤ w f
  wW : ∀ f ∈ 𝒯, w f ≤ W
  W0 : 0 ≤ W
  wsum : ∀ e, ∑ f ∈ 𝒯 with e ∈ f, w f = 1
  nv2 : ∀ v, ∀ f ∈ 𝒯, (f ∩ N v).card ≤ 2
  endp : ∀ e, ∃ u v, ∀ f ∈ 𝒯, e ∈ f → f.erase e ⊆ N u ∪ N v

variable {𝒯 : Finset (Finset α)} {w : Finset α → ℝ} {N : ι → Finset α} {W : ℝ}

/-- A `T9Eq.Sys` with the endpoint-star condition is a `PSys` with `W = 8/m`. -/
theorem Sys.toPSys {m : ℝ} (hS : Sys 𝒯 w N m)
    (hend : ∀ e, ∃ u v, ∀ f ∈ 𝒯, e ∈ f → f.erase e ⊆ N u ∪ N v) : PSys 𝒯 w N (8 / m) where
  card3 := hS.card3
  lin := hS.lin
  w0 := hS.w0
  wW := hS.w8
  W0 := by have := hS.hm; positivity
  wsum := hS.wsum
  nv2 := hS.nv2
  endp := hend

theorem three_sum (hS : PSys 𝒯 w N W) : 3 * ∑ f ∈ 𝒯, w f = Fintype.card α := by
  have h1 : ∑ e : α, ∑ f ∈ 𝒯 with e ∈ f, w f = Fintype.card α := by
    simp [hS.wsum]
  have h2 : ∑ e : α, ∑ f ∈ 𝒯 with e ∈ f, w f = ∑ f ∈ 𝒯, (3 : ℝ) * w f := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [Finset.sum_ite_mem Finset.univ f (fun _ => w f)]
    simp [Finset.univ_inter, hS.card3 f hf]
  rw [← h1, h2, Finset.mul_sum]

theorem pair_W (hS : PSys 𝒯 w N W) {g h : α} (hgh : g ≠ h) :
    ∑ f ∈ 𝒯 with (g ∈ f ∧ h ∈ f), w f ≤ W := by
  by_cases hex : ∃ f0 ∈ 𝒯, g ∈ f0 ∧ h ∈ f0
  · obtain ⟨f0, hf0, hg0, hh0⟩ := hex
    have : 𝒯.filter (fun f => g ∈ f ∧ h ∈ f) = {f0} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hf, hg, hh⟩; exact hS.lin f hf f0 hf0 g h hgh hg hh hg0 hh0
      · rintro rfl; exact ⟨hf0, hg0, hh0⟩
    rw [this, Finset.sum_singleton]; exact hS.wW f0 hf0
  · have : 𝒯.filter (fun f => g ∈ f ∧ h ∈ f) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro f hf hc; exact hex ⟨f, hf, hc⟩
    rw [this, Finset.sum_empty]; exact hS.W0

theorem Aw_univ' (hS : PSys 𝒯 w N W) (e : α) : Aw 𝒯 w Finset.univ e = 1 := by
  rw [← hS.wsum e]
  unfold Aw
  congr 1
  ext f
  simp

theorem Aw_le_one' (hS : PSys 𝒯 w N W) (L : Finset α) (e : α) : Aw 𝒯 w L e ≤ 1 := by
  rw [← hS.wsum e]
  unfold Aw
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro f hf
    rw [Finset.mem_filter] at hf ⊢
    exact ⟨hf.1, hf.2.1⟩
  · intro f hf _
    exact hS.w0 f (Finset.mem_filter.mp hf).1

/-- Weight lost at `e` when the edges of `S` die, when the other edges of the triangles through
`e` lie in `U`: at most `W` per dead edge of `U`. -/
theorem Dk_le_W (hS : PSys 𝒯 w N W) (e : α) (U S : Finset α)
    (hU : ∀ f ∈ 𝒯, e ∈ f → f.erase e ⊆ U) :
    Dk 𝒯 w Finset.univ e S ≤ ((S ∩ U).card : ℝ) * W := by
  have h1 : Dk 𝒯 w Finset.univ e S ≤ ∑ g ∈ S ∩ U, ∑ f ∈ 𝒯 with (e ∈ f ∧ f.erase e ⊆ Finset.univ),
      w f * (if g ∈ f.erase e then 1 else 0) := by
    unfold Dk
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun f hf => ?_
    have hf' := Finset.mem_filter.mp hf
    have hw := hS.w0 f hf'.1
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hw
    split_ifs with hd
    · exact Finset.sum_nonneg fun g _ => by split_ifs <;> norm_num
    · rw [Finset.not_disjoint_iff] at hd
      obtain ⟨g, hg1, hg2⟩ := hd
      have hgU : g ∈ S ∩ U := Finset.mem_inter.mpr ⟨hg2, hU f hf'.1 hf'.2.1 hg1⟩
      have := Finset.single_le_sum (f := fun g => if g ∈ f.erase e then (1:ℝ) else 0)
        (fun g _ => by split_ifs <;> norm_num) hgU
      simpa [hg1] using this
  refine h1.trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun g _ => ?_
  by_cases hge : g = e
  · subst hge
    have : ∀ f : Finset α, (if g ∈ f.erase g then (1:ℝ) else 0) = 0 := fun f => by simp
    simp only [this, mul_zero, Finset.sum_const_zero]
    exact hS.W0
  · refine le_trans ?_ (pair_W hS (Ne.symm hge))
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_le_sum fun f hf => ?_
    have hw := hS.w0 f hf
    by_cases c2 : e ∈ f ∧ g ∈ f
    · rw [if_pos c2]
      split_ifs <;> simp [hw]
    · rw [if_neg c2]
      by_cases he : e ∈ f
      · have : g ∉ f.erase e := fun hc => c2 ⟨he, Finset.mem_of_mem_erase hc⟩
        simp [this]
      · simp [he]

/-- Lower bound on `A_e` from the dead edges in the two endpoint stars. -/
theorem Aw_ge (hS : PSys 𝒯 w N W) (L : Finset α) (e : α) (Δ : ℝ)
    (hdeg : ∀ v, ((N v \ L).card : ℝ) ≤ Δ) :
    1 - 2 * Δ * W ≤ Aw 𝒯 w L e := by
  obtain ⟨u, v, huv⟩ := hS.endp e
  have hLS : L = Finset.univ \ (Finset.univ \ L) := by
    rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ L)]
  have h1 : Aw 𝒯 w L e = 1 - Dk 𝒯 w Finset.univ e (Finset.univ \ L) := by
    conv_lhs => rw [hLS]
    rw [Aw_sdiff, Aw_univ' hS]
  rw [h1]
  have h2 := Dk_le_W hS e (N u ∪ N v) (Finset.univ \ L) huv
  have h3 : ((Finset.univ \ L) ∩ (N u ∪ N v)).card ≤ (N u \ L).card + (N v \ L).card := by
    rw [Finset.inter_union_distrib_left]
    refine (Finset.card_union_le _ _).trans (add_le_add (Finset.card_le_card ?_)
      (Finset.card_le_card ?_))
    · intro x hx; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.2, hx.1⟩
    · intro x hx; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.2, hx.1⟩
  have h4 : (((Finset.univ \ L) ∩ (N u ∪ N v)).card : ℝ) ≤ 2 * Δ := by
    have : (((Finset.univ \ L) ∩ (N u ∪ N v)).card : ℝ)
        ≤ ((N u \ L).card : ℝ) + ((N v \ L).card : ℝ) := by exact_mod_cast h3
    linarith [hdeg u, hdeg v]
  have := mul_le_mul_of_nonneg_right h4 hS.W0
  linarith

/-! ## The packing event distribution -/

/-- Raw event weights: the triangle `f ∈ 𝒯` with `f ⊆ L` is packed with probability `q w f`;
there are no discards. -/
noncomputable def rwP (𝒯 : Finset (Finset α)) (w : Finset α → ℝ) (q : ℝ) (L : Finset α) :
    Finset α ⊕ α → ℝ
  | Sum.inl f => if f ∈ 𝒯 then (if f ⊆ L then q * w f else 0) else 0
  | Sum.inr _ => 0

/-- The one-step event distribution at the live set `L`. -/
noncomputable def pP (𝒯 : Finset (Finset α)) (w : Finset α → ℝ) (q : ℝ) (L : Finset α) :
    Ev α → ℝ
  | none => 1 - ∑ b, rwP 𝒯 w q L b
  | some b => rwP 𝒯 w q L b

theorem rwP_sum (q : ℝ) (L : Finset α) (φ : Ev α → ℝ) :
    ∑ b, rwP 𝒯 w q L b * φ (some b)
      = q * ∑ f ∈ 𝒯 with f ⊆ L, w f * φ (some (Sum.inl f)) := by
  rw [Fintype.sum_sum_type]
  simp only [rwP, zero_mul, Finset.sum_const_zero, add_zero]
  simp_rw [ite_mul, zero_mul]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [← Finset.sum_filter, Finset.mul_sum]
  exact Finset.sum_congr rfl fun f _ => by ring

theorem pP_sum (q : ℝ) (L : Finset α) (φ : Ev α → ℝ) :
    ∑ ev, pP 𝒯 w q L ev * φ ev
      = (1 - ∑ b, rwP 𝒯 w q L b) * φ none + ∑ b, rwP 𝒯 w q L b * φ (some b) := by
  rw [Fintype.sum_option]
  rfl

theorem rwP_total (hS : PSys 𝒯 w N W) (q : ℝ) (hq : 0 ≤ q) (L : Finset α) :
    ∑ b, rwP 𝒯 w q L b = q * ∑ f ∈ 𝒯 with f ⊆ L, w f := by
  have := rwP_sum (𝒯 := 𝒯) (w := w) q L (fun _ => 1)
  simpa using this

/-- Mass bound: `q * |E| ≤ 1` makes the packing probabilities sum to at most `1/3`. -/
theorem rwP_total_le (hS : PSys 𝒯 w N W) (q : ℝ) (hq : 0 ≤ q) (L : Finset α)
    (hL : q * Fintype.card α ≤ 1) : ∑ b, rwP 𝒯 w q L b ≤ 1 / 3 := by
  rw [rwP_total hS q hq]
  have h1 : ∑ f ∈ 𝒯 with f ⊆ L, w f ≤ ∑ f ∈ 𝒯, w f :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun f hf _ => hS.w0 f hf)
  have h3 := three_sum hS
  have := mul_le_mul_of_nonneg_left h1 hq
  nlinarith

theorem rwP_nonneg (hS : PSys 𝒯 w N W) (q : ℝ) (hq : 0 ≤ q) (L : Finset α)
    (b : Finset α ⊕ α) : 0 ≤ rwP 𝒯 w q L b := by
  rcases b with f | e
  · simp only [rwP]
    split_ifs with h1 h2
    · exact mul_nonneg hq (hS.w0 f h1)
    · exact le_rfl
    · exact le_rfl
  · simp [rwP]

theorem pP_nonneg (hS : PSys 𝒯 w N W) (q : ℝ) (hq : 0 ≤ q) (L : Finset α)
    (hL : q * Fintype.card α ≤ 1) (ev : Ev α) : 0 ≤ pP 𝒯 w q L ev := by
  rcases ev with _ | b
  · have := rwP_total_le hS q hq L hL
    simp only [pP]; linarith
  · exact rwP_nonneg hS q hq L b

theorem pP_sum_one (q : ℝ) (L : Finset α) : ∑ ev, pP 𝒯 w q L ev = 1 := by
  have := pP_sum (𝒯 := 𝒯) (w := w) q L (fun _ => 1)
  simp only [mul_one] at this
  rw [this]; ring

/-- Support: the idle event or the packing of a triangle of `𝒯` inside `L`. -/
theorem pP_supp (q : ℝ) (L : Finset α) (ev : Ev α) (h : pP 𝒯 w q L ev ≠ 0) :
    ev = none ∨ ∃ f ∈ 𝒯, f ⊆ L ∧ ev = some (Sum.inl f) := by
  rcases ev with _ | b
  · exact Or.inl rfl
  · right
    rcases b with f | e
    · simp only [pP, rwP] at h
      by_cases h1 : f ∈ 𝒯
      · by_cases h2 : f ⊆ L
        · exact ⟨f, h1, h2, rfl⟩
        · simp [h1, h2] at h
      · simp [h1] at h
    · simp [pP, rwP] at h

/-- The clock-free event distribution at a state. -/
noncomputable def pPS (𝒯 : Finset (Finset α)) (w : Finset α → ℝ) (q : ℝ) {T : ℕ}
    (x : St α T) : Ev α → ℝ := pP 𝒯 w q x.1

/-- The unstopped chain (for `Freedman.stopped_freedman`, which does its own stopping:
use `K := KE`, `Inv := InvP 𝒯`, `size := ck`, `N0 := T`). -/
noncomputable def KE (𝒯 : Finset (Finset α)) (w : Finset α → ℝ) (q : ℝ) (T : ℕ) :
    St α T → St α T → ℝ := evK (pPS 𝒯 w q) (nx T)

/-- The degree stop: every star `N v` has at most `Δ` dead (packed) edges. -/
def DegG (N : ι → Finset α) (Δ : ℝ) {T : ℕ} (x : St α T) : Prop :=
  ∀ v, ((N v \ x.1).card : ℝ) ≤ Δ

/-! ## Hazards -/

/-- The death probability of a live edge is `q * A_e`. -/
theorem death_eq (q : ℝ) (L : Finset α) {g : α} (hg : g ∈ L) :
    ∑ ev, pP 𝒯 w q L ev * (if g ∈ ks ev then 1 else 0) = q * Aw 𝒯 w L g := by
  rw [pP_sum]
  have hrs := rwP_sum (𝒯 := 𝒯) (w := w) q L (fun ev => if g ∈ ks ev then 1 else 0)
  beta_reduce at hrs
  rw [hrs]
  have h1 : ∑ f ∈ 𝒯 with f ⊆ L, w f * (if g ∈ ks (some (Sum.inl f)) then (1:ℝ) else 0)
      = Aw 𝒯 w L g := by
    unfold Aw
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, Finset.filter_filter]
    congr 1
    ext f
    rw [Finset.mem_filter, Finset.mem_filter]
    show f ∈ 𝒯 ∧ f ⊆ L ∧ g ∈ f ↔ f ∈ 𝒯 ∧ g ∈ f ∧ f.erase g ⊆ L
    have hsub : f ⊆ L ↔ f.erase g ⊆ L := by
      rw [← Finset.subset_insert_iff, Finset.insert_eq_of_mem hg]
    rw [hsub]
    tauto
  rw [h1]
  simp [ks]

/-- Upper hazard bound: a live edge dies with probability at most `q`. -/
theorem hazard_le (hS : PSys 𝒯 w N W) (q : ℝ) (hq : 0 ≤ q) (L : Finset α) {g : α}
    (hg : g ∈ L) :
    ∑ ev, pP 𝒯 w q L ev * (if g ∈ ks ev then 1 else 0) ≤ q := by
  rw [death_eq q L hg]
  exact mul_le_of_le_one_right hq (Aw_le_one' hS L g)

/-- Lower hazard bound: with at most `Δ` dead edges in every star, a live edge dies with
probability at least `q (1 - 2 Δ W)` (`Δ = 4pD`, `W = 2/D`: `q (1 - 16 p)`). -/
theorem hazard_ge (hS : PSys 𝒯 w N W) (q : ℝ) (hq : 0 ≤ q) (L : Finset α) {g : α}
    (hg : g ∈ L) (Δ : ℝ) (hdeg : ∀ v, ((N v \ L).card : ℝ) ≤ Δ) :
    q * (1 - 2 * Δ * W) ≤ ∑ ev, pP 𝒯 w q L ev * (if g ∈ ks ev then 1 else 0) := by
  rw [death_eq q L hg]
  exact mul_le_mul_of_nonneg_left (Aw_ge hS L g Δ hdeg) hq

/-- Two distinct edges die in the same tick with probability at most `q W`. -/
theorem pair_death (hS : PSys 𝒯 w N W) (q : ℝ) (hq : 0 ≤ q) (L : Finset α) {g h : α}
    (hgh : g ≠ h) :
    ∑ ev, pP 𝒯 w q L ev * (if g ∈ ks ev ∧ h ∈ ks ev then 1 else 0) ≤ q * W := by
  rw [pP_sum]
  have hrs := rwP_sum (𝒯 := 𝒯) (w := w) q L (fun ev => if g ∈ ks ev ∧ h ∈ ks ev then 1 else 0)
  beta_reduce at hrs
  rw [hrs]
  simp only [ks, Finset.notMem_empty, false_and, if_false, mul_zero, zero_add]
  refine mul_le_mul_of_nonneg_left ?_ hq
  refine le_trans ?_ (pair_W hS hgh)
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_le_sum fun f hf => ?_
  have hw := hS.w0 f hf
  show (if f ⊆ L then w f * (if g ∈ f ∧ h ∈ f then (1:ℝ) else 0) else 0)
    ≤ if g ∈ f ∧ h ∈ f then w f else 0
  by_cases hc : g ∈ f ∧ h ∈ f <;> by_cases hs : f ⊆ L <;> simp [hc, hs, hw]

/-! ## The invariant: the packed family is an edge-disjoint family of triangles -/

/-- Reachable states: nothing discarded, the packed family `P ⊆ 𝒯` is pairwise edge-disjoint,
the live set is the complement of its union.  (No clock condition, so that it is closed
under every step of the unstopped kernel `KE`.) -/
def InvP (𝒯 : Finset (Finset α)) {T : ℕ} (x : St α T) : Prop :=
  x.2.1 = ∅ ∧ (∀ g ∈ x.2.2.1, g ∈ 𝒯) ∧ x.1 = Finset.univ \ x.2.2.1.biUnion id ∧
    (∀ g ∈ x.2.2.1, ∀ g' ∈ x.2.2.1, g ≠ g' → Disjoint g g')

theorem invP_x0 (T : ℕ) : InvP 𝒯 (x0 α T) := by
  refine ⟨rfl, by simp [x0], by simp [x0], by simp [x0]⟩

theorem invP_step {T : ℕ} {x : St α T} (hI : InvP 𝒯 x) (q : ℝ)
    (ev : Ev α) (h : pP 𝒯 w q x.1 ev ≠ 0) : InvP 𝒯 (nx T x ev) := by
  obtain ⟨h1, h2, h3, h4⟩ := hI
  rcases pP_supp q x.1 ev h with rfl | ⟨f, hf, hfL, rfl⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · show x.2.1 ∪ ∅ = ∅
      rw [Finset.union_empty, h1]
    · intro g hg
      exact h2 g (by simpa [nx, tk] using hg)
    · show x.1 \ ∅ = _
      rw [Finset.sdiff_empty, h3]; simp [nx, tk]
    · intro g hg g' hg' hne
      exact h4 g (by simpa [nx, tk] using hg) g' (by simpa [nx, tk] using hg') hne
  · have hPf : ∀ g ∈ x.2.2.1, Disjoint f g := by
      intro g hg
      rw [Finset.disjoint_left]
      intro y hy hyg
      have hyL : y ∈ x.1 := hfL hy
      rw [h3] at hyL
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion,
        id] at hyL
      exact hyL ⟨g, hg, hyg⟩
    have hP' : (nx T x (some (Sum.inl f))).2.2.1 = insert f x.2.2.1 := by
      simp [nx, tk, Finset.union_comm]
    refine ⟨?_, ?_, ?_, ?_⟩
    · show x.2.1 ∪ ∅ = ∅
      rw [Finset.union_empty, h1]
    · intro g hg
      rw [hP', Finset.mem_insert] at hg
      rcases hg with rfl | hg
      · exact hf
      · exact h2 g hg
    · show x.1 \ f = _
      rw [hP', h3, Finset.biUnion_insert]
      ext y; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, id]
      tauto
    · intro g hg g' hg' hne
      rw [hP', Finset.mem_insert] at hg hg'
      rcases hg with rfl | hg <;> rcases hg' with rfl | hg'
      · exact absurd rfl hne
      · exact hPf g' hg'
      · exact (hPf g hg).symm
      · exact h4 g hg g' hg' hne

/-- Lower hazard bound along the chain, for any stop rule `G` that implies the degree stop. -/
theorem hazard_ge_state (hS : PSys 𝒯 w N W) (q : ℝ) (hq : 0 ≤ q) {T : ℕ} (Δ : ℝ)
    {x : St α T} (hD : DegG N Δ x) {g : α} (hg : g ∈ x.1) :
    q * (1 - 2 * Δ * W) ≤ ∑ ev, pPS 𝒯 w q x ev * (if g ∈ ks ev then 1 else 0) :=
  hazard_ge hS q hq x.1 hg Δ hD

theorem KE_isKernel (hS : PSys 𝒯 w N W) (q : ℝ) (hq : 0 ≤ q) (T : ℕ)
    (hL : q * Fintype.card α ≤ 1) : IsKernel (KE 𝒯 w q T) := by
  refine ⟨fun x y => evK_nonneg _ _ x y (pP_nonneg hS q hq x.1 hL), fun x => ?_⟩
  have := evK_sum (pPS 𝒯 w q) (nx T) x (fun _ => 1)
  simp only [mul_one] at this
  unfold KE; rw [this]; exact pP_sum_one q x.1

theorem KE_sum {T : ℕ} (q : ℝ) (x : St α T) (F : St α T → ℝ) :
    ∑ y, KE 𝒯 w q T x y * F y = ∑ ev, pPS 𝒯 w q x ev * F (nx T x ev) :=
  evK_sum _ _ x F

theorem KE_pos {T : ℕ} (q : ℝ) (x y : St α T) (h : 0 < KE 𝒯 w q T x y) :
    ∃ ev, pPS 𝒯 w q x ev ≠ 0 ∧ nx T x ev = y := evK_pos _ _ x y h

end Sys

end OverfullExplicit.Palette.T10H
