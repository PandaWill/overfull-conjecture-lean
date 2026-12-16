import OverfullExplicit.Palette.T9

/-!
# T9Eq: equalized triangle packing

* `s7_tail_h`, `stopped_tail_h`: the stopped tail bound with a horizon per quantity.
* `evK`: kernels given by a finite list of events.
* the equalized process on an abstract linear 3-uniform system (`Sys`), its one-step moments,
  and `eq_core`.
* `t9_equalized`: the graph statement (the text of `Cut.H2eq`).
-/

namespace OverfullExplicit.Palette.T9Eq

open Finset OverfullExplicit.Palette.T9

/-! ## Generic: horizons and event kernels -/

section Generic
variable {σ : Type*} [Fintype σ]

/-- `stopK` is a kernel as soon as `K` is one at the states of `G`. -/
theorem stopK_isKernel' {K : σ → σ → ℝ} (G : σ → Prop)
    (h : ∀ x, G x → (∀ y, 0 ≤ K x y) ∧ ∑ y, K x y = 1) : IsKernel (stopK K G) := by
  classical
  constructor
  · intro x y
    unfold stopK
    split_ifs with hx <;> first | exact (h x hx).1 y | norm_num
  · intro x
    unfold stopK
    by_cases hx : G x
    · simp only [hx, if_true]; exact (h x hx).2
    · simp [hx]

end Generic

section EvK
variable {σ ε : Type*} [Fintype σ] [DecidableEq σ] [Fintype ε]

/-- The kernel that performs event `e` with weight `p x e` and moves to `nx x e`. -/
def evK (p : σ → ε → ℝ) (nx : σ → ε → σ) (x y : σ) : ℝ :=
  ∑ e, if nx x e = y then p x e else 0

theorem evK_sum (p : σ → ε → ℝ) (nx : σ → ε → σ) (x : σ) (g : σ → ℝ) :
    ∑ y, evK p nx x y * g y = ∑ e, p x e * g (nx x e) := by
  unfold evK
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [ite_mul]

theorem evK_nonneg (p : σ → ε → ℝ) (nx : σ → ε → σ) (x y : σ) (hp : ∀ e, 0 ≤ p x e) :
    0 ≤ evK p nx x y :=
  Finset.sum_nonneg fun e _ => by split_ifs <;> first | exact hp e | exact le_rfl

theorem evK_pos (p : σ → ε → ℝ) (nx : σ → ε → σ) (x y : σ)
    (h : 0 < evK p nx x y) : ∃ e, p x e ≠ 0 ∧ nx x e = y := by
  by_contra hcon
  push Not at hcon
  have : evK p nx x y = 0 := by
    unfold evK
    refine Finset.sum_eq_zero fun e _ => ?_
    by_cases he : nx x e = y
    · rw [if_pos he]
      by_contra h0
      exact hcon e h0 he
    · rw [if_neg he]
  linarith

end EvK

/-! ## The equalized process on a linear 3-uniform system -/

section Proc
variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]

/-- Events: pack a triangle, discard an edge, or do nothing. -/
abbrev Ev (α : Type*) := Option (Finset α ⊕ α)

/-- Edges killed by an event. -/
def ks : Ev α → Finset α
  | none => ∅
  | some (Sum.inl f) => f
  | some (Sum.inr e) => {e}

/-- Edges discarded by an event. -/
def dk : Ev α → Finset α
  | some (Sum.inr e) => {e}
  | _ => ∅

/-- Triangles packed by an event. -/
def tk : Ev α → Finset (Finset α)
  | some (Sum.inl f) => {f}
  | _ => ∅

/-- A fractional triangle decomposition, with the triangles given as sets of three edges.
`N v` is the set of edges at the vertex `v`. -/
structure Sys (𝒯 : Finset (Finset α)) (w : Finset α → ℝ) (N : ι → Finset α) (m : ℝ) : Prop where
  card3 : ∀ f ∈ 𝒯, f.card = 3
  lin : ∀ f ∈ 𝒯, ∀ f' ∈ 𝒯, ∀ g h, g ≠ h → g ∈ f → h ∈ f → g ∈ f' → h ∈ f' → f = f'
  w0 : ∀ f ∈ 𝒯, 0 ≤ w f
  w8 : ∀ f ∈ 𝒯, w f ≤ 8 / m
  wsum : ∀ e, ∑ f ∈ 𝒯 with e ∈ f, w f = 1
  nv2 : ∀ v, ∀ f ∈ 𝒯, (f ∩ N v).card ≤ 2
  nvm : ∀ v, ((N v).card : ℝ) ≤ 4 * m
  cardE : (Fintype.card α : ℝ) ≤ 8 * m ^ 2
  cardV : (Fintype.card ι : ℝ) ≤ 4 * m
  hm : 1 ≤ m

variable {𝒯 : Finset (Finset α)} {w : Finset α → ℝ} {N : ι → Finset α} {m : ℝ}

/-- Weight of the triangles through `e` whose other two edges are live. -/
noncomputable def Aw (𝒯 : Finset (Finset α)) (w : Finset α → ℝ) (L : Finset α) (e : α) : ℝ :=
  ∑ f ∈ 𝒯 with (e ∈ f ∧ f.erase e ⊆ L), w f

/-- Weight lost at `e` when the edges of `S` die. -/
noncomputable def Dk (𝒯 : Finset (Finset α)) (w : Finset α → ℝ) (L : Finset α) (e : α)
    (S : Finset α) : ℝ :=
  ∑ f ∈ 𝒯 with (e ∈ f ∧ f.erase e ⊆ L), w f * (if Disjoint (f.erase e) S then 0 else 1)

omit [Fintype α] [Fintype ι] in
theorem Aw_nonneg (hw : ∀ f ∈ 𝒯, 0 ≤ w f) (L : Finset α) (e : α) : 0 ≤ Aw 𝒯 w L e :=
  Finset.sum_nonneg fun f hf => hw f (Finset.mem_filter.mp hf).1

theorem Aw_univ (hS : Sys 𝒯 w N m) (e : α) : Aw 𝒯 w Finset.univ e = 1 := by
  rw [← hS.wsum e]
  unfold Aw
  congr 1
  ext f
  simp

omit [Fintype α] in
theorem Aw_sdiff (L S : Finset α) (e : α) :
    Aw 𝒯 w (L \ S) e = Aw 𝒯 w L e - Dk 𝒯 w L e S := by
  unfold Aw Dk
  have : 𝒯.filter (fun f => e ∈ f ∧ f.erase e ⊆ L \ S)
      = (𝒯.filter (fun f => e ∈ f ∧ f.erase e ⊆ L)).filter
          (fun f => Disjoint (f.erase e) S) := by
    ext f
    simp only [Finset.mem_filter, Finset.subset_sdiff]
    tauto
  rw [this, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  split_ifs <;> ring

omit [Fintype α] [Fintype ι] in
theorem Dk_nonneg (hw : ∀ f ∈ 𝒯, 0 ≤ w f) (L S : Finset α) (e : α) : 0 ≤ Dk 𝒯 w L e S :=
  Finset.sum_nonneg fun f hf =>
    mul_nonneg (hw f (Finset.mem_filter.mp hf).1) (by split_ifs <;> norm_num)

theorem pair_weight (hS : Sys 𝒯 w N m) {g h : α} (hgh : g ≠ h) :
    ∑ f ∈ 𝒯 with (g ∈ f ∧ h ∈ f), w f ≤ 8 / m := by
  have hm := hS.hm
  by_cases hex : ∃ f0 ∈ 𝒯, g ∈ f0 ∧ h ∈ f0
  · obtain ⟨f0, hf0, hg0, hh0⟩ := hex
    have : 𝒯.filter (fun f => g ∈ f ∧ h ∈ f) = {f0} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hf, hg, hh⟩; exact hS.lin f hf f0 hf0 g h hgh hg hh hg0 hh0
      · rintro rfl; exact ⟨hf0, hg0, hh0⟩
    rw [this, Finset.sum_singleton]; exact hS.w8 f0 hf0
  · have : 𝒯.filter (fun f => g ∈ f ∧ h ∈ f) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro f hf hc; exact hex ⟨f, hf, hc⟩
    rw [this, Finset.sum_empty]; positivity

/-- Raw event weights: triangle `f` (entirely live) gets `q w_f / den`, the discard of a live
edge `e` gets `q (1 - A_e / den)`. -/
noncomputable def rwt (𝒯 : Finset (Finset α)) (w : Finset α → ℝ) (q den : ℝ) (L : Finset α) :
    Finset α ⊕ α → ℝ
  | Sum.inl f => if f ∈ 𝒯 then (if f ⊆ L then q * w f / den else 0) else 0
  | Sum.inr e => if e ∈ L then q * (1 - Aw 𝒯 w L e / den) else 0

/-- The one-step event distribution. -/
noncomputable def pe (𝒯 : Finset (Finset α)) (w : Finset α → ℝ) (q den : ℝ) (L : Finset α) :
    Ev α → ℝ
  | none => 1 - ∑ b, rwt 𝒯 w q den L b
  | some b => rwt 𝒯 w q den L b

theorem rwt_sum (q den : ℝ) (L : Finset α) (φ : Ev α → ℝ) :
    ∑ b, rwt 𝒯 w q den L b * φ (some b)
      = q / den * ∑ f ∈ 𝒯 with f ⊆ L, w f * φ (some (Sum.inl f))
        + ∑ e ∈ L, q * (1 - Aw 𝒯 w L e / den) * φ (some (Sum.inr e)) := by
  rw [Fintype.sum_sum_type]
  congr 1
  · simp only [rwt]
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => by ring
  · simp only [rwt]
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

theorem pe_sum (q den : ℝ) (L : Finset α) (φ : Ev α → ℝ) :
    ∑ ev, pe 𝒯 w q den L ev * φ ev
      = (1 - ∑ b, rwt 𝒯 w q den L b) * φ none + ∑ b, rwt 𝒯 w q den L b * φ (some b) := by
  rw [Fintype.sum_option]
  rfl

theorem rwt_death (q den : ℝ) (hden : den ≠ 0) (L : Finset α) {g : α} (hg : g ∈ L) :
    ∑ b, rwt 𝒯 w q den L b * (if g ∈ ks (some b) then 1 else 0) = q := by
  have hrs := rwt_sum (𝒯 := 𝒯) (w := w) q den L (fun ev => if g ∈ ks ev then 1 else 0)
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
  have h2 : ∑ e ∈ L, q * (1 - Aw 𝒯 w L e / den)
      * (if g ∈ ks (some (Sum.inr e)) then (1:ℝ) else 0) = q * (1 - Aw 𝒯 w L g / den) := by
    simp only [ks, Finset.mem_singleton]
    rw [Finset.sum_eq_single g]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd hg h
  rw [h1, h2]
  field_simp
  ring

theorem rwt_pair (hS : Sys 𝒯 w N m) (q den : ℝ) (hq : 0 ≤ q) (hden : 0 < den) (L : Finset α)
    {g h : α} (hgh : g ≠ h) :
    ∑ b, rwt 𝒯 w q den L b * (if g ∈ ks (some b) ∧ h ∈ ks (some b) then 1 else 0)
      ≤ q / den * (8 / m) := by
  have hrs := rwt_sum (𝒯 := 𝒯) (w := w) q den L
    (fun ev => if g ∈ ks ev ∧ h ∈ ks ev then 1 else 0)
  beta_reduce at hrs
  rw [hrs]
  have h2 : ∑ e ∈ L, q * (1 - Aw 𝒯 w L e / den)
      * (if g ∈ ks (some (Sum.inr e)) ∧ h ∈ ks (some (Sum.inr e)) then (1:ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun e _ => ?_
    simp only [ks, Finset.mem_singleton]
    rw [if_neg (fun hc => hgh (hc.1.trans hc.2.symm)), mul_zero]
  rw [h2, add_zero]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hq hden.le)
  refine le_trans ?_ (pair_weight hS hgh)
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, Finset.filter_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro f hf
    rw [Finset.mem_filter] at hf ⊢
    exact ⟨hf.1, hf.2.2⟩
  · intro f hf _
    exact hS.w0 f (Finset.mem_filter.mp hf).1

/-- What the moment computations need from a one-step distribution. -/
structure OneStep (𝒯 : Finset (Finset α)) (L : Finset α) (q ε : ℝ) (p : Ev α → ℝ) : Prop where
  nonneg : ∀ ev, 0 ≤ p ev
  sum_one : ∑ ev, p ev = 1
  death : ∀ g ∈ L, ∑ ev, p ev * (if g ∈ ks ev then 1 else 0) = q
  pair : ∀ g h, g ≠ h → ∑ ev, p ev * (if g ∈ ks ev ∧ h ∈ ks ev then 1 else 0) ≤ ε
  supp : ∀ ev, p ev ≠ 0 → ks ev ⊆ L ∧ (ks ev ∈ 𝒯 ∨ (ks ev).card ≤ 1)
  tks : ∀ ev, p ev ≠ 0 → ∀ f ∈ tk ev, f ∈ 𝒯 ∧ f ⊆ L

theorem rwt_nonneg (hS : Sys 𝒯 w N m) (q den : ℝ) (hq : 0 ≤ q) (hden : 0 < den) (L : Finset α)
    (hA : ∀ e ∈ L, Aw 𝒯 w L e ≤ den) (b : Finset α ⊕ α) : 0 ≤ rwt 𝒯 w q den L b := by
  rcases b with f | e
  · simp only [rwt]
    split_ifs with h1 h2
    · exact div_nonneg (mul_nonneg hq (hS.w0 f h1)) hden.le
    · exact le_rfl
    · exact le_rfl
  · simp only [rwt]
    split_ifs with h1
    · refine mul_nonneg hq ?_
      have := (div_le_one hden).mpr (hA e h1)
      linarith
    · exact le_rfl

theorem rwt_supp (hS : Sys 𝒯 w N m) (q den : ℝ) (L : Finset α) (b : Finset α ⊕ α)
    (hb : rwt 𝒯 w q den L b ≠ 0) :
    ks (some b) ⊆ L ∧ (ks (some b) ∈ 𝒯 ∨ (ks (some b)).card ≤ 1) ∧ (ks (some b)).Nonempty ∧
      ∀ f ∈ tk (some b), f ∈ 𝒯 ∧ f ⊆ L := by
  rcases b with f | e
  · simp only [rwt] at hb
    have h1 : f ∈ 𝒯 := by by_contra h; simp [h] at hb
    have h2 : f ⊆ L := by by_contra h; simp [h] at hb
    refine ⟨h2, Or.inl h1, ?_, ?_⟩
    · show f.Nonempty
      rw [← Finset.card_pos, hS.card3 f h1]; norm_num
    · intro f' hf'
      simp only [tk, Finset.mem_singleton] at hf'
      subst hf'; exact ⟨h1, h2⟩
  · simp only [rwt] at hb
    have h1 : e ∈ L := by by_contra h; simp [h] at hb
    refine ⟨?_, Or.inr ?_, ?_, ?_⟩
    · simpa [ks] using h1
    · simp [ks]
    · simp [ks]
    · intro f' hf'; simp [tk] at hf'

theorem rwt_total (hS : Sys 𝒯 w N m) (q den : ℝ) (hq : 0 ≤ q) (hden : 0 < den) (L : Finset α)
    (hA : ∀ e ∈ L, Aw 𝒯 w L e ≤ den) :
    ∑ b, rwt 𝒯 w q den L b ≤ q * L.card := by
  calc ∑ b, rwt 𝒯 w q den L b
      ≤ ∑ b, ∑ g ∈ L, rwt 𝒯 w q den L b * (if g ∈ ks (some b) then 1 else 0) := by
        refine Finset.sum_le_sum fun b _ => ?_
        have h0 := rwt_nonneg hS q den hq hden L hA b
        by_cases hb : rwt 𝒯 w q den L b = 0
        · rw [hb]; simp
        · obtain ⟨hsub, -, ⟨g, hg⟩, -⟩ := rwt_supp hS q den L b hb
          have := Finset.single_le_sum
            (f := fun g => rwt 𝒯 w q den L b * (if g ∈ ks (some b) then (1:ℝ) else 0))
            (fun g _ => mul_nonneg h0 (by split_ifs <;> norm_num)) (hsub hg)
          simpa [hg] using this
    _ = ∑ g ∈ L, q := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun g hg => rwt_death q den hden.ne' L hg
    _ = q * L.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring

theorem pe_oneStep (hS : Sys 𝒯 w N m) (q den : ℝ) (hq : 0 ≤ q) (hden : 0 < den) (L : Finset α)
    (hA : ∀ e ∈ L, Aw 𝒯 w L e ≤ den) (hL : q * L.card ≤ 1) :
    OneStep 𝒯 L q (q / den * (8 / m)) (pe 𝒯 w q den L) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | b)
    · have := rwt_total hS q den hq hden L hA
      show 0 ≤ 1 - ∑ b, rwt 𝒯 w q den L b
      linarith
    · exact rwt_nonneg hS q den hq hden L hA b
  · have := pe_sum (𝒯 := 𝒯) (w := w) q den L (fun _ => 1)
    simp only [mul_one] at this
    rw [this]; ring
  · intro g hg
    rw [pe_sum]
    simp only [ks, Finset.notMem_empty, if_false, mul_zero, zero_add]
    exact rwt_death q den hden.ne' L hg
  · intro g h hgh
    rw [pe_sum]
    simp only [ks, Finset.notMem_empty, false_and, if_false, mul_zero, zero_add]
    exact rwt_pair hS q den hq hden L hgh
  · rintro (_ | b) hb
    · simp [ks]
    · have := rwt_supp hS q den L b hb
      exact ⟨this.1, this.2.1⟩
  · rintro (_ | b) hb
    · intro f hf; simp [tk] at hf
    · exact (rwt_supp hS q den L b hb).2.2.2

theorem pe_disc (q den κ : ℝ) (hq : 0 ≤ q) (L : Finset α)
    (hA : ∀ e ∈ L, 0 ≤ 1 - Aw 𝒯 w L e / den ∧ 1 - Aw 𝒯 w L e / den ≤ κ) (v : ι) :
    ∑ ev, pe 𝒯 w q den L ev * ((dk ev ∩ N v).card : ℝ) ≤ q * κ * (N v ∩ L).card := by
  have hrs := rwt_sum (𝒯 := 𝒯) (w := w) q den L (fun ev => ((dk ev ∩ N v).card : ℝ))
  beta_reduce at hrs
  rw [pe_sum, hrs]
  simp only [dk, Finset.empty_inter, Finset.card_empty, Nat.cast_zero, mul_zero,
    Finset.sum_const_zero, zero_add]
  have : ((N v ∩ L).card : ℝ) = ∑ e ∈ L, if e ∈ N v then (1:ℝ) else 0 := by
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
    push_cast; rfl
  rw [this, Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  obtain ⟨h0, h1⟩ := hA e he
  by_cases hv : e ∈ N v
  · have : ({e} ∩ N v).card = 1 := by
      rw [Finset.singleton_inter_of_mem hv]; simp
    rw [this, if_pos hv]
    push_cast
    nlinarith
  · have : ({e} ∩ N v).card = 0 := by
      rw [Finset.singleton_inter_of_notMem hv]; simp
    rw [this, if_neg hv]
    simp

end Proc

/-! ## One-step moments -/

section Moments
variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
variable {𝒯 : Finset (Finset α)} {w : Finset α → ℝ} {N : ι → Finset α} {m : ℝ}
variable {L : Finset α} {q ε : ℝ} {p : Ev α → ℝ}

theorem var_of_beta {ε : Type*} [Fintype ε] (p ξ β : ε → ℝ) (b : ℝ) (hp : ∀ ev, 0 ≤ p ev)
    (h1 : ∀ ev, |ξ ev| ≤ β ev) (h2 : ∀ ev, p ev ≠ 0 → β ev ≤ b) :
    ∑ ev, p ev * ξ ev ^ 2 ≤ b * ∑ ev, p ev * β ev := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ev _ => ?_
  by_cases h0 : p ev = 0
  · rw [h0]; simp
  · have hβ := h2 ev h0
    have hβ0 : 0 ≤ β ev := (abs_nonneg _).trans (h1 ev)
    have h4 : ξ ev ^ 2 ≤ b * β ev := by
      have h5 := h1 ev
      have h3 : ξ ev ^ 2 = |ξ ev| ^ 2 := (sq_abs _).symm
      nlinarith [abs_nonneg (ξ ev)]
    calc p ev * ξ ev ^ 2 ≤ p ev * (b * β ev) := mul_le_mul_of_nonneg_left h4 (hp ev)
      _ = b * (p ev * β ev) := by ring

theorem hit_bounds (hS : Sys 𝒯 w N m) (hp : OneStep 𝒯 L q ε p)
    {f : Finset α} (hf : f ∈ 𝒯) {e : α} (he : e ∈ f) (hL : f.erase e ⊆ L) :
    2 * q - ε ≤ ∑ ev, p ev * (if Disjoint (f.erase e) (ks ev) then 0 else 1) ∧
    ∑ ev, p ev * (if Disjoint (f.erase e) (ks ev) then 0 else 1) ≤ 2 * q := by
  have hc : (f.erase e).card = 2 := by rw [Finset.card_erase_of_mem he, hS.card3 f hf]
  obtain ⟨g, h, hgh, hE⟩ := Finset.card_eq_two.mp hc
  have hg : g ∈ L := hL (by rw [hE]; simp)
  have hh : h ∈ L := hL (by rw [hE]; simp)
  have key : ∀ ev, p ev * (if Disjoint (f.erase e) (ks ev) then (0:ℝ) else 1)
      = p ev * (if g ∈ ks ev then 1 else 0) + p ev * (if h ∈ ks ev then 1 else 0)
        - p ev * (if g ∈ ks ev ∧ h ∈ ks ev then 1 else 0) := by
    intro ev
    rw [hE]
    by_cases h1 : g ∈ ks ev <;> by_cases h2 : h ∈ ks ev <;> simp [h1, h2]
  simp_rw [key]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hp.death g hg, hp.death h hh]
  have h1 := hp.pair g h hgh
  have h0 : 0 ≤ ∑ ev, p ev * (if g ∈ ks ev ∧ h ∈ ks ev then (1:ℝ) else 0) :=
    Finset.sum_nonneg fun ev _ => mul_nonneg (hp.nonneg ev) (by split_ifs <;> norm_num)
  constructor <;> linarith

theorem ED_bounds (hS : Sys 𝒯 w N m) (hp : OneStep 𝒯 L q ε p) (e : α) :
    (2 * q - ε) * Aw 𝒯 w L e ≤ ∑ ev, p ev * Dk 𝒯 w L e (ks ev) ∧
    ∑ ev, p ev * Dk 𝒯 w L e (ks ev) ≤ 2 * q * Aw 𝒯 w L e := by
  have hswap : ∑ ev, p ev * Dk 𝒯 w L e (ks ev)
      = ∑ f ∈ 𝒯 with (e ∈ f ∧ f.erase e ⊆ L),
          w f * ∑ ev, p ev * (if Disjoint (f.erase e) (ks ev) then 0 else 1) := by
    unfold Dk
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun ev _ => by ring
  rw [hswap]
  unfold Aw
  rw [Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun f hf => ?_
    obtain ⟨hf1, hf2, hf3⟩ := Finset.mem_filter.mp hf
    have h1 := (hit_bounds hS hp hf1 hf2 hf3).1
    have hw := hS.w0 f hf1
    nlinarith
  · refine Finset.sum_le_sum fun f hf => ?_
    obtain ⟨hf1, hf2, hf3⟩ := Finset.mem_filter.mp hf
    have h1 := (hit_bounds hS hp hf1 hf2 hf3).2
    have hw := hS.w0 f hf1
    nlinarith

theorem EK_eq (hp : OneStep 𝒯 L q ε p) (v : ι) :
    ∑ ev, p ev * (((N v ∩ L) ∩ ks ev).card : ℝ) = q * (N v ∩ L).card := by
  have : ∀ ev, (((N v ∩ L) ∩ ks ev).card : ℝ)
      = ∑ g ∈ N v ∩ L, if g ∈ ks ev then (1:ℝ) else 0 := by
    intro ev
    rw [← Finset.filter_mem_eq_inter, Finset.card_filter]; push_cast; rfl
  simp_rw [this, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun g hg => hp.death g (Finset.mem_inter.mp hg).2)]
  rw [Finset.sum_const, nsmul_eq_mul]; ring

theorem K_sup (hS : Sys 𝒯 w N m) (hp : OneStep 𝒯 L q ε p) (v : ι) (ev : Ev α)
    (h : p ev ≠ 0) : ((N v ∩ L) ∩ ks ev).card ≤ 2 := by
  obtain ⟨-, h1 | h1⟩ := hp.supp ev h
  · refine le_trans (Finset.card_le_card ?_) (hS.nv2 v _ h1)
    intro g hg
    simp only [Finset.mem_inter] at hg ⊢
    tauto
  · exact (Finset.card_le_card Finset.inter_subset_right).trans (h1.trans (by norm_num))

omit [Fintype ι] in
theorem lin_sum (hp : OneStep 𝒯 L q ε p) (κ c : ℝ) (F : Ev α → ℝ) :
    ∑ ev, p ev * (κ + c * F ev) = κ + c * ∑ ev, p ev * F ev := by
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hp.sum_one, one_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun ev _ => by ring

/-- Moments of the live degree quantity `L_v / (m s)`. -/
theorem Y_step (hS : Sys 𝒯 w N m) (hp : OneStep 𝒯 L q ε p) (v : ι) (s : ℝ)
    (hq : q = 1 / (16 * m ^ 2)) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hℓ : ((N v ∩ L).card : ℝ) ≤ 5 * m * s)
    (ξ : Ev α → ℝ)
    (hξ : ∀ ev, ξ ev = ((N v ∩ (L \ ks ev)).card : ℝ) / (m * ((1 - q) * s))
        - ((N v ∩ L).card : ℝ) / (m * s)) :
    ∑ ev, p ev * ξ ev ≤ 0 ∧ ∑ ev, p ev * ξ ev ^ 2 ≤ 120 * q / (m * s) ∧
    ∀ ev, p ev ≠ 0 → |ξ ev| ≤ 6 / (m * s) := by
  have hm := hS.hm
  have hm0 : 0 < m := by linarith
  have hq0 : 0 < q := by rw [hq]; positivity
  have hqm : q * m ≤ 1 / 16 := by
    rw [hq, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hq16 : q ≤ 1 / 16 := by nlinarith
  have h1q : 0 < 1 - q := by linarith
  set ℓ : ℝ := ((N v ∩ L).card : ℝ) with hℓdef
  have hℓ0 : 0 ≤ ℓ := Nat.cast_nonneg _
  set K : Ev α → ℝ := fun ev => (((N v ∩ L) ∩ ks ev).card : ℝ) with hK
  have hK0 : ∀ ev, 0 ≤ K ev := fun ev => Nat.cast_nonneg _
  have hcard : ∀ ev, ((N v ∩ (L \ ks ev)).card : ℝ) = ℓ - K ev := by
    intro ev
    have h1 : N v ∩ (L \ ks ev) = (N v ∩ L) \ ks ev := by
      ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
    have h2 := Finset.card_sdiff_add_card_inter (N v ∩ L) (ks ev)
    rw [h1]
    have : (((N v ∩ L) \ ks ev).card : ℝ) + (((N v ∩ L) ∩ ks ev).card : ℝ)
        = ((N v ∩ L).card : ℝ) := by exact_mod_cast h2
    linarith
  set c2 := 1 / (m * s * (1 - q)) with hc2
  have hc20 : 0 < c2 := by rw [hc2]; positivity
  have hc2s : c2 ≤ 2 / (m * s) := by
    rw [hc2, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 < m * s := by positivity
    nlinarith
  have hξ' : ∀ ev, ξ ev = c2 * (q * ℓ - K ev) := by
    intro ev
    rw [hξ ev, hcard, hc2]
    field_simp
    ring
  have hqℓ0 : 0 ≤ q * ℓ := mul_nonneg hq0.le hℓ0
  have hqℓ : q * ℓ ≤ 5 * q * (m * s) := by nlinarith
  have hqℓ1 : q * ℓ ≤ 1 := by
    have : 5 * q * (m * s) ≤ 5 * (q * m) := by nlinarith
    linarith
  set β : Ev α → ℝ := fun ev => c2 * (q * ℓ + K ev) with hβ
  have habs : ∀ ev, |ξ ev| ≤ β ev := by
    intro ev
    rw [hξ' ev, hβ, abs_mul, abs_of_pos hc20]
    refine mul_le_mul_of_nonneg_left ?_ hc20.le
    rw [abs_le]
    have := hK0 ev
    constructor <;> linarith
  have hsup : ∀ ev, p ev ≠ 0 → β ev ≤ 6 / (m * s) := by
    intro ev hev
    have hK2 : K ev ≤ 2 := by
      have := K_sup hS hp v ev hev
      show (((N v ∩ L) ∩ ks ev).card : ℝ) ≤ 2
      exact_mod_cast this
    calc β ev ≤ (2 / (m * s)) * 3 :=
          mul_le_mul hc2s (by linarith) (by have := hK0 ev; linarith) (by positivity)
      _ = 6 / (m * s) := by ring
  have hEK : ∑ ev, p ev * K ev = q * ℓ := EK_eq hp v
  refine ⟨?_, ?_, fun ev hev => (habs ev).trans (hsup ev hev)⟩
  · have e1 : ∑ ev, p ev * ξ ev = c2 * (q * ℓ + (-1) * ∑ ev, p ev * K ev) := by
      have : ∀ ev, p ev * ξ ev = c2 * (p ev * (q * ℓ + (-1) * K ev)) := by
        intro ev; rw [hξ' ev]; ring
      simp_rw [this]
      rw [← Finset.mul_sum, lin_sum hp]
    rw [e1, hEK]
    have : q * ℓ + (-1) * (q * ℓ) = 0 := by ring
    rw [this, mul_zero]
  · refine (var_of_beta p ξ β _ hp.nonneg habs hsup).trans ?_
    have hEβ : ∑ ev, p ev * β ev ≤ 20 * q := by
      have e1 : ∑ ev, p ev * β ev = c2 * (q * ℓ + 1 * ∑ ev, p ev * K ev) := by
        have : ∀ ev, p ev * β ev = c2 * (p ev * (q * ℓ + 1 * K ev)) := by
          intro ev; rw [hβ]; ring
        simp_rw [this]
        rw [← Finset.mul_sum, lin_sum hp]
      rw [e1, hEK]
      calc c2 * (q * ℓ + 1 * (q * ℓ)) ≤ (2 / (m * s)) * (10 * q * (m * s)) :=
            mul_le_mul hc2s (by linarith) (by linarith) (by positivity)
        _ = 20 * q := by field_simp; ring
    have hb0 : (0:ℝ) ≤ 6 / (m * s) := by positivity
    calc 6 / (m * s) * ∑ ev, p ev * β ev
        ≤ 6 / (m * s) * (20 * q) := mul_le_mul_of_nonneg_left hEβ hb0
      _ = 120 * q / (m * s) := by ring

/-- Moments of the compensated discard degree quantity `W_v / m - 10 q a i`. -/
theorem W_step (hS : Sys 𝒯 w N m) (hp : OneStep 𝒯 L q ε p) (v : ι) (W : Finset α) (i a : ℝ)
    (hq : q = 1 / (16 * m ^ 2)) (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hdisc : ∑ ev, p ev * ((dk ev ∩ N v).card : ℝ) ≤ 10 * q * a * m)
    (ξ : Ev α → ℝ)
    (hξ : ∀ ev, ξ ev = (((N v ∩ (W ∪ dk ev)).card : ℝ) / m - 10 * q * a * (i + 1))
        - (((N v ∩ W).card : ℝ) / m - 10 * q * a * i)) :
    ∑ ev, p ev * ξ ev ≤ 0 ∧ ∑ ev, p ev * ξ ev ^ 2 ≤ 40 * q / m ∧
    ∀ ev, p ev ≠ 0 → |ξ ev| ≤ 2 / m := by
  have hm := hS.hm
  have hm0 : 0 < m := by linarith
  have hq0 : 0 < q := by rw [hq]; positivity
  have hqm : q * m ≤ 1 / 16 := by
    rw [hq, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set Kd : Ev α → ℝ := fun ev => ((dk ev ∩ N v).card : ℝ) with hKd
  have hKd0 : ∀ ev, 0 ≤ Kd ev := fun ev => Nat.cast_nonneg _
  have hKd1 : ∀ ev, Kd ev ≤ 1 := by
    intro ev
    have h1 : (dk ev ∩ N v).card ≤ (dk ev).card := Finset.card_le_card Finset.inter_subset_left
    have h2 : (dk ev).card ≤ 1 := by
      rcases ev with _ | (f | e) <;> simp [dk]
    show ((dk ev ∩ N v).card : ℝ) ≤ 1
    exact_mod_cast h1.trans h2
  have hlow : ∀ ev, ((N v ∩ W).card : ℝ) ≤ ((N v ∩ (W ∪ dk ev)).card : ℝ) := by
    intro ev
    have : (N v ∩ W).card ≤ (N v ∩ (W ∪ dk ev)).card := Finset.card_le_card (by
      intro x hx; simp only [Finset.mem_inter, Finset.mem_union] at hx ⊢; tauto)
    exact_mod_cast this
  have hup : ∀ ev, ((N v ∩ (W ∪ dk ev)).card : ℝ) ≤ ((N v ∩ W).card : ℝ) + Kd ev := by
    intro ev
    have h1 : (N v ∩ (W ∪ dk ev)).card ≤ ((N v ∩ W) ∪ (dk ev ∩ N v)).card :=
      Finset.card_le_card (by
        intro x hx; simp only [Finset.mem_inter, Finset.mem_union] at hx ⊢; tauto)
    have h2 := Finset.card_union_le (N v ∩ W) (dk ev ∩ N v)
    show ((N v ∩ (W ∪ dk ev)).card : ℝ) ≤ ((N v ∩ W).card : ℝ) + ((dk ev ∩ N v).card : ℝ)
    exact_mod_cast h1.trans h2
  have h10 : 10 * q * a ≤ 10 * q := by nlinarith
  have h10m : 10 * q ≤ 1 / m := by
    rw [le_div_iff₀ hm0]; nlinarith
  have h10' : 0 ≤ 10 * q * a := by positivity
  set β : Ev α → ℝ := fun ev => 10 * q * a + (1 / m) * Kd ev with hβ
  have hξ1 : ∀ ev, ξ ev ≤ -(10 * q * a) + (1 / m) * Kd ev := by
    intro ev
    rw [hξ ev]
    have := hup ev
    have h3 : ((N v ∩ (W ∪ dk ev)).card : ℝ) / m ≤ (((N v ∩ W).card : ℝ) + Kd ev) / m := by
      rw [div_le_div_iff_of_pos_right hm0]; exact this
    have h4 : (((N v ∩ W).card : ℝ) + Kd ev) / m = ((N v ∩ W).card : ℝ) / m + 1 / m * Kd ev := by
      ring
    linarith
  have hξ2 : ∀ ev, -(10 * q * a) ≤ ξ ev := by
    intro ev
    rw [hξ ev]
    have h3 : ((N v ∩ W).card : ℝ) / m ≤ ((N v ∩ (W ∪ dk ev)).card : ℝ) / m := by
      rw [div_le_div_iff_of_pos_right hm0]; exact hlow ev
    linarith
  have hKm : ∀ ev, 0 ≤ (1 / m) * Kd ev := fun ev => mul_nonneg (by positivity) (hKd0 ev)
  have habs : ∀ ev, |ξ ev| ≤ β ev := by
    intro ev
    rw [abs_le, hβ]
    have := hξ1 ev; have := hξ2 ev; have := hKm ev
    constructor <;> linarith
  have hsup : ∀ ev, p ev ≠ 0 → β ev ≤ 2 / m := by
    intro ev _
    have h1 : (1 / m) * Kd ev ≤ 1 / m := by
      have := mul_le_mul_of_nonneg_left (hKd1 ev) (by positivity : (0:ℝ) ≤ 1 / m)
      linarith
    have h2 : (2:ℝ) / m = 1 / m + 1 / m := by ring
    rw [hβ]; linarith
  have hd' : (1 / m) * ∑ ev, p ev * Kd ev ≤ 10 * q * a := by
    rw [one_div, inv_mul_le_iff₀ hm0]; linarith
  refine ⟨?_, ?_, fun ev hev => (habs ev).trans (hsup ev hev)⟩
  · calc ∑ ev, p ev * ξ ev ≤ ∑ ev, p ev * (-(10 * q * a) + (1 / m) * Kd ev) :=
          Finset.sum_le_sum fun ev _ => mul_le_mul_of_nonneg_left (hξ1 ev) (hp.nonneg ev)
      _ = -(10 * q * a) + (1 / m) * ∑ ev, p ev * Kd ev := lin_sum hp _ _ _
      _ ≤ 0 := by linarith
  · refine (var_of_beta p ξ β _ hp.nonneg habs hsup).trans ?_
    have hEβ : ∑ ev, p ev * β ev ≤ 20 * q := by
      rw [hβ, lin_sum hp]; linarith
    have hb0 : (0:ℝ) ≤ 2 / m := by positivity
    calc 2 / m * ∑ ev, p ev * β ev ≤ 2 / m * (20 * q) := mul_le_mul_of_nonneg_left hEβ hb0
      _ = 40 * q / m := by ring

end Moments

/-! ## The chain, its good states and the tracked quantities -/

section Core
variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
variable {𝒯 : Finset (Finset α)} {w : Finset α → ℝ} {N : ι → Finset α} {m q a : ℝ} {T : ℕ}

/-- States: live edges, discarded edges, packed triangles, clock. -/
abbrev St (α : Type*) (T : ℕ) := Finset α × Finset α × Finset (Finset α) × Fin (T + 1)

/-- The clock. -/
def ck (x : St α T) : ℕ := x.2.2.2.val

/-- The state after an event. -/
def nx (T : ℕ) (x : St α T) (ev : Ev α) : St α T :=
  (x.1 \ ks ev, x.2.1 ∪ dk ev, x.2.2.1 ∪ tk ev, ⟨min (x.2.2.2.val + 1) T, by omega⟩)

/-- Initial state: everything live. -/
def x0 (α : Type*) [Fintype α] (T : ℕ) : St α T := (Finset.univ, ∅, ∅, 0)

/-- `s_i = (1 - q)^i`. -/
noncomputable def sq (q : ℝ) (i : ℕ) : ℝ := (1 - q) ^ i

theorem sq_succ (q : ℝ) (i : ℕ) : sq q (i + 1) = (1 - q) * sq q i := by
  unfold sq; ring

omit [Fintype α] in
theorem ck_nx {x : St α T} (hT : ck x < T) (ev : Ev α) : ck (nx T x ev) = ck x + 1 := by
  show min (x.2.2.2.val + 1) T = x.2.2.2.val + 1
  exact min_eq_left hT

/-- Parameters: `q = 1/(16 m²)`, `a` the band constant (`m^-0.47`), `T` the number of steps. -/
structure Par (m q a : ℝ) (T : ℕ) : Prop where
  hq : q = 1 / (16 * m ^ 2)
  ha0 : 0 < a
  haT : a ≤ sq q T
  hmsT : 144 ≤ m * a * sq q T

theorem par_q (hm : 1 ≤ m) (hP : Par m q a T) : 0 < q ∧ q ≤ 1 / 16 ∧ q * (8 * m ^ 2) = 1 / 2 := by
  have hq := hP.hq
  have hm0 : 0 < m := by linarith
  refine ⟨by rw [hq]; positivity, ?_, by rw [hq]; field_simp; norm_num⟩
  rw [hq, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

theorem par_at (hm : 1 ≤ m) (hP : Par m q a T) {i : ℕ} (hi : i ≤ T) :
    0 < sq q i ∧ sq q i ≤ 1 ∧ a ≤ sq q i ∧ 144 ≤ m * a * sq q i ∧ 144 ≤ m * sq q i ^ 2 ∧
      a ≤ 1 ∧ sq q T ≤ sq q i := by
  obtain ⟨hq0, hq16, -⟩ := par_q hm hP
  have h1q : 0 < 1 - q := by linarith
  have h1q' : 1 - q ≤ 1 := by linarith
  have hs0 : 0 < sq q i := pow_pos h1q i
  have hs1 : sq q i ≤ 1 := pow_le_one₀ h1q.le h1q'
  have hsT : sq q T ≤ sq q i := pow_le_pow_of_le_one h1q.le h1q' hi
  have ha := hP.haT
  have ha0 := hP.ha0
  have hmas := hP.hmsT
  have hm0 : 0 < m := by linarith
  have h1 : m * a * sq q T ≤ m * a * sq q i :=
    mul_le_mul_of_nonneg_left hsT (by positivity)
  have h2 : m * a * sq q i ≤ m * sq q i ^ 2 := by
    have : a * sq q i ≤ sq q i * sq q i := mul_le_mul_of_nonneg_right (by linarith) hs0.le
    nlinarith
  exact ⟨hs0, hs1, by linarith, by linarith, by linarith, by linarith, hsT⟩

/-- Good states: every edge weight in its band, live degrees at most `5 m s_i`, discard degrees
at most `m (10 q a i + a/2)`. -/
def GoodS (𝒯 : Finset (Finset α)) (w : Finset α → ℝ) (N : ι → Finset α) (m q a : ℝ) (T : ℕ)
    (x : St α T) : Prop :=
  (∀ e, |Aw 𝒯 w x.1 e - sq q (ck x) ^ 2| ≤ a * sq q (ck x)) ∧
  (∀ v, ((N v ∩ x.1).card : ℝ) ≤ 5 * m * sq q (ck x)) ∧
  (∀ v, ((N v ∩ x.2.1).card : ℝ) ≤ m * (10 * q * a * (ck x : ℝ) + a / 2))

/-- Event distribution at a state. -/
noncomputable def pS (𝒯 : Finset (Finset α)) (w : Finset α → ℝ) (q a : ℝ) (T : ℕ)
    (x : St α T) : Ev α → ℝ :=
  pe 𝒯 w q (sq q (ck x) ^ 2 + a * sq q (ck x)) x.1

/-- The chain: at good states before time `T` perform a random event, otherwise freeze. -/
noncomputable def KK (𝒯 : Finset (Finset α)) (w : Finset α → ℝ) (N : ι → Finset α)
    (m q a : ℝ) (T : ℕ) : St α T → St α T → ℝ :=
  stopK (evK (pS 𝒯 w q a T) (nx T)) (fun x => GoodS 𝒯 w N m q a T x ∧ ck x < T)

theorem good_step (hS : Sys 𝒯 w N m) (hP : Par m q a T) (x : St α T)
    (hG : GoodS 𝒯 w N m q a T x) (hT : ck x < T) :
    OneStep 𝒯 x.1 q (q / (sq q (ck x) ^ 2 + a * sq q (ck x)) * (8 / m)) (pS 𝒯 w q a T x) ∧
    q / (sq q (ck x) ^ 2 + a * sq q (ck x)) * (8 / m) * sq q (ck x) ^ 2 ≤ 8 * q / m ∧
    (∀ e, Aw 𝒯 w x.1 e ≤ 2 * sq q (ck x) ^ 2) ∧
    ∀ v, ∑ ev, pS 𝒯 w q a T x ev * ((dk ev ∩ N v).card : ℝ) ≤ 10 * q * a * m := by
  have hm := hS.hm
  have hm0 : 0 < m := by linarith
  obtain ⟨hq0, hq16, hq8⟩ := par_q hm hP
  obtain ⟨hs0, hs1, has, hmas, hms, ha1, -⟩ := par_at hm hP hT.le
  obtain ⟨hGE, hGY, hGW⟩ := hG
  have ha0 := hP.ha0
  set s := sq q (ck x) with hs
  set den := s ^ 2 + a * s with hden
  have hden0 : 0 < den := by positivity
  have hsden : s ^ 2 ≤ den := by rw [hden]; nlinarith
  have hA : ∀ e, Aw 𝒯 w x.1 e ≤ den := fun e => by
    have := (abs_le.mp (hGE e)).2; rw [hden]; linarith
  have hAl : ∀ e, s ^ 2 - a * s ≤ Aw 𝒯 w x.1 e := fun e => by
    have := (abs_le.mp (hGE e)).1; linarith
  have hL : q * x.1.card ≤ 1 := by
    have h1 : (x.1.card : ℝ) ≤ Fintype.card α := by exact_mod_cast Finset.card_le_univ x.1
    have h2 := hS.cardE
    nlinarith
  refine ⟨pe_oneStep hS q den hq0.le hden0 x.1 (fun e _ => hA e) hL, ?_, ?_, ?_⟩
  · have e1 : q / den * (8 / m) * s ^ 2 = (8 * q / m) * (s ^ 2 / den) := by ring
    rw [e1]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one hden0).mpr hsden)
  · intro e
    have := hA e
    have : a * s ≤ s * s := mul_le_mul_of_nonneg_right has hs0.le
    rw [hden] at *
    nlinarith
  · intro v
    have hκ : ∀ e ∈ x.1, 0 ≤ 1 - Aw 𝒯 w x.1 e / den ∧ 1 - Aw 𝒯 w x.1 e / den ≤ 2 * a / s := by
      intro e _
      have h1 := (div_le_one hden0).mpr (hA e)
      refine ⟨by linarith, ?_⟩
      have h2 : 1 - Aw 𝒯 w x.1 e / den = (den - Aw 𝒯 w x.1 e) / den := by field_simp
      rw [h2, div_le_div_iff₀ hden0 hs0]
      have h3 := hAl e
      have h4 : den - Aw 𝒯 w x.1 e ≤ 2 * a * s := by rw [hden]; linarith
      have h5 : (den - Aw 𝒯 w x.1 e) * s ≤ 2 * a * s * s :=
        mul_le_mul_of_nonneg_right h4 hs0.le
      have h6 : 2 * a * s * s ≤ 2 * a * den := by
        have : 0 ≤ 2 * a := by positivity
        nlinarith
      linarith
    refine (pe_disc (𝒯 := 𝒯) (w := w) (N := N) q den (2 * a / s) hq0.le x.1 hκ v).trans ?_
    have h1 := hGY v
    have h2 : q * (2 * a / s) * ((N v ∩ x.1).card : ℝ) ≤ q * (2 * a / s) * (5 * m * s) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : q * (2 * a / s) * (5 * m * s) = 10 * q * a * m := by field_simp; ring
    linarith

theorem KK_isKernel (hS : Sys 𝒯 w N m) (hP : Par m q a T) :
    IsKernel (KK 𝒯 w N m q a T) := by
  refine stopK_isKernel' _ fun x hx => ?_
  have hos := (good_step hS hP x hx.1 hx.2).1
  refine ⟨fun y => evK_nonneg _ _ x y hos.nonneg, ?_⟩
  have := evK_sum (pS 𝒯 w q a T) (nx T) x (fun _ => 1)
  simp only [mul_one] at this
  rw [this]; exact hos.sum_one

theorem KK_sum {x : St α T} (hG : GoodS 𝒯 w N m q a T x) (hT : ck x < T) (F : St α T → ℝ) :
    ∑ y, KK 𝒯 w N m q a T x y * F y = ∑ ev, pS 𝒯 w q a T x ev * F (nx T x ev) := by
  unfold KK
  simp only [stopK_of_G (G := fun x => GoodS 𝒯 w N m q a T x ∧ ck x < T) ⟨hG, hT⟩]
  exact evK_sum _ _ x F

theorem KK_pos {x : St α T} (hG : GoodS 𝒯 w N m q a T x) (hT : ck x < T) (y : St α T)
    (h : 0 < KK 𝒯 w N m q a T x y) : ∃ ev, pS 𝒯 w q a T x ev ≠ 0 ∧ nx T x ev = y := by
  unfold KK at h
  rw [stopK_of_G (G := fun x => GoodS 𝒯 w N m q a T x ∧ ck x < T) ⟨hG, hT⟩] at h
  exact evK_pos _ _ x y h

theorem KK_frozen {x : St α T} (hx : ¬ (GoodS 𝒯 w N m q a T x ∧ ck x < T)) (y : St α T)
    (h : 0 < KK 𝒯 w N m q a T x y) : y = x := by
  classical
  unfold KK stopK at h
  rw [if_neg hx] at h
  by_contra hyx
  rw [if_neg hyx] at h
  exact lt_irrefl _ h

/-- The live degree quantity. -/
noncomputable def ZY (N : ι → Finset α) (m q : ℝ) (T : ℕ) (v : ι) (x : St α T) : ℝ :=
  ((N v ∩ x.1).card : ℝ) / (m * sq q (ck x))

/-- The compensated discard degree quantity. -/
noncomputable def ZW (N : ι → Finset α) (m q a : ℝ) (T : ℕ) (v : ι) (x : St α T) : ℝ :=
  ((N v ∩ x.2.1).card : ℝ) / m - 10 * q * a * (ck x : ℝ)

theorem stepY (hS : Sys 𝒯 w N m) (hP : Par m q a T) (x : St α T)
    (hG : GoodS 𝒯 w N m q a T x) (hT : ck x < T) (v : ι) :
    ∑ ev, pS 𝒯 w q a T x ev * (ZY N m q T v (nx T x ev) - ZY N m q T v x) ≤ 0 ∧
    ∑ ev, pS 𝒯 w q a T x ev * (ZY N m q T v (nx T x ev) - ZY N m q T v x) ^ 2
      ≤ 120 * q / (m * sq q (ck x)) ∧
    ∀ ev, pS 𝒯 w q a T x ev ≠ 0 →
      |ZY N m q T v (nx T x ev) - ZY N m q T v x| ≤ 6 / (m * sq q (ck x)) := by
  obtain ⟨hos, -, -, -⟩ := good_step hS hP x hG hT
  obtain ⟨hs0, hs1, -, -, -, -, -⟩ := par_at hS.hm hP hT.le
  exact Y_step hS hos v (sq q (ck x)) hP.hq hs0 hs1 (hG.2.1 v) _
    (fun ev => by simp only [ZY, ck_nx hT, sq_succ]; rfl)

end Core

/-! ## Tail exponents -/

/-! ## Assembly of the abstract statement -/

section Assemble
variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
variable {𝒯 : Finset (Finset α)} {w : Finset α → ℝ} {N : ι → Finset α} {m q a : ℝ} {T : ℕ}

/-- Kinds of tracked quantities: edge weights (two signs), live degrees, discard degrees. -/
abbrev Kind (α ι : Type*) := (α × Bool) ⊕ ι ⊕ ι

/-- Invariant of the packing part of the state. -/
def PInv (𝒯 : Finset (Finset α)) (x : St α T) : Prop :=
  x.2.2.1 ⊆ 𝒯 ∧ (∀ f ∈ x.2.2.1, ∀ f' ∈ x.2.2.1, f ≠ f' → Disjoint f f') ∧
    (∀ f ∈ x.2.2.1, Disjoint f x.1) ∧ ∀ e, e ∈ x.1 ∨ e ∈ x.2.1 ∨ ∃ f ∈ x.2.2.1, e ∈ f

omit [Fintype α] in
theorem PInv_nx (x : St α T) (ev : Ev α) (h : PInv 𝒯 x)
    (htk : ∀ f ∈ tk ev, f ∈ 𝒯 ∧ f ⊆ x.1) : PInv 𝒯 (nx T x ev) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rcases ev with _ | (f | e)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · show x.2.2.1 ∪ ∅ ⊆ 𝒯
      simpa using h1
    · show ∀ g ∈ x.2.2.1 ∪ ∅, ∀ g' ∈ x.2.2.1 ∪ ∅, g ≠ g' → Disjoint g g'
      simpa using h2
    · show ∀ g ∈ x.2.2.1 ∪ ∅, Disjoint g (x.1 \ ∅)
      simpa using h3
    · show ∀ e', e' ∈ x.1 \ ∅ ∨ e' ∈ x.2.1 ∪ ∅ ∨ ∃ g ∈ x.2.2.1 ∪ ∅, e' ∈ g
      simpa using h4
  · have hf := htk f (by simp [tk])
    refine ⟨?_, ?_, ?_, ?_⟩
    · show x.2.2.1 ∪ {f} ⊆ 𝒯
      exact Finset.union_subset h1 (Finset.singleton_subset_iff.mpr hf.1)
    · show ∀ g ∈ x.2.2.1 ∪ {f}, ∀ g' ∈ x.2.2.1 ∪ {f}, g ≠ g' → Disjoint g g'
      intro g hg g' hg' hne
      simp only [Finset.mem_union, Finset.mem_singleton] at hg hg'
      rcases hg with hg | rfl <;> rcases hg' with hg' | rfl
      · exact h2 g hg g' hg' hne
      · exact (h3 g hg).mono_right hf.2
      · exact ((h3 g' hg').mono_right hf.2).symm
      · exact absurd rfl hne
    · show ∀ g ∈ x.2.2.1 ∪ {f}, Disjoint g (x.1 \ f)
      intro g hg
      simp only [Finset.mem_union, Finset.mem_singleton] at hg
      rcases hg with hg | rfl
      · exact (h3 g hg).mono_right Finset.sdiff_subset
      · exact Finset.disjoint_sdiff
    · show ∀ e, e ∈ x.1 \ f ∨ e ∈ x.2.1 ∪ ∅ ∨ ∃ g ∈ x.2.2.1 ∪ {f}, e ∈ g
      intro e
      by_cases hef : e ∈ f
      · exact Or.inr (Or.inr ⟨f, by simp, hef⟩)
      · rcases h4 e with h | h | ⟨g, hg, hge⟩
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨h, hef⟩)
        · exact Or.inr (Or.inl (by simp [h]))
        · exact Or.inr (Or.inr ⟨g, by simp [hg], hge⟩)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · show x.2.2.1 ∪ ∅ ⊆ 𝒯
      simpa using h1
    · show ∀ g ∈ x.2.2.1 ∪ ∅, ∀ g' ∈ x.2.2.1 ∪ ∅, g ≠ g' → Disjoint g g'
      simpa using h2
    · show ∀ g ∈ x.2.2.1 ∪ ∅, Disjoint g (x.1 \ {e})
      intro g hg
      rw [Finset.union_empty] at hg
      exact (h3 g hg).mono_right Finset.sdiff_subset
    · show ∀ e', e' ∈ x.1 \ {e} ∨ e' ∈ x.2.1 ∪ {e} ∨ ∃ g ∈ x.2.2.1 ∪ ∅, e' ∈ g
      intro e'
      by_cases he : e' = e
      · exact Or.inr (Or.inl (by simp [he]))
      · rcases h4 e' with h | h | ⟨g, hg, hge⟩
        · exact Or.inl (by simp [h, he])
        · exact Or.inr (Or.inl (by simp [h]))
        · exact Or.inr (Or.inr ⟨g, by simp [hg], hge⟩)

theorem reach_frozen : ∀ (n : ℕ) (x y : St α T), ¬ (GoodS 𝒯 w N m q a T x ∧ ck x < T) →
    Reach (KK 𝒯 w N m q a T) n x y → y = x := by
  intro n
  induction n with
  | zero => intro x y _ h; exact h
  | succ n ih =>
    intro x y hx h
    obtain ⟨z, hz, hr⟩ := h
    have := KK_frozen hx z hz
    subst this
    exact ih z y hx hr

theorem reach_inv (hS : Sys 𝒯 w N m) (hP : Par m q a T) : ∀ (n : ℕ) (x y : St α T),
    PInv 𝒯 x → Reach (KK 𝒯 w N m q a T) n x y → PInv 𝒯 y := by
  intro n
  induction n with
  | zero => intro x y hx h; rw [show y = x from h]; exact hx
  | succ n ih =>
    intro x y hx h
    obtain ⟨z, hz, hr⟩ := h
    by_cases hG : GoodS 𝒯 w N m q a T x ∧ ck x < T
    · obtain ⟨ev, hev, rfl⟩ := KK_pos hG.1 hG.2 z hz
      exact ih _ y (PInv_nx x ev hx ((good_step hS hP x hG.1 hG.2).1.tks ev hev)) hr
    · have := KK_frozen hG z hz
      subst this
      exact ih z y hx hr

theorem reach_ck : ∀ (n : ℕ) (x y : St α T), Reach (KK 𝒯 w N m q a T) n x y →
    GoodS 𝒯 w N m q a T y → ck x + n ≤ T → ck y = ck x + n := by
  intro n
  induction n with
  | zero => intro x y h _ _; rw [show y = x from h]; rfl
  | succ n ih =>
    intro x y h hy hn
    obtain ⟨z, hz, hr⟩ := h
    by_cases hG : GoodS 𝒯 w N m q a T x ∧ ck x < T
    · obtain ⟨ev, hev, rfl⟩ := KK_pos hG.1 hG.2 z hz
      have h1 := ck_nx hG.2 ev
      have h2 := ih _ y hr hy (by omega)
      omega
    · exfalso
      have := reach_frozen (n + 1) x y hG ⟨z, hz, hr⟩
      subst this
      exact hG ⟨hy, by omega⟩

end Assemble

/-! ## Numerics: `m ≥ 2^1000` (only `m^0.01 ≥ 1024` is used) -/

section Numerics
variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
variable {𝒯 : Finset (Finset α)} {w : Finset α → ℝ} {N : ι → Finset α}

theorem exists_T (q c : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1 / 16) (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ T : ℕ, sq q (T + 1) ≤ c ∧ c / 2 ≤ sq q (T + 1) ∧ c < sq q T := by
  classical
  have hex : ∃ n, sq q n ≤ c := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hc0 (by linarith : 1 - q < 1)
    exact ⟨n, hn.le⟩
  have h0 : Nat.find hex ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [h] at this
    simp [sq] at this
    linarith
  obtain ⟨T, hT⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have h1 : sq q (T + 1) ≤ c := by
    have := Nat.find_spec hex
    rwa [hT] at this
  have h2 : c < sq q T := by
    have := Nat.find_min hex (m := T) (by omega)
    exact not_le.mp this
  refine ⟨T, h1, ?_, h2⟩
  rw [sq_succ]
  nlinarith

end Numerics

/-! ## The graph statement -/

section Graph
variable {X : Type} [Fintype X] [DecidableEq X] (D : SimpleGraph X) [DecidableRel D.Adj]

/-- The edges of `D` inside the vertex set `t`. -/
def hat (t : Finset X) : Finset D.edgeSet := Finset.univ.filter (fun e => e.1 ∈ t.sym2)

/-- The edges of `D` at the vertex `x`. -/
def Nx (x : X) : Finset D.edgeSet := Finset.univ.filter (fun e => x ∈ e.1)

/-- Weights transported to edge sets. -/
noncomputable def what (𝒯 : Finset (Finset X)) (ω : Finset X → ℝ) (F : Finset D.edgeSet) : ℝ :=
  ∑ t ∈ 𝒯 with hat D t = F, ω t

/-- The other endpoint of an edge at `v`. -/
noncomputable def oth (v : X) (e : D.edgeSet) : X :=
  if h : v ∈ e.1 then Sym2.Mem.other h else v

variable {D}

theorem oth_spec {v : X} {e : D.edgeSet} (h : v ∈ e.1) : s(v, oth D v e) = e.1 := by
  unfold oth; rw [dif_pos h]; exact Sym2.other_spec h

theorem mem_hat {t : Finset X} {x y : X} (h : s(x, y) ∈ D.edgeSet) :
    (⟨s(x, y), h⟩ : D.edgeSet) ∈ hat D t ↔ x ∈ t ∧ y ∈ t := by
  simp [hat]

theorem mem_Nx {v x y : X} (h : s(x, y) ∈ D.edgeSet) :
    (⟨s(x, y), h⟩ : D.edgeSet) ∈ Nx D v ↔ v = x ∨ v = y := by
  simp [Nx]

omit [Fintype X] in
theorem three_of_two {t t' : Finset X} (h3 : t.card = 3) (h3' : t'.card = 3) {p r c : X}
    (hpr : p ≠ r) (hc1 : c ≠ p) (hc2 : c ≠ r) (hp : p ∈ t) (hr : r ∈ t) (hc : c ∈ t)
    (hp' : p ∈ t') (hr' : r ∈ t') (hc' : c ∈ t') : t = t' := by
  have hcard : ({p, r, c} : Finset X).card = 3 :=
    Finset.card_eq_three.mpr ⟨p, r, c, hpr, hc1.symm, hc2.symm, rfl⟩
  have e1 : ({p, r, c} : Finset X) = t := Finset.eq_of_subset_of_card_le (by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption) (by rw [hcard, h3])
  have e2 : ({p, r, c} : Finset X) = t' := Finset.eq_of_subset_of_card_le (by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption) (by rw [hcard, h3'])
  exact e1.symm.trans e2

omit [Fintype X] in
theorem two_edges {t t' : Finset X} (h3 : t.card = 3) (h3' : t'.card = 3) {p r p' r' : X}
    (hpr : p ≠ r) (hpr' : p' ≠ r') (hne : s(p, r) ≠ s(p', r'))
    (hp : p ∈ t) (hr : r ∈ t) (hp2 : p' ∈ t) (hr2 : r' ∈ t)
    (hp' : p ∈ t') (hr' : r ∈ t') (hp2' : p' ∈ t') (hr2' : r' ∈ t') : t = t' := by
  by_cases h : p' = p ∨ p' = r
  · have h1 : r' ≠ p := by
      intro h1
      rcases h with h | h
      · exact hpr' (h.trans h1.symm)
      · apply hne; rw [h, h1]; exact Sym2.eq_swap
    have h2 : r' ≠ r := by
      intro h2
      rcases h with h | h
      · apply hne; rw [h, h2]
      · exact hpr' (h.trans h2.symm)
    exact three_of_two h3 h3' hpr h1 h2 hp hr hr2 hp' hr' hr2'
  · push Not at h
    exact three_of_two h3 h3' hpr h.1 h.2 hp hr hp2 hp' hr' hp2'

theorem hat_sub {t t' : Finset X} (h3 : t.card = 3)
    (hcl : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → D.Adj x y) (h : hat D t ⊆ hat D t') : t ⊆ t' := by
  intro x hx
  have hc : 0 < (t.erase x).card := by rw [Finset.card_erase_of_mem hx, h3]; norm_num
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hc
  have hyx := Finset.ne_of_mem_erase hy
  have hyt := Finset.mem_of_mem_erase hy
  have hadj : s(x, y) ∈ D.edgeSet := hcl x hx y hyt (Ne.symm hyx)
  exact ((mem_hat hadj).mp (h ((mem_hat hadj).mpr ⟨hx, hyt⟩))).1

theorem card_hat {t : Finset X} (h3 : t.card = 3)
    (hcl : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → D.Adj x y) : (hat D t).card = 3 := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp h3
  have axy : s(x, y) ∈ D.edgeSet := hcl x (by simp) y (by simp) hxy
  have axz : s(x, z) ∈ D.edgeSet := hcl x (by simp) z (by simp) hxz
  have ayz : s(y, z) ∈ D.edgeSet := hcl y (by simp) z (by simp) hyz
  have : hat D {x, y, z}
      = {(⟨s(x, y), axy⟩ : D.edgeSet), ⟨s(x, z), axz⟩, ⟨s(y, z), ayz⟩} := by
    ext ⟨e, he⟩
    induction e using Sym2.ind with
    | _ p r =>
      have hpr : p ≠ r := D.ne_of_adj he
      rw [mem_hat]
      simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, Sym2.eq_iff]
      constructor
      · rintro ⟨(rfl | rfl | rfl), (rfl | rfl | rfl)⟩ <;> simp_all
      · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
          <;> simp
  rw [this]
  refine Finset.card_eq_three.mpr ⟨_, _, _, ?_, ?_, ?_, rfl⟩
  · simp only [ne_eq, Subtype.mk.injEq, Sym2.eq_iff]; tauto
  · simp only [ne_eq, Subtype.mk.injEq, Sym2.eq_iff]; tauto
  · simp only [ne_eq, Subtype.mk.injEq, Sym2.eq_iff]; tauto

theorem card_Nx_le (v : X) : (Nx D v).card ≤ Fintype.card X := by
  rw [← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (oth D v) (fun _ _ => Finset.mem_univ _) ?_
  intro e1 h1 e2 h2 h
  have m1 : v ∈ e1.1 := (Finset.mem_filter.mp h1).2
  have m2 : v ∈ e2.1 := (Finset.mem_filter.mp h2).2
  apply Subtype.ext
  rw [← oth_spec m1, ← oth_spec m2, h]

end Graph
end OverfullExplicit.Palette.T9Eq
