import OverfullExplicit.Palette.T10H
import OverfullExplicit.Palette.Freedman

/-!
# T10HTail: Freedman tails of the preliminary packing

Steps H2 and H4.  The chain is `T10H.KE` (unstopped; `Freedman.stopped_freedman` does
the stopping).

**Counters.**  An item is a pair of edges `ab : α × α`; it is *dead* at the live set `L` when one
of its edges is dead.  A finite set `I` of items gives the counter `cntR I L` (number of dead
items).  Windows and stars are the diagonal items `diag M = {(g, g) : g ∈ M}`, for which
`cntR (diag M) L = |M \ L|` (`cntR_diag`); wedges are genuine pairs (used by H3's second stop
rule).

* `Hits 𝒯 I h`: every triangle meets at most `h` items (stars `h = 2` by `nv2`, the whole edge
  set `h = 3` by `card3`, windows meeting each triangle in at most two edges `h = 2`).
* One tick adds `hitR I L (ks ev)` dead items: `≤ h` on the support, mean `≤ q ∑ wt`, where
  `wt (g, g) = 1` and `wt ab = 2` otherwise (`hitR_le`, `hitR_mean`).
* `cnt_step`: the compensated counter `cntR I L - c * clock` (`q ∑ wt ≤ c`) has mean increment
  `≤ 0`, second moment `≤ h c + c²` and increments `≤ h`.
* `pr_cnt`: for a finite family of counters with thresholds `Δc r`, the probability that at time
  `T` some counter exceeds its threshold is at most `(T + 1) ∑_r exp (-Xc ..)` with
  `Xc = θ (Δc - c T) - bk(θ h) θ² T (h c + c²)`.
* `prelim_cnt`: if that bound is `< 1` there is a reachable state at time `T` with every counter
  below its threshold (an edge-disjoint packing `P ⊆ 𝒯`, live set `univ \ ⋃ P`).
-/

namespace OverfullExplicit.Palette.T10H

open Finset OverfullExplicit.Palette.T9 OverfullExplicit.Palette.T9Eq
  OverfullExplicit.Palette.Freedman

section Cnt
variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
variable {𝒯 : Finset (Finset α)} {w : Finset α → ℝ} {N : ι → Finset α} {W : ℝ}

/-! ## Counters -/

/-- Number of dead items (an item is dead when one of its two edges is dead). -/
noncomputable def cntR (I : Finset (α × α)) (L : Finset α) : ℝ :=
  ∑ ab ∈ I, if (ab.1 ∉ L ∨ ab.2 ∉ L) then 1 else 0

/-- Number of items killed by the edge set `K` of one tick (both edges live before, one hit). -/
noncomputable def hitR (I : Finset (α × α)) (L K : Finset α) : ℝ :=
  ∑ ab ∈ I, if ((ab.1 ∈ L ∧ ab.2 ∈ L) ∧ (ab.1 ∈ K ∨ ab.2 ∈ K)) then 1 else 0

/-- The weight of an item: its number of distinct edges. -/
noncomputable def wt (ab : α × α) : ℝ := if ab.1 = ab.2 then 1 else 2

/-- Every triangle meets at most `h` items. -/
def Hits (𝒯 : Finset (Finset α)) (I : Finset (α × α)) (h : ℕ) : Prop :=
  ∀ f ∈ 𝒯, (I.filter (fun ab => ab.1 ∈ f ∨ ab.2 ∈ f)).card ≤ h

/-- Diagonal items of an edge set. -/
def diag (M : Finset α) : Finset (α × α) := M.image (fun g => (g, g))

omit [Fintype α] in
theorem wt_nonneg (ab : α × α) : 0 ≤ wt ab := by unfold wt; split_ifs <;> norm_num

omit [Fintype α] in
theorem cntR_step (I : Finset (α × α)) (L K : Finset α) :
    cntR I (L \ K) = cntR I L + hitR I L K := by
  unfold cntR hitR
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ab _ => ?_
  simp only [Finset.mem_sdiff]
  by_cases h1 : ab.1 ∈ L <;> by_cases h2 : ab.2 ∈ L <;> by_cases k1 : ab.1 ∈ K <;>
    by_cases k2 : ab.2 ∈ K <;> simp [h1, h2, k1, k2]

omit [Fintype α] in
theorem cntR_nonneg (I : Finset (α × α)) (L : Finset α) : 0 ≤ cntR I L :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

omit [Fintype α] in
theorem hitR_nonneg (I : Finset (α × α)) (L K : Finset α) : 0 ≤ hitR I L K :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

theorem cntR_univ (I : Finset (α × α)) : cntR I Finset.univ = 0 := by
  unfold cntR; simp

omit [Fintype α] in
theorem cntR_diag (M L : Finset α) : cntR (diag M) L = ((M \ L).card : ℝ) := by
  unfold cntR diag
  rw [Finset.sum_image (fun a _ b _ h => by simpa using congrArg Prod.fst h)]
  simp only [or_self]
  rw [show M \ L = M.filter (fun g => g ∉ L) by ext; simp, Finset.natCast_card_filter]

omit [Fintype α] in
theorem sum_wt_diag (M : Finset α) : ∑ ab ∈ diag M, wt ab = (M.card : ℝ) := by
  unfold diag wt
  rw [Finset.sum_image (fun a _ b _ h => by simpa using congrArg Prod.fst h)]
  simp

omit [Fintype α] in
theorem hits_diag (𝒯 : Finset (Finset α)) (M : Finset α) (h : ℕ)
    (hM : ∀ f ∈ 𝒯, (f ∩ M).card ≤ h) : Hits 𝒯 (diag M) h := by
  intro f hf
  refine le_trans ?_ (hM f hf)
  unfold diag
  rw [Finset.filter_image]
  refine (Finset.card_image_le).trans (Finset.card_le_card ?_)
  intro g hg
  simp only [Finset.mem_filter, or_self] at hg
  exact Finset.mem_inter.mpr ⟨hg.2, hg.1⟩

theorem hits_star (hS : PSys 𝒯 w N W) (v : ι) : Hits 𝒯 (diag (N v)) 2 :=
  hits_diag 𝒯 (N v) 2 (fun f hf => hS.nv2 v f hf)

theorem hits_univ (hS : PSys 𝒯 w N W) : Hits 𝒯 (diag Finset.univ) 3 :=
  hits_diag 𝒯 Finset.univ 3 (fun f hf => by rw [Finset.inter_univ, hS.card3 f hf])

/-! ## One tick of a counter -/

theorem hitR_le {I : Finset (α × α)} {h : ℕ} (hH : Hits 𝒯 I h) (q : ℝ) (L : Finset α)
    (ev : Ev α) (hev : pP 𝒯 w q L ev ≠ 0) : hitR I L (ks ev) ≤ h := by
  rcases pP_supp q L ev hev with rfl | ⟨f, hf, -, rfl⟩
  · unfold hitR; simp [ks]
  · refine le_trans ?_ (Nat.cast_le.mpr (hH f hf))
    push_cast
    unfold hitR
    rw [Finset.natCast_card_filter]
    refine Finset.sum_le_sum fun ab _ => ?_
    by_cases h1 : ab.1 ∈ f ∨ ab.2 ∈ f
    · rw [if_pos h1]; split_ifs <;> norm_num
    · rw [if_neg h1, if_neg]; exact fun h => h1 h.2

/-- Mean number of killed items in one tick: at most `q ∑ wt`. -/
theorem hitR_mean (hS : PSys 𝒯 w N W) (q : ℝ) (hq : 0 ≤ q) (hL : q * Fintype.card α ≤ 1)
    (I : Finset (α × α)) (L : Finset α) :
    ∑ ev, pP 𝒯 w q L ev * hitR I L (ks ev) ≤ q * ∑ ab ∈ I, wt ab := by
  unfold hitR
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun ab _ => ?_
  have hp := pP_nonneg hS q hq L hL
  by_cases hl : ab.1 ∈ L ∧ ab.2 ∈ L
  · have hb1 := hazard_le hS q hq L hl.1
    have hb2 := hazard_le hS q hq L hl.2
    have hpt : ∀ ev, pP 𝒯 w q L ev *
        (if (ab.1 ∈ L ∧ ab.2 ∈ L) ∧ (ab.1 ∈ ks ev ∨ ab.2 ∈ ks ev) then (1:ℝ) else 0)
        ≤ pP 𝒯 w q L ev * (if ab.1 ∈ ks ev then 1 else 0)
          + (if ab.1 = ab.2 then 0 else pP 𝒯 w q L ev * (if ab.2 ∈ ks ev then 1 else 0)) := by
      intro ev
      have := hp ev
      by_cases e12 : ab.1 = ab.2
      · rw [if_pos e12]; rw [← e12]
        by_cases k : ab.1 ∈ ks ev <;> simp [k, hl]
      · rw [if_neg e12]
        by_cases k1 : ab.1 ∈ ks ev <;> by_cases k2 : ab.2 ∈ ks ev <;> simp [k1, k2, hl] <;>
          linarith
    refine (Finset.sum_le_sum fun ev _ => hpt ev).trans ?_
    rw [Finset.sum_add_distrib]
    unfold wt
    by_cases e12 : ab.1 = ab.2
    · simp only [e12, if_true, Finset.sum_const_zero, add_zero, mul_one]
      rw [← e12]; exact hb1
    · simp only [e12, if_false]
      linarith
  · have : ∀ ev, pP 𝒯 w q L ev *
        (if (ab.1 ∈ L ∧ ab.2 ∈ L) ∧ (ab.1 ∈ ks ev ∨ ab.2 ∈ ks ev) then (1:ℝ) else 0) = 0 := by
      intro ev; rw [if_neg (fun h => hl h.1)]; ring
    simp only [this, Finset.sum_const_zero]
    exact mul_nonneg hq (wt_nonneg ab)

/-- The compensated counter `cntR I L - c * clock`. -/
noncomputable def Zc (I : Finset (α × α)) (c : ℝ) {T : ℕ} (y : St α T) : ℝ :=
  cntR I y.1 - c * (ck y : ℝ)

theorem Zc_step (I : Finset (α × α)) (c : ℝ) {T : ℕ} {x : St α T} (hT : ck x < T)
    (ev : Ev α) : Zc I c (nx T x ev) - Zc I c x = hitR I x.1 (ks ev) - c := by
  unfold Zc
  rw [ck_nx hT ev, show (nx T x ev).1 = x.1 \ ks ev from rfl, cntR_step]
  push_cast; ring

/-- **One tick of a counter**: mean `≤ 0`, second moment `≤ h c + c²`, increment `≤ h`. -/
theorem cnt_step (hS : PSys 𝒯 w N W) (q : ℝ) (hq : 0 ≤ q) (hL : q * Fintype.card α ≤ 1)
    {I : Finset (α × α)} {h : ℕ} (hH : Hits 𝒯 I h) {c : ℝ} (hc : q * ∑ ab ∈ I, wt ab ≤ c)
    {T : ℕ} (x : St α T) (hT : ck x < T) :
    ∑ ev, pPS 𝒯 w q x ev * (Zc I c (nx T x ev) - Zc I c x) ≤ 0 ∧
    ∑ ev, pPS 𝒯 w q x ev * (Zc I c (nx T x ev) - Zc I c x) ^ 2 ≤ h * c + c ^ 2 ∧
    ∀ ev, pPS 𝒯 w q x ev ≠ 0 → Zc I c (nx T x ev) - Zc I c x ≤ h := by
  have hp := pP_nonneg hS q hq x.1 hL
  have h1 := pP_sum_one (𝒯 := 𝒯) (w := w) q x.1
  have hm := hitR_mean hS q hq hL I x.1
  have hc0 : 0 ≤ c := le_trans (mul_nonneg hq (Finset.sum_nonneg fun ab _ => wt_nonneg ab)) hc
  simp only [Zc_step I c hT]
  unfold pPS
  refine ⟨?_, ?_, fun ev hev => ?_⟩
  · have : ∑ ev, pP 𝒯 w q x.1 ev * (hitR I x.1 (ks ev) - c)
        = ∑ ev, pP 𝒯 w q x.1 ev * hitR I x.1 (ks ev) - c * ∑ ev, pP 𝒯 w q x.1 ev := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ev _ => by ring
    rw [this, h1]; linarith
  · have hpt : ∀ ev, pP 𝒯 w q x.1 ev * (hitR I x.1 (ks ev) - c) ^ 2
        ≤ h * (pP 𝒯 w q x.1 ev * hitR I x.1 (ks ev)) + c ^ 2 * pP 𝒯 w q x.1 ev := by
      intro ev
      by_cases h0 : pP 𝒯 w q x.1 ev = 0
      · rw [h0]; simp
      · have hle := hitR_le hH q x.1 ev h0
        have hge := hitR_nonneg I x.1 (ks ev)
        have hpe := hp ev
        have : (hitR I x.1 (ks ev) - c) ^ 2 ≤ h * hitR I x.1 (ks ev) + c ^ 2 := by
          nlinarith
        nlinarith
    refine (Finset.sum_le_sum fun ev _ => hpt ev).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1]
    have : (h : ℝ) * ∑ ev, pP 𝒯 w q x.1 ev * hitR I x.1 (ks ev) ≤ h * c :=
      mul_le_mul_of_nonneg_left (hm.trans hc) (by positivity)
    linarith
  · have := hitR_le hH q x.1 ev hev
    linarith

/-! ## The counter tails -/

/-- All counters below their thresholds. -/
def CGood {ρ : Type*} (I : ρ → Finset (α × α)) (Δc : ρ → ℝ) {T : ℕ} (x : St α T) : Prop :=
  ∀ r, cntR (I r) x.1 ≤ Δc r

/-- The exponent of one counter: `θ (Δc - c T) - bk(θ h) θ² T (h c + c²)`. -/
noncomputable def Xc (T : ℕ) (h : ℕ) (c Δc θ : ℝ) : ℝ :=
  θ * (Δc - c * T) - bk (θ * h) * θ ^ 2 * (T * (h * c + c ^ 2))

theorem cnt_exp_le (T : ℕ) (h : ℕ) (c Δc θ : ℝ) (hc : 0 ≤ c) (hθ : 0 ≤ θ)
    (hθ1 : θ * h ≤ 1) (j : ℕ) (hj : j ≤ T) :
    -θ * ((Δc - c * j) - 0) + bk (θ * h) * θ ^ 2 * ∑ _k ∈ Finset.Ico 0 j, ((h : ℝ) * c + c ^ 2)
      ≤ -Xc T h c Δc θ := by
  unfold Xc
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.sub_zero]
  have hjT : (j : ℝ) ≤ T := by exact_mod_cast hj
  have hbk := bk_nonneg (mul_nonneg hθ (Nat.cast_nonneg h))
  have hv : 0 ≤ (h : ℝ) * c + c ^ 2 := by positivity
  have e1 : θ * (c * j) ≤ θ * (c * T) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hjT hc) hθ
  have e2 : bk (θ * h) * θ ^ 2 * ((j : ℝ) * ((h : ℝ) * c + c ^ 2))
      ≤ bk (θ * h) * θ ^ 2 * ((T : ℝ) * ((h : ℝ) * c + c ^ 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hjT hv) (by positivity)
  nlinarith

/-- Reachable states of the unstopped chain satisfy the invariant and sit at the clock `n`. -/
theorem reach_KE {T : ℕ} (q : ℝ) (n : ℕ) {x y : St α T} (hI : InvP 𝒯 x) (hn : ck x + n ≤ T)
    (hr : Reach (KE 𝒯 w q T) n x y) : InvP 𝒯 y ∧ ck y = ck x + n := by
  induction n generalizing x with
  | zero => rw [show y = x from hr]; exact ⟨hI, rfl⟩
  | succ n ih =>
    obtain ⟨z, hz, hzy⟩ := hr
    obtain ⟨ev, hev, rfl⟩ := KE_pos q x z hz
    have hck := ck_nx (show ck x < T by omega) ev
    obtain ⟨h1, h2⟩ := ih (invP_step hI q ev hev) (by omega) hzy
    exact ⟨h1, by omega⟩

end Cnt

end OverfullExplicit.Palette.T10H
