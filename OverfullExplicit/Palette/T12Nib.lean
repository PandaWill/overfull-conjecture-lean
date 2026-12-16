import OverfullExplicit.Palette.T12NibNum

/-!
# T12 by a random-matching nibble: the process

See `T12NibNum.lean` for the template and the one-step moment lemma.

* `NSys`, `NSys.Hyp`: a linear 3-uniform hypergraph, one demand per edge.
* `its L v`: the window of `v` (edges through `v` whose two other vertices are live).
* The event distribution `pe` (select / discard / idle), its hazards (`haz`, `pair_le`),
  drift (`drift`) and losses (`loss`).
* The chain `nibK` on `St = clock × live × selected`, invariant `Inv`, windows `Good`.
* `nib_partial`: a partial matching and a residual with `8 B ≤ A`.
-/

namespace OverfullExplicit.Palette.T12Nib

open Finset OverfullExplicit.Palette.T9

set_option linter.unusedSectionVars false

/-- A hypergraph: candidates `Kc`, each an edge `tri k` with demand vertex `dem k`; demands `Jd`;
`W` contains every vertex used (it carries the union bound). -/
structure NSys (U κ : Type*) where
  Kc : Finset κ
  tri : κ → Finset U
  dem : κ → U
  Jd : Finset U
  W : Finset U

namespace NSys

variable {U κ : Type*} [Fintype U] [DecidableEq U] [Fintype κ] [DecidableEq κ]
variable (S : NSys U κ)

/-- Linear, 3-uniform, one demand per edge. -/
structure Hyp : Prop where
  card3 : ∀ k ∈ S.Kc, (S.tri k).card = 3
  dem_mem : ∀ k ∈ S.Kc, S.dem k ∈ S.tri k
  dem_J : ∀ k ∈ S.Kc, S.dem k ∈ S.Jd
  one_dem : ∀ k ∈ S.Kc, ∀ u ∈ S.tri k, u ∈ S.Jd → u = S.dem k
  lin : ∀ k ∈ S.Kc, ∀ k' ∈ S.Kc, ∀ u w, u ≠ w → u ∈ S.tri k → w ∈ S.tri k →
    u ∈ S.tri k' → w ∈ S.tri k' → k = k'
  JW : S.Jd ⊆ S.W
  triW : ∀ k ∈ S.Kc, S.tri k ⊆ S.W

/-- The window of `v` at the live set `L`. -/
def its (L : Finset U) (v : U) : Finset κ :=
  S.Kc.filter fun k => v ∈ S.tri k ∧ (S.tri k).erase v ⊆ L

/-- The vertices killed by an event. -/
def ks : Option (κ ⊕ U) → Finset U
  | none => ∅
  | some (Sum.inl k) => S.tri k
  | some (Sum.inr u) => {u}

/-- Selection probability of a fully live candidate: `q / A_{dem k}`. -/
noncomputable def selp (q : ℝ) (L : Finset U) (k : κ) : ℝ :=
  if k ∈ S.Kc ∧ S.tri k ⊆ L then q / ((S.its L (S.dem k)).card : ℝ) else 0

/-- The selection hazard of a vertex. -/
noncomputable def sig (q : ℝ) (L : Finset U) (u : U) : ℝ :=
  ∑ k, if u ∈ S.tri k then S.selp q L k else 0

/-- Discard probability of a live resource: `p_i - σ_u` (clipped). -/
noncomputable def discp (q pi : ℝ) (L : Finset U) (u : U) : ℝ :=
  if u ∈ L ∧ u ∈ S.W ∧ u ∉ S.Jd then max 0 (pi - S.sig q L u) else 0

/-- The event distribution. -/
noncomputable def pe (q pi : ℝ) (L : Finset U) : Option (κ ⊕ U) → ℝ
  | none => 1 - (∑ k, S.selp q L k + ∑ u, S.discp q pi L u)
  | some (Sum.inl k) => S.selp q L k
  | some (Sum.inr u) => S.discp q pi L u

/-- The hazard template: `q` for a demand, `p_i` for a resource. -/
noncomputable def hz (q pi : ℝ) (u : U) : ℝ := if u ∈ S.Jd then q else pi

/-- Exact hazards hold: live demands have nonempty windows, resource selection hazards are
`≤ p_i`. -/
def Exact (q pi : ℝ) (L : Finset U) : Prop :=
  (∀ j ∈ S.Jd, j ∈ L → 0 < (S.its L j).card) ∧
    (∀ u ∈ L, u ∈ S.W → u ∉ S.Jd → S.sig q L u ≤ pi)

lemma pe_sum (q pi : ℝ) (L : Finset U) (φ : Option (κ ⊕ U) → ℝ) :
    ∑ e, S.pe q pi L e * φ e = (1 - (∑ k, S.selp q L k + ∑ u, S.discp q pi L u)) * φ none
      + ∑ k, S.selp q L k * φ (some (Sum.inl k))
      + ∑ u, S.discp q pi L u * φ (some (Sum.inr u)) := by
  rw [Fintype.sum_option, Fintype.sum_sum_type]
  simp only [pe]
  ring

variable {S}

lemma selp_nonneg {q : ℝ} (hq : 0 ≤ q) (L : Finset U) (k : κ) : 0 ≤ S.selp q L k := by
  unfold selp; split_ifs <;> positivity

lemma selp_ne {q : ℝ} {L : Finset U} {k : κ} (h : S.selp q L k ≠ 0) :
    k ∈ S.Kc ∧ S.tri k ⊆ L := by
  unfold selp at h
  split_ifs at h with h1
  · exact h1
  · exact absurd rfl h

lemma sig_nonneg {q : ℝ} (hq : 0 ≤ q) (L : Finset U) (u : U) : 0 ≤ S.sig q L u :=
  Finset.sum_nonneg fun k _ => by
    split_ifs
    · exact selp_nonneg hq L k
    · exact le_rfl

lemma discp_nonneg (q pi : ℝ) (L : Finset U) (u : U) : 0 ≤ S.discp q pi L u := by
  unfold discp; split_ifs
  · exact le_max_left _ _
  · exact le_rfl

lemma discp_ne {q pi : ℝ} {L : Finset U} {u : U} (h : S.discp q pi L u ≠ 0) :
    u ∈ L ∧ u ∈ S.W ∧ u ∉ S.Jd := by
  unfold discp at h
  split_ifs at h with h1
  · exact h1
  · exact absurd rfl h

lemma mem_its {L : Finset U} {v : U} {k : κ} :
    k ∈ S.its L v ↔ k ∈ S.Kc ∧ v ∈ S.tri k ∧ (S.tri k).erase v ⊆ L := by
  unfold its; rw [mem_filter]

lemma its_sdiff (L T : Finset U) (v : U) :
    S.its (L \ T) v = (S.its L v).filter fun k => Disjoint ((S.tri k).erase v) T := by
  ext k
  simp only [its, mem_filter, subset_sdiff]
  tauto

/-- The selection hazard of a demand. -/
lemma sig_dem (hS : S.Hyp) (q : ℝ) (L : Finset U) {j : U} (hj : j ∈ S.Jd) :
    S.sig q L j = ((S.Kc.filter fun k => j ∈ S.tri k ∧ S.tri k ⊆ L).card : ℝ) *
      (q / (S.its L j).card) := by
  unfold sig
  have : ∀ k, (if j ∈ S.tri k then S.selp q L k else 0) =
      if k ∈ S.Kc.filter (fun k => j ∈ S.tri k ∧ S.tri k ⊆ L) then
        q / ((S.its L j).card : ℝ) else 0 := by
    intro k
    simp only [mem_filter]
    by_cases h1 : j ∈ S.tri k
    · rw [if_pos h1]
      unfold selp
      by_cases h2 : k ∈ S.Kc ∧ S.tri k ⊆ L
      · rw [if_pos h2, if_pos ⟨h2.1, h1, h2.2⟩, ← hS.one_dem k h2.1 j h1 hj]
      · rw [if_neg h2, if_neg (fun h => h2 ⟨h.1, h.2.2⟩)]
    · rw [if_neg h1, if_neg (fun h => h1 h.2.1)]
  simp_rw [this]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

lemma filt_sub_its (L : Finset U) (j : U) :
    (S.Kc.filter fun k => j ∈ S.tri k ∧ S.tri k ⊆ L) ⊆ S.its L j := by
  intro k hk
  rw [mem_filter] at hk
  rw [mem_its]
  exact ⟨hk.1, hk.2.1, (erase_subset _ _).trans hk.2.2⟩

lemma filt_eq_its {L : Finset U} {j : U} (hjL : j ∈ L) :
    (S.Kc.filter fun k => j ∈ S.tri k ∧ S.tri k ⊆ L) = S.its L j := by
  refine Subset.antisymm (filt_sub_its L j) fun k hk => ?_
  rw [mem_its] at hk
  rw [mem_filter]
  refine ⟨hk.1, hk.2.1, ?_⟩
  rw [← insert_erase hk.2.1]
  exact insert_subset hjL hk.2.2

lemma sig_dem_le (hS : S.Hyp) {q : ℝ} (hq : 0 ≤ q) (L : Finset U) {j : U} (hj : j ∈ S.Jd) :
    S.sig q L j ≤ q := by
  rw [sig_dem hS q L hj]
  have hc : ((S.Kc.filter fun k => j ∈ S.tri k ∧ S.tri k ⊆ L).card : ℝ) ≤ (S.its L j).card := by
    exact_mod_cast card_le_card (filt_sub_its L j)
  by_cases h0 : (S.its L j).card = 0
  · rw [h0]; simp [hq]
  · have hp : (0 : ℝ) < (S.its L j).card := by exact_mod_cast Nat.pos_of_ne_zero h0
    calc ((S.Kc.filter fun k => j ∈ S.tri k ∧ S.tri k ⊆ L).card : ℝ) * (q / (S.its L j).card)
        ≤ ((S.its L j).card : ℝ) * (q / (S.its L j).card) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = q := by field_simp

lemma sig_dem_eq (hS : S.Hyp) (q : ℝ) {L : Finset U} {j : U} (hj : j ∈ S.Jd) (hjL : j ∈ L)
    (hpos : 0 < (S.its L j).card) : S.sig q L j = q := by
  rw [sig_dem hS q L hj, filt_eq_its hjL]
  have hp : (0 : ℝ) < (S.its L j).card := by exact_mod_cast hpos
  field_simp

/-- The total mass of the non-idle events is at most `q |W|`. -/
lemma tot_le (hS : S.Hyp) {q pi : ℝ} (hq : 0 ≤ q) (hpi0 : 0 ≤ pi) (hpiq : pi ≤ q)
    (L : Finset U) :
    ∑ k, S.selp q L k + ∑ u, S.discp q pi L u ≤ q * S.W.card := by
  classical
  have h1 : ∑ k, S.selp q L k ≤ ∑ k, ∑ j ∈ S.Jd, (if j ∈ S.tri k then S.selp q L k else 0) := by
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases h : S.selp q L k = 0
    · rw [h]
      exact Finset.sum_nonneg fun j _ => by split_ifs <;> simp
    · have hk := (selp_ne h).1
      have := Finset.single_le_sum (f := fun j => if j ∈ S.tri k then S.selp q L k else 0)
        (fun j _ => by split_ifs; exact selp_nonneg hq L k; exact le_rfl) (hS.dem_J k hk)
      simpa [hS.dem_mem k hk] using this
  have h2 : ∑ k, ∑ j ∈ S.Jd, (if j ∈ S.tri k then S.selp q L k else 0) ≤ q * S.Jd.card := by
    rw [Finset.sum_comm]
    calc ∑ j ∈ S.Jd, ∑ k, (if j ∈ S.tri k then S.selp q L k else 0)
        = ∑ j ∈ S.Jd, S.sig q L j := rfl
      _ ≤ ∑ j ∈ S.Jd, q := Finset.sum_le_sum fun j hj => sig_dem_le hS hq L hj
      _ = q * S.Jd.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have h3 : ∑ u, S.discp q pi L u ≤ ∑ u, (if u ∈ S.W.filter (· ∉ S.Jd) then q else 0) := by
    refine Finset.sum_le_sum fun u _ => ?_
    simp only [mem_filter]
    unfold discp
    split_ifs with ha hb
    · exact max_le hq (by linarith [sig_nonneg (S := S) hq L u])
    · exact absurd ⟨ha.2.1, ha.2.2⟩ hb
    · exact hq
    · exact le_rfl
  have h4 : ∑ u, (if u ∈ S.W.filter (· ∉ S.Jd) then q else 0)
      = q * (S.W.filter (· ∉ S.Jd)).card := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]; ring
  have h5 : S.Jd.card + (S.W.filter (· ∉ S.Jd)).card = S.W.card := by
    have := Finset.card_filter_add_card_filter_not (s := S.W) (fun u => u ∈ S.Jd)
    have h6 : S.W.filter (· ∈ S.Jd) = S.Jd := by
      ext u; simp only [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hS.JW h, h⟩⟩
    rw [h6] at this; exact this
  have h5' : (S.Jd.card : ℝ) + (S.W.filter (· ∉ S.Jd)).card = S.W.card := by exact_mod_cast h5
  have := h1.trans h2
  have := h3.trans (le_of_eq h4)
  nlinarith

lemma pe_nonneg (hS : S.Hyp) {q pi : ℝ} (hq : 0 ≤ q) (hpi0 : 0 ≤ pi) (hpiq : pi ≤ q)
    (hW : q * S.W.card ≤ 1) (L : Finset U) (e : Option (κ ⊕ U)) : 0 ≤ S.pe q pi L e := by
  rcases e with _ | k | u
  · have := tot_le hS hq hpi0 hpiq L
    show 0 ≤ 1 - (∑ k, S.selp q L k + ∑ u, S.discp q pi L u)
    linarith
  · exact selp_nonneg hq L k
  · exact discp_nonneg q pi L u

lemma pe_one (q pi : ℝ) (L : Finset U) : ∑ e, S.pe q pi L e = 1 := by
  have := S.pe_sum q pi L (fun _ => 1)
  simp only [mul_one] at this
  rw [this]; ring

/-- **Exact hazards.** -/
lemma haz (hS : S.Hyp) {q pi : ℝ} (hq : 0 ≤ q) {L : Finset U} (hex : S.Exact q pi L) {u : U}
    (huL : u ∈ L) (huW : u ∈ S.W) :
    ∑ e, S.pe q pi L e * (if u ∈ S.ks e then 1 else 0) = S.hz q pi u := by
  rw [pe_sum]
  have h1 : ∑ k, S.selp q L k * (if u ∈ S.ks (some (Sum.inl k)) then (1 : ℝ) else 0)
      = S.sig q L u := by
    unfold sig; refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : u ∈ S.tri k <;> simp [ks, h]
  have h2 : ∑ w, S.discp q pi L w * (if u ∈ S.ks (some (Sum.inr w)) then (1 : ℝ) else 0)
      = S.discp q pi L u := by
    simp only [ks, mem_singleton, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]; simp
  rw [h1, h2]
  simp only [ks, notMem_empty, if_false, mul_zero, zero_add]
  unfold hz
  by_cases hJ : u ∈ S.Jd
  · rw [if_pos hJ, sig_dem_eq hS q hJ huL (hex.1 u hJ huL)]
    unfold discp; rw [if_neg (fun h => h.2.2 hJ)]; ring
  · rw [if_neg hJ]
    unfold discp; rw [if_pos ⟨huL, huW, hJ⟩]
    have := hex.2 u huL huW hJ
    rw [max_eq_right (by linarith)]; ring

/-- **Joint hazards** come from the unique edge through two vertices. -/
lemma pair_le (hS : S.Hyp) {q pi : ℝ} (L : Finset U) {u w : U} (huw : u ≠ w) {k0 : κ}
    (hk0 : k0 ∈ S.Kc) (hu : u ∈ S.tri k0) (hw : w ∈ S.tri k0) :
    ∑ e, S.pe q pi L e * (if u ∈ S.ks e ∧ w ∈ S.ks e then 1 else 0) ≤ S.selp q L k0 := by
  rw [pe_sum]
  have h2 : ∑ v, S.discp q pi L v *
      (if u ∈ S.ks (some (Sum.inr v)) ∧ w ∈ S.ks (some (Sum.inr v)) then (1 : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun v _ => ?_
    simp only [ks, mem_singleton]
    rw [if_neg (fun h => huw (h.1.trans h.2.symm)), mul_zero]
  have h1 : ∑ k, S.selp q L k *
      (if u ∈ S.ks (some (Sum.inl k)) ∧ w ∈ S.ks (some (Sum.inl k)) then (1 : ℝ) else 0)
      = S.selp q L k0 := by
    rw [Finset.sum_eq_single k0]
    · simp [ks, hu, hw]
    · intro k _ hk
      by_cases h : S.selp q L k = 0
      · rw [h, zero_mul]
      · have hkK := (selp_ne h).1
        have hn : ¬ (u ∈ S.tri k ∧ w ∈ S.tri k) := by
          rintro ⟨h1, h2⟩
          exact hk (hS.lin k hkK k0 hk0 u w huw h1 h2 hu hw)
        simp [ks, hn]
    · intro h; exact absurd (mem_univ _) h
  rw [h1, h2]
  simp [ks]

lemma sig_le_q (hS : S.Hyp) {q pi : ℝ} (hq : 0 ≤ q) (hpiq : pi ≤ q) {L : Finset U}
    (hex : S.Exact q pi L) (v : U) : S.sig q L v ≤ q := by
  by_cases hJ : v ∈ S.Jd
  · exact sig_dem_le hS hq L hJ
  by_cases hLW : v ∈ L ∧ v ∈ S.W
  · exact (hex.2 v hLW.1 hLW.2 hJ).trans hpiq
  · refine le_trans (Finset.sum_nonpos fun k _ => ?_) hq
    split_ifs with hv
    · by_contra hpos
      push Not at hpos
      obtain ⟨hk, hsub⟩ := selp_ne (S := S) hpos.ne'
      exact hLW ⟨hsub hv, hS.triW k hk hv⟩
    · exact le_rfl

lemma ks_card (hS : S.Hyp) {q pi : ℝ} {L : Finset U} {e : Option (κ ⊕ U)}
    (he : S.pe q pi L e ≠ 0) : (S.ks e).card ≤ 3 := by
  rcases e with _ | k | u
  · simp [ks]
  · simp only [ks]
    exact (hS.card3 k (selp_ne (S := S) he).1).le
  · simp [ks]

/-- The template ratio of an edge through `v`. -/
lemma hz_prod (hS : S.Hyp) (q pi : ℝ) {v : U} {k : κ} (hk : k ∈ S.Kc) (hv : v ∈ S.tri k)
    {u w : U} (huw : u ≠ w) (hE : (S.tri k).erase v = {u, w}) :
    (1 - S.hz q pi u) * (1 - S.hz q pi w) =
      if v ∈ S.Jd then (1 - pi) ^ 2 else (1 - q) * (1 - pi) := by
  have hu : u ∈ (S.tri k).erase v := by rw [hE]; simp
  have hw : w ∈ (S.tri k).erase v := by rw [hE]; simp
  rw [mem_erase] at hu hw
  unfold hz
  by_cases hJ : v ∈ S.Jd
  · have hvd := hS.one_dem k hk v hv hJ
    have hu' : u ∉ S.Jd := fun h => hu.1 ((hS.one_dem k hk u hu.2 h).trans hvd.symm)
    have hw' : w ∉ S.Jd := fun h => hw.1 ((hS.one_dem k hk w hw.2 h).trans hvd.symm)
    rw [if_pos hJ, if_neg hu', if_neg hw']; ring
  · rw [if_neg hJ]
    have hd : S.dem k ∈ (S.tri k).erase v := by
      rw [mem_erase]
      exact ⟨fun h => hJ (h ▸ hS.dem_J k hk), hS.dem_mem k hk⟩
    rw [hE, mem_insert, mem_singleton] at hd
    rcases hd with hd | hd
    · have hu' : u ∈ S.Jd := hd ▸ hS.dem_J k hk
      have hw' : w ∉ S.Jd := fun h => huw ((hS.one_dem k hk w hw.2 h).trans hd).symm
      rw [if_pos hu', if_neg hw']
    · have hw' : w ∈ S.Jd := hd ▸ hS.dem_J k hk
      have hu' : u ∉ S.Jd := fun h => huw ((hS.one_dem k hk u hu.2 h).trans hd)
      rw [if_pos hw', if_neg hu']; ring

/-- Survival of one window edge in one step. -/
lemma item_bounds (hS : S.Hyp) {q pi : ℝ} (hq : 0 ≤ q) (hpi0 : 0 ≤ pi) (hpiq : pi ≤ q)
    (hW : q * S.W.card ≤ 1) {L : Finset U} (hex : S.Exact q pi L) {v : U} {k : κ}
    (hk : k ∈ S.its L v) :
    (if v ∈ S.Jd then (1 - pi) ^ 2 else (1 - q) * (1 - pi)) - q ^ 2 ≤
      ∑ e, S.pe q pi L e * (if Disjoint ((S.tri k).erase v) (S.ks e) then 1 else 0) ∧
    ∑ e, S.pe q pi L e * (if Disjoint ((S.tri k).erase v) (S.ks e) then 1 else 0) ≤
      (if v ∈ S.Jd then (1 - pi) ^ 2 else (1 - q) * (1 - pi)) + S.selp q L k := by
  rw [mem_its] at hk
  obtain ⟨hkK, hv, hsub⟩ := hk
  have hc : ((S.tri k).erase v).card = 2 := by
    rw [card_erase_of_mem hv, hS.card3 k hkK]
  obtain ⟨u, w, huw, hE⟩ := card_eq_two.mp hc
  have hu : u ∈ (S.tri k).erase v := by rw [hE]; simp
  have hw : w ∈ (S.tri k).erase v := by rw [hE]; simp
  have huL := hsub hu
  have hwL := hsub hw
  have huW := hS.triW k hkK (mem_of_mem_erase hu)
  have hwW := hS.triW k hkK (mem_of_mem_erase hw)
  have key : ∀ e, S.pe q pi L e * (if Disjoint ((S.tri k).erase v) (S.ks e) then (1 : ℝ) else 0)
      = S.pe q pi L e - S.pe q pi L e * (if u ∈ S.ks e then 1 else 0)
        - S.pe q pi L e * (if w ∈ S.ks e then 1 else 0)
        + S.pe q pi L e * (if u ∈ S.ks e ∧ w ∈ S.ks e then 1 else 0) := by
    intro e
    have hd : Disjoint ((S.tri k).erase v) (S.ks e) ↔ (u ∉ S.ks e ∧ w ∉ S.ks e) := by
      rw [hE, disjoint_insert_left, disjoint_singleton_left]
    by_cases h1 : u ∈ S.ks e <;> by_cases h2 : w ∈ S.ks e <;> simp [hd, h1, h2]
  simp_rw [key]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, pe_one,
    haz hS hq hex huL huW, haz hS hq hex hwL hwW]
  have hπ0 : 0 ≤ ∑ e, S.pe q pi L e * (if u ∈ S.ks e ∧ w ∈ S.ks e then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun e _ => mul_nonneg (pe_nonneg hS hq hpi0 hpiq hW L e)
      (by split_ifs <;> norm_num)
  have hπ1 := pair_le hS (q := q) (pi := pi) L huw hkK (mem_of_mem_erase hu) (mem_of_mem_erase hw)
  have hprod := hz_prod hS q pi hkK hv huw hE
  have hzu : 0 ≤ S.hz q pi u ∧ S.hz q pi u ≤ q := by
    unfold hz; split_ifs <;> constructor <;> linarith
  have hzw : 0 ≤ S.hz q pi w ∧ S.hz q pi w ≤ q := by
    unfold hz; split_ifs <;> constructor <;> linarith
  rw [← hprod]
  have h3 : S.hz q pi u * S.hz q pi w ≤ q ^ 2 := by
    rw [sq]; exact mul_le_mul hzu.2 hzw.2 hzw.1 hq
  have h4 : 0 ≤ S.hz q pi u * S.hz q pi w := mul_nonneg hzu.1 hzw.1
  constructor <;> nlinarith

/-- **Drift of a window.** -/
lemma drift (hS : S.Hyp) {q pi : ℝ} (hq : 0 ≤ q) (hpi0 : 0 ≤ pi) (hpiq : pi ≤ q)
    (hW : q * S.W.card ≤ 1) {L : Finset U} (hex : S.Exact q pi L) (v : U) :
    ((if v ∈ S.Jd then (1 - pi) ^ 2 else (1 - q) * (1 - pi)) - q ^ 2) * (S.its L v).card ≤
      ∑ e, S.pe q pi L e * (S.its (L \ S.ks e) v).card ∧
    ∑ e, S.pe q pi L e * (S.its (L \ S.ks e) v).card ≤
      (if v ∈ S.Jd then (1 - pi) ^ 2 else (1 - q) * (1 - pi)) * (S.its L v).card + q := by
  set Δ := (if v ∈ S.Jd then (1 - pi) ^ 2 else (1 - q) * (1 - pi)) with hΔ
  have hswap : ∑ e, S.pe q pi L e * ((S.its (L \ S.ks e) v).card : ℝ)
      = ∑ k ∈ S.its L v, ∑ e, S.pe q pi L e *
          (if Disjoint ((S.tri k).erase v) (S.ks e) then 1 else 0) := by
    have : ∀ e, ((S.its (L \ S.ks e) v).card : ℝ) = ∑ k ∈ S.its L v,
        (if Disjoint ((S.tri k).erase v) (S.ks e) then (1 : ℝ) else 0) := by
      intro e
      rw [its_sdiff, card_filter]; push_cast; rfl
    simp_rw [this, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hswap]
  constructor
  · calc (Δ - q ^ 2) * (S.its L v).card = ∑ k ∈ S.its L v, (Δ - q ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun k hk => (item_bounds hS hq hpi0 hpiq hW hex hk).1
  · have h1 : ∑ k ∈ S.its L v, S.selp q L k ≤ S.sig q L v := by
      unfold sig
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => selp_nonneg hq L k
      intro k hk
      rw [mem_filter]; exact ⟨mem_univ _, (mem_its.mp hk).2.1⟩
    have h2 := sig_le_q hS hq hpiq hex v
    calc ∑ k ∈ S.its L v, ∑ e, S.pe q pi L e *
          (if Disjoint ((S.tri k).erase v) (S.ks e) then 1 else 0)
        ≤ ∑ k ∈ S.its L v, (Δ + S.selp q L k) :=
          Finset.sum_le_sum fun k hk => (item_bounds hS hq hpi0 hpiq hW hex hk).2
      _ = Δ * (S.its L v).card + ∑ k ∈ S.its L v, S.selp q L k := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := by linarith

/-- **A step destroys at most 3 window edges.** -/
lemma loss (hS : S.Hyp) {q pi : ℝ} {L : Finset U} {e : Option (κ ⊕ U)}
    (he : S.pe q pi L e ≠ 0) (v : U) :
    ((S.its (L \ S.ks e) v).card : ℝ) ≤ (S.its L v).card ∧
      ((S.its L v).card : ℝ) - (S.its (L \ S.ks e) v).card ≤ 3 := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not (s := S.its L v)
    (fun k => Disjoint ((S.tri k).erase v) (S.ks e))
  rw [← its_sdiff] at hsplit
  set F := (S.its L v).filter fun k => ¬ Disjoint ((S.tri k).erase v) (S.ks e) with hF
  have hFsub : F ⊆ (S.ks e).biUnion fun u =>
      (S.its L v).filter fun k => u ∈ S.tri k ∧ u ≠ v := by
    intro k hk
    rw [hF, mem_filter] at hk
    obtain ⟨hk1, hk2⟩ := hk
    rw [not_disjoint_iff] at hk2
    obtain ⟨u, hu1, hu2⟩ := hk2
    rw [mem_biUnion]
    rw [mem_erase] at hu1
    exact ⟨u, hu2, mem_filter.mpr ⟨hk1, hu1.2, hu1.1⟩⟩
  have hin : ∀ u ∈ S.ks e, ((S.its L v).filter fun k => u ∈ S.tri k ∧ u ≠ v).card ≤ 1 := by
    intro u _
    rw [card_le_one]
    intro k1 h1 k2 h2
    rw [mem_filter, mem_its] at h1 h2
    exact hS.lin k1 h1.1.1 k2 h2.1.1 u v h1.2.2 h1.2.1 h1.1.2.1 h2.2.1 h2.1.2.1
  have hFc : F.card ≤ 3 := by
    refine (card_le_card hFsub).trans (card_biUnion_le.trans ?_)
    refine (Finset.sum_le_sum hin).trans ?_
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    exact ks_card hS he
  have hFc' : (F.card : ℝ) ≤ 3 := by exact_mod_cast hFc
  have hs' : ((S.its (L \ S.ks e) v).card : ℝ) + F.card = (S.its L v).card := by
    exact_mod_cast hsplit
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) F.card]

end NSys

/-! ## The chain -/

/-- The state: clock, live vertices, selected candidates. -/
abbrev St (U κ : Type*) (T : ℕ) := Fin (T + 1) × Finset U × Finset κ

/-- Selected candidates after an event. -/
def addS {U κ : Type*} [DecidableEq κ] : Option (κ ⊕ U) → Finset κ → Finset κ
  | some (Sum.inl k), A => insert k A
  | _, A => A

/-- The `η` of the compensator. -/
noncomputable def ηc : ℝ := 1 / 100000

namespace NSys

variable {U κ : Type*} [Fintype U] [DecidableEq U] [Fintype κ] [DecidableEq κ]
variable (S : NSys U κ)

/-- One step. -/
def nx (T : ℕ) (x : St U κ T) (e : Option (κ ⊕ U)) : St U κ T :=
  (⟨min (x.1.val + 1) T, by omega⟩, x.2.1 \ S.ks e, addS e x.2.2)

/-- The kernel of the nibble. -/
noncomputable def nibK (q : ℝ) (T : ℕ) : St U κ T → St U κ T → ℝ :=
  T9Eq.evK (fun x => S.pe q (pp q x.1.val) x.2.1) (S.nx T)

/-- The invariant: the selected candidates form a matching avoiding the live vertices, and
every dead demand is matched. -/
def Inv (T : ℕ) (x : St U κ T) : Prop :=
  x.2.2 ⊆ S.Kc ∧ (∀ k ∈ x.2.2, Disjoint (S.tri k) x.2.1) ∧
    (∀ k ∈ x.2.2, ∀ k' ∈ x.2.2, k ≠ k' → Disjoint (S.tri k) (S.tri k')) ∧
    (∀ j ∈ S.Jd, j ∉ x.2.1 → ∃ k ∈ x.2.2, S.dem k = j)

/-- The scale of a window: `M` for a demand, `3M/4` for a resource. -/
noncomputable def Cv (M : ℝ) (v : U) : ℝ := if v ∈ S.Jd then M else 3 / 4 * M

/-- The windows: `B_v ≤ 1.061 C f` for all `v ∈ W`, `A_j ≥ .939 C f` for the demands. -/
def Good (q M : ℝ) (T : ℕ) (x : St U κ T) : Prop :=
  ∀ v ∈ S.W, ((S.its x.2.1 v).card : ℝ) ≤ 1061 / 1000 * S.Cv M v * fv q (decide (v ∈ S.Jd)) x.1.val ∧
    (v ∈ S.Jd → 939 / 1000 * S.Cv M v * fv q (decide (v ∈ S.Jd)) x.1.val ≤ (S.its x.2.1 v).card)

/-- The observables: upper tails for every `v ∈ W`, lower tails for the demands. -/
def Obs : Finset (U × Bool) := S.W ×ˢ {true} ∪ S.Jd ×ˢ {false}

/-- The compensated normalised window. -/
noncomputable def Zo (q M : ℝ) (T : ℕ) (o : U × Bool) (x : St U κ T) : ℝ :=
  (if o.2 then 1 else -1) *
      (((S.its x.2.1 o.1).card : ℝ) / fv q (decide (o.1 ∈ S.Jd)) x.1.val - S.Cv M o.1)
    - ηc * q * S.Cv M o.1 * x.1.val

variable {S}

lemma nibK_sum (q : ℝ) (T : ℕ) (x : St U κ T) (g : St U κ T → ℝ) :
    ∑ y, S.nibK q T x y * g y = ∑ e, S.pe q (pp q x.1.val) x.2.1 e * g (S.nx T x e) :=
  T9Eq.evK_sum _ _ x g

lemma nibK_pos {q : ℝ} {T : ℕ} {x y : St U κ T} (h : 0 < S.nibK q T x y) :
    ∃ e, S.pe q (pp q x.1.val) x.2.1 e ≠ 0 ∧ S.nx T x e = y :=
  T9Eq.evK_pos _ _ x y h

lemma nibK_kernel (hS : S.Hyp) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hW : q * S.W.card ≤ 1)
    (T : ℕ) : IsKernel (S.nibK q T) := by
  constructor
  · intro x y
    exact T9Eq.evK_nonneg _ _ x y fun e =>
      pe_nonneg hS hq0.le (pp_nonneg hq0.le hq1 _) (pp_le hq0.le hq1 _) hW _ e
  · intro x
    have := nibK_sum (S := S) q T x (fun _ => 1)
    simp only [mul_one] at this
    rw [this, pe_one]

lemma nx_clock {T : ℕ} {x : St U κ T} (hx : x.1.val < T) (e : Option (κ ⊕ U)) :
    (S.nx T x e).1.val = x.1.val + 1 := by
  simp only [nx]; omega

lemma inv_step (hS : S.Hyp) {T : ℕ} {q pi : ℝ} {x : St U κ T} (hx : S.Inv T x)
    {e : Option (κ ⊕ U)} (he : S.pe q pi x.2.1 e ≠ 0) : S.Inv T (S.nx T x e) := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  rcases e with _ | k | u
  · simp only [Inv, nx, ks, addS, sdiff_empty]
    exact ⟨h1, h2, h3, h4⟩
  · obtain ⟨hk, hkL⟩ := selp_ne (S := S) he
    simp only [Inv, nx, ks, addS]
    refine ⟨insert_subset hk h1, ?_, ?_, ?_⟩
    · intro k' hk'
      rcases mem_insert.mp hk' with rfl | hk'
      · exact disjoint_sdiff
      · exact (h2 k' hk').mono_right sdiff_subset
    · intro k1 hk1 k2 hk2 hne
      rcases mem_insert.mp hk1 with e1 | e1 <;> rcases mem_insert.mp hk2 with e2 | e2
      · exact absurd (e1.trans e2.symm) hne
      · rw [e1]; exact ((h2 k2 e2).symm).mono_left hkL
      · rw [e2]; exact ((h2 k1 e1).symm.mono_left hkL).symm
      · exact h3 k1 e1 k2 e2 hne
    · intro j hj hjL
      rw [mem_sdiff, not_and, not_not] at hjL
      by_cases hL : j ∈ x.2.1
      · exact ⟨k, mem_insert_self _ _, (hS.one_dem k hk j (hjL hL) hj).symm⟩
      · obtain ⟨k', hk', hd⟩ := h4 j hj hL
        exact ⟨k', mem_insert_of_mem hk', hd⟩
  · obtain ⟨huL, huW, huJ⟩ := discp_ne (S := S) he
    simp only [Inv, nx, ks, addS]
    refine ⟨h1, fun k hk => (h2 k hk).mono_right sdiff_subset, h3, ?_⟩
    intro j hj hjL
    rw [mem_sdiff, not_and, not_not, mem_singleton] at hjL
    by_cases hL : j ∈ x.2.1
    · exact absurd (hjL hL ▸ hj) huJ
    · exact h4 j hj hL

lemma inv_K (hS : S.Hyp) {q : ℝ} {T : ℕ} (x y : St U κ T) (hx : S.Inv T x)
    (h : 0 < S.nibK q T x y) : S.Inv T y := by
  obtain ⟨e, he, rfl⟩ := nibK_pos h
  exact inv_step hS hx he

lemma Cv_pos {M : ℝ} (hM : 0 < M) (v : U) : 0 < S.Cv M v := by
  unfold Cv; split_ifs <;> positivity

lemma Cv_le {M : ℝ} (hM : 0 < M) (v : U) : S.Cv M v ≤ M := by
  unfold Cv; split_ifs <;> linarith

lemma Cv_ge {M : ℝ} (hM : 0 < M) (v : U) : 3 / 4 * M ≤ S.Cv M v := by
  unfold Cv; split_ifs <;> linarith

/-- Good states have exact hazards. -/
lemma good_exact (hS : S.Hyp) {q M : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 < M) {T : ℕ}
    {x : St U κ T} (hG : S.Good q M T x) : S.Exact q (pp q x.1.val) x.2.1 := by
  set i := x.1.val
  set L := x.2.1
  have hs := ss_pos hq1 i
  have hr := rr_pos hq1 i
  have hdem : ∀ j ∈ S.Jd, 939 / 1000 * M * ss q i ^ 2 ≤ (S.its L j).card := by
    intro j hj
    have := (hG j (hS.JW hj)).2 hj
    simpa [Cv, fv, hj] using this
  refine ⟨fun j hj _ => ?_, fun u huL huW huJ => ?_⟩
  · have := hdem j hj
    have : (0 : ℝ) < (S.its L j).card := lt_of_lt_of_le (by positivity) this
    exact_mod_cast this
  · set c := q / (939 / 1000 * M * ss q i ^ 2) with hc
    have hc0 : 0 ≤ c := by positivity
    have h1 : S.sig q L u ≤ ∑ k, if k ∈ S.its L u then c else 0 := by
      unfold sig
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hk : u ∈ S.tri k
      · rw [if_pos hk]
        by_cases h0 : S.selp q L k = 0
        · rw [h0]; split_ifs <;> linarith
        · obtain ⟨hkK, hkL⟩ := selp_ne (S := S) h0
          have hits : k ∈ S.its L u := mem_its.mpr ⟨hkK, hk, (erase_subset _ _).trans hkL⟩
          rw [if_pos hits]
          unfold selp
          rw [if_pos ⟨hkK, hkL⟩]
          have hd := hdem (S.dem k) (hS.dem_J k hkK)
          exact div_le_div_of_nonneg_left hq0.le (by positivity) hd
      · rw [if_neg hk]; split_ifs <;> linarith
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : ((S.its L u).card : ℝ) ≤ 1061 / 1000 * (3 / 4 * M) * (rr q i * ss q i) := by
      have := (hG u huW).1
      simpa [Cv, fv, huJ] using this
    have h3 : ((S.its L u).card : ℝ) * c ≤ 1061 / 1000 * (3 / 4 * M) * (rr q i * ss q i) * c :=
      mul_le_mul_of_nonneg_right h2 hc0
    have h4 : 1061 / 1000 * (3 / 4 * M) * (rr q i * ss q i) * c = 3183 / 3756 * (q * rr q i / ss q i) := by
      rw [hc]; field_simp; ring
    have h5 : 0 ≤ q * rr q i / ss q i := by positivity
    have h6 : pp q i = 17 / 20 * (q * rr q i / ss q i) := by unfold pp; ring
    rw [h6]
    nlinarith

lemma nx_live {T : ℕ} (x : St U κ T) (e : Option (κ ⊕ U)) :
    (S.nx T x e).2.1 = x.2.1 \ S.ks e := rfl

lemma ηc_pos : (0 : ℝ) < ηc := by unfold ηc; norm_num

lemma ηc_le : ηc ≤ (1 : ℝ) / 1000 := by unfold ηc; norm_num

set_option maxHeartbeats 1600000 in
/-- **One step of an observable** at a good state before the horizon. -/
lemma obs_step (hS : S.Hyp) {q M : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 1000)
    (hW : q * S.W.card ≤ 1) (hM : 0 < M) (hMq : M * q ≤ 1 / 100)
    (hMη : 1 ≤ ηc * (3 / 4 * M) * (249 / 10000 * (171 / 1000))) (hqη : 2 * q ≤ ηc)
    {x : St U κ (TT q)} (hG : S.Good q M (TT q) x) (hxT : x.1.val < TT q)
    {o : U × Bool} (ho : o ∈ S.Obs) :
    ∑ y, S.nibK q (TT q) x y * (S.Zo q M (TT q) o y - S.Zo q M (TT q) o x) ≤ 0 ∧
    ∑ y, S.nibK q (TT q) x y * (S.Zo q M (TT q) o y - S.Zo q M (TT q) o x) ^ 2 ≤
      4 * S.Cv M o.1 * (1 / fv q (decide (o.1 ∈ S.Jd)) (x.1.val + 1)
        - 1 / fv q (decide (o.1 ∈ S.Jd)) x.1.val) ∧
    ∀ y, 0 < S.nibK q (TT q) x y →
      S.Zo q M (TT q) o y - S.Zo q M (TT q) o x ≤ 3 / fv q (decide (o.1 ∈ S.Jd)) (x.1.val + 1) := by
  have hq1' : q < 1 := by linarith
  have hvW : o.1 ∈ S.W := by
    rcases mem_union.mp ho with h | h <;> rw [mem_product] at h
    · exact h.1
    · exact hS.JW h.1
  have hpi0 := pp_nonneg hq0.le hq1' x.1.val
  have hpiq := pp_le hq0.le hq1' x.1.val
  have hex := good_exact hS hq0 hq1' hM hG
  have hZ : ∀ e, S.Zo q M (TT q) o (S.nx (TT q) x e) - S.Zo q M (TT q) o x
      = (if o.2 then 1 else -1) * (((S.its (x.2.1 \ S.ks e) o.1).card : ℝ)
          / fv q (decide (o.1 ∈ S.Jd)) (x.1.val + 1)
          - ((S.its x.2.1 o.1).card : ℝ) / fv q (decide (o.1 ∈ S.Jd)) x.1.val)
        - ηc * q * S.Cv M o.1 := by
    intro e
    unfold Zo
    rw [nx_clock hxT, nx_live]
    push_cast; ring
  have hΔ : Δv q (decide (o.1 ∈ S.Jd)) x.1.val =
      if o.1 ∈ S.Jd then (1 - pp q x.1.val) ^ 2 else (1 - q) * (1 - pp q x.1.val) := by
    by_cases h : o.1 ∈ S.Jd <;> simp [Δv, h]
  obtain ⟨hD1, hD2⟩ := drift hS hq0.le hpi0 hpiq hW hex o.1
  rw [← hΔ] at hD1 hD2
  have hfT := fv_TT_ge hq0 hq1 (decide (o.1 ∈ S.Jd))
  have hf'T : fv q (decide (o.1 ∈ S.Jd)) (TT q) ≤ fv q (decide (o.1 ∈ S.Jd)) (x.1.val + 1) :=
    fv_anti hq0.le hq1' _ (by omega)
  have hCv := Cv_ge (S := S) hM o.1
  have hηC : 1 ≤ ηc * S.Cv M o.1 * fv q (decide (o.1 ∈ S.Jd)) (x.1.val + 1) := by
    have h1 : ηc * (3 / 4 * M) ≤ ηc * S.Cv M o.1 := mul_le_mul_of_nonneg_left hCv ηc_pos.le
    have h2 : (249 / 10000 * (171 / 1000) : ℝ) ≤ fv q (decide (o.1 ∈ S.Jd)) (x.1.val + 1) :=
      hfT.trans hf'T
    have := mul_le_mul h1 h2 (by norm_num) (mul_nonneg ηc_pos.le (by linarith))
    linarith
  have hCq : S.Cv M o.1 * q ≤ 1 / 100 := by
    have := mul_le_mul_of_nonneg_right (Cv_le (S := S) hM o.1) hq0.le
    linarith
  have hsg : (if o.2 then (1 : ℝ) else -1) = 1 ∨ (if o.2 then (1 : ℝ) else -1) = -1 := by
    cases o.2 <;> simp
  obtain ⟨m1, m2, m3⟩ := obs_moments (S.pe q (pp q x.1.val) x.2.1)
    (pe_nonneg hS hq0.le hpi0 hpiq hW x.2.1) (pe_one q _ x.2.1)
    ((S.its x.2.1 o.1).card : ℝ) (fun e => ((S.its (x.2.1 \ S.ks e) o.1).card : ℝ))
    (fv q (decide (o.1 ∈ S.Jd)) x.1.val) (fv q (decide (o.1 ∈ S.Jd)) (x.1.val + 1))
    (Δv q (decide (o.1 ∈ S.Jd)) x.1.val) (S.Cv M o.1) q ηc (if o.2 then 1 else -1)
    (fv_pos hq1' _ _) (fv_le_one hq0.le hq1' _ _) (fv_succ hq1' _ _) (Nat.cast_nonneg _)
    (hG o.1 hvW).1 (fun e he => loss hS he o.1) hD1 hD2 hq0 hq1
    (Δv_bounds hq0 hq1' _ hxT).1 (Δv_bounds hq0 hq1' _ hxT).2 (Cv_pos hM o.1) hCq ηc_pos ηc_le
    hηC hqη hsg
  refine ⟨?_, ?_, ?_⟩
  · rw [nibK_sum]; simp_rw [hZ]; exact m1
  · rw [nibK_sum]; simp_rw [hZ]; exact m2
  · intro y hy
    obtain ⟨e, he, rfl⟩ := nibK_pos hy
    rw [hZ]; exact m3 e he

/-- The initial state: clock 0, everything live, nothing selected. -/
def x0 (T : ℕ) : St U κ T := (⟨0, by omega⟩, univ, ∅)

set_option maxHeartbeats 1600000 in
/-- **The nibble reaches the horizon with good windows** (abstract numerical hypotheses). -/
theorem nib_core (hS : S.Hyp) {q M : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 1000)
    (hW : q * S.W.card ≤ 1) (hM : 0 < M) (hMq : M * q ≤ 1 / 100)
    (hMη : 1 ≤ ηc * (3 / 4 * M) * (249 / 10000 * (171 / 1000))) (hqη : 2 * q ≤ ηc)
    (hexp : 2 * (S.W.card : ℝ) *
      Real.exp (-(11 / 25000 * (3 / 4 * M) * (249 / 10000 * (171 / 1000)))) < 1)
    (hdegJ : ∀ j ∈ S.Jd, ((S.its univ j).card : ℝ) = M)
    (hdegR : ∀ u ∈ S.W, u ∉ S.Jd → ((S.its univ u).card : ℝ) ≤ 3 / 4 * M) :
    ∃ y : St U κ (TT q), S.Inv (TT q) y ∧ S.Good q M (TT q) y ∧ y.1.val = TT q := by
  classical
  have hq1' : q < 1 := by linarith
  set T := TT q with hT
  set fT : U × Bool → ℝ := fun o => fv q (decide (o.1 ∈ S.Jd)) T with hfT
  have hfT0 : ∀ o, 0 < fT o := fun o => fv_pos hq1' _ _
  have hθ0 : ∀ o, (0 : ℝ) ≤ 7 / 500 * fT o := fun o => by have := hfT0 o; positivity
  have hqT := qTT_le hq0 hq1'
  refine FreedmanT.exists_good_T (nibK_kernel hS hq0 hq1' hW T) (S.Inv T) (S.Good q M T)
    (fun x => x.1.val) T S.Obs (S.Zo q M T) (fun o => 7 / 500 * fT o)
    (fun o => 3 / 50 * S.Cv M o.1) (fun _ => 21 / 500)
    (fun o k => 4 * S.Cv M o.1 * (1 / fv q (decide (o.1 ∈ S.Jd)) (k + 1)
      - 1 / fv q (decide (o.1 ∈ S.Jd)) k))
    (fun x y hx h => inv_K hS x y hx h) ?_ (fun o _ => hθ0 o) ?_ (fun _ _ => by norm_num)
    (fun _ _ => by norm_num) (fun o ho x _ hG hx => (obs_step hS hq0 hq1 hW hM hMq hMη hqη hG hx ho).1)
    (fun o ho x _ hG hx => (obs_step hS hq0 hq1 hW hM hMq hMη hqη hG hx ho).2.1) ?_ ?_
    (x0 T) ?_ (by simp [x0]) ?_
  · -- the clock moves
    intro x y _ _ hx h
    obtain ⟨e, _, rfl⟩ := nibK_pos h
    exact nx_clock hx e
  · -- variances are nonnegative
    intro o _ k
    have h1 := fv_pos hq1' (decide (o.1 ∈ S.Jd)) (k + 1)
    have h2 := fv_anti hq0.le hq1' (decide (o.1 ∈ S.Jd)) (Nat.le_succ k)
    have h3 : 1 / fv q (decide (o.1 ∈ S.Jd)) k ≤ 1 / fv q (decide (o.1 ∈ S.Jd)) (k + 1) :=
      one_div_le_one_div_of_le h1 h2
    have := Cv_pos (S := S) hM o.1
    nlinarith
  · -- the increment bound
    intro o ho x y _ hG hx h
    have h1 := (obs_step hS hq0 hq1 hW hM hMq hMη hqη hG hx ho).2.2 y h
    have hf' := fv_pos hq1' (decide (o.1 ∈ S.Jd)) (x.1.val + 1)
    have hf'T : fT o ≤ fv q (decide (o.1 ∈ S.Jd)) (x.1.val + 1) :=
      fv_anti hq0.le hq1' _ (by omega)
    calc 7 / 500 * fT o * (S.Zo q M T o y - S.Zo q M T o x)
        ≤ 7 / 500 * fT o * (3 / fv q (decide (o.1 ∈ S.Jd)) (x.1.val + 1)) :=
          mul_le_mul_of_nonneg_left h1 (hθ0 o)
      _ = 21 / 500 * (fT o / fv q (decide (o.1 ∈ S.Jd)) (x.1.val + 1)) := by ring
      _ ≤ 21 / 500 * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact (div_le_one hf').mpr hf'T
      _ = 21 / 500 := by ring
  · -- a bad state is witnessed
    intro y _ hbad
    simp only [Good, not_forall, not_and, not_le, exists_prop] at hbad
    obtain ⟨v, hvW, hv⟩ := hbad
    have hf := fv_pos hq1' (decide (v ∈ S.Jd)) y.1.val
    have hC := Cv_pos (S := S) hM v
    have hyT : (y.1.val : ℝ) ≤ T := by exact_mod_cast Nat.lt_succ_iff.mp y.1.isLt
    have hcl : ηc * q * S.Cv M v * y.1.val ≤ S.Cv M v / 2500 := by
      have h1 : q * y.1.val ≤ 40 := le_trans (mul_le_mul_of_nonneg_left hyT hq0.le) hqT
      have h2 : ηc * q * S.Cv M v * y.1.val = ηc * S.Cv M v * (q * y.1.val) := by ring
      rw [h2]
      have h3 : ηc * S.Cv M v * (q * y.1.val) ≤ ηc * S.Cv M v * 40 :=
        mul_le_mul_of_nonneg_left h1 (by have := ηc_pos; positivity)
      unfold ηc at h3 ⊢; linarith
    by_cases hA : ((S.its y.2.1 v).card : ℝ) ≤ 1061 / 1000 * S.Cv M v * fv q (decide (v ∈ S.Jd)) y.1.val
    · obtain ⟨hvJ, hlt⟩ := hv hA
      refine ⟨(v, false), mem_union_right _ (mem_product.mpr ⟨hvJ, mem_singleton_self _⟩), ?_⟩
      have h1 : ((S.its y.2.1 v).card : ℝ) / fv q (decide (v ∈ S.Jd)) y.1.val < 939 / 1000 * S.Cv M v := by
        rw [div_lt_iff₀ hf]; linarith
      simp only [Zo, Bool.false_eq_true, if_false]
      linarith
    · push Not at hA
      refine ⟨(v, true), mem_union_left _ (mem_product.mpr ⟨hvW, mem_singleton_self _⟩), ?_⟩
      have h1 : 1061 / 1000 * S.Cv M v < ((S.its y.2.1 v).card : ℝ) / fv q (decide (v ∈ S.Jd)) y.1.val := by
        rw [lt_div_iff₀ hf]; linarith
      simp only [Zo, if_true]
      linarith
  · -- the initial state
    refine ⟨empty_subset _, by simp [x0], by simp [x0], fun j _ h => absurd (mem_univ j) h⟩
  · -- the union bound
    set Eb : ℝ := 11 / 25000 * (3 / 4 * M) * (249 / 10000 * (171 / 1000)) with hEb
    have hterm : ∀ o ∈ S.Obs, Real.exp (-(7 / 500 * fT o) * (3 / 50 * S.Cv M o.1 - S.Zo q M T o (x0 T))
        + Freedman.bk (21 / 500) * (7 / 500 * fT o) ^ 2 *
          ∑ k ∈ Finset.Ico (x0 T : St U κ T).1.val T, 4 * S.Cv M o.1 *
            (1 / fv q (decide (o.1 ∈ S.Jd)) (k + 1) - 1 / fv q (decide (o.1 ∈ S.Jd)) k))
        ≤ Real.exp (-Eb) := by
      intro o ho
      apply Real.exp_le_exp.mpr
      have hvW : o.1 ∈ S.W := by
        rcases mem_union.mp ho with h | h <;> rw [mem_product] at h
        · exact h.1
        · exact hS.JW h.1
      have hC := Cv_pos (S := S) hM o.1
      have hCge := Cv_ge (S := S) hM o.1
      have hf := hfT0 o
      have hfge : (249 / 10000 * (171 / 1000) : ℝ) ≤ fT o := fv_TT_ge hq0 hq1 _
      -- the initial value
      have hZ0 : S.Zo q M T o (x0 T) ≤ 0 := by
        simp only [Zo, x0, fv_zero, div_one, Nat.cast_zero, mul_zero, sub_zero]
        by_cases hJ : o.1 ∈ S.Jd
        · have h1 := hdegJ o.1 hJ
          have h2 : S.Cv M o.1 = M := by simp [Cv, hJ]
          rw [h1, h2, sub_self, mul_zero]
        · have h1 := hdegR o.1 hvW hJ
          have h2 : S.Cv M o.1 = 3 / 4 * M := by simp [Cv, hJ]
          have ho2 : o.2 = true := by
            rcases mem_union.mp ho with h | h <;> rw [mem_product] at h
            · exact mem_singleton.mp h.2
            · exact absurd h.1 hJ
          rw [ho2, h2]; simp only [if_true, one_mul]; linarith
      -- the variance sum telescopes
      have hsum : ∑ k ∈ Finset.Ico (x0 T : St U κ T).1.val T, 4 * S.Cv M o.1 *
          (1 / fv q (decide (o.1 ∈ S.Jd)) (k + 1) - 1 / fv q (decide (o.1 ∈ S.Jd)) k)
          ≤ 4 * S.Cv M o.1 / fT o := by
        have h0 : (x0 T : St U κ T).1.val = 0 := rfl
        rw [h0, ← Finset.range_eq_Ico]
        have : ∀ k, 4 * S.Cv M o.1 * (1 / fv q (decide (o.1 ∈ S.Jd)) (k + 1)
            - 1 / fv q (decide (o.1 ∈ S.Jd)) k)
            = 4 * S.Cv M o.1 / fv q (decide (o.1 ∈ S.Jd)) (k + 1)
              - 4 * S.Cv M o.1 / fv q (decide (o.1 ∈ S.Jd)) k := by intro k; ring
        simp_rw [this]
        rw [Finset.sum_range_sub (fun k => 4 * S.Cv M o.1 / fv q (decide (o.1 ∈ S.Jd)) k)]
        rw [fv_zero]
        have : 0 ≤ 4 * S.Cv M o.1 / 1 := by positivity
        simp only [hfT]
        linarith
      have hbk : Freedman.bk (21 / 500) = 1 / 2 + 2 * (21 / 500) / 9 := rfl
      have hθ2 : 0 ≤ Freedman.bk (21 / 500) * (7 / 500 * fT o) ^ 2 := by rw [hbk]; positivity
      have h1 : -(7 / 500 * fT o) * (3 / 50 * S.Cv M o.1 - S.Zo q M T o (x0 T))
          ≤ -(7 / 500 * fT o) * (3 / 50 * S.Cv M o.1) := by
        have := hθ0 o; nlinarith
      have h2 := mul_le_mul_of_nonneg_left hsum hθ2
      have h3 : Freedman.bk (21 / 500) * (7 / 500 * fT o) ^ 2 * (4 * S.Cv M o.1 / fT o)
          = Freedman.bk (21 / 500) * (7 / 500) ^ 2 * 4 * (S.Cv M o.1 * fT o) := by
        field_simp
      have h4 : -(7 / 500 * fT o) * (3 / 50 * S.Cv M o.1)
          + Freedman.bk (21 / 500) * (7 / 500) ^ 2 * 4 * (S.Cv M o.1 * fT o)
          ≤ -(11 / 25000) * (S.Cv M o.1 * fT o) := by
        rw [hbk]; nlinarith [mul_pos hC hf]
      have h5 : 11 / 25000 * (3 / 4 * M) * (249 / 10000 * (171 / 1000)) ≤
          11 / 25000 * (S.Cv M o.1 * fT o) := by
        have := mul_le_mul hCge hfge (by norm_num) hC.le
        nlinarith
      rw [h3] at h2
      linarith
    have hcard : (S.Obs.card : ℝ) ≤ 2 * S.W.card := by
      have h1 : S.Obs.card ≤ S.W.card + S.Jd.card := by
        refine (card_union_le _ _).trans ?_
        simp [card_product]
      have h2 : S.Jd.card ≤ S.W.card := card_le_card hS.JW
      have : S.Obs.card ≤ 2 * S.W.card := by omega
      exact_mod_cast this
    calc ∑ o ∈ S.Obs, _ ≤ ∑ o ∈ S.Obs, Real.exp (-Eb) := Finset.sum_le_sum hterm
      _ = S.Obs.card * Real.exp (-Eb) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * S.W.card * Real.exp (-Eb) :=
          mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
      _ < 1 := hexp

/-- `64 e^{-5} < 1`. -/
lemma exp5 : 64 * Real.exp (-5) < 1 := by
  have h1 : Real.exp 5 = Real.exp 1 ^ 5 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h2 := Real.exp_one_gt_d9
  have h3 : (2.7 : ℝ) ^ 5 < Real.exp 1 ^ 5 := pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
  have h4 : Real.exp (-5) * Real.exp 5 = 1 := by rw [← Real.exp_add]; simp
  have h5 := Real.exp_pos (-5)
  nlinarith

set_option maxHeartbeats 1600000 in
/-- **The nibble.**  With `x = ln D ≥ 66`, demand degrees exactly `M`,
resource degrees `≤ 3M/4`, `435 x³ ≤ M ≤ 4D` and `|W| ≤ 32 D²`, there are a live set `L`, a
partial matching `Sel` covering the dead demands and avoiding `L`, and bounds `A, B` with
`8 B ≤ A`, every live demand window `≥ A` and every resource window `≤ B`. -/
theorem nib_partial (hS : S.Hyp) (D x M : ℝ) (hD : 0 < D) (hx : x = Real.log D)
    (hx66 : 66 ≤ x) (hM1 : 435 * x ^ 3 ≤ M) (hM2 : M ≤ 4 * D)
    (hWc : (S.W.card : ℝ) ≤ 32 * D ^ 2)
    (hdegJ : ∀ j ∈ S.Jd, ((S.its univ j).card : ℝ) = M)
    (hdegR : ∀ u ∈ S.W, u ∉ S.Jd → ((S.its univ u).card : ℝ) ≤ 3 / 4 * M) :
    ∃ (L : Finset U) (Sel : Finset κ) (A B : ℝ), 0 < A ∧ 8 * B ≤ A ∧ Sel ⊆ S.Kc ∧
      (∀ k ∈ Sel, Disjoint (S.tri k) L) ∧
      (∀ k ∈ Sel, ∀ k' ∈ Sel, k ≠ k' → Disjoint (S.tri k) (S.tri k')) ∧
      (∀ j ∈ S.Jd, j ∉ L → ∃ k ∈ Sel, S.dem k = j) ∧
      (∀ j ∈ S.Jd, j ∈ L → A ≤ (S.its L j).card) ∧
      (∀ u ∈ S.W, u ∉ S.Jd → ((S.its L u).card : ℝ) ≤ B) := by
  set q : ℝ := 1 / (32 * D ^ 2) with hq
  have hDx : D = Real.exp x := by rw [hx, Real.exp_log hD]
  have hDbig : 2245 ≤ D := by
    have := Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ x)
    rw [← hDx] at this; nlinarith
  have hD2 : 0 < D ^ 2 := by positivity
  have hq0 : 0 < q := by positivity
  have hqD : q * (32 * D ^ 2) = 1 := by rw [hq]; field_simp
  have hq1 : q ≤ 1 / 1000 := by
    rw [hq, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hW : q * S.W.card ≤ 1 := by
    calc q * S.W.card ≤ q * (32 * D ^ 2) := mul_le_mul_of_nonneg_left hWc hq0.le
      _ = 1 := hqD
  have hx3 : 287496 ≤ x ^ 3 := by
    have : (66 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx66 3
    norm_num at this; linarith
  have hM : 0 < M := by nlinarith
  have hMq : M * q ≤ 1 / 100 := by
    have h1 : M * q ≤ 4 * D * q := mul_le_mul_of_nonneg_right hM2 hq0.le
    have h2 : 4 * D * q = 1 / (8 * D) := by rw [hq]; field_simp; ring
    have h3 : 1 / (8 * D) ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hMη : 1 ≤ ηc * (3 / 4 * M) * (249 / 10000 * (171 / 1000)) := by
    unfold ηc; nlinarith
  have hqη : 2 * q ≤ ηc := by
    unfold ηc
    have : 2 * q * (32 * D ^ 2) = 2 := by rw [mul_assoc, hqD]; ring
    have h6 : (6250 : ℝ) ≤ D ^ 2 := by nlinarith
    by_contra h
    push Not at h
    nlinarith
  have hexp : 2 * (S.W.card : ℝ) *
      Real.exp (-(11 / 25000 * (3 / 4 * M) * (249 / 10000 * (171 / 1000)))) < 1 := by
    have hE : 2 * x + 5 ≤ 11 / 25000 * (3 / 4 * M) * (249 / 10000 * (171 / 1000)) := by
      have hxx : (4356 : ℝ) ≤ x ^ 2 := by nlinarith
      have hx2 : 4356 * x ≤ x ^ 3 := by
        have h3 : x ^ 3 = x * x ^ 2 := by ring
        rw [h3]; nlinarith
      nlinarith
    have h1 : Real.exp (-(11 / 25000 * (3 / 4 * M) * (249 / 10000 * (171 / 1000))))
        ≤ Real.exp (-(2 * x)) * Real.exp (-5) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith
    have h2 : D ^ 2 * Real.exp (-(2 * x)) = 1 := by
      rw [hDx, ← Real.exp_nat_mul, ← Real.exp_add]; simp
    have h3 : 2 * (S.W.card : ℝ) ≤ 64 * D ^ 2 := by linarith
    have h4 := exp5
    have h5 : 0 ≤ Real.exp (-(2 * x)) * Real.exp (-5) := by positivity
    calc 2 * (S.W.card : ℝ) * Real.exp (-(11 / 25000 * (3 / 4 * M) * (249 / 10000 * (171 / 1000))))
        ≤ 64 * D ^ 2 * (Real.exp (-(2 * x)) * Real.exp (-5)) :=
          mul_le_mul h3 h1 (Real.exp_pos _).le (by positivity)
      _ = 64 * Real.exp (-5) * (D ^ 2 * Real.exp (-(2 * x))) := by ring
      _ = 64 * Real.exp (-5) := by rw [h2, mul_one]
      _ < 1 := h4
  obtain ⟨y, hyI, hyG, hyT⟩ := nib_core hS hq0 hq1 hW hM hMq hMη hqη hexp hdegJ hdegR
  have hq1' : q < 1 := by linarith
  have hr := rr_pos hq1' (TT q)
  have hs := ss_pos hq1' (TT q)
  have hrT := (TT_spec hq0 hq1').1
  refine ⟨y.2.1, y.2.2, 939 / 1000 * M * ss q (TT q) ^ 2,
    1061 / 1000 * (3 / 4 * M) * (rr q (TT q) * ss q (TT q)), by positivity, ?_, hyI.1, hyI.2.1,
    hyI.2.2.1, hyI.2.2.2, ?_, ?_⟩
  · have : 8 * (1061 / 1000 * (3 / 4) * rr q (TT q)) ≤ 939 / 1000 * ss q (TT q) := by
      unfold ss; linarith
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ M * ss q (TT q))
    nlinarith
  · intro j hj _
    have := (hyG j (hS.JW hj)).2 hj
    simpa [Cv, fv, hj, hyT] using this
  · intro u hu huJ
    have := (hyG u hu).1
    simpa [Cv, fv, huJ, hyT] using this

end NSys

/-! ## The Sym2 form: a drop-in for `Greedy.count_cover_P` -/

section Sym2Form

open OverfullExplicit.Palette.Greedy

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The candidate pairs `(e, z)`. -/
def candK (J : Finset (Sym2 X)) (Cand : Sym2 X → Finset X) : Finset (Sym2 X × X) :=
  (J ×ˢ univ).filter fun k => k.2 ∈ Cand k.1

/-- The edge of a candidate: the demand `e` and the two resources `az`, `bz`. -/
def triK (k : Sym2 X × X) : Finset (Sym2 X ⊕ Sym2 X) :=
  insert (Sum.inl k.1) ((vs k.1).image fun a => Sum.inr s(a, k.2))

/-- The T12 hypergraph. -/
def nsysK (J : Finset (Sym2 X)) (Cand : Sym2 X → Finset X) :
    NSys (Sym2 X ⊕ Sym2 X) (Sym2 X × X) where
  Kc := candK J Cand
  tri := triK
  dem := fun k => Sum.inl k.1
  Jd := J.image Sum.inl
  W := J.image Sum.inl ∪ (candK J Cand).biUnion triK

lemma mem_candK {J : Finset (Sym2 X)} {Cand : Sym2 X → Finset X} {k : Sym2 X × X} :
    k ∈ candK J Cand ↔ k.1 ∈ J ∧ k.2 ∈ Cand k.1 := by
  simp [candK, mem_product]

lemma mem_triK {k : Sym2 X × X} {u : Sym2 X ⊕ Sym2 X} :
    u ∈ triK k ↔ u = Sum.inl k.1 ∨ ∃ a ∈ k.1, u = Sum.inr s(a, k.2) := by
  simp only [triK, mem_insert, mem_image, vs, mem_filter, mem_univ, true_and]
  constructor
  · rintro (h | ⟨a, ha, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨a, ha, rfl⟩
  · rintro (h | ⟨a, ha, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨a, ha, rfl⟩

lemma inr_mem_triK {k : Sym2 X × X} {ρ : Sym2 X} :
    Sum.inr ρ ∈ triK k ↔ ∃ a ∈ k.1, ρ = s(a, k.2) := by
  rw [mem_triK]; simp

lemma inl_mem_triK {k : Sym2 X × X} {e : Sym2 X} :
    Sum.inl e ∈ triK k ↔ k.1 = e := by
  rw [mem_triK]; simp [eq_comm]

lemma vs_card_two {e : Sym2 X} (he : ¬ e.IsDiag) : (vs e).card = 2 := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := fun h => he (by rw [h]; exact Sym2.mk_isDiag_iff.mpr rfl)
    have : vs s(a, b) = {a, b} := by
      ext y; simp [vs, Sym2.mem_iff]
    rw [this, card_pair hab]

lemma sym2_res {a b z : X} (h : s(a, z) = s(b, z)) : a = b := by
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h, -⟩ | ⟨h1, h2⟩
  · exact h
  · exact h1.trans h2

lemma nsysK_hyp (J : Finset (Sym2 X)) (Cand : Sym2 X → Finset X)
    (hnd : ∀ e ∈ J, ¬ e.IsDiag) (hz : ∀ e ∈ J, ∀ z ∈ Cand e, z ∉ e) :
    (nsysK J Cand).Hyp := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    have hk : k ∈ candK J Cand := hk
    rw [mem_candK] at hk
    show (triK k).card = 3
    simp only [triK]
    rw [card_insert_of_notMem (by simp), card_image_of_injOn, vs_card_two (hnd _ hk.1)]
    intro a _ b _ hab
    exact sym2_res (Sum.inr.inj hab)
  · intro k _; simp [nsysK, triK]
  · intro k hk
    have hk : k ∈ candK J Cand := hk
    rw [mem_candK] at hk; simp [nsysK, hk.1]
  · intro k _ u hu hJ
    have hu : u ∈ triK k := hu
    simp only [nsysK, mem_image] at hJ ⊢
    obtain ⟨e, _, rfl⟩ := hJ
    rw [inl_mem_triK] at hu
    rw [hu]
  · intro k hk k' hk' u w huw hu hw hu' hw'
    have hk : k ∈ candK J Cand := hk
    have hk' : k' ∈ candK J Cand := hk'
    have hu : u ∈ triK k := hu
    have hw : w ∈ triK k := hw
    have hu' : u ∈ triK k' := hu'
    have hw' : w ∈ triK k' := hw'
    rw [mem_candK] at hk hk'
    have hzk := hz k.1 hk.1 k.2 hk.2
    have hzk' := hz k'.1 hk'.1 k'.2 hk'.2
    -- an inl vertex and an inr vertex
    have mixed : ∀ (e : Sym2 X) (ρ : Sym2 X), Sum.inl e ∈ triK k → Sum.inl e ∈ triK k' →
        Sum.inr ρ ∈ triK k → Sum.inr ρ ∈ triK k' → k = k' := by
      intro e ρ h1 h2 h3 h4
      rw [inl_mem_triK] at h1 h2
      have he : k.1 = k'.1 := h1.trans h2.symm
      rw [inr_mem_triK] at h3 h4
      obtain ⟨a, ha, rfl⟩ := h3
      obtain ⟨a', ha', h⟩ := h4
      rw [Sym2.eq_iff] at h
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · exact Prod.ext he h
      · exact absurd (he ▸ (h ▸ ha' : k.2 ∈ k'.1)) hzk
    rcases u with e | ρ <;> rcases w with e' | ρ'
    · exfalso
      rw [inl_mem_triK] at hu hw
      exact huw (by rw [← hu, ← hw])
    · exact mixed e ρ' hu hu' hw hw'
    · exact mixed e' ρ hw hw' hu hu'
    · rw [inr_mem_triK] at hu hw hu' hw'
      obtain ⟨a, ha, rfl⟩ := hu
      obtain ⟨b, hb, rfl⟩ := hw
      obtain ⟨a', ha', h1⟩ := hu'
      obtain ⟨b', hb', h2⟩ := hw'
      have hab : a ≠ b := fun h => huw (by rw [h])
      by_cases hzz : k.2 = k'.2
      · rw [← hzz] at h1 h2
        have e1 := sym2_res h1
        have e2 := sym2_res h2
        have hk1 : k.1 = s(a, b) := (Sym2.mem_and_mem_iff hab).mp ⟨ha, hb⟩
        have hk1' : k'.1 = s(a, b) := (Sym2.mem_and_mem_iff hab).mp ⟨e1 ▸ ha', e2 ▸ hb'⟩
        exact Prod.ext (hk1.trans hk1'.symm) hzz
      · exfalso
        rw [Sym2.eq_iff] at h1 h2
        rcases h1 with ⟨-, h1⟩ | ⟨h1, -⟩ <;> rcases h2 with ⟨-, h2⟩ | ⟨h2, -⟩
        · exact hzz h1
        · exact hzz h1
        · exact hzz h2
        · exact hab (h1.trans h2.symm)
  · intro u hu; simp only [nsysK]; exact mem_union_left _ hu
  · intro k hk; simp only [nsysK]; exact subset_union_right.trans' (subset_biUnion_of_mem triK hk)

set_option maxHeartbeats 1600000 in
/-- **T12 cover by the nibble, Sym2 form.**  The output of `Greedy.count_cover_P`, under
`|Cand e| = M`, resource degree `≤ 3M/4`, `435 x³ ≤ M ≤ 4D`, `|X| ≤ 4D`, `x = ln D ≥ 66`,
for non-degenerate edges `e` and third vertices `z ∉ e`. -/
theorem nib_cover (x0 : X) (J : Finset (Sym2 X)) (Cand : Sym2 X → Finset X) (D x M : ℝ)
    (hD : 0 < D) (hx : x = Real.log D) (hx66 : 66 ≤ x) (hM1 : 435 * x ^ 3 ≤ M) (hM2 : M ≤ 4 * D)
    (hX : (Fintype.card X : ℝ) ≤ 4 * D) (hnd : ∀ e ∈ J, ¬ e.IsDiag)
    (hz : ∀ e ∈ J, ∀ z ∈ Cand e, z ∉ e) (hcard : ∀ e ∈ J, ((Cand e).card : ℝ) = M)
    (hdeg : ∀ ρ : Sym2 X,
      (((candK J Cand).filter fun k => ∃ a ∈ k.1, s(a, k.2) = ρ).card : ℝ) ≤ 3 / 4 * M) :
    ∃ ψ : Sym2 X → X, (∀ e ∈ J, ψ e ∈ Cand e) ∧
      (∀ e ∈ J, ∀ e' ∈ J, e ≠ e' → ∀ a ∈ e, ∀ a' ∈ e', s(a, ψ e) ≠ s(a', ψ e')) := by
  classical
  set S := nsysK J Cand with hSdef
  have hS := nsysK_hyp J Cand hnd hz
  -- the size of `W`
  have hWc : (S.W.card : ℝ) ≤ 32 * D ^ 2 := by
    have h1 : S.W.card ≤ Fintype.card (Sym2 X ⊕ Sym2 X) := card_le_univ _
    rw [Fintype.card_sum, Sym2.card] at h1
    have h1' : (S.W.card : ℝ) ≤ (((Fintype.card X + 1).choose 2 : ℕ) : ℝ)
        + (((Fintype.card X + 1).choose 2 : ℕ) : ℝ) := by exact_mod_cast h1
    rw [Nat.cast_choose_two] at h1'
    push_cast at h1'
    have h3 : (S.W.card : ℝ) ≤ ((Fintype.card X : ℝ) + 1) * Fintype.card X := by
      linarith
    have hD1 : 1 ≤ D := by
      have := Real.add_one_le_exp x
      rw [hx, Real.exp_log hD] at this; linarith
    have h4 : 0 ≤ (Fintype.card X : ℝ) := Nat.cast_nonneg _
    nlinarith
  -- degrees
  have hdegJ : ∀ j ∈ S.Jd, ((S.its univ j).card : ℝ) = M := by
    intro j hj
    simp only [hSdef, nsysK, mem_image] at hj
    obtain ⟨e, he, rfl⟩ := hj
    rw [← hcard e he]
    congr 1
    refine card_bij (fun k _ => k.2) ?_ ?_ ?_
    · intro k hk
      rw [NSys.mem_its] at hk
      simp only [hSdef, nsysK] at hk
      rw [mem_candK] at hk
      rw [inl_mem_triK] at hk
      exact hk.2.1 ▸ hk.1.2
    · intro k1 h1 k2 h2 h
      rw [NSys.mem_its] at h1 h2
      simp only [hSdef, nsysK, inl_mem_triK] at h1 h2
      exact Prod.ext (h1.2.1.trans h2.2.1.symm) h
    · intro z hzc
      refine ⟨(e, z), ?_, rfl⟩
      rw [NSys.mem_its]
      show (e, z) ∈ candK J Cand ∧ Sum.inl e ∈ triK (e, z) ∧ (triK (e, z)).erase (Sum.inl e) ⊆ univ
      exact ⟨mem_candK.mpr ⟨he, hzc⟩, inl_mem_triK.mpr rfl, subset_univ _⟩
  have hdegR : ∀ u ∈ S.W, u ∉ S.Jd → ((S.its univ u).card : ℝ) ≤ 3 / 4 * M := by
    intro u hu huJ
    rcases u with e | ρ
    · exfalso
      simp only [hSdef, nsysK, mem_union, mem_image, mem_biUnion] at hu huJ
      rcases hu with ⟨e', he', h⟩ | ⟨k, hk, hk'⟩
      · exact huJ ⟨e', he', h⟩
      · rw [inl_mem_triK] at hk'
        rw [mem_candK] at hk
        exact huJ ⟨k.1, hk.1, by rw [hk']⟩
    · refine le_trans ?_ (hdeg ρ)
      exact_mod_cast card_le_card fun k hk => by
        rw [NSys.mem_its] at hk
        simp only [hSdef, nsysK, inr_mem_triK] at hk
        obtain ⟨hk1, ⟨a, ha, h⟩, -⟩ := hk
        exact mem_filter.mpr ⟨hk1, a, ha, h.symm⟩
  obtain ⟨L, Sel, A, B, hA, hAB, hSel, hSelL, hSeld, hdead, hAJ, hBR⟩ :=
    S.nib_partial hS D x M hD hx hx66 hM1 hM2 hWc hdegJ hdegR
  -- the residual
  set J' := J.filter fun e => (Sum.inl e : Sym2 X ⊕ Sym2 X) ∈ L with hJ'
  set Cand' : Sym2 X → Finset X := fun e => (Cand e).filter fun z => triK (e, z) ⊆ L with hC'
  have hθ' : ∀ e ∈ J', A ≤ ((Cand' e).card : ℝ) := by
    intro e he
    rw [hJ', mem_filter] at he
    have h1 := hAJ (Sum.inl e) (by simp [hSdef, nsysK, he.1]) he.2
    refine h1.trans ?_
    exact_mod_cast card_le_card_of_injOn (fun k : Sym2 X × X => k.2) (fun k hk => by
      rw [mem_coe, NSys.mem_its] at hk
      simp only [hSdef, nsysK, inl_mem_triK, mem_candK] at hk
      obtain ⟨⟨_, hk2⟩, hk1, hkL⟩ := hk
      rw [mem_coe, hC', mem_filter]
      refine ⟨hk1 ▸ hk2, ?_⟩
      have : triK k ⊆ L := by
        rw [← insert_erase (inl_mem_triK.mpr hk1)]
        exact insert_subset he.2 hkL
      rwa [← hk1]) (fun k1 h1 k2 h2 h => by
        rw [mem_coe, NSys.mem_its] at h1 h2
        simp only [hSdef, nsysK, inl_mem_triK] at h1 h2
        exact Prod.ext (h1.2.1.trans h2.2.1.symm) h)
  have hP : ∀ e ∈ J', ∀ z ∈ Cand' e,
      (((Partners J' e z).filter (fun q => q.2 ∈ Cand' q.1)).card : ℝ) ≤ 2 * B := by
    intro e he z hzc
    rw [hJ', mem_filter] at he
    rw [hC', mem_filter] at hzc
    have hsub : (Partners J' e z).filter (fun q => q.2 ∈ Cand' q.1) ⊆
        (vs e).biUnion fun a => S.its L (Sum.inr s(a, z)) := by
      intro qq hq
      rw [mem_filter] at hq
      obtain ⟨hq1, hq2⟩ := hq
      rw [hC', mem_filter] at hq2
      unfold Partners at hq1
      rw [mem_biUnion] at hq1 ⊢
      obtain ⟨a, ha, hq1⟩ := hq1
      refine ⟨a, ha, ?_⟩
      rw [NSys.mem_its]
      simp only [hSdef, nsysK, mem_candK]
      have hJq : ∀ e', e' ∈ J' → e' ∈ J := fun e' h => (mem_filter.mp h).1
      simp only [mem_union, mem_product, mem_filter, mem_singleton] at hq1
      have hmem : Sum.inr s(a, z) ∈ triK qq := by
        rw [inr_mem_triK]
        rcases hq1 with ⟨⟨_, h1⟩, h2⟩ | ⟨⟨_, h1⟩, h2⟩
        · exact ⟨a, h1, by rw [h2]⟩
        · exact ⟨z, h1, by rw [h2, Sym2.eq_swap]⟩
      have hqJ : qq.1 ∈ J := by
        rcases hq1 with ⟨⟨h, _⟩, _⟩ | ⟨⟨h, _⟩, _⟩ <;> exact hJq _ h
      exact ⟨⟨hqJ, hq2.1⟩, hmem, (erase_subset _ _).trans (by simpa using hq2.2)⟩
    have hW' : ∀ a ∈ vs e, (Sum.inr s(a, z) : Sym2 X ⊕ Sym2 X) ∈ S.W ∧
        (Sum.inr s(a, z) : Sym2 X ⊕ Sym2 X) ∉ S.Jd := by
      intro a ha
      refine ⟨?_, by simp [hSdef, nsysK]⟩
      simp only [hSdef, nsysK, mem_union, mem_biUnion]
      right
      refine ⟨(e, z), mem_candK.mpr ⟨he.1, hzc.1⟩, ?_⟩
      rw [inr_mem_triK]
      exact ⟨a, by simpa [vs] using ha, rfl⟩
    have h1 : (((Partners J' e z).filter (fun q => q.2 ∈ Cand' q.1)).card : ℝ) ≤
        ∑ a ∈ vs e, ((S.its L (Sum.inr s(a, z))).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    have h2 : ∑ a ∈ vs e, ((S.its L (Sum.inr s(a, z))).card : ℝ) ≤ ∑ a ∈ vs e, B :=
      Finset.sum_le_sum fun a ha => hBR _ (hW' a ha).1 (hW' a ha).2
    rw [Finset.sum_const, nsmul_eq_mul, vs_card_two (hnd e he.1)] at h2
    push_cast at h2
    linarith
  obtain ⟨ψ', hψ1, hψ2⟩ := count_cover_P x0 J' Cand' A (2 * B) hA hP hθ' (by linarith)
  -- the dead demands
  have hkill : ∀ e ∈ J, (Sum.inl e : Sym2 X ⊕ Sym2 X) ∉ L → ∃ k ∈ Sel, k.1 = e := by
    intro e he heL
    obtain ⟨k, hk, hd⟩ := hdead (Sum.inl e) (by simp [hSdef, nsysK, he]) heL
    exact ⟨k, hk, Sum.inl.inj hd⟩
  set ψ : Sym2 X → X := fun e => if (Sum.inl e : Sym2 X ⊕ Sym2 X) ∈ L then ψ' e else
    if h : ∃ k ∈ Sel, k.1 = e then h.choose.2 else x0 with hψ
  have hdeadk : ∀ e ∈ J, (Sum.inl e : Sym2 X ⊕ Sym2 X) ∉ L → (e, ψ e) ∈ Sel := by
    intro e he heL
    have h := hkill e he heL
    have hψe : ψ e = h.choose.2 := by simp only [hψ, if_neg heL, dif_pos h]
    have : (e, ψ e) = h.choose := by
      rw [hψe]; exact Prod.ext h.choose_spec.2.symm rfl
    rw [this]; exact h.choose_spec.1
  have hlive : ∀ e ∈ J, (Sum.inl e : Sym2 X ⊕ Sym2 X) ∈ L →
      ψ e = ψ' e ∧ e ∈ J' ∧ triK (e, ψ e) ⊆ L := by
    intro e he heL
    have h1 : ψ e = ψ' e := by simp only [hψ, if_pos heL]
    have h2 : e ∈ J' := by rw [hJ', mem_filter]; exact ⟨he, heL⟩
    have h3 := hψ1 e h2
    rw [hC', mem_filter] at h3
    exact ⟨h1, h2, h1 ▸ h3.2⟩
  refine ⟨ψ, fun e he => ?_, fun e he e' he' hne a ha a' ha' heq => ?_⟩
  · by_cases heL : (Sum.inl e : Sym2 X ⊕ Sym2 X) ∈ L
    · obtain ⟨h1, h2, -⟩ := hlive e he heL
      have := hψ1 e h2
      rw [hC', mem_filter] at this
      rw [h1]; exact this.1
    · have := hSel (hdeadk e he heL)
      simp only [hSdef, nsysK, mem_candK] at this
      exact this.2
  · have hm : ∀ (f : Sym2 X) (b : X), b ∈ f → Sum.inr s(b, ψ f) ∈ triK (f, ψ f) :=
      fun f b hb => inr_mem_triK.mpr ⟨b, hb, rfl⟩
    have hm1 := hm e a ha
    have hm2 := hm e' a' ha'
    rw [heq] at hm1
    by_cases heL : (Sum.inl e : Sym2 X ⊕ Sym2 X) ∈ L <;>
      by_cases heL' : (Sum.inl e' : Sym2 X ⊕ Sym2 X) ∈ L
    · obtain ⟨h1, h2, -⟩ := hlive e he heL
      obtain ⟨h1', h2', -⟩ := hlive e' he' heL'
      rw [h1, h1'] at heq
      exact hψ2 e h2 e' h2' hne a ha a' ha' heq
    · obtain ⟨-, -, h3⟩ := hlive e he heL
      have hk := hdeadk e' he' heL'
      exact disjoint_left.mp (hSelL _ hk) hm2 (h3 hm1)
    · obtain ⟨-, -, h3⟩ := hlive e' he' heL'
      have hk := hdeadk e he heL
      exact disjoint_left.mp (hSelL _ hk) hm1 (h3 hm2)
    · have hk := hdeadk e he heL
      have hk' := hdeadk e' he' heL'
      have hne' : (e, ψ e) ≠ (e', ψ e') := fun h => hne (congrArg Prod.fst h)
      exact disjoint_left.mp (hSeld _ hk _ hk' hne') hm1 hm2

end Sym2Form

end OverfullExplicit.Palette.T12Nib
