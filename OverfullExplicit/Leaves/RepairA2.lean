import OverfullExplicit.Leaves.RepairA
import OverfullExplicit.Leaves.RepairA2Merge

/-!
# Amplified repair with the switching constant `C` and the helper factor `a/b`

`repairRectC`: `RepairRect u λ ε Δ₁` for `Δ₁ ≥ 48C·2^70` from `R2r4`, the merged repair `MrgC`
(marked pairs `> CΔ` darts, `|Q| ≤ 12C·2^36`) and the switching lemma `toggle_markedC`
(cross-role owner count, charges `12Δ`, helper factor `a/b`).  Instances:
* `repairRect_P2`: `C = 320000`, factor `5`, `u ≤ 1/6`: `Δ₁ = 48·320000·2^70 = 15360000·2^70`
  (`2^93.873`); the backward bound is `C > 285422`;
* `repairRect_P3`: `C = 150000`, factor `25/6`, `u ≤ 39/1000`: `Δ₁ = 7200000·2^70`
  (`2^92.780`); the backward bound is `C > 140279.47`.
The overfull headline uses `repairRect_P3` at `3·2^94` by monotonicity.
-/

namespace OverfullExplicit.Leaves.RepairA

open Finset Classical
open OverfullExplicit.Leaves.B1.B1
open OverfullExplicit.Leaves.Repair
open OverfullExplicit.Leaves.Repair.RepairD (cnt Good Near CutOdd CutEven deg_eq_ncard
  card_filter_eq_ncard ncard_cov cov_of_deg sum_cnt)

noncomputable section

section MainC

variable {W : Type} [Fintype W] {J : SimpleGraph W} [DecidableRel J.Adj]
  {part : W → Option (Fin 4)}

set_option maxHeartbeats 4000000 in
/-- **The amplified repair** in rectangular form with the switching constant `C` and the helper
factor `a/b`, at any threshold `Δ₁ ≥ 48C·2^70`, given the helper
hypothesis `hhelp` (from the home links `Δ ≤ 4 lnk + |U|`) and the backward recurrence `hchain`. -/
theorem repairRectC (hR : RepairD.R2r4) (C a b Δ₁ : ℕ) (hC : 1 ≤ C) (hΔ₁ : 48 * C * 2 ^ 70 ≤ Δ₁)
    {uU lL eE : ℝ} (hl0 : 0 ≤ lL) (he0 : 0 ≤ eE)
    (hu : uU ≤ 1 / 6) (hl : lL ≤ 1 / 4) (he : eE ≤ 1 / 4)
    (hH : lL + 2 * eE + 1 / 100 ≤ (1 - uU) / 4)
    (hhelp : ∀ Δ L U : ℕ, Δ₁ ≤ Δ → Δ ≤ 4 * L + U → (U : ℝ) ≤ uU * Δ → b * Δ + 3 * a ≤ a * L)
    (hab1 : ∀ Δ : ℕ, Δ₁ ≤ Δ → 4 * b * Δ + 12 * a ≤ 3 * a * Δ)
    (hab2 : ∀ Δ : ℕ, Δ₁ ≤ Δ → 2 * b * Δ + 6 * a ≤ a * Δ)
    (hchain : ∀ Δ : ℕ, Δ₁ ≤ Δ → ∀ T0 T1 T2 T3 : ℕ, b * T0 ≤ a * (2 * T1 + 12 * Δ) →
      b * T1 ≤ a * (4 * T2 + 13 * Δ) → b * T2 ≤ a * (2 * T3 + 12 * Δ) →
      b * T3 ≤ a * (13 * Δ) → C * Δ ≤ 2 * T0 + 2 * Δ + 102 → False) :
    RepairRect uU lL eE Δ₁ := by
  letI : MarkC := ⟨C, a, b, hC⟩
  intro Δ hΔ₀ W _ J _ part p col cov good h1 h2 h3 h4 h5 h6 hnear hco hce
  have hΔ : 48 * MarkC.C * 2 ^ 70 ≤ Δ := hΔ₁.trans hΔ₀
  have hΔr : (48 * 2 ^ 70 : ℝ) ≤ Δ := by
    have : 48 * 2 ^ 70 ≤ Δ := le_trans (by change 48 * 1 * 2 ^ 70 ≤ 48 * C * 2 ^ 70; gcongr) hΔ
    exact_mod_cast this
  have hΔpos : (0 : ℝ) < Δ := by linarith
  have hΔ1000 : 1000 ≤ Δ := by
    have : 48 * 2 ^ 70 ≤ Δ := le_trans (by change 48 * 1 * 2 ^ 70 ≤ 48 * C * 2 ^ 70; gcongr) hΔ
    norm_num at this ⊢; omega
  set U := univ.filter fun u : W => part u = none with hUdef
  have hUn : ({u | part u = none}.ncard : ℝ) = U.card := by
    have : {u | part u = none}.ncard = U.card := by
      rw [hUdef, ← Set.ncard_coe_finset]; congr 1; ext; simp
    rw [this]
  -- numeric consequences of the tolerances
  have hUr : (U.card : ℝ) ≤ uU * Δ := by rw [← hUn]; exact h3
  have hU6 : 6 * U.card ≤ Δ := by
    have : (6 * U.card : ℝ) ≤ Δ := by nlinarith
    exact_mod_cast this
  have hlab4 : ∀ v, part v ≠ none → 4 * J.degree v ≤ Δ := by
    intro v hv
    have := h4 v hv
    have : (4 * J.degree v : ℝ) ≤ Δ := by nlinarith
    exact_mod_cast this
  have hE4 : 4 * J.edgeFinset.card ≤ Δ ^ 2 := by
    have : (4 * J.edgeFinset.card : ℝ) ≤ (Δ : ℝ) ^ 2 := by nlinarith [sq_nonneg (Δ : ℝ)]
    exact_mod_cast this
  have hdegJ : ∀ v, J.degree v ≤ Δ := by
    intro v
    by_cases hv : part v = none
    · rw [h2 v hv]
    · have := hlab4 v hv; omega
  -- the numbers of the Hall step
  set dm : ℕ := ⌊lL * Δ⌋₊ + 1 with hdm
  set K : ℕ := ⌊2 * eE * Δ + 50⌋₊ with hK
  have hdmle : ∀ v, part v ≠ none → J.degree v ≤ dm := fun v hv =>
    (Nat.le_floor (h4 v hv)).trans (Nat.le_succ _)
  have hnum : 4 * (dm + K) + U.card ≤ Δ := by
    have e1 : (⌊lL * Δ⌋₊ : ℝ) ≤ lL * Δ := Nat.floor_le (by positivity)
    have e2 : (K : ℝ) ≤ 2 * eE * Δ + 50 := Nat.floor_le (by positivity)
    have : (4 * (dm + K) + U.card : ℝ) ≤ Δ := by
      have hdmr : (dm : ℝ) = ⌊lL * Δ⌋₊ + 1 := by simp [hdm]
      rw [hdmr]
      nlinarith
    exact_mod_cast this
  have hlnk : ∀ u, part u = none → Δ ≤ 4 * lnk J part u (home J part u) + U.card := by
    intro u hu
    have h := home_big (J := J) (part := part) (u := u)
    have e : J.degree u = Δ := h2 u hu
    calc Δ = J.degree u := e.symm
      _ ≤ _ := by convert h using 2
  -- the detached graph
  set L := Lh J part with hL
  have hLs := Lh_spec (J := J) (part := part)
  set G := Det.JdL J L
  set ptd := Det.partdL part L
  set lm := lamd J part
  have hlam : ∀ a l, ptd a = some l → lm a = l := lamd_spec
  have hUd : ∀ a, ptd a = none → G.degree a = Δ := Det.hyp2_d J part L hLs h2
  have hdegd : ∀ a, G.degree a ≤ Δ := by
    intro a
    rcases a with v | e
    · exact (Det.deg_le_inl J part L hLs v).trans (hdegJ v)
    · rw [Det.deg_inr J part L hLs e]; omega
  have hlab4d : ∀ a, ptd a ≠ none → 4 * G.degree a ≤ Δ := by
    intro a ha
    rcases a with v | e
    · exact (Nat.mul_le_mul_left 4 (Det.deg_le_inl J part L hLs v)).trans (hlab4 v ha)
    · rw [Det.deg_inr J part L hLs e]; omega
  have hlabdm : ∀ a, ptd a ≠ none → G.degree a ≤ dm := by
    intro a ha
    rcases a with v | e
    · exact (Det.deg_le_inl J part L hLs v).trans (hdmle v ha)
    · rw [Det.deg_inr J part L hLs e]; omega
  have hUcard : (univ.filter fun a => ptd a = none).card = U.card := by
    apply card_bij (fun a _ => match a with | Sum.inl v => v | Sum.inr e => e.1.1)
    · intro a ha
      rcases a with v | e
      · have ha' : part v = none := by simpa [ptd, Det.partdL] using ha
        simpa [hUdef] using ha'
      · exfalso; simp only [mem_filter, mem_univ, true_and] at ha
        exact Det.partd_inr_ne J part L hLs e ha
    · intro a ha b hb h
      rcases a with v | e <;> rcases b with v' | e'
      · simp only at h; rw [h]
      all_goals exfalso
      all_goals simp only [mem_filter, mem_univ, true_and] at ha hb
      · exact Det.partd_inr_ne J part L hLs e' hb
      · exact Det.partd_inr_ne J part L hLs e ha
      · exact Det.partd_inr_ne J part L hLs e ha
    · intro v hv
      have hv' : part v = none := by simpa [hUdef] using hv
      exact ⟨Sum.inl v, by simpa [ptd, Det.partdL] using hv', rfl⟩
  have hUcd : 4 * (univ.filter fun a => ptd a = none).card ≤ Δ := by rw [hUcard]; omega
  have hpendd : ∀ a, ptd a = none → ∀ y, ptd y ≠ none →
      G.degree y ≤ (univ.filter fun w => G.Adj a w ∧ ptd w = some (lm a) ∧ G.degree w = 1).card := by
    intro a ha y hy
    rcases a with u | e
    · have hu : part u = none := ha
      refine (hlabdm y hy).trans (le_trans ?_ (card_pend hu))
      have := hlnk u hu
      omega
    · exact absurd ha (Det.partd_inr_ne J part L hLs e)
  have hco' : CutOdd Δ J part p := hco
  have hce' : CutEven Δ J part p := hce
  have hnear' : Near Δ J part p := hnear
  have h6d := Det.hyp6_d J part L hLs p h6
  -- 1, 2. detach, merge and repair
  obtain ⟨g, hg, hm⟩ := MrgC.merge_main hR hlam hUd hdegd hlab4d hUcd hpendd hΔ h6d
    (Det.cutOdd_d J part L hLs p hco') (Det.cutEven_d J part L hLs p hce')
    (Det.near_d J part L hLs p hnear')
  -- 3. the switching lemma
  have hpriv : ∀ a, ptd a = none → Δ + 15 ≤ 5 * (univ.filter (Priv G ptd lm a)).card := by
    intro a ha
    rcases a with u | e
    · have hu : part u = none := ha
      have h1 : lnk J part u (home J part u) ≤ (univ.filter (Priv G ptd lm (Sum.inl u))).card :=
        card_priv hu
      have h2 := hlnk u hu
      omega
    · exact absurd ha (Det.partd_inr_ne J part L hLs e)
  have hSw0 : SwHyp G ptd lm Δ := ⟨hUd, hdegd, hlam, hlab4d, hpriv, by omega⟩
  have hhelpd : HelpHyp G ptd lm Δ MarkC.a MarkC.b := by
    intro a' ha'
    rcases a' with u | e
    · have hu : part u = none := ha'
      have h1 : lnk J part u (home J part u) ≤ (univ.filter (Priv G ptd lm (Sum.inl u))).card :=
        card_priv hu
      have h2 := hhelp Δ _ _ hΔ₀ (hlnk u hu) hUr
      exact h2.trans (Nat.mul_le_mul_left _ h1)
    · exact absurd ha' (Det.partd_inr_ne J part L hLs e)
  have hSw : SwHypC G ptd lm Δ := ⟨hSw0, hhelpd, hab1 Δ hΔ₀, hab2 Δ hΔ₀, hchain Δ hΔ₀⟩
  have hEd : 4 * G.edgeFinset.card ≤ Δ ^ 2 := by
    rw [Det.hyp5_d J part L hLs]; exact hE4
  obtain ⟨g', hg', hgood'⟩ := fix_fineC hSw hEd hUcd p h6d hg hm
  -- 4. balance and reattach
  obtain ⟨g'', hg'', hpar'', hbal⟩ := balance ptd hg' (G := G)
  have hsz : ∀ c, {a | Cov G g'' c a}.ncard ≤ K := by
    intro c
    have h1 := covn_le_avg hg'' hbal c
    rw [Det.hyp5_d J part L hLs] at h1
    apply Nat.le_floor
    have h1r : (Δ : ℝ) * covn G g'' c ≤ 2 * J.edgeFinset.card + 50 * Δ := by exact_mod_cast h1
    have : (covn G g'' c : ℝ) ≤ 2 * eE * Δ + 50 := by
      rw [← mul_le_mul_iff_of_pos_left hΔpos]
      nlinarith
    exact this
  have hk : ∀ u, part u = none → dm + K ≤ (univ.filter fun w => (u, w) ∈ L).card := by
    intro u hu
    rw [card_links u hu]
    have := hlnk u hu
    omega
  obtain ⟨f, hf, hcnt⟩ := Det.reattach_all hLs Lh_same hg'' K dm hsz hdmle hk
  refine ⟨f, hf, fun c => ⟨fun u hu => cov_of_deg J hf (h2 u hu) c, fun i => ?_⟩⟩
  show (cnt J f c (fun v => part v = some i) + p i) % 2 = 0
  rw [hcnt c i, Nat.add_mod]
  change (cnt G g'' c (fun a => ptd a = some i) % 2 + p i % 2) % 2 = 0
  rw [hpar'' c i, ← Nat.add_mod]
  exact hgood' c i

/-- **The instance `C = 150000`**: `C = 150000`, helper factor `25/6`, at `Δ ≥ 48·150000·2^70`,
for `u ≤ 39/1000`, `λ, ε ≤ 1/4`, `λ + 2ε + 1/100 ≤ (1-u)/4`. -/
theorem repairRect_P3 (hR : RepairD.R2r4) {uU lL eE : ℝ} (hl0 : 0 ≤ lL) (he0 : 0 ≤ eE)
    (hu : uU ≤ 39 / 1000) (hl : lL ≤ 1 / 4) (he : eE ≤ 1 / 4)
    (hH : lL + 2 * eE + 1 / 100 ≤ (1 - uU) / 4) :
    RepairRect uU lL eE (48 * 150000 * 2 ^ 70) := by
  refine repairRectC hR 150000 25 6 _ (by norm_num) le_rfl hl0 he0 (by linarith) hl he hH ?_ ?_ ?_ ?_
  · intro Δ L U hΔ h1 h2
    have hΔr : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
    have h6 : (1000 * U : ℝ) ≤ 39 * Δ := by nlinarith
    have h6' : 1000 * U ≤ 39 * Δ := by exact_mod_cast h6
    norm_num at hΔ; omega
  · intro Δ hΔ; norm_num at hΔ; omega
  · intro Δ hΔ; norm_num at hΔ; omega
  · intro Δ hΔ T0 T1 T2 T3 h1 h2 h3 h4 h5
    norm_num at hΔ; omega

/-- the direct-partition rectangle `(.03, .13, .033)` at the threshold `48·150000·2^70` -/
theorem repairRect_E_P3 (hR : RepairD.R2r4) :
    RepairRect (3 / 100) (13 / 100) (33 / 1000) (48 * 150000 * 2 ^ 70) :=
  repairRect_P3 hR (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end MainC

end

end OverfullExplicit.Leaves.RepairA
