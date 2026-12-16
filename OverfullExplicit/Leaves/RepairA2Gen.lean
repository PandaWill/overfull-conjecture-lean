import OverfullExplicit.Leaves.RepairA2Twin
import OverfullExplicit.Leaves.RepairAGen

/-!
# Amplified repair: generation with a free switching constant (generalises `fix_fine` of `RepairAGen`)

`MarkC` carries the switching constant `C` and the helper factor `a/b` of the generic repair
(`C = 320000`, `5/1` or `C = 150000`, `25/6` at the instances).  The marked pairs
`MkC` have more than `C Δ` darts; `fix_fineC` undoes the merges along them with `toggle_markedC`.
-/

namespace OverfullExplicit.Leaves.RepairA

open Finset Classical
open OverfullExplicit.Leaves.B1.B1
open OverfullExplicit.Leaves.Repair
open OverfullExplicit.Leaves.Repair.RepairD

noncomputable section

/-- the switching constant `C ≥ 1` and the helper factor `a/b` of the generic repair -/
class MarkC : Type where
  C : ℕ
  a : ℕ
  b : ℕ
  hC : 1 ≤ C

section GenC

variable [MarkC] {V : Type} [Fintype V] {G : SimpleGraph V} {part : V → Option (Fin 4)}
  {lam : V → Fin 4} {Δ : ℕ}

/-- the marked pairs: more than `C Δ` darts -/
def MkC (G : SimpleGraph V) (lam : V → Fin 4) (Δ : ℕ) (i j : Fin 4) : Prop :=
  i ≠ j ∧ MarkC.C * Δ < (darts G lam i j).card

/-- the hypotheses of the switching phase with the helper factor `a/b` and the backward
recurrence of the four rounds at the switching constant `C` -/
structure SwHypC (G : SimpleGraph V) (part : V → Option (Fin 4)) (lam : V → Fin 4) (Δ : ℕ) :
    Prop where
  sw : SwHyp G part lam Δ
  help : HelpHyp G part lam Δ MarkC.a MarkC.b
  hab1 : 4 * MarkC.b * Δ + 12 * MarkC.a ≤ 3 * MarkC.a * Δ
  hab2 : 2 * MarkC.b * Δ + 6 * MarkC.a ≤ MarkC.a * Δ
  chain : ∀ T0 T1 T2 T3 : ℕ, MarkC.b * T0 ≤ MarkC.a * (2 * T1 + 12 * Δ) →
    MarkC.b * T1 ≤ MarkC.a * (4 * T2 + 13 * Δ) → MarkC.b * T2 ≤ MarkC.a * (2 * T3 + 12 * Δ) →
    MarkC.b * T3 ≤ MarkC.a * (13 * Δ) → MarkC.C * Δ ≤ 2 * T0 + 2 * Δ + 102 → False

lemma tog_of_mkC (H : SwHypC G part lam Δ) (hE : 4 * G.edgeFinset.card ≤ Δ ^ 2)
    (hUc : 4 * (univ.filter fun u => part u = none).card ≤ Δ) {i j : Fin 4} (h : MkC G lam Δ i j) :
    Tog G part Δ i j := by
  intro b c hbc g hg
  obtain ⟨g', hg', hp⟩ := toggle_markedC MarkC.C H.sw H.help H.hab1 H.hab2 H.chain hg h.1 hbc h.2 hE hUc
  refine ⟨g', hg', fun c' l => ?_⟩
  rw [hp c' l]
  unfold ind
  by_cases hl1 : l = i
  · subst hl1
    have : l ≠ j := h.1
    split_ifs <;> simp_all
  · by_cases hl2 : l = j
    · subst hl2; split_ifs <;> simp_all
    · split_ifs <;> simp_all

lemma tog_eqvC (H : SwHypC G part lam Δ) (hE : 4 * G.edgeFinset.card ≤ Δ ^ 2)
    (hUc : 4 * (univ.filter fun u => part u = none).card ≤ Δ) {i j : Fin 4}
    (h : Relation.EqvGen (MkC G lam Δ) i j) : Tog G part Δ i j := by
  induction h with
  | rel a b hab => exact tog_of_mkC H hE hUc hab
  | refl a => exact tog_refl a
  | symm a b _ ih => exact tog_symm ih
  | trans a b c _ _ ih1 ih2 => exact tog_trans ih1 ih2

set_option maxHeartbeats 1000000 in
lemma fix_stepC (H : SwHypC G part lam Δ) (hE : 4 * G.edgeFinset.card ≤ Δ ^ 2)
    (hUc : 4 * (univ.filter fun u => part u = none).card ≤ Δ) (p : Fin 4 → ℕ) (c0 : Fin Δ) :
    ∀ n (g : V → V → Fin Δ), Col G g → MergedGood G part (MkC G lam Δ) p g →
      (badN G part (MkC G lam Δ) p c0 g).card = n →
      ∃ g', Col G g' ∧ MergedGood G part (MkC G lam Δ) p g' ∧
        (badN G part (MkC G lam Δ) p c0 g').card = 0 := by
  set R := MkC G lam Δ
  intro n
  induction n with
  | zero => intro g hg hm hn; exact ⟨g, hg, hm, hn⟩
  | succ n ih =>
    intro g hg hm hn
    obtain ⟨⟨c, i⟩, hci⟩ : (badN G part R p c0 g).Nonempty := by rw [← card_pos]; omega
    obtain ⟨hcc0, hri, hodd⟩ : c ≠ c0 ∧ RepairD.rep R i ≠ i ∧
        (cnt G g c (fun v => part v = some i) + p i) % 2 = 1 := (mem_filter.1 hci).2
    obtain ⟨g', hg', hp'⟩ := tog_eqvC H hE hUc (eqv_rep R i) c c0 hcc0 g hg
    have hrr : RepairD.rep R (RepairD.rep R i) = RepairD.rep R i :=
      (rep_eq_of_eqv R (eqv_rep R i)).symm
    have hterm : ∀ c' k, (cnt G g' c' (fun v => part v = some k) + p k) % 2 =
        ((cnt G g c' (fun v => part v = some k) + p k) +
          (if c' = c ∨ c' = c0 then ind k i + ind k (RepairD.rep R i) else 0)) % 2 := by
      intro c' k
      rw [Nat.add_mod, hp' c' k]
      split_ifs <;> omega
    apply ih g' hg'
    · intro c' r
      rw [sum_mod_congr _ _ _ _ (fun k _ => hterm c' k), Nat.add_mod, hm c' r, zero_add]
      split_ifs
      · rw [Nat.mod_mod, sum_ind_group]
      · simp
    · -- exactly the entry `(c, i)` is repaired
      have hδ : ∀ c' k, c' ≠ c0 → RepairD.rep R k ≠ k →
          (cnt G g' c' (fun v => part v = some k) + p k) % 2 =
            ((cnt G g c' (fun v => part v = some k) + p k) + (if c' = c ∧ k = i then 1 else 0)) % 2 := by
        intro c' k hc' hk
        rw [hterm c' k]
        have hk2 : k ≠ RepairD.rep R i := by intro e; apply hk; rw [e, hrr]
        by_cases e1 : c' = c
        · subst e1
          by_cases e2 : k = i
          · subst e2; simp [ind, hri.symm, Ne.symm hri]
          · simp [ind, e2, hk2]
        · simp [ind, e1, hc', hk2]
      have : badN G part R p c0 g' = (badN G part R p c0 g).erase (c, i) := by
        ext ⟨c', k⟩
        simp only [badN, mem_filter, mem_univ, true_and, mem_erase, ne_eq, Prod.mk.injEq]
        constructor
        · rintro ⟨h1, h2, h3⟩
          rw [hδ c' k h1 h2] at h3
          by_cases e : c' = c ∧ k = i
          · obtain ⟨rfl, rfl⟩ := e
            rw [if_pos ⟨rfl, rfl⟩] at h3; omega
          · rw [if_neg e] at h3; exact ⟨e, h1, h2, by omega⟩
        · rintro ⟨hne, h1, h2, h3⟩
          refine ⟨h1, h2, ?_⟩
          rw [hδ c' k h1 h2, if_neg hne]; omega
      rw [this, card_erase_of_mem hci, hn]; rfl

/-- **Fine parities from merged parities.** -/
theorem fix_fineC (H : SwHypC G part lam Δ) (hE : 4 * G.edgeFinset.card ≤ Δ ^ 2)
    (hUc : 4 * (univ.filter fun u => part u = none).card ≤ Δ) (p : Fin 4 → ℕ)
    (h6 : ∀ i, (∑ v, if part v = some i then G.degree v else 0) % 2 = Δ * p i % 2)
    {g : V → V → Fin Δ} (hg : Col G g) (hm : MergedGood G part (MkC G lam Δ) p g) :
    ∃ g' : V → V → Fin Δ, Col G g' ∧ ∀ c i, (cnt G g' c (fun v => part v = some i) + p i) % 2 = 0 := by
  have hΔ := H.sw.hΔ
  set R := MkC G lam Δ
  set c0 : Fin Δ := ⟨0, by omega⟩
  obtain ⟨g', hg', hm', hb'⟩ := fix_stepC H hE hUc p c0 _ g hg hm rfl
  refine ⟨g', hg', ?_⟩
  have hgood : ∀ c i, c ≠ c0 → RepairD.rep R i ≠ i →
      (cnt G g' c (fun v => part v = some i) + p i) % 2 = 0 := by
    intro c i hc hi
    by_contra hne
    have hmem : (c, i) ∈ badN G part R p c0 g' := by
      simp only [badN, mem_filter, mem_univ, true_and]; exact ⟨hc, hi, by omega⟩
    rw [card_eq_zero] at hb'; rw [hb'] at hmem; simp at hmem
  -- the column `c₀` off the representatives, from the column sums
  have hcol : ∀ i, RepairD.rep R i ≠ i → (cnt G g' c0 (fun v => part v = some i) + p i) % 2 = 0 := by
    intro i hi
    have hsum := sum_cnt G hg' (fun v => part v = some i)
    have hs : (∑ c, (cnt G g' c (fun v => part v = some i) + p i)) % 2 = 0 := by
      rw [sum_add_distrib, hsum, Nat.add_mod, h6 i]
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      rw [← Nat.add_mod]; omega
    rw [← sum_erase_add _ _ (mem_univ c0), Nat.add_mod] at hs
    have hrest : (∑ c ∈ univ.erase c0, (cnt G g' c (fun v => part v = some i) + p i)) % 2 = 0 := by
      rw [Finset.sum_nat_mod]
      rw [sum_congr rfl (fun c hc => hgood c i (ne_of_mem_erase hc) hi)]
      simp
    rw [hrest, zero_add, Nat.mod_mod] at hs
    exact hs
  intro c i
  by_cases hi : RepairD.rep R i = i
  · -- the representative: the group sum
    have h0 := hm' c i
    have hmem : i ∈ univ.filter (fun k => RepairD.rep R k = i) := mem_filter.2 ⟨mem_univ _, hi⟩
    have hsplit := sum_erase_add (univ.filter (fun k => RepairD.rep R k = i))
      (fun k => cnt G g' c (fun v => part v = some k) + p k) hmem
    rw [← hsplit, Nat.add_mod] at h0
    have hrest : (∑ k ∈ (univ.filter (fun k => RepairD.rep R k = i)).erase i,
        (cnt G g' c (fun v => part v = some k) + p k)) % 2 = 0 := by
      rw [Finset.sum_nat_mod]
      have : ∀ k ∈ (univ.filter (fun k => RepairD.rep R k = i)).erase i,
          (cnt G g' c (fun v => part v = some k) + p k) % 2 = 0 := by
        intro k hk
        have hk1 := ne_of_mem_erase hk
        have hk2 := (mem_filter.1 (mem_of_mem_erase hk)).2
        have hkr : RepairD.rep R k ≠ k := by rw [hk2]; exact Ne.symm hk1
        by_cases hc : c = c0
        · rw [hc]; exact hcol k hkr
        · exact hgood c k hc hkr
      rw [sum_congr rfl this]; simp
    rw [hrest, zero_add, Nat.mod_mod] at h0
    exact h0
  · by_cases hc : c = c0
    · rw [hc]; exact hcol i hi
    · exact hgood c i hc hi

end GenC

end

end OverfullExplicit.Leaves.RepairA
