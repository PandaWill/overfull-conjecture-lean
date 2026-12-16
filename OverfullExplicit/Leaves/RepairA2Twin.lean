import OverfullExplicit.Leaves.RepairATwin

/-!
# Amplified repair with a free switching constant and helper factor

Generalisations of `suit_count`, `exists_helper`, `prepRound` and `toggle_marked` with
* the **helper factor** `a/b` (`b Δ ≤ a #Suit`; `5/1` as before, `25/6` for `C = 150000`) under the helper
  hypothesis `HelpHyp` (`b Δ + 3a ≤ a #Priv` at every exceptional vertex);
* the **cross-role owner count** (`card_own_cross`): under the extra twin hypothesis
  `λ(z_t) ≠ λ(m_t')`, the twins `t` whose current or earlier end owns a given vertex number at most
  `Δ` (`own_eq` + `card_role`), so both obstruction charges of `prepRound` are `12Δ`;
* the **switching constant** `C` (`C Δ < #darts`) and the backward recurrence of the four rounds as
  the hypothesis `hchain` (closed by `omega` at the instances).
-/

namespace OverfullExplicit.Leaves.RepairA

open Finset Classical
open OverfullExplicit.Leaves.B1.B1
open OverfullExplicit.Leaves.Repair
open OverfullExplicit.Leaves.Repair.RepairD
open OverfullExplicit.Leaves.Repair.RepairD.KempeB1

noncomputable section

section PrepRoundC

variable {V : Type} [Fintype V] {G : SimpleGraph V} {part : V → Option (Fin 4)} {lam : V → Fin 4}
  {Δ : ℕ}

/-- the helper hypothesis with factor `a/b`: `b Δ + 3a ≤ a #Priv` at every exceptional vertex -/
def HelpHyp (G : SimpleGraph V) (part : V → Option (Fin 4)) (lam : V → Fin 4) (Δ a b : ℕ) : Prop :=
  ∀ u, part u = none → b * Δ + 3 * a ≤ a * (univ.filter (Priv G part lam u)).card

lemma suit_countC (H : SwHyp G part lam Δ) {a b : ℕ} (hH : HelpHyp G part lam Δ a b)
    (hab1 : 4 * b * Δ + 12 * a ≤ 3 * a * Δ) (hab2 : 2 * b * Δ + 6 * a ≤ a * Δ)
    {g : V → V → Fin Δ} (hc : Col G g) (s sb p : Fin Δ) (prev : Bool) (z z' : V) :
    b * Δ ≤ a * (univ.filter (SuitR G part lam g s sb p prev z z')).card := by
  set S := (univ.filter (SuitR G part lam g s sb p prev z z')).card with hS
  by_cases hz : part z = none
  · -- exceptional: a colour on a private edge
    have h1 := card_privcol (lam := lam) (part := part) hc z (g := g)
    have h2 := hH z hz
    have h3 := card_sdiff_three (univ.filter fun h : Fin Δ => ∃ ℓ, Priv G part lam z ℓ ∧ g z ℓ = h) s sb p
    have hsub : ((univ.filter fun h : Fin Δ => ∃ ℓ, Priv G part lam z ℓ ∧ g z ℓ = h).filter
        fun h => h ≠ s ∧ h ≠ sb ∧ h ≠ p) ⊆ univ.filter (SuitR G part lam g s sb p prev z z') := by
      intro h hh
      simp only [mem_filter, mem_univ, true_and] at hh ⊢
      exact ⟨hh.2.1, hh.2.2.1, hh.2.2.2, ⟨fun _ => hh.1, fun h' => absurd hz h'⟩,
        fun _ h' => absurd hz h'⟩
    have := card_le_card hsub
    have hPS : (univ.filter (Priv G part lam z)).card ≤ S + 3 := by omega
    have := Nat.mul_le_mul_left a hPS
    nlinarith
  · have hdz := H.hlab z hz
    have ha := card_absent hc z (g := g)
    by_cases hpz : prev = true ∧ part z' ≠ none
    · have hdz' := H.hlab z' hpz.2
      have ha' := card_absent hc z' (g := g)
      have hsub : ((univ.filter fun h : Fin Δ => ¬ Cov G g h z ∧ ¬ Cov G g h z').filter
          fun h => h ≠ s ∧ h ≠ sb ∧ h ≠ p) ⊆ univ.filter (SuitR G part lam g s sb p prev z z') := by
        intro h hh
        simp only [mem_filter, mem_univ, true_and] at hh ⊢
        exact ⟨hh.2.1, hh.2.2.1, hh.2.2.2, ⟨fun h' => absurd h' hz, fun _ => hh.1.1⟩,
          fun _ _ _ => hh.1.2⟩
      have h3 := card_sdiff_three (univ.filter fun h : Fin Δ => ¬ Cov G g h z ∧ ¬ Cov G g h z') s sb p
      have hu : (univ.filter fun h : Fin Δ => ¬ Cov G g h z) ⊆
          (univ.filter fun h : Fin Δ => ¬ Cov G g h z ∧ ¬ Cov G g h z') ∪
            (univ.filter fun h : Fin Δ => Cov G g h z') := by
        intro h hh
        simp only [mem_filter, mem_univ, true_and, mem_union] at hh ⊢
        by_cases e : Cov G g h z'
        · right; exact e
        · left; exact ⟨hh, e⟩
      have h4 := (card_le_card hu).trans (card_union_le _ _)
      have h5 : (univ.filter fun h : Fin Δ => Cov G g h z').card = G.degree z' := by
        rw [card_filter_eq_ncard]; exact ncard_cov G hc z'
      have := card_le_card hsub
      have hS2 : Δ ≤ 2 * S + 6 := by omega
      have := Nat.mul_le_mul_left a hS2
      nlinarith
    · have hsub : ((univ.filter fun h : Fin Δ => ¬ Cov G g h z).filter
          fun h => h ≠ s ∧ h ≠ sb ∧ h ≠ p) ⊆ univ.filter (SuitR G part lam g s sb p prev z z') := by
        intro h hh
        simp only [mem_filter, mem_univ, true_and] at hh ⊢
        refine ⟨hh.2.1, hh.2.2.1, hh.2.2.2, ⟨fun h' => absurd h' hz, fun _ => hh.1⟩, ?_⟩
        intro hp _ hz'
        exact absurd ⟨hp, hz'⟩ hpz
      have h3 := card_sdiff_three (univ.filter fun h : Fin Δ => ¬ Cov G g h z) s sb p
      have := card_le_card hsub
      have hS3 : 3 * Δ ≤ 4 * S + 12 := by omega
      have := Nat.mul_le_mul_left a hS3
      nlinarith

/-- averaging over helpers with the factor `a/b` -/
lemma exists_helperC {ι : Type} {a b : ℕ} (T : Finset ι) (P : ι → Fin Δ → Prop) (hΔ : 0 < Δ)
    (hT : ∀ t ∈ T, b * Δ ≤ a * (univ.filter (P t)).card) :
    ∃ h, b * T.card ≤ a * (T.filter fun t => P t h).card := by
  by_contra hno
  push Not at hno
  have h1 : ∑ h : Fin Δ, a * (T.filter fun t => P t h).card < ∑ _h : Fin Δ, b * T.card :=
    sum_lt_sum_of_nonempty ⟨⟨0, hΔ⟩, mem_univ _⟩ (fun h _ => hno h)
  have h2 : ∑ h : Fin Δ, (T.filter fun t => P t h).card = ∑ t ∈ T, (univ.filter (P t)).card := by
    simp only [card_filter]; exact sum_comm
  rw [← mul_sum, h2, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
  have h3 : ∑ t ∈ T, b * Δ ≤ ∑ t ∈ T, a * (univ.filter (P t)).card := sum_le_sum hT
  rw [sum_const, smul_eq_mul, ← mul_sum] at h3
  nlinarith

/-- **the cross-role owner count**: under `λ(z_t) ≠ λ(m_t')`, the twins whose current end (or, if
`prev`, earlier end) owns `a` number at most `Δ` -/
lemma card_own_cross (H : SwHyp G part lam Δ) {Q : Type} (Tw : Finset Q) (zf mf : Q → V)
    (hadj : ∀ t ∈ Tw, G.Adj (zf t) (mf t)) (hlamne : ∀ t ∈ Tw, lam (zf t) ≠ lam (mf t))
    (hcross : ∀ t ∈ Tw, ∀ t' ∈ Tw, lam (zf t) ≠ lam (mf t'))
    (hinj : ∀ t ∈ Tw, ∀ t' ∈ Tw, zf t = zf t' → mf t = mf t' → t = t')
    (hinj' : ∀ t ∈ Tw, ∀ t' ∈ Tw, mf t = mf t' → zf t = zf t' → t = t')
    (prev : Bool) (a : V) :
    (Tw.filter fun t => Own G part lam (zf t) a ∨ (prev = true ∧ Own G part lam (mf t) a)).card ≤ Δ := by
  set S := Tw.filter fun t => Own G part lam (zf t) a ∨ (prev = true ∧ Own G part lam (mf t) a) with hSdef
  rcases S.eq_empty_or_nonempty with he | ⟨t0, ht0⟩
  · rw [he]; simp
  -- the owner `w` of `a`
  obtain ⟨ht0T, ht0o⟩ := mem_filter.1 ht0
  obtain ⟨w, m, hwm, hlw, hOw⟩ : ∃ w m, G.Adj w m ∧ lam w ≠ lam m ∧ Own G part lam w a := by
    rcases ht0o with h | h
    · exact ⟨zf t0, mf t0, hadj t0 ht0T, hlamne t0 ht0T, h⟩
    · exact ⟨mf t0, zf t0, (hadj t0 ht0T).symm, (hlamne t0 ht0T).symm, h.2⟩
  have hrole : ∀ t ∈ S, zf t = w ∨ mf t = w := by
    intro t ht
    obtain ⟨htT, hto⟩ := mem_filter.1 ht
    rcases hto with h | h
    · exact Or.inl (own_eq H (hadj t htT) (hlamne t htT) hwm hlw h hOw)
    · exact Or.inr (own_eq H (hadj t htT).symm (hlamne t htT).symm hwm hlw h.2 hOw)
  have hsub : S ⊆ Tw.filter (fun t => zf t = w) ∪ Tw.filter (fun t => mf t = w) := by
    intro t ht
    have htT := (mem_filter.1 ht).1
    rcases hrole t ht with h | h
    · exact mem_union_left _ (mem_filter.2 ⟨htT, h⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨htT, h⟩)
  by_cases hz : ∃ t1 ∈ Tw, zf t1 = w
  · obtain ⟨t1, ht1, he1⟩ := hz
    have hm : Tw.filter (fun t => mf t = w) = ∅ := by
      rw [filter_eq_empty_iff]
      intro t ht he
      exact hcross t1 ht1 t ht (by rw [he1, he])
    rw [hm, union_empty] at hsub
    exact (card_le_card hsub).trans (card_role H Tw zf mf hadj hinj w)
  · push Not at hz
    have hz' : Tw.filter (fun t => zf t = w) = ∅ := by
      rw [filter_eq_empty_iff]; exact hz
    rw [hz', empty_union] at hsub
    exact (card_le_card hsub).trans
      (card_role H Tw mf zf (fun t ht => (hadj t ht).symm) hinj' w)

set_option maxHeartbeats 2000000 in
/-- **A preparation round** with the helper factor `a/b` and the cross-role charge `12Δ`. -/
theorem prepRoundC (H : SwHyp G part lam Δ) {a b : ℕ} (hH : HelpHyp G part lam Δ a b)
    (hab1 : 4 * b * Δ + 12 * a ≤ 3 * a * Δ) (hab2 : 2 * b * Δ + 6 * a ≤ a * Δ)
    {g : V → V → Fin Δ} (hc : Col G g) {s sb : Fin Δ}
    (hssb : s ≠ sb) {Q : Type} (Tw : Finset Q) (zf mf : Q → V) (pf : Q → Fin Δ) (prev : Bool)
    (hadj : ∀ t ∈ Tw, G.Adj (zf t) (mf t)) (hlamne : ∀ t ∈ Tw, lam (zf t) ≠ lam (mf t))
    (hcross : ∀ t ∈ Tw, ∀ t' ∈ Tw, lam (zf t) ≠ lam (mf t'))
    (hinj : ∀ t ∈ Tw, ∀ t' ∈ Tw, zf t = zf t' → mf t = mf t' → t = t')
    (hinj' : ∀ t ∈ Tw, ∀ t' ∈ Tw, mf t = mf t' → zf t = zf t' → t = t')
    (hps : ∀ t ∈ Tw, pf t ≠ s)
    (hprev : prev = true → ∀ t ∈ Tw, Prep G part lam g s (mf t)) (Ucard : ℕ)
    (hUc : (univ.filter fun u => part u = none).card ≤ Ucard) :
    ∃ g', Col G g' ∧ SamePar G part g g' ∧ ∃ Tw' ⊆ Tw,
      b * Tw.card ≤ a * ((if prev then 4 else 2) * Tw'.card +
        (12 * Δ + if prev then 4 * Ucard else 0)) ∧
      ∀ t ∈ Tw', Prep G part lam g' s (zf t) ∧ (prev = true → Prep G part lam g' s (mf t)) ∧
        (∀ x y, g x y = pf t → g' x y = pf t) ∧
        (∀ v, Prep G part lam g sb v → Prep G part lam g' sb v) := by
  have hΔ := H.hΔ
  obtain ⟨h, hh⟩ := exists_helperC Tw (fun t h => SuitR G part lam g s sb (pf t) prev (zf t) (mf t) h)
    (by omega) (fun t _ => suit_countC H hH hab1 hab2 hc s sb (pf t) prev (zf t) (mf t))
  set Ts := Tw.filter (fun t => SuitR G part lam g s sb (pf t) prev (zf t) (mf t) h) with hTs
  have hTsT : Ts ⊆ Tw := filter_subset _ _
  have hsuit : ∀ t ∈ Ts, SuitR G part lam g s sb (pf t) prev (zf t) (mf t) h :=
    fun t ht => (mem_filter.1 ht).2
  rcases Ts.eq_empty_or_nonempty with hemp | ⟨t0, ht0⟩
  · refine ⟨g, hc, SamePar.refl _ _ _, ∅, empty_subset _, ?_, fun t ht => absurd ht (by simp)⟩
    rw [hemp, card_empty, mul_zero] at hh; exact hh.trans (Nat.zero_le _)
  have hsh : s ≠ h := (hsuit t0 ht0).1.symm
  set tgt : Q → Option V := fun t => tgtE G part lam g s h (zf t) with htgtdef
  set prot : Q → Option V := fun t => if prev then protE G part lam g s h (zf t) (mf t) else none
    with hprotdef
  -- the requested ends are ends
  have htgt : ∀ t ∈ Ts, ∀ a, tgt t = some a → IsEnd G g s h a := by
    intro t ht a ha
    obtain ⟨-, h1, h2⟩ := tgtE_own ha
    have hS := (hsuit t ht).2.2.2.1
    by_cases hz : part (zf t) = none
    · obtain ⟨hp, he⟩ := h1 hz
      exact priv_end hc hsh hp (Or.inl he)
    · obtain ⟨rfl, hcs⟩ := h2 hz
      exact Or.inl ⟨hcs, hS.2 hz⟩
  have hprot : ∀ t ∈ Ts, ∀ a, prot t = some a → IsEnd G g s h a := by
    intro t ht a ha
    by_cases hp : prev = true
    · simp only [hprotdef, hp, if_true] at ha
      obtain ⟨-, h1, h2⟩ := protE_own ha
      have hP := hprev hp t (hTsT ht)
      by_cases hz : part (mf t) = none
      · obtain ⟨hp', he⟩ := h1 hz
        exact priv_end hc hsh hp' (Or.inr he)
      · obtain ⟨rfl, -, hch⟩ := h2 hz
        exact Or.inr ⟨hch, hP.2 hz⟩
    · simp only [hprotdef, hp, if_false] at ha
      simp at ha
  have hk : ∀ t ∈ Ts, (tgt t).toFinset.card + (prot t).toFinset.card ≤ (if prev then 2 else 1) := by
    intro t _
    have h1 : (tgt t).toFinset.card ≤ 1 := by cases tgt t <;> simp
    by_cases hp : prev = true
    · have h2 : (prot t).toFinset.card ≤ 1 := by cases prot t <;> simp
      simp only [hp, if_true]; omega
    · have h2 : prot t = none := by simp [hprotdef, hp]
      simp only [h2, Option.toFinset_none, card_empty, hp, if_false]
      simp only [Bool.not_eq_true] at hp
      rw [hp] at *; simp only [Bool.false_eq_true, if_false]; omega
  -- obstruction counts
  have hown_t : ∀ t a, tgt t = some a → Own G part lam (zf t) a := fun t a ha => (tgtE_own ha).1
  have hown_p : ∀ t a, prot t = some a → Own G part lam (mf t) a := by
    intro t a ha
    by_cases hp : prev = true
    · simp only [hprotdef, hp, if_true] at ha; exact (protE_own ha).1
    · simp [hprotdef, hp] at ha
  have hB : ∀ B : Finset V, B.card ≤ 12 →
      (Ts.filter fun t => (∃ a ∈ B, tgt t = some a) ∨ (∃ a ∈ B, prot t = some a)).card ≤ 12 * Δ := by
    intro B hBc
    have hsub : (Ts.filter fun t => (∃ a ∈ B, tgt t = some a) ∨ (∃ a ∈ B, prot t = some a)) ⊆
        B.biUnion (fun a => Tw.filter (fun t => Own G part lam (zf t) a ∨
          (prev = true ∧ Own G part lam (mf t) a))) := by
      intro t ht
      rw [mem_filter] at ht
      simp only [mem_biUnion]
      rcases ht.2 with ⟨a, ha, he⟩ | ⟨a, ha, he⟩
      · exact ⟨a, ha, mem_filter.2 ⟨hTsT ht.1, Or.inl (hown_t t a he)⟩⟩
      · refine ⟨a, ha, mem_filter.2 ⟨hTsT ht.1, Or.inr ⟨?_, hown_p t a he⟩⟩⟩
        by_contra hp
        simp [hprotdef, hp] at he
    refine (card_le_card hsub).trans ((card_biUnion_le).trans ?_)
    have hper : ∀ a ∈ B, (Tw.filter (fun t => Own G part lam (zf t) a ∨
        (prev = true ∧ Own G part lam (mf t) a))).card ≤ Δ :=
      fun a _ => card_own_cross H Tw zf mf hadj hlamne hcross hinj hinj' prev a
    refine (sum_le_sum hper).trans ?_
    rw [sum_const, smul_eq_mul]
    nlinarith
  have hP : (Ts.filter fun t => ∃ a a', tgt t = some a ∧ prot t = some a' ∧
      (a' = a ∨ a' = iota G g s h a)).card ≤ (if prev then 4 * Ucard else 0) := by
    by_cases hp : prev = true
    swap
    · have : (Ts.filter fun t => ∃ a a', tgt t = some a ∧ prot t = some a' ∧
          (a' = a ∨ a' = iota G g s h a)) = ∅ := by
        rw [filter_eq_empty_iff]
        rintro t - ⟨a, a', -, ha', -⟩
        simp [hprotdef, hp] at ha'
      rw [this]; simp
    simp only [hp, if_true]
    set O := Ts.filter fun t => ∃ a a', tgt t = some a ∧ prot t = some a' ∧
      (a' = a ∨ a' = iota G g s h a) with hO
    set L := univ.filter fun ℓ => ∃ u, part u = none ∧ Priv G part lam u ℓ ∧ (g u ℓ = s ∨ g u ℓ = h)
      with hL
    have hLc : L.card ≤ 2 * (univ.filter fun u => part u = none).card := card_privL H hc s h
    have hmaps : ∀ t ∈ O, (tgt t).getD (zf t) ∈ L ∪ L.image (iota G g s h) := by
      intro t ht
      obtain ⟨htTs, a, a', ha, ha', hpath⟩ := mem_filter.1 ht
      rw [ha, Option.getD_some]
      have hae := htgt t htTs a ha
      by_cases hz : part (zf t) = none
      · obtain ⟨hpz, he⟩ := (tgtE_own ha).2.1 hz
        exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, zf t, hz, hpz, Or.inr he⟩)
      · -- then the earlier end is exceptional
        simp only [hprotdef, hp, if_true] at ha'
        have hm : part (mf t) = none := by
          by_contra hm
          exact hz ((protE_own ha').2.2 hm).2.1
        obtain ⟨hpm, he⟩ := (protE_own ha').2.1 hm
        have ha'L : a' ∈ L := mem_filter.2 ⟨mem_univ _, mf t, hm, hpm, Or.inl he⟩
        rcases hpath with e | e
        · rw [← e]; exact mem_union_left _ ha'L
        · apply mem_union_right
          rw [mem_image]
          exact ⟨a', ha'L, by rw [e, iota_inv hc hsh hae]⟩
    have hinjO : ∀ t1 ∈ O, ∀ t2 ∈ O, (tgt t1).getD (zf t1) = (tgt t2).getD (zf t2) → t1 = t2 := by
      intro t1 h1 t2 h2 he
      obtain ⟨h1T, a1, a1', ha1, ha1', hp1⟩ := mem_filter.1 h1
      obtain ⟨h2T, a2, a2', ha2, ha2', hp2⟩ := mem_filter.1 h2
      rw [ha1, ha2, Option.getD_some, Option.getD_some] at he
      subst he
      have t1T := hTsT h1T
      have t2T := hTsT h2T
      have hz : zf t1 = zf t2 := own_eq H (hadj t1 t1T) (hlamne t1 t1T) (hadj t2 t2T) (hlamne t2 t2T)
        (hown_t t1 _ ha1) (hown_t t2 _ ha2)
      -- the protected ends are both the partner of the target end
      have k1 : a1' = iota G g s h a1 := by
        rcases hp1 with e | e
        · exfalso; rw [e] at ha1'
          exact own_cross H (hadj t1 t1T) (hlamne t1 t1T) (hown_t t1 _ ha1) (hown_p t1 _ ha1')
        · exact e
      have k2 : a2' = iota G g s h a1 := by
        rcases hp2 with e | e
        · exfalso; rw [e] at ha2'
          exact own_cross H (hadj t2 t2T) (hlamne t2 t2T) (hown_t t2 _ ha2) (hown_p t2 _ ha2')
        · exact e
      have hm : mf t1 = mf t2 := own_eq H (hadj t1 t1T).symm (hlamne t1 t1T).symm (hadj t2 t2T).symm
        (hlamne t2 t2T).symm (hown_p t1 _ ha1') (by rw [k1, ← k2]; exact hown_p t2 _ ha2')
      exact hinj t1 t1T t2 t2T hz hm
    have := card_le_card_of_injOn (fun t => (tgt t).getD (zf t)) hmaps hinjO
    have h2 := card_union_le L (L.image (iota G g s h))
    have h3 := card_image_le (s := L) (f := iota G g s h)
    omega
  -- the round
  obtain ⟨F, hcolF, hparF, T', hT'Ts, hcard, hsucc⟩ := round hc part
    (fun a ha => end_lab H hc ha) hsh Ts tgt prot htgt hprot
    (12 * Δ) (if prev then 4 * Ucard else 0) (if prev then 2 else 1) hk hB hP
  refine ⟨sw g s h F, hcolF, hparF, T', hT'Ts.trans hTsT, ?_, ?_⟩
  · have e1 : 2 ^ (if prev then 2 else 1) = (if prev then 4 else 2) := by split_ifs <;> rfl
    rw [e1] at hcard
    have hh' : b * Tw.card ≤ a * Ts.card := hh
    refine hh'.trans (Nat.mul_le_mul_left a ?_)
    split_ifs at hcard ⊢ <;> omega
  · intro t ht
    have htTs := hT'Ts ht
    have hS := hsuit t htTs
    obtain ⟨hs1, hs2, hs3, hS4, hS5⟩ := hS
    obtain ⟨hF1, hF2⟩ := hsucc t ht
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- the current end is prepared
      by_cases hz : part (zf t) = none
      · obtain ⟨a, ha⟩ := tgtE_some (s := s) hz hS4
        obtain ⟨hpa, hea⟩ := (tgtE_own ha).2.1 hz
        refine ⟨fun _ => ⟨a, hpa, ?_⟩, fun h' => absurd hz h'⟩
        have hFa := hF1 a ha
        have e1 : sw g s h F a (zf t) = s := by
          simp only [sw, if_pos hFa]
          rw [hc.1 a (zf t) hpa.1.symm, hea, Equiv.swap_apply_right]
        rw [hcolF.1 (zf t) a hpa.1]; exact e1
      · refine ⟨fun h' => absurd h' hz, fun _ => ?_⟩
        by_cases hcs : Cov G g s (zf t)
        · have ht' : tgt t = some (zf t) := by
            simp only [htgtdef, tgtE, if_neg hz, if_pos hcs]
          have hFz := hF1 _ ht'
          rw [sw_cov, if_pos hFz, Equiv.swap_apply_left]
          exact hS4.2 hz
        · exact sw_cov_both F hcs (hS4.2 hz)
    · -- the earlier end stays prepared
      intro hp
      have hP0 := hprev hp t (hTsT htTs)
      by_cases hm : part (mf t) = none
      · obtain ⟨a, ha⟩ := protE_some (h := h) (z := zf t) hm hP0
        obtain ⟨hpa, hea⟩ := (protE_own ha).2.1 hm
        have hpr : prot t = some a := by simp only [hprotdef, hp, if_true]; exact ha
        have hFa := hF2 a hpr
        refine ⟨fun _ => ⟨a, hpa, ?_⟩, fun h' => absurd hm h'⟩
        have e1 : sw g s h F a (mf t) = s := by
          simp only [sw, if_neg hFa]
          rw [hc.1 a (mf t) hpa.1.symm, hea]
        rw [hcolF.1 (mf t) a hpa.1]; exact e1
      · refine ⟨fun h' => absurd h' hm, fun _ => ?_⟩
        by_cases hz : part (zf t) = none
        · by_cases hch : Cov G g h (mf t)
          · have hpr : prot t = some (mf t) := by
              simp only [hprotdef, hp, if_true]; exact protE_some' hm hz hch
            have hFm := hF2 _ hpr
            rw [sw_cov, if_neg hFm]; exact hP0.2 hm
          · exact sw_cov_both F (hP0.2 hm) hch
        · exact sw_cov_both F (hP0.2 hm) (hS5 hp hz hm)
    · intro x y he
      exact sw_edge_other F (hps t (hTsT htTs)) (Ne.symm hs3) he
    · intro v hv
      exact prep_other hc F (Ne.symm hssb) (fun e => hs2 e.symm) hv

end PrepRoundC

section MarkedC

variable {V : Type} [Fintype V] {G : SimpleGraph V} {part : V → Option (Fin 4)} {lam : V → Fin 4}
  {Δ : ℕ}

set_option maxHeartbeats 4000000 in
/-- **The switching lemma** for a marked pair with the switching constant `C` and the helper factor
`a/b`: more than `C Δ` darts from `i` to `j` let the four parities `(i,b), (j,b), (i,c), (j,c)` be
toggled, provided the backward recurrence `hchain` of the four rounds is contradictory. -/
theorem toggle_markedC (C : ℕ) {a b' : ℕ} (H : SwHyp G part lam Δ) (hH : HelpHyp G part lam Δ a b')
    (hab1 : 4 * b' * Δ + 12 * a ≤ 3 * a * Δ) (hab2 : 2 * b' * Δ + 6 * a ≤ a * Δ)
    (hchain : ∀ T0 T1 T2 T3 : ℕ, b' * T0 ≤ a * (2 * T1 + 12 * Δ) → b' * T1 ≤ a * (4 * T2 + 13 * Δ) →
      b' * T2 ≤ a * (2 * T3 + 12 * Δ) → b' * T3 ≤ a * (13 * Δ) → C * Δ ≤ 2 * T0 + 2 * Δ + 102 → False)
    {g : V → V → Fin Δ} (hc : Col G g) {i j : Fin 4}
    (hij : i ≠ j) {b c : Fin Δ} (hbc : b ≠ c)
    (hmark : C * Δ < (darts G lam i j).card) (hE : 4 * G.edgeFinset.card ≤ Δ ^ 2)
    (hUc : 4 * (univ.filter fun u => part u = none).card ≤ Δ) :
    ∃ g', Col G g' ∧ ∀ c' l, cnt G g' c' (fun v => part v = some l) % 2 =
      (cnt G g c' (fun v => part v = some l) +
        if (c' = b ∨ c' = c) ∧ (l = i ∨ l = j) then 1 else 0) % 2 := by
  have hΔ := H.hΔ
  -- balance
  obtain ⟨g0, hc0, hpar0, hbal⟩ := balance part hc (G := G)
  have hsmall : ∀ p, covn G g0 p ≤ Δ / 2 + 51 := by
    intro p
    have h1 := covn_le_avg hc0 hbal p
    have h2 : Δ * covn G g0 p ≤ Δ * (Δ / 2 + 51) := by
      have : 2 * G.edgeFinset.card ≤ Δ * (Δ / 2) + Δ := by
        have := Nat.div_add_mod Δ 2
        have : Δ ^ 2 = Δ * Δ := by ring
        nlinarith [Nat.mod_lt Δ (show 0 < 2 by norm_num)]
      calc Δ * covn G g0 p ≤ 2 * G.edgeFinset.card + 50 * Δ := h1
        _ ≤ Δ * (Δ / 2) + Δ + 50 * Δ := by omega
        _ = Δ * (Δ / 2 + 51) := by ring
    exact Nat.le_of_mul_le_mul_left h2 (by omega)
  -- the darts and the twins
  obtain ⟨d0, -⟩ : (darts G lam i j).Nonempty := by
    rw [← card_pos]; omega
  set Q := Σ _ : Fin Δ, ℕ
  set Tw : Finset Q := (univ.filter fun p : Fin Δ => p ≠ b ∧ p ≠ c).sigma
    (fun p => range (((dartsC G lam g0 i j) p).card / 2)) with hTw
  have hmemTw : ∀ t ∈ Tw, t.1 ≠ b ∧ t.1 ≠ c ∧ 2 * t.2 + 1 < ((dartsC G lam g0 i j) t.1).card := by
    intro t ht
    rw [hTw, mem_sigma, mem_filter, mem_range] at ht
    refine ⟨ht.1.2.1, ht.1.2.2, ?_⟩
    have := Nat.div_mul_le_self ((dartsC G lam g0 i j) t.1).card 2
    omega
  set e1 : Q → V × V := fun t => (dartN G lam g0 i j d0) t.1 (2 * t.2)
  set e2 : Q → V × V := fun t => (dartN G lam g0 i j d0) t.1 (2 * t.2 + 1)
  have he1 : ∀ t ∈ Tw, e1 t ∈ (dartsC G lam g0 i j) t.1 := fun t ht => dartN_mem (by have := hmemTw t ht; omega)
  have he2 : ∀ t ∈ Tw, e2 t ∈ (dartsC G lam g0 i j) t.1 := fun t ht => dartN_mem (hmemTw t ht).2.2
  have hD : ∀ {d : V × V} {p : Fin Δ}, d ∈ (dartsC G lam g0 i j) p → G.Adj d.1 d.2 ∧ lam d.1 = i ∧ lam d.2 = j ∧
      g0 d.1 d.2 = p := by
    intro d p hd
    simp only [dartsC, darts, mem_filter, mem_univ, true_and] at hd
    exact ⟨hd.1.1, hd.1.2.1, hd.1.2.2, hd.2⟩
  have hinj1 : ∀ t ∈ Tw, ∀ t' ∈ Tw, e1 t = e1 t' → t = t' := by
    intro t ht t' ht' he
    obtain ⟨hp, hn⟩ := dartN_inj (by have := hmemTw t ht; omega) (by have := hmemTw t' ht'; omega) he
    obtain ⟨p, n⟩ := t; obtain ⟨p', n'⟩ := t'
    simp only at hp hn; subst hp
    have : n = n' := by omega
    subst this; rfl
  have hinj2 : ∀ t ∈ Tw, ∀ t' ∈ Tw, e2 t = e2 t' → t = t' := by
    intro t ht t' ht' he
    obtain ⟨hp, hn⟩ := dartN_inj (hmemTw t ht).2.2 (hmemTw t' ht').2.2 he
    obtain ⟨p, n⟩ := t; obtain ⟨p', n'⟩ := t'
    simp only at hp hn; subst hp
    have : n = n' := by omega
    subst this; rfl
  have hne12 : ∀ t ∈ Tw, e1 t ≠ e2 t := by
    intro t ht he
    have := (dartN_inj (by have := hmemTw t ht; omega) (hmemTw t ht).2.2 he).2
    omega
  -- the number of twins
  have hcardTw : C * Δ ≤ 2 * Tw.card + 2 * Δ + 102 := by
    have hsum : (darts G lam i j).card = ∑ p : Fin Δ, ((dartsC G lam g0 i j) p).card := by
      rw [card_eq_sum_card_fiberwise (f := fun d => g0 d.1 d.2) (t := univ) (fun _ _ => mem_univ _)]
      rfl
    have hTwc : Tw.card = ∑ p ∈ univ.filter (fun p : Fin Δ => p ≠ b ∧ p ≠ c), ((dartsC G lam g0 i j) p).card / 2 := by
      rw [hTw, card_sigma]; simp
    have hsplit : ∑ p : Fin Δ, ((dartsC G lam g0 i j) p).card ≤
        ∑ p ∈ univ.filter (fun p : Fin Δ => p ≠ b ∧ p ≠ c), (2 * (((dartsC G lam g0 i j) p).card / 2) + 1) +
          (((dartsC G lam g0 i j) b).card + ((dartsC G lam g0 i j) c).card) := by
      rw [← sum_filter_add_sum_filter_not univ (fun p : Fin Δ => p ≠ b ∧ p ≠ c)]
      apply add_le_add
      · apply sum_le_sum; intro p _; have := Nat.div_add_mod ((dartsC G lam g0 i j) p).card 2
        have := Nat.mod_lt ((dartsC G lam g0 i j) p).card (show 0 < 2 by norm_num); omega
      · have hsub : univ.filter (fun p : Fin Δ => ¬ (p ≠ b ∧ p ≠ c)) ⊆ {b, c} := by
          intro p hp
          simp only [mem_filter, mem_univ, true_and, not_and_or, not_not] at hp
          rcases hp with rfl | rfl <;> simp
        calc ∑ p ∈ univ.filter (fun p : Fin Δ => ¬ (p ≠ b ∧ p ≠ c)), ((dartsC G lam g0 i j) p).card
            ≤ ∑ p ∈ ({b, c} : Finset (Fin Δ)), ((dartsC G lam g0 i j) p).card := sum_le_sum_of_subset hsub
          _ = ((dartsC G lam g0 i j) b).card + ((dartsC G lam g0 i j) c).card := by rw [sum_pair hbc]
    have hb := (card_dartsC_le hc0 i j b (lam := lam)).trans (hsmall b)
    have hc' := (card_dartsC_le hc0 i j c (lam := lam)).trans (hsmall c)
    rw [sum_add_distrib, ← mul_sum, ← hTwc] at hsplit
    have h1 : ∑ p ∈ univ.filter (fun p : Fin Δ => p ≠ b ∧ p ≠ c), 1 ≤ Δ := by
      rw [sum_const, smul_eq_mul, mul_one]
      exact (card_filter_le _ _).trans (by simp)
    have : Δ / 2 ≤ Δ := Nat.div_le_self _ _
    omega
  -- the twin data
  set x1 : Q → V := fun t => (e1 t).1
  set y1 : Q → V := fun t => (e1 t).2
  set x2 : Q → V := fun t => (e2 t).1
  set y2 : Q → V := fun t => (e2 t).2
  have hU4 : (univ.filter fun u => part u = none).card ≤ Δ / 4 := by omega
  have hlne : ∀ t ∈ Tw, lam (x1 t) ≠ lam (y1 t) ∧ lam (x2 t) ≠ lam (y2 t) := by
    intro t ht
    obtain ⟨-, a1, b1, -⟩ := hD (he1 t ht)
    obtain ⟨-, a2, b2, -⟩ := hD (he2 t ht)
    exact ⟨by simp only [x1, y1]; rw [a1, b1]; exact hij, by simp only [x2, y2]; rw [a2, b2]; exact hij⟩
  have hcr1 : ∀ t ∈ Tw, ∀ t' ∈ Tw, lam (x1 t) ≠ lam (y1 t') := by
    intro t ht t' ht'
    obtain ⟨-, a1, -, -⟩ := hD (he1 t ht)
    obtain ⟨-, -, b1, -⟩ := hD (he1 t' ht')
    simp only [x1, y1]; rw [a1, b1]; exact hij
  have hcr2 : ∀ t ∈ Tw, ∀ t' ∈ Tw, lam (y1 t) ≠ lam (x1 t') := fun t ht t' ht' e =>
    hcr1 t' ht' t ht e.symm
  have hcr3 : ∀ t ∈ Tw, ∀ t' ∈ Tw, lam (x2 t) ≠ lam (y2 t') := by
    intro t ht t' ht'
    obtain ⟨-, a1, -, -⟩ := hD (he2 t ht)
    obtain ⟨-, -, b1, -⟩ := hD (he2 t' ht')
    simp only [x2, y2]; rw [a1, b1]; exact hij
  have hcr4 : ∀ t ∈ Tw, ∀ t' ∈ Tw, lam (y2 t) ≠ lam (x2 t') := fun t ht t' ht' e =>
    hcr3 t' ht' t ht e.symm
  -- round 1: `x1` for `b`
  obtain ⟨g1, hc1, hpar1, Tw1, hTw1, hcard1, hs1⟩ := prepRoundC H hH hab1 hab2 hc0 hbc Tw x1 y1 (fun t => t.1) false
    (fun t ht => (hD (he1 t ht)).1) (fun t ht => (hlne t ht).1) hcr1
    (fun t ht t' ht' h1 h2 => hinj1 t ht t' ht' (Prod.ext h1 h2))
    (fun t ht t' ht' h1 h2 => hinj1 t ht t' ht' (Prod.ext h2 h1))
    (fun t ht => (hmemTw t ht).1) (by simp) (Δ / 4) hU4
  -- round 2: `y1` for `b`, keeping `x1`
  obtain ⟨g2, hc2, hpar2, Tw2, hTw2, hcard2, hs2⟩ := prepRoundC H hH hab1 hab2 hc1 hbc Tw1 y1 x1 (fun t => t.1) true
    (fun t ht => (hD (he1 t (hTw1 ht))).1.symm) (fun t ht => (hlne t (hTw1 ht)).1.symm)
    (fun t ht t' ht' => hcr2 t (hTw1 ht) t' (hTw1 ht'))
    (fun t ht t' ht' h1 h2 => hinj1 t (hTw1 ht) t' (hTw1 ht') (Prod.ext h2 h1))
    (fun t ht t' ht' h1 h2 => hinj1 t (hTw1 ht) t' (hTw1 ht') (Prod.ext h1 h2))
    (fun t ht => (hmemTw t (hTw1 ht)).1) (fun _ t ht => (hs1 t ht).1) (Δ / 4) hU4
  -- round 3: `x2` for `c`
  obtain ⟨g3, hc3, hpar3, Tw3, hTw3, hcard3, hs3⟩ := prepRoundC H hH hab1 hab2 hc2 (Ne.symm hbc) Tw2 x2 y2
    (fun t => t.1) false
    (fun t ht => (hD (he2 t (hTw1 (hTw2 ht)))).1) (fun t ht => (hlne t (hTw1 (hTw2 ht))).2)
    (fun t ht t' ht' => hcr3 t (hTw1 (hTw2 ht)) t' (hTw1 (hTw2 ht')))
    (fun t ht t' ht' h1 h2 => hinj2 t (hTw1 (hTw2 ht)) t' (hTw1 (hTw2 ht')) (Prod.ext h1 h2))
    (fun t ht t' ht' h1 h2 => hinj2 t (hTw1 (hTw2 ht)) t' (hTw1 (hTw2 ht')) (Prod.ext h2 h1))
    (fun t ht => (hmemTw t (hTw1 (hTw2 ht))).2.1) (by simp) (Δ / 4) hU4
  -- round 4: `y2` for `c`, keeping `x2`
  obtain ⟨g4, hc4, hpar4, Tw4, hTw4, hcard4, hs4⟩ := prepRoundC H hH hab1 hab2 hc3 (Ne.symm hbc) Tw3 y2 x2
    (fun t => t.1) true
    (fun t ht => (hD (he2 t (hTw1 (hTw2 (hTw3 ht))))).1.symm)
    (fun t ht => (hlne t (hTw1 (hTw2 (hTw3 ht)))).2.symm)
    (fun t ht t' ht' => hcr4 t (hTw1 (hTw2 (hTw3 ht))) t' (hTw1 (hTw2 (hTw3 ht'))))
    (fun t ht t' ht' h1 h2 => hinj2 t (hTw1 (hTw2 (hTw3 ht))) t' (hTw1 (hTw2 (hTw3 ht'))) (Prod.ext h2 h1))
    (fun t ht t' ht' h1 h2 => hinj2 t (hTw1 (hTw2 (hTw3 ht))) t' (hTw1 (hTw2 (hTw3 ht'))) (Prod.ext h1 h2))
    (fun t ht => (hmemTw t (hTw1 (hTw2 (hTw3 ht)))).2.1) (fun _ t ht => (hs3 t ht).1) (Δ / 4) hU4
  -- a twin survives
  obtain ⟨t, ht⟩ : Tw4.Nonempty := by
    rw [← card_pos]
    by_contra h0
    have h0' : Tw4.card = 0 := by omega
    simp only [if_true, Bool.false_eq_true, if_false] at hcard1 hcard2 hcard3 hcard4
    rw [h0'] at hcard4
    have hq : 4 * (Δ / 4) ≤ Δ := Nat.mul_div_le Δ 4
    exact hchain Tw.card Tw1.card Tw2.card Tw3.card
      (hcard1.trans (Nat.mul_le_mul_left a (by omega)))
      (hcard2.trans (Nat.mul_le_mul_left a (by omega)))
      (hcard3.trans (Nat.mul_le_mul_left a (by omega)))
      (hcard4.trans (Nat.mul_le_mul_left a (by omega))) hcardTw
  have ht3 := hTw4 ht
  have ht2 := hTw3 ht3
  have ht1 := hTw2 ht2
  have ht0 := hTw1 ht1
  obtain ⟨hD1a, hD1b, hD1c, hD1d⟩ := hD (he1 t ht0)
  obtain ⟨hD2a, hD2b, hD2c, hD2d⟩ := hD (he2 t ht0)
  -- the preparations at the end
  have P1 : Prep G part lam g4 b (x1 t) :=
    (hs4 t ht).2.2.2 _ ((hs3 t ht3).2.2.2 _ ((hs2 t ht2).2.1 rfl))
  have P2 : Prep G part lam g4 b (y1 t) :=
    (hs4 t ht).2.2.2 _ ((hs3 t ht3).2.2.2 _ (hs2 t ht2).1)
  have P3 : Prep G part lam g4 c (x2 t) := (hs4 t ht).2.1 rfl
  have P4 : Prep G part lam g4 c (y2 t) := (hs4 t ht).1
  have E1 : g4 (x1 t) (y1 t) = t.1 :=
    (hs4 t ht).2.2.1 _ _ ((hs3 t ht3).2.2.1 _ _ ((hs2 t ht2).2.2.1 _ _ ((hs1 t ht1).2.2.1 _ _ hD1d)))
  have E2 : g4 (x2 t) (y2 t) = t.1 :=
    (hs4 t ht).2.2.1 _ _ ((hs3 t ht3).2.2.1 _ _ ((hs2 t ht2).2.2.1 _ _ ((hs1 t ht1).2.2.1 _ _ hD2d)))
  have hm := hmemTw t ht0
  obtain ⟨g5, hc5, hpar5⟩ := toggle_twin H hc4 hbc hm.1 hm.2.1 hij hD1a hD2a hD1b hD1c hD2b hD2c E1 E2
    (hne12 t ht0) P1 P2 P3 P4
  refine ⟨g5, hc5, fun c' l => ?_⟩
  rw [hpar5 c' l, Nat.add_mod, hpar4 c' l, hpar3 c' l, hpar2 c' l, hpar1 c' l, hpar0 c' l,
    ← Nat.add_mod]

end MarkedC

end

end OverfullExplicit.Leaves.RepairA
