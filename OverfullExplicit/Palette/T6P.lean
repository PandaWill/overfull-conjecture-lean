import OverfullExplicit.Palette.T8A
import OverfullExplicit.Palette.T8PIter

/-!
# T6 with the prepaid budget

* `TPP`, `exists_trailP`: the one-trail construction with **class-aware** exclusions:
  the next vertex of a trail lies in a fixed class, so an excluded *element* excludes at most one
  candidate, and vertex and colour exclusions are counted separately (`nV`, `nC`).  The pools
  `pV`, `pC` are exact (no `3/4`).
* `chi6`: the prepaid charge after `k` trails,
  `χ6 k e = ω_e · Σ_{x ↦ e} Dinc x + Σ_r (1 + w_r ω_e) · #ends(r, e) + Σ_{free positions (r,i) at e} 2 (1 + w_r ω_e)`,
  with `w_r = #{f | r ∈ mem f}` and `ω_e = 1` at vertices, `(L-1)/2` at colours.
* `InvKP`: `InvK` (with the trivial free bound `6 nR`) plus the cap `χ6 ≤ cap6` and the
  restriction of the interior vertices (`h v ≤ hstar`).
-/

namespace OverfullExplicit.Palette

open Finset
open scoped Classical

noncomputable section
namespace T8
namespace E4

variable {V : Type} [Fintype V]

/-! ### class-aware trail construction -/
section TrailBuildP
variable (S : Setting V)

/-- the kind of an element: a vertex (`inl`) or a colour (`inr`) -/
def isV (e : V ⊕ Fin S.Δ) : Prop := ∃ v, e = Sum.inl v

/-- a vertex element whose vertex satisfies `P` (used with `P = inA`, `inB`: per-side exclusions) -/
def isVP (P : V → Prop) (e : V ⊕ Fin S.Δ) : Prop := ∃ v, e = Sum.inl v ∧ P v

/-- hypotheses of the class-aware one-trail construction -/
structure TPP (Fb : Finset (V ⊕ Fin S.Δ)) (Ub : Finset (FV V S.Δ × FV V S.Δ))
    (Lf : FV V S.Δ × FV V S.Δ → Prop) (BL UB nV nC pV pC : ℝ) : Prop where
  lf1 : ∀ z, (#(univ.filter fun z' => Lf (z, z')) : ℝ) ≤ BL
  lf2 : ∀ z, (#(univ.filter fun z' => Lf (z', z)) : ℝ) ≤ BL
  load : ∀ e : V ⊕ Fin S.Δ, (#(Ub.filter fun a => e = el a.1 ∨ e = el a.2) : ℝ) ≤ UB
  fA : (#(Fb.filter fun e => isVP S S.inA e) : ℝ) ≤ nV
  fB : (#(Fb.filter fun e => isVP S S.inB e) : ℝ) ≤ nV
  fC : (#(Fb.filter fun e => ¬ isV S e) : ℝ) ≤ nC
  p1V : ∀ z, S.Valid z → cls z ≠ 1 → pV ≤ (#(univ.filter fun z' => S.Arc (z, z')) : ℝ)
  p1C : ∀ z, S.Valid z → cls z = 1 → pC ≤ (#(univ.filter fun z' => S.Arc (z, z')) : ℝ)
  p2V : ∀ z t, S.Valid z → S.Valid t → cls t = (cls z + 2) % 3 → cls z ≠ 1 →
    pV ≤ (#(univ.filter fun z' => S.Arc (z, z') ∧ S.Arc (z', t)) : ℝ)
  p2C : ∀ z t, S.Valid z → S.Valid t → cls t = (cls z + 2) % 3 → cls z = 1 →
    pC ≤ (#(univ.filter fun z' => S.Arc (z, z') ∧ S.Arc (z', t)) : ℝ)
  numV : nV + 5 + 2 * BL + 2 * UB < pV
  numC : nC + 5 + 2 * BL + 2 * UB < pC

variable {S}

lemma el_cls_inj {Δ : ℕ} {a b : FV V Δ} (h1 : el a = el b) (h2 : cls a = cls b) : a = b := by
  rcases a with ⟨u, (_ | _)⟩ | c <;> rcases b with ⟨v, (_ | _)⟩ | d <;> simp_all [el, cls]

lemma not_isV_of_cls {z : FV V S.Δ} (h : cls z = 2) : ¬ isV S (el z) := by
  rcases z with ⟨u, (_ | _)⟩ | c <;> simp_all [cls, isV, el]

/-- the generic pick: a candidate set on which `el` is injective, all of one kind `K` -/
lemma pick (A : Finset (FV V S.Δ)) (hinj : Set.InjOn el (A : Set (FV V S.Δ)))
    (K : V ⊕ Fin S.Δ → Prop) (hK : ∀ z ∈ A, K (el z)) (E0 Nu : Finset (V ⊕ Fin S.Δ))
    (Lfs : Finset (FV V S.Δ)) (h : #(E0.filter K) + #Lfs + #Nu < #A) :
    ∃ z' ∈ A, el z' ∉ E0 ∧ z' ∉ Lfs ∧ el z' ∉ Nu := by
  have h1 : #(A.filter fun z => el z ∈ E0) ≤ #(E0.filter K) := by
    refine card_le_card_of_injOn el ?_ (hinj.mono (by intro z hz; exact (mem_filter.1 hz).1))
    intro z hz
    simp only [coe_filter, Set.mem_setOf_eq] at hz
    simp only [coe_filter, Set.mem_setOf_eq]
    exact ⟨hz.2, hK z hz.1⟩
  have h2 : #(A.filter fun z => el z ∈ Nu) ≤ #Nu := by
    refine card_le_card_of_injOn el ?_ (hinj.mono (by intro z hz; exact (mem_filter.1 hz).1))
    intro z hz
    simp only [coe_filter, Set.mem_setOf_eq] at hz
    exact hz.2
  have hsub : A.filter (fun z => el z ∈ E0 ∨ z ∈ Lfs ∨ el z ∈ Nu) ⊆
      (A.filter fun z => el z ∈ E0) ∪ Lfs ∪ (A.filter fun z => el z ∈ Nu) := by
    intro z hz
    simp only [mem_filter, mem_union] at hz ⊢
    rcases hz.2 with h | h | h
    · exact Or.inl (Or.inl ⟨hz.1, h⟩)
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨hz.1, h⟩
  have h3 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have hlt : #(A.filter (fun z => el z ∈ E0 ∨ z ∈ Lfs ∨ el z ∈ Nu)) < #A := by omega
  obtain ⟨z, hzA, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [mem_filter, not_and, not_or] at hz
  exact ⟨z, hzA, (hz hzA).1, (hz hzA).2.1, (hz hzA).2.2⟩

lemma arc_inj (z : FV V S.Δ) : Set.InjOn el ((univ.filter fun z' => S.Arc (z, z')) : Set (FV V S.Δ)) := by
  intro a ha b hb h
  simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at ha hb
  exact el_cls_inj h ((S.Arc_cls ha).1.trans (S.Arc_cls hb).1.symm)

variable {Fb : Finset (V ⊕ Fin S.Δ)} {Ub : Finset (FV V S.Δ × FV V S.Δ)}
  {Lf : FV V S.Δ × FV V S.Δ → Prop} {BL UB nV nC pV pC : ℝ}

/-- the exclusions of one pick, in the kind of the candidates -/
lemma E0_card (K : V ⊕ Fin S.Δ → Prop) {n : ℝ} (hn : (#(Fb.filter K) : ℝ) ≤ n)
    (t : FV V S.Δ) (zp : ℕ → FV V S.Δ) {j : ℕ} (hj : j ≤ 3) :
    (#((Fb ∪ {el t} ∪ (range (j + 1)).image (fun i => el (zp i))).filter K) : ℝ) ≤ n + 5 := by
  have h1 : #((Fb ∪ {el t} ∪ (range (j + 1)).image (fun i => el (zp i))).filter K) ≤
      #(Fb.filter K) + 1 + (j + 1) := by
    rw [filter_union, filter_union]
    refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _)) ?_)
    · exact (card_le_card (filter_subset _ _)).trans (by simp)
    · exact (card_le_card (filter_subset _ _)).trans (card_image_le.trans (by simp))
  have h2 : (#((Fb ∪ {el t} ∪ (range (j + 1)).image (fun i => el (zp i))).filter K) : ℝ) ≤
      #(Fb.filter K) + 5 := by
    have : #((Fb ∪ {el t} ∪ (range (j + 1)).image (fun i => el (zp i))).filter K) ≤ #(Fb.filter K) + 5 := by omega
    exact_mod_cast this
  linarith

/-- the kind-dependent pool and exclusion bound at a formal vertex -/
lemma kind_bounds (T : TPP S Fb Ub Lf BL UB nV nC pV pC) (z : FV V S.Δ) :
    ∃ (K : V ⊕ Fin S.Δ → Prop) (n p : ℝ), (#(Fb.filter K) : ℝ) ≤ n ∧ n + 5 + 2 * BL + 2 * UB < p ∧
      (∀ z', S.Arc (z, z') → K (el z')) ∧
      (S.Valid z → p ≤ (#(univ.filter fun z' => S.Arc (z, z')) : ℝ)) ∧
      (∀ t, S.Valid z → S.Valid t → cls t = (cls z + 2) % 3 →
        p ≤ (#(univ.filter fun z' => S.Arc (z, z') ∧ S.Arc (z', t)) : ℝ)) := by
  by_cases h : cls z = 1
  · refine ⟨fun e => ¬ isV S e, nC, pC, by convert T.fC, T.numC, ?_, fun hv => T.p1C z hv h,
      fun t hv ht hc => T.p2C z t hv ht hc h⟩
    intro z' hz
    have := (S.Arc_cls hz).1
    exact not_isV_of_cls (by rw [this, h])
  · by_cases h0 : cls z = 0
    · refine ⟨fun e => isVP S S.inB e, nV, pV, T.fB, T.numV, ?_, fun hv => T.p1V z hv h,
        fun t hv ht hc => T.p2V z t hv ht hc h⟩
      intro z' hz
      have h1 := (S.Arc_cls hz).1
      have h2 := (S.Arc_cls hz).2.2
      rw [h0] at h1
      rcases z' with ⟨v, (_ | _)⟩ | k <;> simp [cls] at h1
      exact ⟨v, rfl, h2⟩
    · refine ⟨fun e => isVP S S.inA e, nV, pV, T.fA, T.numV, ?_, fun hv => T.p1V z hv h,
        fun t hv ht hc => T.p2V z t hv ht hc h⟩
      intro z' hz
      have h1 := (S.Arc_cls hz).1
      have h2 := (S.Arc_cls hz).2.2
      have h3 := cls_lt z
      have h4 : cls z' = 0 := by rw [h1]; omega
      rcases z' with ⟨v, (_ | _)⟩ | k <;> simp [cls] at h4
      exact ⟨v, rfl, h2⟩

lemma nu_card (T : TPP S Fb Ub Lf BL UB nV nC pV pC) (e0 : V ⊕ Fin S.Δ) :
    (#((Ub.filter fun a => e0 = el a.1 ∨ e0 = el a.2).image (oth e0)) : ℝ) ≤ UB :=
  (by exact_mod_cast card_nu Ub e0 : (#((Ub.filter fun a => e0 = el a.1 ∨ e0 = el a.2).image (oth e0)) : ℝ) ≤ _).trans
    (T.load e0)

lemma step_oneP (T : TPP S Fb Ub Lf BL UB nV nC pV pC) {zp : ℕ → FV V S.Δ} {s t : FV V S.Δ}
    (hz0 : zp 0 = s) {j : ℕ} (hj : j ≤ 3) (hv : S.Valid (zp j)) :
    ∃ z', S.Arc (zp j, z') ∧ ¬ Lf (zp j, z') ∧ (∀ a ∈ Ub, ep a ≠ ep (zp j, z')) ∧ el z' ∉ Fb ∧
      el z' ≠ el t ∧ ∀ i ≤ j, el z' ≠ el (zp i) := by
  obtain ⟨K, n, p, hn, hnum, hK, hp1, -⟩ := kind_bounds T (zp j)
  set E0 : Finset (V ⊕ Fin S.Δ) := Fb ∪ {el t} ∪ (range (j + 1)).image (fun i => el (zp i)) with hE0
  set Nu := (Ub.filter fun a => el (zp j) = el a.1 ∨ el (zp j) = el a.2).image (oth (el (zp j)))
  have hE := E0_card K hn t zp hj
  have hNu := nu_card T (el (zp j))
  have hL := T.lf1 (zp j)
  have hp := hp1 hv
  have hlt : #(E0.filter K) + #(univ.filter fun z' => Lf (zp j, z')) + #Nu <
      #(univ.filter fun z' => S.Arc (zp j, z')) := by
    have : ((#(E0.filter K) + #(univ.filter fun z' => Lf (zp j, z')) + #Nu : ℕ) : ℝ) <
        #(univ.filter fun z' => S.Arc (zp j, z')) := by
      push_cast
      have : (0 : ℝ) ≤ BL := le_trans (Nat.cast_nonneg _) hL
      have : (0 : ℝ) ≤ UB := le_trans (Nat.cast_nonneg _) hNu
      linarith
    exact_mod_cast this
  obtain ⟨z', hzA, hn1, hn2, hn3⟩ := pick _ (arc_inj (zp j)) K
    (fun z hz => hK z (mem_filter.1 hz).2) E0 Nu _ hlt
  simp only [mem_filter, mem_univ, true_and] at hzA hn2
  refine ⟨z', hzA, hn2, ?_, ?_, ?_, ?_⟩
  · intro a ha h
    apply hn3
    rw [mem_image]
    exact ⟨a, mem_filter.2 ⟨ha, ep_touch h⟩, oth_eq h⟩
  · intro h; exact hn1 (by simp [hE0, h])
  · intro h; exact hn1 (by simp [hE0, h])
  · intro i hi h; exact hn1 (by simp [hE0]; right; right; exact ⟨i, by omega, h.symm⟩)

lemma step_lastP (T : TPP S Fb Ub Lf BL UB nV nC pV pC) {zp : ℕ → FV V S.Δ} {s t : FV V S.Δ}
    (hz0 : zp 0 = s) {j : ℕ} (hj : j ≤ 3) (hv : S.Valid (zp j)) (ht : S.Valid t)
    (hc : cls t = (cls (zp j) + 2) % 3) :
    ∃ z', S.Arc (zp j, z') ∧ ¬ Lf (zp j, z') ∧ (∀ a ∈ Ub, ep a ≠ ep (zp j, z')) ∧ el z' ∉ Fb ∧
      el z' ≠ el t ∧ (∀ i ≤ j, el z' ≠ el (zp i)) ∧
      S.Arc (z', t) ∧ ¬ Lf (z', t) ∧ ∀ a ∈ Ub, ep a ≠ ep (z', t) := by
  obtain ⟨K, n, p, hn, hnum, hK, -, hp2⟩ := kind_bounds T (zp j)
  set E0 : Finset (V ⊕ Fin S.Δ) := Fb ∪ {el t} ∪ (range (j + 1)).image (fun i => el (zp i)) with hE0
  set Nu := (Ub.filter fun a => el (zp j) = el a.1 ∨ el (zp j) = el a.2).image (oth (el (zp j)))
  set Nu2 := (Ub.filter fun a => el t = el a.1 ∨ el t = el a.2).image (oth (el t))
  have hE := E0_card K hn t zp hj
  have hNu := nu_card T (el (zp j))
  have hNu2 := nu_card T (el t)
  have hL := T.lf1 (zp j)
  have hL2 := T.lf2 t
  have hp := hp2 t hv ht hc
  set Lfs := (univ.filter fun z' => Lf (zp j, z')) ∪ (univ.filter fun z' => Lf (z', t))
  have hLfs : (#Lfs : ℝ) ≤ 2 * BL := by
    have : #Lfs ≤ #(univ.filter fun z' => Lf (zp j, z')) + #(univ.filter fun z' => Lf (z', t)) := card_union_le _ _
    have : (#Lfs : ℝ) ≤ #(univ.filter fun z' => Lf (zp j, z')) + #(univ.filter fun z' => Lf (z', t)) := by
      exact_mod_cast this
    linarith
  have hNN : (#(Nu ∪ Nu2) : ℝ) ≤ 2 * UB := by
    have : (#(Nu ∪ Nu2) : ℝ) ≤ #Nu + #Nu2 := by exact_mod_cast card_union_le _ _
    linarith
  have hinj : Set.InjOn el ((univ.filter fun z' => S.Arc (zp j, z') ∧ S.Arc (z', t)) : Set (FV V S.Δ)) :=
    (arc_inj (zp j)).mono (by intro z hz; simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hz ⊢; exact hz.1)
  have hlt : #(E0.filter K) + #Lfs + #(Nu ∪ Nu2) <
      #(univ.filter fun z' => S.Arc (zp j, z') ∧ S.Arc (z', t)) := by
    have : ((#(E0.filter K) + #Lfs + #(Nu ∪ Nu2) : ℕ) : ℝ) <
        #(univ.filter fun z' => S.Arc (zp j, z') ∧ S.Arc (z', t)) := by
      push_cast; linarith
    exact_mod_cast this
  obtain ⟨z', hzA, hn1, hn2, hn3⟩ := pick _ hinj K (fun z hz => hK z (mem_filter.1 hz).2.1) E0 _ Lfs hlt
  simp only [mem_filter, mem_univ, true_and, Lfs, mem_union, not_or] at hzA hn2
  simp only [mem_union, not_or] at hn3
  refine ⟨z', hzA.1, hn2.1, ?_, ?_, ?_, ?_, hzA.2, hn2.2, ?_⟩
  · intro a ha h
    apply hn3.1
    rw [mem_image]
    exact ⟨a, mem_filter.2 ⟨ha, ep_touch h⟩, oth_eq h⟩
  · intro h; exact hn1 (by simp [hE0, h])
  · intro h; exact hn1 (by simp [hE0, h])
  · intro i hi h; exact hn1 (by simp [hE0]; right; right; exact ⟨i, by omega, h.symm⟩)
  · intro a ha h
    apply hn3.2
    rw [mem_image]
    exact ⟨a, mem_filter.2 ⟨ha, ep_touch (e' := el z') (by rw [h]; unfold ep; exact Sym2.eq_swap)⟩,
      oth_eq (by rw [h]; unfold ep; exact Sym2.eq_swap)⟩

lemma extendP (T : TPP S Fb Ub Lf BL UB nV nC pV pC) {s t : FV V S.Δ} (ht : S.Valid t) :
    ∀ (n j : ℕ) (zp : ℕ → FV V S.Δ), 1 ≤ n → j + n + 1 ≤ 5 → zp 0 = s → S.Valid (zp j) →
      cls t = (cls (zp j) + n + 1) % 3 → Pref S Fb Ub Lf s t zp j →
      ∃ z : ℕ → FV V S.Δ, (∀ i ≤ j, z i = zp i) ∧ z (j + n + 1) = t ∧
        Pref S Fb Ub Lf s t z (j + n) ∧ S.Arc (z (j + n), t) ∧ ¬ Lf (z (j + n), t) ∧
        ∀ a ∈ Ub, ep a ≠ ep (z (j + n), t) := by
  intro n
  induction n with
  | zero => intro j zp h; omega
  | succ n ih =>
    intro j zp _ hj hz0 hv hc hP
    by_cases hn : n = 0
    · subst hn
      obtain ⟨z', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
        step_lastP T hz0 (by omega) hv ht (by simpa using hc)
      have hP1 := pref_ext hP hz0 z' h1 h2 h3 h4 h5 h6
      refine ⟨fun i => if i = j + 2 then t else if i = j + 1 then z' else zp i, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        simp only [show i ≠ j + 2 by omega, show i ≠ j + 1 by omega, if_false]
      · simp
      · refine pref_congr (z := fun i => if i = j + 1 then z' else zp i) ?_ hP1
        intro i hi
        simp only [show i ≠ j + 2 by omega, if_false]
      · simp only [show j + 0 + 1 ≠ j + 2 by omega, if_false, if_true]; exact h7
      · simp only [show j + 0 + 1 ≠ j + 2 by omega, if_false, if_true]; exact h8
      · simp only [show j + 0 + 1 ≠ j + 2 by omega, if_false, if_true]; exact h9
    · obtain ⟨z', h1, h2, h3, h4, h5, h6⟩ := step_oneP T hz0 (t := t) (by omega) hv
      have hP1 := pref_ext hP hz0 z' h1 h2 h3 h4 h5 h6
      have hcz := (S.Arc_cls h1)
      obtain ⟨z, hz1, hz2, hz3, hz4, hz5, hz6⟩ := ih (j + 1) (fun i => if i = j + 1 then z' else zp i)
        (by omega) (by omega) (by simp [hz0]) (by simpa using hcz.2.2)
        (by simp only [if_true]; omega) hP1
      refine ⟨z, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        rw [hz1 i (by omega)]; simp [show i ≠ j + 1 by omega]
      · rw [show j + (n + 1) + 1 = j + 1 + n + 1 by omega]; exact hz2
      · rw [show j + (n + 1) = j + 1 + n by omega]; exact hz3
      · rw [show j + (n + 1) = j + 1 + n by omega]; exact hz4
      · rw [show j + (n + 1) = j + 1 + n by omega]; exact hz5
      · rw [show j + (n + 1) = j + 1 + n by omega]; exact hz6

lemma exists_trailP (T : TPP S Fb Ub Lf BL UB nV nC pV pC) {s t : FV V S.Δ} (hs : S.Valid s) (ht : S.Valid t) :
    ∃ z : ℕ → FV V S.Δ, z 0 = s ∧ z (tlen s t) = t ∧
      (∀ i < tlen s t, S.Arc (z i, z (i + 1)) ∧ ¬ Lf (z i, z (i + 1)) ∧
        ∀ a ∈ Ub, ep a ≠ ep (z i, z (i + 1))) ∧
      (∀ i, 0 < i → i < tlen s t → el (z i) ∉ Fb ∧ el (z i) ≠ el s ∧ el (z i) ≠ el t) ∧
      (∀ i k, 0 < i → i < k → k < tlen s t → el (z i) ≠ el (z k)) := by
  have hs3 := cls_lt s
  have ht3 := cls_lt t
  obtain ⟨z, hz1, hz2, hz3, hz4, hz5, hz6⟩ := extendP T ht (tlen s t - 1) 0 (fun _ => s)
    (by unfold tlen; omega) (by unfold tlen; omega) rfl hs (by show cls t = (cls s + (tlen s t - 1) + 1) % 3; unfold tlen; omega)
    ⟨fun i hi => by omega, fun i hi hij => by omega, fun i k hi hik hk => by omega⟩
  have e1 : 0 + (tlen s t - 1) + 1 = tlen s t := by unfold tlen; omega
  rw [e1] at hz2
  obtain ⟨hA, hB, hC⟩ := hz3
  refine ⟨z, by simpa using hz1 0 le_rfl, hz2, ?_, ?_, ?_⟩
  · intro i hi
    by_cases h : i < tlen s t - 1
    · exact hA i (by omega)
    · have hi' : i = 0 + (tlen s t - 1) := by omega
      rw [hi', e1, hz2]
      exact ⟨hz4, hz5, hz6⟩
  · intro i hi hl
    exact hB i hi (by omega)
  · intro i k hi hik hk
    exact hC i k hi hik (by omega)

end TrailBuildP

/-! ### The prepaid charge of T6 -/
section Charge6
variable (S : Setting V) {E : V → V → Prop} {C' : V → Fin S.Δ → Prop}
variable (c : Circ (FV V S.Δ) (S.lift2 E C')) (ψ : Fin c.nW → FV V S.Δ)
variable (zz : Fin c.nR → ℕ → FV V S.Δ) (ω : ℝ)

/-- the palette deficiency of a vertex -/
def hdef (v : V) : ℝ := (#(univ.filter fun k => k ∉ S.P v) : ℝ)

/-- the multiplicity of the auxiliary arc `r` (`w_r`) -/
def wt (r : Fin c.nR) : ℝ := (#(univ.filter fun f : Fin c.nF => Sum.inr r ∈ c.mem f) : ℝ)

/-- the commitment weight: `1` at vertices, `ω = (L-1)/2` at colours -/
def om (e : V ⊕ Fin S.Δ) : ℝ := Sum.elim (fun _ => 1) (fun _ => ω) e

/-- the ends of the trail of `r` at `e` -/
def endc (r : Fin c.nR) (e : V ⊕ Fin S.Δ) : ℝ :=
  (if el (A2.es S c ψ r) = e then 1 else 0) + (if el (A2.et S c ψ r) = e then 1 else 0)

/-- the D-arc commitments at `e` -/
def Fx (e : V ⊕ Fin S.Δ) : ℝ :=
  om S ω e * ∑ x ∈ univ.filter (fun x : FV V S.Δ => el x = e), (Dinc S c x : ℝ)

/-- **the prepaid charge** after `k` trails -/
def chi6 (k : ℕ) (e : V ⊕ Fin S.Δ) : ℝ :=
  Fx S c ω e + ∑ r, (1 + wt S c r * om S ω e) * endc S c ψ r e +
    ∑ p ∈ A2.freepos S c ψ zz k e, 2 * (1 + wt S c p.1 * om S ω e)

/-- the invariant of the prepaid T6 -/
structure InvKP (hstar cV cC : ℝ) (k : ℕ) : Prop where
  base : A2.InvK S c ψ zz (6 * c.nR) k
  capV : ∀ v, chi6 S c ψ zz ω k (Sum.inl v) ≤ cV
  capC : ∀ k', chi6 S c ψ zz ω k (Sum.inr k') ≤ cC
  restr : ∀ r : Fin c.nR, r.val < k → ∀ i, 0 < i → i < A2.ell S c ψ r → ∀ v,
    el (zz r i) = Sum.inl v → hdef S v ≤ hstar

variable {S c ψ zz ω}

lemma om_ge (hω : 1 ≤ ω) (e : V ⊕ Fin S.Δ) : 1 ≤ om S ω e := by
  rcases e with v | k <;> simp [om, hω]

lemma om_nn (hω : 1 ≤ ω) (e : V ⊕ Fin S.Δ) : 0 ≤ om S ω e := le_trans zero_le_one (om_ge hω e)

lemma wt_nn (r : Fin c.nR) : 0 ≤ wt S c r := Nat.cast_nonneg _

lemma endc_nn (r : Fin c.nR) (e : V ⊕ Fin S.Δ) : 0 ≤ endc S c ψ r e := by
  unfold endc; split_ifs <;> norm_num

lemma Fx_nn (hω : 1 ≤ ω) (e : V ⊕ Fin S.Δ) : 0 ≤ Fx S c ω e := by
  unfold Fx; have := om_nn (S := S) hω e; positivity

lemma chi6_nn (hω : 1 ≤ ω) (k : ℕ) (e : V ⊕ Fin S.Δ) : 0 ≤ chi6 S c ψ zz ω k e := by
  unfold chi6
  have h1 := Fx_nn (c := c) hω e
  have h2 : 0 ≤ ∑ r, (1 + wt S c r * om S ω e) * endc S c ψ r e :=
    sum_nonneg fun r _ => mul_nonneg (by have := wt_nn (c := c) r; have := om_nn (S := S) hω e; positivity)
      (endc_nn r e)
  have h3 : 0 ≤ ∑ p ∈ A2.freepos S c ψ zz k e, 2 * (1 + wt S c p.1 * om S ω e) :=
    sum_nonneg fun p _ => by have := wt_nn (c := c) p.1; have := om_nn (S := S) hω e; positivity
  linarith

lemma freepos_card (k : ℕ) (e : V ⊕ Fin S.Δ) : (#(A2.freepos S c ψ zz k e) : ℝ) ≤ 6 * c.nR := by
  have : #(A2.freepos S c ψ zz k e) ≤ c.nR * 6 := by
    refine (card_le_card (filter_subset _ _)).trans ?_
    simp
  have : (#(A2.freepos S c ψ zz k e) : ℝ) ≤ c.nR * 6 := by exact_mod_cast this
  linarith

/-- **used arcs at an element are at most half the charge** (arc-ends ≤ charge/2) -/
lemma load_half {Q : ℝ} {k : ℕ} (hI : A2.InvK S c ψ zz Q k) (hω : 1 ≤ ω) (hw : ∀ r, 1 ≤ wt S c r)
    (e : V ⊕ Fin S.Δ) :
    2 * (#((A2.Ubk S c ψ zz k).filter fun a => e = el a.1 ∨ e = el a.2) : ℝ) ≤ chi6 S c ψ zz ω k e := by
  set FP := A2.freepos S c ψ zz k e
  set St : Finset (Fin c.nR) := univ.filter fun r => r.val < k ∧ el (A2.es S c ψ r) = e
  set En : Finset (Fin c.nR) := univ.filter fun r => r.val < k ∧ el (A2.et S c ψ r) = e
  have hsub : ((A2.Ubk S c ψ zz k).filter fun a => e = el a.1 ∨ e = el a.2) ⊆
      (FP.image fun p => (zz p.1 p.2, zz p.1 (p.2 + 1))) ∪ (FP.image fun p => (zz p.1 (p.2 - 1), zz p.1 p.2)) ∪
      (St.image fun r => (zz r 0, zz r 1)) ∪
      (En.image fun r => (zz r (A2.ell S c ψ r - 1), zz r (A2.ell S c ψ r))) := by
    intro a ha
    simp only [A2.Ubk, mem_filter, mem_biUnion, mem_image, mem_range, mem_univ, true_and] at ha
    obtain ⟨⟨r, hr, i, hi, rfl⟩, h⟩ := ha
    have hl5 := A2.ell_le (S := S) (c := c) (ψ := ψ) r
    obtain ⟨e0, eL⟩ := hI.ends r hr
    simp only [mem_union, mem_image, FP, St, En, A2.freepos, mem_filter, mem_product, mem_univ, mem_range,
      true_and, Prod.exists]
    rcases h with h | h
    · by_cases hi0 : i = 0
      · subst hi0
        left; right
        exact ⟨r, ⟨hr, by rw [← e0]; exact h.symm⟩, rfl⟩
      · left; left; left
        exact ⟨r, i, ⟨by omega, hr, by omega, hi, h.symm⟩, rfl⟩
    · by_cases hiL : i + 1 = A2.ell S c ψ r
      · right
        refine ⟨r, ⟨hr, by rw [← eL, ← hiL]; exact h.symm⟩, ?_⟩
        rw [← hiL]; simp
      · left; left; right
        exact ⟨r, i + 1, ⟨by omega, hr, by omega, by omega, h.symm⟩, by simp⟩
  have hc := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le card_image_le)) card_image_le)) card_image_le))
  have hc' : (#((A2.Ubk S c ψ zz k).filter fun a => e = el a.1 ∨ e = el a.2) : ℝ) ≤
      2 * #FP + #St + #En := by
    have : #((A2.Ubk S c ψ zz k).filter fun a => e = el a.1 ∨ e = el a.2) ≤ 2 * #FP + #St + #En := by omega
    exact_mod_cast this
  have hFP : ∑ p ∈ FP, 2 * (1 + wt S c p.1 * om S ω e) ≥ ∑ p ∈ FP, (4 : ℝ) :=
    sum_le_sum fun p _ => by
      have := hw p.1; have := om_ge (S := S) hω e
      nlinarith
  rw [sum_const, nsmul_eq_mul] at hFP
  have hends : (#St : ℝ) + #En ≤ ∑ r, endc S c ψ r e := by
    unfold endc
    rw [sum_add_distrib]
    simp only [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
    have h1 : #St ≤ #(univ.filter fun r : Fin c.nR => el (A2.es S c ψ r) = e) :=
      card_le_card (fun r hr => by simp only [St, mem_filter, mem_univ, true_and] at hr ⊢; exact hr.2)
    have h2 : #En ≤ #(univ.filter fun r : Fin c.nR => el (A2.et S c ψ r) = e) :=
      card_le_card (fun r hr => by simp only [En, mem_filter, mem_univ, true_and] at hr ⊢; exact hr.2)
    have h1' : (#St : ℝ) ≤ #(univ.filter fun r : Fin c.nR => el (A2.es S c ψ r) = e) := by exact_mod_cast h1
    have h2' : (#En : ℝ) ≤ #(univ.filter fun r : Fin c.nR => el (A2.et S c ψ r) = e) := by exact_mod_cast h2
    linarith
  have hends2 : 2 * ∑ r, endc S c ψ r e ≤ ∑ r, (1 + wt S c r * om S ω e) * endc S c ψ r e := by
    rw [mul_sum]
    refine sum_le_sum fun r _ => ?_
    have h1 := hw r; have h2 := om_ge (S := S) hω e; have h3 := endc_nn (S := S) (c := c) (ψ := ψ) r e
    have h4 : 2 ≤ 1 + wt S c r * om S ω e := by nlinarith
    exact mul_le_mul_of_nonneg_right h4 h3
  have hFx := Fx_nn (c := c) hω e
  unfold chi6
  linarith

/-- a fibre sum over a partition into at-most-one-labelled fibres is at most the total -/
lemma sum_fiber_le {α β : Type} [Fintype β] (s : Finset α) (P : β → α → Prop) [∀ b, DecidablePred (P b)]
    (hP : ∀ a b b', P b a → P b' a → b = b') (h : α → ℝ) (hh : ∀ a, 0 ≤ h a) :
    ∑ b, ∑ a ∈ s.filter (P b), h a ≤ ∑ a ∈ s, h a := by
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun a _ => ?_
  by_cases hex : ∃ b, P b a
  · obtain ⟨b0, hb0⟩ := hex
    rw [Finset.sum_eq_single b0]
    · simp [hb0]
    · intro b _ hb; simp only [ite_eq_right_iff]; intro hb'; exact absurd (hP a b b0 hb' hb0) hb
    · simp
  · push Not at hex
    simp only [hex, if_false, sum_const_zero]; exact hh a

/-- all free positions after `k` trails -/
def FA (k : ℕ) : Finset (Fin c.nR × ℕ) :=
  ((univ : Finset (Fin c.nR)) ×ˢ range 6).filter fun p => p.1.val < k ∧ 0 < p.2 ∧ p.2 < A2.ell S c ψ p.1

lemma freepos_eq (k : ℕ) (e : V ⊕ Fin S.Δ) :
    A2.freepos S c ψ zz k e = (FA (S := S) (c := c) (ψ := ψ) k).filter fun p => el (zz p.1 p.2) = e := by
  ext p; simp only [A2.freepos, FA, mem_filter]; tauto

lemma sum_FA_le (k : ℕ) (g : Fin c.nR → ℝ) (hg : ∀ r, 0 ≤ g r) :
    ∑ p ∈ FA (S := S) (c := c) (ψ := ψ) k, g p.1 ≤ 4 * ∑ r, g r := by
  have hsub : FA (S := S) (c := c) (ψ := ψ) k ⊆ (univ : Finset (Fin c.nR)) ×ˢ Finset.Icc 1 4 := by
    intro p hp
    simp only [FA, mem_filter, mem_product, mem_univ, mem_range, true_and] at hp
    have := A2.ell_le (S := S) (c := c) (ψ := ψ) p.1
    simp only [mem_product, mem_univ, Finset.mem_Icc, true_and]
    omega
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hg p.1)).trans (le_of_eq ?_)
  rw [sum_product]
  simp only [sum_const, Nat.card_Icc, nsmul_eq_mul]
  rw [mul_sum]; push_cast; ring_nf

lemma sum_FA_le_ell (k : ℕ) (g : Fin c.nR → ℝ) (hg : ∀ r, 0 ≤ g r) :
    ∑ p ∈ FA (S := S) (c := c) (ψ := ψ) k, g p.1 ≤ ∑ r, ((A2.ell S c ψ r : ℝ) - 1) * g r := by
  rw [← sum_fiberwise_of_maps_to (g := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_le_sum fun r _ => ?_
  have e : ∑ p ∈ (FA (S := S) (c := c) (ψ := ψ) k).filter (fun p => p.1 = r), g p.1 =
      #((FA (S := S) (c := c) (ψ := ψ) k).filter (fun p => p.1 = r)) * g r := by
    rw [← nsmul_eq_mul, ← sum_const]; exact sum_congr rfl fun p hp => by rw [(mem_filter.1 hp).2]
  rw [e]
  have h1 : #((FA (S := S) (c := c) (ψ := ψ) k).filter (fun p => p.1 = r)) ≤ A2.ell S c ψ r - 1 := by
    refine (card_le_card_of_injOn Prod.snd (t := Finset.Ioo 0 (A2.ell S c ψ r)) ?_ ?_).trans (by simp)
    · intro p hp
      simp only [FA, coe_filter, mem_filter, mem_product, mem_univ, mem_range, true_and, Set.mem_setOf_eq] at hp
      obtain ⟨⟨-, -, h0, hl⟩, rfl⟩ := hp
      simp [h0, hl]
    · intro p hp q hq h
      simp only [coe_filter, mem_filter, Set.mem_setOf_eq] at hp hq
      exact Prod.ext (hp.2.trans hq.2.symm) h
  have h3 := A2.ell_ge (S := S) (c := c) (ψ := ψ) r
  have h1' : (#((FA (S := S) (c := c) (ψ := ψ) k).filter (fun p => p.1 = r)) : ℝ) ≤ (A2.ell S c ψ r : ℝ) - 1 := by
    have : ((A2.ell S c ψ r - 1 : ℕ) : ℝ) = (A2.ell S c ψ r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [← this]; exact_mod_cast h1
  exact mul_le_mul_of_nonneg_right h1' (hg r)

lemma sum_Dinc_le : ∑ x : FV V S.Δ, (Dinc S c x : ℝ) ≤ 2 * Fintype.card (DA (S.lift2 E C')) := by
  unfold Dinc
  have : ∑ x : FV V S.Δ, #(univ.filter fun p : DA (S.lift2 E C') => p.1.1 = x ∨ p.1.2 = x) ≤
      2 * Fintype.card (DA (S.lift2 E C')) := by
    simp_rw [card_filter]
    rw [sum_comm]
    calc ∑ p : DA (S.lift2 E C'), ∑ x : FV V S.Δ, (if p.1.1 = x ∨ p.1.2 = x then 1 else 0)
        ≤ ∑ _p : DA (S.lift2 E C'), 2 := by
          refine sum_le_sum fun p _ => ?_
          rw [← card_filter]
          refine (card_le_card (t := {p.1.1, p.1.2}) ?_).trans card_le_two
          intro x hx; simp only [mem_filter, mem_univ, true_and] at hx
          simp only [mem_insert, mem_singleton]; rcases hx with h | h <;> simp [h]
      _ = 2 * Fintype.card (DA (S.lift2 E C')) := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]
  exact_mod_cast this

lemma sum_Dinc_col_le :
    ∑ k : Fin S.Δ, (Dinc S c (Sum.inr k) : ℝ) ≤ Fintype.card (DA (S.lift2 E C')) := by
  unfold Dinc
  have : ∑ k : Fin S.Δ, #(univ.filter fun p : DA (S.lift2 E C') => p.1.1 = Sum.inr k ∨ p.1.2 = Sum.inr k) ≤
      Fintype.card (DA (S.lift2 E C')) := by
    simp_rw [card_filter]
    rw [sum_comm]
    calc ∑ p : DA (S.lift2 E C'), ∑ k : Fin S.Δ, (if p.1.1 = Sum.inr k ∨ p.1.2 = Sum.inr k then 1 else 0)
        ≤ ∑ _p : DA (S.lift2 E C'), 1 := by
          refine sum_le_sum fun p _ => ?_
          rw [← card_filter]
          refine Finset.card_le_one.2 fun k hk k' hk' => ?_
          simp only [mem_filter, mem_univ, true_and] at hk hk'
          have ha := A2.lift_arc (S := S) (E := E) (C' := C') (p.2 : S.lift E C' (p.1.1, p.1.2))
          obtain ⟨⟨a, b⟩, hp⟩ := p
          simp only at hk hk' ha
          rcases hk with rfl | rfl <;> rcases hk' with h | h
          · exact Sum.inr_injective h
          · subst h; simp [Setting.Arc] at ha
          · subst h; simp [Setting.Arc] at ha
          · exact Sum.inr_injective h
      _ = Fintype.card (DA (S.lift2 E C')) := by simp
  exact_mod_cast this

lemma sum_endc_le (r : Fin c.nR) (g : β' → V ⊕ Fin S.Δ) (hg : Function.Injective g) [Fintype β'] :
    ∑ b : β', endc S c ψ r (g b) ≤ 2 := by
  unfold endc
  rw [sum_add_distrib]
  have h1 : ∀ x : V ⊕ Fin S.Δ, ∑ b : β', (if x = g b then (1 : ℝ) else 0) ≤ 1 := by
    intro x
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have : #(univ.filter fun b => x = g b) ≤ 1 :=
      Finset.card_le_one.2 fun b1 hb1 b2 hb2 => hg ((mem_filter.1 hb1).2.symm.trans (mem_filter.1 hb2).2)
    exact_mod_cast this
  have := h1 (el (A2.es S c ψ r)); have := h1 (el (A2.et S c ψ r))
  linarith

/-- **the vertex sum of the T6 charge**: `Σ_v χ6 ≤ 2 #DA + 10 Σ_r (1 + w_r)` -/
lemma chi6_sumV (k : ℕ) :
    ∑ v, chi6 S c ψ zz ω k (Sum.inl v) ≤ 2 * Fintype.card (DA (S.lift2 E C')) +
      ∑ r, 2 * (A2.ell S c ψ r : ℝ) * (1 + wt S c r) := by
  unfold chi6
  simp only [om, Sum.elim_inl, mul_one, one_mul]
  rw [sum_add_distrib, sum_add_distrib]
  have ha : ∑ v, Fx S c ω (Sum.inl v) ≤ 2 * Fintype.card (DA (S.lift2 E C')) := by
    unfold Fx; simp only [om, Sum.elim_inl, one_mul]
    exact (sum_fiber_le (univ : Finset (FV V S.Δ)) (fun v x => el x = Sum.inl v)
      (fun a b b' h1 h2 => Sum.inl_injective (h1.symm.trans h2))
      (fun x => (Dinc S c x : ℝ)) (fun _ => Nat.cast_nonneg _)).trans sum_Dinc_le
  have hb : ∑ v, ∑ r, (1 + wt S c r) * endc S c ψ r (Sum.inl v) ≤ ∑ r, (1 + wt S c r) * 2 := by
    rw [sum_comm]
    refine sum_le_sum fun r _ => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_endc_le r Sum.inl Sum.inl_injective) (by have := wt_nn (S := S) (c := c) r; linarith)
  have hc : ∑ v, ∑ p ∈ A2.freepos S c ψ zz k (Sum.inl v), 2 * (1 + wt S c p.1) ≤
      ∑ r, ((A2.ell S c ψ r : ℝ) - 1) * (2 * (1 + wt S c r)) := by
    simp_rw [freepos_eq]
    refine (sum_fiber_le (FA (S := S) (c := c) (ψ := ψ) k) (fun v p => el (zz p.1 p.2) = Sum.inl v)
      (fun a b b' h1 h2 => Sum.inl_injective (h1.symm.trans h2)) (fun p => 2 * (1 + wt S c p.1))
      (fun p => by have := wt_nn (S := S) (c := c) p.1; linarith)).trans ?_
    exact sum_FA_le_ell k (fun r => 2 * (1 + wt S c r)) (fun r => by have := wt_nn (S := S) (c := c) r; linarith)
  have e : ∑ r, (1 + wt S c r) * 2 + ∑ r, ((A2.ell S c ψ r : ℝ) - 1) * (2 * (1 + wt S c r)) =
      ∑ r, 2 * (A2.ell S c ψ r : ℝ) * (1 + wt S c r) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun r _ => by ring
  linarith

/-- the classes along a built trail -/
lemma cls_pattern {Q : ℝ} {k : ℕ} (hI : A2.InvK S c ψ zz Q k) {r : Fin c.nR} (hr : r.val < k) :
    ∀ i ≤ A2.ell S c ψ r, cls (zz r i) = (cls (A2.es S c ψ r) + i) % 3 := by
  intro i
  induction i with
  | zero => intro _; rw [(hI.ends r hr).1]; have := cls_lt (A2.es S c ψ r); omega
  | succ i ih =>
    intro hi
    have h1 := (S.Arc_cls (hI.arcs r hr i (by omega)).1).1
    rw [h1, ih (by omega)]; omega

lemma col_count (cs ct : ℕ) (hs : cs < 3) (ht : ct < 3) :
    (if cs = 2 then 1 else 0) + (if ct = 2 then 1 else 0) +
      2 * #((range 6).filter (fun i => 0 < i ∧ i < 3 + (ct + 3 - cs) % 3 ∧ (cs + i) % 3 = 2)) ≤
        3 + (ct + 3 - cs) % 3 := by
  interval_cases cs <;> interval_cases ct <;> decide

lemma sum_col_ite (x : FV V S.Δ) : ∑ k : Fin S.Δ, (if el x = Sum.inr k then (1 : ℝ) else 0) ≤
    if cls x = 2 then 1 else 0 := by
  rcases x with ⟨u, b⟩ | k0
  · have : ∀ k : Fin S.Δ, el (Sum.inl (u, b) : FV V S.Δ) ≠ Sum.inr k := by intro k; simp [el]
    simp only [this, if_false, sum_const_zero]; split_ifs <;> norm_num
  · simp only [el, Sum.inr.injEq, cls, if_true]
    rw [Finset.sum_ite_eq]; simp

/-- **the colour sum of the T6 charge** (class-aware): `Σ_c χ6 ≤ ω #DA + Σ_r ℓ_r (1 + w_r ω)` -/
lemma chi6_sumC {Q : ℝ} {k : ℕ} (hI : A2.InvK S c ψ zz Q k) (hω : 1 ≤ ω) :
    ∑ c', chi6 S c ψ zz ω k (Sum.inr c') ≤ ω * Fintype.card (DA (S.lift2 E C')) +
      ∑ r, (A2.ell S c ψ r : ℝ) * (1 + wt S c r * ω) := by
  unfold chi6
  simp only [om, Sum.elim_inr]
  rw [sum_add_distrib, sum_add_distrib]
  have ha : ∑ c', Fx S c ω (Sum.inr c') ≤ ω * Fintype.card (DA (S.lift2 E C')) := by
    unfold Fx; simp only [om, Sum.elim_inr]
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (sum_Dinc_col_le (c := c))) (by linarith)
    refine sum_congr rfl fun c' _ => ?_
    have : (univ.filter fun x : FV V S.Δ => el x = Sum.inr c') = {Sum.inr c'} := by
      ext x; rcases x with ⟨u, b⟩ | k0 <;> simp [el, eq_comm]
    rw [this, sum_singleton]
  set FAc := (FA (S := S) (c := c) (ψ := ψ) k).filter fun p => cls (zz p.1 p.2) = 2 with hFAcdef
  have hfree : ∑ c', ∑ p ∈ A2.freepos S c ψ zz k (Sum.inr c'), 2 * (1 + wt S c p.1 * ω) ≤
      ∑ p ∈ FAc, 2 * (1 + wt S c p.1 * ω) := by
    have e : ∀ c', A2.freepos S c ψ zz k (Sum.inr c') = FAc.filter fun p => el (zz p.1 p.2) = Sum.inr c' := by
      intro c'
      rw [freepos_eq, hFAcdef, filter_filter]
      congr 1; ext p
      constructor
      · intro h; refine ⟨?_, h⟩; rcases hz : zz p.1 p.2 with ⟨u, b⟩ | k0 <;> rw [hz] at h <;> simp_all [el, cls]
      · exact fun h => h.2
    simp_rw [e]
    exact sum_fiber_le FAc (fun c' p => el (zz p.1 p.2) = Sum.inr c')
      (fun a b b' h1 h2 => Sum.inr_injective (h1.symm.trans h2)) _
      (fun p => by have := wt_nn (S := S) (c := c) p.1; nlinarith)
  have hFAc : ∑ p ∈ FAc, 2 * (1 + wt S c p.1 * ω) =
      ∑ r, 2 * (1 + wt S c r * ω) * #(FAc.filter fun p => p.1 = r) := by
    rw [← sum_fiberwise_of_maps_to (g := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun r _ => ?_
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun p hp => by rw [(mem_filter.1 hp).2]
  have hends : ∑ c', ∑ r, (1 + wt S c r * ω) * endc S c ψ r (Sum.inr c') ≤
      ∑ r, (1 + wt S c r * ω) * ((if cls (A2.es S c ψ r) = 2 then 1 else 0) +
        (if cls (A2.et S c ψ r) = 2 then 1 else 0)) := by
    rw [sum_comm]
    refine sum_le_sum fun r _ => ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by have := wt_nn (S := S) (c := c) r; nlinarith)
    unfold endc
    rw [sum_add_distrib]
    exact add_le_add (sum_col_ite _) (sum_col_ite _)
  have hper : ∀ r : Fin c.nR, (1 + wt S c r * ω) * ((if cls (A2.es S c ψ r) = 2 then 1 else 0) +
        (if cls (A2.et S c ψ r) = 2 then 1 else 0)) + 2 * (1 + wt S c r * ω) * #(FAc.filter fun p => p.1 = r) ≤
      (A2.ell S c ψ r : ℝ) * (1 + wt S c r * ω) := by
    intro r
    have hw0 : 0 ≤ 1 + wt S c r * ω := by have := wt_nn (S := S) (c := c) r; nlinarith
    have hcs := cls_lt (A2.es S c ψ r)
    have hct := cls_lt (A2.et S c ψ r)
    have key : ((if cls (A2.es S c ψ r) = 2 then 1 else 0) + (if cls (A2.et S c ψ r) = 2 then 1 else 0) +
        2 * #(FAc.filter fun p => p.1 = r) : ℕ) ≤ A2.ell S c ψ r := by
      have hell : A2.ell S c ψ r = 3 + (cls (A2.et S c ψ r) + 3 - cls (A2.es S c ψ r)) % 3 := rfl
      by_cases hr : r.val < k
      · have hle : #(FAc.filter fun p => p.1 = r) ≤ #((range 6).filter (fun i => 0 < i ∧
            i < 3 + (cls (A2.et S c ψ r) + 3 - cls (A2.es S c ψ r)) % 3 ∧ (cls (A2.es S c ψ r) + i) % 3 = 2)) := by
          refine card_le_card_of_injOn Prod.snd ?_ ?_
          · intro p hp
            simp only [FAc, FA, coe_filter, mem_filter, mem_product, mem_univ, mem_range, true_and,
              Set.mem_setOf_eq] at hp
            obtain ⟨⟨⟨h6, -, h0, hl⟩, hc⟩, rfl⟩ := hp
            simp only [coe_filter, mem_range, Set.mem_setOf_eq]
            have hl' : p.2 < 3 + (cls (A2.et S c ψ p.1) + 3 - cls (A2.es S c ψ p.1)) % 3 := hl
            refine ⟨h6, h0, hl', ?_⟩
            rw [← cls_pattern hI hr p.2 hl.le]; exact hc
          · intro p hp q hq h
            simp only [FAc, coe_filter, mem_filter, Set.mem_setOf_eq] at hp hq
            exact Prod.ext (hp.2.trans hq.2.symm) h
        have := col_count _ _ hcs hct
        rw [hell]; omega
      · have : FAc.filter (fun p => p.1 = r) = ∅ := by
          ext p; simp only [FAc, FA, mem_filter, mem_product, notMem_empty, iff_false]
          rintro ⟨⟨⟨-, hp1, -⟩, -⟩, rfl⟩; exact hr hp1
        rw [this]; simp only [card_empty, mul_zero, add_zero]
        rw [hell]; split_ifs <;> omega
    have key' : ((if cls (A2.es S c ψ r) = 2 then (1 : ℝ) else 0) + (if cls (A2.et S c ψ r) = 2 then 1 else 0) +
        2 * #(FAc.filter fun p => p.1 = r) : ℝ) ≤ A2.ell S c ψ r := by
      have := (Nat.cast_le (α := ℝ)).2 key
      push_cast at this
      convert this using 2 <;> split_ifs <;> simp
    nlinarith
  have hsum := sum_le_sum fun r (_ : r ∈ univ) => hper r
  rw [sum_add_distrib] at hsum
  linarith

end Charge6

/-! ### The prepaid T6 step -/
section Step6P
variable {S : Setting V} {E : V → V → Prop} {C' : V → Fin S.Δ → Prop}
variable {c : Circ (FV V S.Δ) (S.lift2 E C')} {ψ : Fin c.nW → FV V S.Δ}
variable {zz : Fin c.nR → ℕ → FV V S.Δ} {ω : ℝ}

/-- the degree bound `B_X` of the formal vertices in T4 (both arc directions) -/
def BXok (c : Circ (FV V S.Δ) (S.lift2 E C')) (BX : ℝ) : Prop :=
  ∀ x : FV V S.Δ, (#(univ.filter fun a : DA (S.lift2 E C') ⊕ Fin c.nR => c.src a = Sum.inl x) : ℝ) +
    #(univ.filter fun a : DA (S.lift2 E C') ⊕ Fin c.nR => c.tgt a = Sum.inl x) ≤ BX

lemma lf_BX1 {BX : ℝ} (hBX : BXok c BX) (z : FV V S.Δ) :
    (#(univ.filter fun z' => S.lift E C' (z, z')) : ℝ) ≤ BX := by
  refine le_trans ?_ (le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) (hBX z))
  have h1 : #(univ.filter fun z' => S.lift E C' (z, z')) ≤
      #(univ.filter fun a : DA (S.lift2 E C') ⊕ Fin c.nR => c.src a = Sum.inl z) := by
    apply Finset.card_le_card_of_surjOn (fun a : DA (S.lift2 E C') ⊕ Fin c.nR =>
      match a with | Sum.inl p => p.1.2 | Sum.inr _ => z)
    intro z' hz'
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hz'
    refine ⟨Sum.inl ⟨(z, z'), hz'⟩, ?_, rfl⟩
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_univ _, rfl⟩)
  exact_mod_cast h1

lemma lf_BX2 {BX : ℝ} (hBX : BXok c BX) (z : FV V S.Δ) :
    (#(univ.filter fun z' => S.lift E C' (z', z)) : ℝ) ≤ BX := by
  refine le_trans ?_ (le_trans (le_add_of_nonneg_left (Nat.cast_nonneg _)) (hBX z))
  have h1 : #(univ.filter fun z' => S.lift E C' (z', z)) ≤
      #(univ.filter fun a : DA (S.lift2 E C') ⊕ Fin c.nR => c.tgt a = Sum.inl z) := by
    apply Finset.card_le_card_of_surjOn (fun a : DA (S.lift2 E C') ⊕ Fin c.nR =>
      match a with | Sum.inl p => p.1.1 | Sum.inr _ => z)
    intro z' hz'
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hz'
    refine ⟨Sum.inl ⟨(z', z), hz'⟩, ?_, rfl⟩
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_univ _, rfl⟩)
  exact_mod_cast h1

/-- the exact pools of the trail picks, as Setting-level facts -/
structure Pool6 (S : Setting V) (pV pC : ℝ) : Prop where
  p1V : ∀ z, S.Valid z → cls z ≠ 1 → pV ≤ (#(univ.filter fun z' => S.Arc (z, z')) : ℝ)
  p1C : ∀ z, S.Valid z → cls z = 1 → pC ≤ (#(univ.filter fun z' => S.Arc (z, z')) : ℝ)
  p2V : ∀ z t, S.Valid z → S.Valid t → cls t = (cls z + 2) % 3 → cls z ≠ 1 →
    pV ≤ (#(univ.filter fun z' => S.Arc (z, z') ∧ S.Arc (z', t)) : ℝ)
  p2C : ∀ z t, S.Valid z → S.Valid t → cls t = (cls z + 2) % 3 → cls z = 1 →
    pC ≤ (#(univ.filter fun z' => S.Arc (z, z') ∧ S.Arc (z', t)) : ℝ)

/-- the numerical data of the prepaid T6 -/
structure Num6 (μ : ℕ) (ω hstar cV cC pV pC BX SV SC Mb : ℝ) : Prop where
  hω : 1 ≤ ω
  θV : 0 < cV - 2 * (1 + μ)
  θC : 0 < cC - 2 * (1 + μ * ω)
  numV : (SV / (cV - 2 * (1 + μ)) + Mb + 21 * μ) + 5 + 2 * BX + 2 * (max cV cC / 2) < pV
  numC : (SC / (cC - 2 * (1 + μ * ω)) + 21 * μ) + 5 + 2 * BX + 2 * (max cV cC / 2) < pC

lemma card_filter_union5 {α : Type} [DecidableEq α] (A B C D F : Finset α) (K : α → Prop) [DecidablePred K] :
    #((A ∪ B ∪ C ∪ D ∪ F).filter K) ≤ #(A.filter K) + #(B.filter K) + #(C.filter K) + #D + #F := by
  simp only [filter_union]
  have h1 := card_union_le (A.filter K ∪ B.filter K ∪ C.filter K ∪ D.filter K) (F.filter K)
  have h2 := card_union_le (A.filter K ∪ B.filter K ∪ C.filter K) (D.filter K)
  have h3 := card_union_le (A.filter K ∪ B.filter K) (C.filter K)
  have h4 := card_union_le (A.filter K) (B.filter K)
  have h5 := card_le_card (filter_subset K D)
  have h6 := card_le_card (filter_subset K F)
  omega

lemma sum_insert_le' {α : Type} [DecidableEq α] (s : Finset α) (a : α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ insert a s, f x ≤ ∑ x ∈ s, f x + f a := by
  by_cases h : a ∈ s
  · rw [insert_eq_of_mem h]; linarith [hf a]
  · rw [sum_insert h]; linarith

set_option maxHeartbeats 2000000 in
lemma step6P {μ : ℕ} {m : ℕ} {β C : ℝ} {hstar cV cC pV pC BX SV SC Mb : ℝ}
    (hG : c.GoodMu μ m β C) (hψ : Setting.PsiOK S c ψ)
    (hvalid : ∀ r : Fin c.nR, S.Valid (A2.es S c ψ r) ∧ S.Valid (A2.et S c ψ r))
    (hBX : BXok c BX) (hw : ∀ r, 1 ≤ wt S c r) (hP : Pool6 S pV pC) (hN : Num6 μ ω hstar cV cC pV pC BX SV SC Mb)
    (hMA : (#(univ.filter fun v => S.inA v ∧ hstar < hdef S v) : ℝ) ≤ Mb)
    (hMB : (#(univ.filter fun v => S.inB v ∧ hstar < hdef S v) : ℝ) ≤ Mb)
    (hSV : ∀ (zz' : Fin c.nR → ℕ → FV V S.Δ) k, A2.InvK S c ψ zz' (6 * c.nR) k →
      ∑ v, chi6 S c ψ zz' ω k (Sum.inl v) ≤ SV)
    (hSC : ∀ (zz' : Fin c.nR → ℕ → FV V S.Δ) k, A2.InvK S c ψ zz' (6 * c.nR) k →
      ∑ c', chi6 S c ψ zz' ω k (Sum.inr c') ≤ SC)
    {k : ℕ} (hk : k < c.nR) (hI : InvKP S c ψ zz ω hstar cV cC k) :
    ∃ zz' : Fin c.nR → ℕ → FV V S.Δ, InvKP S c ψ zz' ω hstar cV cC (k + 1) := by
  have hω := hN.hω
  set r : Fin c.nR := ⟨k, hk⟩ with hr
  set θV := cV - 2 * (1 + (μ : ℝ)) with hθV
  set θC := cC - 2 * (1 + (μ : ℝ) * ω) with hθC
  have hθV0 : 0 < θV := hN.θV
  have hθC0 : 0 < θC := hN.θC
  have hwμ : ∀ r, wt S c r ≤ μ := fun r => by
    unfold wt; exact_mod_cast A2.card_G_le hG r
  set SVs : Finset V := univ.filter fun v => θV < chi6 S c ψ zz ω k (Sum.inl v) with hSVs
  set SCs : Finset (Fin S.Δ) := univ.filter fun c' => θC < chi6 S c ψ zz ω k (Sum.inr c') with hSCs
  set Ms : Finset V := univ.filter fun v => hstar < hdef S v with hMs
  set AvoidTr : Finset (V ⊕ Fin S.Δ) :=
    (univ.filter fun r' : Fin c.nR => r'.val < k ∧ A2.Mates S c r r').biUnion
      (fun r' => (range (A2.ell S c ψ r' + 1)).image fun j => el (zz r' j)) with hAT
  set Fb : Finset (V ⊕ Fin S.Δ) := SVs.image Sum.inl ∪ SCs.image Sum.inr ∪ Ms.image Sum.inl ∪ AvoidTr ∪
    A2.MemEl S c ψ r with hFb
  have hATcard : #AvoidTr ≤ 18 * μ := by
    refine card_biUnion_le.trans ?_
    calc ∑ r' ∈ univ.filter (fun r' : Fin c.nR => r'.val < k ∧ A2.Mates S c r r'),
          #((range (A2.ell S c ψ r' + 1)).image fun j => el (zz r' j))
        ≤ ∑ r' ∈ univ.filter (fun r' : Fin c.nR => r'.val < k ∧ A2.Mates S c r r'), 6 := by
          apply sum_le_sum; intro r' _
          refine card_image_le.trans ?_
          have := A2.ell_le (S := S) (c := c) (ψ := ψ) r'
          simp; omega
      _ = #(univ.filter fun r' : Fin c.nR => r'.val < k ∧ A2.Mates S c r r') * 6 := by simp
      _ ≤ (3 * μ) * 6 := by
          apply Nat.mul_le_mul_right
          exact (card_le_card (by intro x hx; simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact hx.2)).trans
            (A2.card_mates_le hG r)
      _ = 18 * μ := by ring
  have hME := A2.card_memEl_le (S := S) (c := c) (ψ := ψ) hG r
  have hSVc : (#SVs : ℝ) ≤ SV / θV :=
    markov_card (fun v => chi6 S c ψ zz ω k (Sum.inl v)) (fun v => chi6_nn hω k _) hθV0 (hSV zz k hI.base)
  have hSCc : (#SCs : ℝ) ≤ SC / θC :=
    markov_card (fun c' => chi6 S c ψ zz ω k (Sum.inr c')) (fun c' => chi6_nn hω k _) hθC0 (hSC zz k hI.base)
  have hfK : ∀ P : V → Prop, (#(univ.filter fun v => P v ∧ hstar < hdef S v) : ℝ) ≤ Mb →
      (#(Fb.filter fun e => isVP S P e) : ℝ) ≤ SV / θV + Mb + 21 * μ := by
    intro P hMP
    have h1 := card_filter_union5 (SVs.image Sum.inl) (SCs.image Sum.inr) (Ms.image Sum.inl) AvoidTr
      (A2.MemEl S c ψ r) (fun e => isVP S P e)
    have h2 : #((SCs.image Sum.inr).filter fun e => isVP S P e) = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro e he; simp only [mem_image] at he; obtain ⟨c', -, rfl⟩ := he
      rintro ⟨v, hv, -⟩; exact Sum.inr_ne_inl hv
    have h3 : #((SVs.image Sum.inl).filter fun e => isVP S P e) ≤ #SVs :=
      (card_le_card (filter_subset _ _)).trans card_image_le
    have h4 : #((Ms.image Sum.inl).filter fun e => isVP S P e) ≤ #(univ.filter fun v => P v ∧ hstar < hdef S v) := by
      refine (card_le_card ?_).trans (card_image_le (s := univ.filter fun v => P v ∧ hstar < hdef S v) (f := Sum.inl))
      intro e he
      rw [mem_filter] at he
      obtain ⟨hm, w, hw, hwP⟩ := he
      rw [mem_image] at hm
      obtain ⟨v, hv, rfl⟩ := hm
      have hvw : v = w := Sum.inl_injective hw
      subst hvw
      rw [hMs, mem_filter] at hv
      exact mem_image.2 ⟨v, mem_filter.2 ⟨mem_univ _, hwP, hv.2⟩, rfl⟩
    have h5 : #(Fb.filter fun e => isVP S P e) ≤ #SVs + #(univ.filter fun v => P v ∧ hstar < hdef S v) + 18 * μ + 3 * μ := by
      have h6 : #((SVs.image Sum.inl ∪ SCs.image Sum.inr ∪ Ms.image Sum.inl ∪ AvoidTr ∪
          A2.MemEl S c ψ r).filter fun e => isVP S P e) ≤
          #SVs + #(univ.filter fun v => P v ∧ hstar < hdef S v) + 18 * μ + 3 * μ := by omega
      rw [hFb]; convert h6 using 3
    have h5' : (#(Fb.filter fun e => isVP S P e) : ℝ) ≤
        #SVs + #(univ.filter fun v => P v ∧ hstar < hdef S v) + 18 * μ + 3 * μ := by exact_mod_cast h5
    linarith
  have hfC : (#(Fb.filter fun e => ¬ isV S e) : ℝ) ≤ SC / θC + 21 * μ := by
    have h1 := card_filter_union5 (SVs.image Sum.inl) (SCs.image Sum.inr) (Ms.image Sum.inl) AvoidTr
      (A2.MemEl S c ψ r) (fun e => ¬ isV S e)
    have h2 : #((SVs.image Sum.inl).filter fun e => ¬ isV S e) = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro e he; simp only [mem_image] at he; obtain ⟨v, -, rfl⟩ := he
      exact fun h => h ⟨v, rfl⟩
    have h2' : #((Ms.image Sum.inl).filter fun e => ¬ isV S e) = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro e he; simp only [mem_image] at he; obtain ⟨v, -, rfl⟩ := he
      exact fun h => h ⟨v, rfl⟩
    have h3 : #((SCs.image Sum.inr).filter fun e => ¬ isV S e) ≤ #SCs :=
      (card_le_card (filter_subset _ _)).trans card_image_le
    have h5 : #(Fb.filter fun e => ¬ isV S e) ≤ #SCs + 18 * μ + 3 * μ := by
      have h6 : #((SVs.image Sum.inl ∪ SCs.image Sum.inr ∪ Ms.image Sum.inl ∪ AvoidTr ∪
          A2.MemEl S c ψ r).filter fun e => ¬ isV S e) ≤ #SCs + 18 * μ + 3 * μ := by omega
      rw [hFb]; convert h6 using 3
    have h5' : (#(Fb.filter fun e => ¬ isV S e) : ℝ) ≤ #SCs + 18 * μ + 3 * μ := by exact_mod_cast h5
    linarith
  have hcapmax : ∀ e : V ⊕ Fin S.Δ, chi6 S c ψ zz ω k e ≤ max cV cC := by
    intro e; rcases e with v | c'
    · exact (hI.capV v).trans (le_max_left _ _)
    · exact (hI.capC c').trans (le_max_right _ _)
  have hT : TPP S Fb (A2.Ubk S c ψ zz k) (S.lift E C') BX (max cV cC / 2)
      (SV / θV + Mb + 21 * μ) (SC / θC + 21 * μ) pV pC :=
    ⟨lf_BX1 hBX, lf_BX2 hBX, fun e => by
      have := load_half hI.base hω hw e; have := hcapmax e; linarith,
      hfK _ hMA, hfK _ hMB, hfC, hP.p1V, hP.p1C, hP.p2V, hP.p2C, hN.numV, hN.numC⟩
  obtain ⟨z, hz0, hzl, hzA, hzF, hzD⟩ := exists_trailP hT (hvalid r).1 (hvalid r).2
  refine ⟨Function.update zz r z, ?_⟩
  have hold : ∀ r' : Fin c.nR, r'.val < k → Function.update zz r z r' = zz r' := by
    intro r' h
    exact Function.update_of_ne (fun e => by rw [e] at h; simp [hr] at h) _ _
  have hnewr : Function.update zz r z r = z := Function.update_self _ _ _
  have hell : A2.ell S c ψ r = tlen (A2.es S c ψ r) (A2.et S c ψ r) := rfl
  have hreq : ∀ r' : Fin c.nR, ¬ r'.val < k → r'.val < k + 1 → r' = r := by
    intro r' h1 h2; exact Fin.ext (by simp [hr]; omega)
  have hI0 := hI.base
  -- the free positions grow by at most one at an interior element of the new trail
  have hfp : ∀ e, ∑ p ∈ A2.freepos S c ψ (Function.update zz r z) (k + 1) e, 2 * (1 + wt S c p.1 * om S ω e) ≤
      ∑ p ∈ A2.freepos S c ψ zz k e, 2 * (1 + wt S c p.1 * om S ω e) +
        (if ∃ i, 0 < i ∧ i < A2.ell S c ψ r ∧ el (z i) = e then 2 * (1 + wt S c r * om S ω e) else 0) := by
    intro e
    have hsub : ∀ p ∈ A2.freepos S c ψ (Function.update zz r z) (k + 1) e,
        p ∈ A2.freepos S c ψ zz k e ∨ (p.1 = r ∧ 0 < p.2 ∧ p.2 < A2.ell S c ψ r ∧ el (z p.2) = e) := by
      intro p hp
      simp only [A2.freepos, mem_filter, mem_product, mem_univ, mem_range, true_and] at hp ⊢
      obtain ⟨hp0, hp1, hp2, hp3, hp4⟩ := hp
      by_cases h : p.1.val < k
      · left
        rw [hold p.1 h] at hp4
        exact ⟨hp0, h, hp2, hp3, hp4⟩
      · right
        have e1 := hreq p.1 h hp1
        rw [e1] at hp3 hp4 ⊢
        rw [hnewr] at hp4
        exact ⟨rfl, hp2, hp3, hp4⟩
    have hg : ∀ p : Fin c.nR × ℕ, 0 ≤ 2 * (1 + wt S c p.1 * om S ω e) := fun p => by
      have := wt_nn (S := S) (c := c) p.1; have := om_nn (S := S) hω e; positivity
    by_cases hnew : ∃ i, 0 < i ∧ i < A2.ell S c ψ r ∧ el (z i) = e
    · rw [if_pos hnew]
      obtain ⟨i0, hi0, hi0l, hi0e⟩ := hnew
      have hsub2 : A2.freepos S c ψ (Function.update zz r z) (k + 1) e ⊆
          insert (r, i0) (A2.freepos S c ψ zz k e) := by
        intro p hp
        rcases hsub p hp with h | ⟨h1, h2, h3, h4⟩
        · exact mem_insert_of_mem h
        · apply mem_insert.2; left
          have : p.2 = i0 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hl | hl
            · exact hzD p.2 i0 h2 hl (by rw [← hell]; exact hi0l) (h4.trans hi0e.symm)
            · exact hzD i0 p.2 hi0 hl (by rw [← hell]; exact h3) (hi0e.trans h4.symm)
          exact Prod.ext h1 this
      refine (sum_le_sum_of_subset_of_nonneg hsub2 (fun p _ _ => hg p)).trans ?_
      exact sum_insert_le' (A2.freepos S c ψ zz k e) (r, i0) (fun p => 2 * (1 + wt S c p.1 * om S ω e)) hg
    · rw [if_neg hnew, add_zero]
      have hsub2 : A2.freepos S c ψ (Function.update zz r z) (k + 1) e ⊆ A2.freepos S c ψ zz k e := by
        intro p hp
        rcases hsub p hp with h | ⟨h1, h2, h3, h4⟩
        · exact h
        · exact absurd ⟨p.2, h2, h3, h4⟩ hnew
      exact sum_le_sum_of_subset_of_nonneg hsub2 (fun p _ _ => hg p)
  have hchi : ∀ e, chi6 S c ψ (Function.update zz r z) ω (k + 1) e ≤ chi6 S c ψ zz ω k e +
      (if ∃ i, 0 < i ∧ i < A2.ell S c ψ r ∧ el (z i) = e then 2 * (1 + wt S c r * om S ω e) else 0) := by
    intro e; unfold chi6; have := hfp e; linarith
  -- an interior element of the new trail is unsaturated
  have hins : ∀ e, (∃ i, 0 < i ∧ i < A2.ell S c ψ r ∧ el (z i) = e) → e ∉ Fb := by
    rintro e ⟨i, hi0, hil, rfl⟩
    exact (hzF i hi0 (by rw [← hell]; exact hil)).1
  have hbase : A2.InvK S c ψ (Function.update zz r z) (6 * c.nR) (k + 1) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun e => freepos_card _ e⟩
    · intro r' hr'
      by_cases h : r'.val < k
      · rw [hold r' h]; exact hI0.ends r' h
      · rw [hreq r' h hr', hnewr]; exact ⟨hz0, by rw [hell]; exact hzl⟩
    · intro r' hr' i hi
      by_cases h : r'.val < k
      · rw [hold r' h]; exact hI0.arcs r' h i hi
      · have e1 := hreq r' h hr'
        rw [e1] at hi
        rw [e1, hnewr]
        rw [hell] at hi
        exact ⟨(hzA i hi).1, (hzA i hi).2.1⟩
    · intro r' hr' i hi0 hi
      by_cases h : r'.val < k
      · rw [hold r' h]; exact hI0.inner r' h i hi0 hi
      · have e1 := hreq r' h hr'
        rw [e1] at hi
        rw [e1, hnewr]
        rw [hell] at hi
        obtain ⟨h1, h2, h3⟩ := hzF i hi0 hi
        refine ⟨h2, h3, ?_⟩
        intro hm
        exact h1 (by simp [hFb, hm])
    · intro r' hr' i j hi hij hj
      by_cases h : r'.val < k
      · rw [hold r' h]; exact hI0.dist r' h i j hi hij hj
      · have e1 := hreq r' h hr'
        rw [e1] at hj
        rw [e1, hnewr]
        rw [hell] at hj
        exact hzD i j hi hij hj
    · intro r1 r2 h21 h1k i hi i' hi'
      by_cases h : r1.val < k
      · rw [hold r1 h, hold r2 (by omega)]; exact hI0.sep r1 r2 h21 h i hi i' hi'
      · have e1 := hreq r1 h h1k
        rw [e1] at hi
        rw [e1, hnewr, hold r2 (by omega)]
        rw [hell] at hi
        intro heq
        apply (hzA i hi).2.2 (zz r2 i', zz r2 (i' + 1)) _ heq.symm
        simp only [A2.Ubk, mem_biUnion, mem_filter, mem_univ, true_and, mem_image, mem_range]
        exact ⟨r2, by omega, i', hi', rfl⟩
    · intro r1 r2 h21 h1k hm i hi0 hi j hj
      by_cases h : r1.val < k
      · rw [hold r1 h, hold r2 (by omega)]; exact hI0.mate r1 r2 h21 h hm i hi0 hi j hj
      · have e1 : r1 = r := hreq r1 h h1k
        rw [e1] at hi hm
        rw [e1, hold r2 (by omega)]
        rw [hell] at hi
        obtain ⟨h1, -, -⟩ := hzF i hi0 hi
        rw [hnewr]
        intro heq
        apply h1
        simp only [hFb, mem_union]
        left; right
        simp only [hAT, mem_biUnion, mem_filter, mem_univ, true_and, mem_image, mem_range]
        exact ⟨r2, ⟨by omega, hm⟩, j, by omega, heq.symm⟩
  refine ⟨hbase, ?_, ?_, ?_⟩
  · intro v
    have h := hchi (Sum.inl v)
    split_ifs at h with hn
    · have hv : v ∉ SVs := fun hm => hins _ hn (by simp [hFb, hm])
      simp only [hSVs, mem_filter, mem_univ, true_and, not_lt] at hv
      have : wt S c r * om S ω (Sum.inl v) ≤ μ := by simp only [om, Sum.elim_inl, mul_one]; exact hwμ r
      linarith
    · linarith [hI.capV v]
  · intro c'
    have h := hchi (Sum.inr c')
    split_ifs at h with hn
    · have hv : c' ∉ SCs := fun hm => hins _ hn (by simp [hFb, hm])
      simp only [hSCs, mem_filter, mem_univ, true_and, not_lt] at hv
      have : wt S c r * om S ω (Sum.inr c') ≤ μ * ω := by
        simp only [om, Sum.elim_inr]; exact mul_le_mul_of_nonneg_right (hwμ r) (by linarith)
      linarith
    · linarith [hI.capC c']
  · intro r' hr' i hi0 hi v hv
    by_cases h : r'.val < k
    · rw [hold r' h] at hv; exact hI.restr r' h i hi0 hi v hv
    · have e1 := hreq r' h hr'
      rw [e1] at hi hv
      rw [hnewr] at hv
      rw [hell] at hi
      have h1 := (hzF i hi0 hi).1
      by_contra hc
      push Not at hc
      apply h1
      rw [hv]
      simp [hFb, hMs, hc]

end Step6P

/-! ### The fixed charge and the induction -/
section Fix6
variable {S : Setting V} {E : V → V → Prop} {C' : V → Fin S.Δ → Prop}
variable {c : Circ (FV V S.Δ) (S.lift2 E C')} {ψ : Fin c.nW → FV V S.Δ}
variable {zz : Fin c.nR → ℕ → FV V S.Δ} {ω : ℝ}

/-- every auxiliary arc lies in a member (`GoodMu`, field 6 at `J = ∅`) -/
lemma wt_pos {μ m : ℕ} {β C : ℝ} (hG : c.GoodMu μ m β C) (r : Fin c.nR) : 1 ≤ wt S c r := by
  obtain ⟨-, -, -, -, -, h6, -⟩ := hG
  obtain ⟨G, hGa⟩ := h6 ∅ (fun x => by simp)
  have := hGa (Sum.inr r)
  rw [if_pos (Or.inl ⟨r, rfl⟩)] at this
  have h1 : 1 ≤ #(univ.filter fun f : Fin c.nF => Sum.inr r ∈ c.mem f) := by
    rw [← this]; exact card_le_card (fun f hf => by
      simp only [mem_filter, mem_univ, true_and] at hf ⊢; exact hf.2)
  unfold wt; exact_mod_cast h1

lemma wt_le {μ m : ℕ} {β C : ℝ} (hG : c.GoodMu μ m β C) (r : Fin c.nR) : wt S c r ≤ μ := by
  unfold wt; exact_mod_cast A2.card_G_le hG r

/-- arc ends of auxiliary arcs at a T4 vertex -/
def aux_ends (c : Circ (FV V S.Δ) (S.lift2 E C')) (g : FV V S.Δ ⊕ Fin c.nW) : ℕ :=
  #(univ.filter fun r : Fin c.nR => c.rs r = g) + #(univ.filter fun r : Fin c.nR => c.rt r = g)

lemma Dinc_aux_le (x : FV V S.Δ) :
    Dinc S c x + aux_ends c (Sum.inl x) ≤
      #(univ.filter fun a : DA (S.lift2 E C') ⊕ Fin c.nR => c.src a = Sum.inl x) +
      #(univ.filter fun a : DA (S.lift2 E C') ⊕ Fin c.nR => c.tgt a = Sum.inl x) := by
  have hs : #(univ.filter fun a : DA (S.lift2 E C') ⊕ Fin c.nR => c.src a = Sum.inl x) =
      #(univ.filter fun p : DA (S.lift2 E C') => p.1.1 = x) + #(univ.filter fun r : Fin c.nR => c.rs r = Sum.inl x) := by
    rw [card_filter, card_filter, card_filter, Fintype.sum_sum_type]; simp [Circ.src, Circ.tgt]; exact (Finset.card_filter _ _).symm
  have ht : #(univ.filter fun a : DA (S.lift2 E C') ⊕ Fin c.nR => c.tgt a = Sum.inl x) =
      #(univ.filter fun p : DA (S.lift2 E C') => p.1.2 = x) + #(univ.filter fun r : Fin c.nR => c.rt r = Sum.inl x) := by
    rw [card_filter, card_filter, card_filter, Fintype.sum_sum_type]; simp [Circ.src, Circ.tgt]; exact (Finset.card_filter _ _).symm
  have hD : Dinc S c x ≤ #(univ.filter fun p : DA (S.lift2 E C') => p.1.1 = x) +
      #(univ.filter fun p : DA (S.lift2 E C') => p.1.2 = x) := by
    unfold Dinc; rw [filter_or]; exact card_union_le _ _
  unfold aux_ends; omega

lemma ends_le_fib (Gs : Finset (FV V S.Δ ⊕ Fin c.nW)) (e : V ⊕ Fin S.Δ)
    (hGs : ∀ g, el (S.phiG c ψ g) = e → g ∈ Gs) :
    ∑ r, endc S c ψ r e ≤ ∑ g ∈ Gs, (aux_ends c g : ℝ) := by
  have hs : #(univ.filter fun r : Fin c.nR => el (A2.es S c ψ r) = e) ≤
      ∑ g ∈ Gs, #(univ.filter fun r : Fin c.nR => c.rs r = g) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun r : Fin c.nR => c.rs r) (t := Gs)]
    · exact sum_le_sum fun g _ => card_le_card (by intro r hr; simp only [mem_filter, mem_univ, true_and] at hr ⊢; exact hr.2)
    · intro r hr
      simp only [mem_filter, mem_univ, true_and, Finset.mem_coe] at hr ⊢
      exact hGs _ hr
  have ht : #(univ.filter fun r : Fin c.nR => el (A2.et S c ψ r) = e) ≤
      ∑ g ∈ Gs, #(univ.filter fun r : Fin c.nR => c.rt r = g) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun r : Fin c.nR => c.rt r) (t := Gs)]
    · exact sum_le_sum fun g _ => card_le_card (by intro r hr; simp only [mem_filter, mem_univ, true_and] at hr ⊢; exact hr.2)
    · intro r hr
      simp only [mem_filter, mem_univ, true_and, Finset.mem_coe] at hr ⊢
      exact hGs _ hr
  unfold endc aux_ends
  rw [sum_add_distrib]
  simp only [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
  push_cast
  rw [sum_add_distrib]
  have hs' : (#(univ.filter fun r : Fin c.nR => el (A2.es S c ψ r) = e) : ℝ) ≤
      ∑ g ∈ Gs, (#(univ.filter fun r : Fin c.nR => c.rs r = g) : ℝ) := by exact_mod_cast hs
  have ht' : (#(univ.filter fun r : Fin c.nR => el (A2.et S c ψ r) = e) : ℝ) ≤
      ∑ g ∈ Gs, (#(univ.filter fun r : Fin c.nR => c.rt r = g) : ℝ) := by exact_mod_cast ht
  linarith

/-- **the fixed vertex charge**: `χ6_0(v) ≤ (1+μ)(2B_X + B)` -/
lemma chi0_le_V {μ m : ℕ} {β C BX B : ℝ} (hG : c.GoodMu μ m β C) (hψ : Setting.PsiOK S c ψ)
    (hBX : BXok c BX) (hB : ∀ w : Fin c.nW, (aux_ends c (Sum.inr w) : ℝ) ≤ B) (hB0 : 0 ≤ B) (v : V) :
    Fx S c ω (Sum.inl v) + ∑ r, (1 + wt S c r * om S ω (Sum.inl v)) * endc S c ψ r (Sum.inl v) ≤
      (1 + μ) * (2 * BX + B) := by
  simp only [om, Sum.elim_inl, mul_one]
  set G1 : Finset (FV V S.Δ ⊕ Fin c.nW) := {Sum.inl (Sum.inl (v, false)), Sum.inl (Sum.inl (v, true))}
  set G2 : Finset (FV V S.Δ ⊕ Fin c.nW) := (univ.filter fun w => el (ψ w) = Sum.inl v).image Sum.inr
  have hG2 : #G2 ≤ 1 := by
    refine card_image_le.trans ?_
    rw [Finset.card_le_one]
    intro a ha b hb
    exact hψ.inj a b ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)
  have hdisj : Disjoint G1 G2 := by
    rw [disjoint_left]
    intro g h1 h2
    simp only [G1, G2, mem_insert, mem_singleton, mem_image] at h1 h2
    obtain ⟨w, -, rfl⟩ := h2
    rcases h1 with h | h <;> exact Sum.inr_ne_inl h
  have hends := ends_le_fib (ψ := ψ) (G1 ∪ G2) (Sum.inl v) (by
    intro g hg
    rcases g with x | w
    · apply mem_union_left
      simp only [Setting.phiG, Sum.elim_inl, id] at hg
      rcases x with ⟨u, b⟩ | k
      · simp only [el, Sum.inl.injEq] at hg
        subst hg
        cases b <;> simp [G1]
      · simp [el] at hg
    · apply mem_union_right
      simp only [Setting.phiG, Sum.elim_inr] at hg
      simp only [G2, mem_image, mem_filter, mem_univ, true_and]
      exact ⟨w, hg, rfl⟩)
  rw [sum_union hdisj] at hends
  have hw : ∀ r, 1 + wt S c r ≤ 1 + μ := fun r => by linarith [wt_le hG r]
  have hsum : ∑ r, (1 + wt S c r) * endc S c ψ r (Sum.inl v) ≤ (1 + μ) * ∑ r, endc S c ψ r (Sum.inl v) := by
    rw [mul_sum]; exact sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (hw r) (endc_nn r _)
  have hFx : Fx S c ω (Sum.inl v) = Dinc S c (Sum.inl (v, false)) + Dinc S c (Sum.inl (v, true)) := by
    unfold Fx; simp only [om, Sum.elim_inl, one_mul]
    have : (univ.filter fun x : FV V S.Δ => el x = Sum.inl v) = {Sum.inl (v, false), Sum.inl (v, true)} := by
      ext x; rcases x with ⟨u, (_ | _)⟩ | k <;> simp [el, eq_comm]
    rw [this, sum_pair (by simp)]
  have hG1 : ∑ g ∈ G1, (aux_ends c g : ℝ) = aux_ends c (Sum.inl (Sum.inl (v, false))) +
      aux_ends c (Sum.inl (Sum.inl (v, true))) := by
    rw [sum_pair (by simp)]
  have hG2s : ∑ g ∈ G2, (aux_ends c g : ℝ) ≤ B := by
    have : ∑ g ∈ G2, (aux_ends c g : ℝ) ≤ #G2 • B := by
      apply sum_le_card_nsmul; intro g hg
      simp only [G2, mem_image] at hg
      obtain ⟨w, -, rfl⟩ := hg
      exact hB w
    refine this.trans ?_
    rw [nsmul_eq_mul]
    have hc : (#G2 : ℝ) ≤ 1 := by exact_mod_cast hG2
    nlinarith
  have hA := Dinc_aux_le (c := c) (Sum.inl (v, false))
  have hBb := Dinc_aux_le (c := c) (Sum.inl (v, true))
  have hA' : (Dinc S c (Sum.inl (v, false)) : ℝ) + aux_ends c (Sum.inl (Sum.inl (v, false))) ≤ BX :=
    le_trans (by exact_mod_cast hA) (hBX _)
  have hB' : (Dinc S c (Sum.inl (v, true)) : ℝ) + aux_ends c (Sum.inl (Sum.inl (v, true))) ≤ BX :=
    le_trans (by exact_mod_cast hBb) (hBX _)
  have hμ : (0 : ℝ) ≤ μ := Nat.cast_nonneg _
  have d1 : (0 : ℝ) ≤ Dinc S c (Sum.inl (v, false)) := Nat.cast_nonneg _
  have d2 : (0 : ℝ) ≤ Dinc S c (Sum.inl (v, true)) := Nat.cast_nonneg _
  rw [hFx]
  nlinarith

/-- **the fixed colour charge**: `χ6_0(k) ≤ (1 + μ ω) B_X` -/
lemma chi0_le_C {μ m : ℕ} {β C BX : ℝ} (hG : c.GoodMu μ m β C) (hμ1 : 1 ≤ μ) (hψA : ∀ w, ∃ v, el (ψ w) = Sum.inl v)
    (hBX : BXok c BX) (hω : 1 ≤ ω) (k : Fin S.Δ) :
    Fx S c ω (Sum.inr k) + ∑ r, (1 + wt S c r * om S ω (Sum.inr k)) * endc S c ψ r (Sum.inr k) ≤
      (1 + μ * ω) * BX := by
  simp only [om, Sum.elim_inr]
  have hends := ends_le_fib (ψ := ψ) {Sum.inl (Sum.inr k)} (Sum.inr k) (by
    intro g hg
    rcases g with x | w
    · simp only [Setting.phiG, Sum.elim_inl, id] at hg
      rcases x with ⟨u, b⟩ | k'
      · simp [el] at hg
      · simp only [el, Sum.inr.injEq] at hg
        subst hg; simp
    · simp only [Setting.phiG, Sum.elim_inr] at hg
      obtain ⟨v, hv⟩ := hψA w
      rw [hv] at hg; exact absurd hg Sum.inl_ne_inr)
  rw [sum_singleton] at hends
  have hw : ∀ r, 1 + wt S c r * ω ≤ 1 + μ * ω := fun r => by
    have := mul_le_mul_of_nonneg_right (wt_le hG r) (by linarith : (0 : ℝ) ≤ ω); linarith
  have hsum : ∑ r, (1 + wt S c r * ω) * endc S c ψ r (Sum.inr k) ≤ (1 + μ * ω) * ∑ r, endc S c ψ r (Sum.inr k) := by
    rw [mul_sum]; exact sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (hw r) (endc_nn r _)
  have hFx : Fx S c ω (Sum.inr k) = ω * Dinc S c (Sum.inr k) := by
    unfold Fx; simp only [om, Sum.elim_inr]
    have : (univ.filter fun x : FV V S.Δ => el x = Sum.inr k) = {Sum.inr k} := by
      ext x; rcases x with ⟨u, b⟩ | k0 <;> simp [el, eq_comm]
    rw [this, sum_singleton]
  have hA := Dinc_aux_le (c := c) (Sum.inr k)
  have hA' : (Dinc S c (Sum.inr k) : ℝ) + aux_ends c (Sum.inl (Sum.inr k)) ≤ BX :=
    le_trans (by exact_mod_cast hA) (hBX _)
  have hμ : (0 : ℝ) ≤ μ := Nat.cast_nonneg _
  have d1 : (0 : ℝ) ≤ Dinc S c (Sum.inr k) := Nat.cast_nonneg _
  have hμ1' : (1 : ℝ) ≤ μ := by exact_mod_cast hμ1
  have hμω : ω ≤ 1 + μ * ω := by nlinarith
  rw [hFx]
  nlinarith

/-- **the prepaid T6 induction** -/
lemma exists_invP {μ m : ℕ} {β C hstar cV cC pV pC BX SV SC Mb : ℝ}
    (hG : c.GoodMu μ m β C) (hψ : Setting.PsiOK S c ψ)
    (hBX : BXok c BX) (hP : Pool6 S pV pC) (hN : Num6 μ ω hstar cV cC pV pC BX SV SC Mb)
    (hMA : (#(univ.filter fun v => S.inA v ∧ hstar < hdef S v) : ℝ) ≤ Mb)
    (hMB : (#(univ.filter fun v => S.inB v ∧ hstar < hdef S v) : ℝ) ≤ Mb)
    (hSVn : 2 * (Fintype.card (DA (S.lift2 E C')) : ℝ) + ∑ r, 2 * (A2.ell S c ψ r : ℝ) * (1 + wt S c r) ≤ SV)
    (hSCn : ω * (Fintype.card (DA (S.lift2 E C')) : ℝ) + ∑ r, (A2.ell S c ψ r : ℝ) * (1 + wt S c r * ω) ≤ SC)
    (h0V : ∀ v, Fx S c ω (Sum.inl v) + ∑ r, (1 + wt S c r * om S ω (Sum.inl v)) * endc S c ψ r (Sum.inl v) ≤ cV)
    (h0C : ∀ k, Fx S c ω (Sum.inr k) + ∑ r, (1 + wt S c r * om S ω (Sum.inr k)) * endc S c ψ r (Sum.inr k) ≤ cC) :
    ∃ zz : Fin c.nR → ℕ → FV V S.Δ, InvKP S c ψ zz ω hstar cV cC c.nR := by
  have hvalid := fun r => A2.valid_ends (ψ := ψ) hG hψ r
  have hw := wt_pos (S := S) hG
  have hSV : ∀ (zz' : Fin c.nR → ℕ → FV V S.Δ) k, A2.InvK S c ψ zz' (6 * c.nR) k →
      ∑ v, chi6 S c ψ zz' ω k (Sum.inl v) ≤ SV := fun zz' k _ => (chi6_sumV k).trans hSVn
  have hSC : ∀ (zz' : Fin c.nR → ℕ → FV V S.Δ) k, A2.InvK S c ψ zz' (6 * c.nR) k →
      ∑ c', chi6 S c ψ zz' ω k (Sum.inr c') ≤ SC := fun zz' k hI => (chi6_sumC hI hN.hω).trans hSCn
  have key : ∀ k ≤ c.nR, ∃ zz : Fin c.nR → ℕ → FV V S.Δ, InvKP S c ψ zz ω hstar cV cC k := by
    intro k
    induction k with
    | zero =>
      intro _
      set zz0 : Fin c.nR → ℕ → FV V S.Δ := fun r _ => A2.es S c ψ r
      have hfp0 : ∀ e, A2.freepos S c ψ zz0 0 e = ∅ := by
        intro e; ext p; simp [A2.freepos]
      refine ⟨zz0, ⟨⟨fun r hr => absurd hr (by omega), fun r hr => absurd hr (by omega),
        fun r hr => absurd hr (by omega), fun r hr => absurd hr (by omega),
        fun r r' _ hr => absurd hr (by omega), fun r r' _ hr => absurd hr (by omega),
        fun e => freepos_card _ e⟩, ?_, ?_, fun r hr => absurd hr (by omega)⟩⟩
      · intro v; unfold chi6; rw [hfp0, sum_empty, add_zero]; exact h0V v
      · intro k; unfold chi6; rw [hfp0, sum_empty, add_zero]; exact h0C k
    | succ k ih =>
      intro hk
      obtain ⟨zz, hI⟩ := ih (by omega)
      exact step6P hG hψ hvalid hBX hw hP hN hMA hMB hSV hSC (by omega) hI
  exact key _ le_rfl

end Fix6

/-! ### exact pools, the Markov restriction and the restricted injection of the new vertices -/
section Pools
variable {S : Setting V}

lemma hdef_le_sub (v : V) : (S.Δ : ℝ) - hdef S v ≤ #(univ.filter fun k => k ∈ S.P v) := by
  unfold hdef
  have e := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin S.Δ))) (fun k => k ∈ S.P v)
  simp only [card_univ, Fintype.card_fin] at e
  have : (S.Δ : ℝ) = #(univ.filter fun k => k ∈ S.P v) + #(univ.filter fun k => k ∉ S.P v) := by exact_mod_cast e.symm
  linarith

lemma pool6s {dmin ac lam : ℝ} (hdeg : ∀ v, dmin ≤ (S.H.degree v : ℝ))
    (hcA : dmin ≤ (#(univ.filter fun u => S.inA u) : ℝ))
    (hacs : ∀ k, (#(univ.filter fun v => S.inA v ∧ k ∉ S.P v) : ℝ) ≤ ac ∧
      (#(univ.filter fun v => S.inB v ∧ k ∉ S.P v) : ℝ) ≤ ac) (hlam : ∀ v, hdef S v ≤ lam)
    (hac0 : 0 ≤ ac) (hlam0 : 0 ≤ lam) :
    Pool6 S (dmin - ac) (S.Δ - 2 * lam) := by
  have hA : ∀ u, S.inA u → (S.H.degree u : ℝ) ≤ #(univ.filter fun z' => S.Arc (Sum.inl (u, false), z')) := by
    intro u hz
    have h1 : #(univ.filter fun v => S.H.Adj u v) ≤ #(univ.filter fun z' => S.Arc (Sum.inl (u, false), z')) := by
      apply Finset.card_le_card_of_injOn (fun v => (Sum.inl (v, true) : FV V S.Δ))
      · intro v hv
        simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hv
        exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_univ _,
          (show S.H.Adj u v ∧ S.inA u ∧ S.inB v from ⟨hv, hz, S.inB_of_adj hv hz⟩)⟩)
      · intro v _ w _ h; simpa using h
    rw [S.card_neigh] at h1
    exact_mod_cast h1
  have hB : ∀ u, S.inB u → (S.Δ : ℝ) - hdef S u ≤ #(univ.filter fun z' => S.Arc (Sum.inl (u, true), z')) := by
    intro u hz
    have h1 : #(univ.filter fun c => c ∈ S.P u) ≤ #(univ.filter fun z' => S.Arc (Sum.inl (u, true), z')) := by
      apply Finset.card_le_card_of_injOn (fun c => (Sum.inr c : FV V S.Δ))
      · intro c hc
        simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hc
        exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_univ _, (show c ∈ S.P u ∧ S.inB u from ⟨hc, hz⟩)⟩)
      · intro v _ w _ h; simpa using h
    have := hdef_le_sub (S := S) u
    have h1' : (#(univ.filter fun c => c ∈ S.P u) : ℝ) ≤ #(univ.filter fun z' => S.Arc (Sum.inl (u, true), z')) := by
      exact_mod_cast h1
    linarith
  have hC : ∀ c : Fin S.Δ, dmin - ac ≤ #(univ.filter fun z' => S.Arc (Sum.inr c, z')) := by
    intro c
    have h1 : #(univ.filter fun u => S.inA u ∧ c ∈ S.P u) ≤ #(univ.filter fun z' => S.Arc (Sum.inr c, z')) := by
      apply Finset.card_le_card_of_injOn (fun u => (Sum.inl (u, false) : FV V S.Δ))
      · intro u hu
        simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hu
        exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_univ _, (show c ∈ S.P u ∧ S.inA u from ⟨hu.2, hu.1⟩)⟩)
      · intro v _ w _ h; simpa using h
    have h2 : #(univ.filter fun u => S.inA u) ≤ #(univ.filter fun u => S.inA u ∧ c ∈ S.P u) + #(univ.filter fun u => S.inA u ∧ c ∉ S.P u) := by
      refine (card_le_card ?_).trans (card_union_le _ _)
      intro u hu
      simp only [mem_filter, mem_univ, true_and, mem_union] at hu ⊢
      by_cases h : c ∈ S.P u
      · exact Or.inl ⟨hu, h⟩
      · exact Or.inr ⟨hu, h⟩
    have h3 : (#(univ.filter fun u => S.inA u) : ℝ) ≤ #(univ.filter fun u => S.inA u ∧ c ∈ S.P u) + #(univ.filter fun u => S.inA u ∧ c ∉ S.P u) := by exact_mod_cast h2
    have h4 : (#(univ.filter fun u => S.inA u ∧ c ∈ S.P u) : ℝ) ≤ #(univ.filter fun z' => S.Arc (Sum.inr c, z')) := by exact_mod_cast h1
    have := (hacs c).1
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz hc
    rcases z with ⟨u, (_ | _)⟩ | c
    · have := hA u hz; have := hdeg u; linarith
    · simp [cls] at hc
    · exact hC c
  · intro z hz hc
    rcases z with ⟨u, (_ | _)⟩ | c
    · simp [cls] at hc
    · have := hB u hz; have := hlam u; linarith
    · simp [cls] at hc
  · intro z t hz ht hc hc1
    rcases z with ⟨u, (_ | _)⟩ | c <;> rcases t with ⟨w, (_ | _)⟩ | d <;> simp [cls] at hc hc1
    · -- A -> B -> C
      have h1 : #(univ.filter fun v => S.H.Adj u v ∧ d ∈ S.P v) ≤
          #(univ.filter fun z' => S.Arc (Sum.inl (u, false), z') ∧ S.Arc (z', Sum.inr d)) := by
        apply Finset.card_le_card_of_injOn (fun v => (Sum.inl (v, true) : FV V S.Δ))
        · intro v hv
          simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hv
          exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_univ _,
            (show (S.H.Adj u v ∧ S.inA u ∧ S.inB v) ∧ (d ∈ S.P v ∧ S.inB v) from
              ⟨⟨hv.1, hz, S.inB_of_adj hv.1 hz⟩, hv.2, S.inB_of_adj hv.1 hz⟩)⟩)
        · intro v _ w _ h; simpa using h
      have h2 : #(univ.filter fun v => S.H.Adj u v) ≤
          #(univ.filter fun v => S.H.Adj u v ∧ d ∈ S.P v) + #(univ.filter fun v => S.inB v ∧ d ∉ S.P v) := by
        refine (card_le_card ?_).trans (card_union_le _ _)
        intro v hv
        simp only [mem_filter, mem_univ, true_and, mem_union] at hv ⊢
        by_cases h : d ∈ S.P v
        · exact Or.inl ⟨hv, h⟩
        · exact Or.inr ⟨S.inB_of_adj hv hz, h⟩
      rw [S.card_neigh] at h2
      have h3 : ((S.H.degree u : ℕ) : ℝ) ≤ #(univ.filter fun v => S.H.Adj u v ∧ d ∈ S.P v) +
          #(univ.filter fun v => S.inB v ∧ d ∉ S.P v) := by exact_mod_cast h2
      have h4 : (#(univ.filter fun v => S.H.Adj u v ∧ d ∈ S.P v) : ℝ) ≤
          #(univ.filter fun z' => S.Arc (Sum.inl (u, false), z') ∧ S.Arc (z', Sum.inr d)) := by exact_mod_cast h1
      have := (hacs d).2
      have := hdeg u
      linarith
    · -- C -> A -> B
      have h1 : #(univ.filter fun v => S.H.Adj w v ∧ c ∈ S.P v) ≤
          #(univ.filter fun z' => S.Arc (Sum.inr c, z') ∧ S.Arc (z', Sum.inl (w, true))) := by
        apply Finset.card_le_card_of_injOn (fun v => (Sum.inl (v, false) : FV V S.Δ))
        · intro v hv
          simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hv
          have hA' : S.inA v := S.inA_of_adj hv.1.symm ht
          exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_univ _,
            (show (c ∈ S.P v ∧ S.inA v) ∧ (S.H.Adj v w ∧ S.inA v ∧ S.inB w) from
              ⟨⟨hv.2, hA'⟩, hv.1.symm, hA', ht⟩)⟩)
        · intro v _ w _ h; simpa using h
      have h2 : #(univ.filter fun v => S.H.Adj w v) ≤
          #(univ.filter fun v => S.H.Adj w v ∧ c ∈ S.P v) + #(univ.filter fun v => S.inA v ∧ c ∉ S.P v) := by
        refine (card_le_card ?_).trans (card_union_le _ _)
        intro v hv
        simp only [mem_filter, mem_univ, true_and, mem_union] at hv ⊢
        by_cases h : c ∈ S.P v
        · exact Or.inl ⟨hv, h⟩
        · exact Or.inr ⟨S.inA_of_adj hv.symm ht, h⟩
      rw [S.card_neigh] at h2
      have h3 : ((S.H.degree w : ℕ) : ℝ) ≤ #(univ.filter fun v => S.H.Adj w v ∧ c ∈ S.P v) +
          #(univ.filter fun v => S.inA v ∧ c ∉ S.P v) := by exact_mod_cast h2
      have h4 : (#(univ.filter fun v => S.H.Adj w v ∧ c ∈ S.P v) : ℝ) ≤
          #(univ.filter fun z' => S.Arc (Sum.inr c, z') ∧ S.Arc (z', Sum.inl (w, true))) := by exact_mod_cast h1
      have := (hacs c).1
      have := hdeg w
      linarith
  · intro z t hz ht hc hc1
    rcases z with ⟨u, (_ | _)⟩ | c <;> rcases t with ⟨w, (_ | _)⟩ | d <;> simp [cls] at hc hc1
    -- B -> C -> A
    have h1 : #(univ.filter fun c => c ∈ S.P u ∧ c ∈ S.P w) ≤
        #(univ.filter fun z' => S.Arc (Sum.inl (u, true), z') ∧ S.Arc (z', Sum.inl (w, false))) := by
      apply Finset.card_le_card_of_injOn (fun c => (Sum.inr c : FV V S.Δ))
      · intro c hc
        simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hc
        exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_univ _,
          (show (c ∈ S.P u ∧ S.inB u) ∧ (c ∈ S.P w ∧ S.inA w) from ⟨⟨hc.1, hz⟩, hc.2, ht⟩)⟩)
      · intro v _ w _ h; simpa using h
    have h2 : (S.Δ : ℝ) ≤ #(univ.filter fun c => c ∈ S.P u ∧ c ∈ S.P w) +
        #(univ.filter fun c => c ∉ S.P u) + #(univ.filter fun c => c ∉ S.P w) := by
      have : (univ : Finset (Fin S.Δ)) ⊆ (univ.filter fun c => c ∈ S.P u ∧ c ∈ S.P w) ∪
          (univ.filter fun c => c ∉ S.P u) ∪ (univ.filter fun c => c ∉ S.P w) := by
        intro c _
        simp only [mem_filter, mem_univ, true_and, mem_union]
        by_cases h : c ∈ S.P u
        · by_cases h' : c ∈ S.P w
          · exact Or.inl (Or.inl ⟨h, h'⟩)
          · exact Or.inr h'
        · exact Or.inl (Or.inr h)
      have h3 := (card_le_card this).trans ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_union_le _ _) _))
      simp only [card_univ, Fintype.card_fin] at h3
      exact_mod_cast h3
    have h4 : (#(univ.filter fun c => c ∈ S.P u ∧ c ∈ S.P w) : ℝ) ≤
        #(univ.filter fun z' => S.Arc (Sum.inl (u, true), z') ∧ S.Arc (z', Sum.inl (w, false))) := by
      exact_mod_cast h1
    have := hlam u
    have := hlam w
    unfold hdef at this
    have h5 : hdef S u ≤ lam := hlam u
    unfold hdef at h5
    linarith

/-- **the Markov restriction, per side**: `#{v | P v ∧ h_v > h*} ≤ Δ a_c / h*` when each colour misses
at most `a_c` vertices of `P` -/
lemma markov_side (P : V → Prop) {ac hstar : ℝ} (hac : ∀ k, (#(univ.filter fun v => P v ∧ k ∉ S.P v) : ℝ) ≤ ac)
    (hs : 0 < hstar) :
    (#(univ.filter fun v => P v ∧ hstar < hdef S v) : ℝ) ≤ S.Δ * ac / hstar := by
  set g : V → ℝ := fun v => if P v then hdef S v else 0 with hg
  have hsum : ∑ v, g v ≤ S.Δ * ac := by
    have e1 : ∀ v, g v = ∑ k : Fin S.Δ, (if P v ∧ k ∉ S.P v then (1 : ℝ) else 0) := by
      intro v
      simp only [hg, hdef]
      by_cases hv : P v
      · simp only [hv, if_true, true_and]; rw [← sum_boole]
      · simp [hv]
    simp_rw [e1]
    rw [sum_comm]
    calc _ ≤ ∑ _k : Fin S.Δ, ac := sum_le_sum fun k _ => by
          rw [sum_boole]; exact_mod_cast hac k
      _ = S.Δ * ac := by simp
  have h := markov_card g (fun v => by simp only [hg]; split_ifs <;> simp [hdef]) hs hsum
  refine le_trans (le_of_eq ?_) h
  congr 2; ext v; simp only [mem_filter, mem_univ, true_and, hg]
  split_ifs with hv <;> simp [hv, hs.not_gt]

end Pools

section InjP
variable {S : Setting V} {E : V → V → Prop} {C' : V → Fin S.Δ → Prop}
variable {c : Circ (FV V S.Δ) (S.lift2 E C')}

/-- the degree bound `B` of the new vertices of T4 -/
def BWok (c : Circ (FV V S.Δ) (S.lift2 E C')) (B : ℝ) : Prop :=
  ∀ w : Fin c.nW, (#(univ.filter fun a : DA (S.lift2 E C') ⊕ Fin c.nR => c.src a = Sum.inr w) : ℝ) +
    #(univ.filter fun a : DA (S.lift2 E C') ⊕ Fin c.nR => c.tgt a = Sum.inr w) ≤ B

lemma forbW_card_B {μ m : ℕ} {β C B : ℝ} (hG : c.GoodMu μ m β C) (hB : BWok c B) (w : Fin c.nW) :
    (#(A2.forbW c w) : ℝ) ≤ 2 * μ * B := by
  have hG' := hG
  obtain ⟨g1, -⟩ := hG'
  set Fw : Finset (Fin c.nF) := univ.filter fun f => Sum.inr w ∈ c.verts f
  set Inc : Finset (DA (S.lift2 E C') ⊕ Fin c.nR) :=
    univ.filter fun a => c.src a = Sum.inr w ∨ c.tgt a = Sum.inr w
  have hInc : (#Inc : ℝ) ≤ B := by
    refine le_trans ?_ (hB w)
    have : #Inc ≤ #(univ.filter fun a : DA (S.lift2 E C') ⊕ Fin c.nR => c.src a = Sum.inr w) +
        #(univ.filter fun a : DA (S.lift2 E C') ⊕ Fin c.nR => c.tgt a = Sum.inr w) := by
      refine (card_le_card ?_).trans (card_union_le _ _)
      intro a ha
      simp only [Inc, mem_filter, mem_univ, true_and] at ha
      simp only [mem_union, mem_filter, mem_univ, true_and]
      exact ha
    exact_mod_cast this
  have hFw : #Fw ≤ μ * #Inc := by
    have hsub : Fw ⊆ Inc.biUnion (fun a => univ.filter fun f : Fin c.nF => a ∈ c.mem f) := by
      intro f hf
      simp only [Fw, mem_filter, mem_univ, true_and, Circ.verts, mem_union, mem_image] at hf
      simp only [mem_biUnion, Inc, mem_filter, mem_univ, true_and]
      rcases hf with ⟨a, ha, h⟩ | ⟨a, ha, h⟩
      · exact ⟨a, Or.inl h, ha⟩
      · exact ⟨a, Or.inr h, ha⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    calc ∑ a ∈ Inc, #(univ.filter fun f : Fin c.nF => a ∈ c.mem f) ≤ ∑ a ∈ Inc, μ :=
          sum_le_sum fun a _ => by convert g1 a using 2 <;> first | rfl | (ext; simp)
      _ = μ * #Inc := by rw [sum_const, smul_eq_mul]; ring
  have hsub2 : (A2.forbW c w).image (fun v => some (Sum.inl v : V ⊕ Fin S.Δ)) ⊆
      Fw.biUnion (fun f => ((c.verts f).erase (Sum.inr w)).image A2.oel) := by
    intro o ho
    simp only [A2.forbW, mem_image, mem_filter, mem_univ, true_and] at ho
    obtain ⟨v, ⟨f, hf, x, hx, hel⟩, rfl⟩ := ho
    simp only [mem_biUnion, Fw, mem_filter, mem_univ, true_and, mem_image]
    exact ⟨f, hf, Sum.inl x, mem_erase.2 ⟨by simp, hx⟩, by simp [A2.oel, hel]⟩
  have h1 : #(A2.forbW c w) ≤ 2 * #Fw := by
    have e := card_image_of_injective (A2.forbW c w) (f := fun v => some (Sum.inl v : V ⊕ Fin S.Δ))
      (fun a b h => by simpa using h)
    rw [← e]
    refine (card_le_card hsub2).trans (card_biUnion_le.trans ?_)
    calc ∑ f ∈ Fw, #(((c.verts f).erase (Sum.inr w)).image A2.oel) ≤ ∑ f ∈ Fw, 2 := by
          refine sum_le_sum fun f hf => card_image_le.trans ?_
          have hw : (Sum.inr w : FV V S.Δ ⊕ Fin c.nW) ∈ c.verts f := by
            simpa [Fw] using hf
          rw [card_erase_of_mem hw]
          have := A2.verts_card_le hG f
          omega
      _ = 2 * #Fw := by rw [sum_const, smul_eq_mul]; ring
  have h2 : #(A2.forbW c w) ≤ 2 * (μ * #Inc) := by
    have := Nat.mul_le_mul_left 2 hFw
    omega
  have h3 : (#(A2.forbW c w) : ℝ) ≤ 2 * (μ * #Inc) := by exact_mod_cast h2
  have hμ0 : (0 : ℝ) ≤ μ := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hInc hμ0]

/-- **the restricted injection of the new vertices**: into class-`A`
vertices with `h ≤ h*`, avoiding the original vertices of their members -/
lemma exists_jwP {μ m : ℕ} {β C B hstar : ℝ} (hG : c.GoodMu μ m β C) (hB : BWok c B) (hB0 : 0 ≤ B)
    (hcard : 2 * μ * B + c.nW < #(univ.filter fun u => S.inA u ∧ hdef S u ≤ hstar)) :
    ∃ ψ : Fin c.nW → FV V S.Δ, Setting.PsiOK S c ψ ∧ (∀ w, ∃ v, el (ψ w) = Sum.inl v) ∧
      (∀ w v, el (ψ w) = Sum.inl v → hdef S v ≤ hstar) ∧ ∀ w, cls (ψ w) = 0 := by
  set M : ℕ := ⌊2 * μ * B⌋₊
  have hB0' : 0 ≤ 2 * μ * B := by positivity
  let Forb : ℕ → Finset V := fun i => if h : i < c.nW then A2.forbW c ⟨i, h⟩ else ∅
  have hF : ∀ i < c.nW, #(Forb i) ≤ M := by
    intro i hi
    simp only [Forb, dif_pos hi]
    exact Nat.le_floor (forbW_card_B hG hB _)
  have hA : M + c.nW < #(univ.filter fun u => S.inA u ∧ hdef S u ≤ hstar) := by
    have h1 : (M : ℝ) ≤ 2 * μ * B := Nat.floor_le hB0'
    have : ((M + c.nW : ℕ) : ℝ) < #(univ.filter fun u => S.inA u ∧ hdef S u ≤ hstar) := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨g, hg1, hg2⟩ := A2.exists_inj_avoid _ Forb M c.nW hF hA
  refine ⟨fun w => Sum.inl (g w.val, false), ⟨?_, ?_, ?_⟩, fun w => ⟨g w.val, rfl⟩, ?_, fun w => rfl⟩
  · intro w w' h
    simp only [el, Sum.inl.injEq] at h
    exact Fin.ext (hg2 w.val w.isLt w'.val w'.isLt h)
  · intro w
    have := (hg1 w.val w.isLt).1
    simp only [mem_filter, mem_univ, true_and] at this
    exact this.1
  · intro f x w hx hw h
    exfalso
    have := (hg1 w.val w.isLt).2
    simp only [Forb, dif_pos w.isLt] at this
    apply this
    simp only [A2.forbW, mem_filter, mem_univ, true_and]
    exact ⟨f, hw, x, hx, by simpa [el] using h⟩
  · intro w v h
    simp only [el, Sum.inl.injEq] at h
    have := (hg1 w.val w.isLt).1
    simp only [mem_filter, mem_univ, true_and] at this
    rw [← h]; exact this.2

end InjP

end E4
end T8
end

end OverfullExplicit.Palette
