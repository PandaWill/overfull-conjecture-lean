import OverfullExplicit.Palette.ResEH

/-!
# Restricted windows

The window of the transport at `(a, z)` only needs the partners `b` with `abz` an allowed triangle
of `G⁺` (`T10.Alw`), a population of at most `Δ` (`ResH.alw_card`).
* `winSR`, `cand_winR`, `cover_trans_winR`: T12 with the restricted windows `winSR`.
* `winS_leR`, `t9wAtGR`: G's packing with windows depending on the centre.
-/

namespace OverfullExplicit.Palette.Bridges

open Finset

namespace Pal
section WinR
open Cut
open scoped Classical
open OverfullExplicit.Palette.T10 (Gp gadj Alw)
open OverfullExplicit.Palette.Greedy

variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ}

/-- the restricted window `N_{a,z}`: the edges `ab` of `J` with `bz` a `D`-edge and `abz` allowed -/
noncomputable def winSR (H : SimpleGraph V) (P : V → Finset (Fin Δ)) (De : V → V → Prop)
    (Dc : V → Fin Δ → Prop) (J : Finset (Sym2 (V ⊕ Fin Δ))) (a z : V ⊕ Fin Δ) :
    Finset (Sym2 (V ⊕ Fin Δ)) :=
  J.filter fun e' => ∃ b, e' = s(a, b) ∧ PD De Dc s(b, z) ∧ Alw H P a b z

lemma jset_adj (H : SimpleGraph V) (P : V → Finset (Fin Δ)) (Je : V → V → Prop) (Jc : V → Fin Δ → Prop)
    (hJe : ∀ u v, Je u v → Je v u ∧ H.Adj u v) (hJc : ∀ v c, Jc v c → c ∈ P v)
    {e : Sym2 (V ⊕ Fin Δ)} (he : e ∈ Jset Je Jc) {x y : V ⊕ Fin Δ} (hxy : e = s(x, y)) :
    (Gp H P).Adj x y := by
  rw [mem_Jset] at he
  rcases he with ⟨u, v, h, rfl⟩ | ⟨v, c, h, rfl⟩
  · rw [Sym2.eq_iff] at hxy
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hJe u v h).2
    · exact (hJe u v h).2.symm
  · rw [Sym2.eq_iff] at hxy
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hJc v c h)
    · exact (hJc v c h)

lemma at_alw (H : SimpleGraph V) (P : V → Finset (Fin Δ)) (De : V → V → Prop) (Dc : V → Fin Δ → Prop)
    (hDe : ∀ u v, De u v → De v u ∧ H.Adj u v) (hDc : ∀ v c, Dc v c → c ∈ P v)
    {a b z : V ⊕ Fin Δ} (hab : (Gp H P).Adj a b) (h : AT De Dc a b z) : Alw H P a b z := by
  rcases a with u | c <;> rcases b with v | d <;> rcases z with x | f <;> simp only [AT] at h
  · exact ⟨hab, hDc u f h.1, hDc v f h.2, by simp⟩
  · exact ⟨hab, (hDe u x h.1).2, hDc x d h.2, by simp⟩
  · exact ⟨hab, hDc x c h.2, (hDe v x h.1).2, by simp⟩

lemma cand_winR (H : SimpleGraph V) (P : V → Finset (Fin Δ)) (De : V → V → Prop) (Dc : V → Fin Δ → Prop)
    (Je : V → V → Prop) (Jc : V → Fin Δ → Prop)
    (hDe : ∀ u v, De u v → De v u ∧ H.Adj u v) (hDc : ∀ v c, Dc v c → c ∈ P v)
    (hJe : ∀ u v, Je u v → Je v u ∧ H.Adj u v) (hJc : ∀ v c, Jc v c → c ∈ P v)
    (e' : Sym2 (V ⊕ Fin Δ)) (he' : e' ∈ Jset Je Jc) (a z : V ⊕ Fin Δ)
    (ha : a ∈ e') (hz : z ∈ Cand De Dc e') :
    ∃ b, e' = s(a, b) ∧ PD De Dc s(b, z) ∧ Alw H P a b z := by
  simp only [Cand, mem_filter, mem_univ, true_and] at hz
  obtain ⟨a', b', hab, hAT⟩ := hz
  have hadj := jset_adj H P Je Jc hJe hJc he' hab
  have hAl := at_alw H P De Dc hDe hDc hadj hAT
  obtain ⟨h1, h2⟩ := AT_PD De Dc a' b' z hAT
  rw [hab, Sym2.mem_iff] at ha
  rcases ha with rfl | rfl
  · exact ⟨b', hab, h2, hAl⟩
  · exact ⟨a', by rw [hab, Sym2.eq_swap], h1, (ResH.alw_swap12 H P).mp hAl⟩

/-- the restricted windows of the leftover `J` (edges not covered by the packing `𝒮`) are controlled by the
uncovered packing-graph edges at the centre -/
lemma winS_leR (H : SimpleGraph V) (P : V → Finset (Fin Δ)) (E0 : V → V → Prop) (C0 : V → Fin Δ → Prop) (hE : ∀ u v, E0 u v → E0 v u ∧ u ≠ v)
    (De : V → V → Prop) (Dc : V → Fin Δ → Prop) (𝒮 : Finset (Finset (V ⊕ Fin Δ))) (a z : V ⊕ Fin Δ) :
    ((winSR H P De Dc (Jset (fun u v => E0 u v ∧ ¬ TE 𝒮 u v) (fun v c => C0 v c ∧ ¬ TC 𝒮 v c)) a z).card : ℝ) ≤
      ({y | y ∈ (univ.filter fun b => PD De Dc s(b, z) ∧ Alw H P a b z : Finset (V ⊕ Fin Δ)) ∧ (packG E0 C0 hE).Adj a y ∧
        ∀ s ∈ 𝒮, ¬ (a ∈ s ∧ y ∈ s)}.ncard : ℝ) := by
  classical
  set Y : Finset (V ⊕ Fin Δ) := univ.filter fun y => y ∈ (univ.filter fun b => PD De Dc s(b, z) ∧ Alw H P a b z :
    Finset (V ⊕ Fin Δ)) ∧ (packG E0 C0 hE).Adj a y ∧ ∀ s ∈ 𝒮, ¬ (a ∈ s ∧ y ∈ s) with hY
  have hYc : ({y | y ∈ (univ.filter fun b => PD De Dc s(b, z) ∧ Alw H P a b z : Finset (V ⊕ Fin Δ)) ∧
      (packG E0 C0 hE).Adj a y ∧ ∀ s ∈ 𝒮, ¬ (a ∈ s ∧ y ∈ s)}.ncard) = Y.card := by
    rw [hY, ← Set.ncard_coe_finset]; congr 1; ext y; simp
  rw [hYc]
  have hsub : winSR H P De Dc (Jset (fun u v => E0 u v ∧ ¬ TE 𝒮 u v) (fun v c => C0 v c ∧ ¬ TC 𝒮 v c)) a z ⊆
      Y.image (fun y => s(a, y)) := by
    intro e he
    simp only [winSR, mem_filter] at he
    obtain ⟨hJ, b, rfl, hPD, hAl⟩ := he
    rw [mem_image]
    refine ⟨b, ?_, rfl⟩
    rw [hY, mem_filter]
    refine ⟨mem_univ _, by simp [hPD, hAl], ?_⟩
    rw [mem_Jset] at hJ
    rcases hJ with ⟨u, v, ⟨h1, h2⟩, he⟩ | ⟨v, c, ⟨h1, h2⟩, he⟩
    · rw [Sym2.eq_iff] at he
      have huv := (hE u v h1).2
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨h1, fun s hs hh => h2 ⟨huv, s, hs, hh.1, hh.2⟩⟩
      · refine ⟨(hE u v h1).1, fun s hs hh => h2 ⟨huv, s, hs, hh.2, hh.1⟩⟩
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨h1, fun s hs hh => h2 ⟨s, hs, hh.1, hh.2⟩⟩
      · refine ⟨h1, fun s hs hh => h2 ⟨s, hs, hh.2, hh.1⟩⟩
  exact_mod_cast (card_le_card hsub).trans card_image_le

/-- **Cover by reserve triangles, restricted window form**: `cover_trans` with the max-degree
hypothesis `16 δ ≤ θ` replaced by `|J ∩ N_{a,z}| ≤ Wb`, `16 Wb ≤ θ`. -/
theorem cover_trans_winR (H : SimpleGraph V) (P : V → Finset (Fin Δ))
    (De : V → V → Prop) (Dc : V → Fin Δ → Prop) (Je : V → V → Prop) (Jc : V → Fin Δ → Prop)
    (hDe : ∀ u v, De u v → De v u ∧ H.Adj u v) (hDc : ∀ v c, Dc v c → c ∈ P v)
    (hJe : ∀ u v, Je u v → Je v u ∧ H.Adj u v) (hJc : ∀ v c, Jc v c → c ∈ P v)
    (hJDe : ∀ u v, ¬ (Je u v ∧ De u v)) (hJDc : ∀ v c, ¬ (Jc v c ∧ Dc v c))
    (θ Wb : ℝ) (hθ0 : 0 < θ)
    (hwin : ∀ a z : V ⊕ Fin Δ, ((winSR H P De Dc (Jset Je Jc) a z).card : ℝ) ≤ Wb)
    (hcov1 : ∀ u v, Je u v → θ ≤ {c | Dc u c ∧ Dc v c}.ncard)
    (hcov2 : ∀ v c, Jc v c → θ ≤ {u | De v u ∧ Dc u c}.ncard)
    (hnum : 16 * Wb ≤ θ) :
    ∃ 𝒦 : Finset (Finset (V ⊕ Fin Δ)), (∀ t ∈ 𝒦, IsTri H P t) ∧ EdgeDisj 𝒦 ∧
      (∀ u v, Je u v → TE 𝒦 u v) ∧ (∀ v c, Jc v c → TC 𝒦 v c) ∧
      (∀ u v, TE 𝒦 u v → Je u v ∨ De u v) ∧ (∀ v c, TC 𝒦 v c → Jc v c ∨ Dc v c) := by
  classical
  rcases isEmpty_or_nonempty (V ⊕ Fin Δ) with hX | ⟨⟨x0⟩⟩
  · refine ⟨∅, by simp, by simp [EdgeDisj], fun u => ?_, fun v => ?_, fun u => ?_, fun v => ?_⟩
    all_goals exact (hX.false (Sum.inl ‹V›)).elim
  have sJ : ∀ u v, Je u v → Je v u := fun u v h => (hJe u v h).1
  have sD : ∀ u v, De u v → De v u := fun u v h => (hDe u v h).1
  set JS := Jset Je Jc with hJS
  -- candidates
  have hCand : ∀ e ∈ JS, θ ≤ ((Cand De Dc e).card : ℝ) := by
    intro e he
    rw [hJS, mem_Jset] at he
    rcases he with ⟨u, v, h, rfl⟩ | ⟨v, c, h, rfl⟩
    · have h1 := hcov1 u v h
      rw [T2.ncard_filter] at h1
      have := Finset.card_le_card (Cand_orig (De := De) (Dc := Dc) u v)
      rw [Finset.card_image_of_injective _ Sum.inr_injective] at this
      have : (((univ.filter (fun c => Dc u c ∧ Dc v c)).card : ℕ) : ℝ) ≤ (Cand De Dc s(Sum.inl u, Sum.inl v)).card := by
        exact_mod_cast this
      linarith
    · have h1 := hcov2 v c h
      rw [T2.ncard_filter] at h1
      have := Finset.card_le_card (Cand_col (De := De) (Dc := Dc) v c)
      rw [Finset.card_image_of_injective _ Sum.inl_injective] at this
      have : (((univ.filter (fun u => De v u ∧ Dc u c)).card : ℕ) : ℝ) ≤ (Cand De Dc s(Sum.inl v, Sum.inr c)).card := by
        exact_mod_cast this
      linarith
  -- the window bound on the restricted partners
  have hPart : ∀ e ∈ JS, ∀ z ∈ Cand De Dc e,
      (((Greedy.Partners JS e z).filter (fun q => q.2 ∈ Cand De Dc q.1)).card : ℝ) ≤ 4 * Wb := by
    intro e _ z _
    refine Greedy.card_Partners_win JS (Cand De Dc)
      (fun a z => univ.filter fun e' => (∃ b, e' = s(a, b) ∧ PD De Dc s(b, z) ∧ Alw H P a b z) ∨
        e' ∉ JS) Wb ?_ ?_ e z
    · intro e' a z ha hz
      rw [mem_filter]; refine ⟨mem_univ _, ?_⟩
      by_cases hJ : e' ∈ JS
      · left; exact cand_winR H P De Dc Je Jc hDe hDc hJe hJc e' hJ a z ha hz
      · right; exact hJ
    · intro a z
      have h := hwin a z
      have : (JS.filter fun e' => e' ∈ (univ.filter fun e' =>
          (∃ b, e' = s(a, b) ∧ PD De Dc s(b, z) ∧ Alw H P a b z) ∨ e' ∉ JS)) =
          winSR H P De Dc JS a z := by
        ext e'
        simp only [winSR, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2 | h2⟩
          · exact ⟨h1, h2⟩
          · exact absurd h1 h2
        · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inl h2⟩
      rw [this]; exact h
  obtain ⟨ψ, hψ1, hψ2⟩ := Greedy.count_cover_P x0 JS (Cand De Dc) θ (4 * Wb) hθ0 hPart hCand
    (by linarith)
  have hPD : ∀ e' ∈ JS, ∀ a' ∈ e', PD De Dc s(a', ψ e') := by
    intro e' he' a' ha'
    have hz := hψ1 e' he'
    simp only [Cand, mem_filter, mem_univ, true_and] at hz
    obtain ⟨a, b, hab, hAT⟩ := hz
    obtain ⟨h1, h2⟩ := AT_PD De Dc a b _ hAT
    rw [hab, Sym2.mem_iff] at ha'
    rcases ha' with rfl | rfl
    · exact h1
    · exact h2
  have hO : ∀ u v, Je u v → ∃ c, ψ s(Sum.inl u, Sum.inl v) = Sum.inr c ∧ Dc u c ∧ Dc v c ∧
      insert (ψ s(Sum.inl u, Sum.inl v)) (vs s(Sum.inl u, Sum.inl v)) = {Sum.inl u, Sum.inl v, Sum.inr c} := by
    intro u v h
    have he : s(Sum.inl u, Sum.inl v) ∈ JS := by rw [hJS, mem_Jset]; exact Or.inl ⟨u, v, h, rfl⟩
    rcases psi_cases _ he _ (hψ1 _ he) with ⟨u', v', c, h', he', hz, d1, d2⟩ | ⟨v', c', u', h', he', hz, d1, d2⟩
    · rw [Sym2.eq_iff] at he'
      simp only [Sum.inl.injEq] at he'
      refine ⟨c, hz, ?_, ?_, ?_⟩
      · rcases he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact d1
        · exact d2
      · rcases he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact d2
        · exact d1
      · rw [hz, vs_mk]; ext x; simp; tauto
    · rw [Sym2.eq_iff] at he'
      rcases he' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd h2 (by simp)
      · exact absurd h1 (by simp)
  have hK : ∀ v c, Jc v c → ∃ u, ψ s(Sum.inl v, Sum.inr c) = Sum.inl u ∧ De v u ∧ Dc u c ∧
      insert (ψ s(Sum.inl v, Sum.inr c)) (vs s(Sum.inl v, Sum.inr c)) = {Sum.inl v, Sum.inl u, Sum.inr c} := by
    intro v c h
    have he : s(Sum.inl v, Sum.inr c) ∈ JS := by rw [hJS, mem_Jset]; exact Or.inr ⟨v, c, h, rfl⟩
    rcases psi_cases _ he _ (hψ1 _ he) with ⟨u', v', c', h', he', hz, d1, d2⟩ | ⟨v', c', u', h', he', hz, d1, d2⟩
    · rw [Sym2.eq_iff] at he'
      rcases he' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact absurd h2 (by simp)
    · rw [Sym2.eq_iff] at he'
      have hh : v = v' ∧ c = c' := by
        rcases he' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨Sum.inl.inj h1, Sum.inr.inj h2⟩
        · exact absurd h1 (by simp)
      obtain ⟨rfl, rfl⟩ := hh
      refine ⟨u', hz, d1, d2, ?_⟩
      rw [hz, vs_mk]; ext x; simp; tauto
  have hshape : ∀ t ∈ JS.image (fun e => insert (ψ e) (vs e)),
      (∃ a b c, Je a b ∧ Dc a c ∧ Dc b c ∧ t = {Sum.inl a, Sum.inl b, Sum.inr c}) ∨
      (∃ v u c, Jc v c ∧ De v u ∧ Dc u c ∧ t = {Sum.inl v, Sum.inl u, Sum.inr c}) := by
    intro t ht
    obtain ⟨e, he, rfl⟩ := mem_image.mp ht
    rw [hJS, mem_Jset] at he
    rcases he with ⟨u, v, h, rfl⟩ | ⟨v, c, h, rfl⟩
    · obtain ⟨c, _, d1, d2, ht⟩ := hO u v h
      exact Or.inl ⟨u, v, c, h, d1, d2, ht⟩
    · obtain ⟨u, _, d1, d2, ht⟩ := hK v c h
      exact Or.inr ⟨v, u, c, h, d1, d2, ht⟩
  refine ⟨JS.image (fun e => insert (ψ e) (vs e)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rcases hshape t ht with ⟨a, b, c, h, d1, d2, rfl⟩ | ⟨v, u, c, h, d1, d2, rfl⟩
    · exact ⟨a, b, c, (hJe a b h).2, hDc _ _ d1, hDc _ _ d2, rfl⟩
    · exact ⟨v, u, c, (hDe v u d1).2, hJc _ _ h, hDc _ _ d2, rfl⟩
  · intro s hs t ht hst
    by_contra hcon
    push Not at hcon
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcon
    obtain ⟨e, he, rfl⟩ := mem_image.mp hs
    obtain ⟨e', he', rfl⟩ := mem_image.mp ht
    have hne : e ≠ e' := fun h => hst (by rw [h])
    have A := tri_edge e (ψ e) x y (mem_inter.mp hx).1 (mem_inter.mp hy).1 hxy
    have B := tri_edge e' (ψ e') x y (mem_inter.mp hx).2 (mem_inter.mp hy).2 hxy
    have hnoJD : ∀ e ∈ JS, ∀ e' ∈ JS, ∀ a' ∈ e', e ≠ s(a', ψ e') := by
      intro e he e' he' a' ha' h
      apply PJ_PD_false hJDe hJDc sJ sD e he
      rw [h]; exact hPD e' he' a' ha'
    rcases A with A | ⟨a, ha, A⟩ <;> rcases B with B | ⟨a', ha', B⟩
    · exact hne (A.symm.trans B)
    · exact hnoJD e he e' he' a' ha' (A.symm.trans B)
    · exact hnoJD e' he' e he a ha (B.symm.trans A)
    · exact hψ2 e he e' he' hne a ha a' ha' (A.symm.trans B)
  · intro u v h
    obtain ⟨c, _, _, _, ht⟩ := hO u v h
    have he : s(Sum.inl u, Sum.inl v) ∈ JS := by rw [hJS, mem_Jset]; exact Or.inl ⟨u, v, h, rfl⟩
    refine ⟨(hJe u v h).2.ne, _, mem_image_of_mem _ he, ?_, ?_⟩ <;> rw [ht] <;> simp
  · intro v c h
    obtain ⟨u, _, _, _, ht⟩ := hK v c h
    have he : s(Sum.inl v, Sum.inr c) ∈ JS := by rw [hJS, mem_Jset]; exact Or.inr ⟨v, c, h, rfl⟩
    refine ⟨_, mem_image_of_mem _ he, ?_, ?_⟩ <;> rw [ht] <;> simp
  · rintro u v ⟨hne, t, ht, hu, hv⟩
    rcases hshape t ht with ⟨a, b, c, h, d1, d2, rfl⟩ | ⟨v', u', c, h, d1, d2, rfl⟩
    · left
      simp only [mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl hne
      · exact h
      · exact sJ _ _ h
      · exact absurd rfl hne
    · right
      simp only [mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl hne
      · exact d1
      · exact sD _ _ d1
      · exact absurd rfl hne
  · rintro v c ⟨t, ht, hv, hc⟩
    rcases hshape t ht with ⟨a, b, c', h, d1, d2, rfl⟩ | ⟨v', u', c', h, d1, d2, rfl⟩
    · right
      simp only [mem_insert, mem_singleton, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false, false_or] at hv hc
      subst hc
      rcases hv with rfl | rfl
      · exact d1
      · exact d2
    · simp only [mem_insert, mem_singleton, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false, false_or] at hv hc
      subst hc
      rcases hv with rfl | rfl
      · left; exact h
      · right; exact d2

/-- **G2 with windows depending on the centre** (`Wn a z`): as
`t9wAt`, with the leftover `δG m` and window bound `WbG m Dw (card κw)`, `κw = (V ⊕ Fin Δ)²`;
weights `≤ 2/m`, `m ≥ 2^80`, no lower bound on `Dw`. -/
theorem t9wAtGR (m : ℕ) (hm : 2 ^ 80 ≤ m)
    (E0 : V → V → Prop) (C0 : V → Fin Δ → Prop) (hE : ∀ u v, E0 u v → E0 v u ∧ u ≠ v)
    (w : V → V → Fin Δ → ℝ)
    (hw : ∀ u v c, 0 ≤ w u v c ∧ w u v c ≤ 2 / m ∧ w u v c = w v u c ∧
      (w u v c ≠ 0 → E0 u v ∧ C0 u c ∧ C0 v c))
    (hsE : ∀ u v, E0 u v → ∑ c, w u v c = 1) (hsC : ∀ v c, C0 v c → ∑ u, w u v c = 1)
    (hcard : Fintype.card V + Δ ≤ 4 * m)
    (Wn : V ⊕ Fin Δ → V ⊕ Fin Δ → Finset (V ⊕ Fin Δ)) (Dw : ℝ) (hDw : 0 ≤ Dw)
    (hWn : ∀ a z, ((Wn a z).card : ℝ) ≤ Dw) :
    ∃ 𝒮 : Finset (Finset (V ⊕ Fin Δ)),
      (∀ s ∈ 𝒮, ∃ u v c, E0 u v ∧ C0 u c ∧ C0 v c ∧
        s = {Sum.inl u, Sum.inl v, Sum.inr c}) ∧ EdgeDisj 𝒮 ∧
      (∀ v, (({y | E0 v y ∧ ¬ TE 𝒮 v y}.ncard + {c | C0 v c ∧ ¬ TC 𝒮 v c}.ncard : ℕ) : ℝ) ≤
        T9G.δG (m : ℝ)) ∧
      (∀ c, (({v | C0 v c ∧ ¬ TC 𝒮 v c}.ncard : ℕ) : ℝ) ≤ T9G.δG (m : ℝ)) ∧
      ∀ a z, ({y | y ∈ Wn a z ∧ (packG E0 C0 hE).Adj a y ∧ ∀ s ∈ 𝒮, ¬ (a ∈ s ∧ y ∈ s)}.ncard : ℝ) ≤
        T9G.WbG (m : ℝ) Dw (Fintype.card ((V ⊕ Fin Δ) × (V ⊕ Fin Δ))) := by
  have hsym : ∀ u v c, w u v c = w v u c := fun u v c => (hw u v c).2.2.1
  have hirr : ∀ u v c, w u v c ≠ 0 → u ≠ v := fun u v c h => (hE u v ((hw u v c).2.2.2 h).1).2
  set D := packG E0 C0 hE with hD
  have hcard' : Fintype.card (V ⊕ Fin Δ) ≤ 4 * m := by simpa using hcard
  have htri : ∀ t ∈ fam w, t.card = 3 ∧ ∀ x ∈ t, ∀ y ∈ t, x ≠ y → D.Adj x y := by
    intro t ht
    obtain ⟨⟨a, b, c⟩, hp, rfl⟩ := mem_fam.mp ht
    obtain ⟨hab, hac, hbc⟩ := (hw a b c).2.2.2 hp
    have hne : a ≠ b := hirr _ _ _ hp
    refine ⟨?_, ?_⟩
    · simp only [tri3]
      rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_pair (by simp)]
    · intro x hx y hy hxy
      simp only [tri3, mem_insert, mem_singleton] at hx hy
      have hba : E0 b a := (hE a b hab).1
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      all_goals first | exact absurd rfl hxy | skip
      · exact hab
      · exact hac
      · exact hba
      · exact hbc
      · exact hac
      · exact hbc
  have hω : ∀ t ∈ fam w, 0 ≤ ωf w t ∧ ωf w t ≤ 2 / m := by
    intro t ht
    obtain ⟨⟨a, b, c⟩, hp, rfl⟩ := mem_fam.mp ht
    rw [ωf_tri hsym hirr _ hp]
    exact ⟨(hw a b c).1, (hw a b c).2.1⟩
  have hsum : ∀ x y, D.Adj x y → ∑ t ∈ (fam w).filter (fun t => x ∈ t ∧ y ∈ t), ωf w t = 1 := by
    intro x y hxy
    rcases x with u | c <;> rcases y with v | d
    · have h : E0 u v := hxy
      rw [sum_fam_E hsym hirr (hE u v h).2]; exact hsE u v h
    · have h : C0 u d := hxy
      rw [sum_fam_C hsym hirr]; exact hsC u d h
    · have h : C0 v c := hxy
      have : (fam w).filter (fun t => (Sum.inr c : V ⊕ Fin Δ) ∈ t ∧ (Sum.inl v : V ⊕ Fin Δ) ∈ t) =
          (fam w).filter (fun t => (Sum.inl v : V ⊕ Fin Δ) ∈ t ∧ (Sum.inr c : V ⊕ Fin Δ) ∈ t) := by
        apply Finset.filter_congr; intro t _; exact and_comm
      rw [this, sum_fam_C hsym hirr]; exact hsC v c h
    · exact absurd hxy (by simp [hD, packG])
  obtain ⟨𝒮, hsub, hdisj, hleft, hwin⟩ := T9G.t9_windowG (D := D) m ((V ⊕ Fin Δ) × (V ⊕ Fin Δ))
    Prod.fst (fun j => Wn j.1 j.2) Dw (fam w) (ωf w) hm hcard' hDw (fun j => hWn j.1 j.2) htri hω hsum
  refine ⟨𝒮, ?_, hdisj, ?_, ?_, fun a z => hwin (a, z)⟩
  · intro s hs
    obtain ⟨⟨a, b, c⟩, hp, rfl⟩ := mem_fam.mp (hsub hs)
    obtain ⟨h1, h2, h3⟩ := (hw a b c).2.2.2 hp
    exact ⟨a, b, c, h1, h2, h3, rfl⟩
  · intro v
    have h := hleft (Sum.inl v)
    have heq : {y : V ⊕ Fin Δ | D.Adj (Sum.inl v) y ∧ ∀ s ∈ 𝒮, ¬ ((Sum.inl v : V ⊕ Fin Δ) ∈ s ∧ y ∈ s)} =
        (Sum.inl '' {y | E0 v y ∧ ¬ TE 𝒮 v y}) ∪ (Sum.inr '' {c | C0 v c ∧ ¬ TC 𝒮 v c}) := by
      ext y
      rcases y with y | c
      · constructor
        · rintro ⟨hadj, hno⟩
          left
          refine ⟨y, ⟨hadj, ?_⟩, rfl⟩
          rintro ⟨_, t, ht, h1, h2⟩
          exact hno t ht ⟨h1, h2⟩
        · rintro (⟨y', ⟨h1, h2⟩, h3⟩ | ⟨c, _, h⟩)
          · cases Sum.inl.inj h3
            exact ⟨h1, fun s hs hh => h2 ⟨(hE v _ h1).2, s, hs, hh.1, hh.2⟩⟩
          · exact absurd h (by simp)
      · constructor
        · rintro ⟨hadj, hno⟩
          right
          refine ⟨c, ⟨hadj, ?_⟩, rfl⟩
          rintro ⟨t, ht, h1, h2⟩
          exact hno t ht ⟨h1, h2⟩
        · rintro (⟨y', _, h⟩ | ⟨c', ⟨h1, h2⟩, h3⟩)
          · exact absurd h (by simp)
          · cases Sum.inr.inj h3
            exact ⟨h1, fun s hs hh => h2 ⟨s, hs, hh.1, hh.2⟩⟩
    rw [heq, Set.ncard_union_eq, Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective] at h
    · exact_mod_cast h
    · rw [Set.disjoint_left]
      rintro x ⟨y, _, rfl⟩ ⟨c, _, h⟩
      exact absurd h (by simp)
  · intro c
    have h := hleft (Sum.inr c)
    have heq : {y : V ⊕ Fin Δ | D.Adj (Sum.inr c) y ∧ ∀ s ∈ 𝒮, ¬ ((Sum.inr c : V ⊕ Fin Δ) ∈ s ∧ y ∈ s)} =
        Sum.inl '' {v | C0 v c ∧ ¬ TC 𝒮 v c} := by
      ext y
      rcases y with v | d
      · constructor
        · rintro ⟨hadj, hno⟩
          refine ⟨v, ⟨hadj, ?_⟩, rfl⟩
          rintro ⟨t, ht, h1, h2⟩
          exact hno t ht ⟨h2, h1⟩
        · rintro ⟨v', ⟨h1, h2⟩, h3⟩
          cases Sum.inl.inj h3
          exact ⟨h1, fun s hs hh => h2 ⟨s, hs, hh.2, hh.1⟩⟩
      · constructor
        · rintro ⟨hadj, _⟩; exact absurd hadj (by simp [hD, packG])
        · rintro ⟨v', _, h⟩; exact absurd h (by simp)
    rw [heq, Set.ncard_image_of_injective _ Sum.inl_injective] at h
    exact_mod_cast h

end WinR
end Pal
end OverfullExplicit.Palette.Bridges
