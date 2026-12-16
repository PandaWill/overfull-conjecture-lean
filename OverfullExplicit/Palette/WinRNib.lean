import OverfullExplicit.Palette.WinR
import OverfullExplicit.Palette.T12Nib

/-!
# T12 by the nibble, restricted window form

`cover_trans_winR_nib` is `cover_trans_winR` with the hypothesis `16 Wb ≤ θ` replaced by
`NibCov Δ θ Wb`: some integer `M` with `435 x³ ≤ M ≤ 4Δ`, `M ≤ θ` and `2 Wb ≤ (3/4) M`
(`x = ln Δ ≥ 66`), and the size bound `|V| + Δ ≤ 4Δ` (available at `MainEH`'s T12 call).

Encoding: demands are the leftover edges `J`, resources the reserve edges, the
candidates of `e = ab` are the triangles `{e, az, bz}`, `z ∈ Cand e` (truncated to exactly `M`).
The resource degree of `az` is at most `|winSR a z| + |winSR z a| ≤ 2 Wb` (`cand_winR`).
The matching comes from `T12Nib.nib_cover`; the rest of the proof is `cover_trans_winR`'s.
-/

namespace OverfullExplicit.Palette.Bridges

open Finset

namespace Pal
section WinRNib
open Cut
open scoped Classical
open OverfullExplicit.Palette.T10 (Gp gadj Alw)
open OverfullExplicit.Palette.Greedy

variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ}

/-- **The nibble's T12 condition at `Δ`** (replaces `16 Wb ≤ θ`): `x = ln Δ ≥ 66` and an integer
`M` with `435 x³ ≤ M ≤ 4Δ`, `M ≤ θ`, `2 Wb ≤ (3/4) M`. -/
def NibCov (Δ : ℕ) (θ Wb : ℝ) : Prop :=
  66 ≤ Real.log Δ ∧ ∃ M : ℕ, 435 * Real.log Δ ^ 3 ≤ M ∧ (M : ℝ) ≤ 4 * Δ ∧ (M : ℝ) ≤ θ ∧
    2 * Wb ≤ 3 / 4 * M

set_option maxHeartbeats 1600000 in
/-- **Cover by reserve triangles, nibble form**: `cover_trans_winR` with `16 Wb ≤ θ` replaced by
`NibCov Δ θ Wb` and `|V| + Δ ≤ 4Δ`. -/
theorem cover_trans_winR_nib (H : SimpleGraph V) (P : V → Finset (Fin Δ))
    (De : V → V → Prop) (Dc : V → Fin Δ → Prop) (Je : V → V → Prop) (Jc : V → Fin Δ → Prop)
    (hDe : ∀ u v, De u v → De v u ∧ H.Adj u v) (hDc : ∀ v c, Dc v c → c ∈ P v)
    (hJe : ∀ u v, Je u v → Je v u ∧ H.Adj u v) (hJc : ∀ v c, Jc v c → c ∈ P v)
    (hJDe : ∀ u v, ¬ (Je u v ∧ De u v)) (hJDc : ∀ v c, ¬ (Jc v c ∧ Dc v c))
    (θ Wb : ℝ)
    (hwin : ∀ a z : V ⊕ Fin Δ, ((winSR H P De Dc (Jset Je Jc) a z).card : ℝ) ≤ Wb)
    (hcov1 : ∀ u v, Je u v → θ ≤ {c | Dc u c ∧ Dc v c}.ncard)
    (hcov2 : ∀ v c, Jc v c → θ ≤ {u | De v u ∧ Dc u c}.ncard)
    (hcard : Fintype.card V + Δ ≤ 4 * Δ) (hnib : NibCov Δ θ Wb) :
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
  obtain ⟨hx66, M, hM1, hM2, hMθ, hWM⟩ := hnib
  have hΔ0 : (0 : ℝ) < Δ := by
    rcases Nat.eq_zero_or_pos Δ with h | h
    · rw [h] at hx66; simp at hx66; linarith
    · exact_mod_cast h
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
  -- truncation to exactly `M` candidates
  set CandM : Sym2 (V ⊕ Fin Δ) → Finset (V ⊕ Fin Δ) := fun e =>
    if h : M ≤ (Cand De Dc e).card then (Finset.exists_subset_card_eq h).choose else Cand De Dc e
    with hCMdef
  have hCM : ∀ e ∈ JS, CandM e ⊆ Cand De Dc e ∧ (CandM e).card = M := by
    intro e he
    have h : M ≤ (Cand De Dc e).card := by
      have := hMθ.trans (hCand e he)
      exact_mod_cast this
    simp only [hCMdef, dif_pos h]
    exact (Finset.exists_subset_card_eq h).choose_spec
  -- non-degenerate edges, third vertices off the edge
  have hnd : ∀ e ∈ JS, ¬ e.IsDiag := by
    intro e he
    rw [hJS, mem_Jset] at he
    rcases he with ⟨u, v, h, rfl⟩ | ⟨v, c, h, rfl⟩
    · rw [Sym2.mk_isDiag_iff]
      exact fun h' => (hJe u v h).2.ne (Sum.inl.inj h')
    · rw [Sym2.mk_isDiag_iff]; simp
  have hz : ∀ e ∈ JS, ∀ z ∈ CandM e, z ∉ e := by
    intro e he z hz
    have hz' := (hCM e he).1 hz
    rcases psi_cases e he z hz' with ⟨u, v, c, _, rfl, rfl, _, _⟩ | ⟨v, c, u, _, rfl, rfl, hvu, _⟩
    · simp [Sym2.mem_iff]
    · have huv : u ≠ v := (hDe v u hvu).2.ne.symm
      simp [Sym2.mem_iff, huv]
  -- resource degrees `≤ 2 Wb`
  have hdeg : ∀ ρ : Sym2 (V ⊕ Fin Δ),
      (((T12Nib.candK JS CandM).filter fun k => ∃ a ∈ k.1, s(a, k.2) = ρ).card : ℝ) ≤ 3 / 4 * M := by
    intro ρ
    induction ρ using Sym2.ind with
    | _ p r =>
      have hsub : ((T12Nib.candK JS CandM).filter fun k => ∃ a ∈ k.1, s(a, k.2) = s(p, r)) ⊆
          (winSR H P De Dc JS p r ×ˢ {r}) ∪ (winSR H P De Dc JS r p ×ˢ {p}) := by
        intro k hk
        rw [mem_filter, T12Nib.mem_candK] at hk
        obtain ⟨⟨hk1, hk2⟩, a, ha, hs⟩ := hk
        have hk2' := (hCM k.1 hk1).1 hk2
        rw [Sym2.eq_iff] at hs
        rw [mem_union, mem_product, mem_product, mem_singleton, mem_singleton]
        rcases hs with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
        · left
          refine ⟨?_, h2⟩
          rw [h2] at hk2'
          simp only [winSR, mem_filter]
          exact ⟨hk1, cand_winR H P De Dc Je Jc hDe hDc hJe hJc k.1 hk1 a r ha hk2'⟩
        · right
          refine ⟨?_, h2⟩
          rw [h2] at hk2'
          simp only [winSR, mem_filter]
          exact ⟨hk1, cand_winR H P De Dc Je Jc hDe hDc hJe hJc k.1 hk1 a p ha hk2'⟩
      have h1 := (card_le_card hsub).trans (card_union_le _ _)
      rw [card_product, card_product, card_singleton, card_singleton, mul_one, mul_one] at h1
      have h2 : (((T12Nib.candK JS CandM).filter fun k => ∃ a ∈ k.1, s(a, k.2) = s(p, r)).card : ℝ)
          ≤ (winSR H P De Dc JS p r).card + (winSR H P De Dc JS r p).card := by exact_mod_cast h1
      have := hwin p r
      have := hwin r p
      linarith
  have hXc : (Fintype.card (V ⊕ Fin Δ) : ℝ) ≤ 4 * Δ := by
    rw [Fintype.card_sum, Fintype.card_fin]; exact_mod_cast hcard
  obtain ⟨ψ, hψ1', hψ2⟩ := T12Nib.nib_cover x0 JS CandM (Δ : ℝ) (Real.log Δ) M hΔ0 rfl hx66
    hM1 hM2 hXc hnd hz (fun e he => by rw [(hCM e he).2]) hdeg
  have hψ1 : ∀ e ∈ JS, ψ e ∈ Cand De Dc e := fun e he => (hCM e he).1 (hψ1' e he)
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

end WinRNib
end Pal
end OverfullExplicit.Palette.Bridges
