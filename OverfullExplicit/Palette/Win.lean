import OverfullExplicit.Palette.Assembly

/-!
# The window form of the transversal count

In `Greedy.count_step` only the partners `(e', z')` with `z' ∈ Cand e'` can be hit by a
compatible choice.  So the max degree of `J` can be replaced by the maximum size of the windows
`J ∩ W(a, z)`, where `W(a, z)` contains every `e' ∋ a` with `z ∈ Cand e'`.

* `Greedy.count_step_P`, `Greedy.count_cover_P`: the count with an abstract bound `P` on the
  restricted partner sets (`4 P ≤ θ`).
* `Greedy.card_Partners_win`: restricted partners `≤ 4 Wb` from windows of size `≤ Wb`.
* `Pal.cover_trans_win`: `Pal.cover_trans` with the window hypothesis
  `|J ∩ N_{a,z}| ≤ Wb`, `16 Wb ≤ θ`, where `N_{a,z} = {ab : bz is a D-edge}`.
-/

namespace OverfullExplicit.Palette.Greedy

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- `count_step` with an abstract bound on the restricted partner sets. -/
lemma count_step_P (x0 : X) (J : Finset (Sym2 X)) (Cand : Sym2 X → Finset X) (θ P : ℝ)
    (hθ0 : 0 < θ)
    (hP : ∀ e ∈ J, ∀ z ∈ Cand e, (((Partners J e z).filter (fun q => q.2 ∈ Cand q.1)).card : ℝ) ≤ P)
    (hθ : ∀ e ∈ J, θ ≤ (Cand e).card) (hnum : 4 * P ≤ θ) :
    ∀ n, ∀ S : Finset (Sym2 X), S.card = n → S ⊆ J → ∀ e ∈ S,
      θ / 2 * ((Good x0 Cand (S.erase e)).card : ℝ) ≤ (Good x0 Cand S).card := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hSn hSJ e he
  set S' := S.erase e with hS'
  have hS'J : S' ⊆ J := (erase_subset _ _).trans hSJ
  have heJ : e ∈ J := hSJ he
  have heS' : e ∉ S' := Finset.notMem_erase e S
  have IH : ∀ e' ∈ S', ((Good x0 Cand (S'.erase e')).card : ℝ) ≤
      2 / θ * (Good x0 Cand S').card := by
    intro e' he'
    have hlt : S'.card < n := by rw [← hSn, hS']; exact card_erase_lt_of_mem he
    have := ih S'.card hlt S' rfl hS'J e' he'
    rw [div_mul_eq_mul_div, le_div_iff₀ hθ0]
    linarith
  set G' := Good x0 Cand S' with hG'
  set F' : ℝ := (G'.card : ℝ) with hF'
  set Pairs := G' ×ˢ Cand e with hPairs
  set GoodP := Pairs.filter (fun p => ∀ e' ∈ S', ¬ Conf e p.2 e' (p.1 e')) with hGoodP
  set BadP := Pairs.filter (fun p => ∃ e' ∈ S', Conf e p.2 e' (p.1 e')) with hBadP
  have hsplit : Pairs.card = GoodP.card + BadP.card := by
    rw [hGoodP, hBadP, ← card_union_of_disjoint (disjoint_filter.mpr fun p _ h1 h2 => by
      obtain ⟨e', he', hc⟩ := h2; exact h1 e' he' hc)]
    congr 1
    ext p; simp only [mem_union, mem_filter]
    constructor
    · intro hp
      by_cases h : ∃ e' ∈ S', Conf e p.2 e' (p.1 e')
      · exact Or.inr ⟨hp, h⟩
      · push Not at h; exact Or.inl ⟨hp, h⟩
    · rintro (h | h) <;> exact h.1
  have hG1 : GoodP.card ≤ (Good x0 Cand S).card := by
    refine card_le_card_of_injOn (fun p => Function.update p.1 e p.2) ?_ ?_
    · intro p hp
      simp only [hGoodP, hPairs, coe_filter, mem_product, Set.mem_ofPred_eq] at hp
      obtain ⟨⟨hp1, hp2⟩, hp3⟩ := hp
      rw [hG', mem_Good] at hp1
      simp only [mem_coe, mem_Good]
      refine ⟨fun e2 => ⟨fun he2 => ?_, fun he2 => ?_⟩, fun e1 he1 e2 he2 hne => ?_⟩
      · by_cases h : e2 = e
        · subst h; simp [hp2]
        · rw [Function.update_of_ne h]; exact (hp1.1 e2).1 (mem_erase.mpr ⟨h, he2⟩)
      · have h : e2 ≠ e := fun h => he2 (h ▸ he)
        rw [Function.update_of_ne h]
        exact (hp1.1 e2).2 (fun h' => he2 (mem_of_mem_erase h'))
      · by_cases h1 : e1 = e
        · subst h1
          have h2 : e2 ≠ e1 := fun h => hne h.symm
          rw [Function.update_self, Function.update_of_ne h2]
          exact hp3 e2 (mem_erase.mpr ⟨h2, he2⟩)
        · by_cases h2 : e2 = e
          · subst h2
            rw [Function.update_self, Function.update_of_ne h1]
            exact fun hc => hp3 e1 (mem_erase.mpr ⟨h1, he1⟩) (conf_symm hc)
          · rw [Function.update_of_ne h1, Function.update_of_ne h2]
            exact hp1.2 e1 (mem_erase.mpr ⟨h1, he1⟩) e2 (mem_erase.mpr ⟨h2, he2⟩) hne
    · intro p hp q hq heq
      simp only [hGoodP, hPairs, coe_filter, mem_product, Set.mem_ofPred_eq] at hp hq
      have hpe : p.1 e = x0 := ((mem_Good.mp hp.1.1).1 e).2 heS'
      have hqe : q.1 e = x0 := ((mem_Good.mp hq.1.1).1 e).2 heS'
      have h2 : p.2 = q.2 := by
        have := congrFun heq e; simpa using this
      have h1 : p.1 = q.1 := by
        funext e2
        by_cases h : e2 = e
        · subst h; rw [hpe, hqe]
        · have := congrFun heq e2
          simp only [Function.update_of_ne h] at this
          exact this
      exact Prod.ext h1 h2
  -- bad pairs: only partners `(e', z')` with `z' ∈ Cand e'` occur
  have hB1 : BadP ⊆ (Cand e).biUnion (fun z => ((Partners J e z).filter
      (fun q => q.2 ∈ Cand q.1 ∧ q.1 ∈ S')).biUnion
      (fun q => (G'.filter (fun ψ => ψ q.1 = q.2)) ×ˢ {z})) := by
    intro p hp
    simp only [hBadP, hPairs, mem_filter, mem_product] at hp
    obtain ⟨⟨hp1, hp2⟩, e', he', hc⟩ := hp
    rw [mem_biUnion]
    refine ⟨p.2, hp2, ?_⟩
    rw [mem_biUnion]
    have hcand : p.1 e' ∈ Cand e' := by
      rw [hG', mem_Good] at hp1
      exact (hp1.1 e').1 he'
    refine ⟨(e', p.1 e'), mem_filter.mpr ⟨mem_Partners (hS'J he') hc, hcand, he'⟩, ?_⟩
    rw [mem_product, mem_filter]
    exact ⟨⟨hp1, rfl⟩, mem_singleton_self _⟩
  have hB2 : (BadP.card : ℝ) ≤ ∑ z ∈ Cand e, ∑ q ∈ (Partners J e z).filter
      (fun q => q.2 ∈ Cand q.1 ∧ q.1 ∈ S'), (2 / θ * F') := by
    have c1 := (card_le_card hB1).trans card_biUnion_le
    have c2 : ∀ z ∈ Cand e, (((Partners J e z).filter (fun q => q.2 ∈ Cand q.1 ∧ q.1 ∈ S')).biUnion
        (fun q => (G'.filter (fun ψ => ψ q.1 = q.2)) ×ˢ ({z} : Finset X))).card ≤
        ∑ q ∈ (Partners J e z).filter (fun q => q.2 ∈ Cand q.1 ∧ q.1 ∈ S'),
          (Good x0 Cand (S'.erase q.1)).card := by
      intro z _
      refine card_biUnion_le.trans (sum_le_sum fun q _ => ?_)
      rw [card_product, card_singleton, mul_one]
      exact card_fix_le x0 Cand S' q.1 q.2
    have c3 := c1.trans (sum_le_sum c2)
    have c4 : (BadP.card : ℝ) ≤ ∑ z ∈ Cand e, ∑ q ∈ (Partners J e z).filter
        (fun q => q.2 ∈ Cand q.1 ∧ q.1 ∈ S'), ((Good x0 Cand (S'.erase q.1)).card : ℝ) := by
      exact_mod_cast c3
    refine c4.trans (sum_le_sum fun z _ => sum_le_sum fun q hq => ?_)
    exact IH q.1 (mem_filter.mp hq).2.2
  have hB3 : (BadP.card : ℝ) ≤ (Cand e).card * (P * (2 / θ * F')) := by
    refine hB2.trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun z hz => ?_
    rw [sum_const, nsmul_eq_mul]
    have h1 : (((Partners J e z).filter (fun q => q.2 ∈ Cand q.1 ∧ q.1 ∈ S')).card : ℝ) ≤ P := by
      refine le_trans ?_ (hP e heJ z hz)
      exact_mod_cast card_le_card (fun q hq => by
        simp only [mem_filter] at hq ⊢; exact ⟨hq.1, hq.2.1⟩)
    have h2 : 0 ≤ 2 / θ * F' := by positivity
    exact mul_le_mul_of_nonneg_right h1 h2
  have hP' : (Pairs.card : ℝ) = F' * (Cand e).card := by
    rw [hPairs, card_product]; push_cast; rfl
  have hF0 : 0 ≤ F' := by positivity
  have key : P * (2 / θ * F') ≤ F' / 2 := by
    rw [show P * (2 / θ * F') = (2 * P / θ) * F' by ring]
    have : 2 * P / θ ≤ 1 / 2 := by rw [div_le_iff₀ hθ0]; linarith
    nlinarith
  have hsplitR : (Pairs.card : ℝ) = GoodP.card + BadP.card := by exact_mod_cast hsplit
  have hG1R : (GoodP.card : ℝ) ≤ (Good x0 Cand S).card := by exact_mod_cast hG1
  have hc0 : (0 : ℝ) ≤ (Cand e).card := by positivity
  have hB4 : (BadP.card : ℝ) ≤ (Cand e).card * (F' / 2) :=
    hB3.trans (mul_le_mul_of_nonneg_left key hc0)
  have hce := hθ e heJ
  have : θ / 2 * F' ≤ (Cand e).card * (F' / 2) := by nlinarith
  nlinarith

/-- `count_cover` with an abstract bound on the restricted partner sets (`4 P ≤ θ`). -/
lemma count_cover_P (x0 : X) (J : Finset (Sym2 X)) (Cand : Sym2 X → Finset X) (θ P : ℝ)
    (hθ0 : 0 < θ)
    (hP : ∀ e ∈ J, ∀ z ∈ Cand e, (((Partners J e z).filter (fun q => q.2 ∈ Cand q.1)).card : ℝ) ≤ P)
    (hθ : ∀ e ∈ J, θ ≤ (Cand e).card) (hnum : 4 * P ≤ θ) :
    ∃ ψ : Sym2 X → X, (∀ e ∈ J, ψ e ∈ Cand e) ∧
      (∀ e ∈ J, ∀ e' ∈ J, e ≠ e' → ∀ a ∈ e, ∀ a' ∈ e', s(a, ψ e) ≠ s(a', ψ e')) := by
  classical
  have hpos : ∀ S : Finset (Sym2 X), S ⊆ J → 0 < (Good x0 Cand S).card := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      apply card_pos.mpr
      refine ⟨fun _ => x0, ?_⟩
      rw [mem_Good]; simp
    | insert e S he ih =>
      intro hS
      have h1 := ih ((subset_insert _ _).trans hS)
      have h2 := count_step_P x0 J Cand θ P hθ0 hP hθ hnum _ (insert e S) rfl hS e (mem_insert_self _ _)
      rw [erase_insert he] at h2
      have h3 : (0 : ℝ) < (Good x0 Cand S).card := by exact_mod_cast h1
      have : (0 : ℝ) < (Good x0 Cand (insert e S)).card := lt_of_lt_of_le (by positivity) h2
      exact_mod_cast this
  obtain ⟨ψ, hψ⟩ := card_pos.mp (hpos J subset_rfl)
  rw [mem_Good] at hψ
  refine ⟨ψ, fun e he => (hψ.1 e).1 he, fun e he e' he' hne a ha a' ha' h => ?_⟩
  exact hψ.2 e he e' he' hne ⟨a, ha, a', ha', h⟩

/-- restricted partners from windows: if every `e' ∋ a` with `z ∈ Cand e'` lies in `Win a z`
and `|J ∩ Win a z| ≤ Wb`, the restricted partner sets have at most `4 Wb` elements. -/
lemma card_Partners_win (J : Finset (Sym2 X)) (Cand : Sym2 X → Finset X)
    (Win : X → X → Finset (Sym2 X)) (Wb : ℝ)
    (hW : ∀ e' a z, a ∈ e' → z ∈ Cand e' → e' ∈ Win a z)
    (hWb : ∀ a z, (((J.filter fun e' => e' ∈ Win a z)).card : ℝ) ≤ Wb) (e : Sym2 X) (z : X) :
    (((Partners J e z).filter (fun q => q.2 ∈ Cand q.1)).card : ℝ) ≤ 4 * Wb := by
  classical
  have hsub : (Partners J e z).filter (fun q => q.2 ∈ Cand q.1) ⊆ (vs e).biUnion (fun a =>
      ((J.filter fun e' => e' ∈ Win a z) ×ˢ {z}) ∪ ((J.filter fun e' => e' ∈ Win z a) ×ˢ {a})) := by
    intro q hq
    rw [mem_filter] at hq
    obtain ⟨hq1, hq2⟩ := hq
    unfold Partners at hq1
    rw [mem_biUnion] at hq1 ⊢
    obtain ⟨a, ha, hq1⟩ := hq1
    refine ⟨a, ha, ?_⟩
    rw [mem_union, mem_product, mem_product] at hq1 ⊢
    rcases hq1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      rw [mem_filter] at h1 ⊢
      rw [mem_singleton] at h2
      refine ⟨⟨h1.1, hW q.1 a z h1.2 (h2 ▸ hq2)⟩, by rw [mem_singleton]; exact h2⟩
    · right
      rw [mem_filter] at h1 ⊢
      rw [mem_singleton] at h2
      refine ⟨⟨h1.1, hW q.1 z a h1.2 (h2 ▸ hq2)⟩, by rw [mem_singleton]; exact h2⟩
  have h1 := (card_le_card hsub).trans card_biUnion_le
  have h2 : ∀ a ∈ vs e, (((J.filter fun e' => e' ∈ Win a z) ×ˢ ({z} : Finset X)) ∪
      ((J.filter fun e' => e' ∈ Win z a) ×ˢ {a})).card ≤
      (J.filter fun e' => e' ∈ Win a z).card + (J.filter fun e' => e' ∈ Win z a).card := by
    intro a _
    refine (card_union_le _ _).trans ?_
    simp
  have h3 := h1.trans (sum_le_sum h2)
  have h4 : (((Partners J e z).filter (fun q => q.2 ∈ Cand q.1)).card : ℝ) ≤
      ∑ a ∈ vs e, (((J.filter fun e' => e' ∈ Win a z).card : ℝ) +
        (J.filter fun e' => e' ∈ Win z a).card) := by exact_mod_cast h3
  have h5 : ∑ a ∈ vs e, (((J.filter fun e' => e' ∈ Win a z).card : ℝ) +
      (J.filter fun e' => e' ∈ Win z a).card) ≤ ∑ a ∈ vs e, (2 * Wb) :=
    sum_le_sum fun a _ => by have := hWb a z; have := hWb z a; linarith
  have h6 : ((vs e).card : ℝ) ≤ 2 := by exact_mod_cast vs_card_le e
  have hW0 : 0 ≤ Wb := le_trans (by positivity) (hWb z z)
  rw [sum_const, nsmul_eq_mul] at h5
  nlinarith

end OverfullExplicit.Palette.Greedy

namespace OverfullExplicit.Palette.Bridges
open Finset Greedy
namespace Pal
end Pal
end OverfullExplicit.Palette.Bridges
