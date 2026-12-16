import Mathlib

/-!
# Greedy completion with a load cap

Shared by the palette assembly (`Pal.cover_pairs`, covering the packing leftover by reserve
triangles) and by T10 (`T10.greedy_exists`, completing the sampled reserve edges to triangles).
-/

namespace OverfullExplicit.Palette.Greedy

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X]

def vs (e : Sym2 X) : Finset X := Finset.univ.filter (· ∈ e)

lemma vs_card_le (e : Sym2 X) : (vs e).card ≤ 2 := by
  induction e using Sym2.ind with
  | _ x y =>
    have : vs s(x, y) ⊆ {x, y} := by
      intro z hz; simp only [vs, mem_filter, mem_univ, true_and, Sym2.mem_iff] at hz
      simpa using hz
    exact (Finset.card_le_card this).trans (Finset.card_le_two)

section Count

/-- two candidate triangles `e + z`, `e' + z'` share a new edge -/
def Conf (e : Sym2 X) (z : X) (e' : Sym2 X) (z' : X) : Prop :=
  ∃ a ∈ e, ∃ a' ∈ e', s(a, z) = s(a', z')

omit [Fintype X] [DecidableEq X] in
lemma conf_symm {e e' : Sym2 X} {z z' : X} (h : Conf e z e' z') : Conf e' z' e z := by
  obtain ⟨a, ha, a', ha', h⟩ := h
  exact ⟨a', ha', a, ha, h.symm⟩

open Classical in
/-- the compatible choice functions on `S` (value `x0` off `S`) -/
noncomputable def Good (x0 : X) (Cand : Sym2 X → Finset X) (S : Finset (Sym2 X)) :
    Finset (Sym2 X → X) :=
  (Fintype.piFinset (fun e => if e ∈ S then Cand e else {x0})).filter
    (fun ψ => ∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → ¬ Conf e (ψ e) e' (ψ e'))

lemma mem_Good {x0 : X} {Cand : Sym2 X → Finset X} {S : Finset (Sym2 X)} {ψ : Sym2 X → X} :
    ψ ∈ Good x0 Cand S ↔ (∀ e, (e ∈ S → ψ e ∈ Cand e) ∧ (e ∉ S → ψ e = x0)) ∧
      ∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → ¬ Conf e (ψ e) e' (ψ e') := by
  classical
  unfold Good
  rw [mem_filter, Fintype.mem_piFinset]
  apply and_congr_left'
  apply forall_congr'
  intro e
  by_cases h : e ∈ S <;> simp [h]

/-- restriction: fixing the value at `e'` leaves at most `F(T - e')` choices -/
lemma card_fix_le (x0 : X) (Cand : Sym2 X → Finset X) (T : Finset (Sym2 X)) (e' : Sym2 X) (z' : X) :
    ((Good x0 Cand T).filter (fun ψ => ψ e' = z')).card ≤ (Good x0 Cand (T.erase e')).card := by
  classical
  refine Finset.card_le_card_of_injOn (fun ψ => Function.update ψ e' x0) ?_ ?_
  · intro ψ hψ
    simp only [coe_filter, Set.mem_ofPred_eq] at hψ
    obtain ⟨hψ1, -⟩ := hψ
    rw [mem_Good] at hψ1
    simp only [mem_coe, mem_Good]
    refine ⟨fun e => ⟨fun he => ?_, fun he => ?_⟩, fun e he e2 he2 hne => ?_⟩
    · have hne : e ≠ e' := ne_of_mem_erase he
      rw [Function.update_of_ne hne]; exact (hψ1.1 e).1 (mem_of_mem_erase he)
    · by_cases h : e = e'
      · subst h; simp
      · rw [Function.update_of_ne h]
        exact (hψ1.1 e).2 (fun h' => he (mem_erase.mpr ⟨h, h'⟩))
    · rw [Function.update_of_ne (ne_of_mem_erase he), Function.update_of_ne (ne_of_mem_erase he2)]
      exact hψ1.2 e (mem_of_mem_erase he) e2 (mem_of_mem_erase he2) hne
  · intro ψ1 h1 ψ2 h2 heq
    simp only [coe_filter, Set.mem_ofPred_eq] at h1 h2
    funext e
    by_cases h : e = e'
    · subst h; rw [h1.2, h2.2]
    · have := congrFun heq e
      simp only [Function.update_of_ne h] at this
      exact this

/-- the pairs `(e', z')` with `e' ∈ J` that can conflict with `(e, z)` -/
noncomputable def Partners (J : Finset (Sym2 X)) (e : Sym2 X) (z : X) : Finset (Sym2 X × X) :=
  (vs e).biUnion (fun a => ((J.filter (fun e' => a ∈ e')) ×ˢ {z}) ∪ ((J.filter (fun e' => z ∈ e')) ×ˢ {a}))

lemma mem_Partners {J : Finset (Sym2 X)} {e e' : Sym2 X} {z z' : X} (he' : e' ∈ J)
    (h : Conf e z e' z') : (e', z') ∈ Partners J e z := by
  obtain ⟨a, ha, a', ha', h⟩ := h
  unfold Partners
  rw [mem_biUnion]
  refine ⟨a, by simp [vs, ha], ?_⟩
  rw [Sym2.eq_iff] at h
  rw [mem_union, mem_product, mem_product]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left; exact ⟨mem_filter.mpr ⟨he', ha'⟩, mem_singleton_self _⟩
  · right; exact ⟨mem_filter.mpr ⟨he', ha'⟩, mem_singleton_self _⟩

end Count

end OverfullExplicit.Palette.Greedy
