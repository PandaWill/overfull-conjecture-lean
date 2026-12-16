import OverfullExplicit.Palette.T7

/-!
# Absorber chain, part 5: T8 (the absorber, CFS2 Lemma 5.3)
-/

namespace OverfullExplicit.Palette

open Finset
open scoped Classical

noncomputable section
namespace T8

section Setting
variable {V : Type} [Fintype V]
/-! ## 8. T8: the absorber -/

section Union8
variable {V : Type} [Fintype V] (S : Setting V)

lemma dec_union {E1 E2 : V → V → Prop} {C1 C2 : V → Fin S.Δ → Prop}
    (h1 : S.Dec E1 C1) (h2 : S.Dec E2 C2)
    (s1 : ∀ u v, E1 u v → E1 v u) (s2 : ∀ u v, E2 u v → E2 v u)
    (hE : ∀ u v, E1 u v → ¬ E2 u v) (hC : ∀ v c, C1 v c → ¬ C2 v c) :
    S.Dec (fun u v => E1 u v ∨ E2 u v) (fun v c => C1 v c ∨ C2 v c) := by
  obtain ⟨f1, hs1, hp1, hc1⟩ := h1
  obtain ⟨f2, hs2, hp2, hc2⟩ := h2
  refine ⟨fun u v => if E1 u v then f1 u v else f2 u v, ?_, ?_, ?_⟩
  · rintro u v (h | h)
    · simp only [h, s1 u v h, if_true]; exact hs1 u v h
    · have hn : ¬ E1 u v := fun h' => hE u v h' h
      have hn' : ¬ E1 v u := fun h' => hE v u h' (s2 u v h)
      simp only [hn, hn', if_false]; exact hs2 u v h
  · rintro u v w (hv | hv) (hw | hw) hf
    · simp only [hv, hw, if_true] at hf; exact hp1 u v w hv hw hf
    · have hn : ¬ E1 u w := fun h' => hE u w h' hw
      simp only [hv, hn, if_true, if_false] at hf
      exfalso
      have a1 : C1 u (f1 u v) := (hc1 u _).2 ⟨v, hv, rfl⟩
      have a2 : C2 u (f2 u w) := (hc2 u _).2 ⟨w, hw, rfl⟩
      rw [hf] at a1
      exact hC u _ a1 a2
    · have hn : ¬ E1 u v := fun h' => hE u v h' hv
      simp only [hw, hn, if_true, if_false] at hf
      exfalso
      have a1 : C1 u (f1 u w) := (hc1 u _).2 ⟨w, hw, rfl⟩
      have a2 : C2 u (f2 u v) := (hc2 u _).2 ⟨v, hv, rfl⟩
      rw [← hf] at a1
      exact hC u _ a1 a2
    · have hn : ¬ E1 u v := fun h' => hE u v h' hv
      have hn' : ¬ E1 u w := fun h' => hE u w h' hw
      simp only [hn, hn', if_false] at hf
      exact hp2 u v w hv hw hf
  · intro v c
    constructor
    · rintro (h | h)
      · obtain ⟨w, hw, hwc⟩ := (hc1 v c).1 h
        exact ⟨w, Or.inl hw, by simp only [hw, if_true]; exact hwc⟩
      · obtain ⟨w, hw, hwc⟩ := (hc2 v c).1 h
        have hn : ¬ E1 v w := fun h' => hE v w h' hw
        exact ⟨w, Or.inr hw, by simp only [hn, if_false]; exact hwc⟩
    · rintro ⟨w, (hw | hw), hwc⟩
      · simp only [hw, if_true] at hwc; exact Or.inl ((hc1 v c).2 ⟨w, hw, hwc⟩)
      · by_cases hn : E1 v w
        · simp only [hn, if_true] at hwc; exact Or.inl ((hc1 v c).2 ⟨w, hn, hwc⟩)
        · simp only [hn, if_false] at hwc; exact Or.inr ((hc2 v c).2 ⟨w, hw, hwc⟩)

lemma dec_biUnion {ι : Type} [DecidableEq ι] (c0 : Fin S.Δ) (s : Finset ι)
    (E : ι → V → V → Prop) (C : ι → V → Fin S.Δ → Prop)
    (hs : ∀ i u v, E i u v → E i v u)
    (hd : ∀ i ∈ s, S.Dec (E i) (C i))
    (hE : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ u v, E i u v → ¬ E j u v)
    (hC : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ v c, C i v c → ¬ C j v c) :
    S.Dec (fun u v => ∃ i ∈ s, E i u v) (fun v c => ∃ i ∈ s, C i v c) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ _ => c0, by simp, by simp, by simp⟩
  | insert a s ha ih =>
    have h1 := hd a (mem_insert_self _ _)
    have h2 := ih (fun i hi => hd i (mem_insert_of_mem hi))
      (fun i hi j hj => hE i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
      (fun i hi j hj => hC i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
    have := dec_union S h1 h2 (hs a) (fun u v ⟨i, _, h⟩ => ⟨i, ‹_›, hs i u v h⟩)
      (fun u v h ⟨i, hi, h'⟩ => hE a (mem_insert_self _ _) i (mem_insert_of_mem hi)
        (fun e => ha (e ▸ hi)) u v h h')
      (fun v c h ⟨i, hi, h'⟩ => hC a (mem_insert_self _ _) i (mem_insert_of_mem hi)
        (fun e => ha (e ▸ hi)) v c h h')
    have e1 : (fun u v => ∃ i ∈ insert a s, E i u v) = fun u v => E a u v ∨ ∃ i ∈ s, E i u v := by
      ext u v; simp only [mem_insert, exists_eq_or_imp]
    have e2 : (fun v c => ∃ i ∈ insert a s, C i v c) = fun v c => C a v c ∨ ∃ i ∈ s, C i v c := by
      ext u v; simp only [mem_insert, exists_eq_or_imp]
    rw [e1, e2]; exact this

end Union8

section Piece8
variable {V : Type} [Fintype V]

/-- the original edges and colour edges of `G⁺` underlying a set of formal arcs -/
def JE (S : Setting V) (A : Finset (FV V S.Δ × FV V S.Δ)) (u v : V) : Prop :=
  ∃ a ∈ A, S.base a = some (Sum.inl s(u, v))
def JC (S : Setting V) (A : Finset (FV V S.Δ × FV V S.Δ)) (v : V) (k : Fin S.Δ) : Prop :=
  ∃ a ∈ A, S.base a = some (Sum.inr (v, k))

variable {S : Setting V} {A : Finset (FV V S.Δ × FV V S.Δ)}

lemma JE_symm {u v : V} (h : JE S A u v) : JE S A v u := by
  obtain ⟨a, ha, hb⟩ := h
  exact ⟨a, ha, by rw [hb, Sym2.eq_swap]⟩

lemma J_sub (hA : ∀ a ∈ A, S.Arc a) : S.Sub (JE S A) (JC S A) := by
  constructor
  · rintro u v ⟨a, ha, hb⟩
    have h := hA a ha
    refine ⟨?_, JE_symm ⟨a, ha, hb⟩⟩
    rcases a with ⟨(⟨u', (_ | _)⟩ | d), (⟨v', (_ | _)⟩ | e)⟩ <;>
      simp only [Setting.base, reduceCtorEq, Option.some.injEq, Sum.inl.injEq, Sym2.eq_iff] at hb <;>
      (try simp only [Setting.Arc] at h)
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h.1
    · exact h.1.symm
  · rintro v k ⟨a, ha, hb⟩
    have h := hA a ha
    rcases a with ⟨(⟨u', (_ | _)⟩ | d), (⟨v', (_ | _)⟩ | e)⟩ <;>
      simp only [Setting.base, reduceCtorEq, Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at hb <;>
      (try simp only [Setting.Arc] at h)
    · obtain ⟨rfl, rfl⟩ := hb; exact h.1
    · obtain ⟨rfl, rfl⟩ := hb; exact h.1

lemma suppE_of_base {a : FV V S.Δ × FV V S.Δ} (h : S.Arc a) {u v : V}
    (hb : S.base a = some (Sum.inl s(u, v))) : S.suppE a = {u, v} := by
  rcases a with ⟨(⟨u', (_ | _)⟩ | d), (⟨v', (_ | _)⟩ | e)⟩ <;>
    simp_all [Setting.Arc, Setting.base, Setting.suppE, Sym2.eq_iff]
  rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Finset.pair_comm _ _

lemma JE_match (hA : ∀ a ∈ A, S.Arc a)
    (hm : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → Disjoint (S.suppE a) (S.suppE a')) :
    ∀ u v w, JE S A u v → JE S A u w → v = w := by
  rintro u v w ⟨a, ha, hb⟩ ⟨a', ha', hb'⟩
  by_cases h : a = a'
  · subst h
    rw [hb] at hb'
    have h2 := Sum.inl.inj (Option.some.inj hb')
    exact Sym2.congr_right.1 h2
  · have := hm a ha a' ha' h
    rw [suppE_of_base (hA a ha) hb, suppE_of_base (hA a' ha') hb'] at this
    exfalso
    exact (Finset.disjoint_left.1 this) (by simp : u ∈ ({u, v} : Finset V)) (by simp)

end Piece8

section JBal8
variable {V : Type} [Fintype V] {S : Setting V} {A : Finset (FV V S.Δ × FV V S.Δ)}

lemma orig_T {a : FV V S.Δ × FV V S.Δ} (h : S.Arc a) {v w : V}
    (hb : S.base a = some (Sum.inl s(v, w))) :
    (a.1 = Sum.inl (v, false) ∨ a.2 = Sum.inl (v, true)) ∧ oth (Sum.inl v) a = Sum.inl w := by
  rcases a with ⟨(⟨u', (_ | _)⟩ | d), (⟨v', (_ | _)⟩ | e)⟩ <;>
    simp only [Setting.base, reduceCtorEq, Option.some.injEq, Sum.inl.injEq, Sym2.eq_iff] at hb <;>
    (try simp only [Setting.Arc] at h)
  rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [oth, el]
  · have hne : u' ≠ v' := fun e => S.H.loopless.irrefl _ (e ▸ h.1)
    simp [oth, el, hne]

lemma T_orig {a : FV V S.Δ × FV V S.Δ} (h : S.Arc a) {v : V}
    (hT : a.1 = Sum.inl (v, false) ∨ a.2 = Sum.inl (v, true)) :
    ∃ w, S.base a = some (Sum.inl s(v, w)) ∧ oth (Sum.inl v) a = Sum.inl w := by
  rcases a with ⟨x, y⟩
  rcases hT with hT | hT
  · simp only at hT
    subst hT
    rcases y with ⟨w, (_ | _)⟩ | d
    · simp [Setting.Arc] at h
    · exact ⟨w, by simp [Setting.base], by simp [oth, el]⟩
    · simp [Setting.Arc] at h
  · simp only at hT
    subst hT
    rcases x with ⟨u, (_ | _)⟩ | d
    · have hadj : S.H.Adj u v := by
        have := h; simp only [Setting.Arc] at this; exact this.1
      have hne : u ≠ v := fun e => S.H.loopless.irrefl _ (e ▸ hadj)
      refine ⟨u, by simp [Setting.base, Sym2.eq_swap], ?_⟩
      simp [oth, el, hne]
    · simp [Setting.Arc] at h
    · simp [Setting.Arc] at h

lemma colour_T {a : FV V S.Δ × FV V S.Δ} (h : S.Arc a) {v : V} {k : Fin S.Δ}
    (hb : S.base a = some (Sum.inr (v, k))) :
    (a.1 = Sum.inl (v, true) ∨ a.2 = Sum.inl (v, false)) ∧ oth (Sum.inl v) a = Sum.inr k := by
  rcases a with ⟨(⟨u', (_ | _)⟩ | d), (⟨v', (_ | _)⟩ | e)⟩ <;>
    simp only [Setting.base, reduceCtorEq, Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at hb
  · obtain ⟨rfl, rfl⟩ := hb; simp [oth, el]
  · obtain ⟨rfl, rfl⟩ := hb; simp [oth, el]

lemma T_colour {a : FV V S.Δ × FV V S.Δ} (h : S.Arc a) {v : V}
    (hT : a.1 = Sum.inl (v, true) ∨ a.2 = Sum.inl (v, false)) :
    ∃ k, S.base a = some (Sum.inr (v, k)) ∧ oth (Sum.inl v) a = Sum.inr k := by
  rcases a with ⟨x, y⟩
  rcases hT with hT | hT
  · simp only at hT
    subst hT
    rcases y with ⟨w, (_ | _)⟩ | d
    · simp [Setting.Arc] at h
    · simp [Setting.Arc] at h
    · exact ⟨d, by simp [Setting.base], by simp [oth, el]⟩
  · simp only at hT
    subst hT
    rcases x with ⟨u, (_ | _)⟩ | d
    · simp [Setting.Arc] at h
    · simp [Setting.Arc] at h
    · exact ⟨d, by simp [Setting.base], by simp [oth, el]⟩

lemma colv_T {a : FV V S.Δ × FV V S.Δ} (h : S.Arc a) {v : V} {c : Fin S.Δ}
    (hb : S.base a = some (Sum.inr (v, c))) :
    (a.1 = Sum.inr c ∨ a.2 = Sum.inr c) ∧ oth (Sum.inr c) a = Sum.inl v := by
  rcases a with ⟨(⟨u', (_ | _)⟩ | d), (⟨v', (_ | _)⟩ | e)⟩ <;>
    simp only [Setting.base, reduceCtorEq, Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at hb
  · obtain ⟨rfl, rfl⟩ := hb; simp [oth, el]
  · obtain ⟨rfl, rfl⟩ := hb; simp [oth, el]

lemma T_colv {a : FV V S.Δ × FV V S.Δ} (h : S.Arc a) {c : Fin S.Δ}
    (hT : a.1 = Sum.inr c ∨ a.2 = Sum.inr c) :
    ∃ v, S.base a = some (Sum.inr (v, c)) ∧ oth (Sum.inr c) a = Sum.inl v ∧
      (a.2 = Sum.inr c → S.inB v) ∧ (a.1 = Sum.inr c → S.inA v) := by
  rcases a with ⟨x, y⟩
  rcases hT with hT | hT
  · simp only at hT
    subst hT
    rcases y with ⟨w, (_ | _)⟩ | d
    · exact ⟨w, by simp [Setting.base], by simp [oth, el], by simp, by
        intro _; have := h; simp only [Setting.Arc] at this; exact this.2⟩
    · simp [Setting.Arc] at h
    · simp [Setting.Arc] at h
  · simp only at hT
    subst hT
    rcases x with ⟨u, (_ | _)⟩ | d
    · simp [Setting.Arc] at h
    · exact ⟨u, by simp [Setting.base], by simp [oth, el], by
        intro _; have := h; simp only [Setting.Arc] at this; exact this.2, by simp⟩
    · simp [Setting.Arc] at h

lemma card_by_oth {Δ : ℕ} (s : Finset (FV V Δ × FV V Δ)) (e0 : V ⊕ Fin Δ) (t : Finset (V ⊕ Fin Δ))
    (h1 : ∀ a ∈ s, oth e0 a ∈ t) (h2 : ∀ e ∈ t, ∃ a ∈ s, oth e0 a = e)
    (h3 : ∀ a ∈ s, ∀ a' ∈ s, oth e0 a = oth e0 a' → a = a') : #s = #t := by
  apply Finset.card_bij (fun a _ => oth e0 a) h1 h3
  intro e he
  obtain ⟨a, ha, rfl⟩ := h2 e he
  exact ⟨a, ha, rfl⟩

lemma JE_card (hA : ∀ a ∈ A, S.Arc a)
    (hb : ∀ a ∈ A, ∀ a' ∈ A, S.base a = S.base a' → a = a') (v : V) :
    #(univ.filter fun w => JE S A v w) =
      #(A.filter fun a => a.1 = Sum.inl (v, false)) + #(A.filter fun a => a.2 = Sum.inl (v, true)) := by
  have hdisj : Disjoint (A.filter fun a => a.1 = Sum.inl (v, false))
      (A.filter fun a => a.2 = Sum.inl (v, true)) := by
    rw [disjoint_left]
    intro a h1 h2
    simp only [mem_filter] at h1 h2
    have := hA a h1.1
    rcases a with ⟨x, y⟩
    simp only at h1 h2
    obtain ⟨-, rfl⟩ := h1
    obtain ⟨-, rfl⟩ := h2
    simp only [Setting.Arc] at this
    exact S.H.loopless.irrefl _ this.1
  rw [← card_union_of_disjoint hdisj, ← card_image_of_injective (univ.filter fun w => JE S A v w)
    (Sum.inl_injective (α := V) (β := Fin S.Δ))]
  refine Eq.symm (card_by_oth _ (Sum.inl v) _ ?_ ?_ ?_)
  · intro a ha
    simp only [mem_union, mem_filter] at ha
    have hT : a ∈ A ∧ (a.1 = Sum.inl (v, false) ∨ a.2 = Sum.inl (v, true)) := by
      rcases ha with h | h
      · exact ⟨h.1, Or.inl h.2⟩
      · exact ⟨h.1, Or.inr h.2⟩
    obtain ⟨w, hw1, hw2⟩ := T_orig (hA a hT.1) hT.2
    simp only [mem_image, mem_filter, mem_univ, true_and]
    exact ⟨w, ⟨a, hT.1, hw1⟩, hw2.symm⟩
  · intro e he
    simp only [mem_image, mem_filter, mem_univ, true_and] at he
    obtain ⟨w, ⟨a, ha, hba⟩, rfl⟩ := he
    obtain ⟨hT, ho⟩ := orig_T (hA a ha) hba
    refine ⟨a, ?_, ho⟩
    simp only [mem_union, mem_filter]
    rcases hT with h | h
    · exact Or.inl ⟨ha, h⟩
    · exact Or.inr ⟨ha, h⟩
  · intro a ha a' ha' h
    simp only [mem_union, mem_filter] at ha ha'
    have hT : a ∈ A ∧ (a.1 = Sum.inl (v, false) ∨ a.2 = Sum.inl (v, true)) := by
      rcases ha with h | h
      · exact ⟨h.1, Or.inl h.2⟩
      · exact ⟨h.1, Or.inr h.2⟩
    have hT' : a' ∈ A ∧ (a'.1 = Sum.inl (v, false) ∨ a'.2 = Sum.inl (v, true)) := by
      rcases ha' with h | h
      · exact ⟨h.1, Or.inl h.2⟩
      · exact ⟨h.1, Or.inr h.2⟩
    obtain ⟨w, hw1, hw2⟩ := T_orig (hA a hT.1) hT.2
    obtain ⟨w', hw1', hw2'⟩ := T_orig (hA a' hT'.1) hT'.2
    rw [hw2, hw2'] at h
    have : w = w' := Sum.inl.inj h
    subst this
    exact hb a hT.1 a' hT'.1 (hw1.trans hw1'.symm)

lemma JC_card (hA : ∀ a ∈ A, S.Arc a)
    (hb : ∀ a ∈ A, ∀ a' ∈ A, S.base a = S.base a' → a = a') (v : V) :
    #(univ.filter fun k => JC S A v k) =
      #(A.filter fun a => a.1 = Sum.inl (v, true)) + #(A.filter fun a => a.2 = Sum.inl (v, false)) := by
  have hdisj : Disjoint (A.filter fun a => a.1 = Sum.inl (v, true))
      (A.filter fun a => a.2 = Sum.inl (v, false)) := by
    rw [disjoint_left]
    intro a h1 h2
    simp only [mem_filter] at h1 h2
    have := hA a h1.1
    rcases a with ⟨x, y⟩
    simp only at h1 h2
    obtain ⟨-, rfl⟩ := h1
    obtain ⟨-, rfl⟩ := h2
    simp [Setting.Arc] at this
  rw [← card_union_of_disjoint hdisj, ← card_image_of_injective (univ.filter fun k => JC S A v k)
    (Sum.inr_injective (α := V) (β := Fin S.Δ))]
  refine Eq.symm (card_by_oth _ (Sum.inl v) _ ?_ ?_ ?_)
  · intro a ha
    simp only [mem_union, mem_filter] at ha
    have hT : a ∈ A ∧ (a.1 = Sum.inl (v, true) ∨ a.2 = Sum.inl (v, false)) := by
      rcases ha with h | h
      · exact ⟨h.1, Or.inl h.2⟩
      · exact ⟨h.1, Or.inr h.2⟩
    obtain ⟨w, hw1, hw2⟩ := T_colour (hA a hT.1) hT.2
    simp only [mem_image, mem_filter, mem_univ, true_and]
    exact ⟨w, ⟨a, hT.1, hw1⟩, hw2.symm⟩
  · intro e he
    simp only [mem_image, mem_filter, mem_univ, true_and] at he
    obtain ⟨w, ⟨a, ha, hba⟩, rfl⟩ := he
    obtain ⟨hT, ho⟩ := colour_T (hA a ha) hba
    refine ⟨a, ?_, ho⟩
    simp only [mem_union, mem_filter]
    rcases hT with h | h
    · exact Or.inl ⟨ha, h⟩
    · exact Or.inr ⟨ha, h⟩
  · intro a ha a' ha' h
    simp only [mem_union, mem_filter] at ha ha'
    have hT : a ∈ A ∧ (a.1 = Sum.inl (v, true) ∨ a.2 = Sum.inl (v, false)) := by
      rcases ha with h | h
      · exact ⟨h.1, Or.inl h.2⟩
      · exact ⟨h.1, Or.inr h.2⟩
    have hT' : a' ∈ A ∧ (a'.1 = Sum.inl (v, true) ∨ a'.2 = Sum.inl (v, false)) := by
      rcases ha' with h | h
      · exact ⟨h.1, Or.inl h.2⟩
      · exact ⟨h.1, Or.inr h.2⟩
    obtain ⟨w, hw1, hw2⟩ := T_colour (hA a hT.1) hT.2
    obtain ⟨w', hw1', hw2'⟩ := T_colour (hA a' hT'.1) hT'.2
    rw [hw2, hw2'] at h
    have : w = w' := Sum.inr.inj h
    subst this
    exact hb a hT.1 a' hT'.1 (hw1.trans hw1'.symm)

lemma JCc_cardA (hA : ∀ a ∈ A, S.Arc a)
    (hb : ∀ a ∈ A, ∀ a' ∈ A, S.base a = S.base a' → a = a') (c : Fin S.Δ)
    (p : V → Prop) (hp : ∀ v, p v ↔ S.inA v) (hp2 : ∀ v, S.inB v → p v → False) :
    #(univ.filter fun v => p v ∧ JC S A v c) = #(A.filter fun a => a.1 = Sum.inr c) := by
  rw [← card_image_of_injective (univ.filter fun v => p v ∧ JC S A v c)
    (Sum.inl_injective (α := V) (β := Fin S.Δ))]
  refine Eq.symm (card_by_oth _ (Sum.inr c) _ ?_ ?_ ?_)
  · intro a ha
    simp only [mem_filter] at ha
    obtain ⟨v, hv1, hv2, hv3, hv4⟩ := T_colv (hA a ha.1) (Or.inl ha.2)
    simp only [mem_image, mem_filter, mem_univ, true_and]
    exact ⟨v, ⟨(hp v).2 (hv4 ha.2), a, ha.1, hv1⟩, hv2.symm⟩
  · intro e he
    simp only [mem_image, mem_filter, mem_univ, true_and] at he
    obtain ⟨v, ⟨hpv, a, ha, hba⟩, rfl⟩ := he
    obtain ⟨hT, ho⟩ := colv_T (hA a ha) hba
    refine ⟨a, ?_, ho⟩
    simp only [mem_filter]
    rcases hT with h | h
    · exact ⟨ha, h⟩
    · exfalso
      obtain ⟨v', hv1, hv2, hv3, hv4⟩ := T_colv (hA a ha) (Or.inr h)
      have : v' = v := by
        rw [hba] at hv1
        have := Sum.inr.inj (Option.some.inj hv1)
        exact (Prod.mk.inj this).1.symm
      subst this
      exact hp2 v' (hv3 h) hpv
  · intro a ha a' ha' h
    simp only [mem_filter] at ha ha'
    obtain ⟨v, hv1, hv2, -, -⟩ := T_colv (hA a ha.1) (Or.inl ha.2)
    obtain ⟨v', hv1', hv2', -, -⟩ := T_colv (hA a' ha'.1) (Or.inl ha'.2)
    rw [hv2, hv2'] at h
    have : v = v' := Sum.inl.inj h
    subst this
    exact hb a ha.1 a' ha'.1 (hv1.trans hv1'.symm)

lemma JCc_cardB (hA : ∀ a ∈ A, S.Arc a)
    (hb : ∀ a ∈ A, ∀ a' ∈ A, S.base a = S.base a' → a = a') (c : Fin S.Δ)
    (p : V → Prop) (hp : ∀ v, p v ↔ S.inB v) (hp2 : ∀ v, S.inA v → p v → False) :
    #(univ.filter fun v => p v ∧ JC S A v c) = #(A.filter fun a => a.2 = Sum.inr c) := by
  rw [← card_image_of_injective (univ.filter fun v => p v ∧ JC S A v c)
    (Sum.inl_injective (α := V) (β := Fin S.Δ))]
  refine Eq.symm (card_by_oth _ (Sum.inr c) _ ?_ ?_ ?_)
  · intro a ha
    simp only [mem_filter] at ha
    obtain ⟨v, hv1, hv2, hv3, hv4⟩ := T_colv (hA a ha.1) (Or.inr ha.2)
    simp only [mem_image, mem_filter, mem_univ, true_and]
    exact ⟨v, ⟨(hp v).2 (hv3 ha.2), a, ha.1, hv1⟩, hv2.symm⟩
  · intro e he
    simp only [mem_image, mem_filter, mem_univ, true_and] at he
    obtain ⟨v, ⟨hpv, a, ha, hba⟩, rfl⟩ := he
    obtain ⟨hT, ho⟩ := colv_T (hA a ha) hba
    refine ⟨a, ?_, ho⟩
    simp only [mem_filter]
    rcases hT with h | h
    · exfalso
      obtain ⟨v', hv1, hv2, hv3, hv4⟩ := T_colv (hA a ha) (Or.inl h)
      have : v' = v := by
        rw [hba] at hv1
        have := Sum.inr.inj (Option.some.inj hv1)
        exact (Prod.mk.inj this).1.symm
      subst this
      exact hp2 v' (hv4 h) hpv
    · exact ⟨ha, h⟩
  · intro a ha a' ha' h
    simp only [mem_filter] at ha ha'
    obtain ⟨v, hv1, hv2, -, -⟩ := T_colv (hA a ha.1) (Or.inr ha.2)
    obtain ⟨v', hv1', hv2', -, -⟩ := T_colv (hA a' ha'.1) (Or.inr ha'.2)
    rw [hv2, hv2'] at h
    have : v = v' := Sum.inl.inj h
    subst this
    exact hb a ha.1 a' ha'.1 (hv1.trans hv1'.symm)

lemma JCc_card0 (hA : ∀ a ∈ A, S.Arc a)
    (hb : ∀ a ∈ A, ∀ a' ∈ A, S.base a = S.base a' → a = a') (c : Fin S.Δ) :
    #(univ.filter fun v => JC S A v c) =
      #(A.filter fun a => a.1 = Sum.inr c) + #(A.filter fun a => a.2 = Sum.inr c) := by
  have hdisj : Disjoint (A.filter fun a => a.1 = Sum.inr c) (A.filter fun a => a.2 = Sum.inr c) := by
    rw [disjoint_left]
    intro a h1 h2
    simp only [mem_filter] at h1 h2
    have := hA a h1.1
    rcases a with ⟨x, y⟩
    simp only at h1 h2
    obtain ⟨-, rfl⟩ := h1
    obtain ⟨-, rfl⟩ := h2
    simp [Setting.Arc] at this
  rw [← card_union_of_disjoint hdisj, ← card_image_of_injective (univ.filter fun v => JC S A v c)
    (Sum.inl_injective (α := V) (β := Fin S.Δ))]
  refine Eq.symm (card_by_oth _ (Sum.inr c) _ ?_ ?_ ?_)
  · intro a ha
    simp only [mem_union, mem_filter] at ha
    have hT : a ∈ A ∧ (a.1 = Sum.inr c ∨ a.2 = Sum.inr c) := by
      rcases ha with h | h
      · exact ⟨h.1, Or.inl h.2⟩
      · exact ⟨h.1, Or.inr h.2⟩
    obtain ⟨v, hv1, hv2, -, -⟩ := T_colv (hA a hT.1) hT.2
    simp only [mem_image, mem_filter, mem_univ, true_and]
    exact ⟨v, ⟨a, hT.1, hv1⟩, hv2.symm⟩
  · intro e he
    simp only [mem_image, mem_filter, mem_univ, true_and] at he
    obtain ⟨v, ⟨a, ha, hba⟩, rfl⟩ := he
    obtain ⟨hT, ho⟩ := colv_T (hA a ha) hba
    refine ⟨a, ?_, ho⟩
    simp only [mem_union, mem_filter]
    rcases hT with h | h
    · exact Or.inl ⟨ha, h⟩
    · exact Or.inr ⟨ha, h⟩
  · intro a ha a' ha' h
    simp only [mem_union, mem_filter] at ha ha'
    have hT : a ∈ A ∧ (a.1 = Sum.inr c ∨ a.2 = Sum.inr c) := by
      rcases ha with h | h
      · exact ⟨h.1, Or.inl h.2⟩
      · exact ⟨h.1, Or.inr h.2⟩
    have hT' : a' ∈ A ∧ (a'.1 = Sum.inr c ∨ a'.2 = Sum.inr c) := by
      rcases ha' with h | h
      · exact ⟨h.1, Or.inl h.2⟩
      · exact ⟨h.1, Or.inr h.2⟩
    obtain ⟨v, hv1, hv2, -, -⟩ := T_colv (hA a hT.1) hT.2
    obtain ⟨v', hv1', hv2', -, -⟩ := T_colv (hA a' hT'.1) hT'.2
    rw [hv2, hv2'] at h
    have : v = v' := Sum.inl.inj h
    subst this
    exact hb a hT.1 a' hT'.1 (hv1.trans hv1'.symm)

/-- balanced closed set of formal arcs with distinct bases gives a balanced subgraph of `G⁺` -/
lemma J_bal (hA : ∀ a ∈ A, S.Arc a)
    (hb : ∀ a ∈ A, ∀ a' ∈ A, S.base a = S.base a' → a = a') (hF : S.FBal A) :
    S.Bal (JE S A) (JC S A) := by
  refine ⟨fun v => ?_, fun c => ?_⟩
  · rw [JE_card hA hb v, JC_card hA hb v]
    have h1 := hF (Sum.inl (v, true))
    have h2 := hF (Sum.inl (v, false))
    omega
  · have hc := hF (Sum.inr c)
    by_cases hbip : S.bip = true
    · simp only [hbip, if_true]
      have a1 := JCc_cardA hA hb c (fun v => S.side v = true) (by
        intro v; simp [Setting.inA, hbip]) (by
        intro v hB hp
        simp [Setting.inB, hbip] at hB; rw [hB] at hp; simp at hp)
      have a2 := JCc_cardB hA hb c (fun v => S.side v = false) (by
        intro v; simp [Setting.inB, hbip]) (by
        intro v hAv hp
        simp [Setting.inA, hbip] at hAv; rw [hAv] at hp; simp at hp)
      have key := (a1.trans hc).trans a2.symm
      convert key using 2 <;> first | rfl | (ext; simp)
    · simp only [hbip, Bool.false_eq_true, if_false]
      rw [JCc_card0 hA hb c, ← hc]
      exact ⟨_, rfl⟩

end JBal8

section Cyc8
variable {V : Type} [Fintype V]

lemma chain_snd {α : Type} : ∀ (l : List (α × α)) (a z : α × α), (a :: l).IsChain (fun x y => x.2 = y.1) →
    (a :: l).getLast? = some z → (a :: l).map Prod.snd = l.map Prod.fst ++ [z.2] := by
  intro l
  induction l with
  | nil =>
    intro a z _ hz
    simp only [List.getLast?_singleton, Option.some.injEq] at hz
    subst hz; simp
  | cons b l ih =>
    intro a z hch hz
    have h1 := List.isChain_cons_cons.1 hch
    have hz' : (b :: l).getLast? = some z := by
      simpa [List.getLast?_cons_cons] using hz
    have := ih b z h1.2 hz'
    simp only [List.map_cons, List.cons_append] at this ⊢
    rw [this, h1.1]

lemma fbal_cyc {Δ : ℕ} {cyc : List (FV V Δ × FV V Δ)} (hnd : cyc.Nodup)
    (hch : cyc.IsChain (fun a b => a.2 = b.1))
    (hcl : ∀ x y, cyc.head? = some x → cyc.getLast? = some y → y.2 = x.1) :
    ∀ x : FV V Δ, #(cyc.toFinset.filter fun a => a.1 = x) = #(cyc.toFinset.filter fun a => a.2 = x) := by
  intro x
  rcases cyc with _ | ⟨a, l⟩
  · simp
  · obtain ⟨z, hz⟩ : ∃ z, (a :: l).getLast? = some z := by
      refine ⟨(a :: l).getLast (by simp), ?_⟩
      exact List.getLast?_eq_getLast _
    have h1 := chain_snd l a z hch hz
    have h2 := hcl a z rfl hz
    have hperm : ((a :: l).map Prod.snd).Perm ((a :: l).map Prod.fst) := by
      rw [h1, h2]
      simp only [List.map_cons]
      exact List.perm_append_singleton _ _
    have cnt : ∀ p : FV V Δ × FV V Δ → Prop, [DecidablePred p] →
        #((a :: l).toFinset.filter p) = (a :: l).countP (fun b => decide (p b)) := by
      intro p _
      have : (a :: l).toFinset.filter p = ((a :: l).filter (fun b => decide (p b))).toFinset := by
        ext b; simp
      rw [this, List.toFinset_card_of_nodup (hnd.filter _), List.countP_eq_length_filter]
    rw [cnt (fun b => b.1 = x), cnt (fun b => b.2 = x)]
    have := hperm.countP_eq (fun y => decide (y = x))
    rw [List.countP_map, List.countP_map] at this
    exact this.symm

end Cyc8

section Iter8
variable {V : Type} [Fintype V] (S : Setting V)

/-- degree (original plus colour) of a vertex in a subgraph -/
def deg8 (E : V → V → Prop) (C : V → Fin S.Δ → Prop) (v : V) : ℕ :=
  #(univ.filter fun w => E v w) + #(univ.filter fun c => C v c)

/-- colour degree -/
def cdeg8 (C : V → Fin S.Δ → Prop) (c : Fin S.Δ) : ℕ := #(univ.filter fun v => C v c)

/-- accumulated degree of the first `f` graphs -/
def load8 (Re : ℕ → V → V → Prop) (Rc : ℕ → V → Fin S.Δ → Prop) (f : ℕ) (v : V) : ℕ :=
  ∑ f' ∈ range f, deg8 S (Re f') (Rc f') v

def cload8 (Rc : ℕ → V → Fin S.Δ → Prop) (f : ℕ) (c : Fin S.Δ) : ℕ :=
  ∑ f' ∈ range f, cdeg8 S (Rc f') c

end Iter8

section Iter8b
variable {V : Type} [Fintype V] (S : Setting V)

lemma sum_deg8 (E : V → V → Prop) (C : V → Fin S.Δ → Prop) :
    ∑ v, deg8 S E C v = #(univ.filter fun p : V × V => E p.1 p.2) +
      #(univ.filter fun p : V × Fin S.Δ => C p.1 p.2) := by
  unfold deg8
  rw [sum_add_distrib]
  congr 1
  · rw [Finset.card_filter, Fintype.sum_prod_type]
    simp only [Finset.card_filter]
  · rw [Finset.card_filter, Fintype.sum_prod_type]
    simp only [Finset.card_filter]

lemma sum_cdeg8 (C : V → Fin S.Δ → Prop) :
    ∑ c, cdeg8 S C c = #(univ.filter fun p : V × Fin S.Δ => C p.1 p.2) := by
  unfold cdeg8
  rw [Finset.card_filter, Fintype.sum_prod_type_right]
  simp only [Finset.card_filter]

lemma card_filter_union_le {α : Type} [Fintype α] (p : α → Prop) (q : ℕ → α → Prop) (k : ℕ) :
    #(univ.filter fun x => p x ∨ ∃ f < k, q f x) ≤
      #(univ.filter p) + ∑ f ∈ range k, #(univ.filter (q f)) := by
  have h : (univ.filter fun x => p x ∨ ∃ f < k, q f x) ⊆
      (univ.filter p) ∪ (range k).biUnion (fun f => univ.filter (q f)) := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_biUnion, mem_range] at hx ⊢
    rcases hx with h | ⟨f, hf, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨f, hf, h⟩
  exact (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))

end Iter8b

section BalDec8
variable {V : Type} [Fintype V] {S : Setting V}

lemma bal_of_dec {E : V → V → Prop} {C : V → Fin S.Δ → Prop} (hS : S.Sub E C) (hD : S.Dec E C) :
    S.Bal E C := by
  obtain ⟨f, hsym, hprop, hcol⟩ := hD
  refine ⟨fun v => ?_, fun c => ?_⟩
  · apply Finset.card_bij (fun w _ => f v w)
    · intro w hw
      simp only [mem_filter, mem_univ, true_and] at hw ⊢
      exact (hcol v _).2 ⟨w, hw, rfl⟩
    · intro w hw w' hw' h
      simp only [mem_filter, mem_univ, true_and] at hw hw'
      exact hprop v w w' hw hw' h
    · intro d hd
      simp only [mem_filter, mem_univ, true_and] at hd
      obtain ⟨w, hw, hwd⟩ := (hcol v d).1 hd
      exact ⟨w, by simpa using hw, hwd⟩
  · -- involution
    set X := univ.filter fun v => C v c with hX
    let σ : V → V := fun v => if h : ∃ w, E v w ∧ f v w = c then h.choose else v
    have hσ : ∀ v ∈ X, E v (σ v) ∧ f v (σ v) = c := by
      intro v hv
      have h : ∃ w, E v w ∧ f v w = c := (hcol v c).1 (by simpa [hX] using hv)
      simp only [σ, dif_pos h]; exact h.choose_spec
    have hσX : ∀ v ∈ X, σ v ∈ X := by
      intro v hv
      obtain ⟨h1, h2⟩ := hσ v hv
      simp only [hX, mem_filter, mem_univ, true_and]
      exact (hcol (σ v) c).2 ⟨v, (hS.1 v _ h1).2, by rw [← hsym v _ h1]; exact h2⟩
    have hσσ : ∀ v ∈ X, σ (σ v) = v := by
      intro v hv
      obtain ⟨h1, h2⟩ := hσ v hv
      obtain ⟨h3, h4⟩ := hσ (σ v) (hσX v hv)
      exact hprop (σ v) _ _ h3 (hS.1 v _ h1).2 (by rw [h4, ← hsym v _ h1]; exact h2.symm)
    have hne : ∀ v ∈ X, σ v ≠ v := by
      intro v hv e
      have := (hσ v hv).1
      rw [e] at this
      exact S.H.loopless.irrefl _ (hS.1 v v this).1
    by_cases hb : S.bip = true
    · simp only [hb, if_true]
      apply Finset.card_bij (fun v _ => σ v)
      · intro v hv
        simp only [mem_filter, mem_univ, true_and] at hv ⊢
        refine ⟨?_, ?_⟩
        · have := S.bip_adj hb _ _ (hS.1 v _ (hσ v (by simpa [hX] using hv.2)).1).1
          rw [hv.1] at this
          simpa [Bool.not_eq_true] using this.symm
        · have := hσX v (by simpa [hX] using hv.2)
          simpa [hX] using this
      · intro v hv v' hv' h
        simp only [mem_filter, mem_univ, true_and] at hv hv'
        have a := hσσ v (by simpa [hX] using hv.2)
        have b := hσσ v' (by simpa [hX] using hv'.2)
        rw [← a, ← b, h]
      · intro w hw
        simp only [mem_filter, mem_univ, true_and] at hw
        refine ⟨σ w, ?_, hσσ w (by simpa [hX] using hw.2)⟩
        simp only [mem_filter, mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · have := S.bip_adj hb _ _ (hS.1 w _ (hσ w (by simpa [hX] using hw.2)).1).1
          rw [hw.1] at this
          simpa [Bool.not_eq_true] using this.symm
        · simpa [hX] using hσX w (by simpa [hX] using hw.2)
    · simp only [hb, Bool.false_eq_true, if_false]
      have h0 : ∑ x ∈ X, (1 : ZMod 2) = 0 := by
        refine Finset.sum_involution (fun v _ => σ v) (fun v _ => by decide) (fun v hv _ => hne v hv)
          (fun v hv => hσX v hv) (fun v hv => hσσ v hv)
      rw [sum_const, nsmul_eq_mul, mul_one] at h0
      exact (ZMod.natCast_eq_zero_iff_even).1 h0

end BalDec8

section Main8
variable {V : Type} [Fintype V] {S : Setting V} {E : V → V → Prop} {C' : V → Fin S.Δ → Prop}
variable {c : Circ (FV V S.Δ) (S.lift2 E C')} {ι : Fin c.nW → Fin S.Δ}
variable {tr : Fin c.nR → List (FV V S.Δ × FV V S.Δ)} {m : ℕ} {β C : ℝ} {μ : ℕ}

/-- all arcs of all trails -/
def AllTr {S₁ : Setting V} {E₁ : V → V → Prop} {C₁ : V → Fin S₁.Δ → Prop}
    (c₁ : Circ (FV V S₁.Δ) (S₁.lift2 E₁ C₁))
    (tr₁ : Fin c₁.nR → List (FV V S₁.Δ × FV V S₁.Δ)) : Finset (FV V S₁.Δ × FV V S₁.Δ) :=
  univ.biUnion fun r => (tr₁ r).toFinset

/-- piece `f` as a set of arcs (empty beyond the last piece) -/
def pcs (S₁ : Setting V) {E₁ : V → V → Prop} {C₁ : V → Fin S₁.Δ → Prop}
    (c₁ : Circ (FV V S₁.Δ) (S₁.lift2 E₁ C₁))
    (tr₁ : Fin c₁.nR → List (FV V S₁.Δ × FV V S₁.Δ)) (f : ℕ) : Finset (FV V S₁.Δ × FV V S₁.Δ) :=
  if h : f < c₁.nF then S₁.piece c₁ tr₁ ⟨f, h⟩ else ∅

/-! ### The halving lemma

A piece is a balanced set of formal arcs, so a piece touching a formal vertex `x` has at least two arcs
at `x` (one entering, one leaving: a *visit*).  Hence the number of pieces touching `x` is at most half the
number of (piece, arc-at-`x`) incidences.  Each D-arc lies in exactly one member, and each trail arc in
exactly one auxiliary arc, which lies in at most `μ` members. -/

lemma Arc_ne {a : FV V S.Δ × FV V S.Δ} (h : S.Arc a) : a.1 ≠ a.2 := by
  rcases a with ⟨(⟨u, (_ | _)⟩ | d), (⟨v, (_ | _)⟩ | e)⟩ <;> simp_all [Setting.Arc]

/-- a balanced set of arcs with an arc at `x` has at least two arcs at `x` -/
lemma touch_two {A : Finset (FV V S.Δ × FV V S.Δ)} (hA : ∀ a ∈ A, S.Arc a) (hb : S.FBal A)
    {x : FV V S.Δ} (h : ∃ a ∈ A, a.1 = x ∨ a.2 = x) :
    2 ≤ #(A.filter fun a => a.1 = x ∨ a.2 = x) := by
  have key := hb x
  obtain ⟨a, haA, hax⟩ := h
  obtain ⟨ao, hao, hao1⟩ : ∃ ao ∈ A, ao.1 = x := by
    rcases hax with h | h
    · exact ⟨a, haA, h⟩
    · have : 0 < #(A.filter fun a => a.2 = x) := card_pos.2 ⟨a, by simp [haA, h]⟩
      rw [← key] at this
      obtain ⟨b, hb⟩ := card_pos.1 this
      simp only [mem_filter] at hb
      exact ⟨b, hb.1, hb.2⟩
  obtain ⟨ai, hai, hai2⟩ : ∃ ai ∈ A, ai.2 = x := by
    have : 0 < #(A.filter fun a => a.1 = x) := card_pos.2 ⟨ao, by simp [hao, hao1]⟩
    rw [key] at this
    obtain ⟨b, hb⟩ := card_pos.1 this
    simp only [mem_filter] at hb
    exact ⟨b, hb.1, hb.2⟩
  have hne : ao ≠ ai := by
    intro e; subst e
    exact Arc_ne (hA _ hao) (hao1.trans hai2.symm)
  have hsub : ({ao, ai} : Finset (FV V S.Δ × FV V S.Δ)) ⊆ A.filter fun a => a.1 = x ∨ a.2 = x := by
    intro b hb
    simp only [mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl
    · simp [hao, hao1]
    · simp [hai, hai2]
  calc 2 = #({ao, ai} : Finset (FV V S.Δ × FV V S.Δ)) := (Finset.card_pair hne).symm
    _ ≤ _ := card_le_card hsub

/-- number of D-arcs of the circulation at the formal vertex `x` (as source or target) -/
def Dinc (S : Setting V) {E : V → V → Prop} {C' : V → Fin S.Δ → Prop}
    (c : Circ (FV V S.Δ) (S.lift2 E C')) (x : FV V S.Δ) : ℕ :=
  #(univ.filter fun p : DA (S.lift2 E C') => p.1.1 = x ∨ p.1.2 = x)

/-! ### Halving at the T4-vertex level -/

namespace Circ
variable {X : Type} [Fintype X] {D : X → X → Prop} (c : Circ X D)

end Circ

end Main8

section DDeg8
variable {V : Type} [Fintype V] {S : Setting V} {E : V → V → Prop} {C' : V → Fin S.Δ → Prop}

lemma lift2_antisymm : ∀ x y : FV V S.Δ, S.lift2 E C' x y → ¬ S.lift2 E C' y x := by
  intro x y h h'
  have h1 := (Setting.Arc_cls S (lift_arc h)).1
  have h2 := (Setting.Arc_cls S (lift_arc h')).1
  have := cls_lt x
  have := cls_lt y
  omega

lemma card_le_of_image {α β : Type} [DecidableEq β] (T : Finset β) (s : Finset α) (f : α → β)
    (h : T ⊆ s.image f) : #T ≤ #s := (card_le_card h).trans card_image_le

lemma D_deg (hS : S.Sub E C') {g : ℝ} (hg : S.Dg E C' g) (hg0 : 0 ≤ g) (x : FV V S.Δ) :
    (#{y | S.lift2 E C' x y} + #{y | S.lift2 E C' y x} : ℝ) ≤ 2 * g := by
  rcases x with ⟨v, (_ | _)⟩ | k
  · have e1 : #{y | S.lift2 E C' (Sum.inl (v, false)) y} ≤ #(univ.filter fun w => E v w) := by
      refine card_le_of_image _ _ (fun w => (Sum.inl (w, true) : FV V S.Δ)) ?_
      intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      rcases y with ⟨w, (_ | _)⟩ | k <;> simp [Setting.lift2, Setting.lift] at hy ⊢ <;> tauto
    have e2 : #{y | S.lift2 E C' y (Sum.inl (v, false))} ≤ #(univ.filter fun k => C' v k) := by
      refine card_le_of_image _ _ (fun k => (Sum.inr k : FV V S.Δ)) ?_
      intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      rcases y with ⟨w, (_ | _)⟩ | k <;> simp [Setting.lift2, Setting.lift] at hy ⊢ <;> tauto
    have h3 := hg.1 v
    have e1' : (#{y | S.lift2 E C' (Sum.inl (v, false)) y} : ℝ) ≤ #(univ.filter fun w => E v w) := by exact_mod_cast e1
    have e2' : (#{y | S.lift2 E C' y (Sum.inl (v, false))} : ℝ) ≤ #(univ.filter fun k => C' v k) := by exact_mod_cast e2
    linarith
  · have e1 : #{y | S.lift2 E C' (Sum.inl (v, true)) y} ≤ #(univ.filter fun k => C' v k) := by
      refine card_le_of_image _ _ (fun k => (Sum.inr k : FV V S.Δ)) ?_
      intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      rcases y with ⟨w, (_ | _)⟩ | k <;> simp [Setting.lift2, Setting.lift] at hy ⊢ <;> tauto
    have e2 : #{y | S.lift2 E C' y (Sum.inl (v, true))} ≤ #(univ.filter fun w => E v w) := by
      refine card_le_of_image _ _ (fun w => (Sum.inl (w, false) : FV V S.Δ)) ?_
      intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      rcases y with ⟨w, (_ | _)⟩ | k <;> simp [Setting.lift2, Setting.lift] at hy ⊢
      have := (hS.1 _ _ hy.2).2
      tauto
    have h3 := hg.1 v
    have e1' : (#{y | S.lift2 E C' (Sum.inl (v, true)) y} : ℝ) ≤ #(univ.filter fun k => C' v k) := by exact_mod_cast e1
    have e2' : (#{y | S.lift2 E C' y (Sum.inl (v, true))} : ℝ) ≤ #(univ.filter fun w => E v w) := by exact_mod_cast e2
    linarith
  · have e1 : #{y | S.lift2 E C' (Sum.inr k) y} ≤ #(univ.filter fun v => C' v k) := by
      refine card_le_of_image _ _ (fun v => (Sum.inl (v, false) : FV V S.Δ)) ?_
      intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      rcases y with ⟨w, (_ | _)⟩ | k <;> simp [Setting.lift2, Setting.lift] at hy ⊢ <;> tauto
    have e2 : #{y | S.lift2 E C' y (Sum.inr k)} ≤ #(univ.filter fun v => C' v k) := by
      refine card_le_of_image _ _ (fun v => (Sum.inl (v, true) : FV V S.Δ)) ?_
      intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      rcases y with ⟨w, (_ | _)⟩ | k <;> simp [Setting.lift2, Setting.lift] at hy ⊢ <;> tauto
    have h3 := hg.2 k
    have e1' : (#{y | S.lift2 E C' (Sum.inr k) y} : ℝ) ≤ #(univ.filter fun v => C' v k) := by exact_mod_cast e1
    have e2' : (#{y | S.lift2 E C' y (Sum.inr k)} : ℝ) ≤ #(univ.filter fun v => C' v k) := by exact_mod_cast e2
    linarith

end DDeg8

end Setting

end T8
end

end OverfullExplicit.Palette
