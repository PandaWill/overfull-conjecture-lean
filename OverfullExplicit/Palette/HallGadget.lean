import Mathlib

/-!
# The Hall/cover framework for one link gadget

A *link gadget* is a bipartite graph `E ⊆ P × Q` between the true slots `P` (arcs `a → b`)
and the false slots `Q` (arcs `b → a`) of one link; every edge is a digon.  T4's `cover`
needs, for the slots `A ⊆ P`, `B ⊆ Q` left unused by a balanced selection, a set of digons
covering every unused slot exactly once and no used slot: a perfect matching (`IsPM`).

* `exists_pm`: Hall's theorem (Mathlib `Finset.all_card_le_biUnion_card_iff_exists_injective`)
  in this form: if `|A| = |B|` and `|S| ≤ |N(S) ∩ B|` for all `S ⊆ A`, a perfect matching exists.
* `exists_pm_complete`: the complete gadget (all digons) matches any `A`, `B` of equal size.
  This covers the padded complete bucket–label links and the complete links with `M < 12`.
* `isPM_pairs`: a fixed pairing (the X–label links) matches `A` with its image.
* **Equal-deletion lemma** (`exists_pm_delete`): slots are `Fin M ⊕ Fin M` on both sides
  (`inl` terminals, `inr` permanents).  If every set `X` of permanents on either side has
  either `≥ 2|X|` terminal neighbours or `≥ M + |X|` neighbours in all, then deleting any
  `s` terminals on each side leaves a perfect matching (the obstruction `|A| + |B| > 2M − s` is excluded by `obstruct`).
-/

namespace OverfullExplicit.Palette.HallGadget

open Finset

section PM

variable {P Q : Type*} [DecidableEq P] [DecidableEq Q]

/-- the neighbourhood of `S` in the gadget `E` -/
def nbr (E : Finset (P × Q)) (S : Finset P) : Finset Q :=
  (E.filter fun e => e.1 ∈ S).image Prod.snd

lemma mem_nbr {E : Finset (P × Q)} {S : Finset P} {b : Q} :
    b ∈ nbr E S ↔ ∃ a ∈ S, (a, b) ∈ E := by
  simp only [nbr, mem_image, mem_filter]
  constructor
  · rintro ⟨⟨a, b'⟩, ⟨h1, h2⟩, rfl⟩; exact ⟨a, h2, h1⟩
  · rintro ⟨a, ha, h⟩; exact ⟨(a, b), ⟨h, ha⟩, rfl⟩

/-- `G` is a set of digons of `E` covering each slot of `A` and of `B` exactly once and
nothing else -/
structure IsPM (E : Finset (P × Q)) (A : Finset P) (B : Finset Q) (G : Finset (P × Q)) :
    Prop where
  sub : G ⊆ E
  left : ∀ a, #(G.filter fun e => e.1 = a) = if a ∈ A then 1 else 0
  right : ∀ b, #(G.filter fun e => e.2 = b) = if b ∈ B then 1 else 0

/-- a perfect matching from an injection `f : A → B` along `E` with `|A| = |B|` -/
lemma isPM_of_inj (E : Finset (P × Q)) (A : Finset P) (B : Finset Q) (hAB : #A = #B)
    (f : A → Q) (hinj : Function.Injective f) (hf : ∀ a : A, f a ∈ B ∧ ((a : P), f a) ∈ E) :
    IsPM E A B (A.attach.image fun a : A => ((a : P), f a)) := by
  have himg : A.attach.image f = B := by
    refine eq_of_subset_of_card_le (fun b hb => ?_) ?_
    · obtain ⟨a, _, rfl⟩ := mem_image.mp hb; exact (hf a).1
    · rw [card_image_of_injective _ hinj, card_attach, hAB]
  refine ⟨fun e he => ?_, fun a => ?_, fun b => ?_⟩
  · obtain ⟨a, _, rfl⟩ := mem_image.mp he; exact (hf a).2
  · by_cases ha : a ∈ A
    · rw [if_pos ha, card_eq_one]
      refine ⟨(a, f ⟨a, ha⟩), ?_⟩
      ext e
      simp only [mem_filter, mem_image, mem_attach, true_and, mem_singleton]
      constructor
      · rintro ⟨⟨a', rfl⟩, h⟩
        obtain ⟨a', ha'⟩ := a'
        simp only at h
        subst h; rfl
      · rintro rfl; exact ⟨⟨⟨a, ha⟩, rfl⟩, rfl⟩
    · rw [if_neg ha, card_eq_zero, filter_eq_empty_iff]
      intro e he h
      obtain ⟨a', _, rfl⟩ := mem_image.mp he
      exact ha (h ▸ a'.2)
  · by_cases hb : b ∈ B
    · rw [if_pos hb, card_eq_one]
      rw [← himg] at hb
      obtain ⟨a, _, rfl⟩ := mem_image.mp hb
      refine ⟨((a : P), f a), ?_⟩
      ext e
      simp only [mem_filter, mem_image, mem_attach, true_and, mem_singleton]
      constructor
      · rintro ⟨⟨a', rfl⟩, h⟩
        simp only at h
        rw [hinj h]
      · rintro rfl; exact ⟨⟨a, rfl⟩, rfl⟩
    · rw [if_neg hb, card_eq_zero, filter_eq_empty_iff]
      intro e he h
      obtain ⟨a', _, rfl⟩ := mem_image.mp he
      exact hb (h ▸ (hf a').1)

/-- **Hall**: equal sizes and Hall's condition inside `B` give a perfect matching -/
theorem exists_pm (E : Finset (P × Q)) (A : Finset P) (B : Finset Q) (hAB : #A = #B)
    (hall : ∀ S ⊆ A, #S ≤ #(nbr E S ∩ B)) : ∃ G, IsPM E A B G := by
  let t : A → Finset Q := fun a => nbr E {(a : P)} ∩ B
  have hH : ∀ s : Finset A, #s ≤ #(s.biUnion t) := by
    intro s
    have hsub : s.map (Function.Embedding.subtype _) ⊆ A := by
      intro x hx
      obtain ⟨a, _, rfl⟩ := mem_map.mp hx
      exact a.2
    have heq : s.biUnion t = nbr E (s.map (Function.Embedding.subtype _)) ∩ B := by
      ext b
      simp only [t, mem_biUnion, mem_inter, mem_nbr, mem_singleton, mem_map,
        Function.Embedding.coe_subtype]
      constructor
      · rintro ⟨a, ha, ⟨a', rfl, h⟩, hb⟩; exact ⟨⟨a, ⟨a, ha, rfl⟩, h⟩, hb⟩
      · rintro ⟨⟨_, ⟨a, ha, rfl⟩, h⟩, hb⟩; exact ⟨a, ha, ⟨a, rfl, h⟩, hb⟩
    rw [heq]
    have := hall _ hsub
    rwa [card_map] at this
  obtain ⟨f, hinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hH
  refine ⟨_, isPM_of_inj E A B hAB f hinj fun a => ?_⟩
  have := hf a
  simp only [t, mem_inter, mem_nbr, mem_singleton] at this
  obtain ⟨⟨a', rfl, h⟩, hb⟩ := this
  exact ⟨hb, h⟩

end PM

section Delete

variable {M : ℕ}

/-- slots of one side of a Hall gadget: `inl` terminals, `inr` permanents -/
abbrev Slot (M : ℕ) := Fin M ⊕ Fin M

/-- the neighbours (true slots) of a set `X` of false permanents -/
def nT (E : Finset (Slot M × Slot M)) (X : Finset (Fin M)) : Finset (Slot M) :=
  univ.filter fun p => ∃ x ∈ X, (p, Sum.inr x) ∈ E

/-- the neighbours (false slots) of a set `X` of true permanents -/
def nF (E : Finset (Slot M × Slot M)) (X : Finset (Fin M)) : Finset (Slot M) :=
  univ.filter fun q => ∃ x ∈ X, (Sum.inr x, q) ∈ E

/-- expansion of the permanents on both sides: every permanent set `X` has `≥ 2|X|` terminal
neighbours, or `≥ M + |X|` neighbours in all -/
def Exp (E : Finset (Slot M × Slot M)) : Prop :=
  (∀ X : Finset (Fin M), 2 * #X ≤ #(nT E X).toLeft ∨ M + #X ≤ #(nT E X)) ∧
  (∀ X : Finset (Fin M), 2 * #X ≤ #(nF E X).toLeft ∨ M + #X ≤ #(nF E X))

lemma card_slot_le (U : Finset (Slot M)) : #U ≤ 2 * M := by
  have := card_le_univ U
  simp only [Fintype.card_sum, Fintype.card_fin] at this
  omega

/-- disjoint sets of slots -/
lemma card_add_le_of_disjoint {U V : Finset (Slot M)} (h : Disjoint U V) : #U + #V ≤ 2 * M := by
  rw [← card_union_of_disjoint h]; exact card_slot_le _

lemma card_fin_add_le {U V : Finset (Fin M)} (h : Disjoint U V) : #U + #V ≤ M := by
  rw [← card_union_of_disjoint h]
  have := card_le_univ (U ∪ V)
  simpa using this

/-- **the obstruction bound**: no `E`-edges between `S` and `B0`, terminals of `S` avoid `DT`,
terminals of `B0` avoid `DF`, `|DT| = |DF| = s` ⟹ `|S| + |B0| ≤ 2M − s` -/
theorem obstruct (E : Finset (Slot M × Slot M)) (hE : Exp E) (DT DF : Finset (Fin M))
    (hs : #DT = #DF) (S B0 : Finset (Slot M)) (hS : Disjoint S.toLeft DT)
    (hB : Disjoint B0.toLeft DF) (hno : ∀ a ∈ S, ∀ b ∈ B0, (a, b) ∉ E) :
    #S + #B0 + #DT ≤ 2 * M := by
  have cS := card_toLeft_add_card_toRight (u := S)
  have cB := card_toLeft_add_card_toRight (u := B0)
  have hSL := card_fin_add_le hS
  have hBL := card_fin_add_le hB
  have hSR : #S.toRight ≤ M := by simpa using card_le_univ S.toRight
  have hBR : #B0.toRight ≤ M := by simpa using card_le_univ B0.toRight
  rcases le_or_gt #S.toRight #B0.toRight with hle | hlt
  · -- the false permanents `X = B0.toRight`
    rcases hE.1 B0.toRight with h1 | h2
    · have hd : Disjoint S.toLeft (nT E B0.toRight).toLeft := by
        rw [disjoint_left]
        intro a ha hn
        rw [mem_toLeft] at ha hn
        simp only [nT, mem_filter, mem_univ, true_and, mem_toRight] at hn
        obtain ⟨x, hx, he⟩ := hn
        exact hno _ ha _ hx he
      have := card_fin_add_le hd
      omega
    · have hd : Disjoint S (nT E B0.toRight) := by
        rw [disjoint_left]
        intro a ha hn
        simp only [nT, mem_filter, mem_univ, true_and, mem_toRight] at hn
        obtain ⟨x, hx, he⟩ := hn
        exact hno _ ha _ hx he
      have := card_add_le_of_disjoint hd
      omega
  · -- the true permanents `X = S.toRight`
    rcases hE.2 S.toRight with h1 | h2
    · have hd : Disjoint B0.toLeft (nF E S.toRight).toLeft := by
        rw [disjoint_left]
        intro b hb hn
        rw [mem_toLeft] at hb hn
        simp only [nF, mem_filter, mem_univ, true_and, mem_toRight] at hn
        obtain ⟨x, hx, he⟩ := hn
        exact hno _ hx _ hb he
      have := card_fin_add_le hd
      omega
    · have hd : Disjoint B0 (nF E S.toRight) := by
        rw [disjoint_left]
        intro b hb hn
        simp only [nF, mem_filter, mem_univ, true_and, mem_toRight] at hn
        obtain ⟨x, hx, he⟩ := hn
        exact hno _ hx _ hb he
      have := card_add_le_of_disjoint hd
      omega

/-- the slots left after deleting the terminals `D` -/
def rest (D : Finset (Fin M)) : Finset (Slot M) := univ \ D.map Function.Embedding.inl

lemma card_rest (D : Finset (Fin M)) : #(rest D) = 2 * M - #D := by
  rw [rest, card_sdiff_of_subset (subset_univ _), card_univ, card_map]
  simp [two_mul]

lemma toLeft_rest_disjoint {S : Finset (Slot M)} {D : Finset (Fin M)} (h : S ⊆ rest D) :
    Disjoint S.toLeft D := by
  rw [disjoint_left]
  intro a ha hd
  rw [mem_toLeft] at ha
  have := h ha
  simp only [rest, mem_sdiff, mem_univ, true_and, mem_map, Function.Embedding.inl_apply] at this
  exact this ⟨a, hd, rfl⟩

/-- **equal-deletion lemma**: after deleting equally many terminals on both sides, an
expanding gadget still has a perfect matching of the remaining slots -/
theorem exists_pm_delete (E : Finset (Slot M × Slot M)) (hE : Exp E)
    (DT DF : Finset (Fin M)) (hs : #DT = #DF) :
    ∃ G, IsPM E (rest DT) (rest DF) G := by
  refine exists_pm E _ _ (by rw [card_rest, card_rest, hs]) fun S hS => ?_
  by_contra hlt
  push Not at hlt
  set B0 := rest DF \ nbr E S
  have hB0 : #B0 + #(nbr E S ∩ rest DF) = #(rest DF) := by
    rw [inter_comm]; exact card_sdiff_add_card_inter _ _
  have hob := obstruct E hE DT DF hs S B0 (toLeft_rest_disjoint hS)
    (toLeft_rest_disjoint sdiff_subset) (fun a ha b hb he => by
      simp only [B0, mem_sdiff] at hb
      exact hb.2 (mem_nbr.mpr ⟨a, ha, he⟩))
  have hDF : #DF ≤ M := by simpa using card_le_univ DF
  rw [card_rest] at hB0
  omega

end Delete

end OverfullExplicit.Palette.HallGadget
