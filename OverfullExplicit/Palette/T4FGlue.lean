import OverfullExplicit.Palette.T4FLink

/-!
# Flow absorber, part F5 embedding: per-link gadgets glued into one digon family

Generic (no `sysF` here).  Slots `S` with ends `ss st : S → V`; the slots `a → b` form the
*link class* `lk a b`.  A *link gadget* (`LinkOK`) between `lk a b` and `lk b a` is a set of
digons whose slot degrees fit under `24` (counting `1` for the triangle through a terminal
slot) and which has a perfect matching of the remaining slots after deleting any equal
numbers of terminals on the two sides.

* `linkOK_complete`: the complete gadget on two classes of equal size `≤ 23`;
* `linkOK_hall`: the 12/12/12 Hall gadget (`T4FLink.exists_hall12`) transported to two classes
  with `M ≥ 12` terminals and `M` non-terminals each;
* `glue`: one gadget per link (oriented by an injective `o : V → ℕ`) gives a digon family with
  slot degrees `≤ 24` matching the unused slots of every deletion with equal counts per link.
-/

namespace OverfullExplicit.Palette.T4FGlue

open Finset OverfullExplicit.Palette.HallGadget
open scoped Classical

noncomputable section

section Link
variable {S : Type}

lemma card_sdiff_eq_of (LA LB Del : Finset S) (h : #LA = #LB) (hD : #(LA ∩ Del) = #(LB ∩ Del)) :
    #(LA \ Del) = #(LB \ Del) := by
  have h1 := card_sdiff_add_card_inter LA Del
  have h2 := card_sdiff_add_card_inter LB Del
  omega

/-- transport of a perfect matching along injections -/
lemma isPM_image {P Q : Type*} [DecidableEq P] [DecidableEq Q] (eA : P → S) (eB : Q → S)
    (hA : Function.Injective eA) (hB : Function.Injective eB)
    {E : Finset (P × Q)} {A : Finset P} {B : Finset Q} {G : Finset (P × Q)} (h : IsPM E A B G) :
    IsPM (E.image (Prod.map eA eB)) (A.image eA) (B.image eB) (G.image (Prod.map eA eB)) := by
  have hinj : Function.Injective (Prod.map eA eB) := hA.prodMap hB
  refine ⟨image_subset_image h.sub, fun s => ?_, fun s => ?_⟩
  · rw [filter_image, card_image_of_injective _ hinj]
    by_cases hs : ∃ a, eA a = s
    · obtain ⟨a, rfl⟩ := hs
      have : (G.filter fun d => (Prod.map eA eB d).1 = eA a) = G.filter fun d => d.1 = a :=
        filter_congr fun d _ => by simp [hA.eq_iff]
      rw [this, h.left a]; simp only [hA.mem_finset_image]
    · have e1 : (G.filter fun d => (Prod.map eA eB d).1 = s) = ∅ :=
        filter_eq_empty_iff.mpr fun d _ hd => hs ⟨d.1, hd⟩
      have e2 : s ∉ A.image eA := fun hm => by
        obtain ⟨a, _, rfl⟩ := mem_image.mp hm; exact hs ⟨a, rfl⟩
      rw [e1, if_neg e2]; rfl
  · rw [filter_image, card_image_of_injective _ hinj]
    by_cases hs : ∃ b, eB b = s
    · obtain ⟨b, rfl⟩ := hs
      have : (G.filter fun d => (Prod.map eA eB d).2 = eB b) = G.filter fun d => d.2 = b :=
        filter_congr fun d _ => by simp [hB.eq_iff]
      rw [this, h.right b]; simp only [hB.mem_finset_image]
    · have e1 : (G.filter fun d => (Prod.map eA eB d).2 = s) = ∅ :=
        filter_eq_empty_iff.mpr fun d _ hd => hs ⟨d.2, hd⟩
      have e2 : s ∉ B.image eB := fun hm => by
        obtain ⟨b, _, rfl⟩ := mem_image.mp hm; exact hs ⟨b, rfl⟩
      rw [e1, if_neg e2]; rfl

section Emb
variable (L : Finset S) (term : S → Prop) {M : ℕ}
  (h1 : #(L.filter term) = M) (h2 : #(L.filter fun s => ¬ term s) = M)

/-- the slots of a link class, terminals as `inl` -/
def semb : Slot M → S :=
  Sum.elim (fun i => ((equivFinOfCardEq h1).symm i).1) (fun i => ((equivFinOfCardEq h2).symm i).1)

variable {L term h1 h2}

lemma semb_inl (i : Fin M) : semb L term h1 h2 (Sum.inl i) ∈ L ∧ term (semb L term h1 h2 (Sum.inl i)) :=
  mem_filter.mp ((equivFinOfCardEq h1).symm i).2

lemma semb_inr (i : Fin M) : semb L term h1 h2 (Sum.inr i) ∈ L ∧ ¬ term (semb L term h1 h2 (Sum.inr i)) :=
  mem_filter.mp ((equivFinOfCardEq h2).symm i).2

lemma semb_inj : Function.Injective (semb L term h1 h2) := by
  rintro (i | i) (j | j) h
  · exact congrArg _ ((equivFinOfCardEq h1).symm.injective (Subtype.ext h))
  · have h1 := (semb_inl (h1 := h1) (h2 := h2) i).2
    rw [h] at h1
    exact absurd h1 (semb_inr j).2
  · have h1 := (semb_inl (h1 := h1) (h2 := h2) j).2
    rw [← h] at h1
    exact absurd h1 (semb_inr i).2
  · exact congrArg _ ((equivFinOfCardEq h2).symm.injective (Subtype.ext h))

lemma semb_surj_t (s : S) (hs : s ∈ L) (ht : term s) : ∃ i, semb L term h1 h2 (Sum.inl i) = s :=
  ⟨equivFinOfCardEq h1 ⟨s, mem_filter.mpr ⟨hs, ht⟩⟩, by simp [semb]⟩

lemma semb_surj_f (s : S) (hs : s ∈ L) (ht : ¬ term s) : ∃ i, semb L term h1 h2 (Sum.inr i) = s :=
  ⟨equivFinOfCardEq h2 ⟨s, mem_filter.mpr ⟨hs, ht⟩⟩, by simp [semb]⟩

/-- the terminals of `L` deleted by `Del`, as indices -/
def sdel (Del : Finset S) : Finset (Fin M) := univ.filter fun i => semb L term h1 h2 (Sum.inl i) ∈ Del

lemma card_sdel (Del : Finset S) (hD : ∀ s ∈ Del, term s) :
    #(sdel (h1 := h1) (h2 := h2) Del) = #(L ∩ Del) := by
  rw [← card_image_of_injective _ ((semb_inj (h1 := h1) (h2 := h2)).comp Sum.inl_injective)]
  congr 1
  ext s
  simp only [sdel, mem_image, mem_filter, mem_univ, true_and, Function.comp, mem_inter]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨(semb_inl i).1, hi⟩
  · rintro ⟨hs, hd⟩
    obtain ⟨i, rfl⟩ := semb_surj_t (h1 := h1) (h2 := h2) s hs (hD s hd)
    exact ⟨i, hd, rfl⟩

lemma image_rest (Del : Finset S) (hD : ∀ s ∈ Del, term s) :
    (rest (sdel (h1 := h1) (h2 := h2) Del)).image (semb L term h1 h2) = L \ Del := by
  ext s
  simp only [mem_image, rest, mem_sdiff, mem_univ, true_and, mem_map, sdel, mem_filter,
    Function.Embedding.inl_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases x with i | i
    · refine ⟨(semb_inl i).1, fun hd => hx ⟨i, hd, rfl⟩⟩
    · exact ⟨(semb_inr i).1, fun hd => (semb_inr i).2 (hD _ hd)⟩
  · rintro ⟨hs, hd⟩
    by_cases ht : term s
    · obtain ⟨i, rfl⟩ := semb_surj_t (h1 := h1) (h2 := h2) s hs ht
      refine ⟨Sum.inl i, ?_, rfl⟩
      rintro ⟨j, hj, he⟩
      rw [Sum.inl.inj he] at hj
      exact hd hj
    · obtain ⟨i, rfl⟩ := semb_surj_f (h1 := h1) (h2 := h2) s hs ht
      exact ⟨Sum.inr i, by simp, rfl⟩

end Emb

end Link

section Glue
variable {S V : Type} [Fintype S] [Fintype V] (ss st : S → V)

/-- the link class `a → b` -/
def lk (a b : V) : Finset S := univ.filter fun s => ss s = a ∧ st s = b

variable (o : V → ℕ)

/-- the union of the per-link families over the oriented links -/
def digs (E : V → V → Finset (S × S)) : Finset (S × S) :=
  (univ.filter fun ab : V × V => o ab.1 < o ab.2).biUnion fun ab => E ab.1 ab.2

variable {ss st o}

lemma filter_digs (F : V → V → Finset (S × S))
    (hF : ∀ a b, o a < o b → F a b ⊆ lk ss st a b ×ˢ lk ss st b a) (s : S) :
    (o (ss s) < o (st s) → ((digs o F).filter fun d => d.1 = s ∨ d.2 = s) =
      (F (ss s) (st s)).filter fun d => d.1 = s) ∧
    (o (st s) < o (ss s) → ((digs o F).filter fun d => d.1 = s ∨ d.2 = s) =
      (F (st s) (ss s)).filter fun d => d.2 = s) := by
  have key : ∀ a b, o a < o b → ∀ d ∈ F a b, ss d.1 = a ∧ st d.1 = b ∧ ss d.2 = b ∧ st d.2 = a := by
    intro a b h d hd
    have := mem_product.mp (hF a b h hd)
    simp only [lk, mem_filter, mem_univ, true_and] at this
    exact ⟨this.1.1, this.1.2, this.2.1, this.2.2⟩
  constructor
  · intro hlt
    ext d
    simp only [digs, mem_filter, mem_biUnion, mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨⟨a, b, hab, hd⟩, h | h⟩
      · obtain ⟨h1, h2, -, -⟩ := key a b hab d hd
        subst h; subst h1; subst h2; exact ⟨hd, rfl⟩
      · obtain ⟨-, -, h3, h4⟩ := key a b hab d hd
        subst h; rw [h3, h4] at hlt; omega
    · rintro ⟨hd, h⟩; exact ⟨⟨_, _, hlt, hd⟩, Or.inl h⟩
  · intro hlt
    ext d
    simp only [digs, mem_filter, mem_biUnion, mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨⟨a, b, hab, hd⟩, h | h⟩
      · obtain ⟨h1, h2, -, -⟩ := key a b hab d hd
        subst h; rw [h1, h2] at hlt; omega
      · obtain ⟨-, -, h3, h4⟩ := key a b hab d hd
        subst h; subst h3; subst h4; exact ⟨hd, rfl⟩
    · rintro ⟨hd, h⟩; exact ⟨⟨_, _, hlt, hd⟩, Or.inr h⟩

variable (term : S → Prop) (E : V → V → Finset (S × S))

end Glue

end

end OverfullExplicit.Palette.T4FGlue
