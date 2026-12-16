import OverfullExplicit.Palette.T4FLink8
import OverfullExplicit.Palette.T4FGlue

/-!
# Flow absorber, part F5 embedding with the Hall8 gadget (`μ = 16`)

As `T4FGlue`, with the slot-degree bound `16` (counting `1` for the triangle through a terminal):
* `linkOK16_complete`: the complete gadget on two classes of equal size `≤ 15`;
* `linkOK16_hall`: the 8/8/8 Hall gadget (`T4FLink8.exists_hall8`) on two classes with `M ≥ 12`
  terminals and `M` non-terminals each, with `≤ 24M` digons;
* `glue16`: one gadget per link gives a digon family with slot degrees `≤ 16` (`≤ 15` at a
  terminal).
The link classes `lk`, the union `digs`, the embeddings `semb` and `filter_digs` are `T4FGlue`'s.
-/

namespace OverfullExplicit.Palette.T4FGlue16

open Finset OverfullExplicit.Palette.HallGadget OverfullExplicit.Palette.T4FGlue
open scoped Classical

noncomputable section

section Link
variable {S : Type}

/-- a link gadget between `LA` (slots `a → b`) and `LB` (slots `b → a`) -/
structure LinkOK16 (LA LB : Finset S) (term : S → Prop) (E : Finset (S × S)) : Prop where
  sub : E ⊆ LA ×ˢ LB
  degA : ∀ s, (if term s then 1 else 0) + #(E.filter fun d => d.1 = s) ≤ 16
  degB : ∀ s, (if term s then 1 else 0) + #(E.filter fun d => d.2 = s) ≤ 16
  pm : ∀ Del : Finset S, (∀ s ∈ Del, term s) → #(LA ∩ Del) = #(LB ∩ Del) →
    ∃ G, IsPM E (LA \ Del) (LB \ Del) G

/-- the complete gadget -/
lemma linkOK16_complete (LA LB : Finset S) (term : S → Prop) (h : #LA = #LB) (h15 : #LA ≤ 15) :
    LinkOK16 LA LB term (LA ×ˢ LB) where
  sub := subset_rfl
  degA s := by
    have : #((LA ×ˢ LB).filter fun d => d.1 = s) ≤ #LB :=
      card_le_card_of_injOn Prod.snd (fun d hd => (mem_product.mp (mem_filter.mp hd).1).2)
        (fun d hd d' hd' he => by
          have h1 := (mem_filter.mp hd).2
          have h2 := (mem_filter.mp hd').2
          exact Prod.ext (h1.trans h2.symm) he)
    split_ifs <;> omega
  degB s := by
    have : #((LA ×ˢ LB).filter fun d => d.2 = s) ≤ #LA :=
      card_le_card_of_injOn Prod.fst (fun d hd => (mem_product.mp (mem_filter.mp hd).1).1)
        (fun d hd d' hd' he => by
          have h1 := (mem_filter.mp hd).2
          have h2 := (mem_filter.mp hd').2
          exact Prod.ext he (h1.trans h2.symm))
    split_ifs <;> omega
  pm Del _ hD := by
    refine exists_pm _ _ _ (card_sdiff_eq_of LA LB Del h hD) fun S' hS' => ?_
    rcases S'.eq_empty_or_nonempty with he | ⟨a, ha⟩
    · simp [he]
    · have : nbr (LA ×ˢ LB) S' ∩ (LB \ Del) = LB \ Del :=
        inter_eq_right.mpr fun b hb => mem_nbr.mpr ⟨a, ha, mem_product.mpr
          ⟨(mem_sdiff.mp (hS' ha)).1, (mem_sdiff.mp hb).1⟩⟩
      rw [this, ← card_sdiff_eq_of LA LB Del h hD]
      exact card_le_card hS'

section Emb
variable {L : Finset S} {term : S → Prop} {M : ℕ}
  {h1 : #(L.filter term) = M} {h2 : #(L.filter fun s => ¬ term s) = M}

lemma deg_semb16 {Q : Type*} (E0 : Finset (Slot M × Q)) (f : Q → S) (s : S)
    (hd : ∀ p, #(E0.filter fun e => e.1 = p) ≤ 16)
    (ht : ∀ a, #(E0.filter fun e => e.1 = Sum.inl a) ≤ 8) :
    (if term s then 1 else 0) + #((E0.image (Prod.map (semb L term h1 h2) f)).filter fun d => d.1 = s) ≤ 16 := by
  rw [filter_image]
  refine le_trans (Nat.add_le_add_left card_image_le _) ?_
  by_cases hs : ∃ x, semb L term h1 h2 x = s
  · obtain ⟨x, rfl⟩ := hs
    have e : (E0.filter fun d => (Prod.map (semb L term h1 h2) f d).1 = semb L term h1 h2 x) =
        E0.filter fun d => d.1 = x :=
      filter_congr fun d _ => by simp [(semb_inj (h1 := h1) (h2 := h2)).eq_iff]
    rw [e]
    rcases x with i | i
    · rw [if_pos (semb_inl i).2]; have := ht i; omega
    · rw [if_neg (semb_inr i).2]; have := hd (Sum.inr i); omega
  · have e : (E0.filter fun d => (Prod.map (semb L term h1 h2) f d).1 = s) = ∅ :=
      filter_eq_empty_iff.mpr fun d _ h => hs ⟨d.1, h⟩
    rw [e, card_empty]; split_ifs <;> omega

end Emb

/-- the Hall gadget on a link class with `M ≥ 12` terminals and `M` permanents per side -/
lemma linkOK16_hall (LA LB : Finset S) (term : S → Prop) (M : ℕ) (hM : 12 ≤ M)
    (hA1 : #(LA.filter term) = M) (hA2 : #(LA.filter fun s => ¬ term s) = M)
    (hB1 : #(LB.filter term) = M) (hB2 : #(LB.filter fun s => ¬ term s) = M) :
    ∃ E, LinkOK16 LA LB term E ∧ #E ≤ 24 * M := by
  obtain ⟨E0, hcard, hdeg, hterm, hpm⟩ := T4FLink8.exists_hall8 hM
  set eA := semb LA term hA1 hA2
  set eB := semb LB term hB1 hB2
  have iA : Function.Injective eA := semb_inj
  have iB : Function.Injective eB := semb_inj
  refine ⟨E0.image (Prod.map eA eB), ⟨?_, fun s => ?_, fun s => ?_, fun Del hD hc => ?_⟩,
    card_image_le.trans hcard⟩
  · intro d hd
    obtain ⟨⟨x, y⟩, _, rfl⟩ := mem_image.mp hd
    have hx : eA x ∈ LA := by rcases x with i | i; exacts [(semb_inl i).1, (semb_inr i).1]
    have hy : eB y ∈ LB := by rcases y with i | i; exacts [(semb_inl i).1, (semb_inr i).1]
    exact mem_product.mpr ⟨hx, hy⟩
  · exact deg_semb16 E0 eB s (fun p => (hdeg p).1) (fun a => (hterm a).1)
  · -- swap the coordinates
    have e : ((E0.image (Prod.map eA eB)).filter fun d => d.2 = s) =
        (((E0.image Prod.swap).image (Prod.map eB eA)).filter fun d => d.1 = s).image Prod.swap := by
      ext d
      simp only [mem_filter, mem_image, Prod.exists, Prod.map, Prod.swap]
      constructor
      · rintro ⟨⟨a, b, hab, rfl⟩, rfl⟩
        exact ⟨eB b, eA a, ⟨⟨b, a, ⟨a, b, hab, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨u, v, ⟨⟨b, a, ⟨a', b', hab, he⟩, he2⟩, hu⟩, rfl⟩
        simp only [Prod.mk.injEq] at he he2
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨rfl, rfl⟩ := he2
        exact ⟨⟨a', b', hab, rfl⟩, hu⟩
    rw [e, card_image_of_injective _ Prod.swap_injective]
    refine deg_semb16 (E0.image Prod.swap) eA s (fun p => ?_) (fun a => ?_)
    · rw [filter_image, card_image_of_injective _ Prod.swap_injective]; exact (hdeg p).2
    · rw [filter_image, card_image_of_injective _ Prod.swap_injective]; exact (hterm a).2
  · have hs : #(sdel (h1 := hA1) (h2 := hA2) Del) = #(sdel (h1 := hB1) (h2 := hB2) Del) := by
      rw [card_sdel Del hD, card_sdel Del hD, hc]
    obtain ⟨G0, hG0⟩ := hpm _ _ hs
    refine ⟨G0.image (Prod.map eA eB), ?_⟩
    have := isPM_image eA eB iA iB hG0
    rwa [image_rest Del hD, image_rest Del hD] at this

end Link

section Glue
variable {S V : Type} [Fintype S] [Fintype V] {ss st : S → V} {o : V → ℕ}
variable (term : S → Prop) (E : V → V → Finset (S × S))

/-- **gluing**: per-link gadgets give one digon family with slot degrees `≤ 16`, matching
the unused slots of every terminal deletion with equal counts on every link -/
theorem glue16 (ho : Function.Injective o) (hne : ∀ s, ss s ≠ st s)
    (hE : ∀ a b, o a < o b → LinkOK16 (lk ss st a b) (lk ss st b a) term (E a b)) :
    (∀ d ∈ digs o E, st d.1 = ss d.2 ∧ st d.2 = ss d.1) ∧
    (∀ s, (term s → #((digs o E).filter fun d => d.1 = s ∨ d.2 = s) ≤ 15) ∧
      #((digs o E).filter fun d => d.1 = s ∨ d.2 = s) ≤ 16) ∧
    (∀ Del : Finset S, (∀ s ∈ Del, term s) →
      (∀ a b, a ≠ b → #(lk ss st a b ∩ Del) = #(lk ss st b a ∩ Del)) →
      ∃ Mt ⊆ digs o E, ∀ s, #(Mt.filter fun d => d.1 = s ∨ d.2 = s) = if s ∈ Del then 0 else 1) := by
  have hsub : ∀ a b, o a < o b → E a b ⊆ lk ss st a b ×ˢ lk ss st b a := fun a b h => (hE a b h).sub
  have hne' : ∀ s, o (ss s) ≠ o (st s) := fun s h => hne s (ho h)
  refine ⟨?_, fun s => ?_, fun Del hD hc => ?_⟩
  · intro d hd
    simp only [digs, mem_biUnion, mem_filter, mem_univ, true_and] at hd
    obtain ⟨ab, hab, hd⟩ := hd
    have := mem_product.mp (hsub _ _ hab hd)
    simp only [lk, mem_filter, mem_univ, true_and] at this
    exact ⟨this.1.2.trans this.2.1.symm, this.2.2.trans this.1.1.symm⟩
  · rcases lt_or_gt_of_ne (hne' s) with h | h
    · rw [(filter_digs E hsub s).1 h]
      have := (hE _ _ h).degA s
      split_ifs at this with ht
      · exact ⟨fun _ => by omega, by omega⟩
      · exact ⟨fun h' => absurd h' ht, by omega⟩
    · rw [(filter_digs E hsub s).2 h]
      have := (hE _ _ h).degB s
      split_ifs at this with ht
      · exact ⟨fun _ => by omega, by omega⟩
      · exact ⟨fun h' => absurd h' ht, by omega⟩
  · have hG : ∀ a b, o a < o b → ∃ G, IsPM (E a b) (lk ss st a b \ Del) (lk ss st b a \ Del) G :=
      fun a b h => (hE a b h).pm Del hD (hc a b (fun e => by subst e; omega))
    let G : V → V → Finset (S × S) := fun a b => if h : o a < o b then (hG a b h).choose else ∅
    have hGs : ∀ a b (h : o a < o b), IsPM (E a b) (lk ss st a b \ Del) (lk ss st b a \ Del) (G a b) :=
      fun a b h => by simp only [G, dif_pos h]; exact (hG a b h).choose_spec
    have hGsub : ∀ a b, o a < o b → G a b ⊆ lk ss st a b ×ˢ lk ss st b a :=
      fun a b h => (hGs a b h).sub.trans (hsub a b h)
    refine ⟨digs o G, ?_, fun s => ?_⟩
    · intro d hd
      simp only [digs, mem_biUnion, mem_filter, mem_univ, true_and] at hd ⊢
      obtain ⟨ab, hab, hd⟩ := hd
      exact ⟨ab, hab, (hGs _ _ hab).sub hd⟩
    · have hm : s ∈ lk ss st (ss s) (st s) := by simp [lk]
      rcases lt_or_gt_of_ne (hne' s) with h | h
      · rw [(filter_digs G hGsub s).1 h, (hGs _ _ h).left s]
        simp [hm]
      · rw [(filter_digs G hGsub s).2 h, (hGs _ _ h).right s]
        simp [hm]

end Glue

end

end OverfullExplicit.Palette.T4FGlue16
