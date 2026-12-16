import OverfullExplicit.Palette.T4FGlue16
import OverfullExplicit.Palette.T4FOrac

/-!
# Flow absorber: the gadget oracle with the Hall8 gadget (`μ = 16`)

As `T4FOrac`, with `T4FGlue16`:
* `small_link16`: a non-Hall link has equal sides of size `≤ 15` (X–label `≤ 2`, bucket–label
  `≤ 7`, other `≤ 11`);
* `gad16`: the Hall8 gadget on Hall links (`tcnt ≥ 12`, `≤ 24 tcnt` digons), else complete;
* `digOracle16_dig`: the glued family `dig16 P` has slot multiplicity `≤ 16` and matches the
  unused slots of every routed selection.
The counts (`tcnt`, `HallCase`, `card_lk_*`, `term`, `L`, `ord`) are `T4FOrac`'s.
-/

namespace OverfullExplicit.Palette.T4FOrac16

open Finset OverfullExplicit.Palette.T8 OverfullExplicit.Palette.T4F
  OverfullExplicit.Palette.T4FGlue OverfullExplicit.Palette.T4FGlue16 OverfullExplicit.Palette.T4FOrac
  OverfullExplicit.Palette.HallGadget
open scoped Classical

noncomputable section

variable {X : Type} [Fintype X] {D : X → X → Prop}

section Links
variable {P : FP X D}

lemma small_link16 (hc : ColOK P)
    (hbal : ∀ x, #(univ.filter fun p : DA D => p.1.1 = x) = #(univ.filter fun p : DA D => p.1.2 = x))
    (a b : P.V) (hab : a ≠ b) (hh : ¬ HallCase a b) :
    P.tcnt a b + P.xcnt a b = P.tcnt b a + P.xcnt b a ∧ P.tcnt a b + P.xcnt a b ≤ 15 := by
  -- the symmetric links with permanents
  have symm_case : ∀ t t' x x' : ℕ, t' = t → x = (if 12 ≤ t then t else 0) → x' = (if 12 ≤ t' then t' else 0) →
      ¬ (12 ≤ t ∧ x = t ∧ t' = t ∧ x' = t) → t + x = t' + x' ∧ t + x ≤ 15 := by
    intro t t' x x' h1 h2 h3 h4
    subst h1 h2 h3
    split_ifs at h4 ⊢ with h <;> simp_all <;> omega
  rcases a with x | z | i | j <;> rcases b with y | z' | i' | j'
  · simp [t_XX, xcnt_XX]
  · exact symm_case _ _ _ _ (XB_symm hbal x z').symm (by simp [FP.xcnt]) (by simp [FP.xcnt]) hh
  · have h1 := XL_symm (P := P) x i'
    have h2 := XL_le hc x i'
    simp only [FP.xcnt, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, if_false, ↓reduceIte]; omega
  · simp [t_XD, t_DX, FP.xcnt]
  · exact symm_case _ _ _ _ (XB_symm hbal y z) (by simp [FP.xcnt]) (by simp [FP.xcnt]) hh
  · have hne : z ≠ z' := fun h => hab (by rw [h])
    exact symm_case _ _ _ _ (BB_symm z z').symm (by simp [FP.xcnt, hne]) (by simp [FP.xcnt, Ne.symm hne]) hh
  · have h1 := BL_le hc z i'
    have h2 := LB_le hc z i'
    simp only [FP.xcnt, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, if_false, ↓reduceIte]; omega
  · have h1 := BD_le z j'
    have h2 := DB_le z j'
    simp only [FP.xcnt, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, if_false, ↓reduceIte]; omega
  · have h1 := XL_symm (P := P) y i
    have h2 := XL_le hc y i
    simp only [FP.xcnt, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, if_false, ↓reduceIte]; omega
  · have h1 := BL_le hc z' i
    have h2 := LB_le hc z' i
    simp only [FP.xcnt, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, if_false, ↓reduceIte]; omega
  · simp [t_LL, FP.xcnt]
  · simp [t_LL, FP.xcnt]
  · simp [t_XD, t_DX, FP.xcnt]
  · have h1 := BD_le z' j
    have h2 := DB_le z' j
    simp only [FP.xcnt, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, if_false, ↓reduceIte]; omega
  · simp [t_LL, FP.xcnt]
  · simp [t_LL, FP.xcnt]

end Links

/-! ## The oracle -/
section Oracle
variable {P : FP X D}

/-- the gadget of the link `a → b`: the transported Hall gadget on Hall links, else complete -/
def gad16 (a b : P.V) : Finset (P.U × P.U) :=
  if h : HallCase a b then
    (linkOK16_hall (L a b) (L b a) term (P.tcnt a b) h.1 (card_lk_t a b) (by rw [card_lk_x, h.2.1])
      (by rw [card_lk_t, h.2.2.1]) (by rw [card_lk_x, h.2.2.2])).choose
  else L a b ×ˢ L b a

lemma gad16_hall (a b : P.V) (h : HallCase a b) : LinkOK16 (L a b) (L b a) term (gad16 a b) ∧
    #(gad16 a b) ≤ 24 * P.tcnt a b := by
  unfold gad16
  rw [dif_pos h]
  exact (linkOK16_hall (L a b) (L b a) term (P.tcnt a b) h.1 (card_lk_t a b) (by rw [card_lk_x, h.2.1])
      (by rw [card_lk_t, h.2.2.1]) (by rw [card_lk_x, h.2.2.2])).choose_spec

lemma gad16_small (a b : P.V) (h : ¬ HallCase a b) : gad16 a b = L a b ×ˢ L b a := by
  unfold gad16; rw [dif_neg h]

lemma gad16_ok (hc : ColOK P)
    (hbal : ∀ x, #(univ.filter fun p : DA D => p.1.1 = x) = #(univ.filter fun p : DA D => p.1.2 = x))
    (a b : P.V) (hab : a ≠ b) : LinkOK16 (L a b) (L b a) term (gad16 a b) := by
  by_cases h : HallCase a b
  · exact (gad16_hall a b h).1
  · rw [gad16_small a b h]
    obtain ⟨h1, h2⟩ := small_link16 hc hbal a b hab h
    exact linkOK16_complete _ _ _ (by rw [card_lk, card_lk, h1]) (by rw [card_lk]; exact h2)

/-- the digon family of `sysF` -/
abbrev dig16 (P : FP X D) : Finset (P.U × P.U) := digs ord (gad16 (P := P))

/-- the gadget oracle of `sysF` with its digon family `dig16 P` -/
theorem digOracle16_dig (hirr : ∀ p : DA D, p.1.1 ≠ p.1.2) (hc : ColOK P)
    (hbal : ∀ x, #(univ.filter fun p : DA D => p.1.1 = x) = #(univ.filter fun p : DA D => p.1.2 = x)) :
    ∃ (hDig : ∀ d ∈ dig16 P, P.ut d.1 = P.us d.2 ∧ P.ut d.2 = P.us d.1),
    (∀ s : (P.gsys hirr (dig16 P) hDig).S,
      (if ∃ u, (P.gsys hirr (dig16 P) hDig).name u = s then 1 else 0) +
        #((P.gsys hirr (dig16 P) hDig).Dg.filter fun d => d.1 = s ∨ d.2 = s) ≤ 16) ∧
    (∀ (J : Finset (DA D)) (fr gr : Fin P.r → Finset (Fin 6 × Fin P.H)), RouteOK P J fr gr →
      ∃ Mt ⊆ (P.gsys hirr (dig16 P) hDig).Dg, ∀ s : (P.gsys hirr (dig16 P) hDig).S,
        #(Mt.filter fun d => d.1 = s ∨ d.2 = s) =
          if ∃ u, (P.gsys hirr (dig16 P) hDig).name u = s ∧ P.tsys.usel (P.selF J fr gr) u then 0 else 1) := by
  have hne : ∀ a b : P.V, ord a < ord b → a ≠ b := fun a b h e => by subst e; omega
  obtain ⟨hdg, hdeg, hpm⟩ := glue16 (ss := P.us) (st := P.ut) term gad16 ord_inj (ne_aux P)
    fun a b h => gad16_ok hc hbal a b (hne a b h)
  refine ⟨hdg, fun s => ?_, fun J fr gr hR => ?_⟩
  · have := hdeg s
    split_ifs with h
    · have h1 := this.1 h
      have e : #((P.gsys hirr (dig16 P) hdg).Dg.filter fun d => d.1 = s ∨ d.2 = s) ≤ 15 := by
        refine le_trans (le_of_eq ?_) h1
        congr 1; ext d; simp only [mem_filter]
      omega
    · have h1 := this.2
      have e : #((P.gsys hirr (dig16 P) hdg).Dg.filter fun d => d.1 = s ∨ d.2 = s) ≤ 16 := by
        refine le_trans (le_of_eq ?_) h1
        congr 1; ext d; simp only [mem_filter]
      omega
  have hB := bal_selF hR
  set Del : Finset P.U := (univ.filter fun n : P.Tn => P.tsys.usel (P.selF J fr gr) n).map
    ⟨Sum.inl, Sum.inl_injective⟩ with hDel
  have hmem : ∀ s, s ∈ Del ↔ ∃ u, Sum.inl u = s ∧ P.tsys.usel (P.selF J fr gr) u := by
    intro s
    simp only [hDel, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨u, h1, h2⟩ => ⟨u, h2, h1⟩, fun ⟨u, h1, h2⟩ => ⟨u, h2, h1⟩⟩
  have hcnt : ∀ a b : P.V, #(lk P.us P.ut a b ∩ Del) =
      #(univ.filter fun u : P.Tn => P.tsys.usel (P.selF J fr gr) u ∧ P.tus u = a ∧ P.tut u = b) := by
    intro a b
    have : lk P.us P.ut a b ∩ Del = (univ.filter fun u : P.Tn =>
        P.tsys.usel (P.selF J fr gr) u ∧ P.tus u = a ∧ P.tut u = b).map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext s
      simp only [mem_inter, hmem, lk, mem_filter, mem_univ, true_and, mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨h1, h2⟩, u, rfl, hu⟩; exact ⟨u, ⟨hu, h1, h2⟩, rfl⟩
      · rintro ⟨u, ⟨hu, h1, h2⟩, rfl⟩; exact ⟨⟨h1, h2⟩, u, rfl, hu⟩
    rw [this, card_map]
  obtain ⟨Mt, hMt, hM⟩ := hpm Del (fun s hs => by obtain ⟨u, rfl, -⟩ := (hmem s).mp hs; exact ⟨u, rfl⟩)
    (fun a b hab => by rw [hcnt, hcnt]; convert hB a b hab using 3)
  refine ⟨Mt, hMt, fun s => ?_⟩
  convert hM s using 2
  · ext d; simp only [mem_filter]
  · exact (hmem s).symm

end Oracle

end

end OverfullExplicit.Palette.T4FOrac16
