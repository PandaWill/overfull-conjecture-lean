import OverfullExplicit.Leaves.RepairADetach

/-!
# Amplified repair: reattaching the home links by Hall

The exceptional vertices are processed one at a time.  The colours on the private leaves of `u`
are matched to the partners `w` of the home link (a colour must be absent at its partner) by
Hall's theorem in the form `δ_L + δ_R ≥ k`: a partner forbids at most `deg w - 1` colours and a
colour forbids at most `|cov c|` partners.
-/

namespace OverfullExplicit.Leaves.RepairA.Det

open Finset Classical
open OverfullExplicit.Leaves.B1.B1
open OverfullExplicit.Leaves.Repair
open OverfullExplicit.Leaves.Repair.RepairD (cnt Good Near CutOdd CutEven deg_eq_ncard
  card_filter_eq_ncard ncard_cov)

noncomputable section

section HallSum

/-- Hall's theorem with `δ_L + δ_R ≥ k` -/
theorem hall_sum {X Y : Type*} [Fintype X] [Fintype Y] (r : X → Y → Prop)
    [∀ x y, Decidable (r x y)] (hcard : Fintype.card X = Fintype.card Y) (a b : ℕ)
    (hab : Fintype.card X ≤ a + b)
    (hX : ∀ x, a ≤ (univ.filter fun y => r x y).card)
    (hY : ∀ y, b ≤ (univ.filter fun x => r x y).card) :
    ∃ σ : X ≃ Y, ∀ x, r x (σ x) := by
  classical
  set s := Fintype.card X with hs
  let t : X → Finset Y := fun x => univ.filter fun y => r x y
  have hall : ∀ S : Finset X, S.card ≤ (S.biUnion t).card := by
    intro S
    by_cases hS : S.card ≤ a
    · rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · simp
      · calc S.card ≤ (t x).card := by have := hX x; simp only [t]; omega
          _ ≤ (S.biUnion t).card := card_le_card (subset_biUnion_of_mem t hx)
    · have : S.biUnion t = univ := by
        apply eq_univ_of_forall
        intro y
        by_contra hy
        have hsub : S ⊆ univ.filter fun x => ¬ r x y := by
          intro x hx
          simp only [mem_filter, mem_univ, true_and]
          intro hxy
          apply hy
          exact mem_biUnion.2 ⟨x, hx, by simp [t, hxy]⟩
        have h1 := card_le_card hsub
        have h2 := card_filter_add_card_filter_not (s := (univ : Finset X)) (fun x => r x y)
        have h3 := hY y
        simp only [card_univ] at h2
        omega
      rw [this]; have := card_le_univ S; simp only [card_univ]; omega
  obtain ⟨f, hinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  have hb : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hcard⟩
  refine ⟨Equiv.ofBijective f hb, fun x => ?_⟩
  have := hf x
  simpa [t] using this

end HallSum

section Reattach

variable {W : Type} [Fintype W] (J : SimpleGraph W) [DecidableRel J.Adj]
  (part : W → Option (Fin 4)) (L : Set (W × W))

/-- the graph with the links of the vertices of `D` reattached -/
def JrL (D : Finset W) : SimpleGraph (WdL L) where
  Adj a b := match a, b with
    | Sum.inl x, Sum.inl y => J.Adj x y ∧ ((x, y) ∉ L ∨ x ∈ D) ∧ ((y, x) ∉ L ∨ y ∈ D)
    | Sum.inl x, Sum.inr e => e.1.1 = x ∧ x ∉ D
    | Sum.inr e, Sum.inl x => e.1.1 = x ∧ x ∉ D
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    intro a b h
    rcases a with x | e <;> rcases b with y | e' <;>
      first | exact ⟨h.1.symm, h.2.2, h.2.1⟩ | exact h⟩
  loopless := ⟨by
    intro a h
    rcases a with x | e
    · exact h.1.ne rfl
    · exact h⟩

variable {J part L}

lemma jr_empty (hL : ∀ e ∈ L, part e.1 = none ∧ J.Adj e.1 e.2 ∧ part e.2 ≠ none) :
    JrL J L ∅ = JdL J L := by
  ext a b
  rcases a with x | e <;> rcases b with y | e'
  · show (J.Adj x y ∧ ((x, y) ∉ L ∨ x ∈ (∅ : Finset W)) ∧ ((y, x) ∉ L ∨ y ∈ (∅ : Finset W))) ↔
      (J.Adj x y ∧ (x, y) ∉ L ∧ (y, x) ∉ L)
    simp
  · show (e'.1.1 = x ∧ x ∉ (∅ : Finset W)) ↔ e'.1.1 = x
    simp
  · show (e.1.1 = y ∧ y ∉ (∅ : Finset W)) ↔ e.1.1 = y
    simp
  · exact Iff.rfl

end Reattach

section Step

variable {W : Type} [Fintype W] {J : SimpleGraph W} [DecidableRel J.Adj]
  {part : W → Option (Fin 4)} {L : Set (W × W)}

/-- the colouring after reattaching the links of `u` with the colours `τ` -/
def reF {Δ : ℕ} (L : Set (W × W)) (f : WdL L → WdL L → Fin Δ) (u : W) (τ : W → Fin Δ) :
    WdL L → WdL L → Fin Δ
  | Sum.inl x, Sum.inl y =>
      if x = u ∧ (u, y) ∈ L then τ y else if y = u ∧ (u, x) ∈ L then τ x else f (Sum.inl x) (Sum.inl y)
  | a, b => f a b

set_option maxHeartbeats 4000000 in
/-- **One reattachment step.** -/
theorem step_re (hL : ∀ e ∈ L, part e.1 = none ∧ J.Adj e.1 e.2 ∧ part e.2 ≠ none)
    (hsame : ∀ e ∈ L, ∀ e' ∈ L, e.1 = e'.1 → part e.2 = part e'.2)
    {Δ : ℕ} {D : Finset W} {u : W} (hu : part u = none) (huD : u ∉ D)
    {f : WdL L → WdL L → Fin Δ} (hf : Col (JrL J L D) f) (K dm : ℕ)
    (hsz : ∀ c, {a | Cov (JrL J L D) f c a}.ncard ≤ K)
    (hdm : ∀ w, (u, w) ∈ L → J.degree w ≤ dm)
    (hk : dm + K ≤ (univ.filter fun w => (u, w) ∈ L).card) :
    ∃ f', Col (JrL J L (insert u D)) f' ∧
      ∀ (q : WdL L → Prop), (∀ e : {e : W × W // e ∈ L}, e.1.1 = u →
          ∀ e' : {e : W × W // e ∈ L}, e'.1.1 = u → (q (Sum.inr e) ↔ q (Sum.inl e'.1.2))) →
        ∀ c, {a | q a ∧ Cov (JrL J L (insert u D)) f' c a}.ncard =
          {a | q a ∧ Cov (JrL J L D) f c a}.ncard := by
  set N := univ.filter fun w => (u, w) ∈ L with hN
  have hmemN : ∀ w, w ∈ N ↔ (u, w) ∈ L := fun w => by simp [hN]
  set G0 := JrL J L D
  set G1 := JrL J L (insert u D)
  -- the leaf of a partner and its colour
  let lf : {w // w ∈ N} → {e : W × W // e ∈ L} := fun w => ⟨(u, w.1), (hmemN w.1).1 w.2⟩
  let col : {w // w ∈ N} → Fin Δ := fun w => f (Sum.inl u) (Sum.inr (lf w))
  have hadjlf : ∀ w, G0.Adj (Sum.inl u) (Sum.inr (lf w)) := fun w => ⟨rfl, huD⟩
  have hcolinj : Function.Injective col := by
    intro w w' h
    have := hf.2 (Sum.inl u) _ _ (hadjlf w) (hadjlf w') h
    have h2 := congrArg (fun a : WdL L => match a with | Sum.inr e => e.1.2 | Sum.inl x => x) this
    exact Subtype.ext h2
  set C := univ.image col with hC
  have hCcard : Fintype.card {w // w ∈ N} = Fintype.card {c // c ∈ C} := by
    rw [Fintype.card_coe, Fintype.card_coe, hC, card_image_of_injective _ hcolinj, card_univ,
      Fintype.card_coe]
  -- Hall
  obtain ⟨σ, hσ⟩ := hall_sum (fun (w : {w // w ∈ N}) (c : {c // c ∈ C}) => ¬ Cov G0 f c.1 (Sum.inl w.1))
    hCcard (N.card - dm) (N.card - K)
    (by rw [Fintype.card_coe]; omega)
    (by
      intro w
      have h1 : (univ.filter fun c : {c // c ∈ C} => Cov G0 f c.1 (Sum.inl w.1)).card ≤ dm := by
        have e1 : (univ.filter fun c : {c // c ∈ C} => Cov G0 f c.1 (Sum.inl w.1)).card ≤
            (univ.filter fun c : Fin Δ => Cov G0 f c (Sum.inl w.1)).card :=
          card_le_card_of_injOn Subtype.val (fun c hc => by simpa using hc)
            (fun a _ b _ h => Subtype.ext h)
        have e2 : (univ.filter fun c : Fin Δ => Cov G0 f c (Sum.inl w.1)).card ≤ J.degree w.1 := by
          rw [card_filter_eq_ncard, ncard_cov G0 hf, deg_eq_ncard, deg_eq_ncard]
          apply Set.ncard_le_ncard_of_injOn (fun a : WdL L => match a with | Sum.inl y => y | Sum.inr e => e.1.1)
          · intro a ha
            rcases a with y | e
            · exact ha.1
            · exfalso
              have h' : e.1.1 = w.1 := ha.1
              have := (hL e.1 e.2).1
              rw [h'] at this
              exact (hL _ ((hmemN w.1).1 w.2)).2.2 this
          · intro a ha b hb hab
            rcases a with y | e <;> rcases b with y' | e'
            · simp only at hab; rw [hab]
            · exfalso; have h' : e'.1.1 = w.1 := hb.1; have := (hL e'.1 e'.2).1; rw [h'] at this
              exact (hL _ ((hmemN w.1).1 w.2)).2.2 this
            · exfalso; have h' : e.1.1 = w.1 := ha.1; have := (hL e.1 e.2).1; rw [h'] at this
              exact (hL _ ((hmemN w.1).1 w.2)).2.2 this
            · exfalso; have h' : e.1.1 = w.1 := ha.1; have := (hL e.1 e.2).1; rw [h'] at this
              exact (hL _ ((hmemN w.1).1 w.2)).2.2 this
        have e3 := hdm w.1 ((hmemN w.1).1 w.2)
        omega
      have h2 := card_filter_add_card_filter_not (s := (univ : Finset {c // c ∈ C}))
        (fun c => Cov G0 f c.1 (Sum.inl w.1))
      have hNC : N.card = C.card := by rw [← Fintype.card_coe, hCcard, Fintype.card_coe]
      rw [card_univ, Fintype.card_coe] at h2
      omega)
    (by
      intro c
      have h1 : (univ.filter fun w : {w // w ∈ N} => Cov G0 f c.1 (Sum.inl w.1)).card ≤ K := by
        refine le_trans ?_ (hsz c.1)
        rw [← card_filter_eq_ncard]
        apply card_le_card_of_injOn (fun w : {w // w ∈ N} => (Sum.inl w.1 : WdL L))
        · intro w hw; simpa using hw
        · intro a _ b _ h; exact Subtype.ext (Sum.inl.inj h)
      have h2 := card_filter_add_card_filter_not (s := (univ : Finset {w // w ∈ N}))
        (fun w => Cov G0 f c.1 (Sum.inl w.1))
      rw [card_univ, Fintype.card_coe] at h2
      omega)
  -- the new colours of the links
  set τ : W → Fin Δ := fun w => if h : w ∈ N then (σ ⟨w, h⟩).1 else f (Sum.inl u) (Sum.inl u)
    with hτ
  have hτN : ∀ w (h : w ∈ N), τ w = (σ ⟨w, h⟩).1 := fun w h => by simp [hτ, h]
  have hτC : ∀ w, w ∈ N → ∃ w', τ w = col w' := by
    intro w h
    have hm : (σ ⟨w, h⟩).1 ∈ univ.image col := (σ ⟨w, h⟩).2
    obtain ⟨w', -, hw'⟩ := mem_image.1 hm
    exact ⟨w', by rw [hτN w h, hw']⟩
  have hτinj : ∀ w w', w ∈ N → w' ∈ N → τ w = τ w' → w = w' := by
    intro w w' h h' he
    rw [hτN w h, hτN w' h'] at he
    have := σ.injective (Subtype.ext he)
    exact congrArg Subtype.val this
  have hτfree : ∀ w (h : w ∈ N), ¬ Cov G0 f (τ w) (Sum.inl w) := by
    intro w h; rw [hτN w h]; exact hσ ⟨w, h⟩
  -- every leaf colour is used
  have hτsurj : ∀ w' : {w // w ∈ N}, ∃ w, ∃ h : w ∈ N, τ w = col w' := by
    intro w'
    obtain ⟨x, hx⟩ := σ.surjective ⟨col w', by rw [hC]; exact mem_image_of_mem _ (mem_univ _)⟩
    exact ⟨x.1, x.2, by rw [hτN x.1 x.2]; simp [hx]⟩
  set f' := reF L f u τ with hf'
  -- facts about the graphs
  have hUL : ∀ y, (y, u) ∉ L := fun y h => (hL _ h).2.2 hu
  have hG1ll : ∀ x y, G1.Adj (Sum.inl x) (Sum.inl y) ↔ J.Adj x y ∧
      ((x, y) ∉ L ∨ x ∈ insert u D) ∧ ((y, x) ∉ L ∨ y ∈ insert u D) := fun _ _ => Iff.rfl
  have hG0ll : ∀ x y, G0.Adj (Sum.inl x) (Sum.inl y) ↔ J.Adj x y ∧
      ((x, y) ∉ L ∨ x ∈ D) ∧ ((y, x) ∉ L ∨ y ∈ D) := fun _ _ => Iff.rfl
  -- old and new adjacency agree away from the pairs `u`–partner
  have hagree : ∀ x y, ¬ (x = u ∧ (u, y) ∈ L) → ¬ (y = u ∧ (u, x) ∈ L) →
      (G1.Adj (Sum.inl x) (Sum.inl y) ↔ G0.Adj (Sum.inl x) (Sum.inl y)) := by
    intro x y h1 h2
    rw [hG1ll, hG0ll]
    constructor
    · rintro ⟨ha, hb, hc⟩
      refine ⟨ha, ?_, ?_⟩
      · rcases hb with hb | hb
        · exact Or.inl hb
        · rcases mem_insert.1 hb with rfl | hb
          · left; intro hxy; exact h1 ⟨rfl, hxy⟩
          · exact Or.inr hb
      · rcases hc with hc | hc
        · exact Or.inl hc
        · rcases mem_insert.1 hc with rfl | hc
          · left; intro hyx; exact h2 ⟨rfl, hyx⟩
          · exact Or.inr hc
    · rintro ⟨ha, hb, hc⟩
      exact ⟨ha, hb.imp_right (fun h => mem_insert_of_mem h), hc.imp_right (fun h => mem_insert_of_mem h)⟩
  have hnewadj : ∀ w, (u, w) ∈ L → G1.Adj (Sum.inl u) (Sum.inl w) := by
    intro w hw
    rw [hG1ll]
    exact ⟨(hL _ hw).2.1, Or.inr (mem_insert_self _ _), Or.inl (hUL w)⟩
  have hf'eq : ∀ x y, ¬ (x = u ∧ (u, y) ∈ L) → ¬ (y = u ∧ (u, x) ∈ L) →
      f' (Sum.inl x) (Sum.inl y) = f (Sum.inl x) (Sum.inl y) := by
    intro x y h1 h2
    show (if x = u ∧ (u, y) ∈ L then τ y else if y = u ∧ (u, x) ∈ L then τ x
      else f (Sum.inl x) (Sum.inl y)) = f (Sum.inl x) (Sum.inl y)
    rw [if_neg h1, if_neg h2]
  have hf'u : ∀ w, (u, w) ∈ L → f' (Sum.inl u) (Sum.inl w) = τ w := by
    intro w hw
    show (if u = u ∧ (u, w) ∈ L then τ w else if w = u ∧ (u, u) ∈ L then τ u
      else f (Sum.inl u) (Sum.inl w)) = τ w
    rw [if_pos ⟨rfl, hw⟩]
  have hf'w : ∀ w, (u, w) ∈ L → f' (Sum.inl w) (Sum.inl u) = τ w := by
    intro w hw
    have hwu : w ≠ u := fun h => (hL _ hw).2.2 (h ▸ hu)
    show (if w = u ∧ (u, u) ∈ L then τ u else if u = u ∧ (u, w) ∈ L then τ w
      else f (Sum.inl w) (Sum.inl u)) = τ w
    rw [if_neg (fun h => hwu h.1), if_pos ⟨rfl, hw⟩]
  have hleafu : ∀ e : {e : W × W // e ∈ L}, e.1.1 = u → ∀ b, ¬ G1.Adj (Sum.inr e) b := by
    intro e he b hb
    rcases b with y | e'
    · exact hb.2 (he ▸ hb.1 ▸ mem_insert_self _ _)
    · exact hb
  -- the leaves `e` of `u` have colour `col` of their partner
  have hcolleaf : ∀ e : {e : W × W // e ∈ L}, e.1.1 = u →
      ∃ w : {w // w ∈ N}, f (Sum.inl u) (Sum.inr e) = col w ∧ lf w = e := by
    intro e he
    refine ⟨⟨e.1.2, (hmemN _).2 (by have := e.2; rw [← he]; exact this)⟩, ?_, ?_⟩
    · simp only [col, lf]
      congr 2
      exact Subtype.ext (Prod.ext he rfl)
    · exact Subtype.ext (Prod.ext he.symm rfl)
  -- classification of the new edges
  have hpartU : ∀ w, (u, w) ∈ L → w ≠ u := fun w hw h => (hL _ hw).2.2 (h ▸ hu)
  have hcase : ∀ a b, G1.Adj a b → (∃ w, (u, w) ∈ L ∧ ((a = Sum.inl u ∧ b = Sum.inl w) ∨
      (a = Sum.inl w ∧ b = Sum.inl u))) ∨ (G0.Adj a b ∧ f' a b = f a b) := by
    intro a b hab
    rcases a with x | e <;> rcases b with y | e'
    · by_cases h1 : x = u ∧ (u, y) ∈ L
      · left; exact ⟨y, h1.2, Or.inl ⟨by rw [h1.1], rfl⟩⟩
      · by_cases h2 : y = u ∧ (u, x) ∈ L
        · left; exact ⟨x, h2.2, Or.inr ⟨rfl, by rw [h2.1]⟩⟩
        · right; exact ⟨(hagree x y h1 h2).1 hab, hf'eq x y h1 h2⟩
    · right
      have h' : e'.1.1 = x ∧ x ∉ insert u D := hab
      exact ⟨⟨h'.1, fun h => h'.2 (mem_insert_of_mem h)⟩, rfl⟩
    · right
      have h' : e.1.1 = y ∧ y ∉ insert u D := hab
      exact ⟨⟨h'.1, fun h => h'.2 (mem_insert_of_mem h)⟩, rfl⟩
    · exact absurd hab id
  -- the old edges that survive
  have hold : ∀ a b, G0.Adj a b → ¬ (∃ e : {e : W × W // e ∈ L}, e.1.1 = u ∧
      ((a = Sum.inl u ∧ b = Sum.inr e) ∨ (a = Sum.inr e ∧ b = Sum.inl u))) →
      G1.Adj a b ∧ f' a b = f a b := by
    intro a b hab hno
    rcases a with x | e <;> rcases b with y | e'
    · have h1 : ¬ (x = u ∧ (u, y) ∈ L) := by
        rintro ⟨rfl, hxy⟩
        rcases ((hG0ll x y).1 hab).2.1 with h | h
        · exact h hxy
        · exact huD h
      have h2 : ¬ (y = u ∧ (u, x) ∈ L) := by
        rintro ⟨rfl, hyx⟩
        rcases ((hG0ll x y).1 hab).2.2 with h | h
        · exact h hyx
        · exact huD h
      exact ⟨(hagree x y h1 h2).2 hab, hf'eq x y h1 h2⟩
    · have h' : e'.1.1 = x ∧ x ∉ D := hab
      have hxu : x ≠ u := by
        rintro rfl; exact hno ⟨e', h'.1, Or.inl ⟨rfl, rfl⟩⟩
      exact ⟨⟨h'.1, fun h => (mem_insert.1 h).elim hxu h'.2⟩, rfl⟩
    · have h' : e.1.1 = y ∧ y ∉ D := hab
      have hyu : y ≠ u := by
        rintro rfl; exact hno ⟨e, h'.1, Or.inr ⟨rfl, rfl⟩⟩
      exact ⟨⟨h'.1, fun h => (mem_insert.1 h).elim hyu h'.2⟩, rfl⟩
    · exact absurd hab id
  -- the colour of a leaf of `u` is a `τ`-colour
  have hleafτ : ∀ e : {e : W × W // e ∈ L}, e.1.1 = u →
      ∃ w, w ∈ N ∧ τ w = f (Sum.inl u) (Sum.inr e) := by
    intro e he
    obtain ⟨w0, hw0, -⟩ := hcolleaf e he
    obtain ⟨w, hw, hτw⟩ := hτsurj w0
    exact ⟨w, hw, by rw [hτw, hw0]⟩
  have hcol' : Col G1 f' := by
    constructor
    · intro a b hab
      rcases hcase a b hab with ⟨w, hw, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨h0, hfe⟩
      · rw [hf'u w hw, hf'w w hw]
      · rw [hf'u w hw, hf'w w hw]
      · rcases hcase b a hab.symm with ⟨w, hw, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨h0', hfe'⟩
        · exact absurd h0 (by
            intro h; rcases ((hG0ll w u).1 h).2.2 with h' | h'
            · exact h' hw
            · exact huD h')
        · exact absurd h0 (by
            intro h; rcases ((hG0ll u w).1 h).2.1 with h' | h'
            · exact h' hw
            · exact huD h')
        · rw [hfe, hfe']; exact hf.1 a b h0
    · intro a b b' hb hb' he
      rcases hcase a b hb with ⟨w, hw, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨h0, hfe⟩ <;>
        rcases hcase _ b' hb' with ⟨w', hw', ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩ | ⟨h0', hfe'⟩
      · rw [hf'u w hw, hf'u w' hw'] at he
        rw [hτinj w w' ((hmemN w).2 hw) ((hmemN w').2 hw') he]
      · exact absurd (Sum.inl.inj h1) (Ne.symm (hpartU w' hw'))
      · -- `τ w` is a leaf colour of `u`
        rw [hf'u w hw, hfe'] at he
        obtain ⟨w0, hw0⟩ := hτC w ((hmemN w).2 hw)
        rw [hw0] at he
        have := hf.2 (Sum.inl u) _ _ (hadjlf w0) h0' he
        rw [← this] at hb'
        exact (hleafu (lf w0) rfl _ hb'.symm).elim
      · exact absurd (Sum.inl.inj h1) (hpartU w hw)
      · rfl
      · rw [hf'w w hw, hfe'] at he
        exact (hτfree w ((hmemN w).2 hw) ⟨b', h0', he.symm⟩).elim
      · subst h1
        rw [hfe, hf'u w' hw'] at he
        obtain ⟨w0, hw0⟩ := hτC w' ((hmemN w').2 hw')
        rw [hw0] at he
        have := hf.2 (Sum.inl u) _ _ h0 (hadjlf w0) he
        rw [this] at hb
        exact (hleafu (lf w0) rfl _ hb.symm).elim
      · subst h1
        rw [hfe, hf'w w' hw'] at he
        exact (hτfree w' ((hmemN w').2 hw') ⟨b, h0, he⟩).elim
      · rw [hfe, hfe'] at he
        exact hf.2 a b b' h0 h0' he
  refine ⟨f', hcol', ?_⟩
  -- the counts
  intro q hq c
  -- the new position of a leaf of `u`
  let pos : {e : W × W // e ∈ L} → W := fun e =>
    if h : e.1.1 = u then (hleafτ e h).choose else e.1.2
  have hpos : ∀ e (h : e.1.1 = u), pos e ∈ N ∧ τ (pos e) = f (Sum.inl u) (Sum.inr e) := by
    intro e h
    simp only [pos, dif_pos h]
    exact (hleafτ e h).choose_spec
  let ψ : WdL L → WdL L := fun a => match a with
    | Sum.inr e => if e.1.1 = u then Sum.inl (pos e) else Sum.inr e
    | Sum.inl x => Sum.inl x
  have hψleaf : ∀ e : {e : W × W // e ∈ L}, e.1.1 = u → ψ (Sum.inr e) = Sum.inl (pos e) := by
    intro e h; simp only [ψ, if_pos h]
  have hψother : ∀ a, (∀ e : {e : W × W // e ∈ L}, e.1.1 = u → a ≠ Sum.inr e) → ψ a = a := by
    intro a ha
    rcases a with x | e
    · rfl
    · simp only [ψ]; rw [if_neg (fun h => ha e h rfl)]
  have hqpos : ∀ e : {e : W × W // e ∈ L}, e.1.1 = u → (q (Sum.inr e) ↔ q (Sum.inl (pos e))) := by
    intro e he
    have hm := (hpos e he).1
    have := hq e he ⟨(u, pos e), (hmemN _).1 hm⟩ rfl
    exact this
  symm
  apply Set.ncard_congr (fun a _ => ψ a)
  · rintro a ⟨hqa, b, hab, hfab⟩
    by_cases hal : ∃ e : {e : W × W // e ∈ L}, e.1.1 = u ∧ a = Sum.inr e
    · obtain ⟨e, he, rfl⟩ := hal
      rw [hψleaf e he]
      refine ⟨(hqpos e he).1 hqa, Sum.inl u, ?_, ?_⟩
      · exact (hnewadj _ ((hmemN _).1 (hpos e he).1)).symm
      · rw [hf'w _ ((hmemN _).1 (hpos e he).1), (hpos e he).2]
        rcases b with y | e'
        · have h' : e.1.1 = y ∧ y ∉ D := hab
          have hy : y = u := h'.1.symm.trans he
          subst hy
          rw [hf.1 _ _ hab] at hfab
          exact hfab
        · exact absurd hab id
    · push Not at hal
      rw [hψother a (fun e he h => hal e he h)]
      refine ⟨hqa, ?_⟩
      by_cases hleafpair : ∃ e : {e : W × W // e ∈ L}, e.1.1 = u ∧
          ((a = Sum.inl u ∧ b = Sum.inr e) ∨ (a = Sum.inr e ∧ b = Sum.inl u))
      · obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, -⟩⟩ := hleafpair
        · obtain ⟨w, hw, hτw⟩ := hleafτ e he
          exact ⟨Sum.inl w, hnewadj w ((hmemN w).1 hw), by rw [hf'u w ((hmemN w).1 hw), hτw, hfab]⟩
        · exact absurd rfl (hal e he)
      · obtain ⟨h1, h2⟩ := hold a b hab hleafpair
        exact ⟨b, h1, by rw [h2, hfab]⟩
  · rintro a a' ⟨-, ha⟩ ⟨-, ha'⟩ heq
    by_cases hal : ∃ e : {e : W × W // e ∈ L}, e.1.1 = u ∧ a = Sum.inr e
    · obtain ⟨e, he, rfl⟩ := hal
      by_cases hal' : ∃ e : {e : W × W // e ∈ L}, e.1.1 = u ∧ a' = Sum.inr e
      · obtain ⟨e', he', rfl⟩ := hal'
        simp only [hψleaf e he, hψleaf e' he'] at heq
        have h1 := (hpos e he).2
        have h2 := (hpos e' he').2
        rw [Sum.inl.inj heq] at h1
        have := hf.2 (Sum.inl u) (Sum.inr e) (Sum.inr e') (show G0.Adj (Sum.inl u) (Sum.inr e) from
          ⟨he, huD⟩) (show G0.Adj (Sum.inl u) (Sum.inr e') from ⟨he', huD⟩) (h1.symm.trans h2)
        exact this
      · push Not at hal'
        rw [hψleaf e he, hψother a' (fun e he h => hal' e he h)] at heq
        exfalso
        rw [← heq] at ha'
        obtain ⟨b, hb, hfb⟩ := ha'
        obtain ⟨b0, hb0, hfb0⟩ := ha
        have hc : c = f (Sum.inl u) (Sum.inr e) := by
          rcases b0 with y | e'
          · have h' : e.1.1 = y ∧ y ∉ D := hb0
            rw [← hfb0, hf.1 _ _ hb0]
            congr 1; rw [← h'.1, he]
          · exact absurd hb0 id
        exact hτfree _ (hpos e he).1 ⟨b, hb, by rw [(hpos e he).2, ← hc, hfb]⟩
    · push Not at hal
      rw [hψother a (fun e he h => hal e he h)] at heq
      by_cases hal' : ∃ e : {e : W × W // e ∈ L}, e.1.1 = u ∧ a' = Sum.inr e
      · obtain ⟨e', he', rfl⟩ := hal'
        rw [hψleaf e' he'] at heq
        exfalso
        rw [heq] at ha
        obtain ⟨b, hb, hfb⟩ := ha
        obtain ⟨b0, hb0, hfb0⟩ := ha'
        have hc : c = f (Sum.inl u) (Sum.inr e') := by
          rcases b0 with y | e''
          · have h' : e'.1.1 = y ∧ y ∉ D := hb0
            rw [← hfb0, hf.1 _ _ hb0]
            congr 1; rw [← h'.1, he']
          · exact absurd hb0 id
        exact hτfree _ (hpos e' he').1 ⟨b, hb, by rw [(hpos e' he').2, ← hc, hfb]⟩
      · push Not at hal'
        rw [hψother a' (fun e he h => hal' e he h)] at heq
        exact heq
  · rintro a' ⟨hqa', b', hab', hfab'⟩
    rcases hcase a' b' hab' with ⟨w, hw, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨h0, hfe⟩
    · -- `u` itself: covered by the leaf colour
      refine ⟨Sum.inl u, ⟨hqa', ?_⟩, rfl⟩
      rw [hf'u w hw] at hfab'
      obtain ⟨w0, hw0⟩ := hτC w ((hmemN w).2 hw)
      exact ⟨Sum.inr (lf w0), hadjlf w0, by rw [← hfab', hw0]⟩
    · -- a partner: the preimage is the leaf carrying `τ w`
      rw [hf'w w hw] at hfab'
      obtain ⟨w0, hw0⟩ := hτC w ((hmemN w).2 hw)
      have hl0 : (lf w0).1.1 = u := rfl
      refine ⟨Sum.inr (lf w0), ⟨?_, ⟨Sum.inl u, (hadjlf w0).symm, ?_⟩⟩, ?_⟩
      · have := hpos (lf w0) hl0
        have hpe : pos (lf w0) = w := hτinj _ _ this.1 ((hmemN w).2 hw) (by rw [this.2, hw0])
        rw [hqpos (lf w0) hl0, hpe]; exact hqa'
      · rw [← hf.1 _ _ (hadjlf w0)]; rw [← hfab', hw0]
      · rw [hψleaf _ hl0]
        have := hpos (lf w0) hl0
        rw [hτinj _ _ this.1 ((hmemN w).2 hw) (by rw [this.2, hw0])]
    · have hnl : ∀ e : {e : W × W // e ∈ L}, e.1.1 = u → a' ≠ Sum.inr e := by
        intro e he h; rw [h] at hab'; exact hleafu e he _ hab'
      refine ⟨a', ⟨hqa', b', h0, by rw [← hfe]; exact hfab'⟩, hψother a' hnl⟩

end Step

section Lift

variable {W : Type} [Fintype W] {J : SimpleGraph W} [DecidableRel J.Adj]
  {part : W → Option (Fin 4)} {L : Set (W × W)}

/-- **Reattaching all home links.** -/
theorem reattach_all (hL : ∀ e ∈ L, part e.1 = none ∧ J.Adj e.1 e.2 ∧ part e.2 ≠ none)
    (hsame : ∀ e ∈ L, ∀ e' ∈ L, e.1 = e'.1 → part e.2 = part e'.2)
    {Δ : ℕ} {g : WdL L → WdL L → Fin Δ} (hg : Col (JdL J L) g) (K dm : ℕ)
    (hsz : ∀ c, {a | Cov (JdL J L) g c a}.ncard ≤ K)
    (hdm : ∀ w, part w ≠ none → J.degree w ≤ dm)
    (hk : ∀ u, part u = none → dm + K ≤ (univ.filter fun w => (u, w) ∈ L).card) :
    ∃ f : W → W → Fin Δ, Col J f ∧ ∀ c i, cnt J f c (fun v => part v = some i) =
      cnt (JdL J L) g c (fun a => partdL part L a = some i) := by
  have hind : ∀ T : Finset W, (∀ u ∈ T, part u = none) →
      ∃ f', Col (JrL J L T) f' ∧ (∀ c, {a | Cov (JrL J L T) f' c a}.ncard =
        {a | Cov (JdL J L) g c a}.ncard) ∧
        ∀ c i, {a | partdL part L a = some i ∧ Cov (JrL J L T) f' c a}.ncard =
          {a | partdL part L a = some i ∧ Cov (JdL J L) g c a}.ncard := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      rw [jr_empty hL]
      exact ⟨g, hg, fun _ => rfl, fun _ _ => rfl⟩
    | insert u T hu ih =>
      intro hT
      obtain ⟨f', hf', hc', hp'⟩ := ih (fun v hv => hT v (mem_insert_of_mem hv))
      have hU := hT u (mem_insert_self _ _)
      obtain ⟨f'', hf'', hcnt⟩ := step_re hL hsame hU hu hf' K dm
        (fun c => by rw [hc' c]; exact hsz c) (fun w hw => hdm w (hL _ hw).2.2) (hk u hU)
      refine ⟨f'', hf'', fun c => ?_, fun c i => ?_⟩
      · have := hcnt (fun _ => True) (fun _ _ _ _ => Iff.rfl) c
        simp only [true_and] at this
        rw [this, hc' c]
      · have := hcnt (fun a => partdL part L a = some i)
          (fun e he e' he' => by
            show part e.1.2 = some i ↔ part e'.1.2 = some i
            rw [hsame _ e.2 _ e'.2 (by rw [he, he'])]) c
        rw [this, hp' c i]
  obtain ⟨f', hf', -, hp'⟩ := hind (univ.filter fun u => part u = none) (fun u hu => by simpa using hu)
  set T := univ.filter fun u => part u = none
  have hadj : ∀ x y, (JrL J L T).Adj (Sum.inl x) (Sum.inl y) ↔ J.Adj x y := by
    intro x y
    show (J.Adj x y ∧ ((x, y) ∉ L ∨ x ∈ T) ∧ ((y, x) ∉ L ∨ y ∈ T)) ↔ J.Adj x y
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, ?_, ?_⟩
      · by_cases hxy : (x, y) ∈ L
        · right; simpa [T] using (hL _ hxy).1
        · left; exact hxy
      · by_cases hyx : (y, x) ∈ L
        · right; simpa [T] using (hL _ hyx).1
        · left; exact hyx
  have hnoleaf : ∀ x (e : {e : W × W // e ∈ L}), ¬ (JrL J L T).Adj (Sum.inl x) (Sum.inr e) := by
    intro x e h
    have h' : e.1.1 = x ∧ x ∉ T := h
    apply h'.2
    have := (hL e.1 e.2).1
    rw [h'.1] at this
    simpa [T] using this
  have hcov : ∀ c x, Cov J (fun x y => f' (Sum.inl x) (Sum.inl y)) c x ↔
      Cov (JrL J L T) f' c (Sum.inl x) := by
    intro c x
    constructor
    · rintro ⟨y, hy, hc⟩; exact ⟨Sum.inl y, (hadj x y).2 hy, hc⟩
    · rintro ⟨b, hb, hc⟩
      rcases b with y | e
      · exact ⟨y, (hadj x y).1 hb, hc⟩
      · exact absurd hb (hnoleaf x e)
  refine ⟨fun x y => f' (Sum.inl x) (Sum.inl y), ⟨fun v w h => hf'.1 _ _ ((hadj v w).2 h),
    fun v w w' h h' he => Sum.inl.inj (hf'.2 _ _ _ ((hadj v w).2 h) ((hadj v w').2 h') he)⟩,
    fun c i => ?_⟩
  rw [cnt, cnt, ← hp' c i]
  have : {a | partdL part L a = some i ∧ Cov (JrL J L T) f' c a} =
      Sum.inl '' {v | part v = some i ∧ Cov J (fun x y => f' (Sum.inl x) (Sum.inl y)) c v} := by
    ext a
    rcases a with x | e
    · simp only [Set.mem_setOf_eq, Set.mem_image, Sum.inl.injEq, exists_eq_right]
      rw [hcov]; rfl
    · simp only [Set.mem_setOf_eq, Set.mem_image]
      constructor
      · rintro ⟨-, b, hb, -⟩
        rcases b with y | e'
        · exact absurd hb.symm (hnoleaf y e)
        · exact absurd hb id
      · rintro ⟨_, _, h⟩; exact absurd h (by simp)
  rw [this, Set.ncard_image_of_injective _ Sum.inl_injective]

end Lift

end

end OverfullExplicit.Leaves.RepairA.Det
