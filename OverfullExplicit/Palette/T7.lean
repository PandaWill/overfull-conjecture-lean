import OverfullExplicit.Palette.T6

/-!
# Absorber chain, part 4: T7 (the local switch)
-/

namespace OverfullExplicit.Palette

open Finset
open scoped Classical

noncomputable section
namespace T8

section Setting
variable {V : Type} [Fintype V]
/-! ## 7. T7: the local switch -/

section T7
variable {V : Type} [Fintype V]

lemma j_unique (S : Setting V) (Je : V → V → Prop) (Jc : V → Fin S.Δ → Prop) (hB : S.Bal Je Jc)
    (hM : ∀ u v w, Je u v → Je u w → v = w) :
    (∀ v c c', Jc v c → Jc v c' → c = c') ∧ (∀ u v, Je u v → ∃ c, Jc u c) := by
  have h1 := hB.1
  constructor
  · intro v c c' hc hc'
    have hle : #(univ.filter fun w => Je v w) ≤ 1 := by
      rw [Finset.card_le_one]; intro a ha b hb
      simp only [mem_filter, mem_univ, true_and] at ha hb
      exact hM v a b ha hb
    have h2 : #(univ.filter fun c => Jc v c) ≤ 1 := (h1 v) ▸ hle
    rw [Finset.card_le_one] at h2
    exact h2 c (by simpa using hc) c' (by simpa using hc')
  · intro u v h
    have hpos : 0 < #(univ.filter fun w => Je u w) := Finset.card_pos.2 ⟨v, by simpa using h⟩
    rw [h1 u] at hpos
    obtain ⟨c, hc⟩ := Finset.card_pos.1 hpos
    exact ⟨c, by simpa using hc⟩

lemma card_erase2 {α : Type} [DecidableEq α] (X : Finset α) (x y : α) (hx : x ∈ X) (hy : y ∈ X)
    (hxy : x ≠ y) (p : α → Prop) [DecidablePred p] :
    #(((X.erase x).erase y).filter p) + (if p x then 1 else 0) + (if p y then 1 else 0) =
      #(X.filter p) := by
  rw [Finset.filter_erase, Finset.filter_erase]
  by_cases h1 : p x <;> by_cases h2 : p y
  · rw [Finset.card_erase_of_mem (by simp [h2, hy, hxy.symm]),
      Finset.card_erase_of_mem (by simp [h1, hx])]
    have : 0 < #(X.filter p) := Finset.card_pos.2 ⟨x, by simp [h1, hx]⟩
    have : 1 < #(X.filter p) := by
      by_contra hc
      have : #(X.filter p) ≤ 1 := by omega
      rw [Finset.card_le_one] at this
      exact hxy (this x (by simp [h1, hx]) y (by simp [h2, hy]))
    simp [h1, h2]; omega
  · rw [Finset.erase_eq_of_notMem (by simp [h2]), Finset.card_erase_of_mem (by simp [h1, hx])]
    have : 0 < #(X.filter p) := Finset.card_pos.2 ⟨x, by simp [h1, hx]⟩
    simp [h1, h2]; omega
  · rw [Finset.erase_eq_of_notMem (show x ∉ X.filter p by simp [h1])]
    rw [Finset.card_erase_of_mem (by simp [h2, hy])]
    have : 0 < #(X.filter p) := Finset.card_pos.2 ⟨y, by simp [h2, hy]⟩
    simp [h1, h2]; omega
  · rw [Finset.erase_eq_of_notMem (show x ∉ X.filter p by simp [h1]),
      Finset.erase_eq_of_notMem (show y ∉ X.filter p by simp [h2])]
    simp [h1, h2]

lemma exists_pairing (S : Setting V) (col : V → Fin S.Δ) :
    ∀ (n : ℕ) (X : Finset V), #X = n →
    (∀ c, if S.bip = true then #(X.filter fun v => S.side v = true ∧ col v = c) =
        #(X.filter fun v => S.side v = false ∧ col v = c)
      else Even #(X.filter fun v => col v = c)) →
    ∃ π : V → V, ∀ x ∈ X, π x ∈ X ∧ π x ≠ x ∧ π (π x) = x ∧ col (π x) = col x ∧
      (S.bip = true → S.side (π x) ≠ S.side x) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X hn hbal
  by_cases hX : X = ∅
  · exact ⟨id, by simp [hX]⟩
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hX
  have hy : ∃ y ∈ X, y ≠ x ∧ col y = col x ∧ (S.bip = true → S.side y ≠ S.side x) := by
    have hb := hbal (col x)
    by_cases hbip : S.bip = true
    · simp only [hbip, if_true] at hb
      cases hs : S.side x
      · have : 0 < #(X.filter fun v => S.side v = false ∧ col v = col x) :=
          Finset.card_pos.2 ⟨x, by simp [hx, hs]⟩
        rw [← hb] at this
        obtain ⟨y, hy⟩ := Finset.card_pos.1 this
        simp only [mem_filter] at hy
        refine ⟨y, hy.1, ?_, hy.2.2, ?_⟩
        · rintro rfl; simp [hs] at hy
        · intro _; rw [hy.2.1]; simp
      · have : 0 < #(X.filter fun v => S.side v = true ∧ col v = col x) :=
          Finset.card_pos.2 ⟨x, by simp [hx, hs]⟩
        rw [hb] at this
        obtain ⟨y, hy⟩ := Finset.card_pos.1 this
        simp only [mem_filter] at hy
        refine ⟨y, hy.1, ?_, hy.2.2, ?_⟩
        · rintro rfl; simp [hs] at hy
        · intro _; rw [hy.2.1]; simp
    · simp only [hbip, Bool.false_eq_true, if_false] at hb
      have hpos : 0 < #(X.filter fun v => col v = col x) := Finset.card_pos.2 ⟨x, by simp [hx]⟩
      have h2 : 1 < #(X.filter fun v => col v = col x) := by
        obtain ⟨k, hk⟩ := hb
        omega
      obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne h2 x
      simp only [mem_filter] at hy
      exact ⟨y, hy.1, hyx, hy.2, fun h => absurd h hbip⟩
  obtain ⟨y, hyX, hyx, hcy, hsy⟩ := hy
  set X' := (X.erase x).erase y with hX'
  have hcard : #X' + 2 = n := by
    rw [hX', Finset.card_erase_of_mem (by simp [hyx, hyX]), Finset.card_erase_of_mem hx]
    have : 1 < #X := by
      by_contra hc
      have : #X ≤ 1 := by omega
      rw [Finset.card_le_one] at this
      exact hyx (this y hyX x hx)
    omega
  have hbal' : ∀ c, if S.bip = true then #(X'.filter fun v => S.side v = true ∧ col v = c) =
        #(X'.filter fun v => S.side v = false ∧ col v = c)
      else Even #(X'.filter fun v => col v = c) := by
    intro c
    have hb := hbal c
    by_cases hbip : S.bip = true
    · simp only [hbip, if_true] at hb ⊢
      have e1 := card_erase2 X x y hx hyX hyx.symm (fun v => S.side v = true ∧ col v = c)
      have e2 := card_erase2 X x y hx hyX hyx.symm (fun v => S.side v = false ∧ col v = c)
      have hs := hsy hbip
      cases h1 : S.side x <;> cases h2 : S.side y <;> simp_all <;> omega
    · simp only [hbip, Bool.false_eq_true, if_false] at hb ⊢
      have e1 := card_erase2 X x y hx hyX hyx.symm (fun v => col v = c)
      by_cases hc : col x = c
      · have hc2 : col y = c := hcy ▸ hc
        have e1' : #(X'.filter fun v => col v = c) + 2 = #(X.filter fun v => col v = c) := by
          simpa [hc, hc2] using e1
        obtain ⟨k, hk⟩ := hb
        exact ⟨k - 1, by omega⟩
      · have hc2 : ¬ col y = c := by rw [hcy]; exact hc
        have e1' : #(X'.filter fun v => col v = c) = #(X.filter fun v => col v = c) := by
          simpa [hc, hc2] using e1
        rw [e1']; exact hb
  obtain ⟨π', hπ'⟩ := ih #X' (by omega) X' rfl hbal'
  refine ⟨fun z => if z = x then y else if z = y then x else π' z, ?_⟩
  intro z hz
  by_cases hzx : z = x
  · subst hzx
    simp only [if_true, hyx, if_false, ite_true]
    refine ⟨hyX, hyx, by simp [hyx], hcy, hsy⟩
  by_cases hzy : z = y
  · subst hzy
    simp only [hzx, if_false, if_true, ite_true]
    refine ⟨hx, hyx.symm, by simp [hyx], hcy.symm, fun h => (hsy h).symm⟩
  have hz' : z ∈ X' := by simp [hX', hzx, hzy, hz]
  obtain ⟨h1, h2, h3, h4, h5⟩ := hπ' z hz'
  have h1' : π' z ∈ X := by simp [hX'] at h1; exact h1.2.2
  have hnx : π' z ≠ x := by simp [hX'] at h1; exact h1.2.1
  have hny : π' z ≠ y := by simp [hX'] at h1; exact h1.1
  simp only [hzx, hzy, if_false, hnx, hny]
  exact ⟨h1', h2, h3, h4, h5⟩

/-! ### The path gadget -/
section Gadget
variable (S : Setting V) (L : ℕ) (F : Finset V) (Q : V → ℕ → V) (col : V → Fin S.Δ) (c0 : Fin S.Δ)

/-- original edges of the paths `Q x`, `x ∈ F` -/
def PRe (u v : V) : Prop :=
  ∃ x ∈ F, ∃ i < L, (u = Q x i ∧ v = Q x (i + 1)) ∨ (u = Q x (i + 1) ∧ v = Q x i)
/-- colour edges: `c0` at every path vertex, `col x` at interior vertices of the path of `x` -/
def PRc (v : V) (c : Fin S.Δ) : Prop :=
  ∃ x ∈ F, ∃ i ≤ L, v = Q x i ∧ (c = c0 ∨ (0 < i ∧ i < L ∧ c = col x))

structure PSys : Prop where
  inj : ∀ x ∈ F, ∀ y ∈ F, ∀ i ≤ L, ∀ k ≤ L, Q x i = Q y k → x = y ∧ i = k
  adj : ∀ x ∈ F, ∀ i < L, S.H.Adj (Q x i) (Q x (i + 1))
  pal0 : ∀ x ∈ F, ∀ i ≤ L, c0 ∈ S.P (Q x i)
  palc : ∀ x ∈ F, ∀ i, 0 < i → i < L → col x ∈ S.P (Q x i)
  ne : ∀ x ∈ F, col x ≠ c0
  side0 : S.bip = true → ∀ x ∈ F, S.side (Q x 0) = true

variable {S L F Q col c0}

lemma PRe_nbr (hP : PSys S L F Q col c0) {x : V} (hx : x ∈ F) {i : ℕ} (hi : i ≤ L) (w : V) :
    PRe L F Q (Q x i) w ↔ (0 < i ∧ w = Q x (i - 1)) ∨ (i < L ∧ w = Q x (i + 1)) := by
  constructor
  · rintro ⟨y, hy, k, hk, h | h⟩
    · obtain ⟨rfl, rfl⟩ := hP.inj x hx y hy i hi k hk.le h.1
      exact Or.inr ⟨hk, h.2⟩
    · obtain ⟨rfl, h2⟩ := hP.inj x hx y hy i hi (k + 1) hk h.1
      refine Or.inl ⟨by omega, ?_⟩
      rw [h.2]; congr 1; omega
  · rintro (⟨h0, rfl⟩ | ⟨h1, rfl⟩)
    · exact ⟨x, hx, i - 1, by omega, Or.inr ⟨by congr 1; omega, rfl⟩⟩
    · exact ⟨x, hx, i, h1, Or.inl ⟨rfl, rfl⟩⟩

lemma PRe_loc {u v : V} (h : PRe L F Q u v) : ∃ x ∈ F, ∃ i ≤ L, u = Q x i := by
  obtain ⟨x, hx, i, hi, h | h⟩ := h
  · exact ⟨x, hx, i, hi.le, h.1⟩
  · exact ⟨x, hx, i + 1, hi, h.1⟩

lemma PRc_loc {v : V} {c : Fin S.Δ} (h : PRc S L F Q col c0 v c) : ∃ x ∈ F, ∃ i ≤ L, v = Q x i := by
  obtain ⟨x, hx, i, hi, h, _⟩ := h
  exact ⟨x, hx, i, hi, h⟩

lemma PRc_at (hP : PSys S L F Q col c0) {x : V} (hx : x ∈ F) {i : ℕ} (hi : i ≤ L) (c : Fin S.Δ) :
    PRc S L F Q col c0 (Q x i) c ↔ c = c0 ∨ (0 < i ∧ i < L ∧ c = col x) := by
  constructor
  · rintro ⟨y, hy, k, hk, h, hc⟩
    obtain ⟨rfl, rfl⟩ := hP.inj x hx y hy i hi k hk h
    exact hc
  · intro hc; exact ⟨x, hx, i, hi, rfl, hc⟩

lemma PRe_symm {u v : V} (h : PRe L F Q u v) : PRe L F Q v u := by
  obtain ⟨x, hx, i, hi, h | h⟩ := h
  · exact ⟨x, hx, i, hi, Or.inr h.symm⟩
  · exact ⟨x, hx, i, hi, Or.inl h.symm⟩

lemma PR_sub (hP : PSys S L F Q col c0) :
    S.Sub (PRe L F Q) (PRc S L F Q col c0) := by
  constructor
  · intro u v h
    refine ⟨?_, PRe_symm h⟩
    obtain ⟨x, hx, i, hi, h | h⟩ := h
    · rw [h.1, h.2]; exact hP.adj x hx i hi
    · rw [h.1, h.2]; exact (hP.adj x hx i hi).symm
  · intro v c h
    obtain ⟨x, hx, i, hi, rfl, hc | ⟨h0, hL, rfl⟩⟩ := h
    · rw [hc]; exact hP.pal0 x hx i hi
    · exact hP.palc x hx i h0 hL

end Gadget

section Gadget2
variable {S : Setting V} {L : ℕ} {F : Finset V} {Q : V → ℕ → V} {col : V → Fin S.Δ} {c0 : Fin S.Δ}

lemma PR_E_card (hP : PSys S L F Q col c0) (hL : 3 ≤ L) {x : V} (hx : x ∈ F) {i : ℕ} (hi : i ≤ L) :
    #(univ.filter fun w => PRe L F Q (Q x i) w) = (if 0 < i then 1 else 0) + (if i < L then 1 else 0) := by
  by_cases h0 : i = 0
  · subst h0
    have : (univ.filter fun w => PRe L F Q (Q x 0) w) = {Q x 1} := by
      ext w; simp only [mem_filter, mem_univ, true_and, mem_singleton, PRe_nbr hP hx hi]
      constructor
      · rintro (⟨h, _⟩ | ⟨_, h⟩)
        · omega
        · exact h
      · intro h; exact Or.inr ⟨by omega, h⟩
    rw [this]; simp; omega
  by_cases hL' : i = L
  · have : (univ.filter fun w => PRe L F Q (Q x i) w) = {Q x (i - 1)} := by
      ext w; simp only [mem_filter, mem_univ, true_and, mem_singleton, PRe_nbr hP hx hi]
      constructor
      · rintro (⟨_, h⟩ | ⟨h, _⟩)
        · exact h
        · omega
      · intro h; exact Or.inl ⟨by omega, h⟩
    rw [this, Finset.card_singleton]; split_ifs <;> omega
  · have hne : Q x (i - 1) ≠ Q x (i + 1) := by
      intro h
      have := (hP.inj x hx x hx (i - 1) (by omega) (i + 1) (by omega) h).2
      omega
    have : (univ.filter fun w => PRe L F Q (Q x i) w) = {Q x (i - 1), Q x (i + 1)} := by
      ext w; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, PRe_nbr hP hx hi]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩)
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl ⟨by omega, h⟩
        · exact Or.inr ⟨by omega, h⟩
    rw [this, Finset.card_pair hne]; split_ifs <;> omega

lemma PR_C_card (hP : PSys S L F Q col c0) {x : V} (hx : x ∈ F) {i : ℕ} (hi : i ≤ L) :
    #(univ.filter fun c => PRc S L F Q col c0 (Q x i) c) = (if 0 < i ∧ i < L then 2 else 1) := by
  have hne := hP.ne x hx
  by_cases h : 0 < i ∧ i < L
  · have : (univ.filter fun c => PRc S L F Q col c0 (Q x i) c) = {c0, col x} := by
      ext c; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, PRc_at hP hx hi]
      constructor
      · rintro (h1 | ⟨_, _, h1⟩)
        · exact Or.inl h1
        · exact Or.inr h1
      · rintro (h1 | h1)
        · exact Or.inl h1
        · exact Or.inr ⟨h.1, h.2, h1⟩
    rw [this, Finset.card_pair (Ne.symm hne)]; simp [h]
  · have : (univ.filter fun c => PRc S L F Q col c0 (Q x i) c) = {c0} := by
      ext c; simp only [mem_filter, mem_univ, true_and, mem_singleton, PRc_at hP hx hi]
      constructor
      · rintro (h1 | ⟨h1, h2, _⟩)
        · exact h1
        · exact absurd ⟨h1, h2⟩ h
      · intro h1; exact Or.inl h1
    rw [this]; simp [h]

lemma PR_bal_vertex (hP : PSys S L F Q col c0) (hL : 3 ≤ L) (v : V) :
    #(univ.filter fun w => PRe L F Q v w) = #(univ.filter fun c => PRc S L F Q col c0 v c) := by
  by_cases hv : ∃ x ∈ F, ∃ i ≤ L, v = Q x i
  · obtain ⟨x, hx, i, hi, rfl⟩ := hv
    rw [PR_E_card hP hL hx hi, PR_C_card hP hx hi]
    split_ifs <;> omega
  · have h1 : (univ.filter fun w => PRe L F Q v w) = ∅ := by
      ext w; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      intro h; exact hv (PRe_loc h)
    have h2 : (univ.filter fun c => PRc S L F Q col c0 v c) = ∅ := by
      ext w; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      intro h; exact hv (PRc_loc h)
    simp [h1, h2]

lemma PR_deg4 (hP : PSys S L F Q col c0) (hL : 3 ≤ L) (v : V) :
    #(univ.filter fun w => PRe L F Q v w) + #(univ.filter fun c => PRc S L F Q col c0 v c) ≤ 4 := by
  by_cases hv : ∃ x ∈ F, ∃ i ≤ L, v = Q x i
  · obtain ⟨x, hx, i, hi, rfl⟩ := hv
    rw [PR_E_card hP hL hx hi, PR_C_card hP hx hi]
    split_ifs <;> omega
  · have h1 : (univ.filter fun w => PRe L F Q v w) = ∅ := by
      ext w; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      intro h; exact hv (PRe_loc h)
    have h2 : (univ.filter fun c => PRc S L F Q col c0 v c) = ∅ := by
      ext w; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      intro h; exact hv (PRc_loc h)
    rw [h1, h2]; simp

end Gadget2

section Gadget3
variable {S : Setting V} {L : ℕ} {F : Finset V} {Q : V → ℕ → V} {col : V → Fin S.Δ} {c0 : Fin S.Δ}

/-- index set of the path vertices carrying the colour edge `c` -/
def PT (S : Setting V) (L : ℕ) (F : Finset V) (col : V → Fin S.Δ) (c0 c : Fin S.Δ) : Finset (V × ℕ) :=
  (F ×ˢ range (L + 1)).filter fun p => c = c0 ∨ (0 < p.2 ∧ p.2 < L ∧ c = col p.1)

lemma PRc_image (c : Fin S.Δ) :
    (univ.filter fun v => PRc S L F Q col c0 v c) = (PT S L F col c0 c).image (fun p => Q p.1 p.2) := by
  ext v
  simp only [mem_filter, mem_univ, true_and, mem_image, PT, mem_product, mem_range, Prod.exists]
  constructor
  · rintro ⟨x, hx, i, hi, rfl, hc⟩
    exact ⟨x, i, ⟨⟨hx, by omega⟩, hc⟩, rfl⟩
  · rintro ⟨x, i, ⟨⟨hx, hi⟩, hc⟩, rfl⟩
    exact ⟨x, hx, i, by omega, rfl, hc⟩

lemma PT_inj (hP : PSys S L F Q col c0) (c : Fin S.Δ) :
    Set.InjOn (fun p : V × ℕ => Q p.1 p.2) (PT S L F col c0 c : Set (V × ℕ)) := by
  rintro ⟨x, i⟩ hp ⟨y, k⟩ hq h
  simp only [PT, coe_filter, mem_product, mem_range, Set.mem_setOf_eq] at hp hq
  obtain ⟨rfl, rfl⟩ := hP.inj x hp.1.1 y hq.1.1 i (by omega) k (by omega) h
  rfl

lemma side_even (hP : PSys S L F Q col c0) (hb : S.bip = true) {x : V} (hx : x ∈ F) :
    ∀ i, i ≤ L → (S.side (Q x i) = true ↔ Even i) := by
  intro i
  induction i with
  | zero => intro _; simp [hP.side0 hb x hx]
  | succ n ih =>
    intro hn
    have h1 := ih (by omega)
    have h2 := S.bip_adj hb _ _ (hP.adj x hx n (by omega))
    rw [Nat.even_add_one]
    cases hs : S.side (Q x n) <;> cases ht : S.side (Q x (n + 1)) <;> simp_all

lemma PT_sym (hL : Odd L) (c : Fin S.Δ) :
    #((PT S L F col c0 c).filter fun p => Even p.2) = #((PT S L F col c0 c).filter fun p => ¬ Even p.2) := by
  have hL' : L % 2 = 1 := Nat.odd_iff.1 hL
  apply Finset.card_bij (fun p _ => (p.1, L - p.2))
  · rintro ⟨x, i⟩ hp
    simp only [PT, mem_filter, mem_product, mem_range, Nat.even_iff] at hp ⊢
    obtain ⟨⟨⟨hx, hi⟩, hc⟩, he⟩ := hp
    refine ⟨⟨⟨hx, by omega⟩, ?_⟩, ?_⟩
    · rcases hc with hc | ⟨h1, h2, h3⟩
      · exact Or.inl hc
      · exact Or.inr ⟨by omega, by omega, h3⟩
    · omega
  · rintro ⟨x, i⟩ hp ⟨y, k⟩ hq h
    simp only [PT, mem_filter, mem_product, mem_range, Prod.mk.injEq] at hp hq h
    ext
    · exact h.1
    · simp only; omega
  · rintro ⟨x, i⟩ hp
    simp only [PT, mem_filter, mem_product, mem_range, Nat.even_iff] at hp
    obtain ⟨⟨⟨hx, hi⟩, hc⟩, he⟩ := hp
    refine ⟨(x, L - i), ?_, ?_⟩
    · simp only [PT, mem_filter, mem_product, mem_range, Nat.even_iff]
      refine ⟨⟨⟨hx, by omega⟩, ?_⟩, ?_⟩
      · rcases hc with hc | ⟨h1, h2, h3⟩
        · exact Or.inl hc
        · exact Or.inr ⟨by omega, by omega, h3⟩
      · omega
    · ext
      · rfl
      · simp only; omega

lemma PR_bal_colour (hP : PSys S L F Q col c0) (hL : Odd L) (c : Fin S.Δ) :
    if S.bip = true then #(univ.filter fun v => S.side v = true ∧ PRc S L F Q col c0 v c) =
        #(univ.filter fun v => S.side v = false ∧ PRc S L F Q col c0 v c)
    else Even #(univ.filter fun v => PRc S L F Q col c0 v c) := by
  have hmem : ∀ p ∈ PT S L F col c0 c, p.1 ∈ F ∧ p.2 ≤ L := by
    rintro ⟨x, i⟩ hp
    simp only [PT, mem_filter, mem_product, mem_range] at hp
    exact ⟨hp.1.1, by have := hp.1.2; omega⟩
  have hinj := PT_inj hP c
  have hsym := PT_sym (S := S) (F := F) (col := col) (c0 := c0) hL c
  by_cases hb : S.bip = true
  · simp only [hb, if_true]
    have e : ∀ b : Bool, (univ.filter fun v => S.side v = b ∧ PRc S L F Q col c0 v c) =
        ((PT S L F col c0 c).filter fun p => S.side (Q p.1 p.2) = b).image (fun p => Q p.1 p.2) := by
      intro b; ext v
      have hv : PRc S L F Q col c0 v c ↔ ∃ p ∈ PT S L F col c0 c, Q p.1 p.2 = v := by
        have := congrArg (fun A => v ∈ A) (PRc_image (S := S) (L := L) (F := F) (Q := Q) (col := col) (c0 := c0) c)
        simpa using this
      simp only [mem_filter, mem_univ, true_and, mem_image, hv]
      constructor
      · rintro ⟨h1, p, hp, rfl⟩; exact ⟨p, ⟨hp, h1⟩, rfl⟩
      · rintro ⟨p, ⟨hp, h1⟩, rfl⟩; exact ⟨h1, p, hp, rfl⟩
    have hc : ∀ b : Bool, #(univ.filter fun v => S.side v = b ∧ PRc S L F Q col c0 v c) =
        #((PT S L F col c0 c).filter fun p => S.side (Q p.1 p.2) = b) := by
      intro b
      rw [e b, Finset.card_image_of_injOn]
      exact hinj.mono (by intro p hp; exact (mem_filter.1 (Finset.mem_coe.1 hp)).1)
    rw [hc true, hc false]
    have h1 : (PT S L F col c0 c).filter (fun p => S.side (Q p.1 p.2) = true) =
        (PT S L F col c0 c).filter (fun p => Even p.2) := by
      apply Finset.filter_congr
      intro p hp
      exact side_even hP hb (hmem p hp).1 _ (hmem p hp).2
    have h2 : (PT S L F col c0 c).filter (fun p => S.side (Q p.1 p.2) = false) =
        (PT S L F col c0 c).filter (fun p => ¬ Even p.2) := by
      apply Finset.filter_congr
      intro p hp
      have := side_even hP hb (hmem p hp).1 _ (hmem p hp).2
      cases hs : S.side (Q p.1 p.2) <;> simp_all
    rw [h1, h2]; exact hsym
  · simp only [hb, Bool.false_eq_true, if_false]
    rw [PRc_image, Finset.card_image_of_injOn hinj]
    have := Finset.card_filter_add_card_filter_not (s := PT S L F col c0 c) (fun p => Even p.2)
    rw [← this, ← hsym]
    exact ⟨_, rfl⟩

end Gadget3

section Gadget4
variable {S : Setting V} {L : ℕ} {F : Finset V} {Q : V → ℕ → V} {col : V → Fin S.Δ} {c0 : Fin S.Δ}

/-- the edge `uv` is an edge of odd index on some path -/
def oddE (L : ℕ) (F : Finset V) (Q : V → ℕ → V) (u v : V) : Prop :=
  ∃ x ∈ F, ∃ i < L, i % 2 = 1 ∧ ((u = Q x i ∧ v = Q x (i + 1)) ∨ (u = Q x (i + 1) ∧ v = Q x i))

open Classical in
/-- the colour `col x` of the path containing `u` -/
def pcol (S : Setting V) (L : ℕ) (F : Finset V) (Q : V → ℕ → V) (col : V → Fin S.Δ) (c0 : Fin S.Δ)
    (u : V) : Fin S.Δ :=
  if h : ∃ x ∈ F, ∃ i ≤ L, u = Q x i then col h.choose else c0

lemma pcol_Q (hP : PSys S L F Q col c0) {x : V} (hx : x ∈ F) {i : ℕ} (hi : i ≤ L) :
    pcol S L F Q col c0 (Q x i) = col x := by
  have h : ∃ y ∈ F, ∃ k ≤ L, Q x i = Q y k := ⟨x, hx, i, hi, rfl⟩
  unfold pcol
  rw [dif_pos h]
  obtain ⟨hy, k, hk, he⟩ := h.choose_spec
  have := (hP.inj x hx _ hy i hi k hk he).1
  rw [← this]

lemma oddE_symm {u v : V} (h : oddE L F Q u v) : oddE L F Q v u := by
  obtain ⟨x, hx, i, hi, ho, h | h⟩ := h
  · exact ⟨x, hx, i, hi, ho, Or.inr ⟨h.2, h.1⟩⟩
  · exact ⟨x, hx, i, hi, ho, Or.inl ⟨h.2, h.1⟩⟩

lemma oddE_succ (hP : PSys S L F Q col c0) {x : V} (hx : x ∈ F) {i : ℕ} (hi : i < L) :
    oddE L F Q (Q x i) (Q x (i + 1)) ↔ i % 2 = 1 := by
  constructor
  · rintro ⟨y, hy, k, hk, ho, h | h⟩
    · obtain ⟨_, h2⟩ := hP.inj x hx y hy i hi.le k hk.le h.1
      rw [h2]; exact ho
    · have h1 := (hP.inj x hx y hy i hi.le (k + 1) hk h.1).2
      have h2 := (hP.inj x hx y hy (i + 1) hi k hk.le h.2).2
      omega
  · intro h; exact ⟨x, hx, i, hi, h, Or.inl ⟨rfl, rfl⟩⟩

lemma oddE_pred (hP : PSys S L F Q col c0) {x : V} (hx : x ∈ F) {i : ℕ} (hi : i < L) :
    oddE L F Q (Q x (i + 1)) (Q x i) ↔ i % 2 = 1 := by
  constructor
  · intro h; exact (oddE_succ hP hx hi).1 (oddE_symm h)
  · intro h; exact oddE_symm ((oddE_succ hP hx hi).2 h)

/-- colouring of the paths: edges of odd index get `col x`, the others `c0` -/
def fR (S : Setting V) (L : ℕ) (F : Finset V) (Q : V → ℕ → V) (col : V → Fin S.Δ) (c0 : Fin S.Δ)
    (u v : V) : Fin S.Δ := if oddE L F Q u v then pcol S L F Q col c0 u else c0
/-- the swapped colouring -/
def fS (S : Setting V) (L : ℕ) (F : Finset V) (Q : V → ℕ → V) (col : V → Fin S.Δ) (c0 : Fin S.Δ)
    (u v : V) : Fin S.Δ := if oddE L F Q u v then c0 else pcol S L F Q col c0 u

lemma PRe_pcol (hP : PSys S L F Q col c0) {u v : V} (h : PRe L F Q u v) :
    pcol S L F Q col c0 u = pcol S L F Q col c0 v := by
  obtain ⟨x, hx, i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · rw [pcol_Q hP hx hi.le, pcol_Q hP hx hi]
  · rw [pcol_Q hP hx hi.le, pcol_Q hP hx hi]

/-- the colour of the edge between `Q x i` and its neighbours -/
lemma fR_succ (hP : PSys S L F Q col c0) {x : V} (hx : x ∈ F) {i : ℕ} (hi : i < L) :
    fR S L F Q col c0 (Q x i) (Q x (i + 1)) = if i % 2 = 1 then col x else c0 := by
  unfold fR
  rw [pcol_Q hP hx hi.le]
  by_cases h : i % 2 = 1
  · simp [(oddE_succ hP hx hi).2 h, h]
  · simp [(oddE_succ hP hx hi).not.2 h, h]

lemma fR_pred (hP : PSys S L F Q col c0) {x : V} (hx : x ∈ F) {i : ℕ} (hi : i < L) :
    fR S L F Q col c0 (Q x (i + 1)) (Q x i) = if i % 2 = 1 then col x else c0 := by
  unfold fR
  rw [pcol_Q hP hx hi]
  by_cases h : i % 2 = 1
  · simp [(oddE_pred hP hx hi).2 h, h]
  · simp [(oddE_pred hP hx hi).not.2 h, h]

lemma fS_succ (hP : PSys S L F Q col c0) {x : V} (hx : x ∈ F) {i : ℕ} (hi : i < L) :
    fS S L F Q col c0 (Q x i) (Q x (i + 1)) = if i % 2 = 1 then c0 else col x := by
  unfold fS
  rw [pcol_Q hP hx hi.le]
  by_cases h : i % 2 = 1
  · simp [(oddE_succ hP hx hi).2 h, h]
  · simp [(oddE_succ hP hx hi).not.2 h, h]

lemma fS_pred (hP : PSys S L F Q col c0) {x : V} (hx : x ∈ F) {i : ℕ} (hi : i < L) :
    fS S L F Q col c0 (Q x (i + 1)) (Q x i) = if i % 2 = 1 then c0 else col x := by
  unfold fS
  rw [pcol_Q hP hx hi]
  by_cases h : i % 2 = 1
  · simp [(oddE_pred hP hx hi).2 h, h]
  · simp [(oddE_pred hP hx hi).not.2 h, h]

lemma fR_symm (hP : PSys S L F Q col c0) {u v : V} (h : PRe L F Q u v) :
    fR S L F Q col c0 u v = fR S L F Q col c0 v u := by
  unfold fR
  have h1 := PRe_pcol hP h
  by_cases ho : oddE L F Q u v
  · simp [ho, oddE_symm ho, h1]
  · have : ¬ oddE L F Q v u := fun h' => ho (oddE_symm h')
    simp [ho, this]

lemma fS_symm (hP : PSys S L F Q col c0) {u v : V} (h : PRe L F Q u v) :
    fS S L F Q col c0 u v = fS S L F Q col c0 v u := by
  unfold fS
  have h1 := PRe_pcol hP h
  by_cases ho : oddE L F Q u v
  · simp [ho, oddE_symm ho]
  · have : ¬ oddE L F Q v u := fun h' => ho (oddE_symm h')
    simp [ho, this, h1]

/-- two path-neighbours with the same swapped or unswapped colour coincide -/
lemma PRe_proper (hP : PSys S L F Q col c0) (hL : 3 ≤ L) (sw : Bool) {u v w : V}
    (hv : PRe L F Q u v) (hw : PRe L F Q u w)
    (hf : (if sw then fS S L F Q col c0 u v else fR S L F Q col c0 u v) =
      (if sw then fS S L F Q col c0 u w else fR S L F Q col c0 u w)) : v = w := by
  obtain ⟨x, hx, i, hi, rfl⟩ := PRe_loc hv
  have hne := hP.ne x hx
  rw [PRe_nbr hP hx hi] at hv hw
  rcases hv with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> rcases hw with ⟨h2, rfl⟩ | ⟨h2, rfl⟩
  · rfl
  · exfalso
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hf
    cases sw
    · simp only [Bool.false_eq_true, if_false] at hf
      rw [fR_pred hP hx (by omega), fR_succ hP hx h2] at hf
      split_ifs at hf <;> first | omega | exact hne hf | exact hne hf.symm
    · simp only [if_true] at hf
      rw [fS_pred hP hx (by omega), fS_succ hP hx h2] at hf
      split_ifs at hf <;> first | omega | exact hne hf | exact hne hf.symm
  · exfalso
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hf
    cases sw
    · simp only [Bool.false_eq_true, if_false] at hf
      rw [fR_pred hP hx (by omega), fR_succ hP hx h1] at hf
      split_ifs at hf <;> first | omega | exact hne hf | exact hne hf.symm
    · simp only [if_true] at hf
      rw [fS_pred hP hx (by omega), fS_succ hP hx h1] at hf
      split_ifs at hf <;> first | omega | exact hne hf | exact hne hf.symm
  · rfl

end Gadget4

section Gadget5
variable {S : Setting V} {L : ℕ} {F : Finset V} {Q : V → ℕ → V} {col : V → Fin S.Δ} {c0 : Fin S.Δ}

lemma PR_dec (hP : PSys S L F Q col c0) (hL : 3 ≤ L) (hLo : L % 2 = 1) :
    S.Dec (PRe L F Q) (PRc S L F Q col c0) := by
  refine ⟨fR S L F Q col c0, fun u v h => fR_symm hP h,
    fun u v w hv hw hf => PRe_proper hP hL false hv hw (by simpa using hf), ?_⟩
  intro v c
  by_cases hv : ∃ x ∈ F, ∃ i ≤ L, v = Q x i
  · obtain ⟨x, hx, i, hi, rfl⟩ := hv
    rw [PRc_at hP hx hi]
    have hne := hP.ne x hx
    constructor
    · rintro (rfl | ⟨h0, hl, rfl⟩)
      · by_cases ho : i % 2 = 1
        · refine ⟨Q x (i - 1), (PRe_nbr hP hx hi _).2 (Or.inl ⟨by omega, rfl⟩), ?_⟩
          obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          simp only [Nat.add_sub_cancel]
          rw [fR_pred hP hx (by omega)]
          simp only [show ¬ (j % 2 = 1) by omega, if_false]
        · refine ⟨Q x (i + 1), (PRe_nbr hP hx hi _).2 (Or.inr ⟨by omega, rfl⟩), ?_⟩
          rw [fR_succ hP hx (by omega)]
          simp only [ho, if_false]
      · by_cases ho : i % 2 = 1
        · refine ⟨Q x (i + 1), (PRe_nbr hP hx hi _).2 (Or.inr ⟨hl, rfl⟩), ?_⟩
          rw [fR_succ hP hx hl]
          simp only [ho, if_true]
        · refine ⟨Q x (i - 1), (PRe_nbr hP hx hi _).2 (Or.inl ⟨h0, rfl⟩), ?_⟩
          obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          simp only [Nat.add_sub_cancel]
          rw [fR_pred hP hx (by omega)]
          simp only [show (j % 2 = 1) by omega, if_true]
    · rintro ⟨w, hw, rfl⟩
      rw [PRe_nbr hP hx hi] at hw
      rcases hw with ⟨h0, rfl⟩ | ⟨hl, rfl⟩
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        rw [fR_pred hP hx (by omega)]
        by_cases ho : j % 2 = 1
        · rw [if_pos ho]; exact Or.inr ⟨h0, by omega, rfl⟩
        · rw [if_neg ho]; exact Or.inl rfl
      · rw [fR_succ hP hx hl]
        by_cases ho : i % 2 = 1
        · rw [if_pos ho]; exact Or.inr ⟨by omega, hl, rfl⟩
        · rw [if_neg ho]; exact Or.inl rfl
  · have h1 : ¬ ∃ w, PRe L F Q v w ∧ fR S L F Q col c0 v w = c := by
      rintro ⟨w, hw, _⟩; exact hv (PRe_loc hw)
    constructor
    · intro h; exact absurd (PRc_loc h) hv
    · intro h; exact absurd h h1

end Gadget5

section Gadget6
variable {S : Setting V} {L : ℕ} {F : Finset V} {Q : V → ℕ → V} {col : V → Fin S.Δ} {c0 : Fin S.Δ}

structure JData (S : Setting V) (L : ℕ) (F : Finset V) (Q : V → ℕ → V) (col : V → Fin S.Δ)
    (Je : V → V → Prop) (Jc : V → Fin S.Δ → Prop) : Prop where
  c1 : ∀ v c, Jc v c → ∃ x ∈ F, (v = Q x 0 ∨ v = Q x L) ∧ c = col x
  c2 : ∀ x ∈ F, Jc (Q x 0) (col x) ∧ Jc (Q x L) (col x)
  e1 : ∀ u v, Je u v → ∃ c, Jc u c
  e2 : ∀ v c, Jc v c → ∃ w, Je v w
  e3 : ∀ u v w, Je u v → Je u w → v = w
  e4 : ∀ u v, Je u v → Je v u

variable {Je : V → V → Prop} {Jc : V → Fin S.Δ → Prop}

lemma Je_end (hJ : JData S L F Q col Je Jc) {u v : V} (h : Je u v) :
    ∃ x ∈ F, u = Q x 0 ∨ u = Q x L := by
  obtain ⟨c, hc⟩ := hJ.e1 u v h
  obtain ⟨x, hx, h1, _⟩ := hJ.c1 u c hc
  exact ⟨x, hx, h1⟩

lemma fS_end0 (hP : PSys S L F Q col c0) (hL : 3 ≤ L) {x : V} (hx : x ∈ F) :
    fS S L F Q col c0 (Q x 0) (Q x 1) = col x := by
  rw [fS_succ hP hx (by omega)]; simp

lemma fS_endL (hP : PSys S L F Q col c0) (hL : 3 ≤ L) (hLo : L % 2 = 1) {x : V} (hx : x ∈ F) :
    fS S L F Q col c0 (Q x L) (Q x (L - 1)) = col x := by
  have := fS_pred hP hx (i := L - 1) (by omega)
  rw [show L - 1 + 1 = L by omega] at this
  rw [this, if_neg (by omega)]

lemma PRe_notJe (hP : PSys S L F Q col c0) (hJ : JData S L F Q col Je Jc) (hL : 3 ≤ L) {u v : V}
    (h : PRe L F Q u v) : ¬ Je u v := by
  intro hj
  have hj' := hJ.e4 u v hj
  obtain ⟨y, hy, i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · obtain ⟨x, hx, h1⟩ := Je_end hJ hj
    obtain ⟨x', hx', h2⟩ := Je_end hJ hj'
    rcases h1 with h1 | h1
    · have := (hP.inj y hy x hx i hi.le 0 (by omega) h1).2
      subst this
      rcases h2 with h2 | h2
      · have := (hP.inj y hy x' hx' (0 + 1) hi 0 (by omega) h2).2; omega
      · have := (hP.inj y hy x' hx' (0 + 1) hi L le_rfl h2).2; omega
    · have := (hP.inj y hy x hx i hi.le L le_rfl h1).2; omega
  · obtain ⟨x, hx, h1⟩ := Je_end hJ hj
    obtain ⟨x', hx', h2⟩ := Je_end hJ hj'
    rcases h2 with h2 | h2
    · have := (hP.inj y hy x' hx' i hi.le 0 (by omega) h2).2
      subst this
      rcases h1 with h1 | h1
      · have := (hP.inj y hy x hx (0 + 1) hi 0 (by omega) h1).2; omega
      · have := (hP.inj y hy x hx (0 + 1) hi L le_rfl h1).2; omega
    · have := (hP.inj y hy x' hx' i hi.le L le_rfl h2).2; omega

/-- the colouring of `R ∪ J` -/
def fJ (S : Setting V) (L : ℕ) (F : Finset V) (Q : V → ℕ → V) (col : V → Fin S.Δ) (c0 : Fin S.Δ)
    (Je : V → V → Prop) (u v : V) : Fin S.Δ := if Je u v then c0 else fS S L F Q col c0 u v

lemma fJ_succ (hP : PSys S L F Q col c0) (hJ : JData S L F Q col Je Jc) (hL : 3 ≤ L) {x : V}
    (hx : x ∈ F) {i : ℕ} (hi : i < L) :
    fJ S L F Q col c0 Je (Q x i) (Q x (i + 1)) = if i % 2 = 1 then c0 else col x := by
  have hn : ¬ Je (Q x i) (Q x (i + 1)) :=
    PRe_notJe hP hJ hL ⟨x, hx, i, hi, Or.inl ⟨rfl, rfl⟩⟩
  unfold fJ; rw [if_neg hn, fS_succ hP hx hi]

lemma fJ_pred (hP : PSys S L F Q col c0) (hJ : JData S L F Q col Je Jc) (hL : 3 ≤ L) {x : V}
    (hx : x ∈ F) {i : ℕ} (hi : i < L) :
    fJ S L F Q col c0 Je (Q x (i + 1)) (Q x i) = if i % 2 = 1 then c0 else col x := by
  have hn : ¬ Je (Q x (i + 1)) (Q x i) :=
    PRe_notJe hP hJ hL ⟨x, hx, i, hi, Or.inr ⟨rfl, rfl⟩⟩
  unfold fJ; rw [if_neg hn, fS_pred hP hx hi]

lemma PRJ_dec (hP : PSys S L F Q col c0) (hJ : JData S L F Q col Je Jc) (hL : 3 ≤ L) (hLo : L % 2 = 1) :
    S.Dec (fun u v => PRe L F Q u v ∨ Je u v) (fun v c => PRc S L F Q col c0 v c ∨ Jc v c) := by
  have hnJ := fun {u v : V} (h : PRe L F Q u v) => PRe_notJe hP hJ hL h
  refine ⟨fun u v => if Je u v then c0 else fS S L F Q col c0 u v, ?_, ?_, ?_⟩
  · rintro u v (h | h)
    · have h1 := hnJ h
      have h2 := hnJ (PRe_symm h)
      simp only [h1, h2, if_false]
      exact fS_symm hP h
    · simp [h, hJ.e4 u v h]
  · rintro u v w (hv | hv) (hw | hw) hf
    · have h1 := hnJ hv
      have h2 := hnJ hw
      simp only [h1, h2, if_false] at hf
      exact PRe_proper hP hL true hv hw (by simpa using hf)
    · exfalso
      have h1 := hnJ hv
      simp only [h1, hw, if_false, if_true] at hf
      obtain ⟨x, hx, hxe⟩ := Je_end hJ hw
      have hne := hP.ne x hx
      rcases hxe with rfl | rfl
      · rw [PRe_nbr hP hx (by omega)] at hv
        rcases hv with ⟨h0, _⟩ | ⟨_, rfl⟩
        · omega
        · rw [fS_end0 hP hL hx] at hf; exact hne hf
      · rw [PRe_nbr hP hx le_rfl] at hv
        rcases hv with ⟨_, rfl⟩ | ⟨h0, _⟩
        · rw [fS_endL hP hL hLo hx] at hf; exact hne hf
        · omega
    · exfalso
      have h1 := hnJ hw
      simp only [h1, hv, if_false, if_true] at hf
      obtain ⟨x, hx, hxe⟩ := Je_end hJ hv
      have hne := hP.ne x hx
      rcases hxe with rfl | rfl
      · rw [PRe_nbr hP hx (by omega)] at hw
        rcases hw with ⟨h0, _⟩ | ⟨_, rfl⟩
        · omega
        · rw [fS_end0 hP hL hx] at hf; exact hne hf.symm
      · rw [PRe_nbr hP hx le_rfl] at hw
        rcases hw with ⟨_, rfl⟩ | ⟨h0, _⟩
        · rw [fS_endL hP hL hLo hx] at hf; exact hne hf.symm
        · omega
    · exact hJ.e3 u v w hv hw
  · intro v c
    show _ ↔ ∃ w, _ ∧ fJ S L F Q col c0 Je v w = c
    by_cases hv : ∃ x ∈ F, ∃ i ≤ L, v = Q x i
    · obtain ⟨x, hx, i, hi, rfl⟩ := hv
      have hne := hP.ne x hx
      constructor
      · rintro (hc | hc)
        · rw [PRc_at hP hx hi] at hc
          rcases hc with rfl | ⟨h0, hl, rfl⟩
          · by_cases hend : i = 0 ∨ i = L
            · have : Jc (Q x i) (col x) := by
                rcases hend with rfl | rfl
                exacts [(hJ.c2 x hx).1, (hJ.c2 x hx).2]
              obtain ⟨w, hw⟩ := hJ.e2 _ _ this
              exact ⟨w, Or.inr hw, by simp [fJ, hw]⟩
            · push Not at hend
              by_cases ho : i % 2 = 1
              · refine ⟨Q x (i + 1), Or.inl ((PRe_nbr hP hx hi _).2 (Or.inr ⟨by omega, rfl⟩)), ?_⟩
                rw [fJ_succ hP hJ hL hx (by omega), if_pos ho]
              · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
                refine ⟨Q x j, Or.inl ((PRe_nbr hP hx hi _).2 (Or.inl ⟨by omega, by simp⟩)), ?_⟩
                rw [fJ_pred hP hJ hL hx (by omega), if_pos (by omega)]
          · by_cases ho : i % 2 = 1
            · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
              refine ⟨Q x j, Or.inl ((PRe_nbr hP hx hi _).2 (Or.inl ⟨by omega, by simp⟩)), ?_⟩
              rw [fJ_pred hP hJ hL hx (by omega), if_neg (by omega)]
            · refine ⟨Q x (i + 1), Or.inl ((PRe_nbr hP hx hi _).2 (Or.inr ⟨by omega, rfl⟩)), ?_⟩
              rw [fJ_succ hP hJ hL hx (by omega), if_neg ho]
        · obtain ⟨y, hy, hye, rfl⟩ := hJ.c1 _ _ hc
          rcases hye with h | h
          · have := hP.inj x hx y hy i hi 0 (by omega) h
            obtain ⟨rfl, rfl⟩ := this
            refine ⟨Q x 1, Or.inl ((PRe_nbr hP hx hi _).2 (Or.inr ⟨by omega, rfl⟩)), ?_⟩
            rw [fJ_succ hP hJ hL hx (by omega)]; simp
          · have := hP.inj x hx y hy i hi L le_rfl h
            obtain ⟨rfl, rfl⟩ := this
            refine ⟨Q x (i - 1), Or.inl ((PRe_nbr hP hx hi _).2 (Or.inl ⟨by omega, rfl⟩)), ?_⟩
            obtain ⟨j, hj⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
            have e := fJ_pred hP hJ hL hx (i := i - 1) (by omega)
            rw [show i - 1 + 1 = i by omega] at e
            rw [e, if_neg (by omega)]
      · rintro ⟨w, hw | hw, rfl⟩
        · have hn := PRe_notJe hP hJ hL hw
          rw [PRe_nbr hP hx hi] at hw
          rcases hw with ⟨h0, rfl⟩ | ⟨hl, rfl⟩
          · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
            simp only [Nat.add_sub_cancel]
            rw [fJ_pred hP hJ hL hx (by omega)]
            by_cases ho : j % 2 = 1
            · rw [if_pos ho]; left; exact (PRc_at hP hx hi _).2 (Or.inl rfl)
            · rw [if_neg ho]
              by_cases hl : j + 1 < L
              · left; exact (PRc_at hP hx hi _).2 (Or.inr ⟨h0, hl, rfl⟩)
              · right
                have : j + 1 = L := by omega
                rw [this]; exact (hJ.c2 x hx).2
          · rw [fJ_succ hP hJ hL hx hl]
            by_cases ho : i % 2 = 1
            · rw [if_pos ho]; left; exact (PRc_at hP hx hi _).2 (Or.inl rfl)
            · rw [if_neg ho]
              by_cases h0 : 0 < i
              · left; exact (PRc_at hP hx hi _).2 (Or.inr ⟨h0, hl, rfl⟩)
              · right
                have : i = 0 := by omega
                rw [this]; exact (hJ.c2 x hx).1
        · have e : fJ S L F Q col c0 Je (Q x i) w = c0 := by simp [fJ, hw]
          rw [e]; left
          obtain ⟨y, hy, hye⟩ := Je_end hJ hw
          rcases hye with h | h
          · have := hP.inj x hx y hy i hi 0 (by omega) h
            obtain ⟨rfl, rfl⟩ := this
            exact (PRc_at hP hx hi _).2 (Or.inl rfl)
          · have := hP.inj x hx y hy i hi L le_rfl h
            obtain ⟨rfl, rfl⟩ := this
            exact (PRc_at hP hx hi _).2 (Or.inl rfl)
    · constructor
      · rintro (h | h)
        · exact absurd (PRc_loc h) hv
        · obtain ⟨y, hy, hye, _⟩ := hJ.c1 _ _ h
          exact absurd (by rcases hye with h | h
                           exacts [⟨y, hy, 0, by omega, h⟩, ⟨y, hy, L, le_rfl, h⟩]) hv
      · rintro ⟨w, hw | hw, _⟩
        · exact absurd (PRe_loc hw) hv
        · obtain ⟨y, hy, hye⟩ := Je_end hJ hw
          exact absurd (by rcases hye with h | h
                           exacts [⟨y, hy, 0, by omega, h⟩, ⟨y, hy, L, le_rfl, h⟩]) hv

end Gadget6

section System

/-- Invariant of the partial path systems. -/
def Inv (S : Setting V) (L : ℕ) (F : Finset V) (Q : V → ℕ → V) (col : V → Fin S.Δ) (c0 : Fin S.Δ)
    (π : V → V) (X Zv : Finset V) (Fe : V → V → Prop) (Fc : V → Fin S.Δ → Prop) : Prop :=
  PSys S L F Q col c0 ∧ (∀ x ∈ F, Q x 0 = x ∧ Q x L = π x) ∧
  (∀ x ∈ F, ∀ i, 0 < i → i < L → Q x i ∉ Zv ∧ Q x i ∉ X) ∧
  (∀ x ∈ F, ∀ i < L, ¬ Fe (Q x i) (Q x (i + 1))) ∧
  (∀ x ∈ F, ∀ i, 0 < i → i < L → ¬ Fc (Q x i) c0 ∧ ¬ Fc (Q x i) (col x))

end System

section Gadget7
variable {S : Setting V} {L : ℕ} {F : Finset V} {Q : V → ℕ → V} {col : V → Fin S.Δ} {c0 : Fin S.Δ}

lemma PR_colour_deg (c : Fin S.Δ) :
    #(univ.filter fun v => PRc S L F Q col c0 v c) ≤ #F * (L + 1) := by
  rw [PRc_image]
  refine card_image_le.trans ((card_le_card (filter_subset _ _)).trans ?_)
  simp

end Gadget7

end T7

end Setting

section T7Path
variable {V : Type} [Fintype V]

/-! ### D-unit versions

`exists_c0vD`, `inv_step_pathD`, `exists_system_pathD`, `t7_pathD`: the same statements as `exists_c0v`,
`inv_step_path`, `exists_system_path`, `t7_path`, with the degree/size unit `ε·m` replaced by a free
real `ee` (so `ee = ε·D` for the `D²`-unit chains), the J-hypothesis stated on the vertex set
`X = {v | ∃ c, Jc v c}` (`#X ≤ K`; for a piece `K = 10`, see `T8.piece_X_le`), and the conclusion
split into vertex degree `≤ 4` (`PR_deg4`), colour degree `≤ (K/2)(L+1)` and total size
`≤ 2K(L+1)`. -/

end T7Path

end T8
end

end OverfullExplicit.Palette
