import OverfullExplicit.Palette.T8

/-!
# T7 with separate vertex and colour budgets

The path oracle `PathP2 S L δD T δZ Wmax` bounds the deleted graph `D` by its maximum degree
`δD` **and** its total size `T` (ordered pairs), and the deleted vertex set by `δZ`.
`t7_path2` is `t7_path` with a two-sided forbidden degree
`Dg2 Fe Fc gV gC`, a total-size bound on `Fe`, a per-colour deficiency `ac`, and separate
bounds `zV`, `zC` on the saturated sets.
-/

namespace OverfullExplicit.Palette

open Finset
open scoped Classical

noncomputable section
namespace T8

namespace Setting
variable {V : Type} [Fintype V] (S : Setting V)

/-- two-sided degree: original plus colour degree `≤ rV` at vertices, `≤ rC` at colours -/
def Dg2 (E : V → V → Prop) (C : V → Fin S.Δ → Prop) (rV rC : ℝ) : Prop :=
  (∀ v, (#(univ.filter fun w => E v w) + #(univ.filter fun c => C v c) : ℝ) ≤ rV) ∧
  ∀ c, (#(univ.filter fun v => C v c) : ℝ) ≤ rC

end Setting

/-- total size (ordered pairs) of a relation -/
def tot {V : Type} [Fintype V] (E : V → V → Prop) : ℕ := #(univ.filter fun p : V × V => E p.1 p.2)

section T7Path2
variable {V : Type} [Fintype V]

/-- the path oracle with a total-size budget: after deleting any
subgraph `D` of maximum degree `≤ δD` and total size `≤ T` and any `Z` with `|Z| ≤ δZ`, any two
admissible vertices outside `Z` are joined by a path of length `L` avoiding `D`, `Z` and any
given `W` with `|W| ≤ Wmax` in its interior. -/
def PathP2 (S : Setting V) (L : ℕ) (δD T δZ : ℝ) (Wmax : ℕ) : Prop :=
  ∀ (D : SimpleGraph V) (Z W : Finset V), (∀ v, (D.degree v : ℝ) ≤ δD) →
  ((tot D.Adj : ℕ) : ℝ) ≤ T → (#Z : ℝ) ≤ δZ → #W ≤ Wmax →
  ∀ u v, u ≠ v → u ∉ Z → v ∉ Z → (S.bip = true → S.side u = true ∧ S.side v = false) →
    ∃ q : ℕ → V, (∀ i < L, S.H.Adj (q i) (q (i + 1))) ∧ q 0 = u ∧ q L = v ∧
      (∀ i j, i ≤ L → j ≤ L → q i = q j → i = j) ∧ (∀ i < L, ¬ D.Adj (q i) (q (i + 1))) ∧
      (∀ i, 0 < i → i < L → q i ∉ W) ∧ ∀ i, 0 < i → i < L → q i ∉ Z

lemma inv_step_path2 (S : Setting V) (ac gV gC zV TF : ℝ) (L K : ℕ)
    (hPath : PathP2 S L gV TF (zV + 2 * (ac + gC)) (K * (L + 2)))
    (hPc : ∀ c, (#(univ.filter fun v => c ∉ S.P v) : ℝ) ≤ ac) (hε : 0 ≤ gV)
    (X : Finset V) (hXK : #X ≤ K) (π : V → V) (col : V → Fin S.Δ) (c0 : Fin S.Δ)
    (hπ : ∀ x ∈ X, π x ∈ X ∧ π x ≠ x ∧ π (π x) = x ∧ col (π x) = col x)
    (First : Finset V) (hFX : First ⊆ X) (hFirst : ∀ x ∈ X, (x ∈ First ↔ π x ∉ First))
    (hside : S.bip = true → ∀ x ∈ First, S.side x = true ∧ S.side (π x) = false)
    (Fe : V → V → Prop) (Fc : V → Fin S.Δ → Prop) (hF : S.Sub Fe Fc) (hFd : S.Dg2 Fe Fc gV gC)
    (hFt : ((tot Fe : ℕ) : ℝ) ≤ TF)
    (Zv : Finset V) (hZv : (#Zv : ℝ) ≤ zV)
    (hc0 : ∀ x ∈ X, c0 ∈ S.P x ∧ ¬ Fc x c0 ∧ col x ≠ c0)
    (F : Finset V) (hFF : F ⊆ First) (y : V) (hy : y ∈ First) (hyF : y ∉ F) (Q : V → ℕ → V)
    (hI : Inv S L F Q col c0 π X Zv Fe Fc) :
    ∃ Q', Inv S L (insert y F) Q' col c0 π X Zv Fe Fc := by
  obtain ⟨hP, hend, hint, hed, hcol⟩ := hI
  have hyX : y ∈ X := hFX hy
  obtain ⟨hπX, hπne, hππ, hπcol⟩ := hπ y hyX
  have hπy : π y ∉ First := (hFirst y hyX).1 hy
  -- the forbidden set
  set U : Finset V := F.biUnion fun x => (range (L + 1)).image (Q x) with hU
  set Bad : Fin S.Δ → Finset V := fun c => univ.filter fun w => c ∉ S.P w ∨ Fc w c with hBad
  set W : Finset V := X ∪ U with hWdef
  set Z : Finset V := ((Zv ∪ Bad (col y) ∪ Bad c0).erase y).erase (π y) with hZdef
  have hFcard : #F ≤ K := (card_le_card (hFF.trans hFX)).trans hXK
  have hUcard : #U ≤ K * (L + 1) := by
    calc #U ≤ ∑ x ∈ F, #((range (L + 1)).image (Q x)) := card_biUnion_le
      _ ≤ ∑ x ∈ F, (L + 1) := sum_le_sum fun x _ => (card_image_le).trans (by simp)
      _ = #F * (L + 1) := by simp
      _ ≤ K * (L + 1) := Nat.mul_le_mul_right _ hFcard
  have hBadcard : ∀ c, (#(Bad c) : ℝ) ≤ ac + gC := by
    intro c
    have h1 : Bad c ⊆ (univ.filter fun w => c ∉ S.P w) ∪ (univ.filter fun w => Fc w c) := by
      intro w hw
      simp only [hBad, mem_filter, mem_univ, true_and, mem_union] at hw ⊢
      exact hw
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    have h3 : (#(Bad c) : ℝ) ≤ #(univ.filter fun w => c ∉ S.P w) + #(univ.filter fun w => Fc w c) := by
      exact_mod_cast h2
    have h4 := hPc c
    have h5 := hFd.2 c
    linarith
  have hWcard : #W ≤ K * (L + 2) := by
    have e1 : #W ≤ #X + #U := card_union_le _ _
    have : K * (L + 2) = K + K * (L + 1) := by ring
    omega
  have hZcard : (#Z : ℝ) ≤ zV + 2 * (ac + gC) := by
    have e1 : #Z ≤ #Zv + #(Bad (col y)) + #(Bad c0) := by
      refine (card_le_card ((erase_subset _ _).trans (erase_subset _ _))).trans ?_
      refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      exact card_union_le _ _
    have e2 : (#Z : ℝ) ≤ #Zv + #(Bad (col y)) + #(Bad c0) := by exact_mod_cast e1
    have h1 := hBadcard (col y)
    have h2 := hBadcard c0
    linarith
  -- the graph of Fe
  let D : SimpleGraph V :=
    { Adj := Fe
      symm := ⟨fun u v h => (hF.1 u v h).2⟩
      loopless := ⟨fun v h => (S.H.loopless.irrefl v) (hF.1 v v h).1⟩ }
  have hDdeg' : ∀ v, (D.degree v : ℝ) ≤ gV := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have := (hFd.1 v)
    have h2 : (#(D.neighborFinset v) : ℝ) ≤ #(univ.filter fun w => Fe v w) := by
      apply Nat.cast_le.2; apply card_le_card; intro w hw; simp [D] at hw ⊢; exact hw
    linarith [(Nat.cast_nonneg _ : (0:ℝ) ≤ #(univ.filter fun c => Fc v c))]
  have hDtot : ((tot D.Adj : ℕ) : ℝ) ≤ TF := hFt
  have hyπ : y ≠ π y := fun h => hπne h.symm
  have hyZ : y ∉ Z := by
    intro h; rw [hZdef, mem_erase, mem_erase] at h; exact h.2.1 rfl
  have hπyZ : π y ∉ Z := by
    intro h; rw [hZdef, mem_erase] at h; exact h.1 rfl
  obtain ⟨q, hq1, hq0, hqL, hqinj, hqD, hqW, hqZ⟩ := hPath D Z W hDdeg' hDtot hZcard hWcard y (π y) hyπ
    hyZ hπyZ (fun hb => ⟨(hside hb y hy).1, (hside hb y hy).2⟩)
  have hqW' : ∀ i, 0 < i → i < L → q i ∉ Zv ∧ q i ∉ X ∧ q i ∉ U ∧ q i ∉ Bad (col y) ∧ q i ∉ Bad c0 := by
    intro i h0 hl
    have hw := hqW i h0 hl
    have hz := hqZ i h0 hl
    have hny : q i ≠ y := fun h => by
      have := hqinj i 0 hl.le (by omega) (h.trans hq0.symm); omega
    have hnπ : q i ≠ π y := fun h => by
      have := hqinj i L hl.le le_rfl (h.trans hqL.symm); omega
    simp only [hWdef, mem_union, not_or] at hw
    simp only [hZdef, mem_erase, mem_union, not_and, not_or] at hz
    have hz' := hz hnπ hny
    exact ⟨hz'.1.1, hw.1, hw.2, hz'.1.2, hz'.2⟩
  have hqbad : ∀ i, 0 < i → i < L → ∀ c, q i ∉ Bad c → c ∈ S.P (q i) ∧ ¬ Fc (q i) c := by
    intro i h0 hl c hc
    simp only [hBad, mem_filter, mem_univ, true_and, not_or, not_not] at hc
    exact hc
  -- the new path avoids the old vertices
  have hnew : ∀ x' ∈ F, ∀ i ≤ L, ∀ k ≤ L, q i ≠ Q x' k := by
    intro x' hx' i hi k hk h
    have hx'First : x' ∈ First := hFF hx'
    have hx'X : x' ∈ X := hFX hx'First
    obtain ⟨hx0, hxL⟩ := hend x' hx'
    have hneq : y ≠ x' := fun h => hyF (h ▸ hx')
    have hπneq : π y ≠ x' := by
      intro h'
      apply hπy; rw [h']; exact hx'First
    by_cases hint0 : 0 < i ∧ i < L
    · apply (hqW' i hint0.1 hint0.2).2.2.1
      simp only [hU, mem_biUnion, mem_image, mem_range]
      exact ⟨x', hx', k, by omega, h.symm⟩
    · have hiend : i = 0 ∨ i = L := by omega
      by_cases hkint : 0 < k ∧ k < L
      · have hnot := (hint x' hx' k hkint.1 hkint.2).2
        rcases hiend with rfl | rfl
        · rw [hq0] at h; exact hnot (h ▸ hyX)
        · rw [hqL] at h; exact hnot (h ▸ hπX)
      · have hkend : k = 0 ∨ k = L := by omega
        rcases hiend with rfl | rfl <;> rcases hkend with rfl | rfl
        · rw [hq0, hx0] at h; exact hneq h
        · rw [hq0, hxL] at h
          apply hπy; rw [h, (hπ x' hx'X).2.2.1]; exact hx'First
        · rw [hqL, hx0] at h; exact hπneq h
        · rw [hqL, hxL] at h
          have := congrArg π h
          rw [hππ, (hπ x' hx'X).2.2.1] at this
          exact hneq this
  refine ⟨fun x i => if x = y then q i else Q x i, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx x' hx' i hi k hk h
      have hx2 := mem_insert.1 hx
      have hx2' := mem_insert.1 hx'
      by_cases hxy : x = y <;> by_cases hxy' : x' = y
      · simp only [hxy, hxy', if_true] at h
        exact ⟨hxy.trans hxy'.symm, hqinj i k hi hk h⟩
      · have hxF' : x' ∈ F := hx2'.resolve_left hxy'
        simp only [hxy, hxy', if_true, if_false] at h
        exact absurd h (hnew x' hxF' i hi k hk)
      · have hxF : x ∈ F := hx2.resolve_left hxy
        simp only [hxy, hxy', if_true, if_false] at h
        exact absurd h.symm (hnew x hxF k hk i hi)
      · have hxF : x ∈ F := hx2.resolve_left hxy
        have hxF' : x' ∈ F := hx2'.resolve_left hxy'
        simp only [hxy, hxy', if_false] at h
        exact hP.inj x hxF x' hxF' i hi k hk h
    · intro x hx i hi
      rcases mem_insert.1 hx with rfl | hx
      · simp only [if_true]; exact hq1 i hi
      · have hne : x ≠ y := fun h => hyF (h ▸ hx)
        simp only [hne, if_false]; exact hP.adj x hx i hi
    · intro x hx i hi
      rcases mem_insert.1 hx with rfl | hx
      · simp only [if_true]
        by_cases h0 : i = 0
        · rw [h0, hq0]; exact (hc0 x hyX).1
        by_cases hl : i = L
        · rw [hl, hqL]; exact (hc0 _ hπX).1
        · exact (hqbad i (by omega) (by omega) c0 (hqW' i (by omega) (by omega)).2.2.2.2).1
      · have hne : x ≠ y := fun h => hyF (h ▸ hx)
        simp only [hne, if_false]; exact hP.pal0 x hx i hi
    · intro x hx i h0 hl
      rcases mem_insert.1 hx with rfl | hx
      · simp only [if_true]
        exact (hqbad i h0 hl _ (hqW' i h0 hl).2.2.2.1).1
      · have hne : x ≠ y := fun h => hyF (h ▸ hx)
        simp only [hne, if_false]; exact hP.palc x hx i h0 hl
    · intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact (hc0 x hyX).2.2
      · exact hP.ne x hx
    · intro hb x hx
      rcases mem_insert.1 hx with rfl | hx
      · simp only [if_true, hq0]; exact (hside hb x hy).1
      · have hne : x ≠ y := fun h => hyF (h ▸ hx)
        simp only [hne, if_false]; exact hP.side0 hb x hx
  · intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · simp only [if_true]; exact ⟨hq0, hqL⟩
    · have hne : x ≠ y := fun h => hyF (h ▸ hx)
      simp only [hne, if_false]; exact hend x hx
  · intro x hx i h0 hl
    rcases mem_insert.1 hx with rfl | hx
    · simp only [if_true]; exact ⟨(hqW' i h0 hl).1, (hqW' i h0 hl).2.1⟩
    · have hne : x ≠ y := fun h => hyF (h ▸ hx)
      simp only [hne, if_false]; exact hint x hx i h0 hl
  · intro x hx i hi
    rcases mem_insert.1 hx with rfl | hx
    · simp only [if_true]; exact hqD i hi
    · have hne : x ≠ y := fun h => hyF (h ▸ hx)
      simp only [hne, if_false]; exact hed x hx i hi
  · intro x hx i h0 hl
    rcases mem_insert.1 hx with rfl | hx
    · simp only [if_true]
      exact ⟨(hqbad i h0 hl c0 (hqW' i h0 hl).2.2.2.2).2, (hqbad i h0 hl _ (hqW' i h0 hl).2.2.2.1).2⟩
    · have hne : x ≠ y := fun h => hyF (h ▸ hx)
      simp only [hne, if_false]; exact hcol x hx i h0 hl

lemma exists_system_path2 (S : Setting V) (ac gV gC zV TF : ℝ) (L K : ℕ)
    (hPath : PathP2 S L gV TF (zV + 2 * (ac + gC)) (K * (L + 2)))
    (hPc : ∀ c, (#(univ.filter fun v => c ∉ S.P v) : ℝ) ≤ ac) (hε : 0 ≤ gV)
    (X : Finset V) (hXK : #X ≤ K) (π : V → V) (col : V → Fin S.Δ) (c0 : Fin S.Δ)
    (hπ : ∀ x ∈ X, π x ∈ X ∧ π x ≠ x ∧ π (π x) = x ∧ col (π x) = col x)
    (First : Finset V) (hFX : First ⊆ X) (hFirst : ∀ x ∈ X, (x ∈ First ↔ π x ∉ First))
    (hside : S.bip = true → ∀ x ∈ First, S.side x = true ∧ S.side (π x) = false)
    (Fe : V → V → Prop) (Fc : V → Fin S.Δ → Prop) (hF : S.Sub Fe Fc) (hFd : S.Dg2 Fe Fc gV gC)
    (hFt : ((tot Fe : ℕ) : ℝ) ≤ TF)
    (Zv : Finset V) (hZv : (#Zv : ℝ) ≤ zV)
    (hc0 : ∀ x ∈ X, c0 ∈ S.P x ∧ ¬ Fc x c0 ∧ col x ≠ c0)
 :
    ∃ Q, Inv S L First Q col c0 π X Zv Fe Fc := by
  have key : ∀ F : Finset V, F ⊆ First → ∃ Q, Inv S L F Q col c0 π X Zv Fe Fc := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨fun x _ => x, ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩, by simp, by simp,
        by simp, by simp⟩
    | insert y F hyF ih =>
      intro hs
      obtain ⟨Q, hQ⟩ := ih ((subset_insert _ _).trans hs)
      exact inv_step_path2 S ac gV gC zV TF L K hPath hPc hε X hXK π col c0 hπ First hFX hFirst hside Fe Fc hF hFd
        hFt Zv hZv hc0 F ((subset_insert _ _).trans hs) y (hs (mem_insert_self _ _)) hyF Q hQ
  exact key First subset_rfl

end T7Path2

end T8
end

end OverfullExplicit.Palette
