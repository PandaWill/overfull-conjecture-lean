import OverfullExplicit.Palette.T7A

/-!
# T7 with exact costs

`t7_pathP` is `t7_path2` with
* the spare-colour condition (C0) in place of `K + K·av + zC + K·gV < Δ`: with
  `X` the vertices carrying a colour of `J`,
  `#X + Σ_{x ∈ X} (#{c ∉ P x} + #{c | Fc x c}) + #Zc < Δ` (`exists_c0P`);
* the exact costs of the path system `R` as output (`T7OutP`): degree `≤ 2` on `X` (each `x ∈ X`
  is one endpoint of one path), `≤ 4` elsewhere, `0` on `Zv ∖ X`; colour degree
  `≤ (L-1)/2 · cdeg J c`, plus `(L+1)·K/2` for the spare colour `c0 ∉ Zc`; size
  `tot Re ≤ L·#X`, `#Rc ≤ L·#X`.
-/

namespace OverfullExplicit.Palette

open Finset
open scoped Classical

noncomputable section
namespace T8
namespace E4

variable {V : Type} [Fintype V]

/-- the vertices carrying a colour edge of `J` -/
def Xof (S : Setting V) (Jc : V → Fin S.Δ → Prop) : Finset V := univ.filter fun v => ∃ c, Jc v c

/-- the conclusion of T7 with exact costs -/
def T7OutP (S : Setting V) (L K : ℕ) (Je : V → V → Prop) (Jc : V → Fin S.Δ → Prop)
    (Fe : V → V → Prop) (Fc : V → Fin S.Δ → Prop) (Zv : Finset V) (Zc : Finset (Fin S.Δ))
    (Re : V → V → Prop) (Rc : V → Fin S.Δ → Prop) : Prop :=
  S.Sub Re Rc ∧ S.Bal Re Rc ∧
    (∀ u v, Re u v → ¬ Je u v ∧ ¬ Fe u v) ∧ (∀ v c, Rc v c → ¬ Jc v c ∧ ¬ Fc v c) ∧
    (∀ v, (∃ c, Jc v c) → deg8 S Re Rc v ≤ 2) ∧
    (∀ v, deg8 S Re Rc v ≤ 4) ∧
    (∀ v ∈ Zv, (∀ c, ¬ Jc v c) → deg8 S Re Rc v = 0) ∧
    (∀ c, (cdeg8 S Rc c : ℝ) ≤ ((L : ℝ) - 1) / 2 * cdeg8 S Jc c +
      (if c ∈ Zc then 0 else ((L : ℝ) + 1) * ((K : ℝ) / 2))) ∧
    tot Re ≤ L * #(Xof S Jc) ∧ #(univ.filter fun p : V × Fin S.Δ => Rc p.1 p.2) ≤ L * #(Xof S Jc) ∧
    S.Dec Re Rc ∧ S.Dec (fun u v => Re u v ∨ Je u v) (fun v c => Rc v c ∨ Jc v c)

/-- the spare colour under the per-vertex condition (C0) -/
lemma exists_c0P (S : Setting V) (X : Finset V) (col : V → Fin S.Δ) (Fc : V → Fin S.Δ → Prop)
    (Zc : Finset (Fin S.Δ))
    (hnum : (#X : ℝ) + ∑ x ∈ X, ((#(univ.filter fun c => c ∉ S.P x) : ℝ) +
      #(univ.filter fun c => Fc x c)) + #Zc < S.Δ) :
    ∃ c0 : Fin S.Δ, (∀ x ∈ X, col x ≠ c0) ∧ (∀ x ∈ X, c0 ∈ S.P x) ∧ c0 ∉ Zc ∧ ∀ x ∈ X, ¬ Fc x c0 := by
  set Bad : Finset (Fin S.Δ) := X.image col ∪
    X.biUnion (fun x => (univ.filter fun c => c ∉ S.P x) ∪ (univ.filter fun c => Fc x c)) ∪ Zc with hBad
  have h1 : #(X.biUnion (fun x => (univ.filter fun c => c ∉ S.P x) ∪ (univ.filter fun c => Fc x c))) ≤
      ∑ x ∈ X, (#(univ.filter fun c => c ∉ S.P x) + #(univ.filter fun c => Fc x c)) :=
    card_biUnion_le.trans (sum_le_sum fun x _ => card_union_le _ _)
  have h2 : #Bad ≤ #X + ∑ x ∈ X, (#(univ.filter fun c => c ∉ S.P x) + #(univ.filter fun c => Fc x c)) +
      #Zc := by
    refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    exact (card_union_le _ _).trans (Nat.add_le_add card_image_le h1)
  have hcard : (#Bad : ℝ) < S.Δ := by
    have : (#Bad : ℝ) ≤ #X + ∑ x ∈ X, ((#(univ.filter fun c => c ∉ S.P x) : ℝ) +
        #(univ.filter fun c => Fc x c)) + #Zc := by exact_mod_cast h2
    linarith
  have hlt : #Bad < #(univ : Finset (Fin S.Δ)) := by
    simp only [card_univ, Fintype.card_fin]; exact_mod_cast hcard
  obtain ⟨c0, -, hc0⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [hBad, mem_union, mem_image, mem_biUnion, mem_filter, mem_univ, true_and, not_or,
    not_exists, not_and, not_not] at hc0
  obtain ⟨⟨hc1, hc2⟩, hc3⟩ := hc0
  exact ⟨c0, fun x hx h => hc1 x hx h, fun x hx => (hc2 x hx).1, hc3, fun x hx => (hc2 x hx).2⟩

section Gadget
variable {S : Setting V} {L : ℕ} {F : Finset V} {Q : V → ℕ → V} {col : V → Fin S.Δ} {c0 : Fin S.Δ}

/-- the exact size of the original part: `2 L #F` ordered pairs -/
lemma PRe_size :
    #(univ.filter fun p : V × V => PRe L F Q p.1 p.2) ≤ 2 * L * #F := by
  have h1 : (univ.filter fun p : V × V => PRe L F Q p.1 p.2) ⊆
      ((F ×ˢ range L) ×ˢ (univ : Finset Bool)).image
        (fun t : (V × ℕ) × Bool => if t.2 then (Q t.1.1 t.1.2, Q t.1.1 (t.1.2 + 1))
          else (Q t.1.1 (t.1.2 + 1), Q t.1.1 t.1.2)) := by
    rintro ⟨u, v⟩ hp
    simp only [mem_filter, mem_univ, true_and] at hp
    obtain ⟨x, hx, i, hi, h | h⟩ := hp
    · simp only [mem_image, mem_product, mem_range, mem_univ, and_true, Prod.exists]
      exact ⟨x, i, true, ⟨hx, hi⟩, by simp [h.1, h.2]⟩
    · simp only [mem_image, mem_product, mem_range, mem_univ, and_true, Prod.exists]
      exact ⟨x, i, false, ⟨hx, hi⟩, by simp [h.1, h.2]⟩
  have c1 := (card_le_card h1).trans card_image_le
  simp only [card_product, card_range, card_univ, Fintype.card_bool] at c1
  calc _ ≤ #F * L * 2 := c1
    _ = 2 * L * #F := by ring

/-- the exact size of the colour part: `(L+1) #F + (L-1) #F = 2 L #F` -/
lemma PRc_size (hL : 1 ≤ L) :
    #(univ.filter fun p : V × Fin S.Δ => PRc S L F Q col c0 p.1 p.2) ≤ 2 * L * #F := by
  have h2 : (univ.filter fun p : V × Fin S.Δ => PRc S L F Q col c0 p.1 p.2) ⊆
      ((F ×ˢ range (L + 1)).image (fun t : V × ℕ => (Q t.1 t.2, c0))) ∪
      ((F ×ˢ Finset.Ioo 0 L).image (fun t : V × ℕ => (Q t.1 t.2, col t.1))) := by
    rintro ⟨v, c⟩ hp
    simp only [mem_filter, mem_univ, true_and] at hp
    obtain ⟨x, hx, i, hi, rfl, hc | ⟨h0, hl, hc⟩⟩ := hp
    · apply mem_union_left
      simp only [mem_image, mem_product, mem_range, Prod.exists]
      exact ⟨x, i, ⟨hx, by omega⟩, by simp [hc]⟩
    · apply mem_union_right
      simp only [mem_image, mem_product, Finset.mem_Ioo, Prod.exists]
      exact ⟨x, i, ⟨hx, h0, hl⟩, by simp [hc]⟩
  have c2 := (card_le_card h2).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  simp only [card_product, card_range, Nat.card_Ioo] at c2
  have e : #F * (L + 1) + #F * (L - 0 - 1) = 2 * L * #F := by
    obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
    simp only [Nat.sub_zero, Nat.add_sub_cancel]; ring
  omega

/-- the degree at a path end is exactly 2 -/
lemma PR_deg_end (hP : PSys S L F Q col c0) (hL : 3 ≤ L) {x : V} (hx : x ∈ F) {i : ℕ} (hi : i ≤ L)
    (hend : i = 0 ∨ i = L) :
    deg8 S (PRe L F Q) (PRc S L F Q col c0) (Q x i) = 2 := by
  unfold deg8
  rw [PR_E_card hP hL hx hi, PR_C_card hP hx hi]
  rcases hend with rfl | rfl <;> split_ifs <;> omega

/-- the colour degree off `c0`: `(L-1) · #{x ∈ F | col x = c}` -/
lemma PR_cdeg_ne {c : Fin S.Δ} (hc : c ≠ c0) :
    #(univ.filter fun v => PRc S L F Q col c0 v c) ≤ (L - 1) * #(F.filter fun x => col x = c) := by
  rw [PRc_image]
  refine card_image_le.trans ?_
  have : PT S L F col c0 c ⊆ (F.filter fun x => col x = c) ×ˢ Finset.Ioo 0 L := by
    intro p hp
    simp only [PT, mem_filter, mem_product, mem_range] at hp
    simp only [mem_product, mem_filter, Finset.mem_Ioo]
    rcases hp.2 with h | ⟨h0, hl, h⟩
    · exact absurd h hc
    · exact ⟨⟨hp.1.1, h.symm⟩, h0, hl⟩
  refine (card_le_card this).trans ?_
  simp [card_product, Nat.card_Ioo, mul_comm]

lemma PR_cdeg_le (c : Fin S.Δ) :
    #(univ.filter fun v => PRc S L F Q col c0 v c) ≤ (L + 1) * #F := by
  have := PR_colour_deg (S := S) (L := L) (F := F) (Q := Q) (col := col) (c0 := c0) c
  linarith

end Gadget

set_option maxHeartbeats 1000000 in
/-- **T7 with exact costs** (`t7_pathP`): `t7_path2` under the spare-colour
condition (C0), with the output `T7OutP`. -/
theorem t7_pathP (L K : ℕ) (hL : Odd L) (hL3 : 3 ≤ L) (ac gV gC zV TF : ℝ) (hε0 : 0 ≤ gV) :
    ∀ (S : Setting V),
      PathP2 S L gV TF (zV + 2 * (ac + gC)) (K * (L + 2)) →
      (∀ c, (#(univ.filter fun v => c ∉ S.P v) : ℝ) ≤ ac) →
      ∀ (Je : V → V → Prop) (Jc : V → Fin S.Δ → Prop), S.Sub Je Jc → S.Bal Je Jc →
      (∀ u v w, Je u v → Je u w → v = w) → #(Xof S Jc) ≤ K →
      ∀ (Fe : V → V → Prop) (Fc : V → Fin S.Δ → Prop), S.Sub Fe Fc → S.Dg2 Fe Fc gV gC →
      ((tot Fe : ℕ) : ℝ) ≤ TF →
      ∀ (Zv : Finset V) (Zc : Finset (Fin S.Δ)), (#Zv : ℝ) ≤ zV →
      ((#(Xof S Jc) : ℝ) + ∑ x ∈ Xof S Jc, ((#(univ.filter fun c => c ∉ S.P x) : ℝ) +
        #(univ.filter fun c => Fc x c)) + #Zc < S.Δ) →
      ∃ (Re : V → V → Prop) (Rc : V → Fin S.Δ → Prop), T7OutP S L K Je Jc Fe Fc Zv Zc Re Rc := by
  have hLo : L % 2 = 1 := Nat.odd_iff.1 hL
  intro S hPath hPc Je Jc hJsub hJbal hMatch hK Fe Fc hFsub hFd hFt Zv Zc hZv hnumΔ
  have hΔpos : 0 < S.Δ := by
    have h0 : (0 : ℝ) ≤ (#(Xof S Jc) : ℝ) + ∑ x ∈ Xof S Jc, ((#(univ.filter fun c => c ∉ S.P x) : ℝ) +
        #(univ.filter fun c => Fc x c)) + #Zc := by positivity
    have : (0 : ℝ) < S.Δ := lt_of_le_of_lt h0 hnumΔ
    exact_mod_cast this
  haveI : Nonempty (Fin S.Δ) := ⟨⟨0, hΔpos⟩⟩
  obtain ⟨hJu1, hJu2⟩ := j_unique S Je Jc hJbal hMatch
  let col : V → Fin S.Δ := fun x => if h : ∃ c, Jc x c then h.choose else Classical.arbitrary _
  have hcol : ∀ x, (∃ c, Jc x c) → Jc x (col x) := by
    intro x hx; simp only [col, dif_pos hx]; exact hx.choose_spec
  have hcol2 : ∀ x c, Jc x c → col x = c := fun x c h => hJu1 x _ _ (hcol x ⟨c, h⟩) h
  set X : Finset V := Xof S Jc with hXdef
  have hmemX : ∀ v, v ∈ X ↔ ∃ c, Jc v c := by intro v; simp [hXdef, Xof]
  have hXK : #X ≤ K := hK
  have hbalX : ∀ c, if S.bip = true then
      #(X.filter fun v => S.side v = true ∧ col v = c) = #(X.filter fun v => S.side v = false ∧ col v = c)
      else Even #(X.filter fun v => col v = c) := by
    intro c
    have hb := hJbal.2 c
    have hf : ∀ (P : V → Prop) [DecidablePred P],
        X.filter (fun v => P v ∧ col v = c) = univ.filter (fun v => P v ∧ Jc v c) := by
      intro P _; ext v
      simp only [mem_filter, mem_univ, true_and, hmemX]
      constructor
      · rintro ⟨hx, hP, hc⟩; exact ⟨hP, hc ▸ hcol v hx⟩
      · rintro ⟨hP, hc⟩; exact ⟨⟨c, hc⟩, hP, hcol2 v c hc⟩
    by_cases hbip : S.bip = true
    · simp only [hbip, if_true] at hb ⊢
      rw [hf (fun v => S.side v = true), hf (fun v => S.side v = false)]; exact hb
    · simp only [hbip, Bool.false_eq_true, if_false] at hb ⊢
      have := hf (fun _ => True)
      simp only [true_and] at this
      rw [this]; exact hb
  obtain ⟨π, hπ⟩ := exists_pairing S col #X X rfl hbalX
  let e := Fintype.equivFin V
  set First : Finset V := X.filter (fun x => if S.bip = true then S.side x = true else e x < e (π x))
    with hFdef
  have hFX : First ⊆ X := filter_subset _ _
  have hFirstiff : ∀ x ∈ X, (x ∈ First ↔ (if S.bip = true then S.side x = true else e x < e (π x))) := by
    intro x hx; simp [hFdef, hx]
  have hFirst : ∀ x ∈ X, (x ∈ First ↔ π x ∉ First) := by
    intro x hx
    obtain ⟨h1, h2, h3, h4, h5⟩ := hπ x hx
    rw [hFirstiff x hx, hFirstiff _ h1]
    by_cases hbip : S.bip = true
    · simp only [hbip, if_true]
      have := h5 hbip
      generalize S.side x = a at this ⊢
      generalize S.side (π x) = c at this ⊢
      cases a <;> cases c <;> simp at this ⊢
    · simp only [hbip, Bool.false_eq_true, if_false]
      rw [h3]
      have hne : e x ≠ e (π x) := fun h => h2 (e.injective h).symm
      constructor
      · intro h; exact not_lt.2 h.le
      · intro h; exact lt_of_le_of_ne (not_lt.1 h) hne
  have hside : S.bip = true → ∀ x ∈ First, S.side x = true ∧ S.side (π x) = false := by
    intro hbip x hx
    have hxX := hFX hx
    have h1 := (hFirstiff x hxX).1 hx
    simp only [hbip, if_true] at h1
    obtain ⟨_, h2, _, _, h5⟩ := hπ x hxX
    refine ⟨h1, ?_⟩
    have := h5 hbip
    rw [h1] at this
    simpa [Bool.not_eq_true] using this
  have hπ4' : ∀ x ∈ X, π x ∈ X ∧ π x ≠ x ∧ π (π x) = x ∧ col (π x) = col x := by
    intro x hx; obtain ⟨a, b, c, d, _⟩ := hπ x hx; exact ⟨a, b, c, d⟩
  -- the colour c0
  obtain ⟨c0, hc0a, hc0b, hc0c, hc0d⟩ := exists_c0P S X col Fc Zc hnumΔ
  have hc0 : ∀ x ∈ X, c0 ∈ S.P x ∧ ¬ Fc x c0 ∧ col x ≠ c0 :=
    fun x hx => ⟨hc0b x hx, hc0d x hx, hc0a x hx⟩
  obtain ⟨Q, hI⟩ := exists_system_path2 S ac gV gC zV TF L K hPath hPc hε0 X hXK π col c0 hπ4'
    First hFX hFirst hside Fe Fc hFsub hFd hFt Zv hZv hc0
  obtain ⟨hP, hend, hint, hed, hcolFc⟩ := hI
  have hnot : ∀ x ∈ First, π x ∉ First := fun x hx => (hFirst x (hFX hx)).1 hx
  -- `2 #First_c ≤ #X_c`
  have hpair : ∀ c : Fin S.Δ, 2 * #(First.filter fun x => col x = c) ≤ #(X.filter fun x => col x = c) := by
    intro c
    set Fc' := First.filter fun x => col x = c
    have hdisj : Disjoint Fc' (Fc'.image π) := by
      rw [disjoint_left]
      intro x hx hx'
      simp only [Fc', mem_image, mem_filter] at hx hx'
      obtain ⟨y, ⟨hy, _⟩, rfl⟩ := hx'
      exact hnot y hy hx.1
    have hinj : Set.InjOn π (Fc' : Set V) := by
      intro x hx y hy h
      simp only [Fc', coe_filter, Set.mem_setOf_eq] at hx hy
      have := congrArg π h
      rwa [(hπ4' x (hFX hx.1)).2.2.1, (hπ4' y (hFX hy.1)).2.2.1] at this
    have hsub : Fc' ∪ Fc'.image π ⊆ X.filter fun x => col x = c := by
      intro x hx
      simp only [Fc', mem_union, mem_image, mem_filter] at hx ⊢
      rcases hx with ⟨hx, hc⟩ | ⟨y, ⟨hy, hc⟩, rfl⟩
      · exact ⟨hFX hx, hc⟩
      · exact ⟨(hπ4' y (hFX hy)).1, by rw [(hπ4' y (hFX hy)).2.2.2]; exact hc⟩
    have := card_le_card hsub
    rw [card_union_of_disjoint hdisj, card_image_of_injOn hinj] at this
    omega
  have hpairX : 2 * #First ≤ #X := by
    have hdisj : Disjoint First (First.image π) := by
      rw [disjoint_left]
      intro x hx hx'
      simp only [mem_image] at hx'
      obtain ⟨y, hy, rfl⟩ := hx'
      exact hnot y hy hx
    have hinj : Set.InjOn π (First : Set V) := by
      intro x hx y hy h
      have := congrArg π h
      rwa [(hπ4' x (hFX hx)).2.2.1, (hπ4' y (hFX hy)).2.2.1] at this
    have hsub : First ∪ First.image π ⊆ X := by
      intro x hx
      simp only [mem_union, mem_image] at hx
      rcases hx with hx | ⟨y, hy, rfl⟩
      · exact hFX hx
      · exact (hπ4' y (hFX hy)).1
    have := card_le_card hsub
    rw [card_union_of_disjoint hdisj, card_image_of_injOn hinj] at this
    omega
  -- J data
  have hJD : JData S L First Q col Je Jc := by
    refine ⟨?_, ?_, ?_, ?_, hMatch, ?_⟩
    · intro v c hc
      have hvX : v ∈ X := (hmemX v).2 ⟨c, hc⟩
      have hcv : col v = c := hcol2 v c hc
      by_cases hv : v ∈ First
      · exact ⟨v, hv, Or.inl (hend v hv).1.symm, hcv.symm⟩
      · have hπv : π v ∈ First := by
          by_contra h
          exact hv ((hFirst v hvX).2 h)
        obtain ⟨h1, _, h3, h4, _⟩ := hπ v hvX
        refine ⟨π v, hπv, Or.inr ?_, ?_⟩
        · rw [(hend _ hπv).2, h3]
        · rw [h4]; exact hcv.symm
    · intro x hx
      have hxX := hFX hx
      obtain ⟨h1, _, h3, h4, _⟩ := hπ x hxX
      refine ⟨?_, ?_⟩
      · rw [(hend x hx).1]; exact hcol x ((hmemX x).1 hxX)
      · rw [(hend x hx).2, ← h4]; exact hcol _ ((hmemX _).1 h1)
    · intro u v h; exact hJu2 u v h
    · intro v c hc
      have := hJbal.1 v
      have hpos : 0 < #(univ.filter fun c => Jc v c) := Finset.card_pos.2 ⟨c, by simpa using hc⟩
      rw [← this] at hpos
      obtain ⟨w, hw⟩ := Finset.card_pos.1 hpos
      exact ⟨w, by simpa using hw⟩
    · intro u v h; exact (hJsub.1 u v h).2
  have hvZ : ∀ x ∈ First, ∀ i ≤ L, Q x i ∈ Zv → ∃ c, Jc (Q x i) c := by
    intro x hx i hi hz
    by_cases h0 : i = 0
    · exact ⟨col x, by rw [h0]; exact (hJD.c2 x hx).1⟩
    by_cases hl : i = L
    · exact ⟨col x, by rw [hl]; exact (hJD.c2 x hx).2⟩
    · exact absurd hz (hint x hx i (by omega) (by omega)).1
  have hdeg0 : ∀ v, (¬ ∃ x ∈ First, ∃ i ≤ L, v = Q x i) → deg8 S (PRe L First Q) (PRc S L First Q col c0) v = 0 := by
    intro v hv
    unfold deg8
    have h1 : (univ.filter fun w => PRe L First Q v w) = ∅ := by
      ext w; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      intro h; exact hv (PRe_loc h)
    have h2 : (univ.filter fun c => PRc S L First Q col c0 v c) = ∅ := by
      ext w; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      intro h; exact hv (PRc_loc h)
    rw [h1, h2]; simp
  refine ⟨PRe L First Q, PRc S L First Q col c0, PR_sub hP, ⟨PR_bal_vertex hP hL3, PR_bal_colour hP hL⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, PR_dec hP hL3 hLo, PRJ_dec hP hJD hL3 hLo⟩
  · intro u v h
    refine ⟨PRe_notJe hP hJD hL3 h, ?_⟩
    obtain ⟨x, hx, i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
    · exact hed x hx i hi
    · intro hf; exact hed x hx i hi ((hFsub.1 _ _ hf).2)
  · intro v c h
    obtain ⟨x, hx, i, hi, rfl, hc⟩ := h
    refine ⟨?_, ?_⟩
    · intro hJ
      obtain ⟨y, hy, hye, hcy⟩ := hJD.c1 _ _ hJ
      rcases hc with rfl | ⟨h0, hl, rfl⟩
      · exact hc0a y (hFX hy) hcy.symm
      · rcases hye with h | h
        · have := (hP.inj x hx y hy i hi 0 (by omega) h).2; omega
        · have := (hP.inj x hx y hy i hi L le_rfl h).2; omega
    · rcases hc with rfl | ⟨h0, hl, rfl⟩
      · by_cases h0 : i = 0
        · rw [h0, (hend x hx).1]; exact hc0d x (hFX hx)
        by_cases hl : i = L
        · rw [hl, (hend x hx).2]; exact hc0d _ (hπ4' x (hFX hx)).1
        · exact (hcolFc x hx i (by omega) (by omega)).1
      · exact (hcolFc x hx i h0 hl).2
  · -- degree 2 on X
    intro v hv
    have hvX : v ∈ X := (hmemX v).2 hv
    by_cases hvF : v ∈ First
    · rw [← (hend v hvF).1]
      exact (PR_deg_end hP hL3 hvF (Nat.zero_le _) (Or.inl rfl)).le
    · have hπv : π v ∈ First := by
        by_contra h
        exact hvF ((hFirst v hvX).2 h)
      have : Q (π v) L = v := by rw [(hend _ hπv).2, (hπ4' v hvX).2.2.1]
      rw [← this]
      exact (PR_deg_end hP hL3 hπv le_rfl (Or.inr rfl)).le
  · intro v; exact PR_deg4 hP hL3 v
  · intro v hv hJc
    apply hdeg0
    rintro ⟨x, hx, i, hi, rfl⟩
    obtain ⟨c, hc⟩ := hvZ x hx i hi hv
    exact hJc c hc
  · -- colour degree
    intro c
    have hcdJ : (cdeg8 S Jc c : ℝ) = #(X.filter fun x => col x = c) := by
      unfold cdeg8
      congr 2
      ext v; simp only [mem_filter, mem_univ, true_and, hmemX]
      constructor
      · intro h; exact ⟨⟨c, h⟩, hcol2 v c h⟩
      · rintro ⟨hx, rfl⟩; exact hcol v hx
    have hL1 : (0 : ℝ) ≤ (L : ℝ) - 1 := by
      have : (3 : ℝ) ≤ L := by exact_mod_cast hL3
      linarith
    by_cases hc : c = c0
    · subst hc
      have h1 : (cdeg8 S (PRc S L First Q col c) c : ℝ) ≤ ((L : ℝ) + 1) * #First := by
        have := PR_cdeg_le (S := S) (L := L) (F := First) (Q := Q) (col := col) (c0 := c) c
        unfold cdeg8; exact_mod_cast this
      have h2 : (2 * #First : ℝ) ≤ K := by exact_mod_cast hpairX.trans hXK
      rw [if_neg hc0c]
      have h3 : 0 ≤ ((L : ℝ) - 1) / 2 * cdeg8 S Jc c := by positivity
      have h4 : ((L : ℝ) + 1) * #First ≤ ((L : ℝ) + 1) * ((K : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    · have h1 := PR_cdeg_ne (S := S) (L := L) (F := First) (Q := Q) (col := col) hc
      have h2 := hpair c
      have h1' : (cdeg8 S (PRc S L First Q col c0) c : ℝ) ≤ ((L - 1 : ℕ) : ℝ) * #(First.filter fun x => col x = c) := by
        unfold cdeg8; exact_mod_cast h1
      have hL1' : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [hL1'] at h1'
      have h2' : (2 * #(First.filter fun x => col x = c) : ℝ) ≤ #(X.filter fun x => col x = c) := by
        exact_mod_cast h2
      have h5 : 0 ≤ (if c ∈ Zc then (0 : ℝ) else ((L : ℝ) + 1) * ((K : ℝ) / 2)) := by
        split_ifs <;> positivity
      rw [hcdJ]
      nlinarith
  · have := PRe_size (L := L) (F := First) (Q := Q)
    unfold tot
    calc _ ≤ 2 * L * #First := this
      _ = L * (2 * #First) := by ring
      _ ≤ L * #X := Nat.mul_le_mul_left _ hpairX
  · have := PRc_size (S := S) (L := L) (F := First) (Q := Q) (col := col) (c0 := c0) (by omega)
    calc _ ≤ 2 * L * #First := this
      _ = L * (2 * #First) := by ring
      _ ≤ L * #X := Nat.mul_le_mul_left _ hpairX

end E4
end T8
end

end OverfullExplicit.Palette
