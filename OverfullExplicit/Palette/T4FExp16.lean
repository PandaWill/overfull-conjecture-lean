import OverfullExplicit.Palette.T4FOrac16
import OverfullExplicit.Palette.T4FExp

/-!
# Flow absorber: the export of `sysF` with the Hall8 gadget (`μ = 16`, generic `X`, `D`)

As `T4FExp`, with the digon family `dig16 P` (`T4FOrac16`):
* `GoodMu 16` (`t4F_export16`); the incidences (`B_X = 5d`, `B = max(78r, 18H, H+2r)`), `nW = H + 2r`
  and `2 nR ≤ 8N + 108 Hr` are unchanged (they count slots, not digons);
* per-link weight `Fs16 = 25 t` on Hall links (`t` terminals + `≤ 24 t` digons) and `sz (1 + sz)`
  on complete links (`≤ 12 t ≤ 25 t` when `t < 12`);
* budget `Qb16`: XB `225 = 9·25`, BB `150 = 6·25` per `tcnt`, XL `27`, BL/BD `336/252`;
* **class-aware member weight `2 Σ ℓ_r w_r ≤ 558 N + 2976 Hr`** (`weight_le16`; was `774N + 3840Hr`).
The generic parts (`incC`, `ellK`, `clsK`, `Bf`, the transfer lemmas) are `T4FExp`'s.
-/

namespace OverfullExplicit.Palette.T4FExp16

open Finset OverfullExplicit.Palette.T8 OverfullExplicit.Palette.T4F
  OverfullExplicit.Palette.T4FGlue OverfullExplicit.Palette.T4FOrac OverfullExplicit.Palette.T4FCount
  OverfullExplicit.Palette.T4FGlue16 OverfullExplicit.Palette.T4FOrac16 OverfullExplicit.Palette.T4FExp
open scoped Classical

noncomputable section

/-! ## Counts of the `sysF` circulation -/
section Build
variable {X : Type} [Fintype X] {D : X → X → Prop} (P : FP X D)

variable {P}
variable (hirr : ∀ p : DA D, p.1.1 ≠ p.1.2) (hDig : ∀ d ∈ dig16 P, P.ut d.1 = P.us d.2 ∧ P.ut d.2 = P.us d.1)

/-- the glued `sysF` family -/
abbrev bld16 := (P.gsys hirr (dig16 P) hDig).build

/-- the `sysF` circulation -/
abbrev circF16 : Circ X D := T4T.toCirc (bld16 hirr hDig)

lemma bsrc16 (y : P.V) : #(univ.filter fun a : DA D ⊕ (bld16 hirr hDig).A => (bld16 hirr hDig).src a = y) =
    #(univ.filter fun p : DA D => (Sum.inl p.1.1 : P.V) = y) + #(univ.filter fun s : P.U => P.us s = y) := by
  rw [card_filter, Fintype.sum_sum_type, card_filter, card_filter]; rfl

lemma btgt16 (y : P.V) : #(univ.filter fun a : DA D ⊕ (bld16 hirr hDig).A => (bld16 hirr hDig).tgt a = y) =
    #(univ.filter fun p : DA D => (Sum.inl p.1.2 : P.V) = y) + #(univ.filter fun s : P.U => P.ut s = y) := by
  rw [card_filter, Fintype.sum_sum_type, card_filter, card_filter]; rfl

lemma incC_eq16 (y : P.V) : incC (circF16 hirr hDig) (T4T.psi X (Fin P.H ⊕ Lam P.r) y) =
    #(univ.filter fun p : DA D => (Sum.inl p.1.1 : P.V) = y) +
      #(univ.filter fun p : DA D => (Sum.inl p.1.2 : P.V) = y) + incS y := by
  unfold incC
  rw [src_toCirc, tgt_toCirc]
  have h1 := bsrc16 hirr hDig y
  have h2 := btgt16 hirr hDig y
  unfold incS
  rw [h1, h2]; ring

/-- **old vertices**: `inc ≤ 5 (in + out)` -/
theorem incC_old16 (x : X) : incC (circF16 hirr hDig) (Sum.inl x) ≤ 5 * (din (D := D) x + dout (D := D) x) := by
  have h := incC_eq16 hirr hDig (Sum.inl x)
  have e : T4T.psi X (Fin P.H ⊕ Lam P.r) (Sum.inl x) = Sum.inl x := rfl
  rw [e] at h
  rw [h]
  have e1 : #(univ.filter fun p : DA D => (Sum.inl p.1.1 : P.V) = Sum.inl x) = dout (D := D) x := by
    unfold dout; congr 1; ext p; simp
  have e2 : #(univ.filter fun p : DA D => (Sum.inl p.1.2 : P.V) = Sum.inl x) = din (D := D) x := by
    unfold din; congr 1; ext p; simp
  have := incS_X (P := P) x
  omega

/-- **new vertices**: `inc ≤ max(78 r, 18 H)` -/
theorem incC_new16 (hc : ColOK P)
    (hb : ∀ z, #(univ.filter fun p : DA D => P.g p.1.1 = z) ≤ P.r ∧ #(univ.filter fun p : DA D => P.g p.1.2 = z) ≤ P.r)
    (w : Fin (circF16 hirr hDig).nW) : incC (circF16 hirr hDig) (Sum.inr w) ≤ Bf P.H P.r := by
  set w' := (T4T.eW : (Fin P.H ⊕ Lam P.r) ≃ _).symm w
  have e : T4T.psi X (Fin P.H ⊕ Lam P.r) (Sum.inr w') = Sum.inr w := by
    simp [T4T.psi, w']
  have h := incC_eq16 hirr hDig (Sum.inr w')
  rw [e] at h
  rw [h]
  have e1 : #(univ.filter fun p : DA D => (Sum.inl p.1.1 : P.V) = Sum.inr w') = 0 := by
    simp
  have e2 : #(univ.filter fun p : DA D => (Sum.inl p.1.2 : P.V) = Sum.inr w') = 0 := by
    simp
  rw [e1, e2, zero_add, zero_add]
  unfold Bf
  rcases w' with z | i | j
  · have := incS_B hc z (hb z); omega
  · have := incS_L hc i; omega
  · have := incS_Dm (P := P) j; omega

lemma nW_eq16 : (circF16 hirr hDig).nW = P.H + 2 * P.r := by
  simp [T4T.toCirc, two_mul]

/-- **auxiliary arcs**: `2 nR ≤ 8N + 108 H r` -/
theorem nR_le16 (hc : ColOK P)
    (hb : ∀ z, #(univ.filter fun p : DA D => P.g p.1.1 = z) ≤ P.r ∧ #(univ.filter fun p : DA D => P.g p.1.2 = z) ≤ P.r) :
    2 * (circF16 hirr hDig).nR ≤ 8 * Fintype.card (DA D) + 108 * P.H * P.r := by
  have h1 : (circF16 hirr hDig).nR = Fintype.card P.U := rfl
  have h2 : ∀ f : P.U → P.V, ∑ v, #(univ.filter fun s : P.U => f s = v) = Fintype.card P.U := fun f => by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ) (fun _ _ => mem_univ _)]
  have h3 : 2 * Fintype.card P.U = ∑ v, incS (P := P) v := by
    unfold incS; rw [sum_add_distrib, h2 P.us, h2 P.ut]; ring
  rw [h1, h3, sum_V]
  have hX : ∑ x, incS (P := P) (Sum.inl x) ≤ 8 * Fintype.card (DA D) := by
    refine (sum_le_sum fun x _ => incS_X (P := P) x).trans (le_of_eq ?_)
    rw [← mul_sum, sum_add_distrib, sum_din, sum_dout]; ring
  have hB : ∑ z, incS (P := P) (Sum.inr (Sum.inl z)) ≤ 78 * P.H * P.r :=
    (sum_le_sum fun z _ => incS_B hc z (hb z)).trans (by simp [mul_comm, mul_left_comm])
  have hL : ∑ i, incS (P := P) (Sum.inr (Sum.inr (Sum.inl i))) ≤ 18 * P.H * P.r :=
    (sum_le_sum fun i _ => incS_L hc i).trans (by simp [mul_comm, mul_left_comm])
  have hD : ∑ j, incS (P := P) (Sum.inr (Sum.inr (Sum.inr j))) ≤ 12 * P.H * P.r :=
    (sum_le_sum fun j _ => incS_Dm (P := P) j).trans (by simp [mul_comm, mul_left_comm])
  nlinarith

end Build

/-! ## The class-aware member weight -/
section Weight
variable {X : Type} [Fintype X] {D : X → X → Prop} {P : FP X D}
variable (hirr : ∀ p : DA D, p.1.1 ≠ p.1.2) (hDig : ∀ d ∈ dig16 P, P.ut d.1 = P.us d.2 ∧ P.ut d.2 = P.us d.1)

/-- the per-link weight bound: `25 t` on Hall links, `sz (1 + sz)` on complete links -/
def Fs16 (a b : P.V) : ℕ := if a = b then 0 else if HallCase a b then 25 * P.tcnt a b else sz a b * (1 + sz a b)

/-- digon degree of a slot -/
def degD16 (s : P.U) : ℕ := #((dig16 P).filter fun d => d.1 = s ∨ d.2 = s)

/-- the slots of a link carry at most `Fs16` member incidences -/
lemma link_weight16 (hc : ColOK P)
    (hbal : ∀ x, #(univ.filter fun p : DA D => p.1.1 = x) = #(univ.filter fun p : DA D => p.1.2 = x))
    (a b : P.V) :
    ∑ s ∈ lk P.us P.ut a b, ((if term s then 1 else 0) + degD16 s) ≤ Fs16 a b := by
  by_cases hab : a = b
  · subst hab
    have : lk P.us P.ut a a = ∅ := by
      ext s; simp only [lk, mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨h1, h2⟩; exact ne_aux P s (h1.trans h2.symm)
    simp [this]
  rw [sum_add_distrib]
  have hne' : ∀ a b : P.V, ord a < ord b → a ≠ b := fun a b h e => by subst e; omega
  have hsub : ∀ a b : P.V, ord a < ord b → gad16 a b ⊆ lk P.us P.ut a b ×ˢ lk P.us P.ut b a :=
    fun a b h => (gad16_ok hc hbal a b (hne' a b h)).sub
  -- the terminals
  have ht : ∑ s ∈ lk P.us P.ut a b, (if term s then 1 else 0) = P.tcnt a b := by
    rw [sum_boole]; simpa using card_lk_t (P := P) a b
  -- the digons
  have hd : ∑ s ∈ lk P.us P.ut a b, degD16 s ≤ max #(gad16 a b) #(gad16 b a) := by
    have hord : ord a ≠ ord b := fun h => hab (ord_inj h)
    rcases lt_or_gt_of_ne hord with h | h
    · have e : ∀ s ∈ lk P.us P.ut a b, degD16 s = #((gad16 a b).filter fun d => d.1 = s) := by
        intro s hs
        simp only [lk, mem_filter, mem_univ, true_and] at hs
        have := (filter_digs gad16 hsub s).1 (by rw [hs.1, hs.2]; exact h)
        rw [hs.1, hs.2] at this
        unfold degD16; congr 1; ext d
        have h' := Finset.ext_iff.mp this d
        simp only [mem_filter] at h' ⊢; exact h'
      rw [sum_congr rfl e]
      refine le_trans (le_of_eq ?_) (le_max_left _ _)
      rw [card_eq_sum_card_fiberwise (f := Prod.fst) (s := gad16 a b) (t := lk P.us P.ut a b)
        (fun d hd => (mem_product.mp (hsub a b h hd)).1)]
    · have e : ∀ s ∈ lk P.us P.ut a b, degD16 s = #((gad16 b a).filter fun d => d.2 = s) := by
        intro s hs
        simp only [lk, mem_filter, mem_univ, true_and] at hs
        have := (filter_digs gad16 hsub s).2 (by rw [hs.1, hs.2]; exact h)
        rw [hs.1, hs.2] at this
        unfold degD16; congr 1; ext d
        have h' := Finset.ext_iff.mp this d
        simp only [mem_filter] at h' ⊢; exact h'
      rw [sum_congr rfl e]
      refine le_trans (le_of_eq ?_) (le_max_right _ _)
      rw [card_eq_sum_card_fiberwise (f := Prod.snd) (s := gad16 b a) (t := lk P.us P.ut a b)
        (fun d hd => (mem_product.mp (hsub b a h hd)).2)]
  rw [ht]
  unfold Fs16
  rw [if_neg hab]
  by_cases hh : HallCase a b
  · rw [if_pos hh]
    have h1 := (gad16_hall a b hh).2
    have hh' : HallCase b a := by
      obtain ⟨q1, q2, q3, q4⟩ := hh; exact ⟨by omega, by omega, by omega, by omega⟩
    have h2 := (gad16_hall b a hh').2
    have : max #(gad16 a b) #(gad16 b a) ≤ 24 * P.tcnt a b := by
      rw [hh.2.2.1] at h2; exact max_le h1 h2
    omega
  · rw [if_neg hh]
    have hh' : ¬ HallCase b a := by
      rintro ⟨q1, q2, q3, q4⟩; exact hh ⟨by omega, by omega, by omega, by omega⟩
    obtain ⟨hs1, -⟩ := small_link hc hbal a b hab hh
    have e1 : #(gad16 a b) = sz a b * sz a b := by
      rw [gad16_small a b hh, card_product, card_lk, card_lk]; unfold sz; rw [hs1]
    have e2 : #(gad16 b a) = sz a b * sz a b := by
      rw [gad16_small b a hh', card_product, card_lk, card_lk]; unfold sz; rw [hs1]
    rw [e1, e2, max_self] at hd
    have : P.tcnt a b ≤ sz a b := Nat.le_add_right _ _
    nlinarith

lemma Fs_symm16 (hc : ColOK P)
    (hbal : ∀ x, #(univ.filter fun p : DA D => p.1.1 = x) = #(univ.filter fun p : DA D => p.1.2 = x))
    (a b : P.V) : Fs16 a b = Fs16 b a := by
  unfold Fs16
  by_cases hab : a = b
  · subst hab; rfl
  rw [if_neg hab, if_neg (Ne.symm hab)]
  by_cases hh : HallCase a b
  · have hh' : HallCase b a := by
      obtain ⟨q1, q2, q3, q4⟩ := hh; exact ⟨by omega, by omega, by omega, by omega⟩
    rw [if_pos hh, if_pos hh', hh.2.2.1]
  · have hh' : ¬ HallCase b a := by
      rintro ⟨q1, q2, q3, q4⟩; exact hh ⟨by omega, by omega, by omega, by omega⟩
    rw [if_neg hh, if_neg hh']
    obtain ⟨hs1, -⟩ := small_link hc hbal a b hab hh
    unfold sz; rw [hs1]

lemma Fs_small16 (a b : P.V) (h : P.tcnt a b < 12) : Fs16 a b ≤ sz a b * (1 + sz a b) := by
  unfold Fs16; split_ifs with h1 h2
  · exact Nat.zero_le _
  · exact absurd h2.1 (by omega)
  · exact le_rfl

lemma Fs_le16 (a b : P.V) (h : ¬ HallCase a b → P.tcnt a b < 12 ∧ P.xcnt a b = 0) :
    Fs16 a b ≤ 25 * P.tcnt a b := by
  unfold Fs16; split_ifs with h1 h2
  · exact Nat.zero_le _
  · exact le_rfl
  · obtain ⟨q1, q2⟩ := h h2
    unfold sz; rw [q2, add_zero]; nlinarith

lemma Fs_XB16 (hbal : ∀ x, #(univ.filter fun p : DA D => p.1.1 = x) = #(univ.filter fun p : DA D => p.1.2 = x))
    (x : X) (z : Fin P.H) : Fs16 (P := P) (.inl x) (.inr (.inl z)) ≤ 25 * P.tcnt (.inl x) (.inr (.inl z)) := by
  refine Fs_le16 _ _ fun hh => ?_
  have hs := XB_symm (P := P) hbal x z
  by_cases h12 : 12 ≤ P.tcnt (.inl x) (.inr (.inl z))
  · exact absurd ⟨h12, by simp [FP.xcnt, h12], hs.symm, by simp [FP.xcnt, ← hs, h12]⟩ hh
  · exact ⟨by omega, by simp [FP.xcnt, h12]⟩

lemma Fs_BX16 (hbal : ∀ x, #(univ.filter fun p : DA D => p.1.1 = x) = #(univ.filter fun p : DA D => p.1.2 = x))
    (x : X) (z : Fin P.H) : Fs16 (P := P) (.inr (.inl z)) (.inl x) ≤ 25 * P.tcnt (.inr (.inl z)) (.inl x) := by
  refine Fs_le16 _ _ fun hh => ?_
  have hs := XB_symm (P := P) hbal x z
  by_cases h12 : 12 ≤ P.tcnt (.inr (.inl z)) (.inl x)
  · exact absurd ⟨h12, by simp [FP.xcnt, h12], hs, by simp [FP.xcnt, hs, h12]⟩ hh
  · exact ⟨by omega, by simp [FP.xcnt, h12]⟩

lemma Fs_BB16 (z z' : Fin P.H) : Fs16 (P := P) (.inr (.inl z)) (.inr (.inl z')) ≤ 25 * P.tcnt (.inr (.inl z)) (.inr (.inl z')) := by
  by_cases hz : z = z'
  · subst hz; unfold Fs16; simp
  refine Fs_le16 _ _ fun hh => ?_
  have hs := BB_symm (P := P) z z'
  have hz' : (Sum.inr (Sum.inl z) : P.V) ≠ Sum.inr (Sum.inl z') := fun h => hz (by simpa using h)
  by_cases h12 : 12 ≤ P.tcnt (.inr (.inl z)) (.inr (.inl z'))
  · exact absurd ⟨h12, by simp [FP.xcnt, h12, hz], hs.symm, by simp [FP.xcnt, ← hs, h12, Ne.symm hz]⟩ hh
  · exact ⟨by omega, by simp [FP.xcnt, h12, hz]⟩

variable (P) in
/-- the per-ordered-pair budget -/
def Qb16 : P.V → P.V → ℕ
  | .inl x, .inr (.inl z) => 225 * P.tcnt (.inl x) (.inr (.inl z))
  | .inr (.inl z), .inl x => 225 * P.tcnt (.inr (.inl z)) (.inl x)
  | .inl x, .inr (.inr (.inl i)) => 27 * P.tcnt (.inl x) (.inr (.inr (.inl i)))
  | .inr (.inr (.inl i)), .inl x => 27 * P.tcnt (.inl x) (.inr (.inr (.inl i)))
  | .inr (.inl z), .inr (.inl z') => 150 * P.tcnt (.inr (.inl z)) (.inr (.inl z'))
  | .inr (.inl _), .inr (.inr (.inl _)) => 336
  | .inr (.inr (.inl _)), .inr (.inl _) => 336
  | .inr (.inl _), .inr (.inr (.inr _)) => 252
  | .inr (.inr (.inr _)), .inr (.inl _) => 252
  | _, _ => 0

lemma Fs_zero16 (a b : P.V) (ht : P.tcnt a b = 0) (hx : P.xcnt a b = 0) : Fs16 a b = 0 := by
  have := Fs_small16 a b (by omega)
  simp only [sz, ht, hx] at this; omega

/-- the pointwise budget -/
lemma pair_le16 (hc : ColOK P)
    (hbal : ∀ x, #(univ.filter fun p : DA D => p.1.1 = x) = #(univ.filter fun p : DA D => p.1.2 = x))
    (κ : X → ℕ) (hκ : ∀ x, κ x < 3) (a b : P.V) :
    (ellV κ a b + ellV κ b a) * Fs16 a b ≤ Qb16 P a b := by
  have h9 := ell_le9 (P := P) κ hκ a b
  rcases a with x | z | i | j <;> rcases b with y | z' | i' | j' <;> simp only [Qb16]
  · rw [Fs_zero16 _ _ (t_XX x y) (x_XX x y)]; simp
  · have := Fs_XB16 (P := P) hbal x z'; nlinarith
  · have h1 := Fs_small16 (P := P) (.inl x) (.inr (.inr (.inl i'))) (by have := XL_le hc x i'; omega)
    have h2 := XL_le hc x i'
    rw [sz_X_L] at h1
    have h3 : Fs16 (P := P) (.inl x) (.inr (.inr (.inl i'))) ≤ 3 * P.tcnt (.inl x) (.inr (.inr (.inl i'))) := by
      nlinarith
    nlinarith
  · rw [Fs_zero16 _ _ (t_XD x j') (x_XL x _)]; simp
  · have := Fs_BX16 (P := P) hbal y z; nlinarith
  · have := Fs_BB16 (P := P) z z'; rw [ell_W] at h9 ⊢; nlinarith
  · have h1 := Fs_small16 (P := P) (.inr (.inl z)) (.inr (.inr (.inl i'))) (by have := BL_le hc z i'; omega)
    have h2 := (sz_BL_le (P := P) z (.inl i')).1
    have := BL_le hc z i'; have := LB_le hc z i'
    have h3 : sz (P := P) (.inr (.inl z)) (.inr (.inr (.inl i'))) ≤ 7 := by omega
    have h4 : Fs16 (P := P) (.inr (.inl z)) (.inr (.inr (.inl i'))) ≤ 56 := by nlinarith
    rw [ell_W]; omega
  · have h1 := Fs_small16 (P := P) (.inr (.inl z)) (.inr (.inr (.inr j'))) (by have := BD_le (P := P) z j'; omega)
    have h2 := (sz_BL_le (P := P) z (.inr j')).1
    have := BD_le (P := P) z j'; have := DB_le (P := P) z j'
    have h3 : sz (P := P) (.inr (.inl z)) (.inr (.inr (.inr j'))) ≤ 6 := by omega
    have h4 : Fs16 (P := P) (.inr (.inl z)) (.inr (.inr (.inr j'))) ≤ 42 := by nlinarith
    rw [ell_W]; omega
  · have h1 := Fs_small16 (P := P) (.inr (.inr (.inl i))) (.inl y) (by rw [← XL_symm]; have := XL_le hc y i; omega)
    have h2 := XL_le hc y i
    rw [sz_L_X] at h1
    have h3 : Fs16 (P := P) (.inr (.inr (.inl i))) (.inl y) ≤ 3 * P.tcnt (.inl y) (.inr (.inr (.inl i))) := by
      nlinarith
    nlinarith
  · have h1 := Fs_small16 (P := P) (.inr (.inr (.inl i))) (.inr (.inl z')) (by have := LB_le hc z' i; omega)
    have h2 := (sz_BL_le (P := P) z' (.inl i)).2
    have := BL_le hc z' i; have := LB_le hc z' i
    have h3 : sz (P := P) (.inr (.inr (.inl i))) (.inr (.inl z')) ≤ 7 := by omega
    have h4 : Fs16 (P := P) (.inr (.inr (.inl i))) (.inr (.inl z')) ≤ 56 := by nlinarith
    rw [ell_W]; omega
  · rw [Fs_zero16 _ _ (t_LL _ _) (x_LL _ _)]; simp
  · rw [Fs_zero16 _ _ (t_LL _ _) (x_LL _ _)]; simp
  · rw [Fs_zero16 _ _ (t_DX y j) (x_LX y _)]; simp
  · have h1 := Fs_small16 (P := P) (.inr (.inr (.inr j))) (.inr (.inl z')) (by have := DB_le (P := P) z' j; omega)
    have h2 := (sz_BL_le (P := P) z' (.inr j)).2
    have := BD_le (P := P) z' j; have := DB_le (P := P) z' j
    have h3 : sz (P := P) (.inr (.inr (.inr j))) (.inr (.inl z')) ≤ 6 := by omega
    have h4 : Fs16 (P := P) (.inr (.inr (.inr j))) (.inr (.inl z')) ≤ 42 := by nlinarith
    rw [ell_W]; omega
  · rw [Fs_zero16 _ _ (t_LL _ _) (x_LL _ _)]; simp
  · rw [Fs_zero16 _ _ (t_LL _ _) (x_LL _ _)]; simp

lemma sum_Qb16 : ∑ a, ∑ b, Qb16 P a b = 225 * ∑ x, ∑ z, P.tcnt (.inl x) (.inr (.inl z)) +
    (225 * ∑ z, ∑ x, P.tcnt (.inr (.inl z)) (.inl x) + (27 * ∑ x, ∑ i, P.tcnt (.inl x) (.inr (.inr (.inl i))) +
    (27 * ∑ i, ∑ x, P.tcnt (.inl x) (.inr (.inr (.inl i))) +
    (150 * ∑ z, ∑ z', P.tcnt (.inr (.inl z)) (.inr (.inl z')) + 1176 * (P.H * P.r))))) := by
  simp only [sum_V, Qb16, sum_const_zero, add_zero, zero_add, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul]
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

lemma sum_Qb_le16 : ∑ a, ∑ b, Qb16 P a b ≤ 558 * Fintype.card (DA D) + 2976 * (P.H * P.r) := by
  rw [sum_Qb16]
  have e1 : ∑ x, ∑ z, P.tcnt (.inl x) (.inr (.inl z)) = Fintype.card (DA D) := by
    simp only [sum_tXB, sum_din]
  have e2 : ∑ z, ∑ x, P.tcnt (.inr (.inl z)) (.inl x) = Fintype.card (DA D) := by
    rw [sum_comm]; simp only [sum_tBX, sum_dout]
  have e3 : ∑ x, ∑ i, P.tcnt (.inl x) (.inr (.inr (.inl i))) = 2 * Fintype.card (DA D) := by
    simp only [sum_tXL, sum_add_distrib, sum_din, sum_dout]; ring
  have e4 : ∑ i, ∑ x, P.tcnt (.inl x) (.inr (.inr (.inl i))) = 2 * Fintype.card (DA D) := by
    rw [sum_comm, e3]
  have e5 : ∑ z, ∑ z', P.tcnt (.inr (.inl z)) (.inr (.inl z')) ≤ 12 * (P.H * P.r) := by
    simp only [sum_tBB]
    have : ∀ z : Fin P.H, P.r * #(P.Earc.filter fun a => a.2 = z) + P.r * #(P.Earc.filter fun a => P.π a.1 a.2 = z)
        ≤ 12 * P.r := fun z => by
      have := sk_out (P := P) z; have := sk_in (P := P) z; nlinarith
    refine (sum_le_sum fun z _ => this z).trans (le_of_eq ?_)
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring
  rw [e1, e2, e3, e4]
  nlinarith

/-- the member weight of the auxiliary arcs, slot by slot -/
lemma weight_slots16 (κ : X → ℕ) :
    ∑ r, ellK κ (circF16 hirr hDig) r *
        #(univ.filter fun f => (Sum.inr r : DA D ⊕ Fin (circF16 hirr hDig).nR) ∈ (circF16 hirr hDig).mem f) =
      ∑ s : P.U, ellV κ (P.us s) (P.ut s) *
        #(univ.filter fun f => (Sum.inr s : DA D ⊕ (bld16 hirr hDig).A) ∈ (bld16 hirr hDig).mem f) := by
  symm
  refine Fintype.sum_equiv (T4T.eA (bld16 hirr hDig)) _ _ fun s => ?_
  rw [wt_toCirc]
  congr 1
  unfold ellK ellV
  have e1 : (circF16 hirr hDig).rt (T4T.eA (bld16 hirr hDig) s) = T4T.psi X (Fin P.H ⊕ Lam P.r) (P.ut s) := by
    simp [T4T.toCirc]
  have e2 : (circF16 hirr hDig).rs (T4T.eA (bld16 hirr hDig) s) = T4T.psi X (Fin P.H ⊕ Lam P.r) (P.us s) := by
    simp [T4T.toCirc]
  rw [e1, e2, clsK_psi, clsK_psi]

lemma mult_le16 (s : P.U) :
    #(univ.filter fun f => (Sum.inr s : DA D ⊕ (bld16 hirr hDig).A) ∈ (bld16 hirr hDig).mem f) ≤
      (if term s then 1 else 0) + degD16 s := by
  have h := T4FLink.Build.GSys.mult_slot (G := P.gsys hirr (dig16 P) hDig) (valid_tsys P hirr) s
  have e : (if ∃ u, (P.gsys hirr (dig16 P) hDig).name u = s then 1 else 0) = (if term s then 1 else 0) := by
    by_cases ht : term s
    · rw [if_pos ht]; exact if_pos ht
    · rw [if_neg ht]; exact if_neg ht
  rw [e] at h
  have e3 : #(univ.filter fun f => (Sum.inr s : DA D ⊕ (bld16 hirr hDig).A) ∈ (bld16 hirr hDig).mem f) =
      #(univ.filter fun f : (P.gsys hirr (dig16 P) hDig).build.Fm =>
        (Sum.inr s : DA D ⊕ (P.gsys hirr (dig16 P) hDig).S) ∈ (P.gsys hirr (dig16 P) hDig).build.mem f) := by
    congr 1
  have e4 : #((P.gsys hirr (dig16 P) hDig).Dg.filter fun d => d.1 = s ∨ d.2 = s) = degD16 s := by
    unfold degD16; congr 1
  rw [e3, ← e4]
  convert h using 3
  ext d; simp only [mem_filter]

/-- **the class-aware member weight**: `2 Σ_r ℓ_r w_r ≤ 558 N + 2976 H r` -/
theorem weight_le16 (hc : ColOK P)
    (hbal : ∀ x, #(univ.filter fun p : DA D => p.1.1 = x) = #(univ.filter fun p : DA D => p.1.2 = x))
    (κ : X → ℕ) (hκ : ∀ x, κ x < 3) :
    2 * ∑ r, ellK κ (circF16 hirr hDig) r *
        #(univ.filter fun f => (Sum.inr r : DA D ⊕ Fin (circF16 hirr hDig).nR) ∈ (circF16 hirr hDig).mem f) ≤
      558 * Fintype.card (DA D) + 2976 * (P.H * P.r) := by
  rw [weight_slots16]
  have h1 : ∑ s : P.U, ellV κ (P.us s) (P.ut s) *
        #(univ.filter fun f => (Sum.inr s : DA D ⊕ (bld16 hirr hDig).A) ∈ (bld16 hirr hDig).mem f) ≤
      ∑ s : P.U, ellV κ (P.us s) (P.ut s) * ((if term s then 1 else 0) + degD16 s) :=
    sum_le_sum fun s _ => Nat.mul_le_mul_left _ (mult_le16 hirr hDig s)
  have h2 : ∑ s : P.U, ellV κ (P.us s) (P.ut s) * ((if term s then 1 else 0) + degD16 s) =
      ∑ p : P.V × P.V, ellV κ p.1 p.2 * ∑ s ∈ lk P.us P.ut p.1 p.2, ((if term s then 1 else 0) + degD16 s) := by
    rw [← Finset.sum_fiberwise univ (fun s : P.U => (P.us s, P.ut s))]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum]
    have : (univ.filter fun s : P.U => (P.us s, P.ut s) = p) = lk P.us P.ut p.1 p.2 := by
      ext s; simp only [lk, mem_filter, mem_univ, true_and]
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩; exact Prod.ext h1 h2
    rw [this]
    refine sum_congr rfl fun s hs => ?_
    simp only [lk, mem_filter, mem_univ, true_and] at hs
    rw [hs.1, hs.2]
  have h3 : ∑ p : P.V × P.V, ellV κ p.1 p.2 * ∑ s ∈ lk P.us P.ut p.1 p.2, ((if term s then 1 else 0) + degD16 s) ≤
      ∑ p : P.V × P.V, ellV κ p.1 p.2 * Fs16 p.1 p.2 :=
    sum_le_sum fun p _ => Nat.mul_le_mul_left _ (link_weight16 hc hbal p.1 p.2)
  have h4 : 2 * ∑ p : P.V × P.V, ellV κ p.1 p.2 * Fs16 p.1 p.2 =
      ∑ p : P.V × P.V, (ellV κ p.1 p.2 + ellV κ p.2 p.1) * Fs16 p.1 p.2 := by
    have hsw : ∑ p : P.V × P.V, ellV κ p.1 p.2 * Fs16 p.1 p.2 = ∑ p : P.V × P.V, ellV κ p.2 p.1 * Fs16 p.1 p.2 :=
      Fintype.sum_equiv (Equiv.prodComm P.V P.V) _ _ fun p => by
        simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]; rw [Fs_symm16 hc hbal]
    rw [two_mul]
    nth_rewrite 2 [hsw]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p _ => by ring
  have h5 : ∑ p : P.V × P.V, (ellV κ p.1 p.2 + ellV κ p.2 p.1) * Fs16 p.1 p.2 ≤ ∑ a, ∑ b, Qb16 P a b := by
    rw [Fintype.sum_prod_type]
    exact sum_le_sum fun a _ => sum_le_sum fun b _ => pair_le16 hc hbal κ hκ a b
  have h6 := sum_Qb_le16 (P := P)
  calc 2 * _ ≤ 2 * ∑ p : P.V × P.V, ellV κ p.1 p.2 * Fs16 p.1 p.2 := by
        rw [← h2] at h3; exact Nat.mul_le_mul_left _ (h1.trans h3)
    _ ≤ _ := by rw [h4]; exact h5.trans h6

end Weight

/-! ## The export -/
section Export
variable {X : Type} [Fintype X] {D : X → X → Prop}

lemma bld_inc_old16 {P : FP X D} (hirr : ∀ p : DA D, p.1.1 ≠ p.1.2)
    (hDig : ∀ d ∈ dig16 P, P.ut d.1 = P.us d.2 ∧ P.ut d.2 = P.us d.1) (x : X) :
    #(univ.filter fun a : DA D ⊕ (bld16 hirr hDig).A => (bld16 hirr hDig).src a = Sum.inl x) +
      #(univ.filter fun a : DA D ⊕ (bld16 hirr hDig).A => (bld16 hirr hDig).tgt a = Sum.inl x) ≤
      5 * (din (D := D) x + dout (D := D) x) := by
  rw [bsrc16, btgt16]
  have e1 : #(univ.filter fun p : DA D => (Sum.inl p.1.1 : P.V) = Sum.inl x) = dout (D := D) x := by
    unfold dout; congr 1; ext p; simp
  have e2 : #(univ.filter fun p : DA D => (Sum.inl p.1.2 : P.V) = Sum.inl x) = din (D := D) x := by
    unfold din; congr 1; ext p; simp
  have := incS_X (P := P) x
  unfold incS at this
  omega

lemma bld_inc_new16 {P : FP X D} (hirr : ∀ p : DA D, p.1.1 ≠ p.1.2)
    (hDig : ∀ d ∈ dig16 P, P.ut d.1 = P.us d.2 ∧ P.ut d.2 = P.us d.1) (hc : ColOK P)
    (hb : ∀ z, #(univ.filter fun p : DA D => P.g p.1.1 = z) ≤ P.r ∧ #(univ.filter fun p : DA D => P.g p.1.2 = z) ≤ P.r)
    (w : Fin P.H ⊕ Lam P.r) :
    #(univ.filter fun a : DA D ⊕ (bld16 hirr hDig).A => (bld16 hirr hDig).src a = Sum.inr w) +
      #(univ.filter fun a : DA D ⊕ (bld16 hirr hDig).A => (bld16 hirr hDig).tgt a = Sum.inr w) ≤ Bf P.H P.r := by
  rw [bsrc16, btgt16]
  have e1 : #(univ.filter fun p : DA D => (Sum.inl p.1.1 : P.V) = Sum.inr w) = 0 := by simp
  have e2 : #(univ.filter fun p : DA D => (Sum.inl p.1.2 : P.V) = Sum.inr w) = 0 := by simp
  rw [e1, e2]
  have h : incS (P := P) (Sum.inr w) ≤ Bf P.H P.r := by
    unfold Bf
    rcases w with z | i | j
    · have := incS_B hc z (hb z); omega
    · have := incS_L hc i; omega
    · have := incS_Dm (P := P) j; omega
  unfold incS at h
  omega

/-- **The flow absorber's export** (generic `X`, `D`): for an irreflexive balanced `D` with
`in + out ≤ dmax` at every vertex, `out ≤ wmax`, `H ≥ 1` buckets and `r ≥ N/H + wmax` labels, a circulation
family with `GoodMu 16` (`m = 1`, `β = 0`, `C = max(5 dmax, Bf H r)`), old-vertex incidences
`≤ 5 dmax`, new-vertex incidences `≤ Bf H r = max(78r, 18H, H+2r)`, `nW = H + 2r`,
`2 nR ≤ 8N + 108 Hr` and class-aware member weight `2 Σ ℓ_r w_r ≤ 558 N + 2976 Hr`. -/
theorem t4F_export16 (hirr : ∀ p : DA D, p.1.1 ≠ p.1.2)
    (hbal' : ∀ x, dout (D := D) x = din (D := D) x)
    (H r wmax dmax : ℕ) (hH : 1 ≤ H) (hd : ∀ x, din (D := D) x + dout (D := D) x ≤ dmax)
    (hw : ∀ x, dout (D := D) x ≤ wmax)
    (hr : Fintype.card (DA D) / H + wmax ≤ r) (κ : X → ℕ) (hκ : ∀ x, κ x < 3) :
    ∃ c : Circ X D, c.GoodMu 16 1 0 (max (5 * dmax) (Bf H r) : ℕ) ∧
      (∀ x, incC c (Sum.inl x) ≤ 5 * dmax) ∧ (∀ w, incC c (Sum.inr w) ≤ Bf H r) ∧
      c.nW = H + 2 * r ∧ 2 * c.nR ≤ 8 * Fintype.card (DA D) + 108 * (H * r) ∧
      2 * ∑ q, ellK κ c q * #(univ.filter fun f => (Sum.inr q : DA D ⊕ Fin c.nR) ∈ c.mem f) ≤
        558 * Fintype.card (DA D) + 2976 * (H * r) := by
  have hbal : ∀ x, #(univ.filter fun p : DA D => p.1.1 = x) = #(univ.filter fun p : DA D => p.1.2 = x) := hbal'
  obtain ⟨P, rfl, rfl, hc, hE, hexp, hb⟩ := T4FDeg.exists_setup H r wmax hH hw hbal hr
  obtain ⟨hDig, hmult, hPM⟩ := digOracle16_dig (P := P) hirr hc hbal
  refine ⟨circF16 hirr hDig, ?_, fun x => (incC_old16 hirr hDig x).trans (by have := hd x; omega),
    fun w => incC_new16 hirr hDig hc hb w, nW_eq16 hirr hDig, ?_, weight_le16 hirr hDig hc hbal κ hκ⟩
  · refine sysF_goodMu P hirr hc hE hexp (dig16 P) hDig 16 (by norm_num) hmult hPM 1 0 _ ?_ ?_
    · intro y
      simp only [Nat.cast_one, Real.one_rpow, mul_one]
      rcases y with x | w
      · have h1 := bld_inc_old16 hirr hDig x
        have h2 := hd x
        have : ((5 * (din (D := D) x + dout (D := D) x) : ℕ) : ℝ) ≤ ((max (5 * dmax) (Bf P.H P.r) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 5 * (din (D := D) x + dout (D := D) x) ≤ max (5 * dmax) (Bf P.H P.r))
        refine le_trans ?_ this
        exact_mod_cast h1
      · have h1 := bld_inc_new16 hirr hDig hc hb w
        have : ((Bf P.H P.r : ℕ) : ℝ) ≤ ((max (5 * dmax) (Bf P.H P.r) : ℕ) : ℝ) := by
          exact_mod_cast le_max_right _ _
        refine le_trans ?_ this
        exact_mod_cast h1
    · simp only [Nat.cast_one, Real.one_rpow, mul_one]
      have : Fintype.card (Fin P.H ⊕ Lam P.r) ≤ max (5 * dmax) (Bf P.H P.r) := by
        simp only [Fintype.card_sum, Fintype.card_fin, Bf]; omega
      exact_mod_cast this
  · exact (nR_le16 hirr hDig hc hb).trans (by rw [mul_assoc])

end Export

end

end OverfullExplicit.Palette.T4FExp16
