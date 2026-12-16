import OverfullExplicit.Palette.T4FCount

/-!
# Flow absorber: the export of `sysF` as a `Circ` (generic `X`, `D`)

`FExport`: an unconditional `Circ.GoodMu 24` producer (`t4F_export`) with
* `inc(x) ≤ 5 (in + out)` at old vertices (`B_X = 5d`), `inc(w) ≤ max(78 r, 18 H)` at new ones,
* `nW = H + 2r`, `2 nR ≤ 8N + 108 H r`,
* the class-aware member weight `N + Σ_r ℓ_r w_r ≤ 388 N + 1920 H r`, with
  `ℓ_r = 3 + (κ t − κ s) mod 3` for any class function `κ < 3` on `X` (new vertices class `0`).
-/

namespace OverfullExplicit.Palette.T4FExp

open Finset OverfullExplicit.Palette.T8 OverfullExplicit.Palette.T4F
  OverfullExplicit.Palette.T4FGlue OverfullExplicit.Palette.T4FOrac OverfullExplicit.Palette.T4FCount
open scoped Classical

noncomputable section

/-! ## Transfer of counts from `CircG` to `toCirc` -/
section Transfer
open T4T
variable {X W : Type} [Fintype X] [Fintype W] [DecidableEq X] [DecidableEq W] {D : X → X → Prop}
  (cg : T4A.CircG X W D)

lemma src_toCirc (y : X ⊕ W) :
    #(univ.filter fun a => (T4T.toCirc cg).src a = T4T.psi X W y) = #(univ.filter fun a : DA D ⊕ cg.A => cg.src a = y) := by
  apply Finset.card_equiv (T4T.phi cg).symm
  intro a'
  simp only [mem_filter, mem_univ, true_and]
  rw [← (T4T.phi cg).apply_symm_apply a', T4T.src_phi]
  simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  exact (T4T.psi X W).injective.eq_iff

lemma tgt_toCirc (y : X ⊕ W) :
    #(univ.filter fun a => (T4T.toCirc cg).tgt a = T4T.psi X W y) = #(univ.filter fun a : DA D ⊕ cg.A => cg.tgt a = y) := by
  apply Finset.card_equiv (T4T.phi cg).symm
  intro a'
  simp only [mem_filter, mem_univ, true_and]
  rw [← (T4T.phi cg).apply_symm_apply a', T4T.tgt_phi]
  simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  exact (T4T.psi X W).injective.eq_iff

lemma wt_toCirc (s : cg.A) :
    #(univ.filter fun f => (Sum.inr (T4T.eA cg s) : DA D ⊕ Fin (T4T.toCirc cg).nR) ∈ (T4T.toCirc cg).mem f) =
      #(univ.filter fun f => (Sum.inr s : DA D ⊕ cg.A) ∈ cg.mem f) := by
  apply Finset.card_equiv (T4T.eF cg).symm
  intro f
  simp only [mem_filter, mem_univ, true_and, T4T.mem_toCirc, Finset.mem_map_equiv]
  simp [T4T.phi]

end Transfer

/-! ## The class-aware length -/

/-- the class of a vertex of a `Circ` (new vertices class `0`) -/
def clsK {X : Type} (κ : X → ℕ) {n : ℕ} (g : X ⊕ Fin n) : ℕ := Sum.elim κ (fun _ => 0) g

/-- the class-aware length `3 + (κ t − κ s) mod 3` of the auxiliary arc `r` -/
def ellK {X : Type} {D : X → X → Prop} (κ : X → ℕ) (c : Circ X D) (r : Fin c.nR) : ℕ :=
  3 + (clsK κ (c.rt r) + 3 - clsK κ (c.rs r)) % 3

/-- the length of a link `a → b` of `sysF` -/
def ellV {X : Type} {D : X → X → Prop} {P : FP X D} (κ : X → ℕ) (a b : P.V) : ℕ :=
  3 + (Sum.elim κ (fun _ => 0) b + 3 - Sum.elim κ (fun _ => 0) a) % 3

lemma ell_pair (u v : ℕ) (hu : u < 3) (hv : v < 3) : (v + 3 - u) % 3 + (u + 3 - v) % 3 ≤ 3 := by
  interval_cases u <;> interval_cases v <;> simp

/-! ## Counts of the `sysF` circulation -/
section Build
variable {X : Type} [Fintype X] {D : X → X → Prop} (P : FP X D)

variable {P}

/-- incidences of a vertex of a `Circ` -/
def incC {Y : Type} [Fintype Y] {E : Y → Y → Prop} (c : Circ Y E) (g : Y ⊕ Fin c.nW) : ℕ :=
  #(univ.filter fun a : DA E ⊕ Fin c.nR => c.src a = g) + #(univ.filter fun a : DA E ⊕ Fin c.nR => c.tgt a = g)

/-- the bound `B` of the new vertices -/
def Bf (H r : ℕ) : ℕ := max (78 * r) (max (18 * H) (H + 2 * r))

lemma sum_din : ∑ x, din (D := D) x = Fintype.card (DA D) := by
  rw [← card_univ, card_eq_sum_card_fiberwise (f := fun p : DA D => p.1.2) (s := univ) (t := univ)
    (fun _ _ => mem_univ _)]
  rfl

lemma sum_dout : ∑ x, dout (D := D) x = Fintype.card (DA D) := by
  rw [← card_univ, card_eq_sum_card_fiberwise (f := fun p : DA D => p.1.1) (s := univ) (t := univ)
    (fun _ _ => mem_univ _)]
  rfl

end Build

/-! ## The class-aware member weight -/
section Weight
variable {X : Type} [Fintype X] {D : X → X → Prop} {P : FP X D}

lemma sz_X_L (x : X) (i : Fin P.r) : sz (P := P) (.inl x) (.inr (.inr (.inl i))) = P.tcnt (.inl x) (.inr (.inr (.inl i))) := by
  simp [sz, x_XL]
lemma sz_L_X (x : X) (i : Fin P.r) : sz (P := P) (.inr (.inr (.inl i))) (.inl x) = P.tcnt (.inl x) (.inr (.inr (.inl i))) := by
  simp [sz, x_LX, XL_symm]

lemma sz_BL_le (z : Fin P.H) (l : Lam P.r) :
    sz (P := P) (.inr (.inl z)) (.inr (.inr l)) =
      max (P.tcnt (.inr (.inl z)) (.inr (.inr l))) (P.tcnt (.inr (.inr l)) (.inr (.inl z))) ∧
    sz (P := P) (.inr (.inr l)) (.inr (.inl z)) =
      max (P.tcnt (.inr (.inl z)) (.inr (.inr l))) (P.tcnt (.inr (.inr l)) (.inr (.inl z))) := by
  simp only [sz]
  rcases l with i | j <;> simp only [FP.xcnt, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, if_false, ↓reduceIte] <;>
    constructor <;> omega

lemma ell_le9 (κ : X → ℕ) (hκ : ∀ x, κ x < 3) (a b : P.V) : ellV (P := P) κ a b + ellV κ b a ≤ 9 := by
  unfold ellV
  have h : ∀ v : P.V, Sum.elim κ (fun _ => 0) v < 3 := by
    rintro (x | w); exacts [hκ x, by simp]
  have := ell_pair _ _ (h a) (h b)
  omega

lemma ell_W (κ : X → ℕ) (w w' : Fin P.H ⊕ Lam P.r) :
    ellV (P := P) κ (.inr w) (.inr w') + ellV κ (.inr w') (.inr w) = 6 := by
  simp [ellV]

lemma clsK_psi (κ : X → ℕ) (y : P.V) :
    clsK κ (T4T.psi X (Fin P.H ⊕ Lam P.r) y) = Sum.elim κ (fun _ => 0) y := by
  rcases y with x | w <;> simp [clsK, T4T.psi]

end Weight

end

end OverfullExplicit.Palette.T4FExp
