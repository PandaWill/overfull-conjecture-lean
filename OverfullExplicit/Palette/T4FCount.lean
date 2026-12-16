import OverfullExplicit.Palette.T4FOrac

/-!
# Flow absorber: incidence and size counts of `sysF` (exports `B`, `B_X`, `n_R`)

Name ends at a vertex `v`: `incS v = #{s | us s = v} + #{s | ut s = v} = Σ_b (sz v b + sz b v)`
with `sz a b = tcnt a b + xcnt a b` the size of the link class `a → b`.

* X vertex: `incS ≤ 4 (in + out)`, so with the D-arcs `inc ≤ 5 (in + out)` (`B_X = 5d`);
* bucket: `incS ≤ 78 r` (X-links `4r`, bucket–bucket `48r`, real labels `14r`, dummy `12r`);
* real label: `incS ≤ 18 H`; dummy label: `incS ≤ 12 H`;
* `2 n_R = Σ_v incS v ≤ 8N + 108 H r`.
-/

namespace OverfullExplicit.Palette.T4FCount

open Finset OverfullExplicit.Palette.T8 OverfullExplicit.Palette.T4F
  OverfullExplicit.Palette.T4FGlue OverfullExplicit.Palette.T4FOrac
open scoped Classical

noncomputable section

variable {X : Type} [Fintype X] {D : X → X → Prop} {P : FP X D}

/-- size of the link class `a → b` -/
def sz (a b : P.V) : ℕ := P.tcnt a b + P.xcnt a b

/-- name ends at `v` -/
def incS (v : P.V) : ℕ := #(univ.filter fun s : P.U => P.us s = v) + #(univ.filter fun s : P.U => P.ut s = v)

/-- out- and in-degree of `x` in `D` -/
def dout (x : X) : ℕ := #(univ.filter fun p : DA D => p.1.1 = x)
def din (x : X) : ℕ := #(univ.filter fun p : DA D => p.1.2 = x)

lemma sumf {α β : Type} [Fintype β] (s : Finset α) (f : α → β) (q : α → Prop) [DecidablePred q] :
    ∑ b : β, #(s.filter fun a => f a = b ∧ q a) = #(s.filter q) := by
  rw [card_eq_sum_card_fiberwise (f := f) (s := s.filter q) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun b _ => ?_
  congr 1; ext a; simp only [mem_filter]; tauto

lemma card_us (v : P.V) : #(univ.filter fun s : P.U => P.us s = v) = ∑ b, sz v b := by
  rw [card_eq_sum_card_fiberwise (f := P.ut) (s := univ.filter fun s : P.U => P.us s = v) (t := univ)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun b _ => ?_
  rw [sz, ← card_lk]
  congr 1; ext s; simp [lk]

lemma card_ut (v : P.V) : #(univ.filter fun s : P.U => P.ut s = v) = ∑ a, sz a v := by
  rw [card_eq_sum_card_fiberwise (f := P.us) (s := univ.filter fun s : P.U => P.ut s = v) (t := univ)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun a _ => ?_
  rw [sz, ← card_lk]
  congr 1; ext s; simp [lk]; tauto

lemma incS_eq (v : P.V) : incS v = ∑ b, (sz v b + sz b v) := by
  rw [incS, card_us, card_ut, sum_add_distrib]

/-! ### per-link bounds -/

lemma x_XB (x : X) (z : Fin P.H) : P.xcnt (.inl x) (.inr (.inl z)) ≤ P.tcnt (.inl x) (.inr (.inl z)) := by
  simp only [FP.xcnt]; split_ifs <;> omega
lemma x_BX (x : X) (z : Fin P.H) : P.xcnt (.inr (.inl z)) (.inl x) ≤ P.tcnt (.inr (.inl z)) (.inl x) := by
  simp only [FP.xcnt]; split_ifs <;> omega
lemma x_BB (z z' : Fin P.H) : P.xcnt (.inr (.inl z)) (.inr (.inl z')) ≤ P.tcnt (.inr (.inl z)) (.inr (.inl z')) := by
  simp only [FP.xcnt]; split_ifs <;> omega
lemma x_XL (x : X) (l : Lam P.r) : P.xcnt (.inl x) (.inr (.inr l)) = 0 := by
  simp [FP.xcnt]
lemma x_LX (x : X) (l : Lam P.r) : P.xcnt (.inr (.inr l)) (.inl x) = 0 := by
  simp [FP.xcnt]
lemma x_XX (x y : X) : P.xcnt (.inl x) (.inl y) = 0 := xcnt_XX P x y
lemma x_LL (l l' : Lam P.r) : P.xcnt (.inr (.inr l)) (.inr (.inr l')) = 0 := by
  simp [FP.xcnt]

lemma sz_BLam (z : Fin P.H) (l : Lam P.r) :
    sz (.inr (.inl z)) (.inr (.inr l)) + sz (P := P) (.inr (.inr l)) (.inl z |> Sum.inr) =
      2 * max (P.tcnt (.inr (.inl z)) (.inr (.inr l))) (P.tcnt (.inr (.inr l)) (.inr (.inl z))) := by
  simp only [sz]
  rcases l with i | j <;> simp only [FP.xcnt, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, if_false, ↓reduceIte] <;> omega

/-! ### The sums of `tcnt` -/

/-- the generic fibre sum, robust against decidability instances -/
lemma sumG {α β : Type} [Fintype β] (s : Finset α) (f : α → β) (q : α → Prop) [DecidablePred q]
    (G : β → Finset α) (hG : ∀ b a, a ∈ G b ↔ a ∈ s ∧ f a = b ∧ q a) :
    ∑ b : β, #(G b) = #(s.filter q) := by
  rw [← sumf s f q]; refine sum_congr rfl fun b _ => ?_
  congr 1; ext a; simp only [mem_filter, hG] <;> tauto

lemma sum_tXB (x : X) : ∑ z, P.tcnt (.inl x) (.inr (.inl z)) = din (D := D) x := by
  simp only [t_XB]; refine sumG univ (fun p : DA D => P.g p.1.2) (fun p => p.1.2 = x) _ ?_
  intro _ _; simp only [mem_filter, mem_univ, true_and] <;> tauto
lemma sum_tBX (x : X) : ∑ z, P.tcnt (.inr (.inl z)) (.inl x) = dout (D := D) x := by
  simp only [t_BX]; refine sumG univ (fun p : DA D => P.g p.1.1) (fun p => p.1.1 = x) _ ?_
  intro _ _; simp only [mem_filter, mem_univ, true_and] <;> tauto
lemma sum_tXL (x : X) : ∑ i, P.tcnt (.inl x) (.inr (.inr (.inl i))) = din (D := D) x + dout (D := D) x := by
  simp only [t_XL, sum_add_distrib]
  congr 1
  · refine sumG univ P.col (fun p : DA D => p.1.2 = x) _ ?_
    intro _ _; simp only [mem_filter, mem_univ, true_and] <;> tauto
  · refine sumG univ P.col (fun p : DA D => p.1.1 = x) _ ?_
    intro _ _; simp only [mem_filter, mem_univ, true_and] <;> tauto
lemma sum_x_tXB (z : Fin P.H) : ∑ x, P.tcnt (.inl x) (.inr (.inl z)) =
    #(univ.filter fun p : DA D => P.g p.1.2 = z) := by
  simp only [t_XB]; refine sumG univ (fun p : DA D => p.1.2) (fun p => P.g p.1.2 = z) _ ?_
  intro _ _; simp only [mem_filter, mem_univ, true_and] <;> tauto
lemma sum_x_tBX (z : Fin P.H) : ∑ x, P.tcnt (.inr (.inl z)) (.inl x) =
    #(univ.filter fun p : DA D => P.g p.1.1 = z) := by
  simp only [t_BX]; refine sumG univ (fun p : DA D => p.1.1) (fun p => P.g p.1.1 = z) _ ?_
  intro _ _; simp only [mem_filter, mem_univ, true_and] <;> tauto
lemma sum_x_tXL (i : Fin P.r) : ∑ x, P.tcnt (.inl x) (.inr (.inr (.inl i))) =
    2 * #(univ.filter fun p : DA D => P.col p = i) := by
  simp only [t_XL, sum_add_distrib, two_mul]
  congr 1
  · refine sumG univ (fun p : DA D => p.1.2) (fun p => P.col p = i) _ ?_
    intro _ _; simp only [mem_filter, mem_univ, true_and] <;> tauto
  · refine sumG univ (fun p : DA D => p.1.1) (fun p => P.col p = i) _ ?_
    intro _ _; simp only [mem_filter, mem_univ, true_and] <;> tauto
lemma sum_tBB (z : Fin P.H) : ∑ z', P.tcnt (.inr (.inl z)) (.inr (.inl z')) =
    P.r * #(P.Earc.filter fun a => a.2 = z) + P.r * #(P.Earc.filter fun a => P.π a.1 a.2 = z) := by
  simp only [t_BB, sum_add_distrib, ← mul_sum]
  congr 2
  · refine sumG P.Earc (fun a => P.π a.1 a.2) (fun a => a.2 = z) _ ?_
    intro _ _; simp only [mem_filter] <;> tauto
  · refine sumG P.Earc (fun a => a.2) (fun a => P.π a.1 a.2 = z) _ ?_
    intro _ _; simp only [mem_filter] <;> tauto

lemma card_col_le (hc : ColOK P) (i : Fin P.r) : #(univ.filter fun p : DA D => P.col p = i) ≤ P.H := by
  have := card_le_card_of_injOn (s := univ.filter fun p : DA D => P.col p = i) (t := (univ : Finset (Fin P.H)))
    (fun p => P.g p.1.2) (fun _ _ => mem_coe.mpr (mem_univ _)) (fun p hp p' hp' he => by
      by_contra hne
      have h1 := (mem_filter.mp hp).2
      have h2 := (mem_filter.mp hp').2
      exact (hc p p' hne (h1.trans h2.symm)).1 he)
  simpa using this

/-! ### vertex bounds -/

lemma sum_V (F : P.V → ℕ) : ∑ v, F v = ∑ x, F (.inl x) + (∑ z, F (.inr (.inl z)) +
    (∑ i, F (.inr (.inr (.inl i))) + ∑ j, F (.inr (.inr (.inr j))))) := by
  simp only [Fintype.sum_sum_type]

/-- **an X vertex**: `incS ≤ 4 (in + out)` -/
theorem incS_X (x : X) : incS (P := P) (.inl x) ≤ 4 * (din (D := D) x + dout (D := D) x) := by
  rw [incS_eq, sum_V]
  have hX : ∑ y : X, (sz (P := P) (.inl x) (.inl y) + sz (P := P) (.inl y) (.inl x)) = 0 := by
    simp [sz, t_XX, x_XX]
  have hB : ∑ z, (sz (P := P) (.inl x) (.inr (.inl z)) + sz (P := P) (.inr (.inl z)) (.inl x)) ≤
      2 * (din (D := D) x + dout (D := D) x) := by
    have : ∀ z, sz (P := P) (.inl x) (.inr (.inl z)) + sz (P := P) (.inr (.inl z)) (.inl x) ≤
        2 * P.tcnt (.inl x) (.inr (.inl z)) + 2 * P.tcnt (.inr (.inl z)) (.inl x) := fun z => by
      have := x_XB (P := P) x z; have := x_BX (P := P) x z; simp only [sz]; omega
    refine (sum_le_sum fun z _ => this z).trans (le_of_eq ?_)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_tXB, sum_tBX]; ring
  have hL : ∑ i, (sz (P := P) (.inl x) (.inr (.inr (.inl i))) + sz (P := P) (.inr (.inr (.inl i))) (.inl x)) =
      2 * (din (D := D) x + dout (D := D) x) := by
    have : ∀ i, sz (P := P) (.inl x) (.inr (.inr (.inl i))) + sz (P := P) (.inr (.inr (.inl i))) (.inl x) =
        2 * P.tcnt (.inl x) (.inr (.inr (.inl i))) := fun i => by
      simp only [sz, x_XL, x_LX, XL_symm]; ring
    rw [sum_congr rfl fun i _ => this i, ← mul_sum, sum_tXL]
  have hDm : ∑ j, (sz (P := P) (.inl x) (.inr (.inr (.inr j))) + sz (P := P) (.inr (.inr (.inr j))) (.inl x)) = 0 := by
    simp [sz, t_XD, t_DX, x_XL, x_LX]
  omega

/-- **a bucket**: `incS ≤ 78 r` -/
theorem incS_B (hc : ColOK P) (z : Fin P.H)
    (hb : #(univ.filter fun p : DA D => P.g p.1.1 = z) ≤ P.r ∧ #(univ.filter fun p : DA D => P.g p.1.2 = z) ≤ P.r) :
    incS (P := P) (.inr (.inl z)) ≤ 78 * P.r := by
  rw [incS_eq, sum_V]
  have hX : ∑ x, (sz (P := P) (.inr (.inl z)) (.inl x) + sz (P := P) (.inl x) (.inr (.inl z))) ≤ 4 * P.r := by
    have : ∀ x, sz (P := P) (.inr (.inl z)) (.inl x) + sz (P := P) (.inl x) (.inr (.inl z)) ≤
        2 * P.tcnt (.inr (.inl z)) (.inl x) + 2 * P.tcnt (.inl x) (.inr (.inl z)) := fun x => by
      have := x_XB (P := P) x z; have := x_BX (P := P) x z; simp only [sz]; omega
    refine (sum_le_sum fun x _ => this x).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_x_tBX, sum_x_tXB]; omega
  have hB : ∑ z', (sz (P := P) (.inr (.inl z)) (.inr (.inl z')) + sz (P := P) (.inr (.inl z')) (.inr (.inl z))) ≤ 48 * P.r := by
    have : ∀ z', sz (P := P) (.inr (.inl z)) (.inr (.inl z')) + sz (P := P) (.inr (.inl z')) (.inr (.inl z)) ≤
        4 * P.tcnt (.inr (.inl z)) (.inr (.inl z')) := fun z' => by
      have := x_BB (P := P) z z'; have := x_BB (P := P) z' z; have := BB_symm (P := P) z z'
      simp only [sz]; omega
    refine (sum_le_sum fun z' _ => this z').trans ?_
    rw [← mul_sum, sum_tBB]
    have := sk_out (P := P) z; have := sk_in (P := P) z
    nlinarith
  have hL : ∑ i, (sz (P := P) (.inr (.inl z)) (.inr (.inr (.inl i))) + sz (P := P) (.inr (.inr (.inl i))) (.inr (.inl z))) ≤
      14 * P.r := by
    have : ∀ i, sz (P := P) (.inr (.inl z)) (.inr (.inr (.inl i))) + sz (P := P) (.inr (.inr (.inl i))) (.inr (.inl z)) ≤ 14 :=
      fun i => by rw [sz_BLam]; have := BL_le hc z i; have := LB_le hc z i; omega
    refine (sum_le_sum fun i _ => this i).trans (by simp [mul_comm])
  have hDm : ∑ j, (sz (P := P) (.inr (.inl z)) (.inr (.inr (.inr j))) + sz (P := P) (.inr (.inr (.inr j))) (.inr (.inl z))) ≤
      12 * P.r := by
    have : ∀ j, sz (P := P) (.inr (.inl z)) (.inr (.inr (.inr j))) + sz (P := P) (.inr (.inr (.inr j))) (.inr (.inl z)) ≤ 12 :=
      fun j => by rw [sz_BLam]; have := BD_le (P := P) z j; have := DB_le (P := P) z j; omega
    refine (sum_le_sum fun j _ => this j).trans (by simp [mul_comm])
  omega

/-- **a real label**: `incS ≤ 18 H` -/
theorem incS_L (hc : ColOK P) (i : Fin P.r) : incS (P := P) (.inr (.inr (.inl i))) ≤ 18 * P.H := by
  rw [incS_eq, sum_V]
  have hX : ∑ x, (sz (P := P) (.inr (.inr (.inl i))) (.inl x) + sz (P := P) (.inl x) (.inr (.inr (.inl i)))) ≤ 4 * P.H := by
    have : ∀ x, sz (P := P) (.inr (.inr (.inl i))) (.inl x) + sz (P := P) (.inl x) (.inr (.inr (.inl i))) =
        2 * P.tcnt (.inl x) (.inr (.inr (.inl i))) := fun x => by
      simp only [sz, x_XL, x_LX, XL_symm]; ring
    rw [sum_congr rfl fun x _ => this x, ← mul_sum, sum_x_tXL]
    have := card_col_le hc i; omega
  have hB : ∑ z, (sz (P := P) (.inr (.inr (.inl i))) (.inr (.inl z)) + sz (P := P) (.inr (.inl z)) (.inr (.inr (.inl i)))) ≤
      14 * P.H := by
    have : ∀ z, sz (P := P) (.inr (.inr (.inl i))) (.inr (.inl z)) + sz (P := P) (.inr (.inl z)) (.inr (.inr (.inl i))) ≤ 14 :=
      fun z => by rw [add_comm, sz_BLam]; have := BL_le hc z i; have := LB_le hc z i; omega
    refine (sum_le_sum fun z _ => this z).trans (by simp [mul_comm])
  have hL : ∑ i', (sz (P := P) (.inr (.inr (.inl i))) (.inr (.inr (.inl i'))) +
      sz (P := P) (.inr (.inr (.inl i'))) (.inr (.inr (.inl i)))) = 0 := by simp [sz, t_LL, x_LL]
  have hDm : ∑ j, (sz (P := P) (.inr (.inr (.inl i))) (.inr (.inr (.inr j))) +
      sz (P := P) (.inr (.inr (.inr j))) (.inr (.inr (.inl i)))) = 0 := by simp [sz, t_LL, x_LL]
  omega

/-- **a dummy label**: `incS ≤ 12 H` -/
theorem incS_Dm (j : Fin P.r) : incS (P := P) (.inr (.inr (.inr j))) ≤ 12 * P.H := by
  rw [incS_eq, sum_V]
  have hX : ∑ x, (sz (P := P) (.inr (.inr (.inr j))) (.inl x) + sz (P := P) (.inl x) (.inr (.inr (.inr j)))) = 0 := by
    simp [sz, t_XD, t_DX, x_XL, x_LX]
  have hB : ∑ z, (sz (P := P) (.inr (.inr (.inr j))) (.inr (.inl z)) + sz (P := P) (.inr (.inl z)) (.inr (.inr (.inr j)))) ≤
      12 * P.H := by
    have : ∀ z, sz (P := P) (.inr (.inr (.inr j))) (.inr (.inl z)) + sz (P := P) (.inr (.inl z)) (.inr (.inr (.inr j))) ≤ 12 :=
      fun z => by rw [add_comm, sz_BLam]; have := BD_le (P := P) z j; have := DB_le (P := P) z j; omega
    refine (sum_le_sum fun z _ => this z).trans (by simp [mul_comm])
  have hL : ∑ i, (sz (P := P) (.inr (.inr (.inr j))) (.inr (.inr (.inl i))) +
      sz (P := P) (.inr (.inr (.inl i))) (.inr (.inr (.inr j)))) = 0 := by simp [sz, t_LL, x_LL]
  have hDm : ∑ j', (sz (P := P) (.inr (.inr (.inr j))) (.inr (.inr (.inr j'))) +
      sz (P := P) (.inr (.inr (.inr j'))) (.inr (.inr (.inr j)))) = 0 := by simp [sz, t_LL, x_LL]
  omega

end

end OverfullExplicit.Palette.T4FCount
