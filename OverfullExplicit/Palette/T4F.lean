import OverfullExplicit.Palette.T4
import OverfullExplicit.Palette.Flow
import OverfullExplicit.Palette.T4FLink

/-!
# Flow absorber, part F4: the system `sysF`

Part A (generic): a *digon system* `DSys` (triangles through D-arcs and auxiliary names, plus
a family `Dig` of digons = pairs of opposite names) and its conversion to a `Circ` satisfying
`Circ.GoodMu μ`, for any `μ` (the `μ`-parametric copy of `T4T.circG_to_circ`).
-/

namespace OverfullExplicit.Palette.T4F

open Finset OverfullExplicit.Palette.T8
open scoped Classical

noncomputable section

/-! ## Part B: the system `sysF` -/

section SysF

/-- labels: `inl` real, `inr` dummy -/
abbrev Lam (r : ℕ) := Fin r ⊕ Fin r

/-- parameters of `sysF`: `H` buckets with `g`, `r` real (and `r` dummy) labels with the
colouring `col`, and six permutations of the buckets (the skeleton) -/
structure FP (X : Type) (D : X → X → Prop) where
  H : ℕ
  r : ℕ
  g : X → Fin H
  col : DA D → Fin r
  π : Fin 6 → Equiv.Perm (Fin H)

namespace FP
variable {X : Type} [Fintype X] {D : X → X → Prop} (P : FP X D)

/-- vertices of `sysF`: `X ⊕ (buckets ⊕ labels)` -/
abbrev V := X ⊕ (Fin P.H ⊕ Lam P.r)

/-- non-loop arcs of the six permutations -/
def Earc : Finset (Fin 6 × Fin P.H) := Finset.univ.filter fun a => a.2 ≠ P.π a.1 a.2

/-- skeleton arcs -/
abbrev Sk := {a : Fin 6 × Fin P.H // a ∈ P.Earc}

variable {P}
def _root_.OverfullExplicit.Palette.T4F.FP.tl (a : P.Sk) : Fin P.H := a.1.2
def _root_.OverfullExplicit.Palette.T4F.FP.hd (a : P.Sk) : Fin P.H := P.π a.1.1 a.1.2
variable (P)

lemma tl_ne_hd (a : P.Sk) : FP.tl a ≠ FP.hd a := by
  have := a.2; simpa [Earc, FP.tl, FP.hd] using this

/-- triangles: three per D-arc (input) and one per skeleton arc and label (routing) -/
abbrev Tri := (DA D × Fin 3) ⊕ (P.Sk × Lam P.r)

variable {P}
/-- first vertex of the routing triangle `(a, l)`: the tail for real labels, the head for dummy labels -/
def ru (a : P.Sk) : Lam P.r → Fin P.H
  | .inl _ => FP.tl a
  | .inr _ => FP.hd a
def rv (a : P.Sk) : Lam P.r → Fin P.H
  | .inl _ => FP.hd a
  | .inr _ => FP.tl a
variable (P)

/-- the cyclic triple of vertices of a triangle: slot `j` is the arc `vtx j → vtx (j+1)`;
slot `0` of the first input triangle is the D-arc itself -/
def vtx : P.Tri → Fin 3 → P.V
  | .inl (p, κ), j =>
      (![![.inl p.1.1, .inl p.1.2, .inr (.inr (.inl (P.col p)))],
         ![.inl p.1.2, .inr (.inl (P.g p.1.2)), .inr (.inr (.inl (P.col p)))],
         ![.inr (.inl (P.g p.1.1)), .inl p.1.1, .inr (.inr (.inl (P.col p)))]] κ) j
  | .inr (a, l), j => ![.inr (.inl (ru a l)), .inr (.inl (rv a l)), .inr (.inr l)] j

/-- slots holding the D-arc -/
def isD : P.Tri × Fin 3 → Prop
  | (.inl (_, κ), j) => κ = 0 ∧ j = 0
  | (.inr _, _) => False

/-- terminal names: all triangle slots but the D-arc slots -/
abbrev Tn := {q : P.Tri × Fin 3 // ¬ P.isD q}

def tus (n : P.Tn) : P.V := P.vtx n.1.1 n.1.2
def tut (n : P.Tn) : P.V := P.vtx n.1.1 (n.1.2 + 1)

/-- number of terminal names `a → b` -/
def tcnt (a b : P.V) : ℕ := #(Finset.univ.filter fun n : P.Tn => P.tus n = a ∧ P.tut n = b)

/-- number of extra names (permanents, padding) `a → b`: permanents on X–bucket and bucket–bucket
links with at least 12 names per direction (smaller links are complete on the names), padding to the larger direction on bucket–label links -/
def xcnt (a b : P.V) : ℕ :=
  if a = b then 0 else
  match a, b with
  | .inl _, .inr (.inl _) => if 12 ≤ P.tcnt a b then P.tcnt a b else 0
  | .inr (.inl _), .inl _ => if 12 ≤ P.tcnt a b then P.tcnt a b else 0
  | .inr (.inl _), .inr (.inl _) => if 12 ≤ P.tcnt a b then P.tcnt a b else 0
  | .inr (.inl _), .inr (.inr _) => max (P.tcnt a b) (P.tcnt b a) - P.tcnt a b
  | .inr (.inr _), .inr (.inl _) => max (P.tcnt a b) (P.tcnt b a) - P.tcnt a b
  | _, _ => 0

/-- extra names -/
abbrev Ex := (e : P.V × P.V) × Fin (P.xcnt e.1 e.2)

/-- all names -/
abbrev U := P.Tn ⊕ P.Ex

def us : P.U → P.V
  | .inl n => P.tus n
  | .inr e => e.1.1
def ut : P.U → P.V
  | .inl n => P.tut n
  | .inr e => e.1.2

/-- the `j`-th element of triangle `τ`: the D-arc or a terminal name -/
def tri (τ : P.Tri) (j : Fin 3) : DA D ⊕ P.Tn :=
  match τ with
  | .inl (p, κ) => if h : κ = 0 ∧ j = 0 then .inl p else .inr ⟨(.inl (p, κ), j), h⟩
  | .inr (a, l) => .inr ⟨(.inr (a, l), j), fun h => h⟩

/-- the triangle system of `sysF` (terminal names only) -/
@[reducible] def tsys : T4A.TSys X (Fin P.H ⊕ Lam P.r) D where
  Tri := P.Tri
  U := P.Tn
  us := P.tus
  ut := P.tut
  tri := P.tri

end FP

section ValidF
variable {X : Type} [Fintype X] {D : X → X → Prop} (P : FP X D)

lemma tri_inl_D (p : DA D) : P.tri (.inl (p, 0)) 0 = .inl p := by
  simp [FP.tri]

lemma tri_cyc (τ : P.Tri) (j : Fin 3) :
    P.tsys.rt (P.tsys.tri τ j) = P.tsys.rs (P.tsys.tri τ (j + 1)) := by
  rcases τ with ⟨p, κ⟩ | ⟨a, l⟩
  · fin_cases κ <;> fin_cases j <;>
      simp [FP.tsys, FP.tri, T4A.TSys.rs, T4A.TSys.rt, FP.tus, FP.tut, FP.vtx]
  · fin_cases j <;> simp [FP.tsys, FP.tri, T4A.TSys.rs, T4A.TSys.rt, FP.tus, FP.tut, FP.vtx]

lemma tri_inj (τ : P.Tri) (j : Fin 3) (τ' : P.Tri) (j' : Fin 3) (h : P.tri τ j = P.tri τ' j') :
    τ = τ' ∧ j = j' := by
  rcases τ with ⟨p, κ⟩ | ⟨a, l⟩ <;> rcases τ' with ⟨p', κ'⟩ | ⟨a', l'⟩ <;> simp only [FP.tri] at h
  · by_cases h1 : κ = 0 ∧ j = 0 <;> by_cases h2 : κ' = 0 ∧ j' = 0 <;> simp [h1, h2, Subtype.ext_iff] at h ⊢
    · obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨rfl, rfl⟩ := h2
      exact h
    · tauto
  · by_cases h1 : κ = 0 ∧ j = 0 <;> simp [h1, Subtype.ext_iff] at h
  · by_cases h1 : κ' = 0 ∧ j' = 0 <;> simp [h1, Subtype.ext_iff] at h
  · have h' := Subtype.mk.inj (Sum.inr.inj h)
    exact ⟨(Prod.mk.inj h').1, (Prod.mk.inj h').2⟩

lemma tri_D (τ : P.Tri) (j : Fin 3) (p : DA D) (h : P.tri τ j = .inl p) :
    τ = .inl (p, 0) ∧ j = 0 := by
  rcases τ with ⟨q, κ⟩ | ⟨a, l⟩ <;> simp only [FP.tri] at h
  · by_cases h1 : κ = 0 ∧ j = 0
    · simp [h1] at h
      obtain ⟨rfl, rfl⟩ := h1
      simp [h]
    · simp [h1] at h
  · simp at h

lemma third_aux (τ : P.Tri) (j : Fin 3) (p : DA D)
    (h : P.tsys.tri τ j = .inl p) :
    ∃ w : Fin P.H ⊕ Lam P.r, P.tsys.rt (P.tsys.tri τ (j + 1)) = .inr w := by
  obtain ⟨rfl, rfl⟩ := tri_D P τ j p h
  exact ⟨.inr (.inl (P.col p)), by simp [FP.tsys, FP.tri, T4A.TSys.rt, FP.tut, FP.vtx]⟩

lemma xcnt_self (a : P.V) : P.xcnt a a = 0 := by simp [FP.xcnt]

lemma xcnt_XX (x y : X) : P.xcnt (.inl x) (.inl y) = 0 := by
  unfold FP.xcnt; split_ifs <;> rfl

lemma xcnt_pos {a b : P.V} (h : 0 < P.xcnt a b) :
    (∃ n : P.Tn, P.tus n = a ∨ P.tut n = a) ∧ (∃ n : P.Tn, P.tus n = b ∨ P.tut n = b) := by
  have h1 : 0 < P.tcnt a b ∨ 0 < P.tcnt b a := by
    by_cases hab : a = b
    · subst hab; simp [FP.xcnt] at h
    · simp only [FP.xcnt, hab, if_false] at h
      rcases a with x | z | l <;> rcases b with y | z' | l' <;>
        first | (simp at h; done) | (left; simp at h; split_ifs at h <;> omega) | (left; simpa using h) | (right; simp at h; omega)
  rcases h1 with h1 | h1
  · obtain ⟨n, hn⟩ := Finset.card_pos.mp h1
    simp only [mem_filter, mem_univ, true_and] at hn
    exact ⟨⟨n, Or.inl hn.1⟩, ⟨n, Or.inr hn.2⟩⟩
  · obtain ⟨n, hn⟩ := Finset.card_pos.mp h1
    simp only [mem_filter, mem_univ, true_and] at hn
    exact ⟨⟨n, Or.inr hn.2⟩, ⟨n, Or.inl hn.1⟩⟩

lemma tn_noXX (n : P.Tn) : ¬ ((∃ x, P.tus n = .inl x) ∧ (∃ y, P.tut n = .inl y)) := by
  obtain ⟨⟨τ, j⟩, hq⟩ := n
  rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  rcases τ with ⟨p, κ⟩ | ⟨a, l⟩
  · fin_cases κ <;> fin_cases j <;>
      first | exact hq ⟨rfl, rfl⟩ | simp [FP.tus, FP.tut, FP.vtx] at hx hy
  · fin_cases j <;> simp [FP.tus, FP.tut, FP.vtx] at hx hy

lemma tn_xend (n : P.Tn) (x : X) (h : P.tus n = .inl x ∨ P.tut n = .inl x) :
    ∃ p : DA D, p.1.1 = x ∨ p.1.2 = x := by
  obtain ⟨⟨τ, j⟩, hq⟩ := n
  rcases τ with ⟨p, κ⟩ | ⟨a, l⟩
  · refine ⟨p, ?_⟩
    fin_cases κ <;> fin_cases j <;>
      simp [FP.tus, FP.tut, FP.vtx] at h ⊢ <;> tauto
  · fin_cases j <;> simp [FP.tus, FP.tut, FP.vtx] at h

lemma ne_aux (u : P.U) : P.us u ≠ P.ut u := by
  rcases u with ⟨⟨τ, j⟩, hq⟩ | ⟨e, i⟩
  · rcases τ with ⟨p, κ⟩ | ⟨a, l⟩
    · fin_cases κ <;> fin_cases j <;>
        first | exact absurd ⟨rfl, rfl⟩ hq | simp [FP.us, FP.ut, FP.tus, FP.tut, FP.vtx]
    · have hne := FP.tl_ne_hd P a
      fin_cases j <;> cases l <;> simp [FP.us, FP.ut, FP.tus, FP.tut, FP.vtx, FP.ru, FP.rv, hne, hne.symm]
  · intro h
    have : e.1 = e.2 := h
    have h0 : P.xcnt e.1 e.2 = 0 := by rw [← this]; exact xcnt_self P _
    have := i.2
    omega

lemma tri_eq_name (τ : P.Tri) (j : Fin 3) (n : P.Tn) :
    P.tri τ j = .inr n ↔ (τ, j) = n.1 := by
  obtain ⟨⟨τ', j'⟩, hq⟩ := n
  rcases τ with ⟨p, κ⟩ | ⟨a, l⟩
  · by_cases h1 : κ = 0 ∧ j = 0
    · have e : P.tri (.inl (p, κ)) j = .inl p := by simp [FP.tri, h1]
      rw [e]
      refine iff_of_false (by simp) ?_
      intro h
      apply hq
      have h' : (Sum.inl (p, κ), j) = (τ', j') := h
      rw [← h']
      exact h1
    · simp [FP.tri, h1, Subtype.ext_iff]
  · simp [FP.tri, Subtype.ext_iff]

/-- the triangle system of `sysF` is valid -/
theorem valid_tsys (hirr : ∀ p : DA D, p.1.1 ≠ p.1.2) : P.tsys.Valid where
  cyc := tri_cyc P
  inj := tri_inj P
  surjU := fun n => ⟨n.1.1, n.1.2, (tri_eq_name P _ _ n).mpr rfl⟩
  surjE := fun p => ⟨.inl (p, 0), 0, tri_inl_D P p⟩
  third := third_aux P
  ne := fun n => ne_aux P (.inl n)
  noXX := fun n => tn_noXX P n
  neE := hirr
  xend := fun n x hx => tn_xend P n x hx

end ValidF

/-! ### Counting selected names -/
section CountSel
variable {X : Type} [Fintype X] {D : X → X → Prop} (P : FP X D)

/-- number of name slots of triangle `τ` running `a → b` -/
def FP.cs (τ : P.Tri) (a b : P.V) : ℕ :=
  #(Finset.univ.filter fun j : Fin 3 => ¬ P.isD (τ, j) ∧ P.vtx τ j = a ∧ P.vtx τ (j + 1) = b)

/-- number of selected names `a → b`, as a sum over the selected triangles -/
def FP.Ncnt (Sel : Finset P.Tri) (a b : P.V) : ℕ := ∑ τ ∈ Sel, P.cs τ a b

lemma card_sel (Sel : Finset P.Tri) (a b : P.V) :
    #(Finset.univ.filter fun u : P.Tn => P.tsys.usel Sel u ∧ P.tus u = a ∧ P.tut u = b) =
      P.Ncnt Sel a b := by
  have h1 : ∀ n : P.Tn, (P.tsys.usel Sel n ∧ P.tus n = a ∧ P.tut n = b) ↔
      (n.1.1 ∈ Sel ∧ P.vtx n.1.1 n.1.2 = a ∧ P.vtx n.1.1 (n.1.2 + 1) = b) := by
    intro n
    have : P.tsys.usel Sel n ↔ n.1.1 ∈ Sel := by
      constructor
      · rintro ⟨τ, hτ, j, hj⟩
        have h := (tri_eq_name P τ j n).mp hj
        have h' : τ = n.1.1 := congrArg Prod.fst h
        rw [← h']; exact hτ
      · intro hn
        exact ⟨n.1.1, hn, n.1.2, (tri_eq_name P _ _ n).mpr rfl⟩
    rw [this]; rfl
  rw [Finset.card_filter]
  simp only [h1]
  unfold FP.Ncnt FP.cs
  rw [← Finset.sum_subtype (Finset.univ.filter fun q : P.Tri × Fin 3 => ¬ P.isD q)
    (fun q => by simp) (fun q => if (q.1 ∈ Sel ∧ P.vtx q.1 q.2 = a ∧ P.vtx q.1 (q.2 + 1) = b) then 1 else 0)]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have : ∑ τ ∈ Sel, #(Finset.univ.filter fun j : Fin 3 =>
      ¬ P.isD (τ, j) ∧ P.vtx τ j = a ∧ P.vtx τ (j + 1) = b) =
      ∑ τ : P.Tri, if τ ∈ Sel then #(Finset.univ.filter fun j : Fin 3 =>
        ¬ P.isD (τ, j) ∧ P.vtx τ j = a ∧ P.vtx τ (j + 1) = b) else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [this]
  apply Finset.sum_congr rfl
  intro τ _
  by_cases hτ : τ ∈ Sel
  · simp only [hτ, if_true, true_and, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : P.isD (τ, j) <;> simp [h]
  · simp [hτ]

lemma cs_eq (τ : P.Tri) (a b : P.V) : P.cs τ a b =
    ∑ j : Fin 3, if (¬ P.isD (τ, j) ∧ P.vtx τ j = a ∧ P.vtx τ (j + 1) = b) then 1 else 0 := by
  rw [FP.cs, Finset.card_filter]

lemma cs_in0 (p : DA D) (a b : P.V) : P.cs (.inl (p, 0)) a b =
    (if (Sum.inl p.1.2 : P.V) = a ∧ (Sum.inr (Sum.inr (Sum.inl (P.col p))) : P.V) = b then 1 else 0) +
    (if (Sum.inr (Sum.inr (Sum.inl (P.col p))) : P.V) = a ∧ (Sum.inl p.1.1 : P.V) = b then 1 else 0) := by
  rw [cs_eq, Fin.sum_univ_three]
  simp [FP.isD, FP.vtx]

lemma cs_in1 (p : DA D) (a b : P.V) : P.cs (.inl (p, 1)) a b =
    (if (Sum.inl p.1.2 : P.V) = a ∧ (Sum.inr (Sum.inl (P.g p.1.2)) : P.V) = b then 1 else 0) +
    (if (Sum.inr (Sum.inl (P.g p.1.2)) : P.V) = a ∧ (Sum.inr (Sum.inr (Sum.inl (P.col p))) : P.V) = b then 1 else 0) +
    (if (Sum.inr (Sum.inr (Sum.inl (P.col p))) : P.V) = a ∧ (Sum.inl p.1.2 : P.V) = b then 1 else 0) := by
  rw [cs_eq, Fin.sum_univ_three]
  simp [FP.isD, FP.vtx]

lemma cs_in2 (p : DA D) (a b : P.V) : P.cs (.inl (p, 2)) a b =
    (if (Sum.inr (Sum.inl (P.g p.1.1)) : P.V) = a ∧ (Sum.inl p.1.1 : P.V) = b then 1 else 0) +
    (if (Sum.inl p.1.1 : P.V) = a ∧ (Sum.inr (Sum.inr (Sum.inl (P.col p))) : P.V) = b then 1 else 0) +
    (if (Sum.inr (Sum.inr (Sum.inl (P.col p))) : P.V) = a ∧ (Sum.inr (Sum.inl (P.g p.1.1)) : P.V) = b then 1 else 0) := by
  rw [cs_eq, Fin.sum_univ_three]
  simp [FP.isD, FP.vtx]

lemma cs_rt (α : P.Sk) (l : Lam P.r) (a b : P.V) : P.cs (.inr (α, l)) a b =
    (if (Sum.inr (Sum.inl (FP.ru α l)) : P.V) = a ∧ (Sum.inr (Sum.inl (FP.rv α l)) : P.V) = b then 1 else 0) +
    (if (Sum.inr (Sum.inl (FP.rv α l)) : P.V) = a ∧ (Sum.inr (Sum.inr l) : P.V) = b then 1 else 0) +
    (if (Sum.inr (Sum.inr l) : P.V) = a ∧ (Sum.inr (Sum.inl (FP.ru α l)) : P.V) = b then 1 else 0) := by
  rw [cs_eq, Fin.sum_univ_three]
  simp [FP.isD, FP.vtx]

/-- the selection: input triangles of `J`, real routing triangles `(a, i)` with `a ∈ fr i`,
dummy routing triangles `(a, j)` with `a ∈ gr j` -/
def FP.selF (J : Finset (DA D)) (fr gr : Fin P.r → Finset (Fin 6 × Fin P.H)) : Finset P.Tri :=
  Finset.univ.filter fun τ => match τ with
    | .inl (p, _) => p ∈ J
    | .inr (a, .inl i) => a.1 ∈ fr i
    | .inr (a, .inr j) => a.1 ∈ gr j

lemma Ncnt_selF (J : Finset (DA D)) (fr gr : Fin P.r → Finset (Fin 6 × Fin P.H)) (a b : P.V) :
    P.Ncnt (P.selF J fr gr) a b =
      (∑ p ∈ J, (P.cs (.inl (p, 0)) a b + P.cs (.inl (p, 1)) a b + P.cs (.inl (p, 2)) a b)) +
      (∑ i : Fin P.r, ∑ α : P.Sk, if α.1 ∈ fr i then P.cs (.inr (α, .inl i)) a b else 0) +
      (∑ j : Fin P.r, ∑ α : P.Sk, if α.1 ∈ gr j then P.cs (.inr (α, .inr j)) a b else 0) := by
  unfold FP.Ncnt FP.selF
  rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, Fintype.sum_sum_type]
  rw [add_assoc]
  congr 1
  · calc _ = ∑ x : DA D, if x ∈ J then (P.cs (Sum.inl (x, 0)) a b + P.cs (Sum.inl (x, 1)) a b +
          P.cs (Sum.inl (x, 2)) a b) else 0 :=
        Finset.sum_congr rfl (fun x _ => by by_cases hx : x ∈ J <;> simp [hx])
      _ = _ := by rw [Finset.sum_ite_mem, Finset.univ_inter]
  · rw [Finset.sum_add_distrib]
    congr 1 <;> convert Finset.sum_comm

lemma sumSk (F : Finset (Fin 6 × Fin P.H)) (hF : F ⊆ P.Earc) (ψ : Fin 6 × Fin P.H → ℕ) :
    ∑ α : P.Sk, (if α.1 ∈ F then ψ α.1 else 0) = ∑ a ∈ F, ψ a := by
  rw [Finset.sum_coe_sort P.Earc (fun a => if a ∈ F then ψ a else 0), Finset.sum_ite_mem,
    Finset.inter_eq_right.mpr hF]

section Pairs
variable (J : Finset (DA D)) (fr gr : Fin P.r → Finset (Fin 6 × Fin P.H))
  (hf : ∀ i, fr i ⊆ P.Earc) (hg : ∀ i, gr i ⊆ P.Earc)
include hf hg

lemma N_BL (z : Fin P.H) (i : Fin P.r) :
    P.Ncnt (P.selF J fr gr) (.inr (.inl z)) (.inr (.inr (.inl i))) =
      #(J.filter fun p => P.g p.1.2 = z ∧ P.col p = i) +
      #((fr i).filter fun a => P.π a.1 a.2 = z) := by
  rw [Ncnt_selF]
  simp only [cs_in0, cs_in1, cs_in2, cs_rt]
  simp [FP.ru, FP.rv]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
  simp only [and_true, true_and]
  rw [← Finset.univ_eq_attach, Finset.card_filter]
  convert sumSk P (fr i) (hf i) (fun a => if P.π a.1 a.2 = z then 1 else 0) <;> rfl

lemma N_LB (z : Fin P.H) (i : Fin P.r) :
    P.Ncnt (P.selF J fr gr) (.inr (.inr (.inl i))) (.inr (.inl z)) =
      #(J.filter fun p => P.col p = i ∧ P.g p.1.1 = z) +
      #((fr i).filter fun a => a.2 = z) := by
  rw [Ncnt_selF]
  simp only [cs_in0, cs_in1, cs_in2, cs_rt]
  simp [FP.ru, FP.rv]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
  simp only [and_true, true_and]
  rw [← Finset.univ_eq_attach, Finset.card_filter]
  convert sumSk P (fr i) (hf i) (fun a => if a.2 = z then 1 else 0) <;> rfl

lemma N_BD (z : Fin P.H) (j : Fin P.r) :
    P.Ncnt (P.selF J fr gr) (.inr (.inl z)) (.inr (.inr (.inr j))) =
      #((gr j).filter fun a => a.2 = z) := by
  rw [Ncnt_selF]
  simp only [cs_in0, cs_in1, cs_in2, cs_rt]
  simp [FP.ru, FP.rv]
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
  simp only [and_true, true_and]
  rw [← Finset.univ_eq_attach, Finset.card_filter]
  convert sumSk P (gr j) (hg j) (fun a => if a.2 = z then 1 else 0) <;> rfl

lemma N_DB (z : Fin P.H) (j : Fin P.r) :
    P.Ncnt (P.selF J fr gr) (.inr (.inr (.inr j))) (.inr (.inl z)) =
      #((gr j).filter fun a => P.π a.1 a.2 = z) := by
  rw [Ncnt_selF]
  simp only [cs_in0, cs_in1, cs_in2, cs_rt]
  simp [FP.ru, FP.rv]
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
  simp only [and_true, true_and]
  rw [← Finset.univ_eq_attach, Finset.card_filter]
  convert sumSk P (gr j) (hg j) (fun a => if P.π a.1 a.2 = z then 1 else 0) <;> rfl

lemma N_XL (x : X) (i : Fin P.r) :
    P.Ncnt (P.selF J fr gr) (.inl x) (.inr (.inr (.inl i))) =
      #(J.filter fun p => p.1.2 = x ∧ P.col p = i) + #(J.filter fun p => p.1.1 = x ∧ P.col p = i) := by
  rw [Ncnt_selF]
  simp only [cs_in0, cs_in1, cs_in2, cs_rt]
  simp [FP.ru, FP.rv]
  rw [Finset.sum_add_distrib, Finset.card_filter, Finset.card_filter]

lemma N_LX (x : X) (i : Fin P.r) :
    P.Ncnt (P.selF J fr gr) (.inr (.inr (.inl i))) (.inl x) =
      #(J.filter fun p => P.col p = i ∧ p.1.1 = x) + #(J.filter fun p => P.col p = i ∧ p.1.2 = x) := by
  rw [Ncnt_selF]
  simp only [cs_in0, cs_in1, cs_in2, cs_rt]
  simp [FP.ru, FP.rv]
  rw [Finset.sum_add_distrib, Finset.card_filter, Finset.card_filter]

lemma N_XB (x : X) (z : Fin P.H) :
    P.Ncnt (P.selF J fr gr) (.inl x) (.inr (.inl z)) =
      #(J.filter fun p => p.1.2 = x ∧ P.g p.1.2 = z) := by
  rw [Ncnt_selF]
  simp only [cs_in0, cs_in1, cs_in2, cs_rt]
  simp [FP.ru, FP.rv]

lemma N_BX (x : X) (z : Fin P.H) :
    P.Ncnt (P.selF J fr gr) (.inr (.inl z)) (.inl x) =
      #(J.filter fun p => P.g p.1.1 = z ∧ p.1.1 = x) := by
  rw [Ncnt_selF]
  simp only [cs_in0, cs_in1, cs_in2, cs_rt]
  simp [FP.ru, FP.rv]

lemma N_BB (z z' : Fin P.H) :
    P.Ncnt (P.selF J fr gr) (.inr (.inl z)) (.inr (.inl z')) =
      ∑ i : Fin P.r, #((fr i).filter fun a => a.2 = z ∧ P.π a.1 a.2 = z') +
      ∑ j : Fin P.r, #((gr j).filter fun a => P.π a.1 a.2 = z ∧ a.2 = z') := by
  rw [Ncnt_selF]
  simp only [cs_in0, cs_in1, cs_in2, cs_rt]
  simp [FP.ru, FP.rv]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.univ_eq_attach, Finset.card_filter]
    convert sumSk P (fr i) (hf i) (fun a => if a.2 = z ∧ P.π a.1 a.2 = z' then 1 else 0) <;> rfl
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.univ_eq_attach, Finset.card_filter]
    convert sumSk P (gr i) (hg i) (fun a => if P.π a.1 a.2 = z ∧ a.2 = z' then 1 else 0) <;> rfl

lemma N_XX (x y : X) : P.Ncnt (P.selF J fr gr) (.inl x) (.inl y) = 0 := by
  rw [Ncnt_selF]
  simp only [cs_in0, cs_in1, cs_in2, cs_rt]
  simp [FP.ru, FP.rv]
  trace_state

lemma N_XD (x : X) (j : Fin P.r) : P.Ncnt (P.selF J fr gr) (.inl x) (.inr (.inr (.inr j))) = 0 := by
  rw [Ncnt_selF]
  simp only [cs_in0, cs_in1, cs_in2, cs_rt]
  simp [FP.ru, FP.rv]
  trace_state

lemma N_DX (x : X) (j : Fin P.r) : P.Ncnt (P.selF J fr gr) (.inr (.inr (.inr j))) (.inl x) = 0 := by
  rw [Ncnt_selF]
  simp only [cs_in0, cs_in1, cs_in2, cs_rt]
  simp [FP.ru, FP.rv]
  trace_state

lemma N_LL (l l' : Lam P.r) : P.Ncnt (P.selF J fr gr) (.inr (.inr l)) (.inr (.inr l')) = 0 := by
  rw [Ncnt_selF]
  simp only [cs_in0, cs_in1, cs_in2, cs_rt]
  simp [FP.ru, FP.rv]
  trace_state

end Pairs

lemma double_count (fr gr : Fin P.r → Finset (Fin 6 × Fin P.H))
    (hf : ∀ i, fr i ⊆ P.Earc) (hg : ∀ i, gr i ⊆ P.Earc)
    (hFG : ∀ a ∈ P.Earc, #(univ.filter fun j : Fin P.r => a ∈ gr j) = #(univ.filter fun i : Fin P.r => a ∈ fr i))
    (ψ : Fin 6 × Fin P.H → Prop) [DecidablePred ψ] :
    ∑ i : Fin P.r, #((fr i).filter ψ) = ∑ j : Fin P.r, #((gr j).filter ψ) := by
  have key : ∀ F : Fin P.r → Finset (Fin 6 × Fin P.H), (∀ i, F i ⊆ P.Earc) →
      ∑ i : Fin P.r, #((F i).filter ψ) =
        ∑ a ∈ P.Earc.filter ψ, #(univ.filter fun i : Fin P.r => a ∈ F i) := by
    intro F hF
    have h1 : ∀ i, #((F i).filter ψ) = ∑ a ∈ P.Earc.filter ψ, if a ∈ F i then 1 else 0 := by
      intro i
      rw [← Finset.card_filter]
      congr 1
      ext a
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨hF i h1, h2⟩, h1⟩
      · rintro ⟨⟨_, h2⟩, h1⟩; exact ⟨h1, h2⟩
    simp only [h1]
    rw [Finset.sum_comm]
    simp only [Finset.card_filter]
  rw [key fr hf, key gr hg]
  exact Finset.sum_congr rfl fun a ha => (hFG a (Finset.mem_filter.mp ha).1).symm

section BalSec
variable (J : Finset (DA D)) (fr gr : Fin P.r → Finset (Fin 6 × Fin P.H))

/-- hypotheses on the routing -/
structure RouteOK : Prop where
  hf : ∀ i, fr i ⊆ P.Earc
  hg : ∀ i, gr i ⊆ P.Earc
  hJ : ∀ x, #(J.filter fun p => p.1.1 = x) = #(J.filter fun p => p.1.2 = x)
  net_f : ∀ i z, ((#((fr i).filter fun a => a.2 = z) : ℕ) : ℤ) - #((fr i).filter fun a => P.π a.1 a.2 = z) =
    (#(J.filter fun p => P.g p.1.2 = z ∧ P.col p = i) : ℕ) - #(J.filter fun p => P.col p = i ∧ P.g p.1.1 = z)
  net_g : ∀ j z, #((gr j).filter fun a => a.2 = z) = #((gr j).filter fun a => P.π a.1 a.2 = z)
  fg : ∀ a ∈ P.Earc, #(univ.filter fun j : Fin P.r => a ∈ gr j) = #(univ.filter fun i : Fin P.r => a ∈ fr i)

section
variable {P J fr gr} (h : RouteOK P J fr gr)
include h

lemma E_XB (x : X) (z : Fin P.H) :
    P.Ncnt (P.selF J fr gr) (.inl x) (.inr (.inl z)) = P.Ncnt (P.selF J fr gr) (.inr (.inl z)) (.inl x) := by
  rw [N_XB P J fr gr h.hf h.hg, N_BX P J fr gr h.hf h.hg]
  by_cases hz : P.g x = z
  · have e1 : (J.filter fun p => p.1.2 = x ∧ P.g p.1.2 = z) = J.filter fun p => p.1.2 = x :=
      Finset.filter_congr fun p _ => by
        constructor
        · exact fun h => h.1
        · intro h1; exact ⟨h1, by rw [h1]; exact hz⟩
    have e2 : (J.filter fun p => P.g p.1.1 = z ∧ p.1.1 = x) = J.filter fun p => p.1.1 = x :=
      Finset.filter_congr fun p _ => by
        constructor
        · exact fun h => h.2
        · intro h1; exact ⟨by rw [h1]; exact hz, h1⟩
    rw [e1, e2, h.hJ x]
  · have e1 : (J.filter fun p => p.1.2 = x ∧ P.g p.1.2 = z) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun p _ hp => hz (by rw [← hp.1]; exact hp.2)
    have e2 : (J.filter fun p => P.g p.1.1 = z ∧ p.1.1 = x) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun p _ hp => hz (by rw [← hp.2]; exact hp.1)
    rw [e1, e2]

lemma E_XL (x : X) (i : Fin P.r) :
    P.Ncnt (P.selF J fr gr) (.inl x) (.inr (.inr (.inl i))) =
      P.Ncnt (P.selF J fr gr) (.inr (.inr (.inl i))) (.inl x) := by
  rw [N_XL P J fr gr h.hf h.hg, N_LX P J fr gr h.hf h.hg, add_comm]
  congr 1 <;> exact congrArg _ (Finset.filter_congr fun p _ => and_comm)

lemma E_BL (z : Fin P.H) (i : Fin P.r) :
    P.Ncnt (P.selF J fr gr) (.inr (.inl z)) (.inr (.inr (.inl i))) =
      P.Ncnt (P.selF J fr gr) (.inr (.inr (.inl i))) (.inr (.inl z)) := by
  rw [N_BL P J fr gr h.hf h.hg, N_LB P J fr gr h.hf h.hg]
  have := h.net_f i z
  omega

lemma E_BD (z : Fin P.H) (j : Fin P.r) :
    P.Ncnt (P.selF J fr gr) (.inr (.inl z)) (.inr (.inr (.inr j))) =
      P.Ncnt (P.selF J fr gr) (.inr (.inr (.inr j))) (.inr (.inl z)) := by
  rw [N_BD P J fr gr h.hf h.hg, N_DB P J fr gr h.hf h.hg]
  exact h.net_g j z

lemma E_BB (z z' : Fin P.H) :
    P.Ncnt (P.selF J fr gr) (.inr (.inl z)) (.inr (.inl z')) =
      P.Ncnt (P.selF J fr gr) (.inr (.inl z')) (.inr (.inl z)) := by
  rw [N_BB P J fr gr h.hf h.hg, N_BB P J fr gr h.hf h.hg]
  have d1 := double_count P fr gr h.hf h.hg h.fg (fun a => a.2 = z ∧ P.π a.1 a.2 = z')
  have d2 := double_count P fr gr h.hf h.hg h.fg (fun a => P.π a.1 a.2 = z ∧ a.2 = z')
  have c1 : ∀ F : Fin P.r → Finset (Fin 6 × Fin P.H), ∀ u v : Fin P.H,
      ∑ j : Fin P.r, #((F j).filter fun a => P.π a.1 a.2 = u ∧ a.2 = v) =
      ∑ j : Fin P.r, #((F j).filter fun a => a.2 = v ∧ P.π a.1 a.2 = u) :=
    fun F u v => Finset.sum_congr rfl fun j _ => congrArg _ (Finset.filter_congr fun a _ => and_comm)
  have e1 := c1 fr z z'
  have e2 := c1 gr z' z
  omega

theorem N_symm (a b : P.V) :
    P.Ncnt (P.selF J fr gr) a b = P.Ncnt (P.selF J fr gr) b a := by
  have hf := h.hf
  have hg := h.hg
  rcases a with x | z | i | j <;> rcases b with y | z' | i' | j'
  · rw [N_XX P J fr gr hf hg, N_XX P J fr gr hf hg]
  · exact E_XB h x z'
  · exact E_XL h x i'
  · rw [N_XD P J fr gr hf hg, N_DX P J fr gr hf hg]
  · exact (E_XB h y z).symm
  · exact E_BB h z z'
  · exact E_BL h z i'
  · exact E_BD h z j'
  · exact (E_XL h y i).symm
  · exact (E_BL h z' i).symm
  · exact (N_LL P J fr gr hf hg (.inl i) (.inl i')).trans (N_LL P J fr gr hf hg (.inl i') (.inl i)).symm
  · exact (N_LL P J fr gr hf hg (.inl i) (.inr j')).trans (N_LL P J fr gr hf hg (.inr j') (.inl i)).symm
  · rw [N_DX P J fr gr hf hg, N_XD P J fr gr hf hg]
  · exact (E_BD h z' j).symm
  · exact (N_LL P J fr gr hf hg (.inr j) (.inl i')).trans (N_LL P J fr gr hf hg (.inl i') (.inr j)).symm
  · exact (N_LL P J fr gr hf hg (.inr j) (.inr j')).trans (N_LL P J fr gr hf hg (.inr j') (.inr j)).symm

/-- the selection is balanced -/
theorem bal_selF : P.tsys.Bal (P.selF J fr gr) := by
  intro a b _
  have := (card_sel P (P.selF J fr gr) a b).trans ((N_symm h a b).trans (card_sel P (P.selF J fr gr) b a).symm)
  convert this using 5 <;> first | rfl | (congr 1; ext (u : P.Tn); simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Iff.rfl)
end

end BalSec

end CountSel

/-! ### The gadget slots -/
section GS
variable {X : Type} [Fintype X] {D : X → X → Prop} (P : FP X D)

/-- slots: terminal and extra names; digons are given by `Dig` -/
@[reducible] def FP.gsys (hirr : ∀ p : DA D, p.1.1 ≠ p.1.2) (Dig : Finset (P.U × P.U))
    (hDig : ∀ d ∈ Dig, P.ut d.1 = P.us d.2 ∧ P.ut d.2 = P.us d.1) :
    T4FLink.Build.GSys P.tsys where
  S := P.U
  ss := P.us
  st := P.ut
  name := Sum.inl
  name_inj := Sum.inl_injective
  ss_name := fun _ => rfl
  st_name := fun _ => rfl
  Dg := Dig
  dg := hDig
  ne := ne_aux P
  noXX := by
    rintro (u | ⟨e, i⟩)
    · exact tn_noXX P u
    · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      have h1 : e.1 = .inl x := hx
      have h2 : e.2 = .inl y := hy
      have h0 : P.xcnt e.1 e.2 = 0 := by rw [h1, h2]; exact xcnt_XX P x y
      have := i.2
      omega
  xend := by
    rintro (u | ⟨e, i⟩) x hx
    · exact tn_xend P u x hx
    · have hpos : 0 < P.xcnt e.1 e.2 := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
      obtain ⟨h1, h2⟩ := xcnt_pos P hpos
      rcases hx with hx | hx
      · have : e.1 = .inl x := hx
        rw [this] at h1
        obtain ⟨n, hn⟩ := h1
        exact tn_xend P n x hn
      · have : e.2 = .inl x := hx
        rw [this] at h2
        obtain ⟨n, hn⟩ := h2
        exact tn_xend P n x hn

end GS

section RouteEx0
variable {X : Type} [Fintype X] {D : X → X → Prop} (P : FP X D)

lemma sum_fiber_H (J : Finset (DA D)) (f : DA D → X) (z : Fin P.H) :
    #(J.filter fun p => P.g (f p) = z) =
      ∑ x ∈ univ.filter (fun x => P.g x = z), #(J.filter fun p => f p = x) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := univ.filter fun x => P.g x = z)]
  · apply Finset.sum_congr rfl
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    congr 1
    ext p
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by rw [h3, hx]⟩, h3⟩
  · intro p hp
    simp only [Finset.mem_coe, mem_filter] at hp
    simpa using hp.2

lemma sum_bucket {α : Type} (s : Finset α) (f : α → Fin P.H) (q : α → Prop) [DecidablePred q] :
    ∑ z : Fin P.H, #(s.filter fun p => f p = z ∧ q p) = #(s.filter q) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (s := s.filter q) (t := univ) (fun _ _ => mem_univ _)]
  apply Finset.sum_congr rfl
  intro z _
  congr 1
  ext p
  simp only [mem_filter]
  tauto

lemma sum_labels {α : Type} (s : Finset α) (c : α → Fin P.r) :
    ∑ i : Fin P.r, #(s.filter fun p => c p = i) = #s := by
  rw [Finset.card_eq_sum_card_fiberwise (f := c) (s := s) (t := univ) (fun _ _ => mem_univ _)]

/-- the colouring is a proper colouring in the sense of buckets -/
def ColOK : Prop := ∀ p p' : DA D, p ≠ p' → P.col p = P.col p' →
  P.g p.1.2 ≠ P.g p'.1.2 ∧ P.g p.1.1 ≠ P.g p'.1.1

lemma card_head_le (hc : ColOK P) (J : Finset (DA D)) (z : Fin P.H) (i : Fin P.r) :
    #(J.filter fun p => P.g p.1.2 = z ∧ P.col p = i) ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp p' hp'
  simp only [mem_filter] at hp hp'
  by_contra hne
  exact (hc p p' hne (hp.2.2.trans hp'.2.2.symm)).1 (hp.2.1.trans hp'.2.1.symm)

lemma card_tail_le (hc : ColOK P) (J : Finset (DA D)) (z : Fin P.H) (i : Fin P.r) :
    #(J.filter fun p => P.col p = i ∧ P.g p.1.1 = z) ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp p' hp'
  simp only [mem_filter] at hp hp'
  by_contra hne
  exact (hc p p' hne (hp.2.1.trans hp'.2.1.symm)).2 (hp.2.2.trans hp'.2.2.symm)

/-- **routing**: for a balanced `J`, the flows of `Flow.route_expander` give a `RouteOK` -/
theorem routing_exists (hc : ColOK P)
    (hE : ∀ z, Flow.net (fun p : Fin 6 × Fin P.H => p.2) (fun p => P.π p.1 p.2) P.Earc z = 0)
    (hexp : ∀ S : Finset (Fin P.H), 2 * S.card ≤ Fintype.card (Fin P.H) →
      (S.card : ℤ) ≤ Flow.cut (fun p : Fin 6 × Fin P.H => p.2) (fun p => P.π p.1 p.2) P.Earc S)
    (J : Finset (DA D))
    (hJ : ∀ x, #(J.filter fun p => p.1.1 = x) = #(J.filter fun p => p.1.2 = x)) :
    ∃ fr gr : Fin P.r → Finset (Fin 6 × Fin P.H), RouteOK P J fr gr := by
  set b : Fin P.r → Fin P.H → ℤ := fun i z =>
    (#(J.filter fun p => P.g p.1.2 = z ∧ P.col p = i) : ℤ) -
      #(J.filter fun p => P.col p = i ∧ P.g p.1.1 = z) with hb
  have hb1 : ∀ i ∈ (univ : Finset (Fin P.r)), ∀ z, |b i z| ≤ 1 := by
    intro i _ z
    have h1 := card_head_le P hc J z i
    have h2 := card_tail_le P hc J z i
    simp only [hb]
    rw [abs_le]
    constructor <;> omega
  have hsum : ∀ i ∈ (univ : Finset (Fin P.r)), ∑ z, b i z = 0 := by
    intro i _
    simp only [hb, Finset.sum_sub_distrib]
    have e1 := sum_bucket P J (fun p => P.g p.1.2) (fun p => P.col p = i)
    have e2 := sum_bucket P J (fun p => P.g p.1.1) (fun p => P.col p = i)
    have e3 : ∀ z, #(J.filter fun p => P.col p = i ∧ P.g p.1.1 = z) =
        #(J.filter fun p => P.g p.1.1 = z ∧ P.col p = i) := fun z =>
      congrArg _ (Finset.filter_congr fun p _ => and_comm)
    have h : ∑ z : Fin P.H, #(J.filter fun p => P.g p.1.2 = z ∧ P.col p = i) =
        ∑ z : Fin P.H, #(J.filter fun p => P.col p = i ∧ P.g p.1.1 = z) := by
      rw [e1, Finset.sum_congr rfl (fun z _ => e3 z), e2]
    rw [sub_eq_zero, ← Nat.cast_sum, ← Nat.cast_sum, h]
  have hbal : ∀ z, ∑ i ∈ (univ : Finset (Fin P.r)), b i z = 0 := by
    intro z
    simp only [hb, Finset.sum_sub_distrib]
    have h1 : ∑ i : Fin P.r, #(J.filter fun p => P.g p.1.2 = z ∧ P.col p = i) =
        #(J.filter fun p => P.g p.1.2 = z) := by
      rw [← sum_labels P (J.filter fun p => P.g p.1.2 = z) P.col]
      exact Finset.sum_congr rfl fun i _ => by rw [Finset.filter_filter]
    have h2 : ∑ i : Fin P.r, #(J.filter fun p => P.col p = i ∧ P.g p.1.1 = z) =
        #(J.filter fun p => P.g p.1.1 = z) := by
      rw [← sum_labels P (J.filter fun p => P.g p.1.1 = z) P.col]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Finset.filter_filter]; exact congrArg _ (Finset.filter_congr fun p _ => and_comm)
    have h3 : #(J.filter fun p => P.g p.1.2 = z) = #(J.filter fun p => P.g p.1.1 = z) := by
      rw [sum_fiber_H P J (fun p => p.1.2) z, sum_fiber_H P J (fun p => p.1.1) z]
      exact (Finset.sum_congr rfl fun x _ => hJ x).symm
    rw [sub_eq_zero, ← Nat.cast_sum, ← Nat.cast_sum, h1, h2, h3]
  obtain ⟨fr, gr, hf, hnf, hg, hng, hfg⟩ := Flow.route_expander
    (fun p : Fin 6 × Fin P.H => p.2) (fun p => P.π p.1 p.2) P.Earc hE hexp
    (univ : Finset (Fin P.r)) (univ : Finset (Fin P.r)) le_rfl b hb1 hsum hbal
  refine ⟨fr, gr, ⟨hf, hg, hJ, ?_, ?_, ?_⟩⟩
  · intro i z
    have := hnf i (mem_univ i) z
    rw [Flow.net_eq_card] at this
    simpa [hb] using this
  · intro j z
    have := hng j z
    rw [Flow.net_eq_card] at this
    simpa using (by omega : _)
  · intro a ha
    simpa using hfg a ha

end RouteEx0

section Main
variable {X : Type} [Fintype X] {D : X → X → Prop} (P : FP X D)

lemma usel_iff (Sel : Finset P.Tri) (n : P.Tn) : P.tsys.usel Sel n ↔ n.1.1 ∈ Sel := by
  constructor
  · rintro ⟨τ, hτ, j, hj⟩
    have h := (tri_eq_name P τ j n).mp hj
    have h' : τ = n.1.1 := congrArg Prod.fst h
    rw [← h']; exact hτ
  · intro hn
    exact ⟨n.1.1, hn, n.1.2, (tri_eq_name P _ _ n).mpr rfl⟩

lemma selF_inputs (J : Finset (DA D)) (fr gr : Fin P.r → Finset (Fin 6 × Fin P.H)) (p : DA D) :
    (∃ τ ∈ P.selF J fr gr, ∃ j, P.tsys.tri τ j = .inl p) ↔ p ∈ J := by
  constructor
  · rintro ⟨τ, hτ, j, hj⟩
    obtain ⟨rfl, rfl⟩ := tri_D P τ j p hj
    simpa [FP.selF] using hτ
  · intro hp
    exact ⟨.inl (p, 0), by simpa [FP.selF] using hp, 0, tri_inl_D P p⟩

/-- **F4 → `Circ.GoodMu μ`**: `sysF` with a family `Dig` of digons whose degrees fit under `μ`
and which matches the unused slots of every routed selection (`hPM`, proved link by link by F5)
gives a circulation family with multiplicity `μ`. -/
theorem sysF_goodMu (hirr : ∀ p : DA D, p.1.1 ≠ p.1.2) (hc : ColOK P)
    (hE : ∀ z, Flow.net (fun p : Fin 6 × Fin P.H => p.2) (fun p => P.π p.1 p.2) P.Earc z = 0)
    (hexp : ∀ S : Finset (Fin P.H), 2 * S.card ≤ Fintype.card (Fin P.H) →
      (S.card : ℤ) ≤ Flow.cut (fun p : Fin 6 × Fin P.H => p.2) (fun p => P.π p.1 p.2) P.Earc S)
    (Dig : Finset (P.U × P.U)) (hDig : ∀ d ∈ Dig, P.ut d.1 = P.us d.2 ∧ P.ut d.2 = P.us d.1)
    (μ : ℕ) (hμ : 1 ≤ μ)
    (hmult : ∀ s : (P.gsys hirr Dig hDig).S,
      (if ∃ u, (P.gsys hirr Dig hDig).name u = s then 1 else 0) +
        #((P.gsys hirr Dig hDig).Dg.filter fun d => d.1 = s ∨ d.2 = s) ≤ μ)
    (hPM : ∀ (J : Finset (DA D)) (fr gr : Fin P.r → Finset (Fin 6 × Fin P.H)), RouteOK P J fr gr →
      ∃ Mt ⊆ (P.gsys hirr Dig hDig).Dg, ∀ s : (P.gsys hirr Dig hDig).S,
        #(Mt.filter fun d => d.1 = s ∨ d.2 = s) =
          if ∃ u, (P.gsys hirr Dig hDig).name u = s ∧ P.tsys.usel (P.selF J fr gr) u then 0 else 1)
    (m : ℕ) (β C : ℝ)
    (hdeg : ∀ x : X ⊕ (Fin P.H ⊕ Lam P.r),
      (#(univ.filter fun a : DA D ⊕ P.U => (P.gsys hirr Dig hDig).build.src a = x) +
        #(univ.filter fun a : DA D ⊕ P.U => (P.gsys hirr Dig hDig).build.tgt a = x) : ℝ) ≤
        C * (m : ℝ) ^ (1 - β / 4))
    (hW : (Fintype.card (Fin P.H ⊕ Lam P.r) : ℝ) ≤ C * (m : ℝ) ^ (1 - β / 4)) :
    (T4T.toCirc (P.gsys hirr Dig hDig).build).GoodMu μ m β C := by
  refine T4FLink.Build.goodMu_of_gsys (valid_tsys P hirr) (P.gsys hirr Dig hDig) μ hμ (by convert hmult) ?_ m β C
    (fun x => by convert hdeg x) hW
  intro J hJ
  obtain ⟨fr, gr, hR⟩ := routing_exists P hc hE hexp J hJ
  exact ⟨P.selF J fr gr, selF_inputs P J fr gr, by convert hPM J fr gr hR⟩

end Main

end SysF

end
end OverfullExplicit.Palette.T4F
