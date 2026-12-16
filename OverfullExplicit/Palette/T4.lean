import OverfullExplicit.Palette.T3

/-!
# Absorber chain, part 2: T4 (circulation extension, CFS2 Lemma 5.2)
-/

namespace OverfullExplicit.Palette

open Finset
open scoped Classical

noncomputable section
namespace T8

/-! ## 4. T4: circulation extension -/
section T4

/-- arcs of an oriented graph `D` -/
abbrev DA {X : Type} (D : X → X → Prop) := {p : X × X // D p.1 p.2}

/-- a directed triangle or digon in an arc-labelled digraph -/
def IsCyc {α Y : Type} (s t : α → Y) (S : Finset α) : Prop :=
  (∃ a b c, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ S = {a, b, c} ∧ t a = s b ∧ t b = s c ∧ t c = s a) ∨
  (∃ a b, a ≠ b ∧ S = {a, b} ∧ t a = s b ∧ t b = s a)

/-- Output of T4: new vertices `Fin nW`, auxiliary arcs `Fin nR` (ends in `X ⊕ Fin nW`), and a
family `mem : Fin nF → Finset (arcs of D ⊕ aux arcs)`. -/
structure Circ (X : Type) (D : X → X → Prop) where
  nW : ℕ
  nR : ℕ
  nF : ℕ
  rs : Fin nR → X ⊕ Fin nW
  rt : Fin nR → X ⊕ Fin nW
  mem : Fin nF → Finset (DA D ⊕ Fin nR)

namespace Circ
variable {X : Type} {D : X → X → Prop} (c : Circ X D)

def src : DA D ⊕ Fin c.nR → X ⊕ Fin c.nW
  | .inl p => .inl p.1.1
  | .inr r => c.rs r
def tgt : DA D ⊕ Fin c.nR → X ⊕ Fin c.nW
  | .inl p => .inl p.1.2
  | .inr r => c.rt r
/-- vertices met by member `f` -/
def verts (f : Fin c.nF) : Finset (X ⊕ Fin c.nW) :=
  (c.mem f).image c.src ∪ (c.mem f).image c.tgt

/-- the conclusions (2), (3) of T4, the degree bound and the size bound for `W`; the arc
multiplicity bound is the parameter `μ` (D1: μ = 4 for T4, 24 for F, 40 for D). -/
def GoodMu [Fintype X] (μ : ℕ) (m : ℕ) (β C : ℝ) : Prop :=
  (∀ a, #{f | a ∈ c.mem f} ≤ μ) ∧
  (∀ p : DA D, ∃! f, Sum.inl p ∈ c.mem f) ∧
  (∀ f (p : DA D), Sum.inl p ∈ c.mem f → ∃ w : Fin c.nW, #(c.mem f) = 3 ∧
      c.verts f = {Sum.inl p.1.1, Sum.inl p.1.2, Sum.inr w}) ∧
  (∀ f, (∀ a ∈ c.mem f, ∃ r, a = Sum.inr r) →
      #((c.verts f).filter fun x => ∃ y, x = Sum.inl y) ≤ 1) ∧
  (∀ f, IsCyc c.src c.tgt (c.mem f)) ∧
  (∀ J : Finset (DA D), (∀ x, #(J.filter fun p => p.1.1 = x) = #(J.filter fun p => p.1.2 = x)) →
    ∃ G : Finset (Fin c.nF), ∀ a, #(G.filter fun f => a ∈ c.mem f) =
      (if (∃ r, a = Sum.inr r) ∨ (∃ p ∈ J, a = Sum.inl p) then 1 else 0)) ∧
  (∀ x, (#{a | c.src a = x} + #{a | c.tgt a = x} : ℝ) ≤ C * (m : ℝ) ^ (1 - β / 4)) ∧
  (c.nW : ℝ) ≤ C * (m : ℝ) ^ (1 - β / 4) ∧
  (∀ f, #(c.verts f) = #(c.mem f)) ∧
  (∀ r x, (c.rs r = Sum.inl x ∨ c.rt r = Sum.inl x) →
    ∃ p : DA D, p.1.1 = x ∨ p.1.2 = x)

end Circ

/-! ## T4A: the slot gadget on one link -/
namespace T4A

end T4A

/-! ## T4A: from a triangle system to a family with digons -/
namespace T4A

section Sys
variable {X W : Type} [Fintype X] [Fintype W] {D : X → X → Prop}

/-- A system of triangles: `U` are auxiliary arc names, each triangle `τ` is a cyclic triple of
references (D-arcs or auxiliary arcs). -/
structure TSys (X W : Type) (D : X → X → Prop) where
  Tri : Type
  U : Type
  [fTri : Fintype Tri]
  [fU : Fintype U]
  us : U → X ⊕ W
  ut : U → X ⊕ W
  tri : Tri → Fin 3 → (DA D ⊕ U)

attribute [instance] TSys.fTri TSys.fU

namespace TSys
variable (T : TSys X W D)

def rs : DA D ⊕ T.U → X ⊕ W
  | .inl p => .inl p.1.1
  | .inr u => T.us u
def rt : DA D ⊕ T.U → X ⊕ W
  | .inl p => .inl p.1.2
  | .inr u => T.ut u

structure Valid : Prop where
  cyc : ∀ τ j, T.rt (T.tri τ j) = T.rs (T.tri τ (j + 1))
  inj : ∀ τ j τ' j', T.tri τ j = T.tri τ' j' → τ = τ' ∧ j = j'
  surjU : ∀ u, ∃ τ j, T.tri τ j = .inr u
  surjE : ∀ p, ∃ τ j, T.tri τ j = .inl p
  third : ∀ τ j p, T.tri τ j = .inl p → ∃ w : W, T.rt (T.tri τ (j + 1)) = .inr w
  ne : ∀ u, T.us u ≠ T.ut u
  noXX : ∀ u, ¬ ((∃ x, T.us u = .inl x) ∧ (∃ y, T.ut u = .inl y))
  neE : ∀ p : DA D, p.1.1 ≠ p.1.2
  xend : ∀ u (x : X), (T.us u = .inl x ∨ T.ut u = .inl x) → ∃ p : DA D, p.1.1 = x ∨ p.1.2 = x

/-- the auxiliary arcs used by the selected triangles -/
def usel (Sel : Finset T.Tri) (u : T.U) : Prop := ∃ τ ∈ Sel, ∃ j, T.tri τ j = .inr u

def Bal (Sel : Finset T.Tri) : Prop :=
  ∀ a b : X ⊕ W, a ≠ b →
    #(univ.filter fun u : T.U => T.usel Sel u ∧ T.us u = a ∧ T.ut u = b) =
    #(univ.filter fun u : T.U => T.usel Sel u ∧ T.us u = b ∧ T.ut u = a)

end TSys

/-- the output: a family of cycles over D-arcs and auxiliary arcs `A` -/
structure CircG (X W : Type) (D : X → X → Prop) where
  A : Type
  Fm : Type
  [fA : Fintype A]
  [fFm : Fintype Fm]
  asrc : A → X ⊕ W
  atgt : A → X ⊕ W
  mem : Fm → Finset (DA D ⊕ A)

attribute [instance] CircG.fA CircG.fFm

namespace CircG
variable (c : CircG X W D)
def src : DA D ⊕ c.A → X ⊕ W
  | .inl p => .inl p.1.1
  | .inr a => c.asrc a
def tgt : DA D ⊕ c.A → X ⊕ W
  | .inl p => .inl p.1.2
  | .inr a => c.atgt a
def verts (f : c.Fm) : Finset (X ⊕ W) := (c.mem f).image c.src ∪ (c.mem f).image c.tgt

end CircG

end Sys

end T4A

namespace T4A

section Build
variable {X W : Type} [Fintype X] [Fintype W] {D : X → X → Prop} (T : TSys X W D)

namespace TSys

variable {T}

lemma fin3_univ (j : Fin 3) : (univ : Finset (Fin 3)) = {j, j + 1, j + 1 + 1} := by
  revert j; decide

lemma fin3_add3 (j : Fin 3) : j + 1 + 1 + 1 = j := by
  revert j; decide

lemma fin3_adj : ∀ a b : Fin 3, a ≠ b → b = a + 1 ∨ a = b + 1 := by decide

end TSys

end Build

end T4A

/-! ## T4B: the concrete triangle system (cube routing network) -/
namespace T4B
open T4A

end T4B

/-! ## T4T: transfer from `CircG` to `Circ` -/
namespace T4T
open T4A

section Transfer
variable {X W : Type} [Fintype X] [Fintype W] {D : X → X → Prop} (c : CircG X W D)

def eW : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
def eA : c.A ≃ Fin (Fintype.card c.A) := Fintype.equivFin c.A
def eF : c.Fm ≃ Fin (Fintype.card c.Fm) := Fintype.equivFin c.Fm

def phi : DA D ⊕ c.A ≃ DA D ⊕ Fin (Fintype.card c.A) := Equiv.sumCongr (Equiv.refl _) (eA c)
def psi (X W : Type) [Fintype W] : X ⊕ W ≃ X ⊕ Fin (Fintype.card W) := Equiv.sumCongr (Equiv.refl _) eW

@[reducible] def toCirc : Circ X D where
  nW := Fintype.card W
  nR := Fintype.card c.A
  nF := Fintype.card c.Fm
  rs := fun r => psi X W (c.asrc ((eA c).symm r))
  rt := fun r => psi X W (c.atgt ((eA c).symm r))
  mem := fun f => (c.mem ((eF c).symm f)).map (phi c).toEmbedding

lemma src_phi (a : DA D ⊕ c.A) : (toCirc c).src (phi c a) = psi X W (c.src a) := by
  cases a with
  | inl p => rfl
  | inr a => simp [Circ.src, toCirc, phi, CircG.src]

lemma tgt_phi (a : DA D ⊕ c.A) : (toCirc c).tgt (phi c a) = psi X W (c.tgt a) := by
  cases a with
  | inl p => rfl
  | inr a => simp [Circ.tgt, toCirc, phi, CircG.tgt]

lemma mem_toCirc (f : Fin (Fintype.card c.Fm)) : (toCirc c).mem f = (c.mem ((eF c).symm f)).map (phi c).toEmbedding := rfl

lemma verts_toCirc (f : Fin (Fintype.card c.Fm)) :
    (toCirc c).verts f = (c.verts ((eF c).symm f)).map (psi X W).toEmbedding := by
  unfold Circ.verts CircG.verts
  rw [mem_toCirc, Finset.map_union]
  congr 1
  · simp only [Finset.map_eq_image, Finset.image_image]
    apply Finset.image_congr
    intro a _
    simp only [Function.comp, Equiv.coe_toEmbedding, src_phi]
  · simp only [Finset.map_eq_image, Finset.image_image]
    apply Finset.image_congr
    intro a _
    simp only [Function.comp, Equiv.coe_toEmbedding, tgt_phi]

lemma psi_eq_inl (y : X ⊕ W) (x : X) : psi X W y = Sum.inl x ↔ y = Sum.inl x := by
  cases y <;> simp [psi]

lemma phi_inl (a : DA D ⊕ c.A) : (∃ r, phi c a = Sum.inr r) ↔ (∃ r, a = Sum.inr r) := by
  cases a <;> simp [phi]

lemma card_filter_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (P : α → Prop) :
    #(univ.filter fun b : β => P (e.symm b)) = #(univ.filter P) := by
  apply Finset.card_equiv e.symm
  intro b
  simp

end Transfer

end T4T

/-! ## T4C: assembly -/
namespace T4C
open T4A T4B T4T

end T4C

end T4
end T8
end

end OverfullExplicit.Palette
