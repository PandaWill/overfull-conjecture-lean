import OverfullExplicit.Palette.T8A

/-!
# Piece facts at `K = 10`

A piece is a balanced set `A` of at most `15` allowed formal arcs.  The class digraph `A → B → colour → A`
is a 3-cycle, so balance forces `n_A = n_B = n_c = #A / 3 ≤ 5` arcs per class.  Hence the original edges
`JE` underlying the piece form `≤ 5` edges (`≤ 10` ordered pairs), the colour edges `JC` at most `10`
pairs, and the set of vertices with a `J`-colour edge has `≤ 10` elements (so `K = 10` in `t7_pathD`,
versus `K = 30` from `J_size`).
-/

namespace OverfullExplicit.Palette

open Finset
open scoped Classical

noncomputable section
namespace T8
namespace PieceK

variable {V : Type} [Fintype V] {S : Setting V}

lemma AB_count (u v : V) :
    #(univ.filter fun p : V × V => S.base ((Sum.inl (u, false) : FV V S.Δ), (Sum.inl (v, true) : FV V S.Δ)) =
      some (Sum.inl s(p.1, p.2))) ≤ 2 := by
  have e : (univ.filter fun p : V × V => S.base ((Sum.inl (u, false) : FV V S.Δ), (Sum.inl (v, true) : FV V S.Δ)) =
      some (Sum.inl s(p.1, p.2))) ⊆ {(u, v), (v, u)} := by
    intro p hp
    simp only [mem_filter, mem_univ, true_and, Setting.base, Option.some.injEq, Sum.inl.injEq,
      Sym2.eq_iff] at hp
    simp only [mem_insert, mem_singleton, Prod.ext_iff]
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨h1.symm, h2.symm⟩
    · right; exact ⟨h2.symm, h1.symm⟩
  exact (card_le_card e).trans card_le_two

lemma arc_JE_count {a : FV V S.Δ × FV V S.Δ} (h : S.Arc a) :
    #(univ.filter fun p : V × V => S.base a = some (Sum.inl s(p.1, p.2))) ≤
      if cls a.1 = 0 then 2 else 0 := by
  rcases a with ⟨(⟨u, (_ | _)⟩ | d), (⟨v, (_ | _)⟩ | e)⟩
  all_goals first
    | (exfalso; simp [Setting.Arc] at h; done)
    | (simpa [cls] using AB_count (S := S) u v)
    | (simp [Setting.base, cls])

lemma C_count (v : V) (k : Fin S.Δ) :
    #(univ.filter fun p : V × Fin S.Δ => (some (Sum.inr (v, k)) : Option (Sym2 V ⊕ (V × Fin S.Δ))) =
      some (Sum.inr (p.1, p.2))) ≤ 1 := by
  have e : (univ.filter fun p : V × Fin S.Δ => (some (Sum.inr (v, k)) : Option (Sym2 V ⊕ (V × Fin S.Δ))) =
      some (Sum.inr (p.1, p.2))) ⊆ {(v, k)} := by
    intro p hp
    obtain ⟨p1, p2⟩ := p
    simp only [mem_filter, mem_univ, true_and, Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at hp
    simp only [mem_singleton, Prod.mk.injEq]
    exact ⟨hp.1.symm, hp.2.symm⟩
  exact (card_le_card e).trans (by simp)

lemma arc_JC_count {a : FV V S.Δ × FV V S.Δ} (h : S.Arc a) :
    #(univ.filter fun p : V × Fin S.Δ => S.base a = some (Sum.inr (p.1, p.2))) ≤
      if cls a.1 = 0 then 0 else 1 := by
  rcases a with ⟨(⟨u, (_ | _)⟩ | d), (⟨v, (_ | _)⟩ | e)⟩
  all_goals first
    | (exfalso; simp [Setting.Arc] at h; done)
    | (simpa [cls, Setting.base] using C_count (S := S) u e)
    | (simpa [cls, Setting.base] using C_count (S := S) v d)
    | (simp [Setting.base, cls])

/-- sum of the per-arc counts: `#JE ≤ 2 n_A` -/
lemma JE_le (A : Finset (FV V S.Δ × FV V S.Δ)) (hA : ∀ a ∈ A, S.Arc a) :
    #(univ.filter fun p : V × V => JE S A p.1 p.2) ≤ 2 * #(A.filter fun a => cls a.1 = 0) := by
  have h1 : (univ.filter fun p : V × V => JE S A p.1 p.2) ⊆
      A.biUnion (fun a => univ.filter fun p : V × V => S.base a = some (Sum.inl s(p.1, p.2))) := by
    intro p hp
    simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hp ⊢
    exact hp
  refine (card_le_card h1).trans (card_biUnion_le.trans ?_)
  calc ∑ a ∈ A, #(univ.filter fun p : V × V => S.base a = some (Sum.inl s(p.1, p.2)))
      ≤ ∑ a ∈ A, (if cls a.1 = 0 then 2 else 0) := sum_le_sum fun a ha => arc_JE_count (hA a ha)
    _ = 2 * #(A.filter fun a => cls a.1 = 0) := by
        rw [← sum_filter_add_sum_filter_not A (fun a => cls a.1 = 0)]
        rw [sum_congr rfl (fun a ha => if_pos (mem_filter.1 ha).2),
          sum_congr rfl (fun a ha => if_neg (mem_filter.1 ha).2)]
        simp [mul_comm]

lemma JC_le (A : Finset (FV V S.Δ × FV V S.Δ)) (hA : ∀ a ∈ A, S.Arc a) :
    #(univ.filter fun p : V × Fin S.Δ => JC S A p.1 p.2) ≤ #(A.filter fun a => ¬ cls a.1 = 0) := by
  have h1 : (univ.filter fun p : V × Fin S.Δ => JC S A p.1 p.2) ⊆
      A.biUnion (fun a => univ.filter fun p : V × Fin S.Δ => S.base a = some (Sum.inr (p.1, p.2))) := by
    intro p hp
    simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hp ⊢
    exact hp
  refine (card_le_card h1).trans (card_biUnion_le.trans ?_)
  calc ∑ a ∈ A, #(univ.filter fun p : V × Fin S.Δ => S.base a = some (Sum.inr (p.1, p.2)))
      ≤ ∑ a ∈ A, (if cls a.1 = 0 then 0 else 1) := sum_le_sum fun a ha => arc_JC_count (hA a ha)
    _ = #(A.filter fun a => ¬ cls a.1 = 0) := by
        rw [← sum_filter_add_sum_filter_not A (fun a => cls a.1 = 0)]
        rw [sum_congr rfl (fun a ha => if_pos (mem_filter.1 ha).2),
          sum_congr rfl (fun a ha => if_neg (mem_filter.1 ha).2)]
        simp

lemma fiber_sum (A : Finset (FV V S.Δ × FV V S.Δ)) (f : FV V S.Δ × FV V S.Δ → FV V S.Δ) (k : ℕ) :
    ∑ x : FV V S.Δ, (if cls x = k then #(A.filter fun a => f a = x) else 0) =
      #(A.filter fun a => cls (f a) = k) := by
  rw [← sum_filter]
  rw [card_eq_sum_card_fiberwise (f := f) (t := univ.filter fun x : FV V S.Δ => cls x = k)]
  · refine sum_congr rfl fun b hb => ?_
    have hbk : cls b = k := (mem_filter.1 hb).2
    congr 1
    ext a
    simp only [mem_filter]
    constructor
    · rintro ⟨ha, h⟩; exact ⟨⟨ha, by rw [h]; exact hbk⟩, h⟩
    · rintro ⟨⟨ha, _⟩, h⟩; exact ⟨ha, h⟩
  · intro a ha
    simp only [mem_coe, mem_filter, mem_univ, true_and] at ha ⊢
    exact ha.2

/-- the class counts of a balanced set of arcs: `n_{k+1} = n_k` (indices mod 3) -/
lemma class_counts (A : Finset (FV V S.Δ × FV V S.Δ)) (hA : ∀ a ∈ A, S.Arc a) (hb : S.FBal A) (k : ℕ) :
    #(A.filter fun a => cls a.1 = k) = #(A.filter fun a => cls a.2 = k) := by
  rw [← fiber_sum A Prod.fst k, ← fiber_sum A Prod.snd k]
  refine sum_congr rfl fun x _ => ?_
  rw [hb x]

lemma class_succ (A : Finset (FV V S.Δ × FV V S.Δ)) (hA : ∀ a ∈ A, S.Arc a) (k : ℕ) (hk : k < 3) :
    #(A.filter fun a => cls a.2 = k) = #(A.filter fun a => cls a.1 = (k + 2) % 3) := by
  congr 1
  ext a
  simp only [mem_filter]
  constructor
  · rintro ⟨ha, h⟩
    have := (Setting.Arc_cls S (a := a.1) (b := a.2) (hA a ha)).1
    refine ⟨ha, ?_⟩
    have := cls_lt a.1
    omega
  · rintro ⟨ha, h⟩
    have := (Setting.Arc_cls S (a := a.1) (b := a.2) (hA a ha)).1
    refine ⟨ha, ?_⟩
    omega

/-- **`K = 10` piece facts.**  A balanced set `A` of allowed formal arcs with `#A ≤ 15` has `≤ 10` ordered
original-edge pairs, `≤ 10` colour-edge pairs, and `≤ 10` vertices with a colour edge. -/
theorem piece_J_le (A : Finset (FV V S.Δ × FV V S.Δ)) (hA : ∀ a ∈ A, S.Arc a) (hb : S.FBal A)
    (h15 : #A ≤ 15) :
    #(univ.filter fun p : V × V => JE S A p.1 p.2) ≤ 10 ∧
    #(univ.filter fun p : V × Fin S.Δ => JC S A p.1 p.2) ≤ 10 ∧
    #(univ.filter fun v : V => ∃ k, JC S A v k) ≤ 10 := by
  have c0 := class_counts A hA hb 0
  have c1 := class_counts A hA hb 1
  have c2 := class_counts A hA hb 2
  have s0 := class_succ A hA 0 (by norm_num)
  have s1 := class_succ A hA 1 (by norm_num)
  have s2 := class_succ A hA 2 (by norm_num)
  norm_num at s0 s1 s2
  have htot : #A = #(A.filter fun a => cls a.1 = 0) + #(A.filter fun a => cls a.1 = 1) +
      #(A.filter fun a => cls a.1 = 2) := by
    rw [card_eq_sum_card_fiberwise (f := fun a => cls a.1) (t := range 3)]
    · simp [sum_range_succ]
    · intro a ha
      simp only [mem_coe, mem_range]
      exact cls_lt a.1
  have hn : #(A.filter fun a => cls a.1 = 0) ≤ 5 := by omega
  have hcomp : #(A.filter fun a => cls a.1 = 0) + #(A.filter fun a => ¬ cls a.1 = 0) = #A :=
    card_filter_add_card_filter_not _
  have hE := JE_le A hA
  have hC := JC_le A hA
  have hX : #(univ.filter fun v : V => ∃ k, JC S A v k) ≤
      #(univ.filter fun p : V × Fin S.Δ => JC S A p.1 p.2) := by
    refine (card_le_card (t := (univ.filter fun p : V × Fin S.Δ => JC S A p.1 p.2).image Prod.fst) ?_).trans
      card_image_le
    intro v hv
    simp only [mem_filter, mem_univ, true_and, mem_image] at hv ⊢
    obtain ⟨k, hk⟩ := hv
    exact ⟨(v, k), hk, rfl⟩
  refine ⟨by omega, by omega, ?_⟩
  exact hX.trans (by omega)

section Pieces
variable {S : Setting V} {E : V → V → Prop} {C' : V → Fin S.Δ → Prop}
variable {c : Circ (FV V S.Δ) (S.lift2 E C')} {ι : Fin c.nW → Fin S.Δ}
variable {tr : Fin c.nR → List (FV V S.Δ × FV V S.Δ)} {m : ℕ} {β C : ℝ} {μ : ℕ}

/-- `K = 10` for the pieces of `TrailsG` -/
theorem piece_K10_G {ψ : Fin c.nW → FV V S.Δ} (hS : S.Sub E C') (hG : c.GoodMu μ m β C) {gT : ℝ}
    (hT : S.TrailsG E C' gT c ψ tr) (f : Fin c.nF) :
    #(univ.filter fun p : V × V => JE S (S.piece c tr f) p.1 p.2) ≤ 10 ∧
    #(univ.filter fun p : V × Fin S.Δ => JC S (S.piece c tr f) p.1 p.2) ≤ 10 ∧
    #(univ.filter fun v : V => ∃ k, JC S (S.piece c tr f) v k) ≤ 10 := by
  obtain ⟨h1, -, h3, -, h5⟩ := A2.piece_facts hS hT hG f
  exact piece_J_le _ h1 h3 h5

end Pieces

end PieceK
end T8
end
end OverfullExplicit.Palette
