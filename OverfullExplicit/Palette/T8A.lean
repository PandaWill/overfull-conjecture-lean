import OverfullExplicit.Palette.T6A

/-!
# T8 with separate vertex and colour budgets

* `Inv8A`, `step8A`, `iterate8A`: the iteration over the pieces with two saturation thresholds
  `θV`, `θC`, a two-sided forbidden degree `Dg2 … gV gC`, separate bounds `zV`, `zC` on the
  saturated vertex and colour sets, and a total-size budget `TF` on the forbidden graph.
* `cntV_le2 ≤ 8 B_X + 8 gV`, `cntC_le2 ≤ 4 B_X + 4 gC`: the piece counts with the degree `B_X` of
  the old formal vertices of T4 (the new ones are not formal vertices any more) and the two-sided
  trail cap.
* `core8A`: `core8g` with all of the above (no weakening of the colour count), exporting the
  total size `≤ 10 nR + nF · 4K(L+1)` of the absorber.

The trail lemmas of `T8` are restated for `TrailsG` (same proofs).
-/

namespace OverfullExplicit.Palette

open Finset
open scoped Classical

noncomputable section
namespace T8
namespace A2

section PieceFacts8
variable {V : Type} [Fintype V] {S : Setting V} {E : V → V → Prop} {C' : V → Fin S.Δ → Prop}
variable {c : Circ (FV V S.Δ) (S.lift2 E C')} {ψ : Fin c.nW → FV V S.Δ}
variable {tr : Fin c.nR → List (FV V S.Δ × FV V S.Δ)} {m : ℕ} {β C : ℝ} {μ : ℕ}

lemma mem_piece {f : Fin c.nF} {a : FV V S.Δ × FV V S.Δ} :
    a ∈ S.piece c tr f ↔ ∃ α ∈ c.mem f, (match α with | Sum.inl p => a = p.1 | Sum.inr r => a ∈ tr r) := by
  unfold Setting.piece
  rw [mem_biUnion]
  constructor
  · rintro ⟨α, hα, h⟩
    refine ⟨α, hα, ?_⟩
    rcases α with p | r <;> simpa using h
  · rintro ⟨α, hα, h⟩
    refine ⟨α, hα, ?_⟩
    rcases α with p | r <;> simpa using h

lemma lift_base (hS : S.Sub E C') {a a' : FV V S.Δ × FV V S.Δ} (h : S.Arc a) (h' : S.Arc a')
    (hb : S.base a = S.base a') (hl : S.lift E C' a) : S.lift E C' a' := by
  rcases a with ⟨(⟨u, (_ | _)⟩ | d), (⟨v, (_ | _)⟩ | e)⟩ <;>
    rcases a' with ⟨(⟨u', (_ | _)⟩ | d'), (⟨v', (_ | _)⟩ | e')⟩ <;>
    simp only [Setting.base, reduceCtorEq, Option.some.injEq, Sum.inl.injEq, Sum.inr.injEq,
      Prod.mk.injEq, Sym2.eq_iff] at hb <;>
    simp only [Setting.lift, Setting.Arc] at hl h' ⊢ <;> (try simp only [Setting.Arc] at h)
  · rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h', hl.2⟩
    · exact ⟨h', (hS.1 _ _ hl.2).2⟩
  · obtain ⟨rfl, rfl⟩ := hb; exact ⟨h', hl.2⟩
  · obtain ⟨rfl, rfl⟩ := hb; exact ⟨h', hl.2⟩
  · obtain ⟨rfl, rfl⟩ := hb; exact ⟨h', hl.2⟩
  · obtain ⟨rfl, rfl⟩ := hb; exact ⟨h', hl.2⟩

lemma D_unique (hG : c.GoodMu μ m β C) {f : Fin c.nF} {p q : DA (S.lift2 E C')}
    (hp : Sum.inl p ∈ c.mem f) (hq : Sum.inl q ∈ c.mem f) : p = q := by
  by_contra hne
  have hne' : (Sum.inl p : DA (S.lift2 E C') ⊕ Fin c.nR) ≠ Sum.inl q := fun e => hne (Sum.inl.inj e)
  obtain ⟨l, hl1, -, -, -, hl5, -, -⟩ := member_shape hG f
  obtain ⟨hs, ht⟩ := hl5 _ ((hl1 _).2 hp) _ ((hl1 _).2 hq) hne'
  simp only [Circ.src, Circ.tgt, ne_eq, Sum.inl.injEq] at hs ht
  have hG' := hG
  obtain ⟨-, -, h3, -⟩ := hG'
  obtain ⟨w, -, hvf⟩ := h3 f p hp
  have h1 := src_mem_verts hq
  have h2 := tgt_mem_verts hq
  simp only [Circ.src, Circ.tgt] at h1 h2
  rw [hvf] at h1 h2
  simp only [mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false] at h1 h2
  have e1 : (q.1).1 = (p.1).2 := by tauto
  have e2 : (q.1).2 = (p.1).1 := by tauto
  have hp1 : S.Arc (p.1.1, p.1.2) := lift_arc (p.2 : S.lift E C' (p.1.1, p.1.2))
  have hq1 : S.Arc (q.1.1, q.1.2) := lift_arc (q.2 : S.lift E C' (q.1.1, q.1.2))
  rw [e1, e2] at hq1
  have a1 := (Setting.Arc_cls S hp1).1
  have a2 := (Setting.Arc_cls S hq1).1
  have := cls_lt p.1.1
  have := cls_lt p.1.2
  omega

lemma card_le_card_toFinset_len {α : Type} [DecidableEq α] {l : List α} {n : ℕ} (h : l.length ≤ n) :
    #l.toFinset ≤ n := (List.toFinset_card_le l).trans h

lemma piece_facts (hS : S.Sub E C') {gT : ℝ} (hT : S.TrailsG E C' gT c ψ tr) (hG : c.GoodMu μ m β C)
    (f : Fin c.nF) :
    (∀ a ∈ S.piece c tr f, S.Arc a) ∧
    (∀ a ∈ S.piece c tr f, ∀ a' ∈ S.piece c tr f, S.base a = S.base a' → a = a') ∧
    S.FBal (S.piece c tr f) ∧
    (∀ a ∈ S.piece c tr f, ∀ a' ∈ S.piece c tr f, a ≠ a' → Disjoint (S.suppE a) (S.suppE a')) ∧
    #(S.piece c tr f) ≤ 15 := by
  obtain ⟨hinj, h2, h3, h4, h5⟩ := hT
  obtain ⟨cyc, hcyc, hnd, hch, hcl, hmat⟩ := h4 f
  have harc : ∀ a ∈ S.piece c tr f, S.Arc a := by
    intro a ha
    obtain ⟨α, hα, h⟩ := mem_piece.1 ha
    rcases α with p | r
    · simp only at h; subst h; exact lift_arc p.2
    · exact ((h2 r).2.2.2.2.2.2 a h).1
  refine ⟨harc, ?_, ?_, ?_, ?_⟩
  · intro a ha a' ha' hb
    obtain ⟨α, hα, h⟩ := mem_piece.1 ha
    obtain ⟨α', hα', h'⟩ := mem_piece.1 ha'
    rcases α with p | r <;> rcases α' with q | r'
    · simp only at h h'
      subst h; subst h'
      have := D_unique hG hα hα'
      rw [this]
    · simp only at h h'
      subst h
      exfalso
      exact ((h2 r').2.2.2.2.2.2 a' h').2 (lift_base hS (harc _ ha) (harc _ ha') hb (p.2 : S.lift E C' _))
    · simp only at h h'
      subst h'
      exfalso
      exact ((h2 r).2.2.2.2.2.2 a h).2 (lift_base hS (harc _ ha') (harc _ ha) hb.symm (q.2 : S.lift E C' _))
    · by_contra hne
      exact h3 r r' a a' h h' (Or.inr hne) hb
  · rw [← hcyc]; exact fbal_cyc hnd hch hcl
  · intro a ha a' ha' hne
    rw [← hcyc] at ha ha'
    exact hmat a (List.mem_toFinset.1 ha) a' (List.mem_toFinset.1 ha') hne
  · unfold Setting.piece
    refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => 5) ?_).trans ?_)
    · intro α _
      rcases α with p | r
      · simp
      · exact card_le_card_toFinset_len ((h2 r).2.2.1)
    · rw [sum_const, smul_eq_mul]
      have := mem_card_le hG f
      omega

end PieceFacts8

section Main8
variable {V : Type} [Fintype V] {S : Setting V} {E : V → V → Prop} {C' : V → Fin S.Δ → Prop}
variable {c : Circ (FV V S.Δ) (S.lift2 E C')} {ψ : Fin c.nW → FV V S.Δ}
variable {tr : Fin c.nR → List (FV V S.Δ × FV V S.Δ)} {m : ℕ} {β C : ℝ} {μ : ℕ}

lemma auxE_eq : S.auxE c tr = JE S (AllTr c tr) := by
  ext u v
  simp only [Setting.auxE, JE, AllTr, mem_biUnion, mem_univ, true_and, List.mem_toFinset]
  constructor
  · rintro ⟨r, a, ha, hb⟩; exact ⟨a, ⟨r, ha⟩, hb⟩
  · rintro ⟨a, ⟨r, ha⟩, hb⟩; exact ⟨r, a, ha, hb⟩

lemma auxC_eq : S.auxC c tr = JC S (AllTr c tr) := by
  ext u v
  simp only [Setting.auxC, JC, AllTr, mem_biUnion, mem_univ, true_and, List.mem_toFinset]
  constructor
  · rintro ⟨r, a, ha, hb⟩; exact ⟨a, ⟨r, ha⟩, hb⟩
  · rintro ⟨a, ⟨r, ha⟩, hb⟩; exact ⟨r, a, ha, hb⟩

lemma lift_JE (hS : S.Sub E C') {a : FV V S.Δ × FV V S.Δ} (h : S.lift E C' a) {u v : V}
    (hb : S.base a = some (Sum.inl s(u, v))) : E u v := by
  rcases a with ⟨(⟨u', (_ | _)⟩ | d), (⟨v', (_ | _)⟩ | e)⟩ <;>
    simp only [Setting.base, reduceCtorEq, Option.some.injEq, Sum.inl.injEq, Sym2.eq_iff] at hb <;>
    simp only [Setting.lift] at h
  rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h.2
  · exact (hS.1 _ _ h.2).2

lemma lift_JC {a : FV V S.Δ × FV V S.Δ} (h : S.lift E C' a) {v : V} {k : Fin S.Δ}
    (hb : S.base a = some (Sum.inr (v, k))) : C' v k := by
  rcases a with ⟨(⟨u', (_ | _)⟩ | d), (⟨v', (_ | _)⟩ | e)⟩ <;>
    simp only [Setting.base, reduceCtorEq, Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at hb <;>
    simp only [Setting.lift] at h
  · obtain ⟨rfl, rfl⟩ := hb; exact h.2
  · obtain ⟨rfl, rfl⟩ := hb; exact h.2

/-- trail arcs avoid the lift, hence their underlying edges avoid `(E, C')` -/
lemma nlift_JE (hS : S.Sub E C') {a : FV V S.Δ × FV V S.Δ} (hA : S.Arc a) (h : ¬ S.lift E C' a)
    {u v : V} (hb : S.base a = some (Sum.inl s(u, v))) : ¬ E u v := by
  intro hE
  apply h
  rcases a with ⟨(⟨u', (_ | _)⟩ | d), (⟨v', (_ | _)⟩ | e)⟩ <;>
    simp only [Setting.base, reduceCtorEq, Option.some.injEq, Sum.inl.injEq, Sym2.eq_iff] at hb <;>
    simp only [Setting.lift]
  rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hA, hE⟩
  · exact ⟨hA, (hS.1 _ _ hE).2⟩

lemma nlift_JC {a : FV V S.Δ × FV V S.Δ} (hA : S.Arc a) (h : ¬ S.lift E C' a)
    {v : V} {k : Fin S.Δ} (hb : S.base a = some (Sum.inr (v, k))) : ¬ C' v k := by
  intro hE
  apply h
  rcases a with ⟨(⟨u', (_ | _)⟩ | d), (⟨v', (_ | _)⟩ | e)⟩ <;>
    simp only [Setting.base, reduceCtorEq, Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at hb <;>
    simp only [Setting.lift]
  · obtain ⟨rfl, rfl⟩ := hb; exact ⟨hA, hE⟩
  · obtain ⟨rfl, rfl⟩ := hb; exact ⟨hA, hE⟩

lemma trail_arc {gT : ℝ} (hT : S.TrailsG E C' gT c ψ tr) {a : FV V S.Δ × FV V S.Δ}
    (ha : a ∈ AllTr c tr) : S.Arc a ∧ ¬ S.lift E C' a := by
  obtain ⟨-, h2, -⟩ := hT
  simp only [AllTr, mem_biUnion, mem_univ, true_and, List.mem_toFinset] at ha
  obtain ⟨r, hr⟩ := ha
  exact (h2 r).2.2.2.2.2.2 a hr

lemma pcs_eq {f : ℕ} (h : f < c.nF) : pcs S c tr f = S.piece c tr ⟨f, h⟩ := dif_pos h

lemma J_size (A : Finset (FV V S.Δ × FV V S.Δ)) :
    #(univ.filter fun p : V × V => JE S A p.1 p.2) +
      #(univ.filter fun p : V × Fin S.Δ => JC S A p.1 p.2) ≤ 2 * #A := by
  classical
  have h1 : (univ.filter fun p : V × V => JE S A p.1 p.2) ⊆
      A.biUnion (fun a => univ.filter fun p : V × V => S.base a = some (Sum.inl s(p.1, p.2))) := by
    intro p hp
    simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hp ⊢
    exact hp
  have h2 : (univ.filter fun p : V × Fin S.Δ => JC S A p.1 p.2) ⊆
      A.biUnion (fun a => univ.filter fun p : V × Fin S.Δ => S.base a = some (Sum.inr (p.1, p.2))) := by
    intro p hp
    simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hp ⊢
    exact hp
  have h3 := card_le_card h1
  have h4 := card_le_card h2
  have h5 := card_biUnion_le (s := A) (t := fun a => univ.filter fun p : V × V => S.base a = some (Sum.inl s(p.1, p.2)))
  have h6 := card_biUnion_le (s := A) (t := fun a => univ.filter fun p : V × Fin S.Δ => S.base a = some (Sum.inr (p.1, p.2)))
  have key : ∀ a : FV V S.Δ × FV V S.Δ,
      #(univ.filter fun p : V × V => S.base a = some (Sum.inl s(p.1, p.2))) +
      #(univ.filter fun p : V × Fin S.Δ => S.base a = some (Sum.inr (p.1, p.2))) ≤ 2 := by
    intro a
    rcases hb : S.base a with _ | (z | ⟨v, k⟩)
    · simp
    · induction z using Sym2.ind with
      | _ x y =>
        have e : (univ.filter fun p : V × V => (some (Sum.inl s(x, y)) : Option (Sym2 V ⊕ (V × Fin S.Δ))) = some (Sum.inl s(p.1, p.2))
            : Finset (V × V)) ⊆ {(x, y), (y, x)} := by
          intro p hp
          simp only [mem_filter, mem_univ, true_and, Option.some.injEq, Sum.inl.injEq,
            Sym2.eq_iff] at hp
          simp only [mem_insert, mem_singleton, Prod.ext_iff]
          tauto
        have e2 := card_le_card e
        have e3 : #({(x, y), (y, x)} : Finset (V × V)) ≤ 2 := card_le_two
        have hC : (univ.filter fun p : V × Fin S.Δ => (some (Sum.inl s(x, y)) : Option (Sym2 V ⊕ (V × Fin S.Δ))) = some (Sum.inr (p.1, p.2))
            : Finset (V × Fin S.Δ)) = ∅ := by
          ext p; simp
        rw [hC, card_empty, add_zero]
        exact e2.trans e3
    · have e : (univ.filter fun p : V × Fin S.Δ => (some (Sum.inr (v, k)) : Option (Sym2 V ⊕ (V × Fin S.Δ))) = some (Sum.inr (p.1, p.2))
          : Finset (V × Fin S.Δ)) ⊆ {(v, k)} := by
        intro p hp
        obtain ⟨p1, p2⟩ := p
        simp only [mem_filter, mem_univ, true_and, Option.some.injEq, Sum.inr.injEq,
          Prod.mk.injEq] at hp
        simp only [mem_singleton, Prod.mk.injEq]
        exact ⟨hp.1.symm, hp.2.symm⟩
      have e2 := card_le_card e
      have hC : (univ.filter fun p : V × V => (some (Sum.inr (v, k)) : Option (Sym2 V ⊕ (V × Fin S.Δ))) = some (Sum.inl s(p.1, p.2))
            : Finset (V × V)) = ∅ := by
        ext p; simp
      rw [hC, card_empty, zero_add]
      have : #({(v, k)} : Finset (V × Fin S.Δ)) = 1 := card_singleton _
      omega
  have h7 : ∑ a ∈ A, (#(univ.filter fun p : V × V => S.base a = some (Sum.inl s(p.1, p.2))) +
      #(univ.filter fun p : V × Fin S.Δ => S.base a = some (Sum.inr (p.1, p.2)))) ≤ ∑ a ∈ A, 2 :=
    sum_le_sum fun a _ => key a
  rw [sum_add_distrib, sum_const, smul_eq_mul] at h7
  omega

lemma base_inc_E {a : FV V S.Δ × FV V S.Δ} (h : S.Arc a) {v w : V}
    (hb : S.base a = some (Sum.inl s(v, w))) :
    a.1 = Sum.inl (v, false) ∨ a.2 = Sum.inl (v, true) := by
  rcases a with ⟨(⟨u', (_ | _)⟩ | d), (⟨v', (_ | _)⟩ | e)⟩ <;>
    simp only [Setting.base, reduceCtorEq, Option.some.injEq, Sum.inl.injEq, Sym2.eq_iff] at hb <;>
    simp only
  rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

lemma base_inc_C {a : FV V S.Δ × FV V S.Δ} {v : V} {k : Fin S.Δ}
    (hb : S.base a = some (Sum.inr (v, k))) :
    (a.1 = Sum.inl (v, true) ∨ a.2 = Sum.inl (v, false)) ∧ (a.1 = Sum.inr k ∨ a.2 = Sum.inr k) := by
  rcases a with ⟨(⟨u', (_ | _)⟩ | d), (⟨v', (_ | _)⟩ | e)⟩ <;>
    simp only [Setting.base, reduceCtorEq, Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at hb <;>
    simp only
  · obtain ⟨rfl, rfl⟩ := hb; simp
  · obtain ⟨rfl, rfl⟩ := hb; simp

lemma piece_cases {f : Fin c.nF} {a : FV V S.Δ × FV V S.Δ} (ha : a ∈ S.piece c tr f) :
    S.lift E C' a ∨ a ∈ AllTr c tr := by
  obtain ⟨α, hα, hmatch⟩ := mem_piece.1 ha
  rcases α with p | r
  · left
    simp only at hmatch
    subst hmatch
    exact p.2
  · right
    simp only at hmatch
    simp only [AllTr, mem_biUnion, mem_univ, true_and, List.mem_toFinset]
    exact ⟨r, hmatch⟩

lemma hJ_piece (hS : S.Sub E C') (hG : c.GoodMu μ m β C) {gT : ℝ} (hT : S.TrailsG E C' gT c ψ tr)
    {f : ℕ} (hf : f < c.nF) :
    S.Sub (JE S (pcs S c tr f)) (JC S (pcs S c tr f)) ∧ S.Bal (JE S (pcs S c tr f)) (JC S (pcs S c tr f)) ∧
    (∀ u v w, JE S (pcs S c tr f) u v → JE S (pcs S c tr f) u w → v = w) ∧
    #(univ.filter fun p : V × V => JE S (pcs S c tr f) p.1 p.2) +
      #(univ.filter fun p : V × Fin S.Δ => JC S (pcs S c tr f) p.1 p.2) ≤ 30 ∧
    (∀ u v, JE S (pcs S c tr f) u v → E u v ∨ S.auxE c tr u v) ∧
    (∀ v k, JC S (pcs S c tr f) v k → C' v k ∨ S.auxC c tr v k) := by
  rw [pcs_eq hf]
  obtain ⟨hA, hb, hF, hm, hsz⟩ := piece_facts hS hT hG ⟨f, hf⟩
  refine ⟨J_sub hA, J_bal hA hb hF, JE_match hA hm, ?_, ?_, ?_⟩
  · have := J_size (S := S) (S.piece c tr ⟨f, hf⟩)
    omega
  · rintro u v ⟨a, ha, hbs⟩
    rcases piece_cases ha with h | h
    · exact Or.inl (lift_JE hS h hbs)
    · right; rw [auxE_eq]; exact ⟨a, h, hbs⟩
  · rintro v k ⟨a, ha, hbs⟩
    rcases piece_cases ha with h | h
    · exact Or.inl (lift_JC h hbs)
    · right; rw [auxC_eq]; exact ⟨a, h, hbs⟩

lemma arc_base_some {a : FV V S.Δ × FV V S.Δ} (h : S.Arc a) : S.base a ≠ none := by
  rcases a with ⟨(⟨u', (_ | _)⟩ | d), (⟨v', (_ | _)⟩ | e)⟩ <;>
    simp_all [Setting.Arc, Setting.base]

lemma mem_altsE_iff {a : FV V S.Δ × FV V S.Δ} {u v : V} :
    a ∈ S.altsE u v ↔ S.Arc a ∧ S.base a = some (Sum.inl s(u, v)) := by
  unfold Setting.altsE
  rw [mem_filter]
  rcases a with ⟨(⟨u', (_ | _)⟩ | d), (⟨v', (_ | _)⟩ | e)⟩ <;>
    simp [Setting.Arc, Setting.base, Sym2.eq_iff, Prod.ext_iff] <;> tauto

lemma mem_altsC_iff {a : FV V S.Δ × FV V S.Δ} {v : V} {k : Fin S.Δ} :
    a ∈ S.altsC v k ↔ S.Arc a ∧ S.base a = some (Sum.inr (v, k)) := by
  unfold Setting.altsC
  rw [mem_filter]
  rcases a with ⟨(⟨u', (_ | _)⟩ | d), (⟨v', (_ | _)⟩ | e)⟩ <;>
    simp [Setting.Arc, Setting.base, Prod.ext_iff] <;> tauto

lemma A_base_inj {J1 : V → V → Prop} {J2 : V → Fin S.Δ → Prop} (hS : S.Sub J1 J2)
    {A : Finset (FV V S.Δ × FV V S.Δ)} (hl : ∀ a ∈ A, S.lift J1 J2 a)
    (hAE : ∀ u v, J1 u v → #(S.altsE u v ∩ A) = 1)
    (hAC : ∀ v k, J2 v k → #(S.altsC v k ∩ A) = 1) :
    ∀ a ∈ A, ∀ a' ∈ A, S.base a = S.base a' → a = a' := by
  intro a ha a' ha' hb
  have harc := lift_arc (hl a ha)
  have harc' := lift_arc (hl a' ha')
  rcases h : S.base a with _ | (z | ⟨v, k⟩)
  · exact absurd h (arc_base_some harc)
  · induction z using Sym2.ind with
    | _ x y =>
      have hJ := lift_JE hS (hl a ha) h
      have h1 := hAE x y hJ
      have m1 : a ∈ S.altsE x y ∩ A := mem_inter.2 ⟨mem_altsE_iff.2 ⟨harc, h⟩, ha⟩
      have m2 : a' ∈ S.altsE x y ∩ A :=
        mem_inter.2 ⟨mem_altsE_iff.2 ⟨harc', hb ▸ h⟩, ha'⟩
      exact card_le_one.1 h1.le a m1 a' m2
  · have hJ := lift_JC (hl a ha) h
    have h1 := hAC v k hJ
    have m1 : a ∈ S.altsC v k ∩ A := mem_inter.2 ⟨mem_altsC_iff.2 ⟨harc, h⟩, ha⟩
    have m2 : a' ∈ S.altsC v k ∩ A :=
      mem_inter.2 ⟨mem_altsC_iff.2 ⟨harc', hb ▸ h⟩, ha'⟩
    exact card_le_one.1 h1.le a m1 a' m2

lemma G_unique {G : Finset (Fin c.nF)} {x : DA (S.lift2 E C') ⊕ Fin c.nR}
    (h : #(G.filter fun f => x ∈ c.mem f) ≤ 1) {i j : Fin c.nF} (hi : i ∈ G) (hj : j ∈ G)
    (hxi : x ∈ c.mem i) (hxj : x ∈ c.mem j) : i = j :=
  card_le_one.1 h i (mem_filter.2 ⟨hi, hxi⟩) j (mem_filter.2 ⟨hj, hxj⟩)

lemma G_le_one {G : Finset (Fin c.nF)} {JJ : Finset (DA (S.lift2 E C'))}
    (hGc : ∀ x : DA (S.lift2 E C') ⊕ Fin c.nR, #(G.filter fun f => x ∈ c.mem f) =
      (if (∃ r, x = Sum.inr r) ∨ (∃ p ∈ JJ, x = Sum.inl p) then 1 else 0))
    (x : DA (S.lift2 E C') ⊕ Fin c.nR) : #(G.filter fun f => x ∈ c.mem f) ≤ 1 := by
  rw [hGc x]; split_ifs <;> simp

lemma inl_in_JJ {G : Finset (Fin c.nF)} {JJ : Finset (DA (S.lift2 E C'))}
    (hGc : ∀ x : DA (S.lift2 E C') ⊕ Fin c.nR, #(G.filter fun f => x ∈ c.mem f) =
      (if (∃ r, x = Sum.inr r) ∨ (∃ p ∈ JJ, x = Sum.inl p) then 1 else 0))
    {i : Fin c.nF} (hi : i ∈ G) {p : DA (S.lift2 E C')} (hp : Sum.inl p ∈ c.mem i) : p ∈ JJ := by
  have h := hGc (Sum.inl p)
  have hpos : 0 < #(G.filter fun f => Sum.inl p ∈ c.mem f) :=
    card_pos.2 ⟨i, mem_filter.2 ⟨hi, hp⟩⟩
  by_contra hn
  have hcn : ¬ ((∃ r, (Sum.inl p : DA (S.lift2 E C') ⊕ Fin c.nR) = Sum.inr r) ∨
      ∃ q ∈ JJ, (Sum.inl p : DA (S.lift2 E C') ⊕ Fin c.nR) = Sum.inl q) := by
    rintro (⟨r, hr⟩ | ⟨q, hq, hqe⟩)
    · exact absurd hr (by simp)
    · exact hn (by rw [Sum.inl.inj hqe]; exact hq)
  rw [h, if_neg hcn] at hpos
  exact lt_irrefl _ hpos

lemma piece_disj (hS : S.Sub E C') {gT : ℝ} (hT : S.TrailsG E C' gT c ψ tr)
    {G : Finset (Fin c.nF)} {JJ : Finset (DA (S.lift2 E C'))}
    (hGc : ∀ x : DA (S.lift2 E C') ⊕ Fin c.nR, #(G.filter fun f => x ∈ c.mem f) =
      (if (∃ r, x = Sum.inr r) ∨ (∃ p ∈ JJ, x = Sum.inl p) then 1 else 0))
    (hJJ : ∀ p ∈ JJ, ∀ q ∈ JJ, S.base p.1 = S.base q.1 → p = q)
    {i j : Fin c.nF} (hi : i ∈ G) (hj : j ∈ G) (hij : i ≠ j)
    {a a' : FV V S.Δ × FV V S.Δ} (ha : a ∈ S.piece c tr i) (ha' : a' ∈ S.piece c tr j) :
    S.base a ≠ S.base a' := by
  obtain ⟨-, h2, h3, -⟩ := hT
  intro hb
  obtain ⟨α, hα, hm⟩ := mem_piece.1 ha
  obtain ⟨α', hα', hm'⟩ := mem_piece.1 ha'
  rcases α with p | r <;> rcases α' with q | r' <;> simp only at hm hm'
  · subst hm; subst hm'
    have hp := inl_in_JJ hGc hi hα
    have hq := inl_in_JJ hGc hj hα'
    have := hJJ p hp q hq hb
    subst this
    exact hij (G_unique (G_le_one hGc _) hi hj hα hα')
  · subst hm
    exact (h2 r').2.2.2.2.2.2 a' hm' |>.2
      (lift_base hS (lift_arc (p.2 : S.lift E C' (p.1.1, p.1.2))) ((h2 r').2.2.2.2.2.2 a' hm').1 hb
        (p.2 : S.lift E C' (p.1.1, p.1.2)))
  · subst hm'
    exact (h2 r).2.2.2.2.2.2 a hm |>.2
      (lift_base hS (lift_arc (q.2 : S.lift E C' (q.1.1, q.1.2))) ((h2 r).2.2.2.2.2.2 a hm).1 hb.symm
        (q.2 : S.lift E C' (q.1.1, q.1.2)))
  · by_cases e : r = r'
    · subst e
      exact hij (G_unique (G_le_one hGc _) hi hj hα hα')
    · exact h3 r r' a a' hm hm' (Or.inl e) hb

lemma lift_mono {J1 : V → V → Prop} {J2 : V → Fin S.Δ → Prop}
    (h1 : ∀ u v, J1 u v → E u v) (h2 : ∀ v k, J2 v k → C' v k)
    {a : FV V S.Δ × FV V S.Δ} (h : S.lift J1 J2 a) : S.lift E C' a := by
  rcases a with ⟨(⟨u', (_ | _)⟩ | d), (⟨v', (_ | _)⟩ | e)⟩ <;>
    simp only [Setting.lift] at h ⊢ <;>
    first | exact h | exact ⟨h.1, h1 _ _ h.2⟩ | exact ⟨h.1, h2 _ _ h.2⟩

/-- the arcs of the pieces of `G` are exactly the arcs of `A` and the trail arcs -/
lemma G_cover {J1 : V → V → Prop} {J2 : V → Fin S.Δ → Prop}
    (h1 : ∀ u v, J1 u v → E u v) (h2 : ∀ v k, J2 v k → C' v k)
    {A : Finset (FV V S.Δ × FV V S.Δ)} (hl : ∀ a ∈ A, S.lift J1 J2 a)
    {G : Finset (Fin c.nF)} {JJ : Finset (DA (S.lift2 E C'))}
    (hJJ : ∀ p : DA (S.lift2 E C'), p ∈ JJ ↔ p.1 ∈ A)
    (hGc : ∀ x : DA (S.lift2 E C') ⊕ Fin c.nR, #(G.filter fun f => x ∈ c.mem f) =
      (if (∃ r, x = Sum.inr r) ∨ (∃ p ∈ JJ, x = Sum.inl p) then 1 else 0))
    (a : FV V S.Δ × FV V S.Δ) :
    (∃ i ∈ G, a ∈ S.piece c tr i) ↔ (a ∈ A ∨ ∃ r, a ∈ tr r) := by
  constructor
  · rintro ⟨i, hi, ha⟩
    obtain ⟨α, hα, hm⟩ := mem_piece.1 ha
    rcases α with p | r
    · left
      simp only at hm
      subst hm
      exact (hJJ p).1 (inl_in_JJ hGc hi hα)
    · right
      exact ⟨r, hm⟩
  · rintro (ha | ⟨r, hr⟩)
    · have hlift := lift_mono h1 h2 (hl a ha)
      set p : DA (S.lift2 E C') := ⟨(a.1, a.2), hlift⟩ with hp
      have hpJ : p ∈ JJ := (hJJ p).2 ha
      have h := hGc (Sum.inl p)
      rw [if_pos (Or.inr ⟨p, hpJ, rfl⟩)] at h
      obtain ⟨i, hi⟩ := card_eq_one.1 h
      have hi' : i ∈ G.filter fun f => Sum.inl p ∈ c.mem f := by rw [hi]; exact mem_singleton_self i
      rw [mem_filter] at hi'
      refine ⟨i, hi'.1, mem_piece.2 ⟨Sum.inl p, hi'.2, ?_⟩⟩
      rfl
    · have h := hGc (Sum.inr r)
      rw [if_pos (Or.inl ⟨r, rfl⟩)] at h
      obtain ⟨i, hi⟩ := card_eq_one.1 h
      have hi' : i ∈ G.filter fun f => Sum.inr r ∈ c.mem f := by rw [hi]; exact mem_singleton_self i
      rw [mem_filter] at hi'
      exact ⟨i, hi'.1, mem_piece.2 ⟨Sum.inr r, hi'.2, hr⟩⟩

lemma decomp8 (hS : S.Sub E C') (hG : c.GoodMu μ m β C) {gT : ℝ} (hT : S.TrailsG E C' gT c ψ tr)
    (c0 : Fin S.Δ) {Re : ℕ → V → V → Prop} {Rc : ℕ → V → Fin S.Δ → Prop}
    (hsubR : ∀ f < c.nF, S.Sub (Re f) (Rc f))
    (hDec : ∀ f < c.nF, S.Dec (Re f) (Rc f) ∧
      S.Dec (fun u v => Re f u v ∨ JE S (pcs S c tr f) u v) (fun v k => Rc f v k ∨ JC S (pcs S c tr f) v k))
    (hav : ∀ f < c.nF, (∀ u v, Re f u v → ¬ E u v ∧ ¬ S.auxE c tr u v) ∧
      (∀ v k, Rc f v k → ¬ C' v k ∧ ¬ S.auxC c tr v k))
    (hdisj : ∀ f < c.nF, ∀ f' < c.nF, f ≠ f' →
      (∀ u v, Re f u v → ¬ Re f' u v) ∧ (∀ v k, Rc f v k → ¬ Rc f' v k))
    {J1 : V → V → Prop} {J2 : V → Fin S.Δ → Prop} (hJS : S.Sub J1 J2) (hJB : S.Bal J1 J2)
    (hJ1 : ∀ u v, J1 u v → E u v) (hJ2 : ∀ v k, J2 v k → C' v k) :
    S.Dec (fun u v => (S.auxE c tr u v ∨ ∃ f < c.nF, Re f u v) ∨ J1 u v)
      (fun v k => (S.auxC c tr v k ∨ ∃ f < c.nF, Rc f v k) ∨ J2 v k) := by
  obtain ⟨A, hAF, hAl, hAE, hAC⟩ := t5_lift S J1 J2 hJS hJB
  obtain ⟨JJ, hJJ⟩ : ∃ JJ : Finset (DA (S.lift2 E C')), ∀ p, p ∈ JJ ↔ p.1 ∈ A :=
    ⟨univ.filter fun p => p.1 ∈ A, by simp⟩
  have hcard : ∀ g : FV V S.Δ × FV V S.Δ → FV V S.Δ, ∀ x : FV V S.Δ,
      #(JJ.filter fun p => g p.1 = x) = #(A.filter fun a => g a = x) := by
    intro g x
    refine card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter] at hp ⊢
      exact ⟨(hJJ p).1 hp.1, hp.2⟩
    · intro p _ q _ h
      exact Subtype.ext h
    · intro a ha
      simp only [mem_filter] at ha
      have hlift := lift_mono hJ1 hJ2 (hAl a ha.1)
      refine ⟨⟨(a.1, a.2), hlift⟩, ?_, rfl⟩
      simp only [mem_filter]
      exact ⟨(hJJ _).2 ha.1, ha.2⟩
  have hbal : ∀ x, #(JJ.filter fun p => p.1.1 = x) = #(JJ.filter fun p => p.1.2 = x) := by
    intro x
    rw [hcard (fun a => a.1) x, hcard (fun a => a.2) x]
    exact hAF x
  have hG' := hG
  obtain ⟨-, -, -, -, -, g6, -⟩ := hG'
  obtain ⟨G, hGc0⟩ := g6 JJ (fun x => by convert hbal x)
  have hGc : ∀ x : DA (S.lift2 E C') ⊕ Fin c.nR, #(G.filter fun f => x ∈ c.mem f) =
      (if (∃ r, x = Sum.inr r) ∨ (∃ p ∈ JJ, x = Sum.inl p) then 1 else 0) := fun x => by
    convert hGc0 x
  have hJJi : ∀ p ∈ JJ, ∀ q ∈ JJ, S.base p.1 = S.base q.1 → p = q := fun p hp q hq hb =>
    Subtype.ext (A_base_inj hJS hAl hAE hAC p.1 ((hJJ p).1 hp) q.1 ((hJJ q).1 hq) hb)
  have hcov := G_cover (c := c) (tr := tr) hJ1 hJ2 hAl hJJ hGc
  obtain ⟨EE, hEE⟩ : ∃ EE : ℕ → V → V → Prop, ∀ i u v, EE i u v ↔ (i < c.nF ∧ (Re i u v ∨
      ((∃ h : i < c.nF, (⟨i, h⟩ : Fin c.nF) ∈ G) ∧ JE S (pcs S c tr i) u v))) :=
    ⟨fun i u v => i < c.nF ∧ (Re i u v ∨
      ((∃ h : i < c.nF, (⟨i, h⟩ : Fin c.nF) ∈ G) ∧ JE S (pcs S c tr i) u v)), fun _ _ _ => Iff.rfl⟩
  obtain ⟨CC, hCC⟩ : ∃ CC : ℕ → V → Fin S.Δ → Prop, ∀ i v k, CC i v k ↔ (i < c.nF ∧ (Rc i v k ∨
      ((∃ h : i < c.nF, (⟨i, h⟩ : Fin c.nF) ∈ G) ∧ JC S (pcs S c tr i) v k))) :=
    ⟨fun i v k => i < c.nF ∧ (Rc i v k ∨
      ((∃ h : i < c.nF, (⟨i, h⟩ : Fin c.nF) ∈ G) ∧ JC S (pcs S c tr i) v k)), fun _ _ _ => Iff.rfl⟩
  have hmain := dec_biUnion (S := S) c0 (range c.nF) EE CC
    (fun i u v h => by
      obtain ⟨hi, h⟩ := (hEE i u v).1 h
      refine (hEE i v u).2 ⟨hi, ?_⟩
      rcases h with h | ⟨hg, h⟩
      · exact Or.inl ((hsubR i hi).1 u v h).2
      · exact Or.inr ⟨hg, JE_symm h⟩)
    (fun i hi => by
      have hi' := mem_range.1 hi
      by_cases hg : ∃ h : i < c.nF, (⟨i, h⟩ : Fin c.nF) ∈ G
      · have e1 : EE i = fun u v => Re i u v ∨ JE S (pcs S c tr i) u v := by
          funext u v; apply propext
          rw [hEE]; constructor
          · rintro ⟨-, h | ⟨-, h⟩⟩ <;> tauto
          · rintro (h | h)
            · exact ⟨hi', Or.inl h⟩
            · exact ⟨hi', Or.inr ⟨hg, h⟩⟩
        have e2 : CC i = fun v k => Rc i v k ∨ JC S (pcs S c tr i) v k := by
          funext v k; apply propext
          rw [hCC]; constructor
          · rintro ⟨-, h | ⟨-, h⟩⟩ <;> tauto
          · rintro (h | h)
            · exact ⟨hi', Or.inl h⟩
            · exact ⟨hi', Or.inr ⟨hg, h⟩⟩
        rw [e1, e2]; exact (hDec i hi').2
      · have e1 : EE i = Re i := by
          funext u v; apply propext
          rw [hEE]; constructor
          · rintro ⟨-, h | ⟨hg', -⟩⟩
            · exact h
            · exact absurd hg' hg
          · intro h; exact ⟨hi', Or.inl h⟩
        have e2 : CC i = Rc i := by
          funext v k; apply propext
          rw [hCC]; constructor
          · rintro ⟨-, h | ⟨hg', -⟩⟩
            · exact h
            · exact absurd hg' hg
          · intro h; exact ⟨hi', Or.inl h⟩
        rw [e1, e2]; exact (hDec i hi').1)
    (fun i hi j hj hij u v h h' => by
      have hi' := mem_range.1 hi
      have hj' := mem_range.1 hj
      obtain ⟨-, h⟩ := (hEE i u v).1 h
      obtain ⟨-, h'⟩ := (hEE j u v).1 h'
      rcases h with h | ⟨⟨hgi, hgi'⟩, h⟩ <;> rcases h' with h' | ⟨⟨hgj, hgj'⟩, h'⟩
      · exact (hdisj i hi' j hj' hij).1 u v h h'
      · obtain ⟨-, -, -, -, hF, -⟩ := hJ_piece hS hG hT hj'
        rcases hF u v h' with h'' | h''
        · exact (hav i hi').1 u v h |>.1 h''
        · exact (hav i hi').1 u v h |>.2 h''
      · obtain ⟨-, -, -, -, hF, -⟩ := hJ_piece hS hG hT hi'
        rcases hF u v h with h'' | h''
        · exact (hav j hj').1 u v h' |>.1 h''
        · exact (hav j hj').1 u v h' |>.2 h''
      · obtain ⟨a, ha, hb⟩ := h
        obtain ⟨a', ha', hb'⟩ := h'
        rw [pcs_eq hi'] at ha
        rw [pcs_eq hj'] at ha'
        have hne : (⟨i, hi'⟩ : Fin c.nF) ≠ ⟨j, hj'⟩ := fun e => hij (Fin.mk.inj e)
        exact piece_disj hS hT hGc hJJi hgi' hgj' hne ha ha' (hb.trans hb'.symm))
    (fun i hi j hj hij v k h h' => by
      have hi' := mem_range.1 hi
      have hj' := mem_range.1 hj
      obtain ⟨-, h⟩ := (hCC i v k).1 h
      obtain ⟨-, h'⟩ := (hCC j v k).1 h'
      rcases h with h | ⟨⟨hgi, hgi'⟩, h⟩ <;> rcases h' with h' | ⟨⟨hgj, hgj'⟩, h'⟩
      · exact (hdisj i hi' j hj' hij).2 v k h h'
      · obtain ⟨-, -, -, -, -, hF⟩ := hJ_piece hS hG hT hj'
        rcases hF v k h' with h'' | h''
        · exact (hav i hi').2 v k h |>.1 h''
        · exact (hav i hi').2 v k h |>.2 h''
      · obtain ⟨-, -, -, -, -, hF⟩ := hJ_piece hS hG hT hi'
        rcases hF v k h with h'' | h''
        · exact (hav j hj').2 v k h' |>.1 h''
        · exact (hav j hj').2 v k h' |>.2 h''
      · obtain ⟨a, ha, hb⟩ := h
        obtain ⟨a', ha', hb'⟩ := h'
        rw [pcs_eq hi'] at ha
        rw [pcs_eq hj'] at ha'
        have hne : (⟨i, hi'⟩ : Fin c.nF) ≠ ⟨j, hj'⟩ := fun e => hij (Fin.mk.inj e)
        exact piece_disj hS hT hGc hJJi hgi' hgj' hne ha ha' (hb.trans hb'.symm))
  have eE : (fun u v => (S.auxE c tr u v ∨ ∃ f < c.nF, Re f u v) ∨ J1 u v) =
      fun u v => ∃ i ∈ range c.nF, EE i u v := by
    funext u v; apply propext; constructor
    · rintro ((h | ⟨f, hf, h⟩) | h)
      · obtain ⟨r, a, har, hb⟩ := h
        obtain ⟨i, hi, ha⟩ := (hcov a).2 (Or.inr ⟨r, har⟩)
        refine ⟨i.val, mem_range.2 i.2, (hEE _ _ _).2 ⟨i.2, Or.inr ⟨⟨i.2, hi⟩, a, ?_, hb⟩⟩⟩
        rw [pcs_eq i.2]; exact ha
      · exact ⟨f, mem_range.2 hf, (hEE _ _ _).2 ⟨hf, Or.inl h⟩⟩
      · obtain ⟨a, ha⟩ := card_eq_one.1 (hAE u v h)
        have ha' : a ∈ S.altsE u v ∩ A := by rw [ha]; exact mem_singleton_self a
        obtain ⟨ha1, ha2⟩ := mem_inter.1 ha'
        obtain ⟨i, hi, hai⟩ := (hcov a).2 (Or.inl ha2)
        refine ⟨i.val, mem_range.2 i.2, (hEE _ _ _).2 ⟨i.2, Or.inr ⟨⟨i.2, hi⟩, a, ?_, (mem_altsE_iff.1 ha1).2⟩⟩⟩
        rw [pcs_eq i.2]; exact hai
    · rintro ⟨i, hi, h⟩
      obtain ⟨hi', h⟩ := (hEE _ _ _).1 h
      rcases h with h | ⟨⟨hh, hg⟩, a, ha, hb⟩
      · exact Or.inl (Or.inr ⟨i, hi', h⟩)
      · rw [pcs_eq hh] at ha
        rcases (hcov a).1 ⟨⟨i, hh⟩, hg, ha⟩ with haA | ⟨r, hr⟩
        · exact Or.inr (lift_JE hJS (hAl a haA) hb)
        · exact Or.inl (Or.inl ⟨r, a, hr, hb⟩)
  have eC : (fun v k => (S.auxC c tr v k ∨ ∃ f < c.nF, Rc f v k) ∨ J2 v k) =
      fun v k => ∃ i ∈ range c.nF, CC i v k := by
    funext v k; apply propext; constructor
    · rintro ((h | ⟨f, hf, h⟩) | h)
      · obtain ⟨r, a, har, hb⟩ := h
        obtain ⟨i, hi, ha⟩ := (hcov a).2 (Or.inr ⟨r, har⟩)
        refine ⟨i.val, mem_range.2 i.2, (hCC _ _ _).2 ⟨i.2, Or.inr ⟨⟨i.2, hi⟩, a, ?_, hb⟩⟩⟩
        rw [pcs_eq i.2]; exact ha
      · exact ⟨f, mem_range.2 hf, (hCC _ _ _).2 ⟨hf, Or.inl h⟩⟩
      · obtain ⟨a, ha⟩ := card_eq_one.1 (hAC v k h)
        have ha' : a ∈ S.altsC v k ∩ A := by rw [ha]; exact mem_singleton_self a
        obtain ⟨ha1, ha2⟩ := mem_inter.1 ha'
        obtain ⟨i, hi, hai⟩ := (hcov a).2 (Or.inl ha2)
        refine ⟨i.val, mem_range.2 i.2, (hCC _ _ _).2 ⟨i.2, Or.inr ⟨⟨i.2, hi⟩, a, ?_, (mem_altsC_iff.1 ha1).2⟩⟩⟩
        rw [pcs_eq i.2]; exact hai
    · rintro ⟨i, hi, h⟩
      obtain ⟨hi', h⟩ := (hCC _ _ _).1 h
      rcases h with h | ⟨⟨hh, hg⟩, a, ha, hb⟩
      · exact Or.inl (Or.inr ⟨i, hi', h⟩)
      · rw [pcs_eq hh] at ha
        rcases (hcov a).1 ⟨⟨i, hh⟩, hg, ha⟩ with haA | ⟨r, hr⟩
        · exact Or.inr (lift_JC (hAl a haA) hb)
        · exact Or.inl (Or.inl ⟨r, a, hr, hb⟩)
  rw [eE, eC]
  exact hmain

/-! ### The halving lemma for `TrailsG`: see `T8.piece_touch_half_core`. -/

lemma card_AllTr_le {gT : ℝ} (hT : S.TrailsG E C' gT c ψ tr) : #(AllTr c tr) ≤ 5 * c.nR := by
  unfold AllTr
  refine card_biUnion_le.trans ?_
  calc ∑ r, #((tr r).toFinset) ≤ ∑ _r : Fin c.nR, 5 :=
        sum_le_sum fun r _ => (List.toFinset_card_le _).trans (hT.2.1 r).2.2.1
    _ = 5 * c.nR := by simp [mul_comm]

lemma tot_JE_le (A : Finset (FV V S.Δ × FV V S.Δ)) : tot (JE S A) ≤ 2 * #A := by
  unfold tot
  have hsub : (univ.filter fun p : V × V => JE S A p.1 p.2) ⊆
      A.biUnion (fun a => univ.filter fun p : V × V => S.base a = some (Sum.inl s(p.1, p.2))) := by
    intro p hp
    rw [mem_filter] at hp
    rw [mem_biUnion]
    obtain ⟨a, ha, hb⟩ := hp.2
    exact ⟨a, ha, mem_filter.2 ⟨mem_univ _, hb⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ a ∈ A, #(univ.filter fun p : V × V => S.base a = some (Sum.inl s(p.1, p.2))) ≤ ∑ _a ∈ A, 2 := by
        apply sum_le_sum; intro a _
        cases h : S.base a with
        | none => simp
        | some z =>
          cases z with
          | inr q => simp
          | inl e =>
            clear h
            induction e using Sym2.ind with
            | h x y =>
              refine (card_le_card (t := ({(x, y), (y, x)} : Finset (V × V))) ?_).trans card_le_two
              intro p hp
              simp only [mem_filter, mem_univ, true_and, Option.some.injEq, Sum.inl.injEq,
                Sym2.eq_iff] at hp
              simp only [mem_insert, mem_singleton]
              rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · left; first | exact Prod.ext h1 h2 | exact Prod.ext h1.symm h2.symm
              · right; first | exact Prod.ext h2.symm h1.symm | exact Prod.ext h1 h2 | exact Prod.ext h1.symm h2.symm
    _ = 2 * #A := by rw [sum_const, smul_eq_mul]; ring

lemma tot_aux_le {gT : ℝ} (hT : S.TrailsG E C' gT c ψ tr) : tot (S.auxE c tr) ≤ 10 * c.nR := by
  rw [auxE_eq]
  have := card_AllTr_le hT
  have := tot_JE_le (S := S) (AllTr c tr)
  omega

end Main8

end A2
end T8
end

end OverfullExplicit.Palette
