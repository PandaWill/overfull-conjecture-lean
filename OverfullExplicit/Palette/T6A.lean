import OverfullExplicit.Palette.T7A

/-!
# T6 with the new vertices in class `A`

* `Setting.phiG c ψ`: T4's vertices to formal vertices, old ones fixed, new ones by any `ψ`.
  (`Setting.phi c ι` is the case `ψ = inr ∘ ι`.)
* `Setting.PsiOK S c ψ`: `el ∘ ψ` injective, `ψ` valid, and the separation property: an original
  vertex sharing a member with the new vertex `w` has a different underlying element (or a colour).
* `Setting.TrailsG`: `TrailsC` for the endpoint map `ψ` (same shape, `PsiOK` in place of
  injectivity).
* `A2.t6_2A`: the new vertices go to class-`A` vertices (greedy injection avoiding the `≤ 12 B`
  forbidden vertices); the trails have the uniform cap `2(3B + Q)` and the two-sided cap
  `2(2B_X + B + Q)` at vertices, `2(B_X + Q)` at colours (`B_X` the degree of the old vertices).
-/

namespace OverfullExplicit.Palette

open Finset
open scoped Classical

noncomputable section
namespace T8

namespace Setting
variable {V : Type} [Fintype V] (S : Setting V)

/-- vertices of T4 to formal vertices: old ones stay, new ones by `ψ` -/
def phiG {D : FV V S.Δ → FV V S.Δ → Prop} (c : Circ (FV V S.Δ) D) (ψ : Fin c.nW → FV V S.Δ) :
    FV V S.Δ ⊕ Fin c.nW → FV V S.Δ :=
  Sum.elim id ψ

/-- admissible maps of the new vertices -/
structure PsiOK {D : FV V S.Δ → FV V S.Δ → Prop} (c : Circ (FV V S.Δ) D) (ψ : Fin c.nW → FV V S.Δ) :
    Prop where
  inj : ∀ w w', el (ψ w) = el (ψ w') → w = w'
  valid : ∀ w, S.Valid (ψ w)
  sep : ∀ f x w, Sum.inl x ∈ c.verts f → Sum.inr w ∈ c.verts f → el x = el (ψ w) →
    ∃ cl, el x = Sum.inr cl

/-- `TrailsC` for a general endpoint map `ψ` -/
def TrailsG (E : V → V → Prop) (C : V → Fin S.Δ → Prop) (cap : ℝ)
    (c : Circ (FV V S.Δ) (S.lift2 E C)) (ψ : Fin c.nW → FV V S.Δ)
    (tr : Fin c.nR → List (FV V S.Δ × FV V S.Δ)) : Prop :=
  S.PsiOK c ψ ∧
  (∀ r, (tr r).Nodup ∧ 3 ≤ (tr r).length ∧ (tr r).length ≤ 5 ∧
    (tr r).IsChain (fun a b => a.2 = b.1) ∧
    (tr r).head?.map Prod.fst = some (S.phiG c ψ (c.rs r)) ∧
    (tr r).getLast?.map Prod.snd = some (S.phiG c ψ (c.rt r)) ∧
    ∀ a ∈ tr r, S.Arc a ∧ ¬ S.lift E C a) ∧
  (∀ r r' a a', a ∈ tr r → a' ∈ tr r' → (r ≠ r' ∨ a ≠ a') → S.base a ≠ S.base a') ∧
  (∀ f, ∃ cyc : List (FV V S.Δ × FV V S.Δ), cyc.toFinset = S.piece c tr f ∧ cyc.Nodup ∧
    cyc.IsChain (fun a b => a.2 = b.1) ∧
    (∀ x y, cyc.head? = some x → cyc.getLast? = some y → y.2 = x.1) ∧
    ∀ a ∈ cyc, ∀ a' ∈ cyc, a ≠ a' → Disjoint (S.suppE a) (S.suppE a')) ∧
  S.Dg (S.auxE c tr) (S.auxC c tr) cap

end Setting

namespace A2

section T6A
variable {V : Type} [Fintype V]

section Main6
variable (S : Setting V) {E : V → V → Prop} {C' : V → Fin S.Δ → Prop}
variable (c : Circ (FV V S.Δ) (S.lift2 E C')) (ψ : Fin c.nW → FV V S.Δ)

/-- start and end of the trail of the auxiliary arc `r` -/
def es (r : Fin c.nR) : FV V S.Δ := S.phiG c ψ (c.rs r)
def et (r : Fin c.nR) : FV V S.Δ := S.phiG c ψ (c.rt r)
def ell (r : Fin c.nR) : ℕ := tlen (es S c ψ r) (et S c ψ r)

/-- two auxiliary arcs lie in a common member -/
def Mates (r r' : Fin c.nR) : Prop := ∃ f, Sum.inr r ∈ c.mem f ∧ Sum.inr r' ∈ c.mem f

/-- elements of the vertices of the members containing `r` -/
def MemEl (r : Fin c.nR) : Finset (V ⊕ Fin S.Δ) :=
  (univ.filter fun f : Fin c.nF => Sum.inr r ∈ c.mem f).biUnion
    fun f => (c.verts f).image fun v => el (S.phiG c ψ v)

variable {S c ψ}
variable {m : ℕ} {β C : ℝ} {μ : ℕ}

lemma mem_card_le (hG : c.GoodMu μ m β C) (f : Fin c.nF) : #(c.mem f) ≤ 3 := by
  obtain ⟨-, -, -, -, h5, -⟩ := hG
  rcases h5 f with ⟨a, b, d, -, -, -, h, -⟩ | ⟨a, b, -, h, -⟩
  · rw [h]; exact card_le_three
  · rw [h]; exact (card_le_two).trans (by norm_num)

lemma verts_card_le (hG : c.GoodMu μ m β C) (f : Fin c.nF) : #(c.verts f) ≤ 3 := by
  have hG' := hG
  obtain ⟨-, -, -, -, -, -, -, -, h7, -⟩ := hG'
  rw [h7 f]; exact mem_card_le hG f

lemma card_G_le (hG : c.GoodMu μ m β C) (r : Fin c.nR) :
    #(univ.filter fun f : Fin c.nF => Sum.inr r ∈ c.mem f) ≤ μ := by
  obtain ⟨h1, -⟩ := hG
  convert h1 (Sum.inr r)

lemma card_memEl_le (hG : c.GoodMu μ m β C) (r : Fin c.nR) : #(MemEl S c ψ r) ≤ 3 * μ := by
  unfold MemEl
  refine card_biUnion_le.trans ?_
  calc ∑ f ∈ univ.filter (fun f : Fin c.nF => Sum.inr r ∈ c.mem f), #((c.verts f).image fun v => el (S.phiG c ψ v))
      ≤ ∑ f ∈ univ.filter (fun f : Fin c.nF => Sum.inr r ∈ c.mem f), 3 :=
        sum_le_sum fun f _ => card_image_le.trans (verts_card_le hG f)
    _ = #(univ.filter fun f : Fin c.nF => Sum.inr r ∈ c.mem f) * 3 := by simp
    _ ≤ μ * 3 := Nat.mul_le_mul_right _ (card_G_le hG r)
    _ = 3 * μ := by ring

lemma card_mates_le (hG : c.GoodMu μ m β C) (r : Fin c.nR) :
    #(univ.filter fun r' : Fin c.nR => Mates S c r r') ≤ 3 * μ := by
  have h1 : (univ.filter fun r' : Fin c.nR => Mates S c r r') ⊆
      (univ.filter fun f : Fin c.nF => Sum.inr r ∈ c.mem f).biUnion
        (fun f => univ.filter fun r' : Fin c.nR => Sum.inr r' ∈ c.mem f) := by
    intro r' hr'
    simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hr' ⊢
    obtain ⟨f, hf1, hf2⟩ := hr'
    exact ⟨f, hf1, hf2⟩
  refine (card_le_card h1).trans (card_biUnion_le.trans ?_)
  calc ∑ f ∈ univ.filter (fun f : Fin c.nF => Sum.inr r ∈ c.mem f),
        #(univ.filter fun r' : Fin c.nR => Sum.inr r' ∈ c.mem f)
      ≤ ∑ f ∈ univ.filter (fun f : Fin c.nF => Sum.inr r ∈ c.mem f), 3 := by
        apply sum_le_sum; intro f _
        refine (card_le_card_of_injOn (fun r' => (Sum.inr r' : DA (S.lift2 E C') ⊕ Fin c.nR)) ?_ ?_).trans
          (mem_card_le hG f)
        · intro r' hr'
          simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hr'
          exact hr'
        · intro a _ b _ h; simpa using h
    _ = #(univ.filter fun f : Fin c.nF => Sum.inr r ∈ c.mem f) * 3 := by simp
    _ ≤ μ * 3 := Nat.mul_le_mul_right _ (card_G_le hG r)
    _ = 3 * μ := by ring

end Main6

section Inv6
variable (S : Setting V) {E : V → V → Prop} {C' : V → Fin S.Δ → Prop}
variable (c : Circ (FV V S.Δ) (S.lift2 E C')) (ψ : Fin c.nW → FV V S.Δ)
variable (zz : Fin c.nR → ℕ → FV V S.Δ)

/-- arcs of the first `k` trails -/
def Ubk (k : ℕ) : Finset (FV V S.Δ × FV V S.Δ) :=
  (univ.filter fun r : Fin c.nR => r.val < k).biUnion fun r =>
    (range (ell S c ψ r)).image fun i => (zz r i, zz r (i + 1))

/-- free positions at the element `e` in the first `k` trails -/
def freepos (k : ℕ) (e : V ⊕ Fin S.Δ) : Finset (Fin c.nR × ℕ) :=
  ((univ : Finset (Fin c.nR)) ×ˢ range 6).filter fun p =>
    p.1.val < k ∧ 0 < p.2 ∧ p.2 < ell S c ψ p.1 ∧ el (zz p.1 p.2) = e

/-- the invariant of the greedy construction after `k` trails -/
structure InvK (Q : ℝ) (k : ℕ) : Prop where
  ends : ∀ r : Fin c.nR, r.val < k → zz r 0 = es S c ψ r ∧ zz r (ell S c ψ r) = et S c ψ r
  arcs : ∀ r : Fin c.nR, r.val < k → ∀ i < ell S c ψ r,
    S.Arc (zz r i, zz r (i + 1)) ∧ ¬ S.lift E C' (zz r i, zz r (i + 1))
  inner : ∀ r : Fin c.nR, r.val < k → ∀ i, 0 < i → i < ell S c ψ r →
    el (zz r i) ≠ el (es S c ψ r) ∧ el (zz r i) ≠ el (et S c ψ r) ∧ el (zz r i) ∉ MemEl S c ψ r
  dist : ∀ r : Fin c.nR, r.val < k → ∀ i j, 0 < i → i < j → j < ell S c ψ r →
    el (zz r i) ≠ el (zz r j)
  sep : ∀ r r' : Fin c.nR, r'.val < r.val → r.val < k → ∀ i < ell S c ψ r, ∀ i' < ell S c ψ r',
    ep (zz r i, zz r (i + 1)) ≠ ep (zz r' i', zz r' (i' + 1))
  mate : ∀ r r' : Fin c.nR, r'.val < r.val → r.val < k → Mates S c r r' →
    ∀ i, 0 < i → i < ell S c ψ r → ∀ j ≤ ell S c ψ r', el (zz r i) ≠ el (zz r' j)
  free : ∀ e, (#(freepos S c ψ zz k e) : ℝ) ≤ Q

variable {S c ψ zz}
variable {m : ℕ} {β C : ℝ} {μ : ℕ}

lemma ell_le (r : Fin c.nR) : ell S c ψ r ≤ 5 := by
  unfold ell tlen
  have := cls_lt (es S c ψ r); have := cls_lt (et S c ψ r)
  omega

end Inv6

section Final6
variable {S : Setting V} {E : V → V → Prop} {C' : V → Fin S.Δ → Prop}
variable {c : Circ (FV V S.Δ) (S.lift2 E C')} {ψ : Fin c.nW → FV V S.Δ}
variable {zz : Fin c.nR → ℕ → FV V S.Δ} {Q : ℝ} {k : ℕ}

lemma ell_ge (r : Fin c.nR) : 3 ≤ ell S c ψ r := by
  unfold ell tlen; omega

/-- equal elements at two positions of a trail only at its two ends -/
lemma pos_ne (hI : InvK S c ψ zz Q k) {r : Fin c.nR} (hr : r.val < k) {a b : ℕ}
    (hb : b ≤ ell S c ψ r) (hab : a < b)
    (h : el (zz r a) = el (zz r b)) : a = 0 ∧ b = ell S c ψ r := by
  obtain ⟨e0, eL⟩ := hI.ends r hr
  by_cases ha0 : a = 0
  · by_cases hbl : b = ell S c ψ r
    · exact ⟨ha0, hbl⟩
    · exfalso
      have := (hI.inner r hr b (by omega) (by omega)).1
      apply this
      rw [← h, ha0, e0]
  · by_cases hbl : b = ell S c ψ r
    · exfalso
      have := (hI.inner r hr a (by omega) (by omega)).2.1
      apply this
      rw [h, hbl, eL]
    · exfalso
      exact hI.dist r hr a b (by omega) hab (by omega) h

lemma arc_ep_ne (hI : InvK S c ψ zz Q k) {r : Fin c.nR} (hr : r.val < k) {i j : ℕ}
    (hij : i < j) (hj : j < ell S c ψ r) :
    ep (zz r i, zz r (i + 1)) ≠ ep (zz r j, zz r (j + 1)) := by
  have h3 := ell_ge (S := S) (c := c) (ψ := ψ) r
  intro h
  unfold ep at h
  simp only [Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := pos_ne hI hr (by omega) hij h1
    omega
  · have h2' : el (zz r (i + 1)) = el (zz r j) := h2
    by_cases hij1 : i + 1 = j
    · -- e_i = e_{i+2}
      have h1' : el (zz r i) = el (zz r (j + 1)) := h1
      have := pos_ne hI hr (by omega) (by omega : i < j + 1) h1'
      omega
    · have := pos_ne hI hr (by omega) (by omega : i + 1 < j) h2'
      omega

end Final6

section Final7
variable {μ : ℕ}
variable (S : Setting V) {E : V → V → Prop} {C' : V → Fin S.Δ → Prop}
variable (c : Circ (FV V S.Δ) (S.lift2 E C')) (ψ : Fin c.nW → FV V S.Δ)
variable (zz : Fin c.nR → ℕ → FV V S.Δ)

/-- the trail of the auxiliary arc `r` as a list of arcs -/
def trl (r : Fin c.nR) : List (FV V S.Δ × FV V S.Δ) :=
  (List.range (ell S c ψ r)).map fun i => (zz r i, zz r (i + 1))

variable {S c ψ zz} {Q : ℝ} {k : ℕ}

lemma mem_trl {r : Fin c.nR} {a : FV V S.Δ × FV V S.Δ} :
    a ∈ trl S c ψ zz r ↔ ∃ i < ell S c ψ r, a = (zz r i, zz r (i + 1)) := by
  simp only [trl, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩

lemma trl_nodup (hI : InvK S c ψ zz Q k) {r : Fin c.nR} (hr : r.val < k) :
    (trl S c ψ zz r).Nodup := by
  unfold trl
  apply List.Nodup.map_on _ (List.nodup_range)
  intro i hi j hj h
  simp only [List.mem_range] at hi hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact arc_ep_ne hI hr hl hj (by rw [h])
  · exact arc_ep_ne hI hr hl hi (by rw [h])

lemma trl_len (r : Fin c.nR) : (trl S c ψ zz r).length = ell S c ψ r := by
  simp [trl]

lemma trl_chain (r : Fin c.nR) : (trl S c ψ zz r).IsChain (fun a b => a.2 = b.1) := by
  unfold trl
  refine List.isChain_map_of_isChain (R := fun i j : ℕ => i + 1 = j) _ (fun a b h => ?_) ?_
  · simp only; rw [← h]
  · rw [List.isChain_range]
    intro m hm; rfl

lemma trl_head (r : Fin c.nR) :
    (trl S c ψ zz r).head?.map Prod.fst = some (zz r 0) := by
  have h := ell_ge (S := S) (c := c) (ψ := ψ) r
  obtain ⟨n, hn⟩ : ∃ n, ell S c ψ r = n + 1 := ⟨ell S c ψ r - 1, by omega⟩
  simp [trl, hn, List.range_succ_eq_map]

lemma trl_last (r : Fin c.nR) :
    (trl S c ψ zz r).getLast?.map Prod.snd = some (zz r (ell S c ψ r)) := by
  have h := ell_ge (S := S) (c := c) (ψ := ψ) r
  obtain ⟨n, hn⟩ : ∃ n, ell S c ψ r = n + 1 := ⟨ell S c ψ r - 1, by omega⟩
  simp [trl, hn, List.range_succ]

lemma trl_arc (hI : InvK S c ψ zz Q c.nR) {r : Fin c.nR} {a : FV V S.Δ × FV V S.Δ}
    (ha : a ∈ trl S c ψ zz r) : S.Arc a ∧ ¬ S.lift E C' a := by
  obtain ⟨i, hi, rfl⟩ := mem_trl.1 ha
  exact hI.arcs r r.isLt i hi

lemma trl_base_ne (hI : InvK S c ψ zz Q c.nR) {r r' : Fin c.nR} {a a' : FV V S.Δ × FV V S.Δ}
    (ha : a ∈ trl S c ψ zz r) (ha' : a' ∈ trl S c ψ zz r') (h : r ≠ r' ∨ a ≠ a') :
    S.base a ≠ S.base a' := by
  intro hb
  have h1 := trl_arc hI ha
  have h2 := trl_arc hI ha'
  have hep : ep a = ep a' := (Setting.base_eq_iff S h1.1 h2.1).1 hb
  obtain ⟨i, hi, rfl⟩ := mem_trl.1 ha
  obtain ⟨i', hi', rfl⟩ := mem_trl.1 ha'
  by_cases hrr : r = r'
  · subst hrr
    have hii : i ≠ i' := by
      rintro rfl
      rcases h with h | h
      · exact h rfl
      · exact h rfl
    rcases lt_or_gt_of_ne hii with hl | hl
    · exact arc_ep_ne hI r.isLt hl hi' hep
    · exact arc_ep_ne hI r.isLt hl hi hep.symm
  · rcases lt_or_gt_of_ne (fun e => hrr (Fin.ext e) : r.val ≠ r'.val) with hl | hl
    · exact hI.sep r' r hl r'.isLt i' hi' i hi hep.symm
    · exact hI.sep r r' hl r.isLt i hi i' hi' hep

end Final7

section Cyc6
variable (S : Setting V) {E : V → V → Prop} {C' : V → Fin S.Δ → Prop}
variable (c : Circ (FV V S.Δ) (S.lift2 E C')) (ψ : Fin c.nW → FV V S.Δ)
variable (zz : Fin c.nR → ℕ → FV V S.Δ)

/-- the arcs realising an arc of a member -/
def atl : DA (S.lift2 E C') ⊕ Fin c.nR → List (FV V S.Δ × FV V S.Δ)
  | Sum.inl p => [p.1]
  | Sum.inr r => trl S c ψ zz r

variable {S c ψ zz} {Q : ℝ} {k : ℕ}

lemma atl_head (α : DA (S.lift2 E C') ⊕ Fin c.nR) (hI : InvK S c ψ zz Q c.nR) :
    (atl S c ψ zz α).head?.map Prod.fst = some (S.phiG c ψ (c.src α)) := by
  rcases α with p | r
  · simp [atl, Circ.src, Setting.phiG]
  · simp only [atl, Circ.src]
    rw [trl_head]
    rw [(hI.ends r r.isLt).1]; rfl

lemma atl_last (α : DA (S.lift2 E C') ⊕ Fin c.nR) (hI : InvK S c ψ zz Q c.nR) :
    (atl S c ψ zz α).getLast?.map Prod.snd = some (S.phiG c ψ (c.tgt α)) := by
  rcases α with p | r
  · simp [atl, Circ.tgt, Setting.phiG]
  · simp only [atl, Circ.tgt]
    rw [trl_last]
    rw [(hI.ends r r.isLt).2]; rfl

lemma atl_chain (α : DA (S.lift2 E C') ⊕ Fin c.nR) :
    (atl S c ψ zz α).IsChain (fun a b => a.2 = b.1) := by
  rcases α with p | r
  · simp [atl]
  · exact trl_chain r

lemma atl_nodup (α : DA (S.lift2 E C') ⊕ Fin c.nR) (hI : InvK S c ψ zz Q c.nR) :
    (atl S c ψ zz α).Nodup := by
  rcases α with p | r
  · simp [atl]
  · exact trl_nodup hI r.isLt

lemma atl_ne_nil (α : DA (S.lift2 E C') ⊕ Fin c.nR) : atl S c ψ zz α ≠ [] := by
  rcases α with p | r
  · simp [atl]
  · intro h
    have := trl_len (S := S) (c := c) (ψ := ψ) (zz := zz) r
    have h' : trl S c ψ zz r = [] := h
    rw [h'] at this
    have h3 := ell_ge (S := S) (c := c) (ψ := ψ) r
    simp at this; omega

lemma atl_disj (hI : InvK S c ψ zz Q c.nR) {α α' : DA (S.lift2 E C') ⊕ Fin c.nR} (h : α ≠ α') :
    List.Disjoint (atl S c ψ zz α) (atl S c ψ zz α') := by
  intro a ha ha'
  rcases α with p | r <;> rcases α' with q | r'
  · simp only [atl, List.mem_singleton] at ha ha'
    apply h; congr 1; exact Subtype.ext (ha.symm.trans ha')
  · simp only [atl, List.mem_singleton] at ha
    subst ha
    exact (trl_arc hI ha').2 p.2
  · simp only [atl, List.mem_singleton] at ha'
    subst ha'
    exact (trl_arc hI ha).2 q.2
  · simp only [atl] at ha ha'
    have : r ≠ r' := fun e => h (by rw [e])
    exact trl_base_ne hI ha ha' (Or.inl this) rfl

end Cyc6

section MM6
variable {S : Setting V} {E : V → V → Prop} {C' : V → Fin S.Δ → Prop}
variable {c : Circ (FV V S.Δ) (S.lift2 E C')} {ψ : Fin c.nW → FV V S.Δ}
variable {m : ℕ} {β C : ℝ} {μ : ℕ}

lemma lift_arc {a : FV V S.Δ × FV V S.Δ} (h : S.lift E C' a) : S.Arc a := by
  rcases a with ⟨(⟨u, (_ | _)⟩ | d), (⟨v, (_ | _)⟩ | e)⟩ <;> simp_all [Setting.lift]

lemma arc_el_ne {x y : FV V S.Δ} (h : S.Arc (x, y)) : el x ≠ el y := by
  rcases x with ⟨u, (_ | _)⟩ | d <;> rcases y with ⟨v, (_ | _)⟩ | e <;>
    simp_all [Setting.Arc, el]
  · intro huv; subst huv; exact S.H.loopless.irrefl _ h.1

/-- distinct vertices of a member have distinct underlying elements, unless these are colours -/
lemma mm (hG : c.GoodMu μ m β C) (hψ : Setting.PsiOK S c ψ) {f : Fin c.nF} {v v' : FV V S.Δ ⊕ Fin c.nW}
    (hv : v ∈ c.verts f) (hv' : v' ∈ c.verts f) (hne : v ≠ v')
    (h : el (S.phiG c ψ v) = el (S.phiG c ψ v')) : ∃ cl, el (S.phiG c ψ v) = Sum.inr cl := by
  by_contra hcol
  push Not at hcol
  rcases v with x | w
  · rcases v' with x' | w'
    · simp only [Setting.phiG, Sum.elim_inl, id] at h hcol
      have hxx : x ≠ x' := fun e => hne (by rw [e])
      by_cases hD : ∃ p : DA (S.lift2 E C'), Sum.inl p ∈ c.mem f
      · obtain ⟨p, hp⟩ := hD
        obtain ⟨-, -, h3, -⟩ := hG
        obtain ⟨w, -, hvf⟩ := h3 f p hp
        rw [hvf] at hv hv'
        simp only [mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false] at hv hv'
        have hlift : S.lift E C' (p.1.1, p.1.2) := p.2
        have harc : S.Arc (p.1.1, p.1.2) := lift_arc hlift
        have hne2 := arc_el_ne harc
        rcases hv with rfl | rfl <;> rcases hv' with rfl | rfl
        · exact hxx rfl
        · exact hne2 h
        · exact hne2 h.symm
        · exact hxx rfl
      · push Not at hD
        obtain ⟨-, -, -, h4, -⟩ := hG
        have hall : ∀ a ∈ c.mem f, ∃ r, a = Sum.inr r := by
          intro a ha
          rcases a with p | r
          · exact absurd ha (hD p)
          · exact ⟨r, rfl⟩
        have h5 : #((c.verts f).filter fun x => ∃ y, x = Sum.inl y) ≤ 1 := by convert h4 f hall
        have h2 : ({Sum.inl x, Sum.inl x'} : Finset (FV V S.Δ ⊕ Fin c.nW)) ⊆
            (c.verts f).filter fun x => ∃ y, x = Sum.inl y := by
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact mem_filter.2 ⟨hv, x, rfl⟩
          · exact mem_filter.2 ⟨hv', x', rfl⟩
        have h3 := card_le_card h2
        rw [Finset.card_pair (fun e => hxx (Sum.inl.inj e))] at h3
        omega
    · simp only [Setting.phiG, Sum.elim_inl, Sum.elim_inr, id] at h hcol
      obtain ⟨cl, hcl⟩ := hψ.sep f x w' hv hv' h
      exact hcol cl hcl
  · rcases v' with x' | w'
    · simp only [Setting.phiG, Sum.elim_inl, Sum.elim_inr, id] at h hcol
      obtain ⟨cl, hcl⟩ := hψ.sep f x' w hv' hv h.symm
      exact hcol cl (h.trans hcl)
    · simp only [Setting.phiG, Sum.elim_inr] at h
      exact hne (by rw [hψ.inj w w' h])

end MM6

section Shape6
variable {S : Setting V} {E : V → V → Prop} {C' : V → Fin S.Δ → Prop}
variable {c : Circ (FV V S.Δ) (S.lift2 E C')}
variable {m : ℕ} {β C : ℝ} {μ : ℕ}

lemma tri_distinct {α : Type} [DecidableEq α] {x y z : α} (h : #({x, y, z} : Finset α) = 3) :
    x ≠ y ∧ y ≠ z ∧ x ≠ z := by
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · subst e
    have : #({x, x, z} : Finset α) ≤ 2 := by
      rw [Finset.insert_eq_of_mem (by simp)]; exact card_le_two
    omega
  · subst e
    have : #({x, y, y} : Finset α) ≤ 2 := by
      rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self y)]; exact card_le_two
    omega
  · subst e
    have : #({x, y, x} : Finset α) ≤ 2 := by
      rw [Finset.pair_comm, Finset.insert_eq_of_mem (by simp)]; exact card_le_two
    omega

lemma member_shape (hG : c.GoodMu μ m β C) (f : Fin c.nF) :
    ∃ l : List (DA (S.lift2 E C') ⊕ Fin c.nR), (∀ α, α ∈ l ↔ α ∈ c.mem f) ∧ l.Nodup ∧
      l.IsChain (fun α β => c.tgt α = c.src β) ∧
      (∀ x y, l.head? = some x → l.getLast? = some y → c.tgt y = c.src x) ∧
      (∀ α ∈ l, ∀ β ∈ l, α ≠ β → c.src α ≠ c.src β ∧ c.tgt α ≠ c.tgt β) ∧ l ≠ [] ∧
      ((∃ a b d, l = [a, b, d]) ∨ ∃ a b, l = [a, b]) := by
  have hG' := hG
  obtain ⟨-, -, -, -, h5, -, -, -, h7, -⟩ := hG'
  have hv := h7 f
  rcases h5 f with ⟨a, b, d, hab, hbd, had, hS, h1, h2, h3⟩ | ⟨a, b, hab, hS, h1, h2⟩
  · have hverts : c.verts f = {c.src a, c.src b, c.src d} := by
      unfold Circ.verts
      rw [hS]
      simp only [Finset.image_insert, Finset.image_singleton, h1, h2, h3]
      ext z; simp only [mem_union, mem_insert, mem_singleton]; tauto
    rw [hverts, hS, card_eq_three.2 ⟨a, b, d, hab, had, hbd, rfl⟩] at hv
    obtain ⟨s1, s2, s3⟩ := tri_distinct hv
    refine ⟨[a, b, d], ?_, ?_, ?_, ?_, ?_, by simp, Or.inl ⟨a, b, d, rfl⟩⟩
    · intro α; rw [hS]; simp [or_assoc]
    · simp [hab, had, hbd]
    · simp [List.isChain_cons_cons, h1, h2]
    · intro x y hx hy
      simp only [List.head?_cons, Option.some.injEq] at hx
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hy
      subst hx; subst hy; exact h3
    · intro α hα β hβ hne
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hα hβ
      rcases hα with rfl | rfl | rfl <;> rcases hβ with rfl | rfl | rfl <;>
        first | exact absurd rfl hne | skip
      · exact ⟨s1, by rw [h1, h2]; exact s2⟩
      · exact ⟨s3, by rw [h1, h3]; exact s1.symm⟩
      · exact ⟨s1.symm, by rw [h2, h1]; exact s2.symm⟩
      · exact ⟨s2, by rw [h2, h3]; exact s3.symm⟩
      · exact ⟨s3.symm, by rw [h3, h1]; exact s1⟩
      · exact ⟨s2.symm, by rw [h3, h2]; exact s3⟩
  · have hverts : c.verts f = {c.src a, c.src b} := by
      unfold Circ.verts
      rw [hS]
      simp only [Finset.image_insert, Finset.image_singleton, h1, h2]
      ext z; simp only [mem_union, mem_insert, mem_singleton]; tauto
    rw [hverts, hS, Finset.card_pair hab] at hv
    have s1 : c.src a ≠ c.src b := by
      intro e
      rw [e, Finset.pair_eq_singleton] at hv
      simp at hv
    refine ⟨[a, b], ?_, ?_, ?_, ?_, ?_, by simp, Or.inr ⟨a, b, rfl⟩⟩
    · intro α; rw [hS]; simp
    · simp [hab]
    · simp [List.isChain_cons_cons, h1]
    · intro x y hx hy
      simp only [List.head?_cons, Option.some.injEq] at hx
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hy
      subst hx; subst hy; exact h2
    · intro α hα β hβ hne
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hα hβ
      rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl <;>
        first | exact absurd rfl hne | skip
      · exact ⟨s1, by rw [h1, h2]; exact s1.symm⟩
      · exact ⟨s1.symm, by rw [h2, h1]; exact s1⟩

end Shape6

section VD6
variable {S : Setting V} {E : V → V → Prop} {C' : V → Fin S.Δ → Prop}
variable {c : Circ (FV V S.Δ) (S.lift2 E C')} {ψ : Fin c.nW → FV V S.Δ}
variable {zz : Fin c.nR → ℕ → FV V S.Δ} {Q : ℝ}
variable {m : ℕ} {β C : ℝ} {μ : ℕ}

lemma src_mem_verts {f : Fin c.nF} {α : DA (S.lift2 E C') ⊕ Fin c.nR} (h : α ∈ c.mem f) :
    c.src α ∈ c.verts f := by
  unfold Circ.verts; simp only [Finset.mem_union, Finset.mem_image]; exact Or.inl ⟨α, h, rfl⟩

lemma tgt_mem_verts {f : Fin c.nF} {α : DA (S.lift2 E C') ⊕ Fin c.nR} (h : α ∈ c.mem f) :
    c.tgt α ∈ c.verts f := by
  unfold Circ.verts; simp only [Finset.mem_union, Finset.mem_image]; exact Or.inr ⟨α, h, rfl⟩

lemma el_mem_memEl {f : Fin c.nF} {r' : Fin c.nR} (hr' : Sum.inr r' ∈ c.mem f)
    {v : FV V S.Δ ⊕ Fin c.nW} (hv : v ∈ c.verts f) : el (S.phiG c ψ v) ∈ MemEl S c ψ r' := by
  unfold MemEl
  rw [mem_biUnion]
  exact ⟨f, by simp [hr'], by rw [Finset.mem_image]; exact ⟨v, hv, rfl⟩⟩

lemma start_mm (hG : c.GoodMu μ m β C) (hψ : Setting.PsiOK S c ψ) {f : Fin c.nF} {α α' : DA (S.lift2 E C') ⊕ Fin c.nR}
    (hα : α ∈ c.mem f) (hα' : α' ∈ c.mem f) (hne : α ≠ α')
    (h : el (S.phiG c ψ (c.src α)) = el (S.phiG c ψ (c.src α'))) :
    ∃ cl, el (S.phiG c ψ (c.src α)) = Sum.inr cl := by
  obtain ⟨l, hl1, -, -, -, hl5, -, -⟩ := member_shape hG f
  have := (hl5 α ((hl1 α).2 hα) α' ((hl1 α').2 hα') hne).1
  exact mm hG hψ (src_mem_verts hα) (src_mem_verts hα') this h

lemma end_mm (hG : c.GoodMu μ m β C) (hψ : Setting.PsiOK S c ψ) {f : Fin c.nF} {α α' : DA (S.lift2 E C') ⊕ Fin c.nR}
    (hα : α ∈ c.mem f) (hα' : α' ∈ c.mem f) (hne : α ≠ α')
    (h : el (S.phiG c ψ (c.tgt α)) = el (S.phiG c ψ (c.tgt α'))) :
    ∃ cl, el (S.phiG c ψ (c.tgt α)) = Sum.inr cl := by
  obtain ⟨l, hl1, -, -, -, hl5, -, -⟩ := member_shape hG f
  have := (hl5 α ((hl1 α).2 hα) α' ((hl1 α').2 hα') hne).2
  exact mm hG hψ (tgt_mem_verts hα) (tgt_mem_verts hα') this h

lemma first_vd (hG : c.GoodMu μ m β C) (hψ : Setting.PsiOK S c ψ) (hI : InvK S c ψ zz Q c.nR) {f : Fin c.nF}
    {α α' : DA (S.lift2 E C') ⊕ Fin c.nR} (hα : α ∈ c.mem f) (hα' : α' ∈ c.mem f)
    {a a' : FV V S.Δ × FV V S.Δ} (ha : a ∈ atl S c ψ zz α) (ha' : a' ∈ atl S c ψ zz α')
    (hne : a ≠ a') (h : el a.1 = el a'.1) : ∃ cl, el a.1 = Sum.inr cl := by
  rcases α with p | r <;> rcases α' with q | r'
  · simp only [atl, List.mem_singleton] at ha ha'
    subst ha; subst ha'
    have hpq : (Sum.inl p : DA (S.lift2 E C') ⊕ Fin c.nR) ≠ Sum.inl q := by
      intro e; apply hne; have := Sum.inl.inj e; rw [this]
    exact start_mm (ψ := ψ) hG hψ hα hα' hpq h
  · simp only [atl, List.mem_singleton] at ha
    subst ha
    obtain ⟨i', hi', rfl⟩ := mem_trl.1 ha'
    by_cases h0 : i' = 0
    · subst h0
      have := start_mm (ψ := ψ) hG hψ hα hα' (by simp) (by
        simp only [Circ.src, Setting.phiG, Sum.elim_inl, id] at h ⊢
        rw [h, (hI.ends r' r'.isLt).1]; rfl)
      exact this
    · exfalso
      have hm := el_mem_memEl (ψ := ψ) hα' (src_mem_verts hα)
      have := (hI.inner r' r'.isLt i' (by omega) hi').2.2
      apply this
      simp only [Circ.src, Setting.phiG, Sum.elim_inl, id] at hm
      rw [← h]; exact hm
  · simp only [atl, List.mem_singleton] at ha'
    subst ha'
    obtain ⟨i, hi, rfl⟩ := mem_trl.1 ha
    by_cases h0 : i = 0
    · subst h0
      have := start_mm (ψ := ψ) hG hψ hα hα' (by simp) (by
        simp only [Circ.src, Setting.phiG, Sum.elim_inl, id] at h ⊢
        rw [← h, (hI.ends r r.isLt).1]; rfl)
      obtain ⟨cl, hcl⟩ := this
      refine ⟨cl, ?_⟩
      show el (zz r 0) = _
      rw [(hI.ends r r.isLt).1]; exact hcl
    · exfalso
      have hm := el_mem_memEl (ψ := ψ) hα (src_mem_verts hα')
      have := (hI.inner r r.isLt i (by omega) hi).2.2
      apply this
      simp only [Circ.src, Setting.phiG, Sum.elim_inl, id] at hm
      rw [h]; exact hm
  · obtain ⟨i, hi, rfl⟩ := mem_trl.1 ha
    obtain ⟨i', hi', rfl⟩ := mem_trl.1 ha'
    simp only at h
    by_cases hrr : r = r'
    · subst hrr
      have hii : i ≠ i' := by rintro rfl; exact hne rfl
      exfalso
      rcases lt_or_gt_of_ne hii with hl | hl
      · have := pos_ne hI r.isLt (by omega) hl h; omega
      · have := pos_ne hI r.isLt (by omega) hl h.symm; omega
    · have hmate : Mates S c r r' := ⟨f, hα, hα'⟩
      have hmate' : Mates S c r' r := ⟨f, hα', hα⟩
      have hα_ne : (Sum.inr r : DA (S.lift2 E C') ⊕ Fin c.nR) ≠ Sum.inr r' := fun e => hrr (Sum.inr.inj e)
      by_cases h0 : i = 0
      · by_cases h0' : i' = 0
        · subst h0; subst h0'
          rw [(hI.ends r r.isLt).1, (hI.ends r' r'.isLt).1] at h
          show ∃ cl, el (zz r 0) = _
          rw [(hI.ends r r.isLt).1]
          exact start_mm (ψ := ψ) hG hψ hα hα' hα_ne h
        · exfalso
          have hm := el_mem_memEl (ψ := ψ) hα' (src_mem_verts hα)
          have := (hI.inner r' r'.isLt i' (by omega) hi').2.2
          apply this
          subst h0
          rw [(hI.ends r r.isLt).1] at h
          simp only [Circ.src] at hm
          rw [← h]; exact hm
      · by_cases h0' : i' = 0
        · exfalso
          have hm := el_mem_memEl (ψ := ψ) hα (src_mem_verts hα')
          have := (hI.inner r r.isLt i (by omega) hi).2.2
          apply this
          subst h0'
          rw [(hI.ends r' r'.isLt).1] at h
          simp only [Circ.src] at hm
          rw [h]; exact hm
        · exfalso
          rcases lt_or_gt_of_ne (fun e => hrr (Fin.ext e) : r.val ≠ r'.val) with hl | hl
          · exact hI.mate r' r hl r'.isLt hmate' i' (by omega) hi' i (by omega) h.symm
          · exact hI.mate r r' hl r.isLt hmate i (by omega) hi i' (by omega) h

lemma second_vd (hG : c.GoodMu μ m β C) (hψ : Setting.PsiOK S c ψ) (hI : InvK S c ψ zz Q c.nR) {f : Fin c.nF}
    {α α' : DA (S.lift2 E C') ⊕ Fin c.nR} (hα : α ∈ c.mem f) (hα' : α' ∈ c.mem f)
    {a a' : FV V S.Δ × FV V S.Δ} (ha : a ∈ atl S c ψ zz α) (ha' : a' ∈ atl S c ψ zz α')
    (hne : a ≠ a') (h : el a.2 = el a'.2) : ∃ cl, el a.2 = Sum.inr cl := by
  rcases α with p | r <;> rcases α' with q | r'
  · simp only [atl, List.mem_singleton] at ha ha'
    subst ha; subst ha'
    have hpq : (Sum.inl p : DA (S.lift2 E C') ⊕ Fin c.nR) ≠ Sum.inl q := by
      intro e; apply hne; have := Sum.inl.inj e; rw [this]
    exact end_mm (ψ := ψ) hG hψ hα hα' hpq h
  · simp only [atl, List.mem_singleton] at ha
    subst ha
    obtain ⟨i', hi', rfl⟩ := mem_trl.1 ha'
    by_cases h0 : i' + 1 = ell S c ψ r'
    · simp only at h
      rw [h0, (hI.ends r' r'.isLt).2] at h
      exact end_mm (ψ := ψ) hG hψ hα hα' (by simp) h
    · exfalso
      have hm := el_mem_memEl (ψ := ψ) hα' (tgt_mem_verts hα)
      have := (hI.inner r' r'.isLt (i' + 1) (by omega) (by omega)).2.2
      apply this
      simp only [Circ.tgt, Setting.phiG, Sum.elim_inl, id] at hm
      simp only at h
      rw [← h]; exact hm
  · simp only [atl, List.mem_singleton] at ha'
    subst ha'
    obtain ⟨i, hi, rfl⟩ := mem_trl.1 ha
    by_cases h0 : i + 1 = ell S c ψ r
    · have h' : el (et S c ψ r) = el (q.1).2 := by
        simp only at h
        rw [h0, (hI.ends r r.isLt).2] at h; exact h
      obtain ⟨cl, hcl⟩ := end_mm (ψ := ψ) hG hψ hα hα' (by simp) h'
      refine ⟨cl, ?_⟩
      show el (zz r (i + 1)) = _
      rw [h0, (hI.ends r r.isLt).2]; exact hcl
    · exfalso
      have hm := el_mem_memEl (ψ := ψ) hα (tgt_mem_verts hα')
      have := (hI.inner r r.isLt (i + 1) (by omega) (by omega)).2.2
      apply this
      simp only [Circ.tgt, Setting.phiG, Sum.elim_inl, id] at hm
      simp only at h
      rw [h]; exact hm
  · obtain ⟨i, hi, rfl⟩ := mem_trl.1 ha
    obtain ⟨i', hi', rfl⟩ := mem_trl.1 ha'
    simp only at h
    by_cases hrr : r = r'
    · subst hrr
      have hii : i ≠ i' := by rintro rfl; exact hne rfl
      exfalso
      rcases lt_or_gt_of_ne hii with hl | hl
      · have := pos_ne hI r.isLt (by omega) (by omega : i + 1 < i' + 1) h; omega
      · have := pos_ne hI r.isLt (by omega) (by omega : i' + 1 < i + 1) h.symm; omega
    · have hmate : Mates S c r r' := ⟨f, hα, hα'⟩
      have hmate' : Mates S c r' r := ⟨f, hα', hα⟩
      have hα_ne : (Sum.inr r : DA (S.lift2 E C') ⊕ Fin c.nR) ≠ Sum.inr r' := fun e => hrr (Sum.inr.inj e)
      by_cases h0 : i + 1 = ell S c ψ r
      · by_cases h0' : i' + 1 = ell S c ψ r'
        · rw [h0, (hI.ends r r.isLt).2] at h ⊢
          rw [h0', (hI.ends r' r'.isLt).2] at h
          exact end_mm (ψ := ψ) hG hψ hα hα' hα_ne h
        · exfalso
          have hm := el_mem_memEl (ψ := ψ) hα' (tgt_mem_verts hα)
          have := (hI.inner r' r'.isLt (i' + 1) (by omega) (by omega)).2.2
          apply this
          rw [h0, (hI.ends r r.isLt).2] at h
          simp only [Circ.tgt] at hm
          rw [← h]; exact hm
      · by_cases h0' : i' + 1 = ell S c ψ r'
        · exfalso
          have hm := el_mem_memEl (ψ := ψ) hα (tgt_mem_verts hα')
          have := (hI.inner r r.isLt (i + 1) (by omega) (by omega)).2.2
          apply this
          rw [h0', (hI.ends r' r'.isLt).2] at h
          simp only [Circ.tgt] at hm
          rw [h]; exact hm
        · exfalso
          rcases lt_or_gt_of_ne (fun e => hrr (Fin.ext e) : r.val ≠ r'.val) with hl | hl
          · exact hI.mate r' r hl r'.isLt hmate' (i' + 1) (by omega) (by omega) (i + 1) (by omega) h.symm
          · exact hI.mate r r' hl r.isLt hmate (i + 1) (by omega) (by omega) (i' + 1) (by omega) h

end VD6

section Match6
variable {S : Setting V} {E : V → V → Prop} {C' : V → Fin S.Δ → Prop}
variable {c : Circ (FV V S.Δ) (S.lift2 E C')} {ψ : Fin c.nW → FV V S.Δ}
variable {zz : Fin c.nR → ℕ → FV V S.Δ} {Q : ℝ}
variable {m : ℕ} {β C : ℝ} {μ : ℕ}

lemma succ_exists {α : Type} {cyc : List (α × α)} (hch : cyc.IsChain (fun a b => a.2 = b.1))
    (hcl : ∀ x y, cyc.head? = some x → cyc.getLast? = some y → y.2 = x.1) :
    ∀ a ∈ cyc, ∃ b ∈ cyc, a.2 = b.1 := by
  intro a ha
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem ha
  cases l2 with
  | nil =>
    cases l1 with
    | nil => exact ⟨a, by simp, hcl a a (by simp) (by simp)⟩
    | cons x l1' =>
      refine ⟨x, by simp, hcl x a (by simp) (by rw [List.getLast?_append]; simp)⟩
  | cons b l2' =>
    have h1 := List.IsChain.right_of_append hch
    exact ⟨b, by simp, (List.isChain_cons_cons.1 h1).1⟩

lemma suppE_orig {a : FV V S.Δ × FV V S.Δ} (h : S.suppE a ≠ ∅) :
    ∃ u v, a = (Sum.inl (u, false), Sum.inl (v, true)) := by
  rcases a with ⟨(⟨u, (_ | _)⟩ | d), (⟨v, (_ | _)⟩ | e)⟩ <;> simp_all [Setting.suppE]

lemma matching (hG : c.GoodMu μ m β C) (hψ : Setting.PsiOK S c ψ) (hI : InvK S c ψ zz Q c.nR) {f : Fin c.nF}
    {cyc : List (FV V S.Δ × FV V S.Δ)}
    (hmem : ∀ a ∈ cyc, ∃ α ∈ c.mem f, a ∈ atl S c ψ zz α)
    (hch : cyc.IsChain (fun a b => a.2 = b.1))
    (hcl : ∀ x y, cyc.head? = some x → cyc.getLast? = some y → y.2 = x.1) :
    ∀ a ∈ cyc, ∀ a' ∈ cyc, a ≠ a' → Disjoint (S.suppE a) (S.suppE a') := by
  have hV1 : ∀ a ∈ cyc, ∀ b ∈ cyc, a ≠ b → el a.1 = el b.1 → ∃ cl, el a.1 = Sum.inr cl := by
    intro a ha b hb hne h
    obtain ⟨α, hα, haα⟩ := hmem a ha
    obtain ⟨α', hα', hbα⟩ := hmem b hb
    exact first_vd hG hψ hI hα hα' haα hbα hne h
  have hV2 : ∀ a ∈ cyc, ∀ b ∈ cyc, a ≠ b → el a.2 = el b.2 → ∃ cl, el a.2 = Sum.inr cl := by
    intro a ha b hb hne h
    obtain ⟨α, hα, haα⟩ := hmem a ha
    obtain ⟨α', hα', hbα⟩ := hmem b hb
    exact second_vd hG hψ hI hα hα' haα hbα hne h
  have hsucc := succ_exists hch hcl
  intro a ha a' ha' hne
  by_cases e1 : S.suppE a = ∅
  · rw [e1]; exact Finset.disjoint_empty_left _
  by_cases e2 : S.suppE a' = ∅
  · rw [e2]; exact Finset.disjoint_empty_right _
  obtain ⟨u, v, rfl⟩ := suppE_orig e1
  obtain ⟨u', v', rfl⟩ := suppE_orig e2
  simp only [Setting.suppE]
  have huu : u ≠ u' := by
    rintro rfl
    obtain ⟨cl, hcl'⟩ := hV1 _ ha _ ha' hne rfl
    simp [el] at hcl'
  have hvv : v ≠ v' := by
    rintro rfl
    obtain ⟨cl, hcl'⟩ := hV2 _ ha _ ha' hne rfl
    simp [el] at hcl'
  have huv' : u ≠ v' := by
    rintro rfl
    obtain ⟨b, hb, hb2⟩ := hsucc _ ha'
    have hbne : (Sum.inl (u, false), Sum.inl (v, true)) ≠ b := by
      rintro rfl
      simp at hb2
    obtain ⟨cl, hcl'⟩ := hV1 _ ha _ hb hbne (by rw [← hb2]; rfl)
    simp [el] at hcl'
  have hvu' : v ≠ u' := by
    rintro rfl
    obtain ⟨b, hb, hb2⟩ := hsucc _ ha
    have hbne : b ≠ (Sum.inl (v, false), Sum.inl (v', true)) := by
      rintro rfl
      simp at hb2
    obtain ⟨cl, hcl'⟩ := hV1 _ hb _ ha' hbne (by rw [← hb2]; rfl)
    rw [← hb2] at hcl'
    simp [el] at hcl'
  rw [Finset.disjoint_left]
  intro z hz hz'
  simp only [mem_insert, mem_singleton] at hz hz'
  rcases hz with rfl | rfl <;> rcases hz' with h | h
  · exact huu h
  · exact huv' h
  · exact hvu' h
  · exact hvv h

end Match6

section Pieces6
variable {S : Setting V} {E : V → V → Prop} {C' : V → Fin S.Δ → Prop}
variable {c : Circ (FV V S.Δ) (S.lift2 E C')} {ψ : Fin c.nW → FV V S.Δ}
variable {zz : Fin c.nR → ℕ → FV V S.Δ} {Q : ℝ}
variable {m : ℕ} {β C : ℝ} {μ : ℕ}

lemma junction (hI : InvK S c ψ zz Q c.nR) {α β' : DA (S.lift2 E C') ⊕ Fin c.nR}
    (h : c.tgt α = c.src β') :
    ∀ x ∈ (atl S c ψ zz α).getLast?, ∀ y ∈ (atl S c ψ zz β').head?, x.2 = y.1 := by
  intro x hx y hy
  have h1 := atl_last (ψ := ψ) α hI
  have h2 := atl_head (ψ := ψ) β' hI
  rw [hx] at h1; rw [hy] at h2
  simp only [Option.map_some, Option.some.injEq] at h1 h2
  rw [h1, h2, h]

lemma piece_eq (f : Fin c.nF) (l : List (DA (S.lift2 E C') ⊕ Fin c.nR))
    (hl : ∀ α, α ∈ l ↔ α ∈ c.mem f) :
    S.piece c (trl S c ψ zz) f = (l.flatMap (atl S c ψ zz)).toFinset := by
  ext a
  simp only [Setting.piece, mem_biUnion, List.mem_toFinset, List.mem_flatMap]
  constructor
  · rintro ⟨α, hα, ha⟩
    refine ⟨α, (hl α).2 hα, ?_⟩
    rcases α with p | r <;> simpa [atl] using ha
  · rintro ⟨α, hα, ha⟩
    refine ⟨α, (hl α).1 hα, ?_⟩
    rcases α with p | r <;> simpa [atl] using ha

lemma disj' (hI : InvK S c ψ zz Q c.nR) {α β' : DA (S.lift2 E C') ⊕ Fin c.nR} (h : α ≠ β') :
    ∀ x ∈ atl S c ψ zz α, ∀ y ∈ atl S c ψ zz β', x ≠ y :=
  fun x hx y hy e => atl_disj hI h hx (e ▸ hy)

lemma pieces (hG : c.GoodMu μ m β C) (hψ : Setting.PsiOK S c ψ) (hI : InvK S c ψ zz Q c.nR) (f : Fin c.nF) :
    ∃ cyc : List (FV V S.Δ × FV V S.Δ), cyc.toFinset = S.piece c (trl S c ψ zz) f ∧ cyc.Nodup ∧
      cyc.IsChain (fun a b => a.2 = b.1) ∧
      (∀ x y, cyc.head? = some x → cyc.getLast? = some y → y.2 = x.1) ∧
      ∀ a ∈ cyc, ∀ a' ∈ cyc, a ≠ a' → Disjoint (S.suppE a) (S.suppE a') := by
  obtain ⟨l, hl1, hl2, hl3, hl4, hl5, hl6, hl7⟩ := member_shape hG f
  have hmemf : ∀ a ∈ l.flatMap (atl S c ψ zz), ∃ α ∈ c.mem f, a ∈ atl S c ψ zz α := by
    intro a ha
    rw [List.mem_flatMap] at ha
    obtain ⟨α, hα, ha⟩ := ha
    exact ⟨α, (hl1 α).1 hα, ha⟩
  have hne := fun α => atl_ne_nil (S := S) (c := c) (ψ := ψ) (zz := zz) α
  rcases hl7 with ⟨a, b, d, rfl⟩ | ⟨a, b, rfl⟩
  · have hab : a ≠ b := by intro e; subst e; simp at hl2
    have had : a ≠ d := by intro e; subst e; simp at hl2
    have hbd : b ≠ d := by intro e; subst e; simp at hl2
    have hc1 : c.tgt a = c.src b := (List.isChain_cons_cons.1 hl3).1
    have hc2 : c.tgt b = c.src d := (List.isChain_cons_cons.1 (List.isChain_cons_cons.1 hl3).2).1
    have hc3 : c.tgt d = c.src a := hl4 a d rfl (by simp)
    have hcyc : [a, b, d].flatMap (atl S c ψ zz) = atl S c ψ zz a ++ atl S c ψ zz b ++ atl S c ψ zz d := by
      simp [List.flatMap_cons, List.append_assoc]
    have hch : (atl S c ψ zz a ++ atl S c ψ zz b ++ atl S c ψ zz d).IsChain (fun a b => a.2 = b.1) := by
      refine List.IsChain.append (List.IsChain.append (atl_chain a) (atl_chain b)
        (junction hI hc1)) (atl_chain d) ?_
      intro x hx y hy
      rw [List.getLast?_append_of_ne_nil _ (hne b)] at hx
      exact junction hI hc2 x hx y hy
    have hcl : ∀ x y, (atl S c ψ zz a ++ atl S c ψ zz b ++ atl S c ψ zz d).head? = some x →
        (atl S c ψ zz a ++ atl S c ψ zz b ++ atl S c ψ zz d).getLast? = some y → y.2 = x.1 := by
      intro x y hx hy
      rw [List.head?_append_of_ne_nil _ (by simp [hne a]), List.head?_append_of_ne_nil _ (hne a)] at hx
      rw [List.getLast?_append_of_ne_nil _ (hne d)] at hy
      exact (junction hI hc3 y hy x hx)
    rw [hcyc] at hmemf
    refine ⟨atl S c ψ zz a ++ atl S c ψ zz b ++ atl S c ψ zz d, ?_, ?_, hch, hcl,
      matching hG hψ hI hmemf hch hcl⟩
    · rw [piece_eq f [a, b, d] hl1, hcyc]
    · rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨atl_nodup a hI, atl_nodup b hI, disj' hI hab⟩, atl_nodup d hI, ?_⟩
      intro x hx y hy
      simp only [List.mem_append] at hx
      rcases hx with hx | hx
      · exact disj' hI had x hx y hy
      · exact disj' hI hbd x hx y hy
  · have hab : a ≠ b := by intro e; subst e; simp at hl2
    have hc1 : c.tgt a = c.src b := (List.isChain_cons_cons.1 hl3).1
    have hc2 : c.tgt b = c.src a := hl4 a b rfl (by simp)
    have hcyc : [a, b].flatMap (atl S c ψ zz) = atl S c ψ zz a ++ atl S c ψ zz b := by
      simp [List.flatMap_cons]
    have hch : (atl S c ψ zz a ++ atl S c ψ zz b).IsChain (fun a b => a.2 = b.1) :=
      List.IsChain.append (atl_chain a) (atl_chain b) (junction hI hc1)
    have hcl : ∀ x y, (atl S c ψ zz a ++ atl S c ψ zz b).head? = some x →
        (atl S c ψ zz a ++ atl S c ψ zz b).getLast? = some y → y.2 = x.1 := by
      intro x y hx hy
      rw [List.head?_append_of_ne_nil _ (hne a)] at hx
      rw [List.getLast?_append_of_ne_nil _ (hne b)] at hy
      exact (junction hI hc2 y hy x hx)
    rw [hcyc] at hmemf
    refine ⟨atl S c ψ zz a ++ atl S c ψ zz b, ?_, ?_, hch, hcl, matching hG hψ hI hmemf hch hcl⟩
    · rw [piece_eq f [a, b] hl1, hcyc]
    · rw [List.nodup_append]
      exact ⟨atl_nodup a hI, atl_nodup b hI, disj' hI hab⟩

end Pieces6

section Fin6
variable {V : Type} [Fintype V]
variable {S : Setting V} {E : V → V → Prop} {C' : V → Fin S.Δ → Prop}
variable {c : Circ (FV V S.Δ) (S.lift2 E C')} {ψ : Fin c.nW → FV V S.Δ}
variable {m : ℕ} {β C : ℝ} {μ : ℕ}

lemma valid_ends (hG : c.GoodMu μ m β C) (hψ : Setting.PsiOK S c ψ) (r : Fin c.nR) :
    S.Valid (es S c ψ r) ∧ S.Valid (et S c ψ r) := by
  have hG' := hG
  obtain ⟨-, -, -, -, -, -, -, -, -, h10⟩ := hG'
  have key : ∀ x : FV V S.Δ, (∃ p : DA (S.lift2 E C'), p.1.1 = x ∨ p.1.2 = x) → S.Valid x := by
    rintro x ⟨p, hp⟩
    have := (Setting.Arc_cls S (lift_arc (p.2 : S.lift E C' (p.1.1, p.1.2)))).2
    rcases hp with rfl | rfl
    · exact this.1
    · exact this.2
  constructor
  · unfold es
    rcases h : c.rs r with x | w
    · exact key x (h10 r x (Or.inl h))
    · simp only [Setting.phiG, Sum.elim_inr]; exact hψ.valid w
  · unfold et
    rcases h : c.rt r with x | w
    · exact key x (h10 r x (Or.inr h))
    · simp only [Setting.phiG, Sum.elim_inr]; exact hψ.valid w

end Fin6

end T6A

section Asym6
variable {V : Type} [Fintype V]
variable {S : Setting V} {E : V → V → Prop} {C' : V → Fin S.Δ → Prop}
variable {c : Circ (FV V S.Δ) (S.lift2 E C')} {ψ : Fin c.nW → FV V S.Δ}
variable {zz : Fin c.nR → ℕ → FV V S.Δ} {Q : ℝ} {k : ℕ}
variable {m : ℕ} {β C : ℝ}

/-- the auxiliary arcs ending at a vertex `g` of T4 are at most the arcs of `c` at `g` -/
lemma rs_rt_le (g : FV V S.Δ ⊕ Fin c.nW) :
    (#(univ.filter fun r : Fin c.nR => c.rs r = g) : ℝ) + #(univ.filter fun r : Fin c.nR => c.rt r = g) ≤
      #(univ.filter fun a : DA (S.lift2 E C') ⊕ Fin c.nR => c.src a = g) +
      #(univ.filter fun a : DA (S.lift2 E C') ⊕ Fin c.nR => c.tgt a = g) := by
  have a1 : #(univ.filter fun r : Fin c.nR => c.rs r = g) ≤
      #(univ.filter fun a : DA (S.lift2 E C') ⊕ Fin c.nR => c.src a = g) := by
    refine card_le_card_of_injOn (fun r => (Sum.inr r : DA (S.lift2 E C') ⊕ Fin c.nR)) ?_ ?_
    · intro r hr
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hr
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_univ _, hr⟩)
    · intro a _ b _ h; simpa using h
  have a2 : #(univ.filter fun r : Fin c.nR => c.rt r = g) ≤
      #(univ.filter fun a : DA (S.lift2 E C') ⊕ Fin c.nR => c.tgt a = g) := by
    refine card_le_card_of_injOn (fun r => (Sum.inr r : DA (S.lift2 E C') ⊕ Fin c.nR)) ?_ ?_
    · intro r hr
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hr
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_univ _, hr⟩)
    · intro a _ b _ h; simpa using h
  have a1' := (Nat.cast_le (α := ℝ)).2 a1
  have a2' := (Nat.cast_le (α := ℝ)).2 a2
  linarith

/-- the end count over a fibre, with a vertex-dependent degree bound -/
lemma end_count_gen (Gs : Finset (FV V S.Δ ⊕ Fin c.nW)) (e : V ⊕ Fin S.Δ)
    (hGs : ∀ g, el (S.phiG c ψ g) = e → g ∈ Gs) (bd : FV V S.Δ ⊕ Fin c.nW → ℝ)
    (hbd : ∀ g ∈ Gs, (#(univ.filter fun a : DA (S.lift2 E C') ⊕ Fin c.nR => c.src a = g) : ℝ) +
      #(univ.filter fun a : DA (S.lift2 E C') ⊕ Fin c.nR => c.tgt a = g) ≤ bd g) :
    (#(univ.filter fun r : Fin c.nR => el (es S c ψ r) = e) : ℝ) +
      #(univ.filter fun r : Fin c.nR => el (et S c ψ r) = e) ≤ ∑ g ∈ Gs, bd g := by
  have hs : #(univ.filter fun r : Fin c.nR => el (es S c ψ r) = e) ≤
      ∑ g ∈ Gs, #(univ.filter fun r : Fin c.nR => c.rs r = g) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun r : Fin c.nR => c.rs r) (t := Gs)]
    · exact sum_le_sum fun g _ => card_le_card (by intro r hr; simp only [mem_filter, mem_univ, true_and] at hr ⊢; exact hr.2)
    · intro r hr
      simp only [mem_filter, mem_univ, true_and, Finset.mem_coe] at hr ⊢
      exact hGs _ hr
  have ht : #(univ.filter fun r : Fin c.nR => el (et S c ψ r) = e) ≤
      ∑ g ∈ Gs, #(univ.filter fun r : Fin c.nR => c.rt r = g) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun r : Fin c.nR => c.rt r) (t := Gs)]
    · exact sum_le_sum fun g _ => card_le_card (by intro r hr; simp only [mem_filter, mem_univ, true_and] at hr ⊢; exact hr.2)
    · intro r hr
      simp only [mem_filter, mem_univ, true_and, Finset.mem_coe] at hr ⊢
      exact hGs _ hr
  have hs' : (#(univ.filter fun r : Fin c.nR => el (es S c ψ r) = e) : ℝ) ≤
      ∑ g ∈ Gs, (#(univ.filter fun r : Fin c.nR => c.rs r = g) : ℝ) := by exact_mod_cast hs
  have ht' : (#(univ.filter fun r : Fin c.nR => el (et S c ψ r) = e) : ℝ) ≤
      ∑ g ∈ Gs, (#(univ.filter fun r : Fin c.nR => c.rt r = g) : ℝ) := by exact_mod_cast ht
  have hsum : ∑ g ∈ Gs, ((#(univ.filter fun r : Fin c.nR => c.rs r = g) : ℝ) +
      #(univ.filter fun r : Fin c.nR => c.rt r = g)) ≤ ∑ g ∈ Gs, bd g :=
    sum_le_sum fun g hg => (rs_rt_le g).trans (hbd g hg)
  rw [sum_add_distrib] at hsum
  linarith

/-- the end count at a vertex element (W mapped to class-A vertices): `2 B_X + B` -/
lemma end_count_v (hψ : Setting.PsiOK S c ψ) {BX B : ℝ}
    (hBX : ∀ x : FV V S.Δ, (#(univ.filter fun a : DA (S.lift2 E C') ⊕ Fin c.nR => c.src a = Sum.inl x) : ℝ) +
      #(univ.filter fun a : DA (S.lift2 E C') ⊕ Fin c.nR => c.tgt a = Sum.inl x) ≤ BX)
    (hB : ∀ w : Fin c.nW, (#(univ.filter fun a : DA (S.lift2 E C') ⊕ Fin c.nR => c.src a = Sum.inr w) : ℝ) +
      #(univ.filter fun a : DA (S.lift2 E C') ⊕ Fin c.nR => c.tgt a = Sum.inr w) ≤ B) (hB0 : 0 ≤ B)
    (v : V) :
    (#(univ.filter fun r : Fin c.nR => el (es S c ψ r) = Sum.inl v) : ℝ) +
      #(univ.filter fun r : Fin c.nR => el (et S c ψ r) = Sum.inl v) ≤ 2 * BX + B := by
  set G1 : Finset (FV V S.Δ ⊕ Fin c.nW) := {Sum.inl (Sum.inl (v, false)), Sum.inl (Sum.inl (v, true))}
  set G2 : Finset (FV V S.Δ ⊕ Fin c.nW) := (univ.filter fun w => el (ψ w) = Sum.inl v).image Sum.inr
  have hG2 : #G2 ≤ 1 := by
    refine card_image_le.trans ?_
    rw [Finset.card_le_one]
    intro a ha b hb
    exact hψ.inj a b ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)
  have hdisj : Disjoint G1 G2 := by
    rw [disjoint_left]
    intro g h1 h2
    simp only [G1, G2, mem_insert, mem_singleton, mem_image] at h1 h2
    obtain ⟨w, -, rfl⟩ := h2
    rcases h1 with h | h <;> exact Sum.inr_ne_inl h
  let bd : FV V S.Δ ⊕ Fin c.nW → ℝ := fun g => Sum.elim (fun _ => BX) (fun _ => B) g
  have key := end_count_gen (S := S) (c := c) (ψ := ψ) (G1 ∪ G2) (Sum.inl v) (by
    intro g hg
    rcases g with x | w
    · apply mem_union_left
      simp only [Setting.phiG, Sum.elim_inl, id] at hg
      rcases x with ⟨u, b⟩ | k
      · simp only [el, Sum.inl.injEq] at hg
        subst hg
        cases b <;> simp [G1]
      · simp [el] at hg
    · apply mem_union_right
      simp only [Setting.phiG, Sum.elim_inr] at hg
      simp only [G2, mem_image, mem_filter, mem_univ, true_and]
      exact ⟨w, hg, rfl⟩) bd (by
    intro g _
    rcases g with x | w
    · exact hBX x
    · exact hB w)
  rw [sum_union hdisj] at key
  have s1 : ∑ g ∈ G1, bd g ≤ 2 * BX := by
    have : ∑ g ∈ G1, bd g ≤ #G1 • BX := by
      apply sum_le_card_nsmul; intro g hg
      simp only [G1, mem_insert, mem_singleton] at hg
      rcases hg with rfl | rfl <;> simp [bd]
    refine this.trans ?_
    rw [nsmul_eq_mul]
    have hc : (#G1 : ℝ) ≤ 2 := by exact_mod_cast card_le_two
    have hBX0 : 0 ≤ BX := le_trans (by positivity) (hBX (Sum.inl (v, false)))
    nlinarith
  have s2 : ∑ g ∈ G2, bd g ≤ B := by
    have : ∑ g ∈ G2, bd g ≤ #G2 • B := by
      apply sum_le_card_nsmul; intro g hg
      simp only [G2, mem_image] at hg
      obtain ⟨w, -, rfl⟩ := hg
      simp [bd]
    refine this.trans ?_
    rw [nsmul_eq_mul]
    have hc : (#G2 : ℝ) ≤ 1 := by exact_mod_cast hG2
    nlinarith
  linarith

end Asym6

section Greedy6
variable {V : Type} [Fintype V]

/-- greedy injection avoiding forbidden sets -/
lemma exists_inj_avoid (A : Finset V) (Forb : ℕ → Finset V) (M : ℕ) :
    ∀ n : ℕ, (∀ i < n, #(Forb i) ≤ M) → M + n < #A →
    ∃ g : ℕ → V, (∀ i < n, g i ∈ A ∧ g i ∉ Forb i) ∧ ∀ i < n, ∀ j < n, g i = g j → i = j := by
  intro n
  induction n with
  | zero =>
    intro _ hA
    obtain ⟨a, -⟩ := Finset.card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) hA)
    exact ⟨fun _ => a, fun i hi => absurd hi (by omega), fun i hi => absurd hi (by omega)⟩
  | succ n ih =>
    intro hF hA
    obtain ⟨g, hg1, hg2⟩ := ih (fun i hi => hF i (by omega)) (by omega)
    have hlt : #(Forb n ∪ (range n).image g) < #A := by
      have h1 := card_union_le (Forb n) ((range n).image g)
      have h2 : #((range n).image g) ≤ n := card_image_le.trans (by simp)
      have h3 := hF n (by omega)
      omega
    obtain ⟨x, hxA, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [mem_union, mem_image, mem_range, not_or, not_exists, not_and] at hx
    refine ⟨fun i => if i = n then x else g i, ?_, ?_⟩
    · intro i hi
      by_cases h : i = n
      · simp only [h, if_true]; exact ⟨hxA, hx.1⟩
      · simp only [h, if_false]; exact hg1 i (by omega)
    · intro i hi j hj hij
      by_cases h1 : i = n <;> by_cases h2 : j = n
      · omega
      · simp only [h1, h2, if_true, if_false] at hij
        exact absurd hij.symm (hx.2 j (by omega))
      · simp only [h1, h2, if_true, if_false] at hij
        exact absurd hij (hx.2 i (by omega))
      · simp only [h1, h2, if_false] at hij
        exact hg2 i (by omega) j (by omega) hij

end Greedy6

section Inj6
variable {V : Type} [Fintype V]
variable {S : Setting V} {E : V → V → Prop} {C' : V → Fin S.Δ → Prop}
variable {c : Circ (FV V S.Δ) (S.lift2 E C')}

/-- the optional underlying element of a vertex of T4 (none for the new vertices) -/
def oel (g : FV V S.Δ ⊕ Fin c.nW) : Option (V ⊕ Fin S.Δ) := Sum.elim (fun x => some (el x)) (fun _ => none) g

/-- the vertices of `G` sharing a member with the new vertex `w` -/
def forbW (c : Circ (FV V S.Δ) (S.lift2 E C')) (w : Fin c.nW) : Finset V :=
  univ.filter fun v => ∃ f, Sum.inr w ∈ c.verts f ∧ ∃ x, Sum.inl x ∈ c.verts f ∧ el x = Sum.inl v

end Inj6

end A2

end T8
end

end OverfullExplicit.Palette
