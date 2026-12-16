import OverfullExplicit.Palette.T6P
import OverfullExplicit.Palette.PieceK

/-!
# T8 with the prepaid budget: the hand-off from T6P and the assembly

* `piece_arcs_sum` (refined halving with exact multiplicities):
  `Σ_f #(arcs of piece f at x) ≤ Dinc x + Σ_r w_r · #(arcs of trail r at x)`.
* `trl_touch_le`: the arcs of one trail at an element are at most its ends there plus twice its free
  positions there.
* `handV`, `handC`: the T8 charge at `f = 0` is at most the final T6 charge plus the reserve degree
  (`chi_handoff`).
* `auxC_le`: colour degree of the trails at a vertex `≤ ends + free positions` (the balance lemma
  `fc_le`, in the form used by `Hyp8P.hfc`).
* `restr_sum`: `Σ_{x ∈ X_f} h_x ≤ 2 λ + 8 h*` (at most two unrestricted vertices per piece).
-/

namespace OverfullExplicit.Palette

open Finset
open scoped Classical

noncomputable section
namespace T8
namespace E4

variable {V : Type} [Fintype V]

section Halving
variable {S : Setting V} {E : V → V → Prop} {C' : V → Fin S.Δ → Prop}
variable {c : Circ (FV V S.Δ) (S.lift2 E C')} {tr : Fin c.nR → List (FV V S.Δ × FV V S.Δ)}

/-- **refined halving core**: the arc incidences of all pieces at a formal vertex -/
lemma piece_arcs_sum
    (huniq : ∀ p : DA (S.lift2 E C'), ∃! f, (Sum.inl p : DA (S.lift2 E C') ⊕ Fin c.nR) ∈ c.mem f)
    (x : FV V S.Δ) :
    ∑ f : Fin c.nF, (#((S.piece c tr f).filter fun a => a.1 = x ∨ a.2 = x) : ℝ) ≤
      Dinc S c x + ∑ r, wt S c r * #((tr r).toFinset.filter fun a => a.1 = x ∨ a.2 = x) := by
  set Dt : Finset (DA (S.lift2 E C')) := univ.filter fun p => p.1.1 = x ∨ p.1.2 = x with hDt
  set n : Fin c.nR → ℕ := fun r => #((tr r).toFinset.filter fun a => a.1 = x ∨ a.2 = x)
  have h2 : ∀ f, #((S.piece c tr f).filter fun a => a.1 = x ∨ a.2 = x) ≤
      #(Dt.filter fun p => (Sum.inl p : DA (S.lift2 E C') ⊕ Fin c.nR) ∈ c.mem f) +
        ∑ r ∈ univ.filter (fun r => (Sum.inr r : DA (S.lift2 E C') ⊕ Fin c.nR) ∈ c.mem f), n r := by
    intro f
    have hsub : ((S.piece c tr f).filter fun a => a.1 = x ∨ a.2 = x) ⊆
        ((Dt.filter fun p => (Sum.inl p : DA (S.lift2 E C') ⊕ Fin c.nR) ∈ c.mem f).image fun p => p.1) ∪
        (univ.filter (fun r => (Sum.inr r : DA (S.lift2 E C') ⊕ Fin c.nR) ∈ c.mem f)).biUnion
          (fun r => (tr r).toFinset.filter fun a => a.1 = x ∨ a.2 = x) := by
      intro a ha
      simp only [mem_filter] at ha
      obtain ⟨hpa, hax⟩ := ha
      obtain ⟨α, hα, hmatch⟩ := A2.mem_piece.1 hpa
      simp only [mem_union, mem_image, mem_filter, hDt, mem_univ, true_and, mem_biUnion, List.mem_toFinset]
      rcases α with p | r
      · left
        simp only at hmatch
        subst hmatch
        exact ⟨p, ⟨hax, hα⟩, rfl⟩
      · right
        simp only at hmatch
        exact ⟨r, hα, hmatch, hax⟩
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_biUnion_le))
  have hsum1 : ∑ f : Fin c.nF, #(Dt.filter fun p => (Sum.inl p : DA (S.lift2 E C') ⊕ Fin c.nR) ∈ c.mem f) = #Dt := by
    simp_rw [card_filter]
    rw [Finset.sum_comm]
    rw [card_eq_sum_ones]
    refine sum_congr rfl fun p _ => ?_
    obtain ⟨f0, hf0, hu⟩ := huniq p
    rw [Finset.sum_eq_single f0]
    · simp [hf0]
    · intro f _ hf
      simp only [ite_eq_right_iff, one_ne_zero]
      intro h
      exact hf (hu f h)
    · simp
  have hsum2 : ∑ f : Fin c.nF, ∑ r ∈ univ.filter (fun r => (Sum.inr r : DA (S.lift2 E C') ⊕ Fin c.nR) ∈ c.mem f),
      (n r : ℝ) = ∑ r, wt S c r * n r := by
    simp_rw [sum_filter]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  have h3 : ∑ f : Fin c.nF, (#((S.piece c tr f).filter fun a => a.1 = x ∨ a.2 = x) : ℝ) ≤
      ∑ f : Fin c.nF, ((#(Dt.filter fun p => (Sum.inl p : DA (S.lift2 E C') ⊕ Fin c.nR) ∈ c.mem f) : ℝ) +
        ∑ r ∈ univ.filter (fun r => (Sum.inr r : DA (S.lift2 E C') ⊕ Fin c.nR) ∈ c.mem f), (n r : ℝ)) :=
    sum_le_sum fun f _ => by exact_mod_cast h2 f
  rw [sum_add_distrib, hsum2] at h3
  have h4 : (∑ f : Fin c.nF, (#(Dt.filter fun p => (Sum.inl p : DA (S.lift2 E C') ⊕ Fin c.nR) ∈ c.mem f) : ℝ)) =
      Dinc S c x := by
    unfold Dinc; exact_mod_cast hsum1
  linarith

/-- the halving step: a piece at `x` has at least two arcs there -/
lemma touch_count_le (harc : ∀ f, ∀ a ∈ S.piece c tr f, S.Arc a) (hbal : ∀ f, S.FBal (S.piece c tr f))
    (x : FV V S.Δ) :
    2 * (#(univ.filter fun f : Fin c.nF => ∃ a ∈ S.piece c tr f, a.1 = x ∨ a.2 = x) : ℝ) ≤
      ∑ f : Fin c.nF, (#((S.piece c tr f).filter fun a => a.1 = x ∨ a.2 = x) : ℝ) := by
  have : 2 * #(univ.filter fun f : Fin c.nF => ∃ a ∈ S.piece c tr f, a.1 = x ∨ a.2 = x) ≤
      ∑ f : Fin c.nF, #((S.piece c tr f).filter fun a => a.1 = x ∨ a.2 = x) := by
    calc _ = ∑ f ∈ univ.filter (fun f : Fin c.nF => ∃ a ∈ S.piece c tr f, a.1 = x ∨ a.2 = x), 2 := by
          rw [sum_const, smul_eq_mul]; ring
      _ ≤ ∑ f ∈ univ.filter (fun f : Fin c.nF => ∃ a ∈ S.piece c tr f, a.1 = x ∨ a.2 = x),
            #((S.piece c tr f).filter fun a => a.1 = x ∨ a.2 = x) :=
          sum_le_sum fun f hf => touch_two (harc f) (hbal f) (by simpa using (mem_filter.1 hf).2)
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  exact_mod_cast this

end Halving

section Cards
variable {S : Setting V}

/-- colour pairs of `JC A` at `k` are at most the arcs of `A` at the formal vertex `k` -/
lemma card_JC_le (A : Finset (FV V S.Δ × FV V S.Δ)) (k : Fin S.Δ) :
    #(univ.filter fun v => JC S A v k) ≤ #(A.filter fun a => a.1 = Sum.inr k ∨ a.2 = Sum.inr k) := by
  let g : V → FV V S.Δ × FV V S.Δ := fun v =>
    if h : JC S A v k then h.choose else (Sum.inr k, Sum.inr k)
  have hg : ∀ v, JC S A v k → g v ∈ A ∧ S.base (g v) = some (Sum.inr (v, k)) := by
    intro v h; simp only [g, dif_pos h]; exact h.choose_spec
  refine card_le_card_of_injOn g ?_ ?_
  · intro v hv
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hv
    obtain ⟨h1, h2⟩ := hg v hv
    simp only [coe_filter, Set.mem_setOf_eq]
    exact ⟨h1, (A2.base_inc_C h2).2⟩
  · intro v hv w hw h
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hv hw
    have := (hg v hv).2
    rw [h, (hg w hw).2] at this
    simp only [Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at this
    exact this.1.symm

/-- the `G⁺`-degree of `J A` at a vertex is at most the arcs of `A` at that element (bases distinct) -/
lemma deg_J_le (A : Finset (FV V S.Δ × FV V S.Δ)) (hA : ∀ a ∈ A, S.Arc a) (v : V) :
    #(univ.filter fun w => JE S A v w) + #(univ.filter fun k => JC S A v k) ≤
      #(A.filter fun a => Sum.inl v = el a.1 ∨ Sum.inl v = el a.2) := by
  rw [← card_disjSum]
  have hne : (A.filter fun a => Sum.inl v = el a.1 ∨ Sum.inl v = el a.2).Nonempty ∨
      #((univ.filter fun w => JE S A v w).disjSum (univ.filter fun k => JC S A v k)) = 0 := by
    by_cases h : #((univ.filter fun w => JE S A v w).disjSum (univ.filter fun k => JC S A v k)) = 0
    · exact Or.inr h
    left
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h)
    rcases x with w | k
    · simp only [inl_mem_disjSum, mem_filter, mem_univ, true_and] at hx
      obtain ⟨a, ha, hb⟩ := hx
      refine ⟨a, mem_filter.2 ⟨ha, ?_⟩⟩
      rcases A2.base_inc_E (hA a ha) hb with h | h <;> simp [h, el]
    · simp only [inr_mem_disjSum, mem_filter, mem_univ, true_and] at hx
      obtain ⟨a, ha, hb⟩ := hx
      refine ⟨a, mem_filter.2 ⟨ha, ?_⟩⟩
      rcases (A2.base_inc_C hb).1 with h | h <;> simp [h, el]
  rcases hne with ⟨a0, ha0⟩ | h0
  · let g : V ⊕ Fin S.Δ → FV V S.Δ × FV V S.Δ := fun x => match x with
      | Sum.inl w => if h : JE S A v w then h.choose else a0
      | Sum.inr k => if h : JC S A v k then h.choose else a0
    refine card_le_card_of_injOn g ?_ ?_
    · intro x hx
      rw [mem_coe] at hx
      simp only [coe_filter, Set.mem_setOf_eq]
      rcases x with w | k
      · simp only [inl_mem_disjSum, mem_filter, mem_univ, true_and] at hx
        simp only [g, dif_pos hx]
        obtain ⟨h1, h2⟩ := hx.choose_spec
        refine ⟨h1, ?_⟩
        rcases A2.base_inc_E (hA _ h1) h2 with h | h <;> simp [h, el]
      · simp only [inr_mem_disjSum, mem_filter, mem_univ, true_and] at hx
        simp only [g, dif_pos hx]
        obtain ⟨h1, h2⟩ := hx.choose_spec
        refine ⟨h1, ?_⟩
        rcases (A2.base_inc_C h2).1 with h | h <;> simp [h, el]
    · intro x hx y hy h
      rw [mem_coe] at hx hy
      rcases x with w | k <;> rcases y with w' | k' <;>
        simp only [inl_mem_disjSum, inr_mem_disjSum, mem_filter, mem_univ, true_and] at hx hy <;>
        simp only [g, dif_pos hx, dif_pos hy] at h
      · have e1 := hx.choose_spec.2; rw [h, hy.choose_spec.2] at e1
        simp only [Option.some.injEq, Sum.inl.injEq, Sym2.eq_iff] at e1
        rcases e1 with ⟨-, e⟩ | ⟨e1, e2⟩
        · rw [e]
        · rw [← e1, e2]
      · have e1 := hx.choose_spec.2; rw [h, hy.choose_spec.2] at e1; simp at e1
      · have e1 := hx.choose_spec.2; rw [h, hy.choose_spec.2] at e1; simp at e1
      · have e1 := hx.choose_spec.2; rw [h, hy.choose_spec.2] at e1
        simp only [Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at e1
        rw [e1.2]
  · rw [h0]; exact Nat.zero_le _

/-- the formal incidences at `v_A` and `v_B` are at most the element incidences at `v` -/
lemma split_AB (A : Finset (FV V S.Δ × FV V S.Δ)) (hA : ∀ a ∈ A, S.Arc a) (v : V) :
    #(A.filter fun a => a.1 = Sum.inl (v, false) ∨ a.2 = Sum.inl (v, false)) +
      #(A.filter fun a => a.1 = Sum.inl (v, true) ∨ a.2 = Sum.inl (v, true)) ≤
      #(A.filter fun a => Sum.inl v = el a.1 ∨ Sum.inl v = el a.2) := by
  rw [← card_union_of_disjoint]
  · refine card_le_card fun a ha => ?_
    simp only [mem_union, mem_filter] at ha ⊢
    rcases ha with ⟨h1, h | h⟩ | ⟨h1, h | h⟩ <;> exact ⟨h1, by simp [h, el]⟩
  · rw [disjoint_left]
    intro a h1 h2
    simp only [mem_filter] at h1 h2
    have harc := hA a h1.1
    obtain ⟨⟨x, y⟩, -⟩ := (⟨a, rfl⟩ : ∃ b, b = a)
    rcases h1.2 with h | h <;> rcases h2.2 with h' | h'
    · rw [h] at h'; simp at h'
    · rcases a with ⟨a1, a2⟩; simp only at h h'; subst h; subst h'
      simp [Setting.Arc] at harc
    · rcases a with ⟨a1, a2⟩; simp only at h h'; subst h; subst h'
      simp [Setting.Arc] at harc
    · rw [h] at h'; simp at h'

end Cards

section Trl
variable {S : Setting V} {E : V → V → Prop} {C' : V → Fin S.Δ → Prop}
variable {c : Circ (FV V S.Δ) (S.lift2 E C')} {ψ : Fin c.nW → FV V S.Δ}
variable {zz : Fin c.nR → ℕ → FV V S.Δ}

/-- the free positions of trail `r` at `e` -/
def frp (zz : Fin c.nR → ℕ → FV V S.Δ) (r : Fin c.nR) (e : V ⊕ Fin S.Δ) : Finset (Fin c.nR × ℕ) :=
  (A2.freepos S c ψ zz c.nR e).filter fun p => p.1 = r

/-- the arcs of one trail at an element: ends there plus twice the free positions there -/
lemma trl_touch_le {Q : ℝ} (hI : A2.InvK S c ψ zz Q c.nR) (r : Fin c.nR) (e : V ⊕ Fin S.Δ) :
    (#((A2.trl S c ψ zz r).toFinset.filter fun a => e = el a.1 ∨ e = el a.2) : ℝ) ≤
      endc S c ψ r e + 2 * #(frp (ψ := ψ) zz r e) := by
  set FP := frp (ψ := ψ) zz r e
  set St : Finset (FV V S.Δ × FV V S.Δ) := if el (A2.es S c ψ r) = e then {(zz r 0, zz r 1)} else ∅
  set En : Finset (FV V S.Δ × FV V S.Δ) :=
    if el (A2.et S c ψ r) = e then {(zz r (A2.ell S c ψ r - 1), zz r (A2.ell S c ψ r))} else ∅
  have hsub : ((A2.trl S c ψ zz r).toFinset.filter fun a => e = el a.1 ∨ e = el a.2) ⊆
      (FP.image fun p => (zz p.1 p.2, zz p.1 (p.2 + 1))) ∪ (FP.image fun p => (zz p.1 (p.2 - 1), zz p.1 p.2)) ∪
      St ∪ En := by
    intro a ha
    simp only [mem_filter, List.mem_toFinset] at ha
    obtain ⟨hat, h⟩ := ha
    obtain ⟨i, hi, rfl⟩ := A2.mem_trl.1 hat
    have hl5 := A2.ell_le (S := S) (c := c) (ψ := ψ) r
    obtain ⟨e0, eL⟩ := hI.ends r r.isLt
    simp only [mem_union, mem_image, FP, frp, A2.freepos, mem_filter, mem_product, mem_univ, mem_range,
      true_and, Prod.exists, St, En]
    rcases h with h | h
    · by_cases hi0 : i = 0
      · subst hi0
        left; right
        rw [if_pos (by rw [← e0]; exact h.symm)]; simp
      · left; left; left
        exact ⟨r, i, ⟨⟨by omega, r.isLt, by omega, hi, h.symm⟩, rfl⟩, rfl⟩
    · by_cases hiL : i + 1 = A2.ell S c ψ r
      · right
        rw [if_pos (by rw [← eL, ← hiL]; exact h.symm)]
        rw [← hiL]; simp
      · left; left; right
        exact ⟨r, i + 1, ⟨⟨by omega, r.isLt, by omega, by omega, h.symm⟩, rfl⟩, by simp⟩
  have hc := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le card_image_le)) le_rfl)) le_rfl))
  have hSt : (#St : ℝ) = if el (A2.es S c ψ r) = e then 1 else 0 := by
    simp only [St]; split_ifs <;> simp
  have hEn : (#En : ℝ) = if el (A2.et S c ψ r) = e then 1 else 0 := by
    simp only [En]; split_ifs <;> simp
  have hc' : (#((A2.trl S c ψ zz r).toFinset.filter fun a => e = el a.1 ∨ e = el a.2) : ℝ) ≤
      #FP + #FP + #St + #En := by exact_mod_cast hc
  unfold endc
  linarith

/-- the free positions split by trail -/
lemma freepos_sum (e : V ⊕ Fin S.Δ) (g : Fin c.nR → ℝ) :
    ∑ p ∈ A2.freepos S c ψ zz c.nR e, g p.1 = ∑ r, g r * #(frp (ψ := ψ) zz r e) := by
  rw [← sum_fiberwise_of_maps_to (g := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun p hp => by rw [(mem_filter.1 hp).2]

end Trl

section Hand
variable {S : Setting V} {E : V → V → Prop} {C' : V → Fin S.Δ → Prop}
variable {c : Circ (FV V S.Δ) (S.lift2 E C')} {ψ : Fin c.nW → FV V S.Δ}
variable {zz : Fin c.nR → ℕ → FV V S.Δ} {μ m : ℕ} {β C : ℝ}

lemma Fx_inl (ω : ℝ) (v : V) :
    Fx S c ω (Sum.inl v) = Dinc S c (Sum.inl (v, false)) + Dinc S c (Sum.inl (v, true)) := by
  unfold Fx; simp only [om, Sum.elim_inl, one_mul]
  have : (univ.filter fun x : FV V S.Δ => el x = Sum.inl v) = {Sum.inl (v, false), Sum.inl (v, true)} := by
    ext x; rcases x with ⟨u, (_ | _)⟩ | k <;> simp [el, eq_comm]
  rw [this, sum_pair (by simp)]

lemma Fx_inr (ω : ℝ) (k : Fin S.Δ) : Fx S c ω (Sum.inr k) = ω * Dinc S c (Sum.inr k) := by
  unfold Fx; simp only [om, Sum.elim_inr]
  have : (univ.filter fun x : FV V S.Δ => el x = Sum.inr k) = {Sum.inr k} := by
    ext x; rcases x with ⟨u, b⟩ | k0 <;> simp [el, eq_comm]
  rw [this, sum_singleton]

lemma trl_arc' {Q : ℝ} (hI : A2.InvK S c ψ zz Q c.nR) (r : Fin c.nR) :
    ∀ a ∈ (A2.trl S c ψ zz r).toFinset, S.Arc a :=
  fun a ha => (A2.trl_arc hI (List.mem_toFinset.1 ha)).1

/-- **hand-off, vertex commitments**: `2 #{f | v ∈ X_f} ≤ Fx(v) + Σ_r w_r (ends + 2 free)` -/
lemma handV1 (hS : S.Sub E C') (hG : c.GoodMu μ m β C) {gT Q : ℝ}
    (hT : S.TrailsG E C' gT c ψ (A2.trl S c ψ zz)) (hI : A2.InvK S c ψ zz Q c.nR) (ω : ℝ) (v : V) :
    2 * (cmt S (fun f => JC S (pcs S c (A2.trl S c ψ zz) f)) 0 c.nF v : ℝ) ≤
      Fx S c ω (Sum.inl v) + ∑ r, wt S c r * (endc S c ψ r (Sum.inl v) + 2 * #(frp (ψ := ψ) zz r (Sum.inl v))) := by
  set tr := A2.trl S c ψ zz
  set T : FV V S.Δ → Finset (Fin c.nF) := fun x => univ.filter fun f => ∃ a ∈ S.piece c tr f, a.1 = x ∨ a.2 = x
  have hsub : ((Ico 0 c.nF).filter fun f => v ∈ Xof S (JC S (pcs S c tr f))) ⊆
      (T (Sum.inl (v, false))).image Fin.val ∪ (T (Sum.inl (v, true))).image Fin.val := by
    intro f hf
    simp only [mem_filter, mem_Ico, Xof, mem_univ, true_and] at hf
    obtain ⟨⟨-, hfn⟩, k, a, ha, hb⟩ := hf
    rw [A2.pcs_eq hfn] at ha
    simp only [mem_union, mem_image, T, mem_filter, mem_univ, true_and]
    rcases (A2.base_inc_C hb).1 with h | h
    · right; exact ⟨⟨f, hfn⟩, ⟨a, ha, Or.inl h⟩, rfl⟩
    · left; exact ⟨⟨f, hfn⟩, ⟨a, ha, Or.inr h⟩, rfl⟩
  have hcmt : (cmt S (fun f => JC S (pcs S c tr f)) 0 c.nF v : ℝ) ≤ #(T (Sum.inl (v, false))) + #(T (Sum.inl (v, true))) := by
    unfold cmt
    have := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
    exact_mod_cast this
  have harc := fun f => (A2.piece_facts hS hT hG f).1
  have hbal := fun f => (A2.piece_facts hS hT hG f).2.2.1
  have huniq := hG.2.1
  have hx : ∀ x, 2 * (#(T x) : ℝ) ≤ Dinc S c x + ∑ r, wt S c r * #((tr r).toFinset.filter fun a => a.1 = x ∨ a.2 = x) :=
    fun x => (touch_count_le harc hbal x).trans (piece_arcs_sum huniq x)
  have hsplit : ∀ r, (#((tr r).toFinset.filter fun a => a.1 = Sum.inl (v, false) ∨ a.2 = Sum.inl (v, false)) : ℝ) +
      #((tr r).toFinset.filter fun a => a.1 = Sum.inl (v, true) ∨ a.2 = Sum.inl (v, true)) ≤
      endc S c ψ r (Sum.inl v) + 2 * #(frp (ψ := ψ) zz r (Sum.inl v)) := by
    intro r
    have h1 := split_AB _ (trl_arc' hI r) v
    have h2 := trl_touch_le hI r (Sum.inl v)
    have h1' : (#((tr r).toFinset.filter fun a => a.1 = Sum.inl (v, false) ∨ a.2 = Sum.inl (v, false)) : ℝ) +
      #((tr r).toFinset.filter fun a => a.1 = Sum.inl (v, true) ∨ a.2 = Sum.inl (v, true)) ≤
      #((tr r).toFinset.filter fun a => Sum.inl v = el a.1 ∨ Sum.inl v = el a.2) := by exact_mod_cast h1
    linarith
  have hsum : ∑ r, wt S c r * (#((tr r).toFinset.filter fun a => a.1 = Sum.inl (v, false) ∨ a.2 = Sum.inl (v, false)) : ℝ) +
      ∑ r, wt S c r * #((tr r).toFinset.filter fun a => a.1 = Sum.inl (v, true) ∨ a.2 = Sum.inl (v, true)) ≤
      ∑ r, wt S c r * (endc S c ψ r (Sum.inl v) + 2 * #(frp (ψ := ψ) zz r (Sum.inl v))) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun r _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hsplit r) (wt_nn r)
  have := hx (Sum.inl (v, false)); have := hx (Sum.inl (v, true))
  rw [Fx_inl]
  linarith

/-- **hand-off, colour commitments** -/
lemma handC1 (hS : S.Sub E C') (hG : c.GoodMu μ m β C) {gT Q : ℝ}
    (hT : S.TrailsG E C' gT c ψ (A2.trl S c ψ zz)) (hI : A2.InvK S c ψ zz Q c.nR) {ω : ℝ} (hω : 0 ≤ ω)
    (k : Fin S.Δ) :
    ω * (ccmt S (fun f => JC S (pcs S c (A2.trl S c ψ zz) f)) 0 c.nF k : ℝ) ≤
      Fx S c ω (Sum.inr k) + ∑ r, wt S c r * ω * (endc S c ψ r (Sum.inr k) + 2 * #(frp (ψ := ψ) zz r (Sum.inr k))) := by
  set tr := A2.trl S c ψ zz
  have h1 : (ccmt S (fun f => JC S (pcs S c tr f)) 0 c.nF k : ℝ) ≤
      ∑ f : Fin c.nF, (#((S.piece c tr f).filter fun a => a.1 = Sum.inr k ∨ a.2 = Sum.inr k) : ℝ) := by
    unfold ccmt
    rw [← range_eq_Ico]
    push_cast
    rw [← Fin.sum_univ_eq_sum_range (fun f => (cdeg8 S (JC S (pcs S c tr f)) k : ℝ))]
    refine sum_le_sum fun f _ => ?_
    rw [A2.pcs_eq f.isLt]
    unfold cdeg8
    exact_mod_cast card_JC_le _ k
  have h2 := piece_arcs_sum (tr := tr) hG.2.1 (Sum.inr k)
  have h3 : ∀ r, (#((tr r).toFinset.filter fun a => a.1 = Sum.inr k ∨ a.2 = Sum.inr k) : ℝ) ≤
      endc S c ψ r (Sum.inr k) + 2 * #(frp (ψ := ψ) zz r (Sum.inr k)) := by
    intro r
    have := trl_touch_le hI r (Sum.inr k)
    have e : ((tr r).toFinset.filter fun a => a.1 = Sum.inr k ∨ a.2 = Sum.inr k) =
        ((tr r).toFinset.filter fun a => Sum.inr k = el a.1 ∨ Sum.inr k = el a.2) := by
      congr 1; ext a
      constructor
      · rintro (h | h) <;> simp [h, el]
      · rintro (h | h)
        · left; rcases a with ⟨(⟨u, b⟩ | k'), a2⟩ <;> simp_all [el]
        · right; rcases a with ⟨a1, (⟨u, b⟩ | k')⟩ <;> simp_all [el]
    rw [e]; exact this
  have h4 : ∑ r, wt S c r * (#((tr r).toFinset.filter fun a => a.1 = Sum.inr k ∨ a.2 = Sum.inr k) : ℝ) ≤
      ∑ r, wt S c r * (endc S c ψ r (Sum.inr k) + 2 * #(frp (ψ := ψ) zz r (Sum.inr k))) :=
    sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (h3 r) (wt_nn r)
  rw [Fx_inr]
  have h5 : ∑ r, wt S c r * ω * (endc S c ψ r (Sum.inr k) + 2 * #(frp (ψ := ψ) zz r (Sum.inr k))) =
      ω * ∑ r, wt S c r * (endc S c ψ r (Sum.inr k) + 2 * #(frp (ψ := ψ) zz r (Sum.inr k))) := by
    rw [mul_sum]; refine sum_congr rfl fun r _ => by ring
  rw [h5, ← mul_add]
  exact mul_le_mul_of_nonneg_left (h1.trans (h2.trans (by linarith))) hω

end Hand

section Hand2
variable {S : Setting V} {E : V → V → Prop} {C' : V → Fin S.Δ → Prop}
variable {c : Circ (FV V S.Δ) (S.lift2 E C')} {ψ : Fin c.nW → FV V S.Δ}
variable {zz : Fin c.nR → ℕ → FV V S.Δ} {μ m : ℕ} {β C : ℝ}

lemma alltr_touch_le {Q : ℝ} (hI : A2.InvK S c ψ zz Q c.nR) (e : V ⊕ Fin S.Δ) :
    (#((AllTr c (A2.trl S c ψ zz)).filter fun a => e = el a.1 ∨ e = el a.2) : ℝ) ≤
      ∑ r, (endc S c ψ r e + 2 * #(frp (ψ := ψ) zz r e)) := by
  have h1 : ((AllTr c (A2.trl S c ψ zz)).filter fun a => e = el a.1 ∨ e = el a.2) =
      univ.biUnion fun r => (A2.trl S c ψ zz r).toFinset.filter fun a => e = el a.1 ∨ e = el a.2 := by
    unfold AllTr; rw [filter_biUnion]
  rw [h1]
  have := card_biUnion_le (s := univ) (t := fun r => (A2.trl S c ψ zz r).toFinset.filter fun a => e = el a.1 ∨ e = el a.2)
  have h2 : (#(univ.biUnion fun r => (A2.trl S c ψ zz r).toFinset.filter fun a => e = el a.1 ∨ e = el a.2) : ℝ) ≤
      ∑ r, (#((A2.trl S c ψ zz r).toFinset.filter fun a => e = el a.1 ∨ e = el a.2) : ℝ) := by exact_mod_cast this
  exact h2.trans (sum_le_sum fun r _ => trl_touch_le hI r e)

lemma sum_pos (e : V ⊕ Fin S.Δ) : ∑ r, (endc S c ψ r e + 2 * (#(frp (ψ := ψ) zz r e) : ℝ)) =
    ∑ r, endc S c ψ r e + 2 * #(A2.freepos S c ψ zz c.nR e) := by
  rw [sum_add_distrib, ← mul_sum]
  have := freepos_sum (ψ := ψ) (zz := zz) e (fun _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one, one_mul] at this
  rw [this]

/-- the trail degree at a vertex is at most its prepaid physical weight -/
lemma aux_deg_le {Q : ℝ} (hI : A2.InvK S c ψ zz Q c.nR) (v : V) :
    (deg8 S (S.auxE c (A2.trl S c ψ zz)) (S.auxC c (A2.trl S c ψ zz)) v : ℝ) ≤
      ∑ r, endc S c ψ r (Sum.inl v) + 2 * #(A2.freepos S c ψ zz c.nR (Sum.inl v)) := by
  unfold deg8
  rw [A2.auxE_eq, A2.auxC_eq]
  have h1 := deg_J_le (AllTr c (A2.trl S c ψ zz)) (fun a ha => by simp only [AllTr, mem_biUnion, mem_univ, true_and, List.mem_toFinset] at ha; obtain ⟨r, hr⟩ := ha; exact (A2.trl_arc hI hr).1) v
  have h2 := alltr_touch_le hI (Sum.inl v)
  rw [sum_pos] at h2
  have h1' : ((#(univ.filter fun w => JE S (AllTr c (A2.trl S c ψ zz)) v w) +
      #(univ.filter fun k => JC S (AllTr c (A2.trl S c ψ zz)) v k) : ℕ) : ℝ) ≤
      #((AllTr c (A2.trl S c ψ zz)).filter fun a => Sum.inl v = el a.1 ∨ Sum.inl v = el a.2) := by exact_mod_cast h1
  push_cast at h1' ⊢
  linarith

lemma aux_cdeg_le {Q : ℝ} (hI : A2.InvK S c ψ zz Q c.nR) (k : Fin S.Δ) :
    (cdeg8 S (S.auxC c (A2.trl S c ψ zz)) k : ℝ) ≤
      ∑ r, (endc S c ψ r (Sum.inr k) + 2 * #(frp (ψ := ψ) zz r (Sum.inr k))) := by
  unfold cdeg8
  rw [A2.auxC_eq]
  have h1 := card_JC_le (AllTr c (A2.trl S c ψ zz)) k
  have h2 := alltr_touch_le hI (Sum.inr k)
  have e : ((AllTr c (A2.trl S c ψ zz)).filter fun a => a.1 = Sum.inr k ∨ a.2 = Sum.inr k) =
      ((AllTr c (A2.trl S c ψ zz)).filter fun a => Sum.inr k = el a.1 ∨ Sum.inr k = el a.2) := by
    congr 1; ext a
    constructor
    · rintro (h | h) <;> simp [h, el]
    · rintro (h | h)
      · left; rcases a with ⟨(⟨u, b⟩ | k'), a2⟩ <;> simp_all [el]
      · right; rcases a with ⟨a1, (⟨u, b⟩ | k')⟩ <;> simp_all [el]
  rw [e] at h1
  have h1' : (#(univ.filter fun v => JC S (AllTr c (A2.trl S c ψ zz)) v k) : ℝ) ≤
      #((AllTr c (A2.trl S c ψ zz)).filter fun a => Sum.inr k = el a.1 ∨ Sum.inr k = el a.2) := by exact_mod_cast h1
  linarith

/-- the colour of the colour arc at a trail position -/
def colAt (zz : Fin c.nR → ℕ → FV V S.Δ) (p : Fin c.nR × ℕ) : V ⊕ Fin S.Δ :=
  if p.2 = 0 then el (zz p.1 1) else if p.2 = A2.ell S c ψ p.1 then el (zz p.1 (A2.ell S c ψ p.1 - 1))
  else if cls (zz p.1 p.2) = 0 then el (zz p.1 (p.2 - 1)) else el (zz p.1 (p.2 + 1))

lemma colour_arc_shape {a : FV V S.Δ × FV V S.Δ} {v : V} {k : Fin S.Δ}
    (hb : S.base a = some (Sum.inr (v, k))) :
    (a.1 = Sum.inl (v, true) ∧ a.2 = Sum.inr k) ∨ (a.1 = Sum.inr k ∧ a.2 = Sum.inl (v, false)) := by
  rcases a with ⟨(⟨u', (_ | _)⟩ | d), (⟨v', (_ | _)⟩ | e)⟩ <;>
    simp only [Setting.base, reduceCtorEq, Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at hb <;>
    simp only
  · obtain ⟨rfl, rfl⟩ := hb; simp
  · obtain ⟨rfl, rfl⟩ := hb; simp

/-- **the balance lemma** (`fc_le`): the colour degree of the trails at a vertex is at
most its ends there plus its free positions there -/
lemma auxC_le {Q : ℝ} (hI : A2.InvK S c ψ zz Q c.nR) (v : V) :
    (#(univ.filter fun k => S.auxC c (A2.trl S c ψ zz) v k) : ℝ) ≤
      ∑ r, endc S c ψ r (Sum.inl v) + #(A2.freepos S c ψ zz c.nR (Sum.inl v)) := by
  set St : Finset (Fin c.nR × ℕ) := (univ.filter fun r : Fin c.nR => el (A2.es S c ψ r) = Sum.inl v).image fun r => (r, 0)
  set En : Finset (Fin c.nR × ℕ) := (univ.filter fun r : Fin c.nR => el (A2.et S c ψ r) = Sum.inl v).image
    fun r => (r, A2.ell S c ψ r)
  set FP := A2.freepos S c ψ zz c.nR (Sum.inl v)
  have hsub : (univ.filter fun k => S.auxC c (A2.trl S c ψ zz) v k).image Sum.inr ⊆
      (St ∪ En ∪ FP).image (colAt (ψ := ψ) zz) := by
    intro x hx
    simp only [mem_image, mem_filter, mem_univ, true_and] at hx
    obtain ⟨k, ⟨r, a, ha, hb⟩, rfl⟩ := hx
    obtain ⟨i, hi, rfl⟩ := A2.mem_trl.1 ha
    obtain ⟨e0, eL⟩ := hI.ends r r.isLt
    have hl5 := A2.ell_le (S := S) (c := c) (ψ := ψ) r
    simp only [mem_image, mem_union, St, En, FP, A2.freepos, mem_filter, mem_univ, true_and, mem_product,
      mem_range, Prod.exists]
    rcases colour_arc_shape hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only at h1 h2
      by_cases hi0 : i = 0
      · subst hi0
        refine ⟨r, 0, Or.inl (Or.inl ⟨r, by rw [← e0, h1]; rfl, rfl⟩), ?_⟩
        simp [colAt, h2, el]
      · refine ⟨r, i, Or.inr ⟨by omega, r.isLt, by omega, hi, by rw [h1]; rfl⟩, ?_⟩
        simp only [colAt, if_neg hi0, if_neg (show i ≠ A2.ell S c ψ r by omega), h1, cls]
        simp [h2, el]
    · simp only at h1 h2
      by_cases hiL : i + 1 = A2.ell S c ψ r
      · refine ⟨r, i + 1, Or.inl (Or.inr ⟨r, by rw [← eL, ← hiL, h2]; rfl, by rw [hiL]⟩), ?_⟩
        simp only [colAt, if_neg (show i + 1 ≠ 0 by omega), if_pos hiL]
        rw [← hiL, show i + 1 - 1 = i by omega, h1]; rfl
      · refine ⟨r, i + 1, Or.inr ⟨by omega, r.isLt, by omega, by omega, by rw [h2]; rfl⟩, ?_⟩
        simp only [colAt, if_neg (show i + 1 ≠ 0 by omega), if_neg hiL, h2, cls, if_true,
          show i + 1 - 1 = i by omega, h1]
        rfl
  have hc := (card_le_card hsub).trans card_image_le
  rw [card_image_of_injective _ Sum.inr_injective] at hc
  have hc2 := hc.trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have hSt : #St ≤ #(univ.filter fun r : Fin c.nR => el (A2.es S c ψ r) = Sum.inl v) := card_image_le
  have hEn : #En ≤ #(univ.filter fun r : Fin c.nR => el (A2.et S c ψ r) = Sum.inl v) := card_image_le
  have hends : ∑ r, endc S c ψ r (Sum.inl v) = (#(univ.filter fun r : Fin c.nR => el (A2.es S c ψ r) = Sum.inl v) : ℝ) +
      #(univ.filter fun r : Fin c.nR => el (A2.et S c ψ r) = Sum.inl v) := by
    unfold endc
    rw [sum_add_distrib]
    simp only [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
  rw [hends]
  have : (#(univ.filter fun k => S.auxC c (A2.trl S c ψ zz) v k) : ℝ) ≤ #St + #En + #FP := by exact_mod_cast hc2
  have h1 : (#St : ℝ) ≤ #(univ.filter fun r : Fin c.nR => el (A2.es S c ψ r) = Sum.inl v) := by exact_mod_cast hSt
  have h2 : (#En : ℝ) ≤ #(univ.filter fun r : Fin c.nR => el (A2.et S c ψ r) = Sum.inl v) := by exact_mod_cast hEn
  linarith

end Hand2

section Restr
variable {S : Setting V} {E : V → V → Prop} {C' : V → Fin S.Δ → Prop}
variable {c : Circ (FV V S.Δ) (S.lift2 E C')} {ψ : Fin c.nW → FV V S.Δ}
variable {zz : Fin c.nR → ℕ → FV V S.Δ} {μ m : ℕ} {β C : ℝ}

/-- a member has at most two old ordinary T4 vertices (`GoodMu` fields 3, 4) -/
lemma hold2 (hG : c.GoodMu μ m β C) (f : Fin c.nF) :
    #((c.verts f).filter fun g => ∃ y : V × Bool, g = Sum.inl (Sum.inl y)) ≤ 2 := by
  obtain ⟨-, -, h3, h4, -⟩ := hG
  by_cases hp : ∃ p, (Sum.inl p : DA (S.lift2 E C') ⊕ Fin c.nR) ∈ c.mem f
  · obtain ⟨p, hp⟩ := hp
    obtain ⟨w, -, hv⟩ := h3 f p hp
    rw [hv]
    refine (card_le_card (t := {Sum.inl p.1.1, Sum.inl p.1.2}) ?_).trans card_le_two
    intro g hg
    simp only [mem_filter, mem_insert, mem_singleton] at hg ⊢
    obtain ⟨hm, y, hy⟩ := hg
    rcases hm with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · rw [h] at hy; simp at hy
  · push Not at hp
    have := h4 f (fun a ha => by
      rcases a with p | r
      · exact absurd ha (hp p)
      · exact ⟨r, rfl⟩)
    refine (card_le_card ?_).trans (this.trans (by norm_num))
    intro g hg
    simp only [mem_filter] at hg ⊢
    obtain ⟨y, rfl⟩ := hg.2
    exact ⟨hg.1, _, rfl⟩

/-- an unrestricted colour-carrying vertex of a piece is an old vertex of its member -/
lemma unres_old {hstar cV cC ω : ℝ} (hI : InvKP S c ψ zz ω hstar cV cC c.nR)
    (hψr : ∀ w v, el (ψ w) = Sum.inl v → hdef S v ≤ hstar) (f : Fin c.nF) (x : V)
    (hx : ∃ k, JC S (S.piece c (A2.trl S c ψ zz) f) x k) (hu : hstar < hdef S x) :
    ∃ b, (Sum.inl (Sum.inl (x, b)) : FV V S.Δ ⊕ Fin c.nW) ∈ c.verts f := by
  obtain ⟨k, a, ha, hb⟩ := hx
  obtain ⟨α, hα, hmatch⟩ := A2.mem_piece.1 ha
  rcases α with p | r
  · simp only at hmatch
    subst hmatch
    rcases colour_arc_shape hb with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact ⟨true, by have := A2.src_mem_verts (c := c) hα; simpa [Circ.src, h1] using this⟩
    · exact ⟨false, by have := A2.tgt_mem_verts (c := c) hα; simpa [Circ.tgt, h2] using this⟩
  · simp only at hmatch
    obtain ⟨i, hi, rfl⟩ := A2.mem_trl.1 hmatch
    obtain ⟨e0, eL⟩ := hI.base.ends r r.isLt
    rcases colour_arc_shape hb with ⟨h1, -⟩ | ⟨-, h2⟩
    · simp only at h1
      by_cases hi0 : i = 0
      · subst hi0
        rw [e0] at h1
        unfold A2.es at h1
        rcases hrs : c.rs r with y | w <;> rw [hrs] at h1 <;>
          simp only [Setting.phiG, Sum.elim_inl, id, Sum.elim_inr] at h1
        · subst h1; exact ⟨true, by have := A2.src_mem_verts (c := c) hα; simpa [Circ.src, hrs] using this⟩
        · exact absurd (hψr w x (by rw [h1]; rfl)) (not_le.2 hu)
      · exact absurd (hI.restr r r.isLt i (by omega) hi x (by rw [h1]; rfl)) (not_le.2 hu)
    · simp only at h2
      by_cases hiL : i + 1 = A2.ell S c ψ r
      · rw [hiL, eL] at h2
        unfold A2.et at h2
        rcases hrt : c.rt r with y | w <;> rw [hrt] at h2 <;>
          simp only [Setting.phiG, Sum.elim_inl, id, Sum.elim_inr] at h2
        · subst h2; exact ⟨false, by have := A2.tgt_mem_verts (c := c) hα; simpa [Circ.tgt, hrt] using this⟩
        · exact absurd (hψr w x (by rw [h2]; rfl)) (not_le.2 hu)
      · exact absurd (hI.restr r r.isLt (i + 1) (by omega) (by omega) x (by rw [h2]; rfl)) (not_le.2 hu)

/-- **the deficiency sum of a piece**: `Σ_{x ∈ X_f} h_x ≤ 2λ + 8h*` -/
lemma restr_sum (hG : c.GoodMu μ m β C) {hstar lam cV cC ω : ℝ} (hI : InvKP S c ψ zz ω hstar cV cC c.nR)
    (hψr : ∀ w v, el (ψ w) = Sum.inl v → hdef S v ≤ hstar) (hlam : ∀ v, hdef S v ≤ lam)
    (hs0 : 0 ≤ hstar) (hsl : hstar ≤ lam) (f : Fin c.nF)
    (hX : #(Xof S (JC S (S.piece c (A2.trl S c ψ zz) f))) ≤ 10) :
    ∑ x ∈ Xof S (JC S (S.piece c (A2.trl S c ψ zz) f)), hdef S x ≤ 2 * lam + 8 * hstar := by
  set X := Xof S (JC S (S.piece c (A2.trl S c ψ zz) f))
  set U := X.filter fun x => hstar < hdef S x
  have hU : #U ≤ 2 := by
    let g : V → FV V S.Δ ⊕ Fin c.nW := fun x =>
      if h : ∃ b, (Sum.inl (Sum.inl (x, b)) : FV V S.Δ ⊕ Fin c.nW) ∈ c.verts f then Sum.inl (Sum.inl (x, h.choose))
      else Sum.inl (Sum.inl (x, false))
    refine le_trans (card_le_card_of_injOn g ?_ ?_) (hold2 hG f)
    · intro x hx
      simp only [U, X, coe_filter, Xof, mem_univ, true_and, Set.mem_setOf_eq] at hx
      have hb := unres_old hI hψr f x (by simpa using hx.1) hx.2
      simp only [coe_filter, Set.mem_setOf_eq, g, dif_pos hb]
      exact ⟨hb.choose_spec, _, rfl⟩
    · intro x _ y _ h
      simp only [g] at h
      split_ifs at h <;> simp_all
  have hsplit := sum_filter_add_sum_filter_not X (fun x => hstar < hdef S x) (hdef S)
  have h1 : ∑ x ∈ U, hdef S x ≤ #U * lam := by
    rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun x _ => hlam x
  have h2 : ∑ x ∈ X.filter (fun x => ¬ hstar < hdef S x), hdef S x ≤ #(X.filter fun x => ¬ hstar < hdef S x) * hstar := by
    rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun x hx => not_lt.1 (mem_filter.1 hx).2
  have hc := card_filter_add_card_filter_not (s := X) (fun x => hstar < hdef S x)
  have hU' : (#U : ℝ) ≤ 2 := by exact_mod_cast hU
  have hX' : (#U : ℝ) + #(X.filter fun x => ¬ hstar < hdef S x) ≤ 10 := by
    have : #U + #(X.filter fun x => ¬ hstar < hdef S x) ≤ 10 := by rw [hc]; exact hX
    exact_mod_cast this
  have hU0 : (0 : ℝ) ≤ #U := Nat.cast_nonneg _
  rw [← hsplit]
  nlinarith

end Restr

section Sizes
variable {S : Setting V} {E : V → V → Prop} {C' : V → Fin S.Δ → Prop}
variable {c : Circ (FV V S.Δ) (S.lift2 E C')} {ψ : Fin c.nW → FV V S.Δ}
variable {zz : Fin c.nR → ℕ → FV V S.Δ}

/-- a balanced set of allowed arcs: `3 #X ≤ 2 #A` -/
lemma piece_X_le (A : Finset (FV V S.Δ × FV V S.Δ)) (hA : ∀ a ∈ A, S.Arc a) (hb : S.FBal A) :
    3 * #(Xof S (JC S A)) ≤ 2 * #A := by
  have c0 := PieceK.class_counts A hA hb 0
  have c1 := PieceK.class_counts A hA hb 1
  have c2 := PieceK.class_counts A hA hb 2
  have s0 := PieceK.class_succ A hA 0 (by norm_num)
  have s1 := PieceK.class_succ A hA 1 (by norm_num)
  have s2 := PieceK.class_succ A hA 2 (by norm_num)
  norm_num at s0 s1 s2
  have htot : #A = #(A.filter fun a => cls a.1 = 0) + #(A.filter fun a => cls a.1 = 1) +
      #(A.filter fun a => cls a.1 = 2) := by
    rw [card_eq_sum_card_fiberwise (f := fun a => cls a.1) (t := range 3)]
    · simp [sum_range_succ]
    · intro a ha
      simp only [mem_coe, mem_range]
      exact cls_lt a.1
  have hcomp : #(A.filter fun a => cls a.1 = 0) + #(A.filter fun a => ¬ cls a.1 = 0) = #A :=
    card_filter_add_card_filter_not _
  have hC := PieceK.JC_le A hA
  have hX : #(Xof S (JC S A)) ≤ #(univ.filter fun p : V × Fin S.Δ => JC S A p.1 p.2) := by
    refine (card_le_card (t := (univ.filter fun p : V × Fin S.Δ => JC S A p.1 p.2).image Prod.fst) ?_).trans
      card_image_le
    intro v hv
    simp only [Xof, mem_filter, mem_univ, true_and, mem_image] at hv ⊢
    obtain ⟨k, hk⟩ := hv
    exact ⟨(v, k), hk, rfl⟩
  omega

/-- the total piece size: `Σ_f #piece_f ≤ #DA + 5 Σ_r w_r` -/
lemma sum_piece_le {μ m : ℕ} {β C gT : ℝ} (hG : c.GoodMu μ m β C) (hT : S.TrailsG E C' gT c ψ (A2.trl S c ψ zz)) :
    ∑ f : Fin c.nF, (#(S.piece c (A2.trl S c ψ zz) f) : ℝ) ≤
      Fintype.card (DA (S.lift2 E C')) + ∑ r, (A2.ell S c ψ r : ℝ) * wt S c r := by
  set w : DA (S.lift2 E C') ⊕ Fin c.nR → ℝ := fun α => Sum.elim (fun _ => 1) (fun r => (A2.ell S c ψ r : ℝ)) α
  have h1 : ∀ f, (#(S.piece c (A2.trl S c ψ zz) f) : ℝ) ≤ ∑ α ∈ c.mem f, w α := by
    intro f
    unfold Setting.piece
    refine (Nat.cast_le.2 card_biUnion_le).trans ?_
    push_cast
    refine sum_le_sum fun α _ => ?_
    rcases α with p | r
    · simp [w]
    · simp only [w, Sum.elim_inr]
      exact_mod_cast (List.toFinset_card_le _).trans (le_of_eq (A2.trl_len r))
  have h2 : ∑ f : Fin c.nF, ∑ α ∈ c.mem f, w α = ∑ α, w α * #(univ.filter fun f => α ∈ c.mem f) := by
    have e : ∀ f, ∑ α ∈ c.mem f, w α = ∑ α, if α ∈ c.mem f then w α else 0 := fun f => by
      rw [← sum_filter]; congr 1; ext; simp
    simp_rw [e]
    rw [sum_comm]
    refine sum_congr rfl fun α _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]; ring
  have h3 : ∀ p : DA (S.lift2 E C'), #(univ.filter fun f => (Sum.inl p : DA (S.lift2 E C') ⊕ Fin c.nR) ∈ c.mem f) = 1 := by
    intro p
    obtain ⟨f0, hf0, hu⟩ := hG.2.1 p
    rw [card_eq_one]
    refine ⟨f0, ?_⟩
    ext f; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h => hu f h, fun h => h ▸ hf0⟩
  calc ∑ f : Fin c.nF, (#(S.piece c (A2.trl S c ψ zz) f) : ℝ) ≤ ∑ f : Fin c.nF, ∑ α ∈ c.mem f, w α :=
        sum_le_sum fun f _ => h1 f
    _ = _ := h2
    _ = Fintype.card (DA (S.lift2 E C')) + ∑ r, (A2.ell S c ψ r : ℝ) * wt S c r := by
        rw [Fintype.sum_sum_type]
        simp only [w, Sum.elim_inl, Sum.elim_inr, one_mul, h3, Nat.cast_one, mul_one, sum_const, card_univ,
          nsmul_eq_mul]
        rfl

/-- the weight-free physical sum of the trails at vertices: `≤ 10 n_R` -/
lemma sum_pos_V : ∑ v, (∑ r, endc S c ψ r (Sum.inl v) + 2 * (#(A2.freepos S c ψ zz c.nR (Sum.inl v)) : ℝ)) ≤
    10 * c.nR := by
  rw [sum_add_distrib, sum_comm, ← mul_sum]
  have hb : ∑ r, ∑ v, endc S c ψ r (Sum.inl v) ≤ ∑ _r : Fin c.nR, (2 : ℝ) :=
    sum_le_sum fun r _ => sum_endc_le r Sum.inl Sum.inl_injective
  have hc : ∑ v, (#(A2.freepos S c ψ zz c.nR (Sum.inl v)) : ℝ) ≤ 4 * ∑ _r : Fin c.nR, (1 : ℝ) := by
    have e : ∀ v, (#(A2.freepos S c ψ zz c.nR (Sum.inl v)) : ℝ) = ∑ p ∈ A2.freepos S c ψ zz c.nR (Sum.inl v), (1 : ℝ) := by
      intro v; simp
    simp_rw [e, freepos_eq]
    refine (sum_fiber_le (FA (S := S) (c := c) (ψ := ψ) c.nR) (fun v p => el (zz p.1 p.2) = Sum.inl v)
      (fun a b b' h1 h2 => Sum.inl_injective (h1.symm.trans h2)) (fun _ => (1 : ℝ)) (fun _ => zero_le_one)).trans ?_
    exact sum_FA_le c.nR (fun _ => 1) (fun _ => zero_le_one)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hb hc
  linarith

end Sizes

end E4
end T8
end

end OverfullExplicit.Palette
