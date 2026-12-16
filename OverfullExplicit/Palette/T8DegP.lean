import OverfullExplicit.Palette.T8P

/-!
# T8 with the prepaid budget: the abstract export record and `t8P`

* `AbsExport`: what E4 needs from any T4-type construction (D's cube, F's sysF): a `GoodMu`
  circulation with the numbers `B` (new vertices), `B_X` (old formal vertices), `n_R`, `P`.
* `BudgetE4`: the prepaid budget `T = 4LP + 10 n_R + 2N` and all numerical conditions, as plain
  real inequalities (`Budget`).
* `t8P`: the absorber, with two-sided degree `Dg2 … capV capC` and total size `≤ T`.
-/

namespace OverfullExplicit.Palette

open Finset
open scoped Classical

noncomputable section
namespace T8
namespace E4

variable {V : Type} [Fintype V]

/-- the class of a vertex of T4 after the class-`A` placement of the new vertices -/
def clsT {S : Setting V} {D : FV V S.Δ → FV V S.Δ → Prop} (c : Circ (FV V S.Δ) D) (g : FV V S.Δ ⊕ Fin c.nW) : ℕ :=
  Sum.elim cls (fun _ => 0) g

/-- the (class-aware) length of the trail of the auxiliary arc `r`: `3 + (cls t − cls s) mod 3` -/
def ellT {S : Setting V} {D : FV V S.Δ → FV V S.Δ → Prop} (c : Circ (FV V S.Δ) D) (r : Fin c.nR) : ℕ :=
  3 + (clsT c (c.rt r) + 3 - clsT c (c.rs r)) % 3

lemma ell_eq {S : Setting V} {E : V → V → Prop} {C' : V → Fin S.Δ → Prop} {c : Circ (FV V S.Δ) (S.lift2 E C')}
    {ψ : Fin c.nW → FV V S.Δ} (hψ0 : ∀ w, cls (ψ w) = 0) (r : Fin c.nR) :
    A2.ell S c ψ r = ellT c r := by
  unfold A2.ell tlen A2.es A2.et ellT clsT
  rcases c.rs r with x | w <;> rcases c.rt r with y | w' <;> simp [Setting.phiG, hψ0]

/-- **the abstract export record** of a T4-type construction -/
structure AbsExport (S : Setting V) (E : V → V → Prop) (C' : V → Fin S.Δ → Prop) where
  c : Circ (FV V S.Δ) (S.lift2 E C')
  μ : ℕ
  m : ℕ
  β : ℝ
  C : ℝ
  hG : c.GoodMu μ m β C
  hμ1 : 1 ≤ μ
  B : ℝ
  BX : ℝ
  nR : ℝ
  P : ℝ
  hBX : BXok c BX
  hBX0 : 0 ≤ BX
  hB : BWok c B
  hnW : (c.nW : ℝ) ≤ B
  hnR : (c.nR : ℝ) ≤ nR
  /-- `Σ_f Σ_{a ∈ mem f} (1 for a D-arc, ℓ_r for an auxiliary arc) ≤ 3P` (class-aware trail lengths) -/
  hP : (Fintype.card (DA (S.lift2 E C')) : ℝ) + ∑ r, (ellT c r : ℝ) * wt S c r ≤ 3 * P

/-- the prepaid budget `T = 4LP + 10 n_R + 2N` -/
def budT {S : Setting V} {E : V → V → Prop} {C' : V → Fin S.Δ → Prop} (X : AbsExport S E C') (L : ℕ) (N : ℝ) : ℝ :=
  4 * L * X.P + 10 * X.nR + 2 * N

section T6Out
variable {S : Setting V} {E : V → V → Prop} {C' : V → Fin S.Δ → Prop}
variable {c : Circ (FV V S.Δ) (S.lift2 E C')} {ψ : Fin c.nW → FV V S.Δ}
variable {zz : Fin c.nR → ℕ → FV V S.Δ} {ω : ℝ}

lemma chi6_ge (hω : 1 ≤ ω) (k : ℕ) (e : V ⊕ Fin S.Δ) :
    ∑ r, endc S c ψ r e + 2 * (#(A2.freepos S c ψ zz k e) : ℝ) ≤ chi6 S c ψ zz ω k e := by
  unfold chi6
  have h1 := Fx_nn (c := c) hω e
  have h2 : ∑ r, endc S c ψ r e ≤ ∑ r, (1 + wt S c r * om S ω e) * endc S c ψ r e :=
    sum_le_sum fun r _ => by
      linarith [mul_nonneg (mul_nonneg (wt_nn (S := S) (c := c) r) (om_nn (S := S) hω e))
        (endc_nn (S := S) (c := c) (ψ := ψ) r e)]
  have h3 : 2 * (#(A2.freepos S c ψ zz k e) : ℝ) ≤ ∑ p ∈ A2.freepos S c ψ zz k e, 2 * (1 + wt S c p.1 * om S ω e) := by
    have : ∑ p ∈ A2.freepos S c ψ zz k e, (2 : ℝ) ≤ ∑ p ∈ A2.freepos S c ψ zz k e, 2 * (1 + wt S c p.1 * om S ω e) :=
      sum_le_sum fun p _ => by have := wt_nn (S := S) (c := c) p.1; have := om_nn (S := S) hω e; linarith [mul_nonneg ‹0 ≤ wt S c p.1› ‹0 ≤ om S ω e›]
    rw [sum_const, nsmul_eq_mul] at this; linarith
  linarith

/-- the T6 charge in per-trail form -/
lemma chi6_eq (ω : ℝ) (e : V ⊕ Fin S.Δ) : chi6 S c ψ zz ω c.nR e =
    Fx S c ω e + ∑ r, (1 + wt S c r * om S ω e) * (endc S c ψ r e + 2 * #(frp (ψ := ψ) zz r e)) := by
  unfold chi6
  rw [freepos_sum (ψ := ψ) (zz := zz) e (fun r => 2 * (1 + wt S c r * om S ω e))]
  rw [add_assoc, ← sum_add_distrib]
  congr 1; refine sum_congr rfl fun r _ => by ring

end T6Out

lemma deg8_or {E1 E2 : V → V → Prop} {C1 C2 : V → Fin S.Δ → Prop} (v : V) :
    (deg8 S (fun u w => E1 u w ∨ E2 u w) (fun u k => C1 u k ∨ C2 u k) v : ℝ) ≤
      deg8 S E1 C1 v + deg8 S E2 C2 v := by
  unfold deg8
  have a := card_union_le (univ.filter fun w => E1 v w) (univ.filter fun w => E2 v w)
  have b := card_union_le (univ.filter fun k => C1 v k) (univ.filter fun k => C2 v k)
  rw [← filter_or] at a b
  push_cast
  have a' : (#(univ.filter fun w => E1 v w ∨ E2 v w) : ℝ) ≤ #(univ.filter fun w => E1 v w) + #(univ.filter fun w => E2 v w) := by
    exact_mod_cast a
  have b' : (#(univ.filter fun k => C1 v k ∨ C2 v k) : ℝ) ≤ #(univ.filter fun k => C1 v k) + #(univ.filter fun k => C2 v k) := by
    exact_mod_cast b
  linarith

lemma cdeg8_or {C1 C2 : V → Fin S.Δ → Prop} (k : Fin S.Δ) :
    (cdeg8 S (fun u k => C1 u k ∨ C2 u k) k : ℝ) ≤ cdeg8 S C1 k + cdeg8 S C2 k := by
  unfold cdeg8
  have b := card_union_le (univ.filter fun v => C1 v k) (univ.filter fun v => C2 v k)
  rw [← filter_or] at b
  have b' : (#(univ.filter fun v => C1 v k ∨ C2 v k) : ℝ) ≤ #(univ.filter fun v => C1 v k) + #(univ.filter fun v => C2 v k) := by
    exact_mod_cast b
  convert b' using 3; ext; simp

lemma inA_or_inB (S : Setting V) (v : V) : S.inA v ∨ S.inB v := by
  unfold Setting.inA Setting.inB
  cases S.bip <;> cases S.side v <;> simp

/-- **`BudgetE4` with per-side colour misses** (`hacs`: each colour misses `≤ ac` vertices of each side; the
Markov restriction and the pools use `ac`, the path oracle `2ac`).  The reserve has
vertex degree `≤ gD`, colour degree `≤ gC`, `tot E + #C' ≤ 2N`, `#C' ≤ N`. -/
structure BudgetE4s (S : Setting V) {E : V → V → Prop} {C' : V → Fin S.Δ → Prop} (X : AbsExport S E C')
    (L : ℕ) (gD gC N capV capC θV θC hstar lam ac dmin : ℝ) : Prop where
  hL : Odd L
  hL3 : 3 ≤ L
  hdeg : ∀ v, dmin ≤ (S.H.degree v : ℝ)
  hcA : dmin ≤ (#(univ.filter fun u => S.inA u) : ℝ)
  hacs : ∀ k, (#(univ.filter fun v => S.inA v ∧ k ∉ S.P v) : ℝ) ≤ ac ∧
    (#(univ.filter fun v => S.inB v ∧ k ∉ S.P v) : ℝ) ≤ ac
  hlam : ∀ v, hdef S v ≤ lam
  hs0 : 0 < hstar
  hac0 : 0 ≤ ac
  hgD : 0 ≤ gD
  hsl : hstar ≤ lam
  /-- the fixed vertex charge `(1+μ)(B + 2B_X)` -/
  fixV : (1 + X.μ) * (2 * X.BX + X.B) ≤ capV - gD
  /-- the fixed colour charge `(1 + μ(L-1)/2) B_X` -/
  fixC : (1 + X.μ * (((L : ℝ) - 1) / 2)) * X.BX ≤ capC - gC
  /-- the restricted injection of the new vertices -/
  psi : 2 * X.μ * X.B + X.B < dmin - S.Δ * ac / hstar
  /-- the class-aware T6 picks -/
  num6 : Num6 X.μ (((L : ℝ) - 1) / 2) hstar (capV - gD) (capC - gC) (dmin - ac) (S.Δ - 2 * lam) X.BX
    (6 * X.P + 10 * X.nR) (3 * (((L : ℝ) - 1) / 2) * X.P + 5 * X.nR) (S.Δ * ac / hstar)
  θV0 : 0 < θV
  θC0 : 0 < θC
  capVθ : θV + 4 ≤ capV
  capCθ : θC + ((L : ℝ) + 1) * (10 / 2) ≤ capC
  /-- the spare colour (C0) -/
  c0 : (10 : ℝ) + (2 * lam + 8 * hstar) + 10 * ((capV + (gD + (2 * X.BX + X.B))) / 2) +
    (budT X L N / 2) / θC < S.Δ
  /-- the path oracle at the resulting deletions -/
  path : PathP2 S L capV (budT X L N) (budT X L N / θV + 2 * (2 * ac + capC)) (10 * (L + 2))

set_option maxHeartbeats 4000000 in
/-- **`t8P` with per-side colour misses** (`BudgetE4s`); T8 with the prepaid budget: from an abstract export `X` and the
budget, the absorber `R` avoids the reserve, has vertex degree `≤ capV`, colour degree `≤ capC`
and total size `≤ T = 4LP + 10 n_R + 2N`, and `R ∪ J` decomposes for every balanced `J ⊆ D`. -/
theorem t8Ps (S : Setting V) {E : V → V → Prop} {C' : V → Fin S.Δ → Prop} (X : AbsExport S E C') (L : ℕ)
    {gD gC N capV capC θV θC hstar lam ac dmin : ℝ}
    (hb : BudgetE4s S X L gD gC N capV capC θV θC hstar lam ac dmin)
    (hS : S.Sub E C') (hDv : ∀ v, (deg8 S E C' v : ℝ) ≤ gD) (hDc : ∀ k, (cdeg8 S C' k : ℝ) ≤ gC)
    (hDt : ((tot E : ℕ) : ℝ) + #(univ.filter fun p : V × Fin S.Δ => C' p.1 p.2) ≤ 2 * N)
    (hDc' : (#(univ.filter fun p : V × Fin S.Δ => C' p.1 p.2) : ℝ) ≤ N) :
    ∃ (Re : V → V → Prop) (Rc : V → Fin S.Δ → Prop), S.Sub Re Rc ∧ S.Bal Re Rc ∧
      (∀ u v, Re u v → ¬ E u v) ∧ (∀ v k, Rc v k → ¬ C' v k) ∧ S.Dg2 Re Rc capV capC ∧
      ((tot Re : ℕ) : ℝ) ≤ budT X L N ∧
      ∀ (J1 : V → V → Prop) (J2 : V → Fin S.Δ → Prop), S.Sub J1 J2 → S.Bal J1 J2 →
        (∀ u v, J1 u v → E u v) → (∀ v k, J2 v k → C' v k) →
        S.Dec (fun u v => Re u v ∨ J1 u v) (fun v k => Rc v k ∨ J2 v k) := by
  obtain ⟨c, μ, m, β, C, hG, hμ1, B, BX, nR, P, hBX, hBX0, hB, hnW, hnR, hP⟩ := X
  simp only [budT] at hb ⊢
  set ω : ℝ := ((L : ℝ) - 1) / 2 with hωdef
  have hL3 : (3 : ℝ) ≤ L := by exact_mod_cast hb.hL3
  have hω : 1 ≤ ω := by rw [hωdef]; linarith
  have hB0 : 0 ≤ B := le_trans (Nat.cast_nonneg _) hnW
  have hlam0 : 0 ≤ lam := le_trans hb.hs0.le hb.hsl
  have hN0 : 0 ≤ N := le_trans (Nat.cast_nonneg _) hDc'
  have hwnn : 0 ≤ ∑ r, wt S c r := sum_nonneg fun r _ => wt_nn r
  have hP0 : 0 ≤ P := by
    have : (0 : ℝ) ≤ Fintype.card (DA (S.lift2 E C')) := Nat.cast_nonneg _
    have : 0 ≤ ∑ r, (ellT c r : ℝ) * wt S c r := sum_nonneg fun r _ => mul_nonneg (Nat.cast_nonneg _) (wt_nn r)
    linarith
  -- the restricted injection ψ
  have hM := markov_side (S := S) S.inA (fun k => (hb.hacs k).1) hb.hs0
  have hres : (#(univ.filter fun u => S.inA u) : ℝ) ≤ #(univ.filter fun u => S.inA u ∧ hdef S u ≤ hstar) +
      #(univ.filter fun v => S.inA v ∧ hstar < hdef S v) := by
    have : #(univ.filter fun u => S.inA u) ≤ #(univ.filter fun u => S.inA u ∧ hdef S u ≤ hstar) +
        #(univ.filter fun v => S.inA v ∧ hstar < hdef S v) := by
      refine (card_le_card ?_).trans (card_union_le _ _)
      intro u hu; simp only [mem_filter, mem_univ, true_and, mem_union] at hu ⊢
      by_cases h : hdef S u ≤ hstar
      · exact Or.inl ⟨hu, h⟩
      · exact Or.inr ⟨hu, not_le.1 h⟩
    exact_mod_cast this
  obtain ⟨ψ, hψ, hψA, hψr, hψ0⟩ := exists_jwP (S := S) (hstar := hstar) hG hB hB0 (by
    have := hb.psi; have := hb.hcA; linarith)
  -- the trails
  have hBaux : ∀ w : Fin c.nW, (aux_ends c (Sum.inr w) : ℝ) ≤ B := fun w => by
    unfold aux_ends; push_cast; exact (A2.rs_rt_le (Sum.inr w)).trans (hB w)
  have hPell : (Fintype.card (DA (S.lift2 E C')) : ℝ) + ∑ r, (A2.ell S c ψ r : ℝ) * wt S c r ≤ 3 * P := by
    simp_rw [ell_eq hψ0]; exact hP
  have hellsum : ∑ r, (A2.ell S c ψ r : ℝ) ≤ 5 * nR := by
    have : ∑ r, (A2.ell S c ψ r : ℝ) ≤ ∑ _r : Fin c.nR, (5 : ℝ) :=
      sum_le_sum fun r _ => by exact_mod_cast A2.ell_le (S := S) (c := c) (ψ := ψ) r
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this; linarith
  have hSVn : 2 * (Fintype.card (DA (S.lift2 E C')) : ℝ) + ∑ r, 2 * (A2.ell S c ψ r : ℝ) * (1 + wt S c r) ≤
      6 * P + 10 * nR := by
    have e : ∑ r, 2 * (A2.ell S c ψ r : ℝ) * (1 + wt S c r) =
        2 * ∑ r, (A2.ell S c ψ r : ℝ) + 2 * ∑ r, (A2.ell S c ψ r : ℝ) * wt S c r := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun r _ => by ring
    rw [e]; linarith
  have hSCn : ω * (Fintype.card (DA (S.lift2 E C')) : ℝ) + ∑ r, (A2.ell S c ψ r : ℝ) * (1 + wt S c r * ω) ≤
      3 * ω * P + 5 * nR := by
    have e : ∑ r, (A2.ell S c ψ r : ℝ) * (1 + wt S c r * ω) =
        ∑ r, (A2.ell S c ψ r : ℝ) + ω * ∑ r, (A2.ell S c ψ r : ℝ) * wt S c r := by
      rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun r _ => by ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hPell (by linarith : (0 : ℝ) ≤ ω)
    linarith
  obtain ⟨zz, hI⟩ := exists_invP (ω := ω) hG hψ hBX (pool6s hb.hdeg hb.hcA hb.hacs hb.hlam hb.hac0 hlam0) hb.num6
    hM (markov_side (S := S) S.inB (fun k => (hb.hacs k).2) hb.hs0) hSVn hSCn (fun v => (chi0_le_V hG hψ hBX hBaux hB0 v).trans hb.fixV)
    (fun k => (chi0_le_C hG hμ1 hψA hBX hω k).trans hb.fixC)
  set tr := A2.trl S c ψ zz with htr
  have hI0 := hI.base
  have hchiV : ∀ v, ∑ r, endc S c ψ r (Sum.inl v) + 2 * (#(A2.freepos S c ψ zz c.nR (Sum.inl v)) : ℝ) ≤ capV - gD :=
    fun v => (chi6_ge hω _ _).trans (hI.capV v)
  have hchiC : ∀ k, ∑ r, endc S c ψ r (Sum.inr k) + 2 * (#(A2.freepos S c ψ zz c.nR (Sum.inr k)) : ℝ) ≤ capC - gC :=
    fun k => (chi6_ge hω _ _).trans (hI.capC k)
  have hT : S.TrailsG E C' (max (capV - gD) (capC - gC)) c ψ tr := by
    refine ⟨hψ, ?_, ?_, fun f => A2.pieces hG hψ hI0 f, ?_⟩
    · intro r
      have hl3 := A2.ell_ge (S := S) (c := c) (ψ := ψ) r
      have hl5 := A2.ell_le (S := S) (c := c) (ψ := ψ) r
      refine ⟨A2.trl_nodup hI0 r.isLt, by rw [A2.trl_len]; exact hl3, by rw [A2.trl_len]; exact hl5,
        A2.trl_chain r, ?_, ?_, fun a ha => A2.trl_arc hI0 ha⟩
      · rw [A2.trl_head, (hI0.ends r r.isLt).1]; rfl
      · rw [A2.trl_last, (hI0.ends r r.isLt).2]; rfl
    · intro r r' a a' ha ha' h
      exact A2.trl_base_ne hI0 ha ha' h
    · refine ⟨fun v => ?_, fun k => ?_⟩
      · have := aux_deg_le hI0 v
        unfold deg8 at this; push_cast at this
        have := hchiV v
        linarith [le_max_left (capV - gD) (capC - gC)]
      · have h1 := aux_cdeg_le hI0 k
        rw [sum_pos] at h1
        unfold cdeg8 at h1
        have := hchiC k
        linarith [le_max_right (capV - gD) (capC - gC)]
  -- the T8 data
  have hSaux : S.Sub (S.auxE c tr) (S.auxC c tr) := by
    rw [A2.auxE_eq, A2.auxC_eq]; exact J_sub (fun a ha => (A2.trail_arc hT ha).1)
  obtain ⟨F0e, hF0e⟩ : ∃ F0e : V → V → Prop, F0e = fun u v => E u v ∨ S.auxE c tr u v := ⟨_, rfl⟩
  obtain ⟨F0c, hF0c⟩ : ∃ F0c : V → Fin S.Δ → Prop, F0c = fun v k => C' v k ∨ S.auxC c tr v k := ⟨_, rfl⟩
  set F0w : V → ℝ := fun v => (deg8 S E C' v : ℝ) + ∑ r, endc S c ψ r (Sum.inl v) +
    2 * (#(A2.freepos S c ψ zz c.nR (Sum.inl v)) : ℝ) with hF0w
  have hF0 : S.Sub F0e F0c := by
    subst hF0e hF0c
    constructor
    · intro u v h
      rcases h with h | h
      · obtain ⟨a, b⟩ := hS.1 u v h; exact ⟨a, Or.inl b⟩
      · obtain ⟨a, b⟩ := hSaux.1 u v h; exact ⟨a, Or.inr b⟩
    · intro v k h
      rcases h with h | h
      · exact hS.2 v k h
      · exact hSaux.2 v k h
  have hends_v : ∀ v, ∑ r, endc S c ψ r (Sum.inl v) ≤ 2 * BX + B := by
    intro v
    have := A2.end_count_v hψ hBX hB hB0 v
    unfold endc; rw [sum_add_distrib]
    simp only [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
    exact this
  have hsumX : ∑ f ∈ range c.nF, (#(Xof S (JC S (pcs S c tr f))) : ℝ) ≤ 2 * P := by
    rw [← Fin.sum_univ_eq_sum_range (fun f => (#(Xof S (JC S (pcs S c tr f))) : ℝ))]
    have h1 : ∀ f : Fin c.nF, 3 * (#(Xof S (JC S (pcs S c tr f))) : ℝ) ≤ 2 * #(S.piece c tr f) := by
      intro f
      rw [A2.pcs_eq f.isLt]
      obtain ⟨ha, -, hbal, -⟩ := A2.piece_facts hS hT hG f
      exact_mod_cast piece_X_le _ ha hbal
    have h2 := sum_piece_le hG hT
    have h3 : 3 * ∑ f : Fin c.nF, (#(Xof S (JC S (pcs S c tr f))) : ℝ) ≤ 2 * ∑ f : Fin c.nF, (#(S.piece c tr f) : ℝ) := by
      rw [mul_sum, mul_sum]; exact sum_le_sum fun f _ => h1 f
    linarith
  have hH : Hyp8P S L 10 capV capC θV θC F0e F0c F0w (fun f => JE S (pcs S c tr f)) (fun f => JC S (pcs S c tr f))
      c.nF (4 * L * P + 10 * nR + 2 * N) ((4 * L * P + 10 * nR + 2 * N) / 2) (gD + (2 * BX + B))
      (2 * lam + 8 * hstar) := by
    refine ⟨hb.hL3, hF0, ?_, ?_, ?_, ?_, ?_, ?_, hb.θV0, hb.θC0, hb.capVθ, ?_, ?_, ?_⟩
    · intro v
      have h1 := deg8_or (S := S) (E1 := E) (E2 := S.auxE c tr) (C1 := C') (C2 := S.auxC c tr) v
      rw [← hF0e, ← hF0c] at h1
      have h2 := aux_deg_le hI0 v
      rw [← htr] at h2
      simp only [hF0w]; linarith
    · intro v
      have := endc_nn (S := S) (c := c) (ψ := ψ)
      simp only [hF0w]
      have : 0 ≤ ∑ r, endc S c ψ r (Sum.inl v) := sum_nonneg fun r _ => endc_nn r _
      positivity
    · intro v
      have h1 : (#(univ.filter fun k => F0c v k) : ℝ) ≤ #(univ.filter fun k => C' v k) +
          #(univ.filter fun k => S.auxC c tr v k) := by
        have := card_union_le (univ.filter fun k => C' v k) (univ.filter fun k => S.auxC c tr v k)
        rw [← filter_or] at this
        have e : (univ.filter fun k => F0c v k) = univ.filter fun k => C' v k ∨ S.auxC c tr v k := by
          subst hF0c; ext; simp
        rw [e]; exact_mod_cast this
      have h2 := auxC_le hI0 v
      rw [← htr] at h2
      have h3 := hDv v
      have h4 : (#(univ.filter fun k => C' v k) : ℝ) ≤ deg8 S E C' v := by
        unfold deg8; push_cast; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ #(univ.filter fun w => E v w))]
      have h5 := hends_v v
      simp only [hF0w]; linarith
    · intro f hf
      obtain ⟨a1, a2, a3, -, a5, a6⟩ := A2.hJ_piece hS hG hT hf
      have hX10 : #(Xof S (JC S (pcs S c tr f))) ≤ 10 := by
        rw [A2.pcs_eq hf]; exact (PieceK.piece_K10_G hS hG hT ⟨f, hf⟩).2.2
      refine ⟨a1, a2, a3, hX10, fun u v h => by rw [hF0e]; exact a5 u v h,
        fun v k h => by rw [hF0c]; exact a6 v k h, ?_⟩
      have := restr_sum hG hI hψr hb.hlam hb.hs0.le hb.hsl ⟨f, hf⟩ (by rw [← A2.pcs_eq hf]; exact hX10)
      rw [A2.pcs_eq hf]; exact this
    · have h1 : ∑ v, F0w v ≤ 2 * N + 10 * nR := by
        simp only [hF0w]
        rw [sum_add_distrib, sum_add_distrib]
        have e1 : ∑ v, (deg8 S E C' v : ℝ) = (tot E : ℝ) + #(univ.filter fun p : V × Fin S.Δ => C' p.1 p.2) := by
          have := sum_deg8 S E C'; unfold tot; exact_mod_cast this
        have h2 := sum_pos_V (S := S) (c := c) (ψ := ψ) (zz := zz)
        rw [sum_add_distrib] at h2
        rw [e1]; linarith
      have := mul_le_mul_of_nonneg_left hsumX (by positivity : (0 : ℝ) ≤ 2 * L)
      linarith
    · have h1 : (#(univ.filter fun p : V × Fin S.Δ => F0c p.1 p.2) : ℝ) ≤ N + 5 * nR := by
        have a := card_union_le (univ.filter fun p : V × Fin S.Δ => C' p.1 p.2)
          (univ.filter fun p : V × Fin S.Δ => S.auxC c tr p.1 p.2)
        rw [← filter_or] at a
        have b := PieceK.JC_le (AllTr c tr) (fun a ha => (A2.trail_arc hT ha).1)
        have b2 := A2.card_AllTr_le hT
        have b3 : #(univ.filter fun p : V × Fin S.Δ => S.auxC c tr p.1 p.2) ≤ 5 * c.nR := by
          rw [A2.auxC_eq]; exact b.trans ((card_le_card (filter_subset _ _)).trans b2)
        have : (#(univ.filter fun p : V × Fin S.Δ => F0c p.1 p.2) : ℝ) ≤ #(univ.filter fun p : V × Fin S.Δ => C' p.1 p.2) +
            5 * c.nR := by
          have e : (univ.filter fun p : V × Fin S.Δ => F0c p.1 p.2) =
              univ.filter fun p : V × Fin S.Δ => C' p.1 p.2 ∨ S.auxC c tr p.1 p.2 := by subst hF0c; ext; simp
          rw [e]
          have := a.trans (Nat.add_le_add_left b3 _); exact_mod_cast this
        linarith
      have := mul_le_mul_of_nonneg_left hsumX (by positivity : (0 : ℝ) ≤ L)
      have e : (L : ℝ) * (2 * P) = 2 * L * P := by ring
      linarith
    · norm_num; have := hb.capCθ; linarith
    · have := hb.fixV; have : (0 : ℝ) ≤ (1 + μ) * (2 * BX + B) := by positivity
      have := hb.hgD; linarith
    · have := hb.c0; simp only [budT] at this; norm_num at this ⊢; linarith
  have T7 : T7Orc S L 10 capV capC (4 * L * P + 10 * nR + 2 * N) ((4 * L * P + 10 * nR + 2 * N) / θV) := by
    intro Je' Jc' h1 h2 h3 h4 Fe Fc h5 h6 h7 Zv Zc h8 h9
    have hcap0 : 0 ≤ capV := by
      have := hb.fixV; have : (0 : ℝ) ≤ (1 + μ) * (2 * BX + B) := by positivity
      have := hb.hgD; linarith
    have hac2 : ∀ k, (#(univ.filter fun v => k ∉ S.P v) : ℝ) ≤ 2 * ac := by
      intro k
      have : #(univ.filter fun v => k ∉ S.P v) ≤ #(univ.filter fun v => S.inA v ∧ k ∉ S.P v) +
          #(univ.filter fun v => S.inB v ∧ k ∉ S.P v) := by
        refine (card_le_card ?_).trans (card_union_le _ _)
        intro v hv; simp only [mem_filter, mem_univ, true_and, mem_union] at hv ⊢
        rcases inA_or_inB S v with h | h
        · exact Or.inl ⟨h, hv⟩
        · exact Or.inr ⟨h, hv⟩
      have h' : (#(univ.filter fun v => k ∉ S.P v) : ℝ) ≤ #(univ.filter fun v => S.inA v ∧ k ∉ S.P v) +
          #(univ.filter fun v => S.inB v ∧ k ∉ S.P v) := by exact_mod_cast this
      linarith [(hb.hacs k).1, (hb.hacs k).2]
    exact t7_pathP L 10 hb.hL hb.hL3 (2 * ac) capV capC _ _ hcap0 S hb.path hac2 Je' Jc' h1 h2 h3 h4 Fe Fc h5 h6 h7
      Zv Zc h8 h9
  have hsplit1 : ∀ (a : Fin c.nR → ℝ) (x : Fin c.nR → ℝ), ∑ r, (1 + a r) * x r = ∑ r, x r + ∑ r, a r * x r := by
    intro a x; rw [← sum_add_distrib]; exact sum_congr rfl fun r _ => by ring
  have h0V : ∀ v, chi8 S F0w (fun f => JC S (pcs S c tr f)) c.nF (fun _ _ _ => False) (fun _ _ _ => False) 0 v ≤ capV := by
    intro v
    unfold chi8
    have hl : load8 S (fun _ _ _ => False) (fun _ _ _ => False) 0 v = 0 := by simp [load8]
    rw [hl]
    have h1 := handV1 hS hG hT hI0 ω v
    have h2 := chi6_eq (ψ := ψ) (zz := zz) ω (Sum.inl v)
    simp only [om, Sum.elim_inl, mul_one] at h2
    rw [hsplit1] at h2
    have h3 := sum_pos (c := c) (ψ := ψ) (zz := zz) (Sum.inl v)
    have h4 := hI.capV v
    have h5 := hDv v
    simp only [hF0w]
    push_cast
    linarith
  have h0C : ∀ k, chi8c S L F0c (fun f => JC S (pcs S c tr f)) c.nF (fun _ _ _ => False) 0 k ≤ capC := by
    intro k
    unfold chi8c
    have hl : cload8 S (fun _ _ _ => False) 0 k = 0 := by simp [cload8]
    rw [hl]
    have h1 := handC1 hS hG hT hI0 (by linarith : (0 : ℝ) ≤ ω) k
    have h2 := chi6_eq (ψ := ψ) (zz := zz) ω (Sum.inr k)
    simp only [om, Sum.elim_inr] at h2
    rw [hsplit1 (fun r => wt S c r * ω)] at h2
    have h3 := aux_cdeg_le hI0 k
    rw [← htr] at h3
    have h4 := hI.capC k
    have h5 := hDc k
    have h6 := cdeg8_or (S := S) (C1 := C') (C2 := S.auxC c tr) k
    rw [← hF0c] at h6
    rw [← hωdef]
    push_cast
    linarith
  obtain ⟨Re, Rc, hI8⟩ := iterate8P hH T7 h0V h0C
  -- the assembly (as in `core8A`)
  have hΔpos : 0 < S.Δ := by
    have := hb.c0
    have : (0 : ℝ) < S.Δ := by
      have h1 : 0 ≤ (4 * L * P + 10 * nR + 2 * N) / 2 / θC := by
        have : 0 ≤ 4 * (L : ℝ) * P + 10 * nR + 2 * N := by
          have : (0 : ℝ) ≤ nR := le_trans (Nat.cast_nonneg _) hnR; positivity
        have := hb.θC0; positivity
      have h2 : 0 ≤ 10 * ((capV + (gD + (2 * BX + B))) / 2) := by
        have := hb.fixV; have : (0 : ℝ) ≤ (1 + μ) * (2 * BX + B) := by positivity
        have := hb.hgD; linarith
      have h3 : 0 ≤ 2 * lam + 8 * hstar := by linarith [hb.hs0]
      simp only [budT] at this; linarith
    exact_mod_cast this
  let c0 : Fin S.Δ := ⟨0, hΔpos⟩
  obtain ⟨Rf, hRf⟩ : ∃ Rf : V → V → Prop, ∀ u v, Rf u v ↔ S.auxE c tr u v ∨ ∃ f < c.nF, Re f u v :=
    ⟨fun u v => S.auxE c tr u v ∨ ∃ f < c.nF, Re f u v, fun _ _ => Iff.rfl⟩
  obtain ⟨Rfc, hRfc⟩ : ∃ Rfc : V → Fin S.Δ → Prop,
      ∀ v k, Rfc v k ↔ S.auxC c tr v k ∨ ∃ f < c.nF, Rc f v k :=
    ⟨fun v k => S.auxC c tr v k ∨ ∃ f < c.nF, Rc f v k, fun _ _ => Iff.rfl⟩
  have hsubR : ∀ f < c.nF, S.Sub (Re f) (Rc f) := fun f hf => (hI8.out f hf).1
  have hSub : S.Sub Rf Rfc := by
    constructor
    · intro u v h
      rcases (hRf u v).1 h with h | ⟨f, hf, h⟩
      · obtain ⟨a, b⟩ := hSaux.1 u v h; exact ⟨a, (hRf v u).2 (Or.inl b)⟩
      · obtain ⟨a, b⟩ := (hsubR f hf).1 u v h; exact ⟨a, (hRf v u).2 (Or.inr ⟨f, hf, b⟩)⟩
    · intro v k h
      rcases (hRfc v k).1 h with h | ⟨f, hf, h⟩
      · exact hSaux.2 v k h
      · exact (hsubR f hf).2 v k h
  have hav : ∀ f < c.nF, (∀ u v, Re f u v → ¬ E u v ∧ ¬ S.auxE c tr u v) ∧
      (∀ v k, Rc f v k → ¬ C' v k ∧ ¬ S.auxC c tr v k) := by
    intro f hf
    have h0 := hI8.avoid0 f hf
    rw [hF0e, hF0c] at h0
    exact ⟨fun u v h => ⟨fun he => h0.1 u v h (Or.inl he), fun ha => h0.1 u v h (Or.inr ha)⟩,
      fun v k h => ⟨fun he => h0.2 v k h (Or.inl he), fun ha => h0.2 v k h (Or.inr ha)⟩⟩
  have hdec : ∀ (J1 : V → V → Prop) (J2 : V → Fin S.Δ → Prop), S.Sub J1 J2 → S.Bal J1 J2 →
      (∀ u v, J1 u v → E u v) → (∀ v k, J2 v k → C' v k) →
      S.Dec (fun u v => Rf u v ∨ J1 u v) (fun v k => Rfc v k ∨ J2 v k) := by
    intro J1 J2 hJS hJB hJ1 hJ2
    have := A2.decomp8 hS hG hT c0 hsubR
      (fun f hf => ⟨(hI8.out f hf).2.2.2.2.1, (hI8.out f hf).2.2.2.2.2⟩) hav
      (fun f hf f' hf' hne => hI8.disj f hf f' hf' hne) hJS hJB hJ1 hJ2
    have e1 : (fun u v => Rf u v ∨ J1 u v) =
        fun u v => (S.auxE c tr u v ∨ ∃ f < c.nF, Re f u v) ∨ J1 u v := by
      funext u v; apply propext; rw [hRf]
    have e2 : (fun v k => Rfc v k ∨ J2 v k) =
        fun v k => (S.auxC c tr v k ∨ ∃ f < c.nF, Rc f v k) ∨ J2 v k := by
      funext v k; apply propext; rw [hRfc]
    rw [e1, e2]; exact this
  have hDecR : S.Dec Rf Rfc := by
    have := hdec (fun _ _ => False) (fun _ _ => False) ⟨fun u v h => h.elim, fun v k h => h.elim⟩
      ⟨fun v => by simp, fun k => by
        by_cases hb' : S.bip = true
        · simp [hb']
        · simp [hb']⟩ (fun _ _ h => h.elim) (fun _ _ h => h.elim)
    have e1 : (fun u v => Rf u v ∨ False) = Rf := by funext u v; apply propext; simp
    have e2 : (fun v k => Rfc v k ∨ False) = Rfc := by funext v k; apply propext; simp
    rw [e1, e2] at this; exact this
  refine ⟨Rf, Rfc, hSub, bal_of_dec hSub hDecR, ?_, ?_, ?_, ?_, hdec⟩
  · intro u v h
    rcases (hRf u v).1 h with ⟨r, a, har, hbs⟩ | ⟨f, hf, h⟩
    · have hmem : a ∈ AllTr c tr := by
        simp only [AllTr, mem_biUnion, mem_univ, true_and, List.mem_toFinset]; exact ⟨r, har⟩
      obtain ⟨ha1, ha2⟩ := A2.trail_arc hT hmem
      exact A2.nlift_JE hS ha1 ha2 hbs
    · exact ((hav f hf).1 u v h).1
  · intro v k h
    rcases (hRfc v k).1 h with ⟨r, a, har, hbs⟩ | ⟨f, hf, h⟩
    · have hmem : a ∈ AllTr c tr := by
        simp only [AllTr, mem_biUnion, mem_univ, true_and, List.mem_toFinset]; exact ⟨r, har⟩
      obtain ⟨ha1, ha2⟩ := A2.trail_arc hT hmem
      exact A2.nlift_JC ha1 ha2 hbs
    · exact ((hav f hf).2 v k h).1
  · constructor
    · intro v
      have h1 : #(univ.filter fun w => Rf v w) ≤ #(univ.filter fun w => S.auxE c tr v w) +
          ∑ f ∈ range c.nF, #(univ.filter fun w => Re f v w) := by
        refine (card_le_card ?_).trans (card_filter_union_le (fun w => S.auxE c tr v w) (fun f w => Re f v w) c.nF)
        intro w hw
        simp only [mem_filter, mem_univ, true_and] at hw ⊢
        exact (hRf _ _).1 hw
      have h2 : #(univ.filter fun w => Rfc v w) ≤ #(univ.filter fun w => S.auxC c tr v w) +
          ∑ f ∈ range c.nF, #(univ.filter fun w => Rc f v w) := by
        refine (card_le_card ?_).trans (card_filter_union_le (fun w => S.auxC c tr v w) (fun f w => Rc f v w) c.nF)
        intro w hw
        simp only [mem_filter, mem_univ, true_and] at hw ⊢
        exact (hRfc _ _).1 hw
      have h1' : (#(univ.filter fun w => Rf v w) : ℝ) ≤ #(univ.filter fun w => S.auxE c tr v w) +
          ∑ f ∈ range c.nF, (#(univ.filter fun w => Re f v w) : ℝ) := by exact_mod_cast h1
      have h2' : (#(univ.filter fun w => Rfc v w) : ℝ) ≤ #(univ.filter fun w => S.auxC c tr v w) +
          ∑ f ∈ range c.nF, (#(univ.filter fun w => Rc f v w) : ℝ) := by exact_mod_cast h2
      have hl : (load8 S Re Rc c.nF v : ℝ) = (∑ f ∈ range c.nF, (#(univ.filter fun w => Re f v w) : ℝ)) +
          ∑ f ∈ range c.nF, (#(univ.filter fun w => Rc f v w) : ℝ) := by
        simp only [load8, deg8]; push_cast; rw [sum_add_distrib]
      have haux := aux_deg_le hI0 v
      rw [← htr] at haux
      unfold deg8 at haux; push_cast at haux
      have hcap := hI8.cap v
      unfold chi8 at hcap
      have hd0 : (0 : ℝ) ≤ deg8 S E C' v := Nat.cast_nonneg _
      have hcm : (0 : ℝ) ≤ cmt S (fun f => JC S (pcs S c tr f)) c.nF c.nF v := Nat.cast_nonneg _
      simp only [hF0w] at hcap
      show (#(univ.filter fun w => Rf v w) + #(univ.filter fun c => Rfc v c) : ℝ) ≤ capV
      linarith
    · intro k
      have h2 : #(univ.filter fun v => Rfc v k) ≤ #(univ.filter fun v => S.auxC c tr v k) +
          ∑ f ∈ range c.nF, #(univ.filter fun v => Rc f v k) := by
        refine (card_le_card ?_).trans (card_filter_union_le (fun v => S.auxC c tr v k) (fun f v => Rc f v k) c.nF)
        intro w hw
        simp only [mem_filter, mem_univ, true_and] at hw ⊢
        exact (hRfc _ _).1 hw
      have h2' : (#(univ.filter fun v => Rfc v k) : ℝ) ≤ #(univ.filter fun v => S.auxC c tr v k) +
          ∑ f ∈ range c.nF, (#(univ.filter fun v => Rc f v k) : ℝ) := by exact_mod_cast h2
      have hl : (cload8 S Rc c.nF k : ℝ) = ∑ f ∈ range c.nF, (#(univ.filter fun v => Rc f v k) : ℝ) := by
        simp only [cload8, cdeg8]; push_cast; rfl
      have hmono : (#(univ.filter fun v => S.auxC c tr v k) : ℝ) ≤ cdeg8 S F0c k := by
        unfold cdeg8
        have : #(univ.filter fun v => S.auxC c tr v k) ≤ #(univ.filter fun v => F0c v k) :=
          card_le_card fun v hv => by
            simp only [mem_filter, mem_univ, true_and] at hv ⊢; rw [hF0c]; exact Or.inr hv
        exact_mod_cast this
      have hcap := hI8.capc k
      unfold chi8c at hcap
      have hω0 : (0 : ℝ) ≤ ((L : ℝ) - 1) / 2 * ccmt S (fun f => JC S (pcs S c tr f)) c.nF c.nF k := by
        have : (0 : ℝ) ≤ ((L : ℝ) - 1) / 2 := by linarith
        positivity
      show (#(univ.filter fun v => Rfc v k) : ℝ) ≤ capC
      linarith
  · have a := card_filter_union_le (fun p : V × V => S.auxE c tr p.1 p.2) (fun f p => Re f p.1 p.2) c.nF
    beta_reduce at a
    have e1 : tot Rf = #(univ.filter fun p : V × V => S.auxE c tr p.1 p.2 ∨ ∃ f < c.nF, Re f p.1 p.2) := by
      unfold tot; congr 1; ext p; simp only [mem_filter, mem_univ, true_and]; exact hRf p.1 p.2
    have h2 := A2.tot_aux_le hT
    have b : ∑ f ∈ range c.nF, (#(univ.filter fun p : V × V => Re f p.1 p.2) : ℝ) ≤
        ∑ f ∈ range c.nF, (L : ℝ) * #(Xof S (JC S (pcs S c tr f))) :=
      sum_le_sum fun f hf => by
        have := (hI8.out f (mem_range.1 hf)).2.2.1
        unfold tot at this; exact_mod_cast this
    rw [← mul_sum] at b
    have hb2 := mul_le_mul_of_nonneg_left hsumX (by positivity : (0 : ℝ) ≤ L)
    have h1 : ((tot Rf : ℕ) : ℝ) ≤ (tot (S.auxE c tr) : ℝ) + ∑ f ∈ range c.nF, (#(univ.filter fun p : V × V => Re f p.1 p.2) : ℝ) := by
      rw [e1]; unfold tot at h2 ⊢; exact_mod_cast a
    have h3 : ((tot (S.auxE c tr) : ℕ) : ℝ) ≤ 10 * c.nR := by exact_mod_cast h2
    have h4 : (c.nR : ℝ) ≤ nR := hnR
    have e : (L : ℝ) * (2 * P) = 2 * L * P := by ring
    have hLP : 0 ≤ (L : ℝ) * P := by positivity
    linarith

end E4
end T8
end

end OverfullExplicit.Palette
