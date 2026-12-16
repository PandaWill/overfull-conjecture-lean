import OverfullExplicit.Palette.T4FExp
import OverfullExplicit.Palette.T8DegP

/-!
# Flow absorber on a palette setting: the lifted reserve and the `AbsExport`

For a setting `S` and a reserve `(E, C')` with `S.Sub E C'`, `S.Bal E C'`, `S.Dg E C' g`:
* the lift `D = S.lift2 E C'` is irreflexive and balanced (`lift_bal`), with out-degree `≤ g`
  and in + out degree `≤ 2g` at every formal vertex;
* `N = #D-arcs ≤ (3/2) |V| g` (`card_DA_le`);
* `absF`: the `E4.AbsExport` of `sysF` (`μ = 24`, `B = max(78r, 18H, H+2r)`, `B_X = 5⌊2g⌋`,
  `n_R = 4N̂ + 54Hr`, `P = (388N̂ + 1920Hr)/3` for any `N̂ ≥ N`);
* `fExpF`: the export in `Δ` units (the glue's `FExpE`), with `H = ⌈h₀Δ⌉`, `r = ⌈N̂/H⌉ + ⌊gD⌋`,
  `N̂ = (9/2) Δ gD` and explicit coefficient conditions `FCond`.
-/

namespace OverfullExplicit.Palette.T4FSet

open Finset OverfullExplicit.Palette.T8 OverfullExplicit.Palette.T4FCount OverfullExplicit.Palette.T4FExp
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] {S : Setting V} {E : V → V → Prop} {C' : V → Fin S.Δ → Prop}

/-! ## The lift -/
section Lift

lemma lift_irr : ∀ p : DA (S.lift2 E C'), p.1.1 ≠ p.1.2 := by
  intro p h
  have h1 := p.2
  have h2 : S.lift2 E C' p.1.2 p.1.1 := by
    have q := p.2; rw [h] at q; rw [h]; exact q
  exact lift2_antisymm _ _ h1 h2

lemma dout_eq (x : FV V S.Δ) : dout (D := S.lift2 E C') x = #(univ.filter fun y => S.lift2 E C' x y) := by
  unfold dout
  refine card_bij (fun p _ => p.1.2) (fun p hp => ?_) (fun p hp q hq h => ?_) (fun y hy => ?_)
  · simp only [mem_filter, mem_univ, true_and] at hp ⊢; rw [← hp]; exact p.2
  · simp only [mem_filter, mem_univ, true_and] at hp hq
    exact Subtype.ext (Prod.ext (hp.trans hq.symm) h)
  · simp only [mem_filter, mem_univ, true_and] at hy
    exact ⟨⟨(x, y), hy⟩, by simp, rfl⟩

lemma din_eq (x : FV V S.Δ) : din (D := S.lift2 E C') x = #(univ.filter fun y => S.lift2 E C' y x) := by
  unfold din
  refine card_bij (fun p _ => p.1.1) (fun p hp => ?_) (fun p hp q hq h => ?_) (fun y hy => ?_)
  · simp only [mem_filter, mem_univ, true_and] at hp ⊢; rw [← hp]; exact p.2
  · simp only [mem_filter, mem_univ, true_and] at hp hq
    exact Subtype.ext (Prod.ext h (hp.trans hq.symm))
  · simp only [mem_filter, mem_univ, true_and] at hy
    exact ⟨⟨(y, x), hy⟩, by simp, rfl⟩

lemma card_emb {α β : Type} [Fintype α] [Fintype β] (f : α → β) (hf : Function.Injective f) (Q : β → Prop)
    (hQ : ∀ y, Q y → ∃ a, f a = y) : #(univ.filter Q) = #(univ.filter fun a => Q (f a)) := by
  rw [← card_image_of_injective _ hf]
  congr 1; ext y
  simp only [mem_filter, mem_univ, true_and, mem_image]
  constructor
  · intro h; obtain ⟨a, rfl⟩ := hQ y h; exact ⟨a, h, rfl⟩
  · rintro ⟨a, h, rfl⟩; exact h

lemma inl_inj (b : Bool) : Function.Injective fun w : V => (Sum.inl (w, b) : FV V S.Δ) :=
  fun _ _ h => by simpa using h

variable (hS : S.Sub E C') (hB : S.Bal E C')
include hS hB

/-- **the lift of a balanced reserve is balanced** -/
theorem lift_bal (x : FV V S.Δ) :
    #(univ.filter fun y => S.lift2 E C' x y) = #(univ.filter fun y => S.lift2 E C' y x) := by
  have hbA : ∀ u w, S.inA u → S.H.Adj u w → S.inB w := by
    intro u w hA hadj
    unfold Setting.inB; unfold Setting.inA at hA
    by_cases hb : S.bip = true
    · right; have := S.bip_adj hb u w hadj
      rcases hA with hA | hA
      · simp [hb] at hA
      · cases hw : S.side w <;> simp_all
    · left; simpa using hb
  have hbB : ∀ u w, S.inB w → S.H.Adj u w → S.inA u := by
    intro u w hBw hadj
    unfold Setting.inA; unfold Setting.inB at hBw
    by_cases hb : S.bip = true
    · right; have := S.bip_adj hb u w hadj
      rcases hBw with hBw | hBw
      · simp [hb] at hBw
      · cases hu : S.side u <;> simp_all
    · left; simpa using hb
  rcases x with ⟨v, (_ | _)⟩ | c
  · rw [card_emb (fun w => (Sum.inl (w, true) : FV V S.Δ)) (inl_inj true) _ (fun y hy => by
        rcases y with ⟨w, (_ | _)⟩ | k <;> simp [Setting.lift2, Setting.lift] at hy ⊢),
      card_emb (fun k => (Sum.inr k : FV V S.Δ)) Sum.inr_injective _ (fun y hy => by
        rcases y with ⟨w, (_ | _)⟩ | k <;> simp [Setting.lift2, Setting.lift] at hy ⊢)]
    by_cases hA : S.inA v
    · have e1 : #(univ.filter fun w => S.lift2 E C' (Sum.inl (v, false)) (Sum.inl (w, true))) =
          #(univ.filter fun w => E v w) := by
        congr 1; ext w
        simp only [mem_filter, mem_univ, true_and]
        simp only [Setting.lift2, Setting.lift, Setting.Arc]
        exact ⟨fun h => h.2, fun h => ⟨⟨(hS.1 v w h).1, hA, hbA v w hA (hS.1 v w h).1⟩, h⟩⟩
      have e2 : #(univ.filter fun k => S.lift2 E C' (Sum.inr k) (Sum.inl (v, false))) =
          #(univ.filter fun k => C' v k) := by
        congr 1; ext k
        simp only [mem_filter, mem_univ, true_and]
        simp only [Setting.lift2, Setting.lift, Setting.Arc]
        exact ⟨fun h => h.2, fun h => ⟨⟨hS.2 v k h, hA⟩, h⟩⟩
      rw [e1, e2]; exact hB.1 v
    · have e1 : #(univ.filter fun w => S.lift2 E C' (Sum.inl (v, false)) (Sum.inl (w, true))) = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro w _ h
        simp only [Setting.lift2, Setting.lift, Setting.Arc] at h
        exact hA h.1.2.1
      have e2 : #(univ.filter fun k => S.lift2 E C' (Sum.inr k) (Sum.inl (v, false))) = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro k _ h
        simp only [Setting.lift2, Setting.lift, Setting.Arc] at h
        exact hA h.1.2
      rw [e1, e2]
  · rw [card_emb (fun k => (Sum.inr k : FV V S.Δ)) Sum.inr_injective _ (fun y hy => by
        rcases y with ⟨w, (_ | _)⟩ | k <;> simp [Setting.lift2, Setting.lift] at hy ⊢),
      card_emb (fun u => (Sum.inl (u, false) : FV V S.Δ)) (inl_inj false) _ (fun y hy => by
        rcases y with ⟨w, (_ | _)⟩ | k <;> simp [Setting.lift2, Setting.lift] at hy ⊢)]
    by_cases hBv : S.inB v
    · have e1 : #(univ.filter fun k => S.lift2 E C' (Sum.inl (v, true)) (Sum.inr k)) =
          #(univ.filter fun k => C' v k) := by
        congr 1; ext k
        simp only [mem_filter, mem_univ, true_and]
        simp only [Setting.lift2, Setting.lift, Setting.Arc]
        exact ⟨fun h => h.2, fun h => ⟨⟨hS.2 v k h, hBv⟩, h⟩⟩
      have e2 : #(univ.filter fun u => S.lift2 E C' (Sum.inl (u, false)) (Sum.inl (v, true))) =
          #(univ.filter fun u => E v u) := by
        congr 1; ext u
        simp only [mem_filter, mem_univ, true_and]
        simp only [Setting.lift2, Setting.lift, Setting.Arc]
        refine ⟨fun h => (hS.1 u v h.2).2, fun h => ?_⟩
        have h' := (hS.1 v u h).2
        exact ⟨⟨(hS.1 u v h').1, hbB u v hBv (hS.1 u v h').1, hBv⟩, h'⟩
      rw [e1, e2]; exact (hB.1 v).symm
    · have e1 : #(univ.filter fun k => S.lift2 E C' (Sum.inl (v, true)) (Sum.inr k)) = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro k _ h
        simp only [Setting.lift2, Setting.lift, Setting.Arc] at h
        exact hBv h.1.2
      have e2 : #(univ.filter fun u => S.lift2 E C' (Sum.inl (u, false)) (Sum.inl (v, true))) = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro u _ h
        simp only [Setting.lift2, Setting.lift, Setting.Arc] at h
        exact hBv h.1.2.2
      rw [e1, e2]
  · rw [card_emb (fun v => (Sum.inl (v, false) : FV V S.Δ)) (inl_inj false) _ (fun y hy => by
        rcases y with ⟨w, (_ | _)⟩ | k <;> simp [Setting.lift2, Setting.lift] at hy ⊢),
      card_emb (fun v => (Sum.inl (v, true) : FV V S.Δ)) (inl_inj true) _ (fun y hy => by
        rcases y with ⟨w, (_ | _)⟩ | k <;> simp [Setting.lift2, Setting.lift] at hy ⊢)]
    have h2 := hB.2 c
    by_cases hb : S.bip = true
    · rw [if_pos hb] at h2
      have e1 : #(univ.filter fun v => S.lift2 E C' (Sum.inr c) (Sum.inl (v, false))) =
          #(univ.filter fun v => S.side v = true ∧ C' v c) := by
        congr 1; ext v
        simp only [mem_filter, mem_univ, true_and]
        simp only [Setting.lift2, Setting.lift, Setting.Arc, Setting.inA, hb]
        constructor
        · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨by simpa using h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨hS.2 v c h2, by simp [h1]⟩, h2⟩
      have e2 : #(univ.filter fun v => S.lift2 E C' (Sum.inl (v, true)) (Sum.inr c)) =
          #(univ.filter fun v => S.side v = false ∧ C' v c) := by
        congr 1; ext v
        simp only [mem_filter, mem_univ, true_and]
        simp only [Setting.lift2, Setting.lift, Setting.Arc, Setting.inB, hb]
        constructor
        · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨by simpa using h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨hS.2 v c h2, by simp [h1]⟩, h2⟩
      rw [e1, e2, h2]
    · have e1 : #(univ.filter fun v => S.lift2 E C' (Sum.inr c) (Sum.inl (v, false))) =
          #(univ.filter fun v => C' v c) := by
        congr 1; ext v
        simp only [mem_filter, mem_univ, true_and]
        simp only [Setting.lift2, Setting.lift, Setting.Arc]
        exact ⟨fun h => h.2, fun h => ⟨⟨hS.2 v c h, by unfold Setting.inA; simp [hb]⟩, h⟩⟩
      have e2 : #(univ.filter fun v => S.lift2 E C' (Sum.inl (v, true)) (Sum.inr c)) =
          #(univ.filter fun v => C' v c) := by
        congr 1; ext v
        simp only [mem_filter, mem_univ, true_and]
        simp only [Setting.lift2, Setting.lift, Setting.Arc]
        exact ⟨fun h => h.2, fun h => ⟨⟨hS.2 v c h, by unfold Setting.inB; simp [hb]⟩, h⟩⟩
      rw [e1, e2]

end Lift

section Tot

/-- **the number of D-arcs, exactly bounded**: `N ≤ tot E + 2 #C'` -/
lemma card_DA_tot : Fintype.card (DA (S.lift2 E C')) ≤
    ∑ v, (#(univ.filter fun w => E v w) + 2 * #(univ.filter fun k => C' v k)) := by
  rw [← sum_dout]
  have hA : ∀ v, dout (D := S.lift2 E C') (Sum.inl (v, false)) ≤ #(univ.filter fun w => E v w) := by
    intro v; rw [dout_eq]
    refine card_le_of_image _ _ (fun w => (Sum.inl (w, true) : FV V S.Δ)) ?_
    intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    rcases y with ⟨w, (_ | _)⟩ | k <;> simp [Setting.lift2, Setting.lift] at hy ⊢ <;> tauto
  have hBv : ∀ v, dout (D := S.lift2 E C') (Sum.inl (v, true)) ≤ #(univ.filter fun k => C' v k) := by
    intro v; rw [dout_eq]
    refine card_le_of_image _ _ (fun k => (Sum.inr k : FV V S.Δ)) ?_
    intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    rcases y with ⟨w, (_ | _)⟩ | k <;> simp [Setting.lift2, Setting.lift] at hy ⊢ <;> tauto
  have hC : ∀ k, dout (D := S.lift2 E C') (Sum.inr k) ≤ #(univ.filter fun v => C' v k) := by
    intro k; rw [dout_eq]
    refine card_le_of_image _ _ (fun v => (Sum.inl (v, false) : FV V S.Δ)) ?_
    intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    rcases y with ⟨w, (_ | _)⟩ | k <;> simp [Setting.lift2, Setting.lift] at hy ⊢ <;> tauto
  have hsw : ∑ k : Fin S.Δ, #(univ.filter fun v => C' v k) = ∑ v, #(univ.filter fun k => C' v k) := by
    simp only [card_filter]; exact sum_comm
  have hsum : ∑ x : FV V S.Δ, dout (D := S.lift2 E C') x ≤
      ∑ v, (#(univ.filter fun w => E v w) + 2 * #(univ.filter fun k => C' v k)) := by
    have hsplit : ∑ x : FV V S.Δ, dout (D := S.lift2 E C') x =
        ∑ v, (dout (D := S.lift2 E C') (Sum.inl (v, true)) + dout (D := S.lift2 E C') (Sum.inl (v, false))) +
          ∑ k, dout (D := S.lift2 E C') (Sum.inr k) := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]; simp only [Fintype.sum_bool]
    rw [hsplit]
    calc _ ≤ ∑ v, (#(univ.filter fun k => C' v k) + #(univ.filter fun w => E v w)) +
          ∑ v, #(univ.filter fun k => C' v k) := by
          refine Nat.add_le_add (sum_le_sum fun v _ => Nat.add_le_add (hBv v) (hA v)) ?_
          rw [← hsw]; exact sum_le_sum fun k _ => hC k
      _ = _ := by rw [← sum_add_distrib]; exact sum_congr rfl fun v _ => by ring
  exact hsum

end Tot

/-! ## Degrees and the number of D-arcs -/
section Deg
variable (hS : S.Sub E C') (hB : S.Bal E C') {g : ℝ} (hg : S.Dg E C' g) (hg0 : 0 ≤ g)
include hS hB hg hg0

lemma deg_le (x : FV V S.Δ) :
    din (D := S.lift2 E C') x + dout (D := S.lift2 E C') x ≤ ⌊2 * g⌋₊ := by
  apply Nat.le_floor
  rw [din_eq, dout_eq]
  have := D_deg hS hg hg0 x
  push_cast; linarith

lemma out_le (x : FV V S.Δ) : dout (D := S.lift2 E C') x ≤ ⌊g⌋₊ := by
  apply Nat.le_floor
  have h1 := D_deg hS hg hg0 x
  have h2 := lift_bal hS hB x
  rw [dout_eq]
  have h3 : (#(univ.filter fun y => S.lift2 E C' x y) : ℝ) = #(univ.filter fun y => S.lift2 E C' y x) := by
    exact_mod_cast h2
  linarith

end Deg

/-! ## The `AbsExport` -/
section Export
variable (hS : S.Sub E C') (hB : S.Bal E C') {g : ℝ} (hg : S.Dg E C' g) (hg0 : 0 ≤ g)
include hS hB hg hg0

end Export

/-! ## The export in `Δ` units -/
section Delta

/-- `B` coefficient: `max(78(K/h₀+g+u), 18(h₀+u), h₀+u+2(K/h₀+g+u))` -/
def eBF (K g h0 u : ℝ) : ℝ := max (78 * (K / h0 + g + u)) (max (18 * (h0 + u)) (h0 + u + 2 * (K / h0 + g + u)))
/-- `B_X` coefficient: `10 g` -/
def eXF (g : ℝ) : ℝ := 10 * g
/-- `n_R` coefficient: `4K + 54(K + (h₀+u)(g+u))` -/
def eRF (K g h0 u : ℝ) : ℝ := 4 * K + 54 * (K + (h0 + u) * (g + u))
/-- `P` coefficient: `(388K + 1920(K + (h₀+u)(g+u)))/3` -/
def ePF (K g h0 u : ℝ) : ℝ := (388 * K + 1920 * (K + (h0 + u) * (g + u))) / 3

/-- **the flow absorber's export with an arc-count hypothesis** (`Δ` units): as the glue's `FExpE`, with the
extra premise `tot E + 2#C' ≤ K Δ²` (`= (3/2)(tot E + #C')` for a balanced reserve).  Buckets
`H = ⌈h₀Δ⌉`, labels `r = ⌈KΔ²/H⌉ + ⌊gD Δ⌋`, `u = 2^{-N}`. -/
def FExpK (N : ℕ) (gD : ℕ → ℝ) (K : ℝ) (μ : ℕ) (eB eX eR eP : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] (S : Setting V) (E : V → V → Prop) (C' : V → Fin S.Δ → Prop),
    2 ^ N ≤ S.Δ → (Fintype.card V : ℝ) < 3 * S.Δ → S.Sub E C' → S.Bal E C' → S.Dg E C' (gD S.Δ) →
    ((∑ v, (#(univ.filter fun w => E v w) + 2 * #(univ.filter fun k => C' v k)) : ℕ) : ℝ) ≤ K * (S.Δ : ℝ) ^ 2 →
    ∃ X : E4.AbsExport S E C', X.μ = μ ∧ X.B ≤ eB * S.Δ ∧ X.BX ≤ eX * S.Δ ∧
      X.nR ≤ eR * (S.Δ : ℝ) ^ 2 ∧ X.P ≤ eP * (S.Δ : ℝ) ^ 2

omit [Fintype V] in
lemma tot_eq [Fintype V] (E : V → V → Prop) :
    #(univ.filter fun p : V × V => E p.1 p.2) = ∑ v, #(univ.filter fun w => E v w) := by
  rw [card_filter, Fintype.sum_prod_type]; simp only [card_filter]

lemma col_eq : #(univ.filter fun q : V × Fin S.Δ => C' q.1 q.2) = ∑ v, #(univ.filter fun k => C' v k) := by
  rw [card_filter, Fintype.sum_prod_type]; simp only [card_filter]

/-- for a balanced reserve, `tot E + 2#C' = (3/2) nA` with `nA = #{E-pairs} + #{colour arcs}` -/
lemma arc_premise (hB : S.Bal E C') :
    ((∑ v, (#(univ.filter fun w => E v w) + 2 * #(univ.filter fun k => C' v k)) : ℕ) : ℝ) =
      3 / 2 * ((#(univ.filter fun p : V × V => E p.1 p.2) + #(univ.filter fun q : V × Fin S.Δ => C' q.1 q.2) : ℕ) : ℝ) := by
  rw [tot_eq, col_eq]
  have h : ∀ v, #(univ.filter fun w => E v w) = #(univ.filter fun k => C' v k) := hB.1
  simp only [h]
  push_cast
  rw [← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun v _ => by ring

/-- **the flow absorber's export in terms of the reserve arc count** `nA = #{(u,v) | E u v} + #{(v,k) | C' v k}`
(premise `nA ≤ a Δ²`; `K = (3/2) a`). -/
def FExpA (N : ℕ) (gD : ℕ → ℝ) (a : ℝ) (μ : ℕ) (eB eX eR eP : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] (S : Setting V) (E : V → V → Prop) (C' : V → Fin S.Δ → Prop),
    2 ^ N ≤ S.Δ → (Fintype.card V : ℝ) < 3 * S.Δ → S.Sub E C' → S.Bal E C' → S.Dg E C' (gD S.Δ) →
    ((#(univ.filter fun p : V × V => E p.1 p.2) + #(univ.filter fun q : V × Fin S.Δ => C' q.1 q.2) : ℕ) : ℝ) ≤
      a * (S.Δ : ℝ) ^ 2 →
    ∃ X : E4.AbsExport S E C', X.μ = μ ∧ X.B ≤ eB * S.Δ ∧ X.BX ≤ eX * S.Δ ∧
      X.nR ≤ eR * (S.Δ : ℝ) ^ 2 ∧ X.P ≤ eP * (S.Δ : ℝ) ^ 2

end Delta

end

end OverfullExplicit.Palette.T4FSet
