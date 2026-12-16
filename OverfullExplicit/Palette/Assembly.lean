import OverfullExplicit.Palette.Props
import OverfullExplicit.Palette.Walks
import OverfullExplicit.Palette.Greedy

/-!
# Palette assembly (T0)

`Pal.main : H1 → H2 → H3 → H4 → PaletteThm`: the prescribed-palette theorem from the absorber (H1),
the random greedy packing (H2), the reserve (H3) and the fractional weights (H4).
`Pal.main_poly : H1 → H2 → H3 → H4 → PaletteThmPoly` has the polynomial threshold
`m > (2^100 (145 k + L + 2048)^8)^65536` (k = ⌈1/b⌉); `PaletteThm` (threshold `2^(2^30 (k + L))`)
follows (`paletteThm_of_poly`).  Both have the extra hypothesis `0 < Δ`;
the reserve exponent is the constant `A = 2048` and the packing exponent is `κ = 1/256` (H2);
`H3` has degree bound `(144/b) m^(1-1/A)`, `4 ≤ A` and `0 < Δ`; `H1` has `0 < Δ`; `H2` has `8 ≤ A + l + μ`.
-/

namespace OverfullExplicit.Palette.Bridges

open Greedy

set_option linter.all false

-- ===== A1 =====
open Finset

namespace Pal

section Defs
variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ}

/-- balance of a subgraph `(E, C)` of `G⁺` -/
def Bal (bip : Bool) (side : V → Bool) (E : V → V → Prop) (C : V → Fin Δ → Prop) : Prop :=
  (∀ v, {w | E v w}.ncard = {c | C v c}.ncard) ∧ ∀ c, if bip then
  {v | side v ∧ C v c}.ncard = {v | side v = false ∧ C v c}.ncard else Even {v | C v c}.ncard

/-- decomposition into allowed triangles = colouring realising the colour sets -/
def Dec (E : V → V → Prop) (C : V → Fin Δ → Prop) : Prop := ∃ f : V → V → Fin Δ,
  (∀ u v, E u v → f u v = f v u) ∧ (∀ u v w, E u v → E u w → f u v = f u w → v = w) ∧
  ∀ v c, C v c ↔ ∃ w, E v w ∧ f v w = c

def Dg (E : V → V → Prop) (C : V → Fin Δ → Prop) (r : ℝ) : Prop :=
  (∀ v, ({w | E v w}.ncard + {c | C v c}.ncard : ℝ) ≤ r) ∧ ∀ c, ({v | C v c}.ncard : ℝ) ≤ r

lemma dec_union {E1 E2 : V → V → Prop} {C1 C2 : V → Fin Δ → Prop}
    (h1 : Dec E1 C1) (h2 : Dec E2 C2)
    (s1 : ∀ u v, E1 u v → E1 v u) (s2 : ∀ u v, E2 u v → E2 v u)
    (hE : ∀ u v, ¬(E1 u v ∧ E2 u v)) (hC : ∀ v c, ¬(C1 v c ∧ C2 v c)) :
    Dec (fun u v => E1 u v ∨ E2 u v) (fun v c => C1 v c ∨ C2 v c) := by
  classical
  obtain ⟨f1, a1, b1, c1⟩ := h1
  obtain ⟨f2, a2, b2, c2⟩ := h2
  refine ⟨fun u v => if E1 u v then f1 u v else f2 u v, ?_, ?_, ?_⟩
  · intro u v h
    rcases h with h | h
    · simp [h, s1 u v h, a1 u v h]
    · have : ¬ E1 u v := fun h' => hE u v ⟨h', h⟩
      have h' : ¬ E1 v u := fun h' => this (s1 v u h')
      simp [this, h', a2 u v h]
  · intro u v w huv huw heq
    by_cases p : E1 u v <;> by_cases q : E1 u w
    · simp only [p, q, if_true] at heq; exact b1 u v w p q heq
    · have q2 : E2 u w := huw.resolve_left q
      simp only [p, q, if_true, if_false] at heq
      have : C1 u (f1 u v) := (c1 u _).mpr ⟨v, p, rfl⟩
      have : C2 u (f1 u v) := (c2 u _).mpr ⟨w, q2, heq.symm⟩
      exact absurd ⟨‹C1 u (f1 u v)›, this⟩ (hC u _)
    · have p2 : E2 u v := huv.resolve_left p
      simp only [p, q, if_true, if_false] at heq
      have : C1 u (f1 u w) := (c1 u _).mpr ⟨w, q, rfl⟩
      have : C2 u (f1 u w) := (c2 u _).mpr ⟨v, p2, heq⟩
      exact absurd ⟨‹C1 u (f1 u w)›, this⟩ (hC u _)
    · have p2 : E2 u v := huv.resolve_left p
      have q2 : E2 u w := huw.resolve_left q
      simp only [p, q, if_false] at heq; exact b2 u v w p2 q2 heq
  · intro v c
    constructor
    · rintro (h | h)
      · obtain ⟨w, hw, hf⟩ := (c1 v c).mp h
        exact ⟨w, Or.inl hw, by simp [hw, hf]⟩
      · obtain ⟨w, hw, hf⟩ := (c2 v c).mp h
        have : ¬ E1 v w := fun h' => hE v w ⟨h', hw⟩
        exact ⟨w, Or.inr hw, by simp [this, hf]⟩
    · rintro ⟨w, hw | hw, hf⟩
      · left; apply (c1 v c).mpr; exact ⟨w, hw, by simpa [hw] using hf⟩
      · right
        have : ¬ E1 v w := fun h' => hE v w ⟨h', hw⟩
        apply (c2 v c).mpr; exact ⟨w, hw, by simpa [this] using hf⟩

lemma bal_sub {bip : Bool} {side : V → Bool} {E1 E2 : V → V → Prop} {C1 C2 : V → Fin Δ → Prop}
    (h : Bal bip side (fun u v => E1 u v ∨ E2 u v) (fun v c => C1 v c ∨ C2 v c))
    (h1 : Bal bip side E1 C1)
    (hE : ∀ u v, ¬(E1 u v ∧ E2 u v)) (hC : ∀ v c, ¬(C1 v c ∧ C2 v c)) :
    Bal bip side E2 C2 := by
  have un : ∀ {α : Type} [Finite α] (p q : α → Prop), (∀ x, ¬(p x ∧ q x)) →
      {x | p x ∨ q x}.ncard = {x | p x}.ncard + {x | q x}.ncard := by
    intro α _ p q hpq
    rw [← Set.ncard_union_eq]
    · rfl
    · rw [Set.disjoint_left]; intro x hx hy; exact hpq x ⟨hx, hy⟩
  refine ⟨fun v => ?_, fun c => ?_⟩
  · have a := h.1 v
    have b := h1.1 v
    rw [un _ _ (fun w => hE v w), un _ _ (fun c => hC v c)] at a
    omega
  · have a := h.2 c
    have b := h1.2 c
    by_cases hb : bip = true
    · simp only [hb, if_true] at a b ⊢
      have e1 : {v | side v = true ∧ (C1 v c ∨ C2 v c)}.ncard = {v | side v = true ∧ C1 v c}.ncard + {v | side v = true ∧ C2 v c}.ncard := by
        rw [← un]; · congr 1; ext v; simp only [Set.mem_setOf_eq]; tauto
        · intro v hv; exact hC v c ⟨hv.1.2, hv.2.2⟩
      have e2 : {v | side v = false ∧ (C1 v c ∨ C2 v c)}.ncard = {v | side v = false ∧ C1 v c}.ncard + {v | side v = false ∧ C2 v c}.ncard := by
        rw [← un]; · congr 1; ext v; simp only [Set.mem_setOf_eq]; tauto
        · intro v hv; exact hC v c ⟨hv.1.2, hv.2.2⟩
      rw [e1, e2] at a; omega
    · have hb' : bip = false := by simpa using hb
      simp only [hb', Bool.false_eq_true, if_false] at a b ⊢
      have e : {v | C1 v c ∨ C2 v c}.ncard = {v | C1 v c}.ncard + {v | C2 v c}.ncard := un _ _ (fun v => hC v c)
      rw [e] at a
      exact (Nat.even_add.mp a).mp b

lemma dec_bal (H : SimpleGraph V) {bip : Bool} {side : V → Bool} {E : V → V → Prop}
    {C : V → Fin Δ → Prop} (hD : Dec E C) (hE : ∀ u v, E u v → E v u ∧ H.Adj u v)
    (hbip : bip = true → ∀ u v, H.Adj u v → side u ≠ side v) : Bal bip side E C := by
  classical
  obtain ⟨f, hs, hp, hc⟩ := hD
  refine ⟨fun v => ?_, fun c => ?_⟩
  · apply Set.ncard_congr (fun w _ => f v w)
    · intro w hw; exact (hc v _).mpr ⟨w, hw, rfl⟩
    · intro a b ha hb h; exact hp v a b ha hb h
    · intro c hcv
      obtain ⟨w, hw, hf⟩ := (hc v c).mp hcv
      exact ⟨w, hw, hf⟩
  · -- partner involution on the vertices carrying colour c
    let σ : V → V := fun v => if h : ∃ w, E v w ∧ f v w = c then h.choose else v
    have hσ : ∀ v, C v c → E v (σ v) ∧ f v (σ v) = c := by
      intro v hv
      have h := (hc v c).mp hv
      simp only [σ, dif_pos h]; exact h.choose_spec
    have hσC : ∀ v, C v c → C (σ v) c := by
      intro v hv
      obtain ⟨h1, h2⟩ := hσ v hv
      exact (hc _ c).mpr ⟨v, (hE _ _ h1).1, by rw [hs _ _ h1] at h2; exact h2⟩
    have hσσ : ∀ v, C v c → σ (σ v) = v := by
      intro v hv
      obtain ⟨h1, h2⟩ := hσ v hv
      obtain ⟨h3, h4⟩ := hσ _ (hσC v hv)
      apply (hp (σ v) _ _ h3 (hE _ _ h1).1 _)
      rw [h4, ← hs _ _ h1]; exact h2.symm
    have hne : ∀ v, C v c → σ v ≠ v := by
      intro v hv h
      have := (hE _ _ (hσ v hv).1).2
      rw [h] at this; exact H.loopless.irrefl _ this
    by_cases hb : bip = true
    · simp only [hb, if_true]
      apply Set.ncard_congr (fun v _ => σ v)
      · intro v hv
        obtain ⟨hv1, hv2⟩ := hv
        refine ⟨?_, hσC v hv2⟩
        have := hbip hb _ _ (hE _ _ (hσ v hv2).1).2
        cases h : side (σ v)
        · rfl
        · exfalso; apply this; rw [hv1, h]
      · intro a b ha hb' h
        rw [← hσσ a ha.2, ← hσσ b hb'.2, h]
      · intro v hv
        obtain ⟨hv1, hv2⟩ := hv
        refine ⟨σ v, ⟨?_, hσC v hv2⟩, hσσ v hv2⟩
        have := hbip hb _ _ (hE _ _ (hσ v hv2).1).2
        cases h : side (σ v)
        · exfalso; apply this; rw [hv1, h]
        · rfl
    · have hb' : bip = false := by simpa using hb
      simp only [hb', Bool.false_eq_true, if_false]
      have : (({v | C v c}.toFinset.card : ℕ) : ZMod 2) = 0 := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum]
        refine Finset.sum_involution (fun v _ => σ v) ?_ ?_ ?_ ?_
        · intro a ha; simp; decide
        · intro a ha _; exact hne a (by simpa using ha)
        · intro a ha; simpa using hσC a (by simpa using ha)
        · intro a ha; exact hσσ a (by simpa using ha)
      rw [ZMod.natCast_eq_zero_iff_even] at this
      rwa [Set.ncard_eq_toFinset_card']

end Defs
end Pal

-- ===== A2 =====
open Finset

namespace Pal
section Tri
variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ}

def IsTri (H : SimpleGraph V) (P : V → Finset (Fin Δ)) (t : Finset (V ⊕ Fin Δ)) : Prop :=
  ∃ u v c, H.Adj u v ∧ c ∈ P u ∧ c ∈ P v ∧ t = {Sum.inl u, Sum.inl v, Sum.inr c}

def EdgeDisj (𝒦 : Finset (Finset (V ⊕ Fin Δ))) : Prop :=
  ∀ s ∈ 𝒦, ∀ t ∈ 𝒦, s ≠ t → (s ∩ t).card ≤ 1

def TE (𝒦 : Finset (Finset (V ⊕ Fin Δ))) (u v : V) : Prop :=
  u ≠ v ∧ ∃ t ∈ 𝒦, (Sum.inl u : V ⊕ Fin Δ) ∈ t ∧ (Sum.inl v : V ⊕ Fin Δ) ∈ t

def TC (𝒦 : Finset (Finset (V ⊕ Fin Δ))) (v : V) (c : Fin Δ) : Prop :=
  ∃ t ∈ 𝒦, (Sum.inl v : V ⊕ Fin Δ) ∈ t ∧ (Sum.inr c : V ⊕ Fin Δ) ∈ t

lemma tri_struct {H : SimpleGraph V} {P : V → Finset (Fin Δ)} {t : Finset (V ⊕ Fin Δ)}
    (h : IsTri H P t) : ∃ a b c, a ≠ b ∧ H.Adj a b ∧ c ∈ P a ∧ c ∈ P b ∧ t = {Sum.inl a, Sum.inl b, Sum.inr c} := by
  obtain ⟨u, v, c, h1, h2, h3, h4⟩ := h
  exact ⟨u, v, c, h1.ne, h1, h2, h3, h4⟩

lemma same_tri_ee {𝒦 : Finset (Finset (V ⊕ Fin Δ))} (hd : EdgeDisj 𝒦) {s t : Finset (V ⊕ Fin Δ)}
    (hs : s ∈ 𝒦) (ht : t ∈ 𝒦) {x y : V ⊕ Fin Δ} (hxy : x ≠ y) (hxs : x ∈ s) (hys : y ∈ s)
    (hxt : x ∈ t) (hyt : y ∈ t) : s = t := by
  by_contra hne
  have := hd s hs t ht hne
  have h2 : ({x, y} : Finset (V ⊕ Fin Δ)) ⊆ s ∩ t := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [*]
  have := (Finset.card_le_card h2).trans this
  rw [Finset.card_pair hxy] at this; omega

lemma dec_of_tri (H : SimpleGraph V) (P : V → Finset (Fin Δ)) (hΔ : 0 < Δ)
    {𝒦 : Finset (Finset (V ⊕ Fin Δ))} (hT : ∀ t ∈ 𝒦, IsTri H P t) (hd : EdgeDisj 𝒦) :
    Dec (TE 𝒦) (TC 𝒦) := by
  classical
  -- colour of a triangle
  let tc : Finset (V ⊕ Fin Δ) → Fin Δ := fun t =>
    if h : ∃ c, (Sum.inr c : V ⊕ Fin Δ) ∈ t then h.choose else ⟨0, hΔ⟩
  have tc_spec : ∀ t ∈ 𝒦, ∀ c, (Sum.inr c : V ⊕ Fin Δ) ∈ t ↔ tc t = c := by
    intro t ht c
    obtain ⟨a, b, c', hab, -, -, -, rfl⟩ := tri_struct (hT t ht)
    have h : ∃ c, (Sum.inr c : V ⊕ Fin Δ) ∈ ({Sum.inl a, Sum.inl b, Sum.inr c'} : Finset (V ⊕ Fin Δ)) := ⟨c', by simp⟩
    have hc : h.choose = c' := by
      have := h.choose_spec
      simpa using this
    simp only [tc, dif_pos h, hc]
    simp [eq_comm]
  let f : V → V → Fin Δ := fun u v =>
    if h : TE 𝒦 u v then tc h.2.choose else ⟨0, hΔ⟩
  have f_spec : ∀ u v t, t ∈ 𝒦 → (Sum.inl u : V ⊕ Fin Δ) ∈ t → (Sum.inl v : V ⊕ Fin Δ) ∈ t → u ≠ v →
      f u v = tc t := by
    intro u v t ht hu hv huv
    have h : TE 𝒦 u v := ⟨huv, t, ht, hu, hv⟩
    simp only [f, dif_pos h]
    obtain ⟨hm, hu', hv'⟩ := h.2.choose_spec
    have := same_tri_ee hd hm ht (x := Sum.inl u) (y := Sum.inl v) (by simpa using huv) hu' hv' hu hv
    rw [this]
  refine ⟨f, ?_, ?_, ?_⟩
  · intro u v ⟨huv, t, ht, hu, hv⟩
    rw [f_spec u v t ht hu hv huv, f_spec v u t ht hv hu huv.symm]
  · intro u v w ⟨huv, t, ht, hu, hv⟩ ⟨huw, t', ht', hu', hw'⟩ heq
    rw [f_spec u v t ht hu hv huv, f_spec u w t' ht' hu' hw' huw] at heq
    obtain ⟨a, b, c, hab, -, -, -, rfl⟩ := tri_struct (hT t ht)
    have hcm : (Sum.inr c : V ⊕ Fin Δ) ∈ ({Sum.inl a, Sum.inl b, Sum.inr c} : Finset (V ⊕ Fin Δ)) := by simp
    have h1 := (tc_spec _ ht c).mp hcm
    have h2 := (tc_spec t' ht' c).mpr (heq.symm.trans h1)
    have := same_tri_ee hd ht ht' (x := Sum.inl u) (y := Sum.inr c) (by simp) hu hcm hu' h2
    subst this
    simp only [mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false] at hu hv hw'
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw' with rfl | rfl <;> simp_all
  · intro v c
    constructor
    · rintro ⟨t, ht, hv, hc⟩
      obtain ⟨a, b, c', hab, -, -, -, rfl⟩ := tri_struct (hT t ht)
      have hcc : c = c' := by simpa using hc
      subst hcc
      simp only [mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false] at hv
      rcases hv with rfl | rfl
      · refine ⟨b, ⟨hab, _, ht, by simp, by simp⟩, ?_⟩
        rw [f_spec v b _ ht (by simp) (by simp) hab]
        exact ((tc_spec _ ht c).mp (by simp))
      · refine ⟨a, ⟨hab.symm, _, ht, by simp, by simp⟩, ?_⟩
        rw [f_spec v a _ ht (by simp) (by simp) hab.symm]
        exact (tc_spec _ ht c).mp (by simp)
    · rintro ⟨w, ⟨hvw, t, ht, hv, hw⟩, hf⟩
      rw [f_spec v w t ht hv hw hvw] at hf
      exact ⟨t, ht, hv, (tc_spec t ht c).mpr hf⟩

end Tri
end Pal

-- ===== A3 =====
open Finset

namespace Pal
end Pal

-- ===== A5 =====
open Finset

namespace Pal
section Pack
variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ}

/-- the graph `G0` on `V ⊕ Fin Δ` from an original-edge relation and a colour-edge relation -/
def packG (E0 : V → V → Prop) (C0 : V → Fin Δ → Prop) (hE : ∀ u v, E0 u v → E0 v u ∧ u ≠ v) :
    SimpleGraph (V ⊕ Fin Δ) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inl v => E0 u v
    | Sum.inl v, Sum.inr c => C0 v c
    | Sum.inr c, Sum.inl v => C0 v c
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    intro x y h
    rcases x with u | c <;> rcases y with v | d
    · exact (hE u v h).1
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    intro x h
    rcases x with u | c
    · exact (hE u u h).2 rfl
    · exact h⟩

/-- the triangle of a triple -/
def tri3 (p : V × V × Fin Δ) : Finset (V ⊕ Fin Δ) := {Sum.inl p.1, Sum.inl p.2.1, Sum.inr p.2.2}

lemma tri3_eq_iff {u v u' v' : V} {c c' : Fin Δ} (huv : u ≠ v) :
    tri3 (u, v, c) = tri3 (u', v', c') ↔ c = c' ∧ ((u = u' ∧ v = v') ∨ (u = v' ∧ v = u')) := by
  constructor
  · intro h
    have hc : (Sum.inr c : V ⊕ Fin Δ) ∈ tri3 (u', v', c') := by rw [← h]; simp [tri3]
    have hu : (Sum.inl u : V ⊕ Fin Δ) ∈ tri3 (u', v', c') := by rw [← h]; simp [tri3]
    have hv : (Sum.inl v : V ⊕ Fin Δ) ∈ tri3 (u', v', c') := by rw [← h]; simp [tri3]
    simp [tri3] at hc hu hv
    refine ⟨hc, ?_⟩
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all
  · rintro ⟨rfl, h | h⟩
    · obtain ⟨rfl, rfl⟩ := h; rfl
    · obtain ⟨rfl, rfl⟩ := h; ext x; simp [tri3]; tauto

end Pack
end Pal

-- ===== A6 =====
open Finset

namespace Pal
section Pack2
variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ}

noncomputable def fam (w : V → V → Fin Δ → ℝ) : Finset (Finset (V ⊕ Fin Δ)) :=
  open Classical in ((univ : Finset (V × V × Fin Δ)).filter (fun p => w p.1 p.2.1 p.2.2 ≠ 0)).image tri3

lemma mem_fam {w : V → V → Fin Δ → ℝ} {t : Finset (V ⊕ Fin Δ)} :
    t ∈ fam w ↔ ∃ p : V × V × Fin Δ, w p.1 p.2.1 p.2.2 ≠ 0 ∧ tri3 p = t := by
  classical
  simp [fam]

open Classical in
noncomputable def ωf (w : V → V → Fin Δ → ℝ) (t : Finset (V ⊕ Fin Δ)) : ℝ :=
  if h : ∃ p : V × V × Fin Δ, w p.1 p.2.1 p.2.2 ≠ 0 ∧ tri3 p = t then
    w h.choose.1 h.choose.2.1 h.choose.2.2 else 0

lemma ωf_tri {w : V → V → Fin Δ → ℝ} (hsym : ∀ u v c, w u v c = w v u c)
    (hirr : ∀ u v c, w u v c ≠ 0 → u ≠ v) (p : V × V × Fin Δ) (hp : w p.1 p.2.1 p.2.2 ≠ 0) :
    ωf w (tri3 p) = w p.1 p.2.1 p.2.2 := by
  classical
  have h : ∃ q : V × V × Fin Δ, w q.1 q.2.1 q.2.2 ≠ 0 ∧ tri3 q = tri3 p := ⟨p, hp, rfl⟩
  unfold ωf
  rw [dif_pos h]
  obtain ⟨hq, hq2⟩ := h.choose_spec
  set q := h.choose
  obtain ⟨u, v, c⟩ := q
  obtain ⟨u', v', c'⟩ := p
  simp only at hq hq2 hp ⊢
  rw [tri3_eq_iff (hirr _ _ _ hq)] at hq2
  obtain ⟨rfl, h1 | h1⟩ := hq2
  · obtain ⟨rfl, rfl⟩ := h1; rfl
  · obtain ⟨rfl, rfl⟩ := h1; exact hsym _ _ _

lemma fam_E {w : V → V → Fin Δ → ℝ} (hsym : ∀ u v c, w u v c = w v u c)
    (hirr : ∀ u v c, w u v c ≠ 0 → u ≠ v) {u v : V} (huv : u ≠ v) :
    (fam w).filter (fun t => (Sum.inl u : V ⊕ Fin Δ) ∈ t ∧ (Sum.inl v : V ⊕ Fin Δ) ∈ t) =
      ((univ : Finset (Fin Δ)).filter (fun c => w u v c ≠ 0)).image (fun c => tri3 (u, v, c)) := by
  classical
  ext t
  simp only [mem_filter, mem_image, mem_univ, true_and, mem_fam]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hu, hv⟩
    obtain ⟨a, b, c⟩ := p
    simp only [tri3, mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false] at hu hv hp
    refine ⟨c, ?_, ?_⟩
    · rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl huv
      · exact hp
      · rw [hsym]; exact hp
      · exact absurd rfl huv
    · rw [tri3_eq_iff huv]
      refine ⟨rfl, ?_⟩
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl huv
      · left; exact ⟨rfl, rfl⟩
      · right; exact ⟨rfl, rfl⟩
      · exact absurd rfl huv
  · rintro ⟨c, hc, rfl⟩
    refine ⟨⟨(u, v, c), hc, rfl⟩, ?_, ?_⟩ <;> simp [tri3]

lemma sum_fam_E {w : V → V → Fin Δ → ℝ} (hsym : ∀ u v c, w u v c = w v u c)
    (hirr : ∀ u v c, w u v c ≠ 0 → u ≠ v) {u v : V} (huv : u ≠ v) :
    ∑ t ∈ (fam w).filter (fun t => (Sum.inl u : V ⊕ Fin Δ) ∈ t ∧ (Sum.inl v : V ⊕ Fin Δ) ∈ t), ωf w t
      = ∑ c, w u v c := by
  classical
  rw [fam_E hsym hirr huv, Finset.sum_image]
  · rw [Finset.sum_congr rfl (g := fun c => w u v c) (fun c hc => by
      have := (mem_filter.mp hc).2
      exact ωf_tri hsym hirr (u, v, c) this)]
    exact Finset.sum_filter_of_ne (fun c _ h => h)
  · intro c _ c' _ h
    rw [tri3_eq_iff huv] at h
    exact h.1

lemma fam_C {w : V → V → Fin Δ → ℝ} (hsym : ∀ u v c, w u v c = w v u c)
    (hirr : ∀ u v c, w u v c ≠ 0 → u ≠ v) (v : V) (c : Fin Δ) :
    (fam w).filter (fun t => (Sum.inl v : V ⊕ Fin Δ) ∈ t ∧ (Sum.inr c : V ⊕ Fin Δ) ∈ t) =
      ((univ : Finset V).filter (fun u => w v u c ≠ 0)).image (fun u => tri3 (v, u, c)) := by
  classical
  ext t
  simp only [mem_filter, mem_image, mem_univ, true_and, mem_fam]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hv, hc⟩
    obtain ⟨a, b, c'⟩ := p
    simp [tri3] at hv hc
    subst hc
    rcases hv with rfl | rfl
    · exact ⟨b, hp, rfl⟩
    · refine ⟨a, by rw [hsym]; exact hp, ?_⟩
      rw [tri3_eq_iff (hirr _ _ _ (by rw [hsym]; exact hp))]
      exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨⟨(v, u, c), hu, rfl⟩, ?_, ?_⟩ <;> simp [tri3]

lemma sum_fam_C {w : V → V → Fin Δ → ℝ} (hsym : ∀ u v c, w u v c = w v u c)
    (hirr : ∀ u v c, w u v c ≠ 0 → u ≠ v) (v : V) (c : Fin Δ) :
    ∑ t ∈ (fam w).filter (fun t => (Sum.inl v : V ⊕ Fin Δ) ∈ t ∧ (Sum.inr c : V ⊕ Fin Δ) ∈ t), ωf w t
      = ∑ u, w u v c := by
  classical
  rw [fam_C hsym hirr, Finset.sum_image]
  · rw [Finset.sum_congr rfl (g := fun u => w v u c) (fun u hu => by
      have := (mem_filter.mp hu).2
      exact ωf_tri hsym hirr (v, u, c) this)]
    rw [Finset.sum_filter_of_ne (fun u _ h => h)]
    exact Finset.sum_congr rfl fun u _ => hsym _ _ _
  · intro u hu u' hu' h
    have hu1 := (mem_filter.mp hu).2
    simp only at h
    rw [tri3_eq_iff (hirr _ _ _ hu1)] at h
    rcases h.2 with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · exact absurd h2.symm (hirr _ _ _ hu1)

end Pack2
end Pal

-- ===== A7 =====
open Finset
open OMA.R_wp_overfull_conjecture_R1_H1_R1_H1_R1_H4_R1

namespace Pal
end Pal

-- ===== A8 =====
open Finset

namespace Pal
section Cover
variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ}

/-- allowed triple: `a b` is a J-edge and `z` the third vertex, `az, bz` are D-edges -/
def AT (De : V → V → Prop) (Dc : V → Fin Δ → Prop) : V ⊕ Fin Δ → V ⊕ Fin Δ → V ⊕ Fin Δ → Prop
  | Sum.inl u, Sum.inl v, Sum.inr c => Dc u c ∧ Dc v c
  | Sum.inl v, Sum.inr c, Sum.inl u => De v u ∧ Dc u c
  | Sum.inr c, Sum.inl v, Sum.inl u => De v u ∧ Dc u c
  | _, _, _ => False

open Classical in
noncomputable def Jset (Je : V → V → Prop) (Jc : V → Fin Δ → Prop) : Finset (Sym2 (V ⊕ Fin Δ)) :=
  ((univ : Finset (V × V)).filter (fun p => Je p.1 p.2)).image (fun p => s(Sum.inl p.1, Sum.inl p.2)) ∪
  ((univ : Finset (V × Fin Δ)).filter (fun q => Jc q.1 q.2)).image (fun q => s(Sum.inl q.1, Sum.inr q.2))

lemma mem_Jset {Je : V → V → Prop} {Jc : V → Fin Δ → Prop} {e : Sym2 (V ⊕ Fin Δ)} :
    e ∈ Jset Je Jc ↔ (∃ u v, Je u v ∧ e = s(Sum.inl u, Sum.inl v)) ∨
      (∃ v c, Jc v c ∧ e = s(Sum.inl v, Sum.inr c)) := by
  classical
  simp only [Jset, mem_union, mem_image, mem_filter, mem_univ, true_and, Prod.exists]
  constructor
  · rintro (⟨u, v, h, rfl⟩ | ⟨v, c, h, rfl⟩)
    · left; exact ⟨u, v, h, rfl⟩
    · right; exact ⟨v, c, h, rfl⟩
  · rintro (⟨u, v, h, rfl⟩ | ⟨v, c, h, rfl⟩)
    · left; exact ⟨u, v, h, rfl⟩
    · right; exact ⟨v, c, h, rfl⟩

open Classical in
noncomputable def Cand (De : V → V → Prop) (Dc : V → Fin Δ → Prop) (e : Sym2 (V ⊕ Fin Δ)) :
    Finset (V ⊕ Fin Δ) :=
  Finset.univ.filter (fun z => ∃ a b, e = s(a, b) ∧ AT De Dc a b z)

open Classical in
lemma Cand_orig {De : V → V → Prop} {Dc : V → Fin Δ → Prop} (u v : V) :
    (Finset.univ.filter (fun c => Dc u c ∧ Dc v c)).image Sum.inr ⊆
      Cand De Dc s(Sum.inl u, Sum.inl v) := by
  intro z hz
  simp only [mem_image, mem_filter, mem_univ, true_and] at hz
  obtain ⟨c, hc, rfl⟩ := hz
  simp only [Cand, mem_filter, mem_univ, true_and]
  exact ⟨Sum.inl u, Sum.inl v, rfl, hc⟩

open Classical in
lemma Cand_col {De : V → V → Prop} {Dc : V → Fin Δ → Prop} (v : V) (c : Fin Δ) :
    (Finset.univ.filter (fun u => De v u ∧ Dc u c)).image Sum.inl ⊆
      Cand De Dc s(Sum.inl v, Sum.inr c) := by
  intro z hz
  simp only [mem_image, mem_filter, mem_univ, true_and] at hz
  obtain ⟨u, hu, rfl⟩ := hz
  simp only [Cand, mem_filter, mem_univ, true_and]
  exact ⟨Sum.inl v, Sum.inr c, rfl, hu⟩

end Cover
end Pal

-- ===== A9 =====
open Finset

namespace Pal
section Cover2
variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ}

lemma sym2_two (x y : V ⊕ Fin Δ) (e : Sym2 (V ⊕ Fin Δ)) (hx : x ∈ e) (hy : y ∈ e) (hxy : x ≠ y) :
    s(x, y) = e := by
  induction e using Sym2.ind with
  | _ p q =>
    rw [Sym2.mem_iff] at hx hy
    rw [Sym2.eq_iff]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · left; exact ⟨rfl, rfl⟩
    · right; exact ⟨rfl, rfl⟩
    · exact absurd rfl hxy

lemma tri_edge (e : Sym2 (V ⊕ Fin Δ)) (z x y : V ⊕ Fin Δ) (hx : x ∈ insert z (vs e))
    (hy : y ∈ insert z (vs e)) (hxy : x ≠ y) : s(x, y) = e ∨ ∃ a ∈ e, s(x, y) = s(a, z) := by
  simp only [mem_insert, vs, mem_filter, mem_univ, true_and] at hx hy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact absurd rfl hxy
  · right; exact ⟨y, hy, Sym2.eq_swap⟩
  · right; exact ⟨x, hx, rfl⟩
  · left; exact sym2_two x y e hx hy hxy

/-- non-symmetrised D-edge relation on `V ⊕ Fin Δ` -/
def gD (De : V → V → Prop) (Dc : V → Fin Δ → Prop) : V ⊕ Fin Δ → V ⊕ Fin Δ → Prop
  | Sum.inl u, Sum.inl v => De u v
  | Sum.inl v, Sum.inr c => Dc v c
  | _, _ => False

def PD (De : V → V → Prop) (Dc : V → Fin Δ → Prop) : Sym2 (V ⊕ Fin Δ) → Prop :=
  Sym2.lift ⟨fun x y => gD De Dc x y ∨ gD De Dc y x, fun x y => propext or_comm⟩

lemma PD_mk (De : V → V → Prop) (Dc : V → Fin Δ → Prop) (x y : V ⊕ Fin Δ) :
    PD De Dc s(x, y) = (gD De Dc x y ∨ gD De Dc y x) := rfl

lemma AT_PD (De : V → V → Prop) (Dc : V → Fin Δ → Prop) (a b z : V ⊕ Fin Δ)
    (h : AT De Dc a b z) : PD De Dc s(a, z) ∧ PD De Dc s(b, z) := by
  rcases a with u | c <;> rcases b with v | d <;> rcases z with x | f <;>
    simp [AT, PD_mk, gD] at h ⊢ <;> tauto

lemma PJ_PD_false {De : V → V → Prop} {Dc : V → Fin Δ → Prop} {Je : V → V → Prop} {Jc : V → Fin Δ → Prop}
    (hJDe : ∀ u v, ¬ (Je u v ∧ De u v)) (hJDc : ∀ v c, ¬ (Jc v c ∧ Dc v c))
    (sJ : ∀ u v, Je u v → Je v u) (sD : ∀ u v, De u v → De v u)
    (e : Sym2 (V ⊕ Fin Δ)) (hJ : e ∈ Jset Je Jc) (hD : PD De Dc e) : False := by
  rw [mem_Jset] at hJ
  rcases hJ with ⟨u, v, h, rfl⟩ | ⟨v, c, h, rfl⟩
  · simp only [PD_mk, gD] at hD
    rcases hD with h' | h'
    · exact hJDe u v ⟨h, h'⟩
    · exact hJDe u v ⟨h, sD _ _ h'⟩
  · simp only [PD_mk, gD] at hD
    rcases hD with h' | h'
    · exact hJDc v c ⟨h, h'⟩
    · exact h'.elim

lemma psi_cases {De : V → V → Prop} {Dc : V → Fin Δ → Prop} {Je : V → V → Prop} {Jc : V → Fin Δ → Prop}
    (e : Sym2 (V ⊕ Fin Δ)) (he : e ∈ Jset Je Jc) (z : V ⊕ Fin Δ) (hz : z ∈ Cand De Dc e) :
    (∃ u v c, Je u v ∧ e = s(Sum.inl u, Sum.inl v) ∧ z = Sum.inr c ∧ Dc u c ∧ Dc v c) ∨
    (∃ v c u, Jc v c ∧ e = s(Sum.inl v, Sum.inr c) ∧ z = Sum.inl u ∧ De v u ∧ Dc u c) := by
  classical
  simp only [Cand, mem_filter, mem_univ, true_and] at hz
  obtain ⟨a, b, hab, hAT⟩ := hz
  rw [mem_Jset] at he
  rcases he with ⟨u, v, h, rfl⟩ | ⟨v, c, h, rfl⟩
  · rw [Sym2.eq_iff] at hab
    rcases z with x | c
    · exfalso
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [AT] at hAT
    · left
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨u, v, c, h, rfl, rfl, hAT⟩
      · exact ⟨u, v, c, h, rfl, rfl, hAT.2, hAT.1⟩
  · rw [Sym2.eq_iff] at hab
    rcases z with x | d
    · right
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨v, c, x, h, rfl, rfl, hAT⟩
      · exact ⟨v, c, x, h, rfl, rfl, hAT⟩
    · exfalso
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [AT] at hAT

end Cover2
end Pal

-- ===== A10 =====
open Finset

namespace Pal
section Cover3
variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ}

lemma vs_mk (x y : V ⊕ Fin Δ) : vs s(x, y) = {x, y} := by
  ext z; simp [vs, Sym2.mem_iff]

end Cover3
end Pal

-- ===== A11 =====
open Finset

namespace Pal
section Glue
variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ}

lemma te_symm {𝒦 : Finset (Finset (V ⊕ Fin Δ))} {u v : V} (h : TE 𝒦 u v) : TE 𝒦 v u :=
  ⟨h.1.symm, by obtain ⟨_, t, ht, h1, h2⟩ := h; exact ⟨t, ht, h2, h1⟩⟩

lemma mixed_disj (H : SimpleGraph V) (P : V → Finset (Fin Δ))
    {𝒮 𝒦 : Finset (Finset (V ⊕ Fin Δ))}
    (hS : ∀ s ∈ 𝒮, IsTri H P s) (hK : ∀ t ∈ 𝒦, IsTri H P t)
    (hE : ∀ u v, ¬(TE 𝒮 u v ∧ TE 𝒦 u v)) (hC : ∀ v c, ¬(TC 𝒮 v c ∧ TC 𝒦 v c))
    {s t : Finset (V ⊕ Fin Δ)} (hs : s ∈ 𝒮) (ht : t ∈ 𝒦) : (s ∩ t).card ≤ 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcon
  rw [mem_inter] at hx hy
  obtain ⟨a, b, c0, -, -, -, -, hsh⟩ := tri_struct (hS s hs)
  rcases x with u | c <;> rcases y with v | d
  · have huv : u ≠ v := fun h => hxy (by rw [h])
    exact hE u v ⟨⟨huv, s, hs, hx.1, hy.1⟩, ⟨huv, t, ht, hx.2, hy.2⟩⟩
  · exact hC u d ⟨⟨s, hs, hx.1, hy.1⟩, ⟨t, ht, hx.2, hy.2⟩⟩
  · exact hC v c ⟨⟨s, hs, hy.1, hx.1⟩, ⟨t, ht, hy.2, hx.2⟩⟩
  · rw [hsh] at hx hy
    simp at hx hy
    exact hxy (by rw [hx.1, hy.1])

lemma edgeDisj_union (H : SimpleGraph V) (P : V → Finset (Fin Δ))
    {𝒮 𝒦 : Finset (Finset (V ⊕ Fin Δ))}
    (hS : ∀ s ∈ 𝒮, IsTri H P s) (hK : ∀ t ∈ 𝒦, IsTri H P t)
    (hSd : EdgeDisj 𝒮) (hKd : EdgeDisj 𝒦)
    (hE : ∀ u v, ¬(TE 𝒮 u v ∧ TE 𝒦 u v)) (hC : ∀ v c, ¬(TC 𝒮 v c ∧ TC 𝒦 v c)) :
    EdgeDisj (𝒮 ∪ 𝒦) := by
  intro s hs t ht hst
  rcases mem_union.mp hs with hs | hs <;> rcases mem_union.mp ht with ht | ht
  · exact hSd s hs t ht hst
  · exact mixed_disj H P hS hK hE hC hs ht
  · rw [inter_comm]; exact mixed_disj H P hS hK hE hC ht hs
  · exact hKd s hs t ht hst

theorem glue (H : SimpleGraph V) (P : V → Finset (Fin Δ)) (bip : Bool) (side : V → Bool)
    (hbip : bip = true → ∀ u v, H.Adj u v → side u ≠ side v) (hΔ : 0 < Δ)
    (hBalG : Bal bip side H.Adj (fun v c => c ∈ P v))
    (De : V → V → Prop) (Dc : V → Fin Δ → Prop) (Re : V → V → Prop) (Rc : V → Fin Δ → Prop)
    (hDe : ∀ u v, De u v → De v u ∧ H.Adj u v) (hDc : ∀ v c, Dc v c → c ∈ P v)
    (hRe : ∀ u v, Re u v → Re v u ∧ H.Adj u v ∧ ¬ De u v)
    (hRc : ∀ v c, Rc v c → c ∈ P v ∧ ¬ Dc v c)
    (hBalR : Bal bip side Re Rc)
    (habs : ∀ (Je : V → V → Prop) (Jc : V → Fin Δ → Prop),
      (∀ u v, Je u v → Je v u ∧ De u v) → (∀ v c, Jc v c → Dc v c) → Bal bip side Je Jc →
      Dec (fun u v => Re u v ∨ Je u v) (fun v c => Rc v c ∨ Jc v c))
    (𝒮 𝒦 : Finset (Finset (V ⊕ Fin Δ)))
    (hS : ∀ s ∈ 𝒮, IsTri H P s) (hSd : EdgeDisj 𝒮) (hK : ∀ t ∈ 𝒦, IsTri H P t) (hKd : EdgeDisj 𝒦)
    (hSE : ∀ u v, TE 𝒮 u v → H.Adj u v ∧ ¬ De u v ∧ ¬ Re u v)
    (hSC : ∀ v c, TC 𝒮 v c → c ∈ P v ∧ ¬ Dc v c ∧ ¬ Rc v c)
    (hcovE : ∀ u v, H.Adj u v → ¬ De u v → ¬ Re u v → ¬ TE 𝒮 u v → TE 𝒦 u v)
    (hcovC : ∀ v c, c ∈ P v → ¬ Dc v c → ¬ Rc v c → ¬ TC 𝒮 v c → TC 𝒦 v c)
    (hKE : ∀ u v, TE 𝒦 u v → (H.Adj u v ∧ ¬ De u v ∧ ¬ Re u v ∧ ¬ TE 𝒮 u v) ∨ De u v)
    (hKC : ∀ v c, TC 𝒦 v c → (c ∈ P v ∧ ¬ Dc v c ∧ ¬ Rc v c ∧ ¬ TC 𝒮 v c) ∨ Dc v c) :
    Dec H.Adj (fun v c => c ∈ P v) := by
  classical
  -- disjointness of 𝒮 and 𝒦 edges
  have hE0 : ∀ u v, ¬(TE 𝒮 u v ∧ TE 𝒦 u v) := by
    rintro u v ⟨h1, h2⟩
    rcases hKE u v h2 with h | h
    · exact h.2.2.2 h1
    · exact (hSE u v h1).2.1 h
  have hC0 : ∀ v c, ¬(TC 𝒮 v c ∧ TC 𝒦 v c) := by
    rintro v c ⟨h1, h2⟩
    rcases hKC v c h2 with h | h
    · exact h.2.2.2 h1
    · exact (hSC v c h1).2.1 h
  have hUd : EdgeDisj (𝒮 ∪ 𝒦) := edgeDisj_union H P hS hK hSd hKd hE0 hC0
  have hUt : ∀ t ∈ 𝒮 ∪ 𝒦, IsTri H P t := by
    intro t ht; rcases mem_union.mp ht with h | h
    · exact hS t h
    · exact hK t h
  have hDecT := dec_of_tri H P hΔ hUt hUd
  have teU : ∀ u v, TE (𝒮 ∪ 𝒦) u v ↔ TE 𝒮 u v ∨ TE 𝒦 u v := by
    intro u v
    constructor
    · rintro ⟨hne, t, ht, h1, h2⟩
      rcases mem_union.mp ht with h | h
      · exact Or.inl ⟨hne, t, h, h1, h2⟩
      · exact Or.inr ⟨hne, t, h, h1, h2⟩
    · rintro (⟨hne, t, ht, h1, h2⟩ | ⟨hne, t, ht, h1, h2⟩)
      · exact ⟨hne, t, mem_union_left _ ht, h1, h2⟩
      · exact ⟨hne, t, mem_union_right _ ht, h1, h2⟩
  have tcU : ∀ v c, TC (𝒮 ∪ 𝒦) v c ↔ TC 𝒮 v c ∨ TC 𝒦 v c := by
    intro v c
    constructor
    · rintro ⟨t, ht, h1, h2⟩
      rcases mem_union.mp ht with h | h
      · exact Or.inl ⟨t, h, h1, h2⟩
      · exact Or.inr ⟨t, h, h1, h2⟩
    · rintro (⟨t, ht, h1, h2⟩ | ⟨t, ht, h1, h2⟩)
      · exact ⟨t, mem_union_left _ ht, h1, h2⟩
      · exact ⟨t, mem_union_right _ ht, h1, h2⟩
  -- the remaining part of D
  let JDe : V → V → Prop := fun u v => De u v ∧ ¬ TE 𝒦 u v
  let JDc : V → Fin Δ → Prop := fun v c => Dc v c ∧ ¬ TC 𝒦 v c
  have sJD : ∀ u v, JDe u v → JDe v u ∧ De u v := by
    intro u v h
    exact ⟨⟨(hDe u v h.1).1, fun h' => h.2 (te_symm h')⟩, h.1⟩
  -- balance of the remaining part
  have hBalT : Bal bip side (TE (𝒮 ∪ 𝒦)) (TC (𝒮 ∪ 𝒦)) := by
    apply dec_bal H hDecT _ hbip
    intro u v h
    refine ⟨te_symm h, ?_⟩
    rcases (teU u v).mp h with h | h
    · exact (hSE u v h).1
    · rcases hKE u v h with h | h
      · exact h.1
      · exact (hDe u v h).2
  have hBalJD : Bal bip side JDe JDc := by
    have e1 : H.Adj = fun u v => Re u v ∨ (fun u v => TE (𝒮 ∪ 𝒦) u v ∨ JDe u v) u v := by
      funext u v; apply propext
      constructor
      · intro h
        by_cases hr : Re u v
        · exact Or.inl hr
        right
        by_cases hd : De u v
        · by_cases hk : TE 𝒦 u v
          · left; exact (teU u v).mpr (Or.inr hk)
          · right; exact ⟨hd, hk⟩
        · by_cases hs : TE 𝒮 u v
          · left; exact (teU u v).mpr (Or.inl hs)
          · left; exact (teU u v).mpr (Or.inr (hcovE u v h hd hr hs))
      · rintro (h | h | h)
        · exact (hRe u v h).2.1
        · rcases (teU u v).mp h with h | h
          · exact (hSE u v h).1
          · rcases hKE u v h with h | h
            · exact h.1
            · exact (hDe u v h).2
        · exact (hDe u v h.1).2
    have e2 : (fun v c => c ∈ P v) = fun v c => Rc v c ∨ (fun v c => TC (𝒮 ∪ 𝒦) v c ∨ JDc v c) v c := by
      funext v c; apply propext
      constructor
      · intro h
        by_cases hr : Rc v c
        · exact Or.inl hr
        right
        by_cases hd : Dc v c
        · by_cases hk : TC 𝒦 v c
          · left; exact (tcU v c).mpr (Or.inr hk)
          · right; exact ⟨hd, hk⟩
        · by_cases hs : TC 𝒮 v c
          · left; exact (tcU v c).mpr (Or.inl hs)
          · left; exact (tcU v c).mpr (Or.inr (hcovC v c h hd hr hs))
      · rintro (h | h | h)
        · exact (hRc v c h).1
        · rcases (tcU v c).mp h with h | h
          · exact (hSC v c h).1
          · rcases hKC v c h with h | h
            · exact h.1
            · exact hDc _ _ h
        · exact hDc _ _ h.1
    rw [e1, e2] at hBalG
    have hTnR : ∀ u v, TE (𝒮 ∪ 𝒦) u v → ¬ Re u v := by
      intro u v h
      rcases (teU u v).mp h with h | h
      · exact (hSE u v h).2.2
      · rcases hKE u v h with h | h
        · exact h.2.2.1
        · exact fun hr => (hRe u v hr).2.2 h
    have hTnRc : ∀ v c, TC (𝒮 ∪ 𝒦) v c → ¬ Rc v c := by
      intro v c h
      rcases (tcU v c).mp h with h | h
      · exact (hSC v c h).2.2
      · rcases hKC v c h with h | h
        · exact h.2.2.1
        · exact fun hr => (hRc v c hr).2 h
    have hB1 := bal_sub hBalG hBalR
      (fun u v hh => by
        rcases hh.2 with h | h
        · exact hTnR u v h hh.1
        · exact (hRe u v hh.1).2.2 h.1)
      (fun v c hh => by
        rcases hh.2 with h | h
        · exact hTnRc v c h hh.1
        · exact (hRc v c hh.1).2 h.1)
    exact bal_sub hB1 hBalT
      (fun u v hh => by
        rcases (teU u v).mp hh.1 with h | h
        · exact (hSE u v h).2.1 hh.2.1
        · exact hh.2.2 h)
      (fun v c hh => by
        rcases (tcU v c).mp hh.1 with h | h
        · exact (hSC v c h).2.1 hh.2.1
        · exact hh.2.2 h)
  have hDecR := habs JDe JDc sJD (fun v c h => h.1) hBalJD
  -- combine
  have hfin := dec_union hDecR hDecT
    (fun u v h => by
      rcases h with h | h
      · exact Or.inl (hRe u v h).1
      · exact Or.inr (sJD u v h).1)
    (fun u v h => te_symm h)
    (fun u v hh => by
      rcases hh.1 with h | h
      · exact (by
          rcases (teU u v).mp hh.2 with h' | h'
          · exact (hSE u v h').2.2 h
          · rcases hKE u v h' with h'' | h''
            · exact h''.2.2.1 h
            · exact (hRe u v h).2.2 h'' : False)
      · rcases (teU u v).mp hh.2 with h' | h'
        · exact (hSE u v h').2.1 h.1
        · exact h.2 h')
    (fun v c hh => by
      rcases hh.1 with h | h
      · rcases (tcU v c).mp hh.2 with h' | h'
        · exact (hSC v c h').2.2 h
        · rcases hKC v c h' with h'' | h''
          · exact h''.2.2.1 h
          · exact (hRc v c h).2 h''
      · rcases (tcU v c).mp hh.2 with h' | h'
        · exact (hSC v c h').2.1 h.1
        · exact h.2 h')
  have e1 : (fun u v => (Re u v ∨ JDe u v) ∨ TE (𝒮 ∪ 𝒦) u v) = H.Adj := by
    funext u v; apply propext
    constructor
    · rintro ((h | h) | h)
      · exact (hRe u v h).2.1
      · exact (hDe u v h.1).2
      · rcases (teU u v).mp h with h | h
        · exact (hSE u v h).1
        · rcases hKE u v h with h | h
          · exact h.1
          · exact (hDe u v h).2
    · intro h
      by_cases hr : Re u v
      · exact Or.inl (Or.inl hr)
      by_cases hd : De u v
      · by_cases hk : TE 𝒦 u v
        · exact Or.inr ((teU u v).mpr (Or.inr hk))
        · exact Or.inl (Or.inr ⟨hd, hk⟩)
      · by_cases hs : TE 𝒮 u v
        · exact Or.inr ((teU u v).mpr (Or.inl hs))
        · exact Or.inr ((teU u v).mpr (Or.inr (hcovE u v h hd hr hs)))
  have e2 : (fun v c => (Rc v c ∨ JDc v c) ∨ TC (𝒮 ∪ 𝒦) v c) = fun v c => c ∈ P v := by
    funext v c; apply propext
    constructor
    · rintro ((h | h) | h)
      · exact (hRc v c h).1
      · exact hDc _ _ h.1
      · rcases (tcU v c).mp h with h | h
        · exact (hSC v c h).1
        · rcases hKC v c h with h | h
          · exact h.1
          · exact hDc _ _ h
    · intro h
      by_cases hr : Rc v c
      · exact Or.inl (Or.inl hr)
      by_cases hd : Dc v c
      · by_cases hk : TC 𝒦 v c
        · exact Or.inr ((tcU v c).mpr (Or.inr hk))
        · exact Or.inl (Or.inr ⟨hd, hk⟩)
      · by_cases hs : TC 𝒮 v c
        · exact Or.inr ((tcU v c).mpr (Or.inl hs))
        · exact Or.inr ((tcU v c).mpr (Or.inr (hcovC v c h hd hr hs)))
  rw [e1, e2] at hfin
  exact hfin

end Glue
end Pal

-- ===== A12 =====
open Finset

namespace Pal
end Pal

-- ===== A13 =====
open Finset

namespace Pal
end Pal

-- ===== M1 =====
open Finset
open OMA.R_wp_overfull_conjecture_R1_H1_R1_H1_R1_H4_R1

namespace Pal

end Pal

-- ===== A14 =====
open Finset

namespace Pal
end Pal

-- ===== A15 =====
open Finset

namespace Pal
end Pal

-- ===== M2 =====
open Finset
open OMA.R_wp_overfull_conjecture_R1_H1_R1_H1_R1_H4_R1

namespace Pal

lemma H0adj_iff {V : Type} (E0 : V → V → Prop) (hs : ∀ u v, E0 u v → E0 v u) (hirr : ∀ u, ¬ E0 u u) (u v : V) :
    (SimpleGraph.fromRel E0).Adj u v ↔ E0 u v := by
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact hs _ _ h
  · intro h
    exact ⟨fun e => hirr u (e ▸ h), Or.inl h⟩

lemma te_shape {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ} {𝒮 : Finset (Finset (V ⊕ Fin Δ))}
    {R : V → V → Prop} (hR : ∀ u v, R u v → R v u)
    (h : ∀ s ∈ 𝒮, ∃ a b c, R a b ∧ s = {Sum.inl a, Sum.inl b, Sum.inr c}) {u v : V}
    (hT : TE 𝒮 u v) : R u v := by
  obtain ⟨hne, t, ht, hu, hv⟩ := hT
  obtain ⟨a, b, c, hab, rfl⟩ := h t ht
  simp only [mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact absurd rfl hne
  · exact hab
  · exact hR _ _ hab
  · exact absurd rfl hne

lemma tc_shape {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ} {𝒮 : Finset (Finset (V ⊕ Fin Δ))}
    {C : V → Fin Δ → Prop}
    (h : ∀ s ∈ 𝒮, ∃ a b c, C a c ∧ C b c ∧ s = {Sum.inl a, Sum.inl b, Sum.inr c}) {v : V} {c : Fin Δ}
    (hT : TC 𝒮 v c) : C v c := by
  obtain ⟨t, ht, hv, hc⟩ := hT
  obtain ⟨a, b, c', ha, hb, rfl⟩ := h t ht
  simp only [mem_insert, mem_singleton, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false, false_or] at hv hc
  subst hc
  rcases hv with rfl | rfl
  · exact ha
  · exact hb

end Pal

-- ===== The cut assembly =====
open Finset

namespace Pal

end Pal

open Finset
namespace Pal
section CutLem
open Cut
variable {V : Type} [Fintype V]
open scoped Classical

lemma eC_comm (H : SimpleGraph V) (X Y : Finset (V × Bool)) : eC H X Y = eC H Y X := by
  classical
  unfold eC
  refine Finset.card_bij (fun pq _ => pq.swap) ?_ ?_ ?_
  · intro pq h
    rw [mem_filter, mem_product] at h ⊢
    unfold CovAdj at h ⊢
    exact ⟨⟨h.1.2, h.1.1⟩, h.2.1.symm, fun e => h.2.2 e.symm⟩
  · intro a _ b _ h; simpa using h
  · intro pq h
    refine ⟨pq.swap, ?_, by simp⟩
    rw [mem_filter, mem_product] at h ⊢
    unfold CovAdj at h ⊢
    exact ⟨⟨h.1.2, h.1.1⟩, h.2.1.symm, fun e => h.2.2 e.symm⟩

lemma eC_eq_sum (H : SimpleGraph V) (X Y : Finset (V × Bool)) :
    eC H X Y = ∑ p ∈ X, (Y.filter fun q => CovAdj H p q).card := by
  classical
  unfold eC
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.card_filter]

lemma covDeg (H : SimpleGraph V) [DecidableRel H.Adj] (bip : Bool) (side : V → Bool)
    (hbip : bip = true → ∀ u v, H.Adj u v → side u ≠ side v) (p : V × Bool) (hp : p ∈ CovW bip side) :
    H.degree p.1 ≤ ((CovW bip side).filter fun q => CovAdj H p q).card := by
  classical
  rw [T2.degree_eq_card]
  refine Finset.card_le_card_of_injOn (fun w => (w, !p.2)) ?_ ?_
  · intro w hw
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hw
    rw [mem_coe, mem_filter]
    unfold CovW at hp ⊢
    rw [mem_filter] at hp ⊢
    unfold CovAdj
    simp only [mem_univ, true_and] at hp ⊢
    refine ⟨fun hb => ?_, hw, by cases p.2 <;> simp⟩
    have := hbip hb _ _ hw
    rw [hp hb]
    revert this; cases side w <;> cases side p.1 <;> simp
  · intro a _ b _ h; simpa using h

lemma small_shore (H : SimpleGraph V) [DecidableRel H.Adj] (bip : Bool) (side : V → Bool)
    (hbip : bip = true → ∀ u v, H.Adj u v → side u ≠ side v) (d : ℝ)
    (hd : ∀ v, d ≤ H.degree v) (X : Finset (V × Bool)) (hX : X ⊆ CovW bip side) :
    (X.card : ℝ) * (d - X.card) ≤ eC H X (CovW bip side \ X) := by
  classical
  rw [eC_eq_sum]
  push_cast
  have key : ∀ p ∈ X, d - X.card ≤ (((CovW bip side \ X).filter fun q => CovAdj H p q).card : ℝ) := by
    intro p hp
    have h1 := covDeg H bip side hbip p (hX hp)
    have h2 : ((CovW bip side).filter fun q => CovAdj H p q) ⊆
        ((CovW bip side \ X).filter fun q => CovAdj H p q) ∪ X := by
      intro q hq
      simp only [mem_filter, mem_union, mem_sdiff] at hq ⊢
      by_cases h : q ∈ X
      · exact Or.inr h
      · exact Or.inl ⟨⟨hq.1, h⟩, hq.2⟩
    have h3 := (card_le_card h2).trans (card_union_le _ _)
    have h4 : (H.degree p.1 : ℝ) ≤ (((CovW bip side \ X).filter fun q => CovAdj H p q).card : ℝ) + X.card := by
      exact_mod_cast h1.trans h3
    have := hd p.1
    linarith
  calc (X.card : ℝ) * (d - X.card) = ∑ _p ∈ X, (d - X.card) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum key

end CutLem
end Pal

open Finset
namespace Pal
end Pal

-- ===== The asymmetric palette theorem =====
open Finset
namespace Pal
section AsymMain
open Cut

lemma bal_of_hyps2 {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ} (H : SimpleGraph V)
    [DecidableRel H.Adj] (P : V → Finset (Fin Δ)) (bip : Bool) (side : V → Bool) (r : ℝ)
    (hdeg : ∀ v, (P v).card = H.degree v)
    (hcol : ∀ c, if bip then {v | side v ∧ c ∈ P v}.ncard = {v | side v = false ∧ c ∈ P v}.ncard ∧
        ({v | side v ∧ c ∉ P v}.ncard : ℝ) ≤ r ∧
        ({v | side v = false ∧ c ∉ P v}.ncard : ℝ) ≤ r
      else Even {v | c ∈ P v}.ncard ∧ ({v | c ∉ P v}.ncard : ℝ) ≤ r) :
    Bal bip side H.Adj (fun v c => c ∈ P v) ∧
    (∀ c, (({v | (bip → side v) ∧ c ∉ P v}.ncard : ℕ) : ℝ) ≤ r ∧
      (({v | (bip → side v = false) ∧ c ∉ P v}.ncard : ℕ) : ℝ) ≤ r) := by
  by_cases hb : bip = true
  · subst hb
    refine ⟨⟨fun v => ?_, fun c => ?_⟩, fun c => ?_⟩
    · show {w | H.Adj v w}.ncard = {c | c ∈ P v}.ncard
      rw [T2.ncard_filter, ← T2.degree_eq_card, ← hdeg v, T2.ncard_mem]
    · have := (hcol c).1; simpa using this
    · have h2 := hcol c
      simp only [if_true] at h2
      refine ⟨?_, ?_⟩
      · simpa using h2.2.1
      · simpa using h2.2.2
  · have hb' : bip = false := by simpa using hb
    subst hb'
    refine ⟨⟨fun v => ?_, fun c => ?_⟩, fun c => ?_⟩
    · show {w | H.Adj v w}.ncard = {c | c ∈ P v}.ncard
      rw [T2.ncard_filter, ← T2.degree_eq_card, ← hdeg v, T2.ncard_mem]
    · have := (hcol c).1; simpa using this
    · have h2 := hcol c
      simp only [Bool.false_eq_true, if_false] at h2
      refine ⟨?_, ?_⟩ <;> simpa using h2.2

end AsymMain
end Pal

namespace OMA.R_wp_overfull_conjecture_R1_H1_R1_H1_R1_H4_R1
end OMA.R_wp_overfull_conjecture_R1_H1_R1_H1_R1_H4_R1

end OverfullExplicit.Palette.Bridges
