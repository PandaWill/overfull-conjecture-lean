import OverfullExplicit.Palette.T4
import OverfullExplicit.Palette.Walks

/-!
# Absorber chain, part 3: the palette setting (D10), T5 and T6
-/

namespace OverfullExplicit.Palette

open Finset
open scoped Classical

noncomputable section
namespace T8

/-! ## 5. The palette setting (D10) and T5 -/
section Setting

/-- The data of T0: graph `H`, `Δ` colours, palettes `P`; ordinary (`bip = false`) or bipartite
with sides given by `side` (`A = {side = true}`, `B = {side = false}`). -/
structure Setting (V : Type) where
  H : SimpleGraph V
  Δ : ℕ
  P : V → Finset (Fin Δ)
  bip : Bool
  side : V → Bool
  bip_adj : bip = true → ∀ u v, H.Adj u v → side u ≠ side v

variable {V : Type} [Fintype V]

namespace Setting
variable (S : Setting V)

/-- subgraph of `G⁺`: original edges `E` (symmetric, inside `H`) and colour edges `C` (inside `P`) -/
def Sub (E : V → V → Prop) (C : V → Fin S.Δ → Prop) : Prop :=
  (∀ u v, E u v → S.H.Adj u v ∧ E v u) ∧ ∀ v c, C v c → c ∈ S.P v

/-- balanced (D10) -/
def Bal (E : V → V → Prop) (C : V → Fin S.Δ → Prop) : Prop :=
  (∀ v, (#(univ.filter fun w => E v w) : ℕ) = #(univ.filter fun c => C v c)) ∧
  ∀ c, if S.bip = true then
      #(univ.filter fun v => S.side v = true ∧ C v c) = #(univ.filter fun v => S.side v = false ∧ C v c)
    else Even (#(univ.filter fun v => C v c))

/-- decomposition into allowed triangles, equivalently a proper colouring of `E` whose colour set at
each vertex is exactly the colour-edge set `C` -/
def Dec (E : V → V → Prop) (C : V → Fin S.Δ → Prop) : Prop :=
  ∃ f : V → V → Fin S.Δ, (∀ u v, E u v → f u v = f v u) ∧
    (∀ u v w, E u v → E u w → f u v = f u w → v = w) ∧
    ∀ v c, C v c ↔ ∃ w, E v w ∧ f v w = c

/-- degree: original plus colour degree at vertices, degree at colour vertices -/
def Dg (E : V → V → Prop) (C : V → Fin S.Δ → Prop) (r : ℝ) : Prop :=
  (∀ v, (#(univ.filter fun w => E v w) + #(univ.filter fun c => C v c) : ℝ) ≤ r) ∧
  ∀ c, (#(univ.filter fun v => C v c) : ℝ) ≤ r

end Setting

/-! ### The formal 3-class digraph -/

/-- formal vertices: `(v, false)` is `v_A`, `(v, true)` is `v_B`, `inr c` is a colour vertex -/
abbrev FV (V : Type) (Δ : ℕ) := (V × Bool) ⊕ Fin Δ

namespace Setting
variable (S : Setting V)

def inA (v : V) : Prop := S.bip = false ∨ S.side v = true
def inB (v : V) : Prop := S.bip = false ∨ S.side v = false

/-- allowed formal arcs: `u_A -> v_B` (edge of `H`), `v_B -> c` and `c -> v_A` (`c ∈ P v`) -/
def Arc : FV V S.Δ × FV V S.Δ → Prop
  | (.inl (u, false), .inl (v, true)) => S.H.Adj u v ∧ S.inA u ∧ S.inB v
  | (.inl (v, true), .inr c) => c ∈ S.P v ∧ S.inB v
  | (.inr c, .inl (v, false)) => c ∈ S.P v ∧ S.inA v
  | _ => False

/-- alternatives of the original edge `uv` -/
def altsE (u v : V) : Finset (FV V S.Δ × FV V S.Δ) :=
  ({(.inl (u, false), .inl (v, true)), (.inl (v, false), .inl (u, true))} :
    Finset (FV V S.Δ × FV V S.Δ)).filter S.Arc
/-- alternatives of the colour edge `vc` -/
def altsC (v : V) (c : Fin S.Δ) : Finset (FV V S.Δ × FV V S.Δ) :=
  ({(.inl (v, true), .inr c), (.inr c, .inl (v, false))} :
    Finset (FV V S.Δ × FV V S.Δ)).filter S.Arc

/-- the edge of `G⁺` underlying a formal arc -/
def base : FV V S.Δ × FV V S.Δ → Option (Sym2 V ⊕ (V × Fin S.Δ))
  | (.inl (u, false), .inl (v, true)) => some (.inl s(u, v))
  | (.inl (v, true), .inr c) => some (.inr (v, c))
  | (.inr c, .inl (v, false)) => some (.inr (v, c))
  | _ => none

/-- formal arcs lying over a subgraph `(E, C)` of `G⁺` (both alternatives of each edge) -/
def lift (E : V → V → Prop) (C : V → Fin S.Δ → Prop) : FV V S.Δ × FV V S.Δ → Prop
  | (.inl (u, false), .inl (v, true)) => S.Arc (.inl (u, false), .inl (v, true)) ∧ E u v
  | (.inl (v, true), .inr c) => S.Arc (.inl (v, true), .inr c) ∧ C v c
  | (.inr c, .inl (v, false)) => S.Arc (.inr c, .inl (v, false)) ∧ C v c
  | _ => False

/-- curried form of `lift`, the digraph `D` handed to T4 -/
def lift2 (E : V → V → Prop) (C : V → Fin S.Δ → Prop) (x y : FV V S.Δ) : Prop := S.lift E C (x, y)

/-- a set of formal arcs is balanced: in-degree equals out-degree at every formal vertex -/
def FBal (A : Finset (FV V S.Δ × FV V S.Δ)) : Prop :=
  ∀ x, #(A.filter fun a => a.1 = x) = #(A.filter fun a => a.2 = x)

end Setting

section Choice
variable {V : Type} [Fintype V] (S : Setting V)

lemma sumL1 (Q : V → V → Prop) (v : V) :
    ∑ u, ∑ w, (if u = v then (if Q u w then 1 else 0) else 0) = #(univ.filter fun w => Q v w) := by
  rw [Finset.sum_eq_single v (fun u _ hu => by simp [hu]) (by simp), card_filter]; simp

lemma sumL2 (Q : V → V → Prop) (v : V) :
    ∑ u, ∑ w, (if w = v then (if Q u w then 1 else 0) else 0) = #(univ.filter fun u => Q u v) := by
  rw [sum_comm, Finset.sum_eq_single v (fun u _ hu => by simp [hu]) (by simp), card_filter]; simp

lemma sumL3 {Δ : ℕ} (Q : V → Fin Δ → Prop) (v : V) :
    ∑ u, ∑ c, (if u = v then (if Q u c then 1 else 0) else 0) = #(univ.filter fun c => Q v c) := by
  rw [Finset.sum_eq_single v (fun u _ hu => by simp [hu]) (by simp), card_filter]; simp

lemma sumL4 {Δ : ℕ} (Q : V → Fin Δ → Prop) (c : Fin Δ) :
    ∑ u, ∑ c', (if c' = c then (if Q u c' then 1 else 0) else 0) = #(univ.filter fun u => Q u c) := by
  rw [sum_comm, Finset.sum_eq_single c (fun u _ hu => by simp [hu]) (by simp), card_filter]; simp

/-- the colour arc chosen at `(v, c)` -/
def arcC (v : V) (c : Fin S.Δ) (b : Bool) : FV V S.Δ × FV V S.Δ :=
  if b then (Sum.inl (v, true), Sum.inr c) else (Sum.inr c, Sum.inl (v, false))

/-- the arcs of a choice -/
def chosen (E : V → V → Prop) (C : V → Fin S.Δ → Prop) (o : V → V → Bool) (cc : V → Fin S.Δ → Bool) :
    Finset (FV V S.Δ × FV V S.Δ) :=
  ((univ.filter fun p : V × V => E p.1 p.2 ∧ o p.1 p.2 = true).image
      fun p => ((Sum.inl (p.1, false), Sum.inl (p.2, true)) : FV V S.Δ × FV V S.Δ)) ∪
  ((univ.filter fun p : V × Fin S.Δ => C p.1 p.2).image
      fun p => arcC S p.1 p.2 (cc p.1 p.2))

lemma card_chosen (E : V → V → Prop) (C : V → Fin S.Δ → Prop) (o : V → V → Bool)
    (cc : V → Fin S.Δ → Bool) (q : FV V S.Δ × FV V S.Δ → Prop) [DecidablePred q] :
    #((chosen S E C o cc).filter q) =
      ∑ u, ∑ w, (if E u w ∧ o u w = true then
        (if q (Sum.inl (u, false), Sum.inl (w, true)) then 1 else 0) else 0) +
      ∑ v, ∑ c, (if C v c then (if q (arcC S v c (cc v c)) then 1 else 0) else 0) := by
  unfold chosen
  rw [filter_union, card_union_of_disjoint]
  · rw [filter_image, filter_image, card_image_of_injective, card_image_of_injective]
    · rw [card_filter, card_filter]
      simp only [sum_filter, Fintype.sum_prod_type]
    · intro p q h
      cases hp : cc p.1 p.2 <;> cases hq : cc q.1 q.2 <;> simp [arcC, hp, hq, Prod.ext_iff] at h <;>
        exact Prod.ext (by tauto) (by tauto)
    · intro p q h
      simp [Prod.ext_iff] at h
      exact Prod.ext (by tauto) (by tauto)
  · rw [disjoint_left]
    intro a h1 h2
    simp only [mem_filter, mem_image, mem_univ, true_and] at h1 h2
    obtain ⟨⟨p, _, rfl⟩, _⟩ := h1
    obtain ⟨⟨p', _, h⟩, _⟩ := h2
    cases hq : cc p'.1 p'.2 <;> simp [arcC, hq] at h

variable (E : V → V → Prop) (C : V → Fin S.Δ → Prop) (o : V → V → Bool) (cc : V → Fin S.Δ → Bool)

lemma out_vA (v : V) :
    #((chosen S E C o cc).filter fun a => a.1 = Sum.inl (v, false)) =
      #(univ.filter fun w => E v w ∧ o v w = true) := by
  rw [card_chosen]
  have h1 : (∑ u, ∑ w, (if E u w ∧ o u w = true then
      (if ((Sum.inl (u, false), Sum.inl (w, true)) : FV V S.Δ × FV V S.Δ).1 = Sum.inl (v, false)
        then 1 else 0) else 0)) =
      ∑ u, ∑ w, (if u = v then (if E u w ∧ o u w = true then 1 else 0) else 0) := by
    refine sum_congr rfl fun u _ => sum_congr rfl fun w _ => ?_
    by_cases hu : u = v <;> simp [hu]
  have h2 : (∑ u, ∑ c, (if C u c then
      (if (arcC S u c (cc u c)).1 = Sum.inl (v, false) then 1 else 0) else 0)) = 0 := by
    refine sum_eq_zero fun u _ => sum_eq_zero fun c _ => ?_
    cases cc u c <;> simp [arcC]
  rw [h1, h2, add_zero]
  convert sumL1 (fun u w => E u w ∧ o u w = true) v

lemma in_vA (v : V) :
    #((chosen S E C o cc).filter fun a => a.2 = Sum.inl (v, false)) = #(univ.filter fun c => C v c ∧ cc v c = false) := by
  rw [card_chosen]
  have h1 : (∑ u, ∑ w, (if E u w ∧ o u w = true then
      (if (((Sum.inl (u, false), Sum.inl (w, true)) : FV V S.Δ × FV V S.Δ) |> fun a => a.2 = Sum.inl (v, false)) then 1 else 0) else 0)) = 0 := by
    refine sum_eq_zero fun u _ => sum_eq_zero fun w _ => ?_
    simp
  have h2 : (∑ u, ∑ c, (if C u c then
      (if ((arcC S u c (cc u c)) |> fun a => a.2 = Sum.inl (v, false)) then 1 else 0) else 0)) =
      ∑ u, ∑ c, (if u = v then (if C u c ∧ cc u c = false then 1 else 0) else 0) := by
    refine sum_congr rfl fun u _ => sum_congr rfl fun c _ => ?_
    by_cases hu : u = v <;> cases hcc : cc u c <;> simp [arcC, hu, hcc]
  rw [h1, h2, zero_add]
  convert sumL3 (fun u c => C u c ∧ cc u c = false) v

lemma in_vB (v : V) :
    #((chosen S E C o cc).filter fun a => a.2 = Sum.inl (v, true)) = #(univ.filter fun u => E u v ∧ o u v = true) := by
  rw [card_chosen]
  have h1 : (∑ u, ∑ w, (if E u w ∧ o u w = true then
      (if (((Sum.inl (u, false), Sum.inl (w, true)) : FV V S.Δ × FV V S.Δ) |> fun a => a.2 = Sum.inl (v, true)) then 1 else 0) else 0)) =
      ∑ u, ∑ w, (if w = v then (if E u w ∧ o u w = true then 1 else 0) else 0) := by
    refine sum_congr rfl fun u _ => sum_congr rfl fun w _ => ?_
    by_cases hu : w = v <;> simp [hu]
  have h2 : (∑ u, ∑ c, (if C u c then
      (if ((arcC S u c (cc u c)) |> fun a => a.2 = Sum.inl (v, true)) then 1 else 0) else 0)) = 0 := by
    refine sum_eq_zero fun u _ => sum_eq_zero fun c _ => ?_
    cases cc u c <;> simp [arcC]
  rw [h1, h2, add_zero]
  convert sumL2 (fun u w => E u w ∧ o u w = true) v

lemma out_vB (v : V) :
    #((chosen S E C o cc).filter fun a => a.1 = Sum.inl (v, true)) = #(univ.filter fun c => C v c ∧ cc v c = true) := by
  rw [card_chosen]
  have h1 : (∑ u, ∑ w, (if E u w ∧ o u w = true then
      (if (((Sum.inl (u, false), Sum.inl (w, true)) : FV V S.Δ × FV V S.Δ) |> fun a => a.1 = Sum.inl (v, true)) then 1 else 0) else 0)) = 0 := by
    refine sum_eq_zero fun u _ => sum_eq_zero fun w _ => ?_
    simp
  have h2 : (∑ u, ∑ c, (if C u c then
      (if ((arcC S u c (cc u c)) |> fun a => a.1 = Sum.inl (v, true)) then 1 else 0) else 0)) =
      ∑ u, ∑ c, (if u = v then (if C u c ∧ cc u c = true then 1 else 0) else 0) := by
    refine sum_congr rfl fun u _ => sum_congr rfl fun c _ => ?_
    by_cases hu : u = v <;> cases hcc : cc u c <;> simp [arcC, hu, hcc]
  rw [h1, h2, zero_add]
  convert sumL3 (fun u c => C u c ∧ cc u c = true) v

lemma in_c (k : Fin S.Δ) :
    #((chosen S E C o cc).filter fun a => a.2 = Sum.inr k) = #(univ.filter fun u => C u k ∧ cc u k = true) := by
  rw [card_chosen]
  have h1 : (∑ u, ∑ w, (if E u w ∧ o u w = true then
      (if (((Sum.inl (u, false), Sum.inl (w, true)) : FV V S.Δ × FV V S.Δ) |> fun a => a.2 = Sum.inr k) then 1 else 0) else 0)) = 0 := by
    refine sum_eq_zero fun u _ => sum_eq_zero fun w _ => ?_
    simp
  have h2 : (∑ u, ∑ c, (if C u c then
      (if ((arcC S u c (cc u c)) |> fun a => a.2 = Sum.inr k) then 1 else 0) else 0)) =
      ∑ u, ∑ c, (if c = k then (if C u c ∧ cc u c = true then 1 else 0) else 0) := by
    refine sum_congr rfl fun u _ => sum_congr rfl fun c _ => ?_
    by_cases hu : c = k <;> cases hcc : cc u c <;> simp [arcC, hu, hcc]
  rw [h1, h2, zero_add]
  convert sumL4 (fun u c => C u c ∧ cc u c = true) k

lemma out_c (k : Fin S.Δ) :
    #((chosen S E C o cc).filter fun a => a.1 = Sum.inr k) = #(univ.filter fun u => C u k ∧ cc u k = false) := by
  rw [card_chosen]
  have h1 : (∑ u, ∑ w, (if E u w ∧ o u w = true then
      (if (((Sum.inl (u, false), Sum.inl (w, true)) : FV V S.Δ × FV V S.Δ) |> fun a => a.1 = Sum.inr k) then 1 else 0) else 0)) = 0 := by
    refine sum_eq_zero fun u _ => sum_eq_zero fun w _ => ?_
    simp
  have h2 : (∑ u, ∑ c, (if C u c then
      (if ((arcC S u c (cc u c)) |> fun a => a.1 = Sum.inr k) then 1 else 0) else 0)) =
      ∑ u, ∑ c, (if c = k then (if C u c ∧ cc u c = false then 1 else 0) else 0) := by
    refine sum_congr rfl fun u _ => sum_congr rfl fun c _ => ?_
    by_cases hu : c = k <;> cases hcc : cc u c <;> simp [arcC, hu, hcc]
  rw [h1, h2, zero_add]
  convert sumL4 (fun u c => C u c ∧ cc u c = false) k

lemma mem_chosen (a : FV V S.Δ × FV V S.Δ) :
    a ∈ chosen S E C o cc ↔
      (∃ u w, E u w ∧ o u w = true ∧ a = (Sum.inl (u, false), Sum.inl (w, true))) ∨
      (∃ v c, C v c ∧ a = arcC S v c (cc v c)) := by
  unfold chosen
  simp only [mem_union, mem_image, mem_filter, mem_univ, true_and, Prod.exists]
  constructor
  · rintro (⟨u, w, h, rfl⟩ | ⟨v, c, h, rfl⟩)
    · exact Or.inl ⟨u, w, h.1, h.2, rfl⟩
    · exact Or.inr ⟨v, c, h, rfl⟩
  · rintro (⟨u, w, h1, h2, rfl⟩ | ⟨v, c, h, rfl⟩)
    · exact Or.inl ⟨u, w, ⟨h1, h2⟩, rfl⟩
    · exact Or.inr ⟨v, c, h, rfl⟩

lemma mem_chosen_orig (u w : V) :
    (Sum.inl (u, false), Sum.inl (w, true)) ∈ chosen S E C o cc ↔ E u w ∧ o u w = true := by
  rw [mem_chosen]
  constructor
  · rintro (⟨u', w', hE, ho, h⟩ | ⟨v, c, hc, h⟩)
    · simp only [Prod.mk.injEq, Sum.inl.injEq, and_true] at h
      obtain ⟨⟨rfl, -⟩, ⟨rfl, -⟩⟩ := h
      exact ⟨hE, ho⟩
    · cases hcc : cc v c <;> simp [arcC, hcc] at h
  · rintro ⟨hE, ho⟩
    exact Or.inl ⟨u, w, hE, ho, rfl⟩

lemma mem_chosen_col (v : V) (c : Fin S.Δ) (b : Bool) :
    arcC S v c b ∈ chosen S E C o cc ↔ C v c ∧ cc v c = b := by
  rw [mem_chosen]
  constructor
  · rintro (⟨u', w', hE, ho, h⟩ | ⟨v', c', hc, h⟩)
    · cases b <;> simp [arcC] at h
    · cases hb : b <;> cases hb' : cc v' c' <;> simp [arcC, hb, hb', Prod.ext_iff] at h <;>
        (obtain ⟨rfl, rfl⟩ := h; exact ⟨hc, hb'⟩)
  · rintro ⟨hc, hb⟩
    exact Or.inr ⟨v, c, hc, by rw [hb]⟩

/-- T5 from a choice of orientations -/
theorem lift_of_choice (hS : S.Sub E C)
    (h1 : ∀ u v, E u v → o u v = !o v u)
    (h2 : ∀ v, #(univ.filter fun w => E v w ∧ o v w = true) =
      #(univ.filter fun c => C v c ∧ cc v c = false))
    (h3 : ∀ v, #(univ.filter fun w => E v w ∧ o v w = false) =
      #(univ.filter fun c => C v c ∧ cc v c = true))
    (h4 : ∀ c, #(univ.filter fun v => C v c ∧ cc v c = true) =
      #(univ.filter fun v => C v c ∧ cc v c = false))
    (hA : ∀ u v, E u v → o u v = true → S.inA u ∧ S.inB v)
    (hB : ∀ v c, C v c → (cc v c = true → S.inB v) ∧ (cc v c = false → S.inA v)) :
    ∃ A : Finset (FV V S.Δ × FV V S.Δ), S.FBal A ∧ (∀ a ∈ A, S.lift E C a) ∧
      (∀ u v, E u v → #(S.altsE u v ∩ A) = 1) ∧
      (∀ v c, C v c → #(S.altsC v c ∩ A) = 1) := by
  have hlift : ∀ a ∈ chosen S E C o cc, S.lift E C a := by
    intro a ha
    rw [mem_chosen] at ha
    rcases ha with ⟨u, w, hE, ho, rfl⟩ | ⟨v, c, hc, rfl⟩
    · obtain ⟨hu, hw⟩ := hA u w hE ho
      exact ⟨⟨(hS.1 u w hE).1, hu, hw⟩, hE⟩
    · cases hcc : cc v c
      · have := (hB v c hc).2 hcc
        simp only [arcC, hcc, Bool.false_eq_true, if_false, Setting.lift]
        exact ⟨⟨hS.2 v c hc, this⟩, hc⟩
      · have := (hB v c hc).1 hcc
        simp only [arcC, hcc, if_true, Setting.lift]
        exact ⟨⟨hS.2 v c hc, this⟩, hc⟩
  have hArc : ∀ a ∈ chosen S E C o cc, S.Arc a := by
    intro a ha
    rw [mem_chosen] at ha
    rcases ha with ⟨u, w, hE, ho, rfl⟩ | ⟨v, c, hc, rfl⟩
    · obtain ⟨hu, hw⟩ := hA u w hE ho
      exact ⟨(hS.1 u w hE).1, hu, hw⟩
    · cases hcc : cc v c
      · have := (hB v c hc).2 hcc
        simp only [arcC, hcc, Bool.false_eq_true, if_false]
        exact ⟨hS.2 v c hc, this⟩
      · have := (hB v c hc).1 hcc
        simp only [arcC, hcc, if_true]
        exact ⟨hS.2 v c hc, this⟩
  refine ⟨chosen S E C o cc, ?_, hlift, ?_, ?_⟩
  · rintro (⟨v, _ | _⟩ | c)
    · convert (out_vA S E C o cc v).trans ((h2 v).trans (in_vA S E C o cc v).symm) using 2
    · have e : #(univ.filter fun w => E v w ∧ o v w = false) =
          #(univ.filter fun u => E u v ∧ o u v = true) := by
        congr 1
        ext u
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨hE, ho⟩
          refine ⟨(hS.1 _ _ hE).2, ?_⟩
          have := h1 u v ((hS.1 _ _ hE).2)
          rw [ho] at this; simpa using this
        · rintro ⟨hE, ho⟩
          refine ⟨(hS.1 _ _ hE).2, ?_⟩
          have := h1 v u ((hS.1 _ _ hE).2)
          rw [ho] at this; simpa using this
      convert (out_vB S E C o cc v).trans ((h3 v).symm.trans (e.trans (in_vB S E C o cc v).symm)) using 2
    · convert (out_c S E C o cc c).trans ((h4 c).symm.trans (in_c S E C o cc c).symm) using 2
  · intro u v hE
    rw [card_eq_one]
    cases hov : o u v
    · have hvu : o v u = true := by
        have := h1 v u (hS.1 _ _ hE).2; rw [hov] at this; simpa using this
      refine ⟨(Sum.inl (v, false), Sum.inl (u, true)), ?_⟩
      ext a
      simp only [Setting.altsE, mem_inter, mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨⟨(rfl | rfl), _⟩, ha⟩
        · rw [mem_chosen_orig] at ha; simp [hov] at ha
        · rfl
      · rintro rfl
        have hc2 : ((Sum.inl (v, false), Sum.inl (u, true)) : FV V S.Δ × FV V S.Δ) ∈
            chosen S E C o cc := (mem_chosen_orig S E C o cc v u).2 ⟨(hS.1 _ _ hE).2, hvu⟩
        exact ⟨⟨Or.inr rfl, hArc _ hc2⟩, hc2⟩
    · refine ⟨(Sum.inl (u, false), Sum.inl (v, true)), ?_⟩
      ext a
      simp only [Setting.altsE, mem_inter, mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨⟨(rfl | rfl), _⟩, ha⟩
        · rfl
        · rw [mem_chosen_orig] at ha
          have := h1 v u (hS.1 _ _ hE).2
          rw [hov] at this
          simp [ha.2] at this
      · rintro rfl
        have hc1 : ((Sum.inl (u, false), Sum.inl (v, true)) : FV V S.Δ × FV V S.Δ) ∈
            chosen S E C o cc := (mem_chosen_orig S E C o cc u v).2 ⟨hE, hov⟩
        exact ⟨⟨Or.inl rfl, hArc _ hc1⟩, hc1⟩
  · intro v c hc
    rw [card_eq_one]
    refine ⟨arcC S v c (cc v c), ?_⟩
    ext a
    simp only [Setting.altsC, mem_inter, mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨(rfl | rfl), _⟩, ha⟩
      · have : arcC S v c true ∈ chosen S E C o cc := by simpa [arcC] using ha
        rw [mem_chosen_col] at this
        rw [this.2]; simp [arcC]
      · have : arcC S v c false ∈ chosen S E C o cc := by simpa [arcC] using ha
        rw [mem_chosen_col] at this
        rw [this.2]; simp [arcC]
    · rintro rfl
      have hm : arcC S v c (cc v c) ∈ chosen S E C o cc := (mem_chosen_col S E C o cc v c _).2 ⟨hc, rfl⟩
      refine ⟨⟨?_, hArc _ hm⟩, hm⟩
      cases cc v c <;> simp [arcC]

end Choice

lemma port_data {V : Type} [Fintype V] {Δ : ℕ} (E : V → V → Prop) (C : V → Fin Δ → Prop)
    (h : ∀ v, #(univ.filter fun w => E v w) = #(univ.filter fun c => C v c)) :
    ∃ ρ : V → Fin Δ → V, (∀ v c, C v c → E v (ρ v c)) ∧
      ∀ v w, E v w → ∃! c, C v c ∧ ρ v c = w := by
  have hσ : ∀ v, ∃ σ : {w // E v w} ≃ {c // C v c}, True := fun v =>
    ⟨Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact h v), trivial⟩
  choose σ _ using hσ
  refine ⟨fun v c => if hc : C v c then ((σ v).symm ⟨c, hc⟩).1 else v, ?_, ?_⟩
  · intro v c hc
    simp only [hc, dif_pos]
    exact ((σ v).symm ⟨c, hc⟩).2
  · intro v w hw
    refine ⟨((σ v) ⟨w, hw⟩).1, ⟨((σ v) ⟨w, hw⟩).2, ?_⟩, ?_⟩
    · simp [((σ v) ⟨w, hw⟩).2]
    · rintro c ⟨hc, hρ⟩
      simp only [hc, dif_pos] at hρ
      have : (σ v).symm ⟨c, hc⟩ = ⟨w, hw⟩ := Subtype.ext hρ
      have := congrArg (σ v) this
      simp at this
      exact congrArg Subtype.val this

/-- T5 (formal lift). -/
theorem t5_lift (S : Setting V) (E : V → V → Prop) (C : V → Fin S.Δ → Prop)
    (hS : S.Sub E C) (hB : S.Bal E C) :
    ∃ A : Finset (FV V S.Δ × FV V S.Δ), S.FBal A ∧
      (∀ a ∈ A, S.lift E C a) ∧
      (∀ u v, E u v → #(S.altsE u v ∩ A) = 1) ∧
      (∀ v c, C v c → #(S.altsC v c ∩ A) = 1) := by
  by_cases hb : S.bip = true
  · have hadj : ∀ u v, E u v → S.side u ≠ S.side v := fun u v h =>
      S.bip_adj hb u v (hS.1 u v h).1
    have hB2 := hB.2
    simp only [hb, if_true] at hB2
    refine lift_of_choice S E C (fun u v => decide (S.side u = true))
      (fun v c => decide (S.side v = false)) hS ?_ ?_ ?_ ?_ ?_ ?_
    · intro u v h
      have := hadj u v h
      cases hu : S.side u <;> cases hv : S.side v <;> simp_all
    · intro v
      by_cases hsv : S.side v = true
      · simpa [hsv] using hB.1 v
      · simp [hsv]
    · intro v
      by_cases hsv : S.side v = false
      · simpa [hsv] using hB.1 v
      · have : S.side v = true := by simpa using hsv
        simp [hsv, this]
    · intro c
      have h := hB2 c
      have e1 : (univ.filter fun v => C v c ∧ decide (S.side v = false) = true) =
          univ.filter fun v => S.side v = false ∧ C v c := by
        ext x; simp [and_comm]
      have e2 : (univ.filter fun v => C v c ∧ decide (S.side v = false) = false) =
          univ.filter fun v => S.side v = true ∧ C v c := by
        ext x; cases hx : S.side x <;> simp [hx, and_comm]
      rw [e1, e2]; exact h.symm
    · intro u v hE ho
      simp only [decide_eq_true_eq] at ho
      refine ⟨Or.inr ho, Or.inr ?_⟩
      have := hadj u v hE
      cases hv : S.side v
      · rfl
      · exact absurd (ho.trans hv.symm) this
    · intro v c hc
      constructor
      · intro h; exact Or.inr (by simpa using h)
      · intro h; exact Or.inr (by cases hv : S.side v <;> simp_all)
  · have hb' : S.bip = false := by simpa using hb
    obtain ⟨ρ, hρ, hρu⟩ := port_data E C hB.1
    have hB2 : ∀ c, Even #(univ.filter fun v => C v c) := fun c => by
      have := hB.2 c
      rwa [if_neg hb] at this
    obtain ⟨o, cc, ho1, ho2, ho3⟩ := euler_lift E C (fun v => (Fintype.equivFin V v : ℕ))
      (fun a b h => (Fintype.equivFin V).injective (Fin.ext h)) (fun u v h => (hS.1 u v h).2)
      (fun v h => SimpleGraph.irrefl _ (hS.1 v v h).1) ρ hρ hρu hB2
    have hport : ∀ (b : Bool) (v : V), #(univ.filter fun w => E v w ∧ o v w = b) =
        #(univ.filter fun c => C v c ∧ cc v c = !b) := by
      intro b v
      symm
      refine card_bij (fun c _ => ρ v c) ?_ ?_ ?_
      · intro c hc
        simp only [mem_filter, mem_univ, true_and] at hc ⊢
        refine ⟨hρ v c hc.1, ?_⟩
        have := ho2 v c hc.1
        obtain ⟨-, hcb⟩ := hc
        cases b <;> cases h1 : o v (ρ v c) <;> cases h2 : cc v c <;> simp [h1, h2] at this hcb ⊢
      · intro c hc c' hc' h
        simp only [mem_filter, mem_univ, true_and] at hc hc'
        obtain ⟨c0, -, hu⟩ := hρu v (ρ v c) (hρ v c hc.1)
        exact (hu c ⟨hc.1, rfl⟩).trans (hu c' ⟨hc'.1, h.symm⟩).symm
      · intro w hw
        simp only [mem_filter, mem_univ, true_and] at hw
        obtain ⟨c, ⟨hc, hcw⟩, -⟩ := hρu v w hw.1
        refine ⟨c, ?_, hcw⟩
        simp only [mem_filter, mem_univ, true_and]
        refine ⟨hc, ?_⟩
        have := ho2 v c hc
        rw [hcw] at this
        cases b <;> cases h1 : cc v c <;> cases h2 : o v w <;> simp [h1, h2] at this hw ⊢
    refine lift_of_choice S E C o cc hS ho1 ?_ ?_ ?_ ?_ ?_
    · intro v; simpa using hport true v
    · intro v; simpa using hport false v
    · intro c; exact ho3 c
    · intro u v _ _; exact ⟨Or.inl hb', Or.inl hb'⟩
    · intro v c _; exact ⟨fun _ => Or.inl hb', fun _ => Or.inl hb'⟩

/-! ## 6. T6: realising the auxiliary arcs of T4 by trails of length 3 to 5 -/

namespace Setting
variable (S : Setting V)

/-- the original edge supporting a formal arc, as a vertex set (empty for colour arcs) -/
def suppE : FV V S.Δ × FV V S.Δ → Finset V
  | (.inl (u, false), .inl (v, true)) => {u, v}
  | _ => ∅

/-- arcs of piece `f`: the arcs of `D` of `f` together with the trails of its auxiliary arcs -/
def piece {D : FV V S.Δ → FV V S.Δ → Prop} (c : Circ (FV V S.Δ) D)
    (tr : Fin c.nR → List (FV V S.Δ × FV V S.Δ)) (f : Fin c.nF) :
    Finset (FV V S.Δ × FV V S.Δ) :=
  (c.mem f).biUnion fun a => match a with
    | .inl p => {p.1}
    | .inr r => (tr r).toFinset

/-- the subgraph of `G⁺` formed by the (projected) trails -/
def auxE {D : FV V S.Δ → FV V S.Δ → Prop} (c : Circ (FV V S.Δ) D)
    (tr : Fin c.nR → List (FV V S.Δ × FV V S.Δ)) (u v : V) : Prop :=
  ∃ r, ∃ a ∈ tr r, S.base a = some (Sum.inl s(u, v))
def auxC {D : FV V S.Δ → FV V S.Δ → Prop} (c : Circ (FV V S.Δ) D)
    (tr : Fin c.nR → List (FV V S.Δ × FV V S.Δ)) (v : V) (k : Fin S.Δ) : Prop :=
  ∃ r, ∃ a ∈ tr r, S.base a = some (Sum.inr (v, k))

end Setting

section T6
variable {V : Type} [Fintype V]

/-- the underlying element of `G⁺` of a formal vertex -/
def el {Δ : ℕ} : FV V Δ → V ⊕ Fin Δ
  | .inl (v, _) => .inl v
  | .inr c => .inr c

/-- the class (`A = 0`, `B = 1`, colours `= 2`) of a formal vertex -/
def cls {Δ : ℕ} : FV V Δ → ℕ
  | .inl (_, false) => 0
  | .inl (_, true) => 1
  | .inr _ => 2

/-- the pair of elements of `G⁺` joined by a formal arc -/
def ep {Δ : ℕ} (a : FV V Δ × FV V Δ) : Sym2 (V ⊕ Fin Δ) := s(el a.1, el a.2)

namespace Setting
variable (S : Setting V)

/-- formal vertices that can carry arcs -/
def Valid : FV V S.Δ → Prop
  | .inl (v, false) => S.inA v
  | .inl (v, true) => S.inB v
  | .inr _ => True

lemma Arc_cls {a b : FV V S.Δ} (h : S.Arc (a, b)) :
    cls b = (cls a + 1) % 3 ∧ S.Valid a ∧ S.Valid b := by
  rcases a with ⟨u, (_ | _)⟩ | c <;> rcases b with ⟨v, (_ | _)⟩ | d <;>
    simp_all [Setting.Arc, cls, Setting.Valid, Setting.inA, Setting.inB]

lemma base_eq_iff {a a' : FV V S.Δ × FV V S.Δ} (h : S.Arc a) (h' : S.Arc a') :
    S.base a = S.base a' ↔ ep a = ep a' := by
  rcases a with ⟨(⟨u, (_ | _)⟩ | c), (⟨v, (_ | _)⟩ | d)⟩ <;>
  rcases a' with ⟨(⟨u', (_ | _)⟩ | c'), (⟨v', (_ | _)⟩ | d')⟩ <;>
    simp_all [Setting.Arc, Setting.base, ep, el, Sym2.eq_iff, eq_comm, or_comm] <;> aesop

end Setting

namespace Setting
variable (S : Setting V)

lemma inB_of_adj {u v : V} (h : S.H.Adj u v) (hu : S.inA u) : S.inB v := by
  unfold Setting.inA at hu; unfold Setting.inB
  rcases hu with hu | hu
  · exact Or.inl hu
  · by_cases hb : S.bip = true
    · right
      have := S.bip_adj hb u v h
      rw [hu] at this
      simpa [Bool.not_eq_true] using this.symm
    · left; simpa using hb

lemma inA_of_adj {u v : V} (h : S.H.Adj u v) (hv : S.inB v) : S.inA u := by
  unfold Setting.inB at hv; unfold Setting.inA
  rcases hv with hv | hv
  · exact Or.inl hv
  · by_cases hb : S.bip = true
    · right
      have := S.bip_adj hb u v h
      rw [hv] at this
      simpa [Bool.not_eq_true] using this
    · left; simpa using hb

lemma card_neigh (u : V) : (#(univ.filter fun v => S.H.Adj u v) : ℕ) = S.H.degree u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext; simp

end Setting

section Trail
variable {Δ : ℕ}

/-- the elements joined to `e0` by an arc of `Ub` -/
def oth (e0 : V ⊕ Fin Δ) (a : FV V Δ × FV V Δ) : V ⊕ Fin Δ :=
  if el a.1 = e0 then el a.2 else el a.1

lemma oth_eq {e0 e' : V ⊕ Fin Δ} {a : FV V Δ × FV V Δ} (h : ep a = s(e0, e')) : oth e0 a = e' := by
  unfold ep at h
  rw [Sym2.eq_iff] at h
  unfold oth
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [h1, h2]
  · by_cases h3 : el a.1 = e0
    · rw [if_pos h3, h2, ← h3, h1]
    · rw [if_neg h3]; exact h1

lemma ep_touch {e0 e' : V ⊕ Fin Δ} {a : FV V Δ × FV V Δ} (h : ep a = s(e0, e')) :
    e0 = el a.1 ∨ e0 = el a.2 := by
  unfold ep at h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl h1.symm
  · exact Or.inr h2.symm

/-- the number of elements joined to `e0` by an arc of `Ub` is at most the load of `e0` -/
lemma card_nu (Ub : Finset (FV V Δ × FV V Δ)) (e0 : V ⊕ Fin Δ) :
    #((Ub.filter fun a => e0 = el a.1 ∨ e0 = el a.2).image (oth e0)) ≤
      #(Ub.filter fun a => e0 = el a.1 ∨ e0 = el a.2) := card_image_le

end Trail

section TrailBuild
variable (S : Setting V)

/-- the conditions on a prefix `z 0, …, z j` of a trail from `s` to `t` -/
def Pref (Fb : Finset (V ⊕ Fin S.Δ)) (Ub : Finset (FV V S.Δ × FV V S.Δ))
    (Lf : FV V S.Δ × FV V S.Δ → Prop) (s t : FV V S.Δ) (z : ℕ → FV V S.Δ) (j : ℕ) : Prop :=
  (∀ i < j, S.Arc (z i, z (i + 1)) ∧ ¬ Lf (z i, z (i + 1)) ∧ ∀ a ∈ Ub, ep a ≠ ep (z i, z (i + 1))) ∧
  (∀ i, 0 < i → i ≤ j → el (z i) ∉ Fb ∧ el (z i) ≠ el s ∧ el (z i) ≠ el t) ∧
  (∀ i k, 0 < i → i < k → k ≤ j → el (z i) ≠ el (z k))

variable {S}
variable {b η : ℝ} {Fb : Finset (V ⊕ Fin S.Δ)} {Ub : Finset (FV V S.Δ × FV V S.Δ)}
  {Lf : FV V S.Δ × FV V S.Δ → Prop} {B cap : ℝ}

lemma pref_ext {zp : ℕ → FV V S.Δ} {s t : FV V S.Δ} {j : ℕ}
    (hP : Pref S Fb Ub Lf s t zp j) (hz0 : zp 0 = s) (z' : FV V S.Δ)
    (h1 : S.Arc (zp j, z')) (h2 : ¬ Lf (zp j, z')) (h3 : ∀ a ∈ Ub, ep a ≠ ep (zp j, z'))
    (h4 : el z' ∉ Fb) (h5 : el z' ≠ el t) (h6 : ∀ i ≤ j, el z' ≠ el (zp i)) :
    Pref S Fb Ub Lf s t (fun i => if i = j + 1 then z' else zp i) (j + 1) := by
  obtain ⟨hA, hB, hC⟩ := hP
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    by_cases hij : i < j
    · have e1 : i ≠ j + 1 := by omega
      have e2 : i + 1 ≠ j + 1 := by omega
      simp only [e1, e2, if_false]
      exact hA i hij
    · have : i = j := by omega
      subst this
      simp only [show i ≠ i + 1 by omega, if_false, if_true]
      exact ⟨h1, h2, h3⟩
  · intro i hi hij
    by_cases hij' : i ≤ j
    · have e1 : i ≠ j + 1 := by omega
      simp only [e1, if_false]
      exact hB i hi hij'
    · have : i = j + 1 := by omega
      subst this
      simp only [if_true]
      refine ⟨h4, ?_, h5⟩
      rw [← hz0]; exact h6 0 (by omega)
  · intro i k hi hik hk
    by_cases hkj : k ≤ j
    · have e1 : i ≠ j + 1 := by omega
      have e2 : k ≠ j + 1 := by omega
      simp only [e1, e2, if_false]
      exact hC i k hi hik hkj
    · have : k = j + 1 := by omega
      subst this
      have e1 : i ≠ i + 0 + 1 := by omega
      have e1 : i ≠ j + 1 := by omega
      simp only [e1, if_false, if_true]
      exact fun h => h6 i (by omega) h.symm

lemma pref_congr {z z2 : ℕ → FV V S.Δ} {s t : FV V S.Δ} {j : ℕ} (h : ∀ i ≤ j, z i = z2 i)
    (hP : Pref S Fb Ub Lf s t z j) : Pref S Fb Ub Lf s t z2 j := by
  obtain ⟨hA, hB, hC⟩ := hP
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [← h i (by omega), ← h (i + 1) (by omega)]; exact hA i hi
  · intro i hi hij
    rw [← h i hij]; exact hB i hi hij
  · intro i k hi hik hk
    rw [← h i (by omega), ← h k hk]; exact hC i k hi hik hk

lemma cls_lt {Δ : ℕ} (z : FV V Δ) : cls z < 3 := by
  rcases z with ⟨u, (_ | _)⟩ | c <;> simp [cls]

/-- length of the trail from `s` to `t` -/
def tlen {Δ : ℕ} (s t : FV V Δ) : ℕ := 3 + (cls t + 3 - cls s) % 3

end TrailBuild

section MM6
variable {S : Setting V} {E : V → V → Prop} {C' : V → Fin S.Δ → Prop}
variable {c : Circ (FV V S.Δ) (S.lift2 E C')} {ι : Fin c.nW → Fin S.Δ}
variable {m : ℕ} {β C : ℝ} {μ : ℕ}

lemma lift_arc {a : FV V S.Δ × FV V S.Δ} (h : S.lift E C' a) : S.Arc a := by
  rcases a with ⟨(⟨u, (_ | _)⟩ | d), (⟨v, (_ | _)⟩ | e)⟩ <;> simp_all [Setting.lift]

end MM6

end T6

end Setting

end T8
end

end OverfullExplicit.Palette
