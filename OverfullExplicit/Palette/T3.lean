import Mathlib

/-!
# Absorber chain, part 1: S5, W1, S3, T3

The absorber T8 (CFS2 Lemma 5.3) is proved in the modules `Palette.T3`, `Palette.T4`, `Palette.T6`,
`Palette.T7`, `Palette.T8`, in this order; the H1 bridge is `Palette.BridgeH1`.  This module: (0) S5 (Euler orientation, circuits), (1) W1 (walk counting),
(2) S3 (Konig edge colouring of bipartite multigraphs), (3) T3 (cube exchange lemma).
-/

namespace OverfullExplicit.Palette

open Finset
open scoped Classical

noncomputable section
namespace T8

/-! ## 0. S5: Euler orientation and circuit decomposition -/
section S5
variable {V E : Type} [Fintype E]

/-- tail of an oriented edge `(e, b)`: `b = false` reads `e` as `a e -> b e` -/
def tl (a b : E → V) (x : E × Bool) : V := if x.2 then b x.1 else a x.1
def hd (a b : E → V) (x : E × Bool) : V := if x.2 then a x.1 else b x.1

/-- degree inside an edge set -/
def degS (s : Finset E) (a b : E → V) (v : V) : ℕ :=
  ∑ e ∈ s, ((if a e = v then 1 else 0) + (if b e = v then 1 else 0))

def balS (s : Finset E) (a b : E → V) (f : E → Bool) (v : V) : Prop :=
  ∑ e ∈ s, (if tl a b (e, f e) = v then 1 else 0) = ∑ e ∈ s, (if hd a b (e, f e) = v then 1 else 0)

lemma s5_aux : ∀ (n : ℕ) (s : Finset E) (a b : E → V), #s = n → (∀ v, Even (degS s a b v)) →
    ∃ f : E → Bool, ∀ v, balS s a b f v := by
  intro n
  induction n with
  | zero =>
    intro s a b hs _
    rw [card_eq_zero] at hs
    subst hs
    exact ⟨fun _ => false, fun v => by simp [balS]⟩
  | succ n ih =>
    intro s a b hs hev
    by_cases hloop : ∃ e0 ∈ s, a e0 = b e0
    · obtain ⟨e0, he0, hab⟩ := hloop
      have hc : #(s.erase e0) = n := by rw [card_erase_of_mem he0]; omega
      have hsum : ∀ v, degS s a b v = degS (s.erase e0) a b v +
          ((if a e0 = v then 1 else 0) + (if b e0 = v then 1 else 0)) := fun v => by
        unfold degS; rw [← Finset.add_sum_erase s _ he0]; ring
      have hev' : ∀ v, Even (degS (s.erase e0) a b v) := fun v => by
        have h := hev v
        rw [hsum v, hab] at h
        have h2 : Even ((if b e0 = v then 1 else 0) + (if b e0 = v then 1 else 0)) := by
          split_ifs <;> simp
        exact (Nat.even_add.1 h).mpr h2
      obtain ⟨f', hf'⟩ := ih (s.erase e0) a b hc hev'
      refine ⟨fun e => if e = e0 then false else f' e, fun v => ?_⟩
      have := hf' v
      unfold balS at this ⊢
      rw [← Finset.add_sum_erase s _ he0,
        ← Finset.add_sum_erase s (fun e => if hd a b (e, (if e = e0 then false else f' e)) = v then 1 else 0) he0]
      have e1 : ∑ e ∈ s.erase e0, (if tl a b (e, if e = e0 then false else f' e) = v then 1 else 0)
          = ∑ e ∈ s.erase e0, (if tl a b (e, f' e) = v then 1 else 0) :=
        sum_congr rfl fun e he => by rw [if_neg (ne_of_mem_erase he)]
      have e2 : ∑ e ∈ s.erase e0, (if hd a b (e, if e = e0 then false else f' e) = v then 1 else 0)
          = ∑ e ∈ s.erase e0, (if hd a b (e, f' e) = v then 1 else 0) :=
        sum_congr rfl fun e he => by rw [if_neg (ne_of_mem_erase he)]
      rw [e1, e2, this]
      simp [tl, hd, hab]
    · push Not at hloop
      have hne : s.Nonempty := by rw [← card_pos]; omega
      obtain ⟨e0, he0⟩ := hne
      have hpq : a e0 ≠ b e0 := hloop e0 he0
      have hex : ∃ e1 ∈ s.erase e0, a e1 = b e0 ∨ b e1 = b e0 := by
        by_contra hcon
        push Not at hcon
        have h := hev (b e0)
        unfold degS at h
        rw [← add_sum_erase s _ he0] at h
        have h0 : ∑ e ∈ s.erase e0, ((if a e = b e0 then 1 else 0) + (if b e = b e0 then 1 else 0))
            = 0 := sum_eq_zero fun e he => by
          have := hcon e he
          simp [this.1, this.2]
        rw [h0] at h
        simp [hpq] at h
      obtain ⟨e1, he1', hq⟩ := hex
      have he1 : e1 ∈ s := mem_of_mem_erase he1'
      have h10 : e1 ≠ e0 := ne_of_mem_erase he1'
      have hne1 : a e1 ≠ b e1 := hloop e1 he1
      set y : V := if a e1 = b e0 then b e1 else a e1 with hy
      have hec : ∀ v, ((if a e1 = v then 1 else 0) + (if b e1 = v then 1 else 0))
          = ((if b e0 = v then 1 else 0) + (if y = v then 1 else 0)) := by
        intro v
        by_cases h : a e1 = b e0
        · simp [hy, h]
        · have hb : b e1 = b e0 := hq.resolve_left h
          simp [hy, h, hb, add_comm]
      set s' := s.erase e1 with hs'
      have he0' : e0 ∈ s' := mem_erase.2 ⟨h10.symm, he0⟩
      have hc : #s' = n := by rw [hs', card_erase_of_mem he1]; omega
      set b' : E → V := Function.update b e0 y with hb'
      have hsplit : ∀ g : E → ℕ, ∑ e ∈ s, g e = g e0 + g e1 + ∑ e ∈ s'.erase e0, g e := by
        intro g
        rw [← add_sum_erase s g he0, ← add_sum_erase (s.erase e0) g (mem_erase.2 ⟨h10, he1⟩),
          hs', erase_right_comm]
        ring
      have hsplit' : ∀ g : E → ℕ, ∑ e ∈ s', g e = g e0 + ∑ e ∈ s'.erase e0, g e := fun g =>
        (add_sum_erase s' g he0').symm
      have hR : ∀ e ∈ s'.erase e0, e ≠ e0 ∧ e ≠ e1 := fun e he =>
        ⟨ne_of_mem_erase he, ne_of_mem_erase (mem_of_mem_erase he)⟩
      have hdeg : ∀ v, degS s a b v = degS s' a b' v + 2 * (if b e0 = v then 1 else 0) := by
        intro v
        unfold degS
        rw [hsplit, hsplit', hec]
        have : ∑ e ∈ s'.erase e0, ((if a e = v then 1 else 0) + (if b e = v then 1 else 0)) =
            ∑ e ∈ s'.erase e0, ((if a e = v then 1 else 0) + (if b' e = v then 1 else 0)) :=
          sum_congr rfl fun e he => by rw [hb', Function.update_of_ne (hR e he).1]
        rw [this]
        simp only [hb', Function.update_self]
        ring
      have hev' : ∀ v, Even (degS s' a b' v) := fun v => by
        have h := hev v
        rw [hdeg v] at h
        exact (Nat.even_add.1 h).mpr (even_two_mul _)
      obtain ⟨f', hf'⟩ := ih s' a b' hc hev'
      refine ⟨fun e => if e = e1 then (f' e0 == decide (a e1 = b e0)) else f' e, fun v => ?_⟩
      have hb := hf' v
      unfold balS at hb ⊢
      rw [hsplit, hsplit]
      rw [hsplit', hsplit'] at hb
      have e1' : ∑ e ∈ s'.erase e0, (if tl a b (e, if e = e1 then (f' e0 == decide (a e1 = b e0)) else f' e) = v then 1 else 0)
          = ∑ e ∈ s'.erase e0, (if tl a b' (e, f' e) = v then 1 else 0) :=
        sum_congr rfl fun e he => by
          rw [if_neg (hR e he).2]; simp only [tl, hb', Function.update_of_ne (hR e he).1]
      have e2' : ∑ e ∈ s'.erase e0, (if hd a b (e, if e = e1 then (f' e0 == decide (a e1 = b e0)) else f' e) = v then 1 else 0)
          = ∑ e ∈ s'.erase e0, (if hd a b' (e, f' e) = v then 1 else 0) :=
        sum_congr rfl fun e he => by
          rw [if_neg (hR e he).2]; simp only [hd, hb', Function.update_of_ne (hR e he).1]
      rw [e1', e2']
      have I : (if tl a b (e0, if e0 = e1 then (f' e0 == decide (a e1 = b e0)) else f' e0) = v then 1 else 0)
          + (if tl a b (e1, if e1 = e1 then (f' e0 == decide (a e1 = b e0)) else f' e1) = v then 1 else 0)
          + (if hd a b' (e0, f' e0) = v then 1 else 0)
          = (if hd a b (e0, if e0 = e1 then (f' e0 == decide (a e1 = b e0)) else f' e0) = v then 1 else 0)
          + (if hd a b (e1, if e1 = e1 then (f' e0 == decide (a e1 = b e0)) else f' e1) = v then 1 else 0)
          + (if tl a b' (e0, f' e0) = v then 1 else 0) := by
        have hb1 : b e1 = if a e1 = b e0 then b e1 else b e0 := by
          by_cases h : a e1 = b e0
          · simp [h]
          · simp [h, hq.resolve_left h]
        by_cases h : a e1 = b e0
        · have hyy : y = b e1 := by simp [hy, h]
          cases hf : f' e0 <;> simp [tl, hd, hb', h10.symm, h, hyy, hf] <;> split_ifs <;> omega
        · have hyy : y = a e1 := by simp [hy, h]
          have hbb : b e1 = b e0 := hq.resolve_left h
          cases hf : f' e0 <;> simp [tl, hd, hb', h10.symm, h, hyy, hf, hbb] <;> split_ifs <;> omega
      beta_reduce
      generalize (∑ e ∈ s'.erase e0, (if hd a b' (e, f' e) = v then 1 else 0)) = RH at hb ⊢
      generalize (∑ e ∈ s'.erase e0, (if tl a b' (e, f' e) = v then 1 else 0)) = RT at hb ⊢
      omega

end S5

lemma sum2_eq {V : Type} [Fintype V] (P : V → V → Prop) (a b : V) :
    ∑ x, ∑ y, (if P x y then (if x = a ∧ y = b then 1 else 0) else 0) = if P a b then 1 else 0 := by
  rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp)]
  rw [Finset.sum_eq_single b (fun y _ hy => by simp [hy]) (by simp)]
  simp

lemma sum2g {V : Type} [Fintype V] (g : V → V → ℕ) (a b : V) :
    ∑ x, ∑ y, (if x = a ∧ y = b then g x y else 0) = g a b := by
  rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp)]
  rw [Finset.sum_eq_single b (fun y _ hy => by simp [hy]) (by simp)]
  simp

section LiftOrd
variable {V : Type} [Fintype V] {Δ : ℕ}

abbrev Ed (V : Type) (Δ : ℕ) := (V × V) ⊕ (V × Fin Δ)
abbrev Pt (V : Type) (Δ : ℕ) := (V × V) ⊕ Fin Δ

def pa (ρ : V → Fin Δ → V) : Ed V Δ → Pt V Δ
  | .inl (u, v) => .inl (u, v)
  | .inr (v, c) => .inl (v, ρ v c)
def pb : Ed V Δ → Pt V Δ
  | .inl (u, v) => .inl (v, u)
  | .inr (_, c) => .inr c

def inS (E : V → V → Prop) (C : V → Fin Δ → Prop) (ι : V → ℕ) : Ed V Δ → Prop
  | .inl (u, v) => E u v ∧ ι u < ι v
  | .inr (v, c) => C v c

set_option maxHeartbeats 4000000 in
theorem euler_lift (E : V → V → Prop) (C : V → Fin Δ → Prop) (ι : V → ℕ)
    (hι : Function.Injective ι) (hsymm : ∀ u v, E u v → E v u) (hirr : ∀ v, ¬ E v v)
    (ρ : V → Fin Δ → V) (hρ : ∀ v c, C v c → E v (ρ v c))
    (hρu : ∀ v w, E v w → ∃! c, C v c ∧ ρ v c = w)
    (hev : ∀ c, Even #(univ.filter fun v => C v c)) :
    ∃ (o : V → V → Bool) (cc : V → Fin Δ → Bool), (∀ u v, E u v → o u v = !o v u) ∧
      (∀ v c, C v c → (o v (ρ v c) = true ↔ cc v c = false)) ∧
      (∀ c, #(univ.filter fun v => C v c ∧ cc v c = true) =
        #(univ.filter fun v => C v c ∧ cc v c = false)) := by
  let s : Finset (Ed V Δ) := univ.filter (inS E C ι)
  have hsum : ∀ F : Ed V Δ → ℕ, ∑ e ∈ s, F e =
      ∑ u, ∑ x, (if E u x ∧ ι u < ι x then F (.inl (u, x)) else 0) +
      ∑ y, ∑ c, (if C y c then F (.inr (y, c)) else 0) := by
    intro F
    simp only [s, sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, inS]
    congr 1
    refine sum_congr rfl fun u _ => sum_congr rfl fun x _ => ?_
    by_cases h : E u x ∧ ι u < ι x <;> simp [h]
  have hev' : ∀ p, Even (degS s (pa ρ) pb p) := by
    rintro (⟨v, w⟩ | c)
    · unfold degS
      rw [hsum]
      simp [pa, pb]
      have e1 : (∑ x, ∑ x_1, if E x x_1 ∧ ι x < ι x_1 then
          ((if x = v ∧ x_1 = w then 1 else 0) + if x_1 = v ∧ x = w then 1 else 0) else 0) =
          (∑ x, ∑ y, if E x y ∧ ι x < ι y then (if x = v ∧ y = w then 1 else 0) else 0) +
          (∑ x, ∑ y, if E x y ∧ ι x < ι y then (if x = w ∧ y = v then 1 else 0) else 0) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun x _ => ?_
        rw [← sum_add_distrib]
        refine sum_congr rfl fun y _ => ?_
        by_cases hA : E x y ∧ ι x < ι y
        · simp only [hA, if_true, and_true]
          simp only [and_comm (a := y = v)]
        · simp [hA]
      have e2 : (∑ x, ∑ x_1, if C x x_1 then if x = v ∧ ρ x x_1 = w then 1 else 0 else 0) =
          #(univ.filter fun c => C v c ∧ ρ v c = w) := by
        rw [Finset.sum_eq_single v (fun x _ hx => by simp [hx]) (by simp), card_filter]
        simp [ite_and]
      have s1 : (∑ x, ∑ y, if E x y ∧ ι x < ι y then (if x = v ∧ y = w then 1 else 0) else 0) =
          if E v w ∧ ι v < ι w then 1 else 0 := by
        convert sum2_eq (fun x y => E x y ∧ ι x < ι y) v w
      have s2 : (∑ x, ∑ y, if E x y ∧ ι x < ι y then (if x = w ∧ y = v then 1 else 0) else 0) =
          if E w v ∧ ι w < ι v then 1 else 0 := by
        convert sum2_eq (fun x y => E x y ∧ ι x < ι y) w v
      rw [e1, s1, s2, e2]
      by_cases hE : E v w
      · obtain ⟨c0, hc0, huniq⟩ := hρu v w hE
        have hc : #(univ.filter fun c => C v c ∧ ρ v c = w) = 1 := by
          rw [card_eq_one]
          exact ⟨c0, by ext c; simp only [mem_filter, mem_univ, true_and, mem_singleton]
                        exact ⟨fun h => huniq c h, fun h => h ▸ hc0⟩⟩
        have hne : v ≠ w := fun h => hirr v (h ▸ hE)
        have hne' : ι v ≠ ι w := fun h => hne (hι h)
        rw [hc]
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · simp [hE, hlt, not_lt.2 hlt.le]
        · simp [hE, hsymm _ _ hE, hgt, not_lt.2 hgt.le]
      · have hc : #(univ.filter fun c => C v c ∧ ρ v c = w) = 0 := by
          rw [card_eq_zero, filter_eq_empty_iff]
          intro c _ hh
          exact hE (hh.2 ▸ hρ v c hh.1)
        rw [hc]
        have : ¬ E w v := fun h => hE (hsymm _ _ h)
        simp [hE, this]
    · unfold degS
      rw [hsum]
      simp [pa, pb]
      rw [sum_comm, Finset.sum_eq_single c (fun x _ hx => by simp [hx]) (by simp)]
      simp only [if_true]
      have := hev c
      rwa [card_filter] at this
  obtain ⟨f, hf⟩ := s5_aux _ s (pa ρ) pb rfl hev'
  -- generalised end evaluation
  let X : Bool → Ed V Δ → Pt V Δ := fun β e => if f e = β then pa ρ e else pb e
  have hX : ∀ e, tl (pa ρ) pb (e, f e) = X false e ∧ hd (pa ρ) pb (e, f e) = X true e := by
    intro e
    cases hfe : f e <;> simp [tl, hd, X, hfe]
  have hbal : ∀ p, ∑ e ∈ s, (if X false e = p then 1 else 0) = ∑ e ∈ s, (if X true e = p then 1 else 0) := by
    intro p
    have := hf p
    unfold balS at this
    simpa [(hX _).1, (hX _).2] using this
  have colv : ∀ (β : Bool) (c : Fin Δ), ∑ e ∈ s, (if X β e = Sum.inr c then 1 else 0) =
      #(univ.filter fun y => C y c ∧ f (Sum.inr (y, c)) = !β) := by
    intro β c
    rw [hsum]
    simp [X, pa, pb]
    have h0 : (∑ x, ∑ x_1, if E x x_1 ∧ ι x < ι x_1 then
        (if (if f (Sum.inl (x, x_1)) = β then (Sum.inl (x, x_1) : Pt V Δ) else Sum.inl (x_1, x)) = Sum.inr c
          then 1 else 0) else 0) = 0 := by
      clear hbal hX hf hev' hsum
      refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
      split_ifs <;> simp_all
    have h1 : (∑ x, ∑ x_1, if C x x_1 then
        (if (if f (Sum.inr (x, x_1)) = β then (Sum.inl (x, ρ x x_1) : Pt V Δ) else Sum.inr x_1) = Sum.inr c
          then 1 else 0) else 0) =
        ∑ x_1, ∑ x, (if x_1 = c then (if C x c ∧ f (Sum.inr (x, c)) = !β then 1 else 0) else 0) := by
      rw [sum_comm]
      refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
      by_cases hy : y = c
      · subst hy
        cases hfb : f (Sum.inr (x, y)) <;> cases β <;> simp [hfb]
      · cases hfb : f (Sum.inr (x, y)) <;> cases β <;> simp [hfb, hy]
    rw [h0, h1, zero_add, Finset.sum_eq_single c (fun x _ hx => by simp [hx]) (by simp)]
    simp only [if_true]
    rw [card_filter]
  have portv : ∀ (β : Bool) (v w : V), ∑ e ∈ s, (if X β e = Sum.inl (v, w) then 1 else 0) =
      (if E v w ∧ ι v < ι w ∧ f (Sum.inl (v, w)) = β then 1 else 0) +
      (if E w v ∧ ι w < ι v ∧ f (Sum.inl (w, v)) = !β then 1 else 0) +
      #(univ.filter fun c => C v c ∧ ρ v c = w ∧ f (Sum.inr (v, c)) = β) := by
    intro β v w
    rw [hsum]
    simp [X, pa, pb]
    have hA : (∑ x, ∑ x_1, if E x x_1 ∧ ι x < ι x_1 then
        (if (if f (Sum.inl (x, x_1)) = β then (Sum.inl (x, x_1) : Pt V Δ) else Sum.inl (x_1, x)) =
          Sum.inl (v, w) then 1 else 0) else 0) =
        (∑ x, ∑ y, (if x = v ∧ y = w then
          (if E x y ∧ ι x < ι y ∧ f (Sum.inl (x, y)) = β then 1 else 0) else 0)) +
        (∑ x, ∑ y, (if x = w ∧ y = v then
          (if E x y ∧ ι x < ι y ∧ f (Sum.inl (x, y)) = !β then 1 else 0) else 0)) := by
      clear colv hbal hX hf hev' hsum
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      cases hf : f (Sum.inl (x, y)) <;> cases β <;> simp [hf] <;> (try simp only [and_comm (a := y = v)]) <;> (split_ifs <;> simp_all)
    have hB : (∑ x, ∑ x_1, if C x x_1 then
        (if (if f (Sum.inr (x, x_1)) = β then (Sum.inl (x, ρ x x_1) : Pt V Δ) else Sum.inr x_1) =
          Sum.inl (v, w) then 1 else 0) else 0) =
        #(univ.filter fun c => C v c ∧ ρ v c = w ∧ f (Sum.inr (v, c)) = β) := by
      have : ∀ x x_1, (if C x x_1 then
        (if (if f (Sum.inr (x, x_1)) = β then (Sum.inl (x, ρ x x_1) : Pt V Δ) else Sum.inr x_1) =
          Sum.inl (v, w) then 1 else 0) else 0) =
          if x = v then (if C x x_1 ∧ ρ x x_1 = w ∧ f (Sum.inr (x, x_1)) = β then 1 else 0) else 0 := by
        intro x x_1
        clear colv hbal hX hf hev' hsum
        cases hfb : f (Sum.inr (x, x_1)) <;> cases β <;> simp [hfb] <;> split_ifs <;> simp_all
      simp only [this]
      rw [Finset.sum_eq_single v (fun x _ hx => by simp [hx]) (by simp), card_filter]
      simp
    have s1 : (∑ x, ∑ y, (if x = v ∧ y = w then
          (if E x y ∧ ι x < ι y ∧ f (Sum.inl (x, y)) = β then 1 else 0) else 0)) =
        if E v w ∧ ι v < ι w ∧ f (Sum.inl (v, w)) = β then 1 else 0 := by
      convert sum2g (fun x y => if E x y ∧ ι x < ι y ∧ f (Sum.inl (x, y)) = β then 1 else 0) v w
    have s2 : (∑ x, ∑ y, (if x = w ∧ y = v then
          (if E x y ∧ ι x < ι y ∧ f (Sum.inl (x, y)) = !β then 1 else 0) else 0)) =
        if E w v ∧ ι w < ι v ∧ f (Sum.inl (w, v)) = !β then 1 else 0 := by
      convert sum2g (fun x y => if E x y ∧ ι x < ι y ∧ f (Sum.inl (x, y)) = !β then 1 else 0) w v
    rw [hA, hB, s1, s2]
  refine ⟨fun u v => if ι u < ι v then !f (Sum.inl (u, v)) else f (Sum.inl (v, u)),
    fun v c => !f (Sum.inr (v, c)), ?_, ?_, ?_⟩
  · intro u v huv
    have hne : ι u ≠ ι v := fun h => by have := hι h; subst this; exact hirr _ huv
    rcases lt_or_gt_of_ne hne with h | h
    · simp [h, not_lt.2 h.le]
    · simp [h, not_lt.2 h.le]
  · intro v c hc
    have hE := hρ v c hc
    have hne : ι v ≠ ι (ρ v c) := fun h => by have := hι h; rw [← this] at hE; exact hirr v hE
    have h0 := hbal (Sum.inl (v, ρ v c))
    rw [portv, portv] at h0
    obtain ⟨c0, hc0, huniq⟩ := hρu v (ρ v c) hE
    have hcc : c = c0 := huniq c ⟨hc, rfl⟩
    have hset : ∀ β : Bool, #(univ.filter fun c' => C v c' ∧ ρ v c' = ρ v c ∧ f (Sum.inr (v, c')) = β) =
        if f (Sum.inr (v, c)) = β then 1 else 0 := by
      intro β
      by_cases hβ : f (Sum.inr (v, c)) = β
      · rw [if_pos hβ, card_eq_one]
        refine ⟨c, ?_⟩
        ext c'
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · rintro ⟨h1, h2, _⟩
          exact (huniq c' ⟨h1, h2⟩).trans hcc.symm
        · rintro rfl; exact ⟨hc, rfl, hβ⟩
      · rw [if_neg hβ, card_eq_zero, filter_eq_empty_iff]
        intro c' _ h
        have := huniq c' ⟨h.1, h.2.1⟩
        exact hβ (by rw [hcc, ← this] at *; exact h.2.2)
    rw [hset, hset] at h0
    have hsy := hsymm _ _ hE
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · cases h1 : f (Sum.inl (v, ρ v c)) <;> cases h2 : f (Sum.inr (v, c)) <;>
        simp [hE, hsy, hlt, not_lt.2 hlt.le, h1, h2] at h0 ⊢
    · cases h1 : f (Sum.inl (ρ v c, v)) <;> cases h2 : f (Sum.inr (v, c)) <;>
        simp [hE, hsy, hgt, not_lt.2 hgt.le, h1, h2] at h0 ⊢
  · intro c
    have h := hbal (Sum.inr c)
    rw [colv, colv] at h
    simpa using h.symm

end LiftOrd

/-! ## 1. W1: walk counting -/

/-! ## 2. S3: Konig edge colouring of bipartite multigraphs -/
section S3
variable {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]

lemma card_edges_in {Z : Type} [DecidableEq Z] (g : E → Z) (d : ℕ) (hg : ∀ z, #(univ.filter fun e => g e = z) = d)
    (S : Finset Z) : #(univ.filter fun e => g e ∈ S) = d * #S := by
  rw [card_eq_sum_card_fiberwise (f := g) (s := univ.filter fun e => g e ∈ S) (t := S)
    (fun e he => by simpa using he)]
  rw [sum_congr rfl (fun z hz => show #((univ.filter fun e => g e ∈ S).filter fun e => g e = z) = d from by
    rw [← hg z]; congr 1; ext e; simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hz, h⟩)]
  simp [mul_comm]

lemma perfect_matching (l : E → X) (r : E → Y) (d : ℕ) (hd : 0 < d)
    (hX : Fintype.card X = Fintype.card Y)
    (hl : ∀ x, #(univ.filter fun e => l e = x) = d) (hr : ∀ y, #(univ.filter fun e => r e = y) = d) :
    ∃ M : Finset E, (∀ x, #(M.filter fun e => l e = x) = 1) ∧
      (∀ y, #(M.filter fun e => r e = y) = 1) := by
  let N : X → Finset Y := fun x => univ.filter fun y => ∃ e, l e = x ∧ r e = y
  have hall : ∀ S : Finset X, #S ≤ #(S.biUnion N) := by
    intro S
    have h1 := card_edges_in l d hl S
    have h2 := card_edges_in r d hr (S.biUnion N)
    have h3 : #(univ.filter fun e => l e ∈ S) ≤ #(univ.filter fun e => r e ∈ S.biUnion N) := by
      apply card_le_card
      intro e he
      simp only [mem_filter, mem_univ, true_and, mem_biUnion] at he ⊢
      exact ⟨l e, he, by simp [N]; exact ⟨e, rfl, rfl⟩⟩
    rw [h1, h2] at h3
    exact Nat.le_of_mul_le_mul_left h3 hd
  obtain ⟨f, hinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective N).1 hall
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hX⟩
  have hex : ∀ x, ∃ e, l e = x ∧ r e = f x := fun x => by
    have := hf x; simp only [N, mem_filter, mem_univ, true_and] at this; exact this
  choose e he1 he2 using hex
  refine ⟨univ.image e, fun x => ?_, fun y => ?_⟩
  · rw [card_eq_one]
    refine ⟨e x, ?_⟩
    ext e'
    simp only [mem_filter, mem_image, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨⟨x', rfl⟩, h⟩
      rw [he1] at h; rw [h]
    · rintro rfl; exact ⟨⟨x, rfl⟩, he1 x⟩
  · obtain ⟨x0, hx0⟩ := hbij.2 y
    rw [card_eq_one]
    refine ⟨e x0, ?_⟩
    ext e'
    simp only [mem_filter, mem_image, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨⟨x', rfl⟩, h⟩
      rw [he2, ← hx0] at h
      rw [hinj h]
    · rintro rfl; exact ⟨⟨x0, rfl⟩, by rw [he2, hx0]⟩

lemma subtype_card {E : Type} [Fintype E] (Q P : E → Prop) :
    #(univ.filter fun e' : {e // Q e} => P e'.1) = #(univ.filter fun e => Q e ∧ P e) := by
  refine card_bij (fun e' _ => e'.1) ?_ ?_ ?_
  · intro e' he; simp only [mem_filter, mem_univ, true_and] at he ⊢; exact ⟨e'.2, he⟩
  · intro a _ b _ h; exact Subtype.ext h
  · intro e he
    simp only [mem_filter, mem_univ, true_and] at he
    exact ⟨⟨e, he.1⟩, by simpa using he.2, rfl⟩

lemma deg_sub {Z : Type} [Fintype Z] {E : Type} [Fintype E] (g : E → Z) (M : Finset E) (x : Z) (d : ℕ)
    (h1 : #(M.filter fun e => g e = x) = 1) (hd : #(univ.filter fun e => g e = x) = d + 1) :
    #(univ.filter fun e' : {e // e ∉ M} => g e'.1 = x) = d := by
  rw [show #(univ.filter fun e' : {e // e ∉ M} => g e'.1 = x) =
      #(univ.filter fun e => e ∉ M ∧ g e = x) from by
    convert subtype_card (fun e => e ∉ M) (fun e => g e = x)]
  have := card_filter_add_card_filter_not (s := univ.filter fun e => g e = x) (fun e => e ∈ M)
  rw [filter_filter, filter_filter] at this
  have e1 : (univ.filter fun e => g e = x ∧ e ∈ M) = M.filter fun e => g e = x := by
    ext e; simp only [mem_filter, mem_univ, true_and]; tauto
  have e2 : (univ.filter fun e => g e = x ∧ ¬ e ∈ M) = univ.filter fun e => e ∉ M ∧ g e = x := by
    ext e; simp only [mem_filter, mem_univ, true_and]; tauto
  rw [e1, e2, hd, h1] at this
  omega

theorem regular_col : ∀ (k : ℕ) (X Y E : Type) [Fintype X] [Fintype Y] [Fintype E] (l : E → X) (r : E → Y),
    Fintype.card X = Fintype.card Y → (∀ x, #(univ.filter fun e => l e = x) = k) →
    (∀ y, #(univ.filter fun e => r e = y) = k) →
    ∃ col : E → Fin k, ∀ e e', e ≠ e' → col e = col e' → l e ≠ l e' ∧ r e ≠ r e' := by
  intro k
  induction k with
  | zero =>
    intro X Y E _ _ _ l r hX hl hr
    have hE : ∀ e : E, False := fun e => by
      have h := hl (l e)
      have : e ∈ univ.filter fun e' => l e' = l e := by simp
      rw [card_eq_zero] at h
      simp [h] at this
    exact ⟨fun e => (hE e).elim, fun e => (hE e).elim⟩
  | succ k ih =>
    intro X Y E _ _ _ l r hX hl hr
    obtain ⟨M, hM1, hM2⟩ := perfect_matching l r (k + 1) (by omega) hX hl hr
    obtain ⟨col', hcol'⟩ := ih X Y {e : E // e ∉ M} (fun e' => l e'.1) (fun e' => r e'.1) hX
      (fun x => deg_sub l M x k (hM1 x) (hl x)) (fun y => deg_sub r M y k (hM2 y) (hr y))
    refine ⟨fun e => if h : e ∈ M then Fin.last k else Fin.castSucc (col' ⟨e, h⟩), ?_⟩
    intro e e' hne hcol
    by_cases h1 : e ∈ M <;> by_cases h2 : e' ∈ M
    · constructor
      · intro hl'
        have := hM1 (l e)
        rw [card_eq_one] at this
        obtain ⟨a, ha⟩ := this
        have ea : e ∈ M.filter fun z => l z = l e := by simp [h1]
        have eb : e' ∈ M.filter fun z => l z = l e := by simp [h2, ← hl']
        rw [ha] at ea eb
        exact hne ((mem_singleton.1 ea).trans (mem_singleton.1 eb).symm)
      · intro hr'
        have := hM2 (r e)
        rw [card_eq_one] at this
        obtain ⟨a, ha⟩ := this
        have ea : e ∈ M.filter fun z => r z = r e := by simp [h1]
        have eb : e' ∈ M.filter fun z => r z = r e := by simp [h2, ← hr']
        rw [ha] at ea eb
        exact hne ((mem_singleton.1 ea).trans (mem_singleton.1 eb).symm)
    · simp [h1, h2] at hcol <;> exact absurd hcol (Fin.castSucc_lt_last _).ne'
    · simp [h1, h2] at hcol <;> exact absurd hcol (Fin.castSucc_lt_last _).ne
    · simp only [h1, h2, dif_neg, not_false_eq_true] at hcol
      have := hcol' ⟨e, h1⟩ ⟨e', h2⟩ (fun h => hne (congrArg Subtype.val h)) (Fin.castSucc_injective _ hcol)
      exact this

lemma card_sigma_fst {α : Type} [Fintype α] (m : α → ℕ) (a : α) :
    #(univ.filter fun p : (Σ x, Fin (m x)) => p.1 = a) = m a := by
  rw [card_filter]
  rw [Fintype.sum_sigma]
  simp only [sum_boole, Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- S3: bipartite multigraph of maximum degree at most `k` has a proper `k`-edge-colouring. -/
theorem s3_edge_colouring {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
    (l : E → X) (r : E → Y) (k : ℕ)
    (hl : ∀ x, #(univ.filter fun e => l e = x) ≤ k) (hr : ∀ y, #(univ.filter fun e => r e = y) ≤ k) :
    ∃ col : E → Fin k, ∀ e e', e ≠ e' → col e = col e' → l e ≠ l e' ∧ r e ≠ r e' := by
  obtain ⟨dX, hdX⟩ : ∃ dX : X → ℕ, ∀ x, dX x = #(univ.filter fun e => l e = x) := ⟨_, fun _ => rfl⟩
  obtain ⟨dY, hdY⟩ : ∃ dY : Y → ℕ, ∀ y, dY y = #(univ.filter fun e => r e = y) := ⟨_, fun _ => rfl⟩
  let l' : (E ⊕ E ⊕ (Σ x : X, Fin (k - dX x)) ⊕ (Σ y : Y, Fin (k - dY y))) → X ⊕ Y := fun e' => match e' with
    | .inl e => .inl (l e)
    | .inr (.inl e) => .inr (r e)
    | .inr (.inr (.inl p)) => .inl p.1
    | .inr (.inr (.inr p)) => .inr p.1
  let r' : (E ⊕ E ⊕ (Σ x : X, Fin (k - dX x)) ⊕ (Σ y : Y, Fin (k - dY y))) → Y ⊕ X := fun e' => match e' with
    | .inl e => .inl (r e)
    | .inr (.inl e) => .inr (l e)
    | .inr (.inr (.inl p)) => .inr p.1
    | .inr (.inr (.inr p)) => .inl p.1
  have hcard : Fintype.card (X ⊕ Y) = Fintype.card (Y ⊕ X) := by simp [add_comm]
  have hx : ∀ x, dX x ≤ k := fun x => by rw [hdX]; exact hl x
  have hy : ∀ y, dY y ≤ k := fun y => by rw [hdY]; exact hr y
  have hl' : ∀ v, #(univ.filter fun e' => l' e' = v) = k := by
    rintro (x | y)
    · simp only [card_filter, Fintype.sum_sum_type, l']
      simp
      rw [card_sigma_fst, ← hdX x]; have := hx x; omega
    · simp only [card_filter, Fintype.sum_sum_type, l']
      simp
      rw [card_sigma_fst, ← hdY y]; have := hy y; omega
  have hr' : ∀ v, #(univ.filter fun e' => r' e' = v) = k := by
    rintro (y | x)
    · simp only [card_filter, Fintype.sum_sum_type, r']
      simp
      rw [card_sigma_fst, ← hdY y]; have := hy y; omega
    · simp only [card_filter, Fintype.sum_sum_type, r']
      simp
      rw [card_sigma_fst, ← hdX x]; have := hx x; omega
  obtain ⟨col, hcol⟩ := regular_col k _ _ (E ⊕ E ⊕ (Σ x : X, Fin (k - dX x)) ⊕ (Σ y : Y, Fin (k - dY y))) l' r' hcard (fun x => by convert hl' x) (fun y => by convert hr' y)
  refine ⟨fun e => col (.inl e), fun e e' hne hc => ?_⟩
  have := hcol (.inl e) (.inl e') (fun h => hne (Sum.inl_injective h)) hc
  simpa [l', r'] using this

end S3

/-! ## 3. T3: cube exchange lemma -/

end T8
end

end OverfullExplicit.Palette
