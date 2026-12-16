import Mathlib

/-!
# Flow absorber, part F1–F2: integral unit-capacity flows and circulation decomposition

A standalone library on finite multidigraphs.  The arcs are the elements of a `Finset α`;
an arc `a` runs from `tl a` to `hd a` (loops allowed, harmless).  Every arc has capacity one,
so an integral flow is a sub-`Finset` of arcs.

* **F1** (`gale`): Gale's feasibility theorem for unit capacities.  If a demand `b : V → ℤ`
  sums to zero and every set `S` satisfies `∑_{S} b ≤ δ⁺(S)`, then there is a set of arcs
  `F ⊆ E` with net out-flow exactly `b` at every vertex.  The proof is by induction on the arc
  set (delete an arc, or force it); when both fail, two tight sets violate submodularity of
  `δ⁺`.  No paths are needed.
* **F2** (`circ_split`, `circ_decomp`): an integral circulation `0 ≤ F ≤ k+1` contains a
  `0/1` circulation `g` with `F − g ≤ k` (Hoffman, obtained from F1 with the forced arcs
  `F = k+1`), hence `F` splits into `k` unit circulations.
* **Flow-absorber interface** (`route`, `route_expander`): per-label unit flows for demands in
  `{-1,0,1}`, plus a decomposition of their sum into `|D|` unit circulations with exactly the
  same arc multiplicities.  Also: cut condition from out-expansion of an Eulerian digraph, and
  Eulerian-ness of a union of permutations (`perm_net_zero`).
-/

namespace OverfullExplicit.Palette.Flow

open Finset

section Defs

variable {V α : Type*} [DecidableEq V]

/-- weighted out-flow of `S` along the arcs of `E` -/
def wout (tl hd : α → V) (E : Finset α) (w : α → ℤ) (S : Finset V) : ℤ :=
  ∑ a ∈ E, if tl a ∈ S ∧ hd a ∉ S then w a else 0

/-- weighted in-flow of `S` along the arcs of `E` -/
def win (tl hd : α → V) (E : Finset α) (w : α → ℤ) (S : Finset V) : ℤ :=
  ∑ a ∈ E, if hd a ∈ S ∧ tl a ∉ S then w a else 0

/-- weighted net out-flow at `z` (out minus in) -/
def wnet (tl hd : α → V) (E : Finset α) (w : α → ℤ) (z : V) : ℤ :=
  ∑ a ∈ E, ((if tl a = z then w a else 0) - (if hd a = z then w a else 0))

/-- `δ⁺(S)`: number of arcs of `E` leaving `S` -/
def cut (tl hd : α → V) (E : Finset α) (S : Finset V) : ℤ := wout tl hd E (fun _ => 1) S

/-- net out-flow at `z` of the 0/1 flow `F` (out-degree minus in-degree in `F`) -/
def net (tl hd : α → V) (F : Finset α) (z : V) : ℤ := wnet tl hd F (fun _ => 1) z

variable (tl hd : α → V)

theorem sum_wnet (E : Finset α) (w : α → ℤ) (S : Finset V) :
    ∑ z ∈ S, wnet tl hd E w z = wout tl hd E w S - win tl hd E w S := by
  unfold wnet wout win
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  by_cases h1 : tl a ∈ S <;> by_cases h2 : hd a ∈ S <;> simp [h1, h2]

theorem net_empty (z : V) : net tl hd (∅ : Finset α) z = 0 := by simp [net, wnet]

variable [DecidableEq α]

theorem net_insert {F : Finset α} {a : α} (ha : a ∉ F) (z : V) :
    net tl hd (insert a F) z =
      net tl hd F z + (if tl a = z then 1 else 0) - (if hd a = z then 1 else 0) := by
  unfold net wnet
  rw [Finset.sum_insert ha]; ring

theorem cut_insert {E : Finset α} {a : α} (ha : a ∉ E) (S : Finset V) :
    cut tl hd (insert a E) S = cut tl hd E S + (if tl a ∈ S ∧ hd a ∉ S then 1 else 0) := by
  unfold cut wout
  rw [Finset.sum_insert ha]; ring

theorem wnet_union {A B : Finset α} (h : Disjoint A B) (w : α → ℤ) (z : V) :
    wnet tl hd (A ∪ B) w z = wnet tl hd A w z + wnet tl hd B w z := by
  unfold wnet; rw [Finset.sum_union h]

/-- restricting weights to a subset `G ⊆ E` -/
theorem wnet_subset {G E : Finset α} (hGE : G ⊆ E) (w : α → ℤ) (z : V) :
    wnet tl hd E (fun a => if a ∈ G then w a else 0) z = wnet tl hd G w z := by
  unfold wnet
  rw [← Finset.sum_subset hGE]
  · exact Finset.sum_congr rfl fun a ha => by simp [ha]
  · intro a _ ha; simp [ha]

omit [DecidableEq α] in
theorem wnet_sub (E : Finset α) (w₁ w₂ : α → ℤ) (z : V) :
    wnet tl hd E (fun a => w₁ a - w₂ a) z = wnet tl hd E w₁ z - wnet tl hd E w₂ z := by
  unfold wnet; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> ring

omit [DecidableEq α] in
theorem wnet_sum {ι : Type*} (E : Finset α) (R : Finset ι) (w : ι → α → ℤ) (z : V) :
    wnet tl hd E (fun a => ∑ l ∈ R, w l a) z = ∑ l ∈ R, wnet tl hd E (w l) z := by
  unfold wnet; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Finset.sum_sub_distrib]
  split_ifs <;> simp

omit [DecidableEq α] in
theorem cut_eq_card (E : Finset α) (S : Finset V) :
    cut tl hd E S = ((E.filter fun a => tl a ∈ S ∧ hd a ∉ S).card : ℤ) := by
  unfold cut wout; rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]; simp

omit [DecidableEq α] in
theorem net_eq_card (F : Finset α) (z : V) :
    net tl hd F z =
      ((F.filter fun a => tl a = z).card : ℤ) - ((F.filter fun a => hd a = z).card : ℤ) := by
  unfold net wnet
  rw [Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_ite]; simp

end Defs

/-! ## F1: Gale's theorem for unit capacities -/

section Gale

variable {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α] (tl hd : α → V)

omit [Fintype V] [DecidableEq α] in
/-- submodularity of `δ⁺` -/
theorem cut_submod (E : Finset α) (S₁ S₂ : Finset V) :
    cut tl hd E (S₁ ∩ S₂) + cut tl hd E (S₁ ∪ S₂) ≤ cut tl hd E S₁ + cut tl hd E S₂ := by
  unfold cut wout
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases h1 : tl a ∈ S₁ <;> by_cases h2 : tl a ∈ S₂ <;> by_cases h3 : hd a ∈ S₁ <;>
    by_cases h4 : hd a ∈ S₂ <;> simp [h1, h2, h3, h4]

/-- **F1. Gale's feasibility theorem, unit capacities.**  If `b` sums to zero and
`∑_{z∈S} b z ≤ δ⁺_E(S)` for every `S`, some `F ⊆ E` has net out-flow `b`. -/
theorem gale (E : Finset α) (b : V → ℤ) (hsum : ∑ z, b z = 0)
    (hcut : ∀ S : Finset V, ∑ z ∈ S, b z ≤ cut tl hd E S) :
    ∃ F ⊆ E, ∀ z, net tl hd F z = b z := by
  induction E using Finset.induction_on generalizing b with
  | empty =>
    have hle : ∀ z ∈ (Finset.univ : Finset V), b z ≤ 0 := by
      intro z _
      have := hcut {z}
      simpa [cut, wout] using this
    have h0 := (Finset.sum_eq_zero_iff_of_nonpos hle).1 hsum
    exact ⟨∅, le_rfl, fun z => by rw [net_empty, h0 z (Finset.mem_univ z)]⟩
  | @insert a E ha ih =>
    -- indicator shorthands
    by_cases hdel : ∀ S : Finset V, ∑ z ∈ S, b z ≤ cut tl hd E S
    · obtain ⟨F, hF, hnet⟩ := ih b hsum hdel
      exact ⟨F, hF.trans (Finset.subset_insert _ _), hnet⟩
    set b' : V → ℤ := fun z => b z - (if tl a = z then 1 else 0) + (if hd a = z then 1 else 0)
      with hb'
    have hS' : ∀ S : Finset V, ∑ z ∈ S, b' z =
        ∑ z ∈ S, b z - (if tl a ∈ S then 1 else 0) + (if hd a ∈ S then 1 else 0) := by
      intro S
      simp only [hb', Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq]
    by_cases hforce : ∀ S : Finset V, ∑ z ∈ S, b' z ≤ cut tl hd E S
    · have hsum' : ∑ z, b' z = 0 := by
        rw [hS' Finset.univ, hsum]; simp
      obtain ⟨F, hF, hnet⟩ := ih b' hsum' hforce
      have haF : a ∉ F := fun h => ha (hF h)
      refine ⟨insert a F, Finset.insert_subset_insert _ hF, fun z => ?_⟩
      rw [net_insert tl hd haF, hnet z, hb']; ring
    exfalso
    push Not at hdel hforce
    obtain ⟨S₁, h₁⟩ := hdel
    obtain ⟨S₂, h₂⟩ := hforce
    rw [hS'] at h₂
    have g1 := hcut S₁
    have g2 := hcut S₂
    have gi := hcut (S₁ ∩ S₂)
    have gu := hcut (S₁ ∪ S₂)
    rw [cut_insert tl hd ha] at g1 g2 gi gu
    have hsub := cut_submod tl hd E S₁ S₂
    have hui := Finset.sum_union_inter (s₁ := S₁) (s₂ := S₂) (f := b)
    simp only [Finset.mem_inter, Finset.mem_union] at gi gu
    by_cases p1 : tl a ∈ S₁ <;> by_cases p2 : tl a ∈ S₂ <;> by_cases q1 : hd a ∈ S₁ <;>
      by_cases q2 : hd a ∈ S₂ <;> simp only [p1, p2, q1, q2] at g1 g2 gi gu h₂ <;>
      simp at g1 g2 gi gu h₂ <;> linarith

end Gale

/-! ## Expansion and the cut condition -/

section Expansion

variable {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α] (tl hd : α → V)

omit [DecidableEq α] in
theorem win_eq_wout_compl (E : Finset α) (w : α → ℤ) (S : Finset V) :
    win tl hd E w S = wout tl hd E w Sᶜ := by
  unfold win wout
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [and_comm]

omit [DecidableEq α] in
/-- In an Eulerian arc set (`net = 0` everywhere), `δ⁺(S) = δ⁺(Sᶜ)`. -/
theorem cut_compl (E : Finset α) (hE : ∀ z, net tl hd E z = 0) (S : Finset V) :
    cut tl hd E S = cut tl hd E Sᶜ := by
  have h := sum_wnet tl hd E (fun _ => 1) S
  have h0 : ∑ z ∈ S, wnet tl hd E (fun _ => 1) z = 0 :=
    Finset.sum_eq_zero fun z _ => hE z
  rw [h0, win_eq_wout_compl] at h
  unfold cut; linarith

omit [DecidableEq α] in
/-- Out-expansion of every set of size at most `|V|/2` in an Eulerian digraph gives
`δ⁺(S) ≥ min(|S|, |V| − |S|)` for every `S`. -/
theorem cut_min_of_expansion (E : Finset α) (hE : ∀ z, net tl hd E z = 0)
    (hexp : ∀ S : Finset V, 2 * S.card ≤ Fintype.card V → (S.card : ℤ) ≤ cut tl hd E S)
    (S : Finset V) :
    min (S.card : ℤ) ((Fintype.card V : ℤ) - S.card) ≤ cut tl hd E S := by
  by_cases h : 2 * S.card ≤ Fintype.card V
  · exact (min_le_left _ _).trans (hexp S h)
  · have hc := Finset.card_compl S
    have h2 : 2 * Sᶜ.card ≤ Fintype.card V := by
      have := Finset.card_le_univ S
      omega
    have := hexp Sᶜ h2
    rw [cut_compl tl hd E hE S]
    refine (min_le_right _ _).trans ?_
    rw [hc, Nat.cast_sub (Finset.card_le_univ S)] at this
    exact this

/-- A demand with values in `{-1,0,1}` summing to zero satisfies
`∑_S b ≤ min(|S|, |V| − |S|)`. -/
theorem demand_le_min (b : V → ℤ) (hb : ∀ z, |b z| ≤ 1) (hsum : ∑ z, b z = 0)
    (S : Finset V) :
    ∑ z ∈ S, b z ≤ min (S.card : ℤ) ((Fintype.card V : ℤ) - S.card) := by
  have hup : ∀ T : Finset V, ∑ z ∈ T, b z ≤ T.card := by
    intro T
    have := Finset.sum_le_sum (s := T) (fun z _ => (abs_le.1 (hb z)).2)
    simpa using this
  have hlo : ∀ T : Finset V, -(T.card : ℤ) ≤ ∑ z ∈ T, b z := by
    intro T
    have := Finset.sum_le_sum (s := T) (fun z _ => (abs_le.1 (hb z)).1)
    simpa using this
  refine le_min (hup S) ?_
  have hc : ∑ z ∈ S, b z + ∑ z ∈ Sᶜ, b z = ∑ z, b z := Finset.sum_add_sum_compl S b
  have h1 := hlo Sᶜ
  rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ S)] at h1
  linarith

omit [Fintype V] [DecidableEq α] in
/-- Removing loops changes neither `net` nor `cut`. -/
theorem net_filter_loop (E : Finset α) (z : V) :
    net tl hd (E.filter fun a => tl a ≠ hd a) z = net tl hd E z := by
  unfold net wnet
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h1 h2 h3 <;> simp_all

omit [Fintype V] [DecidableEq α] in
theorem cut_filter_loop (E : Finset α) (S : Finset V) :
    cut tl hd (E.filter fun a => tl a ≠ hd a) S = cut tl hd E S := by
  unfold cut wout
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h1 h2 <;> simp_all

/-- A union of `m` permutations (arcs `(i, z) : z → π i z`) is Eulerian. -/
theorem perm_net_zero {m : ℕ} (π : Fin m → Equiv.Perm V) (z : V) :
    net (fun p : Fin m × V => p.2) (fun p => π p.1 p.2) Finset.univ z = 0 := by
  unfold net wnet
  rw [Finset.sum_sub_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h2 : (∑ y : V, if π i y = z then (1 : ℤ) else 0) = 1 := by
    rw [← Equiv.sum_comp (π i).symm]
    simp
  simp only at h2 ⊢
  rw [h2]; simp

end Expansion

/-! ## F2: circulation rounding and decomposition -/

section Circ

variable {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α] (tl hd : α → V)

/-- **F2, one rounding step (Hoffman).**  An integral circulation `F` on `E` with
`0 ≤ F ≤ k + 1` contains a 0/1 circulation `g ⊆ E` with `g ≤ F ≤ k + g`. -/
theorem circ_split (E : Finset α) (F : α → ℤ) (k : ℕ)
    (hF : ∀ a ∈ E, 0 ≤ F a ∧ F a ≤ k + 1) (hc : ∀ z, wnet tl hd E F z = 0) :
    ∃ g ⊆ E, (∀ z, net tl hd g z = 0) ∧
      ∀ a ∈ E, (if a ∈ g then 1 else 0) ≤ F a ∧ F a ≤ k + (if a ∈ g then 1 else 0) := by
  set L := E.filter fun a => F a = k + 1 with hL
  set M := E.filter fun a => 1 ≤ F a ∧ F a ≤ k with hM
  set b : V → ℤ := fun z => -net tl hd L z with hb
  have hsum : ∑ z, b z = 0 := by
    simp only [hb, Finset.sum_neg_distrib, net]
    rw [sum_wnet]; simp [wout, win]
  have hcut : ∀ S : Finset V, ∑ z ∈ S, b z ≤ cut tl hd M S := by
    intro S
    simp only [hb, Finset.sum_neg_distrib, net]
    rw [sum_wnet]
    -- the circulation balances `F` across `S`
    have h0 := sum_wnet tl hd E F S
    rw [Finset.sum_eq_zero fun z _ => hc z] at h0
    have hin : ((k : ℤ) + 1) * win tl hd L (fun _ => 1) S ≤ win tl hd E F S := by
      unfold win; rw [hL, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha => ?_
      obtain ⟨h0, h1⟩ := hF a ha
      split_ifs <;> nlinarith
    have hout : wout tl hd E F S ≤
        ((k : ℤ) + 1) * (wout tl hd L (fun _ => 1) S + cut tl hd M S) := by
      unfold cut wout; rw [hL, hM, Finset.sum_filter, Finset.sum_filter,
        ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha => ?_
      obtain ⟨h0, h1⟩ := hF a ha
      split_ifs <;> first | nlinarith | omega
    have hk : (0 : ℤ) < k + 1 := by positivity
    have : ((k : ℤ) + 1) * win tl hd L (fun _ => 1) S ≤
        ((k : ℤ) + 1) * (wout tl hd L (fun _ => 1) S + cut tl hd M S) := by linarith
    have := le_of_mul_le_mul_left this hk
    linarith
  obtain ⟨G, hGM, hG⟩ := gale tl hd M b hsum hcut
  have hdisj : Disjoint L G := by
    rw [Finset.disjoint_left]
    intro a haL haG
    have h1 := (Finset.mem_filter.1 haL).2
    have h2 := (Finset.mem_filter.1 (hGM haG)).2
    omega
  refine ⟨L ∪ G, Finset.union_subset (Finset.filter_subset _ _)
    (hGM.trans (Finset.filter_subset _ _)), fun z => ?_, fun a ha => ?_⟩
  · unfold net; rw [wnet_union tl hd hdisj]
    have := hG z; simp only [hb, net] at this; linarith
  · have := hF a ha
    by_cases haL : a ∈ L
    · have : F a = k + 1 := (Finset.mem_filter.1 haL).2
      simp [haL]; omega
    · have hne : F a ≠ k + 1 := fun h => haL (Finset.mem_filter.2 ⟨ha, h⟩)
      by_cases haG : a ∈ G
      · have := (Finset.mem_filter.1 (hGM haG)).2
        simp [haL, haG]; omega
      · simp [haL, haG]; omega

/-- **F2. Decomposition into unit circulations.**  An integral circulation `F` on `E` with
`0 ≤ F ≤ |D|` is the sum of `|D|` unit-capacity circulations `g j ⊆ E`, `j ∈ D`:
every arc `a ∈ E` lies in exactly `F a` of them. -/
theorem circ_decomp {κ : Type*} [DecidableEq κ] (E : Finset α) (D : Finset κ) (F : α → ℤ)
    (hF : ∀ a ∈ E, 0 ≤ F a ∧ F a ≤ D.card) (hc : ∀ z, wnet tl hd E F z = 0) :
    ∃ g : κ → Finset α, (∀ j, g j ⊆ E) ∧ (∀ j z, net tl hd (g j) z = 0) ∧
      ∀ a ∈ E, ((D.filter fun j => a ∈ g j).card : ℤ) = F a := by
  induction D using Finset.induction_on generalizing F with
  | empty =>
    refine ⟨fun _ => ∅, fun _ => Finset.empty_subset _, fun _ z => net_empty tl hd z,
      fun a ha => ?_⟩
    have := hF a ha; simp at this ⊢; omega
  | @insert d D hd' ih =>
    rw [Finset.card_insert_of_notMem hd'] at hF
    obtain ⟨g₀, hg₀E, hg₀, hg₀F⟩ := circ_split tl hd E F D.card (by
      intro a ha; have := hF a ha; push_cast at this; exact this) hc
    set F' : α → ℤ := fun a => F a - (if a ∈ g₀ then 1 else 0) with hF'
    have hF'b : ∀ a ∈ E, 0 ≤ F' a ∧ F' a ≤ D.card := by
      intro a ha; have := hg₀F a ha; simp only [hF']; constructor <;> linarith [this.1, this.2]
    have hc' : ∀ z, wnet tl hd E F' z = 0 := by
      intro z
      rw [hF', wnet_sub, hc z, wnet_subset tl hd hg₀E]
      have := hg₀ z; unfold net at this; rw [this]; simp
    obtain ⟨g, hgE, hg, hgF⟩ := ih F' hF'b hc'
    refine ⟨fun j => if j = d then g₀ else g j, fun j => ?_, fun j z => ?_, fun a ha => ?_⟩
    · dsimp only; split_ifs; exacts [hg₀E, hgE j]
    · dsimp only; split_ifs; exacts [hg₀ z, hg j z]
    · have hfilt : (D.filter fun j => a ∈ (if j = d then g₀ else g j)) =
          D.filter fun j => a ∈ g j := by
        refine Finset.filter_congr fun j hj => ?_
        have : j ≠ d := fun h => hd' (h ▸ hj)
        simp [this]
      rw [Finset.filter_insert]; simp only [hfilt, ↓reduceIte]
      have := hgF a ha
      by_cases hag : a ∈ g₀
      · rw [if_pos hag, Finset.card_insert_of_notMem (fun h => hd' (Finset.mem_filter.1 h).1)]
        push_cast; rw [this, hF']; simp [hag]
      · rw [if_neg hag, this, hF']; simp [hag]

end Circ

/-! ## Flow absorber interface: label flows plus the cancelling dummy circulations -/

section Route

variable {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α] (tl hd : α → V)

/-- **Routing lemma (F1 + F2).**  Real labels `R`, dummy labels `D` with
`|R| ≤ |D|`, per-label demands `b l` satisfying the cut condition on `E` and cancelling at
every vertex (`∑_{l∈R} b l z = 0`, the balance of the selected input `J`).  Then there are
unit flows `f l ⊆ E` with net out-flow `b l`, and unit circulations `g j ⊆ E` (`j ∈ D`) such
that every arc of `E` carries exactly as many dummy circulations as real flows. -/
theorem route {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (E : Finset α) (R : Finset ι)
    (D : Finset κ) (hRD : R.card ≤ D.card) (b : ι → V → ℤ)
    (hsum : ∀ l ∈ R, ∑ z, b l z = 0)
    (hcut : ∀ l ∈ R, ∀ S : Finset V, ∑ z ∈ S, b l z ≤ cut tl hd E S)
    (hbal : ∀ z, ∑ l ∈ R, b l z = 0) :
    ∃ f : ι → Finset α, ∃ g : κ → Finset α,
      (∀ l, f l ⊆ E) ∧ (∀ l ∈ R, ∀ z, net tl hd (f l) z = b l z) ∧
      (∀ j, g j ⊆ E) ∧ (∀ j z, net tl hd (g j) z = 0) ∧
      ∀ a ∈ E, (D.filter fun j => a ∈ g j).card = (R.filter fun l => a ∈ f l).card := by
  have hex : ∀ l, ∃ F ⊆ E, l ∈ R → ∀ z, net tl hd F z = b l z := by
    intro l
    by_cases hl : l ∈ R
    · obtain ⟨F, hF, h⟩ := gale tl hd E (b l) (hsum l hl) (hcut l hl)
      exact ⟨F, hF, fun _ => h⟩
    · exact ⟨∅, Finset.empty_subset _, fun h => absurd h hl⟩
  choose f hfE hf using hex
  set F : α → ℤ := fun a => ∑ l ∈ R, (fun a => if a ∈ f l then (1 : ℤ) else 0) a with hFdef
  have hFcard : ∀ a, F a = ((R.filter fun l => a ∈ f l).card : ℤ) := by
    intro a; simp [hFdef]
  have hc : ∀ z, wnet tl hd E F z = 0 := by
    intro z
    rw [hFdef, wnet_sum]
    refine (Finset.sum_congr rfl fun l hl => ?_).trans (hbal z)
    rw [wnet_subset tl hd (hfE l)]
    exact hf l hl z
  have hFb : ∀ a ∈ E, 0 ≤ F a ∧ F a ≤ D.card := by
    intro a _
    rw [hFcard]
    exact ⟨by positivity, by exact_mod_cast (Finset.card_filter_le _ _).trans hRD⟩
  obtain ⟨g, hgE, hg, hgF⟩ := circ_decomp tl hd E D F hFb hc
  refine ⟨f, g, hfE, hf, hgE, hg, fun a ha => ?_⟩
  have := hgF a ha
  rw [hFcard] at this
  exact_mod_cast this

/-- **Routing lemma, expander form.**  As `route`, with the cut condition supplied by
an Eulerian arc set that out-expands every set of size `≤ |V|/2`, and demands in `{-1,0,1}`. -/
theorem route_expander {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (E : Finset α)
    (hE : ∀ z, net tl hd E z = 0)
    (hexp : ∀ S : Finset V, 2 * S.card ≤ Fintype.card V → (S.card : ℤ) ≤ cut tl hd E S)
    (R : Finset ι) (D : Finset κ) (hRD : R.card ≤ D.card) (b : ι → V → ℤ)
    (hb : ∀ l ∈ R, ∀ z, |b l z| ≤ 1) (hsum : ∀ l ∈ R, ∑ z, b l z = 0)
    (hbal : ∀ z, ∑ l ∈ R, b l z = 0) :
    ∃ f : ι → Finset α, ∃ g : κ → Finset α,
      (∀ l, f l ⊆ E) ∧ (∀ l ∈ R, ∀ z, net tl hd (f l) z = b l z) ∧
      (∀ j, g j ⊆ E) ∧ (∀ j z, net tl hd (g j) z = 0) ∧
      ∀ a ∈ E, (D.filter fun j => a ∈ g j).card = (R.filter fun l => a ∈ f l).card :=
  route tl hd E R D hRD b hsum
    (fun l hl S => (demand_le_min (b l) (hb l hl) (hsum l hl) S).trans
      (cut_min_of_expansion tl hd E hE hexp S)) hbal

end Route

end OverfullExplicit.Palette.Flow
