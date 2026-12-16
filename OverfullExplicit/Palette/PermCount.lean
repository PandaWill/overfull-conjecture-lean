import Mathlib

/-!
# Flow absorber, part PC: random permutations by counting

Counting tools shared by the expansion lemma (F3, `Expand.lean`) and the link gadgets
(F5, `HallGadget.lean`).  No probability: every random statement is a count
bad tuples < all tuples.

* `fib S T`: the permutations mapping `S` onto `T`.  All fibres over sets of the same size
  have the same size, and `#(fib S T) * C(n, s) = n!` (`card_fib_mul`).  This is the
  hypergeometric law of the image of a fixed `s`-set under a uniform permutation.
* `choose_le_of_le_half`: `C(n, c) ≤ C(n, k)` for `c ≤ k ≤ n/2` (binomial monotonicity).
* `card_pairs_le`: pairs `(A, B)` of equal-size subsets of size `< s`.
* `exists_not_of_card_lt`: bad tuples fewer than all tuples gives a good tuple.
-/

namespace OverfullExplicit.Palette.PermCount

open Finset

section Fib

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- the permutations mapping `S` onto `T` -/
def fib (S T : Finset V) : Finset (Equiv.Perm V) :=
  univ.filter fun σ => S.map σ.toEmbedding = T

lemma mem_fib {S T : Finset V} {σ : Equiv.Perm V} : σ ∈ fib S T ↔ S.map σ.toEmbedding = T := by
  simp [fib]

/-- two finsets of the same size are moved onto each other by some permutation -/
lemma exists_perm_map (T T' : Finset V) (h : #T = #T') :
    ∃ τ : Equiv.Perm V, T.map τ.toEmbedding = T' := by
  let e : {x // x ∈ T} ≃ {x // x ∈ T'} := Finset.equivOfCardEq h
  refine ⟨Equiv.extendSubtype e, ?_⟩
  ext y
  simp only [mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [Equiv.extendSubtype_apply_of_mem e a ha]
    exact (e ⟨a, ha⟩).2
  · intro hy
    refine ⟨(e.symm ⟨y, hy⟩ : V), (e.symm ⟨y, hy⟩).2, ?_⟩
    rw [Equiv.extendSubtype_apply_of_mem e _ (e.symm ⟨y, hy⟩).2]
    simp

omit [Fintype V] [DecidableEq V] in
lemma map_mul (S : Finset V) (τ σ : Equiv.Perm V) :
    S.map (τ * σ).toEmbedding = (S.map σ.toEmbedding).map τ.toEmbedding := by
  rw [Finset.map_map]; rfl

lemma card_fib_le (S T T' : Finset V) (h : #T = #T') : #(fib S T) ≤ #(fib S T') := by
  obtain ⟨τ, hτ⟩ := exists_perm_map T T' h
  refine Finset.card_le_card_of_injOn (fun σ => τ * σ) ?_ ?_
  · intro σ hσ
    simp only [mem_coe, mem_fib] at hσ ⊢
    rw [map_mul, hσ, hτ]
  · intro a _ b _ hab
    exact mul_left_cancel hab

lemma card_fib_eq (S T T' : Finset V) (h : #T = #T') : #(fib S T) = #(fib S T') :=
  le_antisymm (card_fib_le S T T' h) (card_fib_le S T' T h.symm)

/-- the hypergeometric fibre count: `#(fib S T) · C(n, s) = n!` -/
lemma card_fib_mul (S T : Finset V) (h : #T = #S) :
    #(fib S T) * (Fintype.card V).choose #S = (Fintype.card V).factorial := by
  have hmaps : Set.MapsTo (fun σ : Equiv.Perm V => S.map σ.toEmbedding) ↑(univ : Finset (Equiv.Perm V))
      ↑(powersetCard #S (univ : Finset V)) := by
    intro σ _
    simp
  have := Finset.card_eq_sum_card_fiberwise hmaps
  rw [card_univ, Fintype.card_perm] at this
  rw [this]
  have hconst : ∀ T' ∈ powersetCard #S (univ : Finset V),
      #(univ.filter fun σ : Equiv.Perm V => S.map σ.toEmbedding = T') = #(fib S T) := by
    intro T' hT'
    rw [mem_powersetCard] at hT'
    exact card_fib_eq S T' T (hT'.2.trans h.symm)
  rw [Finset.sum_congr rfl hconst, sum_const, card_powersetCard, card_univ, smul_eq_mul,
    mul_comm]

end Fib

section Binom

/-- binomial monotonicity below the middle -/
lemma choose_le_of_le_half {n c k : ℕ} (hck : c ≤ k) (hk : 2 * k ≤ n) :
    n.choose c ≤ n.choose k := by
  induction k with
  | zero => rw [Nat.le_zero.mp hck]
  | succ k ih =>
    rcases Nat.lt_or_ge c (k + 1) with h | h
    · have h1 := ih (by omega) (by omega)
      have h2 : n.choose k ≤ n.choose (k + 1) :=
        Nat.choose_le_succ_of_lt_half_left (by omega)
      exact h1.trans h2
    · rw [le_antisymm hck h]

variable {β : Type*} [DecidableEq β]

/-- pairs of subsets of `U` and `W` with the same size `< s` -/
def pairs (U W : Finset β) (s : ℕ) : Finset (Finset β × Finset β) :=
  (range s).biUnion fun c => powersetCard c U ×ˢ powersetCard c W

lemma mem_pairs {U W : Finset β} {s : ℕ} {A B : Finset β} (hA : A ⊆ U) (hB : B ⊆ W)
    (hAB : #A = #B) (hs : #A < s) : (A, B) ∈ pairs U W s := by
  simp only [pairs, mem_biUnion, mem_range, mem_product, mem_powersetCard]
  exact ⟨#A, hs, ⟨hA, rfl⟩, ⟨hB, hAB.symm⟩⟩

lemma card_pairs_le (U W : Finset β) (s : ℕ) :
    #(pairs U W s) ≤ ∑ c ∈ range s, (#U).choose c * (#W).choose c := by
  refine card_biUnion_le.trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [card_product, card_powersetCard, card_powersetCard]

/-- the sum over `c < s` is at most `s` times its last term, below the middle -/
lemma sum_choose_mul_le {a b s : ℕ} (hs : 1 ≤ s) (ha : 2 * (s - 1) ≤ a) (hb : 2 * (s - 1) ≤ b) :
    ∑ c ∈ range s, a.choose c * b.choose c ≤ s * (a.choose (s - 1) * b.choose (s - 1)) := by
  calc ∑ c ∈ range s, a.choose c * b.choose c
      ≤ ∑ _c ∈ range s, a.choose (s - 1) * b.choose (s - 1) := by
        refine Finset.sum_le_sum fun c hc => ?_
        rw [mem_range] at hc
        exact Nat.mul_le_mul (choose_le_of_le_half (by omega) ha)
          (choose_le_of_le_half (by omega) hb)
    _ = s * (a.choose (s - 1) * b.choose (s - 1)) := by rw [sum_const, card_range, smul_eq_mul]

end Binom

section MapSub

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- permutations mapping `S` into `Y` -/
def mapsub (S Y : Finset V) : Finset (Equiv.Perm V) :=
  univ.filter fun σ => S.map σ.toEmbedding ⊆ Y

/-- exact count: `#mapsub S Y · C(n,|S|) = C(|Y|,|S|) · n!` -/
lemma card_mapsub_mul (S Y : Finset V) :
    #(mapsub S Y) * (Fintype.card V).choose #S = (#Y).choose #S * (Fintype.card V).factorial := by
  have hsplit : mapsub S Y = (powersetCard #S Y).biUnion (fib S) := by
    ext σ
    simp only [mapsub, mem_filter, mem_univ, true_and, mem_biUnion, mem_powersetCard, mem_fib]
    constructor
    · intro h; exact ⟨_, ⟨h, card_map _⟩, rfl⟩
    · rintro ⟨T, ⟨hT, _⟩, rfl⟩; exact hT
  have hdisj : (↑(powersetCard #S Y) : Set (Finset V)).PairwiseDisjoint (fib S) := by
    intro T _ T' _ hne
    rw [Function.onFun, disjoint_left]
    intro σ h1 h2
    rw [mem_fib] at h1 h2
    exact hne (h1.symm.trans h2)
  rw [hsplit, card_biUnion hdisj]
  have hc : ∀ T ∈ powersetCard #S Y, #(fib S T) = #(fib S S) := by
    intro T hT
    exact card_fib_eq S T S (mem_powersetCard.mp hT).2
  rw [sum_congr rfl hc, sum_const, card_powersetCard, smul_eq_mul, mul_assoc,
    card_fib_mul S S rfl]

/-- inverting the permutations does not change the count -/
lemma card_mapsub_inv (S Y : Finset V) :
    #(univ.filter fun σ : Equiv.Perm V => S.map σ⁻¹.toEmbedding ⊆ Y) = #(mapsub S Y) := by
  refine card_bij (fun σ _ => σ⁻¹) (fun σ hσ => ?_) (fun a _ b _ h => inv_injective h)
    (fun τ hτ => ⟨τ⁻¹, ?_, inv_inv τ⟩)
  · simp only [mem_filter, mem_univ, true_and] at hσ
    simpa [mapsub] using hσ
  · simp only [mapsub, mem_filter, mem_univ, true_and] at hτ ⊢
    simpa using hτ

end MapSub

section Bad

/-- bad tuples fewer than all tuples: a good tuple exists -/
lemma exists_not_of_card_lt {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (h : #(univ.filter P) < Fintype.card α) : ∃ a, ¬ P a := by
  by_contra hc
  push Not at hc
  have : univ.filter P = univ := Finset.filter_true_of_mem fun a _ => hc a
  rw [this, card_univ] at h
  exact lt_irrefl _ h

end Bad

end OverfullExplicit.Palette.PermCount
