import OverfullExplicit.Leaves.RepairATwin

/-!
# Amplified repair: generation

The four-entry toggles along marked pairs generate every parity correction allowed by the column
sums (degree parity) and the merged-group row sums (the merged repair).  We correct the entries
`(c, i)` with `c ≠ c₀` and `i` not the representative of its group one at a time, with the toggle
`(i, rep i) × (c, c₀)`; the rest then follows from the column and group sums.
-/

namespace OverfullExplicit.Leaves.RepairA

open Finset Classical
open OverfullExplicit.Leaves.B1.B1
open OverfullExplicit.Leaves.Repair
open OverfullExplicit.Leaves.Repair.RepairD

noncomputable section

section Gen

variable {V : Type} [Fintype V] {G : SimpleGraph V} {part : V → Option (Fin 4)} {lam : V → Fin 4}
  {Δ : ℕ}

/-- the indicator of a label -/
def ind (l i : Fin 4) : ℕ := if l = i then 1 else 0

/-- the toggle of `(i,b), (j,b), (i,c), (j,c)` is available -/
def Tog (G : SimpleGraph V) (part : V → Option (Fin 4)) (Δ : ℕ) (i j : Fin 4) : Prop :=
  ∀ b c : Fin Δ, b ≠ c → ∀ g : V → V → Fin Δ, Col G g → ∃ g', Col G g' ∧ ∀ c' l,
    cnt G g' c' (fun v => part v = some l) % 2 =
      (cnt G g c' (fun v => part v = some l) +
        if c' = b ∨ c' = c then ind l i + ind l j else 0) % 2

lemma tog_refl (i : Fin 4) : Tog G part Δ i i := by
  intro b c _ g hg
  refine ⟨g, hg, fun c' l => ?_⟩
  split_ifs
  · rw [Nat.add_mod, show ind l i + ind l i = 2 * ind l i by ring, Nat.mul_mod_right, add_zero,
      Nat.mod_mod]
  · simp

lemma tog_symm {i j : Fin 4} (h : Tog G part Δ i j) : Tog G part Δ j i := by
  intro b c hbc g hg
  obtain ⟨g', hg', hp⟩ := h b c hbc g hg
  exact ⟨g', hg', fun c' l => by rw [hp c' l, add_comm (ind l i)]⟩

lemma tog_trans {i j k : Fin 4} (h1 : Tog G part Δ i j) (h2 : Tog G part Δ j k) :
    Tog G part Δ i k := by
  intro b c hbc g hg
  obtain ⟨g1, hg1, hp1⟩ := h1 b c hbc g hg
  obtain ⟨g2, hg2, hp2⟩ := h2 b c hbc g1 hg1
  refine ⟨g2, hg2, fun c' l => ?_⟩
  rw [hp2 c' l, Nat.add_mod, hp1 c' l]
  split_ifs
  · rw [← Nat.add_mod]
    have : cnt G g c' (fun v => part v = some l) + (ind l i + ind l j) + (ind l j + ind l k) =
        cnt G g c' (fun v => part v = some l) + (ind l i + ind l k) + 2 * ind l j := by ring
    rw [this, Nat.add_mul_mod_self_left]
  · simp

/-- the merged (group) parity -/
def MergedGood (G : SimpleGraph V) (part : V → Option (Fin 4)) (R : Fin 4 → Fin 4 → Prop)
    (p : Fin 4 → ℕ) (g : V → V → Fin Δ) : Prop :=
  ∀ c r, (∑ i ∈ univ.filter (fun i => RepairD.rep R i = r),
    (cnt G g c (fun v => part v = some i) + p i)) % 2 = 0

lemma sum_ind_group (R : Fin 4 → Fin 4 → Prop) (i r : Fin 4) :
    (∑ k ∈ univ.filter (fun k => RepairD.rep R k = r),
      (ind k i + ind k (RepairD.rep R i))) % 2 = 0 := by
  have hri : RepairD.rep R (RepairD.rep R i) = RepairD.rep R i :=
    (rep_eq_of_eqv R (eqv_rep R i)).symm
  rw [sum_add_distrib]
  simp only [ind, sum_ite_eq', mem_filter, mem_univ, true_and]
  rw [hri]
  split_ifs <;> simp

lemma sum_mod_congr {ι : Type} (s : Finset ι) (a b d : ι → ℕ) (h : ∀ k ∈ s, a k % 2 = (b k + d k) % 2) :
    (∑ k ∈ s, a k) % 2 = (∑ k ∈ s, b k + ∑ k ∈ s, d k) % 2 := by
  rw [Finset.sum_nat_mod, sum_congr rfl h, ← Finset.sum_nat_mod, sum_add_distrib]

/-- the number of wrong entries off the column `c₀` and off the representatives -/
def badN (G : SimpleGraph V) (part : V → Option (Fin 4)) (R : Fin 4 → Fin 4 → Prop) (p : Fin 4 → ℕ)
    (c0 : Fin Δ) (g : V → V → Fin Δ) : Finset (Fin Δ × Fin 4) :=
  univ.filter fun ci => ci.1 ≠ c0 ∧ RepairD.rep R ci.2 ≠ ci.2 ∧
    (cnt G g ci.1 (fun v => part v = some ci.2) + p ci.2) % 2 = 1

end Gen

end

end OverfullExplicit.Leaves.RepairA
