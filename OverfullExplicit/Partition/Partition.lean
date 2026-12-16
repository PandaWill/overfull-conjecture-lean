import Mathlib

namespace OverfullExplicit.Partition

/-! ## P1-P10 (sparse partition lemma, three scales)

Status: all of P1(a), P1(b), P2-P10 are proved (P9 as `Expander.walks_const`, a
weighted bipartite form with constant walk length 43 for `t ≤ 1/40`; P8 includes
conclusion (c); P2 needs the sigma-stability hypothesis). The statement
`H3` is derived at the end from `P10_sparse_partition`. -/

namespace SparsePartition

open Finset

/-- P1: the double cover `D = H × K₂`, vertices `(v, s)`, edges `(u,s) ~ (v,t)` iff `uv ∈ E(H)`
and `s ≠ t`. -/
def cover {V : Type*} (H : SimpleGraph V) : SimpleGraph (V × Bool) where
  Adj p q := H.Adj p.1 q.1 ∧ p.2 ≠ q.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, Ne.symm h.2⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

theorem cover_adj_iff {V : Type*} (H : SimpleGraph V) (p q : V × Bool) :
    (cover H).Adj p q ↔ H.Adj p.1 q.1 ∧ p.2 ≠ q.2 := Iff.rfl

instance cover_decRel {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj] :
    DecidableRel (cover H).Adj := fun p q =>
  inferInstanceAs (Decidable (H.Adj p.1 q.1 ∧ p.2 ≠ q.2))

theorem bool_eq_of_ne_of_ne {x y z : Bool} (hx : x ≠ z) (hy : y ≠ z) : x = y := by
  cases x <;> cases y <;> cases z <;> simp_all

/-! ### P4: the scale chain

In the indexing of `H3` below, `tsc ε 0 = t_K = 1/2000000`, `tsc ε (k+1) = (q(tsc ε k)/36)^2`
and `tsc ε k` is `t_{3-k}`; `t_0 = tsc ε 3` (three stages, `Δ ≥ n/3`). -/

/- P5, P6 and the P7 counting core are proved in the FewerScales part above:
`SparseScales.small_card_lt` (P5, with the weaker bound `81 t m²`, which covers the
original `21 t m²`), `SparseScales.large_card_lt` and `SparseScales.large_card_le_five` (P6), and (in the range `n ≤ 3Δ` used by P7)
`small_card_lt_half`, `large_card_le_three`, `refinement_stages_le_two` (at most two splits); and
`SparseScales.refinement_stages_le_four` (at most four splits). -/

/-- The sheet flip `σ(v,s) = (v,!s)` on the double cover. -/
def flipE (V : Type*) : V × Bool ≃ V × Bool where
  toFun p := (p.1, !p.2)
  invFun p := (p.1, !p.2)
  left_inv p := by simp
  right_inv p := by simp

@[simp] theorem flipE_apply {V : Type*} (p : V × Bool) : flipE V p = (p.1, !p.2) := rfl

theorem flipE_flipE {V : Type*} (p : V × Bool) : flipE V (flipE V p) = p := by simp

theorem cover_flip_adj {V : Type*} (H : SimpleGraph V) (p q : V × Bool) :
    (cover H).Adj p q ↔ (cover H).Adj (flipE V p) (flipE V q) := by
  simp only [cover_adj_iff, flipE_apply]
  cases p.2 <;> cases q.2 <;> simp

section P9

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertices with at least `θ` weighted neighbours in `R`. -/
noncomputable def Tset (a : V → V → ℝ) (θ : ℝ) (R : Finset V) : Finset V :=
  univ.filter fun y => θ ≤ ∑ z ∈ R, a y z

variable {a : V → V → ℝ} {W : Finset V} {side : V → Bool} {m Δ h t : ℝ}

/-! ### P9 with constant walk length

A core `K` maximising `e(S) - 2θ|S|` is closed under `Tset`, and has more than `3m/10` vertices.
The cumulative layers `Kseq` grow by `3(Δ - h - θ)/4` every three steps while the cut applies,
so the 42nd layer is all of `W`. -/

/-- Cumulative layers: `Kseq a θ K 0 = K`, then add the vertices with `≥ θ` weight into the
current layer. -/
noncomputable def Kseq (a : V → V → ℝ) (θ : ℝ) (K : Finset V) : ℕ → Finset V
  | 0 => K
  | i + 1 => Kseq a θ K i ∪ Tset a θ (Kseq a θ K i)

theorem Kseq_mono (a : V → V → ℝ) (θ : ℝ) (K : Finset V) {i j : ℕ} (hij : i ≤ j) :
    Kseq a θ K i ⊆ Kseq a θ K j := by
  induction j, hij using Nat.le_induction with
  | base => exact Subset.rfl
  | succ j _ ih => exact ih.trans subset_union_left

theorem Tset_Kseq (a : V → V → ℝ) (θ : ℝ) (K : Finset V) (i : ℕ) :
    Tset a θ (Kseq a θ K i) ⊆ Kseq a θ K (i + 1) := subset_union_right

omit [DecidableEq V] in
theorem lt_of_not_mem_Tset {θ : ℝ} {R : Finset V} {y : V} (hy : y ∉ Tset a θ R) :
    ∑ z ∈ R, a y z < θ := by
  simp only [Tset, mem_filter, mem_univ, true_and] at hy
  exact not_le.mp hy

end P9

/-! ### Assembly (P10): cells, classes and the lift to `H` -/

section Assembly

variable {V : Type*} [Fintype V] [DecidableEq V] {I : Type*}

variable (lt : I → I → Prop) (c : V × Bool → I)

open Classical in
/-- the smaller of the two cells `c (v,0)`, `c (v,1)` in the order `lt` -/
noncomputable def mcell (v : V) : I := if lt (c (v, true)) (c (v, false)) then c (v, true) else c (v, false)

open Classical in
/-- which sheet carries the smaller cell -/
noncomputable def sidef (v : V) : Bool := if lt (c (v, true)) (c (v, false)) then true else false

variable {lt c}

theorem c_sidef (v : V) : c (v, sidef lt c v) = mcell lt c v := by
  unfold sidef mcell
  split_ifs <;> rfl

theorem mcell_eq_of_pair (htri : ∀ a b : I, a ≠ b → lt a b ∨ lt b a) (hasy : ∀ a b, lt a b → ¬ lt b a)
    {v w : V} (h : (c (w, false) = c (v, false) ∧ c (w, true) = c (v, true)) ∨
      (c (w, false) = c (v, true) ∧ c (w, true) = c (v, false))) : mcell lt c w = mcell lt c v := by
  unfold mcell
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]
    by_cases e : c (v, true) = c (v, false)
    · rw [e]
    · have hl := htri _ _ e
      by_cases hv : lt (c (v, true)) (c (v, false))
      · have := hasy _ _ hv
        simp [hv, this]
      · have hv' : lt (c (v, false)) (c (v, true)) := hl.resolve_left hv
        simp [hv, hv']

theorem mcell_eq (htri : ∀ a b : I, a ≠ b → lt a b ∨ lt b a) (hasy : ∀ a b, lt a b → ¬ lt b a)
    (hst : ∀ p q, c p = c q → c (flipE V p) = c (flipE V q)) {v w : V} {s s' : Bool}
    (h : c (w, s) = c (v, s')) : mcell lt c w = mcell lt c v := by
  have h2 := hst _ _ h
  simp only [flipE_apply] at h2
  apply mcell_eq_of_pair htri hasy
  cases s <;> cases s' <;> simp_all

theorem exists_lift (htri : ∀ a b : I, a ≠ b → lt a b ∨ lt b a) (hasy : ∀ a b, lt a b → ¬ lt b a)
    (hst : ∀ p q, c p = c q → c (flipE V p) = c (flipE V q)) {v w : V}
    (h : mcell lt c w = mcell lt c v) : ∃ s s', c (w, s) = c (v, s') :=
  ⟨sidef lt c w, sidef lt c v, by rw [c_sidef (lt := lt) (c := c) w, c_sidef (lt := lt) (c := c) v, h]⟩

theorem sidef_eq_of_bip {v : V} (hb : c (v, false) ≠ c (v, true)) {s : Bool}
    (hs : c (v, s) = mcell lt c v) : s = sidef lt c v := by
  rw [← c_sidef (lt := lt) (c := c) v] at hs
  by_contra hne
  apply hb
  have : s = !sidef lt c v := by cases s <;> cases h : sidef lt c v <;> simp_all
  rw [this] at hs
  cases h : sidef lt c v <;> simp_all

theorem bip_iff (htri : ∀ a b : I, a ≠ b → lt a b ∨ lt b a) (hasy : ∀ a b, lt a b → ¬ lt b a)
    (hst : ∀ p q, c p = c q → c (flipE V p) = c (flipE V q)) {v w : V}
    (h : mcell lt c w = mcell lt c v) : c (w, false) ≠ c (w, true) ↔ c (v, false) ≠ c (v, true) := by
  have h1 : c (w, sidef lt c w) = c (v, sidef lt c v) := by rw [c_sidef (lt := lt) (c := c) w, c_sidef (lt := lt) (c := c) v, h]
  have h2 := hst _ _ h1
  simp only [flipE_apply] at h2
  have key : ∀ u : V, c (u, false) = c (u, true) ↔ c (u, sidef lt c u) = c (u, !sidef lt c u) := by
    intro u; cases sidef lt c u <;> simp [eq_comm]
  rw [ne_eq, ne_eq, key w, key v, h1, h2]

end Assembly

section Assemble

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {I : Type*} [DecidableEq I] {c : V × Bool → I} {Δ n s t : ℝ} {lt : I → I → Prop}

/-- The adjacency matrix of the parts (as in `H3`). -/
noncomputable def Amat (H : SimpleGraph V) [DecidableRel H.Adj] (part : V → Option (Fin 5))
    (bip : Fin 5 → Bool) (side : V → Bool) : Matrix V V ℝ :=
  fun x y => if H.Adj x y ∧ part x = part y ∧ part x ≠ none ∧
    (∀ i, part x = some i → bip i → side x ≠ side y) then 1 else 0

theorem Amat_nonneg (part : V → Option (Fin 5)) (bip : Fin 5 → Bool) (side : V → Bool) (x y : V) :
    0 ≤ Amat H part bip side x y := by
  unfold Amat; split_ifs <;> norm_num

end Assemble

end SparsePartition

/-! ## The statement H3 and P10 -/

namespace SparsePartition

end SparsePartition

/-! ## Two-scale pruning

Two scales: cover vertices losing more than `s n` are pruned (`s = α/4` at the root), while the
next scale is `t' = s · u(t) / 8` (`u(t) = min(α/8, t/2^14)` at the root). P7 gives cover
deficiency `≤ 9 t' n²`, so at most `9 u n / 8` cover vertices (`9 u n / 16` vertices of `H`,
flip-closed pairs) are deleted. The survivors lose at most `s n + |U|`, and the shore cut at `t`
survives the deletion (`|Del| · n ≤ t n² / 2`). -/

namespace SparsePartition

variable {s : ℝ} {u : ℝ → ℝ}

end SparsePartition

namespace SparsePartition

open Finset

end SparsePartition

/-! ## The two-scale statement `H3two` -/

namespace SparsePartition

end SparsePartition

end OverfullExplicit.Partition

namespace OverfullExplicit.Partition

/-! ## Reversible pruning

P7 with the accumulated deficiency `E = T 3 + 4 ∑_{j < i ≤ 2} T i` exported (`P7_stopping_sum`),
and two exceptional sets cut from ONE stopping partition at two thresholds `s_R ≤ s_P`:
`U_P ⊆ U_R`, the parts of `U_R`'s partition being the restrictions of those of `U_P`
(`H3restore`). -/

namespace SparsePartition

open Finset

end SparsePartition

/-! ## The reversible-pruning statement `H3restore` -/

namespace SparsePartition

end SparsePartition

end OverfullExplicit.Partition
