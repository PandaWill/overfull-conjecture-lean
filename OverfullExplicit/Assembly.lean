import Mathlib
import OverfullExplicit.Leaves.Repair
import OverfullExplicit.Palette.Props

namespace OverfullExplicit.AsmWrap

/-!
# Assembly of the large-order overfull theorem

Leaf interfaces are restated verbatim from lean/tree (H1..H7 of the LargeB reduction) as Props.
-/

namespace Assembly
open SimpleGraph

/-- LargeB at the order threshold `N0`. -/
def LargeBAt (N0 : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    N0 ≤ Fintype.card V →
    Fintype.card V < 3 * G.maxDegree →
    (∀ X : Finset V, Odd X.card →
      ((X ×ˢ X).filter (fun p => G.Adj p.1 p.2)).card ≤ G.maxDegree * (X.card - 1)) →
    Nonempty (G.lineGraph.Coloring (Fin G.maxDegree))

/-- Vizing: every finite simple graph has a proper edge colouring with `Δ + 1` colours. -/
def VizingThm : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Nonempty (G.lineGraph.Coloring (Fin (G.maxDegree + 1)))

/-- Signed balancing (CFS Lemma 3.3): a `Δ`-colouring covering `U` (`part = none`) with
constant part parities can be changed, keeping coverage and parities, so that every signed
part has signed count exactly `d i` in every colour and class sizes differ by at most
`2 k_s + k_u` edges. -/
def BalanceThm : Prop :=
  ∀ (Δ k : ℕ) (W : Type) [Fintype W] (J : SimpleGraph W) [DecidableRel J.Adj]
    (part : W → Option (Fin k)) (signed : Fin k → Bool) (sgn : W → ℤ) (d : Fin k → ℤ)
    (f : W → W → Fin Δ),
  let col : (W → W → Fin Δ) → Prop := fun f => (∀ v w, J.Adj v w → f v w = f w v) ∧
    ∀ v w w', J.Adj v w → J.Adj v w' → f v w = f v w' → w = w'
  let cov : (W → W → Fin Δ) → Fin Δ → W → Prop := fun f c v => ∃ w, J.Adj v w ∧ f v w = c
  let n : (W → W → Fin Δ) → Fin Δ → Fin k → ℕ := fun f c i => {v | part v = some i ∧ cov f c v}.ncard
  let s : (W → W → Fin Δ) → Fin Δ → Fin k → ℤ := fun f c i =>
    ∑ᶠ v ∈ {v | part v = some i ∧ cov f c v}, sgn v
  col f → (∀ c u, part u = none → cov f c u) → (∀ i c c', n f c i % 2 = n f c' i % 2) →
  (∀ i, signed i → (∀ v, part v = some i → sgn v = 1 ∨ sgn v = -1) ∧
    (∀ c, (s f c i - d i) % 2 = 0) ∧ ∑ c, s f c i = Δ * d i) →
  ∃ g, col g ∧ (∀ c u, part u = none → cov g c u) ∧ (∀ i c, n g c i % 2 = n f c i % 2) ∧
    (∀ i c, signed i → s g c i = d i) ∧
    ∀ c c', {v | cov g c v}.ncard ≤ {v | cov g c' v}.ncard +
      2 * (k + (Finset.univ.filter fun i => signed i).card)

/-- pair-function proper colouring (symmetric, proper at each vertex) -/
def PCol {V : Type} (G : SimpleGraph V) {Δ : ℕ} (f : V → V → Fin Δ) : Prop :=
  (∀ v w, G.Adj v w → f v w = f w v) ∧
    ∀ v w w', G.Adj v w → G.Adj v w' → f v w = f v w' → w = w'

def Colourable {V : Type} (G : SimpleGraph V) (Δ : ℕ) : Prop := ∃ f : V → V → Fin Δ, PCol G f

lemma colourable_of_lineGraph {V : Type} (G : SimpleGraph V) {Δ : ℕ}
    (c : G.lineGraph.Coloring (Fin Δ)) (hV : Nonempty (Fin Δ)) : Colourable G Δ := by
  classical
  refine ⟨fun v w => if h : G.Adj v w then c ⟨s(v, w), h⟩ else hV.some, ?_, ?_⟩
  · intro v w h
    simp [h, h.symm, Sym2.eq_swap]
  · intro v w w' h h' e
    simp only [h, h', dif_pos] at e
    by_contra hne
    have hadj : G.lineGraph.Adj ⟨s(v, w), h⟩ ⟨s(v, w'), h'⟩ := by
      rw [lineGraph_adj_iff_exists]
      refine ⟨?_, v, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
      intro heq
      have := congrArg Subtype.val heq
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at this
      rcases this with ⟨-, h2⟩ | ⟨h1, h2⟩
      · exact hne h2
      · exact hne (h2.trans h1)
    exact c.valid hadj e

lemma lineGraph_of_colourable {V : Type} (G : SimpleGraph V) {Δ : ℕ} (h : Colourable G Δ) :
    Nonempty (G.lineGraph.Coloring (Fin Δ)) := by
  obtain ⟨f, hs, hc⟩ := h
  have key : ∀ (e : Sym2 V) v y, e = s(v, y) → G.Adj v y → f e.out.1 e.out.2 = f v y := by
    intro e v y he hvy
    have h2 : s(e.out.1, e.out.2) = s(v, y) := by
      rw [← he]; exact Quot.out_eq e
    rw [Sym2.eq_iff] at h2
    rcases h2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; exact (hs v y hvy).symm
  refine ⟨Coloring.mk (fun e => f e.val.out.1 e.val.out.2) ?_⟩
  rintro ⟨e1, h1⟩ ⟨e2, h2⟩ hadj heq
  rw [lineGraph_adj_iff_exists] at hadj
  obtain ⟨hne, v, hv1, hv2⟩ := hadj
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hv1
  obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 hv2
  simp only [mem_edgeSet] at h1 h2
  simp only at heq
  rw [key _ v y rfl h1, key _ v z rfl h2] at heq
  obtain rfl := hc v y z h1 h2 heq
  exact hne rfl

/-- G1 (with E6): a graph of large order with `3Δ > n`, no overfull odd set and no
`Δ`-colouring contains a `Δ`-critical subgraph without isolated vertices, on its own vertex type. -/
def StepG1At (N0 : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    N0 ≤ Fintype.card V → Fintype.card V < 3 * G.maxDegree →
    (∀ X : Finset V, Odd X.card →
      ((X ×ˢ X).filter (fun p => G.Adj p.1 p.2)).card ≤ G.maxDegree * (X.card - 1)) →
    ¬ Colourable G G.maxDegree →
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W) (_ : DecidableRel H.Adj),
      H.maxDegree = G.maxDegree ∧ Fintype.card W ≤ Fintype.card V ∧
      (∀ v, 0 < H.degree v) ∧ ¬ Colourable H H.maxDegree ∧
      (∀ e ∈ H.edgeSet, Colourable (H.deleteEdges {e}) H.maxDegree) ∧
      (∀ X : Finset W, Odd X.card →
        ((X ×ˢ X).filter (fun p => H.Adj p.1 p.2)).card ≤ H.maxDegree * (X.card - 1))

/-- G2 and G3: a `Δ`-critical graph with no overfull odd set, `Δ > N0/3`
and order `< 3Δ`, is `Δ`-colourable (a contradiction). Uses Cao-Chen, the partition lemma, the
constants, repair, balancing and the palette theorem. -/
def StepG23At (N0 : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
    N0 < 3 * H.maxDegree → Fintype.card W < 3 * H.maxDegree →
    (∀ v, 0 < H.degree v) → ¬ Colourable H H.maxDegree →
    (∀ e ∈ H.edgeSet, Colourable (H.deleteEdges {e}) H.maxDegree) →
    (∀ X : Finset W, Odd X.card →
      ((X ×ˢ X).filter (fun p => H.Adj p.1 p.2)).card ≤ H.maxDegree * (X.card - 1)) →
    False

lemma colourable_mono_colours {V : Type} (G : SimpleGraph V) {a b : ℕ} (hab : a ≤ b)
    (h : Colourable G a) : Colourable G b := by
  obtain ⟨f, hs, hc⟩ := h
  refine ⟨fun v w => Fin.castLE hab (f v w), fun v w h => congrArg _ (hs v w h), ?_⟩
  intro v w w' h h' e
  exact hc v w w' h h' (Fin.castLE_injective hab e)

lemma colourable_induce {V : Type} (K : SimpleGraph V) (S : Set V) {Δ : ℕ} (hΔ : 0 < Δ)
    (hS : ∀ v w, K.Adj v w → v ∈ S ∧ w ∈ S) :
    Colourable K Δ ↔ Colourable (K.induce S) Δ := by
  classical
  constructor
  · rintro ⟨f, hs, hc⟩
    exact ⟨fun v w => f v.1 w.1, fun v w h => hs _ _ h, fun v w w' h h' e => Subtype.ext (hc _ _ _ h h' e)⟩
  · rintro ⟨g, hs, hc⟩
    refine ⟨fun v w => if h : v ∈ S ∧ w ∈ S then g ⟨v, h.1⟩ ⟨w, h.2⟩ else ⟨0, hΔ⟩, ?_, ?_⟩
    · intro v w h
      have h1 := hS v w h
      have h2 := hS w v h.symm
      simp only [h1, h2, and_self, dif_pos]
      exact hs _ _ h
    · intro v w w' h h' e
      have h1 := hS v w h
      have h2 := hS v w' h'
      simp only [h1, h2, and_self, dif_pos] at e
      exact congrArg Subtype.val (hc ⟨v, h1.1⟩ ⟨w, h1.2⟩ ⟨w', h2.2⟩ h h' e)

theorem stepG1At_of_vizing {N0 : ℕ} (hN0 : 65536 ≤ N0) (hV : VizingThm) : StepG1At N0 := by
  classical
  intro V _ G _ hn hlt hfeas hnc
  have hN0 : 0 < N0 := by have := hN0; omega
  have hΔ : 0 < G.maxDegree := by
    have : N0 ≤ Fintype.card V := hn
    omega
  set Δ := G.maxDegree with hΔdef
  -- minimal bad subgraph
  have hex : ∃ n, ∃ H : SimpleGraph V, H ≤ G ∧ ¬ Colourable H Δ ∧ H.edgeSet.ncard = n :=
    ⟨_, G, le_rfl, hnc, rfl⟩
  obtain ⟨H0, hle, hbad, hcard⟩ := Nat.find_spec hex
  have hmin : ∀ e ∈ H0.edgeSet, Colourable (H0.deleteEdges {e}) Δ := by
    intro e he
    by_contra hcon
    have hlt' : (H0.deleteEdges {e}).edgeSet.ncard < Nat.find hex := by
      rw [← hcard, edgeSet_deleteEdges]
      apply Set.ncard_lt_ncard _ (Set.toFinite _)
      refine ⟨Set.sdiff_subset, fun hsub => ?_⟩
      exact (hsub he).2 rfl
    exact Nat.find_min hex hlt' ⟨_, (deleteEdges_le _).trans hle, hcon, rfl⟩
  -- degrees
  have hdeg_le : ∀ v, H0.degree v ≤ Δ := by
    intro v
    refine (Finset.card_le_card (fun w hw => ?_)).trans (G.degree_le_maxDegree v)
    simp only [mem_neighborFinset] at hw ⊢
    exact hle hw
  haveI : Nonempty V := Fintype.card_pos_iff.1 (by have : N0 ≤ Fintype.card V := hn; omega)
  have hmaxeq : H0.maxDegree = Δ := by
    apply le_antisymm
    · exact SimpleGraph.maxDegree_le_of_forall_degree_le _ _ hdeg_le
    · by_contra hlt2
      push Not at hlt2
      apply hbad
      obtain ⟨c⟩ := hV V H0
      exact colourable_mono_colours H0 hlt2 (colourable_of_lineGraph H0 c ⟨0, by omega⟩)
  -- vertices of positive degree
  let S : Set V := {v | 0 < H0.degree v}
  have hS : ∀ v w, H0.Adj v w → v ∈ S ∧ w ∈ S := by
    intro v w h
    exact ⟨(H0.degree_pos_iff_exists_adj v).2 ⟨w, h⟩, (H0.degree_pos_iff_exists_adj w).2 ⟨v, h.symm⟩⟩
  have hdegS : ∀ v : S, (H0.induce S).degree v = H0.degree v.1 := by
    intro v
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ => w.1) (fun w hw => ?_) (fun a _ b _ h => Subtype.ext h) ?_
    · simpa using hw
    · intro w hw
      have hw' : H0.Adj v.1 w := by simpa using hw
      exact ⟨⟨w, (hS _ _ hw').2⟩, by simpa using hw', rfl⟩
  have hmaxH : (H0.induce S).maxDegree = Δ := by
    apply le_antisymm
    · exact SimpleGraph.maxDegree_le_of_forall_degree_le _ _ (fun v => by rw [hdegS]; exact hdeg_le _)
    · rw [← hmaxeq]
      obtain ⟨v, hv⟩ := H0.exists_maximal_degree_vertex
      have hpos : 0 < H0.degree v := by
        rw [← hv, hmaxeq]; omega
      refine le_trans ?_ (le_of_eq_of_le (hdegS ⟨v, hpos⟩).symm (degree_le_maxDegree _ _))
      rw [hv]
  refine ⟨S, inferInstance, inferInstance, H0.induce S, inferInstance, hmaxH, ?_, ?_, ?_, ?_, ?_⟩
  · exact Fintype.card_subtype_le _
  · intro v; rw [hdegS]; exact v.2
  · rw [hmaxH]; exact fun h => hbad ((colourable_induce H0 S hΔ hS).2 h)
  · intro e he
    rw [hmaxH]
    induction e using Sym2.ind with
    | _ a b =>
      have hab : (H0.induce S).Adj a b := he
      have hge : (H0.induce S).deleteEdges {s(a, b)} = (H0.deleteEdges {s(a.1, b.1)}).induce S := by
        ext x y
        simp only [deleteEdges_adj, comap_adj, Function.Embedding.coe_subtype, Set.mem_singleton_iff,
          Sym2.eq_iff, Subtype.ext_iff]
      rw [hge]
      have hm : s(a.1, b.1) ∈ H0.edgeSet := hab
      refine (colourable_induce _ S hΔ ?_).1 (hmin _ hm)
      intro v w h
      exact hS v w (deleteEdges_le _ h)
  · intro X hX
    have h1 := hfeas (X.map (Function.Embedding.subtype _)) (by simpa using hX)
    rw [hmaxH]
    simp only [Finset.card_map] at h1
    refine le_trans (Finset.card_le_card_of_injOn (fun p => (p.1.1, p.2.1)) ?_ ?_) h1
    · intro p hp
      simp only [Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq] at hp ⊢
      refine ⟨⟨Finset.mem_map_of_mem _ hp.1.1, Finset.mem_map_of_mem _ hp.1.2⟩, hle hp.2⟩
    · intro p _ q _ hpq
      simp only [Prod.mk.injEq] at hpq
      exact Prod.ext (Subtype.ext hpq.1) (Subtype.ext hpq.2)

/-! ### G2: Cao-Chen and the partition -/

/-- the adjacency matrix of the part components, as in `PartitionThm` -/
noncomputable def AM {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (part : W → Option (Fin 5)) (bip : Fin 5 → Bool) (side : W → Bool) : Matrix W W ℝ :=
  fun x y => if H.Adj x y ∧ part x = part y ∧ part x ≠ none ∧
    (∀ i, part x = some i → bip i → side x ≠ side y) then 1 else 0

/-- the cover of part `i` inside `W × Bool` (both copies, or the copy `(v, side v)` if bipartite) -/
def CovP {W : Type} [Fintype W] (part : W → Option (Fin 5)) (bip : Fin 5 → Bool) (side : W → Bool)
    (i : Fin 5) : Finset (W × Bool) :=
  Finset.univ.filter (fun p => part p.1 = some i ∧ (bip i = true → p.2 = side p.1))

/-- what G2 extracts from the partition lemma: the structural part (shared by the repair and the
palette partition). Three separate bounds: the vertex
loss `hv`, the exceptional set `hu ≥ |U|`, and the total deficiency
`hE ≥ ∑_{v ∉ U} (Δ - d_A v) + ∑_v (Δ - d_H v)`. The repair constants are in `RepOK`, the palette
constants in `PalOK`. -/
structure GoodPart {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj] where
  part : W → Option (Fin 5)
  bip : Fin 5 → Bool
  side : W → Bool
  hv : ℝ
  hu : ℝ
  hE : ℝ
  hv0 : 0 ≤ hv
  hU : ({v | part v = none} : Set W).ncard ≤ hu
  hne : ∃ v, part v ≠ none
  hdeg : ∀ v, part v ≠ none → (H.maxDegree : ℝ) - hv ≤ ∑ w, AM H part bip side v w
  hdef : (∑ v ∈ Finset.univ.filter (fun v => part v ≠ none),
      ((H.maxDegree : ℝ) - ∑ w, AM H part bip side v w)) +
      ∑ v, ((H.maxDegree : ℝ) - H.degree v) ≤ hE
  h6 : (Fintype.card W : ℝ) / 6 < H.maxDegree - hv
  hΔ0 : 0 < H.maxDegree
  hm3 : Fintype.card W < 3 * H.maxDegree
  /-- relaxed from `hv ≤ n/300` (`four_hv_le_of_hsmall`): only `4 hv ≤ Δ` is used -/
  hsmall : 4 * hv ≤ (H.maxDegree : ℝ)

/-! ### G3: boundary graph, palettes, gluing -/

/-- private leaves of the leaf completion `D(H,Δ)` -/
abbrev Leaf {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (Δ : ℕ) : Type :=
  Σ v : W, Fin (Δ - H.degree v)

/-- the boundary graph on `W ⊕ leaves`: leaf edges and the `H`-edges that are not edges of a component
(`A a b` says that `ab` is an edge of a component `H_i`). -/
def bdry {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (Δ : ℕ) (A : W → W → Prop) :
    SimpleGraph (W ⊕ Leaf H Δ) where
  Adj x y := match x, y with
    | Sum.inl a, Sum.inl b => H.Adj a b ∧ ¬ (A a b ∨ A b a)
    | Sum.inl a, Sum.inr l => l.1 = a
    | Sum.inr l, Sum.inl a => l.1 = a
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    intro x y h
    rcases x with a | l <;> rcases y with b | l' <;> simp_all [or_comm, SimpleGraph.adj_comm]⟩
  loopless := ⟨by
    intro x h
    rcases x with a | l <;> simp_all⟩

/-- `bdry` is antitone in the relation `A` of removed edges -/
lemma bdry_anti {W : Type} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj] {Δ : ℕ}
    {A B : W → W → Prop} (hAB : ∀ a b, A a b → B a b) : bdry H Δ B ≤ bdry H Δ A := by
  rintro (a | l) (b | l') h
  · have h' : H.Adj a b ∧ ¬ (B a b ∨ B b a) := h
    exact ⟨h'.1, fun h'' => h'.2 (h''.imp (hAB a b) (hAB b a))⟩
  all_goals exact h

/-- an edge of `bdry H Δ A` that is not in `bdry H Δ B` joins two vertices of `W` related by `B` -/
lemma bdry_new {W : Type} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj] {Δ : ℕ}
    {A B : W → W → Prop} {p q : W ⊕ Leaf H Δ} (h : (bdry H Δ A).Adj p q)
    (h' : ¬ (bdry H Δ B).Adj p q) : ∃ a b, p = Sum.inl a ∧ q = Sum.inl b ∧ (B a b ∨ B b a) := by
  rcases p with a | l <;> rcases q with b | l'
  · have h1 : H.Adj a b := (h : H.Adj a b ∧ _).1
    exact ⟨a, b, rfl, rfl, by_contra fun hn => h' ⟨h1, hn⟩⟩
  all_goals exact absurd h h'

-- `Cov J g c v` (colour `c` covers the vertex `v` of the colouring `g` of `J`) is `B1.Cov`
open OverfullExplicit.Leaves.B1.B1 (Cov)

open Classical in
/-- a proper colouring uses exactly `d(v)` colours at `v` (`RepairD.ncard_cov`) -/
lemma card_Cov {X : Type} [Fintype X] {J : SimpleGraph X} [DecidableRel J.Adj] {Δ : ℕ}
    {g : X → X → Fin Δ} (hg : PCol J g) (v : X) :
    (Finset.univ.filter (fun c => Cov J g c v)).card = J.degree v := by
  rw [← OverfullExplicit.Leaves.Repair.RepairD.ncard_cov J hg v, ← Set.ncard_coe_finset]
  congr 1; ext; simp

open Classical in
lemma card_notCov {X : Type} [Fintype X] {J : SimpleGraph X} [DecidableRel J.Adj] {Δ : ℕ}
    {g : X → X → Fin Δ} (hg : PCol J g) (v : X) :
    (Finset.univ.filter (fun c => ¬ Cov J g c v)).card = Δ - J.degree v := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin Δ)))
    (fun c => Cov J g c v)
  rw [card_Cov hg] at h
  simp only [Finset.card_univ, Fintype.card_fin] at h
  omega

/-- the component graph (union of all `H_i`) of a good partition -/
def Cg {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) : SimpleGraph W where
  Adj x y := H.Adj x y ∧ gp.part x = gp.part y ∧ gp.part x ≠ none ∧
    ∀ i, gp.part x = some i → gp.bip i = true → gp.side x ≠ gp.side y
  symm := ⟨by
    intro x y ⟨h1, h2, h3, h4⟩
    refine ⟨h1.symm, h2.symm, ?_, ?_⟩
    · rw [← h2]; exact h3
    · intro i hi hb
      rw [← h2] at hi
      exact (h4 i hi hb).symm⟩
  loopless := ⟨by
    intro x h
    exact H.loopless.irrefl x h.1⟩

/-- the boundary graph `J'` of a good partition (components removed) -/
def Jp {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) : SimpleGraph (W ⊕ Leaf H H.maxDegree) :=
  bdry H H.maxDegree (Cg gp).Adj

section BdryGen
variable {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj] (Δ : ℕ)
  (A : W → W → Prop) [∀ a b, Decidable (A a b)]

open Classical in
lemma bdry_degree_inl (v : W) :
    (bdry H Δ A).degree (Sum.inl v) =
      (Finset.univ.filter (fun w => H.Adj v w ∧ ¬ (A v w ∨ A w v))).card + (Δ - H.degree v) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    Finset.card_filter, Fintype.sum_sum_type]
  congr 1
  · rw [Finset.card_filter]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    exact if_congr Iff.rfl rfl rfl
  · have : ∀ l : Leaf H Δ, (if (bdry H Δ A).Adj (Sum.inl v) (Sum.inr l) then 1 else 0) =
        if l.1 = v then 1 else 0 := fun l => by
      have hh : (bdry H Δ A).Adj (Sum.inl v) (Sum.inr l) ↔ l.1 = v := Iff.rfl
      by_cases h : l.1 = v <;> simp [h, hh]
    simp only [this]
    rw [Fintype.sum_sigma]
    simp only [Finset.sum_boole]
    rw [Finset.sum_eq_single v]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ v) h

open Classical in
lemma bdry_degree_inr (l : Leaf H Δ) : (bdry H Δ A).degree (Sum.inr l) = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_one]
  refine ⟨Sum.inl l.1, ?_⟩
  ext w
  rcases w with b | l'
  · simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, Sum.inl.injEq]
    exact ⟨fun h => (show l.1 = b from h).symm, fun h => (show l.1 = b from h.symm)⟩
  · simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    exact ⟨fun h => h.elim, fun h => by cases h⟩

end BdryGen

lemma Cg_adj_iff {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) (x y : W) :
    (Cg gp).Adj x y ↔ H.Adj x y ∧ gp.part x = gp.part y ∧ gp.part x ≠ none ∧
      ∀ i, gp.part x = some i → gp.bip i = true → gp.side x ≠ gp.side y := Iff.rfl

lemma Cg_le {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) : Cg gp ≤ H := fun _ _ h => h.1

open Classical in
lemma AM_eq {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) (x y : W) :
    AM H gp.part gp.bip gp.side x y = if (Cg gp).Adj x y then 1 else 0 := by
  classical
  unfold AM
  by_cases h : H.Adj x y ∧ gp.part x = gp.part y ∧ gp.part x ≠ none ∧
      ∀ i, gp.part x = some i → gp.bip i = true → gp.side x ≠ gp.side y
  · rw [if_pos h]; exact (if_pos (show (Cg gp).Adj x y from h)).symm
  · rw [if_neg h]; exact (if_neg (show ¬ (Cg gp).Adj x y from h)).symm

lemma Jp_adj_inl {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) (a b : W) : (Jp gp).Adj (Sum.inl a) (Sum.inl b) ↔ (H \ Cg gp).Adj a b := by
  show H.Adj a b ∧ ¬ ((Cg gp).Adj a b ∨ (Cg gp).Adj b a) ↔ _
  rw [SimpleGraph.sdiff_adj, (Cg gp).adj_comm b a, or_self]

open Classical in
lemma Jp_degree_inl {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) (v : W) :
    (Jp gp).degree (Sum.inl v) = (H \ Cg gp).degree v + (H.maxDegree - H.degree v) := by
  rw [show (Jp gp).degree (Sum.inl v) = _ from bdry_degree_inl H H.maxDegree _ v,
    ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  congr 2
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, (Cg gp).adj_comm w v, or_self,
    mem_neighborFinset, sdiff_adj]

lemma degree_split {W : Type} [Fintype W] [DecidableEq W] (H C : SimpleGraph W) [DecidableRel H.Adj]
    [DecidableRel C.Adj] [DecidableRel (H \ C).Adj] (hC : C ≤ H) (v : W) :
    H.degree v = (H \ C).degree v + C.degree v := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    add_comm, ← Finset.card_union_of_disjoint]
  · congr 1
    ext w
    simp only [mem_neighborFinset, Finset.mem_union, sdiff_adj]
    constructor
    · intro h; by_cases hc : C.Adj v w
      · exact Or.inl hc
      · exact Or.inr ⟨h, hc⟩
    · rintro (h | h)
      · exact hC h
      · exact h.1
  · rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [mem_neighborFinset, sdiff_adj] at h1 h2
    exact h2.2 h1

/-- the palette of `v`: the colours missing at `v` in the colouring `g` of `J'` -/
noncomputable def Pal {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) (g : (W ⊕ Leaf H H.maxDegree) → (W ⊕ Leaf H H.maxDegree) → Fin H.maxDegree)
    (v : W) : Finset (Fin H.maxDegree) := by
  classical exact Finset.univ.filter (fun c => ¬ Cov (Jp gp) g c (Sum.inl v))

lemma mem_Pal {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) (g : (W ⊕ Leaf H H.maxDegree) → (W ⊕ Leaf H H.maxDegree) → Fin H.maxDegree)
    (v : W) (c : Fin H.maxDegree) : c ∈ Pal gp g v ↔ ¬ Cov (Jp gp) g c (Sum.inl v) := by
  unfold Pal; simp

open Classical in
lemma card_Pal {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) (g : (W ⊕ Leaf H H.maxDegree) → (W ⊕ Leaf H H.maxDegree) → Fin H.maxDegree)
    (hg : PCol (Jp gp) g) (v : W) : (Pal gp g v).card = (Cg gp).degree v := by
  have h3 : Pal gp g v = Finset.univ.filter (fun c => ¬ Cov (Jp gp) g c (Sum.inl v)) := by
    unfold Pal; congr
  rw [h3, card_notCov hg, Jp_degree_inl]
  have h5 := degree_split H (Cg gp) (Cg_le gp) v
  have h6 := H.degree_le_maxDegree v
  omega

open Classical in
lemma induce_degree {W : Type} [Fintype W] (K : SimpleGraph W) (S : Set W) (v : S)
    (hcl : ∀ w, K.Adj v.1 w → w ∈ S) : (K.induce S).degree v = K.degree v.1 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => w.1) (fun w hw => ?_) (fun a _ b _ h => Subtype.ext h) ?_
  · simpa using hw
  · intro w hw
    have hw' : K.Adj v.1 w := by simpa using hw
    exact ⟨⟨w, hcl w hw'⟩, by simpa using hw', rfl⟩

open Classical in
lemma AM_sum_eq {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) (v : W) :
    ∑ w, AM H gp.part gp.bip gp.side v w = (((Cg gp).degree v : ℕ) : ℝ) := by
  simp only [AM_eq]
  rw [Finset.sum_boole, ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]

open Classical in
lemma Cg_deg_ge {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) (v : W) (hv : gp.part v ≠ none) :
    (H.maxDegree : ℝ) - gp.hv ≤ (((Cg gp).degree v : ℕ) : ℝ) := by
  have := gp.hdeg v hv
  rw [AM_sum_eq] at this
  exact this

/-- the vertex set of the part with label `i` -/
def PS {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) (i : Fin 5) : Set W := {v | gp.part v = some i}

open Classical in
lemma Ci_degree {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) (i : Fin 5) (v : PS gp i) :
    ((Cg gp).induce (PS gp i)).degree v = (Cg gp).degree v.1 := by
  apply induce_degree
  intro w hw
  have := ((Cg_adj_iff gp _ _).1 hw).2.1
  show gp.part w = some i
  rw [← this]; exact v.2

/-- E8 (gluing), abstract form: `C ≤ H` coloured so that the colour set at `v` is exactly `P v`,
and `H \\ C` coloured avoiding `P v` at `v`, give a colouring of `H`. -/
theorem glue_E8 {W : Type} (H C : SimpleGraph W) (hC : C ≤ H) {Δ : ℕ} (hΔ : 0 < Δ)
    (P : W → Finset (Fin Δ)) (fC fJ : W → W → Fin Δ) (hfC : PCol C fC)
    (hP : ∀ v c, c ∈ P v ↔ ∃ w, C.Adj v w ∧ fC v w = c)
    (hfJ : PCol (H \ C) fJ) (hJP : ∀ v w, (H \ C).Adj v w → fJ v w ∉ P v) :
    Colourable H Δ := by
  classical
  refine ⟨fun v w => if C.Adj v w then fC v w else fJ v w, ?_, ?_⟩
  · intro v w h
    by_cases hc : C.Adj v w
    · simp [hc, hc.symm, hfC.1 v w hc]
    · have hc' : ¬ C.Adj w v := fun h' => hc h'.symm
      have : (H \ C).Adj v w := by rw [SimpleGraph.sdiff_adj]; exact ⟨h, hc⟩
      simp [hc, hc', hfJ.1 v w this]
  · intro v w w' h h' e
    by_cases hc : C.Adj v w <;> by_cases hc' : C.Adj v w'
    · simp only [hc, hc', if_true] at e
      exact hfC.2 v w w' hc hc' e
    · exfalso
      have : (H \ C).Adj v w' := by rw [SimpleGraph.sdiff_adj]; exact ⟨h', hc'⟩
      simp only [hc, hc', if_true, if_false] at e
      exact hJP v w' this (by rw [← e]; exact (hP v _).2 ⟨w, hc, rfl⟩)
    · exfalso
      have : (H \ C).Adj v w := by rw [SimpleGraph.sdiff_adj]; exact ⟨h, hc⟩
      simp only [hc, hc', if_true, if_false] at e
      exact hJP v w this (by rw [e]; exact (hP v _).2 ⟨w', hc', rfl⟩)
    · have h1 : (H \ C).Adj v w := by rw [SimpleGraph.sdiff_adj]; exact ⟨h, hc⟩
      have h2 : (H \ C).Adj v w' := by rw [SimpleGraph.sdiff_adj]; exact ⟨h', hc'⟩
      simp only [hc, hc', if_false] at e
      exact hfJ.2 v w w' h1 h2 e

lemma ncard_sub {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) (i : Fin 5) (q : W → Prop) :
    ({v : PS gp i | q v.1} : Set (PS gp i)).ncard = ({v : W | gp.part v = some i ∧ q v} : Set W).ncard := by
  rw [← Set.ncard_image_of_injective _ (Subtype.val_injective (p := fun v => v ∈ PS gp i))]
  congr 1
  ext w
  simp only [Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨v.2, hv⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨w, h1⟩, h2, rfl⟩

lemma sdiff_inst_eq {α : Type} {i1 i2 : DecidableEq α} {s t : Finset α} :
    @SDiff.sdiff _ (@Finset.instSDiff _ i1) s t = @SDiff.sdiff _ (@Finset.instSDiff _ i2) s t := by
  obtain rfl : i1 = i2 := Subsingleton.elim _ _
  rfl

/-! ### B-I, group A: at most three parts -/

open Classical in
lemma PS_card_gt {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) (i : Fin 5) (v0 : W) (hv0 : gp.part v0 = some i) :
    (H.maxDegree : ℝ) - gp.hv < (Fintype.card (PS gp i) : ℝ) := by
  classical
  have hv0' : v0 ∈ PS gp i := hv0
  have hdeg := Cg_deg_ge gp v0 (by rw [hv0]; simp)
  have hCi := Ci_degree gp i ⟨v0, hv0'⟩
  have hlt := ((Cg gp).induce (PS gp i)).degree_lt_card_verts ⟨v0, hv0'⟩
  rw [hCi] at hlt
  have : (((Cg gp).degree v0 : ℕ) : ℝ) < (Fintype.card (PS gp i) : ℝ) := by exact_mod_cast hlt
  linarith

lemma h_small {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) : 4 * gp.hv ≤ (H.maxDegree : ℝ) := gp.hsmall

lemma used_le_three {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) (hm : Fintype.card W < 3 * H.maxDegree) :
    (Finset.univ.filter (fun i : Fin 5 => ∃ v, gp.part v = some i)).card ≤ 3 := by
  classical
  by_contra hcon
  push Not at hcon
  set U := Finset.univ.filter (fun i : Fin 5 => ∃ v, gp.part v = some i) with hU
  have hdisj : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → Disjoint (Finset.univ.filter (fun v => gp.part v = some i))
      (Finset.univ.filter (fun v => gp.part v = some j)) := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1] at h2
    exact hij (Option.some.inj h2)
  have hsum : ∑ i ∈ U, (Finset.univ.filter (fun v => gp.part v = some i)).card ≤ Fintype.card W := by
    rw [← Finset.card_biUnion hdisj]
    exact (Finset.card_le_univ _)
  have hbig : ∀ i ∈ U, (H.maxDegree : ℝ) - gp.hv <
      ((Finset.univ.filter (fun v => gp.part v = some i)).card : ℝ) := by
    intro i hi
    obtain ⟨v0, hv0⟩ := (by simpa [hU] using hi : ∃ v, gp.part v = some i)
    have := PS_card_gt gp i v0 hv0
    have e : Fintype.card (PS gp i) = (Finset.univ.filter (fun v => gp.part v = some i)).card := by
      rw [Fintype.card_subtype]; congr 1; ext v; simp only [PS, Set.mem_setOf_eq]
    rw [e] at this; exact this
  have hsumr : (U.card : ℝ) * ((H.maxDegree : ℝ) - gp.hv) ≤ (Fintype.card W : ℝ) := by
    have h1 : (U.card : ℝ) * ((H.maxDegree : ℝ) - gp.hv) ≤
        ∑ i ∈ U, ((Finset.univ.filter (fun v => gp.part v = some i)).card : ℝ) := by
      rw [← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ (fun i hi => (hbig i hi).le)
    have h2 : (∑ i ∈ U, ((Finset.univ.filter (fun v => gp.part v = some i)).card : ℝ)) ≤
        (Fintype.card W : ℝ) := by exact_mod_cast hsum
    linarith
  have hsm := h_small gp
  have hU4 : (4 : ℝ) ≤ U.card := by exact_mod_cast hcon
  have hmr : (Fintype.card W : ℝ) < 3 * H.maxDegree := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ Fintype.card W := Nat.cast_nonneg _
  have hΔ0 : (0 : ℝ) ≤ H.maxDegree := Nat.cast_nonneg _
  have hh0 := gp.hv0
  nlinarith

/-! ### B-I, group B: cut counting in an arbitrary graph (E1/E2 toolkit) -/

section Cuts
variable {X : Type} [Fintype X] [DecidableEq X] (D : SimpleGraph X) [DecidableRel D.Adj]

/-- number of ordered adjacent pairs `(a, b)` with `a ∈ S`, `b ∉ S` -/
def cutN (S : Finset X) : ℕ := ∑ a, ∑ b, if a ∈ S ∧ b ∉ S ∧ D.Adj a b then 1 else 0

/-- number of ordered adjacent pairs inside `S` -/
def pN (S : Finset X) : ℕ := ∑ a, ∑ b, if a ∈ S ∧ b ∈ S ∧ D.Adj a b then 1 else 0

/-- number of neighbours of `v` across the cut `S` -/
def dN (S : Finset X) (v : X) : ℕ := ∑ w, if D.Adj v w ∧ (v ∈ S ↔ w ∉ S) then 1 else 0

lemma dN_compl (S : Finset X) (v : X) : dN D Sᶜ v = dN D S v := by
  unfold dN
  refine Finset.sum_congr rfl (fun w _ => ?_)
  by_cases h : D.Adj v w <;> by_cases h1 : v ∈ S <;> by_cases h2 : w ∈ S <;> simp [h, h1, h2]

lemma cutN_eq_sum (S : Finset X) : cutN D S = ∑ v ∈ S, dN D S v := by
  unfold cutN dN
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => a ∈ S)]
  have h1 : ∑ a ∈ Finset.univ.filter (fun a => ¬ a ∈ S), ∑ b, (if a ∈ S ∧ b ∉ S ∧ D.Adj a b then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    simp only [Finset.mem_filter] at ha
    apply Finset.sum_eq_zero
    intro b _
    simp [ha.2]
  rw [h1, add_zero]
  have : Finset.univ.filter (fun a => a ∈ S) = S := by ext; simp
  rw [this]
  refine Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b _ => ?_))
  by_cases h : D.Adj a b <;> by_cases hb : b ∈ S <;> simp [ha, h, hb]

lemma cutN_compl (S : Finset X) : cutN D Sᶜ = cutN D S := by
  unfold cutN
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  have : D.Adj b a ↔ D.Adj a b := ⟨fun h => h.symm, fun h => h.symm⟩
  simp only [Finset.mem_compl, not_not, this]
  by_cases h : D.Adj a b <;> by_cases h1 : a ∈ S <;> by_cases h2 : b ∈ S <;> simp [h, h1, h2]

lemma deg_sum (S : Finset X) : ∑ a ∈ S, D.degree a = pN D S + cutN D S := by
  unfold pN cutN
  rw [← Finset.sum_add_distrib]
  have : ∀ a, (∑ b, (if a ∈ S ∧ b ∈ S ∧ D.Adj a b then 1 else 0) +
      ∑ b, (if a ∈ S ∧ b ∉ S ∧ D.Adj a b then 1 else 0)) = if a ∈ S then D.degree a else 0 := by
    intro a
    rw [← Finset.sum_add_distrib]
    by_cases ha : a ∈ S
    · simp only [ha, true_and, if_true]
      rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      by_cases hb : b ∈ S <;> by_cases h : D.Adj a b <;> simp [hb, h]
    · simp [ha]
  simp only [this]
  rw [Finset.sum_ite_mem]; simp

lemma toggle_insert (S : Finset X) (v : X) (hv : v ∉ S) :
    cutN D (insert v S) + 2 * dN D S v = cutN D S + D.degree v := by
  have key : ∀ a b : X, (if a ∈ insert v S ∧ b ∉ insert v S ∧ D.Adj a b then 1 else 0) +
      (if b = v ∧ a ∈ S ∧ D.Adj a b then 1 else 0) =
      (if a ∈ S ∧ b ∉ S ∧ D.Adj a b then 1 else 0) + (if a = v ∧ b ∉ S ∧ D.Adj a b then 1 else 0) := by
    intro a b
    by_cases hav : a = v <;> by_cases hbv : b = v
    · subst hav; subst hbv; simp
    · subst hav; simp [hv, hbv]
    · subst hbv; by_cases h1 : a ∈ S <;> by_cases h2 : D.Adj a b <;> simp [hav, hv, h1, h2]
    · simp [hav, hbv]
  have e1 : cutN D (insert v S) + ∑ a, ∑ b, (if b = v ∧ a ∈ S ∧ D.Adj a b then 1 else 0) =
      cutN D S + ∑ a, ∑ b, (if a = v ∧ b ∉ S ∧ D.Adj a b then 1 else 0) := by
    unfold cutN
    have h := Finset.sum_congr rfl (fun a (_ : a ∈ Finset.univ) =>
      Finset.sum_congr rfl (fun b (_ : b ∈ Finset.univ) => key a b))
    simp only [Finset.sum_add_distrib] at h
    exact h
  have hA : ∑ a, ∑ b, (if b = v ∧ a ∈ S ∧ D.Adj a b then 1 else 0) = dN D S v := by
    unfold dN
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_eq_single v]
    · have hc : D.Adj a v ↔ D.Adj v a := D.adj_comm a v
      by_cases h1 : a ∈ S <;> by_cases h2 : D.Adj v a <;> simp [h1, h2, hv, hc]
    · intro b _ hb; simp [hb]
    · simp
  have hB : ∑ a, ∑ b, (if a = v ∧ b ∉ S ∧ D.Adj a b then 1 else 0) + dN D S v = D.degree v := by
    have e : ∑ a, ∑ b, (if a = v ∧ b ∉ S ∧ D.Adj a b then 1 else 0) =
        ∑ b, if b ∉ S ∧ D.Adj v b then 1 else 0 := by
      rw [Finset.sum_eq_single v]
      · simp
      · intro a _ ha; simp [ha]
      · simp
    unfold dN
    rw [e, ← Finset.sum_add_distrib, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter,
      Finset.card_filter]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    by_cases h1 : w ∈ S <;> by_cases h2 : D.Adj v w <;> simp [h1, h2, hv]
  omega

lemma toggle_erase (S : Finset X) (v : X) (hv : v ∈ S) :
    cutN D (S.erase v) + 2 * dN D S v = cutN D S + D.degree v := by
  have h := toggle_insert D Sᶜ v (by simpa using hv)
  have e : (S.erase v)ᶜ = insert v Sᶜ := by
    ext x; simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_insert]; tauto
  have c1 := cutN_compl D (S.erase v)
  have c2 := cutN_compl D S
  rw [e] at c1
  rw [dN_compl] at h
  omega

end Cuts

/-! ### B-I, group C0: generic colouring facts -/

section CovGen
variable {X : Type} [Fintype X] [DecidableEq X]

open Classical in
/-- a symmetric, functional, irreflexive relation matches an even number of points -/
lemma even_matched (R : X → X → Prop) (hs : ∀ a b, R a b → R b a) (hf : ∀ a b b', R a b → R a b' → b = b')
    (hi : ∀ a, ¬ R a a) :
    Even ({v | ∃ w, R v w} : Set X).ncard := by
  classical
  let Rg : SimpleGraph X := ⟨fun a b => R a b, ⟨fun a b h => hs a b h⟩, ⟨fun a h => hi a h⟩⟩
  have hdeg : ∀ v, Rg.degree v = if ∃ w, R v w then 1 else 0 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    by_cases h : ∃ w, R v w
    · obtain ⟨w, hw⟩ := h
      rw [if_pos ⟨w, hw⟩, Finset.card_eq_one]
      refine ⟨w, ?_⟩
      ext b
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      exact ⟨fun hb => hf v b w hb hw, fun hb => hb ▸ hw⟩
    · rw [if_neg h, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro b hb
      exact h ⟨b, by simpa using hb⟩
  have := Rg.sum_degrees_eq_twice_card_edges
  simp only [hdeg] at this
  rw [Finset.sum_boole] at this
  have e : ({v | ∃ w, R v w} : Set X).ncard = (Finset.univ.filter (fun v => ∃ w, R v w)).card := by
    rw [← Set.ncard_coe_finset]; congr; ext; simp
  rw [e]
  exact ⟨Rg.edgeFinset.card, by simpa [two_mul] using this⟩

/-- deleting edges that do not leave `q` keeps the parity of the number of `q`-vertices covered by
`c`: the ends of the deleted `c`-edges pair up inside `q` -/
lemma cov_parity_sub {J J' : SimpleGraph X} (hle : J ≤ J') {Δ : ℕ} {g : X → X → Fin Δ}
    (hg : PCol J' g) (q : X → Prop) (hq : ∀ u v, J'.Adj u v → ¬ J.Adj u v → (q u ↔ q v)) (c : Fin Δ) :
    ({v | q v ∧ Cov J' g c v} : Set X).ncard % 2 = ({v | q v ∧ Cov J g c v} : Set X).ncard % 2 := by
  set N : Set X := {v | ∃ w, q v ∧ J'.Adj v w ∧ ¬ J.Adj v w ∧ g v w = c} with hN
  have hB : ({v | q v ∧ Cov J' g c v} : Set X) = {v | q v ∧ Cov J g c v} ∪ N := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_union, hN, Cov]
    constructor
    · rintro ⟨h1, w, hw, hgw⟩
      by_cases hj : J.Adj v w
      · exact Or.inl ⟨h1, w, hj, hgw⟩
      · exact Or.inr ⟨w, h1, hw, hj, hgw⟩
    · rintro (⟨h1, w, hw, hfw⟩ | ⟨w, h1, hw, -, hgw⟩)
      · exact ⟨h1, w, hle hw, hfw⟩
      · exact ⟨h1, w, hw, hgw⟩
  have hdisj : Disjoint ({v | q v ∧ Cov J g c v} : Set X) N := by
    rw [Set.disjoint_left]
    rintro v ⟨-, w, hw, hfw⟩ ⟨w', -, hw', hnw', hgw'⟩
    obtain rfl := hg.2 v w w' (hle hw) hw' (hfw.trans hgw'.symm)
    exact hnw' hw
  have hNe : Even N.ncard := even_matched (fun v w => q v ∧ J'.Adj v w ∧ ¬ J.Adj v w ∧ g v w = c)
    (fun a b ⟨h1, h2, h3, h4⟩ => ⟨(hq a b h2 h3).1 h1, h2.symm, fun h => h3 h.symm,
      (hg.1 a b h2).symm.trans h4⟩)
    (fun a b b' ⟨_, h2, _, h4⟩ ⟨_, h2', _, h4'⟩ => hg.2 a b b' h2 h2' (h4.trans h4'.symm))
    (fun a ⟨_, h2, _⟩ => J'.loopless.irrefl a h2)
  rw [hB, Set.ncard_union_eq hdisj]
  obtain ⟨t, ht⟩ := hNe
  omega

end CovGen

/-! ### B-I, group C1: degrees in the boundary graphs and the colouring of `D - e` (E7) -/

section FiltLemmas
variable {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]

open Classical in
lemma filt_x (x y : W) (hxy : H.Adj x y) :
    (Finset.univ.filter (fun w => H.Adj x w ∧ ¬ (s(x, w) = s(x, y) ∨ s(w, x) = s(x, y)))).card =
      H.degree x - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_erase_of_mem
    ((SimpleGraph.mem_neighborFinset _ _ _).2 hxy)]
  congr 1; ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
    SimpleGraph.mem_neighborFinset]
  have hne : x ≠ y := hxy.ne
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1⟩
    rintro rfl; exact h2 (Or.inl rfl)
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    intro h
    simp only [Sym2.eq_iff] at h
    tauto

open Classical in
lemma filt_y (x y : W) (hxy : H.Adj x y) :
    (Finset.univ.filter (fun w => H.Adj y w ∧ ¬ (s(y, w) = s(x, y) ∨ s(w, y) = s(x, y)))).card =
      H.degree y - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_erase_of_mem
    ((SimpleGraph.mem_neighborFinset _ _ _).2 hxy.symm)]
  congr 1; ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
    SimpleGraph.mem_neighborFinset]
  have hne : x ≠ y := hxy.ne
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1⟩
    rintro rfl; exact h2 (Or.inr (by rw [Sym2.eq_swap]))
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    intro h
    simp only [Sym2.eq_iff] at h
    tauto

open Classical in
lemma filt_other (x y v : W) (hx : v ≠ x) (hy : v ≠ y) :
    (Finset.univ.filter (fun w => H.Adj v w ∧ ¬ (s(v, w) = s(x, y) ∨ s(w, v) = s(x, y)))).card =
      H.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1; ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    intro h'
    simp only [Sym2.eq_iff] at h'
    tauto

end FiltLemmas

open Classical in
/-- E7: a colouring of `D(H,Δ) - e` from a colouring of `H - e` (leaf edges take missing colours) -/
lemma exists_Dcol {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (x y : W) (hxy : H.Adj x y) (hΔ : 0 < H.maxDegree)
    (hc : Colourable (H.deleteEdges {s(x, y)}) H.maxDegree) :
    ∃ F : (W ⊕ Leaf H H.maxDegree) → (W ⊕ Leaf H H.maxDegree) → Fin H.maxDegree,
      PCol (bdry H H.maxDegree (fun a b => s(a, b) = s(x, y))) F ∧
      (∀ v, v ≠ x → v ≠ y → ∀ c, Cov (bdry H H.maxDegree (fun a b => s(a, b) = s(x, y))) F c (Sum.inl v)) ∧
      (Finset.univ.filter (fun c => ¬ Cov (bdry H H.maxDegree (fun a b => s(a, b) = s(x, y))) F c
        (Sum.inl x))).card ≤ 1 ∧
      (Finset.univ.filter (fun c => ¬ Cov (bdry H H.maxDegree (fun a b => s(a, b) = s(x, y))) F c
        (Sum.inl y))).card ≤ 1 := by
  set Δ := H.maxDegree with hΔdef
  set H' := H.deleteEdges {s(x, y)} with hH'
  obtain ⟨c₀, hs, hp⟩ := hc
  have hH'adj : ∀ a b, H'.Adj a b ↔ H.Adj a b ∧ ¬ s(a, b) = s(x, y) := by
    intro a b; simp [hH', SimpleGraph.deleteEdges_adj]
  set D := bdry H Δ (fun a b => s(a, b) = s(x, y)) with hD
  have hDadj : ∀ a b, D.Adj (Sum.inl a) (Sum.inl b) ↔ H'.Adj a b := by
    intro a b
    show H.Adj a b ∧ ¬ (s(a, b) = s(x, y) ∨ s(b, a) = s(x, y)) ↔ _
    rw [hH'adj, Sym2.eq_swap (a := b) (b := a)]
    simp
  have hdegle : ∀ v, H'.degree v ≤ H.degree v := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    apply Finset.card_le_card
    intro w hw
    simp only [SimpleGraph.mem_neighborFinset] at hw ⊢
    exact ((hH'adj _ _).1 hw).1
  -- injections of the leaves into missing colours
  have hι : ∀ v, ∃ ι : Fin (Δ - H.degree v) → Fin Δ, Function.Injective ι ∧
      ∀ j w, H'.Adj v w → c₀ v w ≠ ι j := by
    intro v
    have hcard := card_notCov (J := H') ⟨hs, hp⟩ v
    have hle : Fintype.card (Fin (Δ - H.degree v)) ≤
        Fintype.card ↥(Finset.univ.filter (fun c => ¬ Cov H' c₀ c v)) := by
      rw [Fintype.card_fin, Fintype.card_coe, hcard]
      have := hdegle v
      omega
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
    refine ⟨fun j => (e j).1, fun a b h => e.injective (Subtype.ext h), ?_⟩
    intro j w hw heq
    have := (e j).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this ⟨w, hw, heq⟩
  choose ι hιinj hιmiss using hι
  let FL : W → Leaf H Δ → Fin Δ := fun a l =>
    if h : l.1 = a then ι a ⟨l.2.1, by rw [← h]; exact l.2.2⟩ else ⟨0, hΔ⟩
  let F : (W ⊕ Leaf H Δ) → (W ⊕ Leaf H Δ) → Fin Δ := fun p q =>
    match p, q with
    | Sum.inl a, Sum.inl b => c₀ a b
    | Sum.inl a, Sum.inr l => FL a l
    | Sum.inr l, Sum.inl a => FL a l
    | Sum.inr _, Sum.inr _ => ⟨0, hΔ⟩
  have hFL_inj : ∀ a (l l' : Leaf H Δ), l.1 = a → l'.1 = a → FL a l = FL a l' → l = l' := by
    intro a l l' h h' e
    simp only [FL, dif_pos h, dif_pos h'] at e
    have := hιinj a e
    obtain ⟨a1, j⟩ := l
    obtain ⟨a2, j'⟩ := l'
    simp only at h h'
    subst h; subst h'
    simp only [Fin.mk.injEq] at this
    rw [Fin.ext this]
  have hFL_miss : ∀ a (l : Leaf H Δ), l.1 = a → ∀ w, H'.Adj a w → c₀ a w ≠ FL a l := by
    intro a l h w hw
    simp only [FL, dif_pos h]
    exact hιmiss a _ w hw
  have hPCol : PCol D F := by
    refine ⟨?_, ?_⟩
    · intro p q hpq
      rcases p with a | l <;> rcases q with b | l'
      · exact (hs a b ((hDadj a b).1 hpq) : c₀ a b = c₀ b a)
      · rfl
      · rfl
      · exact (hpq : False).elim
    · intro p q q' hq hq' e
      rcases p with a | l
      · rcases q with b | m <;> rcases q' with b' | m'
        · exact congrArg Sum.inl (hp a b b' ((hDadj a b).1 hq) ((hDadj a b').1 hq') (e : c₀ a b = c₀ a b'))
        · exfalso
          have hm' : m'.1 = a := hq'
          exact hFL_miss a m' hm' b ((hDadj a b).1 hq) e
        · exfalso
          have hm : m.1 = a := hq
          exact hFL_miss a m hm b' ((hDadj a b').1 hq') e.symm
        · have hm : m.1 = a := hq
          have hm' : m'.1 = a := hq'
          exact congrArg Sum.inr (hFL_inj a m m' hm hm' e)
      · have h1 : q = Sum.inl l.1 := by
          rcases q with b | m
          · exact congrArg Sum.inl (show b = l.1 from (show l.1 = b from hq).symm)
          · exact (hq : False).elim
        have h2 : q' = Sum.inl l.1 := by
          rcases q' with b | m
          · exact congrArg Sum.inl (show b = l.1 from (show l.1 = b from hq').symm)
          · exact (hq' : False).elim
        rw [h1, h2]
  have hdegD : ∀ v, D.degree (Sum.inl v) = Δ - (if v = x ∨ v = y then 1 else 0) := by
    intro v
    rw [bdry_degree_inl]
    have hd := H.degree_le_maxDegree v
    by_cases hv : v = x ∨ v = y
    · rw [if_pos hv]
      rcases hv with rfl | rfl
      · rw [filt_x H v y hxy]
        have : 1 ≤ H.degree v := Finset.card_pos.2 ⟨y, by simpa using hxy⟩
        omega
      · rw [filt_y H x v hxy]
        have : 1 ≤ H.degree v := Finset.card_pos.2 ⟨x, by simpa using hxy.symm⟩
        omega
    · rw [if_neg hv, filt_other H x y v (by tauto) (by tauto)]
      omega
  refine ⟨F, hPCol, ?_, ?_, ?_⟩
  · intro v hx hy c
    refine OverfullExplicit.Leaves.Repair.RepairD.cov_of_deg _ hPCol (u := Sum.inl v) ?_ c
    rw [hdegD, if_neg (by tauto)]; rfl
  · have := card_notCov hPCol (Sum.inl x)
    rw [this, hdegD, if_pos (Or.inl rfl)]; omega
  · have := card_notCov hPCol (Sum.inl y)
    rw [this, hdegD, if_pos (Or.inr rfl)]; omega

/-! ### pair counts (early) -/
section PairsEarly
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma pN_eq_card (S : Finset V) :
    pN G S = ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).card := by
  unfold pN
  rw [Finset.card_filter, Finset.sum_product]
  have h : ∀ a, (∑ b, if a ∈ S ∧ b ∈ S ∧ G.Adj a b then 1 else 0) =
      if a ∈ S then ∑ b ∈ S, (if G.Adj a b then 1 else 0) else 0 := by
    intro a
    by_cases ha : a ∈ S
    · simp only [ha, true_and, if_true]
      simp only [ite_and]
      rw [Finset.sum_ite_mem]; simp
    · simp [ha]
  simp only [h]
  rw [Finset.sum_ite_mem]; simp

open Classical in
lemma pairs_eq_twice_edges (X : Finset V) :
    ((X ×ˢ X).filter (fun p => G.Adj p.1 p.2)).card = 2 * (G.induce (X : Set V)).edgeFinset.card := by
  rw [← SimpleGraph.dart_card_eq_twice_card_edges, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun d _ => (d.fst.1, d.snd.1)) ?_ ?_ ?_
  · intro d _
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨d.fst.2, d.snd.2⟩, d.adj⟩
  · intro d1 _ d2 _ h
    simp only [Prod.mk.injEq] at h
    apply SimpleGraph.Dart.ext
    exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    exact ⟨⟨(⟨p.1, hp.1.1⟩, ⟨p.2, hp.1.2⟩), hp.2⟩, Finset.mem_univ _, rfl⟩

end PairsEarly

lemma mulmod2 (a c : ℕ) : (a * (c % 2)) % 2 = (c * a) % 2 := by
  rcases Nat.mod_two_eq_zero_or_one c with h | h
  · obtain ⟨k, hk⟩ : ∃ k, c = 2 * k := ⟨c / 2, by omega⟩
    subst hk; simp [Nat.mul_mod, mul_comm]
  · obtain ⟨k, hk⟩ : ∃ k, c = 2 * k + 1 := ⟨c / 2, by omega⟩
    subst hk; rw [h, mul_one, show (2*k+1)*a = a + 2*(k*a) by ring]; omega

/-! ### B-I, group D: the repair graph `J0` and its basic numerics -/

section BoundaryData
variable {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
  (gp : GoodPart H)

/-- two vertices lie in the same non-exceptional part -/
def Ain (a b : W) : Prop := gp.part a = gp.part b ∧ gp.part a ≠ none

instance Ain.dec (a b : W) : Decidable (Ain gp a b) := by unfold Ain; infer_instance

/-- the repair graph: `D(H,Δ)` minus all edges inside parts -/
noncomputable def J0 : SimpleGraph (W ⊕ Leaf H H.maxDegree) := bdry H H.maxDegree (Ain gp)

lemma Ain_symm (a b : W) : Ain gp a b → Ain gp b a := by
  rintro ⟨h1, h2⟩
  exact ⟨h1.symm, by rw [← h1]; exact h2⟩

lemma Cg_Ain {a b : W} (h : (Cg gp).Adj a b) : Ain gp a b := ⟨h.2.1, h.2.2.1⟩

lemma J0_le_Jp : J0 gp ≤ Jp gp := bdry_anti fun _ _ => Cg_Ain gp

open Classical in
/-- degree in `J0` of an original vertex of the exceptional set is `Δ` -/
lemma J0_degree_U (v : W) (hv : gp.part v = none) : (J0 gp).degree (Sum.inl v) = H.maxDegree := by
  classical
  unfold J0
  rw [bdry_degree_inl]
  have : (Finset.univ.filter (fun w => H.Adj v w ∧ ¬ (Ain gp v w ∨ Ain gp w v))).card = H.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, ?_⟩
      rintro (h1 | h1)
      · exact h1.2 hv
      · exact h1.2 (by rw [h1.1]; exact hv)
  rw [this]
  have := H.degree_le_maxDegree v
  omega

open Classical in
lemma Jp_degree_inl' (v : W) : (Jp gp).degree (Sum.inl v) = H.maxDegree - (Cg gp).degree v := by
  rw [Jp_degree_inl]
  have h5 := degree_split H (Cg gp) (Cg_le gp) v
  have h6 := H.degree_le_maxDegree v
  omega

open Classical in
lemma Jp_degree_inr (l : Leaf H H.maxDegree) : (Jp gp).degree (Sum.inr l) = 1 :=
  bdry_degree_inr H H.maxDegree _ l

open Classical in
lemma degree_mono_of_le {X : Type} [Fintype X] {G G' : SimpleGraph X} (h : G ≤ G') (v : X) :
    G.degree v ≤ G'.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_le_card
  intro w hw
  simp only [SimpleGraph.mem_neighborFinset] at hw ⊢
  exact h hw

open Classical in
lemma J0_degree_nonU (v : W) (hv : gp.part v ≠ none) : ((J0 gp).degree (Sum.inl v) : ℝ) ≤ gp.hv := by
  have h1 := degree_mono_of_le (J0_le_Jp gp) (Sum.inl v)
  rw [Jp_degree_inl'] at h1
  have h2 := Cg_deg_ge gp v hv
  have h3 : (((J0 gp).degree (Sum.inl v) : ℕ) : ℝ) ≤ ((H.maxDegree - (Cg gp).degree v : ℕ) : ℝ) :=
    Nat.cast_le.2 h1
  have h4 : (Cg gp).degree v ≤ H.maxDegree := by
    have := degree_split H (Cg gp) (Cg_le gp) v
    have := H.degree_le_maxDegree v
    omega
  rw [Nat.cast_sub h4] at h3
  linarith

open Classical in
/-- `2 e(J') = ∑ deg_{J'} ≤ hE + |U| Δ`: part vertices miss `Δ - d_A`, exceptional vertices have
degree at most `Δ`, and the leaves number `∑_v (Δ - d_H v)`. -/
lemma sum_deg_Jp_le :
    (∑ p : W ⊕ Leaf H H.maxDegree, (((Jp gp).degree p : ℕ) : ℝ)) ≤
      gp.hE + gp.hu * H.maxDegree := by
  rw [Fintype.sum_sum_type]
  have hl : ∑ l : Leaf H H.maxDegree, (((Jp gp).degree (Sum.inr l) : ℕ) : ℝ) =
      (Fintype.card (Leaf H H.maxDegree) : ℝ) := by
    simp [Jp_degree_inr]
  have hcard : Fintype.card (Leaf H H.maxDegree) = ∑ v : W, (H.maxDegree - H.degree v) := by
    simp [Fintype.card_sigma]
  have hcardR : (Fintype.card (Leaf H H.maxDegree) : ℝ) = ∑ v : W, ((H.maxDegree : ℝ) - H.degree v) := by
    rw [hcard, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [Nat.cast_sub (H.degree_le_maxDegree v)]
  have hv : ∀ v : W, (((Jp gp).degree (Sum.inl v) : ℕ) : ℝ) ≤
      (if gp.part v = none then (H.maxDegree : ℝ) else 0) +
      (if gp.part v ≠ none then (H.maxDegree : ℝ) - ∑ w, AM H gp.part gp.bip gp.side v w else 0) := by
    intro v
    by_cases hv : gp.part v = none
    · simp only [hv, if_true, ne_eq, not_true_eq_false, if_false, add_zero]
      have := Jp_degree_inl' gp v
      have : (Jp gp).degree (Sum.inl v) ≤ H.maxDegree := by omega
      exact_mod_cast this
    · simp only [hv, if_false, ne_eq, not_false_eq_true, if_true, zero_add]
      have h2 := Jp_degree_inl' gp v
      have h4 : (Cg gp).degree v ≤ H.maxDegree := by
        have := degree_split H (Cg gp) (Cg_le gp) v
        have := H.degree_le_maxDegree v
        omega
      rw [h2, Nat.cast_sub h4, AM_sum_eq]
  have hsumv : ∑ v : W, (((Jp gp).degree (Sum.inl v) : ℕ) : ℝ) ≤
      gp.hu * H.maxDegree + ∑ v ∈ Finset.univ.filter (fun v => gp.part v ≠ none),
        ((H.maxDegree : ℝ) - ∑ w, AM H gp.part gp.bip gp.side v w) := by
    refine (Finset.sum_le_sum (fun v _ => hv v)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_filter]
    refine add_le_add ?_ le_rfl
    have : ∑ v : W, (if gp.part v = none then (H.maxDegree : ℝ) else 0) =
        ((Finset.univ.filter (fun v => gp.part v = none)).card : ℝ) * H.maxDegree := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [this]
    have hU := gp.hU
    have e : ({v | gp.part v = none} : Set W).ncard = (Finset.univ.filter (fun v => gp.part v = none)).card := by
      rw [Set.ncard_eq_toFinset_card']; simp
    rw [e] at hU
    exact mul_le_mul_of_nonneg_right hU (Nat.cast_nonneg _)
  have hdef := gp.hdef
  rw [hl, hcardR]
  linarith

end BoundaryData

/-! ### B-I, group E: labels for the repair proposition -/

section Labels
variable {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
  (gp : GoodPart H) (lab : Fin 5 → Fin 4)

/-- the labelling of the vertices of the boundary graph by `Option (Fin 4)`: the leaves get label `3` -/
def pl : W ⊕ Leaf H H.maxDegree → Option (Fin 4) :=
  Sum.elim (fun v => (gp.part v).map lab) (fun _ => some 3)

/-- the labelling is injective on used labels and avoids `3` -/
structure LabOK : Prop where
  inj : ∀ v w i j, gp.part v = some i → gp.part w = some j → lab i = lab j → i = j
  lt3 : ∀ v i, gp.part v = some i → (lab i).val < 3

variable {gp lab}

lemma pl_inl_none (v : W) : pl gp lab (Sum.inl v) = none ↔ gp.part v = none := by
  simp [pl]

lemma pl_inl_eq (hl : LabOK gp lab) (v w : W) :
    pl gp lab (Sum.inl v) = pl gp lab (Sum.inl w) ↔ gp.part v = gp.part w := by
  simp only [pl, Sum.elim_inl]
  rcases hv : gp.part v with _ | i <;> rcases hw : gp.part w with _ | j
  · simp
  · simp
  · simp
  · simp only [Option.map_some, Option.some.injEq]
    constructor
    · intro h; exact hl.inj v w i j hv hw h
    · intro h; rw [h]

lemma pl_inl_ne3 (hl : LabOK gp lab) (v : W) : pl gp lab (Sum.inl v) ≠ some 3 := by
  simp only [pl, Sum.elim_inl]
  rcases hv : gp.part v with _ | i
  · simp
  · simp only [Option.map_some, ne_eq, Option.some.injEq]
    intro h
    have := hl.lt3 v i hv
    rw [h] at this
    simp at this

lemma pl_inr (l : Leaf H H.maxDegree) : pl gp lab (Sum.inr l) = some 3 := rfl

lemma J0_label_adj (hl : LabOK gp lab) :
    ∀ x y, (J0 gp).Adj x y → pl gp lab x = none ∨ pl gp lab y = none ∨ pl gp lab x ≠ pl gp lab y := by
  intro x y h
  rcases x with a | l <;> rcases y with b | l'
  · have h' : H.Adj a b ∧ ¬ (Ain gp a b ∨ Ain gp b a) := h
    by_cases ha : gp.part a = none
    · left; exact (pl_inl_none a).2 ha
    · right; right
      intro he
      rw [pl_inl_eq hl] at he
      exact h'.2 (Or.inl ⟨he, ha⟩)
  · right; right
    rw [pl_inr]; exact pl_inl_ne3 hl a
  · right; right
    rw [pl_inr]; exact (pl_inl_ne3 hl b).symm
  · exact (h : False).elim

open Classical in
lemma J0_pl_none_degree (v : W ⊕ Leaf H H.maxDegree) (hv : pl gp lab v = none) :
    (J0 gp).degree v = H.maxDegree := by
  rcases v with a | l
  · exact J0_degree_U gp a ((pl_inl_none a).1 hv)
  · exact absurd hv (by simp [pl])

open Classical in
lemma J0_degree_part (v : W) (hv : gp.part v ≠ none) :
    (J0 gp).degree (Sum.inl v) +
      (Finset.univ.filter (fun w => H.Adj v w ∧ gp.part w = gp.part v)).card = H.maxDegree := by
  unfold J0
  rw [bdry_degree_inl]
  have hF : (Finset.univ.filter (fun w => H.Adj v w ∧ ¬ (Ain gp v w ∨ Ain gp w v))) =
      (H.neighborFinset v).filter (fun w => ¬ gp.part w = gp.part v) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun h => h2 (Or.inr ⟨h, ?_⟩)⟩
      rw [h]; exact hv
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rintro (h | h)
      · exact h2 h.1.symm
      · exact h2 h.1
  have hC : (Finset.univ.filter (fun w => H.Adj v w ∧ gp.part w = gp.part v)) =
      (H.neighborFinset v).filter (fun w => gp.part w = gp.part v) := by
    ext w; simp [SimpleGraph.mem_neighborFinset]
  rw [hF, hC]
  have h1 := Finset.card_filter_add_card_filter_not (s := H.neighborFinset v) (fun w => gp.part w = gp.part v)
  rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
  have h2 := H.degree_le_maxDegree v
  omega

open Classical in
/-- the parity targets of the repair proposition: `|V_j| mod 2` for parts, `|V(H)| mod 2` for the leaves -/
noncomputable def pp (gp : GoodPart H) (lab : Fin 5 → Fin 4) : Fin 4 → ℕ := fun j =>
  if j = 3 then Fintype.card W % 2
  else (Finset.univ.filter (fun v : W => pl gp lab (Sum.inl v) = some j)).card % 2

lemma pN_even (S : Finset W) : Even (pN H S) := by
  rw [pN_eq_card, pairs_eq_twice_edges]
  exact ⟨_, by ring⟩

open Classical in
lemma J0_parity (hl : LabOK gp lab) (j : Fin 4) :
    (∑ p : W ⊕ Leaf H H.maxDegree, if pl gp lab p = some j then (J0 gp).degree p else 0) % 2 =
      H.maxDegree * pp gp lab j % 2 := by
  rw [Fintype.sum_sum_type]
  by_cases hj : j = 3
  · subst hj
    have h1 : ∑ v : W, (if pl gp lab (Sum.inl v) = some 3 then (J0 gp).degree (Sum.inl v) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro v _; rw [if_neg (pl_inl_ne3 hl v)]
    have h2 : ∑ l : Leaf H H.maxDegree, (if pl gp lab (Sum.inr l) = some 3 then (J0 gp).degree (Sum.inr l) else 0)
        = ∑ v : W, (H.maxDegree - H.degree v) := by
      have : ∀ l : Leaf H H.maxDegree, (if pl gp lab (Sum.inr l) = some 3 then (J0 gp).degree (Sum.inr l) else 0) = 1 := by
        intro l; rw [pl_inr, if_pos rfl]; exact bdry_degree_inr H H.maxDegree _ l
      simp only [this, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      simp [Fintype.card_sigma]
    rw [h1, h2, zero_add]
    have h3 := H.sum_degrees_eq_twice_card_edges
    have h4 : ∑ v : W, (H.maxDegree - H.degree v) + ∑ v : W, H.degree v = ∑ v : W, H.maxDegree := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun v _ => by have := H.degree_le_maxDegree v; omega)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h4
    simp only [pp, if_true]
    rw [h3] at h4
    have := mulmod2 H.maxDegree (Fintype.card W)
    omega
  · have h2 : ∑ l : Leaf H H.maxDegree, (if pl gp lab (Sum.inr l) = some j then (J0 gp).degree (Sum.inr l) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro l _
      rw [pl_inr, if_neg]
      intro h; exact hj (Option.some.inj h).symm
    rw [h2, add_zero]
    set Vj := Finset.univ.filter (fun v : W => pl gp lab (Sum.inl v) = some j) with hVj
    have hsum : ∑ v : W, (if pl gp lab (Sum.inl v) = some j then (J0 gp).degree (Sum.inl v) else 0) =
        ∑ v ∈ Vj, (J0 gp).degree (Sum.inl v) := by
      rw [hVj, Finset.sum_filter]
    rw [hsum]
    have hmem : ∀ v ∈ Vj, gp.part v ≠ none := by
      intro v hv
      simp only [hVj, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      intro h
      rw [← pl_inl_none] at h
      rw [hv] at h; exact absurd h (by simp)
    have hdeg : ∀ v ∈ Vj, (J0 gp).degree (Sum.inl v) + (Finset.univ.filter (fun w => H.Adj v w ∧ gp.part w = gp.part v)).card = H.maxDegree :=
      fun v hv => J0_degree_part (gp := gp) v (hmem v hv)
    have hc : ∀ v ∈ Vj, (Finset.univ.filter (fun w => H.Adj v w ∧ gp.part w = gp.part v)).card =
        ∑ w, (if v ∈ Vj ∧ w ∈ Vj ∧ H.Adj v w then 1 else 0) := by
      intro v hv
      rw [← Finset.card_filter]
      congr 1
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨hv, ?_, h1⟩
        simp only [hVj, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        rw [← hv, pl_inl_eq hl]; exact h2
      · rintro ⟨-, h2, h1⟩
        refine ⟨h1, ?_⟩
        simp only [hVj, Finset.mem_filter, Finset.mem_univ, true_and] at hv h2
        have := (pl_inl_eq hl w v).1 (h2.trans hv.symm)
        exact this
    have hsumc : ∑ v ∈ Vj, (Finset.univ.filter (fun w => H.Adj v w ∧ gp.part w = gp.part v)).card = pN H Vj := by
      unfold pN
      rw [Finset.sum_congr rfl hc]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => a ∈ Vj)]
      have : ∑ a ∈ Finset.univ.filter (fun a => ¬ a ∈ Vj), ∑ b, (if a ∈ Vj ∧ b ∈ Vj ∧ H.Adj a b then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero; intro a ha
        simp only [Finset.mem_filter] at ha
        apply Finset.sum_eq_zero; intro b _; simp [ha.2]
      rw [this, add_zero]
      have h' : Finset.univ.filter (fun a => a ∈ Vj) = Vj := by ext; simp
      rw [h']
    have hev := pN_even (H := H) Vj
    have htot : ∑ v ∈ Vj, (J0 gp).degree (Sum.inl v) + pN H Vj = Vj.card * H.maxDegree := by
      rw [← hsumc, ← Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl hdeg]
      simp
    simp only [pp, if_neg hj]
    obtain ⟨t, ht⟩ := hev
    have := mulmod2 H.maxDegree Vj.card
    have e : (Finset.univ.filter (fun v : W => pl gp lab (Sum.inl v) = some j)) = Vj := hVj.symm
    rw [e]
    omega

lemma PCol_mono {X : Type} {G G' : SimpleGraph X} {Δ : ℕ} {f : X → X → Fin Δ} (h : G ≤ G')
    (hf : PCol G' f) : PCol G f :=
  ⟨fun v w hvw => hf.1 v w (h hvw), fun v w w' h1 h2 e => hf.2 v w w' (h h1) (h h2) e⟩

/-- an edge inside a part exists -/
lemma exists_Cg_edge {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) (hm : Fintype.card W < 3 * H.maxDegree) : ∃ x y, (Cg gp).Adj x y := by
  classical
  obtain ⟨v, hv⟩ := gp.hne
  have h1 := Cg_deg_ge gp v hv
  have h2 := gp.h6
  have hpos : 0 < (Cg gp).degree v := by
    have : (0 : ℝ) < ((Cg gp).degree v : ℕ) := by
      have hm0 : (0 : ℝ) ≤ Fintype.card W := Nat.cast_nonneg _
      linarith
    exact_mod_cast this
  obtain ⟨y, hy⟩ := (SimpleGraph.degree_pos_iff_exists_adj _ _).1 hpos
  exact ⟨v, y, hy⟩

lemma J0_le_De {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) (x y : W) (hxy : (Cg gp).Adj x y) :
    J0 gp ≤ bdry H H.maxDegree (fun a b => s(a, b) = s(x, y)) := by
  refine bdry_anti fun c d hcd => ?_
  rcases Sym2.eq_iff.1 hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Cg_Ain gp hxy
  · exact Ain_symm gp _ _ (Cg_Ain gp hxy)

end Labels

section E7
variable {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
  (gp : GoodPart H) (lab : Fin 5 → Fin 4)

/-- the compatibility of a colour class with the parity targets (the `good` of `RepairThm`) -/
def GoodCol (f : (W ⊕ Leaf H H.maxDegree) → (W ⊕ Leaf H H.maxDegree) → Fin H.maxDegree)
    (c : Fin H.maxDegree) : Prop :=
  (∀ u, pl gp lab u = none → Cov (J0 gp) f c u) ∧
    ∀ i, (({v | pl gp lab v = some i ∧ Cov (J0 gp) f c v} : Set _).ncard + pp gp lab i) % 2 = 0

variable {gp lab}

open Classical in
lemma J0_E7 (hl : LabOK gp lab) (hm : Fintype.card W < 3 * H.maxDegree)
    (hΔ : 0 < H.maxDegree)
    (hmin : ∀ e ∈ H.edgeSet, Colourable (H.deleteEdges {e}) H.maxDegree) :
    ∃ f, PCol (J0 gp) f ∧ ({c | ¬ GoodCol gp lab f c} : Set (Fin H.maxDegree)).ncard ≤ 2 := by
  obtain ⟨x, y, hxy⟩ := exists_Cg_edge gp hm
  have hH : H.Adj x y := Cg_le gp hxy
  obtain ⟨F, hF, hcov, hx, hy⟩ := exists_Dcol H x y hH hΔ (hmin _ (H.mem_edgeSet.2 hH))
  set De := bdry H H.maxDegree (fun a b => s(a, b) = s(x, y)) with hDe
  have hle : J0 gp ≤ De := J0_le_De gp x y hxy
  refine ⟨F, PCol_mono hle hF, ?_⟩
  -- the edges of `D - e` missing from `J0` lie inside a part
  have hnew : ∀ p q, De.Adj p q → ¬ (J0 gp).Adj p q →
      pl gp lab p = pl gp lab q ∧ pl gp lab p ≠ none := by
    intro p q h h'
    obtain ⟨a, b, rfl, rfl, hA⟩ := bdry_new h h'
    have hA : Ain gp a b := hA.elim id (Ain_symm gp _ _)
    exact ⟨(pl_inl_eq hl a b).2 hA.1, fun hn => hA.2 ((pl_inl_none a).1 hn)⟩
  set exc : Finset (Fin H.maxDegree) :=
    Finset.univ.filter (fun c => ¬ Cov De F c (Sum.inl x)) ∪
      Finset.univ.filter (fun c => ¬ Cov De F c (Sum.inl y)) with hexc
  have hgood : ∀ c, c ∉ exc → GoodCol gp lab F c := by
    intro c hc
    have hall : ∀ v : W, Cov De F c (Sum.inl v) := by
      intro v
      by_cases hvx : v = x
      · subst hvx; by_contra h; exact hc (Finset.mem_union_left _ (by simpa using h))
      by_cases hvy : v = y
      · subst hvy; by_contra h; exact hc (Finset.mem_union_right _ (by simpa using h))
      exact hcov v hvx hvy c
    refine ⟨fun u hu => ?_, fun j => ?_⟩
    · rcases u with v | l
      · obtain ⟨w, hw, hFw⟩ := hall v
        exact ⟨w, by_contra fun hn => (hnew _ _ hw hn).2 hu, hFw⟩
      · exact absurd hu (by simp [pl])
    -- the parity of each label class is the same in `D - e` and in `J0`
    have h1 : ({v | pl gp lab v = some j ∧ Cov De F c v} : Set _).ncard % 2 =
        ({v | pl gp lab v = some j ∧ Cov (J0 gp) F c v} : Set _).ncard % 2 :=
      cov_parity_sub hle hF _ (fun u v h h' => by rw [(hnew u v h h').1]) c
    by_cases hj : j = 3
    · -- leaves: the class of `c` covers an even number of vertices, among them all of `W`
      subst hj
      have hT : Even ({v | ∃ w, De.Adj v w ∧ F v w = c} : Set _).ncard :=
        even_matched (fun v w => De.Adj v w ∧ F v w = c)
          (fun a b ⟨h1, h2⟩ => ⟨h1.symm, (hF.1 a b h1).symm.trans h2⟩)
          (fun a b b' ⟨h1, h2⟩ ⟨h1', h2'⟩ => hF.2 a b b' h1 h1' (h2.trans h2'.symm))
          (fun a ⟨h1, _⟩ => De.loopless.irrefl a h1)
      have hsplit : ({v | ∃ w, De.Adj v w ∧ F v w = c} : Set _) =
          Set.range Sum.inl ∪ {v | pl gp lab v = some 3 ∧ Cov De F c v} := by
        ext (a | l)
        · simp only [Set.mem_union, Set.mem_range, exists_apply_eq_apply, true_or, iff_true]
          exact hall a
        · simp [pl, Cov]
      have hdisj : Disjoint (Set.range (Sum.inl : W → W ⊕ Leaf H H.maxDegree))
          {v | pl gp lab v = some 3 ∧ Cov De F c v} := by
        rw [Set.disjoint_left]; rintro _ ⟨a, rfl⟩ ⟨h, -⟩; exact pl_inl_ne3 hl a h
      rw [hsplit, Set.ncard_union_eq hdisj, Set.ncard_range_of_injective Sum.inl_injective,
        Nat.card_eq_fintype_card] at hT
      simp only [pp, if_true]
      obtain ⟨t, ht⟩ := hT
      omega
    · -- a part label: every vertex of `W` is covered in `D - e`
      have hS : ({v | pl gp lab v = some j ∧ Cov De F c v} : Set _) =
          Sum.inl '' ↑(Finset.univ.filter (fun v : W => pl gp lab (Sum.inl v) = some j)) := by
        ext (a | l)
        · simp only [Set.mem_setOf_eq, Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and,
            Sum.inl.injEq, exists_eq_right]
          exact ⟨fun h => h.1, fun h => ⟨h, hall a⟩⟩
        · simp [pl, Ne.symm hj]
      rw [hS, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_coe_finset] at h1
      simp only [pp, if_neg hj]
      omega
  refine le_trans (Set.ncard_le_ncard (t := (exc : Set (Fin H.maxDegree))) ?_ (Set.toFinite _)) ?_
  · intro c hc
    by_contra hcx
    exact hc (hgood c hcx)
  · rw [Set.ncard_coe_finset]; exact (Finset.card_union_le _ _).trans (by omega)

end E7

/-! ### B-I, group F: cut conditions for the repair proposition -/

section Dcut
variable {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]

/-- the leaf completion `D(H,Δ)` -/
def Dg : SimpleGraph (W ⊕ Leaf H H.maxDegree) := bdry H H.maxDegree (fun _ _ => False)

open Classical in
lemma Dg_adj_inl (a b : W) : (Dg H).Adj (Sum.inl a) (Sum.inl b) ↔ H.Adj a b := by
  show H.Adj a b ∧ ¬ (False ∨ False) ↔ _
  simp

open Classical in
lemma Dg_degree_inl (v : W) : (Dg H).degree (Sum.inl v) = H.maxDegree := by
  have h := bdry_degree_inl H H.maxDegree (fun _ _ => False) v
  have e : (Finset.univ.filter (fun w => H.Adj v w ∧ ¬ ((fun _ _ => False : W → W → Prop) v w ∨
      (fun _ _ => False : W → W → Prop) w v))).card = H.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext w
    simp
  rw [e] at h
  have := H.degree_le_maxDegree v
  show (bdry H H.maxDegree (fun _ _ => False)).degree (Sum.inl v) = _
  omega

open Classical in
lemma Dg_degree_inr (l : Leaf H H.maxDegree) : (Dg H).degree (Sum.inr l) = 1 := by
  classical
  exact bdry_degree_inr H H.maxDegree _ l

open Classical in
lemma pN_Dg_map (X : Finset W) :
    pN (Dg H) (X.map Function.Embedding.inl) = pN H X := by
  unfold pN
  rw [Fintype.sum_sum_type]
  have h2 : ∀ l : Leaf H H.maxDegree, (∑ q : W ⊕ Leaf H H.maxDegree,
      if Sum.inr l ∈ X.map Function.Embedding.inl ∧ q ∈ X.map Function.Embedding.inl ∧
        (Dg H).Adj (Sum.inr l) q then 1 else 0) = 0 := by
    intro l; apply Finset.sum_eq_zero; intro q _; simp
  simp only [h2, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Fintype.sum_sum_type]
  have h3 : ∀ l : Leaf H H.maxDegree, ((if (Sum.inl a : W ⊕ Leaf H H.maxDegree) ∈ X.map Function.Embedding.inl ∧
      (Sum.inr l : W ⊕ Leaf H H.maxDegree) ∈ X.map Function.Embedding.inl ∧
      (Dg H).Adj (Sum.inl a) (Sum.inr l) then 1 else 0 : ℕ)) = 0 := by
    intro l; simp
  simp only [h3, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  by_cases h : a ∈ X ∧ b ∈ X ∧ H.Adj a b
  · rw [if_pos h, if_pos]
    refine ⟨by simpa using h.1, by simpa using h.2.1, (Dg_adj_inl H a b).2 h.2.2⟩
  · rw [if_neg h, if_neg]
    rintro ⟨h1, h2, h3⟩
    exact h ⟨by simpa using h1, by simpa using h2, (Dg_adj_inl H a b).1 h3⟩

open Classical in
lemma cutN_Dg_map (X : Finset W) :
    cutN (Dg H) (X.map Function.Embedding.inl) + pN H X = H.maxDegree * X.card := by
  have h := deg_sum (Dg H) (X.map Function.Embedding.inl)
  rw [pN_Dg_map] at h
  rw [Finset.sum_map] at h
  have h2 : ∑ x ∈ X, (Dg H).degree ((Function.Embedding.inl : W ↪ W ⊕ Leaf H H.maxDegree) x) =
      X.card * H.maxDegree := by
    exact Finset.sum_const_nat (fun x _ => Dg_degree_inl H x)
  rw [h2] at h
  rw [mul_comm] at h
  omega

open Classical in
lemma cut_ge_of_odd (hfeas : ∀ X : Finset W, Odd X.card →
      ((X ×ˢ X).filter (fun p => H.Adj p.1 p.2)).card ≤ H.maxDegree * (X.card - 1))
    (X : Finset W) (hX : Odd X.card) :
    H.maxDegree ≤ cutN (Dg H) (X.map Function.Embedding.inl) := by
  have h1 := cutN_Dg_map H X
  have h2 := hfeas X hX
  rw [← pN_eq_card] at h2
  obtain ⟨j, hj⟩ : ∃ j, X.card = j + 1 := ⟨X.card - 1, by have := hX.pos; omega⟩
  rw [hj] at h1 h2
  simp only [Nat.add_sub_cancel] at h2
  nlinarith

open Classical in
lemma dN_le_two (hfeas : ∀ X : Finset W, Odd X.card →
      ((X ×ˢ X).filter (fun p => H.Adj p.1 p.2)).card ≤ H.maxDegree * (X.card - 1))
    (X : Finset W) (hX : Even X.card) (p : W ⊕ Leaf H H.maxDegree) :
    2 * dN (Dg H) (X.map Function.Embedding.inl) p ≤ cutN (Dg H) (X.map Function.Embedding.inl) := by
  set S := X.map (Function.Embedding.inl : W ↪ W ⊕ Leaf H H.maxDegree) with hS
  rcases p with a | l
  · by_cases ha : a ∈ X
    · have hmem : (Sum.inl a : W ⊕ Leaf H H.maxDegree) ∈ S := by simp [hS, ha]
      have h1 := toggle_erase (Dg H) S (Sum.inl a) hmem
      have e : S.erase (Sum.inl a) = (X.erase a).map Function.Embedding.inl := by
        ext p; rcases p with b | l <;> simp [hS]
      rw [e, Dg_degree_inl] at h1
      have hodd : Odd (X.erase a).card := by
        rw [Finset.card_erase_of_mem ha]
        obtain ⟨t, ht⟩ := hX
        have : 0 < X.card := Finset.card_pos.2 ⟨a, ha⟩
        exact ⟨t - 1, by omega⟩
      have := cut_ge_of_odd H hfeas _ hodd
      omega
    · have hmem : (Sum.inl a : W ⊕ Leaf H H.maxDegree) ∉ S := by simp [hS, ha]
      have h1 := toggle_insert (Dg H) S (Sum.inl a) hmem
      have e : insert (Sum.inl a) S = (insert a X).map Function.Embedding.inl := by
        ext p; rcases p with b | l <;> simp [hS]
      rw [e, Dg_degree_inl] at h1
      have hodd : Odd (insert a X).card := by
        rw [Finset.card_insert_of_notMem ha]
        obtain ⟨t, ht⟩ := hX
        exact ⟨t, by omega⟩
      have := cut_ge_of_odd H hfeas _ hodd
      omega
  · -- a leaf: toggling it gives `cut(S) + 1 = cut(S + l) + 2 d(l)`, and `cut(S)` is even
    have ht := toggle_insert (Dg H) S (Sum.inr l) (by simp [hS])
    rw [Dg_degree_inr] at ht
    have hcut := cutN_Dg_map H X
    obtain ⟨t, ht'⟩ := hX
    obtain ⟨s, hs⟩ := pN_even (H := H) X
    have hmul : H.maxDegree * (t + t) = H.maxDegree * t + H.maxDegree * t := by ring
    rw [hs, ht', ← hS] at hcut
    omega

end Dcut

section CutTransfer
variable {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
  {gp : GoodPart H} {lab : Fin 5 → Fin 4}

/-- compatibility of a vertex set with a label set -/
def Compat (gp : GoodPart H) (lab : Fin 5 → Fin 4) (S : Finset (W ⊕ Leaf H H.maxDegree))
    (I : Finset (Fin 4)) : Prop := ∀ v i, pl gp lab v = some i → (v ∈ S ↔ i ∈ I)

lemma J0_adj_iff_Dg (hl : LabOK gp lab) {S : Finset (W ⊕ Leaf H H.maxDegree)} {I : Finset (Fin 4)}
    (hc : Compat gp lab S I) (p q : W ⊕ Leaf H H.maxDegree) :
    ((J0 gp).Adj p q ∧ (p ∈ S ↔ q ∉ S)) ↔ ((Dg H).Adj p q ∧ (p ∈ S ↔ q ∉ S)) := by
  rcases p with a | l <;> rcases q with b | l'
  · constructor
    · rintro ⟨h, h2⟩
      exact ⟨(Dg_adj_inl H a b).2 ((h : H.Adj a b ∧ ¬ (Ain gp a b ∨ Ain gp b a)).1), h2⟩
    · rintro ⟨h, h2⟩
      refine ⟨⟨(Dg_adj_inl H a b).1 h, ?_⟩, h2⟩
      have key : Ain gp a b → False := by
        rintro ⟨h1, h3⟩
        obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 h3
        have e1 : pl gp lab (Sum.inl a) = some (lab i) := by simp [pl, hi]
        have e2 : pl gp lab (Sum.inl b) = some (lab i) := by simp [pl, ← h1, hi]
        have := hc _ _ e1
        have := hc _ _ e2
        simp_all
      rintro (h' | h')
      · exact key h'
      · exact key (Ain_symm gp _ _ h')
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl

open Classical in
lemma d_eq_dN (hl : LabOK gp lab) {S : Finset (W ⊕ Leaf H H.maxDegree)} {I : Finset (Fin 4)}
    (hc : Compat gp lab S I) (v : W ⊕ Leaf H H.maxDegree) :
    ({w | (J0 gp).Adj v w ∧ (v ∈ S ↔ w ∉ S)} : Set _).ncard = dN (Dg H) S v := by
  have e : ({w | (J0 gp).Adj v w ∧ (v ∈ S ↔ w ∉ S)} : Set (W ⊕ Leaf H H.maxDegree)) =
      ↑(Finset.univ.filter (fun w => (Dg H).Adj v w ∧ (v ∈ S ↔ w ∉ S))) := by
    ext w
    simp only [Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_univ, true_and]
    exact J0_adj_iff_Dg hl hc v w
  rw [e, Set.ncard_coe_finset, Finset.card_filter]
  rfl

open Classical in
lemma compat_card (hl : LabOK gp lab) (Y : Finset W) (I : Finset (Fin 4))
    (hY : ∀ a i, pl gp lab (Sum.inl a) = some i → (a ∈ Y ↔ i ∈ I)) :
    Y.card = (Y.filter (fun a => pl gp lab (Sum.inl a) = none)).card +
      ∑ i ∈ I, (Finset.univ.filter (fun a : W => pl gp lab (Sum.inl a) = some i)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun a => pl gp lab (Sum.inl a))
    (t := (Finset.univ : Finset (Option (Fin 4)))) (fun _ _ => Finset.mem_univ _)]
  rw [Fintype.sum_option]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin 4 => i ∈ I)]
  have h1 : Finset.univ.filter (fun i : Fin 4 => i ∈ I) = I := by ext; simp
  rw [h1]
  have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin 4 => ¬ i ∈ I),
      (Y.filter (fun a => pl gp lab (Sum.inl a) = some i)).card = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro a ha
    simp only [Finset.mem_filter] at ha
    exact hi ((hY a i ha.2).1 ha.1)
  rw [h2, add_zero]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h; exact h.2
  · intro h; exact ⟨(hY a i h).2 hi, h⟩

open Classical in
lemma orig_parity (hl : LabOK gp lab) {S : Finset (W ⊕ Leaf H H.maxDegree)} {I : Finset (Fin 4)}
    (hc : Compat gp lab S I) :
    ((Finset.univ.filter (fun a : W => (Sum.inl a : W ⊕ Leaf H H.maxDegree) ∈ S)).card +
        (if (3 : Fin 4) ∈ I then Fintype.card W else 0)) % 2 =
      ((({v | v ∈ S ∧ pl gp lab v = none} : Set (W ⊕ Leaf H H.maxDegree)).ncard) +
        ∑ i ∈ I, pp gp lab i) % 2 := by
  set Y := Finset.univ.filter (fun a : W => (Sum.inl a : W ⊕ Leaf H H.maxDegree) ∈ S) with hY
  have hcard := compat_card hl Y I (fun a i hi => by
    simp only [hY, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hc _ _ hi)
  have hU : (Y.filter (fun a => pl gp lab (Sum.inl a) = none)).card =
      ({v | v ∈ S ∧ pl gp lab v = none} : Set (W ⊕ Leaf H H.maxDegree)).ncard := by
    have e : ({v | v ∈ S ∧ pl gp lab v = none} : Set (W ⊕ Leaf H H.maxDegree)) =
        Sum.inl '' (↑(Y.filter (fun a => pl gp lab (Sum.inl a) = none)) : Set W) := by
      ext p
      rcases p with a | l
      · simp [hY]
      · simp [pl]
    rw [e, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_coe_finset]
  have hV3 : (Finset.univ.filter (fun a : W => pl gp lab (Sum.inl a) = some 3)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact pl_inl_ne3 hl a ha
  have hterm : ∀ i : Fin 4, ((Finset.univ.filter (fun a : W => pl gp lab (Sum.inl a) = some i)).card +
      (if i = 3 then Fintype.card W else 0)) % 2 = pp gp lab i % 2 := by
    intro i
    by_cases hi : i = 3
    · subst hi
      simp only [hV3, pp, if_true, zero_add]
      omega
    · simp [pp, hi]
  have hsum : (∑ i ∈ I, ((Finset.univ.filter (fun a : W => pl gp lab (Sum.inl a) = some i)).card +
      (if i = 3 then Fintype.card W else 0))) % 2 = (∑ i ∈ I, pp gp lab i) % 2 := by
    rw [Finset.sum_nat_mod, Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.sum_nat_mod]
  rw [Finset.sum_add_distrib] at hsum
  have h3 : ∑ i ∈ I, (if i = 3 then Fintype.card W else 0) = if (3 : Fin 4) ∈ I then Fintype.card W else 0 := by
    rw [Finset.sum_ite_eq']
  rw [h3] at hsum
  omega

open Classical in
lemma cut_reduce (hl : LabOK gp lab) {S : Finset (W ⊕ Leaf H H.maxDegree)} {I : Finset (Fin 4)}
    (hc : Compat gp lab S I) :
    ∃ X : Finset W, cutN (Dg H) S = cutN (Dg H) (X.map Function.Embedding.inl) ∧
      (∀ v, dN (Dg H) S v = dN (Dg H) (X.map Function.Embedding.inl) v) ∧
      X.card % 2 = ((({v | v ∈ S ∧ pl gp lab v = none} : Set (W ⊕ Leaf H H.maxDegree)).ncard) +
        ∑ i ∈ I, pp gp lab i) % 2 := by
  have hpar := orig_parity hl hc
  set Xo := Finset.univ.filter (fun a : W => (Sum.inl a : W ⊕ Leaf H H.maxDegree) ∈ S) with hXo
  have hleaf : ∀ l : Leaf H H.maxDegree, (Sum.inr l : W ⊕ Leaf H H.maxDegree) ∈ S ↔ (3 : Fin 4) ∈ I :=
    fun l => hc _ _ (pl_inr l)
  by_cases h3 : (3 : Fin 4) ∈ I
  · refine ⟨Xoᶜ, ?_, ?_, ?_⟩
    · have e : Sᶜ = Xoᶜ.map Function.Embedding.inl := by
        ext p; rcases p with a | l
        · simp [hXo]
        · simp [(hleaf l).2 h3]
      rw [← cutN_compl (Dg H) S, e]
    · intro v
      have e : Sᶜ = Xoᶜ.map Function.Embedding.inl := by
        ext p; rcases p with a | l
        · simp [hXo]
        · simp [(hleaf l).2 h3]
      rw [← dN_compl (Dg H) S, e]
    · rw [Finset.card_compl]
      have : Xo.card ≤ Fintype.card W := Finset.card_le_univ _
      simp only [h3, if_true] at hpar
      omega
  · refine ⟨Xo, ?_, ?_, ?_⟩
    · have e : S = Xo.map Function.Embedding.inl := by
        ext p; rcases p with a | l
        · simp [hXo]
        · simp only [Finset.mem_map, Function.Embedding.inl_apply, reduceCtorEq, and_false,
            exists_false, iff_false]
          intro h; exact h3 ((hleaf l).1 h)
      rw [← e]
    · intro v
      have e : S = Xo.map Function.Embedding.inl := by
        ext p; rcases p with a | l
        · simp [hXo]
        · simp only [Finset.mem_map, Function.Embedding.inl_apply, reduceCtorEq, and_false,
            exists_false, iff_false]
          intro h; exact h3 ((hleaf l).1 h)
      rw [← e]
    · simp only [h3, if_false, add_zero] at hpar
      exact hpar

lemma repair_cut_odd (hl : LabOK gp lab)
    (hfeas : ∀ X : Finset W, Odd X.card →
      ((X ×ˢ X).filter (fun p => H.Adj p.1 p.2)).card ≤ H.maxDegree * (X.card - 1))
    (S : Finset (W ⊕ Leaf H H.maxDegree)) (I : Finset (Fin 4)) (hc : Compat gp lab S I)
    (hodd : ((({v | v ∈ S ∧ pl gp lab v = none} : Set (W ⊕ Leaf H H.maxDegree)).ncard) +
        ∑ i ∈ I, pp gp lab i) % 2 = 1) :
    H.maxDegree ≤ ∑ v ∈ S, ({w | (J0 gp).Adj v w ∧ (v ∈ S ↔ w ∉ S)} : Set _).ncard := by
  classical
  obtain ⟨X, h1, h2, h3⟩ := cut_reduce hl hc
  have : ∑ v ∈ S, ({w | (J0 gp).Adj v w ∧ (v ∈ S ↔ w ∉ S)} : Set _).ncard = cutN (Dg H) S := by
    rw [cutN_eq_sum]
    exact Finset.sum_congr rfl (fun v _ => d_eq_dN hl hc v)
  rw [this, h1]
  exact cut_ge_of_odd H hfeas X (Nat.odd_iff.2 (by omega))

lemma repair_cut_even (hl : LabOK gp lab)
    (hfeas : ∀ X : Finset W, Odd X.card →
      ((X ×ˢ X).filter (fun p => H.Adj p.1 p.2)).card ≤ H.maxDegree * (X.card - 1))
    (S : Finset (W ⊕ Leaf H H.maxDegree)) (I : Finset (Fin 4)) (hc : Compat gp lab S I)
    (heven : ((({v | v ∈ S ∧ pl gp lab v = none} : Set (W ⊕ Leaf H H.maxDegree)).ncard) +
        ∑ i ∈ I, pp gp lab i) % 2 = 0) (v : W ⊕ Leaf H H.maxDegree) :
    2 * ({w | (J0 gp).Adj v w ∧ (v ∈ S ↔ w ∉ S)} : Set _).ncard ≤
      ∑ v ∈ S, ({w | (J0 gp).Adj v w ∧ (v ∈ S ↔ w ∉ S)} : Set _).ncard := by
  classical
  obtain ⟨X, h1, h2, h3⟩ := cut_reduce hl hc
  have : ∑ v ∈ S, ({w | (J0 gp).Adj v w ∧ (v ∈ S ↔ w ∉ S)} : Set _).ncard = cutN (Dg H) S := by
    rw [cutN_eq_sum]
    exact Finset.sum_congr rfl (fun v _ => d_eq_dN hl hc v)
  rw [this, h1, d_eq_dN hl hc v, h2]
  exact dN_le_two H hfeas X (Nat.even_iff.2 (by omega)) v

end CutTransfer

open Classical in
lemma exists_lab {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) (hm : Fintype.card W < 3 * H.maxDegree) : ∃ lab : Fin 5 → Fin 4, LabOK gp lab := by
  set U := Finset.univ.filter (fun i : Fin 5 => ∃ v, gp.part v = some i) with hU
  have hc := used_le_three gp hm
  have hle : Fintype.card U ≤ Fintype.card (Fin 3) := by
    simpa [Fintype.card_coe] using hc
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
  refine ⟨fun i => if h : i ∈ U then Fin.castSucc (e ⟨i, h⟩) else 0, ?_, ?_⟩
  · intro v w i j hv hw h
    have hi : i ∈ U := by simp [hU]; exact ⟨v, hv⟩
    have hj : j ∈ U := by simp [hU]; exact ⟨w, hw⟩
    simp only [hi, hj, dif_pos, Fin.castSucc_inj] at h
    have := e.injective h
    simpa using this
  · intro v i hv
    have hi : i ∈ U := by simp [hU]; exact ⟨v, hv⟩
    simp only [hi, dif_pos, Fin.coe_castSucc]
    exact (e ⟨i, hi⟩).2

/-! ### B-I, group H: after the greedy insertion -/

section Post
variable {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
  {gp : GoodPart H} {lab : Fin 5 → Fin 4}

/-- the new edges (in `Jp` but not in `J0`) join two vertices of the same part -/
lemma new_edge_Ain {a b : W} (h : (Jp gp).Adj (Sum.inl a) (Sum.inl b))
    (h' : ¬ (J0 gp).Adj (Sum.inl a) (Sum.inl b)) : Ain gp a b := by
  obtain ⟨a', b', ha, hb, hA⟩ := bdry_new h h'
  cases ha; cases hb
  exact hA.elim id (Ain_symm gp _ _)

open Classical in
lemma greedy_deg (hm : Fintype.card W < 3 * H.maxDegree) :
    ∀ p q, (Jp gp).Adj p q → ¬ (J0 gp).Adj p q →
      (Jp gp).degree p + (Jp gp).degree q ≤ H.maxDegree + 1 := by
  intro p q h h'
  rcases p with a | l <;> rcases q with b | l'
  · have hA := new_edge_Ain h h'
    have hb : gp.part b ≠ none := by
      have := hA.2; rw [hA.1] at this; exact this
    have h1 := Cg_deg_ge gp a hA.2
    have h2 := Cg_deg_ge gp b hb
    have h3 := h_small gp
    have hmr : (Fintype.card W : ℝ) < 3 * H.maxDegree := by exact_mod_cast hm
    have d1 := Jp_degree_inl' gp a
    have d2 := Jp_degree_inl' gp b
    have c1 : (Cg gp).degree a ≤ H.maxDegree := by
      have := degree_split H (Cg gp) (Cg_le gp) a
      have := H.degree_le_maxDegree a
      omega
    have c2 : (Cg gp).degree b ≤ H.maxDegree := by
      have := degree_split H (Cg gp) (Cg_le gp) b
      have := H.degree_le_maxDegree b
      omega
    rw [d1, d2]
    have e1 : (((H.maxDegree - (Cg gp).degree a : ℕ)) : ℝ) ≤ gp.hv := by
      rw [Nat.cast_sub c1]; linarith
    have e2 : (((H.maxDegree - (Cg gp).degree b : ℕ)) : ℝ) ≤ gp.hv := by
      rw [Nat.cast_sub c2]; linarith
    have hΔ0 : (0 : ℝ) ≤ H.maxDegree := Nat.cast_nonneg _
    have : (((H.maxDegree - (Cg gp).degree a + (H.maxDegree - (Cg gp).degree b) : ℕ)) : ℝ) ≤
        (H.maxDegree + 1 : ℕ) := by
      push_cast
      nlinarith
    exact_mod_cast this
  · exact absurd h (fun hh => h' hh)
  · exact absurd h (fun hh => h' hh)
  · exact absurd h (fun hh => h' hh)

/-- the new edges keep the label: both ends lie in the same part -/
lemma new_edge_pl (hl : LabOK gp lab) {p q : W ⊕ Leaf H H.maxDegree} (h : (Jp gp).Adj p q)
    (h' : ¬ (J0 gp).Adj p q) : pl gp lab p = pl gp lab q := by
  rcases p with a | l <;> rcases q with b | l'
  · exact (pl_inl_eq hl a b).2 (new_edge_Ain h h').1
  all_goals exact absurd h h'

end Post

section SignedSum
variable {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
  {gp : GoodPart H}

/-- the sign of an original vertex: `+1` on side `true`, `-1` on side `false`; leaves are `0` -/
def sgnF (gp : GoodPart H) : W ⊕ Leaf H H.maxDegree → ℤ :=
  Sum.elim (fun a => if gp.side a = true then 1 else -1) (fun _ => 0)

open Classical in
/-- bipartite parts: the two sides have the same total `Cg`-degree -/
lemma bip_deg_balance (i0 : Fin 5) (hb : gp.bip i0 = true) :
    ∑ v : W, (if gp.part v = some i0 ∧ gp.side v = true then (Cg gp).degree v else 0) =
      ∑ v : W, (if gp.part v = some i0 ∧ gp.side v = false then (Cg gp).degree v else 0) := by
  have hdeg : ∀ v : W, (Cg gp).degree v = ∑ w : W, if (Cg gp).Adj v w then 1 else 0 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
      Finset.card_filter]
  have e1 : ∀ v : W, (if gp.part v = some i0 ∧ gp.side v = true then (Cg gp).degree v else 0) =
      ∑ w : W, if (gp.part v = some i0 ∧ gp.side v = true) ∧ (Cg gp).Adj v w then 1 else 0 := by
    intro v
    by_cases h : gp.part v = some i0 ∧ gp.side v = true
    · rw [if_pos h, hdeg]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      by_cases hh : (Cg gp).Adj v w <;> simp [h, hh]
    · rw [if_neg h]; simp [h]
  have e2 : ∀ v : W, (if gp.part v = some i0 ∧ gp.side v = false then (Cg gp).degree v else 0) =
      ∑ w : W, if (gp.part v = some i0 ∧ gp.side v = false) ∧ (Cg gp).Adj v w then 1 else 0 := by
    intro v
    by_cases h : gp.part v = some i0 ∧ gp.side v = false
    · rw [if_pos h, hdeg]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      by_cases hh : (Cg gp).Adj v w <;> simp [h, hh]
    · rw [if_neg h]; simp [h]
  simp only [e1, e2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun v _ => ?_))
  have key : ((gp.part v = some i0 ∧ gp.side v = true) ∧ (Cg gp).Adj v w) ↔
      ((gp.part w = some i0 ∧ gp.side w = false) ∧ (Cg gp).Adj w v) := by
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hp := (Cg_adj_iff gp _ _).1 h3
      have hs := hp.2.2.2 i0 h1 hb
      refine ⟨⟨by rw [← hp.2.1]; exact h1, ?_⟩, h3.symm⟩
      rw [h2] at hs
      cases hw : gp.side w
      · rfl
      · exact absurd (by rw [hw]) hs
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hp := (Cg_adj_iff gp _ _).1 h3
      have hs := hp.2.2.2 i0 h1 hb
      refine ⟨⟨by rw [← hp.2.1]; exact h1, ?_⟩, h3.symm⟩
      rw [h2] at hs
      cases hv : gp.side v
      · exact absurd (by rw [hv]) hs
      · rfl
  by_cases h : (gp.part v = some i0 ∧ gp.side v = true) ∧ (Cg gp).Adj v w
  · rw [if_pos h, if_pos (key.1 h)]
  · rw [if_neg h, if_neg (fun h' => h (key.2 h'))]

end SignedSum

/-! ### B-I, group I: balancing -/

section Balance
variable {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
  {gp : GoodPart H} {lab : Fin 5 → Fin 4}

open Classical in
/-- the labels of bipartite parts (used) -/
noncomputable def signedF (gp : GoodPart H) (lab : Fin 5 → Fin 4) : Fin 4 → Bool := fun j =>
  decide (∃ i : Fin 5, lab i = j ∧ gp.bip i = true ∧ ∃ v, gp.part v = some i)

open Classical in
/-- the signed size `|A| - |B|` of a part -/
noncomputable def ddF (gp : GoodPart H) (lab : Fin 5 → Fin 4) : Fin 4 → ℤ := fun j =>
  ∑ a ∈ Finset.univ.filter (fun a : W => pl gp lab (Sum.inl a) = some j), sgnF gp (Sum.inl a)

lemma finsum_eq_sum_ite {X : Type} [Fintype X] (P : X → Prop) [DecidablePred P] (f : X → ℤ) :
    ∑ᶠ v ∈ {v | P v}, f v = ∑ v, if P v then f v else 0 := by
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
  rw [← Finset.sum_filter]
  congr 1
  ext v; simp

open Classical in
lemma signed_pl (hl : LabOK gp lab) {j : Fin 4} (hj : signedF gp lab j = true) :
    ∃ i0, gp.bip i0 = true ∧ lab i0 = j ∧
      (∃ v, gp.part v = some i0) ∧
      ∀ p : W ⊕ Leaf H H.maxDegree, pl gp lab p = some j ↔ ∃ a, p = Sum.inl a ∧ gp.part a = some i0 := by
  unfold signedF at hj
  rw [decide_eq_true_iff] at hj
  obtain ⟨i0, hi0, hb, v0, hv0⟩ := hj
  refine ⟨i0, hb, hi0, ⟨v0, hv0⟩, ?_⟩
  intro p
  rcases p with a | l
  · constructor
    · intro h
      simp only [pl, Sum.elim_inl] at h
      rcases hp : gp.part a with _ | i1
      · rw [hp] at h; simp at h
      · rw [hp] at h
        simp only [Option.map_some, Option.some.injEq] at h
        have := hl.inj a v0 i1 i0 hp hv0 (h.trans hi0.symm)
        exact ⟨a, rfl, by rw [hp, this]⟩
    · rintro ⟨a', he, hp⟩
      cases he
      simp [pl, hp, hi0]
  · constructor
    · intro h
      have h3 : (3 : Fin 4) = j := Option.some.inj h
      have := hl.lt3 v0 i0 hv0
      rw [hi0, ← h3] at this
      simp at this
    · rintro ⟨a, he, -⟩; cases he

lemma sgnF_pm1 (hl : LabOK gp lab) {j : Fin 4} (hj : signedF gp lab j = true)
    (v : W ⊕ Leaf H H.maxDegree) (hv : pl gp lab v = some j) : sgnF gp v = 1 ∨ sgnF gp v = -1 := by
  obtain ⟨i0, -, -, -, hp⟩ := signed_pl hl hj
  obtain ⟨a, rfl, -⟩ := (hp v).1 hv
  simp only [sgnF, Sum.elim_inl]
  by_cases h : gp.side a = true <;> simp [h]

open Classical in
lemma s_sum (hl : LabOK gp lab) {j : Fin 4} (hj : signedF gp lab j = true)
    {g : (W ⊕ Leaf H H.maxDegree) → (W ⊕ Leaf H H.maxDegree) → Fin H.maxDegree}
    (hg : PCol (Jp gp) g) :
    ∑ c : Fin H.maxDegree, (∑ᶠ v ∈ {v | pl gp lab v = some j ∧ Cov (Jp gp) g c v}, sgnF gp v) =
      (H.maxDegree : ℤ) * ddF gp lab j := by
  obtain ⟨i0, hb, hi0, -, hp⟩ := signed_pl hl hj
  have hfs : ∀ c : Fin H.maxDegree, (∑ᶠ v ∈ {v | pl gp lab v = some j ∧ Cov (Jp gp) g c v}, sgnF gp v) =
      ∑ v : W ⊕ Leaf H H.maxDegree, if (pl gp lab v = some j ∧ Cov (Jp gp) g c v) then sgnF gp v else 0 :=
    fun c => finsum_eq_sum_ite _ _
  simp only [hfs]
  rw [Finset.sum_comm]
  have hcol : ∀ p : W ⊕ Leaf H H.maxDegree,
      ∑ c : Fin H.maxDegree, (if (pl gp lab p = some j ∧ Cov (Jp gp) g c p) then sgnF gp p else 0) =
        if pl gp lab p = some j then sgnF gp p * (((Jp gp).degree p : ℕ) : ℤ) else 0 := by
    intro p
    by_cases hpj : pl gp lab p = some j
    · simp only [hpj, true_and, if_true]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      rw [mul_comm]
      congr 2
      exact_mod_cast card_Cov hg p
    · simp [hpj]
  simp only [hcol]
  rw [Fintype.sum_sum_type]
  have hleaf : ∀ l : Leaf H H.maxDegree, (if pl gp lab (Sum.inr l) = some j then sgnF gp (Sum.inr l) *
      (((Jp gp).degree (Sum.inr l) : ℕ) : ℤ) else 0) = 0 := by
    intro l
    rw [if_neg]
    intro h
    obtain ⟨a, he, -⟩ := (hp _).1 h
    cases he
  simp only [hleaf, Finset.sum_const_zero, add_zero]
  have hinl : ∀ a : W, (if pl gp lab (Sum.inl a) = some j then sgnF gp (Sum.inl a) *
      (((Jp gp).degree (Sum.inl a) : ℕ) : ℤ) else 0) =
      (if pl gp lab (Sum.inl a) = some j then sgnF gp (Sum.inl a) * (H.maxDegree : ℤ) else 0) -
      (if gp.part a = some i0 then sgnF gp (Sum.inl a) * (((Cg gp).degree a : ℕ) : ℤ) else 0) := by
    intro a
    have hiff : pl gp lab (Sum.inl a) = some j ↔ gp.part a = some i0 := by
      rw [hp]; constructor
      · rintro ⟨a', he, h⟩; cases he; exact h
      · intro h; exact ⟨a, rfl, h⟩
    by_cases h : gp.part a = some i0
    · rw [if_pos (hiff.2 h), if_pos (hiff.2 h), if_pos h, Jp_degree_inl']
      have hc : (Cg gp).degree a ≤ H.maxDegree := by
        have := degree_split H (Cg gp) (Cg_le gp) a
        have := H.degree_le_maxDegree a
        omega
      rw [Nat.cast_sub hc]; ring
    · rw [if_neg (fun hh => h (hiff.1 hh)), if_neg (fun hh => h (hiff.1 hh)), if_neg h]; simp
  simp only [hinl]
  rw [Finset.sum_sub_distrib]
  have h0 : ∑ a : W, (if gp.part a = some i0 then sgnF gp (Sum.inl a) * (((Cg gp).degree a : ℕ) : ℤ) else 0) = 0 := by
    have hbal := bip_deg_balance (gp := gp) i0 hb
    have : ∀ a : W, (if gp.part a = some i0 then sgnF gp (Sum.inl a) * (((Cg gp).degree a : ℕ) : ℤ) else 0) =
        (((if gp.part a = some i0 ∧ gp.side a = true then (Cg gp).degree a else 0 : ℕ)) : ℤ) -
        (((if gp.part a = some i0 ∧ gp.side a = false then (Cg gp).degree a else 0 : ℕ)) : ℤ) := by
      intro a
      by_cases h : gp.part a = some i0
      · cases hs : gp.side a <;> simp [sgnF, hs, h]
      · simp [h]
    simp only [this]
    rw [Finset.sum_sub_distrib]
    have := congrArg (fun n : ℕ => (n : ℤ)) hbal
    simp only [Nat.cast_sum] at this
    rw [this]; ring
  rw [h0, sub_zero]
  unfold ddF
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  by_cases h : pl gp lab (Sum.inl a) = some j
  · simp [h, mul_comm]
  · simp [h]

lemma sum_sgn_eq (T : Finset W) :
    ∃ t : ℤ, ∑ a ∈ T, sgnF gp (Sum.inl a) = 2 * t + (T.card : ℤ) := by
  refine ⟨∑ a ∈ T, (if gp.side a = true then (0 : ℤ) else -1), ?_⟩
  rw [Finset.mul_sum, Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  by_cases h : gp.side a = true <;> simp [sgnF, h]

open Classical in
lemma s_parity (hl : LabOK gp lab) {j : Fin 4} (hj : signedF gp lab j = true)
    {g : (W ⊕ Leaf H H.maxDegree) → (W ⊕ Leaf H H.maxDegree) → Fin H.maxDegree}
    (c : Fin H.maxDegree)
    (hpar : ({v | pl gp lab v = some j ∧ Cov (Jp gp) g c v} : Set (W ⊕ Leaf H H.maxDegree)).ncard % 2 =
      pp gp lab j % 2) :
    ((∑ᶠ v ∈ {v | pl gp lab v = some j ∧ Cov (Jp gp) g c v}, sgnF gp v) - ddF gp lab j) % 2 = 0 := by
  obtain ⟨i0, hb, hi0, ⟨v0, hv0⟩, hp⟩ := signed_pl hl hj
  have hj3 : j ≠ 3 := by
    intro h3
    have := hl.lt3 v0 i0 hv0
    rw [hi0, h3] at this
    simp at this
  set T : Finset W := Finset.univ.filter (fun a => pl gp lab (Sum.inl a) = some j ∧ Cov (Jp gp) g c (Sum.inl a)) with hT
  have hs : (∑ᶠ v ∈ {v | pl gp lab v = some j ∧ Cov (Jp gp) g c v}, sgnF gp v) =
      ∑ a ∈ T, sgnF gp (Sum.inl a) := by
    rw [finsum_eq_sum_ite, Fintype.sum_sum_type]
    have hleaf : ∀ l : Leaf H H.maxDegree, (if (pl gp lab (Sum.inr l) = some j ∧ Cov (Jp gp) g c (Sum.inr l))
        then sgnF gp (Sum.inr l) else 0) = 0 := by
      intro l; rw [if_neg]; intro h
      obtain ⟨a, he, -⟩ := (hp _).1 h.1; cases he
    simp only [hleaf, Finset.sum_const_zero, add_zero]
    rw [hT, Finset.sum_filter]
  have hcard : ({v | pl gp lab v = some j ∧ Cov (Jp gp) g c v} : Set (W ⊕ Leaf H H.maxDegree)).ncard = T.card := by
    have e : ({v | pl gp lab v = some j ∧ Cov (Jp gp) g c v} : Set (W ⊕ Leaf H H.maxDegree)) = Sum.inl '' (↑T : Set W) := by
      ext p
      rcases p with a | l
      · simp [hT]
      · simp only [Set.mem_setOf_eq, Set.mem_image]
        constructor
        · rintro ⟨h, -⟩; obtain ⟨a, he, -⟩ := (hp _).1 h; cases he
        · rintro ⟨a, -, he⟩; cases he
    rw [e, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_coe_finset]
  rw [hcard] at hpar
  set V : Finset W := Finset.univ.filter (fun a : W => pl gp lab (Sum.inl a) = some j) with hV
  have hpp : pp gp lab j = V.card % 2 := by simp [pp, hj3, hV]
  obtain ⟨t, ht⟩ := sum_sgn_eq (gp := gp) T
  obtain ⟨t', ht'⟩ := sum_sgn_eq (gp := gp) V
  have hd : ddF gp lab j = ∑ a ∈ V, sgnF gp (Sum.inl a) := rfl
  rw [hs, hd, ht, ht']
  rw [hpp] at hpar
  omega

open Classical in
lemma Cg_degree_none (v : W) (hv : gp.part v = none) : (Cg gp).degree v = 0 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw
  rw [SimpleGraph.mem_neighborFinset] at hw
  exact hw.2.2.1 hv

open Classical in
theorem balance_apply (hB : BalanceThm) (hl : LabOK gp lab)
    {g₁ : (W ⊕ Leaf H H.maxDegree) → (W ⊕ Leaf H H.maxDegree) → Fin H.maxDegree}
    (hg : PCol (Jp gp) g₁)
    (hpar : ∀ c j, ({v | pl gp lab v = some j ∧ Cov (Jp gp) g₁ c v} : Set (W ⊕ Leaf H H.maxDegree)).ncard % 2 =
      pp gp lab j % 2) :
    ∃ g₂ : (W ⊕ Leaf H H.maxDegree) → (W ⊕ Leaf H H.maxDegree) → Fin H.maxDegree, PCol (Jp gp) g₂ ∧
      (∀ c j, ({v | pl gp lab v = some j ∧ Cov (Jp gp) g₂ c v} : Set (W ⊕ Leaf H H.maxDegree)).ncard % 2 =
        pp gp lab j % 2) ∧
      (∀ j, signedF gp lab j = true → ∀ c,
        (∑ᶠ v ∈ {v | pl gp lab v = some j ∧ Cov (Jp gp) g₂ c v}, sgnF gp v) = ddF gp lab j) ∧
      (∀ c c', ({v | Cov (Jp gp) g₂ c v} : Set (W ⊕ Leaf H H.maxDegree)).ncard ≤
        ({v | Cov (Jp gp) g₂ c' v} : Set (W ⊕ Leaf H H.maxDegree)).ncard + 14) := by
  have hU : ∀ c u, pl gp lab u = none → Cov (Jp gp) g₁ c u := by
    intro c u hu
    rcases u with v | l
    · have hv := (pl_inl_none v).1 hu
      refine OverfullExplicit.Leaves.Repair.RepairD.cov_of_deg _ hg (u := Sum.inl v) ?_ c
      rw [Jp_degree_inl', Cg_degree_none v hv]; simp
    · exact absurd hu (by simp [pl])
  have key := hB H.maxDegree 4 (W ⊕ Leaf H H.maxDegree) (Jp gp) (pl gp lab) (signedF gp lab)
    (sgnF gp) (ddF gp lab) g₁
  obtain ⟨g₂, hg₂, -, hpar₂, hsg, hbal⟩ := key hg hU (fun i c c' => (hpar c i).trans (hpar c' i).symm)
    (fun i hi => ⟨fun v hv => sgnF_pm1 hl hi v hv, fun c => s_parity hl hi c (hpar c i),
      s_sum hl hi hg⟩)
  refine ⟨g₂, hg₂, fun c j => (hpar₂ j c).trans (hpar c j), fun j hj c => hsg j c hj, ?_⟩
  intro c c'
  have hcard : (Finset.univ.filter fun i : Fin 4 => signedF gp lab i = true).card ≤ 3 := by
    have hsub : (Finset.univ.filter fun i : Fin 4 => signedF gp lab i = true) ⊆
        Finset.univ.filter (fun j : Fin 4 => j.val < 3) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      obtain ⟨i0, -, hi0, ⟨v0, hv0⟩, -⟩ := signed_pl hl hj
      have := hl.lt3 v0 i0 hv0
      rwa [hi0] at this
    exact (Finset.card_le_card hsub).trans (by decide)
  have h : ({v | Cov (Jp gp) g₂ c v} : Set (W ⊕ Leaf H H.maxDegree)).ncard ≤
      ({v | Cov (Jp gp) g₂ c' v} : Set (W ⊕ Leaf H H.maxDegree)).ncard +
      2 * (4 + (Finset.univ.filter fun i : Fin 4 => signedF gp lab i = true).card) := hbal c c'
  omega

end Balance

/-! ### B-I, group J: the colouring is ready for the palette theorem -/

section Ready
variable {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
  {gp : GoodPart H} {lab : Fin 5 → Fin 4}

lemma pl_eq_part (hl : LabOK gp lab) {i : Fin 5} {v0 : W} (hv0 : gp.part v0 = some i) (a : W) :
    pl gp lab (Sum.inl a) = some (lab i) ↔ gp.part a = some i := by
  constructor
  · intro h
    simp only [pl, Sum.elim_inl] at h
    rcases hp : gp.part a with _ | i1
    · rw [hp] at h; simp at h
    · rw [hp] at h
      simp only [Option.map_some, Option.some.injEq] at h
      rw [hl.inj a v0 i1 i hp hv0 h]
  · intro h; simp [pl, h]

open Classical in
lemma PR_ord (hl : LabOK gp lab) {i : Fin 5} (hi : gp.bip i = false) {v0 : W} (hv0 : gp.part v0 = some i)
    {g : (W ⊕ Leaf H H.maxDegree) → (W ⊕ Leaf H H.maxDegree) → Fin H.maxDegree} (c : Fin H.maxDegree)
    (hpar : ({v | pl gp lab v = some (lab i) ∧ Cov (Jp gp) g c v} : Set (W ⊕ Leaf H H.maxDegree)).ncard % 2 =
      pp gp lab (lab i) % 2) :
    Even ({v : W | gp.part v = some i ∧ ¬ Cov (Jp gp) g c (Sum.inl v)} : Set W).ncard := by
  have hj3 : lab i ≠ 3 := by
    intro h3; have := hl.lt3 v0 i hv0; rw [h3] at this; simp at this
  set Vi : Set W := {v | gp.part v = some i} with hVi
  set Ci : Set W := {v | gp.part v = some i ∧ Cov (Jp gp) g c (Sum.inl v)} with hCi
  have hsub : Ci ⊆ Vi := fun v hv => hv.1
  have hset : ({v : W | gp.part v = some i ∧ ¬ Cov (Jp gp) g c (Sum.inl v)} : Set W) = Vi \ Ci := by
    ext v; simp only [hVi, hCi, Set.mem_setOf_eq, Set.mem_diff]; tauto
  rw [hset, Set.ncard_diff hsub (Set.toFinite _)]
  have hn : ({v | pl gp lab v = some (lab i) ∧ Cov (Jp gp) g c v} : Set (W ⊕ Leaf H H.maxDegree)).ncard = Ci.ncard := by
    have e : ({v | pl gp lab v = some (lab i) ∧ Cov (Jp gp) g c v} : Set (W ⊕ Leaf H H.maxDegree)) = Sum.inl '' Ci := by
      ext p
      rcases p with a | l
      · simp only [Set.mem_setOf_eq, Set.mem_image, hCi]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨a, ⟨(pl_eq_part hl hv0 a).1 h1, h2⟩, rfl⟩
        · rintro ⟨a', ⟨h1, h2⟩, he⟩; cases he; exact ⟨(pl_eq_part hl hv0 _).2 h1, h2⟩
      · simp only [Set.mem_setOf_eq, Set.mem_image, pl_inr]
        constructor
        · rintro ⟨h, -⟩; exact absurd (Option.some.inj h).symm hj3
        · rintro ⟨a, -, he⟩; cases he
    rw [e, Set.ncard_image_of_injective _ Sum.inl_injective]
  have hpp : pp gp lab (lab i) = Vi.ncard % 2 := by
    simp only [pp, if_neg hj3]
    congr 1
    rw [Set.ncard_eq_toFinset_card' Vi]
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset, hVi, Set.mem_setOf_eq]
    exact pl_eq_part hl hv0 a
  rw [hn, hpp] at hpar
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Nat.even_iff]
  omega

open Classical in
lemma sum_sgn_card (T : Finset W) :
    ∑ a ∈ T, sgnF gp (Sum.inl a) =
      ((T.filter (fun a => gp.side a = true)).card : ℤ) - ((T.filter (fun a => gp.side a = false)).card : ℤ) := by
  simp only [sgnF, Sum.elim_inl]
  rw [Finset.sum_ite]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg]
  have : T.filter (fun a => ¬ gp.side a = true) = T.filter (fun a => gp.side a = false) := by
    ext a; simp
  rw [this]; ring

open Classical in
lemma PR_bip (hl : LabOK gp lab) {i : Fin 5} (hi : gp.bip i = true) {v0 : W} (hv0 : gp.part v0 = some i)
    {g : (W ⊕ Leaf H H.maxDegree) → (W ⊕ Leaf H H.maxDegree) → Fin H.maxDegree} (c : Fin H.maxDegree)
    (hs : (∑ᶠ v ∈ {v | pl gp lab v = some (lab i) ∧ Cov (Jp gp) g c v}, sgnF gp v) = ddF gp lab (lab i)) :
    ({v : W | gp.part v = some i ∧ gp.side v = true ∧ ¬ Cov (Jp gp) g c (Sum.inl v)} : Set W).ncard =
      ({v : W | gp.part v = some i ∧ gp.side v = false ∧ ¬ Cov (Jp gp) g c (Sum.inl v)} : Set W).ncard := by
  have hj3 : lab i ≠ 3 := by
    intro h3; have := hl.lt3 v0 i hv0; rw [h3] at this; simp at this
  set Tc : Finset W := Finset.univ.filter (fun a => gp.part a = some i ∧ Cov (Jp gp) g c (Sum.inl a)) with hTc
  set V : Finset W := Finset.univ.filter (fun a => gp.part a = some i) with hV
  have hs1 : (∑ᶠ v ∈ {v | pl gp lab v = some (lab i) ∧ Cov (Jp gp) g c v}, sgnF gp v) =
      ∑ a ∈ Tc, sgnF gp (Sum.inl a) := by
    rw [finsum_eq_sum_ite, Fintype.sum_sum_type]
    have hleaf : ∀ l : Leaf H H.maxDegree, (if (pl gp lab (Sum.inr l) = some (lab i) ∧ Cov (Jp gp) g c (Sum.inr l))
        then sgnF gp (Sum.inr l) else 0) = 0 := by
      intro l; rw [if_neg]; intro h
      exact hj3 (Option.some.inj h.1).symm
    simp only [hleaf, Finset.sum_const_zero, add_zero]
    rw [hTc, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have := pl_eq_part hl hv0 a
    by_cases h : gp.part a = some i
    · simp [h, this]
    · have h' : ¬ pl gp lab (Sum.inl a) = some (lab i) := fun hh => h (this.1 hh)
      simp [h, h']
  have hs2 : ddF gp lab (lab i) = ∑ a ∈ V, sgnF gp (Sum.inl a) := by
    unfold ddF
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext a; simp only [hV, Finset.mem_filter, Finset.mem_univ, true_and]; exact pl_eq_part hl hv0 a
  rw [hs1, hs2, sum_sgn_card, sum_sgn_card] at hs
  have sub1 : Tc.filter (fun a => gp.side a = true) ⊆ V.filter (fun a => gp.side a = true) := by
    intro a ha; simp only [hTc, hV, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; tauto
  have sub2 : Tc.filter (fun a => gp.side a = false) ⊆ V.filter (fun a => gp.side a = false) := by
    intro a ha; simp only [hTc, hV, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; tauto
  have c1 := Finset.card_le_card sub1
  have c2 := Finset.card_le_card sub2
  have e1 : ({v : W | gp.part v = some i ∧ gp.side v = true ∧ ¬ Cov (Jp gp) g c (Sum.inl v)} : Set W) =
      ↑((V.filter (fun a => gp.side a = true)) \ (Tc.filter (fun a => gp.side a = true))) := by
    ext a; simp only [hTc, hV, Set.mem_setOf_eq, Finset.coe_sdiff, Set.mem_diff, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have e2 : ({v : W | gp.part v = some i ∧ gp.side v = false ∧ ¬ Cov (Jp gp) g c (Sum.inl v)} : Set W) =
      ↑((V.filter (fun a => gp.side a = false)) \ (Tc.filter (fun a => gp.side a = false))) := by
    ext a; simp only [hTc, hV, Set.mem_setOf_eq, Finset.coe_sdiff, Set.mem_diff, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  rw [e1, e2, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_sdiff_of_subset sub1,
    Finset.card_sdiff_of_subset sub2]
  omega

end Ready

lemma fam_irrel {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) {Δ : ℕ} (fam : ∀ i, PS gp i → PS gp i → Fin Δ) (j i : Fin 5) (hj : j = i)
    (x y : W) (hxj : gp.part x = some j) (hyj : gp.part y = some j) (hxi : gp.part x = some i)
    (hyi : gp.part y = some i) : fam j ⟨x, hxj⟩ ⟨y, hyj⟩ = fam i ⟨x, hxi⟩ ⟨y, hyi⟩ := by
  subst hj; rfl

/-- **Theorem B assembly (G4)**: the leaf theorems imply LargeB. -/
theorem largeBAt_of_steps {N0 : ℕ} (hN65 : 65536 ≤ N0) (h1 : StepG1At N0) (h23 : StepG23At N0) :
    LargeBAt N0 := by
  intro V _ G _ hn hlt hfeas
  have hN0 : 0 < N0 := by omega
  have hΔ : 0 < G.maxDegree := by
    have : N0 ≤ Fintype.card V := hn
    omega
  by_contra hno
  have hnc : ¬ Colourable G G.maxDegree := fun hc => hno (lineGraph_of_colourable G hc)
  obtain ⟨W, _, _, H, _, hmax, hcard, hnoiso, hnc', hmin, hfe⟩ := h1 V G hn hlt hfeas hnc
  exact h23 W H (by rw [hmax]; have : N0 ≤ Fintype.card V := hn; omega)
    (by rw [hmax]; omega) hnoiso hnc' hmin hfe

/-! ### The 1-factorization counting lemma -/

section OneFactor
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma pN_le (S : Finset V) : pN G S ≤ S.card * (S.card - 1) := by
  unfold pN
  have h : ∀ a, (∑ b, if a ∈ S ∧ b ∈ S ∧ G.Adj a b then 1 else 0) ≤
      if a ∈ S then S.card - 1 else 0 := by
    intro a
    by_cases ha : a ∈ S
    · simp only [ha, true_and, if_true]
      calc (∑ b, if b ∈ S ∧ G.Adj a b then 1 else 0) ≤ ∑ b, if b ∈ S.erase a then 1 else 0 := by
            apply Finset.sum_le_sum
            intro b _
            by_cases hb : b ∈ S <;> by_cases hab : G.Adj a b
            · have : b ≠ a := fun e => G.loopless.irrefl a (e ▸ hab)
              simp [hb, hab, this]
            · simp [hb, hab]
            · simp [hb]
            · simp [hb]
        _ = S.card - 1 := by
          rw [← Finset.card_erase_of_mem ha, Finset.sum_boole]
          simp only [Nat.cast_id]
          congr 1
          ext x; simp [Finset.mem_erase]
    · simp [ha]
  calc _ ≤ ∑ a, (if a ∈ S then S.card - 1 else 0) := Finset.sum_le_sum (fun a _ => h a)
    _ = S.card * (S.card - 1) := by
        rw [Finset.sum_ite_mem]; simp

lemma cut_ge {r : ℕ} (hG : G.IsRegularOfDegree r) (Z : Finset V) (hZ1 : 1 ≤ Z.card) (hZr : Z.card ≤ r) :
    r ≤ cutN G Z := by
  have h1 := deg_sum G Z
  have h2 : ∑ a ∈ Z, G.degree a = Z.card * r := by
    rw [Finset.sum_congr rfl (fun a _ => hG a)]; simp
  have h3 := pN_le G Z
  obtain ⟨z, hz⟩ : ∃ z, Z.card = z + 1 := ⟨Z.card - 1, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t, r = z + 1 + t := ⟨r - (z + 1), by omega⟩
  rw [hz] at h2 h3
  simp only [Nat.add_sub_cancel] at h3
  rw [ht] at h2 ⊢
  nlinarith

lemma reg_feasible {r : ℕ} (hG : G.IsRegularOfDegree r) (hev : Even (Fintype.card V))
    (hmin : ∀ X : Finset V, Odd X.card → min X.card (Fintype.card V - X.card) ≤ r) :
    ∀ X : Finset V, Odd X.card → ((X ×ˢ X).filter (fun p => G.Adj p.1 p.2)).card ≤ r * (X.card - 1) := by
  intro X hX
  rw [← pN_eq_card]
  have h1 := deg_sum G X
  have h2 : ∑ a ∈ X, G.degree a = X.card * r := by
    rw [Finset.sum_congr rfl (fun a _ => hG a)]; simp
  have hk1 : 1 ≤ X.card := hX.pos
  have hcut : r ≤ cutN G X := by
    have hm := hmin X hX
    rcases le_total X.card (Fintype.card V - X.card) with hle | hle
    · rw [min_eq_left hle] at hm
      exact cut_ge G hG X hk1 hm
    · rw [min_eq_right hle] at hm
      have hY : Odd (Xᶜ).card := by
        rw [Finset.card_compl]
        obtain ⟨a, ha⟩ := hX
        obtain ⟨b, hb⟩ := hev
        have : X.card ≤ Fintype.card V := Finset.card_le_univ _
        exact ⟨b - a - 1, by omega⟩
      have := cut_ge G hG Xᶜ hY.pos (by rwa [Finset.card_compl])
      rwa [cutN_compl] at this
  obtain ⟨z, hz⟩ : ∃ z, X.card = z + 1 := ⟨X.card - 1, by omega⟩
  rw [hz] at h2 ⊢
  simp only [Nat.add_sub_cancel]
  rw [h2] at h1
  nlinarith

end OneFactor

lemma maxDegree_of_regular {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (hG : G.IsRegularOfDegree r) : G.maxDegree = r := by
  apply le_antisymm
  · exact G.maxDegree_le_of_forall_degree_le r (fun v => (hG v).le)
  · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    rw [hv]; exact (hG v).ge

/-! ### The overfull reduction bridge -/

open Classical in
/-- maximum degree of a subgraph, viewed as a simple graph on its own vertex set -/
noncomputable def subMaxDegree {V : Type} [Fintype V] {G : SimpleGraph V} (S : G.Subgraph) : ℕ :=
  S.coe.maxDegree

/-- `S` is overfull -/
def IsOverfull {V : Type} [Fintype V] {G : SimpleGraph V} (S : G.Subgraph) : Prop :=
  S.edgeSet.ncard > subMaxDegree S * (S.verts.ncard / 2)

/-- `G` is class 2 -/
def IsClassTwo {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.lineGraph.chromaticNumber = ((G.maxDegree + 1 : ℕ) : ℕ∞)

lemma not_colouring_of_classTwo {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : IsClassTwo G) : ¬ Nonempty (G.lineGraph.Coloring (Fin G.maxDegree)) := by
  rintro ⟨c⟩
  have h1 : G.lineGraph.chromaticNumber ≤ (G.maxDegree : ℕ∞) := by simpa using c.colorable.chromaticNumber_le
  rw [h] at h1
  have : G.maxDegree + 1 ≤ G.maxDegree := by exact_mod_cast h1
  omega

lemma maxDeg_congr {α : Type} (H H' : SimpleGraph α) (h : H = H') (i1 i2 : Fintype α)
    (d1 : DecidableRel H.Adj) (d2 : DecidableRel H'.Adj) :
    @SimpleGraph.maxDegree α H i1 d1 = @SimpleGraph.maxDegree α H' i2 d2 := by
  subst h
  have : i1 = i2 := Subsingleton.elim _ _
  subst this
  have : d1 = d2 := Subsingleton.elim _ _
  subst this
  rfl

/-- the large-order case of the overfull conjecture from LargeB -/
theorem large_case {N0 : ℕ} (h1 : LargeBAt N0) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : N0 ≤ Fintype.card V) (hdeg : (G.maxDegree : ℝ) > (Fintype.card V : ℝ) / 3)
    (h2 : IsClassTwo G) :
    ∃ S : G.Subgraph, IsOverfull S ∧ subMaxDegree S = G.maxDegree := by
  classical
  have hlt : Fintype.card V < 3 * G.maxDegree := by
    have : (Fintype.card V : ℝ) < 3 * G.maxDegree := by linarith
    exact_mod_cast this
  obtain ⟨X, hXodd, hXlt⟩ : ∃ X : Finset V, Odd X.card ∧
      G.maxDegree * (X.card - 1) < ((X ×ˢ X).filter (fun p => G.Adj p.1 p.2)).card := by
    by_contra hno
    push Not at hno
    exact not_colouring_of_classTwo G h2 (h1 V G hn hlt (fun X hX => hno X hX))
  set Δ := G.maxDegree with hΔ
  set K := G.induce (X : Set V) with hK
  set S : G.Subgraph := (⊤ : G.Subgraph).induce (X : Set V) with hSdef
  have hS : S.coe = K := (SimpleGraph.induce_eq_coe_induce_top (X : Set V)).symm
  have hpairs := pairs_eq_twice_edges G X
  set e := K.edgeFinset.card with he
  have hdegsum := K.sum_degrees_eq_twice_card_edges
  have hcardX : Fintype.card (X : Set V) = X.card := by simp
  have hKle : ∀ v : (X : Set V), K.degree v ≤ Δ := by
    intro v
    refine le_trans ?_ (G.degree_le_maxDegree v.1)
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn (fun w => w.1) ?_ ?_
    · intro w hw
      simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw ⊢
      exact hw
    · intro a _ b _ hab; exact Subtype.ext hab
  have hKlt : ∀ v : (X : Set V), K.degree v < X.card := by
    intro v
    have := K.degree_lt_card_verts v
    rwa [hcardX] at this
  have hmax : K.maxDegree = Δ := by
    apply le_antisymm
    · exact K.maxDegree_le_of_forall_degree_le _ hKle
    · by_contra hlt2
      push Not at hlt2
      have hd1 : ∀ v : (X : Set V), K.degree v ≤ K.maxDegree := fun v => K.degree_le_maxDegree v
      have hd2 : K.maxDegree + 1 ≤ X.card := by
        by_cases hne : Nonempty (X : Set V)
        · obtain ⟨v, hv⟩ := K.exists_maximal_degree_vertex
          have := hKlt v; rw [hv]; omega
        · have : X.card = 0 := by
            rw [← hcardX]; exact Fintype.card_eq_zero_iff.2 (not_nonempty_iff.1 hne)
          exfalso; have := hXodd.pos; omega
      have hsum : ∑ v : (X : Set V), K.degree v ≤ ∑ _v : (X : Set V), K.maxDegree :=
        Finset.sum_le_sum (fun v _ => hd1 v)
      simp only [Finset.sum_const, Finset.card_univ, hcardX, smul_eq_mul] at hsum
      obtain ⟨j, hj⟩ : ∃ j, X.card = j + 1 := ⟨X.card - 1, by have := hXodd.pos; omega⟩
      rw [hj] at hsum hd2 hXlt
      simp only [Nat.add_sub_cancel] at hXlt
      rw [hpairs] at hXlt
      nlinarith
  have hsm0 : subMaxDegree S = Δ := by
    unfold subMaxDegree
    exact (maxDeg_congr (α := (X : Set V)) S.coe K hS _ _ _ _).trans hmax
  refine ⟨S, ?_, ?_⟩
  · unfold IsOverfull
    have hv : S.verts.ncard = X.card := by
      show ((X : Set V)).ncard = X.card
      exact Set.ncard_coe_finset X
    have hedge : S.edgeSet.ncard = e := by
      rw [← SimpleGraph.Subgraph.image_coe_edgeSet_coe S, hS,
        Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
      have h := Set.ncard_coe_finset K.edgeFinset
      rwa [SimpleGraph.coe_edgeFinset] at h
    have hsm : subMaxDegree S = Δ := hsm0
    rw [hv, hedge, hsm]
    obtain ⟨m, hm⟩ := hXodd
    rw [hm] at hXlt ⊢
    simp only [Nat.add_sub_cancel] at hXlt
    rw [hpairs] at hXlt
    have : (2 * m + 1) / 2 = m := by omega
    rw [this]
    nlinarith
  · exact hsm0

/-! ### Headline theorems from the leaf interfaces -/

/-! ## Reversible pruning pipeline

The partition lemma `PartitionThmR` (text of `Partition.H3restore`) gives a repair partition and a
palette partition from one stopping partition. The constants are parameters: the repair
`RepairThmAt α Δ₁`, the palette `Cut.PaletteThmAsymAt N ℓ`, the chain `T`, the thresholds `s_R ≤ s_P`,
the order threshold `N0`, and the Cao-Chen deficiency `DefThm N0 (T 3)`; the numeric side
conditions are `RConsts`. -/

end Assembly
