import Mathlib
import OverfullExplicit.FinalEHD
import OverfullExplicit.FinalE99

/-!
# Headlines in self-contained statement form

* `SiteForm1F.site_main_94`: 1-factorization conjecture for `2 * n ≥ 2^94`.
* `SiteFormOF.site_forward_99`: overfull conjecture (forward direction) for `n ≥ 2^99`.
-/

namespace OverfullExplicit.SiteForm1F

open SimpleGraph

def IsOneFactorable {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (ι : Type) (M : ι → G.Subgraph),
    (∀ i, (M i).IsPerfectMatching) ∧
    (∀ i j, i ≠ j → Disjoint (M i).edgeSet (M j).edgeSet) ∧
    ∀ e ∈ G.edgeSet, ∃ i, e ∈ (M i).edgeSet

theorem cond_iff (n k : ℕ) (h : (Odd n ∧ n ≤ k) ∨ (Even n ∧ n - 1 ≤ k)) :
    2 * ((n + 1) / 2) - 1 ≤ k := by
  rcases h with ⟨ho, hk⟩ | ⟨he, hk⟩
  · obtain ⟨m, rfl⟩ := ho
    omega
  · obtain ⟨m, rfl⟩ := he
    omega

theorem oneFactorable_of_coloring {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (hG : G.IsRegularOfDegree k)
    (c : G.lineGraph.Coloring (Fin k)) : IsOneFactorable G := by
  -- colours at a vertex are injective on incident edges
  have inj : ∀ v w w' (h : G.Adj v w) (h' : G.Adj v w'),
      c ⟨s(v, w), h⟩ = c ⟨s(v, w'), h'⟩ → w = w' := by
    intro v w w' h h' hc
    by_contra hne
    have hadj : G.lineGraph.Adj ⟨s(v, w), h⟩ ⟨s(v, w'), h'⟩ := by
      rw [lineGraph_adj_iff_exists]
      refine ⟨?_, v, by simp, by simp⟩
      intro heq
      have := congrArg Subtype.val heq
      simp only [Sym2.eq_iff, true_and] at this
      rcases this with h1 | ⟨h1, h2⟩
      · exact hne h1
      · exact hne (h1.symm ▸ h2.symm ▸ rfl)
    exact c.valid hadj hc
  -- existence and uniqueness of the neighbour with given colour
  have key : ∀ v (i : Fin k), ∃! w, ∃ h : G.Adj v w, c ⟨s(v, w), h⟩ = i := by
    intro v i
    let f : G.neighborSet v → Fin k := fun w => c ⟨s(v, w.1), w.2⟩
    have hf : Function.Injective f := by
      intro a b hab
      exact Subtype.ext (inj v a.1 b.1 a.2 b.2 hab)
    have hcard : Fintype.card (G.neighborSet v) = Fintype.card (Fin k) := by
      rw [Fintype.card_fin, SimpleGraph.card_neighborSet_eq_degree, hG v]
    have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hcard⟩
    obtain ⟨a, ha⟩ := hbij.2 i
    refine ⟨a.1, ⟨a.2, ha⟩, ?_⟩
    rintro w ⟨hw, hwc⟩
    exact inj v w a.1 hw a.2 (hwc.trans ha.symm)
  refine ⟨Fin k, fun i => ?_, ?_, ?_, ?_⟩
  · exact
      { verts := Set.univ
        Adj := fun u v => ∃ h : G.Adj u v, c ⟨s(u, v), h⟩ = i
        adj_sub := fun {_ _} h => h.1
        edge_vert := fun {_ _} _ => Set.mem_univ _
        symm := ⟨by
          intro u v ⟨h, hc⟩
          refine ⟨h.symm, ?_⟩
          rw [← hc]
          congr 1
          exact Subtype.ext Sym2.eq_swap⟩ }
  · intro i
    refine ⟨?_, ?_⟩
    · intro v _
      exact key v i
    · intro v
      exact Set.mem_univ _
  · intro i j hij
    rw [Set.disjoint_left]
    intro e he he'
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨h1, hc1⟩ := he
      obtain ⟨h2, hc2⟩ := he'
      exact hij (hc1.symm.trans hc2)
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      exact ⟨c ⟨s(u, v), he⟩, he, rfl⟩

theorem site_main_94 :
    ∀ n k : ℕ, ((Odd n ∧ n ≤ k) ∨ (Even n ∧ n - 1 ≤ k)) → 2 ^ 94 ≤ 2 * n →
      ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj],
        G.IsRegularOfDegree k → IsOneFactorable G := by
  intro n k hc hN G _ hG
  obtain ⟨c⟩ := OverfullExplicit.Palette.AbsGlue.DN.one_factorization_94 n k
    (cond_iff n k hc) hN G hG
  exact oneFactorable_of_coloring G k hG c

end OverfullExplicit.SiteForm1F

namespace OverfullExplicit.SiteFormOF

noncomputable section
open Classical in
/-- Maximum degree of a subgraph, viewed as a simple graph on its own vertex set. -/
noncomputable def subMaxDegree {V : Type} [Fintype V] {G : SimpleGraph V} (S : G.Subgraph) : ℕ :=
  S.coe.maxDegree

/-- `S` is overfull: `|E(S)| > Δ(S) * ⌊|V(S)| / 2⌋`. -/
def IsOverfull {V : Type} [Fintype V] {G : SimpleGraph V} (S : G.Subgraph) : Prop :=
  S.edgeSet.ncard > subMaxDegree S * (S.verts.ncard / 2)

/-- `G` is class 2: its chromatic index (chromatic number of its line graph) is `Δ(G) + 1`. -/
def IsClassTwo {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.lineGraph.chromaticNumber = ((G.maxDegree + 1 : ℕ) : ℕ∞)

end

theorem site_forward_99 : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    2 ^ 99 ≤ Fintype.card V → (G.maxDegree : ℝ) > (Fintype.card V : ℝ) / 3 →
      IsClassTwo G → ∃ S : G.Subgraph, IsOverfull S ∧ subMaxDegree S = G.maxDegree := by
  intro V _ G _ hn hdeg h2
  exact OverfullExplicit.FinalE99.overfull_explicit_99 V G hn hdeg h2

end OverfullExplicit.SiteFormOF
