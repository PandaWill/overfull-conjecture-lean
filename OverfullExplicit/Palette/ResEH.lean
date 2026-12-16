import OverfullExplicit.Palette.T10HInst
import OverfullExplicit.Palette.T9GGraph
import OverfullExplicit.Palette.MainE

/-!
# The packing reserve on a graph (`prelim_H` in vertex-triangle form)

`prelim_graph`: for a graph `D` on `X` with a fractional triangle decomposition `ω ≤ 2/Δ` by a family
`𝒯` of vertex triangles, `|X| ≤ 4Δ`, `e(D) ≤ 8Δ²`, degrees `≤ 25Δ/8`, windows `Wn a z` of
neighbours of `z` (`≤ Δ` each) and wedge families `Cw x y` of common neighbours (`≤ Δ` each),
the preliminary packing gives an edge-disjoint `𝒬 ⊆ 𝒯` with
* degree `≤ 4pΔ` at every vertex;
* `≤ 1.005 pΔ` packed edges `bz`, `b ∈ Wn a z`, in every window;
* `3|𝒬| ≤ p e(D) + pΔ²/100`;
* for every edge `xy`, at least `|Cw x y| p²(1 - 34p) - εp²Δ` vertices `z ∈ Cw x y` with
  `xz` and `yz` both packed.
-/

namespace OverfullExplicit.Palette.ResH

open Finset OverfullExplicit.Palette.T9 OverfullExplicit.Palette.T9Eq OverfullExplicit.Palette.T10H

section Graph
variable {X : Type} [Fintype X] [DecidableEq X] {D : SimpleGraph X} [DecidableRel D.Adj]

/-- `hat` is injective on cliques of size 3 -/
lemma hat_inj {t t' : Finset X} (h3 : t.card = 3) (hcl : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → D.Adj x y)
    (h3' : t'.card = 3) (h : hat D t = hat D t') : t = t' := by
  refine Finset.eq_of_subset_of_card_le (T9Eq.hat_sub h3 hcl h.le) ?_
  rw [h3, h3']

/-- the endpoint-star condition for the edge triangles of a vertex-triangle family -/
lemma endp_hat {𝒯 : Finset (Finset X)} (hT : ∀ t ∈ 𝒯, t.card = 3) (e : D.edgeSet) :
    ∃ u v, ∀ f ∈ 𝒯.image (hat D), e ∈ f → f.erase e ⊆ Nx D u ∪ Nx D v := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ p r =>
  refine ⟨p, r, fun f hf hef => ?_⟩
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hf
  have hpr : p ≠ r := D.ne_of_adj he
  have hpt := ((mem_hat he).mp hef)
  intro g hg
  obtain ⟨hge, hg⟩ := Finset.mem_erase.mp hg
  obtain ⟨g, hgE⟩ := g
  induction g using Sym2.ind with
  | _ a b =>
  have hab : a ≠ b := D.ne_of_adj hgE
  have hgt := (mem_hat hgE).mp hg
  rw [Finset.mem_union, mem_Nx, mem_Nx]
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hcon
  exact T9G.no_four (hT t ht) hpr h1 h2 h3 h4 hab
    hpt.1 hpt.2 hgt.1 hgt.2

/-- the edge of `D` from `x` to `z`, or a default edge -/
noncomputable def mkE (e0 : D.edgeSet) (x z : X) : D.edgeSet :=
  if h : s(x, z) ∈ D.edgeSet then ⟨s(x, z), h⟩ else e0

omit [Fintype X] [DecidableEq X] in
lemma mkE_val {e0 : D.edgeSet} {x z : X} (h : D.Adj x z) : (mkE e0 x z).1 = s(x, z) := by
  unfold mkE; rw [dif_pos (show s(x, z) ∈ D.edgeSet from h)]

/-- the oriented endpoints of an edge -/
noncomputable def ep (e : D.edgeSet) : X × X := Quot.out e.1

omit [Fintype X] [DecidableEq X] [DecidableRel D.Adj] in
lemma ep_spec (e : D.edgeSet) : s((ep e).1, (ep e).2) = e.1 := Quot.out_eq e.1

lemma mkE_mem_hat {e0 : D.edgeSet} {x z : X} (h : D.Adj x z) (t : Finset X) :
    mkE e0 x z ∈ hat D t ↔ x ∈ t ∧ z ∈ t := by
  simp only [hat, Finset.mem_filter, Finset.mem_univ, true_and, mkE_val h, Finset.mk_mem_sym2_iff]

lemma oth_eq {x y : X} {e : D.edgeSet} (hx : x ∈ e.1) (h : e.1 = s(x, y)) : oth D x e = y := by
  have h1 := oth_spec hx
  rw [h, Sym2.eq_iff] at h1
  rcases h1 with ⟨-, h2⟩ | ⟨h2, h3⟩
  · exact h2
  · rw [h3, h2]

lemma oth_eq' {x y : X} {e : D.edgeSet} (hx : x ∈ e.1) (h : e.1 = s(y, x)) : oth D x e = y :=
  oth_eq hx (h.trans Sym2.eq_swap)

set_option maxHeartbeats 4000000 in
/-- **the packing reserve on a graph** (`prelim_H` with vertex triangles, windows `Wn a z` at `z`
and wedge families `Cw x y`). -/
theorem prelim_graph (Δ : ℕ) (p ε : ℝ) (T : ℕ) (hΔ : (64 : ℝ) ≤ Δ) (hp : 0 < p)
    (hp1 : p ≤ 1 / 1000) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hT1 : (T : ℝ) * (1 / (16 * (Δ : ℝ) ^ 2)) ≤ p) (hT2 : p ≤ ((T : ℝ) + 1) * (1 / (16 * (Δ : ℝ) ^ 2)))
    {𝒯 : Finset (Finset X)} {ω : Finset X → ℝ}
    (hT : ∀ t ∈ 𝒯, t.card = 3 ∧ ∀ x ∈ t, ∀ y ∈ t, x ≠ y → D.Adj x y)
    (hω : ∀ t ∈ 𝒯, 0 ≤ ω t ∧ ω t ≤ 2 / Δ)
    (hsum : ∀ x y, D.Adj x y → ∑ t ∈ 𝒯.filter (fun t => x ∈ t ∧ y ∈ t), ω t = 1)
    (hX : Fintype.card X ≤ 4 * Δ)
    (hE : (Fintype.card D.edgeSet : ℝ) ≤ 8 * (Δ : ℝ) ^ 2)
    (hdeg : ∀ x, ((Nx D x).card : ℝ) ≤ 25 / 8 * Δ)
    (Wn : X → X → Finset X) (hWa : ∀ a z b, b ∈ Wn a z → D.Adj b z)
    (hW : ∀ a z, ((Wn a z).card : ℝ) ≤ Δ)
    (Cw : X → X → Finset X) (hCa : ∀ x y z, z ∈ Cw x y → D.Adj x z ∧ D.Adj y z)
    (hCs : ∀ x y, Cw x y = Cw y x) (hC : ∀ x y, ((Cw x y).card : ℝ) ≤ Δ)
    (hpD : 10 ^ 6 * Real.log (32 * (Δ : ℝ) ^ 2) ≤ p * Δ)
    (hε2 : 17 / 2 * Real.log (32 * (Δ : ℝ) ^ 2) ≤ ε ^ 2 * p ^ 2 * Δ) :
    ∃ 𝒬 ⊆ 𝒯, (∀ t ∈ 𝒬, ∀ t' ∈ 𝒬, t ≠ t' → (t ∩ t').card ≤ 1) ∧
      (∀ x, ((univ.filter fun y => x ≠ y ∧ ∃ t ∈ 𝒬, x ∈ t ∧ y ∈ t).card : ℝ) ≤ 4 * p * Δ) ∧
      (∀ a z, (((Wn a z).filter fun b => ∃ t ∈ 𝒬, b ∈ t ∧ z ∈ t).card : ℝ) ≤ 201 / 200 * p * Δ) ∧
      (3 * (𝒬.card : ℝ) ≤ p * Fintype.card D.edgeSet + p * (Δ : ℝ) ^ 2 / 100) ∧
      (∀ x y, D.Adj x y → ((Cw x y).card : ℝ) * p ^ 2 * (1 - 34 * p) - ε * p ^ 2 * Δ ≤
        (((Cw x y).filter fun z => (∃ t ∈ 𝒬, x ∈ t ∧ z ∈ t) ∧ ∃ t ∈ 𝒬, y ∈ t ∧ z ∈ t).card : ℝ)) := by
  classical
  have hΔ0 : (0 : ℝ) < Δ := by linarith
  -- the abstract system on the edges
  have hω8 : ∀ t ∈ 𝒯, 0 ≤ ω t ∧ ω t ≤ 8 / ((4 * Δ : ℕ) : ℝ) := fun t ht => by
    refine ⟨(hω t ht).1, le_of_le_of_eq (hω t ht).2 ?_⟩
    push_cast; field_simp; ring
  have hΔ1 : 1 ≤ 4 * Δ := by
    have : (1 : ℝ) ≤ 4 * Δ := by linarith
    exact_mod_cast this
  have hS := T9G.sys_hat (D := D) (4 * Δ) hΔ1 (by omega) hT hω8 hsum
  have hP0 := Sys.toPSys hS (endp_hat (fun t ht => (hT t ht).1))
  have hP : PSys (𝒯.image (hat D)) (what D 𝒯 ω) (Nx D) (2 / (Δ : ℝ)) := by
    convert hP0 using 1; push_cast; field_simp; ring
  -- windows
  set M : X × X → Finset D.edgeSet := fun j => univ.filter (fun e => ∃ b ∈ Wn j.1 j.2, e.1 = s(b, j.2))
    with hMdef
  have hM2 : ∀ j, ∀ f ∈ 𝒯.image (hat D), (f ∩ M j).card ≤ 2 := by
    intro j f hf
    refine le_trans (Finset.card_le_card ?_) (hP.nv2 j.2 f hf)
    intro e he
    rw [Finset.mem_inter] at he ⊢
    refine ⟨he.1, ?_⟩
    obtain ⟨b, -, hb⟩ := (Finset.mem_filter.mp he.2).2
    simp [Nx, hb]
  have hM : ∀ j, ((M j).card : ℝ) ≤ Δ := by
    intro j
    refine le_trans (Nat.cast_le.mpr ?_) (hW j.1 j.2)
    refine Finset.card_le_card_of_injOn (oth D j.2) ?_ ?_
    · intro e he
      obtain ⟨b, hb, hbe⟩ := (Finset.mem_filter.mp he).2
      have hz : j.2 ∈ e.1 := by rw [hbe]; exact Sym2.mem_mk_right _ _
      simp only [Finset.mem_coe]
      rw [oth_eq' hz hbe]; exact hb
    · intro e1 h1 e2 h2 h
      obtain ⟨b1, -, hb1⟩ := (Finset.mem_filter.mp h1).2
      obtain ⟨b2, -, hb2⟩ := (Finset.mem_filter.mp h2).2
      have hz1 : j.2 ∈ e1.1 := by rw [hb1]; exact Sym2.mem_mk_right _ _
      have hz2 : j.2 ∈ e2.1 := by rw [hb2]; exact Sym2.mem_mk_right _ _
      apply Subtype.ext
      rw [← oth_spec hz1, ← oth_spec hz2, h]
  have hωc : (Fintype.card (X × X) : ℝ) ≤ 16 * (Δ : ℝ) ^ 2 := by
    rw [Fintype.card_prod]
    have : (Fintype.card X : ℝ) ≤ 4 * Δ := by exact_mod_cast hX
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card X)]
  -- wedge families
  set S : D.edgeSet → Finset (D.edgeSet × D.edgeSet) := fun e =>
    (Cw (ep e).1 (ep e).2).image (fun z => (mkE e (ep e).1 z, mkE e (ep e).2 z)) with hSdef
  have hxy : ∀ e : D.edgeSet, D.Adj (ep e).1 (ep e).2 := by
    intro e
    have h := e.2
    rw [← ep_spec e] at h
    exact h
  have hne : ∀ e, ∀ ab ∈ S e, ab.1 ≠ ab.2 := by
    intro e ab hab heq
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hab
    obtain ⟨h1, h2⟩ := hCa _ _ z hz
    have := congrArg Subtype.val heq
    simp only [mkE_val h1, mkE_val h2, Sym2.eq_iff] at this
    rcases this with ⟨h, -⟩ | ⟨h, h'⟩
    · exact (hxy e).ne h
    · exact (hxy e).ne (h.trans h')
  have hHw : ∀ e, Hits (𝒯.image (hat D)) (S e) 2 := by
    intro e f hf
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨h3, -⟩ := hT t ht
    rw [hSdef, Finset.filter_image]
    refine le_trans Finset.card_image_le ?_
    set x := (ep e).1
    set y := (ep e).2
    have key : ∀ z ∈ Cw x y, ((mkE e x z, mkE e y z).1 ∈ hat D t ∨ (mkE e x z, mkE e y z).2 ∈ hat D t) ↔
        ((x ∈ t ∧ z ∈ t) ∨ (y ∈ t ∧ z ∈ t)) := by
      intro z hz
      obtain ⟨h1, h2⟩ := hCa _ _ z hz
      rw [mkE_mem_hat h1, mkE_mem_hat h2]
    by_cases hx : x ∈ t
    · have hsub : (Cw x y).filter (fun z => (mkE e x z, mkE e y z).1 ∈ hat D t ∨
          (mkE e x z, mkE e y z).2 ∈ hat D t) ⊆ t.erase x := by
        intro z hz
        obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz
        rw [key z hz1] at hz2
        have hzt : z ∈ t := by rcases hz2 with h | h <;> exact h.2
        exact Finset.mem_erase.mpr ⟨fun h => (hCa _ _ z hz1).1.ne h.symm, hzt⟩
      refine (Finset.card_le_card hsub).trans ?_
      rw [Finset.card_erase_of_mem hx, h3]
    · by_cases hy : y ∈ t
      · have hsub : (Cw x y).filter (fun z => (mkE e x z, mkE e y z).1 ∈ hat D t ∨
            (mkE e x z, mkE e y z).2 ∈ hat D t) ⊆ t.erase y := by
          intro z hz
          obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz
          rw [key z hz1] at hz2
          have hzt : z ∈ t := by rcases hz2 with h | h <;> exact h.2
          exact Finset.mem_erase.mpr ⟨fun h => (hCa _ _ z hz1).2.ne h.symm, hzt⟩
        refine (Finset.card_le_card hsub).trans ?_
        rw [Finset.card_erase_of_mem hy, h3]
      · have hsub : (Cw x y).filter (fun z => (mkE e x z, mkE e y z).1 ∈ hat D t ∨
            (mkE e x z, mkE e y z).2 ∈ hat D t) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro z hz hc
          rw [key z hz] at hc
          rcases hc with h | h
          · exact hx h.1
          · exact hy h.1
        rw [hsub]; simp
  have hSD : ∀ e, ((S e).card : ℝ) ≤ Δ := fun e =>
    le_trans (Nat.cast_le.mpr Finset.card_image_le) (hC _ _)
  have hι : (Fintype.card X : ℝ) ≤ 4 * Δ := by exact_mod_cast hX
  obtain ⟨P', hP'sub, hP'disj, hdegc, hwinc, hsizec, hwedc⟩ :=
    prelim_H (Δ : ℝ) p ε T hP hΔ hp hp1 hε hε1 hT1 hT2 hE hι hdeg M hM2 hM hωc S hne hHw hSD hE
      hpD hε2
  -- the packing of vertex triangles
  set 𝒬 := 𝒯.filter (fun t => hat D t ∈ P') with h𝒬
  have hmemU : ∀ g : D.edgeSet, g ∈ P'.biUnion id ↔ ∃ t ∈ 𝒬, g ∈ hat D t := by
    intro g
    simp only [Finset.mem_biUnion, id, h𝒬, Finset.mem_filter]
    constructor
    · rintro ⟨f, hf, hg⟩
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (hP'sub hf)
      exact ⟨t, ⟨ht, hf⟩, hg⟩
    · rintro ⟨t, ⟨-, hf⟩, hg⟩
      exact ⟨_, hf, hg⟩
  have hpair : ∀ x y, x ≠ y → (∃ t ∈ 𝒬, x ∈ t ∧ y ∈ t) → D.Adj x y := by
    rintro x y hne ⟨t, ht, hx, hy⟩
    exact (hT t (Finset.mem_filter.mp ht).1).2 x hx y hy hne
  have hedge : ∀ x y (h : D.Adj x y), (⟨s(x, y), h⟩ : D.edgeSet) ∈ P'.biUnion id ↔
      ∃ t ∈ 𝒬, x ∈ t ∧ y ∈ t := by
    intro x y h
    rw [hmemU]
    simp only [mem_hat h]
  refine ⟨𝒬, Finset.filter_subset _ _, ?_, ?_, ?_, ?_, ?_⟩
  · -- edge-disjoint
    intro t ht t' ht' hne
    have ht1 := Finset.mem_filter.mp ht
    have ht1' := Finset.mem_filter.mp ht'
    have hhne : hat D t ≠ hat D t' := fun h =>
      hne (hat_inj (hT t ht1.1).1 (hT t ht1.1).2 (hT t' ht1'.1).1 h)
    have hdj := hP'disj _ ht1.2 _ ht1'.2 hhne
    by_contra hc
    push Not at hc
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hc
    have hx' := Finset.mem_inter.mp hx
    have hy' := Finset.mem_inter.mp hy
    have hadj : D.Adj x y := (hT t ht1.1).2 x hx'.1 y hy'.1 hxy
    exact Finset.disjoint_left.mp hdj ((mem_hat hadj).mpr ⟨hx'.1, hy'.1⟩)
      ((mem_hat hadj).mpr ⟨hx'.2, hy'.2⟩)
  · -- degree
    intro x
    refine le_trans (Nat.cast_le.mpr ?_) (hdegc x)
    refine Finset.card_le_card_of_surjOn (oth D x) ?_
    intro y hy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hy
    have hadj := hpair x y hy.1 hy.2
    refine ⟨⟨s(x, y), hadj⟩, ?_, oth_eq (Sym2.mem_mk_left _ _) rfl⟩
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Nx, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Sym2.mem_mk_left _ _, (hedge x y hadj).mpr hy.2⟩
  · -- windows
    intro a z
    refine le_trans (Nat.cast_le.mpr ?_) (hwinc (a, z))
    refine Finset.card_le_card_of_surjOn (oth D z) ?_
    intro b hb
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hb
    have hadj := hWa a z b hb.1
    refine ⟨⟨s(b, z), hadj⟩, ?_, oth_eq' (Sym2.mem_mk_right _ _) rfl⟩
    simp only [Finset.coe_filter, Set.mem_setOf_eq, hMdef, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨⟨b, hb.1, rfl⟩, (hedge b z hadj).mpr hb.2⟩
  · -- size
    have hcardU : (P'.biUnion id).card = 3 * P'.card := by
      rw [Finset.card_biUnion]
      · rw [Finset.sum_congr rfl (fun f hf => show (id f).card = 3 from hP.card3 f (hP'sub hf)),
          Finset.sum_const, smul_eq_mul]; ring
      · intro f hf f' hf' hne
        exact hP'disj f hf f' hf' hne
    have hcard𝒬 : 𝒬.card ≤ P'.card := by
      refine Finset.card_le_card_of_injOn (hat D) ?_ ?_
      · intro t ht; exact (Finset.mem_filter.mp ht).2
      · intro t ht t' ht' h
        have h1 := (Finset.mem_filter.mp ht).1
        have h1' := (Finset.mem_filter.mp ht').1
        exact hat_inj (hT t h1).1 (hT t h1).2 (hT t' h1').1 h
    have : (3 * 𝒬.card : ℝ) ≤ ((P'.biUnion id).card : ℝ) := by
      rw [hcardU]; push_cast
      have : (𝒬.card : ℝ) ≤ P'.card := by exact_mod_cast hcard𝒬
      linarith
    linarith
  · -- wedges
    have hcnt : ∀ e : D.edgeSet,
        ((Cw (ep e).1 (ep e).2).card : ℝ) * p ^ 2 * (1 - 34 * p) - ε * p ^ 2 * Δ ≤
        (((Cw (ep e).1 (ep e).2).filter fun z => (∃ t ∈ 𝒬, (ep e).1 ∈ t ∧ z ∈ t) ∧
          ∃ t ∈ 𝒬, (ep e).2 ∈ t ∧ z ∈ t).card : ℝ) := by
      intro e
      have h1 := hwedc e
      have hinj : Set.InjOn (fun z => (mkE e (ep e).1 z, mkE e (ep e).2 z)) (Cw (ep e).1 (ep e).2) := by
        intro z hz z' hz' h
        have hz1 := (hCa _ _ z hz).1
        have hz1' := (hCa _ _ z' hz').1
        have := congrArg (fun q => q.1.1) h
        simp only [mkE_val hz1, mkE_val hz1', Sym2.eq_iff] at this
        rcases this with ⟨-, h2⟩ | ⟨h2, h3⟩
        · exact h2
        · exact h3.trans h2
      have hcS : (S e).card = (Cw (ep e).1 (ep e).2).card := Finset.card_image_of_injOn hinj
      have hle : ((S e).filter fun ab => ab.1 ∈ P'.biUnion id ∧ ab.2 ∈ P'.biUnion id).card ≤
          ((Cw (ep e).1 (ep e).2).filter fun z => (∃ t ∈ 𝒬, (ep e).1 ∈ t ∧ z ∈ t) ∧
            ∃ t ∈ 𝒬, (ep e).2 ∈ t ∧ z ∈ t).card := by
        rw [hSdef, Finset.filter_image]
        refine Finset.card_image_le.trans (Finset.card_le_card ?_)
        intro z hz
        obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz
        obtain ⟨a1, a2⟩ := hCa _ _ z hz1
        refine Finset.mem_filter.mpr ⟨hz1, ?_, ?_⟩
        · have := hz2.1
          rw [hmemU] at this
          obtain ⟨t, ht, hg⟩ := this
          exact ⟨t, ht, (mkE_mem_hat a1 t).mp hg⟩
        · have := hz2.2
          rw [hmemU] at this
          obtain ⟨t, ht, hg⟩ := this
          exact ⟨t, ht, (mkE_mem_hat a2 t).mp hg⟩
      rw [hcS] at h1
      exact h1.trans (by exact_mod_cast hle)
    intro x y hadj
    have h := hcnt ⟨s(x, y), hadj⟩
    have hep := ep_spec (⟨s(x, y), hadj⟩ : D.edgeSet)
    generalize ep (⟨s(x, y), hadj⟩ : D.edgeSet) = q at h hep
    obtain ⟨a, b⟩ := q
    simp only [Sym2.eq_iff] at hep
    rcases hep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · rw [hCs] at h
      refine h.trans (le_of_eq ?_)
      congr 2
      apply Finset.filter_congr
      intro z _
      exact and_comm

end Graph

section Gplus
open Classical
open OverfullExplicit.Palette.T10 (Gp gadj Alw)
open OverfullExplicit.Palette.Bridges.Pal (fam ωf tri3 mem_fam ωf_tri sum_fam_E sum_fam_C TE TC IsTri
  EdgeDisj PD gD Dg)
variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ} (H : SimpleGraph V) (P : V → Finset (Fin Δ))

lemma gp_rr {c d : Fin Δ} : ¬ (Gp H P).Adj (Sum.inr c) (Sum.inr d) := fun h => h

/-- a window or a wedge family of `G⁺` has at most `Δ` members -/
lemma alw_card (hPd : ∀ v, (P v).card = H.degree v) (a z : V ⊕ Fin Δ) :
    (univ.filter fun b => Alw H P a b z).card ≤ Δ := by
  have hdeg : ∀ u, (H.neighborFinset u).card ≤ Δ := by
    intro u
    rw [SimpleGraph.card_neighborFinset_eq_degree, ← hPd]
    simpa using Finset.card_le_univ (P u)
  rcases a with u | c <;> rcases z with x | d
  · refine (Finset.card_le_card (t := (univ : Finset (Fin Δ)).image Sum.inr) ?_).trans
      (Finset.card_image_le.trans (by simp))
    rintro (v | e) hb
    · exact absurd (Finset.mem_filter.mp hb).2.2.2.2 (by simp)
    · simp
  · refine (Finset.card_le_card (t := (H.neighborFinset u).image Sum.inl) ?_).trans
      (Finset.card_image_le.trans (hdeg u))
    rintro (v | e) hb
    · have h := (Finset.mem_filter.mp hb).2.1
      simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset]
      exact ⟨v, h, rfl⟩
    · exact absurd (Finset.mem_filter.mp hb).2.2.2.1 (gp_rr H P)
  · refine (Finset.card_le_card (t := (H.neighborFinset x).image Sum.inl) ?_).trans
      (Finset.card_image_le.trans (hdeg x))
    rintro (v | e) hb
    · have h := (Finset.mem_filter.mp hb).2.2.2.1
      simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset]
      exact ⟨v, h.symm, rfl⟩
    · exact absurd (Finset.mem_filter.mp hb).2.1 (gp_rr H P)
  · refine (Finset.card_le_card (t := ∅) ?_).trans (by simp)
    intro b hb
    exact absurd (Finset.mem_filter.mp hb).2.2.1 (gp_rr H P)

lemma alw_swap12 {a b z : V ⊕ Fin Δ} : Alw H P a b z ↔ Alw H P b a z := by
  unfold Alw
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1.symm, h3, h2, by tauto⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1.symm, h3, h2, by tauto⟩

lemma alw_swap23 {a b z : V ⊕ Fin Δ} : Alw H P a b z ↔ Alw H P a z b := by
  unfold Alw
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h2, h1, h3.symm, by tauto⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h2, h1, h3.symm, by tauto⟩

/-- the packed pairs of a triangle family -/
lemma pd_tri {𝒬 : Finset (Finset (V ⊕ Fin Δ))} {b z : V ⊕ Fin Δ}
    (h : PD (TE 𝒬) (TC 𝒬) s(b, z)) : ∃ t ∈ 𝒬, b ∈ t ∧ z ∈ t := by
  rw [Bridges.Pal.PD_mk] at h
  rcases b with u | c <;> rcases z with v | d <;> simp only [gD] at h
  · rcases h with ⟨-, t, ht, h1, h2⟩ | ⟨-, t, ht, h1, h2⟩
    · exact ⟨t, ht, h1, h2⟩
    · exact ⟨t, ht, h2, h1⟩
  · rcases h with ⟨t, ht, h1, h2⟩ | h
    · exact ⟨t, ht, h1, h2⟩
    · exact h.elim
  · rcases h with h | ⟨t, ht, h1, h2⟩
    · exact h.elim
    · exact ⟨t, ht, h2, h1⟩
  · rcases h with h | h <;> exact h.elim

/-- **the arc count of a triangle family**: `arcs ≤ 4|𝒬|` (each triangle has one original edge,
two arcs, and two colour arcs) -/
lemma arcs_le_four {𝒬 : Finset (Finset (V ⊕ Fin Δ))} (hT : ∀ t ∈ 𝒬, IsTri H P t) :
    Cut.arcs (TE 𝒬) (TC 𝒬) ≤ 4 * 𝒬.card := by
  set S1 := (univ : Finset (V × V)).filter (fun q => TE 𝒬 q.1 q.2)
  set S2 := (univ : Finset (V × Fin Δ)).filter (fun q => TC 𝒬 q.1 q.2)
  let f1 : V × V → Finset (V ⊕ Fin Δ) := fun q =>
    if h : ∃ t ∈ 𝒬, (Sum.inl q.1 : V ⊕ Fin Δ) ∈ t ∧ (Sum.inl q.2 : V ⊕ Fin Δ) ∈ t then h.choose else ∅
  let f2 : V × Fin Δ → Finset (V ⊕ Fin Δ) := fun q =>
    if h : ∃ t ∈ 𝒬, (Sum.inl q.1 : V ⊕ Fin Δ) ∈ t ∧ (Sum.inr q.2 : V ⊕ Fin Δ) ∈ t then h.choose else ∅
  have hf1 : ∀ q ∈ S1, f1 q ∈ 𝒬 ∧ (Sum.inl q.1 : V ⊕ Fin Δ) ∈ f1 q ∧ (Sum.inl q.2 : V ⊕ Fin Δ) ∈ f1 q := by
    intro q hq
    have h : ∃ t ∈ 𝒬, (Sum.inl q.1 : V ⊕ Fin Δ) ∈ t ∧ (Sum.inl q.2 : V ⊕ Fin Δ) ∈ t :=
      (Finset.mem_filter.mp hq).2.2
    simp only [f1, dif_pos h]
    exact h.choose_spec
  have hf2 : ∀ q ∈ S2, f2 q ∈ 𝒬 ∧ (Sum.inl q.1 : V ⊕ Fin Δ) ∈ f2 q ∧ (Sum.inr q.2 : V ⊕ Fin Δ) ∈ f2 q := by
    intro q hq
    have h : ∃ t ∈ 𝒬, (Sum.inl q.1 : V ⊕ Fin Δ) ∈ t ∧ (Sum.inr q.2 : V ⊕ Fin Δ) ∈ t :=
      (Finset.mem_filter.mp hq).2
    simp only [f2, dif_pos h]
    exact h.choose_spec
  have c1 : S1.card ≤ 2 * 𝒬.card := by
    refine (Finset.card_le_mul_card_image (f := f1) S1 2 ?_).trans ?_
    · intro t ht
      obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨ht𝒬, -, -⟩ := hf1 q0 hq0
      obtain ⟨a, b, c, -, -, -, hteq⟩ := hT _ ht𝒬
      have hsub : S1.filter (fun q => f1 q = f1 q0) ⊆ {(a, b), (b, a)} := by
        intro q hq
        obtain ⟨hqS, hqe⟩ := Finset.mem_filter.mp hq
        obtain ⟨-, h1, h2⟩ := hf1 q hqS
        have hne : q.1 ≠ q.2 := (Finset.mem_filter.mp hqS).2.1
        rw [hqe, hteq] at h1 h2
        simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq,
          or_false] at h1 h2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.trans h2.symm) hne
        · left; exact Prod.ext h1 h2
        · right; exact Prod.ext h1 h2
        · exact absurd (h1.trans h2.symm) hne
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · refine Nat.mul_le_mul_left 2 (Finset.card_le_card ?_)
      intro t ht
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
      exact (hf1 q hq).1
  have c2 : S2.card ≤ 2 * 𝒬.card := by
    refine (Finset.card_le_mul_card_image (f := f2) S2 2 ?_).trans ?_
    · intro t ht
      obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨ht𝒬, -, -⟩ := hf2 q0 hq0
      obtain ⟨a, b, c, -, -, -, hteq⟩ := hT _ ht𝒬
      have hsub : S2.filter (fun q => f2 q = f2 q0) ⊆ {(a, c), (b, c)} := by
        intro q hq
        obtain ⟨hqS, hqe⟩ := Finset.mem_filter.mp hq
        obtain ⟨-, h1, h2⟩ := hf2 q hqS
        rw [hqe, hteq] at h1 h2
        simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Sum.inr.injEq,
          reduceCtorEq, or_false, false_or] at h1 h2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases h1 with h1 | h1
        · left; exact Prod.ext h1 h2
        · right; exact Prod.ext h1 h2
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · refine Nat.mul_le_mul_left 2 (Finset.card_le_card ?_)
      intro t ht
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
      exact (hf2 q hq).1
  unfold Cut.arcs
  have : ((S1.card + S2.card : ℕ) : ℝ) ≤ 4 * 𝒬.card := by
    have : S1.card + S2.card ≤ 4 * 𝒬.card := by omega
    exact_mod_cast this
  push_cast at this
  convert this using 3 <;> first | rfl | (congr 1; ext; simp)

set_option maxHeartbeats 4000000 in
/-- **the packing reserve on `G⁺`**: from a fractional decomposition `w ≤ 2/Δ` of `G⁺` (E2 on the cell),
an edge-disjoint family `𝒬` of allowed triangles with `Dg ≤ 4pΔ`, restricted windows
`#{b : PD s(b,z), abz allowed} ≤ 1.005pΔ`, coverage `≥ (1-2δ-γ)Δp²(1-34p) - εp²Δ` and
`arcs ≤ (4/3)(p·(3/2)|V|Δ + pΔ²/100)`. -/
theorem resH_Gp (δ γ : ℝ) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hΔ : (64 : ℝ) ≤ Δ)
    (hV3 : (Fintype.card V : ℝ) < 3 * Δ)
    (hPd : ∀ v, (P v).card = H.degree v) (hΔP : ∀ v, (Δ : ℝ) ≤ (P v).card + δ * Δ)
    (hcol : ∀ (c : Fin Δ) (v : V), ((univ.filter fun u => H.Adj v u ∧ c ∉ P u).card : ℝ) ≤ γ * Δ)
    (w : V → V → Fin Δ → ℝ)
    (hw : ∀ u v c, 0 ≤ w u v c ∧ w u v c ≤ 2 / Δ ∧ w u v c = w v u c ∧
      (w u v c ≠ 0 → H.Adj u v ∧ c ∈ P u ∧ c ∈ P v))
    (hsE : ∀ u v, H.Adj u v → ∑ c, w u v c = 1) (hsC : ∀ v c, c ∈ P v → ∑ u, w u v c = 1)
    (p ε : ℝ) (hp : 0 < p) (hp1 : p ≤ 1 / 1000) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hpD : 10 ^ 6 * Real.log (32 * (Δ : ℝ) ^ 2) ≤ p * Δ)
    (hε2 : 17 / 2 * Real.log (32 * (Δ : ℝ) ^ 2) ≤ ε ^ 2 * p ^ 2 * Δ) :
    ∃ 𝒬 : Finset (Finset (V ⊕ Fin Δ)), (∀ t ∈ 𝒬, IsTri H P t) ∧ EdgeDisj 𝒬 ∧
      Dg (TE 𝒬) (TC 𝒬) (4 * p * Δ) ∧
      (∀ a z, ((univ.filter fun b => PD (TE 𝒬) (TC 𝒬) s(b, z) ∧ Alw H P a b z).card : ℝ) ≤
        201 / 200 * p * Δ) ∧
      (∀ u v, H.Adj u v → (1 - 2 * δ - γ) * Δ * p ^ 2 * (1 - 34 * p) - ε * p ^ 2 * Δ ≤
        ({c | TC 𝒬 u c ∧ TC 𝒬 v c}.ncard : ℝ)) ∧
      (∀ v c, c ∈ P v → (1 - 2 * δ - γ) * Δ * p ^ 2 * (1 - 34 * p) - ε * p ^ 2 * Δ ≤
        ({u | TE 𝒬 v u ∧ TC 𝒬 u c}.ncard : ℝ)) ∧
      Cut.arcs (TE 𝒬) (TC 𝒬) ≤ 4 / 3 * (p * (3 / 2 * Fintype.card V * Δ) + p * (Δ : ℝ) ^ 2 / 100) := by
  set G := Gp H P with hG
  have hΔ0 : (0 : ℝ) < Δ := by linarith
  have hsym : ∀ u v c, w u v c = w v u c := fun u v c => (hw u v c).2.2.1
  have hirr : ∀ u v c, w u v c ≠ 0 → u ≠ v := fun u v c h => ((hw u v c).2.2.2 h).1.ne
  -- the triangle family
  have hT : ∀ t ∈ fam w, t.card = 3 ∧ ∀ x ∈ t, ∀ y ∈ t, x ≠ y → G.Adj x y := by
    intro t ht
    obtain ⟨⟨a, b, c⟩, hp, rfl⟩ := mem_fam.mp ht
    obtain ⟨hab, hac, hbc⟩ := (hw a b c).2.2.2 hp
    have hne : a ≠ b := hirr _ _ _ hp
    refine ⟨?_, ?_⟩
    · simp only [tri3]
      rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_pair (by simp)]
    · intro x hx y hy hxy
      simp only [tri3, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      all_goals first | exact absurd rfl hxy | skip
      · exact hab
      · exact hac
      · exact hab.symm
      · exact hbc
      · exact hac
      · exact hbc
  have hω : ∀ t ∈ fam w, 0 ≤ ωf w t ∧ ωf w t ≤ 2 / Δ := by
    intro t ht
    obtain ⟨⟨a, b, c⟩, hp, rfl⟩ := mem_fam.mp ht
    rw [ωf_tri hsym hirr _ hp]
    exact ⟨(hw a b c).1, (hw a b c).2.1⟩
  have hsum : ∀ x y, G.Adj x y → ∑ t ∈ (fam w).filter (fun t => x ∈ t ∧ y ∈ t), ωf w t = 1 := by
    intro x y hxy
    rcases x with u | c <;> rcases y with v | d
    · have h : H.Adj u v := hxy
      rw [sum_fam_E hsym hirr h.ne]; exact hsE u v h
    · have h : d ∈ P u := hxy
      rw [sum_fam_C hsym hirr]; exact hsC u d h
    · have h : c ∈ P v := hxy
      have : (fam w).filter (fun t => (Sum.inr c : V ⊕ Fin Δ) ∈ t ∧ (Sum.inl v : V ⊕ Fin Δ) ∈ t) =
          (fam w).filter (fun t => (Sum.inl v : V ⊕ Fin Δ) ∈ t ∧ (Sum.inr c : V ⊕ Fin Δ) ∈ t) := by
        apply Finset.filter_congr; intro t _; exact and_comm
      rw [this, sum_fam_C hsym hirr]; exact hsC v c h
    · exact absurd hxy (gp_rr H P)
  -- the clock
  set T : ℕ := ⌊p * (16 * (Δ : ℝ) ^ 2)⌋₊ with hTdef
  have hq0 : (0 : ℝ) < 16 * (Δ : ℝ) ^ 2 := by positivity
  have hT1 : (T : ℝ) * (1 / (16 * (Δ : ℝ) ^ 2)) ≤ p := by
    have := Nat.floor_le (a := p * (16 * (Δ : ℝ) ^ 2)) (by positivity)
    rw [← hTdef] at this
    rw [mul_one_div, div_le_iff₀ hq0]; exact this
  have hT2 : p ≤ ((T : ℝ) + 1) * (1 / (16 * (Δ : ℝ) ^ 2)) := by
    have := Nat.lt_floor_add_one (p * (16 * (Δ : ℝ) ^ 2))
    rw [← hTdef] at this
    rw [mul_one_div, le_div_iff₀ hq0]; exact this.le
  -- sizes
  have hX : Fintype.card (V ⊕ Fin Δ) ≤ 4 * Δ := by
    rw [Fintype.card_sum, Fintype.card_fin]
    have : (Fintype.card V : ℝ) + Δ ≤ 4 * Δ := by linarith
    exact_mod_cast this
  have hEle : (Fintype.card G.edgeSet : ℝ) ≤ 3 / 2 * Fintype.card V * Δ := by
    have h := T10B.card_edges_Gp_le H P hPd
    have e : G.edgeFinset.card = Fintype.card G.edgeSet := by
      rw [SimpleGraph.edgeFinset_card]
    have e' : ((Gp H P).edgeFinset.card : ℝ) = Fintype.card G.edgeSet := by
      rw [← e]
    rw [e'] at h; linarith
  have hE8 : (Fintype.card G.edgeSet : ℝ) ≤ 8 * (Δ : ℝ) ^ 2 := by
    have : (Fintype.card V : ℝ) * Δ ≤ 3 * Δ * Δ := mul_le_mul_of_nonneg_right hV3.le hΔ0.le
    nlinarith
  have hdeg : ∀ x, ((Nx G x).card : ℝ) ≤ 25 / 8 * Δ := by
    intro x
    have h1 : (Nx G x).card ≤ (univ.filter fun y => G.Adj x y).card := by
      refine Finset.card_le_card_of_injOn (oth G x) ?_ ?_
      · intro e he
        have hx : x ∈ e.1 := (Finset.mem_filter.mp he).2
        have h := e.2
        rw [← oth_spec hx] at h
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
        exact h
      · intro e1 h1 e2 h2 h
        have m1 : x ∈ e1.1 := (Finset.mem_filter.mp h1).2
        have m2 : x ∈ e2.1 := (Finset.mem_filter.mp h2).2
        apply Subtype.ext
        rw [← oth_spec m1, ← oth_spec m2, h]
    have h2 := T10B.nbr_card_le_D H P hPd x
    have h3 : ((max (2 * Δ) (Fintype.card V) : ℕ) : ℝ) ≤ 3 * Δ := by
      push_cast; exact max_le (by linarith) hV3.le
    have h4 : ((Nx G x).card : ℝ) ≤ ((max (2 * Δ) (Fintype.card V) : ℕ) : ℝ) := by
      exact_mod_cast h1.trans (le_of_eq_of_le (by rfl) h2)
    linarith
  -- windows and wedge families
  set Wn : V ⊕ Fin Δ → V ⊕ Fin Δ → Finset (V ⊕ Fin Δ) := fun a z => univ.filter fun b => Alw H P a b z
    with hWn
  have hWa : ∀ a z b, b ∈ Wn a z → G.Adj b z := fun a z b hb => (Finset.mem_filter.mp hb).2.2.2.1
  have hW : ∀ a z, ((Wn a z).card : ℝ) ≤ Δ := fun a z => by exact_mod_cast alw_card H P hPd a z
  set Cw : V ⊕ Fin Δ → V ⊕ Fin Δ → Finset (V ⊕ Fin Δ) := fun x y => univ.filter fun z => Alw H P x y z
    with hCw
  have hCa : ∀ x y z, z ∈ Cw x y → G.Adj x z ∧ G.Adj y z := fun x y z hz =>
    ⟨(Finset.mem_filter.mp hz).2.2.1, (Finset.mem_filter.mp hz).2.2.2.1⟩
  have hCs : ∀ x y, Cw x y = Cw y x := fun x y => by
    simp only [hCw]; apply Finset.filter_congr; intro z _; exact alw_swap12 H P
  have hCW : ∀ x y, Cw x y = Wn x y := fun x y => by
    simp only [hCw, hWn]; apply Finset.filter_congr; intro z _; exact alw_swap23 H P
  have hC : ∀ x y, ((Cw x y).card : ℝ) ≤ Δ := fun x y => by rw [hCW]; exact hW x y
  obtain ⟨𝒬, hsub, hdisj, hdg, hwin, hsize, hwed⟩ := prelim_graph (D := G) Δ p ε T hΔ hp hp1 hε hε1
    hT1 hT2 hT hω hsum hX hE8 hdeg Wn hWa hW Cw hCa hCs hC hpD hε2
  have hTri : ∀ t ∈ 𝒬, IsTri H P t := by
    intro t ht
    obtain ⟨⟨a, b, c⟩, hp, rfl⟩ := mem_fam.mp (hsub ht)
    obtain ⟨h1, h2, h3⟩ := (hw a b c).2.2.2 hp
    exact ⟨a, b, c, h1, h2, h3, rfl⟩
  have hθ0 : 0 ≤ p ^ 2 * (1 - 34 * p) := mul_nonneg (by positivity) (by linarith)
  refine ⟨𝒬, hTri, hdisj, ⟨fun u => ?_, fun c => ?_⟩, fun a z => ?_, fun u v huv => ?_,
    fun v c hc => ?_, ?_⟩
  · -- degree at a vertex
    have h := hdg (Sum.inl u)
    rw [OverfullExplicit.Palette.Bridges.Bridges.card_filter_sum] at h
    have e1 : (univ.filter fun y : V => (Sum.inl u : V ⊕ Fin Δ) ≠ Sum.inl y ∧
        ∃ t ∈ 𝒬, (Sum.inl u : V ⊕ Fin Δ) ∈ t ∧ Sum.inl y ∈ t) = univ.filter fun y => TE 𝒬 u y := by
      ext y
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, ne_eq, Sum.inl.injEq]
      rfl
    have e2 : (univ.filter fun d : Fin Δ => (Sum.inl u : V ⊕ Fin Δ) ≠ Sum.inr d ∧
        ∃ t ∈ 𝒬, (Sum.inl u : V ⊕ Fin Δ) ∈ t ∧ Sum.inr d ∈ t) = univ.filter fun d => TC 𝒬 u d := by
      ext d
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, ne_eq, reduceCtorEq, not_false_eq_true]
      rfl
    rw [e1, e2] at h
    rw [T2.ncard_filter, T2.ncard_filter]
    push_cast at h ⊢
    exact h
  · -- degree at a colour
    have h := hdg (Sum.inr c)
    rw [OverfullExplicit.Palette.Bridges.Bridges.card_filter_sum] at h
    rw [T2.ncard_filter]
    push_cast at h
    have h0 : (0 : ℝ) ≤ ((univ.filter fun d : Fin Δ => (Sum.inr c : V ⊕ Fin Δ) ≠ Sum.inr d ∧
        ∃ t ∈ 𝒬, (Sum.inr c : V ⊕ Fin Δ) ∈ t ∧ Sum.inr d ∈ t).card : ℝ) := Nat.cast_nonneg _
    have e : (univ.filter fun v : V => TC 𝒬 v c) = (univ.filter fun v : V =>
        (Sum.inr c : V ⊕ Fin Δ) ≠ Sum.inl v ∧ ∃ t ∈ 𝒬, (Sum.inr c : V ⊕ Fin Δ) ∈ t ∧ Sum.inl v ∈ t) := by
      ext v
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      unfold TC
      constructor
      · rintro ⟨t, ht, h1, h2⟩; exact ⟨by simp, t, ht, h2, h1⟩
      · rintro ⟨-, t, ht, h1, h2⟩; exact ⟨t, ht, h2, h1⟩
    rw [e]; linarith
  · -- windows
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (hwin a z)
    intro b hb
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hb).2 |> fun h => h
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, pd_tri h1⟩
  · -- coverage of an original edge
    have hadj : G.Adj (Sum.inl u) (Sum.inl v) := huv
    have h1 := hwed _ _ hadj
    have hr := T10B.rich_D H P δ γ hγ hδ hPd hΔP hcol _ _ hadj
    have hsub : ((Cw (Sum.inl u) (Sum.inl v)).filter fun z =>
        (∃ t ∈ 𝒬, (Sum.inl u : V ⊕ Fin Δ) ∈ t ∧ z ∈ t) ∧ ∃ t ∈ 𝒬, (Sum.inl v : V ⊕ Fin Δ) ∈ t ∧ z ∈ t) ⊆
        (univ.filter fun c : Fin Δ => TC 𝒬 u c ∧ TC 𝒬 v c).image Sum.inr := by
      intro z hz
      obtain ⟨hz1, ⟨t, ht, a1, a2⟩, ⟨t', ht', b1, b2⟩⟩ := Finset.mem_filter.mp hz
      rcases z with y | c
      · exact absurd (Finset.mem_filter.mp hz1).2.2.2.2 (by simp)
      · exact Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨t, ht, a1, a2⟩, ⟨t', ht', b1, b2⟩⟩, rfl⟩
    have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
    have hc' : ((((Cw (Sum.inl u) (Sum.inl v)).filter fun z =>
        (∃ t ∈ 𝒬, (Sum.inl u : V ⊕ Fin Δ) ∈ t ∧ z ∈ t) ∧ ∃ t ∈ 𝒬, (Sum.inl v : V ⊕ Fin Δ) ∈ t ∧ z ∈ t).card
        : ℕ) : ℝ) ≤ ((univ.filter fun c : Fin Δ => TC 𝒬 u c ∧ TC 𝒬 v c).card : ℕ) := by
      exact_mod_cast hc
    rw [T2.ncard_filter]
    have hm := mul_le_mul_of_nonneg_right hr hθ0
    nlinarith
  · -- coverage of a colour arc
    have hadj : G.Adj (Sum.inl v) (Sum.inr c) := hc
    have h1 := hwed _ _ hadj
    have hr := T10B.rich_D H P δ γ hγ hδ hPd hΔP hcol _ _ hadj
    have hsub : ((Cw (Sum.inl v) (Sum.inr c)).filter fun z =>
        (∃ t ∈ 𝒬, (Sum.inl v : V ⊕ Fin Δ) ∈ t ∧ z ∈ t) ∧ ∃ t ∈ 𝒬, (Sum.inr c : V ⊕ Fin Δ) ∈ t ∧ z ∈ t) ⊆
        (univ.filter fun u : V => TE 𝒬 v u ∧ TC 𝒬 u c).image Sum.inl := by
      intro z hz
      obtain ⟨hz1, ⟨t, ht, a1, a2⟩, ⟨t', ht', b1, b2⟩⟩ := Finset.mem_filter.mp hz
      rcases z with y | d
      · have hvy : H.Adj v y := (Finset.mem_filter.mp hz1).2.2.1
        exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨hvy.ne, t, ht, a1, a2⟩, ⟨t', ht', b2, b1⟩⟩, rfl⟩
      · exact absurd (Finset.mem_filter.mp hz1).2.2.2.1 (gp_rr H P)
    have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
    have hc' : ((((Cw (Sum.inl v) (Sum.inr c)).filter fun z =>
        (∃ t ∈ 𝒬, (Sum.inl v : V ⊕ Fin Δ) ∈ t ∧ z ∈ t) ∧ ∃ t ∈ 𝒬, (Sum.inr c : V ⊕ Fin Δ) ∈ t ∧ z ∈ t).card
        : ℕ) : ℝ) ≤ ((univ.filter fun u : V => TE 𝒬 v u ∧ TC 𝒬 u c).card : ℕ) := by
      exact_mod_cast hc
    rw [T2.ncard_filter]
    have hm := mul_le_mul_of_nonneg_right hr hθ0
    nlinarith
  · -- arcs
    have h4 := arcs_le_four H P hTri
    have hpE : p * Fintype.card G.edgeSet ≤ p * (3 / 2 * Fintype.card V * Δ) :=
      mul_le_mul_of_nonneg_left hEle hp.le
    linarith

end Gplus

end OverfullExplicit.Palette.ResH
