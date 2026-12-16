import OverfullExplicit.Palette.T9WinG

/-!
# T9GGraph: the window packing in graph form

* `geo_hat`: `Geo (𝒯.image (hat D)) 2` for a family of triangles (cliques) of a graph: a triangle
  `f ∌ e` meets the contributions to `A_e` in at most two edges (they are at one endpoint of `e`).
* `t9_windowG`: the graph form of `eq_G`, in the style of `T9Eq.t9_windowF`, with `w ≤ 2/m`.
-/

namespace OverfullExplicit.Palette.T9G

open Finset OverfullExplicit.Palette.T9 OverfullExplicit.Palette.T9Eq

section GraphG
variable {X : Type} [Fintype X] [DecidableEq X] {D : SimpleGraph X} [DecidableRel D.Adj]

omit [Fintype X] in
lemma no_four {t : Finset X} (h3 : t.card = 3) {a b c d : X} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (ha : a ∈ t) (hb : b ∈ t)
    (hc : c ∈ t) (hd : d ∈ t) : False := by
  have h4 : ({a, b, c, d} : Finset X).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]),
      Finset.card_insert_of_notMem (by simp [hcd])]
    simp
  have hs : ({a, b, c, d} : Finset X) ⊆ t := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have := Finset.card_le_card hs
  omega

/-- **G1.** For a family of triangles (3-cliques) of a graph, a triangle meets the edges that
share a triangle with `e` in at most two edges. -/
theorem geo_hat {𝒯 : Finset (Finset X)}
    (hT : ∀ t ∈ 𝒯, t.card = 3 ∧ ∀ x ∈ t, ∀ y ∈ t, x ≠ y → D.Adj x y) :
    Geo (𝒯.image (hat D)) 2 := by
  classical
  intro e F hF
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hF
  obtain ⟨h3, hcl⟩ := hT t ht
  have hcard := card_hat (D := D) h3 hcl
  -- an edge of `hat D t` that is not in the filtered set
  suffices hg0 : ∃ g0 ∈ hat D t, g0 ∉ (hat D t).filter
      (fun g => g ≠ e ∧ ∃ f' ∈ 𝒯.image (hat D), e ∈ f' ∧ g ∈ f') by
    obtain ⟨g0, hg0, hn⟩ := hg0
    have hsub : (hat D t).filter (fun g => g ≠ e ∧ ∃ f' ∈ 𝒯.image (hat D), e ∈ f' ∧ g ∈ f')
        ⊆ (hat D t).erase g0 := by
      intro g hg
      exact Finset.mem_erase.mpr ⟨fun h => hn (h ▸ hg), (Finset.mem_filter.mp hg).1⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hg0, hcard] at this
    exact this
  by_cases heF : e ∈ hat D t
  · exact ⟨e, heF, fun h => (Finset.mem_filter.mp h).2.1 rfl⟩
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ u v =>
  have huv : u ≠ v := D.ne_of_adj he
  have hnb : ¬ (u ∈ t ∧ v ∈ t) := fun h => heF ((mem_hat he).mpr h)
  -- two vertices of `t` different from `u` and `v`
  have hab : ∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ a ≠ u ∧ a ≠ v ∧ b ≠ u ∧ b ≠ v := by
    by_cases hu : u ∈ t
    · have hv : v ∉ t := fun hv => hnb ⟨hu, hv⟩
      have hc : 1 < (t.erase u).card := by
        have := Finset.pred_card_le_card_erase (s := t) (a := u); omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hc
      refine ⟨a, Finset.mem_of_mem_erase ha, b, Finset.mem_of_mem_erase hb, hab,
        Finset.ne_of_mem_erase ha, fun h => hv (h ▸ Finset.mem_of_mem_erase ha),
        Finset.ne_of_mem_erase hb, fun h => hv (h ▸ Finset.mem_of_mem_erase hb)⟩
    · by_cases hv : v ∈ t
      · have hc : 1 < (t.erase v).card := by
          have := Finset.pred_card_le_card_erase (s := t) (a := v); omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hc
        refine ⟨a, Finset.mem_of_mem_erase ha, b, Finset.mem_of_mem_erase hb, hab,
          fun h => hu (h ▸ Finset.mem_of_mem_erase ha), Finset.ne_of_mem_erase ha,
          fun h => hu (h ▸ Finset.mem_of_mem_erase hb), Finset.ne_of_mem_erase hb⟩
      · have hc : 1 < t.card := by omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hc
        exact ⟨a, ha, b, hb, hab, fun h => hu (h ▸ ha), fun h => hv (h ▸ ha),
          fun h => hu (h ▸ hb), fun h => hv (h ▸ hb)⟩
  obtain ⟨a, ha, b, hb, hne, hau, hav, hbu, hbv⟩ := hab
  have hadj : s(a, b) ∈ D.edgeSet := hcl a ha b hb hne
  refine ⟨⟨s(a, b), hadj⟩, (mem_hat hadj).mpr ⟨ha, hb⟩, fun hmem => ?_⟩
  obtain ⟨F', hF', he', hg'⟩ := (Finset.mem_filter.mp hmem).2.2
  obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp hF'
  have h1 := (mem_hat he).mp he'
  have h2 := (mem_hat hadj).mp hg'
  exact no_four (hT t' ht').1 huv (Ne.symm hau) (Ne.symm hbu) (Ne.symm hav) (Ne.symm hbv) hne
    h1.1 h1.2 h2.1 h2.2

/-- The abstract system of a graph triangle family (the construction of `t9_equalized_at`). -/
theorem sys_hat (m : ℕ) {𝒯 : Finset (Finset X)} {ω : Finset X → ℝ}
    (hm : 1 ≤ m) (hX : Fintype.card X ≤ 4 * m)
    (hT : ∀ t ∈ 𝒯, t.card = 3 ∧ ∀ x ∈ t, ∀ y ∈ t, x ≠ y → D.Adj x y)
    (hω : ∀ t ∈ 𝒯, 0 ≤ ω t ∧ ω t ≤ 8 / m)
    (hsum : ∀ x y, D.Adj x y → ∑ t ∈ 𝒯.filter (fun t => x ∈ t ∧ y ∈ t), ω t = 1) :
    Sys (𝒯.image (hat D)) (what D 𝒯 ω) (Nx D) (m : ℝ) := by
  have hinj : ∀ t ∈ 𝒯, ∀ t' ∈ 𝒯, hat D t = hat D t' → t = t' := by
    intro t ht t' ht' h
    refine Finset.eq_of_subset_of_card_le (hat_sub (hT t ht).1 (hT t ht).2 h.le) ?_
    rw [(hT t ht).1, (hT t' ht').1]
  have hwh : ∀ t ∈ 𝒯, what D 𝒯 ω (hat D t) = ω t := by
    intro t ht
    unfold what
    have : 𝒯.filter (fun t' => hat D t' = hat D t) = {t} := by
      ext t'
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩; exact hinj t' h1 t ht h2
      · rintro rfl; exact ⟨ht, rfl⟩
    rw [this, Finset.sum_singleton]
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hXr : (Fintype.card X : ℝ) ≤ 4 * m := by exact_mod_cast hX
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hXr, hm1⟩
  · intro F hF
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hF
    exact card_hat (hT t ht).1 (hT t ht).2
  · intro F hF F' hF' g h hgh hg hh hg' hh'
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hF
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp hF'
    obtain ⟨g, hge⟩ := g
    obtain ⟨h, hhe⟩ := h
    induction g using Sym2.ind with
    | _ p r =>
      induction h using Sym2.ind with
      | _ p' r' =>
        rw [mem_hat] at hg hh hg' hh'
        have hne : s(p, r) ≠ s(p', r') := fun hc => hgh (Subtype.ext hc)
        rw [two_edges (hT t ht).1 (hT t' ht').1 (D.ne_of_adj hge) (D.ne_of_adj hhe) hne
          hg.1 hg.2 hh.1 hh.2 hg'.1 hg'.2 hh'.1 hh'.2]
  · intro F hF
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hF
    rw [hwh t ht]; exact (hω t ht).1
  · intro F hF
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hF
    rw [hwh t ht]; exact (hω t ht).2
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ p r =>
      rw [Finset.filter_image, Finset.sum_image (fun t ht t' ht' h =>
        hinj t (Finset.mem_filter.mp ht).1 t' (Finset.mem_filter.mp ht').1 h)]
      rw [← hsum p r he]
      have : 𝒯.filter (fun t => (⟨s(p, r), he⟩ : D.edgeSet) ∈ hat D t)
          = 𝒯.filter (fun t => p ∈ t ∧ r ∈ t) := by
        ext t; simp only [Finset.mem_filter, mem_hat]
      rw [this]
      exact Finset.sum_congr rfl fun t ht => hwh t (Finset.mem_filter.mp ht).1
  · intro v F hF
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hF
    obtain ⟨h3, hcl⟩ := hT t ht
    have hc : 1 < (t.erase v).card := by
      have := Finset.pred_card_le_card_erase (s := t) (a := v)
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hc
    have hadj : s(a, b) ∈ D.edgeSet :=
      hcl a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab
    have he0 : (⟨s(a, b), hadj⟩ : D.edgeSet) ∈ hat D t :=
      (mem_hat hadj).mpr ⟨Finset.mem_of_mem_erase ha, Finset.mem_of_mem_erase hb⟩
    have hsub : hat D t ∩ Nx D v ⊆ (hat D t).erase ⟨s(a, b), hadj⟩ := by
      intro e he
      rw [Finset.mem_inter] at he
      refine Finset.mem_erase.mpr ⟨?_, he.1⟩
      rintro rfl
      rcases (mem_Nx hadj).mp he.2 with h | h
      · exact Finset.ne_of_mem_erase ha h.symm
      · exact Finset.ne_of_mem_erase hb h.symm
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem he0, card_hat h3 hcl] at this
    exact this
  · intro v
    have : ((Nx D v).card : ℝ) ≤ Fintype.card X := by exact_mod_cast card_Nx_le v
    linarith
  · have h1 : Fintype.card D.edgeSet = D.edgeFinset.card := by
      rw [SimpleGraph.edgeFinset, Set.toFinset_card]
    have h2 := D.card_edgeFinset_le_card_choose_two
    have h3 : (D.edgeFinset.card : ℝ) ≤ ((Fintype.card X).choose 2 : ℕ) := by
      exact_mod_cast h2
    rw [Nat.cast_choose_two] at h3
    rw [h1]
    have h0 : (0:ℝ) ≤ Fintype.card X := Nat.cast_nonneg _
    nlinarith

/-- The edges at `c` towards `Wn` (the window of the graph form). -/
noncomputable def winE (D : SimpleGraph X) [DecidableRel D.Adj] (c : X) (Wn : Finset X) :
    Finset D.edgeSet := (Nx D c).filter (fun e => oth D c e ∈ Wn)

theorem winE_card (c : X) (Wn : Finset X) : (winE D c Wn).card ≤ Wn.card := by
  refine Finset.card_le_card_of_injOn (oth D c) (fun e he => (Finset.mem_filter.mp he).2) ?_
  intro e1 h1 e2 h2 h
  have m1 : c ∈ e1.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
  have m2 : c ∈ e2.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
  apply Subtype.ext
  rw [← oth_spec m1, ← oth_spec m2, h]

/-- **Packing with windows, graph form** (G1).  A graph on `≤ 4m` vertices
(`m ≥ 2^80`) with a fractional triangle decomposition of weights `≤ 2/m` has an edge-disjoint
packing leaving at most `δG m = m a (26 + 10 Λ)` (`a = 7 √(ln m / m)`) uncovered edges at every
vertex and, for every window (a centre `c` and a set `Wn j` of `≤ Dw` vertices), at most
`WbG m Dw (#windows)` uncovered edges `cy`, `y ∈ Wn j`.  There is no restriction on the number of
windows and no lower bound on `Dw`; the windows may be arbitrary (e.g. allowed-restricted)
subsets of a star. -/
theorem t9_windowG (m : ℕ) (κw : Type) [Fintype κw] (ctr : κw → X) (Wn : κw → Finset X)
    (Dw : ℝ) (𝒯 : Finset (Finset X)) (ω : Finset X → ℝ)
    (hm : 2 ^ 80 ≤ m) (hX : Fintype.card X ≤ 4 * m) (hDw : 0 ≤ Dw)
    (hWn : ∀ j, ((Wn j).card : ℝ) ≤ Dw)
    (hT : ∀ t ∈ 𝒯, t.card = 3 ∧ ∀ x ∈ t, ∀ y ∈ t, x ≠ y → D.Adj x y)
    (hω : ∀ t ∈ 𝒯, 0 ≤ ω t ∧ ω t ≤ 2 / m)
    (hsum : ∀ x y, D.Adj x y → ∑ t ∈ 𝒯.filter (fun t => x ∈ t ∧ y ∈ t), ω t = 1) :
    ∃ 𝒮 ⊆ 𝒯, (∀ s ∈ 𝒮, ∀ s' ∈ 𝒮, s ≠ s' → (s ∩ s').card ≤ 1) ∧
    (∀ x, ({y | D.Adj x y ∧ ∀ s ∈ 𝒮, ¬ (x ∈ s ∧ y ∈ s)}.ncard : ℝ) ≤ δG (m : ℝ)) ∧
    ∀ j, ({y | y ∈ Wn j ∧ D.Adj (ctr j) y ∧ ∀ s ∈ 𝒮, ¬ (ctr j ∈ s ∧ y ∈ s)}.ncard : ℝ) ≤
      WbG (m : ℝ) Dw (Fintype.card κw) := by
  classical
  have hm1 : 1 ≤ m := le_trans Nat.one_le_two_pow hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hm' : (2 : ℝ) ^ 80 ≤ (m : ℝ) := by exact_mod_cast hm
  have hω8 : ∀ t ∈ 𝒯, 0 ≤ ω t ∧ ω t ≤ 8 / m := fun t ht =>
    ⟨(hω t ht).1, (hω t ht).2.trans (by gcongr; norm_num)⟩
  have hS := sys_hat m hm1 hX hT hω8 hsum
  have hinj : ∀ t ∈ 𝒯, ∀ t' ∈ 𝒯, hat D t = hat D t' → t = t' := by
    intro t ht t' ht' h
    refine Finset.eq_of_subset_of_card_le (hat_sub (hT t ht).1 (hT t ht).2 h.le) ?_
    rw [(hT t ht).1, (hT t' ht').1]
  have hwh : ∀ t ∈ 𝒯, what D 𝒯 ω (hat D t) = ω t := by
    intro t ht
    unfold what
    have : 𝒯.filter (fun t' => hat D t' = hat D t) = {t} := by
      ext t'
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩; exact hinj t' h1 t ht h2
      · rintro rfl; exact ⟨ht, rfl⟩
    rw [this, Finset.sum_singleton]
  have hW : WMax (𝒯.image (hat D)) (what D 𝒯 ω) (m : ℝ) 2 := by
    intro F hF
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hF
    rw [hwh t ht]; exact (hω t ht).2
  set Mw : κw → Finset D.edgeSet := fun j => winE D (ctr j) (Wn j) with hMwdef
  have hMw : ∀ j, ((Mw j).card : ℝ) ≤ Dw := fun j =>
    le_trans (by exact_mod_cast winE_card (D := D) (ctr j) (Wn j)) (hWn j)
  have hM2 : ∀ j, ∀ f ∈ 𝒯.image (hat D), (f ∩ Mw j).card ≤ 2 := by
    intro j f hf
    refine le_trans (Finset.card_le_card ?_) (hS.nv2 (ctr j) f hf)
    intro e he
    rw [Finset.mem_inter] at he ⊢
    exact ⟨he.1, (Finset.mem_filter.mp he.2).1⟩
  obtain ⟨P, hP1, hP2, hP3, hP4⟩ := eq_G (m : ℝ) hm' hS hW (geo_hat hT) Mw hM2 Dw hDw hMw
  refine ⟨𝒯.filter (fun t => hat D t ∈ P), Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · intro s hs s' hs' hne
    obtain ⟨hs1, hs2⟩ := Finset.mem_filter.mp hs
    obtain ⟨hs1', hs2'⟩ := Finset.mem_filter.mp hs'
    by_contra hcon
    push Not at hcon
    obtain ⟨p, hp, r, hr, hpr⟩ := Finset.one_lt_card.mp hcon
    rw [Finset.mem_inter] at hp hr
    have hadj : s(p, r) ∈ D.edgeSet := (hT s hs1).2 p hp.1 r hr.1 hpr
    have h1 := (mem_hat (t := s) hadj).mpr ⟨hp.1, hr.1⟩
    have h2 := (mem_hat (t := s') hadj).mpr ⟨hp.2, hr.2⟩
    have hd : ¬ Disjoint (hat D s) (hat D s') :=
      Finset.not_disjoint_iff.mpr ⟨_, h1, h2⟩
    have heq : hat D s = hat D s' := by
      by_contra hc
      exact hd (hP2 _ hs2 _ hs2' hc)
    exact hne (hinj s hs1 s' hs1' heq)
  · intro x
    have key : ∀ S' : Finset D.edgeSet,
        (∀ y, D.Adj x y → (∀ s ∈ 𝒯.filter (fun t => hat D t ∈ P), ¬ (x ∈ s ∧ y ∈ s)) →
          ∃ e ∈ S', oth D x e = y) →
        ({y | D.Adj x y ∧ ∀ s ∈ 𝒯.filter (fun t => hat D t ∈ P), ¬ (x ∈ s ∧ y ∈ s)}.ncard : ℝ)
          ≤ S'.card := by
      intro S' hS'
      have hfin : {y | D.Adj x y ∧ ∀ s ∈ 𝒯.filter (fun t => hat D t ∈ P), ¬ (x ∈ s ∧ y ∈ s)}
          ⊆ ↑(S'.image (oth D x)) := by
        intro y hy
        obtain ⟨e, he, rfl⟩ := hS' y hy.1 hy.2
        exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ he)
      have h1 := Set.ncard_le_ncard hfin (Finset.finite_toSet _)
      rw [Set.ncard_coe_finset] at h1
      exact_mod_cast h1.trans Finset.card_image_le
    refine (key _ ?_).trans (hP3 x)
    intro y hy hs
    refine ⟨⟨s(x, y), hy⟩, Finset.mem_filter.mpr ⟨(mem_Nx _).mpr (Or.inl rfl), ?_⟩, ?_⟩
    · intro F hF hmem
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (hP1 hF)
      exact hs t (Finset.mem_filter.mpr ⟨ht, hF⟩) ((mem_hat _).mp hmem)
    · have h1 : x ∈ (⟨s(x, y), hy⟩ : D.edgeSet).1 := Sym2.mem_mk_left x y
      have h2 := oth_spec (D := D) h1
      exact Sym2.congr_right.mp h2
  · intro j
    set c := ctr j with hc
    have hfin : {y | y ∈ Wn j ∧ D.Adj c y ∧ ∀ s ∈ 𝒯.filter (fun t => hat D t ∈ P), ¬ (c ∈ s ∧ y ∈ s)}
        ⊆ ↑(((Mw j).filter (fun e => ∀ F ∈ P, e ∉ F)).image (oth D c)) := by
      intro y hy
      obtain ⟨hyW, hy, hs⟩ := hy
      have h1 : c ∈ (⟨s(c, y), hy⟩ : D.edgeSet).1 := Sym2.mem_mk_left c y
      have hoth : oth D c ⟨s(c, y), hy⟩ = y := Sym2.congr_right.mp (oth_spec (D := D) h1)
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨s(c, y), hy⟩, ?_, hoth⟩)
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(mem_Nx _).mpr (Or.inl rfl), ?_⟩, ?_⟩
      · rw [hoth]; exact hyW
      · intro F hF hmem
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (hP1 hF)
        exact hs t (Finset.mem_filter.mpr ⟨ht, hF⟩) ((mem_hat _).mp hmem)
    have h1 := Set.ncard_le_ncard hfin (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at h1
    have h2 := h1.trans Finset.card_image_le
    have h3 : ({y | y ∈ Wn j ∧ D.Adj c y ∧ ∀ s ∈ 𝒯.filter (fun t => hat D t ∈ P), ¬ (c ∈ s ∧ y ∈ s)}.ncard : ℝ)
        ≤ (((Mw j).filter (fun e => ∀ F ∈ P, e ∉ F)).card : ℝ) := by exact_mod_cast h2
    exact h3.trans (hP4 j)

end GraphG

end OverfullExplicit.Palette.T9G
