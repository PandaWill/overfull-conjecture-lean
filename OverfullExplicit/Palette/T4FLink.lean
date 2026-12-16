import OverfullExplicit.Palette.PermCount
import OverfullExplicit.Palette.HallGadget
import OverfullExplicit.Palette.T4

/-!
# Flow absorber, part F5: the link gadgets

The 12/12/12 Hall gadget for a link with `M ≥ 12` names per direction.
Slots on each side are `Fin M ⊕ Fin M` (`inl` terminals = names, `inr` permanents).  Three
blocks of twelve permutations of `Fin M` give the digons
* `ρ`: true terminal `ρ_j x` — false permanent `x`;
* `τ`: true permanent `a` — false terminal `τ_j a`;
* `κ`: true permanent `a` — false permanent `κ_j a`;
so `36M` digons, every terminal in `≤ 12` digons and every permanent in `≤ 24` (`μ = 24` with
the one triangle through a terminal: `12 + 1 ≤ 24`).

`exists_hall12` (for every `M ≥ 12`): there are permutations for which every permanent set `X`
on either side has `≥ 2|X|` terminal neighbours or `≥ M + |X|` neighbours, hence
(`HallGadget.exists_pm_delete`) the gadget has a perfect matching after deleting any equal
numbers of terminals on the two sides.

**Counting.**  Per side the bad tuples are covered by
* E1 (`10|X| ≤ 3M`): `X` maps into a fixed `(2t−1)`-set `Y` under all 12 permutations,
  fraction `≤ C(M,t) C(M,2t−1) ((2t−1)/M)^{12t} ≤ (1/16)(0.61)^t`;
* E2 (`10|X| > 3M`, `u = M − |X|`): sets `Z₁, Z₂` with `|Z₁| + |Z₂| = u + 1` avoided by all
  images, fraction `≤ C(M,u) C(2M,u+1) (u/M)^{12(u+1)} ≤ 0.108 (0.418)^u` (Vandermonde).
The two sides together give a bad fraction `≤ 2 · 0.346 < 1`.  The bases are
`e³2¹²(.3)⁹/4 ≈ .405` and `2e²(.7)¹⁰ ≈ .418`, with `C(n,k) ≤ (en/k)^k`.
-/

namespace OverfullExplicit.Palette.T4FLink

open Finset PermCount HallGadget

/-! ## Per-link `Bal` ⇒ cover: a triangle system with slot gadgets gives `Circ.GoodMu μ`

`GSys T` attaches gadget slots to a triangle system `T`: every auxiliary arc name `u` is a slot
`name u` (same ends), and `Dg` is a set of digons (pairs of opposite slots).  The resulting
`CircG` has the triangles of `T` and the digons as members (`GSys.build`).  If every balanced
selection leaves its unused slots perfectly matched by digons (`hPM`, proved link by link with
`HallGadget`), then the family covers every balanced `J` (`GSys.cover`), and with the digon
degrees bounded by `μ − [slot is a name]` the transfer gives `Circ.GoodMu μ`
(`goodMu_of_gsys`). -/

namespace Build

open T8 T8.T4A
open scoped Classical

noncomputable section

variable {X W : Type} [Fintype X] [Fintype W] {D : X → X → Prop}

/-- `CircG.Struct` with the arc multiplicity bound `μ` -/
structure StructMu (c : CircG X W D) (μ : ℕ) : Prop where
  mult : ∀ a, #(univ.filter fun f => a ∈ c.mem f) ≤ μ
  uniq : ∀ p : DA D, ∃! f, Sum.inl p ∈ c.mem f
  tri3 : ∀ f (p : DA D), Sum.inl p ∈ c.mem f → ∃ w : W, #(c.mem f) = 3 ∧
      c.verts f = {Sum.inl p.1.1, Sum.inl p.1.2, Sum.inr w}
  one : ∀ f, (∀ a ∈ c.mem f, ∃ r, a = Sum.inr r) →
      #((c.verts f).filter fun x => ∃ y, x = Sum.inl y) ≤ 1
  cyc : ∀ f, IsCyc c.src c.tgt (c.mem f)
  vcard : ∀ f, #(c.verts f) = #(c.mem f)
  xend : ∀ (a : c.A) (x : X), (c.asrc a = Sum.inl x ∨ c.atgt a = Sum.inl x) →
    ∃ p : DA D, p.1.1 = x ∨ p.1.2 = x

open T4T in
/-- `T4T.circG_to_circ` with multiplicity `μ` -/
theorem circG_to_circMu (c : CircG X W D) (μ : ℕ) (hS : StructMu c μ)
    (hcov : ∀ J : Finset (DA D), (∀ x, #(J.filter fun p => p.1.1 = x) = #(J.filter fun p => p.1.2 = x)) →
      ∃ G : Finset c.Fm, ∀ a : DA D ⊕ c.A, #(G.filter fun f => a ∈ c.mem f) =
        (if (∃ r, a = Sum.inr r) ∨ (∃ p ∈ J, a = Sum.inl p) then 1 else 0))
    (m : ℕ) (β C : ℝ)
    (hdeg : ∀ x : X ⊕ W, (#(univ.filter fun a : DA D ⊕ c.A => c.src a = x) +
      #(univ.filter fun a : DA D ⊕ c.A => c.tgt a = x) : ℝ) ≤ C * (m : ℝ) ^ (1 - β / 4))
    (hW : (Fintype.card W : ℝ) ≤ C * (m : ℝ) ^ (1 - β / 4)) :
    (toCirc c).GoodMu μ m β C := by
  have hmem : ∀ (f : Fin (Fintype.card c.Fm)) (a' : DA D ⊕ Fin (Fintype.card c.A)),
      a' ∈ (toCirc c).mem f ↔ (phi c).symm a' ∈ c.mem ((eF c).symm f) := by
    intro f a'
    rw [mem_toCirc, Finset.mem_map_equiv]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a'
    have := hS.mult ((phi c).symm a')
    calc _ = #(univ.filter fun f : Fin (Fintype.card c.Fm) => (phi c).symm a' ∈ c.mem ((eF c).symm f)) := by
          congr 1; ext f; simp [hmem]
      _ = #(univ.filter fun f : c.Fm => (phi c).symm a' ∈ c.mem f) := by
          convert card_filter_equiv (eF c) (fun f => (phi c).symm a' ∈ c.mem f)
      _ ≤ μ := this
  · intro p
    obtain ⟨f, hf, hu⟩ := hS.uniq p
    refine ⟨(eF c) f, ?_, ?_⟩
    · show Sum.inl p ∈ (toCirc c).mem ((eF c) f)
      rw [hmem]; simpa [phi] using hf
    · intro f' hf'
      rw [hmem] at hf'
      have := hu ((eF c).symm f') (by simpa [phi] using hf')
      rw [← this]; simp
  · intro f' p hf'
    rw [hmem] at hf'
    obtain ⟨w, hc, hv⟩ := hS.tri3 ((eF c).symm f') p (by simpa [phi] using hf')
    refine ⟨(eW : W ≃ Fin (Fintype.card W)) w, ?_, ?_⟩
    · rw [mem_toCirc, Finset.card_map]; exact hc
    · rw [verts_toCirc, hv]
      simp [psi]
  · intro f' hf
    have hall : ∀ a ∈ c.mem ((eF c).symm f'), ∃ r, a = Sum.inr r := by
      intro a ha
      have := hf (phi c a) (by rw [hmem]; simpa using ha)
      exact (phi_inl c a).mp this
    have h1 := hS.one ((eF c).symm f') hall
    rw [verts_toCirc, Finset.filter_map, Finset.card_map]
    refine le_trans (le_of_eq ?_) h1
    congr 1
    ext x
    simp only [Finset.mem_filter, Function.comp, Equiv.coe_toEmbedding]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨y, hy⟩
      cases x with
      | inl x => exact ⟨x, rfl⟩
      | inr x => simp [psi] at hy
    · rintro ⟨y, rfl⟩
      exact ⟨y, by simp [psi]⟩
  · intro f'
    have h := hS.cyc ((eF c).symm f')
    rw [mem_toCirc]
    rcases h with ⟨a, b, c₀, hab, hbc, hac, hS', h1, h2, h3⟩ | ⟨a, b, hab, hS', h1, h2⟩
    · left
      refine ⟨phi c a, phi c b, phi c c₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact fun h => hab ((phi c).injective h)
      · exact fun h => hbc ((phi c).injective h)
      · exact fun h => hac ((phi c).injective h)
      · rw [hS']; ext y; simp [Finset.mem_insert]
      · rw [tgt_phi, src_phi, h1]
      · rw [tgt_phi, src_phi, h2]
      · rw [tgt_phi, src_phi, h3]
    · right
      refine ⟨phi c a, phi c b, ?_, ?_, ?_, ?_⟩
      · exact fun h => hab ((phi c).injective h)
      · rw [hS']; ext y; simp [Finset.mem_insert]
      · rw [tgt_phi, src_phi, h1]
      · rw [tgt_phi, src_phi, h2]
  · intro J hJ
    obtain ⟨G, hG⟩ := hcov J hJ
    refine ⟨G.map (eF c).toEmbedding, fun a' => ?_⟩
    have e1 : #((G.map (eF c).toEmbedding).filter fun f' => a' ∈ (toCirc c).mem f') =
        #(G.filter fun f => (phi c).symm a' ∈ c.mem f) := by
      rw [Finset.filter_map, Finset.card_map]
      congr 1
      apply Finset.filter_congr
      intro f _
      simp [hmem]
    rw [e1, hG]
    have e2 : (∃ r, a' = Sum.inr r) ↔ (∃ r, (phi c).symm a' = Sum.inr r) := by
      rw [← phi_inl c ((phi c).symm a')]; simp
    have e3 : (∃ p ∈ J, a' = Sum.inl p) ↔ (∃ p ∈ J, (phi c).symm a' = Sum.inl p) := by
      constructor
      · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, by simp [phi]⟩
      · rintro ⟨p, hp, h⟩; exact ⟨p, hp, by have := congrArg (phi c) h; simpa [phi] using this⟩
    simp only [e2, e3]
  · intro x'
    have := hdeg ((psi X W).symm x')
    have e1 : #(univ.filter fun a' : DA D ⊕ Fin (Fintype.card c.A) => (toCirc c).src a' = x') =
        #(univ.filter fun a : DA D ⊕ c.A => c.src a = (psi X W).symm x') := by
      apply Finset.card_equiv (phi c).symm
      intro a'
      simp only [mem_filter, mem_univ, true_and]
      rw [← (phi c).apply_symm_apply a', src_phi]
      simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
      exact (Equiv.eq_symm_apply _).symm
    have e2 : #(univ.filter fun a' : DA D ⊕ Fin (Fintype.card c.A) => (toCirc c).tgt a' = x') =
        #(univ.filter fun a : DA D ⊕ c.A => c.tgt a = (psi X W).symm x') := by
      apply Finset.card_equiv (phi c).symm
      intro a'
      simp only [mem_filter, mem_univ, true_and]
      rw [← (phi c).apply_symm_apply a', tgt_phi]
      simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
      exact (Equiv.eq_symm_apply _).symm
    rw [e1, e2]; exact this
  · exact hW
  · intro f'
    rw [verts_toCirc, Finset.card_map, mem_toCirc, Finset.card_map]
    exact hS.vcard _
  · intro r x h
    apply hS.xend ((eA c).symm r) x
    rcases h with h | h
    · left; exact (psi_eq_inl _ x).mp h
    · right; exact (psi_eq_inl _ x).mp h

/-- gadget slots attached to a triangle system `T` -/
structure GSys (T : TSys X W D) where
  S : Type
  [fS : Fintype S]
  ss : S → X ⊕ W
  st : S → X ⊕ W
  name : T.U → S
  name_inj : Function.Injective name
  ss_name : ∀ u, ss (name u) = T.us u
  st_name : ∀ u, st (name u) = T.ut u
  Dg : Finset (S × S)
  dg : ∀ d ∈ Dg, st d.1 = ss d.2 ∧ st d.2 = ss d.1
  ne : ∀ s, ss s ≠ st s
  noXX : ∀ s, ¬ ((∃ x, ss s = Sum.inl x) ∧ (∃ y, st s = Sum.inl y))
  xend : ∀ s (x : X), (ss s = Sum.inl x ∨ st s = Sum.inl x) → ∃ p : DA D, p.1.1 = x ∨ p.1.2 = x

attribute [instance] GSys.fS

namespace GSys

variable {T : TSys X W D} (G : GSys T)

def ref : DA D ⊕ T.U → DA D ⊕ G.S
  | .inl p => .inl p
  | .inr u => .inr (G.name u)

def memTri (τ : T.Tri) : Finset (DA D ⊕ G.S) := univ.image fun j => G.ref (T.tri τ j)

def memDig (d : {d // d ∈ G.Dg}) : Finset (DA D ⊕ G.S) := {Sum.inr d.1.1, Sum.inr d.1.2}

/-- the output family: the triangles of `T` and the digons of `G` -/
@[reducible] def build : CircG X W D where
  A := G.S
  Fm := T.Tri ⊕ {d // d ∈ G.Dg}
  asrc := G.ss
  atgt := G.st
  mem := fun f => match f with
    | .inl τ => G.memTri τ
    | .inr d => G.memDig d

variable {G}

omit [Fintype X] [Fintype W] in
lemma ref_inj : Function.Injective G.ref := by
  intro r r' h
  cases r <;> cases r' <;> simp [ref] at h
  · exact congrArg _ h
  · exact congrArg _ (G.name_inj h)

omit [Fintype X] [Fintype W] in
lemma src_ref (r : DA D ⊕ T.U) : G.build.src (G.ref r) = T.rs r := by
  cases r with
  | inl p => rfl
  | inr u => exact G.ss_name u

omit [Fintype X] [Fintype W] in
lemma tgt_ref (r : DA D ⊕ T.U) : G.build.tgt (G.ref r) = T.rt r := by
  cases r with
  | inl p => rfl
  | inr u => exact G.st_name u

omit [Fintype X] [Fintype W] in
lemma ref_eq_inl {r : DA D ⊕ T.U} {p : DA D} (h : G.ref r = .inl p) : r = .inl p := by
  cases r with
  | inl q => simpa [ref] using h
  | inr u => simp [ref] at h

omit [Fintype X] [Fintype W] in
lemma memT_eq (τ : T.Tri) (j : Fin 3) : G.memTri τ =
    {G.ref (T.tri τ j), G.ref (T.tri τ (j+1)), G.ref (T.tri τ (j+1+1))} := by
  rw [memTri, TSys.fin3_univ j]
  ext a
  simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
    exists_eq_left]
  tauto

omit [Fintype X] [Fintype W] in
lemma dig_ne (d : {d // d ∈ G.Dg}) : d.1.1 ≠ d.1.2 := by
  intro h
  have := (G.dg _ d.2).1
  rw [h] at this
  exact G.ne _ this.symm

omit [Fintype X] [Fintype W] in
lemma mult_tri (hT : T.Valid) (a : DA D ⊕ G.S) :
    #(univ.filter fun τ : T.Tri => a ∈ G.memTri τ) ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro τ hτ τ' hτ'
  simp only [mem_filter, mem_univ, true_and, memTri, mem_image] at hτ hτ'
  obtain ⟨j, hj⟩ := hτ
  obtain ⟨j', hj'⟩ := hτ'
  exact (hT.inj _ _ _ _ (ref_inj (hj.trans hj'.symm))).1

omit [Fintype X] [Fintype W] in
/-- the slot multiplicity: the triangle through a name and the digons -/
lemma mult_slot (hT : T.Valid) (s : G.S) :
    #(univ.filter fun f : G.build.Fm => Sum.inr s ∈ G.build.mem f) ≤
      (if ∃ u, G.name u = s then 1 else 0) + #(G.Dg.filter fun d => d.1 = s ∨ d.2 = s) := by
  have e : #(univ.filter fun f : G.build.Fm => Sum.inr s ∈ G.build.mem f) =
      #(univ.filter fun τ : T.Tri => Sum.inr s ∈ G.memTri τ) +
      #(univ.filter fun d : {d // d ∈ G.Dg} => Sum.inr s ∈ G.memDig d) := by
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Fintype.sum_sum_type]
  rw [e]
  refine Nat.add_le_add ?_ (le_of_eq ?_)
  · split_ifs with h
    · exact mult_tri hT _
    · refine Nat.le_zero.mpr ?_
      rw [card_eq_zero, filter_eq_empty_iff]
      intro τ _ hτ
      simp only [memTri, mem_image, mem_univ, true_and] at hτ
      obtain ⟨j, hj⟩ := hτ
      cases hr : T.tri τ j with
      | inl p => rw [hr] at hj; simp [ref] at hj
      | inr u => rw [hr] at hj; simp only [ref, Sum.inr.injEq] at hj; exact h ⟨u, hj⟩
  · rw [← Finset.card_map (Function.Embedding.subtype _)]
    congr 1
    ext d
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype, memDig,
      mem_insert, mem_singleton, Sum.inr.injEq]
    constructor
    · rintro ⟨d', h, rfl⟩; exact ⟨d'.2, by tauto⟩
    · rintro ⟨hd, h⟩; exact ⟨⟨d, hd⟩, by tauto, rfl⟩

omit [Fintype X] [Fintype W] in
lemma mult_arc (hT : T.Valid) (p : DA D) :
    #(univ.filter fun f : G.build.Fm => Sum.inl p ∈ G.build.mem f) ≤ 1 := by
  have e : #(univ.filter fun f : G.build.Fm => Sum.inl p ∈ G.build.mem f) =
      #(univ.filter fun τ : T.Tri => Sum.inl p ∈ G.memTri τ) +
      #(univ.filter fun d : {d // d ∈ G.Dg} => (Sum.inl p : DA D ⊕ G.S) ∈ G.memDig d) := by
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Fintype.sum_sum_type]
  rw [e]
  have h0 : #(univ.filter fun d : {d // d ∈ G.Dg} => (Sum.inl p : DA D ⊕ G.S) ∈ G.memDig d) = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]; intro d _ hd; simp [memDig] at hd
  rw [h0, add_zero]; exact mult_tri hT _

omit [Fintype X] [Fintype W] in
lemma struct_uniq (hT : T.Valid) (p : DA D) : ∃! f : G.build.Fm, Sum.inl p ∈ G.build.mem f := by
  obtain ⟨τ, j, hj⟩ := hT.surjE p
  refine ⟨Sum.inl τ, ?_, ?_⟩
  · show Sum.inl p ∈ G.memTri τ
    simp only [memTri, mem_image, mem_univ, true_and]
    exact ⟨j, by simp [ref, hj]⟩
  · intro f hf
    rcases f with τ' | d
    · have hf' : Sum.inl p ∈ G.memTri τ' := hf
      simp only [memTri, mem_image, mem_univ, true_and] at hf'
      obtain ⟨j', hj'⟩ := hf'
      have := ref_eq_inl hj'
      exact congrArg Sum.inl (hT.inj _ _ _ _ (this.trans hj.symm)).1
    · have hf' : Sum.inl p ∈ G.memDig d := hf
      simp [memDig] at hf'

omit [Fintype X] [Fintype W] in
lemma struct_tri3 (hT : T.Valid) (f : G.build.Fm) (p : DA D) (hf : Sum.inl p ∈ G.build.mem f) :
    ∃ w : W, #(G.build.mem f) = 3 ∧ G.build.verts f = {Sum.inl p.1.1, Sum.inl p.1.2, Sum.inr w} := by
  rcases f with τ | d
  · have hf' : Sum.inl p ∈ G.memTri τ := hf
    simp only [memTri, mem_image, mem_univ, true_and] at hf'
    obtain ⟨j, hj⟩ := hf'
    have hj' := ref_eq_inl hj
    obtain ⟨w, hw⟩ := hT.third τ j p hj'
    refine ⟨w, ?_, ?_⟩
    · show #(G.memTri τ) = 3
      rw [memTri, Finset.card_image_of_injective]
      · simp
      · intro j1 j2 h
        exact (hT.inj _ _ _ _ (ref_inj h)).2
    · have hs0 : T.rs (T.tri τ j) = Sum.inl p.1.1 := by rw [hj']; rfl
      have ht0 : T.rt (T.tri τ j) = Sum.inl p.1.2 := by rw [hj']; rfl
      have hs1 : T.rs (T.tri τ (j+1)) = Sum.inl p.1.2 := by rw [← hT.cyc, ht0]
      have hs2 : T.rs (T.tri τ (j+1+1)) = Sum.inr w := by rw [← hT.cyc, hw]
      have ht2 : T.rt (T.tri τ (j+1+1)) = Sum.inl p.1.1 := by
        rw [hT.cyc, TSys.fin3_add3, hs0]
      unfold CircG.verts
      show (G.memTri τ).image G.build.src ∪ (G.memTri τ).image G.build.tgt = _
      rw [memT_eq τ j]
      simp only [Finset.image_insert, Finset.image_singleton, src_ref, tgt_ref, hs0, ht0, hs1, hw,
        hs2, ht2]
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
  · have hf' : Sum.inl p ∈ G.memDig d := hf
    simp [memDig] at hf'

omit [Fintype X] [Fintype W] in
lemma verts_tri (hT : T.Valid) (τ : T.Tri) (x : X ⊕ W) (hx : x ∈ G.build.verts (Sum.inl τ)) :
    ∃ a : Fin 3, T.rs (T.tri τ a) = x := by
  unfold CircG.verts at hx
  change x ∈ (G.memTri τ).image G.build.src ∪ (G.memTri τ).image G.build.tgt at hx
  simp only [memTri, Finset.mem_union, Finset.mem_image, mem_univ, true_and] at hx
  rcases hx with ⟨r, ⟨j, rfl⟩, rfl⟩ | ⟨r, ⟨j, rfl⟩, rfl⟩
  · exact ⟨j, (src_ref _).symm⟩
  · exact ⟨j + 1, by rw [tgt_ref, hT.cyc]⟩

omit [Fintype X] [Fintype W] in
lemma verts_dig (d : {d // d ∈ G.Dg}) : G.build.verts (Sum.inr d) = {G.ss d.1.1, G.st d.1.1} := by
  have h := G.dg _ d.2
  unfold CircG.verts
  change (G.memDig d).image G.build.src ∪ (G.memDig d).image G.build.tgt = _
  simp only [memDig, image_insert, image_singleton, CircG.src, CircG.tgt, h.1, h.2]
  ext y; simp only [mem_union, mem_insert, mem_singleton]; tauto

omit [Fintype W] in
lemma struct_one (hT : T.Valid) (f : G.build.Fm) (hf : ∀ a ∈ G.build.mem f, ∃ r, a = Sum.inr r) :
    #((G.build.verts f).filter fun x => ∃ y, x = Sum.inl y) ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  simp only [mem_filter] at hx hy
  obtain ⟨hxv, x', rfl⟩ := hx
  obtain ⟨hyv, y', rfl⟩ := hy
  rcases f with τ | d
  · obtain ⟨a, ha⟩ := verts_tri hT τ _ hxv
    obtain ⟨b, hb⟩ := verts_tri hT τ _ hyv
    have hu : ∀ c : Fin 3, ∃ u, T.tri τ c = Sum.inr u := by
      intro c
      have hm : G.ref (T.tri τ c) ∈ G.build.mem (Sum.inl τ) := by
        show _ ∈ G.memTri τ
        simp only [memTri, mem_image, mem_univ, true_and]
        exact ⟨c, rfl⟩
      obtain ⟨r, hr⟩ := hf _ hm
      cases h : T.tri τ c with
      | inl p => rw [h] at hr; simp [ref] at hr
      | inr u => exact ⟨u, rfl⟩
    by_cases hab : a = b
    · subst hab; exact ha.symm.trans hb
    · exfalso
      rcases TSys.fin3_adj a b hab with h | h
      · obtain ⟨u, hua⟩ := hu a
        have h1 := hT.cyc τ a
        rw [← h, hua] at h1
        rw [hua] at ha
        rw [hb] at h1
        apply hT.noXX u
        exact ⟨⟨x', ha⟩, ⟨y', h1⟩⟩
      · obtain ⟨u, hub⟩ := hu b
        have h1 := hT.cyc τ b
        rw [← h, hub] at h1
        rw [hub] at hb
        rw [ha] at h1
        apply hT.noXX u
        exact ⟨⟨y', hb⟩, ⟨x', h1⟩⟩
  · rw [verts_dig] at hxv hyv
    have hn := G.noXX d.1.1
    simp only [mem_insert, mem_singleton] at hxv hyv
    rcases hxv with hx' | hx' <;> rcases hyv with hy' | hy'
    · rw [hx', hy']
    · exact absurd ⟨⟨x', hx'.symm⟩, ⟨y', hy'.symm⟩⟩ hn
    · exact absurd ⟨⟨y', hy'.symm⟩, ⟨x', hx'.symm⟩⟩ hn
    · rw [hx', hy']

omit [Fintype X] [Fintype W] in
lemma struct_cyc (hT : T.Valid) (f : G.build.Fm) : IsCyc G.build.src G.build.tgt (G.build.mem f) := by
  rcases f with τ | d
  · left
    have c0 : T.rt (T.tri τ 0) = T.rs (T.tri τ 1) := hT.cyc τ 0
    have c1 : T.rt (T.tri τ 1) = T.rs (T.tri τ 2) := hT.cyc τ 1
    have c2 : T.rt (T.tri τ 2) = T.rs (T.tri τ 0) := hT.cyc τ 2
    have hne : ∀ i j : Fin 3, i ≠ j → G.ref (T.tri τ i) ≠ G.ref (T.tri τ j) := by
      intro i j hij h
      exact hij (hT.inj _ _ _ _ (ref_inj h)).2
    refine ⟨G.ref (T.tri τ 0), G.ref (T.tri τ 1), G.ref (T.tri τ 2), hne _ _ (by decide),
      hne _ _ (by decide), hne _ _ (by decide), ?_, ?_, ?_, ?_⟩
    · ext x
      change x ∈ G.memTri τ ↔ _
      rw [memT_eq τ 0]
      simp only [mem_insert, mem_singleton]
      rfl
    · rw [tgt_ref, src_ref]; exact c0
    · rw [tgt_ref, src_ref]; exact c1
    · rw [tgt_ref, src_ref]; exact c2
  · right
    have h := G.dg _ d.2
    refine ⟨Sum.inr d.1.1, Sum.inr d.1.2, by simpa using dig_ne d, ?_, ?_, ?_⟩
    · ext x
      change x ∈ G.memDig d ↔ _
      simp only [memDig, mem_insert, mem_singleton]
    · exact h.1
    · exact h.2

omit [Fintype X] [Fintype W] in
lemma rs_ne_rt (hT : T.Valid) (r : DA D ⊕ T.U) : T.rs r ≠ T.rt r := by
  cases r with
  | inl p => intro h; exact hT.neE p (by simpa [TSys.rs, TSys.rt] using h)
  | inr u => exact hT.ne u

omit [Fintype X] [Fintype W] in
lemma struct_vcard (hT : T.Valid) (f : G.build.Fm) : #(G.build.verts f) = #(G.build.mem f) := by
  rcases f with τ | d
  · have hv : G.build.verts (Sum.inl τ) = univ.image (fun a : Fin 3 => T.rs (T.tri τ a)) := by
      ext x
      constructor
      · intro hx
        obtain ⟨a, ha⟩ := verts_tri hT τ x hx
        exact mem_image.mpr ⟨a, mem_univ _, ha⟩
      · intro hx
        obtain ⟨a, _, rfl⟩ := mem_image.mp hx
        unfold CircG.verts
        change _ ∈ (G.memTri τ).image G.build.src ∪ (G.memTri τ).image G.build.tgt
        simp only [memTri, Finset.mem_union, Finset.mem_image, mem_univ, true_and]
        left
        exact ⟨G.ref (T.tri τ a), ⟨a, rfl⟩, src_ref _⟩
    rw [hv]
    have h1 : #(G.build.mem (Sum.inl τ)) = 3 := by
      show #(G.memTri τ) = 3
      rw [memTri, Finset.card_image_of_injective]
      · simp
      · intro j1 j2 h
        exact (hT.inj _ _ _ _ (ref_inj h)).2
    rw [h1, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      by_contra hne
      rcases TSys.fin3_adj a b hne with h | h
      · have hab' : T.rs (T.tri τ a) = T.rs (T.tri τ b) := hab
        apply rs_ne_rt hT (T.tri τ a)
        rw [hT.cyc, ← h]; exact hab'
      · have hab' : T.rs (T.tri τ a) = T.rs (T.tri τ b) := hab
        apply rs_ne_rt hT (T.tri τ b)
        rw [hT.cyc, ← h]; exact hab'.symm
  · rw [verts_dig, Finset.card_pair (G.ne _)]
    show _ = #(G.memDig d)
    rw [memDig, Finset.card_pair (by simpa using dig_ne d)]

omit [Fintype W] in
/-- the slot structure with multiplicity `μ` -/
theorem build_structMu (hT : T.Valid) (μ : ℕ) (hμ : 1 ≤ μ)
    (hmult : ∀ s : G.S, (if ∃ u, G.name u = s then 1 else 0) +
      #(G.Dg.filter fun d => d.1 = s ∨ d.2 = s) ≤ μ) : StructMu G.build μ where
  mult := fun a => by
    rcases a with p | s
    · exact (mult_arc hT p).trans hμ
    · exact (mult_slot hT s).trans (hmult s)
  uniq := fun p => struct_uniq hT p
  tri3 := fun f p hf => struct_tri3 hT f p hf
  one := fun f hf => struct_one hT f hf
  cyc := fun f => struct_cyc hT f
  vcard := fun f => struct_vcard hT f
  xend := fun a x h => G.xend a x h

omit [Fintype W] in
/-- **per-link `Bal` ⇒ cover**: a selection whose unused slots are matched by digons yields
a subfamily covering every slot once and exactly the D-arcs of the selection -/
theorem cover (hT : T.Valid) (Sel : Finset T.Tri) (Mt : Finset (G.S × G.S)) (hM : Mt ⊆ G.Dg)
    (hPM : ∀ s, #(Mt.filter fun d => d.1 = s ∨ d.2 = s) =
      if ∃ u, G.name u = s ∧ T.usel Sel u then 0 else 1) :
    ∃ F : Finset G.build.Fm, ∀ a : DA D ⊕ G.S,
      #(F.filter fun f => a ∈ G.build.mem f) =
      (if (∃ r, a = Sum.inr r) ∨ (∃ p, (∃ τ ∈ Sel, ∃ j, T.tri τ j = .inl p) ∧ a = Sum.inl p)
        then 1 else 0) := by
  let Md : Finset {d // d ∈ G.Dg} := G.Dg.attach.filter fun d => d.1 ∈ Mt
  refine ⟨Sel.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ Md.map ⟨Sum.inr, Sum.inr_injective⟩, fun a => ?_⟩
  have hsplit : #((Sel.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ Md.map ⟨Sum.inr, Sum.inr_injective⟩).filter
      fun f => a ∈ G.build.mem f) =
      #(Sel.filter fun τ => a ∈ G.memTri τ) + #(Md.filter fun d => a ∈ G.memDig d) := by
    rw [Finset.filter_union, Finset.card_union_of_disjoint, Finset.filter_map, Finset.filter_map,
      Finset.card_map, Finset.card_map]
    · rfl
    · rw [Finset.disjoint_left]
      intro f hf1 hf2
      simp only [mem_filter, mem_map, Function.Embedding.coeFn_mk] at hf1 hf2
      obtain ⟨⟨τ, _, rfl⟩, _⟩ := hf1
      obtain ⟨⟨d, _, hd⟩, _⟩ := hf2
      exact absurd hd (by simp)
  rw [hsplit]
  -- triangles of `Sel` through `a`
  have htri : #(Sel.filter fun τ => a ∈ G.memTri τ) =
      if ∃ τ ∈ Sel, ∃ j, G.ref (T.tri τ j) = a then 1 else 0 := by
    have hle : #(Sel.filter fun τ => a ∈ G.memTri τ) ≤ 1 :=
      (card_le_card (filter_subset_filter _ (subset_univ Sel))).trans (mult_tri hT a)
    split_ifs with h
    · obtain ⟨τ, hτ, j, hj⟩ := h
      have : 0 < #(Sel.filter fun τ => a ∈ G.memTri τ) :=
        card_pos.mpr ⟨τ, mem_filter.mpr ⟨hτ, by
          simp only [memTri, mem_image, mem_univ, true_and]
          exact ⟨j, hj⟩⟩⟩
      omega
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro τ hτ ha
      simp only [memTri, mem_image, mem_univ, true_and] at ha
      obtain ⟨j, hj⟩ := ha
      exact h ⟨τ, hτ, j, hj⟩
  rw [htri]
  rcases a with p | s
  · have hd0 : #(Md.filter fun d => (Sum.inl p : DA D ⊕ G.S) ∈ G.memDig d) = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]; intro d _ hd; simp [memDig] at hd
    rw [hd0, add_zero]
    have e : (∃ τ ∈ Sel, ∃ j, G.ref (T.tri τ j) = Sum.inl p) ↔
        ∃ τ ∈ Sel, ∃ j, T.tri τ j = Sum.inl p := by
      constructor
      · rintro ⟨τ, hτ, j, hj⟩; exact ⟨τ, hτ, j, ref_eq_inl hj⟩
      · rintro ⟨τ, hτ, j, hj⟩; exact ⟨τ, hτ, j, by rw [hj]; rfl⟩
    by_cases hc : ∃ τ ∈ Sel, ∃ j, T.tri τ j = Sum.inl p
    · rw [if_pos (e.mpr hc), if_pos (Or.inr ⟨p, hc, rfl⟩)]
    · rw [if_neg (fun h => hc (e.mp h)), if_neg]
      rintro (⟨r, hr⟩ | ⟨p', hp', hpp⟩)
      · simp at hr
      · simp only [Sum.inl.injEq] at hpp; subst hpp; exact hc hp'
  · rw [if_pos (Or.inl ⟨s, rfl⟩)]
    have hdig : #(Md.filter fun d => (Sum.inr s : DA D ⊕ G.S) ∈ G.memDig d) =
        #(Mt.filter fun d => d.1 = s ∨ d.2 = s) := by
      rw [← Finset.card_map (Function.Embedding.subtype _)]
      congr 1
      ext d
      simp only [Md, mem_map, mem_filter, mem_attach, true_and, Function.Embedding.coe_subtype,
        memDig, mem_insert, mem_singleton, Sum.inr.injEq]
      constructor
      · rintro ⟨d', ⟨h1, h2⟩, rfl⟩; exact ⟨h1, by tauto⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨d, hM h1⟩, ⟨h1, by tauto⟩, rfl⟩
    rw [hdig, hPM s]
    have e : (∃ τ ∈ Sel, ∃ j, G.ref (T.tri τ j) = Sum.inr s) ↔
        ∃ u, G.name u = s ∧ T.usel Sel u := by
      constructor
      · rintro ⟨τ, hτ, j, hj⟩
        cases hr : T.tri τ j with
        | inl p => rw [hr] at hj; simp [ref] at hj
        | inr u =>
          rw [hr] at hj
          simp only [ref, Sum.inr.injEq] at hj
          exact ⟨u, hj, τ, hτ, j, hr⟩
      · rintro ⟨u, rfl, τ, hτ, j, hj⟩
        exact ⟨τ, hτ, j, by rw [hj]; rfl⟩
    by_cases hc : ∃ u, G.name u = s ∧ T.usel Sel u
    · rw [if_pos (e.mpr hc), if_pos hc]
    · rw [if_neg (fun h => hc (e.mp h)), if_neg hc]

end GSys

/-- **F5 → `Circ.GoodMu μ`**: a valid triangle system with gadget slots whose digon degrees fit
under `μ`, such that every balanced `J` is the D-arc set of a selection whose unused slots are
perfectly matched by digons, gives a circulation family with multiplicity `μ`. -/
theorem goodMu_of_gsys {T : TSys X W D} (hT : T.Valid) (G : GSys T) (μ : ℕ) (hμ : 1 ≤ μ)
    (hmult : ∀ s : G.S, (if ∃ u, G.name u = s then 1 else 0) +
      #(G.Dg.filter fun d => d.1 = s ∨ d.2 = s) ≤ μ)
    (hsel : ∀ J : Finset (DA D),
      (∀ x, #(J.filter fun p => p.1.1 = x) = #(J.filter fun p => p.1.2 = x)) →
      ∃ Sel : Finset T.Tri, (∀ p, (∃ τ ∈ Sel, ∃ j, T.tri τ j = .inl p) ↔ p ∈ J) ∧
        ∃ Mt ⊆ G.Dg, ∀ s, #(Mt.filter fun d => d.1 = s ∨ d.2 = s) =
          if ∃ u, G.name u = s ∧ T.usel Sel u then 0 else 1)
    (m : ℕ) (β C : ℝ)
    (hdeg : ∀ x : X ⊕ W, (#(univ.filter fun a : DA D ⊕ G.S => G.build.src a = x) +
      #(univ.filter fun a : DA D ⊕ G.S => G.build.tgt a = x) : ℝ) ≤ C * (m : ℝ) ^ (1 - β / 4))
    (hW : (Fintype.card W : ℝ) ≤ C * (m : ℝ) ^ (1 - β / 4)) :
    (T4T.toCirc G.build).GoodMu μ m β C := by
  refine circG_to_circMu G.build μ (GSys.build_structMu hT μ hμ hmult) (fun J hJ => ?_) m β C
    hdeg hW
  obtain ⟨Sel, hSJ, Mt, hM, hPM⟩ := hsel J hJ
  obtain ⟨F, hF⟩ := GSys.cover hT Sel Mt hM hPM
  refine ⟨F, fun a => ?_⟩
  rw [hF a]
  congr 1
  apply propext
  apply or_congr_right
  constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨p, (hSJ p).mp hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩; exact ⟨p, (hSJ p).mpr hp, rfl⟩

end

end Build

end OverfullExplicit.Palette.T4FLink
