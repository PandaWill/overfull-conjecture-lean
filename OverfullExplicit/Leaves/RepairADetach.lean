import OverfullExplicit.Leaves.RepairAGen

/-!
# Amplified repair: detaching the home links (generic form of `RepairD`'s R3 detachment)

`JdL J L` replaces every edge `(u, w) ∈ L` (`u ∈ U`, `w` labelled) by a private leaf of `u` with the
label of `w`.  All hypotheses of the repair proposition (degrees, parities, the cut conditions and
the near colouring) transfer.  This is `RepairD`'s detachment (Jd, LinkE) with the link set `L` as a
parameter (here: the home links of the exceptional vertices).
-/

namespace OverfullExplicit.Leaves.RepairA.Det

open Finset Classical
open OverfullExplicit.Leaves.B1.B1
open OverfullExplicit.Leaves.Repair
open OverfullExplicit.Leaves.Repair.RepairD (cnt Good Near CutOdd CutEven deg_eq_ncard)

noncomputable section

section Defs

variable {W : Type} [Fintype W]

abbrev WdL (L : Set (W × W)) : Type := W ⊕ {e : W × W // e ∈ L}

def JdL (J : SimpleGraph W) (L : Set (W × W)) : SimpleGraph (WdL L) where
  Adj a b := match a, b with
    | Sum.inl x, Sum.inl y => J.Adj x y ∧ (x, y) ∉ L ∧ (y, x) ∉ L
    | Sum.inl x, Sum.inr e => e.1.1 = x
    | Sum.inr e, Sum.inl x => e.1.1 = x
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    intro a b h
    rcases a with x | e <;> rcases b with y | e' <;> simp_all [and_comm]
    · exact h.2.symm⟩
  loopless := ⟨by
    intro a h
    rcases a with x | e
    · exact h.1.ne rfl
    · exact h⟩

def partdL (part : W → Option (Fin 4)) (L : Set (W × W)) : WdL L → Option (Fin 4) :=
  Sum.elim part (fun e => part e.1.2)

/-- the vertices carrying a link into `x` -/
def lkL (L : Set (W × W)) (x : W) : Set W := {u | (u, x) ∈ L}

/-- the original vertex represented by a vertex of the detached graph -/
def piWL (L : Set (W × W)) : WdL L → W := Sum.elim id (fun e => e.1.2)

/-- the transferred colouring -/
def fdL {Δ : ℕ} (L : Set (W × W)) (f : W → W → Fin Δ) : WdL L → WdL L → Fin Δ
  | Sum.inl x, Sum.inl y => f x y
  | Sum.inl _, Sum.inr e => f e.1.1 e.1.2
  | Sum.inr e, _ => f e.1.1 e.1.2

end Defs

section DetachA

variable {W : Type} [Fintype W] {Δ : ℕ} (J : SimpleGraph W) [DecidableRel J.Adj]
  (part : W → Option (Fin 4)) (L : Set (W × W))
  (hL : ∀ e ∈ L, part e.1 = none ∧ J.Adj e.1 e.2 ∧ part e.2 ≠ none)
include hL

lemma jd_ll {x y : W} : (JdL J L).Adj (Sum.inl x) (Sum.inl y) ↔
    J.Adj x y ∧ (x, y) ∉ L ∧ (y, x) ∉ L := Iff.rfl
lemma jd_lr {x : W} {e : {e : W × W // e ∈ L}} :
    (JdL J L).Adj (Sum.inl x) (Sum.inr e) ↔ e.1.1 = x := Iff.rfl
lemma jd_rl {x : W} {e : {e : W × W // e ∈ L}} :
    (JdL J L).Adj (Sum.inr e) (Sum.inl x) ↔ e.1.1 = x := Iff.rfl
lemma jd_rr {e e' : {e : W × W // e ∈ L}} :
    ¬ (JdL J L).Adj (Sum.inr e) (Sum.inr e') := id

lemma link_none {e : W × W} (h : e ∈ L) : part e.1 = none := (hL e h).1
lemma link_adj {e : W × W} (h : e ∈ L) : J.Adj e.1 e.2 := (hL e h).2.1
lemma link_some {e : W × W} (h : e ∈ L) : ∃ i, part e.2 = some i := by
  have := (hL e h).2.2
  cases h' : part e.2 with
  | none => exact absurd h' this
  | some i => exact ⟨i, rfl⟩

lemma ncard_nbr_U {u : W} (hu : part u = none) :
    {b | (JdL J L).Adj (Sum.inl u) b}.ncard = {y | J.Adj u y}.ncard := by
  let g : W → WdL L := fun y =>
    if h : (u, y) ∈ L then Sum.inr ⟨(u, y), h⟩ else Sum.inl y
  have hinj : Function.Injective g := by
    intro y y' h
    by_cases h1 : (u, y) ∈ L <;> by_cases h2 : (u, y') ∈ L
    · simp only [g, dif_pos h1, dif_pos h2] at h
      exact (Prod.mk.inj (congrArg Subtype.val (Sum.inr.inj h))).2
    · simp only [g, dif_pos h1, dif_neg h2] at h; exact absurd h (by simp)
    · simp only [g, dif_neg h1, dif_pos h2] at h; exact absurd h (by simp)
    · simp only [g, dif_neg h1, dif_neg h2] at h; exact Sum.inl.inj h
  have himg : {b | (JdL J L).Adj (Sum.inl u) b} = g '' {y | J.Adj u y} := by
    ext b
    constructor
    · intro hb
      rcases b with y | e
      · have hb' : J.Adj u y ∧ (u, y) ∉ L ∧ (y, u) ∉ L := hb
        exact ⟨y, hb'.1, by simp [g, hb'.2.1]⟩
      · have hb' : e.1.1 = u := hb
        refine ⟨e.1.2, ?_, ?_⟩
        · have := link_adj J part L hL e.2; rw [hb'] at this; exact this
        · have he : (u, e.1.2) ∈ L := (Prod.ext_iff.2 ⟨hb', rfl⟩ : e.1 = (u, e.1.2)) ▸ e.2
          simp only [g, dif_pos he]
          exact congrArg Sum.inr (Subtype.ext (Prod.ext_iff.2 ⟨hb'.symm, rfl⟩))
    · rintro ⟨y, hy, rfl⟩
      simp only [g]
      split_ifs with h
      · exact rfl
      · refine ⟨hy, h, fun h' => ?_⟩
        obtain ⟨i, hi⟩ := link_some J part L hL h'
        simp only at hi
        rw [hu] at hi; exact absurd hi (by simp)
  rw [himg, Set.ncard_image_of_injective _ hinj]

lemma ncard_nbr_x {x : W} (hx : part x ≠ none) :
    {b | (JdL J L).Adj (Sum.inl x) b}.ncard + (lkL L x).ncard = {y | J.Adj x y}.ncard := by
  have h1 : {b | (JdL J L).Adj (Sum.inl x) b} =
      Sum.inl '' {y | J.Adj x y ∧ (y, x) ∉ L} := by
    ext b
    rcases b with y | e
    · simp only [Set.mem_setOf_eq, Set.mem_image]
      constructor
      · intro hb
        have hb' : J.Adj x y ∧ (x, y) ∉ L ∧ (y, x) ∉ L := hb
        exact ⟨y, ⟨hb'.1, hb'.2.2⟩, rfl⟩
      · rintro ⟨y', ⟨h1, h2⟩, h3⟩
        have : y' = y := Sum.inl.inj h3
        subst this
        exact ⟨h1, fun hl => hx (link_none J part L hL hl), h2⟩
    · simp only [Set.mem_setOf_eq, Set.mem_image]
      constructor
      · intro hb
        have hb' : e.1.1 = x := hb
        exact absurd (hb' ▸ link_none J part L hL e.2) hx
      · rintro ⟨y', _, h3⟩; exact absurd h3 (by simp)
  have h2 : {y | J.Adj x y} = {y | J.Adj x y ∧ (y, x) ∉ L} ∪ lkL L x := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_union, lkL]
    constructor
    · intro hy
      by_cases hl : (y, x) ∈ L
      · exact Or.inr hl
      · exact Or.inl ⟨hy, hl⟩
    · rintro (⟨hy, _⟩ | hl)
      · exact hy
      · exact (link_adj J part L hL hl).symm
  have hdisj : Disjoint {y | J.Adj x y ∧ (y, x) ∉ L} (lkL L x) := by
    rw [Set.disjoint_left]
    rintro y ⟨_, h⟩ hl; exact h hl
  rw [h1, Set.ncard_image_of_injective _ Sum.inl_injective, h2,
    Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]

lemma ncard_nbr_leaf (e : {e : W × W // e ∈ L}) :
    {b | (JdL J L).Adj (Sum.inr e) b}.ncard = 1 := by
  have : {b | (JdL J L).Adj (Sum.inr e) b} = {Sum.inl e.1.1} := by
    ext b
    rcases b with y | e'
    · simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · intro hb; exact (congrArg Sum.inl (show e.1.1 = y from hb)).symm
      · intro hb; exact (show e.1.1 = y from (Sum.inl.inj hb).symm)
    · simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · intro hb; exact absurd hb (jd_rr J part L hL)
      · intro hb; exact absurd hb (by simp)
  rw [this, Set.ncard_singleton]

lemma lk_U {u : W} (hu : part u = none) : (lkL L u) = ∅ := by
  ext w
  simp only [lkL, Set.mem_empty_iff_false, iff_false]
  intro h
  obtain ⟨i, hi⟩ := link_some J part L hL h
  simp only at hi
  rw [hu] at hi; exact absurd hi (by simp)

/-- degree splitting: `deg_J x = deg_{Jd}(inl x) + #links into x` -/
lemma deg_split (x : W) :
    {y | J.Adj x y}.ncard = {b | (JdL J L).Adj (Sum.inl x) b}.ncard + (lkL L x).ncard := by
  by_cases hx : part x = none
  · rw [ncard_nbr_U J part L hL hx, lk_U J part L hL hx]; simp
  · exact (ncard_nbr_x J part L hL hx).symm

lemma sum_leaf (F : W → ℕ) :
    ∑ e : {e : W × W // e ∈ L}, F e.1.2 = ∑ x, F x * (lkL L x).ncard := by
  rw [← Finset.sum_fiberwise (Finset.univ : Finset {e : W × W // e ∈ L})
    (fun e => e.1.2) (fun e => F e.1.2)]
  apply Finset.sum_congr rfl
  intro x _
  have : ∀ e ∈ (Finset.univ.filter fun e : {e : W × W // e ∈ L} => e.1.2 = x),
      F e.1.2 = F x := by
    intro e he; simp only [Finset.mem_filter] at he; rw [he.2]
  rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 1
  rw [← Set.ncard_coe_finset]
  symm
  apply Set.ncard_congr (fun u hu => (⟨(u, x), hu⟩ : {e : W × W // e ∈ L}))
  · intro u hu; simp
  · intro a b _ _ h; exact (Prod.mk.inj (congrArg Subtype.val h)).1
  · intro e he
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at he
    refine ⟨e.1.1, ?_, ?_⟩
    · show (e.1.1, x) ∈ L
      rw [← he]; exact e.2
    · exact Subtype.ext (Prod.ext rfl he.symm)

end DetachA

section DetachB

variable {W : Type} [Fintype W] {Δ : ℕ} (J : SimpleGraph W) [DecidableRel J.Adj]
  (part : W → Option (Fin 4)) (L : Set (W × W))
  (hL : ∀ e ∈ L, part e.1 = none ∧ J.Adj e.1 e.2 ∧ part e.2 ≠ none) (p : Fin 4 → ℕ)
include hL

lemma degd (a : WdL L) : (JdL J L).degree a = {b | (JdL J L).Adj a b}.ncard :=
  deg_eq_ncard (JdL J L) a

lemma partd_inl (x : W) : partdL part L (Sum.inl x) = part x := rfl
lemma partd_inr (e : {e : W × W // e ∈ L}) : partdL part L (Sum.inr e) = part e.1.2 := rfl

lemma partd_inr_ne (e : {e : W × W // e ∈ L}) : part e.1.2 ≠ none := by
  obtain ⟨i, hi⟩ := link_some J part L hL e.2
  rw [hi]; simp

lemma sumdeg_filter (G : Option (Fin 4) → ℕ) :
    ∑ a : WdL L, G (partdL part L a) * (JdL J L).degree a =
      ∑ x : W, G (part x) * J.degree x := by
  rw [Fintype.sum_sum_type]
  have h1 : ∑ e : {e : W × W // e ∈ L}, G (partdL part L (Sum.inr e)) * (JdL J L).degree (Sum.inr e)
      = ∑ x : W, G (part x) * (lkL L x).ncard := by
    rw [← sum_leaf J part L hL (fun x => G (part x))]
    apply Finset.sum_congr rfl; intro e _
    rw [degd J part L hL, ncard_nbr_leaf J part L hL]; simp [partd_inr J part L hL]
  rw [h1, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x _
  rw [partd_inl J part L hL, degd J part L hL, ← mul_add, deg_eq_ncard J x, deg_split J part L hL x]

lemma hyp2_d (hdeg : ∀ u, part u = none → J.degree u = Δ) :
    ∀ a, partdL part L a = none → (JdL J L).degree a = Δ := by
  intro a ha
  rcases a with u | e
  · rw [degd J part L hL, ncard_nbr_U J part L hL ha, ← deg_eq_ncard J u]; exact hdeg u ha
  · exact absurd ha (partd_inr_ne J part L hL e)

lemma deg_le_inl (x : W) : (JdL J L).degree (Sum.inl x) ≤ J.degree x := by
  rw [degd J part L hL, deg_eq_ncard J x, deg_split J part L hL x]; omega

lemma deg_inr (e : {e : W × W // e ∈ L}) : (JdL J L).degree (Sum.inr e) = 1 := by
  rw [degd J part L hL, ncard_nbr_leaf J part L hL]

lemma hyp5_d : (JdL J L).edgeFinset.card = J.edgeFinset.card := by
  have h := sumdeg_filter J part L hL (fun _ => 1)
  simp only [one_mul] at h
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges, SimpleGraph.sum_degrees_eq_twice_card_edges] at h
  omega

lemma hyp6_d (h6 : ∀ i, (∑ v, if part v = some i then J.degree v else 0) % 2 = Δ * p i % 2) :
    ∀ i, (∑ a, if partdL part L a = some i then (JdL J L).degree a else 0) % 2 = Δ * p i % 2 := by
  intro i
  have h := sumdeg_filter J part L hL (fun o => if o = some i then 1 else 0)
  simp only [ite_mul, one_mul, zero_mul] at h
  rw [h]; exact h6 i

end DetachB

section DetachC

variable {W : Type} [Fintype W] {Δ : ℕ} (J : SimpleGraph W) [DecidableRel J.Adj]
  (part : W → Option (Fin 4)) (L : Set (W × W))
  (hL : ∀ e ∈ L, part e.1 = none ∧ J.Adj e.1 e.2 ∧ part e.2 ≠ none) (p : Fin 4 → ℕ)
include hL

lemma cut_le (S' : Finset (WdL L))
    (hcons : ∀ e : {e : W × W // e ∈ L},
      (Sum.inr e ∈ S' ↔ Sum.inl e.1.2 ∈ S')) :
    ∑ v ∈ (Finset.univ.filter fun x : W => (Sum.inl x : WdL L) ∈ S'),
        {w | J.Adj v w ∧ (v ∈ (Finset.univ.filter fun x : W => (Sum.inl x : WdL L) ∈ S') ↔
          w ∉ (Finset.univ.filter fun x : W => (Sum.inl x : WdL L) ∈ S'))}.ncard ≤
      ∑ v ∈ S', {w | (JdL J L).Adj v w ∧ (v ∈ S' ↔ w ∉ S')}.ncard := by
  set S := (Finset.univ.filter fun x : W => (Sum.inl x : WdL L) ∈ S') with hS
  rw [RepairD.sum_ncard_eq, RepairD.sum_ncard_eq]
  let ψ : W × W → WdL L × WdL L := fun q =>
    if h : (q.1, q.2) ∈ L then (Sum.inl q.1, Sum.inr ⟨(q.1, q.2), h⟩)
    else if h' : (q.2, q.1) ∈ L then (Sum.inr ⟨(q.2, q.1), h'⟩, Sum.inl q.2)
    else (Sum.inl q.1, Sum.inl q.2)
  have hinj : Function.Injective ψ := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    by_cases h1 : (x, y) ∈ L <;> by_cases h2 : (y, x) ∈ L <;>
      by_cases h1' : (x', y') ∈ L <;> by_cases h2' : (y', x') ∈ L <;>
      simp [ψ, h1, h2, h1', h2'] at h <;> simp_all
  apply Set.ncard_le_ncard_of_injOn ψ _ hinj.injOn (Set.toFinite _)
  rintro ⟨x, y⟩ ⟨hx, hadj, hiff⟩
  simp only at hx hadj hiff
  have hxS : (Sum.inl x : WdL L) ∈ S' := by simpa [hS] using hx
  have hyS : (Sum.inl y : WdL L) ∉ S' := by
    intro hy; apply (hiff.1 hx); simpa [hS] using hy
  by_cases h1 : (x, y) ∈ L
  · have : ψ (x, y) = (Sum.inl x, Sum.inr ⟨(x, y), h1⟩) := by simp [ψ, h1]
    rw [this]
    refine ⟨hxS, (jd_lr J part L hL).2 rfl, ?_⟩
    constructor
    · intro _ hm; exact hyS ((hcons ⟨(x, y), h1⟩).1 hm)
    · intro _; exact hxS
  · by_cases h2 : (y, x) ∈ L
    · have : ψ (x, y) = (Sum.inr ⟨(y, x), h2⟩, Sum.inl y) := by simp [ψ, h1, h2]
      rw [this]
      refine ⟨(hcons ⟨(y, x), h2⟩).2 hxS, (jd_rl J part L hL).2 rfl, ?_⟩
      constructor
      · intro _; exact hyS
      · intro _; exact (hcons ⟨(y, x), h2⟩).2 hxS
    · have : ψ (x, y) = (Sum.inl x, Sum.inl y) := by simp [ψ, h1, h2]
      rw [this]
      refine ⟨hxS, (jd_ll J part L hL).2 ⟨hadj, h1, h2⟩, ?_⟩
      constructor
      · intro _; exact hyS
      · intro _; exact hxS

lemma adj_piW {a b : WdL L} (h : (JdL J L).Adj a b) : J.Adj (piWL L a) (piWL L b) := by
  rcases a with x | e <;> rcases b with y | e'
  · exact ((jd_ll J part L hL).1 h).1
  · have h' := (jd_lr J part L hL).1 h
    have := link_adj J part L hL e'.2
    simp only [piWL, Sum.elim_inl, Sum.elim_inr, id]
    rw [h'] at this; exact this
  · have h' := (jd_rl J part L hL).1 h
    have := link_adj J part L hL e.2
    simp only [piWL, Sum.elim_inl, Sum.elim_inr, id]
    rw [h'] at this; exact this.symm
  · exact absurd h (jd_rr J part L hL)

lemma nbr_inj {a b b' : WdL L} (h : (JdL J L).Adj a b) (h' : (JdL J L).Adj a b')
    (e : piWL L b = piWL L b') : b = b' := by
  rcases a with x | e0
  · rcases b with y | e1 <;> rcases b' with y' | e2
    · simp only [piWL, Sum.elim_inl, id] at e; rw [e]
    · have h1 := (jd_ll J part L hL).1 h
      have h2 := (jd_lr J part L hL).1 h'
      simp only [piWL, Sum.elim_inl, Sum.elim_inr, id] at e
      exfalso; apply h1.2.1
      have h3 : (e2.1 : W × W) = (x, y) := Prod.ext_iff.2 ⟨h2, e.symm⟩
      have := e2.2; rw [h3] at this
      exact this
    · have h1 := (jd_lr J part L hL).1 h
      have h2 := (jd_ll J part L hL).1 h'
      simp only [piWL, Sum.elim_inl, Sum.elim_inr, id] at e
      exfalso; apply h2.2.1
      have h3 : (e1.1 : W × W) = (x, y') := Prod.ext_iff.2 ⟨h1, e⟩
      have := e1.2; rw [h3] at this
      exact this
    · have h1 := (jd_lr J part L hL).1 h
      have h2 := (jd_lr J part L hL).1 h'
      simp only [piWL, Sum.elim_inr] at e
      congr 1
      exact Subtype.ext (Prod.ext_iff.2 ⟨h1.trans h2.symm, e⟩)
  · rcases b with y | e1 <;> rcases b' with y' | e2
    · have h1 := (jd_rl J part L hL).1 h
      have h2 := (jd_rl J part L hL).1 h'
      rw [← h1, ← h2]
    all_goals exact absurd ‹_› (jd_rr J part L hL)

lemma d_le (S' : Finset (WdL L))
    (hcons : ∀ e : {e : W × W // e ∈ L},
      (Sum.inr e ∈ S' ↔ Sum.inl e.1.2 ∈ S')) (v : WdL L) :
    {w | (JdL J L).Adj v w ∧ (v ∈ S' ↔ w ∉ S')}.ncard ≤
      {y | J.Adj (piWL L v) y ∧
        (piWL L v ∈ (Finset.univ.filter fun x : W => (Sum.inl x : WdL L) ∈ S') ↔
          y ∉ (Finset.univ.filter fun x : W => (Sum.inl x : WdL L) ∈ S'))}.ncard := by
  have hmem : ∀ w : WdL L, (w ∈ S' ↔ piWL L w ∈
      (Finset.univ.filter fun x : W => (Sum.inl x : WdL L) ∈ S')) := by
    intro w
    rcases w with x | e
    · simp [piWL]
    · simp only [piWL, Sum.elim_inr, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hcons e
  apply Set.ncard_le_ncard_of_injOn (piWL L) _ _ (Set.toFinite _)
  · rintro w ⟨hw, hiff⟩
    refine ⟨adj_piW J part L hL hw, ?_⟩
    rw [← hmem v, ← hmem w]; exact hiff
  · intro w hw w' hw' hww
    exact nbr_inj J part L hL hw.1 hw'.1 hww

lemma cons_aux (S' : Finset (WdL L)) (I : Finset (Fin 4))
    (hS' : ∀ a i, partdL part L a = some i → (a ∈ S' ↔ i ∈ I)) :
    (∀ v i, part v = some i →
      (v ∈ (Finset.univ.filter fun x : W => (Sum.inl x : WdL L) ∈ S') ↔ i ∈ I)) ∧
    (∀ e : {e : W × W // e ∈ L}, (Sum.inr e ∈ S' ↔ Sum.inl e.1.2 ∈ S')) ∧
    ({v | v ∈ S' ∧ partdL part L v = none}.ncard =
      {v | v ∈ (Finset.univ.filter fun x : W => (Sum.inl x : WdL L) ∈ S') ∧ part v = none}.ncard) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v i hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hS' (Sum.inl v) i hv
  · intro e
    obtain ⟨i, hi⟩ := link_some J part L hL e.2
    exact (hS' (Sum.inr e) i hi).trans (hS' (Sum.inl e.1.2) i hi).symm
  · have : {v | v ∈ S' ∧ partdL part L v = none} =
        Sum.inl '' {v | v ∈ (Finset.univ.filter fun x : W => (Sum.inl x : WdL L) ∈ S') ∧ part v = none} := by
      ext a
      rcases a with x | e
      · simp [partd_inl J part L hL]
      · simp only [Set.mem_setOf_eq, Set.mem_image]
        constructor
        · rintro ⟨_, h⟩; exact absurd h (partd_inr_ne J part L hL e)
        · rintro ⟨_, _, h⟩; exact absurd h (by simp)
    rw [this, Set.ncard_image_of_injective _ Sum.inl_injective]

lemma cutOdd_d (h : CutOdd Δ J part p) : CutOdd Δ (JdL J L) (partdL part L) p := by
  intro S' I hS' hpar
  obtain ⟨h1, h2, h3⟩ := cons_aux J part L hL S' I hS'
  rw [h3] at hpar
  exact (h _ I h1 hpar).trans (cut_le J part L hL S' h2)

lemma cutEven_d (h : CutEven Δ J part p) : CutEven Δ (JdL J L) (partdL part L) p := by
  intro S' I hS' hpar v
  obtain ⟨h1, h2, h3⟩ := cons_aux J part L hL S' I hS'
  rw [h3] at hpar
  exact ((Nat.mul_le_mul_left 2 (d_le J part L hL S' h2 v)).trans (h _ I h1 hpar _)).trans (cut_le J part L hL S' h2)

end DetachC

section DetachD

variable {W : Type} [Fintype W] {Δ : ℕ} (J : SimpleGraph W) [DecidableRel J.Adj]
  (part : W → Option (Fin 4)) (L : Set (W × W))
  (hL : ∀ e ∈ L, part e.1 = none ∧ J.Adj e.1 e.2 ∧ part e.2 ≠ none) (p : Fin 4 → ℕ)
include hL

lemma fd_inl (f : W → W → Fin Δ) (x : W) (b : WdL L)
    (hb : (JdL J L).Adj (Sum.inl x) b) : fdL L f (Sum.inl x) b = f x (piWL L b) := by
  rcases b with y | e
  · rfl
  · have h := (jd_lr J part L hL).1 hb
    simp only [fdL, piWL, Sum.elim_inr]
    rw [← h]

lemma col_d {f : W → W → Fin Δ} (hf : Col J f) : Col (JdL J L) (fdL L f) := by
  constructor
  · intro a b hab
    rcases a with x | e <;> rcases b with y | e'
    · exact hf.1 x y ((jd_ll J part L hL).1 hab).1
    · rfl
    · rfl
    · exact absurd hab (jd_rr J part L hL)
  · intro a b b' hb hb' h
    rcases a with x | e
    · rw [fd_inl J part L hL f x b hb, fd_inl J part L hL f x b' hb'] at h
      exact nbr_inj J part L hL hb hb' (hf.2 x _ _ (adj_piW J part L hL hb) (adj_piW J part L hL hb') h)
    · rcases b with y | e1 <;> rcases b' with y' | e2
      · rw [← (jd_rl J part L hL).1 hb, ← (jd_rl J part L hL).1 hb']
      all_goals exact absurd ‹_› (jd_rr J part L hL)

lemma cov_d_iff {f : W → W → Fin Δ} (hf : Col J f) (c : Fin Δ) {u : W} (hu : part u = none) :
    Cov (JdL J L) (fdL L f) c (Sum.inl u) ↔ Cov J f c u := by
  constructor
  · rintro ⟨b, hb, hc⟩
    rw [fd_inl J part L hL f u b hb] at hc
    exact ⟨piWL L b, adj_piW J part L hL hb, hc⟩
  · rintro ⟨y, hy, hc⟩
    by_cases hl : (u, y) ∈ L
    · refine ⟨Sum.inr ⟨(u, y), hl⟩, (jd_lr J part L hL).2 rfl, ?_⟩
      simpa [fdL] using hc
    · refine ⟨Sum.inl y, (jd_ll J part L hL).2 ⟨hy, hl, fun h' => ?_⟩, hc⟩
      obtain ⟨i, hi⟩ := link_some J part L hL h'
      simp only at hi; rw [hu] at hi; exact absurd hi (by simp)

lemma cov_inr_iff (f : W → W → Fin Δ) (c : Fin Δ) (e : {e : W × W // e ∈ L}) :
    Cov (JdL J L) (fdL L f) c (Sum.inr e) ↔ f e.1.1 e.1.2 = c := by
  constructor
  · rintro ⟨b, hb, hc⟩
    rcases b with y | e'
    · exact hc
    · exact absurd hb (jd_rr J part L hL)
  · intro h; exact ⟨Sum.inl e.1.1, (jd_rl J part L hL).2 rfl, h⟩

lemma not_both {f : W → W → Fin Δ} (hf : Col J f) (c : Fin Δ) {x : W} (hx : part x ≠ none)
    (hcov : Cov (JdL J L) (fdL L f) c (Sum.inl x))
    (e : {e : W × W // e ∈ L}) (he : e.1.2 = x) (hc : f e.1.1 e.1.2 = c) : False := by
  obtain ⟨b, hb, hbc⟩ := hcov
  rw [fd_inl J part L hL f x b hb] at hbc
  have h1 : J.Adj x e.1.1 := by
    have := (link_adj J part L hL e.2).symm; rw [he] at this; exact this
  have h2 : f x e.1.1 = c := by
    have h5 := hf.1 _ _ (link_adj J part L hL e.2).symm
    rw [he] at h5 hc
    exact h5.trans hc
  have h3 : piWL L b = e.1.1 := hf.2 x _ _ (adj_piW J part L hL hb) h1 (hbc.trans h2.symm)
  rcases b with y | e''
  · have hb' := (jd_ll J part L hL).1 hb
    apply hb'.2.2
    have h4 : y = e.1.1 := h3
    have h5 : (e.1 : W × W) = (y, x) := Prod.ext_iff.2 ⟨h4.symm, he⟩
    have := e.2; rw [h5] at this; exact this
  · have h4 := (jd_lr J part L hL).1 hb
    have := link_none J part L hL e''.2
    rw [h4] at this; exact hx this

lemma cnt_d_eq {f : W → W → Fin Δ} (hf : Col J f) (c : Fin Δ) (i : Fin 4) :
    cnt (JdL J L) (fdL L f) c (fun a => partdL part L a = some i) =
      cnt J f c (fun x => part x = some i) := by
  unfold cnt
  apply Set.ncard_congr (fun a _ => piWL L a)
  · rintro a ⟨ha1, ha2⟩
    rcases a with x | e
    · refine ⟨ha1, ?_⟩
      obtain ⟨b, hb, hc⟩ := ha2
      rw [fd_inl J part L hL f x b hb] at hc
      exact ⟨piWL L b, adj_piW J part L hL hb, hc⟩
    · refine ⟨ha1, ?_⟩
      have := (cov_inr_iff J part L hL f c e).1 ha2
      refine ⟨e.1.1, (link_adj J part L hL e.2).symm, ?_⟩
      show f e.1.2 e.1.1 = c
      rw [hf.1 _ _ (link_adj J part L hL e.2).symm]; exact this
  · rintro a a' ⟨ha1, ha2⟩ ⟨ha1', ha2'⟩ h
    rcases a with x | e <;> rcases a' with x' | e'
    · exact congrArg Sum.inl h
    · exfalso
      have hx : part x ≠ none := by have h0 : part x = some i := ha1; rw [h0]; simp
      exact not_both J part L hL hf c hx ha2 e' h.symm ((cov_inr_iff J part L hL f c e').1 ha2')
    · exfalso
      have hx : part x' ≠ none := by have h0 : part x' = some i := ha1'; rw [h0]; simp
      exact not_both J part L hL hf c hx ha2' e h ((cov_inr_iff J part L hL f c e).1 ha2)
    · have h1 := (cov_inr_iff J part L hL f c e).1 ha2
      have h2 := (cov_inr_iff J part L hL f c e').1 ha2'
      simp only [piWL, Sum.elim_inr] at h
      have h3 : e.1.1 = e'.1.1 := by
        have a1 : J.Adj e.1.2 e.1.1 := (link_adj J part L hL e.2).symm
        have a2 : J.Adj e.1.2 e'.1.1 := by rw [h]; exact (link_adj J part L hL e'.2).symm
        have : f e.1.2 e.1.1 = f e.1.2 e'.1.1 := by
          rw [hf.1 _ _ a1, h1, ← h2, h, hf.1 _ _ (link_adj J part L hL e'.2).symm]
        exact hf.2 _ _ _ a1 a2 this
      congr 1
      exact Subtype.ext (Prod.ext_iff.2 ⟨h3, h⟩)
  · rintro x ⟨hx1, y, hy, hc⟩
    by_cases hl : (y, x) ∈ L
    · refine ⟨Sum.inr ⟨(y, x), hl⟩, ⟨?_, ?_⟩, rfl⟩
      · exact hx1
      · rw [cov_inr_iff J part L hL]; simp only; rw [hf.1 _ _ hy.symm]; exact hc
    · have hxn : part x ≠ none := by rw [hx1]; simp
      refine ⟨Sum.inl x, ⟨hx1, Sum.inl y, (jd_ll J part L hL).2 ⟨hy, fun h' => hxn (link_none J part L hL h'), hl⟩, hc⟩, rfl⟩

lemma near_d (h : Near Δ J part p) : Near Δ (JdL J L) (partdL part L) p := by
  obtain ⟨f, hf, hb⟩ := h
  refine ⟨fdL L f, col_d J part L hL hf, ?_⟩
  have : {c | ¬ RepairD.Good (JdL J L) (partdL part L) p (fdL L f) c} = {c | ¬ RepairD.Good J part p f c} := by
    ext c
    simp only [Set.mem_setOf_eq, RepairD.Good]
    apply not_congr
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun u hu => (cov_d_iff J part L hL hf c hu).1 (h1 (Sum.inl u) hu), fun i => ?_⟩
      have := h2 i
      rwa [cnt_d_eq J part L hL hf c i] at this
    · rintro ⟨h1, h2⟩
      refine ⟨fun a ha => ?_, fun i => ?_⟩
      · rcases a with u | e
        · exact (cov_d_iff J part L hL hf c ha).2 (h1 u ha)
        · exact absurd ha (partd_inr_ne J part L hL e)
      · rw [cnt_d_eq J part L hL hf c i]; exact h2 i
  rw [this]; exact hb

end DetachD

end

end OverfullExplicit.Leaves.RepairA.Det
