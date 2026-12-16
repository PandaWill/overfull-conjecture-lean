import OverfullExplicit.Leaves.RepairARound

/-!
# Amplified repair: preparing twins

The setting of the switching lemma: a graph `G` with exceptional vertices `U = part⁻¹ none` of full
degree `Δ`, labelled vertices of degree at most `Δ/4`, a home label `lam u` for `u ∈ U`, and
private leaves (`Priv u ℓ`: `ℓ`'s only neighbour is `u`, label `lam u`).

An end `z` of a twin edge is *prepared* for the colour `s` if `s` is absent at `z` (ordinary `z`)
or `s` sits on a private edge of `z` (exceptional `z`).  `prepRound` prepares one end of every twin
in a large sub-family, keeping an earlier prepared end, the twin edges, and preparations for the
other colour.
-/

namespace OverfullExplicit.Leaves.RepairA

open Finset Classical
open OverfullExplicit.Leaves.B1.B1
open OverfullExplicit.Leaves.Repair
open OverfullExplicit.Leaves.Repair.RepairD
open OverfullExplicit.Leaves.Repair.RepairD.KempeB1

noncomputable section

section Defs

variable {V : Type} [Fintype V] (G : SimpleGraph V) (part : V → Option (Fin 4)) (lam : V → Fin 4)
  {Δ : ℕ}

/-- `ℓ` is a private leaf of `u` -/
def Priv (u ℓ : V) : Prop := G.Adj u ℓ ∧ (∀ w, G.Adj ℓ w → w = u) ∧ part ℓ = some (lam u)

/-- `z` is prepared for the colour `s` -/
def Prep (g : V → V → Fin Δ) (s : Fin Δ) (z : V) : Prop :=
  (part z = none → ∃ ℓ, Priv G part lam z ℓ ∧ g z ℓ = s) ∧ (part z ≠ none → ¬ Cov G g s z)

/-- the helper `h` is usable at `z` -/
def Suit (g : V → V → Fin Δ) (h : Fin Δ) (z : V) : Prop :=
  (part z = none → ∃ ℓ, Priv G part lam z ℓ ∧ g z ℓ = h) ∧ (part z ≠ none → ¬ Cov G g h z)

/-- the target end of `z` in an `s`/`h` round -/
def tgtE (g : V → V → Fin Δ) (s h : Fin Δ) (z : V) : Option V :=
  if part z = none then (if hh : ∃ ℓ, Priv G part lam z ℓ ∧ g z ℓ = h then some hh.choose else none)
  else (if Cov G g s z then some z else none)

/-- the protected end of the earlier prepared end `z'` (when `z` is the current end) -/
def protE (g : V → V → Fin Δ) (s h : Fin Δ) (z z' : V) : Option V :=
  if part z' = none then
    (if hh : ∃ ℓ, Priv G part lam z' ℓ ∧ g z' ℓ = s then some hh.choose else none)
  else if part z = none ∧ Cov G g h z' then some z' else none

/-- the hypotheses of the switching phase -/
structure SwHyp (Δ : ℕ) : Prop where
  hU : ∀ u, part u = none → G.degree u = Δ
  hdeg : ∀ v, G.degree v ≤ Δ
  hlam : ∀ v l, part v = some l → lam v = l
  hlab : ∀ v, part v ≠ none → 4 * G.degree v ≤ Δ
  hpriv : ∀ u, part u = none → Δ + 15 ≤ 5 * (univ.filter (Priv G part lam u)).card
  hΔ : 100 ≤ Δ

end Defs

section Basic

variable {V : Type} [Fintype V] {G : SimpleGraph V} {part : V → Option (Fin 4)} {lam : V → Fin 4}
  {Δ : ℕ} {g : V → V → Fin Δ}

lemma priv_cov (hc : Col G g) {u ℓ : V} (hp : Priv G part lam u ℓ) (c : Fin Δ) :
    Cov G g c ℓ ↔ g u ℓ = c := by
  constructor
  · rintro ⟨w, hw, hwc⟩
    have := hp.2.1 w hw
    subst this
    rw [hc.1 ℓ w hw] at hwc; exact hwc
  · intro h
    exact ⟨u, hp.1.symm, by rw [hc.1 ℓ u hp.1.symm]; exact h⟩

lemma full_of_U (H : SwHyp G part lam Δ) (hc : Col G g) {u : V} (hu : part u = none) (c : Fin Δ) :
    Cov G g c u := cov_of_deg G hc (H.hU u hu) c

lemma end_lab (H : SwHyp G part lam Δ) (hc : Col G g) {s h : Fin Δ} {a : V} (ha : IsEnd G g s h a) :
    part a ≠ none := by
  intro hu
  have h1 := full_of_U H hc hu s
  have h2 := full_of_U H hc hu h
  rcases ha with ⟨_, h3⟩ | ⟨_, h3⟩
  · exact h3 h2
  · exact h3 h1

/-- the private leaf carrying a colour is an end -/
lemma priv_end (hc : Col G g) {s h : Fin Δ} (hsh : s ≠ h) {u ℓ : V} (hp : Priv G part lam u ℓ)
    (hcol : g u ℓ = h ∨ g u ℓ = s) : IsEnd G g s h ℓ := by
  rcases hcol with e | e
  · right
    refine ⟨(priv_cov hc hp h).2 e, fun hs => hsh ?_⟩
    rw [← (priv_cov hc hp s).1 hs, e]
  · left
    refine ⟨(priv_cov hc hp s).2 e, fun hh => hsh ?_⟩
    rw [← (priv_cov hc hp h).1 hh, e]

lemma sw_cov_both {s h : Fin Δ} (F : V → Prop) {v : V} (h1 : ¬ Cov G g s v) (h2 : ¬ Cov G g h v) :
    ¬ Cov G (sw g s h F) s v := by
  rw [sw_cov]
  split_ifs
  · rw [Equiv.swap_apply_left]; exact h2
  · exact h1

lemma sw_cov_other {s h c : Fin Δ} (F : V → Prop) (hcs : c ≠ s) (hch : c ≠ h) (v : V) :
    Cov G (sw g s h F) c v ↔ Cov G g c v := by
  rw [sw_cov]
  split_ifs
  · rw [Equiv.swap_apply_of_ne_of_ne hcs hch]
  · rfl

lemma prep_other (hc : Col G g) {s h sb : Fin Δ} (F : V → Prop) (hs : sb ≠ s) (hh : sb ≠ h) {v : V}
    (hp : Prep G part lam g sb v) : Prep G part lam (sw g s h F) sb v := by
  refine ⟨fun hv => ?_, fun hv => ?_⟩
  · obtain ⟨ℓ, hℓ, he⟩ := hp.1 hv
    exact ⟨ℓ, hℓ, (sw_agree F hs hh).2 he⟩
  · rw [sw_cov_other F hs hh]; exact hp.2 hv

lemma sw_edge_other {s h p : Fin Δ} (F : V → Prop) (hps : p ≠ s) (hph : p ≠ h) {x y : V}
    (he : g x y = p) : sw g s h F x y = p := (sw_agree F hps hph).2 he

end Basic

section Count

variable {V : Type} [Fintype V] {G : SimpleGraph V} {part : V → Option (Fin 4)} {lam : V → Fin 4}
  {Δ : ℕ} {g : V → V → Fin Δ}

/-- the number of colours absent at a vertex -/
lemma card_absent (hc : Col G g) (v : V) :
    (univ.filter fun h : Fin Δ => ¬ Cov G g h v).card + G.degree v = Δ := by
  have h1 := ncard_cov G hc v
  rw [← card_filter_eq_ncard] at h1
  have := card_filter_add_card_filter_not (s := (univ : Finset (Fin Δ))) (fun h => Cov G g h v)
  rw [card_univ, Fintype.card_fin] at this
  rw [← h1]; omega

/-- the colours on private edges at `u` -/
lemma card_privcol (hc : Col G g) (u : V) :
    (univ.filter (Priv G part lam u)).card ≤
      (univ.filter fun h : Fin Δ => ∃ ℓ, Priv G part lam u ℓ ∧ g u ℓ = h).card := by
  apply card_le_card_of_injOn (fun ℓ => g u ℓ)
  · intro ℓ hℓ
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hℓ ⊢
    exact ⟨ℓ, hℓ, rfl⟩
  · intro a ha b hb hab
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at ha hb
    exact hc.2 u a b ha.1 hb.1 hab

lemma card_sdiff_three (A : Finset (Fin Δ)) (a b c : Fin Δ) :
    A.card ≤ (A.filter fun h => h ≠ a ∧ h ≠ b ∧ h ≠ c).card + 3 := by
  have hsub : A ⊆ A.filter (fun h => h ≠ a ∧ h ≠ b ∧ h ≠ c) ∪ {a, b, c} := by
    intro h hh
    by_cases e : h ≠ a ∧ h ≠ b ∧ h ≠ c
    · exact mem_union_left _ (mem_filter.2 ⟨hh, e⟩)
    · apply mem_union_right
      simp only [not_and_or, not_not] at e
      rcases e with rfl | rfl | rfl <;> simp
  have := (card_le_card hsub).trans (card_union_le _ _)
  have h3 : ({a, b, c} : Finset (Fin Δ)).card ≤ 3 := card_le_three
  omega

end Count

section PrepRound

variable {V : Type} [Fintype V] {G : SimpleGraph V} {part : V → Option (Fin 4)} {lam : V → Fin 4}
  {Δ : ℕ}

/-- the suitability of a helper `h` for a request (current end `z`, earlier end `z'` if `prev`) -/
def SuitR (G : SimpleGraph V) (part : V → Option (Fin 4)) (lam : V → Fin 4) (g : V → V → Fin Δ)
    (s sb p : Fin Δ) (prev : Bool) (z z' : V) (h : Fin Δ) : Prop :=
  h ≠ s ∧ h ≠ sb ∧ h ≠ p ∧ Suit G part lam g h z ∧
    (prev = true → part z ≠ none → part z' ≠ none → ¬ Cov G g h z')

end PrepRound

section PrepRound2

variable {V : Type} [Fintype V] {G : SimpleGraph V} {part : V → Option (Fin 4)} {lam : V → Fin 4}
  {Δ : ℕ}

/-- `a` is owned by `w`: it is `w` or a private leaf of `w` -/
def Own (G : SimpleGraph V) (part : V → Option (Fin 4)) (lam : V → Fin 4) (w a : V) : Prop :=
  w = a ∨ Priv G part lam w a

lemma priv_lam (H : SwHyp G part lam Δ) {u a : V} (hp : Priv G part lam u a) : lam a = lam u :=
  H.hlam a _ hp.2.2

/-- two twin ends owning the same vertex coincide, provided each owner is adjacent to a partner of
another label -/
lemma own_eq (H : SwHyp G part lam Δ) {w1 w2 m1 m2 a : V}
    (ha1 : G.Adj w1 m1) (hl1 : lam w1 ≠ lam m1) (ha2 : G.Adj w2 m2) (hl2 : lam w2 ≠ lam m2)
    (h1 : Own G part lam w1 a) (h2 : Own G part lam w2 a) : w1 = w2 := by
  rcases h1 with e1 | p1 <;> rcases h2 with e2 | p2
  · rw [e1, e2]
  · exfalso
    subst e1
    have := p2.2.1 m1 ha1
    subst this
    exact hl1 (priv_lam H p2)
  · exfalso
    subst e2
    have := p1.2.1 m2 ha2
    subst this
    exact hl2 (priv_lam H p1)
  · exact (p1.2.1 w2 p2.1.symm).symm

/-- the two ends of a twin edge never own a common vertex -/
lemma own_cross (H : SwHyp G part lam Δ) {z m a : V} (hadj : G.Adj z m) (hl : lam z ≠ lam m)
    (h1 : Own G part lam z a) (h2 : Own G part lam m a) : False := by
  rcases h1 with e1 | p1 <;> rcases h2 with e2 | p2
  · exact hadj.ne (e1.trans e2.symm)
  · subst e1; exact hl (priv_lam H p2)
  · subst e2; exact hl (priv_lam H p1).symm
  · exact hadj.ne (p2.2.1 z p1.1.symm)

lemma card_role (H : SwHyp G part lam Δ) {Q : Type} (Tw : Finset Q) (zf mf : Q → V)
    (hadj : ∀ t ∈ Tw, G.Adj (zf t) (mf t))
    (hinj : ∀ t ∈ Tw, ∀ t' ∈ Tw, zf t = zf t' → mf t = mf t' → t = t') (w : V) :
    (Tw.filter fun t => zf t = w).card ≤ Δ := by
  have : (Tw.filter fun t => zf t = w).card ≤ (G.neighborFinset w).card := by
    apply card_le_card_of_injOn mf
    · intro t ht
      simp only [coe_filter, Set.mem_setOf_eq] at ht
      rw [mem_coe, SimpleGraph.mem_neighborFinset, ← ht.2]
      exact hadj t ht.1
    · intro t ht t' ht' he
      simp only [coe_filter, Set.mem_setOf_eq] at ht ht'
      exact hinj t ht.1 t' ht'.1 (ht.2.trans ht'.2.symm) he
  rw [SimpleGraph.card_neighborFinset_eq_degree] at this
  exact this.trans (H.hdeg w)

lemma tgtE_own {g : V → V → Fin Δ} {s h : Fin Δ} {z a : V} (ht : tgtE G part lam g s h z = some a) :
    Own G part lam z a ∧ (part z = none → Priv G part lam z a ∧ g z a = h) ∧
      (part z ≠ none → a = z ∧ Cov G g s z) := by
  unfold tgtE at ht
  split_ifs at ht with h1 h2 h3
  · cases ht
    exact ⟨Or.inr h2.choose_spec.1, fun _ => h2.choose_spec, fun h' => absurd h1 h'⟩
  · cases ht
    exact ⟨Or.inl rfl, fun h' => absurd h' h1, fun _ => ⟨rfl, h3⟩⟩

lemma protE_own {g : V → V → Fin Δ} {s h : Fin Δ} {z z' a : V}
    (ht : protE G part lam g s h z z' = some a) :
    Own G part lam z' a ∧ (part z' = none → Priv G part lam z' a ∧ g z' a = s) ∧
      (part z' ≠ none → a = z' ∧ part z = none ∧ Cov G g h z') := by
  unfold protE at ht
  split_ifs at ht with h1 h2 h3
  · cases ht
    exact ⟨Or.inr h2.choose_spec.1, fun _ => h2.choose_spec, fun h' => absurd h1 h'⟩
  · cases ht
    exact ⟨Or.inl rfl, fun h' => absurd h' h1, fun _ => ⟨rfl, h3⟩⟩

lemma tgtE_some {g : V → V → Fin Δ} {s h : Fin Δ} {z : V} (hz : part z = none)
    (hs : Suit G part lam g h z) : ∃ a, tgtE G part lam g s h z = some a := by
  unfold tgtE
  rw [if_pos hz, dif_pos (hs.1 hz)]
  exact ⟨_, rfl⟩

lemma protE_some {g : V → V → Fin Δ} {s h : Fin Δ} {z z' : V} (hz : part z' = none)
    (hs : Prep G part lam g s z') : ∃ a, protE G part lam g s h z z' = some a := by
  unfold protE
  rw [if_pos hz, dif_pos (hs.1 hz)]
  exact ⟨_, rfl⟩

lemma protE_some' {g : V → V → Fin Δ} {s h : Fin Δ} {z z' : V} (hz : part z' ≠ none)
    (hz0 : part z = none) (hc : Cov G g h z') : protE G part lam g s h z z' = some z' := by
  unfold protE
  rw [if_neg hz, if_pos ⟨hz0, hc⟩]

end PrepRound2

section PrepRound3

variable {V : Type} [Fintype V] {G : SimpleGraph V} {part : V → Option (Fin 4)} {lam : V → Fin 4}
  {Δ : ℕ}

/-- the private leaves carrying `s` or `h` -/
lemma card_privL (H : SwHyp G part lam Δ) {g : V → V → Fin Δ} (hc : Col G g) (s h : Fin Δ) :
    (univ.filter fun ℓ => ∃ u, part u = none ∧ Priv G part lam u ℓ ∧ (g u ℓ = s ∨ g u ℓ = h)).card ≤
      2 * (univ.filter fun u => part u = none).card := by
  have hsub : (univ.filter fun ℓ => ∃ u, part u = none ∧ Priv G part lam u ℓ ∧
      (g u ℓ = s ∨ g u ℓ = h)) ⊆ (univ.filter fun u => part u = none).biUnion
        (fun u => (univ.filter fun ℓ => G.Adj u ℓ ∧ g u ℓ = s) ∪
          (univ.filter fun ℓ => G.Adj u ℓ ∧ g u ℓ = h)) := by
    intro ℓ hℓ
    simp only [mem_filter, mem_univ, true_and] at hℓ
    obtain ⟨u, hu, hp, he⟩ := hℓ
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, mem_union]
    refine ⟨u, hu, ?_⟩
    rcases he with e | e
    · left; exact ⟨hp.1, e⟩
    · right; exact ⟨hp.1, e⟩
  refine (card_le_card hsub).trans ((card_biUnion_le).trans ?_)
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro u _
  refine (card_union_le _ _).trans ?_
  have e1 := card_Nc hc s u
  have e2 := card_Nc hc h u
  have b1 : (univ.filter fun ℓ => G.Adj u ℓ ∧ g u ℓ = s).card ≤ 1 := by
    rw [e1]; split_ifs <;> simp
  have b2 : (univ.filter fun ℓ => G.Adj u ℓ ∧ g u ℓ = h).card ≤ 1 := by
    rw [e2]; split_ifs <;> simp
  omega

end PrepRound3

section Move

variable {V : Type} [Fintype V] {G : SimpleGraph V} {part : V → Option (Fin 4)} {lam : V → Fin 4}
  {Δ : ℕ}

/-- the end of the prepared vertex `x` (itself, or its private leaf carrying `s`) -/
def endOf (G : SimpleGraph V) (part : V → Option (Fin 4)) (lam : V → Fin 4) (g : V → V → Fin Δ)
    (s : Fin Δ) (x : V) : V :=
  if hh : part x = none ∧ ∃ ℓ, Priv G part lam x ℓ ∧ g x ℓ = s then hh.2.choose else x

lemma endOf_spec (H : SwHyp G part lam Δ) {g : V → V → Fin Δ} {s : Fin Δ} {x : V}
    (hp : Prep G part lam g s x) :
    part (endOf G part lam g s x) = some (lam x) ∧
      (part x = none → Priv G part lam x (endOf G part lam g s x) ∧ g x (endOf G part lam g s x) = s) ∧
      (part x ≠ none → endOf G part lam g s x = x) := by
  by_cases hx : part x = none
  · have hh : part x = none ∧ ∃ ℓ, Priv G part lam x ℓ ∧ g x ℓ = s := ⟨hx, hp.1 hx⟩
    unfold endOf; rw [dif_pos hh]
    exact ⟨hh.2.choose_spec.1.2.2, fun _ => hh.2.choose_spec, fun h' => absurd hx h'⟩
  · have hh : ¬ (part x = none ∧ ∃ ℓ, Priv G part lam x ℓ ∧ g x ℓ = s) := fun h' => hx h'.1
    unfold endOf; rw [dif_neg hh]
    refine ⟨?_, fun h' => absurd h' hx, fun _ => rfl⟩
    cases hpx : part x with
    | none => exact absurd hpx hx
    | some l => rw [H.hlam x l hpx]

/-- the switched set of a move -/
def moveF (G : SimpleGraph V) (part : V → Option (Fin 4)) (lam : V → Fin 4) (x y : V) : V → Prop :=
  fun v => v = x ∨ v = y ∨ Priv G part lam x v ∨ Priv G part lam y v

lemma moveF_closed (H : SwHyp G part lam Δ) {g : V → V → Fin Δ} (hc : Col G g) {p s : Fin Δ}
    {x y : V} (hxy : G.Adj x y) (hl : lam x ≠ lam y) (he : g x y = p)
    (hpx : Prep G part lam g s x) (hpy : Prep G part lam g s y) {v w : V} (hvw : G.Adj v w)
    (hcol : g v w = p ∨ g v w = s) (hv : moveF G part lam x y v) : moveF G part lam x y w := by
  have key : ∀ {a b : V}, G.Adj a b → lam a ≠ lam b → g a b = p → Prep G part lam g s a →
      G.Adj a w → (g a w = p ∨ g a w = s) → w = b ∨ Priv G part lam a w := by
    intro a b hab hlab heab hpa haw hcw
    rcases hcw with e | e
    · left; exact hc.2 a w b haw hab (e.trans heab.symm)
    · right
      by_cases ha : part a = none
      · obtain ⟨ℓ, hℓ, heℓ⟩ := hpa.1 ha
        have : w = ℓ := hc.2 a w ℓ haw hℓ.1 (e.trans heℓ.symm)
        rw [this]; exact hℓ
      · exact absurd ⟨w, haw, e⟩ (hpa.2 ha)
  rcases hv with rfl | rfl | hv | hv
  · rcases key hxy hl he hpx hvw hcol with e | e
    · right; left; exact e
    · right; right; left; exact e
  · rcases key hxy.symm (Ne.symm hl) (by rw [hc.1 v x hxy.symm]; exact he) hpy hvw hcol with e | e
    · left; exact e
    · right; right; right; exact e
  · left; exact hv.2.1 w hvw
  · right; left; exact hv.2.1 w hvw

/-- **A move**: recolour the twin edge `xy` from `p` to the prepared colour `s` -/
theorem move (H : SwHyp G part lam Δ) {g : V → V → Fin Δ} (hc : Col G g) {p s : Fin Δ}
    (hps : p ≠ s) {x y : V} (hxy : G.Adj x y) (hl : lam x ≠ lam y) (he : g x y = p)
    (hpx : Prep G part lam g s x) (hpy : Prep G part lam g s y) :
    Col G (sw g p s (moveF G part lam x y)) ∧ ∀ c l,
      cnt G (sw g p s (moveF G part lam x y)) c (fun v => part v = some l) % 2 =
        (cnt G g c (fun v => part v = some l) +
          if (c = p ∨ c = s) ∧ (l = lam x ∨ l = lam y) then 1 else 0) % 2 := by
  set F := moveF G part lam x y with hF
  have hFc : ∀ v w, G.Adj v w → (g v w = p ∨ g v w = s) → (F v ↔ F w) := by
    intro v w hvw hcol
    constructor
    · exact moveF_closed H hc hxy hl he hpx hpy hvw hcol
    · apply moveF_closed H hc hxy hl he hpx hpy hvw.symm
      rw [hc.1 w v hvw.symm]; exact hcol
  have hcol := sw_col hc hFc
  refine ⟨hcol, ?_⟩
  obtain ⟨lx, sx1, sx2⟩ := endOf_spec H hpx
  obtain ⟨ly, sy1, sy2⟩ := endOf_spec H hpy
  obtain ⟨ex, hex⟩ : ∃ e, e = endOf G part lam g s x := ⟨_, rfl⟩
  obtain ⟨ey, hey⟩ : ∃ e, e = endOf G part lam g s y := ⟨_, rfl⟩
  rw [← hex] at lx sx1 sx2
  rw [← hey] at ly sy1 sy2
  have hxy' : x ≠ y := hxy.ne
  have hexy : ex ≠ ey := by
    intro h; apply hl
    have : part ex = part ey := by rw [h]
    rw [lx, ly] at this; exact Option.some_injective _ this
  have hendx : IsEnd G g p s ex := by
    by_cases hx : part x = none
    · obtain ⟨hp, hg⟩ := sx1 hx
      exact priv_end hc hps hp (Or.inl hg)
    · rw [sx2 hx]; exact Or.inl ⟨⟨y, hxy, he⟩, hpx.2 hx⟩
  have hendy : IsEnd G g p s ey := by
    by_cases hy : part y = none
    · obtain ⟨hp, hg⟩ := sy1 hy
      exact priv_end hc hps hp (Or.inl hg)
    · rw [sy2 hy]; exact Or.inl ⟨⟨x, hxy.symm, by rw [hc.1 y x hxy.symm]; exact he⟩, hpy.2 hy⟩
  set P : Finset V := {ex, ey}
  have hPe : ∀ v ∈ P, IsEnd G g p s v := by
    intro v hv; simp only [P, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hendx
    · exact hendy
  -- every switched vertex other than the two ends sees both or neither colour
  have hnon : ∀ v, F v → v ∉ P → ¬ IsEnd G g p s v := by
    intro v hv hvP hend
    simp only [P, mem_insert, mem_singleton, not_or] at hvP
    have hcov_x : ∀ {a b : V}, G.Adj a b → g a b = p → Prep G part lam g s a →
        endOf G part lam g s a ≠ v → (a = v ∨ Priv G part lam a v) → lam a ≠ lam b → v ≠ b → False := by
      intro a b hab heab hpa hne hav hlab hvb
      obtain ⟨la, sa1, sa2⟩ := endOf_spec H hpa
      by_cases ha : part a = none
      · obtain ⟨ℓ, hℓ, heℓ⟩ := hpa.1 ha
        rcases hav with rfl | hav
        · exact (hend.elim (fun h' => h'.2 ⟨ℓ, hℓ.1, heℓ⟩) (fun h' => h'.2 ⟨b, hab, heab⟩))
        · -- `v` is a private leaf of `a`: its colour is `p` or `s`
          have hvcol : g a v = p ∨ g a v = s := by
            rcases hend with ⟨h1, _⟩ | ⟨h1, _⟩
            · left; exact (priv_cov hc hav p).1 h1
            · right; exact (priv_cov hc hav s).1 h1
          rcases hvcol with e | e
          · exact hvb (hc.2 a v b hav.1 hab (e.trans heab.symm))
          · obtain ⟨hp', hg'⟩ := sa1 ha
            exact hne (hc.2 a _ v hp'.1 hav.1 (hg'.trans e.symm))
      · rcases hav with rfl | hav
        · exact hne (sa2 ha)
        · have hvcol : g a v = p ∨ g a v = s := by
            rcases hend with ⟨h1, _⟩ | ⟨h1, _⟩
            · left; exact (priv_cov hc hav p).1 h1
            · right; exact (priv_cov hc hav s).1 h1
          rcases hvcol with e | e
          · exact hvb (hc.2 a v b hav.1 hab (e.trans heab.symm))
          · exact hpa.2 ha ⟨v, hav.1, e⟩
    rcases hv with rfl | rfl | hv | hv
    · exact hcov_x hxy he hpx (by rw [← hex]; exact Ne.symm hvP.1) (Or.inl rfl) hl hxy'
    · exact hcov_x hxy.symm (by rw [hc.1 v x hxy.symm]; exact he) hpy (by rw [← hey]; exact Ne.symm hvP.2) (Or.inl rfl)
        (Ne.symm hl) hxy'.symm
    · exact hcov_x hxy he hpx (by rw [← hex]; exact Ne.symm hvP.1) (Or.inr hv) hl
        (fun e => hl (by rw [← e]; exact (priv_lam H hv).symm))
    · exact hcov_x hxy.symm (by rw [hc.1 y x hxy.symm]; exact he) hpy (by rw [← hey]; exact Ne.symm hvP.2) (Or.inr hv)
        (Ne.symm hl) (fun e => hl (by rw [← e]; exact priv_lam H hv))
  have hFP : ∀ v ∈ P, F v := by
    intro v hv; simp only [P, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · by_cases hx : part x = none
      · right; right; left; exact (sx1 hx).1
      · left; exact sx2 hx
    · by_cases hy : part y = none
      · right; right; right; exact (sy1 hy).1
      · right; left; exact sy2 hy
  have hcov : ∀ c v, Cov G (sw g p s F) c v ↔
      (if v ∈ P then Cov G g (Equiv.swap p s c) v else Cov G g c v) := by
    intro c v
    rw [sw_cov]
    by_cases hvP : v ∈ P
    · rw [if_pos (hFP v hvP), if_pos hvP]
    · rw [if_neg hvP]
      split_ifs with hFv
      · exact cov_swap_of_nonend (hnon v hFv hvP) c
      · rfl
  intro c l
  have hpar : {v | part v = some l ∧ Cov G (sw g p s F) c v}.ncard % 2 =
      ({v | part v = some l ∧ Cov G g c v}.ncard +
        (if c = p ∨ c = s then (P.filter (fun v => part v = some l)).card else 0)) % 2 := by
    convert parity_swap P hPe hcov (fun v => part v = some l) c using 4
    simp only [Finset.card_filter]
    exact sum_congr rfl (fun x _ => by split_ifs <;> rfl)
  show {v | part v = some l ∧ Cov G (sw g p s F) c v}.ncard % 2 =
    ({v | part v = some l ∧ Cov G g c v}.ncard + _) % 2
  rw [hpar]
  have hPc : (P.filter (fun v => part v = some l)).card =
      (if lam x = l then 1 else 0) + (if lam y = l then 1 else 0) := by
    simp only [P]
    rw [Finset.filter_insert, Finset.filter_singleton, lx, ly]
    by_cases h1 : lam x = l <;> by_cases h2 : lam y = l <;> simp [h1, h2, hexy]
  rw [hPc]
  by_cases hc' : c = p ∨ c = s
  · have hlxy : ¬ (lam x = l ∧ lam y = l) := fun h' => hl (h'.1.trans h'.2.symm)
    by_cases h1 : lam x = l <;> by_cases h2 : lam y = l <;> simp_all [eq_comm]
  · simp [hc']

lemma twin_disj {g : V → V → Fin Δ} (hc : Col G g) {x1 y1 x2 y2 : V} {i j : Fin 4} {p : Fin Δ}
    (hij : i ≠ j) (a1 : G.Adj x1 y1) (a2 : G.Adj x2 y2) (l1 : lam x1 = i) (l2 : lam y1 = j)
    (l3 : lam x2 = i) (l4 : lam y2 = j) (e1 : g x1 y1 = p) (e2 : g x2 y2 = p)
    (hne : (x1, y1) ≠ (x2, y2)) : x2 ≠ x1 ∧ x2 ≠ y1 ∧ y2 ≠ x1 ∧ y2 ≠ y1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl
    exact hne (by rw [hc.2 x2 y1 y2 a1 a2 (e1.trans e2.symm)])
  · intro h; rw [h] at l3; exact hij (l3.symm.trans l2)
  · intro h; rw [h] at l4; exact hij (l1.symm.trans l4)
  · rintro rfl
    have := hc.2 y2 x2 x1 a2.symm a1.symm (by rw [hc.1 y2 x2 a2.symm, hc.1 y2 x1 a1.symm, e1, e2])
    exact hne (by rw [this])

/-- **Toggle along a prepared twin**: the parities `(i,b), (j,b), (i,c), (j,c)` change -/
theorem toggle_twin (H : SwHyp G part lam Δ) {g : V → V → Fin Δ} (hc : Col G g) {b c p : Fin Δ}
    (hbc : b ≠ c) (hpb : p ≠ b) (hpc : p ≠ c) {x1 y1 x2 y2 : V} {i j : Fin 4} (hij : i ≠ j)
    (a1 : G.Adj x1 y1) (a2 : G.Adj x2 y2) (l1 : lam x1 = i) (l2 : lam y1 = j)
    (l3 : lam x2 = i) (l4 : lam y2 = j) (e1 : g x1 y1 = p) (e2 : g x2 y2 = p)
    (hne : (x1, y1) ≠ (x2, y2))
    (p1 : Prep G part lam g b x1) (p2 : Prep G part lam g b y1)
    (p3 : Prep G part lam g c x2) (p4 : Prep G part lam g c y2) :
    ∃ g', Col G g' ∧ ∀ c' l, cnt G g' c' (fun v => part v = some l) % 2 =
      (cnt G g c' (fun v => part v = some l) +
        if (c' = b ∨ c' = c) ∧ (l = i ∨ l = j) then 1 else 0) % 2 := by
  have hl1 : lam x1 ≠ lam y1 := by rw [l1, l2]; exact hij
  have hl2 : lam x2 ≠ lam y2 := by rw [l3, l4]; exact hij
  obtain ⟨d1, d2, d3, d4⟩ := twin_disj hc hij a1 a2 l1 l2 l3 l4 e1 e2 hne
  obtain ⟨hcol1, hpar1⟩ := move H hc hpb a1 hl1 e1 p1 p2
  set F1 := moveF G part lam x1 y1
  set g1 := sw g p b F1
  have hnF : ∀ v, (v = x2 ∨ v = y2) → ¬ F1 v := by
    intro v hv hF
    rcases hF with h | h | h | h
    · rcases hv with rfl | rfl
      · exact d1 h
      · exact d3 h
    · rcases hv with rfl | rfl
      · exact d2 h
      · exact d4 h
    · rcases hv with rfl | rfl
      · have := h.2.1 y2 a2
        exact d3 this
      · have := priv_lam H h; rw [l1, l4] at this; exact hij this.symm
    · rcases hv with rfl | rfl
      · have := priv_lam H h; rw [l3, l2] at this; exact hij this
      · have := h.2.1 x2 a2.symm
        exact d2 this
  have hkeep : ∀ v, ¬ F1 v → ∀ w, g1 v w = g v w := by
    intro v hv w; simp only [g1, sw, if_neg hv]
  have hcovkeep : ∀ v, ¬ F1 v → ∀ c', Cov G g1 c' v ↔ Cov G g c' v := by
    intro v hv c'
    simp only [Cov, hkeep v hv]
  have hprep : ∀ v, (v = x2 ∨ v = y2) → Prep G part lam g c v → Prep G part lam g1 c v := by
    intro v hv hp
    refine ⟨fun hu => ?_, fun hu => ?_⟩
    · obtain ⟨ℓ, hℓ, he⟩ := hp.1 hu
      exact ⟨ℓ, hℓ, by rw [hkeep v (hnF v hv)]; exact he⟩
    · rw [hcovkeep v (hnF v hv)]; exact hp.2 hu
  have e2' : g1 x2 y2 = p := by rw [hkeep x2 (hnF x2 (Or.inl rfl))]; exact e2
  obtain ⟨hcol2, hpar2⟩ := move H hcol1 hpc a2 hl2 e2' (hprep x2 (Or.inl rfl) p3)
    (hprep y2 (Or.inr rfl) p4)
  refine ⟨_, hcol2, fun c' l => ?_⟩
  rw [hpar2 c' l, Nat.add_mod, hpar1 c' l, l1, l2, l3, l4]
  by_cases hl : l = i ∨ l = j
  · by_cases h1 : c' = p
    · subst h1; simp [hl, hpb, hpc]; omega
    · by_cases h2 : c' = b
      · subst h2; simp [hl, hbc, h1]
      · by_cases h3 : c' = c
        · subst h3; simp [hl, h1, h2]
        · simp [h1, h2, h3]
  · simp [hl]

end Move

section Marked

variable {V : Type} [Fintype V] {G : SimpleGraph V} {part : V → Option (Fin 4)} {lam : V → Fin 4}
  {Δ : ℕ}

/-- the darts from label `i` to label `j` (labels read off `lam`) -/
def darts (G : SimpleGraph V) (lam : V → Fin 4) (i j : Fin 4) : Finset (V × V) :=
  univ.filter fun d => G.Adj d.1 d.2 ∧ lam d.1 = i ∧ lam d.2 = j

/-- the darts of colour `p` -/
def dartsC (G : SimpleGraph V) (lam : V → Fin 4) (g : V → V → Fin Δ) (i j : Fin 4) (p : Fin Δ) :
    Finset (V × V) :=
  (darts G lam i j).filter fun d => g d.1 d.2 = p

lemma card_dartsC_le {g : V → V → Fin Δ} (hc : Col G g) (i j : Fin 4) (p : Fin Δ) :
    (dartsC G lam g i j p).card ≤ covn G g p := by
  unfold covn
  rw [← card_filter_eq_ncard]
  apply card_le_card_of_injOn Prod.fst
  · intro d hd
    rw [mem_coe] at hd
    simp only [dartsC, darts, mem_filter, mem_univ, true_and] at hd
    rw [coe_filter]
    exact ⟨mem_univ _, d.2, hd.1.1, hd.2⟩
  · intro d hd d' hd' he
    rw [mem_coe] at hd hd'
    simp only [dartsC, darts, mem_filter, mem_univ, true_and] at hd hd'
    have : d.2 = d'.2 := hc.2 d.1 d.2 d'.2 hd.1.1 (he ▸ hd'.1.1) (by rw [hd.2, he, hd'.2])
    exact Prod.ext he this

/-- the `n`-th dart of colour `p` -/
def dartN (G : SimpleGraph V) (lam : V → Fin 4) (g : V → V → Fin Δ) (i j : Fin 4) (d0 : V × V)
    (p : Fin Δ) (n : ℕ) : V × V :=
  if h : n < (dartsC G lam g i j p).card then ((dartsC G lam g i j p).equivFin.symm ⟨n, h⟩).1 else d0

lemma dartN_mem {g : V → V → Fin Δ} {i j : Fin 4} {d0 : V × V} {p : Fin Δ} {n : ℕ}
    (h : n < (dartsC G lam g i j p).card) : dartN G lam g i j d0 p n ∈ dartsC G lam g i j p := by
  unfold dartN; rw [dif_pos h]; exact ((dartsC G lam g i j p).equivFin.symm ⟨n, h⟩).2

lemma dartN_inj {g : V → V → Fin Δ} {i j : Fin 4} {d0 : V × V} {p p' : Fin Δ} {n n' : ℕ}
    (h : n < (dartsC G lam g i j p).card) (h' : n' < (dartsC G lam g i j p').card)
    (he : dartN G lam g i j d0 p n = dartN G lam g i j d0 p' n') : p = p' ∧ n = n' := by
  have m1 := dartN_mem h (d0 := d0)
  have m2 := dartN_mem h' (d0 := d0)
  have hp : p = p' := by
    simp only [dartsC, mem_filter] at m1 m2
    rw [← m1.2, ← m2.2, he]
  subst hp
  refine ⟨rfl, ?_⟩
  unfold dartN at he
  rw [dif_pos h, dif_pos h'] at he
  have := (dartsC G lam g i j p).equivFin.symm.injective (Subtype.ext he)
  exact congrArg Fin.val this

end Marked

end

end OverfullExplicit.Leaves.RepairA
