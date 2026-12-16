import Mathlib
import OverfullExplicit.Vendor.Vizing

namespace OverfullExplicit.Leaves.B1

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

open Finset

namespace B1

/-! ## Part I: abstract trail combinatorics

Slots `x : X` come in pairs `x, ι x` (the two ends of a Kempe path). Each slot has a label `ℓ x`
and a sign `σ x`.  A join of an arrival slot `y` and a departure slot `z` is valid if both lie at
the same label and, at *signed* labels (`sg`), have opposite signs. -/

section Trails

variable {X Λ : Type*} [DecidableEq X] [DecidableEq Λ]
  (ι : X → X) (ℓ : X → Λ) (σ : X → ℤ) (sg : Λ → Prop)

def Jn (y z : X) : Prop := ℓ y = ℓ z ∧ (sg (ℓ y) → σ y + σ z = 0)

structure OT (T : Finset X) (x : ℕ → X) (m : ℕ) : Prop where
  mem : ∀ j < m, x j ∈ T
  dist : ∀ j < m, ∀ j' < m, j ≠ j' → x j ≠ x j' ∧ x j ≠ ι (x j')
  chain : ∀ j, j + 1 < m → Jn ℓ σ sg (ι (x j)) (x (j + 1))

structure Good (T : Finset X) : Prop where
  cl : ∀ x ∈ T, ι x ∈ T
  inv : ∀ x ∈ T, ι (ι x) = x
  ne : ∀ x ∈ T, ι x ≠ x
  sgn : ∀ x ∈ T, sg (ℓ x) → σ x = 1 ∨ σ x = -1

def Bal (T : Finset X) : Prop :=
  (∀ o, Even (T.filter (fun z => ℓ z = o)).card) ∧
  ∀ o, sg o → ∑ z ∈ T.filter (fun z => ℓ z = o), σ z = 0

def Used (x : ℕ → X) (m : ℕ) : Finset X :=
  (range m).image x ∪ (range m).image (fun j => ι (x j))

variable {ι ℓ σ sg}

omit [DecidableEq Λ] in
lemma used_sum {T : Finset X} (hG : Good ι ℓ σ sg T) {x : ℕ → X} {m : ℕ}
    (ot : OT ι ℓ σ sg T x m) {M : Type*} [AddCommMonoid M] (g : X → M) :
    ∑ z ∈ Used ι x m, g z = ∑ j ∈ range m, (g (x j) + g (ι (x j))) := by
  unfold Used
  rw [sum_union, sum_image, sum_image, sum_add_distrib]
  · intro j hj j' hj' h
    by_contra hne
    have h1 := ot.dist j (by simpa using hj) j' (by simpa using hj') hne
    apply h1.1
    have := congrArg ι h
    simpa [hG.inv _ (ot.mem j (by simpa using hj)), hG.inv _ (ot.mem j' (by simpa using hj'))] using this
  · intro j hj j' hj' h
    by_contra hne
    exact (ot.dist j (by simpa using hj) j' (by simpa using hj') hne).1 h
  · rw [Finset.disjoint_left]
    intro z hz hz'
    simp only [mem_image, mem_range] at hz hz'
    obtain ⟨j, hj, rfl⟩ := hz
    obtain ⟨j', hj', hjj⟩ := hz'
    by_cases h : j = j'
    · subst h
      exact hG.ne _ (ot.mem j hj) hjj
    · exact (ot.dist j hj j' hj' h).2 hjj.symm

omit [DecidableEq Λ] in
lemma used_sub {T : Finset X} (hG : Good ι ℓ σ sg T) {x : ℕ → X} {m : ℕ}
    (ot : OT ι ℓ σ sg T x m) : Used ι x m ⊆ T := by
  intro z hz
  simp only [Used, mem_union, mem_image, mem_range] at hz
  rcases hz with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · exact ot.mem j hj
  · exact hG.cl _ (ot.mem j hj)

lemma step {T : Finset X} (hG : Good ι ℓ σ sg T) (hB : Bal ℓ σ sg T) {x : ℕ → X} {m : ℕ}
    (ot : OT ι ℓ σ sg T x m) (hm : 1 ≤ m) :
    Jn ℓ σ sg (ι (x (m - 1))) (x 0) ∨
      ∃ z ∈ T, z ∉ Used ι x m ∧ Jn ℓ σ sg (ι (x (m - 1))) z := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  by_contra hcon
  push Not at hcon
  obtain ⟨hcl, hext⟩ := hcon
  have hxm : x m' ∈ T := ot.mem m' (by omega)
  have hyT : ι (x m') ∈ T := hG.cl _ hxm
  have hx0 : x 0 ∈ T := ot.mem 0 (by omega)
  have hsub := used_sub hG ot
  have hdecomp : ∀ (g : X → ℤ), ∑ z ∈ T, g z =
      ∑ z ∈ Used ι x (m' + 1), g z + ∑ z ∈ T \ Used ι x (m' + 1), g z := by
    intro g
    rw [add_comm, sum_sdiff hsub]
  have hused : ∀ g : X → ℤ, ∑ z ∈ Used ι x (m' + 1), g z =
      g (x 0) + ∑ j ∈ range m', (g (x (j + 1)) + g (ι (x j))) + g (ι (x m')) := by
    intro g
    rw [used_sum hG ot, sum_add_distrib, sum_range_succ' (fun j => g (x j)) m',
      sum_range_succ (fun j => g (ι (x j))) m', sum_add_distrib]
    ring
  set y := ι (x m') with hy
  set o := ℓ y with ho
  by_cases hsg : sg o
  · -- signed label
    set g : X → ℤ := fun z => if ℓ z = o then σ z else 0 with hg
    have hnet : ∑ z ∈ T, g z = 0 := by
      simp only [hg]
      rw [← sum_filter]
      exact hB.2 o hsg
    have hσy : σ y = 1 ∨ σ y = -1 := hG.sgn y hyT hsg
    have hrem : ∑ z ∈ T \ Used ι x (m' + 1), g z =
        σ y * (((T \ Used ι x (m' + 1)).filter (fun z => ℓ z = o)).card : ℤ) := by
      have : ∀ z ∈ T \ Used ι x (m' + 1), g z = if ℓ z = o then σ y else 0 := by
        intro z hz
        rw [mem_sdiff] at hz
        simp only [hg]
        by_cases hzo : ℓ z = o
        · simp only [hzo, if_true]
          have hn := hext z hz.1 hz.2
          have hσz : σ z = 1 ∨ σ z = -1 := hG.sgn z hz.1 (by rw [hzo]; exact hsg)
          have : ¬ (σ y + σ z = 0) := by
            intro h0
            apply hn
            exact ⟨by rw [← ho, hzo], fun _ => h0⟩
          rcases hσy with h | h <;> rcases hσz with h' | h' <;> simp_all
        · simp [hzo]
      rw [sum_congr rfl this, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    have hpair : ∀ j ∈ range m', g (x (j + 1)) + g (ι (x j)) = 0 := by
      intro j hj
      rw [mem_range] at hj
      obtain ⟨hl, hs⟩ := ot.chain j (by omega)
      simp only [hg]
      by_cases h : ℓ (ι (x j)) = o
      · have h2 : ℓ (x (j + 1)) = o := by rw [← hl]; exact h
        simp only [h, h2, if_true]
        have := hs (by rw [h]; exact hsg)
        linarith
      · have h2 : ¬ ℓ (x (j + 1)) = o := by rw [← hl]; exact h
        simp [h, h2]
    have heq := hdecomp g
    rw [hnet, hrem, hused g, sum_eq_zero hpair] at heq
    have hgy : g y = σ y := by simp only [hg]; exact if_pos ho.symm
    rw [hgy] at heq
    have hc : (0 : ℤ) ≤ (((T \ Used ι x (m' + 1)).filter (fun z => ℓ z = o)).card : ℤ) := Int.natCast_nonneg _
    generalize (((T \ Used ι x (m' + 1)).filter (fun z => ℓ z = o)).card : ℤ) = c at heq hc
    by_cases h0 : ℓ (x 0) = o
    · have hσx : σ (x 0) = 1 ∨ σ (x 0) = -1 := hG.sgn _ hx0 (by rw [h0]; exact hsg)
      apply hcl
      refine ⟨by rw [← ho, h0], fun _ => ?_⟩
      simp only [hg, h0, if_true] at heq
      rcases hσy with h | h <;> rcases hσx with h' | h' <;> rw [h, h'] at heq <;> rw [h, h'] <;>
        nlinarith
    · simp only [hg, h0, if_false] at heq
      rcases hσy with h | h <;> rw [h] at heq <;> nlinarith
  · -- unsigned label
    set g : X → ℤ := fun z => if ℓ z = o then 1 else 0 with hg
    have hev : Even (∑ z ∈ T, g z) := by
      have := (hB.1 o)
      have h2 : ∑ z ∈ T, g z = ((T.filter (fun z => ℓ z = o)).card : ℤ) := by
        simp only [hg, Finset.sum_boole]
      rw [h2]
      exact_mod_cast this
    have hrem : ∑ z ∈ T \ Used ι x (m' + 1), g z = 0 := by
      apply sum_eq_zero
      intro z hz
      rw [mem_sdiff] at hz
      simp only [hg]
      by_cases hzo : ℓ z = o
      · exfalso
        exact hext z hz.1 hz.2 ⟨by rw [← ho, hzo], fun h => absurd h hsg⟩
      · simp [hzo]
    have hpair : ∀ j ∈ range m', g (x (j + 1)) + g (ι (x j)) = 2 * g (ι (x j)) := by
      intro j hj
      rw [mem_range] at hj
      obtain ⟨hl, hs⟩ := ot.chain j (by omega)
      simp only [hg, ← hl]
      split_ifs <;> simp
    have hgy : g y = 1 := by simp only [hg]; exact if_pos ho.symm
    have hg0 : g (x 0) = 0 ∨ g (x 0) = 1 := by
      simp only [hg]; split_ifs <;> simp
    have heq := hdecomp g
    rw [hrem, hused g, sum_congr rfl hpair, ← mul_sum, hgy] at heq
    rw [add_zero] at heq
    rw [heq] at hev
    obtain ⟨r, hr⟩ := hev
    have h0 : g (x 0) = 1 := by
      rcases hg0 with h | h
      · exfalso; rw [h] at hr; omega
      · exact h
    have h0' : ℓ (x 0) = o := by
      by_contra hne
      simp [hg, hne] at h0
    apply hcl
    exact ⟨by rw [← ho, h0'], fun h => absurd h hsg⟩

def CT (ι : X → X) (ℓ : X → Λ) (σ : X → ℤ) (sg : Λ → Prop) (T : Finset X) (x : ℕ → X) (m : ℕ) : Prop :=
  OT ι ℓ σ sg T x m ∧ 1 ≤ m ∧ Jn ℓ σ sg (ι (x (m - 1))) (x 0)

lemma exists_closed {T : Finset X} (hG : Good ι ℓ σ sg T) (hB : Bal ℓ σ sg T)
    (hne : T.Nonempty) : ∃ x m, CT ι ℓ σ sg T x m := by
  obtain ⟨z0, hz0⟩ := hne
  have key : ∀ r, ∀ (x : ℕ → X) (m : ℕ), (T \ Used ι x m).card = r → OT ι ℓ σ sg T x m → 1 ≤ m →
      ∃ x m, CT ι ℓ σ sg T x m := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro x m hr ot hm
      rcases step hG hB ot hm with h | ⟨z, hzT, hzU, hj⟩
      · exact ⟨x, m, ot, hm, h⟩
      · set x' : ℕ → X := fun j => if j = m then z else x j with hx'
        have hx'm : x' m = z := by simp [hx']
        have hx'lt : ∀ j, j < m → x' j = x j := by
          intro j hj; simp [hx', Nat.ne_of_lt hj]
        have hzι : ι z ∈ T := hG.cl z hzT
        have ot' : OT ι ℓ σ sg T x' (m + 1) := by
          refine ⟨?_, ?_, ?_⟩
          · intro j hj
            by_cases h : j = m
            · subst h; rw [hx'm]; exact hzT
            · rw [hx'lt j (by omega)]; exact ot.mem j (by omega)
          · intro j hj j' hj' hne
            by_cases h1 : j = m
            · subst h1
              have h2 : j' < j := by omega
              rw [hx'm, hx'lt j' h2]
              constructor
              · intro h; apply hzU
                simp only [Used, mem_union, mem_image, mem_range]
                exact Or.inl ⟨j', h2, h.symm⟩
              · intro h; apply hzU
                simp only [Used, mem_union, mem_image, mem_range]
                exact Or.inr ⟨j', h2, h.symm⟩
            · by_cases h2 : j' = m
              · subst h2
                have h1' : j < j' := by omega
                rw [hx'm, hx'lt j h1']
                constructor
                · intro h; apply hzU
                  simp only [Used, mem_union, mem_image, mem_range]
                  exact Or.inl ⟨j, h1', h⟩
                · intro h; apply hzU
                  simp only [Used, mem_union, mem_image, mem_range]
                  refine Or.inr ⟨j, h1', ?_⟩
                  have := congrArg ι h
                  rw [hG.inv _ hzT] at this
                  exact this
              · rw [hx'lt j (by omega), hx'lt j' (by omega)]
                exact ot.dist j (by omega) j' (by omega) hne
          · intro j hjj
            by_cases h : j + 1 = m
            · have hj' : j = m - 1 := by omega
              subst hj'
              rw [hx'lt (m - 1) (by omega), h, hx'm]
              exact hj
            · rw [hx'lt j (by omega), hx'lt (j + 1) (by omega)]
              exact ot.chain j (by omega)
        have hsub1 : Used ι x m ⊆ Used ι x' (m + 1) := by
          intro w hw
          simp only [Used, mem_union, mem_image, mem_range] at hw ⊢
          rcases hw with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
          · exact Or.inl ⟨j, by omega, hx'lt j hj⟩
          · exact Or.inr ⟨j, by omega, by rw [hx'lt j hj]⟩
        have hz' : z ∈ Used ι x' (m + 1) := by
          simp only [Used, mem_union, mem_image, mem_range]
          exact Or.inl ⟨m, by omega, hx'm⟩
        have hlt : (T \ Used ι x' (m + 1)).card < r := by
          rw [← hr]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset (sdiff_subset_sdiff (subset_refl T) hsub1)]
          exact ⟨z, by simp [hzT, hzU], by simp [hz']⟩
        exact ih _ hlt x' (m + 1) rfl ot' (by omega)
  exact key _ (fun _ => z0) 1 rfl
    ⟨fun j hj => by simpa using hz0, fun j hj j' hj' h => by omega, fun j hj => by omega⟩ le_rfl

/-- Cyclic reindexing of a closed trail. -/
lemma cyc_sum {T : Finset X} {x : ℕ → X} {m : ℕ} (ct : CT ι ℓ σ sg T x m)
    (Φ Ψ : X → ℤ) (h : ∀ y z, Jn ℓ σ sg y z → Φ z = Ψ y) :
    ∑ j ∈ range m, Φ (x j) = ∑ j ∈ range m, Ψ (ι (x j)) := by
  obtain ⟨ot, hm, hcl⟩ := ct
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hcl
  rw [sum_range_succ' (fun j => Φ (x j)) m', sum_range_succ (fun j => Ψ (ι (x j))) m']
  have : ∑ j ∈ range m', Φ (x (j + 1)) = ∑ j ∈ range m', Ψ (ι (x j)) := by
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    exact h _ _ (ot.chain j (by omega))
  rw [this, h _ _ hcl]

lemma shortcut {T : Finset X} {x : ℕ → X} {m : ℕ} (ct : CT ι ℓ σ sg T x m) {p q : ℕ}
    (hpq : p < q) (hq : q < m) (hl : ℓ (ι (x p)) = ℓ (ι (x q)))
    (hs : sg (ℓ (ι (x p))) → σ (ι (x p)) = σ (ι (x q))) :
    CT ι ℓ σ sg T (fun t => x (p + 1 + t)) (q - p) := by
  obtain ⟨ot, hm, hcl⟩ := ct
  refine ⟨⟨?_, ?_, ?_⟩, by omega, ?_⟩
  · intro j hj; exact ot.mem _ (by omega)
  · intro j hj j' hj' hne
    exact ot.dist _ (by omega) _ (by omega) (by omega)
  · intro j hj
    have := ot.chain (p + 1 + j) (by omega)
    simpa [add_assoc] using this
  · have hc := ot.chain p (by omega)
    have hqq : p + 1 + (q - p - 1) = q := by omega
    simp only [hqq]
    obtain ⟨hl1, hs1⟩ := hc
    refine ⟨by rw [← hl1]; exact hl.symm, fun hsg => ?_⟩
    have h2 := hs1 (by rw [hl]; exact hsg)
    have h3 := hs (by rw [hl]; exact hsg)
    linarith

lemma visit_inj {T : Finset X} {x : ℕ → X} {m : ℕ} (ct : CT ι ℓ σ sg T x m)
    (hmin : ∀ x' m', CT ι ℓ σ sg T x' m' → m ≤ m') {p q : ℕ} (hpq : p < q) (hq : q < m)
    (hl : ℓ (ι (x p)) = ℓ (ι (x q)))
    (hs : sg (ℓ (ι (x p))) → σ (ι (x p)) = σ (ι (x q))) : False := by
  have h := hmin _ _ (shortcut ct hpq hq hl hs)
  omega

lemma min_closed {T : Finset X} (hG : Good ι ℓ σ sg T) (hB : Bal ℓ σ sg T)
    (hne : T.Nonempty) :
    ∃ x m, CT ι ℓ σ sg T x m ∧ ∀ x' m', CT ι ℓ σ sg T x' m' → m ≤ m' := by
  classical
  obtain ⟨x, m, h⟩ := exists_closed hG hB hne
  have hex : ∃ m, ∃ x, CT ι ℓ σ sg T x m := ⟨m, x, h⟩
  obtain ⟨x, hx⟩ := Nat.find_spec hex
  exact ⟨x, Nat.find hex, hx, fun x' m' h' => Nat.find_min' hex ⟨x', h'⟩⟩

lemma extraction [DecidablePred sg] {T : Finset X} (hG : Good ι ℓ σ sg T) (hB : Bal ℓ σ sg T)
    (hne : T.Nonempty) :
    ∃ P ⊆ T, P.Nonempty ∧ (∀ z ∈ P, ι z ∈ P) ∧ Bal ℓ σ sg P ∧
      ∀ o, (P.filter (fun z => ℓ z = o)).card ≤ if sg o then 4 else 2 := by
  obtain ⟨x, m, ct, hmin⟩ := min_closed hG hB hne
  have ot := ct.1
  have hm : 1 ≤ m := ct.2.1
  have hcount : ∀ o, (((Used ι x m).filter (fun z => ℓ z = o)).card : ℤ) =
      2 * ∑ j ∈ range m, (if ℓ (ι (x j)) = o then (1 : ℤ) else 0) := by
    intro o
    rw [← Finset.sum_boole, used_sum hG ot, sum_add_distrib,
      cyc_sum ct (fun z => if ℓ z = o then (1 : ℤ) else 0) (fun z => if ℓ z = o then (1 : ℤ) else 0)
        (fun y z h => by simp only [h.1]), two_mul]
  have hnet : ∀ o, sg o → ∑ z ∈ (Used ι x m).filter (fun z => ℓ z = o), σ z = 0 := by
    intro o hso
    rw [sum_filter, used_sum hG ot, sum_add_distrib]
    rw [cyc_sum ct (fun z => if ℓ z = o then σ z else 0) (fun z => -(if ℓ z = o then σ z else 0))
      (fun y z h => by
        obtain ⟨h1, h2⟩ := h
        by_cases hyo : ℓ y = o
        · have hzo : ℓ z = o := by rw [← h1]; exact hyo
          simp only [hyo, hzo, if_true]
          have := h2 (by rw [hyo]; exact hso)
          linarith
        · have hzo : ¬ ℓ z = o := by rw [← h1]; exact hyo
          simp [hyo, hzo]), sum_neg_distrib]
    ring
  have hVn : ∀ o, ((range m).filter (fun j => ℓ (ι (x j)) = o)).card =
      ∑ j ∈ range m, (if ℓ (ι (x j)) = o then 1 else 0) := by
    intro o; exact Finset.card_filter _ _
  have hV1 : ∀ o, ¬ sg o → ((range m).filter (fun j => ℓ (ι (x j)) = o)).card ≤ 1 := by
    intro o hso
    apply Finset.card_le_one.2
    intro a ha b hb
    simp only [mem_filter, mem_range] at ha hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact visit_inj ct hmin h hb.1 (by rw [ha.2, hb.2]) (fun hs => (hso (ha.2 ▸ hs)).elim)
    · exact visit_inj ct hmin h ha.1 (by rw [ha.2, hb.2]) (fun hs => (hso (hb.2 ▸ hs)).elim)
  have hV2 : ∀ o, sg o → ((range m).filter (fun j => ℓ (ι (x j)) = o)).card ≤ 2 := by
    intro o hso
    have h2 : ((range m).filter (fun j => ℓ (ι (x j)) = o)).card ≤ ({1, -1} : Finset ℤ).card := by
      apply Finset.card_le_card_of_injOn (fun j => σ (ι (x j)))
      · intro j hj
        simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hj
        have := hG.sgn (ι (x j)) (hG.cl _ (ot.mem j hj.1)) (by rw [hj.2]; exact hso)
        simpa using this
      · intro a ha b hb heq
        simp only [coe_filter, mem_range, Set.mem_setOf_eq] at ha hb
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact visit_inj ct hmin h hb.1 (by rw [ha.2, hb.2]) (fun _ => heq)
        · exact visit_inj ct hmin h ha.1 (by rw [ha.2, hb.2]) (fun _ => heq.symm)
    simpa using h2
  refine ⟨Used ι x m, used_sub hG ot, ⟨x 0, ?_⟩, ?_, ⟨?_, hnet⟩, ?_⟩
  · simp only [Used, mem_union, mem_image, mem_range]
    exact Or.inl ⟨0, by omega, rfl⟩
  · intro z hz
    simp only [Used, mem_union, mem_image, mem_range] at hz ⊢
    rcases hz with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · exact Or.inr ⟨j, hj, rfl⟩
    · exact Or.inl ⟨j, hj, (hG.inv _ (ot.mem j hj)).symm⟩
  · intro o
    have h := hcount o
    have h' : ((Used ι x m).filter (fun z => ℓ z = o)).card =
        2 * ((range m).filter (fun j => ℓ (ι (x j)) = o)).card := by
      rw [hVn]; exact_mod_cast h
    rw [h']
    exact ⟨_, by ring⟩
  · intro o
    have h := hcount o
    have h' : ((Used ι x m).filter (fun z => ℓ z = o)).card =
        2 * ((range m).filter (fun j => ℓ (ι (x j)) = o)).card := by
      rw [hVn]; exact_mod_cast h
    rw [h']
    by_cases hso : sg o
    · rw [if_pos hso]; have := hV2 o hso; omega
    · rw [if_neg hso]; have := hV1 o hso; omega

lemma good_sdiff {T P : Finset X} (hG : Good ι ℓ σ sg T) (hP : P ⊆ T) (hcl : ∀ z ∈ P, ι z ∈ P) :
    Good ι ℓ σ sg (T \ P) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [mem_sdiff] at hz ⊢
    refine ⟨hG.cl z hz.1, fun h => hz.2 ?_⟩
    have := hcl _ h
    rwa [hG.inv z hz.1] at this
  · intro z hz; exact hG.inv z (mem_sdiff.1 hz).1
  · intro z hz; exact hG.ne z (mem_sdiff.1 hz).1
  · intro z hz; exact hG.sgn z (mem_sdiff.1 hz).1

lemma bal_sdiff {T P : Finset X} (hB : Bal ℓ σ sg T) (hP : P ⊆ T) (hBP : Bal ℓ σ sg P) :
    Bal ℓ σ sg (T \ P) := by
  have hf : ∀ o, (T \ P).filter (fun z => ℓ z = o) = T.filter (fun z => ℓ z = o) \ P.filter (fun z => ℓ z = o) := by
    intro o; ext z; simp only [mem_filter, mem_sdiff]; tauto
  have hs : ∀ o, P.filter (fun z => ℓ z = o) ⊆ T.filter (fun z => ℓ z = o) := by
    intro o z hz; simp only [mem_filter] at hz ⊢; exact ⟨hP hz.1, hz.2⟩
  refine ⟨fun o => ?_, fun o hso => ?_⟩
  · rw [hf o, Finset.card_sdiff_of_subset (hs o)]
    obtain ⟨a, ha⟩ := hB.1 o
    obtain ⟨b, hb⟩ := hBP.1 o
    have := Finset.card_le_card (hs o)
    exact ⟨a - b, by omega⟩
  · have h1 := Finset.sum_sdiff (f := σ) (hs o)
    have h2 := hB.2 o hso
    have h3 := hBP.2 o hso
    rw [hf o]
    linarith

lemma exists_piece [DecidablePred sg] (w : X → ℤ) :
    ∀ n, ∀ T : Finset X, T.card = n → Good ι ℓ σ sg T → Bal ℓ σ sg T → 0 < ∑ z ∈ T, w z →
      ∃ P ⊆ T, (∀ z ∈ P, ι z ∈ P) ∧ Bal ℓ σ sg P ∧
        (∀ o, (P.filter (fun z => ℓ z = o)).card ≤ if sg o then 4 else 2) ∧ 0 < ∑ z ∈ P, w z := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T hn hG hB hpos
    have hne : T.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      simp at hpos
    obtain ⟨P, hPT, hPne, hPcl, hPB, hPcnt⟩ := extraction hG hB hne
    by_cases hw : 0 < ∑ z ∈ P, w z
    · exact ⟨P, hPT, hPcl, hPB, hPcnt, hw⟩
    · have hsum : ∑ z ∈ T \ P, w z + ∑ z ∈ P, w z = ∑ z ∈ T, w z := Finset.sum_sdiff hPT
      have hlt : (T \ P).card < n := by
        rw [← hn]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
        obtain ⟨z, hz⟩ := hPne
        exact ⟨z, hPT hz, by simp [hz]⟩
      obtain ⟨Q, hQ, h1, h2, h3, h4⟩ :=
        ih _ hlt (T \ P) rfl (good_sdiff hG hPT hPcl) (bal_sdiff hB hPT hPB) (by linarith)
      exact ⟨Q, hQ.trans Finset.sdiff_subset, h1, h2, h3, h4⟩

/-- Total size bound from the per-label bounds. -/
lemma card_le_labels [DecidablePred sg] {P : Finset X} (L : Finset Λ) (hL : ∀ z ∈ P, ℓ z ∈ L)
    (hc : ∀ o, (P.filter (fun z => ℓ z = o)).card ≤ if sg o then 4 else 2) :
    P.card ≤ ∑ o ∈ L, (if sg o then 4 else 2) := by
  rw [Finset.card_eq_sum_card_fiberwise hL]
  exact Finset.sum_le_sum fun o _ => hc o

end Trails
end B1

open Finset SimpleGraph

namespace B1

/-! ## Part II: Kempe graphs, ends and switching

`no_three_endpoints` (a component of a graph of maximum degree 2 has at most two vertices of degree
at most 1) is `LeanPool.Vizing.no_three_endpoints` from `Vendor/Vizing.lean`. -/

section Kempe

open Classical

variable {W : Type*} [Fintype W] (J : SimpleGraph W) {Δ : ℕ} (g : W → W → Fin Δ)

def Col : Prop := (∀ v w, J.Adj v w → g v w = g w v) ∧
  ∀ v w w', J.Adj v w → J.Adj v w' → g v w = g v w' → w = w'

def Cov (c : Fin Δ) (v : W) : Prop := ∃ w, J.Adj v w ∧ g v w = c

/-- The Kempe graph of the colours `a`, `b`. -/
def KG (a b : Fin Δ) : SimpleGraph W where
  Adj v w := J.Adj v w ∧ (g v w = a ∨ g v w = b) ∧ (g w v = a ∨ g w v = b)
  symm.symm := fun v w h => ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless := ⟨fun v h => J.loopless.irrefl v h.1⟩

def IsEnd (a b : Fin Δ) (v : W) : Prop :=
  (Cov J g a v ∧ ¬ Cov J g b v) ∨ (Cov J g b v ∧ ¬ Cov J g a v)

variable {J g}

lemma card_Nc (hc : Col J g) (c : Fin Δ) (v : W) :
    (univ.filter (fun w => J.Adj v w ∧ g v w = c)).card = if Cov J g c v then 1 else 0 := by
  split_ifs with h
  · obtain ⟨w, hw, hwc⟩ := h
    rw [Finset.card_eq_one]
    refine ⟨w, ?_⟩
    ext w'
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      exact hc.2 v w' w h1 hw (by rw [h2, hwc])
    · rintro rfl; exact ⟨hw, hwc⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _ hw
    exact h ⟨w, hw.1, hw.2⟩

lemma kdeg (hc : Col J g) {a b : Fin Δ} (hab : a ≠ b) (v : W) :
    (KG J g a b).degree v = (if Cov J g a v then 1 else 0) + (if Cov J g b v then 1 else 0) := by
  rw [← card_Nc hc a v, ← card_Nc hc b v, ← Finset.card_union_of_disjoint]
  · rw [← card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp only [mem_neighborFinset, mem_union, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases h2 with h | h
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h1, h⟩
    · rintro (⟨h1, h⟩ | ⟨h1, h⟩)
      · refine ⟨h1, Or.inl h, Or.inl ?_⟩
        rw [← hc.1 v w h1]; exact h
      · refine ⟨h1, Or.inr h, Or.inr ?_⟩
        rw [← hc.1 v w h1]; exact h
  · rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    exact hab (h1.2.symm.trans h2.2)

lemma kdeg_le (hc : Col J g) {a b : Fin Δ} (hab : a ≠ b) (v : W) :
    (KG J g a b).degree v ≤ 2 := by
  rw [kdeg hc hab]; split_ifs <;> simp

lemma kdeg_end (hc : Col J g) {a b : Fin Δ} (hab : a ≠ b) {v : W} (h : IsEnd J g a b v) :
    (KG J g a b).degree v = 1 := by
  rw [kdeg hc hab]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

lemma isEnd_of_deg (hc : Col J g) {a b : Fin Δ} (hab : a ≠ b) {v : W}
    (h : Odd ((KG J g a b).degree v)) : IsEnd J g a b v := by
  rw [kdeg hc hab] at h
  unfold IsEnd
  by_cases h1 : Cov J g a v <;> by_cases h2 : Cov J g b v <;> simp_all <;>
    exact absurd ‹Odd 2› (by decide)

lemma partner_exists (hc : Col J g) {a b : Fin Δ} (hab : a ≠ b) {u : W}
    (hu : IsEnd J g a b u) :
    ∃ u', u' ≠ u ∧ IsEnd J g a b u' ∧ (KG J g a b).Reachable u u' := by
  set K := KG J g a b with hK
  let KC : SimpleGraph W :=
    { Adj := fun v w => K.Adj v w ∧ K.Reachable u v
      symm := ⟨fun v w h => ⟨h.1.symm, h.2.trans h.1.reachable⟩⟩
      loopless := ⟨fun v h => K.loopless.irrefl v h.1⟩ }
  have hdeg : ∀ v, KC.degree v = if K.Reachable u v then K.degree v else 0 := by
    intro v
    by_cases hv : K.Reachable u v
    · rw [if_pos hv, ← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      congr 1; ext w
      simp [mem_neighborFinset, KC, hv]
    · rw [if_neg hv, ← card_neighborFinset_eq_degree, Finset.card_eq_zero]
      ext w
      simp [mem_neighborFinset, KC, hv]
  have hev := KC.even_card_odd_degree_vertices
  have huS : u ∈ univ.filter (fun v => Odd (KC.degree v)) := by
    simp only [mem_filter, mem_univ, true_and]
    rw [hdeg u, if_pos (Reachable.refl u), kdeg_end hc hab hu]
    exact odd_one
  have h1 : 1 < (univ.filter (fun v => Odd (KC.degree v))).card := by
    obtain ⟨r, hr⟩ := hev
    have : 0 < (univ.filter (fun v => Odd (KC.degree v))).card := card_pos.2 ⟨u, huS⟩
    omega
  obtain ⟨u', hu'S, hne⟩ := Finset.exists_mem_ne h1 u
  simp only [mem_filter, mem_univ, true_and] at hu'S
  rw [hdeg u'] at hu'S
  by_cases hr : K.Reachable u u'
  · rw [if_pos hr] at hu'S
    exact ⟨u', hne, isEnd_of_deg hc hab hu'S, hr⟩
  · rw [if_neg hr] at hu'S
    exact absurd hu'S (by decide)

lemma partner_unique (hc : Col J g) {a b : Fin Δ} (hab : a ≠ b) {u u' u'' : W}
    (hu : IsEnd J g a b u) (hu' : IsEnd J g a b u') (hu'' : IsEnd J g a b u'')
    (h1 : u' ≠ u) (h2 : u'' ≠ u) (r1 : (KG J g a b).Reachable u u')
    (r2 : (KG J g a b).Reachable u u'') : u' = u'' := by
  by_contra h
  exact LeanPool.Vizing.no_three_endpoints (kdeg_le hc hab) h1.symm h2.symm h
    (by rw [kdeg_end hc hab hu]) (by rw [kdeg_end hc hab hu']) (by rw [kdeg_end hc hab hu'']) r1 r2

noncomputable def iota (J : SimpleGraph W) (g : W → W → Fin Δ) (a b : Fin Δ) (v : W) : W :=
  if h : ∃ u', u' ≠ v ∧ IsEnd J g a b u' ∧ (KG J g a b).Reachable v u' then h.choose else v

lemma iota_spec (hc : Col J g) {a b : Fin Δ} (hab : a ≠ b) {v : W} (hv : IsEnd J g a b v) :
    iota J g a b v ≠ v ∧ IsEnd J g a b (iota J g a b v) ∧ (KG J g a b).Reachable v (iota J g a b v) := by
  have h := partner_exists hc hab hv
  unfold iota
  rw [dif_pos h]
  exact h.choose_spec

lemma iota_unique (hc : Col J g) {a b : Fin Δ} (hab : a ≠ b) {v v' : W}
    (hv : IsEnd J g a b v) (hv' : IsEnd J g a b v') (hne : v' ≠ v)
    (hr : (KG J g a b).Reachable v v') : v' = iota J g a b v := by
  obtain ⟨h1, h2, h3⟩ := iota_spec hc hab hv
  exact partner_unique hc hab hv hv' h2 hne h1 hr h3

lemma iota_inv (hc : Col J g) {a b : Fin Δ} (hab : a ≠ b) {v : W} (hv : IsEnd J g a b v) :
    iota J g a b (iota J g a b v) = v := by
  obtain ⟨h1, h2, h3⟩ := iota_spec hc hab hv
  exact (iota_unique hc hab h2 hv h1.symm h3.symm).symm

/-- Swap two colours on a union of Kempe components. -/
noncomputable def sw (g : W → W → Fin Δ) (a b : Fin Δ) (F : W → Prop) : W → W → Fin Δ :=
  fun v w => if F v then Equiv.swap a b (g v w) else g v w

lemma sw_col (hc : Col J g) {a b : Fin Δ} {F : W → Prop}
    (hF : ∀ v w, J.Adj v w → (g v w = a ∨ g v w = b) → (F v ↔ F w)) : Col J (sw g a b F) := by
  refine ⟨fun v w h => ?_, fun v w w' h h' he => ?_⟩
  · by_cases hm : g v w = a ∨ g v w = b
    · have hFvw := hF v w h hm
      have hs : g w v = g v w := hc.1 w v h.symm
      simp only [sw, hs]
      by_cases hv : F v
      · rw [if_pos hv, if_pos (hFvw.1 hv)]
      · rw [if_neg hv, if_neg (fun h' => hv (hFvw.2 h'))]
    · have hs : g w v = g v w := hc.1 w v h.symm
      have : Equiv.swap a b (g v w) = g v w :=
        Equiv.swap_apply_of_ne_of_ne (fun h' => hm (Or.inl h')) (fun h' => hm (Or.inr h'))
      simp only [sw, hs, this]
      split_ifs <;> rfl
  · simp only [sw] at he
    by_cases hv : F v
    · rw [if_pos hv, if_pos hv] at he
      exact hc.2 v w w' h h' (Equiv.injective _ he)
    · rw [if_neg hv, if_neg hv] at he
      exact hc.2 v w w' h h' he

lemma sw_cov (g : W → W → Fin Δ) (a b : Fin Δ) (F : W → Prop) (c : Fin Δ) (v : W) :
    Cov J (sw g a b F) c v ↔ (if F v then Cov J g (Equiv.swap a b c) v else Cov J g c v) := by
  unfold Cov sw
  by_cases hv : F v
  · simp only [if_pos hv]
    constructor
    · rintro ⟨w, hw, he⟩
      exact ⟨w, hw, by rw [← he]; simp⟩
    · rintro ⟨w, hw, he⟩
      exact ⟨w, hw, by rw [he]; simp⟩
  · simp only [if_neg hv]

lemma cov_swap_of_nonend {a b : Fin Δ} {v : W} (hn : ¬ IsEnd J g a b v) (c : Fin Δ) :
    Cov J g (Equiv.swap a b c) v ↔ Cov J g c v := by
  have h : Cov J g a v ↔ Cov J g b v := by
    unfold IsEnd at hn; tauto
  by_cases hca : c = a
  · subst hca; rw [Equiv.swap_apply_left]; exact h.symm
  · by_cases hcb : c = b
    · subst hcb; rw [Equiv.swap_apply_right]; exact h
    · rw [Equiv.swap_apply_of_ne_of_ne hca hcb]

lemma switch_main (hc : Col J g) {a b : Fin Δ} (hab : a ≠ b) (P : Finset W)
    (hPe : ∀ v ∈ P, IsEnd J g a b v) (hPcl : ∀ v ∈ P, iota J g a b v ∈ P) :
    ∃ g' : W → W → Fin Δ, Col J g' ∧ ∀ c v, Cov J g' c v ↔
      (if v ∈ P then Cov J g (Equiv.swap a b c) v else Cov J g c v) := by
  set F : W → Prop := fun v => ∃ e ∈ P, (KG J g a b).Reachable e v with hFdef
  have hF : ∀ v w, J.Adj v w → (g v w = a ∨ g v w = b) → (F v ↔ F w) := by
    intro v w h hm
    have hadj : (KG J g a b).Adj v w := ⟨h, hm, by rw [hc.1 w v h.symm]; exact hm⟩
    constructor
    · rintro ⟨e, he, hr⟩; exact ⟨e, he, hr.trans hadj.reachable⟩
    · rintro ⟨e, he, hr⟩; exact ⟨e, he, hr.trans hadj.symm.reachable⟩
  refine ⟨sw g a b F, sw_col hc hF, fun c v => ?_⟩
  rw [sw_cov]
  by_cases hvP : v ∈ P
  · have : F v := ⟨v, hvP, Reachable.refl v⟩
    rw [if_pos this, if_pos hvP]
  · rw [if_neg hvP]
    by_cases hFv : F v
    · rw [if_pos hFv]
      apply cov_swap_of_nonend
      intro hend
      obtain ⟨e, he, hr⟩ := hFv
      by_cases hve : v = e
      · exact hvP (hve ▸ he)
      · have := iota_unique hc hab (hPe e he) hend hve hr
        exact hvP (this ▸ hPcl e he)
    · rw [if_neg hFv]

end Kempe
end B1

namespace B1
section Counting
open Classical

variable {W : Type*} [Fintype W] {J : SimpleGraph W} {Δ : ℕ}

/-- Weighted count of the vertices of `q` covered by colour `c`. -/
noncomputable def MM (J : SimpleGraph W) (g : W → W → Fin Δ) (c : Fin Δ) (q : W → Prop) (w : W → ℤ) : ℤ :=
  ∑ v, if q v ∧ Cov J g c v then w v else 0

/-- Signed indicator of an end: `+1` if only `a` covers, `-1` if only `b` covers. -/
noncomputable def eps (J : SimpleGraph W) (g : W → W → Fin Δ) (a b : Fin Δ) (v : W) : ℤ :=
  (if Cov J g a v then 1 else 0) - (if Cov J g b v then 1 else 0)

lemma eps_end {g : W → W → Fin Δ} {a b : Fin Δ} {v : W} (h : IsEnd J g a b v) :
    eps J g a b v = 1 ∨ eps J g a b v = -1 := by
  unfold eps; unfold IsEnd at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

lemma sum_mod_card (S : Finset W) (f : W → ℤ) (h : ∀ v ∈ S, f v = 1 ∨ f v = -1) :
    (∑ v ∈ S, f v) % 2 = (S.card : ℤ) % 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, card_insert_of_notMem ha]
    have h1 := ih (fun v hv => h v (mem_insert_of_mem hv))
    have h2 := h a (mem_insert_self a s)
    push_cast
    omega

lemma sum_even_of_card_even (S : Finset W) (f : W → ℤ) (h : ∀ v ∈ S, f v = 1 ∨ f v = -1)
    (he : Even S.card) : (∑ v ∈ S, f v) % 2 = 0 := by
  rw [sum_mod_card S f h]
  obtain ⟨r, hr⟩ := he
  rw [hr]; push_cast; omega

/-- K1: the signed sum over ends equals the difference of the counts. -/
lemma K1 {g : W → W → Fin Δ} {a b : Fin Δ} (q : W → Prop) (w : W → ℤ) :
    ∑ v ∈ univ.filter (fun v => IsEnd J g a b v), (if q v then eps J g a b v * w v else 0) =
      MM J g a q w - MM J g b q w := by
  unfold MM
  rw [← sum_sub_distrib, sum_filter]
  apply sum_congr rfl
  intro v _
  unfold eps IsEnd
  by_cases hq : q v <;> by_cases h1 : Cov J g a v <;> by_cases h2 : Cov J g b v <;> simp [hq, h1, h2]

lemma sum_sq_change (δ δ' : Fin Δ → ℤ) (a b : Fin Δ) (hab : a ≠ b)
    (h : ∀ c, c ≠ a → c ≠ b → δ' c = δ c) :
    ∑ c, δ' c ^ 2 = ∑ c, δ c ^ 2 + (δ' a ^ 2 - δ a ^ 2) + (δ' b ^ 2 - δ b ^ 2) := by
  have key : ∀ c, δ' c ^ 2 = δ c ^ 2 + ((if c = a then δ' a ^ 2 - δ a ^ 2 else 0) +
      (if c = b then δ' b ^ 2 - δ b ^ 2 else 0)) := by
    intro c
    by_cases hca : c = a
    · subst hca; simp [hab]
    · by_cases hcb : c = b
      · subst hcb; simp [hca]
      · simp [hca, hcb, h c hca hcb]
  rw [sum_congr rfl (fun c _ => key c), sum_add_distrib, sum_add_distrib]
  simp [sum_ite_eq', add_assoc]

/-- Moving `τ` from the larger value `δ a` to the smaller `δ b` (with `0 < τ < δ a - δ b`) strictly
decreases the sum of squares. -/
lemma sq_drop (δ δ' : Fin Δ → ℤ) {a b : Fin Δ} (hab : a ≠ b) (τ : ℤ)
    (h : ∀ c, δ' c = δ c + ((if c = a then -τ else 0) + (if c = b then τ else 0)))
    (h0 : 0 < τ) (h1 : τ < δ a - δ b) : ∑ c, δ' c ^ 2 < ∑ c, δ c ^ 2 := by
  rw [sum_sq_change δ δ' a b hab (fun c hca hcb => by rw [h c]; simp [hca, hcb])]
  have ha : δ' a = δ a - τ := by rw [h a]; simp [hab]; ring
  have hb : δ' b = δ b + τ := by rw [h b]; simp [hab.symm]
  rw [ha, hb]
  nlinarith [mul_pos h0 (by linarith : 0 < δ a - δ b - τ)]

/-- Effect of a switch on the counts. -/
lemma MM_switch {g g' : W → W → Fin Δ} {a b : Fin Δ} (hab : a ≠ b) {P : Finset W}
    (hPe : ∀ v ∈ P, IsEnd J g a b v)
    (hcov : ∀ c v, Cov J g' c v ↔ (if v ∈ P then Cov J g (Equiv.swap a b c) v else Cov J g c v))
    (q : W → Prop) (w : W → ℤ) (c : Fin Δ) :
    MM J g' c q w = MM J g c q w +
      ((if c = a then -(∑ v ∈ P, if q v then eps J g a b v * w v else 0) else 0) +
       (if c = b then (∑ v ∈ P, if q v then eps J g a b v * w v else 0) else 0)) := by
  unfold MM
  have key : ∀ v, (if q v ∧ Cov J g' c v then w v else 0) =
      (if q v ∧ Cov J g c v then w v else 0) +
      ((if c = a then -(if v ∈ P then (if q v then eps J g a b v * w v else 0) else 0) else 0) +
       (if c = b then (if v ∈ P then (if q v then eps J g a b v * w v else 0) else 0) else 0)) := by
    intro v
    by_cases hv : v ∈ P
    · have hend := hPe v hv
      have hc := hcov c v
      rw [if_pos hv] at hc
      by_cases hca : c = a
      · subst hca
        rw [Equiv.swap_apply_left] at hc
        unfold eps; unfold IsEnd at hend
        simp only [if_pos hv, hab.symm, if_true, if_false]
        by_cases hq : q v
        · rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [hq, h1, h2, hc, hab, hab.symm]
        · simp [hq]
      · by_cases hcb : c = b
        · subst hcb
          rw [Equiv.swap_apply_right] at hc
          unfold eps; unfold IsEnd at hend
          simp only [if_pos hv, hca, if_true, if_false]
          by_cases hq : q v
          · rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [hq, h1, h2, hc, hab, hab.symm]
          · simp [hq]
        · rw [Equiv.swap_apply_of_ne_of_ne hca hcb] at hc
          simp [hca, hcb, hc]
    · have hc := hcov c v
      rw [if_neg hv] at hc
      simp [hv, hc]
  have hsum : ∀ (t : W → ℤ), ∑ v, (if v ∈ P then t v else 0) = ∑ v ∈ P, t v := by
    intro t; rw [sum_ite_mem, univ_inter]
  by_cases hca : c = a
  · subst hca
    have hcb : ¬ c = b := hab
    have key' := key
    simp only [if_true, if_false, hcb, add_zero] at key'
    rw [sum_congr rfl (fun v _ => key' v), sum_add_distrib, sum_neg_distrib,
      hsum (fun v => if q v then eps J g c b v * w v else 0)]
    simp only [if_true, if_false, hcb, add_zero]
  · by_cases hcb : c = b
    · subst hcb
      have key' := key
      simp only [if_true, if_false, hca, zero_add] at key'
      rw [sum_congr rfl (fun v _ => key' v), sum_add_distrib,
        hsum (fun v => if q v then eps J g a c v * w v else 0)]
      simp only [if_true, if_false, hca, zero_add]
    · have key' := key
      simp only [if_false, hca, hcb, add_zero] at key'
      rw [sum_congr rfl (fun v _ => key' v)]
      simp only [if_false, hca, hcb, add_zero]

end Counting
end B1

namespace B1
section Main
open Classical

variable {W : Type*} [Fintype W] {J : SimpleGraph W} {Δ k : ℕ}

def QP (part : W → Option (Fin k)) (i : Fin k) : W → Prop := fun v => part v = some i

structure Inv (J : SimpleGraph W) (part : W → Option (Fin k)) (signed : Fin k → Bool)
    (sgn : W → ℤ) (d : Fin k → ℤ) (f g : W → W → Fin Δ) : Prop where
  col : Col J g
  U : ∀ c u, part u = none → Cov J g c u
  par : ∀ i c, MM J g c (QP part i) (fun _ => 1) % 2 = MM J f c (QP part i) (fun _ => 1) % 2
  evn : ∀ i, signed i = true → ∀ c, (MM J g c (QP part i) sgn - d i) % 2 = 0
  tot : ∀ i, signed i = true → ∑ c, MM J g c (QP part i) sgn = (Δ : ℤ) * d i

structure Hyp (J : SimpleGraph W) (part : W → Option (Fin k)) (signed : Fin k → Bool)
    (sgn : W → ℤ) (f : W → W → Fin Δ) : Prop where
  sgn1 : ∀ v i, part v = some i → signed i = true → sgn v = 1 ∨ sgn v = -1
  parf : ∀ i c c', MM J f c (QP part i) (fun _ => 1) % 2 = MM J f c' (QP part i) (fun _ => 1) % 2

def SG (signed : Fin k → Bool) (Sg : Fin k → Prop) : Option (Fin k) → Prop :=
  fun o => ∃ i, o = some i ∧ signed i = true ∧ Sg i

variable {part : W → Option (Fin k)} {signed : Fin k → Bool} {sgn : W → ℤ} {d : Fin k → ℤ}
  {f g : W → W → Fin Δ} {a b : Fin Δ}

lemma ends_good (hc : Col J g) (hab : a ≠ b) (hH : Hyp J part signed sgn f) (Sg : Fin k → Prop) :
    Good (iota J g a b) part (fun v => eps J g a b v * sgn v) (SG signed Sg)
      (univ.filter (IsEnd J g a b)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact (iota_spec hc hab hx).2.1
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    exact iota_inv hc hab hx
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    exact (iota_spec hc hab hx).1
  · intro x hx hsg
    simp only [mem_filter, mem_univ, true_and] at hx
    obtain ⟨i, hi, hsi, _⟩ := hsg
    have h1 := eps_end hx
    have h2 := hH.sgn1 x i hi hsi
    show eps J g a b x * sgn x = 1 ∨ eps J g a b x * sgn x = -1
    rcases h1 with h | h <;> rcases h2 with h' | h' <;> simp [h, h']

lemma ends_bal (hI : Inv J part signed sgn d f g) (hH : Hyp J part signed sgn f) (hab : a ≠ b)
    (Sg : Fin k → Prop)
    (hfix : ∀ i, signed i = true → Sg i → ∀ c, MM J g c (QP part i) sgn = d i) :
    Bal part (fun v => eps J g a b v * sgn v) (SG signed Sg) (univ.filter (IsEnd J g a b)) := by
  constructor
  · intro o
    cases o with
    | none =>
      have : (univ.filter (IsEnd J g a b)).filter (fun z => part z = none) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro z hz
        simp only [mem_filter, mem_univ, true_and] at hz
        intro hp
        have h1 := hI.U a z hp
        have h2 := hI.U b z hp
        unfold IsEnd at hz
        tauto
      rw [this]; simp
    | some i =>
      have h1 := K1 (J := J) (g := g) (a := a) (b := b) (QP part i) (fun _ => 1)
      have h2 := sum_mod_card ((univ.filter (IsEnd J g a b)).filter (fun z => part z = some i))
        (eps J g a b) (fun v hv => by
          simp only [mem_filter, mem_univ, true_and] at hv
          exact eps_end hv.1)
      rw [sum_filter] at h2
      have h3 : ∑ v ∈ univ.filter (IsEnd J g a b), (if part v = some i then eps J g a b v else 0) =
          MM J g a (QP part i) (fun _ => 1) - MM J g b (QP part i) (fun _ => 1) := by
        rw [← h1]; apply sum_congr rfl; intro v _; simp [QP]
      rw [h3] at h2
      have h4 := hI.par i a
      have h5 := hI.par i b
      have h6 := hH.parf i a b
      apply Nat.even_iff.2
      omega
  · rintro o ⟨i, rfl, hsi, hSg⟩
    have h1 := K1 (J := J) (g := g) (a := a) (b := b) (QP part i) sgn
    rw [sum_filter]
    have : ∑ v ∈ univ.filter (IsEnd J g a b), (if QP part i v then eps J g a b v * sgn v else 0) = 0 := by
      rw [h1, hfix i hsi hSg a, hfix i hsi hSg b]; ring
    convert this using 3
    exact Iff.rfl

lemma X_even (hH : Hyp J part signed sgn f) {g : W → W → Fin Δ} {a b : Fin Δ} {P : Finset W}
    (hPe : ∀ v ∈ P, IsEnd J g a b v) (i : Fin k) (w : W → ℤ)
    (hw : ∀ v ∈ P, part v = some i → eps J g a b v * w v = 1 ∨ eps J g a b v * w v = -1)
    (hev : Even (P.filter (fun v => part v = some i)).card) :
    (∑ v ∈ P, if QP part i v then eps J g a b v * w v else 0) % 2 = 0 := by
  have : (∑ v ∈ P, if QP part i v then eps J g a b v * w v else 0) =
      ∑ v ∈ P.filter (fun v => part v = some i), eps J g a b v * w v := by
    rw [sum_filter]; apply sum_congr rfl; intro v _; simp only [QP]; split_ifs <;> simp_all
  rw [this]
  exact sum_even_of_card_even _ _ (fun v hv => hw v (mem_filter.1 hv).1 (mem_filter.1 hv).2) hev

lemma pswitch (hI : Inv J part signed sgn d f g) (hH : Hyp J part signed sgn f) (hab : a ≠ b)
    {P : Finset W} (hPE : P ⊆ univ.filter (IsEnd J g a b))
    (hcl : ∀ v ∈ P, iota J g a b v ∈ P)
    (hev : ∀ i, Even (P.filter (fun v => part v = some i)).card) :
    ∃ g', Inv J part signed sgn d f g' ∧ ∀ c q w, MM J g' c q w = MM J g c q w +
      ((if c = a then -(∑ v ∈ P, if q v then eps J g a b v * w v else 0) else 0) +
       (if c = b then (∑ v ∈ P, if q v then eps J g a b v * w v else 0) else 0)) := by
  have hPe : ∀ v ∈ P, IsEnd J g a b v := fun v hv => by
    have := hPE hv; simpa using this
  obtain ⟨g', hcol, hcov⟩ := switch_main hI.col hab P hPe hcl
  have hM := fun c q w => MM_switch hab hPe hcov q w c
  refine ⟨g', ⟨hcol, ?_, ?_, ?_, ?_⟩, hM⟩
  · intro c u hu
    have hu' : u ∉ P := by
      intro h
      have := hPe u h
      have h1 := hI.U a u hu
      have h2 := hI.U b u hu
      unfold IsEnd at this
      tauto
    rw [hcov, if_neg hu']
    exact hI.U c u hu
  · intro i c
    have hX := X_even hH hPe i (fun _ => 1) (fun v hv _ => by simpa using eps_end (hPe v hv)) (hev i)
    rw [hM]
    have h0 := hI.par i c
    split_ifs <;> omega
  · intro i hi c
    have hX := X_even hH hPe i sgn (fun v hv hp => by
      have h1 := eps_end (hPe v hv)
      have h2 := hH.sgn1 v i hp hi
      rcases h1 with h | h <;> rcases h2 with h' | h' <;> simp [h, h']) (hev i)
    rw [hM]
    have h0 := hI.evn i hi c
    split_ifs <;> omega
  · intro i hi
    have : ∀ c, MM J g' c (QP part i) sgn = MM J g c (QP part i) sgn +
        ((if c = a then -(∑ v ∈ P, if QP part i v then eps J g a b v * sgn v else 0) else 0) +
         (if c = b then (∑ v ∈ P, if QP part i v then eps J g a b v * sgn v else 0) else 0)) :=
      fun c => hM c _ _
    rw [sum_congr rfl (fun c _ => this c), sum_add_distrib, sum_add_distrib, hI.tot i hi]
    simp [sum_ite_eq', hab]

/-- One improving switch: if `a` beats `b` in the weighted count `(q, w)`, a balanced piece of
`(a, b)`-ends (`exists_piece`) is switched; the invariants and the labels fixed so far are kept, and
the count moves by `τ > 0` from `a` to `b`. -/
lemma piece_switch (hH : Hyp J part signed sgn f) (hI : Inv J part signed sgn d f g) (hab : a ≠ b)
    (Sg : Fin k → Prop) (hfix : ∀ i, signed i = true → Sg i → ∀ c, MM J g c (QP part i) sgn = d i)
    (q : W → Prop) (w : W → ℤ) (hpos : MM J g b q w < MM J g a q w) :
    ∃ g' : W → W → Fin Δ, ∃ P : Finset W, Inv J part signed sgn d f g' ∧
      (∀ i, signed i = true → Sg i → ∀ c, MM J g' c (QP part i) sgn = d i) ∧
      (∀ v ∈ P, IsEnd J g a b v) ∧
      (∀ o, (P.filter (fun z => part z = o)).card ≤ if SG signed Sg o then 4 else 2) ∧
      0 < ∑ v ∈ P, (if q v then eps J g a b v * w v else 0) ∧
      ∀ c, MM J g' c q w = MM J g c q w +
        ((if c = a then -(∑ v ∈ P, if q v then eps J g a b v * w v else 0) else 0) +
         (if c = b then (∑ v ∈ P, if q v then eps J g a b v * w v else 0) else 0)) := by
  obtain ⟨P, hPE, hcl, hPB, hcnt, hPpos⟩ := exists_piece
    (fun v => if q v then eps J g a b v * w v else 0) _ _ rfl (ends_good hI.col hab hH Sg)
    (ends_bal hI hH hab Sg hfix) (by rw [K1]; linarith)
  obtain ⟨g', hI', hM'⟩ := pswitch hI hH hab hPE hcl (fun j => hPB.1 (some j))
  refine ⟨g', P, hI', fun j hj hSg c => ?_, fun v hv => by simpa using hPE hv, hcnt, hPpos,
    fun c => hM' c q w⟩
  have hx : ∑ v ∈ P, (if QP part j v then eps J g a b v * sgn v else 0) = 0 := by
    refine Eq.trans ?_ (hPB.2 (some j) ⟨j, rfl, hj, hSg⟩)
    rw [sum_filter]
    apply sum_congr rfl; intro v _; simp only [QP]; split_ifs <;> simp_all
  rw [hM' c, hx]
  simp only [neg_zero, ite_self, add_zero]
  exact hfix j hj hSg c

end Main
end B1

namespace B1
section Phase
open Classical

variable {W : Type*} [Fintype W] {J : SimpleGraph W} {Δ k : ℕ}
  {part : W → Option (Fin k)} {signed : Fin k → Bool} {sgn : W → ℤ} {d : Fin k → ℤ}
  {f g : W → W → Fin Δ} {a b : Fin Δ}

def Q1 (J : SimpleGraph W) (part : W → Option (Fin k)) (signed : Fin k → Bool) (sgn : W → ℤ)
    (d : Fin k → ℤ) (f : W → W → Fin Δ) (t : ℕ) (g : W → W → Fin Δ) : Prop :=
  Inv J part signed sgn d f g ∧
    ∀ i : Fin k, signed i = true → i.val < t → ∀ c, MM J g c (QP part i) sgn = d i

lemma phase1_step (hH : Hyp J part signed sgn f) {t : ℕ} {g : W → W → Fin Δ}
    (hg : Q1 J part signed sgn d f t g) : ∃ g', Q1 J part signed sgn d f (t + 1) g' := by
  by_cases hex : ∃ i : Fin k, i.val = t ∧ signed i = true
  swap
  · refine ⟨g, hg.1, fun i hi hlt c => ?_⟩
    by_cases h : i.val < t
    · exact hg.2 i hi h c
    · exfalso; exact hex ⟨i, by omega, hi⟩
  obtain ⟨i, hit, his⟩ := hex
  obtain ⟨g0, hg0S, hmin⟩ := Set.exists_min_image {g' | Q1 J part signed sgn d f t g'}
    (fun g' => ∑ c, (MM J g' c (QP part i) sgn - d i) ^ 2) (Set.toFinite _) ⟨g, hg⟩
  have hQ : Q1 J part signed sgn d f t g0 := hg0S
  have hzero : ∀ c, MM J g0 c (QP part i) sgn = d i := by
    by_contra hne
    push Not at hne
    obtain ⟨c0, hc0⟩ := hne
    obtain ⟨δ, hδ⟩ : ∃ δ : Fin Δ → ℤ, ∀ c, δ c = MM J g0 c (QP part i) sgn - d i :=
      ⟨_, fun _ => rfl⟩
    have hsum : ∑ c, δ c = 0 := by
      rw [sum_congr rfl (fun c _ => hδ c), sum_sub_distrib, hQ.1.tot i his]; simp
    have hev : ∀ c, δ c % 2 = 0 := fun c => by rw [hδ]; exact hQ.1.evn i his c
    have hδ0 : δ c0 ≠ 0 := by rw [hδ]; intro h; exact hc0 (by linarith)
    have hpos : ∃ a, 0 < δ a := by
      by_contra h
      push Not at h
      have := (sum_eq_zero_iff_of_nonpos (fun c _ => h c)).1 hsum c0 (mem_univ _)
      exact hδ0 this
    have hneg : ∃ b, δ b < 0 := by
      by_contra h
      push Not at h
      have := (sum_eq_zero_iff_of_nonneg (fun c _ => h c)).1 hsum c0 (mem_univ _)
      exact hδ0 this
    obtain ⟨a, ha⟩ := hpos
    obtain ⟨b, hb⟩ := hneg
    have hab : a ≠ b := by rintro rfl; linarith
    have ha2 : 2 ≤ δ a := by have := hev a; omega
    have hb2 : δ b ≤ -2 := by have := hev b; omega
    obtain ⟨g', P, hI', hfix', hPe, hcnt, hPpos, hM'⟩ := piece_switch hH hQ.1 hab
      (fun j : Fin k => j.val < t) (fun j hj hSg c => hQ.2 j hj hSg c) (QP part i) sgn
      (by linarith [hδ a, hδ b])
    have hnotSG : ¬ SG signed (fun j : Fin k => j.val < t) (some i) := by
      rintro ⟨j, hj, _, hjt⟩
      have : j = i := (Option.some_injective _ hj).symm
      subst this; omega
    have hcard2 : (P.filter (fun z => part z = some i)).card ≤ 2 := by
      have := hcnt (some i); rwa [if_neg hnotSG] at this
    obtain ⟨τ, hτ⟩ : ∃ τ : ℤ, τ = ∑ v ∈ P, (if QP part i v then eps J g0 a b v * sgn v else 0) :=
      ⟨_, rfl⟩
    have hτle : τ ≤ 2 := by
      have e : τ = ∑ v ∈ P.filter (fun z => part z = some i), eps J g0 a b v * sgn v := by
        rw [hτ, sum_filter]; apply sum_congr rfl; intro v _; simp only [QP]; split_ifs <;> simp_all
      have h1 : ∑ v ∈ P.filter (fun z => part z = some i), eps J g0 a b v * sgn v ≤
          (P.filter (fun z => part z = some i)).card • (1 : ℤ) := by
        apply Finset.sum_le_card_nsmul
        intro v hv
        simp only [mem_filter] at hv
        have h1 := eps_end (hPe v hv.1)
        have h2 := hH.sgn1 v i hv.2 his
        rcases h1 with h | h <;> rcases h2 with h' | h' <;> simp [h, h']
      rw [e]
      simp only [nsmul_eq_mul, mul_one] at h1
      have : ((P.filter (fun z => part z = some i)).card : ℤ) ≤ 2 := by exact_mod_cast hcard2
      linarith
    have hle := hmin g' ⟨hI', hfix'⟩
    exact absurd hle (not_le.2 (sq_drop (fun c => MM J g0 c (QP part i) sgn - d i)
      (fun c => MM J g' c (QP part i) sgn - d i) hab τ (fun c => by rw [hM' c, ← hτ]; ring)
      (hτ ▸ hPpos) (by linarith [hδ a, hδ b])))
  exact ⟨g0, hQ.1, fun j hj hjt c => by
    by_cases h : j.val < t
    · exact hQ.2 j hj h c
    · have : j = i := Fin.ext (by omega)
      subst this; exact hzero c⟩

lemma phase1 (hH : Hyp J part signed sgn f) (hf : Inv J part signed sgn d f f) :
    ∀ t, ∃ g, Q1 J part signed sgn d f t g := by
  intro t
  induction t with
  | zero => exact ⟨f, hf, fun i _ h => absurd h (by omega)⟩
  | succ t ih => obtain ⟨g, hg⟩ := ih; exact phase1_step hH hg

end Phase
end B1

namespace B1
section Phase2
open Classical

variable {W : Type*} [Fintype W] {J : SimpleGraph W} {Δ k : ℕ}
  {part : W → Option (Fin k)} {signed : Fin k → Bool} {sgn : W → ℤ} {d : Fin k → ℤ}
  {f g : W → W → Fin Δ} {a b : Fin Δ}

def Q2 (J : SimpleGraph W) (part : W → Option (Fin k)) (signed : Fin k → Bool) (sgn : W → ℤ)
    (d : Fin k → ℤ) (f : W → W → Fin Δ) (g : W → W → Fin Δ) : Prop :=
  Inv J part signed sgn d f g ∧ ∀ i : Fin k, signed i = true → ∀ c, MM J g c (QP part i) sgn = d i

lemma label_sum (signed : Fin k → Bool) :
    ∑ o ∈ (univ : Finset (Fin k)).image some, (if SG signed (fun _ => True) o then 4 else 2) =
      2 * k + 2 * (univ.filter (fun i => signed i = true)).card := by
  rw [sum_image (fun x _ y _ h => Option.some_injective _ h)]
  have : ∀ j : Fin k, (if SG signed (fun _ => True) (some j) then 4 else 2) =
      2 + (if signed j = true then 2 else 0) := by
    intro j
    by_cases h : signed j = true
    · have : SG signed (fun _ => True) (some j) := ⟨j, rfl, h, trivial⟩
      simp [this, h]
    · have : ¬ SG signed (fun _ => True) (some j) := by
        rintro ⟨i, hi, hs, _⟩
        have := Option.some_injective _ hi
        subst this; exact h hs
      simp [this, h]
  rw [sum_congr rfl (fun j _ => this j), sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    ← sum_filter, sum_const]
  simp [mul_comm]

lemma phase2 (hH : Hyp J part signed sgn f) {g1 : W → W → Fin Δ}
    (hg1 : Q2 J part signed sgn d f g1) :
    ∃ g, Q2 J part signed sgn d f g ∧ ∀ a b : Fin Δ,
      MM J g a (fun _ => True) (fun _ => 1) ≤ MM J g b (fun _ => True) (fun _ => 1) +
        2 * (k + (univ.filter (fun i => signed i = true)).card) := by
  obtain ⟨g0, hQ, hmin⟩ := Set.exists_min_image {g' | Q2 J part signed sgn d f g'}
    (fun g' => ∑ c, (MM J g' c (fun _ => True) (fun _ : W => (1 : ℤ))) ^ 2) (Set.toFinite _) ⟨g1, hg1⟩
  refine ⟨g0, hQ, fun a b => ?_⟩
  by_contra hcon
  push Not at hcon
  have hab : a ≠ b := by
    rintro rfl; have : (0 : ℤ) ≤ 2 * (k + (univ.filter (fun i => signed i = true)).card) := by positivity
    linarith
  obtain ⟨g', P, hI', hfix', hPe, hcnt, hPpos, hM'⟩ := piece_switch hH hQ.1 hab (fun _ => True)
    (fun j hj _ c => hQ.2 j hj c) (fun _ => True) (fun _ => 1) (by linarith)
  simp only [if_pos trivial, mul_one] at hPpos hM'
  obtain ⟨τ, hτ⟩ : ∃ τ : ℤ, τ = ∑ v ∈ P, eps J g0 a b v := ⟨_, rfl⟩
  have hcard : P.card ≤ 2 * k + 2 * (univ.filter (fun i => signed i = true)).card := by
    rw [← label_sum signed]
    apply card_le_labels _ _ hcnt
    intro z hz
    have hze := hPe z hz
    rw [mem_image]
    cases hp : part z with
    | none =>
      exfalso
      have h1 := hQ.1.U a z hp
      have h2 := hQ.1.U b z hp
      unfold IsEnd at hze; tauto
    | some j => exact ⟨j, mem_univ _, rfl⟩
  have hτle : τ ≤ P.card := by
    have h1 : ∑ v ∈ P, eps J g0 a b v ≤ P.card • (1 : ℤ) := by
      apply Finset.sum_le_card_nsmul
      intro v hv
      have := eps_end (hPe v hv)
      rcases this with h | h <;> simp [h]
    simpa [hτ] using h1
  have hτB : τ ≤ 2 * (k + (univ.filter (fun i => signed i = true)).card) := by
    have : (P.card : ℤ) ≤ 2 * k + 2 * (univ.filter (fun i => signed i = true)).card := by
      exact_mod_cast hcard
    linarith
  exact absurd (hmin g' ⟨hI', fun j hj c => hfix' j hj trivial c⟩) (not_le.2 (sq_drop
    (fun c => MM J g0 c (fun _ => True) (fun _ : W => (1 : ℤ)))
    (fun c => MM J g' c (fun _ => True) (fun _ : W => (1 : ℤ))) hab τ (fun c => by rw [hM' c, ← hτ]) (hτ ▸ hPpos)
    (by linarith)))

end Phase2
end B1

namespace B1
open Classical

/-- Signed balancing (CFS Lemma 3.3); same text as H6 of the LargeB reduction (H2 of the repair
reduction). -/
def H6 : Prop :=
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

section Conv
variable {W : Type*} [Fintype W] {J : SimpleGraph W} {Δ : ℕ}

lemma ncard_eq_MM (g : W → W → Fin Δ) (c : Fin Δ) (q : W → Prop) :
    (({v | q v ∧ Cov J g c v} : Set W).ncard : ℤ) = MM J g c q (fun _ => 1) := by
  have : ({v | q v ∧ Cov J g c v} : Set W).toFinset = univ.filter (fun v => q v ∧ Cov J g c v) := by
    ext v; simp
  rw [Set.ncard_eq_toFinset_card', this, Finset.card_filter]
  unfold MM
  push_cast
  apply Finset.sum_congr rfl
  intro v _
  split_ifs <;> simp

lemma finsum_eq_MM (g : W → W → Fin Δ) (c : Fin Δ) (q : W → Prop) (w : W → ℤ) :
    ∑ᶠ v ∈ ({v | q v ∧ Cov J g c v} : Set W), w v = MM J g c q w := by
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
  unfold MM
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext v; simp

end Conv

theorem main : H6 := by
  intro Δ k W _ J _ part signed sgn d f col cov n s hcol hU hpar hsig
  have hn : ∀ g c i, (n g c i : ℤ) = MM J g c (QP part i) (fun _ => 1) := fun g c i =>
    ncard_eq_MM g c (QP part i)
  have hs : ∀ g c i, s g c i = MM J g c (QP part i) sgn := fun g c i =>
    finsum_eq_MM g c (QP part i) sgn
  have hH : Hyp J part signed sgn f := by
    refine ⟨fun v i hv hi => (hsig i hi).1 v hv, fun i c c' => ?_⟩
    rw [← hn, ← hn]
    have := hpar i c c'
    omega
  have hf : Inv J part signed sgn d f f := by
    refine ⟨hcol, hU, fun i c => rfl, fun i hi c => ?_, fun i hi => ?_⟩
    · rw [← hs]; exact (hsig i hi).2.1 c
    · simp only [← hs]; exact_mod_cast (hsig i hi).2.2
  obtain ⟨g1, hg1⟩ := phase1 hH hf k
  have hQ2 : Q2 J part signed sgn d f g1 := ⟨hg1.1, fun i hi c => hg1.2 i hi i.isLt c⟩
  obtain ⟨g, hg, hsize⟩ := phase2 hH hQ2
  refine ⟨g, hg.1.col, hg.1.U, fun i c => ?_, fun i c hi => ?_, fun c c' => ?_⟩
  · have := hg.1.par i c
    rw [← hn, ← hn] at this
    omega
  · rw [hs]; exact hg.2 i hi c
  · have h1 := hsize c c'
    have e1 : (({v | cov g c v} : Set W).ncard : ℤ) = MM J g c (fun _ => True) (fun _ => 1) := by
      have := ncard_eq_MM (J := J) g c (fun _ => True)
      simp only [true_and] at this; exact this
    have e2 : (({v | cov g c' v} : Set W).ncard : ℤ) = MM J g c' (fun _ => True) (fun _ => 1) := by
      have := ncard_eq_MM (J := J) g c' (fun _ => True)
      simp only [true_and] at this; exact this
    have : (({v | cov g c v} : Set W).ncard : ℤ) ≤ ({v | cov g c' v} : Set W).ncard +
        2 * (k + (univ.filter (fun i => signed i = true)).card) := by
      rw [e1, e2]; exact h1
    have h3 : (({v | cov g c v} : Set W).ncard) ≤ ({v | cov g c' v} : Set W).ncard +
        2 * (k + (univ.filter (fun i => signed i = true)).card) := by exact_mod_cast this
    convert h3 using 4

end B1
