import OverfullExplicit.Leaves.Repair

/-!
# Amplified repair: parity-preserving balancing

Common definitions for the amplified repair's switching phase, and the balancing step of the switching lemma:
a proper colouring can be changed, keeping every fine parity `cnt_l(c) mod 2`, so that colour
classes differ by at most `50` covered vertices (swap two dominant Kempe paths with the same pair
of end labels; minimise `Σ_c |cov c|²`).
-/

namespace OverfullExplicit.Leaves.RepairA

open Finset Classical
open OverfullExplicit.Leaves.B1.B1
open OverfullExplicit.Leaves.Repair
open OverfullExplicit.Leaves.Repair.RepairD
open OverfullExplicit.Leaves.Repair.RepairD.KempeB1

noncomputable section

section Defs

variable {V : Type}

/-- the number of vertices covered by the colour `c` -/
def covn [Fintype V] (G : SimpleGraph V) {Δ : ℕ} (g : V → V → Fin Δ) (c : Fin Δ) : ℕ := {v | Cov G g c v}.ncard

/-- `g'` has the same fine parities as `g` -/
def SamePar (G : SimpleGraph V) (part : V → Option (Fin 4)) {Δ : ℕ} (g g' : V → V → Fin Δ) : Prop :=
  ∀ c l, cnt G g' c (fun v => part v = some l) % 2 = cnt G g c (fun v => part v = some l) % 2

lemma SamePar.refl (G : SimpleGraph V) (part : V → Option (Fin 4)) {Δ : ℕ} (g : V → V → Fin Δ) :
    SamePar G part g g := fun _ _ => rfl

lemma SamePar.trans {G : SimpleGraph V} {part : V → Option (Fin 4)} {Δ : ℕ} {g g' g'' : V → V → Fin Δ}
    (h1 : SamePar G part g g') (h2 : SamePar G part g' g'') : SamePar G part g g'' :=
  fun c l => (h2 c l).trans (h1 c l)

lemma covn_eq_MM [Fintype V] (G : SimpleGraph V) {Δ : ℕ} (g : V → V → Fin Δ) (c : Fin Δ) :
    (covn G g c : ℤ) = MM G g c (fun _ => True) (fun _ => 1) := by
  rw [← ncard_eq_MM]; unfold covn; simp

end Defs

section Swap2

variable {V : Type} [Fintype V] {G : SimpleGraph V} {Δ : ℕ} {g : V → V → Fin Δ}

/-- swapping the Kempe paths of two ends with the same (ordered) pair of end labels keeps every
fine parity -/
lemma swap_two (hc : Col G g) (part : V → Option (Fin 4)) {a b : Fin Δ} (hab : a ≠ b) {v1 v2 : V}
    (h1 : IsEnd G g a b v1) (h2 : IsEnd G g a b v2)
    (hn1 : v2 ≠ v1) (hn2 : v2 ≠ iota G g a b v1)
    (hl1 : part v2 = part v1) (hl2 : part (iota G g a b v2) = part (iota G g a b v1)) :
    ∃ g', Col G g' ∧ SamePar G part g g' ∧
      ∀ c v, Cov G g' c v ↔ (if v ∈ ({v1, iota G g a b v1, v2, iota G g a b v2} : Finset V) then
        Cov G g (Equiv.swap a b c) v else Cov G g c v) := by
  set ι := iota G g a b with hι
  have i1 : ι v1 ≠ v1 := (iota_spec hc hab h1).1
  have e1 : IsEnd G g a b (ι v1) := (iota_spec hc hab h1).2.1
  have i2 : ι v2 ≠ v2 := (iota_spec hc hab h2).1
  have e2 : IsEnd G g a b (ι v2) := (iota_spec hc hab h2).2.1
  have hii1 : ι (ι v1) = v1 := iota_inv hc hab h1
  have hii2 : ι (ι v2) = v2 := iota_inv hc hab h2
  have d1 : v1 ≠ ι v1 := fun h => i1 h.symm
  have d2 : v1 ≠ v2 := fun h => hn1 h.symm
  have d3 : v1 ≠ ι v2 := by
    intro h; apply hn2; rw [← hii2, ← h]
  have d4 : ι v1 ≠ v2 := fun h => hn2 h.symm
  have d5 : ι v1 ≠ ι v2 := by
    intro h; apply hn1; rw [← hii2, ← h, hii1]
  have d6 : v2 ≠ ι v2 := fun h => i2 h.symm
  set P : Finset V := {v1, ι v1, v2, ι v2} with hP
  have hPe : ∀ v ∈ P, IsEnd G g a b v := by
    intro v hv
    simp only [hP, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> assumption
  have hPcl : ∀ v ∈ P, ι v ∈ P := by
    intro v hv
    simp only [hP, mem_insert, mem_singleton] at hv ⊢
    rcases hv with rfl | rfl | rfl | rfl
    · simp
    · rw [hii1]; simp
    · simp
    · rw [hii2]; simp
  obtain ⟨g', hcol, hcov⟩ := switch_main hc hab P hPe hPcl
  refine ⟨g', hcol, ?_, hcov⟩
  intro c l
  have hpar : {v | part v = some l ∧ Cov G g' c v}.ncard % 2 =
      ({v | part v = some l ∧ Cov G g c v}.ncard +
        (if c = a ∨ c = b then (P.filter (fun v => part v = some l)).card else 0)) % 2 := by
    convert parity_swap P hPe hcov (fun v => part v = some l) c using 4
    simp only [Finset.card_filter]
    exact sum_congr rfl (fun x _ => by split_ifs <;> rfl)
  show {v | part v = some l ∧ Cov G g' c v}.ncard % 2 = {v | part v = some l ∧ Cov G g c v}.ncard % 2
  rw [hpar]
  have hev : Even (P.filter (fun v => part v = some l)).card := by
    convert card_filter_four_even d1 d2 d3 d4 d5 d6 (fun v => part v = some l)
      (by show part v1 = some l ↔ part v2 = some l; rw [hl1])
      (by show part (ι v1) = some l ↔ part (ι v2) = some l; rw [hl2])
  split_ifs
  · obtain ⟨r, hr⟩ := hev; omega
  · omega

end Swap2

section BalanceMain

variable {V : Type} [Fintype V] {G : SimpleGraph V} {Δ : ℕ}

lemma sum_eps_iota {g : V → V → Fin Δ} (hc : Col G g) {a b : Fin Δ} (hab : a ≠ b) :
    ∑ v ∈ univ.filter (IsEnd G g a b), eps G g a b (iota G g a b v) =
      ∑ v ∈ univ.filter (IsEnd G g a b), eps G g a b v := by
  apply Finset.sum_nbij' (iota G g a b) (iota G g a b)
  · intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv ⊢
    exact (iota_spec hc hab hv).2.1
  · intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv ⊢
    exact (iota_spec hc hab hv).2.1
  · intro v hv
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hv
    exact iota_inv hc hab hv
  · intro v hv
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hv
    exact iota_inv hc hab hv
  · intro v _; rfl

/-- many more `a`-ends than `b`-ends give many ends whose whole path is `a`-dominant -/
lemma dom_card {g : V → V → Fin Δ} (hc : Col G g) {a b : Fin Δ} (hab : a ≠ b) :
    (covn G g a : ℤ) - covn G g b ≤
      ((univ.filter fun v => IsEnd G g a b v ∧ eps G g a b v = 1 ∧
        eps G g a b (iota G g a b v) = 1).card : ℤ) := by
  have hK := K1 (J := G) (g := g) (a := a) (b := b) (fun _ => True) (fun _ => 1)
  rw [← covn_eq_MM, ← covn_eq_MM] at hK
  simp only [if_true, mul_one] at hK
  rw [← hK]
  have h2 := sum_eps_iota hc hab (g := g)
  set E := univ.filter (IsEnd G g a b)
  have hsplit : 2 * ∑ v ∈ E, eps G g a b v ≤ ∑ v ∈ E, (2 * if eps G g a b v = 1 ∧
      eps G g a b (iota G g a b v) = 1 then (1 : ℤ) else 0) := by
    have : 2 * ∑ v ∈ E, eps G g a b v =
        ∑ v ∈ E, (eps G g a b v + eps G g a b (iota G g a b v)) := by
      rw [sum_add_distrib, h2]; ring
    rw [this]
    apply sum_le_sum
    intro v hv
    have hv' : IsEnd G g a b v := by simpa [E] using hv
    have hw : IsEnd G g a b (iota G g a b v) := (iota_spec hc hab hv').2.1
    rcases eps_end hv' with h | h <;> rcases eps_end hw with h' | h' <;> simp [h, h']
  rw [← mul_sum] at hsplit
  have : ∑ v ∈ E, (if eps G g a b v = 1 ∧ eps G g a b (iota G g a b v) = 1 then (1 : ℤ) else 0) =
      ((univ.filter fun v => IsEnd G g a b v ∧ eps G g a b v = 1 ∧
        eps G g a b (iota G g a b v) = 1).card : ℤ) := by
    rw [Finset.card_filter, sum_filter]
    push_cast
    apply sum_congr rfl; intro v _
    by_cases h : IsEnd G g a b v <;> simp [h]
  linarith

/-- one improving step: if `covn a > covn b + 50`, two `a`-dominant paths with the same end labels
are switched -/
lemma improve {g : V → V → Fin Δ} (hc : Col G g) (part : V → Option (Fin 4)) {a b : Fin Δ}
    (hab : a ≠ b) (hgt : covn G g b + 50 < covn G g a) :
    ∃ g', Col G g' ∧ SamePar G part g g' ∧
      ∑ c, (covn G g' c : ℤ) ^ 2 < ∑ c, (covn G g c : ℤ) ^ 2 := by
  set ι := iota G g a b
  set Dm := univ.filter fun v => IsEnd G g a b v ∧ eps G g a b v = 1 ∧ eps G g a b (ι v) = 1
  have hD : 50 < Dm.card := by
    have := dom_card hc hab (g := g)
    have h' : ((covn G g b : ℕ) : ℤ) + 50 < covn G g a := by exact_mod_cast hgt
    have : (50 : ℤ) < Dm.card := by linarith
    exact_mod_cast this
  obtain ⟨y, -, hy⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := Dm) (t := (univ : Finset (Option (Fin 4) × Option (Fin 4))))
    (f := fun v => (part v, part (ι v))) (n := 2) (fun _ _ => mem_univ _)
    (by simp; omega)
  set Fb := Dm.filter fun v => (part v, part (ι v)) = y
  obtain ⟨v1, hv1⟩ : Fb.Nonempty := by
    rw [← card_pos]; omega
  have hFe : (Fb.erase v1).erase (ι v1) |>.Nonempty := by
    rw [← card_pos]
    have h1 := card_erase_le (s := Fb) (a := v1)
    have h2 := Finset.card_erase_of_mem hv1
    have h3 := Finset.pred_card_le_card_erase (s := Fb.erase v1) (a := ι v1)
    omega
  obtain ⟨v2, hv2⟩ := hFe
  simp only [mem_erase] at hv2
  obtain ⟨hv2a, hv2b, hv2F⟩ := hv2
  have m1 := (mem_filter.1 hv1)
  have m2 := (mem_filter.1 hv2F)
  have md1 := (mem_filter.1 m1.1).2
  have md2 := (mem_filter.1 m2.1).2
  have ty := m1.2.trans m2.2.symm
  simp only [Prod.mk.injEq] at ty
  obtain ⟨g', hcol, hpar, hcov⟩ := swap_two hc part hab md1.1 md2.1 hv2b hv2a ty.1.symm ty.2.symm
  refine ⟨g', hcol, hpar, ?_⟩
  -- the counts: `a` loses four covered ends, `b` gains four
  set P : Finset V := {v1, ι v1, v2, ι v2}
  have hPe : ∀ v ∈ P, IsEnd G g a b v ∧ eps G g a b v = 1 := by
    intro v hv
    simp only [P, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨md1.1, md1.2.1⟩
    · exact ⟨(iota_spec hc hab md1.1).2.1, md1.2.2⟩
    · exact ⟨md2.1, md2.2.1⟩
    · exact ⟨(iota_spec hc hab md2.1).2.1, md2.2.2⟩
  have hM := fun c => MM_switch hab (fun v hv => (hPe v hv).1) hcov (fun _ => True) (fun _ => 1) c
  have hsum : ∑ v ∈ P, eps G g a b v = 4 := by
    have hcard : P.card = 4 := by
      have i1 : ι v1 ≠ v1 := (iota_spec hc hab md1.1).1
      have i2 : ι v2 ≠ v2 := (iota_spec hc hab md2.1).1
      have hii2 : ι (ι v2) = v2 := iota_inv hc hab md2.1
      have hii1 : ι (ι v1) = v1 := iota_inv hc hab md1.1
      have d3 : v1 ≠ ι v2 := by
        intro h; apply hv2a; rw [← hii2, ← h]
      have d5 : ι v1 ≠ ι v2 := by
        intro h; apply hv2b; rw [← hii2, ← h, hii1]
      simp only [P]
      rw [card_insert_of_notMem (by simp [i1.symm, Ne.symm hv2b, d3, Ne.symm hv2a]),
        card_insert_of_notMem (by simp [hv2a, d5, Ne.symm hv2a]),
        card_insert_of_notMem (by simp [i2.symm]), card_singleton]
    rw [sum_congr rfl (fun v hv => (hPe v hv).2)]
    simp [hcard]
  apply sq_drop (fun c => (covn G g c : ℤ)) (fun c => (covn G g' c : ℤ)) hab 4
  · intro c
    rw [covn_eq_MM, covn_eq_MM, hM c]
    simp [hsum]
  · norm_num
  · have : ((covn G g b : ℕ) : ℤ) + 50 < covn G g a := by exact_mod_cast hgt
    show (4 : ℤ) < (covn G g a : ℤ) - covn G g b
    linarith

/-- **Balancing.** Any proper colouring has a proper recolouring with the same fine parities in
which colour classes differ by at most `50` covered vertices. -/
theorem balance (part : V → Option (Fin 4)) {g : V → V → Fin Δ} (hc : Col G g) :
    ∃ g', Col G g' ∧ SamePar G part g g' ∧ ∀ c c', covn G g' c ≤ covn G g' c' + 50 := by
  obtain ⟨g0, hg0, hmin⟩ := Set.exists_min_image {g' | Col G g' ∧ SamePar G part g g'}
    (fun g' => ∑ c, (covn G g' c : ℤ) ^ 2) (Set.toFinite _) ⟨g, hc, SamePar.refl G part g⟩
  refine ⟨g0, hg0.1, hg0.2, fun c c' => ?_⟩
  by_contra hlt
  push Not at hlt
  have hne : c ≠ c' := by rintro rfl; omega
  obtain ⟨g1, h1, h2, h3⟩ := improve hg0.1 part hne hlt
  have := hmin g1 ⟨h1, hg0.2.trans h2⟩
  linarith

/-- the colour classes of a balanced colouring are at most the average plus `50` -/
lemma covn_le_avg {g : V → V → Fin Δ} (hc : Col G g) (hbal : ∀ c c', covn G g c ≤ covn G g c' + 50)
    (c : Fin Δ) : Δ * covn G g c ≤ 2 * G.edgeFinset.card + 50 * Δ := by
  have hsum := sum_cnt G hc (fun _ => True)
  have e1 : ∀ c', cnt G g c' (fun _ => True) = covn G g c' := by
    intro c'; unfold cnt covn; simp
  simp only [e1, if_true] at hsum
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges] at hsum
  calc Δ * covn G g c = ∑ _c' : Fin Δ, covn G g c := by simp
    _ ≤ ∑ c' : Fin Δ, (covn G g c' + 50) := sum_le_sum (fun c' _ => hbal c c')
    _ = 2 * G.edgeFinset.card + 50 * Δ := by rw [sum_add_distrib, hsum]; simp [mul_comm]

end BalanceMain

end

end OverfullExplicit.Leaves.RepairA
