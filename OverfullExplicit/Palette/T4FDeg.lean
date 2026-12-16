import OverfullExplicit.Palette.T4F
import OverfullExplicit.Palette.Expand

/-!
# Flow absorber, part F6: greedy buckets, the colouring, and the setup of `sysF`

* `greedy_buckets`: `H` buckets with loads `≤ total/H + wmax` (least-loaded insertion).
* `exists_setup`: for a balanced oriented `D`, buckets by weight, `r` labels from
  `s3_edge_colouring`, and the six-permutation skeleton of `Expand.exists_skeleton6` give an
  `FP` with `ColOK`, the Eulerian/expansion hypotheses of `Flow.route_expander`, and the
  bucket degree bounds `in(z), out(z) ≤ r`.
-/

namespace OverfullExplicit.Palette.T4FDeg

open Finset OverfullExplicit.Palette.T8 OverfullExplicit.Palette.T4F
open scoped Classical

noncomputable section

section Greedy
variable {X : Type} [Fintype X]

/-- **greedy buckets by weight**: `H ≥ 1` buckets, each of load at most `total/H + wmax`
(stated multiplied out: `H · load ≤ total + H · wmax`). -/
theorem greedy_buckets (w : X → ℕ) (wmax H : ℕ) (hw : ∀ x, w x ≤ wmax) (hH : 1 ≤ H) :
    ∃ g : X → Fin H, ∀ z : Fin H,
      H * ∑ x ∈ univ.filter (fun x => g x = z), w x ≤ ∑ x, w x + H * wmax := by
  have key : ∀ s : Finset X, ∃ g : X → Fin H, ∀ z : Fin H,
      H * ∑ x ∈ s.filter (fun x => g x = z), w x ≤ ∑ x ∈ s, w x + H * wmax := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => ⟨0, hH⟩, fun z => by simp⟩
    | insert a s ha ih =>
      obtain ⟨g, hg⟩ := ih
      haveI : Nonempty (Fin H) := ⟨⟨0, hH⟩⟩
      obtain ⟨z0, -, hz0⟩ := Finset.exists_min_image (univ : Finset (Fin H))
        (fun z => ∑ x ∈ s.filter (fun x => g x = z), w x) ⟨⟨0, hH⟩, mem_univ _⟩
      have hmin : H * ∑ x ∈ s.filter (fun x => g x = z0), w x ≤ ∑ x ∈ s, w x := by
        have h1 : ∑ z : Fin H, ∑ x ∈ s.filter (fun x => g x = z0), w x ≤
            ∑ z : Fin H, ∑ x ∈ s.filter (fun x => g x = z), w x :=
          Finset.sum_le_sum fun z _ => hz0 z (mem_univ z)
        rw [Finset.sum_fiberwise s g w] at h1
        simpa using h1
      refine ⟨Function.update g a z0, fun z => ?_⟩
      have hs : ∀ y, y ∈ s → Function.update g a z0 y = g y := fun y hy =>
        Function.update_of_ne (fun h => ha (by rw [← h]; exact hy)) _ _
      have hfil : ∀ z', s.filter (fun x => Function.update g a z0 x = z') =
          s.filter (fun x => g x = z') :=
        fun z' => Finset.filter_congr fun y hy => by rw [hs y hy]
      rw [Finset.filter_insert, Finset.sum_insert ha]
      by_cases hz : z = z0
      · subst hz
        rw [if_pos (by simp), Finset.sum_insert (by simp [ha]), hfil]
        have := hw a
        have h2 : H * w a ≤ w a + H * wmax := by
          have : (H - 1) * w a ≤ H * wmax := by
            calc (H - 1) * w a ≤ H * w a := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
              _ ≤ H * wmax := Nat.mul_le_mul_left _ this
          have e : H * w a = w a + (H - 1) * w a := by
            calc H * w a = (1 + (H - 1)) * w a := by congr 1; omega
              _ = _ := by ring
          omega
        calc H * (w a + ∑ x ∈ s.filter (fun x => g x = z), w x)
            = H * w a + H * ∑ x ∈ s.filter (fun x => g x = z), w x := by ring
          _ ≤ (w a + H * wmax) + ∑ x ∈ s, w x := by omega
          _ = w a + ∑ x ∈ s, w x + H * wmax := by ring
      · rw [if_neg (by simpa using Ne.symm hz), hfil]
        have := hg z
        omega
  simpa using key univ

variable {D : X → X → Prop}

/-- **setup of `sysF`** (F6): buckets by weight, `s3_edge_colouring` for the labels and the
six-permutation skeleton. -/
theorem exists_setup (H r wmax : ℕ) (hH : 1 ≤ H)
    (hwmax : ∀ x, #(univ.filter fun p : DA D => p.1.1 = x) ≤ wmax)
    (hbal : ∀ x, #(univ.filter fun p : DA D => p.1.1 = x) = #(univ.filter fun p : DA D => p.1.2 = x))
    (hr : Fintype.card (DA D) / H + wmax ≤ r) :
    ∃ P : FP X D, P.H = H ∧ P.r = r ∧ ColOK P ∧
      (∀ z, Flow.net (fun p : Fin 6 × Fin P.H => p.2) (fun p => P.π p.1 p.2) P.Earc z = 0) ∧
      (∀ S : Finset (Fin P.H), 2 * S.card ≤ Fintype.card (Fin P.H) →
        (S.card : ℤ) ≤ Flow.cut (fun p : Fin 6 × Fin P.H => p.2) (fun p => P.π p.1 p.2) P.Earc S) ∧
      (∀ z, #(univ.filter fun p : DA D => P.g p.1.1 = z) ≤ r ∧
        #(univ.filter fun p : DA D => P.g p.1.2 = z) ≤ r) := by
  obtain ⟨g, hg⟩ := greedy_buckets (fun x => #(univ.filter fun p : DA D => p.1.1 = x)) wmax H hwmax hH
  have hfib : ∀ f : DA D → X, ∀ z : Fin H,
      #(univ.filter fun p : DA D => g (f p) = z) =
        ∑ x ∈ univ.filter (fun x => g x = z), #(univ.filter fun p : DA D => f p = x) := by
    intro f z
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := univ.filter fun x => g x = z)]
    · apply Finset.sum_congr rfl
      intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      congr 1
      ext p
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨_, h3⟩; exact h3
      · intro h3; exact ⟨by rw [h3, hx], h3⟩
    · intro p hp
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hp ⊢
      exact hp
  have htot : ∑ x, #(univ.filter fun p : DA D => p.1.1 = x) = Fintype.card (DA D) := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := fun p : DA D => p.1.1)
      (s := univ) (t := univ) (fun _ _ => mem_univ _)]
  have hout : ∀ z, #(univ.filter fun p : DA D => g p.1.1 = z) ≤ r := by
    intro z
    rw [hfib (fun p => p.1.1) z]
    have := hg z
    rw [htot] at this
    have h2 : ∑ x ∈ univ.filter (fun x => g x = z), #(univ.filter fun p : DA D => p.1.1 = x) ≤
        Fintype.card (DA D) / H + wmax := by
      have h3 := (Nat.le_div_iff_mul_le (by omega : 0 < H)).mpr (by linarith [this] :
        (∑ x ∈ univ.filter (fun x => g x = z), #(univ.filter fun p : DA D => p.1.1 = x)) * H ≤
          Fintype.card (DA D) + H * wmax)
      rwa [Nat.add_mul_div_left _ _ (by omega : 0 < H)] at h3
    exact h2.trans hr
  have hin : ∀ z, #(univ.filter fun p : DA D => g p.1.2 = z) ≤ r := by
    intro z
    rw [hfib (fun p => p.1.2) z]
    rw [← Finset.sum_congr rfl (fun x _ => hbal x)]
    rw [← hfib (fun p => p.1.1) z]
    exact hout z
  obtain ⟨col, hcol⟩ := s3_edge_colouring (fun p : DA D => g p.1.2) (fun p => g p.1.1) r (fun z => by convert hin z) (fun z => by convert hout z)
  obtain ⟨π, hE, hexp⟩ := Expand.exists_skeleton6 (V := Fin H)
  exact ⟨⟨H, r, g, col, π⟩, rfl, rfl, fun p p' h1 h2 => hcol p p' h1 h2, hE, hexp,
    fun z => ⟨hout z, hin z⟩⟩

end Greedy

end

end OverfullExplicit.Palette.T4FDeg
