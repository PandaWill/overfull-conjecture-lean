import OverfullExplicit.Palette.T7P

/-!
# T8 with the prepaid budget: the iteration over the pieces

The charge after `k` pieces:
* at a vertex: `χ8 k v = F0w v + load8 k v + 2 · #{f ∈ [k, nF) | v ∈ X_f}`, where `F0w ≥ deg F0`
  is the (prepaid) weight of the forbidden base graph `F0` and `X_f` the colour-carrying vertices
  of piece `f`;
* at a colour: `χ8c k c = cdeg F0 c + cload8 k c + (L-1)/2 · Σ_{f ∈ [k, nF)} cdeg J_f c`.

`Inv8P` keeps `χ8 ≤ capV`, `χ8c ≤ capC` (one combined cap, no separate thresholds on R-loads).
T7 is called with `Zv = {θV < χ8}`, `Zc = {θC < χ8c}`; by `chi8_sum`, `#Zv ≤ T/θV` and
`#Zc ≤ TC/θC`.  The spare-colour condition (C0) is checked with `fc x ≤ (capV + U)/2`
(`hfc`: `2 #F0c_x ≤ F0w x + U`, and each `R_f` is balanced).
-/

namespace OverfullExplicit.Palette

open Finset
open scoped Classical

noncomputable section
namespace T8
namespace E4

variable {V : Type} [Fintype V] (S : Setting V)

/-- the outstanding vertex commitments: pieces `f ∈ [k, nF)` whose `X_f` contains `v` -/
def cmt (Jc : ℕ → V → Fin S.Δ → Prop) (k nF : ℕ) (v : V) : ℕ :=
  #((Ico k nF).filter fun f => v ∈ Xof S (Jc f))

/-- the outstanding colour commitments (occurrences) -/
def ccmt (Jc : ℕ → V → Fin S.Δ → Prop) (k nF : ℕ) (c : Fin S.Δ) : ℕ :=
  ∑ f ∈ Ico k nF, cdeg8 S (Jc f) c

/-- the vertex charge -/
def chi8 (F0w : V → ℝ) (Jc : ℕ → V → Fin S.Δ → Prop) (nF : ℕ)
    (Re : ℕ → V → V → Prop) (Rc : ℕ → V → Fin S.Δ → Prop) (k : ℕ) (v : V) : ℝ :=
  F0w v + load8 S Re Rc k v + 2 * cmt S Jc k nF v

/-- the colour charge -/
def chi8c (L : ℕ) (F0c : V → Fin S.Δ → Prop) (Jc : ℕ → V → Fin S.Δ → Prop) (nF : ℕ)
    (Rc : ℕ → V → Fin S.Δ → Prop) (k : ℕ) (c : Fin S.Δ) : ℝ :=
  cdeg8 S F0c c + cload8 S Rc k c + ((L : ℝ) - 1) / 2 * ccmt S Jc k nF c

/-- the invariant of the prepaid iteration -/
structure Inv8P (L : ℕ) (capV capC : ℝ) (F0e : V → V → Prop) (F0c : V → Fin S.Δ → Prop) (F0w : V → ℝ)
    (Je : ℕ → V → V → Prop) (Jc : ℕ → V → Fin S.Δ → Prop) (nF k : ℕ)
    (Re : ℕ → V → V → Prop) (Rc : ℕ → V → Fin S.Δ → Prop) : Prop where
  out : ∀ f < k, S.Sub (Re f) (Rc f) ∧ S.Bal (Re f) (Rc f) ∧
    tot (Re f) ≤ L * #(Xof S (Jc f)) ∧ #(univ.filter fun p : V × Fin S.Δ => Rc f p.1 p.2) ≤ L * #(Xof S (Jc f)) ∧
    S.Dec (Re f) (Rc f) ∧ S.Dec (fun u v => Re f u v ∨ Je f u v) (fun v c => Rc f v c ∨ Jc f v c)
  avoid0 : ∀ f < k, (∀ u v, Re f u v → ¬ F0e u v) ∧ (∀ v c, Rc f v c → ¬ F0c v c)
  avoidJ : ∀ f < k, (∀ u v, Re f u v → ¬ Je f u v) ∧ (∀ v c, Rc f v c → ¬ Jc f v c)
  disj : ∀ f < k, ∀ f' < k, f ≠ f' → (∀ u v, Re f u v → ¬ Re f' u v) ∧ (∀ v c, Rc f v c → ¬ Rc f' v c)
  cap : ∀ v, chi8 S F0w Jc nF Re Rc k v ≤ capV
  capc : ∀ c, chi8c S L F0c Jc nF Rc k c ≤ capC

variable {S}

lemma tot_eq_sum (E : V → V → Prop) : tot E = ∑ v, #(univ.filter fun w => E v w) := by
  unfold tot
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp only [Finset.card_filter]

/-- the pairs of a matching-balanced `J` are at most its colour-carrying vertices -/
lemma card_Jc_le {Jc : V → Fin S.Δ → Prop} (hu : ∀ v c c', Jc v c → Jc v c' → c = c') :
    #(univ.filter fun p : V × Fin S.Δ => Jc p.1 p.2) ≤ #(Xof S Jc) := by
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · intro p hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hp
    simp only [Xof, coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
    exact ⟨p.2, hp⟩
  · intro p hp q hq h
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hp hq
    exact Prod.ext h (hu _ _ _ hp (h ▸ hq))

lemma sum_cmt (Jc : ℕ → V → Fin S.Δ → Prop) (k nF : ℕ) :
    ∑ v, cmt S Jc k nF v = ∑ f ∈ Ico k nF, #(Xof S (Jc f)) := by
  unfold cmt
  simp_rw [card_filter]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun f _ => ?_
  rw [← card_filter]; congr 1; ext; simp

lemma sum_load8 (Re : ℕ → V → V → Prop) (Rc : ℕ → V → Fin S.Δ → Prop) (k : ℕ) :
    ∑ v, load8 S Re Rc k v = ∑ f ∈ range k, (tot (Re f) + #(univ.filter fun p : V × Fin S.Δ => Rc f p.1 p.2)) := by
  unfold load8
  rw [Finset.sum_comm]
  refine sum_congr rfl fun f _ => ?_
  rw [sum_deg8]; rfl

lemma sum_cload8 (Rc : ℕ → V → Fin S.Δ → Prop) (k : ℕ) :
    ∑ c, cload8 S Rc k c = ∑ f ∈ range k, #(univ.filter fun p : V × Fin S.Δ => Rc f p.1 p.2) := by
  unfold cload8
  rw [Finset.sum_comm]
  exact sum_congr rfl fun f _ => sum_cdeg8 S (Rc f)

section Sum
variable {L : ℕ} {capV capC : ℝ} {F0e : V → V → Prop} {F0c : V → Fin S.Δ → Prop} {F0w : V → ℝ}
variable {Je : ℕ → V → V → Prop} {Jc : ℕ → V → Fin S.Δ → Prop} {nF k : ℕ}
variable {Re : ℕ → V → V → Prop} {Rc : ℕ → V → Fin S.Δ → Prop}

/-- **the vertex sum**: `Σ_v χ8 ≤ T0 + 2L Σ_f #X_f` -/
lemma chi8_sum (hI : Inv8P S L capV capC F0e F0c F0w Je Jc nF k Re Rc) (hk : k ≤ nF) (hL : 1 ≤ L)
    {T0 : ℝ} (hT0 : ∑ v, F0w v ≤ T0) :
    ∑ v, chi8 S F0w Jc nF Re Rc k v ≤ T0 + 2 * L * ∑ f ∈ range nF, (#(Xof S (Jc f)) : ℝ) := by
  unfold chi8
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum]
  have h1 : (∑ v, (load8 S Re Rc k v : ℝ)) ≤ ∑ f ∈ range k, 2 * L * (#(Xof S (Jc f)) : ℝ) := by
    have := sum_load8 (S := S) Re Rc k
    have e : (∑ v, (load8 S Re Rc k v : ℝ)) = ∑ f ∈ range k,
        ((tot (Re f) : ℝ) + #(univ.filter fun p : V × Fin S.Δ => Rc f p.1 p.2)) := by exact_mod_cast this
    rw [e]
    refine sum_le_sum fun f hf => ?_
    obtain ⟨-, -, a, b, -⟩ := hI.out f (mem_range.1 hf)
    have a' : (tot (Re f) : ℝ) ≤ L * #(Xof S (Jc f)) := by exact_mod_cast a
    have b' : (#(univ.filter fun p : V × Fin S.Δ => Rc f p.1 p.2) : ℝ) ≤ L * #(Xof S (Jc f)) := by exact_mod_cast b
    linarith
  have h2 : (∑ v, (cmt S Jc k nF v : ℝ)) = ∑ f ∈ Ico k nF, (#(Xof S (Jc f)) : ℝ) := by
    exact_mod_cast sum_cmt Jc k nF
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hsplit : ∑ f ∈ range nF, (#(Xof S (Jc f)) : ℝ) =
      ∑ f ∈ range k, (#(Xof S (Jc f)) : ℝ) + ∑ f ∈ Ico k nF, (#(Xof S (Jc f)) : ℝ) := by
    rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le k) hk, range_eq_Ico]
  have h3 : ∑ f ∈ Ico k nF, (2 : ℝ) * #(Xof S (Jc f)) ≤ ∑ f ∈ Ico k nF, 2 * L * (#(Xof S (Jc f)) : ℝ) :=
    sum_le_sum fun f _ => by nlinarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ #(Xof S (Jc f)))]
  rw [← mul_sum] at h3
  rw [← mul_sum] at h1
  rw [h2]
  have : 2 * ↑L * ∑ f ∈ range nF, (#(Xof S (Jc f)) : ℝ) = 2 * ↑L * ∑ f ∈ range k, (#(Xof S (Jc f)) : ℝ) +
      2 * ↑L * ∑ f ∈ Ico k nF, (#(Xof S (Jc f)) : ℝ) := by rw [hsplit]; ring
  rw [← mul_sum] at h3
  linarith

/-- **the colour sum**: `Σ_c χ8c ≤ T0c + L Σ_f #X_f` -/
lemma chi8c_sum (hI : Inv8P S L capV capC F0e F0c F0w Je Jc nF k Re Rc) (hk : k ≤ nF) (hL : 1 ≤ L)
    (hJu : ∀ f < nF, ∀ v c c', Jc f v c → Jc f v c' → c = c')
    {T0c : ℝ} (hT0 : (#(univ.filter fun p : V × Fin S.Δ => F0c p.1 p.2) : ℝ) ≤ T0c) :
    ∑ c, chi8c S L F0c Jc nF Rc k c ≤ T0c + L * ∑ f ∈ range nF, (#(Xof S (Jc f)) : ℝ) := by
  unfold chi8c
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum]
  have h0 : (∑ c, (cdeg8 S F0c c : ℝ)) ≤ T0c := by
    have := sum_cdeg8 S F0c
    have e : (∑ c, (cdeg8 S F0c c : ℝ)) = #(univ.filter fun p : V × Fin S.Δ => F0c p.1 p.2) := by
      exact_mod_cast this
    linarith
  have h1 : (∑ c, (cload8 S Rc k c : ℝ)) ≤ ∑ f ∈ range k, L * (#(Xof S (Jc f)) : ℝ) := by
    have := sum_cload8 (S := S) Rc k
    have e : (∑ c, (cload8 S Rc k c : ℝ)) = ∑ f ∈ range k,
        (#(univ.filter fun p : V × Fin S.Δ => Rc f p.1 p.2) : ℝ) := by exact_mod_cast this
    rw [e]
    refine sum_le_sum fun f hf => ?_
    obtain ⟨-, -, -, b, -⟩ := hI.out f (mem_range.1 hf)
    exact_mod_cast b
  have h2 : (∑ c, (ccmt S Jc k nF c : ℝ)) ≤ ∑ f ∈ Ico k nF, (#(Xof S (Jc f)) : ℝ) := by
    unfold ccmt
    push_cast
    rw [Finset.sum_comm]
    refine sum_le_sum fun f hf => ?_
    have := sum_cdeg8 S (Jc f)
    have hf' : f < nF := (mem_Ico.1 hf).2
    have h := card_Jc_le (S := S) (hJu f hf')
    have e : (∑ c, (cdeg8 S (Jc f) c : ℝ)) = #(univ.filter fun p : V × Fin S.Δ => Jc f p.1 p.2) := by
      exact_mod_cast this
    rw [e]; exact_mod_cast h
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hω : 0 ≤ ((L : ℝ) - 1) / 2 := by linarith
  have h2' : ((L : ℝ) - 1) / 2 * ∑ c, (ccmt S Jc k nF c : ℝ) ≤ L * ∑ f ∈ Ico k nF, (#(Xof S (Jc f)) : ℝ) := by
    have hs : 0 ≤ ∑ f ∈ Ico k nF, (#(Xof S (Jc f)) : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_left h2 hω
    nlinarith
  rw [← mul_sum] at h1
  have hsplit : ∑ f ∈ range nF, (#(Xof S (Jc f)) : ℝ) =
      ∑ f ∈ range k, (#(Xof S (Jc f)) : ℝ) + ∑ f ∈ Ico k nF, (#(Xof S (Jc f)) : ℝ) := by
    rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le k) hk, range_eq_Ico]
  rw [hsplit]
  linarith

/-- Markov: the saturated set is small -/
lemma markov_card {α : Type} [Fintype α] (g : α → ℝ) (hg : ∀ x, 0 ≤ g x) {θ T : ℝ} (hθ : 0 < θ)
    (hT : ∑ x, g x ≤ T) : (#(univ.filter fun x => θ < g x) : ℝ) ≤ T / θ := by
  rw [le_div_iff₀ hθ]
  have : ∑ x ∈ univ.filter (fun x => θ < g x), θ ≤ ∑ x ∈ univ.filter (fun x => θ < g x), g x :=
    sum_le_sum fun x hx => (mem_filter.1 hx).2.le
  rw [sum_const, nsmul_eq_mul] at this
  have h2 : ∑ x ∈ univ.filter (fun x => θ < g x), g x ≤ ∑ x, g x :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hg x)
  linarith

end Sum

section Step
variable {L K : ℕ} {capV capC θV θC : ℝ} {F0e : V → V → Prop} {F0c : V → Fin S.Δ → Prop} {F0w : V → ℝ}
variable {Je : ℕ → V → V → Prop} {Jc : ℕ → V → Fin S.Δ → Prop} {nF : ℕ}

/-- the T7 oracle with exact costs, as consumed by the iteration -/
def T7Orc (S : Setting V) (L K : ℕ) (gV gC TF zV : ℝ) : Prop :=
  ∀ (Je' : V → V → Prop) (Jc' : V → Fin S.Δ → Prop), S.Sub Je' Jc' → S.Bal Je' Jc' →
    (∀ u v w, Je' u v → Je' u w → v = w) → #(Xof S Jc') ≤ K →
    ∀ (Fe : V → V → Prop) (Fc : V → Fin S.Δ → Prop), S.Sub Fe Fc → S.Dg2 Fe Fc gV gC →
    ((tot Fe : ℕ) : ℝ) ≤ TF →
    ∀ (Zv : Finset V) (Zc : Finset (Fin S.Δ)), (#Zv : ℝ) ≤ zV →
    ((#(Xof S Jc') : ℝ) + ∑ x ∈ Xof S Jc', ((#(univ.filter fun c => c ∉ S.P x) : ℝ) +
      #(univ.filter fun c => Fc x c)) + #Zc < S.Δ) →
    ∃ (Re : V → V → Prop) (Rc : V → Fin S.Δ → Prop), T7OutP S L K Je' Jc' Fe Fc Zv Zc Re Rc

/-- the hypotheses of the prepaid iteration -/
structure Hyp8P (S : Setting V) (L K : ℕ) (capV capC θV θC : ℝ) (F0e : V → V → Prop)
    (F0c : V → Fin S.Δ → Prop) (F0w : V → ℝ) (Je : ℕ → V → V → Prop) (Jc : ℕ → V → Fin S.Δ → Prop)
    (nF : ℕ) (T TC U Hs : ℝ) : Prop where
  hL : 3 ≤ L
  F0 : S.Sub F0e F0c
  F0w_deg : ∀ v, (deg8 S F0e F0c v : ℝ) ≤ F0w v
  F0w_nn : ∀ v, 0 ≤ F0w v
  hfc : ∀ v, 2 * (#(univ.filter fun c => F0c v c) : ℝ) ≤ F0w v + U
  J : ∀ f < nF, S.Sub (Je f) (Jc f) ∧ S.Bal (Je f) (Jc f) ∧
      (∀ u v w, Je f u v → Je f u w → v = w) ∧ #(Xof S (Jc f)) ≤ K ∧
      (∀ u v, Je f u v → F0e u v) ∧ (∀ v c, Jc f v c → F0c v c) ∧
      ∑ x ∈ Xof S (Jc f), (#(univ.filter fun c => c ∉ S.P x) : ℝ) ≤ Hs
  sumV : ∑ v, F0w v + 2 * L * ∑ f ∈ range nF, (#(Xof S (Jc f)) : ℝ) ≤ T
  sumC : (#(univ.filter fun p : V × Fin S.Δ => F0c p.1 p.2) : ℝ) +
      L * ∑ f ∈ range nF, (#(Xof S (Jc f)) : ℝ) ≤ TC
  θV0 : 0 < θV
  θC0 : 0 < θC
  capVθ : θV + 4 ≤ capV
  capCθ : θC + ((L : ℝ) + 1) * ((K : ℝ) / 2) ≤ capC
  hU : 0 ≤ capV + U
  c0 : (K : ℝ) + Hs + K * ((capV + U) / 2) + TC / θC < S.Δ

lemma Jc_unique {Je : V → V → Prop} {Jc : V → Fin S.Δ → Prop} (hB : S.Bal Je Jc)
    (hm : ∀ u v w, Je u v → Je u w → v = w) : ∀ v c c', Jc v c → Jc v c' → c = c' :=
  (j_unique S Je Jc hB hm).1

lemma chi8_nn {Re : ℕ → V → V → Prop} {Rc : ℕ → V → Fin S.Δ → Prop} (hw : ∀ v, 0 ≤ F0w v) (k : ℕ) (v : V) :
    0 ≤ chi8 S F0w Jc nF Re Rc k v := by
  unfold chi8; have := hw v; positivity

lemma chi8c_nn {Rc : ℕ → V → Fin S.Δ → Prop} (hL : 1 ≤ L) (k : ℕ) (c : Fin S.Δ) :
    0 ≤ chi8c S L F0c Jc nF Rc k c := by
  unfold chi8c
  have : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have : 0 ≤ ((L : ℝ) - 1) / 2 := by linarith
  positivity

lemma cmt_succ (k : ℕ) (hk : k < nF) (v : V) :
    cmt S Jc k nF v = cmt S Jc (k + 1) nF v + (if v ∈ Xof S (Jc k) then 1 else 0) := by
  unfold cmt
  rw [← Finset.insert_Ico_add_one_left_eq_Ico hk, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · simp

lemma ccmt_succ (k : ℕ) (hk : k < nF) (c : Fin S.Δ) :
    ccmt S Jc k nF c = ccmt S Jc (k + 1) nF c + cdeg8 S (Jc k) c := by
  unfold ccmt
  rw [← Finset.insert_Ico_add_one_left_eq_Ico hk, sum_insert (by simp), add_comm]

set_option maxHeartbeats 1000000 in
lemma step8P {T TC U Hs : ℝ} (H : Hyp8P S L K capV capC θV θC F0e F0c F0w Je Jc nF T TC U Hs)
    (T7 : T7Orc S L K capV capC T (T / θV))
    {k : ℕ} (hk : k < nF) {Re : ℕ → V → V → Prop} {Rc : ℕ → V → Fin S.Δ → Prop}
    (hI : Inv8P S L capV capC F0e F0c F0w Je Jc nF k Re Rc) :
    ∃ (Rek : V → V → Prop) (Rck : V → Fin S.Δ → Prop),
      Inv8P S L capV capC F0e F0c F0w Je Jc nF (k + 1) (fun f => if f = k then Rek else Re f)
        (fun f => if f = k then Rck else Rc f) := by
  have hL1 : 1 ≤ L := by have := H.hL; omega
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hJu : ∀ f < nF, ∀ v c c', Jc f v c → Jc f v c' → c = c' :=
    fun f hf => Jc_unique (H.J f hf).2.1 (H.J f hf).2.2.1
  -- the forbidden graph
  obtain ⟨Fe, hFeI⟩ : ∃ Fe : V → V → Prop, ∀ u v, Fe u v ↔ F0e u v ∨ ∃ f < k, Re f u v :=
    ⟨fun u v => F0e u v ∨ ∃ f < k, Re f u v, fun _ _ => Iff.rfl⟩
  obtain ⟨Fc, hFcI⟩ : ∃ Fc : V → Fin S.Δ → Prop, ∀ v c, Fc v c ↔ F0c v c ∨ ∃ f < k, Rc f v c :=
    ⟨fun v c => F0c v c ∨ ∃ f < k, Rc f v c, fun _ _ => Iff.rfl⟩
  have hFsub : S.Sub Fe Fc := by
    constructor
    · intro u v h
      rcases (hFeI u v).1 h with h | ⟨f, hf, h⟩
      · obtain ⟨a, b⟩ := H.F0.1 u v h; exact ⟨a, (hFeI v u).2 (Or.inl b)⟩
      · obtain ⟨a, b⟩ := (hI.out f hf).1.1 u v h; exact ⟨a, (hFeI v u).2 (Or.inr ⟨f, hf, b⟩)⟩
    · intro v c h
      rcases (hFcI v c).1 h with h | ⟨f, hf, h⟩
      · exact H.F0.2 v c h
      · exact (hI.out f hf).1.2 v c h
  -- degrees of the forbidden graph
  have hdegE : ∀ v, (#(univ.filter fun w => Fe v w) : ℝ) ≤ #(univ.filter fun w => F0e v w) +
      ∑ f ∈ range k, (#(univ.filter fun w => Re f v w) : ℝ) := by
    intro v
    have a := card_filter_union_le (fun w => F0e v w) (fun f w => Re f v w) k
    have e1 : (univ.filter fun w => Fe v w) = univ.filter (fun w => F0e v w ∨ ∃ f < k, Re f v w) := by
      ext w; simp only [mem_filter, mem_univ, true_and]; exact hFeI v w
    rw [e1]; exact_mod_cast a
  have hdegC : ∀ v, (#(univ.filter fun c => Fc v c) : ℝ) ≤ #(univ.filter fun c => F0c v c) +
      ∑ f ∈ range k, (#(univ.filter fun c => Rc f v c) : ℝ) := by
    intro v
    have a := card_filter_union_le (fun c => F0c v c) (fun f c => Rc f v c) k
    have e1 : (univ.filter fun c => Fc v c) = univ.filter (fun c => F0c v c ∨ ∃ f < k, Rc f v c) := by
      ext w; simp only [mem_filter, mem_univ, true_and]; exact hFcI v w
    rw [e1]; exact_mod_cast a
  have hload : ∀ v, (load8 S Re Rc k v : ℝ) = ∑ f ∈ range k, (#(univ.filter fun w => Re f v w) : ℝ) +
      ∑ f ∈ range k, (#(univ.filter fun c => Rc f v c) : ℝ) := by
    intro v; unfold load8 deg8; push_cast; rw [sum_add_distrib]
  have hdegF : ∀ v, (#(univ.filter fun w => Fe v w) : ℝ) + #(univ.filter fun c => Fc v c) ≤
      F0w v + load8 S Re Rc k v := by
    intro v
    have := H.F0w_deg v
    unfold deg8 at this; push_cast at this
    have := hdegE v; have := hdegC v; have := hload v
    linarith
  have hchiV : ∀ v, F0w v + load8 S Re Rc k v ≤ chi8 S F0w Jc nF Re Rc k v := by
    intro v; unfold chi8; have : (0 : ℝ) ≤ cmt S Jc k nF v := Nat.cast_nonneg _; linarith
  have hFd : S.Dg2 Fe Fc capV capC := by
    constructor
    · intro v; have := hdegF v; have := hchiV v; have := hI.cap v; linarith
    · intro c
      have a := card_filter_union_le (fun v => F0c v c) (fun f v => Rc f v c) k
      have e2 : (univ.filter fun v => Fc v c) = univ.filter (fun v => F0c v c ∨ ∃ f < k, Rc f v c) := by
        ext w; simp only [mem_filter, mem_univ, true_and]; exact hFcI w c
      have c2 : (#(univ.filter fun v => Fc v c) : ℝ) ≤ #(univ.filter fun v => F0c v c) +
          ∑ f ∈ range k, (#(univ.filter fun v => Rc f v c) : ℝ) := by
        rw [e2]; exact_mod_cast a
      have c3 : (cload8 S Rc k c : ℝ) = ∑ f ∈ range k, (#(univ.filter fun v => Rc f v c) : ℝ) := by
        unfold cload8 cdeg8; push_cast; rfl
      have c4 := hI.capc c
      unfold chi8c cdeg8 at c4
      have : (0 : ℝ) ≤ ((L : ℝ) - 1) / 2 * ccmt S Jc k nF c := by
        have : 0 ≤ ((L : ℝ) - 1) / 2 := by linarith
        positivity
      unfold cdeg8 at c3
      linarith
  have hsumV := chi8_sum hI hk.le hL1 (T0 := ∑ v, F0w v) le_rfl
  have hsumV' : ∑ v, chi8 S F0w Jc nF Re Rc k v ≤ T := hsumV.trans H.sumV
  have hFt : ((tot Fe : ℕ) : ℝ) ≤ T := by
    rw [tot_eq_sum]; push_cast
    refine le_trans ?_ hsumV'
    refine sum_le_sum fun v _ => ?_
    have := hdegF v; have := hchiV v
    have : (0 : ℝ) ≤ #(univ.filter fun c => Fc v c) := Nat.cast_nonneg _
    linarith
  -- the saturated sets
  set Zv : Finset V := univ.filter fun v => θV < chi8 S F0w Jc nF Re Rc k v with hZv
  set Zc : Finset (Fin S.Δ) := univ.filter fun c => θC < chi8c S L F0c Jc nF Rc k c with hZc
  have hZv' : (#Zv : ℝ) ≤ T / θV := markov_card _ (chi8_nn H.F0w_nn k) H.θV0 hsumV'
  have hsumC := chi8c_sum hI hk.le hL1 hJu (T0c := (#(univ.filter fun p : V × Fin S.Δ => F0c p.1 p.2) : ℝ)) le_rfl
  have hZc' : (#Zc : ℝ) ≤ TC / θC := markov_card _ (chi8c_nn hL1 k) H.θC0 (hsumC.trans H.sumC)
  obtain ⟨hs, hb, hm, hK, hJF0e, hJF0c, hHs⟩ := H.J k hk
  -- (C0)
  have hfcx : ∀ x, 2 * (#(univ.filter fun c => Fc x c) : ℝ) ≤ capV + U := by
    intro x
    have h1 := hdegC x
    have h2 := H.hfc x
    have hbal : ∀ f < k, (#(univ.filter fun c => Rc f x c) : ℝ) = #(univ.filter fun w => Re f x w) := by
      intro f hf; exact_mod_cast ((hI.out f hf).2.1.1 x).symm
    have h3 : ∑ f ∈ range k, (#(univ.filter fun c => Rc f x c) : ℝ) =
        ∑ f ∈ range k, (#(univ.filter fun w => Re f x w) : ℝ) :=
      sum_congr rfl fun f hf => hbal f (mem_range.1 hf)
    have h4 := hload x
    have h5 := hchiV x
    have h6 := hI.cap x
    linarith
  have hC0 : (#(Xof S (Jc k)) : ℝ) + ∑ x ∈ Xof S (Jc k), ((#(univ.filter fun c => c ∉ S.P x) : ℝ) +
      #(univ.filter fun c => Fc x c)) + #Zc < S.Δ := by
    rw [sum_add_distrib]
    have hK' : (#(Xof S (Jc k)) : ℝ) ≤ K := by exact_mod_cast hK
    have h1 : ∑ x ∈ Xof S (Jc k), (#(univ.filter fun c => Fc x c) : ℝ) ≤ K * ((capV + U) / 2) := by
      calc _ ≤ ∑ x ∈ Xof S (Jc k), (capV + U) / 2 := sum_le_sum fun x _ => by linarith [hfcx x]
        _ = #(Xof S (Jc k)) * ((capV + U) / 2) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ K * ((capV + U) / 2) := mul_le_mul_of_nonneg_right hK' (by linarith [H.hU])
    have := H.c0
    linarith
  obtain ⟨Rek, Rck, hout⟩ := T7 (Je k) (Jc k) hs hb hm hK Fe Fc hFsub hFd hFt Zv Zc hZv' hC0
  obtain ⟨o1, o2, o3, o4, oX, o4d, oZ, oC, oT, oTc, o9, o10⟩ := hout
  refine ⟨Rek, Rck, ?_⟩
  have hold : ∀ f < k, (fun f => if f = k then Rek else Re f) f = Re f := by
    intro f hf; simp [show f ≠ k by omega]
  have hold' : ∀ f < k, (fun f => if f = k then Rck else Rc f) f = Rc f := by
    intro f hf; simp [show f ≠ k by omega]
  have hld : ∀ v, (load8 S (fun f => if f = k then Rek else Re f)
      (fun f => if f = k then Rck else Rc f) (k + 1) v : ℝ) = load8 S Re Rc k v + deg8 S Rek Rck v := by
    intro v
    unfold load8
    rw [sum_range_succ]
    simp only [if_true]
    push_cast
    congr 1
    exact_mod_cast sum_congr rfl fun f hf => by
      simp [show f ≠ k by have := mem_range.1 hf; omega]
  have hcld : ∀ c, (cload8 S (fun f => if f = k then Rck else Rc f) (k + 1) c : ℝ) =
      cload8 S Rc k c + cdeg8 S Rck c := by
    intro c
    unfold cload8
    rw [sum_range_succ]
    simp only [if_true]
    push_cast
    congr 1
    exact_mod_cast sum_congr rfl fun f hf => by
      simp [show f ≠ k by have := mem_range.1 hf; omega]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    by_cases h : f = k
    · subst h; simp only [if_true]; exact ⟨o1, o2, oT, oTc, o9, o10⟩
    · simp only [h, if_false]; exact (hI.out f (by omega))
  · intro f hf
    by_cases h : f = k
    · subst h; simp only [if_true]
      exact ⟨fun u v hr hf0 => (o3 u v hr).2 ((hFeI u v).2 (Or.inl hf0)),
        fun v c hr hf0 => (o4 v c hr).2 ((hFcI v c).2 (Or.inl hf0))⟩
    · simp only [h, if_false]; exact (hI.avoid0 f (by omega))
  · intro f hf
    by_cases h : f = k
    · subst h; simp only [if_true]
      exact ⟨fun u v hr => (o3 u v hr).1, fun v c hr => (o4 v c hr).1⟩
    · simp only [h, if_false]; exact (hI.avoidJ f (by omega))
  · intro f hf f' hf' hne
    by_cases h : f = k
    · subst h
      have h' : f' ≠ f := fun e => hne e.symm
      simp only [if_true, h', if_false]
      have hf'k : f' < f := by omega
      exact ⟨fun u v hr hr' => (o3 u v hr).2 ((hFeI u v).2 (Or.inr ⟨f', hf'k, hr'⟩)),
        fun v c hr hr' => (o4 v c hr).2 ((hFcI v c).2 (Or.inr ⟨f', hf'k, hr'⟩))⟩
    · by_cases h' : f' = k
      · subst h'
        simp only [if_true, h, if_false]
        have hfk : f < f' := by omega
        exact ⟨fun u v hr hr' => (o3 u v hr').2 ((hFeI u v).2 (Or.inr ⟨f, hfk, hr⟩)),
          fun v c hr hr' => (o4 v c hr').2 ((hFcI v c).2 (Or.inr ⟨f, hfk, hr⟩))⟩
      · simp only [h, h', if_false]; exact hI.disj f (by omega) f' (by omega) hne
  · -- the vertex cap
    intro v
    have e1 := cmt_succ (S := S) (Jc := Jc) k hk v
    have hc := hI.cap v
    unfold chi8 at hc ⊢
    rw [hld v]
    rw [e1] at hc
    push_cast at hc
    by_cases hX : v ∈ Xof S (Jc k)
    · rw [if_pos hX] at hc
      have := oX v (by simpa [Xof] using hX)
      have h2 : (deg8 S Rek Rck v : ℝ) ≤ 2 := by exact_mod_cast this
      linarith
    · rw [if_neg hX] at hc
      by_cases hZ : v ∈ Zv
      · have := oZ v hZ (fun c hc' => hX (by simp [Xof]; exact ⟨c, hc'⟩))
        rw [this]; push_cast; linarith
      · have hθ : chi8 S F0w Jc nF Re Rc k v ≤ θV := by
          simpa [hZv] using hZ
        unfold chi8 at hθ
        rw [e1, if_neg hX] at hθ
        push_cast at hθ
        have h4 : (deg8 S Rek Rck v : ℝ) ≤ 4 := by exact_mod_cast o4d v
        have := H.capVθ
        linarith
  · -- the colour cap
    intro c
    have e1 := ccmt_succ (S := S) (Jc := Jc) k hk c
    have hc := hI.capc c
    have hω : 0 ≤ ((L : ℝ) - 1) / 2 := by linarith
    unfold chi8c at hc ⊢
    rw [hcld c]
    rw [e1] at hc
    push_cast at hc
    have hoc := oC c
    by_cases hZ : c ∈ Zc
    · rw [if_pos hZ] at hoc
      linarith
    · rw [if_neg hZ] at hoc
      have hθ : chi8c S L F0c Jc nF Rc k c ≤ θC := by simpa [hZc] using hZ
      unfold chi8c at hθ
      rw [e1] at hθ
      push_cast at hθ
      have := H.capCθ
      linarith

lemma iterate8P {T TC U Hs : ℝ} (H : Hyp8P S L K capV capC θV θC F0e F0c F0w Je Jc nF T TC U Hs)
    (T7 : T7Orc S L K capV capC T (T / θV))
    (h0V : ∀ v, chi8 S F0w Jc nF (fun _ _ _ => False) (fun _ _ _ => False) 0 v ≤ capV)
    (h0C : ∀ c, chi8c S L F0c Jc nF (fun _ _ _ => False) 0 c ≤ capC) :
    ∃ (Re : ℕ → V → V → Prop) (Rc : ℕ → V → Fin S.Δ → Prop),
      Inv8P S L capV capC F0e F0c F0w Je Jc nF nF Re Rc := by
  have key : ∀ k ≤ nF, ∃ (Re : ℕ → V → V → Prop) (Rc : ℕ → V → Fin S.Δ → Prop),
      Inv8P S L capV capC F0e F0c F0w Je Jc nF k Re Rc := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨fun _ _ _ => False, fun _ _ _ => False,
        ⟨fun f hf => absurd hf (by omega), fun f hf => absurd hf (by omega),
         fun f hf => absurd hf (by omega), fun f hf => absurd hf (by omega), h0V, h0C⟩⟩
    | succ k ih =>
      intro hk
      obtain ⟨Re, Rc, hI⟩ := ih (by omega)
      obtain ⟨Rek, Rck, hI'⟩ := step8P H T7 (k := k) (by omega) hI
      exact ⟨_, _, hI'⟩
  exact key nF le_rfl

end Step

end E4
end T8
end

end OverfullExplicit.Palette
