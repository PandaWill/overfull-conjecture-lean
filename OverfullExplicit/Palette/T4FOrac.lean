import OverfullExplicit.Palette.T4FDeg
import OverfullExplicit.Palette.T4FGlue

/-!
# Flow absorber: the gadget oracle `DigOracle` for `sysF` (F5 embedding)

* name counts `tcnt` of every link type, read off the selection counts `N_*` at the full
  selection (`tcnt_eq`);
* link classes: `#terminals = tcnt`, `#extras = xcnt` (`card_lk_t`, `card_lk_x`);
* every link is either a Hall link (`M = tcnt ≥ 12` terminals and `M` permanents each way) or
  has equal sides of size `≤ 23` (`small_link`; X–label `≤ 2`, bucket–label `≤ 7`, other `≤ 11`);
* `digOracle`: the glued family (`T4FGlue.glue`) is a `DigOracle` (`μ = 24`).
-/

namespace OverfullExplicit.Palette.T4FOrac

open Finset OverfullExplicit.Palette.T8 OverfullExplicit.Palette.T4F
  OverfullExplicit.Palette.T4FGlue OverfullExplicit.Palette.HallGadget
open scoped Classical

noncomputable section

variable {X : Type} [Fintype X] {D : X → X → Prop} (P : FP X D)

/-! ## Name counts -/
section Counts

/-- the full selection -/
abbrev sel0 : Finset P.Tri := P.selF univ (fun _ => P.Earc) (fun _ => P.Earc)

lemma mem_sel0 (τ : P.Tri) : τ ∈ sel0 P := by
  rcases τ with ⟨p, κ⟩ | ⟨a, l | l⟩ <;> simp only [FP.selF, mem_filter, mem_univ, true_and] <;>
    first | trivial | exact a.2

lemma tcnt_eq (a b : P.V) : P.tcnt a b = P.Ncnt (sel0 P) a b := by
  rw [← card_sel]
  unfold FP.tcnt
  congr 1
  ext n
  simp only [mem_filter, mem_univ, true_and]
  have : P.tsys.usel (sel0 P) n := (usel_iff P _ n).mpr (mem_sel0 P _)
  exact ⟨fun h => ⟨this, h⟩, fun h => h.2⟩

variable {P}

lemma t_XX (x y : X) : P.tcnt (.inl x) (.inl y) = 0 := by
  rw [tcnt_eq]; exact N_XX P _ _ _ (fun _ => subset_rfl) (fun _ => subset_rfl) x y
lemma t_XD (x : X) (j : Fin P.r) : P.tcnt (.inl x) (.inr (.inr (.inr j))) = 0 := by
  rw [tcnt_eq]; exact N_XD P _ _ _ (fun _ => subset_rfl) (fun _ => subset_rfl) x j
lemma t_DX (x : X) (j : Fin P.r) : P.tcnt (.inr (.inr (.inr j))) (.inl x) = 0 := by
  rw [tcnt_eq]; exact N_DX P _ _ _ (fun _ => subset_rfl) (fun _ => subset_rfl) x j
lemma t_LL (l l' : Lam P.r) : P.tcnt (.inr (.inr l)) (.inr (.inr l')) = 0 := by
  rw [tcnt_eq]; exact N_LL P _ _ _ (fun _ => subset_rfl) (fun _ => subset_rfl) l l'
lemma t_XB (x : X) (z : Fin P.H) : P.tcnt (.inl x) (.inr (.inl z)) =
    #(univ.filter fun p : DA D => p.1.2 = x ∧ P.g p.1.2 = z) := by
  rw [tcnt_eq]; exact N_XB P _ _ _ (fun _ => subset_rfl) (fun _ => subset_rfl) x z
lemma t_BX (x : X) (z : Fin P.H) : P.tcnt (.inr (.inl z)) (.inl x) =
    #(univ.filter fun p : DA D => P.g p.1.1 = z ∧ p.1.1 = x) := by
  rw [tcnt_eq]; exact N_BX P _ _ _ (fun _ => subset_rfl) (fun _ => subset_rfl) x z
lemma t_XL (x : X) (i : Fin P.r) : P.tcnt (.inl x) (.inr (.inr (.inl i))) =
    #(univ.filter fun p : DA D => p.1.2 = x ∧ P.col p = i) +
      #(univ.filter fun p : DA D => p.1.1 = x ∧ P.col p = i) := by
  rw [tcnt_eq]; exact N_XL P _ _ _ (fun _ => subset_rfl) (fun _ => subset_rfl) x i
lemma t_LX (x : X) (i : Fin P.r) : P.tcnt (.inr (.inr (.inl i))) (.inl x) =
    #(univ.filter fun p : DA D => P.col p = i ∧ p.1.1 = x) +
      #(univ.filter fun p : DA D => P.col p = i ∧ p.1.2 = x) := by
  rw [tcnt_eq]; exact N_LX P _ _ _ (fun _ => subset_rfl) (fun _ => subset_rfl) x i
lemma t_BL (z : Fin P.H) (i : Fin P.r) : P.tcnt (.inr (.inl z)) (.inr (.inr (.inl i))) =
    #(univ.filter fun p : DA D => P.g p.1.2 = z ∧ P.col p = i) +
      #(P.Earc.filter fun a => P.π a.1 a.2 = z) := by
  rw [tcnt_eq]; exact N_BL P _ _ _ (fun _ => subset_rfl) (fun _ => subset_rfl) z i
lemma t_LB (z : Fin P.H) (i : Fin P.r) : P.tcnt (.inr (.inr (.inl i))) (.inr (.inl z)) =
    #(univ.filter fun p : DA D => P.col p = i ∧ P.g p.1.1 = z) +
      #(P.Earc.filter fun a => a.2 = z) := by
  rw [tcnt_eq]; exact N_LB P _ _ _ (fun _ => subset_rfl) (fun _ => subset_rfl) z i
lemma t_BD (z : Fin P.H) (j : Fin P.r) : P.tcnt (.inr (.inl z)) (.inr (.inr (.inr j))) =
    #(P.Earc.filter fun a => a.2 = z) := by
  rw [tcnt_eq]; exact N_BD P _ _ _ (fun _ => subset_rfl) (fun _ => subset_rfl) z j
lemma t_DB (z : Fin P.H) (j : Fin P.r) : P.tcnt (.inr (.inr (.inr j))) (.inr (.inl z)) =
    #(P.Earc.filter fun a => P.π a.1 a.2 = z) := by
  rw [tcnt_eq]; exact N_DB P _ _ _ (fun _ => subset_rfl) (fun _ => subset_rfl) z j
lemma t_BB (z z' : Fin P.H) : P.tcnt (.inr (.inl z)) (.inr (.inl z')) =
    P.r * #(P.Earc.filter fun a => a.2 = z ∧ P.π a.1 a.2 = z') +
      P.r * #(P.Earc.filter fun a => a.2 = z' ∧ P.π a.1 a.2 = z) := by
  rw [tcnt_eq, N_BB P _ _ _ (fun _ => subset_rfl) (fun _ => subset_rfl) z z']
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [show (P.Earc.filter fun a => P.π a.1 a.2 = z ∧ a.2 = z') =
    P.Earc.filter (fun a => a.2 = z' ∧ P.π a.1 a.2 = z) from filter_congr fun a _ => and_comm]

lemma sk_out (z : Fin P.H) : #(P.Earc.filter fun a => a.2 = z) ≤ 6 := by
  have := card_le_card_of_injOn (s := P.Earc.filter fun a => a.2 = z) (t := (univ : Finset (Fin 6)))
    Prod.fst (fun _ _ => mem_coe.mpr (mem_univ _)) (fun a ha a' ha' he => by
      have h1 := (mem_filter.mp ha).2
      have h2 := (mem_filter.mp ha').2
      exact Prod.ext he (h1.trans h2.symm))
  simpa using this

lemma sk_in (z : Fin P.H) : #(P.Earc.filter fun a => P.π a.1 a.2 = z) ≤ 6 := by
  have := card_le_card_of_injOn (s := P.Earc.filter fun a => P.π a.1 a.2 = z) (t := (univ : Finset (Fin 6)))
    Prod.fst (fun _ _ => mem_coe.mpr (mem_univ _)) (fun a ha a' ha' he => by
      have h1 := (mem_filter.mp ha).2
      have h2 := (mem_filter.mp ha').2
      have he' : a.1 = a'.1 := he
      refine Prod.ext he ?_
      rw [he'] at h1
      exact (P.π a'.1).injective (h1.trans h2.symm))
  simpa using this

lemma head_le (hc : ColOK P) (x : X) (i : Fin P.r) :
    #(univ.filter fun p : DA D => p.1.2 = x ∧ P.col p = i) ≤ 1 := by
  apply card_le_one.mpr
  intro p hp p' hp'
  simp only [mem_filter, mem_univ, true_and] at hp hp'
  by_contra hne
  exact (hc p p' hne (hp.2.trans hp'.2.symm)).1 (by rw [hp.1, hp'.1])

lemma tail_le (hc : ColOK P) (x : X) (i : Fin P.r) :
    #(univ.filter fun p : DA D => p.1.1 = x ∧ P.col p = i) ≤ 1 := by
  apply card_le_one.mpr
  intro p hp p' hp'
  simp only [mem_filter, mem_univ, true_and] at hp hp'
  by_contra hne
  exact (hc p p' hne (hp.2.trans hp'.2.symm)).2 (by rw [hp.1, hp'.1])

lemma XB_symm (hbal : ∀ x, #(univ.filter fun p : DA D => p.1.1 = x) = #(univ.filter fun p : DA D => p.1.2 = x))
    (x : X) (z : Fin P.H) : P.tcnt (.inl x) (.inr (.inl z)) = P.tcnt (.inr (.inl z)) (.inl x) := by
  rw [t_XB, t_BX]
  by_cases hz : P.g x = z
  · have e1 : (univ.filter fun p : DA D => p.1.2 = x ∧ P.g p.1.2 = z) = univ.filter fun p => p.1.2 = x :=
      filter_congr fun p _ => ⟨fun h => h.1, fun h1 => ⟨h1, by rw [h1]; exact hz⟩⟩
    have e2 : (univ.filter fun p : DA D => P.g p.1.1 = z ∧ p.1.1 = x) = univ.filter fun p => p.1.1 = x :=
      filter_congr fun p _ => ⟨fun h => h.2, fun h1 => ⟨by rw [h1]; exact hz, h1⟩⟩
    rw [e1, e2, hbal x]
  · have e1 : (univ.filter fun p : DA D => p.1.2 = x ∧ P.g p.1.2 = z) = ∅ :=
      filter_eq_empty_iff.mpr fun p _ hp => hz (by rw [← hp.1]; exact hp.2)
    have e2 : (univ.filter fun p : DA D => P.g p.1.1 = z ∧ p.1.1 = x) = ∅ :=
      filter_eq_empty_iff.mpr fun p _ hp => hz (by rw [← hp.2]; exact hp.1)
    rw [e1, e2]

lemma BB_symm (z z' : Fin P.H) : P.tcnt (.inr (.inl z)) (.inr (.inl z')) = P.tcnt (.inr (.inl z')) (.inr (.inl z)) := by
  rw [t_BB, t_BB, add_comm]

lemma XL_symm (x : X) (i : Fin P.r) : P.tcnt (.inl x) (.inr (.inr (.inl i))) = P.tcnt (.inr (.inr (.inl i))) (.inl x) := by
  rw [t_XL, t_LX, add_comm]
  congr 1 <;> exact congrArg _ (filter_congr fun p _ => and_comm)

lemma XL_le (hc : ColOK P) (x : X) (i : Fin P.r) : P.tcnt (.inl x) (.inr (.inr (.inl i))) ≤ 2 := by
  rw [t_XL]; have := head_le hc x i; have := tail_le hc x i; omega

lemma BL_le (hc : ColOK P) (z : Fin P.H) (i : Fin P.r) : P.tcnt (.inr (.inl z)) (.inr (.inr (.inl i))) ≤ 7 := by
  rw [t_BL]; have := card_head_le P hc univ z i; have := sk_in (P := P) z; omega

lemma LB_le (hc : ColOK P) (z : Fin P.H) (i : Fin P.r) : P.tcnt (.inr (.inr (.inl i))) (.inr (.inl z)) ≤ 7 := by
  rw [t_LB]; have := card_tail_le P hc univ z i; have := sk_out (P := P) z; omega

lemma BD_le (z : Fin P.H) (j : Fin P.r) : P.tcnt (.inr (.inl z)) (.inr (.inr (.inr j))) ≤ 6 := by
  rw [t_BD]; exact sk_out z

lemma DB_le (z : Fin P.H) (j : Fin P.r) : P.tcnt (.inr (.inr (.inr j))) (.inr (.inl z)) ≤ 6 := by
  rw [t_DB]; exact sk_in z

end Counts

/-! ## Link classes -/
section Links
variable {P}

/-- terminal slots -/
def term (s : P.U) : Prop := ∃ u : P.Tn, Sum.inl u = s

/-- link classes of `sysF` -/
abbrev L (a b : P.V) : Finset P.U := lk P.us P.ut a b

lemma card_lk_t (a b : P.V) : #((L a b).filter term) = P.tcnt a b := by
  unfold FP.tcnt
  have : (L a b).filter term = (univ.filter fun n : P.Tn => P.tus n = a ∧ P.tut n = b).map
      ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext s
    simp only [mem_filter, mem_map, mem_univ, true_and, lk, term, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨h1, h2⟩, n, rfl⟩; exact ⟨n, ⟨h1, h2⟩, rfl⟩
    · rintro ⟨n, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨h1, h2⟩, n, rfl⟩
  rw [this, card_map]

lemma card_ex (a b : P.V) : #(univ.filter fun e : P.Ex => e.1 = (a, b)) = P.xcnt a b := by
  have : (univ.filter fun e : P.Ex => e.1 = (a, b)) =
      (univ : Finset (Fin (P.xcnt a b))).image fun i => (⟨(a, b), i⟩ : P.Ex) := by
    ext ⟨ab, i⟩
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro rfl; exact ⟨i, rfl⟩
    · rintro ⟨j, hj⟩; exact (Sigma.mk.inj_iff.mp hj).1.symm
  rw [this, card_image_of_injective _ (fun i j h => by simpa using h), card_univ, Fintype.card_fin]

lemma card_lk_x (a b : P.V) : #((L a b).filter fun s => ¬ term s) = P.xcnt a b := by
  rw [← card_ex]
  suffices h : (L a b).filter (fun s => ¬ term s) = (univ.filter fun e : P.Ex => e.1 = (a, b)).map
      ⟨Sum.inr, Sum.inr_injective⟩ by rw [h, card_map]
  ext s
  simp only [mem_filter, mem_map, mem_univ, true_and, lk, term, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨h1, h2⟩, hn⟩
    rcases s with n | e
    · exact absurd ⟨n, rfl⟩ hn
    · exact ⟨e, Prod.ext h1 h2, rfl⟩
  · rintro ⟨e, he, rfl⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show e.1.1 = a; rw [he]
    · show e.1.2 = b; rw [he]
    · rintro ⟨n, hn⟩; cases hn

lemma card_lk (a b : P.V) : #(L a b) = P.tcnt a b + P.xcnt a b := by
  rw [← card_lk_t, ← card_lk_x, card_filter_add_card_filter_not]

/-- a Hall link -/
def HallCase (a b : P.V) : Prop :=
  12 ≤ P.tcnt a b ∧ P.xcnt a b = P.tcnt a b ∧ P.tcnt b a = P.tcnt a b ∧ P.xcnt b a = P.tcnt a b

lemma small_link (hc : ColOK P)
    (hbal : ∀ x, #(univ.filter fun p : DA D => p.1.1 = x) = #(univ.filter fun p : DA D => p.1.2 = x))
    (a b : P.V) (hab : a ≠ b) (hh : ¬ HallCase a b) :
    P.tcnt a b + P.xcnt a b = P.tcnt b a + P.xcnt b a ∧ P.tcnt a b + P.xcnt a b ≤ 23 := by
  -- the symmetric links with permanents
  have symm_case : ∀ t t' x x' : ℕ, t' = t → x = (if 12 ≤ t then t else 0) → x' = (if 12 ≤ t' then t' else 0) →
      ¬ (12 ≤ t ∧ x = t ∧ t' = t ∧ x' = t) → t + x = t' + x' ∧ t + x ≤ 23 := by
    intro t t' x x' h1 h2 h3 h4
    subst h1 h2 h3
    split_ifs at h4 ⊢ with h <;> simp_all <;> omega
  rcases a with x | z | i | j <;> rcases b with y | z' | i' | j'
  · simp [t_XX, xcnt_XX]
  · exact symm_case _ _ _ _ (XB_symm hbal x z').symm (by simp [FP.xcnt]) (by simp [FP.xcnt]) hh
  · have h1 := XL_symm (P := P) x i'
    have h2 := XL_le hc x i'
    simp only [FP.xcnt, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, if_false, ↓reduceIte]; omega
  · simp [t_XD, t_DX, FP.xcnt]
  · exact symm_case _ _ _ _ (XB_symm hbal y z) (by simp [FP.xcnt]) (by simp [FP.xcnt]) hh
  · have hne : z ≠ z' := fun h => hab (by rw [h])
    exact symm_case _ _ _ _ (BB_symm z z').symm (by simp [FP.xcnt, hne]) (by simp [FP.xcnt, Ne.symm hne]) hh
  · have h1 := BL_le hc z i'
    have h2 := LB_le hc z i'
    simp only [FP.xcnt, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, if_false, ↓reduceIte]; omega
  · have h1 := BD_le z j'
    have h2 := DB_le z j'
    simp only [FP.xcnt, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, if_false, ↓reduceIte]; omega
  · have h1 := XL_symm (P := P) y i
    have h2 := XL_le hc y i
    simp only [FP.xcnt, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, if_false, ↓reduceIte]; omega
  · have h1 := BL_le hc z' i
    have h2 := LB_le hc z' i
    simp only [FP.xcnt, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, if_false, ↓reduceIte]; omega
  · simp [t_LL, FP.xcnt]
  · simp [t_LL, FP.xcnt]
  · simp [t_XD, t_DX, FP.xcnt]
  · have h1 := BD_le z' j
    have h2 := DB_le z' j
    simp only [FP.xcnt, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, if_false, ↓reduceIte]; omega
  · simp [t_LL, FP.xcnt]
  · simp [t_LL, FP.xcnt]

end Links

/-! ## The oracle -/
section Oracle
variable {P}

/-- an injective ordering of the vertices (orients the links) -/
def ord (v : P.V) : ℕ := (Fintype.equivFin P.V v).val

lemma ord_inj : Function.Injective (ord (P := P)) :=
  fun _ _ h => (Fintype.equivFin _).injective (Fin.ext h)

end Oracle

end

end OverfullExplicit.Palette.T4FOrac
