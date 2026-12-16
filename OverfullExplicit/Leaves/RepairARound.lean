import OverfullExplicit.Leaves.RepairABal

/-!
# Amplified repair: one round of the switching lemma

For two colours `s ≠ h` and a family of requests (a *target* end whose Kempe path must be switched,
and a *protected* end whose path must not be), a parity-neutral union of `s`/`h` paths is switched
that satisfies at least a quarter of the requests, apart from requests touching one of at most
twelve fixer ends and requests whose two ends lie on one path.

The parity correction uses one fixer path per unordered pair of distinct end labels (at most six),
and the averaging is over all subsets of the free paths (no measure theory).
-/

namespace OverfullExplicit.Leaves.RepairA

open Finset Classical
open OverfullExplicit.Leaves.B1.B1
open OverfullExplicit.Leaves.Repair
open OverfullExplicit.Leaves.Repair.RepairD
open OverfullExplicit.Leaves.Repair.RepairD.KempeB1

noncomputable section

section Avg

variable {α ι : Type}

/-- subsets of `F` containing `A` and avoiding `B` -/
lemma card_powerset_filter (F A B : Finset α) (hA : A ⊆ F) (hB : B ⊆ F) (hAB : Disjoint A B) :
    (F.powerset.filter (fun S => A ⊆ S ∧ Disjoint B S)).card = 2 ^ (F \ (A ∪ B)).card := by
  rw [← card_powerset]
  symm
  apply Finset.card_bij (fun X _ => X ∪ A)
  · intro X hX
    rw [mem_powerset] at hX
    simp only [mem_filter, mem_powerset]
    refine ⟨union_subset (hX.trans sdiff_subset) hA, subset_union_right, ?_⟩
    rw [disjoint_union_right]
    refine ⟨?_, hAB.symm⟩
    rw [Finset.disjoint_left]
    intro b hb hbX
    have := hX hbX
    simp only [mem_sdiff, mem_union] at this
    exact this.2 (Or.inr hb)
  · intro X1 h1 X2 h2 h
    rw [mem_powerset] at h1 h2
    ext x
    constructor
    · intro hx
      have : x ∈ X2 ∪ A := h ▸ mem_union_left A hx
      rcases mem_union.1 this with h' | h'
      · exact h'
      · exfalso; have := h1 hx; simp only [mem_sdiff, mem_union] at this; exact this.2 (Or.inl h')
    · intro hx
      have : x ∈ X1 ∪ A := h.symm ▸ mem_union_left A hx
      rcases mem_union.1 this with h' | h'
      · exact h'
      · exfalso; have := h2 hx; simp only [mem_sdiff, mem_union] at this; exact this.2 (Or.inl h')
  · intro S hS
    simp only [mem_filter, mem_powerset] at hS
    refine ⟨S \ A, ?_, ?_⟩
    · rw [mem_powerset]
      intro x hx
      simp only [mem_sdiff] at hx ⊢
      refine ⟨hS.1 hx.1, ?_⟩
      simp only [mem_union, not_or]
      exact ⟨hx.2, fun hb => (Finset.disjoint_left.1 hS.2.2) hb hx.1⟩
    · exact sdiff_union_of_subset hS.2.1

/-- **Averaging.** Requests asking for at most one element of `F` in `S` and at most one other
element out of `S`: some `S ⊆ F` satisfies at least a quarter of them. -/
lemma avg_quarter (F : Finset α) (T : Finset ι) (pos neg : ι → Option α) (k : ℕ)
    (hpos : ∀ t ∈ T, ∀ a, pos t = some a → a ∈ F) (hneg : ∀ t ∈ T, ∀ a, neg t = some a → a ∈ F)
    (hne : ∀ t ∈ T, ∀ a, pos t = some a → neg t ≠ some a)
    (hk : ∀ t ∈ T, (pos t).toFinset.card + (neg t).toFinset.card ≤ k) :
    ∃ S ⊆ F, T.card ≤ 2 ^ k * (T.filter fun t => (∀ a, pos t = some a → a ∈ S) ∧
      (∀ a, neg t = some a → a ∉ S)).card := by
  set ok : ι → Finset α → Prop := fun t S => (∀ a, pos t = some a → a ∈ S) ∧
    (∀ a, neg t = some a → a ∉ S) with hok
  -- each request is satisfied by at least a quarter of the subsets
  have hq : ∀ t ∈ T, 2 ^ F.card ≤ 2 ^ k * (F.powerset.filter (fun S => ok t S)).card := by
    intro t ht
    set A : Finset α := (pos t).toFinset
    set B : Finset α := (neg t).toFinset
    have hA : A ⊆ F := by
      intro a ha; simp only [A, Option.mem_toFinset, Option.mem_def] at ha; exact hpos t ht a ha
    have hB : B ⊆ F := by
      intro a ha; simp only [B, Option.mem_toFinset, Option.mem_def] at ha; exact hneg t ht a ha
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro a ha hb
      simp only [A, B, Option.mem_toFinset, Option.mem_def] at ha hb
      exact hne t ht a ha hb
    have heq : F.powerset.filter (fun S => ok t S) =
        F.powerset.filter (fun S => A ⊆ S ∧ Disjoint B S) := by
      apply filter_congr
      intro S _
      simp only [hok, A, B]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun a ha => ?_, ?_⟩
        · simp only [Option.mem_toFinset, Option.mem_def] at ha; exact h1 a ha
        · rw [Finset.disjoint_left]
          intro a ha
          simp only [Option.mem_toFinset, Option.mem_def] at ha; exact h2 a ha
      · rintro ⟨h1, h2⟩
        refine ⟨fun a ha => h1 (by simp [ha]), fun a ha => ?_⟩
        exact (Finset.disjoint_left.1 h2) (by simp [ha])
    rw [heq, card_powerset_filter F A B hA hB hAB]
    have hABk : A.card + B.card ≤ k := hk t ht
    have h1 : F.card ≤ (F \ (A ∪ B)).card + k := by
      have := card_le_card_sdiff_add_card (s := F) (t := A ∪ B)
      have := card_union_le A B
      omega
    calc 2 ^ F.card ≤ 2 ^ ((F \ (A ∪ B)).card + k) := Nat.pow_le_pow_right (by norm_num) h1
      _ = 2 ^ k * 2 ^ (F \ (A ∪ B)).card := by ring
  by_contra hno
  push Not at hno
  have hlt : ∀ S ∈ F.powerset, 2 ^ k * (T.filter fun t => ok t S).card < T.card := by
    intro S hS; exact hno S (mem_powerset.1 hS)
  have hsum1 : ∑ S ∈ F.powerset, 2 ^ k * (T.filter fun t => ok t S).card <
      ∑ _S ∈ F.powerset, T.card := by
    apply sum_lt_sum_of_nonempty ⟨∅, by simp⟩ hlt
  have hsum2 : ∑ S ∈ F.powerset, (T.filter fun t => ok t S).card =
      ∑ t ∈ T, (F.powerset.filter (fun S => ok t S)).card := by
    simp only [card_filter]
    exact sum_comm
  rw [← mul_sum, hsum2, sum_const, card_powerset, smul_eq_mul, mul_sum] at hsum1
  have : ∑ t ∈ T, 2 ^ F.card ≤ ∑ t ∈ T, 2 ^ k * (F.powerset.filter (fun S => ok t S)).card :=
    sum_le_sum hq
  rw [sum_const, smul_eq_mul] at this
  linarith

end Avg

section Round

variable {V : Type} [Fintype V] {G : SimpleGraph V} {Δ : ℕ} {g : V → V → Fin Δ}

/-- a code of the vertices, used to pick a representative end of each Kempe path -/
def code (v : V) : ℕ := (Fintype.equivFin V v : ℕ)

lemma code_inj : Function.Injective (code (V := V)) := by
  intro a b h
  exact (Fintype.equivFin V).injective (Fin.ext h)

/-- the representative end of the path of `a` -/
def rep (G : SimpleGraph V) (g : V → V → Fin Δ) (s h : Fin Δ) (a : V) : V :=
  if code a ≤ code (iota G g s h a) then a else iota G g s h a

variable {s h : Fin Δ}

lemma rep_mem (a : V) : rep G g s h a = a ∨ rep G g s h a = iota G g s h a := by
  unfold rep; split_ifs <;> simp

lemma rep_iota (hc : Col G g) (hsh : s ≠ h) {a : V} (ha : IsEnd G g s h a) :
    rep G g s h (iota G g s h a) = rep G g s h a := by
  have hii := iota_inv hc hsh ha
  have hne := (iota_spec hc hsh ha).1
  unfold rep
  rw [hii]
  by_cases h1 : code a ≤ code (iota G g s h a)
  · rw [if_pos h1]
    by_cases h2 : code (iota G g s h a) ≤ code a
    · exact absurd (code_inj (le_antisymm h2 h1)) hne
    · rw [if_neg h2]
  · rw [if_neg h1, if_pos (by omega)]

lemma rep_end (hc : Col G g) (hsh : s ≠ h) {a : V} (ha : IsEnd G g s h a) :
    IsEnd G g s h (rep G g s h a) := by
  rcases rep_mem (G := G) (g := g) (s := s) (h := h) a with e | e <;> rw [e]
  · exact ha
  · exact (iota_spec hc hsh ha).2.1

lemma rep_rep (hc : Col G g) (hsh : s ≠ h) {a : V} (ha : IsEnd G g s h a) :
    rep G g s h (rep G g s h a) = rep G g s h a := by
  rcases rep_mem (G := G) (g := g) (s := s) (h := h) a with e | e
  · rw [e, e]
  · rw [e, rep_iota hc hsh ha, e]

/-- `a` lies on the path represented by `r` -/
lemma mem_path (hc : Col G g) (hsh : s ≠ h) {a : V} (ha : IsEnd G g s h a) :
    a = rep G g s h a ∨ a = iota G g s h (rep G g s h a) := by
  rcases rep_mem (G := G) (g := g) (s := s) (h := h) a with e | e
  · left; exact e.symm
  · right; rw [e, iota_inv hc hsh ha]

/-- the label of a vertex (ends are labelled) -/
def labv (part : V → Option (Fin 4)) (v : V) : Fin 4 := (part v).getD 0

/-- the (unordered) type of the path of the end `r` -/
def typ (G : SimpleGraph V) (g : V → V → Fin Δ) (s h : Fin Δ) (part : V → Option (Fin 4)) (r : V) :
    Fin 4 × Fin 4 :=
  (min (labv part r) (labv part (iota G g s h r)), max (labv part r) (labv part (iota G g s h r)))

lemma pair_count (part : V → Option (Fin 4)) (r r' : V) (l : Fin 4) :
    (if labv part r = l then 1 else 0) + (if labv part r' = l then 1 else 0) =
      (if (min (labv part r) (labv part r')) = l then 1 else 0) +
        (if (max (labv part r) (labv part r')) = l then 1 else 0) := by
  rcases le_total (labv part r) (labv part r') with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h]; ring

set_option maxHeartbeats 1000000 in
/-- **One round.** -/
theorem round (hc : Col G g) (part : V → Option (Fin 4))
    (hEnd : ∀ a, IsEnd G g s h a → part a ≠ none) (hsh : s ≠ h)
    {ι : Type} (T : Finset ι) (tgt prot : ι → Option V)
    (htgt : ∀ t ∈ T, ∀ a, tgt t = some a → IsEnd G g s h a)
    (hprot : ∀ t ∈ T, ∀ a, prot t = some a → IsEnd G g s h a)
    (m1 m2 k : ℕ) (hk : ∀ t ∈ T, (tgt t).toFinset.card + (prot t).toFinset.card ≤ k)
    (hB : ∀ B : Finset V, B.card ≤ 12 →
      (T.filter fun t => (∃ a ∈ B, tgt t = some a) ∨ (∃ a ∈ B, prot t = some a)).card ≤ m1)
    (hP : (T.filter fun t => ∃ a a', tgt t = some a ∧ prot t = some a' ∧
      (a' = a ∨ a' = iota G g s h a)).card ≤ m2) :
    ∃ F : V → Prop, Col G (sw g s h F) ∧ SamePar G part g (sw g s h F) ∧
      ∃ T' ⊆ T, T.card ≤ 2 ^ k * T'.card + m1 + m2 ∧
        ∀ t ∈ T', (∀ a, tgt t = some a → F a) ∧ (∀ a, prot t = some a → ¬ F a) := by
  set E := univ.filter (IsEnd G g s h) with hE
  set R := E.filter (fun r => (rep G g s h) r = r) with hR
  set κ := typ G g s h part with hκ
  have hRe : ∀ r ∈ R, IsEnd G g s h r := fun r hr => by
    simp only [hR, hE, mem_filter, mem_univ, true_and] at hr; exact hr.1
  have hRr : ∀ r ∈ R, (rep G g s h) r = r := fun r hr => (mem_filter.1 hr).2
  have hrepR : ∀ a, IsEnd G g s h a → (rep G g s h) a ∈ R := by
    intro a ha
    simp only [hR, hE, mem_filter, mem_univ, true_and]
    exact ⟨rep_end hc hsh ha, rep_rep hc hsh ha⟩
  -- the fixers: the code-least representative of every non-loop type
  set Fix := R.filter (fun r => (κ r).1 < (κ r).2 ∧ ∀ r' ∈ R, κ r' = κ r → code r ≤ code r')
    with hFix
  have hFixR : Fix ⊆ R := filter_subset _ _
  have hFixU : ∀ r ∈ Fix, ∀ r' ∈ Fix, κ r = κ r' → r = r' := by
    intro r hr r' hr' he
    have h1 := (mem_filter.1 hr).2.2 r' (hFixR hr') he.symm
    have h2 := (mem_filter.1 hr').2.2 r (hFixR hr) he
    exact code_inj (le_antisymm h1 h2)
  have hFixc : Fix.card ≤ 6 := by
    have : Fix.card ≤ (univ.filter fun τ : Fin 4 × Fin 4 => τ.1 < τ.2).card := by
      apply card_le_card_of_injOn κ
      · intro r hr
        simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
        exact (mem_filter.1 hr).2.1
      · intro r hr r' hr' he; exact hFixU r hr r' hr' he
    exact this.trans (by decide)
  have hFixex : ∀ r ∈ R, (κ r).1 < (κ r).2 → ∃ f ∈ Fix, κ f = κ r := by
    intro r hr hlt
    obtain ⟨f, hf, hmin⟩ := (R.filter (fun r' => κ r' = κ r)).exists_min_image code
      ⟨r, mem_filter.2 ⟨hr, rfl⟩⟩
    have hf' := mem_filter.1 hf
    refine ⟨f, mem_filter.2 ⟨hf'.1, by rw [hf'.2]; exact hlt, fun r' hr' he => ?_⟩, hf'.2⟩
    exact hmin r' (mem_filter.2 ⟨hr', he.trans hf'.2⟩)
  set Free := R \ Fix with hFree
  -- the good requests
  set pos : ι → Option V := fun t => (tgt t).map (rep G g s h)
  set neg : ι → Option V := fun t => (prot t).map (rep G g s h)
  set Good := T.filter (fun t => (∀ a, tgt t = some a → (rep G g s h) a ∉ Fix) ∧
    (∀ a, prot t = some a → (rep G g s h) a ∉ Fix) ∧
    ¬ (∃ a a', tgt t = some a ∧ prot t = some a' ∧ (a' = a ∨ a' = (iota G g s h) a))) with hGood
  have hGT : Good ⊆ T := filter_subset _ _
  obtain ⟨S, hSF, hScard⟩ := avg_quarter Free Good pos neg k
    (by
      intro t ht a ha
      simp only [pos, Option.map_eq_some_iff] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      have ht' := mem_filter.1 ht
      exact mem_sdiff.2 ⟨hrepR b (htgt t ht'.1 b hb), ht'.2.1 b hb⟩)
    (by
      intro t ht a ha
      simp only [neg, Option.map_eq_some_iff] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      have ht' := mem_filter.1 ht
      exact mem_sdiff.2 ⟨hrepR b (hprot t ht'.1 b hb), ht'.2.2.1 b hb⟩)
    (by
      intro t ht a ha hna
      simp only [pos, neg, Option.map_eq_some_iff] at ha hna
      obtain ⟨b, hb, rfl⟩ := ha
      obtain ⟨b', hb', he⟩ := hna
      have ht' := mem_filter.1 ht
      apply ht'.2.2.2
      have e1 := htgt t ht'.1 b hb
      have e2 := hprot t ht'.1 b' hb'
      refine ⟨b, b', hb, hb', ?_⟩
      rcases mem_path hc hsh e1 with h1 | h1 <;> rcases mem_path hc hsh e2 with h2 | h2
      · left; rw [h1, h2, he]
      · right; rw [h2, he, ← h1]
      · right; rw [h1, iota_inv hc hsh (rep_end hc hsh e1), h2, he]
      · left; rw [h1, h2, he])
    (by
      intro t ht
      have e1 : ∀ o : Option V, ((o.map (rep G g s h)).toFinset.card) = o.toFinset.card := by
        intro o; cases o <;> simp
      simp only [pos, neg, e1]; exact hk t (hGT ht))
  have hSR : S ⊆ R := hSF.trans sdiff_subset
  -- the switched representatives: `S` and the fixers of the types with an odd count
  set C := S ∪ Fix.filter (fun f => Odd (S.filter (fun r => κ r = κ f)).card) with hC
  have hCR : C ⊆ R := union_subset hSR (filter_subset _ _ |>.trans hFixR)
  set P := C.biUnion (fun r => ({r, (iota G g s h) r} : Finset V)) with hP
  have hPe : ∀ v ∈ P, IsEnd G g s h v := by
    intro v hv
    simp only [hP, mem_biUnion, mem_insert, mem_singleton] at hv
    obtain ⟨r, hr, e | e⟩ := hv
    · rw [e]; exact hRe r (hCR hr)
    · rw [e]; exact (iota_spec hc hsh (hRe r (hCR hr))).2.1
  have hPcl : ∀ v ∈ P, (iota G g s h) v ∈ P := by
    intro v hv
    simp only [hP, mem_biUnion, mem_insert, mem_singleton] at hv ⊢
    obtain ⟨r, hr, e | e⟩ := hv
    · rw [e]; exact ⟨r, hr, Or.inr rfl⟩
    · rw [e]; exact ⟨r, hr, Or.inl (iota_inv hc hsh (hRe r (hCR hr)))⟩
  -- membership in `P` is decided by the representative
  have hmemP : ∀ a, IsEnd G g s h a → (a ∈ P ↔ (rep G g s h) a ∈ C) := by
    intro a ha
    simp only [hP, mem_biUnion, mem_insert, mem_singleton]
    constructor
    · rintro ⟨r, hr, e | e⟩
      · rw [e, hRr r (hCR hr)]; exact hr
      · rw [e, rep_iota hc hsh (hRe r (hCR hr)), hRr r (hCR hr)]; exact hr
    · intro hr
      rcases mem_path hc hsh ha with e | e
      · exact ⟨(rep G g s h) a, hr, Or.inl e⟩
      · exact ⟨(rep G g s h) a, hr, Or.inr e⟩
  -- parity: every label class of `P` is even
  have hdisj : ∀ r ∈ C, ∀ r' ∈ C, r ≠ r' → Disjoint ({r, (iota G g s h) r} : Finset V) {r', (iota G g s h) r'} := by
    intro r hr r' hr' hne
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [mem_insert, mem_singleton] at hv hv'
    have hrE := hRe r (hCR hr)
    have hr'E := hRe r' (hCR hr')
    have k1 : (rep G g s h) v = r := by
      rcases hv with rfl | rfl
      · exact hRr _ (hCR hr)
      · rw [rep_iota hc hsh hrE]; exact hRr _ (hCR hr)
    have k2 : (rep G g s h) v = r' := by
      rcases hv' with rfl | rfl
      · exact hRr _ (hCR hr')
      · rw [rep_iota hc hsh hr'E]; exact hRr _ (hCR hr')
    exact hne (k1.symm.trans k2)
  have hev : ∀ l, Even (P.filter (fun v => part v = some l)).card := by
    intro l
    have hcard : (P.filter (fun v => part v = some l)).card =
        ∑ r ∈ C, ((if labv part r = l then 1 else 0) + (if labv part ((iota G g s h) r) = l then 1 else 0)) := by
      rw [hP, filter_biUnion, card_biUnion]
      · apply sum_congr rfl
        intro r hr
        have hrE := hRe r (hCR hr)
        have hne : r ≠ (iota G g s h) r := fun e => (iota_spec hc hsh hrE).1 e.symm
        have e1 : ∀ v, IsEnd G g s h v → (part v = some l ↔ labv part v = l) := by
          intro v hv
          have := hEnd v hv
          unfold labv
          cases hpv : part v with
          | none => exact absurd hpv this
          | some k => simp
        have k1 := e1 r hrE
        have k2 := e1 _ (iota_spec hc hsh hrE).2.1
        rw [Finset.filter_insert, Finset.filter_singleton]
        by_cases h1 : part r = some l <;> by_cases h2 : part (iota G g s h r) = some l <;>
          simp [h1, h2, hne, ← k1, ← k2]
      · intro r hr r' hr' hne
        exact disjoint_filter_filter (hdisj r hr r' hr' hne)
    rw [hcard]
    have hκsum : ∀ r, ((if labv part r = l then 1 else 0) + (if labv part ((iota G g s h) r) = l then 1 else 0) : ℕ) =
        (if (κ r).1 = l then 1 else 0) + (if (κ r).2 = l then 1 else 0) := fun r => pair_count part r _ l
    simp only [hκsum]
    rw [← sum_fiberwise_of_maps_to (g := κ) (t := univ) (fun _ _ => mem_univ _)]
    apply Finset.even_sum
    intro τ _
    rw [sum_congr rfl (fun r hr => by rw [(mem_filter.1 hr).2])]
    rw [sum_const, smul_eq_mul]
    by_cases hloop : τ.1 < τ.2
    · apply Even.mul_right
      -- the number of switched paths of the type `τ` is even
      have hsplit : C.filter (fun r => κ r = τ) = S.filter (fun r => κ r = τ) ∪
          (Fix.filter (fun f => Odd (S.filter (fun r => κ r = κ f)).card)).filter (fun r => κ r = τ) := by
        rw [hC, filter_union]
      have hdis : Disjoint (S.filter (fun r => κ r = τ))
          ((Fix.filter (fun f => Odd (S.filter (fun r => κ r = κ f)).card)).filter (fun r => κ r = τ)) := by
        apply disjoint_filter_filter
        rw [Finset.disjoint_left]
        intro x hxS hxF
        exact (mem_sdiff.1 (hSF hxS)).2 (filter_subset _ _ hxF)
      rw [hsplit, card_union_of_disjoint hdis]
      by_cases hodd : Odd (S.filter (fun r => κ r = τ)).card
      · -- a fixer of the type `τ` is added
        obtain ⟨r0, hr0⟩ : (S.filter (fun r => κ r = τ)).Nonempty := by
          rw [← card_pos]; exact hodd.pos
        have hr0' := mem_filter.1 hr0
        obtain ⟨f, hf, hfκ⟩ := hFixex r0 (hSR hr0'.1) (by rw [hr0'.2]; exact hloop)
        have hone : ((Fix.filter (fun f => Odd (S.filter (fun r => κ r = κ f)).card)).filter
            (fun r => κ r = τ)) = {f} := by
          ext x
          simp only [mem_filter, mem_singleton]
          constructor
          · rintro ⟨⟨hx, -⟩, hxτ⟩
            exact hFixU x hx f hf (hxτ.trans (hfκ.trans hr0'.2).symm)
          · rintro rfl
            refine ⟨⟨hf, ?_⟩, hfκ.trans hr0'.2⟩
            rw [hfκ, hr0'.2]; exact hodd
        rw [hone, card_singleton]
        obtain ⟨k, hk⟩ := hodd
        exact ⟨k + 1, by omega⟩
      · have hnone : ((Fix.filter (fun f => Odd (S.filter (fun r => κ r = κ f)).card)).filter
            (fun r => κ r = τ)) = ∅ := by
          rw [filter_eq_empty_iff]
          intro x hx hxτ
          have := (mem_filter.1 hx).2
          rw [hxτ] at this
          exact hodd this
        rw [hnone, card_empty, add_zero]
        exact Nat.not_odd_iff_even.1 hodd
    · rcases (C.filter (fun r => κ r = τ)).eq_empty_or_nonempty with he | ⟨r, hr⟩
      · rw [he, card_empty, zero_mul]; exact Even.zero
      · apply Even.mul_left
        have hτ := (mem_filter.1 hr).2
        have h1 : τ.1 ≤ τ.2 := by rw [← hτ]; exact min_le_max
        have : τ.1 = τ.2 := le_antisymm h1 (not_lt.1 hloop)
        rw [this]
        exact ⟨if τ.2 = l then 1 else 0, by ring⟩
  -- the switch
  obtain ⟨hcol, hcov⟩ := switch_main_F hc hsh P hPe hPcl
  set F : V → Prop := fun v => ∃ e ∈ P, (KG G g s h).Reachable e v with hF
  refine ⟨F, hcol, ?_, ?_⟩
  · intro c l
    have hpar : {v | part v = some l ∧ Cov G (sw g s h F) c v}.ncard % 2 =
        ({v | part v = some l ∧ Cov G g c v}.ncard +
          (if c = s ∨ c = h then (P.filter (fun v => part v = some l)).card else 0)) % 2 := by
      convert parity_swap P hPe hcov (fun v => part v = some l) c using 4
      simp only [Finset.card_filter]
      exact sum_congr rfl (fun x _ => by split_ifs <;> rfl)
    show {v | part v = some l ∧ Cov G (sw g s h F) c v}.ncard % 2 =
      {v | part v = some l ∧ Cov G g c v}.ncard % 2
    rw [hpar]
    split_ifs
    · obtain ⟨r, hr⟩ := hev l; omega
    · omega
  · obtain ⟨Succ, hSucc⟩ : ∃ X, X = Good.filter fun t => (∀ a, pos t = some a → a ∈ S) ∧
        (∀ a, neg t = some a → a ∉ S) := ⟨_, rfl⟩
    have hScard' : Good.card ≤ 2 ^ k * Succ.card := by rw [hSucc]; convert hScard using 3; ext t; simp only [mem_filter]
    refine ⟨Succ, by rw [hSucc]; exact (filter_subset _ _).trans hGT, ?_, ?_⟩
    · -- the bad requests are few
      obtain ⟨B, hBdef⟩ : ∃ B : Finset V, B = Fix ∪ Fix.image (iota G g s h) := ⟨_, rfl⟩
      have hBc : B.card ≤ 12 := by
        have h1 := card_union_le Fix (Fix.image (iota G g s h))
        have h2 := card_image_le (s := Fix) (f := (iota G g s h))
        rw [hBdef]; omega
      have hsub : T \ Good ⊆ (T.filter fun t => (∃ a ∈ B, tgt t = some a) ∨ (∃ a ∈ B, prot t = some a)) ∪
          (T.filter fun t => ∃ a a', tgt t = some a ∧ prot t = some a' ∧ (a' = a ∨ a' = (iota G g s h) a)) := by
        intro t ht
        rw [mem_sdiff] at ht
        have hnot := ht.2
        simp only [hGood, mem_filter, not_and, not_not] at hnot
        have hnot' := hnot ht.1
        rw [mem_union, mem_filter, mem_filter]
        by_cases h1 : ∀ a, tgt t = some a → (rep G g s h) a ∉ Fix
        · by_cases h2 : ∀ a, prot t = some a → (rep G g s h) a ∉ Fix
          · right; exact ⟨ht.1, hnot' h1 h2⟩
          · push Not at h2
            obtain ⟨a, ha, haF⟩ := h2
            left
            refine ⟨ht.1, Or.inr ⟨a, ?_, ha⟩⟩
            rcases mem_path hc hsh (hprot t ht.1 a ha) with e | e
            · rw [hBdef, mem_union]; left; rw [e]; exact haF
            · rw [hBdef, mem_union]; right; rw [e]; exact mem_image_of_mem _ haF
        · push Not at h1
          obtain ⟨a, ha, haF⟩ := h1
          left
          refine ⟨ht.1, Or.inl ⟨a, ?_, ha⟩⟩
          rcases mem_path hc hsh (htgt t ht.1 a ha) with e | e
          · rw [hBdef, mem_union]; left; rw [e]; exact haF
          · rw [hBdef, mem_union]; right; rw [e]; exact mem_image_of_mem _ haF
      have h1 := card_le_card hsub
      have h2 := card_union_le (T.filter fun t => (∃ a ∈ B, tgt t = some a) ∨ (∃ a ∈ B, prot t = some a))
        (T.filter fun t => ∃ a a', tgt t = some a ∧ prot t = some a' ∧ (a' = a ∨ a' = (iota G g s h) a))
      have h3 := hB B hBc
      have h4 : (T \ Good).card + Good.card = T.card := card_sdiff_add_card_eq_card hGT
      omega
    · intro t ht
      rw [hSucc] at ht
      have ht' := mem_filter.1 ht
      have htT := hGT ht'.1
      constructor
      · intro a ha
        have hpa : pos t = some ((rep G g s h) a) := by simp [pos, ha]
        have hS := ht'.2.1 _ hpa
        have hae := htgt t htT a ha
        exact ⟨a, (hmemP a hae).2 (mem_union_left _ hS), SimpleGraph.Reachable.refl a⟩
      · intro a ha hFa
        have hna : neg t = some ((rep G g s h) a) := by simp [neg, ha]
        have hS := ht'.2.2 _ hna
        have hae := hprot t htT a ha
        have hnF : (rep G g s h) a ∉ Fix := (mem_filter.1 ht'.1).2.2.1 a ha
        have hnC : (rep G g s h) a ∉ C := by
          rw [hC, mem_union]; rintro (h | h)
          · exact hS h
          · exact hnF (filter_subset _ _ h)
        obtain ⟨e, he, hr⟩ := hFa
        by_cases hea : a = e
        · rw [← hea] at he; exact hnC ((hmemP a hae).1 he)
        · have := iota_unique hc hsh (hPe e he) hae hea hr
          rw [this] at hae hnC
          exact hnC ((hmemP _ hae).1 (hPcl e he))

end Round

end

end OverfullExplicit.Leaves.RepairA
