module

public import PaperLib.Combinatorics.Matroid.EsSplitting.Basic
public import PaperLib.Combinatorics.Matroid.Rank

/-!
# Rank Function and Closure Projection Bridges for $es$-Splitting

This module develops independence permanence, elementwise closure projection bridges, and the
complete natural-number rank formula for `PaperLib.Matroid.esSplit` over arbitrary ground types `α`
(without `[Finite α]` hypotheses), properly guarded by `Matroid.IsRkFinite` and
`Matroid.RankFinite`.

## Main results

- Independence & triangle closures: `PaperLib.Matroid.Indep.esSplit`,
  `PaperLib.Matroid.indep_esSplit_union_a_iff`,
  `PaperLib.Matroid.a_mem_closure_esSplit_iff_hasOXCircuit`,
  `PaperLib.Matroid.gamma_mem_closure_esSplit_iff_of_not_hasOXCircuit`,
  `PaperLib.Matroid.e_mem_closure_esSplit_a_gamma`,
  `PaperLib.Matroid.a_mem_closure_esSplit_e_gamma`,
  `PaperLib.Matroid.gamma_mem_closure_esSplit_e_a`.
- Closure projection bridges: `PaperLib.Matroid.mem_closure_esSplit_union_a_iff`,
  `PaperLib.Matroid.mem_closure_esSplit_union_a_gamma_iff`,
  `PaperLib.Matroid.gamma_mem_closure_esSplit_union_a_iff`,
  `PaperLib.Matroid.closure_esSplit_union_a_eq`,
  `PaperLib.Matroid.closure_esSplit_union_a_gamma_eq`,
  `PaperLib.Matroid.mem_closure_of_mem_closure_esSplit`,
  `PaperLib.Matroid.mem_closure_union_e_of_mem_closure_esSplit_union_gamma`.
- Rank formulas: `PaperLib.Matroid.esSplit_rk_union_a`,
  `PaperLib.Matroid.esSplit_rk_of_hasOXCircuit`,
  `PaperLib.Matroid.esSplit_rk_of_not_hasOXCircuit`, `PaperLib.Matroid.esSplit_rk_eq`,
  `PaperLib.Matroid.esSplit_rk_union_a_gamma`,
  `PaperLib.Matroid.esSplit_rk_union_a_gamma_of_mem_closure`,
  `PaperLib.Matroid.esSplit_rk_union_a_gamma_of_notMem_closure`,
  `PaperLib.Matroid.esSplit_rk_union_gamma_of_hasOXCircuit`,
  `PaperLib.Matroid.esSplit_rk_union_gamma_of_hasOXCircuit_of_mem_closure`,
  `PaperLib.Matroid.esSplit_rk_union_gamma_of_hasOXCircuit_of_notMem_closure`,
  `PaperLib.Matroid.esSplit_rk_union_gamma_of_not_hasOXCircuit_of_hasOXCircuit_union_e`,
  `PaperLib.Matroid.esSplit_rk_union_gamma_of_not_hasOXCircuit_union_e`,
  `PaperLib.Matroid.esSplit_rk_union_gamma_of_e_mem`,
  `PaperLib.Matroid.esSplit_rk_union_a_gamma_eq`,
  `PaperLib.Matroid.esSplit_rk_union_gamma_eq`, `PaperLib.Matroid.esSplit_rank_eq`.

## References

- J. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011,
  DOI `10.1093/acprof:oso/9780198566946.001.0001`.
- T. T. Raghunathan, M. M. Shikare, and B. N. Waphare, "Splitting in a binary matroid",
  *Discrete Mathematics* 184 (1998), 267–271, DOI `10.1016/s0012-365x(97)00202-1`.
- Dhotre, Malavadkar, and Shikare (2016), rank and closure formulas for $es$-splitting binary
  matroids.
- H. Whitney, "On the Abstract Properties of Linear Dependence",
  *American Journal of Mathematics* (1935), DOI `10.2307/2371182`.
- B. Korte and J. Vygen, *Combinatorial Optimization*, Springer, 2012,
  DOI `10.1007/978-3-642-24488-9`.
-/

public section

open Set Function Submodule

namespace PaperLib.Matroid

open _root_.Matroid

section Helpers

variable {α : Type*}

private lemma add_self_eq_zero_zmod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x : V) :
    x + x = 0 := by
  rw [← one_smul (ZMod 2) x, ← add_smul, show (1 : ZMod 2) + 1 = 0 from rfl, zero_smul]

private lemma eq_add_of_add_eq_zmod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {x y z : V} (h : x + y = z) : y = z + x := by
  rw [← zero_add y, ← add_self_eq_zero_zmod2 x, add_assoc, h, add_comm]

private lemma sum_symmDiff_singleton_zmod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [DecidableEq α] (f : α → V) (s : Finset α) (e : α) :
    ∑ x ∈ symmDiff s {e}, f x = f e + ∑ x ∈ s, f x := by
  by_cases he : e ∈ s
  · have hcoe : symmDiff s {e} = s.erase e := by
      ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
      exact ⟨fun h ↦ h.elim (fun h' ↦ ⟨h'.2, h'.1⟩) (fun ⟨hxe, hxs⟩ ↦ (hxs (hxe ▸ he)).elim),
        fun ⟨hxne, hxs⟩ ↦ Or.inl ⟨hxs, hxne⟩⟩
    rw [hcoe, ← Finset.add_sum_erase s f he, ← add_assoc, add_self_eq_zero_zmod2, zero_add]
  · have hcoe : symmDiff s {e} = insert e s := by
      ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      exact ⟨fun h ↦ h.elim (fun h' ↦ Or.inr h'.1) (fun h' ↦ Or.inl h'.1), fun h ↦ h.elim
        (fun h' ↦ Or.inr ⟨h', h' ▸ he⟩) (fun h' ↦ Or.inl ⟨h', fun hxe ↦ he (hxe ▸ h')⟩)⟩
    rw [hcoe, Finset.sum_insert he]

private lemma zmod2_eq_one_of_ne {c d : ZMod 2} (h : c ≠ d) : c + 1 = d := by
  fin_cases c <;> fin_cases d
  exacts [(h rfl).elim, rfl, rfl, (h rfl).elim]

private lemma esSplitVec_fst_of_ne {V : Type*} [Zero V] (v : α → V) (X : Set α)
    {e a γ x : α} (hxa : x ≠ a) (hxγ : x ≠ γ) :
    (esSplitVec v X e a γ x).1 = X.indicator (fun _ ↦ (1 : ZMod 2)) x := by
  by_cases hxX : x ∈ X
  · rw [esSplitVec_of_ne_of_mem v hxa hxγ hxX, Set.indicator_of_mem hxX]
  · rw [esSplitVec_of_ne_of_notMem v hxa hxγ hxX, Set.indicator_of_notMem hxX]

private lemma sum_indicator_zmod2_eq_one_iff (S : Finset α) (X : Set α) :
    ∑ y ∈ S, X.indicator (fun _ ↦ (1 : ZMod 2)) y = 1 ↔ Odd ((↑S : Set α) ∩ X).ncard := by
  classical
  have h1 : ∑ y ∈ S, X.indicator (fun _ ↦ (1 : ZMod 2)) y = (S.filter (· ∈ X)).card := by
    rw [← Finset.sum_boole]
    exact Finset.sum_congr rfl fun y _ ↦ by
      by_cases hy : y ∈ X <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hy]
  have hcard : (S.filter (· ∈ X)).card = ((↑S : Set α) ∩ X).ncard := by
    rw [← Set.ncard_coe_finset (S.filter (· ∈ X)), Finset.coe_filter]; rfl
  rw [h1, hcard]
  rcases Nat.even_or_odd ((↑S : Set α) ∩ X).ncard with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [hk, Nat.cast_add, add_self_eq_zero_zmod2]
    exact iff_of_false (by decide) (Nat.not_odd_iff_even.mpr ⟨k, rfl⟩)
  · rw [hk, Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul,
      zero_add, Nat.cast_one]
    exact iff_of_true rfl ⟨k, rfl⟩

private lemma sum_esSplitVec_of_subset_ground {V : Type*} [AddCommMonoid V]
    {M : Matroid α} (v : α → V) (X : Set α) {e a γ : α}
    (ha : a ∉ M.E) (hγ : γ ∉ M.E) {S : Finset α} (hSE : (↑S : Set α) ⊆ M.E) :
    ∑ y ∈ S, esSplitVec v X e a γ y =
      (∑ y ∈ S, X.indicator (fun _ ↦ (1 : ZMod 2)) y, ∑ y ∈ S, v y) :=
  Prod.ext (by rw [Prod.fst_sum]; exact Finset.sum_congr rfl fun y hy ↦
      esSplitVec_fst_of_ne v X (fun h ↦ ha (h ▸ hSE hy)) (fun h ↦ hγ (h ▸ hSE hy)))
    (by rw [Prod.snd_sum]; exact Finset.sum_congr rfl fun y hy ↦
      esSplitVec_snd_of_ne v X (fun h ↦ ha (h ▸ hSE hy)) (fun h ↦ hγ (h ▸ hSE hy)))

private lemma mem_closure_esSplit_pair_of_sum_eq {M : Matroid α} {X : Set α} {e a γ p q r : α}
    (hM : M.IsBinary) (he : e ∈ M.E) (haγ : a ≠ γ)
    (hp : p ∈ M.E ∪ {a, γ}) (hq : q ∈ M.E ∪ {a, γ}) (hr : r ∈ M.E ∪ {a, γ}) (hqr : q ≠ r)
    (hsum : ∀ v : α → (M.E →₀ ZMod 2),
      (esSplitVec v X e a γ q + esSplitVec v X e a γ r) + esSplitVec v X e a γ p = 0) :
    p ∈ (esSplit M X e a γ).closure {q, r} := by
  classical
  obtain ⟨v, hv⟩ := (isRepresentableOver_def (ZMod 2) M).mp (isBinary_iff.mp hM)
  rw [esSplit_eq_esSplitVectorMatroid hv he haγ, esSplitVectorMatroid_def,
    mem_vectorMatroid_closure_zmod2_iff]
  refine ⟨hp, {q, r}, fun y hy ↦ ?_, ?_⟩
  · rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    exacts [⟨Or.inl rfl, hq⟩, ⟨Or.inr rfl, hr⟩]
  · rw [Finset.sum_pair hqr]
    exact (by simpa only [zero_add] using eq_add_of_add_eq_zmod2 (hsum v) :
      esSplitVec v X e a γ p = esSplitVec v X e a γ q + esSplitVec v X e a γ r).symm

private lemma rk_union_singleton_eq_add_one {N : Matroid α} {B : Set α} {y : α}
    (hB : N.IsRkFinite B) (hyE : y ∈ N.E) (hycl : y ∉ N.closure B) :
    N.rk (B ∪ {y}) = N.rk B + 1 := by
  have heRk := eRk_insert_eq_add_one ⟨hyE, hycl⟩
  rw [← cast_rk_eq (hB.insert y), ← cast_rk_eq hB, ← Nat.cast_one, ← Nat.cast_add,
    Nat.cast_inj] at heRk
  simpa only [union_singleton] using heRk

end Helpers

/-! ### 1. Independence and Closure Projection Bridges -/

section ClosureBridges

variable {α : Type*}

/-- Independence in `M` persists into `esSplit M X e a γ` whenever `a, γ ∉ M.E`. -/
theorem Indep.esSplit {M : Matroid α} {I : Set α} (hI : M.Indep I) (X : Set α) (e : α)
    {a γ : α} (ha : a ∉ M.E) (hγ : γ ∉ M.E) : (esSplit M X e a γ).Indep I := by
  by_cases hM : M.IsBinary
  · rw [esSplit_def, dite_eq_left_of_eq_true (eq_true hM), esSplitVectorMatroid_indep_iff]
    let v := Classical.choose ((isRepresentableOver_def (ZMod 2) M).mp (isBinary_iff.mp hM))
    have hv : M = vectorMatroid (ZMod 2) v M.E :=
      Classical.choose_spec ((isRepresentableOver_def (ZMod 2) M).mp (isBinary_iff.mp hM))
    have hI' : LinearIndependent (ZMod 2) (fun x : I ↦ v x) := by
      rw [hv, vectorMatroid_indep_iff] at hI; exact hI.2
    let π : (ZMod 2 × (M.E →₀ ZMod 2)) →ₗ[ZMod 2] (M.E →₀ ZMod 2) :=
      { toFun := Prod.snd, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hcomp : π ∘ (fun x : I ↦ esSplitVec v X e a γ x) = fun x : I ↦ v x :=
      funext fun x ↦ esSplitVec_snd_of_ne v X
        (fun h ↦ ha (h ▸ hI.subset_ground x.2)) (fun h ↦ hγ (h ▸ hI.subset_ground x.2))
    exact ⟨hI.subset_ground.trans subset_union_left,
      LinearIndependent.of_comp π (by rw [hcomp]; exact hI')⟩
  · rw [esSplit_def, dite_eq_right_of_eq_false (eq_false hM), freeOn_indep_iff]
    exact hI.subset_ground.trans subset_union_left

variable {M : Matroid α} {X A : Set α} {e a γ x : α}

/-- For `A ⊆ M.E`, `a` belongs to the `esSplit`-closure of `A` if and only if `A` contains an
$OX$-circuit of `M` with respect to `X`. -/
theorem a_mem_closure_esSplit_iff_hasOXCircuit (hM : M.IsBinary) (he : e ∈ M.E) (ha : a ∉ M.E)
    (hγ : γ ∉ M.E) (haγ : a ≠ γ) (hAE : A ⊆ M.E) :
    a ∈ (esSplit M X e a γ).closure A ↔ HasOXCircuit M X A := by
  classical
  obtain ⟨v, hv⟩ := (isRepresentableOver_def (ZMod 2) M).mp (isBinary_iff.mp hM)
  have haE : a ∈ M.E ∪ {a, γ} := Or.inr (Or.inl rfl)
  rw [esSplit_eq_esSplitVectorMatroid hv he haγ, esSplitVectorMatroid_def,
    mem_vectorMatroid_closure_zmod2_iff, and_iff_right haE,
    inter_eq_self_of_subset_left (hAE.trans subset_union_left)]
  have hv_ox := vectorMatroid_zmod2_hasOXCircuit_iff_of_subset (v := v) (X := X) hAE
  rw [← hv] at hv_ox; rw [hv_ox]
  refine ⟨fun ⟨S, hSA, hsum⟩ ↦ ⟨S, hSA, ?_⟩, fun ⟨S, hSA, hsum, hodd⟩ ↦ ⟨S, hSA, ?_⟩⟩
  · rw [sum_esSplitVec_of_subset_ground v X ha hγ (hSA.trans hAE), esSplitVec_a, Prod.ext_iff]
      at hsum
    exact ⟨hsum.2, (sum_indicator_zmod2_eq_one_iff S X).mp hsum.1⟩
  · rw [sum_esSplitVec_of_subset_ground v X ha hγ (hSA.trans hAE), esSplitVec_a, Prod.ext_iff]
    exact ⟨(sum_indicator_zmod2_eq_one_iff S X).mpr hodd, hsum⟩

/-- When `A ⊆ M.E` contains no $OX$-circuit of `M`, `γ` belongs to the `esSplit`-closure of `A`
if and only if `A ∪ {e}` contains an $OX$-circuit of `M`. -/
theorem gamma_mem_closure_esSplit_iff_of_not_hasOXCircuit (hM : M.IsBinary) (he : e ∈ M.E)
    (ha : a ∉ M.E) (hγ : γ ∉ M.E) (haγ : a ≠ γ) (hAE : A ⊆ M.E) (hno : ¬ HasOXCircuit M X A) :
    γ ∈ (esSplit M X e a γ).closure A ↔ HasOXCircuit M X (A ∪ {e}) := by
  classical
  obtain ⟨v, hv⟩ := (isRepresentableOver_def (ZMod 2) M).mp (isBinary_iff.mp hM)
  have hγE : γ ∈ M.E ∪ {a, γ} := Or.inr (Or.inr rfl)
  rw [esSplit_eq_esSplitVectorMatroid hv he haγ, esSplitVectorMatroid_def,
    mem_vectorMatroid_closure_zmod2_iff, and_iff_right hγE,
    inter_eq_self_of_subset_left (hAE.trans subset_union_left)]
  have hAeE : A ∪ {e} ⊆ M.E := union_subset hAE (singleton_subset_iff.mpr he)
  have hv_ox := vectorMatroid_zmod2_hasOXCircuit_iff_of_subset (v := v) (X := X) hAeE
  rw [← hv] at hv_ox; rw [hv_ox]
  constructor
  · rintro ⟨S, hSA, hsum⟩
    rw [sum_esSplitVec_of_subset_ground v X ha hγ (hSA.trans hAE),
      esSplitVec_gamma v X haγ.symm, Prod.ext_iff] at hsum
    dsimp only at hsum
    refine ⟨symmDiff S {e}, by rw [Finset.coe_symmDiff, Finset.coe_singleton]; exact
      symmDiff_subset_union.trans (union_subset_union_left {e} hSA),
      by rw [sum_symmDiff_singleton_zmod2, hsum.2, add_self_eq_zero_zmod2], ?_⟩
    rw [← sum_indicator_zmod2_eq_one_iff, sum_symmDiff_singleton_zmod2, hsum.1]
    by_cases heX : e ∈ X
    · simp only [Set.indicator_of_mem heX]; decide
    · simp only [Set.indicator_of_notMem heX]; decide
  · rintro ⟨T, hTAe, hsum, hodd⟩
    have heT : e ∈ T := by
      by_contra heT
      have hTA : (↑T : Set α) ⊆ A := fun y hy ↦ (hTAe hy).resolve_right fun h ↦ heT (h ▸ hy)
      have hv_oxA := vectorMatroid_zmod2_hasOXCircuit_iff_of_subset (v := v) (X := X) hAE
      rw [← hv] at hv_oxA; exact hno (hv_oxA.mpr ⟨T, hTA, hsum, hodd⟩)
    refine ⟨T.erase e, fun y hy ↦ (hTAe (Finset.mem_erase.mp hy).2).resolve_right
      (Finset.mem_erase.mp hy).1, ?_⟩
    have hTE : (↑(T.erase e) : Set α) ⊆ M.E :=
      (Finset.coe_subset.mpr (Finset.erase_subset e T)).trans (hTAe.trans hAeE)
    rw [sum_esSplitVec_of_subset_ground v X ha hγ hTE, esSplitVec_gamma v X haγ.symm, Prod.ext_iff]
    dsimp only
    refine ⟨?_, ?_⟩
    · have hsplit := Finset.add_sum_erase T (fun y ↦ X.indicator (fun _ ↦ (1 : ZMod 2)) y) heT
      rw [(sum_indicator_zmod2_eq_one_iff T X).mpr hodd] at hsplit
      exact eq_add_of_add_eq_zmod2 hsplit
    · have hsplit := Finset.add_sum_erase T v heT
      rw [hsum] at hsplit; simpa only [zero_add] using eq_add_of_add_eq_zmod2 hsplit

/-- In any binary $es$-splitting matroid `esSplit M X e a γ`, `e` lies in the closure of
`{a, γ}`. -/
theorem e_mem_closure_esSplit_a_gamma (hM : M.IsBinary) (he : e ∈ M.E) (ha : a ∉ M.E)
    (hγ : γ ∉ M.E) (haγ : a ≠ γ) : e ∈ (esSplit M X e a γ).closure {a, γ} :=
  have hea : e ≠ a := fun h ↦ ha (h ▸ he)
  have heγ : e ≠ γ := fun h ↦ hγ (h ▸ he)
  mem_closure_esSplit_pair_of_sum_eq hM he haγ (Or.inl he) (Or.inr (Or.inl rfl))
    (Or.inr (Or.inr rfl)) haγ fun v ↦ by
    rw [← esSplitVec_add_e_add_gamma v X hea heγ haγ.symm]; abel

/-- In any binary $es$-splitting matroid `esSplit M X e a γ`, `a` lies in the closure of
`{e, γ}`. -/
theorem a_mem_closure_esSplit_e_gamma (hM : M.IsBinary) (he : e ∈ M.E) (ha : a ∉ M.E)
    (hγ : γ ∉ M.E) (haγ : a ≠ γ) : a ∈ (esSplit M X e a γ).closure {e, γ} :=
  have hea : e ≠ a := fun h ↦ ha (h ▸ he)
  have heγ : e ≠ γ := fun h ↦ hγ (h ▸ he)
  mem_closure_esSplit_pair_of_sum_eq hM he haγ (Or.inr (Or.inl rfl)) (Or.inl he)
    (Or.inr (Or.inr rfl)) heγ fun v ↦ by
    rw [← esSplitVec_add_e_add_gamma v X hea heγ haγ.symm]; abel

/-- In any binary $es$-splitting matroid `esSplit M X e a γ`, `γ` lies in the closure of
`{e, a}`. -/
theorem gamma_mem_closure_esSplit_e_a (hM : M.IsBinary) (he : e ∈ M.E) (ha : a ∉ M.E)
    (hγ : γ ∉ M.E) (haγ : a ≠ γ) : γ ∈ (esSplit M X e a γ).closure {e, a} :=
  have hea : e ≠ a := fun h ↦ ha (h ▸ he)
  have heγ : e ≠ γ := fun h ↦ hγ (h ▸ he)
  mem_closure_esSplit_pair_of_sum_eq hM he haγ (Or.inr (Or.inr rfl)) (Or.inl he)
    (Or.inr (Or.inl rfl)) hea fun v ↦ by
    rw [← esSplitVec_add_e_add_gamma v X hea heγ haγ.symm]; abel

/-- Closure projection bridge with `a` adjoined: for `A ⊆ M.E` and `x ∈ M.E`, `x` lies in
`(esSplit M X e a γ).closure (A ∪ {a})` if and only if `x ∈ M.closure A`. -/
theorem mem_closure_esSplit_union_a_iff (hM : M.IsBinary) (he : e ∈ M.E) (ha : a ∉ M.E)
    (hγ : γ ∉ M.E) (haγ : a ≠ γ) (hAE : A ⊆ M.E) (hx : x ∈ M.E) :
    x ∈ (esSplit M X e a γ).closure (A ∪ {a}) ↔ x ∈ M.closure A := by
  classical
  obtain ⟨v, hv⟩ := (isRepresentableOver_def (ZMod 2) M).mp (isBinary_iff.mp hM)
  have hv_cl := mem_vectorMatroid_closure_zmod2_iff (v := v) (E := M.E) (A := A) (x := x)
  rw [← hv, inter_eq_self_of_subset_left hAE, and_iff_right hx] at hv_cl
  have hxE' : x ∈ M.E ∪ {a, γ} := Or.inl hx
  rw [esSplit_eq_esSplitVectorMatroid hv he haγ, esSplitVectorMatroid_def,
    mem_vectorMatroid_closure_zmod2_iff, and_iff_right hxE',
    inter_eq_self_of_subset_left (union_subset (hAE.trans subset_union_left)
      (singleton_subset_iff.mpr (Or.inr (Or.inl rfl)))), hv_cl]
  have hxa : x ≠ a := fun h ↦ ha (h ▸ hx)
  have hxγ : x ≠ γ := fun h ↦ hγ (h ▸ hx)
  constructor
  · rintro ⟨S, hSAa, hsum⟩
    refine ⟨S.erase a, fun y hy ↦ (hSAa (Finset.mem_erase.mp hy).2).resolve_right
      (Finset.mem_erase.mp hy).1, ?_⟩
    have ha_step : ∑ y ∈ S, (esSplitVec v X e a γ y).2 =
        ∑ y ∈ S.erase a, (esSplitVec v X e a γ y).2 := by
      by_cases haS : a ∈ S
      · rw [← Finset.add_sum_erase S (fun y ↦ (esSplitVec v X e a γ y).2) haS,
          esSplitVec_a, zero_add]
      · rw [Finset.erase_eq_of_notMem haS]
    have hS_snd : ∑ y ∈ S, (esSplitVec v X e a γ y).2 = ∑ y ∈ S.erase a, v y := by
      rw [ha_step]; refine Finset.sum_congr rfl fun y hy ↦ ?_
      rcases Finset.mem_erase.mp hy with ⟨hya, hyS⟩
      exact esSplitVec_snd_of_ne v X hya (fun h ↦ hγ (h ▸ hAE ((hSAa hyS).resolve_right hya)))
    have hsnd := congrArg Prod.snd hsum
    rw [Prod.snd_sum, esSplitVec_snd_of_ne v X hxa hxγ] at hsnd; exact hS_snd.symm.trans hsnd
  · rintro ⟨T, hTA, hsum⟩
    have hTE : (↑T : Set α) ⊆ M.E := hTA.trans hAE
    have haT : a ∉ T := fun ha' ↦ ha (hTE ha')
    by_cases hfst : ∑ y ∈ T, X.indicator (fun _ ↦ (1 : ZMod 2)) y =
        X.indicator (fun _ ↦ (1 : ZMod 2)) x
    · refine ⟨T, hTA.trans subset_union_left, ?_⟩
      rw [sum_esSplitVec_of_subset_ground v X ha hγ hTE]
      exact Prod.ext (hfst.trans (esSplitVec_fst_of_ne v X hxa hxγ).symm)
        (hsum.trans (esSplitVec_snd_of_ne v X hxa hxγ).symm)
    · refine ⟨insert a T, ?_, ?_⟩
      · rw [Finset.coe_insert]; exact insert_subset (Or.inr rfl) (hTA.trans subset_union_left)
      · rw [Finset.sum_insert haT, sum_esSplitVec_of_subset_ground v X ha hγ hTE, esSplitVec_a]
        refine Prod.ext ?_ ?_
        · rw [Prod.fst_add, add_comm 1]
          exact (zmod2_eq_one_of_ne hfst).trans (esSplitVec_fst_of_ne v X hxa hxγ).symm
        · rw [Prod.snd_add, zero_add]
          exact hsum.trans (esSplitVec_snd_of_ne v X hxa hxγ).symm

private lemma closure_esSplit_union_a_gamma_eq_closure_union_e_union_a (hM : M.IsBinary)
    (he : e ∈ M.E) (ha : a ∉ M.E) (hγ : γ ∉ M.E) (haγ : a ≠ γ) (hAE : A ⊆ M.E) :
    (esSplit M X e a γ).closure (A ∪ {a, γ}) =
      (esSplit M X e a γ).closure ((A ∪ {e}) ∪ {a}) := by
  let M' := esSplit M X e a γ
  have haE : a ∈ M'.E := by rw [esSplit_ground]; exact Or.inr (Or.inl rfl)
  refine subset_antisymm (closure_subset_closure_of_subset_closure ?_)
    (closure_subset_closure_of_subset_closure ?_)
  · exact union_subset (M'.subset_closure_of_subset' (subset_union_left.trans subset_union_left)
      (hAE.trans (by rw [esSplit_ground]; exact subset_union_left)))
      (insert_subset (M'.mem_closure_of_mem' (Or.inr rfl) haE) (singleton_subset_iff.mpr <|
        M'.closure_mono (insert_subset (Or.inl (Or.inr rfl))
          (singleton_subset_iff.mpr (Or.inr rfl))) (gamma_mem_closure_esSplit_e_a hM he ha hγ haγ)))
  · exact union_subset (union_subset (M'.subset_closure_of_subset' subset_union_left
      (hAE.trans (by rw [esSplit_ground]; exact subset_union_left))) (singleton_subset_iff.mpr <|
        M'.closure_mono (insert_subset (Or.inr (Or.inl rfl))
          (singleton_subset_iff.mpr (Or.inr (Or.inr rfl))))
          (e_mem_closure_esSplit_a_gamma hM he ha hγ haγ)))
      (singleton_subset_iff.mpr (M'.mem_closure_of_mem' (Or.inr (Or.inl rfl)) haE))

/-- Closure projection bridge with both `a` and `γ` adjoined: for `A ⊆ M.E` and `x ∈ M.E`, `x`
lies in `(esSplit M X e a γ).closure (A ∪ {a, γ})` if and only if `x ∈ M.closure (A ∪ {e})`. -/
theorem mem_closure_esSplit_union_a_gamma_iff (hM : M.IsBinary) (he : e ∈ M.E) (ha : a ∉ M.E)
    (hγ : γ ∉ M.E) (haγ : a ≠ γ) (hAE : A ⊆ M.E) (hx : x ∈ M.E) :
    x ∈ (esSplit M X e a γ).closure (A ∪ {a, γ}) ↔ x ∈ M.closure (A ∪ {e}) := by
  rw [closure_esSplit_union_a_gamma_eq_closure_union_e_union_a hM he ha hγ haγ hAE]
  exact mem_closure_esSplit_union_a_iff hM he ha hγ haγ
    (union_subset hAE (singleton_subset_iff.mpr he)) hx

/-- For `A ⊆ M.E`, `γ` lies in `(esSplit M X e a γ).closure (A ∪ {a})` if and only if
`e ∈ M.closure A`. -/
theorem gamma_mem_closure_esSplit_union_a_iff (hM : M.IsBinary) (he : e ∈ M.E) (ha : a ∉ M.E)
    (hγ : γ ∉ M.E) (haγ : a ≠ γ) (hAE : A ⊆ M.E) :
    γ ∈ (esSplit M X e a γ).closure (A ∪ {a}) ↔ e ∈ M.closure A := by
  let M' := esSplit M X e a γ
  have hacl : a ∈ M'.closure (A ∪ {a}) :=
    M'.mem_closure_of_mem' (Or.inr rfl) (by rw [esSplit_ground]; exact Or.inr (Or.inl rfl))
  refine ⟨fun hγcl ↦ (mem_closure_esSplit_union_a_iff (X := X) hM he ha hγ haγ hAE he).mp ?_,
    fun hecl ↦ ?_⟩
  · rw [← M'.closure_closure (A ∪ {a})]
    exact M'.closure_mono (insert_subset hacl (singleton_subset_iff.mpr hγcl))
      (e_mem_closure_esSplit_a_gamma hM he ha hγ haγ)
  · rw [← M'.closure_closure (A ∪ {a})]
    exact M'.closure_mono (insert_subset
      ((mem_closure_esSplit_union_a_iff hM he ha hγ haγ hAE he).mpr hecl)
      (singleton_subset_iff.mpr hacl)) (gamma_mem_closure_esSplit_e_a hM he ha hγ haγ)

/-- Explicit formula for `(esSplit M X e a γ).closure (A ∪ {a})` when `A ⊆ M.E`. -/
theorem closure_esSplit_union_a_eq (hM : M.IsBinary) (he : e ∈ M.E) (ha : a ∉ M.E)
    (hγ : γ ∉ M.E) (haγ : a ≠ γ) (hAE : A ⊆ M.E) :
    (esSplit M X e a γ).closure (A ∪ {a}) =
      M.closure A ∪ {a} ∪ @ite _ (e ∈ M.closure A) (Classical.propDecidable _) {γ} ∅ := by
  ext y
  by_cases hy : y ∈ M.E
  · have hya : y ≠ a := fun h ↦ ha (h ▸ hy)
    have hyγ : y ≠ γ := fun h ↦ hγ (h ▸ hy)
    rw [mem_closure_esSplit_union_a_iff hM he ha hγ haγ hAE hy]; split_ifs <;> simp [hya, hyγ]
  · have hycl : y ∉ M.closure A := fun h ↦ hy (M.closure_subset_ground A h)
    by_cases hya : y = a
    · have hmem : a ∈ (esSplit M X e a γ).closure (A ∪ {a}) :=
        (esSplit M X e a γ).mem_closure_of_mem' (Or.inr rfl)
          (by rw [esSplit_ground]; exact Or.inr (Or.inl rfl))
      rw [hya, iff_true_intro hmem]; split_ifs <;> simp
    · by_cases hyγ : y = γ
      · rw [hyγ, gamma_mem_closure_esSplit_union_a_iff hM he ha hγ haγ hAE]
        have hγcl : γ ∉ M.closure A := fun h ↦ hγ (M.closure_subset_ground A h)
        split_ifs with hecl <;> simp [hγcl, haγ.symm, hecl]
      · have hycl' : y ∉ (esSplit M X e a γ).closure (A ∪ {a}) := fun h ↦ by
          have := (esSplit M X e a γ).closure_subset_ground _ h
          rw [esSplit_ground] at this; simp [hy, hya, hyγ] at this
        rw [iff_false_intro hycl']; split_ifs <;> simp [hycl, hya, hyγ]

/-- Explicit formula for `(esSplit M X e a γ).closure (A ∪ {a, γ})` when `A ⊆ M.E`. -/
theorem closure_esSplit_union_a_gamma_eq (hM : M.IsBinary) (he : e ∈ M.E) (ha : a ∉ M.E)
    (hγ : γ ∉ M.E) (haγ : a ≠ γ) (hAE : A ⊆ M.E) :
    (esSplit M X e a γ).closure (A ∪ {a, γ}) = M.closure (A ∪ {e}) ∪ {a, γ} := by
  ext y
  by_cases hy : y ∈ M.E
  · have hya : y ≠ a := fun h ↦ ha (h ▸ hy)
    have hyγ : y ≠ γ := fun h ↦ hγ (h ▸ hy)
    rw [mem_closure_esSplit_union_a_gamma_iff hM he ha hγ haγ hAE hy]; simp [hya, hyγ]
  · have hycl : y ∉ M.closure (A ∪ {e}) := fun h ↦ hy (M.closure_subset_ground _ h)
    refine ⟨fun h ↦ Or.inr ?_, fun h ↦ (esSplit M X e a γ).mem_closure_of_mem'
      (Or.inr (h.resolve_left hycl)) (by rw [esSplit_ground]; exact Or.inr (h.resolve_left hycl))⟩
    have hyE' := (esSplit M X e a γ).closure_subset_ground _ h
    rw [esSplit_ground] at hyE'; exact hyE'.resolve_left hy

/-- Any element of `M.E` in the `esSplit`-closure of `A ⊆ M.E` already lies in `M.closure A`. -/
theorem mem_closure_of_mem_closure_esSplit (hM : M.IsBinary) (he : e ∈ M.E) (ha : a ∉ M.E)
    (hγ : γ ∉ M.E) (haγ : a ≠ γ) (hAE : A ⊆ M.E) (hx : x ∈ M.E)
    (hxcl : x ∈ (esSplit M X e a γ).closure A) : x ∈ M.closure A :=
  (mem_closure_esSplit_union_a_iff hM he ha hγ haγ hAE hx).mp
    ((esSplit M X e a γ).closure_mono subset_union_left hxcl)

/-- Any element of `M.E` in the `esSplit`-closure of `A ∪ {γ}` lies in `M.closure (A ∪ {e})`. -/
theorem mem_closure_union_e_of_mem_closure_esSplit_union_gamma (hM : M.IsBinary) (he : e ∈ M.E)
    (ha : a ∉ M.E) (hγ : γ ∉ M.E) (haγ : a ≠ γ) (hAE : A ⊆ M.E) (hx : x ∈ M.E)
    (hxcl : x ∈ (esSplit M X e a γ).closure (A ∪ {γ})) : x ∈ M.closure (A ∪ {e}) :=
  (mem_closure_esSplit_union_a_gamma_iff hM he ha hγ haγ hAE hx).mp
    ((esSplit M X e a γ).closure_mono
      (union_subset subset_union_left (singleton_subset_iff.mpr (Or.inr (Or.inr rfl)))) hxcl)

/-- Exact characterization of `γ ∈ (esSplit M X e a γ).closure A` for `A ⊆ M.E`: either `A`
contains an $OX$-circuit and `e ∈ M.closure A`, or `A` contains no $OX$-circuit and `A ∪ {e}`
contains an $OX$-circuit. -/
theorem gamma_mem_closure_esSplit_iff (hM : M.IsBinary) (he : e ∈ M.E) (ha : a ∉ M.E)
    (hγ : γ ∉ M.E) (haγ : a ≠ γ) (hAE : A ⊆ M.E) :
    γ ∈ (esSplit M X e a γ).closure A ↔
      (HasOXCircuit M X A ∧ e ∈ M.closure A) ∨
        (¬ HasOXCircuit M X A ∧ HasOXCircuit M X (A ∪ {e})) := by
  by_cases hOX : HasOXCircuit M X A
  · have hcl : (esSplit M X e a γ).closure (A ∪ {a}) = (esSplit M X e a γ).closure A := by
      rw [union_singleton, closure_insert_eq_of_mem_closure
        ((a_mem_closure_esSplit_iff_hasOXCircuit hM he ha hγ haγ hAE).mpr hOX)]
    rw [← hcl, gamma_mem_closure_esSplit_union_a_iff hM he ha hγ haγ hAE]
    exact ⟨fun h ↦ Or.inl ⟨hOX, h⟩, fun h ↦ h.elim And.right fun ⟨hno, _⟩ ↦ (hno hOX).elim⟩
  · rw [gamma_mem_closure_esSplit_iff_of_not_hasOXCircuit hM he ha hγ haγ hAE hOX]
    exact ⟨fun h ↦ Or.inr ⟨hOX, h⟩, fun h ↦ h.elim (fun ⟨h', _⟩ ↦ (hOX h').elim) And.right⟩

/-- Whenever `A ⊆ M.E` contains an $OX$-circuit of `M`, the `esSplit`-closure of `A` restricted to
`M.E` equals `M.closure A`. -/
theorem closure_esSplit_inter_ground_eq_of_hasOXCircuit (hM : M.IsBinary) (he : e ∈ M.E)
    (ha : a ∉ M.E) (hγ : γ ∉ M.E) (haγ : a ≠ γ) (hAE : A ⊆ M.E) (hOX : HasOXCircuit M X A) :
    (esSplit M X e a γ).closure A ∩ M.E = M.closure A := by
  have hcl : (esSplit M X e a γ).closure (A ∪ {a}) = (esSplit M X e a γ).closure A := by
    rw [union_singleton, closure_insert_eq_of_mem_closure
      ((a_mem_closure_esSplit_iff_hasOXCircuit hM he ha hγ haγ hAE).mpr hOX)]
  ext y
  refine ⟨fun ⟨hy, hyE⟩ ↦ mem_closure_of_mem_closure_esSplit hM he ha hγ haγ hAE hyE hy,
    fun hy ↦ ⟨?_, M.closure_subset_ground A hy⟩⟩
  rw [← hcl]
  exact (mem_closure_esSplit_union_a_iff hM he ha hγ haγ hAE (M.closure_subset_ground A hy)).mpr hy

/-- Exact characterization of `a ∈ (esSplit M X e a γ).closure (A ∪ {γ})` for `A ⊆ M.E`: either
`A` contains an $OX$-circuit, or `e ∈ M.closure A` and `A ∪ {e}` contains no $OX$-circuit. -/
theorem a_mem_closure_esSplit_union_gamma_iff (hM : M.IsBinary) (he : e ∈ M.E) (ha : a ∉ M.E)
    (hγ : γ ∉ M.E) (haγ : a ≠ γ) (hAE : A ⊆ M.E) :
    a ∈ (esSplit M X e a γ).closure (A ∪ {γ}) ↔
      HasOXCircuit M X A ∨ (e ∈ M.closure A ∧ ¬ HasOXCircuit M X (A ∪ {e})) := by
  classical
  constructor
  · intro hacl
    by_cases hOX : HasOXCircuit M X A
    · exact Or.inl hOX
    · refine Or.inr ⟨?_, fun hOXe ↦ ?_⟩
      · obtain ⟨v, hv⟩ := (isRepresentableOver_def (ZMod 2) M).mp (isBinary_iff.mp hM)
        rw [esSplit_eq_esSplitVectorMatroid hv he haγ, esSplitVectorMatroid_def,
          mem_vectorMatroid_closure_zmod2_iff] at hacl
        obtain ⟨_, S, hSAγ, hsum⟩ := hacl
        have hSA : (↑(S.erase γ) : Set α) ⊆ A := fun y hy ↦
          (hSAγ (Finset.mem_erase.mp hy).2).1.resolve_right (Finset.mem_erase.mp hy).1
        have hγS : γ ∈ S := by
          by_contra hγS
          have hSA' : (↑S : Set α) ⊆ A := fun y hy ↦
            (hSAγ hy).1.resolve_right fun h ↦ hγS (h ▸ hy)
          have haA : a ∈ (esSplit M X e a γ).closure A := by
            rw [esSplit_eq_esSplitVectorMatroid hv he haγ, esSplitVectorMatroid_def,
              mem_vectorMatroid_closure_zmod2_iff]
            exact ⟨Or.inr (Or.inl rfl), S,
              subset_inter hSA' (hSA'.trans (hAE.trans subset_union_left)), hsum⟩
          exact hOX ((a_mem_closure_esSplit_iff_hasOXCircuit hM he ha hγ haγ hAE).mp haA)
        rw [← Finset.add_sum_erase S (esSplitVec v X e a γ) hγS, esSplitVec_gamma v X haγ.symm,
          sum_esSplitVec_of_subset_ground v X ha hγ (hSA.trans hAE), esSplitVec_a,
          Prod.ext_iff] at hsum
        have hsnd : ∑ y ∈ S.erase γ, v y = v e := by
          simpa only [zero_add] using eq_add_of_add_eq_zmod2 hsum.2
        rw [hv, mem_vectorMatroid_closure_zmod2_iff]
        exact ⟨he, S.erase γ, subset_inter hSA (hSA.trans hAE), hsnd⟩
      · have hγcl : γ ∈ (esSplit M X e a γ).closure A :=
          (gamma_mem_closure_esSplit_iff_of_not_hasOXCircuit hM he ha hγ haγ hAE hOX).mpr hOXe
        have hcl_eq : (esSplit M X e a γ).closure (A ∪ {γ}) = (esSplit M X e a γ).closure A := by
          rw [union_singleton, closure_insert_eq_of_mem_closure hγcl]
        exact hOX ((a_mem_closure_esSplit_iff_hasOXCircuit hM he ha hγ haγ hAE).mp
          (hcl_eq ▸ hacl))
  · rintro (hOX | ⟨hecl, hnotOXe⟩)
    · exact (esSplit M X e a γ).closure_mono subset_union_left
        ((a_mem_closure_esSplit_iff_hasOXCircuit hM he ha hγ haγ hAE).mpr hOX)
    · obtain ⟨v, hv⟩ := (isRepresentableOver_def (ZMod 2) M).mp (isBinary_iff.mp hM)
      have hecl' := hecl
      rw [hv, mem_vectorMatroid_closure_zmod2_iff] at hecl'
      obtain ⟨_, T, hTAE, hTsum⟩ := hecl'
      have hTA : (↑T : Set α) ⊆ A := hTAE.trans inter_subset_left
      have hTE : (↑T : Set α) ⊆ M.E := hTA.trans hAE
      have hγT : γ ∉ T := fun h ↦ hγ (hTE h)
      have hTe_ne1 : ∑ y ∈ symmDiff T {e}, X.indicator (fun _ ↦ (1 : ZMod 2)) y ≠ 1 := by
        intro h1
        have hAeE : A ∪ {e} ⊆ M.E := union_subset hAE (singleton_subset_iff.mpr he)
        have hox := vectorMatroid_zmod2_hasOXCircuit_iff_of_subset (v := v) (X := X) hAeE
        rw [← hv] at hox
        refine hnotOXe (hox.mpr ⟨symmDiff T {e}, ?_, ?_,
          (sum_indicator_zmod2_eq_one_iff _ X).mp h1⟩)
        · rw [Finset.coe_symmDiff, Finset.coe_singleton]
          exact symmDiff_subset_union.trans (union_subset_union_left {e} hTA)
        · rw [sum_symmDiff_singleton_zmod2, hTsum, add_self_eq_zero_zmod2]
      have h0 : ∑ y ∈ symmDiff T {e}, X.indicator (fun _ ↦ (1 : ZMod 2)) y = 0 := by
        generalize ∑ y ∈ symmDiff T {e}, X.indicator (fun _ ↦ (1 : ZMod 2)) y = c at hTe_ne1 ⊢
        fin_cases c
        · rfl
        · exact (hTe_ne1 rfl).elim
      have hfst : ∑ y ∈ T, X.indicator (fun _ ↦ (1 : ZMod 2)) y =
          X.indicator (fun _ ↦ (1 : ZMod 2)) e := by
        rw [sum_symmDiff_singleton_zmod2] at h0
        simpa only [zero_add] using eq_add_of_add_eq_zmod2 h0
      rw [esSplit_eq_esSplitVectorMatroid hv he haγ, esSplitVectorMatroid_def,
        mem_vectorMatroid_closure_zmod2_iff]
      refine ⟨Or.inr (Or.inl rfl), insert γ T, ?_, ?_⟩
      · rw [Finset.coe_insert]
        exact subset_inter (insert_subset (Or.inr rfl) (hTA.trans subset_union_left))
          (insert_subset (Or.inr (Or.inr rfl)) (hTE.trans subset_union_left))
      · rw [Finset.sum_insert hγT, esSplitVec_gamma v X haγ.symm,
          sum_esSplitVec_of_subset_ground v X ha hγ hTE, esSplitVec_a, Prod.ext_iff]
        refine ⟨?_, by rw [Prod.snd_add, hTsum, add_self_eq_zero_zmod2]⟩
        rw [Prod.fst_add, hfst]
        by_cases heX : e ∈ X
        · simp only [Set.indicator_of_mem heX]; decide
        · simp only [Set.indicator_of_notMem heX]; decide

/-- Whenever `a ∈ (esSplit M X e a γ).closure (A ∪ {γ})` for `A ⊆ M.E`, the `esSplit`-closure of
`A ∪ {γ}` restricted to `M.E` equals `M.closure (A ∪ {e})`. -/
theorem closure_esSplit_union_gamma_inter_ground_eq_of_a_mem (hM : M.IsBinary) (he : e ∈ M.E)
    (ha : a ∉ M.E) (hγ : γ ∉ M.E) (haγ : a ≠ γ) (hAE : A ⊆ M.E)
    (hacl : a ∈ (esSplit M X e a γ).closure (A ∪ {γ})) :
    (esSplit M X e a γ).closure (A ∪ {γ}) ∩ M.E = M.closure (A ∪ {e}) := by
  have heq : insert a (A ∪ {γ}) = A ∪ {a, γ} := by
    ext z; simp only [mem_insert_iff, mem_union, mem_singleton_iff]; tauto
  have hcl : (esSplit M X e a γ).closure (A ∪ {a, γ}) =
      (esSplit M X e a γ).closure (A ∪ {γ}) := by
    rw [← heq, closure_insert_eq_of_mem_closure hacl]
  ext y
  refine ⟨fun ⟨hy, hyE⟩ ↦
      mem_closure_union_e_of_mem_closure_esSplit_union_gamma hM he ha hγ haγ hAE hyE hy,
    fun hy ↦ ⟨?_, M.closure_subset_ground (A ∪ {e}) hy⟩⟩
  rw [← hcl]
  exact (mem_closure_esSplit_union_a_gamma_iff hM he ha hγ haγ hAE
    (M.closure_subset_ground (A ∪ {e}) hy)).mpr hy

end ClosureBridges

/-! ### 2. Rank Formulas for `PaperLib.Matroid.esSplit` -/

section RankFormulas

variable {α : Type*} {M : Matroid α} {X A : Set α} {e a γ : α}

/-- For any subset `I ⊆ M.E` of a binary matroid `M`, `I ∪ {a}` is independent in
`esSplit M X e a γ` if and only if `I` is independent in `M`. -/
theorem indep_esSplit_union_a_iff (hM : M.IsBinary) (he : e ∈ M.E) (ha : a ∉ M.E) (hγ : γ ∉ M.E)
    (haγ : a ≠ γ) {I : Set α} (hIE : I ⊆ M.E) :
    (esSplit M X e a γ).Indep (I ∪ {a}) ↔ M.Indep I := by
  classical
  have haI : a ∉ I := fun h ↦ ha (hIE h)
  refine ⟨fun hIa ↦ ?_, fun hI ↦ ?_⟩
  · obtain ⟨v, hv⟩ := (isRepresentableOver_def (ZMod 2) M).mp (isBinary_iff.mp hM)
    rw [esSplit_eq_esSplitVectorMatroid hv he haγ, esSplitVectorMatroid_indep_iff] at hIa
    rw [hv, vectorMatroid_indep_iff, and_iff_right hIE]
    change LinearIndepOn (ZMod 2) v I
    rw [linearIndepOn_zmod2_iff_forall_finset_sum_ne_zero]
    intro S hSI hSne hSsum
    have hSE : (↑S : Set α) ⊆ M.E := hSI.trans hIE
    have hsum := sum_esSplitVec_of_subset_ground v X (e := e) ha hγ hSE
    rw [hSsum] at hsum
    have hIa2 : LinearIndepOn (ZMod 2) (esSplitVec v X e a γ) (I ∪ {a}) := hIa.2
    have hli := linearIndepOn_zmod2_iff_forall_finset_sum_ne_zero.mp hIa2
    by_cases hfst : ∑ y ∈ S, X.indicator (fun _ ↦ (1 : ZMod 2)) y = 0
    · exact hli S (hSI.trans subset_union_left) hSne (by rw [hsum, hfst]; rfl)
    · have hfst1 : ∑ y ∈ S, X.indicator (fun _ ↦ (1 : ZMod 2)) y = 1 := by
        generalize ∑ y ∈ S, X.indicator (fun _ ↦ (1 : ZMod 2)) y = c at hfst ⊢
        fin_cases c
        · exact (hfst rfl).elim
        · rfl
      have haS : a ∉ S := fun h ↦ haI (hSI h)
      refine hli (insert a S) ?_ (Finset.insert_nonempty a S) ?_
      · rw [Finset.coe_insert, ← union_singleton]; exact union_subset_union_left {a} hSI
      · rw [Finset.sum_insert haS, esSplitVec_a, hsum, hfst1]
        exact Prod.ext (show (1 : ZMod 2) + 1 = 0 from rfl) (zero_add 0)
  · rw [union_singleton]
    exact ((Indep.esSplit hI X e ha hγ).insert_indep_iff_of_notMem haI).mpr
      ⟨by rw [esSplit_ground]; exact Or.inr (Or.inl rfl),
        (a_mem_closure_esSplit_iff_hasOXCircuit hM he ha hγ haγ hIE).not.mpr
          fun ⟨_, hCI, hOX⟩ ↦ (hI.subset hCI).not_dep hOX.isCircuit.dep⟩

/-- For any finite-rank subset `A ⊆ M.E`, `(esSplit M X e a γ).rk (A ∪ {a}) = M.rk A + 1`. -/
theorem esSplit_rk_union_a (hM : M.IsBinary) (he : e ∈ M.E) (ha : a ∉ M.E) (hγ : γ ∉ M.E)
    (haγ : a ≠ γ) (hAE : A ⊆ M.E) (hA : M.IsRkFinite A) :
    (esSplit M X e a γ).rk (A ∪ {a}) = M.rk A + 1 := by
  let M' := esSplit M X e a γ
  obtain ⟨I, hI⟩ := M.exists_isBasis A
  have hIE : I ⊆ M.E := hI.subset.trans hAE
  have haI : a ∉ I := fun h ↦ ha (hIE h)
  have hIa_ind : M'.Indep (I ∪ {a}) :=
    (indep_esSplit_union_a_iff hM he ha hγ haγ hIE).mpr hI.indep
  have hcl_eq : M'.closure (I ∪ {a}) = M'.closure (A ∪ {a}) := by
    rw [closure_esSplit_union_a_eq hM he ha hγ haγ hIE,
      closure_esSplit_union_a_eq hM he ha hγ haγ hAE, hI.closure_eq_closure]
  have hAaE : A ∪ {a} ⊆ M'.E := by
    rw [esSplit_ground]
    exact union_subset (hAE.trans subset_union_left)
      (singleton_subset_iff.mpr (Or.inr (Or.inl rfl)))
  have hIa_basis : M'.IsBasis (I ∪ {a}) (A ∪ {a}) :=
    hIa_ind.isBasis_of_subset_of_subset_closure (union_subset_union_left {a} hI.subset)
      ((M'.subset_closure (A ∪ {a}) hAaE).trans_eq hcl_eq.symm)
  rw [hIa_basis.rk_eq_ncard, union_singleton,
    ncard_insert_of_notMem haI (hA.finite_of_isBasis hI), hI.rk_eq_ncard]

/-- For a finite-rank subset `A ⊆ M.E` containing an $OX$-circuit of `M`,
`(esSplit M X e a γ).rk A = M.rk A + 1`. -/
theorem esSplit_rk_of_hasOXCircuit (hM : M.IsBinary) (he : e ∈ M.E) (ha : a ∉ M.E) (hγ : γ ∉ M.E)
    (haγ : a ≠ γ) (hAE : A ⊆ M.E) (hA : M.IsRkFinite A) (hOX : HasOXCircuit M X A) :
    (esSplit M X e a γ).rk A = M.rk A + 1 := by
  have hins := (mem_closure_iff_rk_insert_eq (IsRkFinite.esSplit hA hM X e a γ)
    (by rw [esSplit_ground]; exact Or.inr (Or.inl rfl))).mp
      ((a_mem_closure_esSplit_iff_hasOXCircuit hM he ha hγ haγ hAE).mpr hOX)
  rw [← union_singleton, esSplit_rk_union_a hM he ha hγ haγ hAE hA] at hins; exact hins.symm

/-- For a finite-rank subset `A ⊆ M.E` containing no $OX$-circuit of `M`,
`(esSplit M X e a γ).rk A = M.rk A`. -/
theorem esSplit_rk_of_not_hasOXCircuit (hM : M.IsBinary) (he : e ∈ M.E) (ha : a ∉ M.E)
    (hγ : γ ∉ M.E) (haγ : a ≠ γ) (hAE : A ⊆ M.E) (hA : M.IsRkFinite A)
    (hno : ¬ HasOXCircuit M X A) : (esSplit M X e a γ).rk A = M.rk A := by
  have h := rk_union_singleton_eq_add_one (IsRkFinite.esSplit hA hM X e a γ)
    (by rw [esSplit_ground]; exact Or.inr (Or.inl rfl))
    ((a_mem_closure_esSplit_iff_hasOXCircuit hM he ha hγ haγ hAE).not.mpr hno)
  rw [esSplit_rk_union_a hM he ha hγ haγ hAE hA] at h; omega

/-- Unified rank formula on a finite-rank subset `A ⊆ M.E`. -/
theorem esSplit_rk_eq (hM : M.IsBinary) (he : e ∈ M.E) (ha : a ∉ M.E) (hγ : γ ∉ M.E)
    (haγ : a ≠ γ) (hAE : A ⊆ M.E) (hA : M.IsRkFinite A) :
    (esSplit M X e a γ).rk A =
      @ite _ (HasOXCircuit M X A) (Classical.propDecidable _) (M.rk A + 1) (M.rk A) := by
  split_ifs with hOX
  · exact esSplit_rk_of_hasOXCircuit hM he ha hγ haγ hAE hA hOX
  · exact esSplit_rk_of_not_hasOXCircuit hM he ha hγ haγ hAE hA hOX

/-- For any finite-rank subset `A ⊆ M.E`,
`(esSplit M X e a γ).rk (A ∪ {a, γ}) = M.rk (A ∪ {e}) + 1`. -/
theorem esSplit_rk_union_a_gamma (hM : M.IsBinary) (he : e ∈ M.E) (ha : a ∉ M.E) (hγ : γ ∉ M.E)
    (haγ : a ≠ γ) (hAE : A ⊆ M.E) (hA : M.IsRkFinite A) :
    (esSplit M X e a γ).rk (A ∪ {a, γ}) = M.rk (A ∪ {e}) + 1 := by
  rw [← rk_closure_eq, closure_esSplit_union_a_gamma_eq_closure_union_e_union_a hM he ha hγ haγ hAE,
    rk_closure_eq]
  exact esSplit_rk_union_a hM he ha hγ haγ (union_subset hAE (singleton_subset_iff.mpr he))
    (hA.union (M.isRkFinite_of_finite (finite_singleton e)))

/-- If `A ⊆ M.E` is finite-rank and `e ∈ M.closure A`, then
`(esSplit M X e a γ).rk (A ∪ {a, γ}) = M.rk A + 1`. -/
theorem esSplit_rk_union_a_gamma_of_mem_closure (hM : M.IsBinary) (he : e ∈ M.E) (ha : a ∉ M.E)
    (hγ : γ ∉ M.E) (haγ : a ≠ γ) (hAE : A ⊆ M.E) (hA : M.IsRkFinite A) (hecl : e ∈ M.closure A) :
    (esSplit M X e a γ).rk (A ∪ {a, γ}) = M.rk A + 1 := by
  rw [esSplit_rk_union_a_gamma hM he ha hγ haγ hAE hA, union_singleton,
    (mem_closure_iff_rk_insert_eq hA he).mp hecl]

/-- If `A ⊆ M.E` is finite-rank and `e ∉ M.closure A`, then
`(esSplit M X e a γ).rk (A ∪ {a, γ}) = M.rk A + 2`. -/
theorem esSplit_rk_union_a_gamma_of_notMem_closure (hM : M.IsBinary) (he : e ∈ M.E) (ha : a ∉ M.E)
    (hγ : γ ∉ M.E) (haγ : a ≠ γ) (hAE : A ⊆ M.E) (hA : M.IsRkFinite A) (hecl : e ∉ M.closure A) :
    (esSplit M X e a γ).rk (A ∪ {a, γ}) = M.rk A + 2 := by
  rw [esSplit_rk_union_a_gamma hM he ha hγ haγ hAE hA,
    rk_union_singleton_eq_add_one hA he hecl]

/-- If `A ⊆ M.E` is finite-rank and contains an $OX$-circuit of `M`, then
`(esSplit M X e a γ).rk (A ∪ {γ}) = M.rk (A ∪ {e}) + 1`. -/
theorem esSplit_rk_union_gamma_of_hasOXCircuit (hM : M.IsBinary) (he : e ∈ M.E) (ha : a ∉ M.E)
    (hγ : γ ∉ M.E) (haγ : a ≠ γ) (hAE : A ⊆ M.E) (hA : M.IsRkFinite A)
    (hOX : HasOXCircuit M X A) : (esSplit M X e a γ).rk (A ∪ {γ}) = M.rk (A ∪ {e}) + 1 := by
  have hins := (mem_closure_iff_rk_insert_eq (IsRkFinite.esSplit_union_gamma hA hM X e a γ)
    (by rw [esSplit_ground]; exact Or.inr (Or.inl rfl))).mp
      ((esSplit M X e a γ).closure_mono subset_union_left
        ((a_mem_closure_esSplit_iff_hasOXCircuit hM he ha hγ haγ hAE).mpr hOX))
  have heq : insert a (A ∪ {γ}) = A ∪ {a, γ} := by
    ext z; simp only [mem_insert_iff, mem_union, mem_singleton_iff]; tauto
  rw [heq, esSplit_rk_union_a_gamma hM he ha hγ haγ hAE hA] at hins; exact hins.symm

/-- If `A ⊆ M.E` is finite-rank, contains an $OX$-circuit, and `e ∈ M.closure A`, then
`(esSplit M X e a γ).rk (A ∪ {γ}) = M.rk A + 1`. -/
theorem esSplit_rk_union_gamma_of_hasOXCircuit_of_mem_closure (hM : M.IsBinary) (he : e ∈ M.E)
    (ha : a ∉ M.E) (hγ : γ ∉ M.E) (haγ : a ≠ γ) (hAE : A ⊆ M.E) (hA : M.IsRkFinite A)
    (hOX : HasOXCircuit M X A) (hecl : e ∈ M.closure A) :
    (esSplit M X e a γ).rk (A ∪ {γ}) = M.rk A + 1 := by
  rw [esSplit_rk_union_gamma_of_hasOXCircuit hM he ha hγ haγ hAE hA hOX, union_singleton,
    (mem_closure_iff_rk_insert_eq hA he).mp hecl]

/-- If `A ⊆ M.E` is finite-rank, contains an $OX$-circuit, and `e ∉ M.closure A`, then
`(esSplit M X e a γ).rk (A ∪ {γ}) = M.rk A + 2`. -/
theorem esSplit_rk_union_gamma_of_hasOXCircuit_of_notMem_closure (hM : M.IsBinary) (he : e ∈ M.E)
    (ha : a ∉ M.E) (hγ : γ ∉ M.E) (haγ : a ≠ γ) (hAE : A ⊆ M.E) (hA : M.IsRkFinite A)
    (hOX : HasOXCircuit M X A) (hecl : e ∉ M.closure A) :
    (esSplit M X e a γ).rk (A ∪ {γ}) = M.rk A + 2 := by
  rw [esSplit_rk_union_gamma_of_hasOXCircuit hM he ha hγ haγ hAE hA hOX,
    rk_union_singleton_eq_add_one hA he hecl]

/-- If `A ⊆ M.E` is finite-rank, `A` contains no $OX$-circuit, and `A ∪ {e}` contains an
$OX$-circuit, then `(esSplit M X e a γ).rk (A ∪ {γ}) = M.rk A`. -/
theorem esSplit_rk_union_gamma_of_not_hasOXCircuit_of_hasOXCircuit_union_e (hM : M.IsBinary)
    (he : e ∈ M.E) (ha : a ∉ M.E) (hγ : γ ∉ M.E) (haγ : a ≠ γ) (hAE : A ⊆ M.E)
    (hA : M.IsRkFinite A) (hno : ¬ HasOXCircuit M X A) (hOXe : HasOXCircuit M X (A ∪ {e})) :
    (esSplit M X e a γ).rk (A ∪ {γ}) = M.rk A := by
  have hins := (mem_closure_iff_rk_insert_eq (IsRkFinite.esSplit hA hM X e a γ)
    (by rw [esSplit_ground]; exact Or.inr (Or.inr rfl))).mp
      ((gamma_mem_closure_esSplit_iff_of_not_hasOXCircuit hM he ha hγ haγ hAE hno).mpr hOXe)
  rw [← union_singleton, esSplit_rk_of_not_hasOXCircuit hM he ha hγ haγ hAE hA hno] at hins
  exact hins

/-- If `A ⊆ M.E` is finite-rank and `A ∪ {e}` contains no $OX$-circuit, then
`(esSplit M X e a γ).rk (A ∪ {γ}) = M.rk A + 1`. -/
theorem esSplit_rk_union_gamma_of_not_hasOXCircuit_union_e (hM : M.IsBinary) (he : e ∈ M.E)
    (ha : a ∉ M.E) (hγ : γ ∉ M.E) (haγ : a ≠ γ) (hAE : A ⊆ M.E) (hA : M.IsRkFinite A)
    (hno : ¬ HasOXCircuit M X (A ∪ {e})) : (esSplit M X e a γ).rk (A ∪ {γ}) = M.rk A + 1 := by
  have hnoA : ¬ HasOXCircuit M X A := fun h ↦ hno (h.mono subset_union_left)
  have h := rk_union_singleton_eq_add_one (IsRkFinite.esSplit hA hM X e a γ)
    (by rw [esSplit_ground]; exact Or.inr (Or.inr rfl))
    ((gamma_mem_closure_esSplit_iff_of_not_hasOXCircuit hM he ha hγ haγ hAE hnoA).not.mpr hno)
  rwa [esSplit_rk_of_not_hasOXCircuit hM he ha hγ haγ hAE hA hnoA] at h

/-- If `A ⊆ M.E` is finite-rank and `e ∈ A`, then
`(esSplit M X e a γ).rk (A ∪ {γ}) = M.rk A + 1`. -/
theorem esSplit_rk_union_gamma_of_e_mem (hM : M.IsBinary) (ha : a ∉ M.E) (hγ : γ ∉ M.E)
    (haγ : a ≠ γ) (hAE : A ⊆ M.E) (hA : M.IsRkFinite A) (heA : e ∈ A) :
    (esSplit M X e a γ).rk (A ∪ {γ}) = M.rk A + 1 := by
  have he : e ∈ M.E := hAE heA
  have hAe : A ∪ {e} = A := union_eq_self_of_subset_right (singleton_subset_iff.mpr heA)
  by_cases hOX : HasOXCircuit M X A
  · rw [esSplit_rk_union_gamma_of_hasOXCircuit hM he ha hγ haγ hAE hA hOX, hAe]
  · exact esSplit_rk_union_gamma_of_not_hasOXCircuit_union_e hM he ha hγ haγ hAE hA (by rwa [hAe])

/-- Unified piecewise rank formula on `A ∪ {a, γ}` for a finite-rank subset `A ⊆ M.E`. -/
theorem esSplit_rk_union_a_gamma_eq (hM : M.IsBinary) (he : e ∈ M.E) (ha : a ∉ M.E)
    (hγ : γ ∉ M.E) (haγ : a ≠ γ) (hAE : A ⊆ M.E) (hA : M.IsRkFinite A) :
    (esSplit M X e a γ).rk (A ∪ {a, γ}) =
      @ite _ (e ∈ M.closure A) (Classical.propDecidable _) (M.rk A + 1) (M.rk A + 2) := by
  split_ifs with hecl
  · exact esSplit_rk_union_a_gamma_of_mem_closure hM he ha hγ haγ hAE hA hecl
  · exact esSplit_rk_union_a_gamma_of_notMem_closure hM he ha hγ haγ hAE hA hecl

/-- Unified piecewise rank formula on `A ∪ {γ}` for a finite-rank subset `A ⊆ M.E`. -/
theorem esSplit_rk_union_gamma_eq (hM : M.IsBinary) (he : e ∈ M.E) (ha : a ∉ M.E) (hγ : γ ∉ M.E)
    (haγ : a ≠ γ) (hAE : A ⊆ M.E) (hA : M.IsRkFinite A) :
    (esSplit M X e a γ).rk (A ∪ {γ}) =
      @ite _ (¬ HasOXCircuit M X A ∧ HasOXCircuit M X (A ∪ {e})) (Classical.propDecidable _)
        (M.rk A)
        (@ite _ (HasOXCircuit M X A ∧ e ∉ M.closure A) (Classical.propDecidable _)
          (M.rk A + 2) (M.rk A + 1)) := by
  split_ifs with h1 h2
  · exact esSplit_rk_union_gamma_of_not_hasOXCircuit_of_hasOXCircuit_union_e hM he ha hγ haγ hAE
      hA h1.1 h1.2
  · exact esSplit_rk_union_gamma_of_hasOXCircuit_of_notMem_closure hM he ha hγ haγ hAE hA h2.1
      h2.2
  · by_cases hOX : HasOXCircuit M X A
    · have hecl : e ∈ M.closure A := by_contra fun hnot ↦ h2 ⟨hOX, hnot⟩
      exact esSplit_rk_union_gamma_of_hasOXCircuit_of_mem_closure hM he ha hγ haγ hAE hA hOX hecl
    · have hno : ¬ HasOXCircuit M X (A ∪ {e}) := fun hOXe ↦ h1 ⟨hOX, hOXe⟩
      exact esSplit_rk_union_gamma_of_not_hasOXCircuit_union_e hM he ha hγ haγ hAE hA hno

/-- In any finite-rank binary matroid `M`, $es$-splitting increases total rank by `1`. -/
theorem esSplit_rank_eq [RankFinite M] (hM : M.IsBinary) (he : e ∈ M.E) (ha : a ∉ M.E)
    (hγ : γ ∉ M.E) (haγ : a ≠ γ) : (esSplit M X e a γ).rank = M.rank + 1 := by
  rw [← rk_ground, esSplit_ground,
    esSplit_rk_union_a_gamma hM he ha hγ haγ Subset.rfl M.isRkFinite_ground,
    union_eq_self_of_subset_right (singleton_subset_iff.mpr he), rk_ground]

end RankFormulas

end PaperLib.Matroid
