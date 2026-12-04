module

public import PaperLib.Combinatorics.MatroidHodge.FreeCoextension
public import PaperLib.Combinatorics.MatroidHodge.LogConcave
public import PaperLib.Combinatorics.MatroidHodge.LorentzianProduct

import PaperLib.Combinatorics.Matroid.Flat
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Homogenized Independent-Set Polynomials and Mason's Strongest Conjecture

This module proves Mason's strongest conjecture (ultra-log-concavity of independent-set counts
$I_k(M)$ of order $n = |E(M)|$) under standard Lean axioms via Brändén–Huh Lorentzian
polynomials.

For a finite matroid $M$ on ground set $E$ of size $n = |E|$, we introduce the homogenized
independent-set generating polynomial
$$f_M(x_{\mathrm{none}}, (x_e)_{e \in E}) =
  \sum_{I \in \mathcal{I}(M)} x_{\mathrm{none}}^{n - |I|} \prod_{e \in I} x_{\mathrm{some}\, e}
  \in R[\mathrm{Option}\, M.E],$$
prove homogeneity, coefficient nonnegativity, and $\mathrm{M}$-convexity of its support via
matroid augmentation, and establish Lorentzianity of $f_M$ by directly computing the quadratic
form of $\partial^\alpha f_M$ at every multi-index $\alpha$ of degree $n - 2$ and bounding it on a
codimension-one hyperplane via the parallel-class Cauchy–Schwarz inequality. Specializing all
ground variables to $x_0$ and $x_{\mathrm{none}}$ to $x_1$ via `MvPolynomial.IsLorentzian.rename`
yields ultra-log-concavity of $(I_0(M), \dots, I_n(M))$ of order $n$.

## Main declarations
- `Matroid.indepGenPoly`, `Matroid.indepGenPoly_def`: the homogenized independent-set generating
  polynomial over `Option M.E`.
- `Matroid.isHomogeneous_indepGenPoly`, `Matroid.coeff_indepGenPoly_eq`,
  `Matroid.coeff_indepGenPoly_nonneg`, `Matroid.mem_support_indepGenPoly_iff`,
  `Matroid.isMConvex_support_indepGenPoly`: homogeneity, coefficients, and $\mathrm{M}$-convexity.
- `Matroid.isLorentzian_indepGenPoly`: Lorentzianity of `M.indepGenPoly K` of degree `M.E.ncard`.
- `Matroid.rename_indepGenPoly_eq_bivarHomogenize`, `Matroid.isUltraLogConcaveFin_indepCount_real`,
  `Matroid.isUltraLogConcaveFin_indepCount`: Mason's ultra-log-concavity theorem.
- `Matroid.indepCount_eq_zero_of_rank_lt`, `Matroid.hasNoInternalZerosFin_indepCount_ground`,
  `Matroid.isLogConcaveFin_indepCount_ground`, `Matroid.isUnimodalFin_indepCount_ground`:
  vanishing above rank, internal zero-freeness, log-concavity, and unimodality.
- `Matroid.indepCount_unif_self`, `Matroid.masonULC_eq_unif_two_two`,
  `Matroid.masonULC_eq_unif_three_three`: equality witnesses on free uniform matroids.
-/

@[expose] public section

open Finset MvPolynomial Set

namespace Matroid

/-! ### 1. Homogenized Independent-Set Generating Polynomial -/

section IndepGenPoly

variable {α : Type*}

/-- The homogenized independent-set generating polynomial
$$f_M = \sum_{I \in \mathcal{I}(M)} X_{\mathrm{none}}^{|E|-|I|}
  \prod_{e \in I} X_{\mathrm{some}\, e}$$
of a matroid `M` over `Option M.E`. -/
noncomputable def indepGenPoly (R : Type*) [CommSemiring R] (M : Matroid α) :
    MvPolynomial (Option M.E) R :=
  ∑ᶠ I : {I : Set α // M.Indep I},
    (X none : MvPolynomial (Option M.E) R) ^ (M.E.ncard - I.1.ncard) *
      ∏ᶠ e ∈ (Subtype.val ⁻¹' I.1 : Set M.E), (X (some e) : MvPolynomial (Option M.E) R)

/-- Definitional unfolding of `Matroid.indepGenPoly`. -/
lemma indepGenPoly_def (R : Type*) [CommSemiring R] (M : Matroid α) :
    M.indepGenPoly R = ∑ᶠ I : {I : Set α // M.Indep I},
      (X none : MvPolynomial (Option M.E) R) ^ (M.E.ncard - I.1.ncard) *
        ∏ᶠ e ∈ (Subtype.val ⁻¹' I.1 : Set M.E),
          (X (some e) : MvPolynomial (Option M.E) R) := rfl

private lemma finite_set_indep (M : Matroid α) [M.Finite] : {I : Set α | M.Indep I}.Finite :=
  M.ground_finite.finite_subsets.subset fun _ hI ↦ hI.subset_ground

private lemma finite_subtype_indep (M : Matroid α) [M.Finite] :
    _root_.Finite {I : Set α // M.Indep I} := (finite_set_indep M).to_subtype

private lemma prod_X_some_eq_monomial {R : Type*} [CommSemiring R] (M : Matroid α)
    {s : Finset M.E} :
    (∏ e ∈ s, (X (some e) : MvPolynomial (Option M.E) R)) =
      monomial (∑ e ∈ s, Finsupp.single (some e) 1) (1 : R) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t _ ih => rw [Finset.prod_cons, Finset.sum_cons, ih, X, monomial_mul_monomial, mul_one]

private noncomputable def indepExp (M : Matroid α) (I : Set α) (hI : I.Finite) :
    Option M.E →₀ ℕ :=
  let hpre : (Subtype.val ⁻¹' I : Set M.E).Finite := hI.preimage Subtype.coe_injective.injOn
  Finsupp.single none (M.E.ncard - I.ncard) +
    ∑ e ∈ hpre.toFinset, Finsupp.single (some e) 1

private lemma indepExp_none (M : Matroid α) {I : Set α} (hI : I.Finite) :
    indepExp M I hI none = M.E.ncard - I.ncard := by
  classical
  dsimp only [indepExp]
  rw [Finsupp.add_apply, Finsupp.single_eq_same, Finset.sum_apply']
  simp

private lemma indepExp_some_of_mem (M : Matroid α) {I : Set α} (hI : I.Finite) {e : M.E}
    (he : e.1 ∈ I) : indepExp M I hI (some e) = 1 := by
  classical
  let hpre : (Subtype.val ⁻¹' I : Set M.E).Finite := hI.preimage Subtype.coe_injective.injOn
  change (Finsupp.single (none : Option M.E) (M.E.ncard - I.ncard) +
    (∑ x ∈ hpre.toFinset, Finsupp.single (some x) 1 : Option M.E →₀ ℕ)) (some e) = 1
  rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by simp), zero_add, Finset.sum_apply']
  have hmem : e ∈ hpre.toFinset := hpre.mem_toFinset.mpr he
  rw [Finset.sum_eq_single e
    (fun x _ hxe ↦ Finsupp.single_eq_of_ne (by simp [Ne.symm hxe]))
    (fun h ↦ absurd hmem h), Finsupp.single_eq_same]

private lemma indepExp_some_of_notMem (M : Matroid α) {I : Set α} (hI : I.Finite) {e : M.E}
    (he : e.1 ∉ I) : indepExp M I hI (some e) = 0 := by
  classical
  let hpre : (Subtype.val ⁻¹' I : Set M.E).Finite := hI.preimage Subtype.coe_injective.injOn
  change (Finsupp.single (none : Option M.E) (M.E.ncard - I.ncard) +
    (∑ x ∈ hpre.toFinset, Finsupp.single (some x) 1 : Option M.E →₀ ℕ)) (some e) = 0
  rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by simp), zero_add, Finset.sum_apply']
  exact Finset.sum_eq_zero fun x hx ↦ Finsupp.single_eq_of_ne (by
    have hxI : x.1 ∈ I := hpre.mem_toFinset.mp hx
    intro hEq; cases hEq; exact he hxI)

private lemma indepExp_some_le_one (M : Matroid α) {I : Set α} (hI : I.Finite) (e : M.E) :
    indepExp M I hI (some e) ≤ 1 := by
  by_cases he : e.1 ∈ I
  · rw [indepExp_some_of_mem M hI he]
  · rw [indepExp_some_of_notMem M hI he]; omega

private lemma coe_image_preimage_eq {M : Matroid α} {I : Set α} (hI : I ⊆ M.E) :
    Subtype.val '' (Subtype.val ⁻¹' I : Set M.E) = I := by
  ext a
  simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ha ↦ ⟨hI ha, ha⟩⟩

private lemma indepTerm_eq_monomial {R : Type*} [CommSemiring R] (M : Matroid α) [M.Finite]
    {I : Set α} (hI : M.Indep I) :
    (X none : MvPolynomial (Option M.E) R) ^ (M.E.ncard - I.ncard) *
        ∏ᶠ e ∈ (Subtype.val ⁻¹' I : Set M.E), (X (some e) : MvPolynomial (Option M.E) R) =
      monomial (indepExp M I hI.finite) (1 : R) := by
  have hpre : (Subtype.val ⁻¹' I : Set M.E).Finite :=
    hI.finite.preimage Subtype.coe_injective.injOn
  rw [X_pow_eq_monomial, finprod_mem_eq_finite_toFinset_prod _ hpre, prod_X_some_eq_monomial M,
    monomial_mul_monomial, mul_one]
  rfl

private lemma indepExp_degree (M : Matroid α) [M.Finite] {I : Set α} (hI : M.Indep I) :
    (indepExp M I hI.finite).degree = M.E.ncard := by
  classical
  have hpre : (Subtype.val ⁻¹' I : Set M.E).Finite :=
    hI.finite.preimage Subtype.coe_injective.injOn
  have hcard_le : I.ncard ≤ M.E.ncard := ncard_le_ncard hI.subset_ground M.ground_finite
  have hcard_pre : hpre.toFinset.card = I.ncard := by
    rw [← ncard_eq_toFinset_card _ hpre, ← ncard_image_of_injective _ Subtype.coe_injective,
      coe_image_preimage_eq hI.subset_ground]
  dsimp only [indepExp]
  rw [map_add, Finsupp.degree_single, map_sum]
  simp_rw [Finsupp.degree_single]
  rw [Finset.sum_const, smul_eq_mul, mul_one, hcard_pre]; omega

/-- For any finite matroid `M`, `M.indepGenPoly R` is homogeneous of degree `M.E.ncard`. -/
theorem isHomogeneous_indepGenPoly {R : Type*} [CommSemiring R] (M : Matroid α) [M.Finite] :
    (M.indepGenPoly R).IsHomogeneous M.E.ncard := by
  have := finite_subtype_indep M
  let _ := Fintype.ofFinite {I : Set α // M.Indep I}
  rw [indepGenPoly_def, finsum_eq_sum_of_fintype, ← mem_homogeneousSubmodule]
  refine Submodule.sum_mem _ fun I _ ↦ (mem_homogeneousSubmodule M.E.ncard _).mpr ?_
  rw [indepTerm_eq_monomial M I.2]
  exact isHomogeneous_monomial _ (indepExp_degree M I.2)

private lemma degree_of_some_le_one {M : Matroid α} {m : Option M.E →₀ ℕ}
    (hle : ∀ e : M.E, m (some e) ≤ 1) :
    m.degree = m none + (Subtype.val '' {e : M.E | m (some e) ≠ 0}).ncard := by
  classical
  let s : Finset (Option M.E) := m.support.erase none
  have hsupp_sub : m.support ⊆ insert none s := fun x hx ↦ by
    by_cases hx0 : x = none
    · subst hx0; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx0, hx⟩)
  have hdeg : m.degree = m none + s.card := by
    rw [Finsupp.degree_apply]
    change ∑ x ∈ m.support, m x = m none + s.card
    rw [Finset.sum_subset hsupp_sub (fun x _ hx ↦ Finsupp.notMem_support_iff.mp hx),
      Finset.sum_insert (Finset.notMem_erase none _)]
    congr 1
    trans ∑ _x ∈ s, 1
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      rcases x with _ | e
      · exact absurd rfl (Finset.ne_of_mem_erase hx)
      · have hpos : m (some e) ≠ 0 :=
          Finsupp.mem_support_iff.mp (Finset.mem_of_mem_erase hx)
        have := hle e; omega
    · simp
  have hs_fin : {e : M.E | m (some e) ≠ 0}.Finite := by
    have hpre : {e : M.E | m (some e) ≠ 0} =
        Option.some ⁻¹' (m.support : Set (Option M.E)) := by
      ext e; simp [Finsupp.mem_support_iff]
    rw [hpre]
    exact m.support.finite_toSet.preimage (Option.some_injective M.E).injOn
  have hcard : s.card = {e : M.E | m (some e) ≠ 0}.ncard := by
    rw [ncard_eq_toFinset_card _ hs_fin]
    symm
    refine Finset.card_nbij Option.some (fun e he ↦ ?_) (Option.some_injective M.E).injOn ?_
    · rw [Finset.mem_coe, hs_fin.mem_toFinset] at he
      exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨by simp, Finsupp.mem_support_iff.mpr he⟩)
    · rintro (rfl | e) hx
      · exact absurd rfl (Finset.ne_of_mem_erase hx)
      · exact ⟨e, Finset.mem_coe.mpr (hs_fin.mem_toFinset.mpr
          (Finsupp.mem_support_iff.mp (Finset.mem_of_mem_erase hx))), rfl⟩
  rw [hdeg, hcard, ncard_image_of_injective _ Subtype.coe_injective]

private lemma indepExp_eq_iff (M : Matroid α) [M.Finite] {I : Set α} (hI : M.Indep I)
    (m : Option M.E →₀ ℕ) :
    indepExp M I hI.finite = m ↔
      (∀ e : M.E, m (some e) ≤ 1) ∧
        I = Subtype.val '' {e : M.E | m (some e) ≠ 0} ∧ m.degree = M.E.ncard := by
  classical
  constructor
  · rintro rfl
    refine ⟨fun e ↦ indepExp_some_le_one M hI.finite e, ?_, indepExp_degree M hI⟩
    ext a; simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · intro ha
      refine ⟨⟨a, hI.subset_ground ha⟩, ?_, rfl⟩
      rw [indepExp_some_of_mem M hI.finite ha]; exact one_ne_zero
    · rintro ⟨e, he, rfl⟩
      by_contra hnot
      rw [indepExp_some_of_notMem M hI.finite hnot] at he; exact he rfl
  · rintro ⟨hle, rfl, hdeg⟩
    have hdeg_m := degree_of_some_le_one hle
    have hcard_le : (Subtype.val '' {e : M.E | m (some e) ≠ 0}).ncard ≤ M.E.ncard :=
      ncard_le_ncard (Subtype.coe_image_subset M.E _) M.ground_finite
    ext (rfl | e)
    · rw [indepExp_none]; omega
    · have he_mem : e.1 ∈ Subtype.val '' {x : M.E | m (some x) ≠ 0} ↔ m (some e) ≠ 0 := by
        simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.coe_inj, exists_eq_right]
      by_cases hm0 : m (some e) = 0
      · rw [indepExp_some_of_notMem M hI.finite (mt he_mem.mp (not_not.mpr hm0)), hm0]
      · rw [indepExp_some_of_mem M hI.finite (he_mem.mpr hm0)]
        have := hle e; omega

/-- $[x^m]\, f_M = 1$ iff $m$ is homogeneous of degree $|E(M)|$, takes values $\le 1$ on all
ground elements, and its ground support is independent in $M$; otherwise $0$. -/
theorem coeff_indepGenPoly_eq {R : Type*} [CommSemiring R] (M : Matroid α) [M.Finite]
    (m : Option M.E →₀ ℕ) :
    (M.indepGenPoly R).coeff m =
      @ite R ((∀ e : M.E, m (some e) ≤ 1) ∧
        M.Indep (Subtype.val '' {e : M.E | m (some e) ≠ 0}) ∧ m.degree = M.E.ncard)
        (Classical.propDecidable _) 1 0 := by
  classical
  have := finite_subtype_indep M
  let _ := Fintype.ofFinite {I : Set α // M.Indep I}
  rw [indepGenPoly_def, finsum_eq_sum_of_fintype, coeff_sum]
  simp_rw [fun I : {I : Set α // M.Indep I} ↦ indepTerm_eq_monomial (R := R) M I.2,
    coeff_monomial, fun I : {I : Set α // M.Indep I} ↦ indepExp_eq_iff M I.2 m]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨Subtype.val '' {e : M.E | m (some e) ≠ 0}, h.2.1⟩
      (fun I _ hne ↦ ite_eq_right_iff.mpr fun ⟨_, hI, _⟩ ↦
        absurd (Subtype.ext hI) hne)
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
    exact ite_eq_left_iff.mpr fun hc ↦ absurd ⟨h.1, rfl, h.2.2⟩ hc
  · exact Finset.sum_eq_zero fun I _ ↦
      ite_eq_right_iff.mpr fun ⟨h1, hI, h2⟩ ↦ absurd ⟨h1, hI ▸ I.2, h2⟩ h

/-- Every coefficient of `M.indepGenPoly S` is nonnegative when `0 ≤ (1 : S)`. -/
theorem coeff_indepGenPoly_nonneg {S : Type*} [CommSemiring S] [PartialOrder S] [ZeroLEOneClass S]
    (M : Matroid α) [M.Finite] (m : Option M.E →₀ ℕ) :
    0 ≤ (M.indepGenPoly S).coeff m := by
  rw [coeff_indepGenPoly_eq]; split_ifs <;> [exact zero_le_one; exact le_rfl]

/-- Support characterization for `M.indepGenPoly R`. -/
theorem mem_support_indepGenPoly_iff {R : Type*} [CommSemiring R] [Nontrivial R]
    (M : Matroid α) [M.Finite] (m : Option M.E →₀ ℕ) :
    m ∈ (M.indepGenPoly R).support ↔
      (∀ e : M.E, m (some e) ≤ 1) ∧
        M.Indep (Subtype.val '' {e : M.E | m (some e) ≠ 0}) ∧ m.degree = M.E.ncard := by
  rw [mem_support_iff, coeff_indepGenPoly_eq]
  split_ifs with h
  · exact iff_of_true one_ne_zero h
  · exact iff_of_false (not_not.mpr rfl) h

private lemma indepGenPoly_support_step {R : Type*} [CommSemiring R] [Nontrivial R]
    {M : Matroid α} [M.Finite]
    {a : Option M.E →₀ ℕ} (ha : a ∈ (M.indepGenPoly R).support)
    {i j : Option M.E} (hi : 1 ≤ a i)
    (hj_le : ∀ e : M.E,
      (a - Finsupp.single i 1 + Finsupp.single j 1 : Option M.E →₀ ℕ) (some e) ≤ 1)
    (hj_ind : M.Indep (Subtype.val ''
      {e : M.E | (a - Finsupp.single i 1 + Finsupp.single j 1 : Option M.E →₀ ℕ) (some e) ≠ 0})) :
    a - Finsupp.single i 1 + Finsupp.single j 1 ∈ (M.indepGenPoly R).support := by
  rw [mem_support_indepGenPoly_iff] at ha ⊢
  refine ⟨hj_le, hj_ind, ?_⟩
  have h := congr_arg Finsupp.degree (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi))
  rw [map_add, Finsupp.degree_single] at h
  rw [map_add, Finsupp.degree_single, h, ha.2.2]

/-- **Matroid Augmentation $\mathrm{M}$-Convexity**: the support of `M.indepGenPoly R` is
$\mathrm{M}$-convex for every finite matroid `M`. -/
theorem isMConvex_support_indepGenPoly {R : Type*} [CommSemiring R] [Nontrivial R]
    (M : Matroid α) [M.Finite] :
    IsMConvex ((M.indepGenPoly R).support : Set (Option M.E →₀ ℕ)) := by
  classical
  intro a ha b hb i hbi
  obtain ⟨ha_le, ha_ind, ha_deg⟩ := (mem_support_indepGenPoly_iff (R := R) M a).mp ha
  obtain ⟨hb_le, hb_ind, hb_deg⟩ := (mem_support_indepGenPoly_iff (R := R) M b).mp hb
  let Ia : Set α := Subtype.val '' {e : M.E | a (some e) ≠ 0}
  let Ib : Set α := Subtype.val '' {e : M.E | b (some e) ≠ 0}
  have hda : a.degree = a none + Ia.ncard := degree_of_some_le_one ha_le
  have hdb : b.degree = b none + Ib.ncard := degree_of_some_le_one hb_le
  rw [ha_deg] at hda
  rw [hb_deg] at hdb
  have hIa_fin : Ia.Finite := ha_ind.finite
  have hIb_fin : Ib.Finite := hb_ind.finite
  rcases i with _ | e
  · have hlt_card : Ia.ncard < Ib.ncard := by change b none < a none at hbi; omega
    have hlt_enc : Ia.encard < Ib.encard := by
      rw [← hIa_fin.cast_ncard_eq, ← hIb_fin.cast_ncard_eq, Nat.cast_lt]; exact hlt_card
    obtain ⟨x, ⟨hxIb, hxIa⟩, hx_ind⟩ := ha_ind.augment hb_ind hlt_enc
    obtain ⟨f, hf_nz, rfl⟩ := hxIb
    change b (some f) ≠ 0 at hf_nz
    have haf0 : a (some f) = 0 := by
      by_contra hne; exact hxIa ⟨f, hne, rfl⟩
    have hbf1 : b (some f) = 1 := by have := hb_le f; omega
    refine ⟨some f, by omega, indepGenPoly_support_step ha (by omega) (fun e' ↦ ?_) ?_⟩
    · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases he' : some f = some e'
      · cases he'; simp [haf0]
      · have hne : (none : Option M.E) ≠ some e' := by simp
        simp [hne, he', ha_le e']
    · convert hx_ind using 1; ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff]
      constructor
      · rintro ⟨e', he', rfl⟩
        rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
          Finsupp.single_apply] at he'
        by_cases hfe : some f = some e'
        · left; cases hfe; rfl
        · right; refine ⟨e', ?_, rfl⟩
          have hne : (none : Option M.E) ≠ some e' := by simp
          simpa [hne, hfe] using he'
      · rintro (rfl | ⟨e', he', rfl⟩)
        · exact ⟨f, by simp, rfl⟩
        · refine ⟨e', ?_, rfl⟩
          have hne : (none : Option M.E) ≠ some e' := by simp
          rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, Finsupp.single_apply]
          simp only [hne, ↓reduceIte, tsub_zero]
          by_cases hfe : some f = some e'
          · cases hfe; simp
          · simpa [hfe] using he'
  · have hae1 : a (some e) = 1 := by have := ha_le e; omega
    have hbe0 : b (some e) = 0 := by omega
    have heIa : e.1 ∈ Ia := ⟨e, by change a (some e) ≠ 0; omega, rfl⟩
    have heIb : e.1 ∉ Ib := fun ⟨e', he', hEq⟩ ↦ by
      change b (some e') ≠ 0 at he'
      have : e' = e := Subtype.ext hEq; subst this; omega
    have ha_sdiff_ind : M.Indep (Ia \ {e.1}) := ha_ind.subset Set.sdiff_subset
    by_cases hlt_card : Ib.ncard < Ia.ncard
    · have hnone_lt : a none < b none := by omega
      refine ⟨none, hnone_lt, indepGenPoly_support_step ha (by omega) (fun e' ↦ ?_) ?_⟩
      · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hee : e = e'
        · subst hee; simp [hae1]
        · have hne : (none : Option M.E) ≠ some e' := by simp
          simp [hee, hne, ha_le e']
      · refine ha_ind.subset ?_
        rintro _ ⟨e', he', rfl⟩
        change (a - Finsupp.single (some e) 1 + Finsupp.single none 1 : Option M.E →₀ ℕ)
          (some e') ≠ 0 at he'
        rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
          Finsupp.single_apply] at he'
        by_cases hee : e = e'
        · subst hee; simp [hae1] at he'
        · have hne : (none : Option M.E) ≠ some e' := by simp
          simp only [Option.some.injEq, hee, ↓reduceIte, tsub_zero, hne, add_zero] at he'
          exact ⟨e', he', rfl⟩
    · have hle_card : Ia.ncard ≤ Ib.ncard := by omega
      have hsdiff_card : (Ia \ {e.1}).ncard + 1 = Ia.ncard :=
        Set.ncard_sdiff_singleton_add_one heIa hIa_fin
      have hsdiff_enc : (Ia \ {e.1}).encard < Ib.encard := by
        rw [← (hIa_fin.sdiff (t := {e.1})).cast_ncard_eq, ← hIb_fin.cast_ncard_eq, Nat.cast_lt]
        omega
      obtain ⟨x, ⟨hxIb, hx_not⟩, hx_ind⟩ := ha_sdiff_ind.augment hb_ind hsdiff_enc
      obtain ⟨f, hf_nz, rfl⟩ := hxIb
      change b (some f) ≠ 0 at hf_nz
      have hfe : f ≠ e := fun hEq ↦ heIb (hEq ▸ ⟨f, hf_nz, rfl⟩)
      have haf0 : a (some f) = 0 := by
        by_contra hnz
        exact hx_not ⟨⟨f, hnz, rfl⟩, fun hEq ↦ hfe (Subtype.ext hEq)⟩
      have hbf1 : b (some f) = 1 := by have := hb_le f; omega
      refine ⟨some f, by omega, indepGenPoly_support_step ha (by omega) (fun e' ↦ ?_) ?_⟩
      · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases he' : some f = some e'
        · cases he'; simp [haf0]
        · by_cases hee' : some e = some e'
          · cases hee'; simp [hae1, hfe]
          · simp [he', hee', ha_le e']
      · convert hx_ind using 1; ext x
        simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_sdiff,
          Set.mem_singleton_iff]
        constructor
        · rintro ⟨e', he', rfl⟩
          rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
            Finsupp.single_apply] at he'
          by_cases hfe' : f = e'
          · left; exact congrArg Subtype.val hfe'.symm
          · by_cases hee' : e = e'
            · subst hee'; simp [hfe, hae1] at he'
            · right; refine ⟨⟨e', ?_, rfl⟩, fun hEq ↦ hee' (Subtype.ext hEq.symm)⟩
              simpa [hee', hfe'] using he'
        · rintro (rfl | ⟨⟨e', he', rfl⟩, hne⟩)
          · refine ⟨f, ?_, rfl⟩
            rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, Finsupp.single_apply]
            simp [hfe.symm]
          · refine ⟨e', ?_, rfl⟩
            have hee' : e ≠ e' := fun hEq ↦ hne (congrArg Subtype.val hEq.symm)
            rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, Finsupp.single_apply]
            by_cases hfe' : f = e'
            · subst hfe'; simp [hfe.symm]
            · simpa [hee', hfe'] using he'

end IndepGenPoly

/-! ### 2. Lorentzianity of `indepGenPoly` -/

section IndepLorentzian

private lemma descFactorial_succ_self (r : ℕ) :
    (r + 1).descFactorial r = (r + 1) * r.factorial := by
  have h := Nat.factorial_mul_descFactorial (n := r + 1) (k := r) (by omega)
  rw [Nat.add_sub_cancel_left, Nat.factorial_one, one_mul, Nat.factorial_succ] at h
  exact h

private lemma two_mul_descFactorial_add_two (r : ℕ) :
    2 * (r + 2).descFactorial r = (r + 2) * (r + 1) * r.factorial := by
  have h := Nat.factorial_mul_descFactorial (n := r + 2) (k := r) (by omega)
  rw [Nat.add_sub_cancel_left, Nat.factorial_two, Nat.factorial_succ,
    Nat.factorial_succ, ← mul_assoc] at h
  exact h

private lemma pair_indep_iff_ofClosure_ne {α : Type*} (N : Matroid α) {u v : α} (huv : u ≠ v) :
    N.Indep {u, v} ↔
      N.IsNonloop u ∧ N.IsNonloop v ∧ Flat.ofClosure N {u} ≠ Flat.ofClosure N {v} := by
  refine ⟨fun hI ↦ ?_, fun ⟨hu, hv, hne⟩ ↦ ?_⟩
  · have hu : N.IsNonloop u :=
      indep_singleton.mp (hI.subset (singleton_subset_iff.mpr (mem_insert u _)))
    have hv : N.IsNonloop v := indep_singleton.mp
      (hI.subset (singleton_subset_iff.mpr (mem_insert_of_mem u (mem_singleton v))))
    have hind : N.Indep (insert v {u}) := by simpa [Set.pair_comm] using hI
    have hnot : v ∉ N.closure {u} :=
      ((hu.indep.insert_indep_iff_of_notMem (mem_singleton_iff.not.mpr huv.symm)).mp hind).2
    refine ⟨hu, hv, fun hEq ↦ hnot ?_⟩
    have hv_mem : v ∈ Flat.ofClosure N {v} := N.mem_closure_self v hv.mem_ground
    rwa [← hEq] at hv_mem
  · have hnot : v ∉ N.closure {u} := fun hv_mem ↦ hne <| by
      have ha1 : IsAtom (Flat.ofClosure N {u}) := Flat.isAtom_iff.mpr ⟨u, hu, rfl⟩
      have ha2 : IsAtom (Flat.ofClosure N {v}) := Flat.isAtom_iff.mpr ⟨v, hv, rfl⟩
      have hle : Flat.ofClosure N {v} ≤ Flat.ofClosure N {u} :=
        Flat.ofClosure_le_iff.mpr (inter_subset_left.trans (singleton_subset_iff.mpr hv_mem))
      exact ((ha1.le_iff.mp hle).resolve_left ha2.1).symm
    rw [Set.pair_comm]
    exact (hu.indep.insert_indep_iff_of_notMem (mem_singleton_iff.not.mpr huv.symm)).mpr
      ⟨hv.mem_ground, hnot⟩

private lemma two_mul_eval_pairs {α K : Type*} [CommRing K] {M : Matroid α} [M.Finite]
    (N : Matroid α) (J : Set α) (E₀ : Finset M.E)
    (S₂ : Finset {I : Set α // M.Indep I}) (w : M.E → K)
    [DecidableEq N.Flat]
    (hE₀ : ∀ e : M.E, e ∈ E₀ ↔ N.IsNonloop e.1)
    (hS₂ : ∀ I : {I : Set α // M.Indep I}, I ∈ S₂ ↔ J ⊆ I.1 ∧ (I.1 \ J).ncard = 2)
    (hJ : M.Indep J) (hNE : N = M ／ J) :
    2 * ∑ I ∈ S₂, ∏ e ∈ ((I.2.finite.sdiff (t := J)).preimage
        Subtype.coe_injective.injOn).toFinset, w e =
      (∑ e ∈ E₀, w e) ^ 2 -
        ∑ A ∈ E₀.image (fun e ↦ Flat.ofClosure N {e.1}),
          (∑ e ∈ E₀.filter (fun e ↦ Flat.ofClosure N {e.1} = A), w e) ^ 2 := by
  classical
  let P : Finset (M.E × M.E) :=
    (E₀ ×ˢ E₀).filter (fun p ↦ Flat.ofClosure N {p.1.1} ≠ Flat.ofClosure N {p.2.1})
  have hP_ind : ∀ p ∈ P, N.Indep {p.1.1, p.2.1} := fun p hp ↦ by
    obtain ⟨hpE, hne⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpE
    have h12 : p.1.1 ≠ p.2.1 := fun hEq ↦ hne (by rw [hEq])
    exact (pair_indep_iff_ofClosure_ne N h12).mpr
      ⟨(hE₀ p.1).mp h1, (hE₀ p.2).mp h2, hne⟩
  have hP_M : ∀ p ∈ P, M.Indep ({p.1.1, p.2.1} ∪ J) := fun p hp ↦ by
    have hN : N.Indep {p.1.1, p.2.1} := hP_ind p hp
    rw [hNE, hJ.contract_indep_iff] at hN; exact hN.2
  have hlhs : 2 * ∑ I ∈ S₂, ∏ e ∈ ((I.2.finite.sdiff (t := J)).preimage
      Subtype.coe_injective.injOn).toFinset, w e = ∑ p ∈ P, w p.1 * w p.2 := by
    rw [Finset.mul_sum]; symm
    let g : M.E × M.E → {I : Set α // M.Indep I} := fun p ↦
      if hp : p ∈ P then ⟨{p.1.1, p.2.1} ∪ J, hP_M p hp⟩ else ⟨∅, M.empty_indep⟩
    have hmaps : ∀ p ∈ P, g p ∈ S₂ := fun p hp ↦ by
      have hN : N.Indep {p.1.1, p.2.1} := hP_ind p hp
      rw [hNE, hJ.contract_indep_iff] at hN
      have hdiff : ({p.1.1, p.2.1} ∪ J) \ J = {p.1.1, p.2.1} :=
        Set.union_sdiff_cancel_right (Set.disjoint_iff_inter_eq_empty.mp hN.1).le
      have hp12 : p.1.1 ≠ p.2.1 :=
        fun hEq ↦ (Finset.mem_filter.mp hp).2 (by rw [hEq])
      rw [hS₂]
      simp only [g, dite_eq_left_of_eq_true (eq_true hp), Set.subset_union_right, hdiff,
        Set.ncard_pair hp12, and_self]
    rw [← Finset.sum_fiberwise_of_maps_to (t := S₂) (g := g) hmaps]
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    obtain ⟨hJI, hcard2⟩ := (hS₂ I).mp hI
    obtain ⟨u, v, huv, hdiff_eq⟩ := Set.ncard_eq_two.mp hcard2
    have huE : u ∈ M.E := I.2.subset_ground (hdiff_eq ▸ Set.mem_insert u {v}).1
    have hvE : v ∈ M.E :=
      I.2.subset_ground (hdiff_eq ▸ Set.mem_insert_of_mem u (mem_singleton v)).1
    let a : M.E := ⟨u, huE⟩
    let b : M.E := ⟨v, hvE⟩
    have hab : a ≠ b := fun hEq ↦ huv (congrArg Subtype.val hEq)
    have hNI : N.Indep {u, v} := by
      rw [hNE, ← hdiff_eq]; exact I.2.diff_indep_contract_of_subset hJI
    have hNl := (pair_indep_iff_ofClosure_ne N huv).mp hNI
    have hNl' := (pair_indep_iff_ofClosure_ne N huv.symm).mp (Set.pair_comm u v ▸ hNI)
    have hfib : P.filter (fun p ↦ g p = I) = {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      refine ⟨fun ⟨hxyP, hEq⟩ ↦ ?_, fun h ↦ ?_⟩
      · have hg_eq : g (x, y) = ⟨{x.1, y.1} ∪ J, hP_M (x, y) hxyP⟩ :=
          dite_eq_left_of_eq_true (eq_true hxyP)
        rw [hg_eq, Subtype.ext_iff] at hEq
        have hNxy := hP_ind (x, y) hxyP
        rw [hNE, hJ.contract_indep_iff] at hNxy
        have hdiff_xy : ({x.1, y.1} : Set α) = I.1 \ J := by
          rw [← hEq, Set.union_sdiff_cancel_right (Set.disjoint_iff_inter_eq_empty.mp hNxy.1).le]
        rw [hdiff_eq] at hdiff_xy
        have hx : x.1 = u ∨ x.1 = v := by simpa using hdiff_xy.subset (Set.mem_insert x.1 _)
        have hy : y.1 = u ∨ y.1 = v := by
          simpa using hdiff_xy.subset (Set.mem_insert_of_mem x.1 (Set.mem_singleton y.1))
        have hne_xy : x.1 ≠ y.1 := fun h0 ↦ (Finset.mem_filter.mp hxyP).2 (by rw [h0])
        rcases hx with hxu | hxv <;> rcases hy with hyu | hyv
        · exact absurd (hxu.trans hyu.symm) hne_xy
        · exact Or.inl ⟨Subtype.ext hxu, Subtype.ext hyv⟩
        · exact Or.inr ⟨Subtype.ext hxv, Subtype.ext hyu⟩
        · exact absurd (hxv.trans hyv.symm) hne_xy
      · have hIeq : ({u, v} ∪ J : Set α) = I.1 := by
          rw [← hdiff_eq, Set.sdiff_union_of_subset hJI]
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hp : (a, b) ∈ P := Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨(hE₀ a).mpr hNl.1, (hE₀ b).mpr hNl.2.1⟩, hNl.2.2⟩
          exact ⟨hp, (dite_eq_left_of_eq_true (eq_true hp)).trans (Subtype.ext hIeq)⟩
        · have hp : (b, a) ∈ P := Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨(hE₀ b).mpr hNl'.1, (hE₀ a).mpr hNl'.2.1⟩, hNl'.2.2⟩
          exact ⟨hp, (dite_eq_left_of_eq_true (eq_true hp)).trans
            (Subtype.ext ((congrArg (· ∪ J) (Set.pair_comm v u)).trans hIeq))⟩
    have hfinset_eq : ((I.2.finite.sdiff (t := J)).preimage
        Subtype.coe_injective.injOn).toFinset = ({a, b} : Finset M.E) := by
      ext e; simp only [Set.Finite.mem_toFinset, Set.mem_preimage, hdiff_eq,
        Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro (h | h) <;> [exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)],
        by rintro (rfl | rfl) <;> [exact Or.inl rfl; exact Or.inr rfl]⟩
    rw [hfib, Finset.sum_pair (fun h ↦ hab (Prod.mk.inj h).1), hfinset_eq,
      Finset.prod_pair hab]; ring
  have hprod_sq : ∀ T : Finset M.E, (∑ e ∈ T, w e) ^ 2 = ∑ p ∈ T ×ˢ T, w p.1 * w p.2 := fun T ↦ by
    rw [_root_.sq, Finset.sum_mul_sum, Finset.sum_product]
  have hdiag : ∑ p ∈ (E₀ ×ˢ E₀).filter
        (fun p ↦ Flat.ofClosure N {p.1.1} = Flat.ofClosure N {p.2.1}), w p.1 * w p.2 =
      ∑ A ∈ E₀.image (fun e ↦ Flat.ofClosure N {e.1}),
        (∑ e ∈ E₀.filter (fun e ↦ Flat.ofClosure N {e.1} = A), w e) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := E₀.image (fun e ↦ Flat.ofClosure N {e.1}))
      (g := fun p : M.E × M.E ↦ Flat.ofClosure N {p.1.1})
      (fun p hp ↦ Finset.mem_image_of_mem _ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [hprod_sq]; congr 1; ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨fun ⟨⟨⟨hx, hy⟩, hxy⟩, hA⟩ ↦ ⟨⟨hx, hA⟩, ⟨hy, hxy.symm.trans hA⟩⟩,
      fun ⟨⟨hx, hxA⟩, ⟨hy, hyA⟩⟩ ↦ ⟨⟨⟨hx, hy⟩, hxA.trans hyA.symm⟩, hxA⟩⟩
  have hpart := Finset.sum_filter_add_sum_filter_not (E₀ ×ˢ E₀)
    (fun p : M.E × M.E ↦ Flat.ofClosure N {p.1.1} = Flat.ofClosure N {p.2.1})
    (fun p ↦ w p.1 * w p.2)
  rw [hlhs, hprod_sq E₀, ← hdiag, ← hpart]; dsimp only [P]; ring

private lemma two_mul_eval_iterPDeriv_indepGenPoly {K : Type*} [CommRing K] {α : Type*}
    (M : Matroid α) [M.Finite]
    {β : Option M.E →₀ ℕ}
    (hβ_deg : (β.sum fun _ k ↦ k) + 2 = M.E.ncard)
    (hβ_le : ∀ e : M.E, β (some e) ≤ 1)
    (hJ : M.Indep (Subtype.val '' {e : M.E | β (some e) = 1}))
    (E₀ : Finset M.E)
    (hE₀ : ∀ e : M.E, e ∈ E₀ ↔ (M ／ (Subtype.val '' {e : M.E | β (some e) = 1})).IsNonloop e.1)
    [DecidableEq (M ／ (Subtype.val '' {e : M.E | β (some e) = 1})).Flat]
    (x : Option M.E → K) :
    let J : Set α := Subtype.val '' {e : M.E | β (some e) = 1}
    let m : ℕ := M.E.ncard - J.ncard
    2 * eval x (iterPDeriv β (M.indepGenPoly K)) =
      ((m - 2).factorial : K) *
        ((m : K) * ((m : K) - 1) * (x none) ^ 2 +
          2 * ((m : K) - 1) * x none * (∑ e ∈ E₀, x (some e)) +
          (∑ e ∈ E₀, x (some e)) ^ 2 -
          ∑ A ∈ E₀.image (fun e ↦ Flat.ofClosure (M ／ J) {e.1}),
            (∑ e ∈ E₀.filter (fun e ↦ Flat.ofClosure (M ／ J) {e.1} = A), x (some e)) ^ 2) := by
  classical
  have _ : _root_.Finite M.E := M.ground_finite.to_subtype
  let _ : Fintype M.E := Fintype.ofFinite M.E
  have := finite_subtype_indep M
  let _ := Fintype.ofFinite {I : Set α // M.Indep I}
  let Jsub : Set M.E := {e : M.E | β (some e) = 1}
  let J : Set α := Subtype.val '' Jsub
  let m : ℕ := M.E.ncard - J.ncard
  let N : Matroid α := M ／ J
  have hβ_sum : (β.sum fun _ k ↦ k) = β none + ∑ e : M.E, β (some e) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_option]
  have hJ_card : ∑ e : M.E, β (some e) = J.ncard := by
    rw [ncard_image_of_injective _ Subtype.coe_injective,
      ncard_eq_toFinset_card _ (Set.toFinite Jsub)]
    trans ∑ e : M.E, if e ∈ (Set.toFinite Jsub).toFinset then 1 else 0
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp only [Set.Finite.mem_toFinset]; change _ = if β (some e) = 1 then 1 else 0
      have := hβ_le e; split_ifs <;> omega
    · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
  have hm2 : 2 ≤ m := by
    have : J.ncard ≤ M.E.ncard := ncard_le_ncard hJ.subset_ground M.ground_finite
    omega
  obtain ⟨r, hr_eq⟩ : ∃ r : ℕ, m = r + 2 := ⟨m - 2, by omega⟩
  have hβ_none : β none = r := by
    have : J.ncard ≤ M.E.ncard := ncard_le_ncard hJ.subset_ground M.ground_finite
    omega
  have hterm : ∀ I : {I : Set α // M.Indep I},
      eval x (iterPDeriv β (monomial (indepExp M I.1 I.2.finite) (1 : K))) =
        if J ⊆ I.1 then
          ((m - (I.1 \ J).ncard).descFactorial r : K) *
            (x none) ^ (m - (I.1 \ J).ncard - r) *
            ∏ e ∈ ((I.2.finite.sdiff (t := J)).preimage Subtype.coe_injective.injOn).toFinset,
              x (some e)
        else 0 := fun I ↦ by
    rw [iterPDeriv_monomial, one_mul, eval_monomial]
    by_cases hJI : J ⊆ I.1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hJI h]
      have hcard_I : I.1.ncard = J.ncard + (I.1 \ J).ncard := by
        rw [← Set.ncard_union_eq disjoint_sdiff_right hJ.finite (I.2.finite.sdiff (t := J)),
          Set.union_comm, Set.sdiff_union_of_subset hJI]
      have hcard_le : I.1.ncard ≤ M.E.ncard := ncard_le_ncard I.2.subset_ground M.ground_finite
      have hnone_exp : indepExp M I.1 I.2.finite none = m - (I.1 \ J).ncard := by
        rw [indepExp_none]; omega
      have hprod_β : (β.prod fun v k ↦ ((indepExp M I.1 I.2.finite v).descFactorial k : K)) =
          ((m - (I.1 \ J).ncard).descFactorial r : K) := by
        rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ by simp),
          Fintype.prod_option, hnone_exp, hβ_none]
        have hprod1 : ∏ e : M.E, ((indepExp M I.1 I.2.finite (some e)).descFactorial
            (β (some e)) : K) = 1 := Finset.prod_eq_one fun e _ ↦ by
          have := hβ_le e
          rcases eq_or_ne (β (some e)) 1 with he1 | he0
          · have heI : e.1 ∈ I.1 := hJI ⟨e, he1, rfl⟩
            rw [indepExp_some_of_mem M I.2.finite heI, he1]; simp
          · have h0 : β (some e) = 0 := by omega
            simp [h0]
        rw [hprod1, mul_one]
      have hprod_x : ((indepExp M I.1 I.2.finite - β).prod fun v k ↦ x v ^ k) =
          (x none) ^ (m - (I.1 \ J).ncard - r) *
            ∏ e ∈ ((I.2.finite.sdiff (t := J)).preimage Subtype.coe_injective.injOn).toFinset,
              x (some e) := by
        rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ by simp),
          Fintype.prod_option, Finsupp.tsub_apply, hnone_exp, hβ_none]
        congr 1
        let S : Finset M.E := ((I.2.finite.sdiff (t := J)).preimage
          (f := (Subtype.val : M.E → α)) Subtype.coe_injective.injOn).toFinset
        have hS_iff : ∀ e : M.E, e ∈ S ↔ e.1 ∈ I.1 ∧ e.1 ∉ J := fun e ↦ by
          simp [S]
        trans ∏ e : M.E, (if e ∈ S then x (some e) else 1)
        · refine Finset.prod_congr rfl fun e _ ↦ ?_
          rw [Finsupp.tsub_apply]
          by_cases heS : e ∈ S
          · obtain ⟨heI, heJ⟩ := (hS_iff e).mp heS
            have hbe0 : β (some e) = 0 := by
              by_contra hnz; have := hβ_le e
              exact heJ ⟨e, by change β (some e) = 1; omega, rfl⟩
            rw [indepExp_some_of_mem M I.2.finite heI, hbe0]; simp [heS]
          · have hnot : ¬ (e.1 ∈ I.1 ∧ e.1 ∉ J) := fun h ↦ heS ((hS_iff e).mpr h)
            by_cases heI : e.1 ∈ I.1
            · have heJ : e.1 ∈ J := by tauto
              obtain ⟨e', he', hEq⟩ := heJ
              have : e' = e := Subtype.ext hEq
              subst this
              rw [indepExp_some_of_mem M I.2.finite heI, show β (some e') = 1 from he']
              simp [heS]
            · rw [indepExp_some_of_notMem M I.2.finite heI]; simp [heS]
        · rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
            Finset.univ_inter]
      rw [hprod_β, hprod_x, mul_assoc]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hJI]
      have hex : ∃ a ∈ J, a ∉ I.1 := Set.not_subset.mp hJI
      obtain ⟨a, ⟨e, heJ, rfl⟩, heI⟩ := hex
      have hzero : (β.prod fun v k ↦ ((indepExp M I.1 I.2.finite v).descFactorial k : K)) = 0 := by
        refine Finset.prod_eq_zero (i := some e)
          (Finsupp.mem_support_iff.mpr (by
            change β (some e) ≠ 0; rw [show β (some e) = 1 from heJ]; exact one_ne_zero)) ?_
        change ((indepExp M I.1 I.2.finite (some e)).descFactorial (β (some e)) : K) = 0
        rw [indepExp_some_of_notMem M I.2.finite heI,
          show β (some e) = 1 from heJ, Nat.descFactorial_succ, Nat.zero_sub, Nat.zero_mul,
          Nat.cast_zero]
      rw [hzero, zero_mul]
  have hsplit : ∀ I : {I : Set α // M.Indep I},
      (if J ⊆ I.1 then
        ((m - (I.1 \ J).ncard).descFactorial r : K) *
          (x none) ^ (m - (I.1 \ J).ncard - r) *
          ∏ e ∈ ((I.2.finite.sdiff (t := J)).preimage Subtype.coe_injective.injOn).toFinset,
            x (some e)
      else 0) =
        (if J ⊆ I.1 ∧ (I.1 \ J).ncard = 0 then
          ((m.descFactorial r : K) * (x none) ^ 2) else 0) +
        (if J ⊆ I.1 ∧ (I.1 \ J).ncard = 1 then
          (((m - 1).descFactorial r : K) * x none *
            ∏ e ∈ ((I.2.finite.sdiff (t := J)).preimage Subtype.coe_injective.injOn).toFinset,
              x (some e))
          else 0) +
        (if J ⊆ I.1 ∧ (I.1 \ J).ncard = 2 then
          ((r.descFactorial r : K) *
            ∏ e ∈ ((I.2.finite.sdiff (t := J)).preimage Subtype.coe_injective.injOn).toFinset,
              x (some e))
          else 0) := fun I ↦ by
    by_cases hJI : J ⊆ I.1
    · have hcard_I : I.1.ncard = J.ncard + (I.1 \ J).ncard := by
        rw [← Set.ncard_union_eq disjoint_sdiff_right hJ.finite (I.2.finite.sdiff (t := J)),
          Set.union_comm, Set.sdiff_union_of_subset hJI]
      have hcard_le : I.1.ncard ≤ M.E.ncard := ncard_le_ncard I.2.subset_ground M.ground_finite
      have hdiff_le : (I.1 \ J).ncard ≤ m := by omega
      rcases lt_or_ge 2 (I.1 \ J).ncard with hgt | hle
      · have hlt_m : m - (I.1 \ J).ncard < r := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hJI h,
          ite_eq_right_iff.mpr fun h ↦ absurd h.2 (by omega),
          ite_eq_right_iff.mpr fun h ↦ absurd h.2 (by omega),
          ite_eq_right_iff.mpr fun h ↦ absurd h.2 (by omega),
          Nat.descFactorial_eq_zero_iff_lt.mpr hlt_m, Nat.cast_zero, zero_mul, zero_mul,
          add_zero, add_zero]
      · have h0 : (I.1 \ J).ncard = 0 ∨ (I.1 \ J).ncard = 1 ∨ (I.1 \ J).ncard = 2 := by omega
        rcases h0 with hc | hc | hc
        · have hIJ : I.1 \ J = ∅ := (Set.ncard_eq_zero (I.2.finite.sdiff (t := J))).mp hc
          have hfilter : Finset.univ.filter (fun e : M.E ↦ e.1 ∈ I.1 ∧ e.1 ∉ J) = ∅ := by
            ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            intro h
            exact Set.notMem_empty e.1 (hIJ ▸ h)
          simp [hJI, hc, hr_eq, hfilter]
        · simp [hJI, hc, hr_eq]
        · simp [hJI, hc, hr_eq]
    · simp [hJI]
  rw [indepGenPoly_def, finsum_eq_sum_of_fintype, map_sum, map_sum]
  simp_rw [fun I : {I : Set α // M.Indep I} ↦ indepTerm_eq_monomial (R := K) M I.2,
    hterm, hsplit, Finset.sum_add_distrib]
  have hsum0 : ∑ I : {I : Set α // M.Indep I},
      (if J ⊆ I.1 ∧ (I.1 \ J).ncard = 0 then (m.descFactorial r : K) * (x none) ^ 2 else 0) =
      (m.descFactorial r : K) * (x none) ^ 2 := by
    rw [Finset.sum_eq_single ⟨J, hJ⟩]
    · simp
    · intro I _ hne; rw [ite_eq_right_iff]; rintro ⟨hJI, h0⟩
      have hdiff0 : I.1 \ J = ∅ :=
        (Set.ncard_eq_zero (I.2.finite.sdiff (t := J))).mp h0
      exact absurd (Subtype.ext ((Set.sdiff_eq_empty.mp hdiff0).antisymm hJI)) hne
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hsum1 : ∑ I : {I : Set α // M.Indep I},
      (if J ⊆ I.1 ∧ (I.1 \ J).ncard = 1 then
        ((m - 1).descFactorial r : K) * x none *
          ∏ e ∈ ((I.2.finite.sdiff (t := J)).preimage Subtype.coe_injective.injOn).toFinset,
            x (some e)
      else 0) =
      ((m - 1).descFactorial r : K) * x none * ∑ e ∈ E₀, x (some e) := by
    rw [← Finset.sum_filter_of_ne (p := fun I : {I : Set α // M.Indep I} ↦
      J ⊆ I.1 ∧ (I.1 \ J).ncard = 1)
      (fun _ _ h ↦ by_contra fun hnot ↦ h (ite_eq_right_iff.mpr fun hc ↦ absurd hc hnot))]
    have hsum1_eq : ∑ I ∈ Finset.univ.filter (fun I : {I : Set α // M.Indep I} ↦
        J ⊆ I.1 ∧ (I.1 \ J).ncard = 1),
        (if J ⊆ I.1 ∧ (I.1 \ J).ncard = 1 then
          ((m - 1).descFactorial r : K) * x none *
            ∏ e ∈ ((I.2.finite.sdiff (t := J)).preimage Subtype.coe_injective.injOn).toFinset,
              x (some e)
        else 0) =
      ∑ I ∈ Finset.univ.filter (fun I : {I : Set α // M.Indep I} ↦
        J ⊆ I.1 ∧ (I.1 \ J).ncard = 1),
        ((m - 1).descFactorial r : K) * x none *
          ∏ e ∈ ((I.2.finite.sdiff (t := J)).preimage Subtype.coe_injective.injOn).toFinset,
            x (some e) :=
      Finset.sum_congr rfl fun I hI ↦
        ite_eq_left_iff.mpr fun hnot ↦ absurd (Finset.mem_filter.mp hI).2 hnot
    rw [hsum1_eq, Finset.mul_sum]; symm
    refine Finset.sum_bij (fun e he ↦ (⟨insert e.1 J, by
      have hN := ((hE₀ e).mp he).indep
      rw [hJ.contract_indep_iff, Set.singleton_union] at hN; exact hN.2⟩ :
      {I : Set α // M.Indep I})) ?_ ?_ ?_ ?_
    · intro e he
      have heN : N.IsNonloop e.1 := (hE₀ e).mp he
      have heJ : e.1 ∉ J := (heN.mem_ground).2
      have hins : insert e.1 J \ J = {e.1} := by ext a; simp [heJ]
      simp [Set.subset_insert, hins]
    · intro e₁ he₁ e₂ he₂ hEq
      have he1J : e₁.1 ∉ J := ((hE₀ e₁).mp he₁ |>.mem_ground).2
      have he2J : e₂.1 ∉ J := ((hE₀ e₂).mp he₂ |>.mem_ground).2
      have hdiff := congrArg (fun S : {I : Set α // M.Indep I} ↦ S.1 \ J) hEq
      dsimp only at hdiff
      rw [show insert e₁.1 J \ J = {e₁.1} by ext a; simp [he1J],
        show insert e₂.1 J \ J = {e₂.1} by ext a; simp [he2J]] at hdiff
      exact Subtype.ext (Set.singleton_eq_singleton_iff.mp hdiff)
    · intro I hI
      obtain ⟨hJI, h1⟩ := (Finset.mem_filter.mp hI).2
      obtain ⟨u, hdiff_eq⟩ := Set.ncard_eq_one.mp h1
      have hu_mem : u ∈ I.1 \ J := hdiff_eq ▸ Set.mem_singleton u
      have huE : u ∈ M.E := I.2.subset_ground hu_mem.1
      have huN : N.IsNonloop u := by
        rw [indep_singleton.symm, ← hdiff_eq]
        exact I.2.diff_indep_contract_of_subset hJI
      refine ⟨⟨u, huE⟩, (hE₀ ⟨u, huE⟩).mpr huN, Subtype.ext ?_⟩
      change insert u J = I.1
      rw [← Set.singleton_union, ← hdiff_eq, Set.sdiff_union_of_subset hJI]
    · intro e he
      have heN : N.IsNonloop e.1 := (hE₀ e).mp he
      have heJ : e.1 ∉ J := (heN.mem_ground).2
      have hins : insert e.1 J \ J = {e.1} := by ext a; simp [heJ]
      have hInd : M.Indep (insert e.1 J) := by
        have hN := heN.indep
        rw [hJ.contract_indep_iff, Set.singleton_union] at hN; exact hN.2
      have hS : ((hInd.finite.sdiff (t := J)).preimage
          Subtype.coe_injective.injOn).toFinset = {e} := by
        ext a; simp only [Set.Finite.mem_toFinset, Set.mem_preimage, hins,
          Set.mem_singleton_iff, Finset.mem_singleton]
        exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
      rw [hS, Finset.prod_singleton]
  let S₂ := Finset.univ.filter (fun I : {I : Set α // M.Indep I} ↦ J ⊆ I.1 ∧ (I.1 \ J).ncard = 2)
  have hS₂ : ∀ I : {I : Set α // M.Indep I}, I ∈ S₂ ↔ J ⊆ I.1 ∧ (I.1 \ J).ncard = 2 := fun I ↦ by
    simp [S₂]
  have hsum2 : ∑ I : {I : Set α // M.Indep I},
      (if J ⊆ I.1 ∧ (I.1 \ J).ncard = 2 then
        (r.descFactorial r : K) *
          ∏ e ∈ ((I.2.finite.sdiff (t := J)).preimage Subtype.coe_injective.injOn).toFinset,
            x (some e)
      else 0) =
      (r.descFactorial r : K) * ∑ I ∈ S₂,
        ∏ e ∈ ((I.2.finite.sdiff (t := J)).preimage Subtype.coe_injective.injOn).toFinset,
          x (some e) := by
    rw [← Finset.sum_filter_of_ne (p := fun I : {I : Set α // M.Indep I} ↦
      J ⊆ I.1 ∧ (I.1 \ J).ncard = 2)
      (fun _ _ h ↦ by_contra fun hnot ↦ h (ite_eq_right_iff.mpr fun hc ↦ absurd hc hnot)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    exact ite_eq_left_iff.mpr fun hnot ↦ absurd (Finset.mem_filter.mp hI).2 hnot
  rw [hsum0, hsum1, hsum2, mul_add, mul_add, mul_left_comm (2 : K) (r.descFactorial r : K)]
  rw [two_mul_eval_pairs N J E₀ S₂ (fun e ↦ x (some e)) hE₀ hS₂ hJ rfl]
  have hf0 : (2 : K) * (m.descFactorial r : K) =
      (r.factorial : K) * ((m : K) * ((m : K) - 1)) := by
    rw [hr_eq, ← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, two_mul_descFactorial_add_two r]
    push_cast; ring
  have hf1 : ((m - 1).descFactorial r : K) = (r.factorial : K) * ((m : K) - 1) := by
    rw [hr_eq, show r + 2 - 1 = r + 1 by omega, descFactorial_succ_self r]
    push_cast; ring
  have hf2 : (r.descFactorial r : K) = (r.factorial : K) := by
    rw [Nat.descFactorial_self]
  dsimp only [N, J, Jsub, m]
  rw [← mul_assoc (2 : K) (m.descFactorial r : K), hf0, mul_assoc (2 : K),
    mul_left_comm (2 : K) (((m - 1).descFactorial r : K) * x none), hf1, hf2,
    show r = m - 2 by omega]
  ring

/-- **Brändén–Huh Theorem for Homogenized Independent-Set Polynomials**: for every finite matroid
`M` and linearly ordered field `K`, `M.indepGenPoly K` is Lorentzian of degree `M.E.ncard`. -/
theorem isLorentzian_indepGenPoly {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {α : Type*} (M : Matroid α) [Fintype M.E] :
    (M.indepGenPoly K).IsLorentzian M.E.ncard := by
  classical
  have _ : M.Finite := ⟨Set.toFinite M.E⟩
  have := finite_subtype_indep M
  let _ := Fintype.ofFinite {I : Set α // M.Indep I}
  refine ⟨⟨isHomogeneous_indepGenPoly M, coeff_indepGenPoly_nonneg M, fun β hβ ↦ ?_⟩,
    isMConvex_support_indepGenPoly M⟩
  have hhom2 : (iterPDeriv β (M.indepGenPoly K)).IsHomogeneous 2 := by
    have hh := (isHomogeneous_indepGenPoly (R := K) M).iterPDeriv β
    rwa [show M.E.ncard - (β.sum fun _ k ↦ k) = 2 by omega] at hh
  by_cases hle : ∀ e : M.E, β (some e) ≤ 1
  · let J : Set α := Subtype.val '' {e : M.E | β (some e) = 1}
    by_cases hJ : M.Indep J
    · let N : Matroid α := M ／ J
      let m : ℕ := M.E.ncard - J.ncard
      let E₀ : Finset M.E := Finset.univ.filter (fun e ↦ N.IsNonloop e.1)
      have hE₀ : ∀ e : M.E, e ∈ E₀ ↔ N.IsNonloop e.1 := fun e ↦ by
        simp [E₀]
      have hm_pos : (0 : K) < m := by
        have hJ_le : J.ncard ≤ M.E.ncard := ncard_le_ncard hJ.subset_ground M.ground_finite
        have hβ_sum : (β.sum fun _ k ↦ k) = β none + ∑ e : M.E, β (some e) := by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_option]
        have hJ_card : ∑ e : M.E, β (some e) = J.ncard := by
          rw [ncard_image_of_injective _ Subtype.coe_injective,
            ncard_eq_toFinset_card _ (Set.toFinite {e : M.E | β (some e) = 1})]
          trans ∑ e : M.E,
              if e ∈ (Set.toFinite {e : M.E | β (some e) = 1}).toFinset then 1 else 0
          · refine Finset.sum_congr rfl fun e _ ↦ ?_
            simp only [Set.Finite.mem_toFinset]; change _ = if β (some e) = 1 then 1 else 0
            have := hle e; split_ifs <;> omega
          · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
        have : 2 ≤ m := by omega
        exact_mod_cast (by omega : 0 < m)
      rw [Matrix.hasLorentzianSignature_iff, ← QuadraticForm.hasLorentzianBound_iff,
        QuadraticForm.hasLorentzianBound_iff_exists_ker]
      let φ : (Option M.E → K) →ₗ[K] K :=
        { toFun := fun x ↦ (m : K) * x none + ∑ e ∈ E₀, x (some e)
          map_add' := fun x y ↦ by
            simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
          map_smul' := fun c x ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            rw [← Finset.mul_sum]; ring }
      refine ⟨φ, fun x hx ↦ ?_⟩
      have hker : ∑ e ∈ E₀, x (some e) = -((m : K) * x none) := by
        have h0 : (m : K) * x none + ∑ e ∈ E₀, x (some e) = 0 := hx
        linarith
      rw [scalarHessian_toQuadraticForm'_eq_two_mul_eval hhom2 x,
        two_mul_eval_iterPDeriv_indepGenPoly M hβ hle hJ E₀ hE₀ x, hker]
      let Cfin := E₀.image (fun e ↦ Flat.ofClosure N {e.1})
      let sA : N.Flat → K := fun A ↦
        ∑ e ∈ E₀.filter (fun e ↦ Flat.ofClosure N {e.1} = A), x (some e)
      have hpoly_simp :
          (m : K) * ((m : K) - 1) * (x none) ^ 2 +
              2 * ((m : K) - 1) * x none * -((m : K) * x none) +
              (-((m : K) * x none)) ^ 2 - ∑ A ∈ Cfin, sA A ^ 2 =
            (m : K) * (x none) ^ 2 - ∑ A ∈ Cfin, sA A ^ 2 := by ring
      rw [hpoly_simp]
      refine mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) ?_
      have hC_card : Cfin.card ≤ m := by
        have h1 : Cfin.card ≤ E₀.card := Finset.card_image_le
        have h2 : E₀.card ≤ (Finset.univ.filter (fun e : M.E ↦ e.1 ∉ J)).card := by
          refine Finset.card_le_card fun e he ↦ ?_
          rw [Finset.mem_filter] at he ⊢
          exact ⟨Finset.mem_univ _, (he.2.mem_ground).2⟩
        have h3 : (Finset.univ.filter (fun e : M.E ↦ e.1 ∉ J)).card = m := by
          rw [← ncard_coe_finset, show ((Finset.univ.filter (fun e : M.E ↦ e.1 ∉ J) :
              Finset M.E) : Set M.E) = {e : M.E | e.1 ∉ J} by ext; simp]
          have himg : Subtype.val '' {e : M.E | e.1 ∉ J} = M.E \ J := by
            ext a; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_sdiff]
            exact ⟨by rintro ⟨e, he, rfl⟩; exact ⟨e.2, he⟩,
              fun ⟨haE, haJ⟩ ↦ ⟨⟨a, haE⟩, haJ, rfl⟩⟩
          have hsub := Set.ncard_sdiff_add_ncard_of_subset hJ.subset_ground M.ground_finite
          rw [← ncard_image_of_injective _ Subtype.coe_injective, himg]
          dsimp only [m]; omega
        omega
      by_cases hCne : Cfin.Nonempty
      · have hsum_sA : ∑ A ∈ Cfin, sA A = -((m : K) * x none) := by
          dsimp only [sA, Cfin]
          rw [Finset.sum_fiberwise_of_maps_to (t := E₀.image (fun e ↦ Flat.ofClosure N {e.1}))
            (g := fun e ↦ Flat.ofClosure N {e.1}) (fun _ he ↦ Finset.mem_image_of_mem _ he)
            (fun e ↦ x (some e)), hker]
        have hcs := sq_sum_le_card_mul_sum_sq (s := Cfin) (f := sA)
        rw [hsum_sA, neg_sq, mul_pow] at hcs
        have hle_m : (Cfin.card : K) * ∑ A ∈ Cfin, sA A ^ 2 ≤ (m : K) * ∑ A ∈ Cfin, sA A ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hC_card)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have hle_sum : (m : K) * ((m : K) * (x none) ^ 2) ≤ (m : K) * ∑ A ∈ Cfin, sA A ^ 2 := by
          calc (m : K) * ((m : K) * (x none) ^ 2)
              = (m : K) ^ 2 * (x none) ^ 2 := by ring
            _ ≤ (Cfin.card : K) * ∑ A ∈ Cfin, sA A ^ 2 := by simpa [nsmul_eq_mul] using hcs
            _ ≤ (m : K) * ∑ A ∈ Cfin, sA A ^ 2 := hle_m
        exact sub_nonpos.mpr (le_of_mul_le_mul_left hle_sum hm_pos)
      · rw [Finset.not_nonempty_iff_eq_empty] at hCne
        have hE0 : E₀ = ∅ := by
          by_contra hne
          obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          have hmem : Flat.ofClosure N {e.1} ∈ Cfin := Finset.mem_image_of_mem _ he
          rw [hCne] at hmem; exact Finset.notMem_empty _ hmem
        rw [hE0, Finset.sum_empty] at hker
        have hx0 : x none = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hker.symm)).resolve_left hm_pos.ne'
        rw [hCne, Finset.sum_empty, hx0]; simp
    · have h0 : iterPDeriv β (M.indepGenPoly K) = 0 := by
        rw [indepGenPoly_def, finsum_eq_sum_of_fintype, map_sum]
        refine Finset.sum_eq_zero fun I _ ↦ ?_
        rw [indepTerm_eq_monomial M I.2, iterPDeriv_monomial, one_mul]
        have hnot : ¬ J ⊆ I.1 := fun hsub ↦ hJ (I.2.subset hsub)
        obtain ⟨_, ⟨e, heJ, rfl⟩, heI⟩ := Set.not_subset.mp hnot
        have hprod0 : (β.prod fun v k ↦ ((indepExp M I.1 I.2.finite v).descFactorial k : K)) =
            0 := by
          refine Finset.prod_eq_zero (i := some e)
            (Finsupp.mem_support_iff.mpr (by
              change β (some e) ≠ 0; rw [show β (some e) = 1 from heJ]; exact one_ne_zero)) ?_
          change ((indepExp M I.1 I.2.finite (some e)).descFactorial (β (some e)) : K) = 0
          rw [indepExp_some_of_notMem M I.2.finite heI,
            show β (some e) = 1 from heJ, Nat.descFactorial_succ, Nat.zero_sub, Nat.zero_mul,
            Nat.cast_zero]
        rw [hprod0, monomial_zero]
      rw [h0]
      have hH0 : scalarHessian (0 : MvPolynomial (Option M.E) K) = 0 := by
        ext u v; simp [scalarHessian_apply]
      rw [hH0, Matrix.hasLorentzianSignature_iff]
      have := (QuadraticForm.forall_nonpos_iff_sigPos_eq_zero
        (0 : Matrix (Option M.E) (Option M.E) K).toQuadraticForm').mp fun x ↦ by
        simp [Matrix.toQuadraticForm'_apply]
      omega
  · push Not at hle
    obtain ⟨e, he2⟩ := hle
    have h0 : iterPDeriv β (M.indepGenPoly K) = 0 := by
      rw [indepGenPoly_def, finsum_eq_sum_of_fintype, map_sum]
      refine Finset.sum_eq_zero fun I _ ↦ ?_
      rw [indepTerm_eq_monomial M I.2, iterPDeriv_monomial, one_mul]
      have hprod0 : (β.prod fun v k ↦ ((indepExp M I.1 I.2.finite v).descFactorial k : K)) =
          0 := by
        refine Finset.prod_eq_zero (i := some e) (Finsupp.mem_support_iff.mpr (by omega)) ?_
        change ((indepExp M I.1 I.2.finite (some e)).descFactorial (β (some e)) : K) = 0
        have hlt : indepExp M I.1 I.2.finite (some e) < β (some e) :=
          lt_of_le_of_lt (indepExp_some_le_one M I.2.finite e) he2
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero]
      rw [hprod0, monomial_zero]
    rw [h0]
    have hH0 : scalarHessian (0 : MvPolynomial (Option M.E) K) = 0 := by
      ext u v; simp [scalarHessian_apply]
    rw [hH0, Matrix.hasLorentzianSignature_iff]
    have := (QuadraticForm.forall_nonpos_iff_sigPos_eq_zero
      (0 : Matrix (Option M.E) (Option M.E) K).toQuadraticForm').mp fun x ↦ by
      simp [Matrix.toQuadraticForm'_apply]
    omega

end IndepLorentzian

/-! ### 3. Mason's Ultra-Log-Concavity Theorem and Corollaries -/

section MasonULC

variable {α : Type*}

/-- Specializing all ground variables `some e ↦ 0` and the homogenizing variable `none ↦ 1`
maps `M.indepGenPoly R` to `bivarHomogenize M.E.ncard (fun i ↦ (M.indepCount i.1 : R))`. -/
theorem rename_indepGenPoly_eq_bivarHomogenize (R : Type*) [CommSemiring R]
    (M : Matroid α) [M.Finite] :
    MvPolynomial.rename (fun x : Option M.E ↦ match x with | none => (1 : Fin 2) | some _ => 0)
        (M.indepGenPoly R) =
      bivarHomogenize M.E.ncard (fun i : Fin (M.E.ncard + 1) ↦ (M.indepCount i.1 : R)) := by
  classical
  have hfinI := finite_set_indep M
  have := finite_subtype_indep M
  let _ := Fintype.ofFinite {I : Set α // M.Indep I}
  let π : Option M.E → Fin 2 := fun x ↦ match x with | none => 1 | some _ => 0
  rw [indepGenPoly_def, finsum_eq_sum_of_fintype, map_sum, bivarHomogenize_def]
  have hterm : ∀ I : {I : Set α // M.Indep I},
      MvPolynomial.rename π ((X none : MvPolynomial (Option M.E) R) ^ (M.E.ncard - I.1.ncard) *
        ∏ᶠ e ∈ (Subtype.val ⁻¹' I.1 : Set M.E), (X (some e) : MvPolynomial (Option M.E) R)) =
      (X 0 : MvPolynomial (Fin 2) R) ^ I.1.ncard * (X 1) ^ (M.E.ncard - I.1.ncard) := fun I ↦ by
    have hpre : (Subtype.val ⁻¹' I.1 : Set M.E).Finite :=
      I.2.finite.preimage Subtype.coe_injective.injOn
    have hcard_pre : hpre.toFinset.card = I.1.ncard := by
      rw [← ncard_eq_toFinset_card _ hpre, ← ncard_image_of_injective _ Subtype.coe_injective,
        coe_image_preimage_eq I.2.subset_ground]
    rw [map_mul, map_pow, rename_X, finprod_mem_eq_finite_toFinset_prod _ hpre, map_prod]
    simp_rw [rename_X]
    change (X 1 : MvPolynomial (Fin 2) R) ^ (M.E.ncard - I.1.ncard) *
        (∏ _ ∈ hpre.toFinset, (X 0 : MvPolynomial (Fin 2) R)) = _
    rw [Finset.prod_const, hcard_pre, mul_comm]
  rw [Finset.sum_congr rfl fun I _ ↦ hterm I]
  let g : {I : Set α // M.Indep I} → Fin (M.E.ncard + 1) := fun I ↦
    ⟨I.1.ncard, Nat.lt_succ_of_le (ncard_le_ncard I.2.subset_ground M.ground_finite)⟩
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := g)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hterm_eq : ∀ I ∈ Finset.univ.filter (fun I : {I : Set α // M.Indep I} ↦ g I = k),
      (X 0 : MvPolynomial (Fin 2) R) ^ I.1.ncard * (X 1) ^ (M.E.ncard - I.1.ncard) =
        (X 0 : MvPolynomial (Fin 2) R) ^ k.1 * (X 1) ^ (M.E.ncard - k.1) := fun I hI ↦ by
    have hg : I.1.ncard = k.1 := congrArg Fin.val (Finset.mem_filter.mp hI).2
    rw [hg]
  rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul, C_eq_natCast, mul_assoc]
  congr 1
  have hfinK : {I : Set α | M.Indep I ∧ I.ncard = k.1}.Finite := hfinI.subset fun _ h ↦ h.1
  rw [indepCount_def, ncard_eq_toFinset_card _ hfinK]
  congr 1
  refine Finset.card_nbij (fun I ↦ I.1) (fun I hI ↦ ?_)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun J hJ ↦ ?_)
  · rw [Finset.mem_coe, Finset.mem_filter] at hI
    rw [Finset.mem_coe, hfinK.mem_toFinset]
    exact ⟨I.2, congrArg Fin.val hI.2⟩
  · rw [Finset.mem_coe, hfinK.mem_toFinset] at hJ
    refine ⟨⟨J, hJ.1⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩), rfl⟩
    exact Fin.ext hJ.2

/-- **Mason's Strongest Conjecture (Real Version)**: for every finite matroid `M`, the sequence
of independent-set counts `(I_0(M), …, I_{|E|}(M))` in `ℝ` is ultra-log-concave of order
`|E(M)|`. -/
theorem isUltraLogConcaveFin_indepCount_real (M : Matroid α) [M.Finite] :
    IsUltraLogConcaveFin (fun i : Fin (M.E.ncard + 1) ↦ (M.indepCount i.1 : ℝ)) := by
  have _ : _root_.Finite M.E := M.ground_finite.to_subtype
  let _ : Fintype M.E := Fintype.ofFinite M.E
  have hlor := (isLorentzian_indepGenPoly (K := ℝ) M).rename
    (fun x : Option M.E ↦ match x with | none => (1 : Fin 2) | some _ => 0)
  rw [rename_indepGenPoly_eq_bivarHomogenize ℝ M] at hlor
  exact (hasLorentzianQuadDerivs_bivarHomogenize_iff (fun _ ↦ Nat.cast_nonneg _)).mp
    hlor.hasLorentzianQuadDerivs

/-- **Mason's Strongest Conjecture (Ultra-Log-Concavity of Independent-Set Counts)**: for every
finite matroid `M` and every `k + 2 ≤ |E(M)|`,
$$\binom{|E|}{k+1}^2 I_k(M) I_{k+2}(M) \le \binom{|E|}{k}\binom{|E|}{k+2} I_{k+1}(M)^2.$$ -/
theorem isUltraLogConcaveFin_indepCount (M : Matroid α) [M.Finite] :
    IsUltraLogConcaveFin (fun i : Fin (M.E.ncard + 1) ↦ M.indepCount i.1) := by
  have hR := isUltraLogConcaveFin_indepCount_real M
  intro k hk
  have hRk := hR k hk
  dsimp only at hRk ⊢
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  exact hRk

/-- Independent-set counts vanish strictly above the matroid rank. -/
@[simp] theorem indepCount_eq_zero_of_rank_lt (M : Matroid α) [M.RankFinite] {k : ℕ}
    (hk : M.rank < k) : M.indepCount k = 0 := by
  rw [indepCount_def, show {I : Set α | M.Indep I ∧ I.ncard = k} = ∅ by
    ext I; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hI heq
    have hle : I.ncard ≤ M.rank := hI.rk_eq_ncard ▸ M.rk_le_rank I
    omega, Set.ncard_empty]

/-- For every finite matroid `M`, the ground-indexed independent-set count sequence
`(I_0(M), …, I_{|E|}(M))` has no internal zeros. -/
theorem hasNoInternalZerosFin_indepCount_ground (M : Matroid α) [M.Finite] :
    HasNoInternalZerosFin (fun i : Fin (M.E.ncard + 1) ↦ M.indepCount i.1) := by
  intro i j k hij hjk _ hkpos
  dsimp only at hkpos ⊢
  have hkr : k.1 ≤ M.rank := by
    by_contra hlt; push Not at hlt
    rw [indepCount_eq_zero_of_rank_lt M hlt] at hkpos
    exact lt_irrefl 0 hkpos
  exact indepCount_pos_of_le_rank ((Fin.le_iff_val_le_val.mp hjk).trans hkr)

/-- Log-concavity of the ground-indexed independent-set count sequence `(I_0(M), …, I_{|E|}(M))`. -/
theorem isLogConcaveFin_indepCount_ground (M : Matroid α) [M.Finite] :
    IsLogConcaveFin (fun i : Fin (M.E.ncard + 1) ↦ M.indepCount i.1) := by
  intro k hk
  have hR := (isUltraLogConcaveFin_indepCount_real M).isLogConcaveFin k hk
  dsimp only at hR ⊢
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  exact hR

/-- Unimodality of the ground-indexed independent-set count sequence `(I_0(M), …, I_{|E|}(M))`. -/
theorem isUnimodalFin_indepCount_ground (M : Matroid α) [M.Finite] :
    IsUnimodalFin (fun i : Fin (M.E.ncard + 1) ↦ M.indepCount i.1) := by
  let a : Fin (M.E.ncard + 1) → ℤ := fun i ↦ (M.indepCount i.1 : ℤ)
  have ha0 : ∀ i, 0 ≤ a i := fun _ ↦ Nat.cast_nonneg _
  have hnoz : HasNoInternalZerosFin a := by
    intro i j k hij hjk hi hk
    dsimp only [a] at hi hk ⊢
    exact_mod_cast hasNoInternalZerosFin_indepCount_ground M hij hjk
      (by exact_mod_cast hi) (by exact_mod_cast hk)
  have hlc : IsLogConcaveFin a := by
    intro k hk
    dsimp only [a]
    exact_mod_cast isLogConcaveFin_indepCount_ground M k hk
  have huni := hlc.isUnimodalFin (Nat.succ_pos _) ha0 hnoz
  rcases huni with ⟨m, hm⟩
  refine ⟨m, ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩⟩
  · have := hm.1 i hi; dsimp only [a] at this; exact_mod_cast this
  · have := hm.2 j hj; dsimp only [a] at this; exact_mod_cast this

end MasonULC

/-! ### 4. Equality Witnesses on Free Uniform Matroids -/

section Witnesses

/-- In the free uniform matroid `unif n n`, the `k`-element independent-set count is
$\binom{n}{k}$. -/
theorem indepCount_unif_self (n k : ℕ) : (unif n n).indepCount k = n.choose k := by
  classical
  rw [indepCount_def]
  have heq : {I : Set (Fin n) | (unif n n).Indep I ∧ I.ncard = k} =
      (fun s : Finset (Fin n) ↦ (s : Set (Fin n))) ''
        ↑((Finset.univ : Finset (Fin n)).powersetCard k) := by
    ext I
    simp only [unif_indep_iff, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨_, hcard⟩
      refine ⟨I.toFinite.toFinset, ?_, I.toFinite.coe_toFinset⟩
      rw [← Set.ncard_eq_toFinset_card _ I.toFinite]; exact hcard
    · rintro ⟨s, hs, rfl⟩
      rw [Set.ncard_coe_finset]
      refine ⟨?_, hs⟩
      rw [Set.encard_coe_eq_coe_finsetCard, hs, Nat.cast_le]
      rw [← hs]
      exact (Finset.card_le_univ s).trans_eq (Fintype.card_fin n)
  rw [heq, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Mason's ultra-log-concavity inequality holds with exact equality on `unif n n` for every
`n, k : ℕ`. -/
theorem masonULC_eq_unif_self (n k : ℕ) :
    ((unif n n).E.ncard.choose (k + 1)) ^ 2 *
        ((unif n n).indepCount k * (unif n n).indepCount (k + 2)) =
      (unif n n).E.ncard.choose k * (unif n n).E.ncard.choose (k + 2) *
        ((unif n n).indepCount (k + 1)) ^ 2 := by
  have hE : (unif n n).E.ncard = n := by simp
  rw [hE, indepCount_unif_self, indepCount_unif_self, indepCount_unif_self]
  ring

/-- Equality witness for Mason's ultra-log-concavity on `unif 2 2` (`(1, 2, 1)`). -/
theorem masonULC_eq_unif_two_two :
    ((unif 2 2).E.ncard.choose 1) ^ 2 *
        ((unif 2 2).indepCount 0 * (unif 2 2).indepCount 2) =
      (unif 2 2).E.ncard.choose 0 * (unif 2 2).E.ncard.choose 2 *
        ((unif 2 2).indepCount 1) ^ 2 :=
  masonULC_eq_unif_self 2 0

/-- Equality witness for Mason's ultra-log-concavity on `unif 3 3` (`(1, 3, 3, 1)`). -/
theorem masonULC_eq_unif_three_three (k : ℕ) :
    ((unif 3 3).E.ncard.choose (k + 1)) ^ 2 *
        ((unif 3 3).indepCount k * (unif 3 3).indepCount (k + 2)) =
      (unif 3 3).E.ncard.choose k * (unif 3 3).E.ncard.choose (k + 2) *
        ((unif 3 3).indepCount (k + 1)) ^ 2 :=
  masonULC_eq_unif_self 3 k

end Witnesses

end Matroid
