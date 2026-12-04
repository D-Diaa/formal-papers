/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperplaneArrangement.Multiarrangement

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Two-Dimensional Multiarrangements: Ziegler Freeness, Step Laws, and Half-Degree Criterion

Develops the foundational structure theory of central multiarrangements `(A, k)` in two-dimensional
vector spaces `V` over an arbitrary field `K`:

1. **Ziegler's freeness theorem**: every finite central multiarrangement `(A, k)` in a
   `2`-dimensional vector space is free (`isFreeMultiCentral_of_dim_two`), with a
   homogeneous basis `(θ₀, θ₁)` of degrees `(d₀, d₁)` summing to `∑ H ∈ A, k H`.
2. **Exponent difference & single-hyperplane step law**: `multiExponentDiff A k`, invariance
   under linear equivalences (`multiExponentDiff_mapCentral`), parity modulo `2`, the step law
   `abs_multiExponentDiff_sub_add_single_eq_one` under adding or subtracting `δ_H`, and the
   minimal-degree derivation characterization (`min_deg_le_iff_exists_deriv_fin2`,
   `two_le_multiExponentDiff_iff_exists_deriv`, `multiExponentDiff_eq_zero_iff_not_exists_deriv`).

## Main declarations

* `isFreeMultiCoord_fin2`, `isFreeMultiCentral_of_dim_two`,
  `exists_homogeneous_basis_fin2`, `exists_homogeneous_basis_of_finrank_eq_two`.
* `multiExponentDiff`, `multiExponentDiff_def`, `multiExponentDiff_eq_of_degrees`,
  `multiExponentDiff_mapCentral`, `multiExponentDiff_add_mod_two_eq_sum`, `singleMulti`,
  `singleMulti_def`, `abs_multiExponentDiff_sub_add_single_eq_one`,
  `multiExponentDiff_add_single_eq_one_of_eq_zero`,
  `multiExponentDiff_sub_single_eq_one_of_eq_zero`, `min_deg_le_iff_exists_deriv_fin2`,
  `two_le_multiExponentDiff_iff_exists_deriv`, `multiExponentDiff_eq_zero_iff_not_exists_deriv`.
-/

public section

namespace HyperplaneArrangement

open scoped LinearAlgebra.Projectivization Finset
open MvPolynomial (C X pderiv)
open Module (Dual finrank)
open PaperLib.Projectivization (hyperplane_mk hyperplane_injective mem_hyperplane_iff_rep)

section TwoDimHelpers

private lemma fin2_monomial_prod {K : Type*} [CommSemiring K] (n : Fin 2 →₀ ℕ) :
    (n.prod fun i e ↦ (X i : MvPolynomial (Fin 2) K) ^ e) = X 0 ^ n 0 * X 1 ^ n 1 := by
  rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ by simp),
    Fin.prod_univ_two]

private lemma linearPoly_fin2_eq {K : Type*} [CommSemiring K] (α : Dual K (Fin 2 → K)) :
    linearPoly α = C (α (Pi.single 0 1)) * X 0 + C (α (Pi.single 1 1)) * X 1 := by
  rw [linearPoly_def, Fin.sum_univ_two]

private lemma prod_update_single_eq {K : Type*} [Field K]
    [DecidableEq (ℙ K (Dual K (Fin 2 → K)))]
    (A : Finset (ℙ K (Dual K (Fin 2 → K)))) (k : ℙ K (Dual K (Fin 2 → K)) → ℕ)
    {H : ℙ K (Dual K (Fin 2 → K))} (hH : H ∈ A) :
    multiDefiningPoly A (Function.update k H (k H + 1)) =
      linearPoly H.rep * multiDefiningPoly A k := by
  rw [multiDefiningPoly_def, multiDefiningPoly_def,
    ← Finset.mul_prod_erase A (fun J ↦ linearPoly J.rep ^ Function.update k H (k H + 1) J) hH,
    ← Finset.mul_prod_erase A (fun J ↦ linearPoly J.rep ^ k J) hH]
  simp only [Function.update_self, pow_succ', mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun J hJ ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hJ)]

private lemma sum_update_single_eq {ι : Type*} [DecidableEq ι] (A : Finset ι) (k : ι → ℕ)
    {H : ι} (hH : H ∈ A) :
    ∑ J ∈ A, Function.update k H (k H + 1) J = (∑ J ∈ A, k J) + 1 := by
  rw [← Finset.add_sum_erase A (Function.update k H (k H + 1)) hH,
    ← Finset.add_sum_erase A k hH, Function.update_self]
  have hrest : ∑ J ∈ A.erase H, Function.update k H (k H + 1) J = ∑ J ∈ A.erase H, k J :=
    Finset.sum_congr rfl fun J hJ ↦ Function.update_of_ne (Finset.ne_of_mem_erase hJ) _ _
  rw [hrest]; omega

private lemma mem_logDerMultiSubmodule_update_succ_iff {K σ : Type*} [Field K] [Fintype σ]
    [DecidableEq (ℙ K (Dual K (σ → K)))]
    {A : Finset (ℙ K (Dual K (σ → K)))} {k : ℙ K (Dual K (σ → K)) → ℕ}
    {H : ℙ K (Dual K (σ → K))} (hH : H ∈ A)
    {θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} :
    θ ∈ logDerMultiSubmodule A (Function.update k H (k H + 1)) ↔
      θ ∈ logDerMultiSubmodule A k ∧ linearPoly H.rep ^ (k H + 1) ∣ θ (linearPoly H.rep) := by
  rw [mem_logDerMultiSubmodule_iff, mem_logDerMultiSubmodule_iff]
  constructor
  · intro h
    refine ⟨fun J hJ ↦ ?_, by simpa using h H hH⟩
    by_cases hJH : J = H
    · subst hJH; exact (pow_dvd_pow _ (Nat.le_succ _)).trans (by simpa using h J hH)
    · simpa [Function.update_of_ne hJH] using h J hJ
  · rintro ⟨hk, hpow⟩ J hJ
    by_cases hJH : J = H
    · subst hJH; simpa using hpow
    · simpa [Function.update_of_ne hJH] using hk J hJ

private lemma prime_dvd_finset_prod {R ι : Type*} [CommRing R] {p : R} (hp : Prime p)
    (s : Finset ι) (f : ι → R) : p ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, false_and, exists_false, iff_false]
    exact fun h ↦ hp.not_isUnit (isUnit_of_dvd_one h)
  | insert a s ha ih => rw [Finset.prod_insert ha, hp.dvd_mul, ih]; simp

private lemma fin2_homog_deg {K : Type*} [CommSemiring K] {p : MvPolynomial (Fin 2) K} {d : ℕ}
    (hp : p.IsHomogeneous d) {m : Fin 2 →₀ ℕ} (hm : m ∈ p.support) : m 0 + m 1 = d := by
  have h1 := hp (MvPolynomial.mem_support_iff.mp hm)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h1
  simpa using h1

private lemma isHomogeneous_of_dvd_isHomogeneous {K σ : Type*} [CommRing K]
    {a b : MvPolynomial σ K} {da db : ℕ} (ha : a.IsHomogeneous da) (hb : b.IsHomogeneous db)
    (hdvd : a ∣ b) : ∃ q : MvPolynomial σ K, q.IsHomogeneous (db - da) ∧ b = a * q := by
  classical
  by_cases hb0 : b = 0
  · exact ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, by simp [hb0]⟩
  obtain ⟨r, rfl⟩ := hdvd
  refine ⟨MvPolynomial.homogeneousComponent (db - da) r,
    MvPolynomial.homogeneousComponent_isHomogeneous _ _, ?_⟩
  have hsum : a * r = ∑ k ∈ Finset.range (r.totalDegree + 1),
      a * MvPolynomial.homogeneousComponent k r := by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent (φ := r)]
    rw [Finset.mul_sum]
  have hcomp := congrArg (MvPolynomial.homogeneousComponent db) hsum
  rw [MvPolynomial.homogeneousComponent_of_mem hb, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    map_sum] at hcomp
  have hterm : ∀ k ∈ Finset.range (r.totalDegree + 1),
      MvPolynomial.homogeneousComponent db (a * MvPolynomial.homogeneousComponent k r) =
        if k = db - da ∧ da ≤ db then a * MvPolynomial.homogeneousComponent (db - da) r
        else 0 := by
    intro k _
    rw [MvPolynomial.homogeneousComponent_of_mem
      (ha.mul (MvPolynomial.homogeneousComponent_isHomogeneous k r))]
    split_ifs with h1 h2 h2
    · obtain ⟨rfl, _⟩ := h2; rfl
    · exfalso; apply h2; exact ⟨by omega, by omega⟩
    · exfalso; apply h1; omega
    · rfl
  rw [Finset.sum_congr rfl hterm] at hcomp
  by_cases hcond : db - da ∈ Finset.range (r.totalDegree + 1) ∧ da ≤ db
  · rw [Finset.sum_eq_single (db - da)] at hcomp
    · simpa [hcond.1, hcond.2] using hcomp
    · intro k _ hkne; simp [hkne]
    · intro hnot; exact (hnot hcond.1).elim
  · exfalso
    have hzero : (∑ x ∈ Finset.range (r.totalDegree + 1),
        if x = db - da ∧ da ≤ db then a * MvPolynomial.homogeneousComponent (db - da) r else 0) =
        0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ite_eq_right_iff.mpr ?_
      rintro ⟨rfl, hda⟩
      exact False.elim (hcond ⟨hk, hda⟩)
    rw [hzero] at hcomp
    exact hb0 hcomp

private noncomputable def evalAxisOneHom (K : Type*) [Field K] :
    MvPolynomial (Fin 2) K →ₐ[K] K :=
  MvPolynomial.aeval fun i : Fin 2 ↦ if i = 0 then (0 : K) else 1

@[simp]
private lemma evalAxisOneHom_X0 (K : Type*) [Field K] :
    evalAxisOneHom K (X 0) = 0 := by simp [evalAxisOneHom]

@[simp]
private lemma evalAxisOneHom_X1 (K : Type*) [Field K] :
    evalAxisOneHom K (X 1) = 1 := by simp [evalAxisOneHom]

private lemma evalAxisOneHom_C (K : Type*) [Field K] (c : K) :
    evalAxisOneHom K (C c) = c := by
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  simp

private lemma X0_dvd_of_isHomogeneous_of_evalAxisOneHom_eq_zero {K : Type*} [Field K]
    {p : MvPolynomial (Fin 2) K} {d : ℕ} (hp : p.IsHomogeneous d)
    (hev : evalAxisOneHom K p = 0) : (X 0 : MvPolynomial (Fin 2) K) ∣ p := by
  classical
  rw [MvPolynomial.as_sum p]
  refine Finset.dvd_sum fun m hm ↦ ?_
  have hdeg : m 0 + m 1 = d := fin2_homog_deg hp hm
  have hm_prod := fin2_monomial_prod (K := K) m
  by_cases hm0 : m 0 = 0
  · exfalso
    have hmeq : m = Finsupp.single 1 d := by
      ext x; fin_cases x <;> simp [hm0]; omega
    have hev_mon : ∀ n ∈ p.support,
        evalAxisOneHom K (MvPolynomial.monomial n (p.coeff n)) =
          if n = Finsupp.single 1 d then p.coeff n else 0 := by
      intro n hn
      have hndeg : n 0 + n 1 = d := fin2_homog_deg hp hn
      rw [MvPolynomial.monomial_eq, fin2_monomial_prod, map_mul, map_mul, map_pow, map_pow,
        evalAxisOneHom_C, evalAxisOneHom_X0, evalAxisOneHom_X1, one_pow, mul_one]
      split_ifs with hnd
      · subst hnd; simp
      · have hn0 : n 0 ≠ 0 := fun h0 ↦ hnd (by ext x; fin_cases x <;> simp [h0]; omega)
        simp [zero_pow hn0]
    have hev_p : evalAxisOneHom K p = p.coeff (Finsupp.single 1 d) := by
      rw [MvPolynomial.as_sum p, map_sum, Finset.sum_congr rfl hev_mon]
      by_cases hmem : Finsupp.single 1 d ∈ p.support
      · simp [hmem]
      · simp [hmem, MvPolynomial.notMem_support_iff.mp hmem]
    rw [hev_p, ← hmeq] at hev
    exact MvPolynomial.mem_support_iff.mp hm hev
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    rw [MvPolynomial.monomial_eq, hm_prod, hk, pow_succ]
    exact ⟨C (p.coeff m) * X 0 ^ k * X 1 ^ m 1, by ring⟩

private lemma not_X0_dvd_linearPoly_of_ne {K : Type*} [Field K]
    {H : ℙ K (Dual K (Fin 2 → K))}
    (hH : H ≠ Projectivization.mk K (LinearMap.proj (R := K) (0 : Fin 2)) (fun h ↦ by
      have := LinearMap.congr_fun h (Pi.single 0 (1 : K)); simp at this)) :
    ¬ ((X 0 : MvPolynomial (Fin 2) K) ∣ linearPoly H.rep) := by
  rintro ⟨q, hq⟩
  have h0ne : (LinearMap.proj (R := K) (0 : Fin 2) : Dual K (Fin 2 → K)) ≠ 0 := fun h ↦ by
    have := LinearMap.congr_fun h (Pi.single 0 (1 : K)); simp at this
  have hirr : Irreducible (X 0 : MvPolynomial (Fin 2) K) := by
    simpa [linearPoly_proj] using irreducible_linearPoly (K := K) (σ := Fin 2) h0ne
  have hassoc : Associated (linearPoly (LinearMap.proj (R := K) (0 : Fin 2)))
      (linearPoly H.rep) := by
    rw [linearPoly_proj]
    exact hirr.associated_of_dvd (irreducible_linearPoly H.rep_ne_zero) ⟨q, hq⟩
  rw [associated_linearPoly_iff h0ne H.rep_ne_zero, H.mk_rep] at hassoc
  exact hH hassoc.symm

private lemma ziegler_coord_step {K : Type*} [Field K]
    [DecidableEq (ℙ K (Dual K (Fin 2 → K)))]
    (A : Finset (ℙ K (Dual K (Fin 2 → K)))) (k : ℙ K (Dual K (Fin 2 → K)) → ℕ)
    {H : ℙ K (Dual K (Fin 2 → K))} (hH : H ∈ A)
    {θ : Fin 2 → Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)} {d : Fin 2 → ℕ}
    (hθd : ∀ j, θ j ∈ logDerMultiSubmodule A k ∧ IsHomogeneousDeriv (θ j) (d j))
    (hdet : Associated (saitoMatrix θ).det (multiDefiningPoly A k)) :
    ∃ (θ' : Fin 2 → Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
      (d' : Fin 2 → ℕ),
      (∀ j, θ' j ∈ logDerMultiSubmodule A (Function.update k H (k H + 1)) ∧
        IsHomogeneousDeriv (θ' j) (d' j)) ∧
      Associated (saitoMatrix θ').det (multiDefiningPoly A (Function.update k H (k H + 1))) ∧
      ((d' 0 = d 0 + 1 ∧ d' 1 = d 1) ∨ (d' 0 = d 0 ∧ d' 1 = d 1 + 1)) := by
  have h0ne : (LinearMap.proj (R := K) (0 : Fin 2) : Dual K (Fin 2 → K)) ≠ 0 := fun h ↦ by
    have := LinearMap.congr_fun h (Pi.single 0 (1 : K)); simp at this
  set H₀ : ℙ K (Dual K (Fin 2 → K)) :=
    Projectivization.mk K (LinearMap.proj (R := K) (0 : Fin 2)) h0ne
  suffices h0 : ∀ (B : Finset (ℙ K (Dual K (Fin 2 → K))))
      (m : ℙ K (Dual K (Fin 2 → K)) → ℕ) (hH0 : H₀ ∈ B)
      (η : Fin 2 → Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) (deg : Fin 2 → ℕ)
      (hηdeg : ∀ j, η j ∈ logDerMultiSubmodule B m ∧ IsHomogeneousDeriv (η j) (deg j))
      (hdetB : Associated (saitoMatrix η).det (multiDefiningPoly B m)),
      ∃ (η' : Fin 2 → Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
        (deg' : Fin 2 → ℕ),
        (∀ j, η' j ∈ logDerMultiSubmodule B (Function.update m H₀ (m H₀ + 1)) ∧
          IsHomogeneousDeriv (η' j) (deg' j)) ∧
        Associated (saitoMatrix η').det
          (multiDefiningPoly B (Function.update m H₀ (m H₀ + 1))) ∧
        ((deg' 0 = deg 0 + 1 ∧ deg' 1 = deg 1) ∨
          (deg' 0 = deg 0 ∧ deg' 1 = deg 1 + 1)) by
    obtain ⟨i₀, hi₀⟩ := exists_coord_ne_zero H.rep_ne_zero
    let e₁ := shearToCoordEquiv H.rep i₀ hi₀
    let e₂ : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) := LinearEquiv.funCongrLeft K K (Equiv.swap i₀ 0)
    let e : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) := e₁.trans e₂
    have heH : mapDual e H = H₀ := by
      apply hyperplane_injective; ext w
      rw [show mapDual e H = mapDual e₂ (mapDual e₁ H) by simp [e, mapDual_trans],
        hyperplane_mapDual, hyperplane_mapDual, Submodule.mem_map_equiv, Submodule.mem_map_equiv,
        mem_hyperplane_iff_rep, hyperplane_mk,
        LinearMap.mem_ker, LinearMap.proj_apply]
      have hd := LinearMap.congr_fun (shearToCoordEquiv_dual H.rep i₀ hi₀) (e₂.symm w)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.proj_apply] at hd
      rw [show H.rep (e₁.symm (e₂.symm w)) = (e₂.symm w) i₀ from hd]
      simp [e₂]
    let B := mapCentral e A
    let m : ℙ K (Dual K (Fin 2 → K)) → ℕ := k ∘ mapDual e.symm
    have hH0B : H₀ ∈ B := heH ▸ (mem_mapCentral_iff_exists e).mpr ⟨H, hH, rfl⟩
    let η : Fin 2 → Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
      fun j ↦ transportDeriv e (θ j)
    have hηd : ∀ j, η j ∈ logDerMultiSubmodule B m ∧ IsHomogeneousDeriv (η j) (d j) := fun j ↦
      ⟨(mem_logDerMultiSubmodule_transportDeriv_iff_mapCentral e).mpr (hθd j).1,
        (isHomogeneousDeriv_transportDeriv e).mpr (hθd j).2⟩
    have hdetB : Associated (saitoMatrix η).det (multiDefiningPoly B m) :=
      ((associated_det_saitoMatrix_transportDeriv e θ).trans
        (hdet.map (coordAlgEquiv e).toMonoidHom)).trans
        (associated_multiDefiningPoly_mapCentral e A k)
    obtain ⟨η', deg', hη'd, hdetB', hdeg'⟩ := h0 B m hH0B η d hηd hdetB
    have hm_upd : Function.update m H₀ (m H₀ + 1) =
        Function.update k H (k H + 1) ∘ mapDual e.symm := by
      ext J
      by_cases hJ : J = H₀
      · subst hJ
        have hJH : mapDual e.symm H₀ = H := by
          rw [← heH, ← mapDual_symm, Equiv.symm_apply_apply]
        simp [m, hJH]
      · have hJH : mapDual e.symm J ≠ H := fun h ↦ hJ (by
          rw [← heH, ← h, ← mapDual_symm, Equiv.apply_symm_apply])
        simp [m, hJ, hJH]
    have hAB : mapCentral e.symm B = A := mapCentral_symm_mapCentral e A
    have hk_upd : Function.update m H₀ (m H₀ + 1) ∘ mapDual e.symm.symm =
        Function.update k H (k H + 1) := by
      rw [hm_upd]; ext J; simp [← mapDual_symm]
    refine ⟨fun j ↦ transportDeriv e.symm (η' j), deg', fun j ↦ ?_, ?_, hdeg'⟩
    · refine ⟨?_, (isHomogeneousDeriv_transportDeriv e.symm).mpr (hη'd j).2⟩
      have ht := (mem_logDerMultiSubmodule_transportDeriv_iff_mapCentral e.symm
        (θ := η' j) (A := B) (k := Function.update m H₀ (m H₀ + 1))).mpr (hη'd j).1
      rwa [hAB, hk_upd] at ht
    · have hdet_tr := ((associated_det_saitoMatrix_transportDeriv e.symm η').trans
        (hdetB'.map (coordAlgEquiv e.symm).toMonoidHom)).trans
        (associated_multiDefiningPoly_mapCentral e.symm B (Function.update m H₀ (m H₀ + 1)))
      rwa [hAB, hk_upd] at hdet_tr
  intro B m hH0B η deg hηdeg hdetB
  obtain ⟨u₀, hu₀⟩ := (associated_linearPoly_iff H₀.rep_ne_zero h0ne).mpr (by simp [H₀])
  rw [linearPoly_proj] at hu₀
  have hX0_dvd : ∀ j : Fin 2, (X 0 : MvPolynomial (Fin 2) K) ^ m H₀ ∣ η j (X 0) := by
    intro j
    have hdvd := (mem_logDerMultiSubmodule_iff.mp (hηdeg j).1) H₀ hH0B
    rwa [← dvd_deriv_linearPoly_pow_iff_of_mk_eq h0ne rfl, linearPoly_proj] at hdvd
  have hX0_not_all : ¬ ((X 0 : MvPolynomial (Fin 2) K) ^ (m H₀ + 1) ∣ η 0 (X 0) ∧
      (X 0 : MvPolynomial (Fin 2) K) ^ (m H₀ + 1) ∣ η 1 (X 0)) := by
    rintro ⟨h0, h1⟩
    have hdet_dvd : (X 0 : MvPolynomial (Fin 2) K) ^ (m H₀ + 1) ∣ (saitoMatrix η).det := by
      rw [Matrix.det_fin_two]
      exact dvd_sub (dvd_mul_of_dvd_left (by simpa [saitoMatrix_apply] using h0) _)
        (dvd_mul_of_dvd_left (by simpa [saitoMatrix_apply] using h1) _)
    obtain ⟨u, hu⟩ := hdetB
    have hQ_dvd : (X 0 : MvPolynomial (Fin 2) K) ^ (m H₀ + 1) ∣ multiDefiningPoly B m :=
      hu ▸ dvd_mul_of_dvd_left hdet_dvd _
    rw [multiDefiningPoly_def, ← Finset.mul_prod_erase B _ hH0B] at hQ_dvd
    have hX0_dvd_rest : (X 0 : MvPolynomial (Fin 2) K) ∣
        ((u₀⁻¹ : (MvPolynomial (Fin 2) K)ˣ) : MvPolynomial (Fin 2) K) ^ m H₀ *
          ∏ J ∈ B.erase H₀, linearPoly J.rep ^ m J := by
      have hinv : ((u₀ : MvPolynomial (Fin 2) K) *
          ((u₀⁻¹ : (MvPolynomial (Fin 2) K)ˣ) : MvPolynomial (Fin 2) K)) ^ m H₀ = 1 := by
        rw [Units.mul_inv, one_pow]
      have hEq : linearPoly H₀.rep ^ m H₀ * ∏ J ∈ B.erase H₀, linearPoly J.rep ^ m J =
          (X 0 : MvPolynomial (Fin 2) K) ^ m H₀ *
            (((u₀⁻¹ : (MvPolynomial (Fin 2) K)ˣ) : MvPolynomial (Fin 2) K) ^ m H₀ *
              ∏ J ∈ B.erase H₀, linearPoly J.rep ^ m J) := by
        calc linearPoly H₀.rep ^ m H₀ * ∏ J ∈ B.erase H₀, linearPoly J.rep ^ m J
            = linearPoly H₀.rep ^ m H₀ *
                (1 * ∏ J ∈ B.erase H₀, linearPoly J.rep ^ m J) := by rw [one_mul]
          _ = linearPoly H₀.rep ^ m H₀ *
                (((u₀ : MvPolynomial (Fin 2) K) *
                  ((u₀⁻¹ : (MvPolynomial (Fin 2) K)ˣ) : MvPolynomial (Fin 2) K)) ^ m H₀ *
                  ∏ J ∈ B.erase H₀, linearPoly J.rep ^ m J) := by rw [hinv]
          _ = (linearPoly H₀.rep * (u₀ : MvPolynomial (Fin 2) K)) ^ m H₀ *
                (((u₀⁻¹ : (MvPolynomial (Fin 2) K)ˣ) : MvPolynomial (Fin 2) K) ^ m H₀ *
                  ∏ J ∈ B.erase H₀, linearPoly J.rep ^ m J) := by ring
          _ = (X 0 : MvPolynomial (Fin 2) K) ^ m H₀ *
                (((u₀⁻¹ : (MvPolynomial (Fin 2) K)ˣ) : MvPolynomial (Fin 2) K) ^ m H₀ *
                  ∏ J ∈ B.erase H₀, linearPoly J.rep ^ m J) := by rw [hu₀]
      rw [hEq, pow_succ] at hQ_dvd
      exact (mul_dvd_mul_iff_left (pow_ne_zero _ (MvPolynomial.X_ne_zero 0))).mp hQ_dvd
    have hirr : Prime (X 0 : MvPolynomial (Fin 2) K) := by
      simpa [linearPoly_proj] using prime_linearPoly (K := K) (σ := Fin 2) h0ne
    rcases hirr.dvd_or_dvd hX0_dvd_rest with hc | hprod
    · exact hirr.not_isUnit (isUnit_of_dvd_one (hc.trans
        ⟨(u₀ : MvPolynomial (Fin 2) K) ^ m H₀, by rw [← mul_pow, Units.inv_mul, one_pow]⟩))
    · rw [prime_dvd_finset_prod hirr] at hprod
      obtain ⟨J, hJ, hXJ⟩ := hprod
      exact not_X0_dvd_linearPoly_of_ne (Finset.ne_of_mem_erase hJ) (hirr.dvd_of_dvd_pow hXJ)
  have hX0_hom : ((X 0 : MvPolynomial (Fin 2) K) ^ m H₀).IsHomogeneous (m H₀) := by
    simpa using (MvPolynomial.isHomogeneous_X K (0 : Fin 2)).pow (m H₀)
  obtain ⟨f₀, hf₀_hom, hf₀⟩ := isHomogeneous_of_dvd_isHomogeneous hX0_hom
    ((isHomogeneousDeriv_iff.mp (hηdeg 0).2) 0) (hX0_dvd 0)
  obtain ⟨f₁, hf₁_hom, hf₁⟩ := isHomogeneous_of_dvd_isHomogeneous hX0_hom
    ((isHomogeneousDeriv_iff.mp (hηdeg 1).2) 0) (hX0_dvd 1)
  have hstep_ordered : ∀ (a b : Fin 2) (hab : a ≠ b)
      (fa fb : MvPolynomial (Fin 2) K)
      (hfa_hom : fa.IsHomogeneous (deg a - m H₀))
      (hfb_hom : fb.IsHomogeneous (deg b - m H₀))
      (hfa : η a (X 0) = X 0 ^ m H₀ * fa) (hfb : η b (X 0) = X 0 ^ m H₀ * fb)
      (hfa_ev : evalAxisOneHom K fa ≠ 0)
      (hle : evalAxisOneHom K fb ≠ 0 → deg a ≤ deg b),
      ∃ (η' : Fin 2 → Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
        (deg' : Fin 2 → ℕ),
        (∀ j, η' j ∈ logDerMultiSubmodule B (Function.update m H₀ (m H₀ + 1)) ∧
          IsHomogeneousDeriv (η' j) (deg' j)) ∧
        Associated (saitoMatrix η').det
          (multiDefiningPoly B (Function.update m H₀ (m H₀ + 1))) ∧
        ((deg' 0 = deg 0 + 1 ∧ deg' 1 = deg 1) ∨
          (deg' 0 = deg 0 ∧ deg' 1 = deg 1 + 1)) := by
    intro a b hab fa fb hfa_hom hfb_hom hfa hfb hfa_ev hle
    by_cases hfb_ev : evalAxisOneHom K fb = 0
    · let η' : Fin 2 → Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
        fun j ↦ if j = a then (X 0 : MvPolynomial (Fin 2) K) • η a else η b
      let deg' : Fin 2 → ℕ := fun j ↦ if j = a then deg a + 1 else deg b
      exact ⟨η', deg', fun j ↦ by
        rcases eq_or_ne j a with rfl | hj
        · simp only [η', deg', ↓reduceIte]
          refine ⟨(mem_logDerMultiSubmodule_update_succ_iff hH0B).mpr
            ⟨(logDerMultiSubmodule B m).smul_mem _ (hηdeg j).1, ?_⟩,
            by simpa [add_comm] using
              isHomogeneousDeriv_smul (MvPolynomial.isHomogeneous_X K (0 : Fin 2)) (hηdeg j).2⟩
          rw [← dvd_deriv_linearPoly_pow_iff_of_mk_eq h0ne rfl, linearPoly_proj]
          simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hfa, pow_succ']
          exact ⟨fa, by ring⟩
        · simp only [η', deg', hj, ↓reduceIte]
          refine ⟨(mem_logDerMultiSubmodule_update_succ_iff hH0B).mpr ⟨(hηdeg b).1, ?_⟩,
            (hηdeg b).2⟩
          rw [← dvd_deriv_linearPoly_pow_iff_of_mk_eq h0ne rfl, linearPoly_proj, hfb, pow_succ]
          exact mul_dvd_mul_left _
            (X0_dvd_of_isHomogeneous_of_evalAxisOneHom_eq_zero hfb_hom hfb_ev),
        by
          have hdet_eq : (saitoMatrix η').det = X 0 * (saitoMatrix η).det := by
            fin_cases a <;> fin_cases b <;> simp at hab ⊢
            · simp [η', Matrix.det_fin_two, saitoMatrix_apply]; ring
            · simp [η', Matrix.det_fin_two, saitoMatrix_apply]; ring
          rw [hdet_eq, prod_update_single_eq B m hH0B]
          obtain ⟨u, hu⟩ := hdetB
          refine ⟨u * u₀⁻¹, ?_⟩
          calc (X 0 : MvPolynomial (Fin 2) K) * (saitoMatrix η).det *
                  ((u * u₀⁻¹ : (MvPolynomial (Fin 2) K)ˣ) : MvPolynomial (Fin 2) K)
              = (X 0 : MvPolynomial (Fin 2) K) *
                  ((saitoMatrix η).det * (u : MvPolynomial (Fin 2) K)) *
                  ((u₀⁻¹ : (MvPolynomial (Fin 2) K)ˣ) : MvPolynomial (Fin 2) K) := by
                push_cast; ring
            _ = (linearPoly H₀.rep * (u₀ : MvPolynomial (Fin 2) K)) *
                  multiDefiningPoly B m *
                  ((u₀⁻¹ : (MvPolynomial (Fin 2) K)ˣ) : MvPolynomial (Fin 2) K) := by
                rw [hu, hu₀]
            _ = linearPoly H₀.rep * multiDefiningPoly B m *
                  (((u₀ : MvPolynomial (Fin 2) K) *
                    ((u₀⁻¹ : (MvPolynomial (Fin 2) K)ˣ) : MvPolynomial (Fin 2) K))) := by ring
            _ = linearPoly H₀.rep * multiDefiningPoly B m := by rw [Units.mul_inv, mul_one],
        by
          fin_cases a <;> fin_cases b
          · exact absurd rfl hab
          · left; simp [deg']
          · right; simp [deg']
          · exact absurd rfl hab⟩
    · have hab_le := hle hfb_ev
      let c : K := evalAxisOneHom K fb / evalAxisOneHom K fa
      let g : MvPolynomial (Fin 2) K := C c * X 1 ^ (deg b - deg a)
      have hg_hom : g.IsHomogeneous (deg b - deg a) := by
        simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 2) c).mul
          ((MvPolynomial.isHomogeneous_X K (1 : Fin 2)).pow (deg b - deg a))
      let η' : Fin 2 → Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
        fun j ↦ if j = a then (X 0 : MvPolynomial (Fin 2) K) • η a else η b - g • η a
      let deg' : Fin 2 → ℕ := fun j ↦ if j = a then deg a + 1 else deg b
      refine ⟨η', deg', fun j ↦ ?_, ?_, ?_⟩
      · rcases eq_or_ne j a with rfl | hj
        · simp only [η', deg', ↓reduceIte]
          refine ⟨(mem_logDerMultiSubmodule_update_succ_iff hH0B).mpr
            ⟨(logDerMultiSubmodule B m).smul_mem _ (hηdeg j).1, ?_⟩,
            by simpa [add_comm] using
              isHomogeneousDeriv_smul (MvPolynomial.isHomogeneous_X K (0 : Fin 2)) (hηdeg j).2⟩
          rw [← dvd_deriv_linearPoly_pow_iff_of_mk_eq h0ne rfl, linearPoly_proj]
          simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hfa, pow_succ']
          exact ⟨fa, by ring⟩
        · simp only [η', deg', hj, ↓reduceIte]
          have hsub_mem : η b - g • η a ∈ logDerMultiSubmodule B m :=
            (logDerMultiSubmodule B m).sub_mem (hηdeg b).1
              ((logDerMultiSubmodule B m).smul_mem g (hηdeg a).1)
          have hsub_hom : IsHomogeneousDeriv (η b - g • η a) (deg b) := by
            rw [isHomogeneousDeriv_iff]
            intro i
            rw [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
            exact ((isHomogeneousDeriv_iff.mp (hηdeg b).2) i).sub (by
              simpa [Nat.sub_add_cancel hab_le] using
                hg_hom.mul ((isHomogeneousDeriv_iff.mp (hηdeg a).2) i))
          refine ⟨(mem_logDerMultiSubmodule_update_succ_iff hH0B).mpr ⟨hsub_mem, ?_⟩, hsub_hom⟩
          rw [← dvd_deriv_linearPoly_pow_iff_of_mk_eq h0ne rfl, linearPoly_proj]
          have hval : (η b - g • η a) (X 0) = X 0 ^ m H₀ * (fb - g * fa) := by
            rw [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
              hfb, hfa]
            ring
          have hm_le : m H₀ ≤ deg a := by
            have hfa0 : fa ≠ 0 := fun h ↦ hfa_ev (by simp [h])
            have hprod0 : (X 0 ^ m H₀ * fa : MvPolynomial (Fin 2) K) ≠ 0 :=
              mul_ne_zero (pow_ne_zero _ (MvPolynomial.X_ne_zero 0)) hfa0
            have ha0 : (η a) (X 0) ≠ 0 := hfa ▸ hprod0
            have hdeg_a : ((η a) (X 0)).totalDegree = deg a :=
              ((isHomogeneousDeriv_iff.mp (hηdeg a).2) 0).totalDegree ha0
            have hdeg_rhs : (X 0 ^ m H₀ * fa : MvPolynomial (Fin 2) K).totalDegree =
                m H₀ + (deg a - m H₀) :=
              (hX0_hom.mul hfa_hom).totalDegree hprod0
            rw [hfa, hdeg_rhs] at hdeg_a
            omega
          have hdiff_hom : (fb - g * fa).IsHomogeneous (deg b - m H₀) :=
            hfb_hom.sub (by simpa [show (deg b - deg a) + (deg a - m H₀) = deg b - m H₀ by omega]
              using hg_hom.mul hfa_hom)
          have hdiff_ev : evalAxisOneHom K (fb - g * fa) = 0 := by
            simp only [map_sub, map_mul, g, map_pow, evalAxisOneHom_C, evalAxisOneHom_X1,
              one_pow, mul_one, c]
            rw [div_mul_cancel₀ _ hfa_ev, sub_self]
          rw [hval, pow_succ]
          exact mul_dvd_mul_left _
            (X0_dvd_of_isHomogeneous_of_evalAxisOneHom_eq_zero hdiff_hom hdiff_ev)
      · have hdet_eq : (saitoMatrix η').det = X 0 * (saitoMatrix η).det := by
          fin_cases a <;> fin_cases b
          · exact absurd rfl hab
          · simp [η', Matrix.det_fin_two, saitoMatrix_apply]; ring
          · simp [η', Matrix.det_fin_two, saitoMatrix_apply]; ring
          · exact absurd rfl hab
        rw [hdet_eq, prod_update_single_eq B m hH0B]
        obtain ⟨u, hu⟩ := hdetB
        refine ⟨u * u₀⁻¹, ?_⟩
        calc (X 0 : MvPolynomial (Fin 2) K) * (saitoMatrix η).det *
                ((u * u₀⁻¹ : (MvPolynomial (Fin 2) K)ˣ) : MvPolynomial (Fin 2) K)
            = (X 0 : MvPolynomial (Fin 2) K) *
                ((saitoMatrix η).det * (u : MvPolynomial (Fin 2) K)) *
                ((u₀⁻¹ : (MvPolynomial (Fin 2) K)ˣ) : MvPolynomial (Fin 2) K) := by
              push_cast; ring
          _ = (linearPoly H₀.rep * (u₀ : MvPolynomial (Fin 2) K)) *
                multiDefiningPoly B m *
                ((u₀⁻¹ : (MvPolynomial (Fin 2) K)ˣ) : MvPolynomial (Fin 2) K) := by
              rw [hu, hu₀]
          _ = linearPoly H₀.rep * multiDefiningPoly B m *
                (((u₀ : MvPolynomial (Fin 2) K) *
                  ((u₀⁻¹ : (MvPolynomial (Fin 2) K)ˣ) : MvPolynomial (Fin 2) K))) := by ring
          _ = linearPoly H₀.rep * multiDefiningPoly B m := by rw [Units.mul_inv, mul_one]
      · fin_cases a <;> fin_cases b
        · exact absurd rfl hab
        · left; simp [deg']
        · right; simp [deg']
        · exact absurd rfl hab
  by_cases hev0 : evalAxisOneHom K f₀ = 0
  · have hev1 : evalAxisOneHom K f₁ ≠ 0 := by
      intro h1
      apply hX0_not_all
      constructor
      · rw [hf₀, pow_succ]
        exact mul_dvd_mul_left _ (X0_dvd_of_isHomogeneous_of_evalAxisOneHom_eq_zero hf₀_hom hev0)
      · rw [hf₁, pow_succ]
        exact mul_dvd_mul_left _ (X0_dvd_of_isHomogeneous_of_evalAxisOneHom_eq_zero hf₁_hom h1)
    exact hstep_ordered 1 0 (by decide) f₁ f₀ hf₁_hom hf₀_hom hf₁ hf₀ hev1
      (fun h0 ↦ absurd hev0 h0)
  · by_cases hev1 : evalAxisOneHom K f₁ = 0
    · exact hstep_ordered 0 1 (by decide) f₀ f₁ hf₀_hom hf₁_hom hf₀ hf₁ hev0
        (fun h1 ↦ absurd hev1 h1)
    · by_cases hle : deg 0 ≤ deg 1
      · exact hstep_ordered 0 1 (by decide) f₀ f₁ hf₀_hom hf₁_hom hf₀ hf₁ hev0 (fun _ ↦ hle)
      · exact hstep_ordered 1 0 (by decide) f₁ f₀ hf₁_hom hf₀_hom hf₁ hf₀ hev1
          (fun _ ↦ by omega)

end TwoDimHelpers

/-! ### 1. Ziegler's Freeness Theorem and Exponent Difference in Dimension Two -/

section TwoDimFreeness

variable {K V : Type*} [Field K]

/-- Every central multiarrangement `(A, k)` in `Fin 2 → K` is free, with homogeneous basis
degrees summing to `∑ H ∈ A, k H`. -/
theorem isFreeMultiCoord_fin2 (A : Finset (ℙ K (Dual K (Fin 2 → K))))
    (k : ℙ K (Dual K (Fin 2 → K)) → ℕ) : IsFreeMultiCoord A k := by
  classical
  rw [isFreeMultiCoord_def]
  induction hN : ∑ H ∈ A, k H generalizing k with
  | zero =>
    have hk0 : ∀ H ∈ A, k H = 0 := fun H hH ↦
      Nat.eq_zero_of_le_zero (hN ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hH)
    refine ⟨fun j ↦ pderiv j, fun _ ↦ 0, fun j ↦ ⟨?_, isHomogeneousDeriv_pderiv j⟩, ?_⟩
    · rw [mem_logDerMultiSubmodule_iff]
      intro H hH
      simp [hk0 H hH]
    · have hQ : multiDefiningPoly A k = 1 := by
        rw [multiDefiningPoly_def]
        exact Finset.prod_eq_one fun H hH ↦ by simp [hk0 H hH]
      have hdet : (saitoMatrix fun j : Fin 2 ↦ pderiv (R := K) j).det = 1 := by
        rw [show saitoMatrix (fun j : Fin 2 ↦ pderiv (R := K) j) = 1 from Matrix.ext fun i j ↦ by
          simp [saitoMatrix_apply, MvPolynomial.pderiv_X, Matrix.one_apply, Pi.single_apply],
          Matrix.det_one]
      rw [hQ, hdet]
  | succ N ih =>
    have hex : ∃ H ∈ A, k H ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : ∑ H ∈ A, k H = 0 := Finset.sum_eq_zero hall
      omega
    obtain ⟨H, hHA, hkH⟩ := hex
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkH
    let k' : ℙ K (Dual K (Fin 2 → K)) → ℕ := Function.update k H m
    have hk_eq : k = Function.update k' H (k' H + 1) := by
      ext J
      by_cases hJH : J = H
      · subst hJH; simp [k', hm]
      · simp [k', hJH]
    have hsum' : ∑ J ∈ A, k' J = N := by
      have hs := sum_update_single_eq A k' hHA
      rw [← hk_eq, hN] at hs
      omega
    obtain ⟨θ, d, hθd, hdet⟩ := ih k' hsum'
    obtain ⟨θ', d', hθ'd, hdet', _⟩ := ziegler_coord_step A k' hHA hθd hdet
    rw [hk_eq]
    exact ⟨θ', d', hθ'd, hdet'⟩

/-- **Ziegler's theorem** (coordinate-free): every central multiarrangement `(A, k)` in a
`2`-dimensional vector space over an arbitrary field `K` is free. -/
theorem isFreeMultiCentral_of_dim_two [AddCommGroup V] [Module K V] [Module.Finite K V]
    (hdim : finrank K V = 2) (A : Finset (ℙ K (Dual K V))) (k : ℙ K (Dual K V) → ℕ) :
    IsFreeMultiCentral A k := by
  let e : V ≃ₗ[K] (Fin 2 → K) := (Module.finBasisOfFinrankEq K V hdim).equivFun
  rw [isFreeMultiCentral_iff_of_equiv e]
  exact isFreeMultiCoord_fin2 (mapCentral e A) (k ∘ mapDual e.symm)

/-- Any central multiarrangement `(A, k)` in a `2`-dimensional space admits a homogeneous basis
`(θ₀, θ₁)` of `logDerMultiSubmodule` in `Fin 2 → K` of degrees `(d₀, d₁)` with
`d₀ + d₁ = ∑ H ∈ A, k H`. -/
theorem exists_homogeneous_basis_fin2 (A : Finset (ℙ K (Dual K (Fin 2 → K))))
    (k : ℙ K (Dual K (Fin 2 → K)) → ℕ) :
    ∃ (θ : Fin 2 → Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
      (d : Fin 2 → ℕ),
      (∀ j, θ j ∈ logDerMultiSubmodule A k ∧ IsHomogeneousDeriv (θ j) (d j)) ∧
      Associated (saitoMatrix θ).det (multiDefiningPoly A k) ∧
      d 0 + d 1 = ∑ H ∈ A, k H := by
  obtain ⟨θ, d, hθd, hdet⟩ := (isFreeMultiCoord_def A k).mp (isFreeMultiCoord_fin2 A k)
  have hsum := ((associated_det_saitoMatrix_iff_of_homogeneous_multi
    (fun j ↦ (hθd j).1) (fun j ↦ (hθd j).2)).mp hdet).2
  rw [Fin.sum_univ_two] at hsum
  exact ⟨θ, d, hθd, hdet, hsum⟩

/-- Coordinate-free existence of a homogeneous basis `(θ₀, θ₁)` of `logDerMultiSubmodule` along
any linear equivalence `e : V ≃ₗ[K] (Fin 2 → K)`. -/
theorem exists_homogeneous_basis_of_finrank_eq_two [AddCommGroup V] [Module K V]
    [Module.Finite K V] (e : V ≃ₗ[K] (Fin 2 → K))
    (A : Finset (ℙ K (Dual K V))) (k : ℙ K (Dual K V) → ℕ) :
    ∃ (θ : Fin 2 → Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
      (d : Fin 2 → ℕ),
      (∀ j, θ j ∈ logDerMultiSubmodule (mapCentral e A) (k ∘ mapDual e.symm) ∧
        IsHomogeneousDeriv (θ j) (d j)) ∧
      Associated (saitoMatrix θ).det
        (multiDefiningPoly (mapCentral e A) (k ∘ mapDual e.symm)) ∧
      multiExponents A k = Finset.univ.val.map d ∧
      d 0 + d 1 = ∑ H ∈ A, k H := by
  obtain ⟨θ, d, hθd, hdet, hsum⟩ :=
    exists_homogeneous_basis_fin2 (mapCentral e A) (k ∘ mapDual e.symm)
  have hexp := multiExponents_eq_of_saitoBasis e hθd hdet
  have hsumA : ∑ H' ∈ mapCentral e A, (k ∘ mapDual e.symm) H' = ∑ H ∈ A, k H := by
    rw [mapCentral_def, Finset.sum_map]
    refine Finset.sum_congr rfl fun H _ ↦ ?_
    change k ((mapDual e.symm) ((mapDual e) H)) = k H
    rw [← mapDual_symm, Equiv.symm_apply_apply]
  exact ⟨θ, d, hθd, hdet, hexp, hsum.trans hsumA⟩

end TwoDimFreeness

/-! ### 2. Exponent Difference and Single-Hyperplane Step Law -/

section ExponentDiff

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The exponent difference `Δ(A, k) = |d₀ - d₁|` of a central multiarrangement `(A, k)` in a
`2`-dimensional vector space (defined canonically via `√((sum)^2 - 4 * prod)` on `multiExponents`,
and `0` outside dimension `2`). -/
@[expose] noncomputable def multiExponentDiff [Module.Finite K V] (A : Finset (ℙ K (Dual K V)))
    (k : ℙ K (Dual K V) → ℕ) : ℕ :=
  Nat.sqrt ((multiExponents A k).sum ^ 2 - 4 * (multiExponents A k).prod)

theorem multiExponentDiff_def [Module.Finite K V] (A : Finset (ℙ K (Dual K V)))
    (k : ℙ K (Dual K V) → ℕ) :
    multiExponentDiff A k =
      Nat.sqrt ((multiExponents A k).sum ^ 2 - 4 * (multiExponents A k).prod) :=
  rfl

/-- If `multiExponents A k = {d₀, d₁}`, then `multiExponentDiff A k = |d₀ - d₁|`. -/
theorem multiExponentDiff_eq_of_degrees [Module.Finite K V] {A : Finset (ℙ K (Dual K V))}
    {k : ℙ K (Dual K V) → ℕ} {d : Fin 2 → ℕ} (hexp : multiExponents A k = Finset.univ.val.map d) :
    multiExponentDiff A k = if d 0 ≤ d 1 then d 1 - d 0 else d 0 - d 1 := by
  have hsum : (multiExponents A k).sum = d 0 + d 1 := by
    rw [hexp, ← Finset.sum_eq_multiset_sum, Fin.sum_univ_two]
  have hprod : (multiExponents A k).prod = d 0 * d 1 := by
    rw [hexp, ← Finset.prod_eq_multiset_prod, Fin.prod_univ_two]
  rw [multiExponentDiff_def, hsum, hprod]
  split_ifs with h
  · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h
    rw [ht]
    have heq : (d 0 + (d 0 + t)) ^ 2 - 4 * (d 0 * (d 0 + t)) = t * t := by
      have h1 : (d 0 + (d 0 + t)) ^ 2 = 4 * (d 0 * (d 0 + t)) + t * t := by ring
      omega
    rw [heq, Nat.sqrt_eq]; omega
  · have h' : d 1 ≤ d 0 := by omega
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h'
    rw [ht]
    have heq : (d 1 + t + d 1) ^ 2 - 4 * ((d 1 + t) * d 1) = t * t := by
      have h1 : (d 1 + t + d 1) ^ 2 = 4 * ((d 1 + t) * d 1) + t * t := by ring
      omega
    rw [heq, Nat.sqrt_eq]; omega

/-- `multiExponentDiff` is invariant under linear equivalences. -/
theorem multiExponentDiff_mapCentral [Module.Finite K V] [AddCommGroup W] [Module K W]
    [Module.Finite K W] (e : V ≃ₗ[K] W) (A : Finset (ℙ K (Dual K V)))
    (k : ℙ K (Dual K V) → ℕ) :
    multiExponentDiff (mapCentral e A) (k ∘ mapDual e.symm) = multiExponentDiff A k := by
  simp only [multiExponentDiff_def, multiExponents_mapCentral]

/-- Over a `2`-dimensional space, `multiExponentDiff A k ≡ ∑ H ∈ A, k H (mod 2)`. -/
theorem multiExponentDiff_add_mod_two_eq_sum [Module.Finite K V] (hdim : finrank K V = 2)
    (A : Finset (ℙ K (Dual K V))) (k : ℙ K (Dual K V) → ℕ) :
    multiExponentDiff A k % 2 = (∑ H ∈ A, k H) % 2 := by
  let e : V ≃ₗ[K] (Fin 2 → K) := (Module.finBasisOfFinrankEq K V hdim).equivFun
  obtain ⟨_, d, _, _, hexp, hsum⟩ := exists_homogeneous_basis_of_finrank_eq_two e A k
  rw [multiExponentDiff_eq_of_degrees hexp, ← hsum]
  split_ifs with h <;> omega

/-- Dirac multiplicity `δ_H` assigning `1` to `H` and `0` elsewhere. -/
@[expose] def singleMulti (H : ℙ K (Dual K V)) [DecidableEq (ℙ K (Dual K V))]
    (H' : ℙ K (Dual K V)) : ℕ :=
  if H' = H then 1 else 0

theorem singleMulti_def (H H' : ℙ K (Dual K V)) [DecidableEq (ℙ K (Dual K V))] :
    singleMulti H H' = if H' = H then 1 else 0 :=
  rfl

private lemma exists_add_single_step_coord
    [DecidableEq (ℙ K (Dual K (Fin 2 → K)))]
    (A : Finset (ℙ K (Dual K (Fin 2 → K)))) (k : ℙ K (Dual K (Fin 2 → K)) → ℕ)
    {H : ℙ K (Dual K (Fin 2 → K))} (hH : H ∈ A) :
    ∃ (d d' : Fin 2 → ℕ),
      multiExponents A k = Finset.univ.val.map d ∧
      multiExponents A (k + singleMulti H) = Finset.univ.val.map d' ∧
      ((d' 0 = d 0 + 1 ∧ d' 1 = d 1) ∨ (d' 0 = d 0 ∧ d' 1 = d 1 + 1)) := by
  obtain ⟨θ, d, hθd, hdet, _⟩ := exists_homogeneous_basis_fin2 A k
  obtain ⟨θ', d', hθ'd, hdet', hdeg'⟩ := ziegler_coord_step A k hH hθd hdet
  have hupd : Function.update k H (k H + 1) = k + singleMulti H := by
    ext J
    by_cases hJH : J = H
    · subst hJH; simp [singleMulti]
    · simp [singleMulti, hJH]
  have hθ'd_upd : ∀ j, θ' j ∈ logDerMultiSubmodule A (k + singleMulti H) ∧
      IsHomogeneousDeriv (θ' j) (d' j) := fun j ↦ by
    rw [← hupd]; exact hθ'd j
  have hdet'_upd : Associated (saitoMatrix θ').det (multiDefiningPoly A (k + singleMulti H)) := by
    rw [← hupd]; exact hdet'
  have h1 : multiExponents A k = Finset.univ.val.map d :=
    multiExponents_eq_of_saitoBasis (LinearEquiv.refl K (Fin 2 → K))
      (θ := θ) (d := d)
      (fun j ↦ by simp only [mapCentral_refl, LinearEquiv.refl_symm, mapDual_refl]; exact hθd j)
      (by simp only [mapCentral_refl, LinearEquiv.refl_symm, mapDual_refl]; exact hdet)
  have h2 : multiExponents A (k + singleMulti H) = Finset.univ.val.map d' :=
    multiExponents_eq_of_saitoBasis (LinearEquiv.refl K (Fin 2 → K))
      (θ := θ') (d := d')
      (fun j ↦ by
        simp only [mapCentral_refl, LinearEquiv.refl_symm, mapDual_refl]; exact hθ'd_upd j)
      (by simp only [mapCentral_refl, LinearEquiv.refl_symm, mapDual_refl]; exact hdet'_upd)
  exact ⟨d, d', h1, h2, hdeg'⟩

/-- **Single-hyperplane step law**: adding `δ_H` for `H ∈ A` changes `multiExponentDiff A k` by
exactly `1`. -/
theorem abs_multiExponentDiff_sub_add_single_eq_one [Module.Finite K V]
    (hdim : finrank K V = 2) (A : Finset (ℙ K (Dual K V))) (k : ℙ K (Dual K V) → ℕ)
    [DecidableEq (ℙ K (Dual K V))] {H : ℙ K (Dual K V)} (hH : H ∈ A) :
    ((multiExponentDiff A (k + singleMulti H) : ℤ) - (multiExponentDiff A k : ℤ) = 1) ∨
      ((multiExponentDiff A k : ℤ) - (multiExponentDiff A (k + singleMulti H) : ℤ) = 1) := by
  classical
  let e : V ≃ₗ[K] (Fin 2 → K) := (Module.finBasisOfFinrankEq K V hdim).equivFun
  have hH' : mapDual e H ∈ mapCentral e A := (mem_mapCentral_iff_exists e).mpr ⟨H, hH, rfl⟩
  obtain ⟨d, d', hd, hd', hstep⟩ :=
    exists_add_single_step_coord (mapCentral e A) (k ∘ mapDual e.symm) hH'
  have hcomp : (k + singleMulti H) ∘ mapDual e.symm =
      (k ∘ mapDual e.symm) + singleMulti (mapDual e H) := by
    ext J
    simp only [Function.comp_apply, Pi.add_apply, singleMulti]
    by_cases hJ : J = mapDual e H
    · subst hJ; have : mapDual e.symm (mapDual e H) = H := by simp [← mapDual_symm]
      simp [this]
    · have hne : mapDual e.symm J ≠ H := fun h ↦ hJ (by
        rw [← h, ← mapDual_symm, Equiv.apply_symm_apply])
      simp [hJ, hne]
  have hdiff1 : multiExponentDiff A k =
      if d 0 ≤ d 1 then d 1 - d 0 else d 0 - d 1 := by
    rw [← multiExponentDiff_mapCentral e A k]
    exact multiExponentDiff_eq_of_degrees hd
  have hdiff2 : multiExponentDiff A (k + singleMulti H) =
      if d' 0 ≤ d' 1 then d' 1 - d' 0 else d' 0 - d' 1 := by
    rw [← multiExponentDiff_mapCentral e A (k + singleMulti H), hcomp]
    exact multiExponentDiff_eq_of_degrees hd'
  rw [hdiff1, hdiff2]
  rcases hstep with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0, h1]
    split_ifs with ha hb <;> omega
  · rw [h0, h1]
    split_ifs with ha hb <;> omega

/-- When `multiExponentDiff A k = 0`, adding `δ_H` yields `multiExponentDiff A (k + δ_H) = 1`. -/
theorem multiExponentDiff_add_single_eq_one_of_eq_zero [Module.Finite K V]
    (hdim : finrank K V = 2) {A : Finset (ℙ K (Dual K V))} {k : ℙ K (Dual K V) → ℕ}
    {H : ℙ K (Dual K V)} [DecidableEq (ℙ K (Dual K V))] (hH : H ∈ A)
    (h0 : multiExponentDiff A k = 0) :
    multiExponentDiff A (k + singleMulti H) = 1 := by
  rcases abs_multiExponentDiff_sub_add_single_eq_one hdim A k hH with h | h <;> omega

/-- When `multiExponentDiff A k = 0` and `1 ≤ k H` with `H ∈ A`, subtracting `δ_H` yields
`multiExponentDiff A (fun J ↦ if J = H then k J - 1 else k J) = 1`. -/
theorem multiExponentDiff_sub_single_eq_one_of_eq_zero [Module.Finite K V]
    (hdim : finrank K V = 2) {A : Finset (ℙ K (Dual K V))} {k : ℙ K (Dual K V) → ℕ}
    {H : ℙ K (Dual K V)} [DecidableEq (ℙ K (Dual K V))] (hH : H ∈ A) (hkH : 1 ≤ k H)
    (h0 : multiExponentDiff A k = 0) :
    multiExponentDiff A (fun J ↦ if J = H then k J - 1 else k J) = 1 := by
  let k' : ℙ K (Dual K V) → ℕ := fun J ↦ if J = H then k J - 1 else k J
  have hk_eq : k' + singleMulti H = k := by
    ext J
    by_cases hJ : J = H
    · subst hJ
      change k' J + singleMulti J J = k J
      simp only [k', singleMulti, ↓reduceIte]
      exact Nat.sub_add_cancel hkH
    · change k' J + singleMulti H J = k J
      simp only [k', singleMulti, hJ, ↓reduceIte, add_zero]
  have hstep := abs_multiExponentDiff_sub_add_single_eq_one hdim A k' hH
  rw [hk_eq, h0] at hstep
  rcases hstep with h | h
  · exfalso; omega
  · exact Nat.cast_injective (show (multiExponentDiff A k' : ℤ) = (1 : ℤ) by omega)

/-- For any homogeneous Saito basis `(θ, d)` of `D(A, k)` on `Fin 2 → K`, `min (d 0) (d 1) ≤ e`
holds if and only if `D(A, k)` contains a nonzero homogeneous derivation of degree `e`. -/
theorem min_deg_le_iff_exists_deriv_fin2
    (A : Finset (ℙ K (Dual K (Fin 2 → K)))) (k : ℙ K (Dual K (Fin 2 → K)) → ℕ)
    {θ : Fin 2 → Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)} {d : Fin 2 → ℕ}
    (hθ : ∀ j, θ j ∈ logDerMultiSubmodule A k ∧ IsHomogeneousDeriv (θ j) (d j))
    (hdet : Associated (saitoMatrix θ).det (multiDefiningPoly A k))
    (e : ℕ) :
    min (d 0) (d 1) ≤ e ↔
      ∃ η ∈ logDerMultiSubmodule A k, η ≠ 0 ∧ IsHomogeneousDeriv η e := by
  have hspan : Submodule.span (MvPolynomial (Fin 2) K) (Set.range θ) =
      logDerMultiSubmodule A k :=
    multi_saito_criterion_span.mpr ⟨fun j ↦ (hθ j).1, hdet⟩
  have hli : LinearIndependent (MvPolynomial (Fin 2) K) θ :=
    linearIndependent_of_det_saitoMatrix_ne_zero fun h0 ↦ multiDefiningPoly_ne_zero A k (by
      obtain ⟨u, hu⟩ := hdet; rw [h0, zero_mul] at hu; exact hu.symm)
  have hθ_ne : ∀ j, θ j ≠ 0 := fun j h0 ↦ hli.ne_zero j h0
  constructor
  · intro hmin
    have hex : ∃ j : Fin 2, d j ≤ e := by
      rcases le_or_gt (d 0) (d 1) with h01 | h10
      · exact ⟨0, by rw [min_eq_left h01] at hmin; exact hmin⟩
      · exact ⟨1, by rw [min_eq_right h10.le] at hmin; exact hmin⟩
    obtain ⟨j, hj⟩ := hex
    refine ⟨(X 0 ^ (e - d j) : MvPolynomial (Fin 2) K) • θ j,
      (logDerMultiSubmodule A k).smul_mem _ (hθ j).1, ?_, ?_⟩
    · intro h0
      have hX0 := congrArg (fun D ↦ D (X 0)) h0
      have hX1 := congrArg (fun D ↦ D (X 1)) h0
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, zero_apply,
        mul_eq_zero, pow_eq_zero_iff', MvPolynomial.X_ne_zero, false_and, false_or] at hX0 hX1
      exact hθ_ne j (deriv_ext_X fun i ↦ by fin_cases i <;> assumption)
    · have hhomX : (X 0 ^ (e - d j) : MvPolynomial (Fin 2) K).IsHomogeneous (e - d j) := by
        simpa using (MvPolynomial.isHomogeneous_X K (0 : Fin 2)).pow (e - d j)
      simpa [Nat.sub_add_cancel hj] using isHomogeneousDeriv_smul hhomX (hθ j).2
  · rintro ⟨η, hη_mem, hη_ne, hη_hom⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (MvPolynomial (Fin 2) K)).mp
      (hspan.symm ▸ hη_mem)
    rw [Fin.sum_univ_two] at hc
    by_contra hlt
    have he0 : e < d 0 := by omega
    have he1 : e < d 1 := by omega
    have hcomp_zero : ∀ (j i : Fin 2), e < d j →
        MvPolynomial.homogeneousComponent e (c j * θ j (X i)) = 0 := by
      intro j i hj
      have hsum_c : c j * θ j (X i) =
          ∑ r ∈ Finset.range ((c j).totalDegree + 1),
            MvPolynomial.homogeneousComponent r (c j) * θ j (X i) := by
        conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent (φ := c j)]
        rw [Finset.sum_mul]
      rw [hsum_c, map_sum]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [MvPolynomial.homogeneousComponent_of_mem
        ((MvPolynomial.homogeneousComponent_isHomogeneous r (c j)).mul
          ((isHomogeneousDeriv_iff.mp (hθ j).2) i))]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    have hzero : ∀ i : Fin 2, η (X i) = 0 := by
      intro i
      have hid := congrArg (MvPolynomial.homogeneousComponent e)
        (congrArg (fun D ↦ D (X i)) hc)
      rw [MvPolynomial.homogeneousComponent_of_mem ((isHomogeneousDeriv_iff.mp hη_hom) i),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), add_apply,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, map_add, hcomp_zero 0 i he0, hcomp_zero 1 i he1, add_zero] at hid
      exact hid.symm
    exact hη_ne (deriv_ext_X hzero)

/-- In a `2`-dimensional vector space with `2 ≤ ∑ H ∈ A, k H`, `2 ≤ Δ(A, k)` holds if and only
if there exists a nonzero homogeneous derivation `θ ∈ D(A, k)` of degree `|k| / 2 - 1`. -/
theorem two_le_multiExponentDiff_iff_exists_deriv [Module.Finite K V]
    (e : V ≃ₗ[K] (Fin 2 → K)) {A : Finset (ℙ K (Dual K V))} {k : ℙ K (Dual K V) → ℕ}
    (hsum2 : 2 ≤ ∑ H ∈ A, k H) :
    2 ≤ multiExponentDiff A k ↔
      ∃ θ ∈ logDerMultiSubmodule (mapCentral e A) (k ∘ mapDual e.symm),
        θ ≠ 0 ∧ IsHomogeneousDeriv θ ((∑ H ∈ A, k H) / 2 - 1) := by
  obtain ⟨θ, d, hθd, hdet, hexp, hsum⟩ := exists_homogeneous_basis_of_finrank_eq_two e A k
  rw [multiExponentDiff_eq_of_degrees hexp,
    ← min_deg_le_iff_exists_deriv_fin2 (mapCentral e A) (k ∘ mapDual e.symm) hθd hdet
      ((∑ H ∈ A, k H) / 2 - 1)]
  rw [← hsum] at hsum2
  rw [← hsum]
  split_ifs with h <;> omega

/-- When `∑ H ∈ A, k H = 2 * e + 2` is even, `Δ(A, k) = 0` holds if and only if there is no
nonzero homogeneous derivation `θ ∈ D(A, k)` of degree `e`. -/
theorem multiExponentDiff_eq_zero_iff_not_exists_deriv [Module.Finite K V]
    (e_lin : V ≃ₗ[K] (Fin 2 → K)) {A : Finset (ℙ K (Dual K V))} {k : ℙ K (Dual K V) → ℕ}
    {e : ℕ} (hsum : ∑ H ∈ A, k H = 2 * e + 2) :
    multiExponentDiff A k = 0 ↔
      ¬ ∃ θ ∈ logDerMultiSubmodule (mapCentral e_lin A) (k ∘ mapDual e_lin.symm),
        θ ≠ 0 ∧ IsHomogeneousDeriv θ e := by
  have hmod := multiExponentDiff_add_mod_two_eq_sum (by simpa using e_lin.finrank_eq) A k
  rw [hsum] at hmod
  have htwo := two_le_multiExponentDiff_iff_exists_deriv e_lin (A := A) (k := k) (by omega)
  have heq : (∑ H ∈ A, k H) / 2 - 1 = e := by omega
  rw [heq] at htwo
  rw [← htwo]
  constructor
  · intro h0 hge; omega
  · intro hnot
    have hlt : multiExponentDiff A k < 2 := Nat.lt_of_not_le hnot
    omega

end ExponentDiff

end HyperplaneArrangement
