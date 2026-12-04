/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperplaneArrangement.Multiarrangement

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Homogenization of Affine Derivations and Freeness of Coned Arrangements

Develops polynomial and derivation homogenization from `Fin ℓ → K` to `Fin (ℓ + 1) → K` over an
arbitrary field `K`, proving that a highest-degree leading-term affine Saito basis homogenizes
together with the Euler derivation to a homogeneous Saito basis of the projective cone `cone A`,
and exhibiting a `3`-line affine arrangement with a free affine logarithmic derivation module whose
projective cone in `Fin 3 → K` is not free over any field `K`.

## Main declarations

* `homogenizePoly`, `isHomogeneous_homogenizePoly`, `homogenizePoly_of_isHomogeneous`,
  `homogenizePoly_mul`, `homogenizePoly_affinePoly_one`.
* `homogenizeDeriv`, `isHomogeneousDeriv_homogenizeDeriv`,
  `homogenizeDeriv_mem_logDerSubmodule_coneCoord`.
* `card_coneCoord_eq_of_pairwiseNonAssocAffine`, `saitoBasis_coneCoord_of_affine_leading`,
  `isFreeCentral_cone_of_affine_leading`, `exponents_cone_of_affine_leading`.
* `genericThreeLinesAffine`, `isNonzeroAffine_genericThreeLinesAffine`,
  `pairwiseNonAssocAffine_genericThreeLinesAffine`, `genericThreeLinesBasisDeriv`,
  `genericThreeLinesBasisDeriv_mem_logDerAffineSubmodule`,
  `det_saitoMatrix_genericThreeLinesBasisDeriv`,
  `span_genericThreeLinesBasisDeriv_eq_logDerAffineSubmodule`,
  `linearIndependent_genericThreeLinesBasisDeriv`, `genericThreeLinesAffineBasis`,
  `det_saitoMatrix_homogenize_genericThreeLinesBasisDeriv`,
  `not_isFreeCentral_cone_genericThreeLinesAffine`.
-/

public section

namespace HyperplaneArrangement

open scoped LinearAlgebra.Projectivization Finset
open Module (Dual)
open MvPolynomial (C X homogeneousComponent)
open PaperLib.Projectivization (hyperplane_mk hyperplane_injective)

section Homogenization
variable {K : Type*} [Field K] {ℓ : ℕ}

private lemma sum_range_homogeneousComponent_of_le (f : MvPolynomial (Fin ℓ) K) (d : ℕ)
    (hf : f.totalDegree ≤ d) :
    f = ∑ r ∈ Finset.range (d + 1), homogeneousComponent r f := by
  rw [← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hf 1))]
  · exact (MvPolynomial.sum_homogeneousComponent (φ := f)).symm
  · intro r _ hr; rw [Finset.mem_range] at hr
    exact MvPolynomial.homogeneousComponent_eq_zero r f (by omega)

/-- Degree-`d` homogenization of `p : MvPolynomial (Fin ℓ) K` into `MvPolynomial (Fin (ℓ + 1)) K`
using `X (Fin.last ℓ)` as the homogenizing variable. -/
noncomputable def homogenizePoly (d : ℕ) (p : MvPolynomial (Fin ℓ) K) :
    MvPolynomial (Fin (ℓ + 1)) K :=
  ∑ m ∈ Finset.range (d + 1),
    MvPolynomial.rename Fin.castSucc (homogeneousComponent m p) * X (Fin.last ℓ) ^ (d - m)

lemma homogenizePoly_def (d : ℕ) (p : MvPolynomial (Fin ℓ) K) :
    homogenizePoly d p = ∑ m ∈ Finset.range (d + 1),
      MvPolynomial.rename Fin.castSucc (homogeneousComponent m p) * X (Fin.last ℓ) ^ (d - m) := by
  rfl

/-- `homogenizePoly d p` is homogeneous of degree `d`. -/
theorem isHomogeneous_homogenizePoly (d : ℕ) (p : MvPolynomial (Fin ℓ) K) :
    (homogenizePoly d p).IsHomogeneous d := by
  rw [homogenizePoly_def]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
  rw [Finset.mem_range] at hm
  have h1 := (MvPolynomial.homogeneousComponent_isHomogeneous m p).rename_isHomogeneous
    (f := (Fin.castSucc : Fin ℓ → Fin (ℓ + 1)))
  have h2 : ((X (Fin.last ℓ) : MvPolynomial (Fin (ℓ + 1)) K) ^ (d - m)).IsHomogeneous (d - m) := by
    simpa [one_mul] using (MvPolynomial.isHomogeneous_X K (Fin.last ℓ)).pow (d - m)
  simpa [Nat.add_sub_of_le (Nat.lt_succ_iff.mp hm)] using h1.mul h2

/-- `homogenizePoly d` is additive in the polynomial argument. -/
theorem homogenizePoly_add (d : ℕ) (p q : MvPolynomial (Fin ℓ) K) :
    homogenizePoly d (p + q) = homogenizePoly d p + homogenizePoly d q := by
  simp only [homogenizePoly_def, map_add, add_mul, Finset.sum_add_distrib]

/-- `homogenizePoly d` commutes with `K`-scalar multiplication. -/
theorem homogenizePoly_smul (d : ℕ) (c : K) (p : MvPolynomial (Fin ℓ) K) :
    homogenizePoly d (c • p) = c • homogenizePoly d p := by
  simp only [homogenizePoly_def, map_smul, smul_mul_assoc, Finset.smul_sum]

@[simp, grind =] theorem homogenizePoly_zero (d : ℕ) :
    homogenizePoly d (0 : MvPolynomial (Fin ℓ) K) = 0 := by simp [homogenizePoly_def]

/-- For `p` homogeneous of degree `m ≤ d`, `homogenizePoly d p` multiplies `p` (in the first `ℓ`
variables) by `X (Fin.last ℓ) ^ (d - m)`. -/
theorem homogenizePoly_of_isHomogeneous {m d : ℕ} (hmd : m ≤ d)
    {p : MvPolynomial (Fin ℓ) K} (hp : p.IsHomogeneous m) :
    homogenizePoly d p = MvPolynomial.rename Fin.castSucc p * X (Fin.last ℓ) ^ (d - m) := by
  rw [homogenizePoly_def, Finset.sum_eq_single m]
  · rw [MvPolynomial.homogeneousComponent_of_mem hp, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · intro r _ hrm
    rw [MvPolynomial.homogeneousComponent_of_mem hp,
      ite_eq_right_iff.mpr fun h ↦ absurd h hrm, map_zero, zero_mul]
  · intro hm; exact (hm (Finset.mem_range.mpr (Nat.lt_succ_of_le hmd))).elim

/-- Multiplicativity of polynomial homogenization under degree bounds `p.totalDegree ≤ d₁` and
`q.totalDegree ≤ d₂`. -/
theorem homogenizePoly_mul {d₁ d₂ : ℕ} {p q : MvPolynomial (Fin ℓ) K}
    (hp : p.totalDegree ≤ d₁) (hq : q.totalDegree ≤ d₂) :
    homogenizePoly (d₁ + d₂) (p * q) = homogenizePoly d₁ p * homogenizePoly d₂ q := by
  have hhom_sum : ∀ (d : ℕ) (s : Finset ℕ) (g : ℕ → MvPolynomial (Fin ℓ) K),
      homogenizePoly d (∑ m ∈ s, g m) = ∑ m ∈ s, homogenizePoly d (g m) := fun d s g ↦ by
    classical induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, homogenizePoly_add, ih]
  conv_lhs => rw [sum_range_homogeneousComponent_of_le p d₁ hp,
    sum_range_homogeneousComponent_of_le q d₂ hq, Finset.sum_mul]
  simp_rw [Finset.mul_sum, hhom_sum]
  conv_rhs => rw [sum_range_homogeneousComponent_of_le p d₁ hp,
    sum_range_homogeneousComponent_of_le q d₂ hq]
  simp_rw [hhom_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun n hn ↦ ?_
  rw [Finset.mem_range] at hm hn
  have hm' : m ≤ d₁ := Nat.lt_succ_iff.mp hm; have hn' : n ≤ d₂ := Nat.lt_succ_iff.mp hn
  rw [homogenizePoly_of_isHomogeneous (Nat.add_le_add hm' hn')
    ((MvPolynomial.homogeneousComponent_isHomogeneous m p).mul
      (MvPolynomial.homogeneousComponent_isHomogeneous n q)),
    homogenizePoly_of_isHomogeneous hm' (MvPolynomial.homogeneousComponent_isHomogeneous m p),
    homogenizePoly_of_isHomogeneous hn' (MvPolynomial.homogeneousComponent_isHomogeneous n q),
    map_mul, show d₁ + d₂ - (m + n) = (d₁ - m) + (d₂ - n) by omega, pow_add]
  ring

/-- Degree-`1` homogenization of `affinePoly h` matches the transported `coneForm h`. -/
theorem homogenizePoly_affinePoly_one (h : Dual K (Fin ℓ → K) × K) :
    homogenizePoly 1 (affinePoly h) =
      linearPoly ((coneForm h).comp (snocLinearEquiv K ℓ).symm.toLinearMap) := by
  have hcomp0 : homogeneousComponent 0 (affinePoly h) = -C h.2 := by
    rw [affinePoly_def, map_sub,
      MvPolynomial.homogeneousComponent_of_mem (isHomogeneous_linearPoly h.1),
      MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_C _ _)]; simp
  have hcomp1 : homogeneousComponent 1 (affinePoly h) = linearPoly h.1 := by
    rw [affinePoly_def, map_sub,
      MvPolynomial.homogeneousComponent_of_mem (isHomogeneous_linearPoly h.1),
      MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_C _ _)]; simp
  have hren : MvPolynomial.rename Fin.castSucc (linearPoly h.1) - C h.2 * X (Fin.last ℓ) =
      linearPoly ((coneForm h).comp (snocLinearEquiv K ℓ).symm.toLinearMap) := by
    classical
    rw [linearPoly_def, map_sum, linearPoly_def, Fin.sum_univ_castSucc, sub_eq_add_neg]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) ?_
    · rw [map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X]
      have hinit : Fin.init (Pi.single i.castSucc (1 : K) : Fin (ℓ + 1) → K) =
          Pi.single i (1 : K) := by ext j; simp [Fin.init, Pi.single_apply]
      simp [snocLinearEquiv_symm_apply, coneForm_apply, hinit]
    · have hz : Fin.init (Pi.single (Fin.last ℓ) (1 : K) : Fin (ℓ + 1) → K) = 0 := by
        ext i; simp [Fin.init]
      simp [snocLinearEquiv_symm_apply, coneForm_apply, hz]
  rw [homogenizePoly_def, Finset.sum_range_succ, Finset.sum_range_one, hcomp0, hcomp1,
    pow_one, pow_zero, mul_one, map_neg, MvPolynomial.rename_C, neg_mul, ← hren]
  ring

/-- Homogenization of a `K`-derivation `θ` at degree `d` into `MvPolynomial (Fin (ℓ + 1)) K`,
acting on `X i.castSucc` by `homogenizePoly d (θ (X i))` and annihilating `X (Fin.last ℓ)`. -/
noncomputable def homogenizeDeriv (d : ℕ)
    (θ : Derivation K (MvPolynomial (Fin ℓ) K) (MvPolynomial (Fin ℓ) K)) :
    Derivation K (MvPolynomial (Fin (ℓ + 1)) K) (MvPolynomial (Fin (ℓ + 1)) K) :=
  coordDeriv (Fin.lastCases 0 fun i ↦ homogenizePoly d (θ (X i)))

lemma homogenizeDeriv_def (d : ℕ)
    (θ : Derivation K (MvPolynomial (Fin ℓ) K) (MvPolynomial (Fin ℓ) K)) :
    homogenizeDeriv d θ = coordDeriv (Fin.lastCases 0 fun i ↦ homogenizePoly d (θ (X i))) := by rfl

@[simp, grind =] theorem homogenizeDeriv_castSucc (d : ℕ)
    (θ : Derivation K (MvPolynomial (Fin ℓ) K) (MvPolynomial (Fin ℓ) K)) (i : Fin ℓ) :
    homogenizeDeriv d θ (X i.castSucc) = homogenizePoly d (θ (X i)) := by simp [homogenizeDeriv_def]

@[simp, grind =] theorem homogenizeDeriv_last (d : ℕ)
    (θ : Derivation K (MvPolynomial (Fin ℓ) K) (MvPolynomial (Fin ℓ) K)) :
    homogenizeDeriv d θ (X (Fin.last ℓ)) = 0 := by simp [homogenizeDeriv_def]

@[simp] theorem homogenizeDeriv_zero (d : ℕ) :
    homogenizeDeriv d (0 : Derivation K (MvPolynomial (Fin ℓ) K) (MvPolynomial (Fin ℓ) K)) = 0 :=
  deriv_ext_X (Fin.lastCases (by simp) fun i ↦ by simp)

/-- `homogenizeDeriv d θ` is homogeneous of degree `d`. -/
theorem isHomogeneousDeriv_homogenizeDeriv (d : ℕ)
    (θ : Derivation K (MvPolynomial (Fin ℓ) K) (MvPolynomial (Fin ℓ) K)) :
    IsHomogeneousDeriv (homogenizeDeriv d θ) d :=
  isHomogeneousDeriv_iff.mpr <| Fin.lastCases (by simp [MvPolynomial.isHomogeneous_zero])
    (fun i ↦ by rw [homogenizeDeriv_castSucc]; exact isHomogeneous_homogenizePoly d _)

private lemma homogenizeDeriv_apply_homogenizePoly_affinePoly (d : ℕ)
    (θ : Derivation K (MvPolynomial (Fin ℓ) K) (MvPolynomial (Fin ℓ) K))
    (h : Dual K (Fin ℓ → K) × K) :
    homogenizeDeriv d θ (homogenizePoly 1 (affinePoly h)) =
      homogenizePoly d (θ (affinePoly h)) := by
  classical
  rw [homogenizePoly_affinePoly_one, deriv_apply_linearPoly, Fin.sum_univ_castSucc,
    homogenizeDeriv_last, mul_zero, add_zero, deriv_apply_affinePoly, deriv_apply_linearPoly]
  have hsum_hom : homogenizePoly d (∑ i : Fin ℓ, C (h.1 (Pi.single i 1)) * θ (X i)) =
      ∑ i : Fin ℓ, C (h.1 (Pi.single i 1)) * homogenizePoly d (θ (X i)) := by
    induction (Finset.univ : Finset (Fin ℓ)) using Finset.cons_induction with
    | empty => simp
    | cons i s _ ih =>
      rw [Finset.sum_cons, Finset.sum_cons, homogenizePoly_add, ih,
        ← MvPolynomial.smul_eq_C_mul, homogenizePoly_smul, MvPolynomial.smul_eq_C_mul]
  rw [hsum_hom]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [homogenizeDeriv_castSucc]
  have hinit : Fin.init (Pi.single i.castSucc (1 : K) : Fin (ℓ + 1) → K) = Pi.single i (1 : K) := by
    ext j; simp [Fin.init, Pi.single_apply]
  simp [snocLinearEquiv_symm_apply, coneForm_apply, hinit]

private lemma mem_logDerSubmodule_coneCoord_iff {ι : Type*} [Fintype ι]
    {A : ι → ((Fin ℓ → K) →ₗ[K] K) × K}
    {η : Derivation K (MvPolynomial (Fin (ℓ + 1)) K) (MvPolynomial (Fin (ℓ + 1)) K)} :
    η ∈ logDerSubmodule (coneCoord A) ↔
      X (Fin.last ℓ) ∣ η (X (Fin.last ℓ)) ∧
        ∀ i : ι, (A i).1 ≠ 0 →
          homogenizePoly 1 (affinePoly (A i)) ∣ η (homogenizePoly 1 (affinePoly (A i))) := by
  have hne_inf : (LinearMap.snd K (Fin ℓ → K) K).comp
      (snocLinearEquiv K ℓ).symm.toLinearMap ≠ 0 := fun h0 ↦ by
    have := LinearMap.congr_fun h0 (Pi.single (Fin.last ℓ) (1 : K)); simp at this
  have hmk_inf : Projectivization.mk K ((LinearMap.snd K (Fin ℓ → K) K).comp
      (snocLinearEquiv K ℓ).symm.toLinearMap) hne_inf =
      mapDual (snocLinearEquiv K ℓ) (infHyperplane K (Fin ℓ → K)) := by
    apply hyperplane_injective; ext x
    rw [hyperplane_mk, hyperplane_mapDual, Submodule.mem_map_equiv,
      hyperplane_infHyperplane, LinearMap.mem_ker, LinearMap.mem_ker]; rfl
  have hlin_inf : linearPoly ((LinearMap.snd K (Fin ℓ → K) K).comp
      (snocLinearEquiv K ℓ).symm.toLinearMap) = X (Fin.last ℓ) := by
    rw [← linearPoly_proj (K := K) (Fin.last ℓ)]; congr 1
    ext x; simp [snocLinearEquiv_symm_apply]
  have hdvd_inf : X (Fin.last ℓ) ∣ η (X (Fin.last ℓ)) ↔
      linearPoly (mapDual (snocLinearEquiv K ℓ) (infHyperplane K (Fin ℓ → K))).rep ∣
        η (linearPoly (mapDual (snocLinearEquiv K ℓ) (infHyperplane K (Fin ℓ → K))).rep) := by
    rw [← hlin_inf, dvd_deriv_linearPoly_iff_of_mk_eq hne_inf hmk_inf]
  have hdvd_i : ∀ (i : ι) (hi : (A i).1 ≠ 0),
      homogenizePoly 1 (affinePoly (A i)) ∣ η (homogenizePoly 1 (affinePoly (A i))) ↔
        linearPoly (mapDual (snocLinearEquiv K ℓ)
          (Projectivization.mk K (coneForm (A i)) (coneForm_ne_zero hi))).rep ∣
          η (linearPoly (mapDual (snocLinearEquiv K ℓ)
            (Projectivization.mk K (coneForm (A i)) (coneForm_ne_zero hi))).rep) := fun i hi ↦ by
    have hne : (coneForm (A i)).comp (snocLinearEquiv K ℓ).symm.toLinearMap ≠ 0 :=
      (LinearEquiv.map_ne_zero_iff (snocLinearEquiv K ℓ).symm.dualMap).mpr (coneForm_ne_zero hi)
    have hmk : Projectivization.mk K ((coneForm (A i)).comp
        (snocLinearEquiv K ℓ).symm.toLinearMap) hne = mapDual (snocLinearEquiv K ℓ)
          (Projectivization.mk K (coneForm (A i)) (coneForm_ne_zero hi)) := by rw [mapDual_mk]; rfl
    rw [homogenizePoly_affinePoly_one, dvd_deriv_linearPoly_iff_of_mk_eq hne hmk]
  rw [mem_logDerSubmodule_iff]; constructor
  · intro h; refine ⟨hdvd_inf.mpr (h _ ?_), fun i hi ↦ (hdvd_i i hi).mpr (h _ ?_)⟩
    · rw [coneCoord_def]; exact (mem_mapCentral_iff_exists _).mpr ⟨_, infHyperplane_mem_cone _, rfl⟩
    · rw [coneCoord_def]
      exact (mem_mapCentral_iff_exists _).mpr ⟨_, mem_cone_iff.mpr (Or.inr ⟨i, hi, rfl⟩), rfl⟩
  · rintro ⟨h1, h2⟩ H hH
    rw [coneCoord_def, mem_mapCentral_iff_exists] at hH; obtain ⟨J, hJ, rfl⟩ := hH
    rcases mem_cone_iff.mp hJ with rfl | ⟨i, hi, rfl⟩
    · exact hdvd_inf.mp h1
    · exact (hdvd_i i hi).mp (h2 i hi)

/-- Homogenizing an affine logarithmic derivation of `A` at any degree bound `d` yields a
central logarithmic derivation of `coneCoord A`. -/
theorem homogenizeDeriv_mem_logDerSubmodule_coneCoord {ι : Type*} [Fintype ι]
    {A : ι → ((Fin ℓ → K) →ₗ[K] K) × K}
    {θ : Derivation K (MvPolynomial (Fin ℓ) K) (MvPolynomial (Fin ℓ) K)} {d : ℕ}
    (hθ : θ ∈ logDerAffineSubmodule A) (hdeg : ∀ i : Fin ℓ, (θ (X i)).totalDegree ≤ d) :
    homogenizeDeriv d θ ∈ logDerSubmodule (coneCoord A) := by
  classical
  refine mem_logDerSubmodule_coneCoord_iff.mpr ⟨by simp, fun i hi ↦ ?_⟩
  rw [homogenizeDeriv_apply_homogenizePoly_affinePoly]
  obtain ⟨q, hq⟩ := (mem_logDerAffineSubmodule_iff.mp hθ) i
  by_cases hq0 : q = 0
  · rw [hq, hq0, mul_zero, homogenizePoly_zero]; exact dvd_zero _
  · have hθ_deg : (θ (affinePoly (A i))).totalDegree ≤ d := by
      rw [deriv_apply_affinePoly, deriv_apply_linearPoly]
      exact MvPolynomial.totalDegree_finsetSum_le fun j _ ↦
        (MvPolynomial.totalDegree_mul _ _).trans (by simp [hdeg j])
    have htd : (affinePoly (A i)).totalDegree + q.totalDegree ≤ d := by
      rw [← MvPolynomial.totalDegree_mul_of_isDomain (affinePoly_ne_zero_of_ne_zero hi) hq0, ← hq]
      exact hθ_deg
    rw [totalDegree_affinePoly_of_ne_zero hi] at htd
    rw [hq, show d = 1 + (d - 1) by omega,
      homogenizePoly_mul (totalDegree_affinePoly_of_ne_zero hi).le (by omega)]
    exact dvd_mul_right _ _

/-- Under `IsNonzeroAffine A` and `PairwiseNonAssocAffine A`, `coneCoord A` has cardinality
`Fintype.card ι + 1`. -/
theorem card_coneCoord_eq_of_pairwiseNonAssocAffine {ι : Type*} [Fintype ι]
    {A : ι → ((Fin ℓ → K) →ₗ[K] K) × K} (hA : IsNonzeroAffine A)
    (hpair : PairwiseNonAssocAffine A) : (coneCoord A).card = Fintype.card ι + 1 := by
  classical
  have hA' := (isNonzeroAffine_def _).mp hA
  rw [card_coneCoord, cone_def A]
  let f : {i : ι // (A i).1 ≠ 0} → ℙ K (Dual K ((Fin ℓ → K) × K)) :=
    fun i ↦ Projectivization.mk K (coneForm (A i.1)) (coneForm_ne_zero i.2)
  have hnot : infHyperplane K (Fin ℓ → K) ∉ Finset.univ.image f := by
    rw [Finset.mem_image]; rintro ⟨i, -, hi⟩; exact mk_coneForm_ne_infHyperplane i.2 hi
  have hinj : Function.Injective f := fun i j hij ↦ by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp hij
    apply Subtype.ext; by_contra hne
    refine ((pairwiseNonAssocAffine_def _).mp hpair) (Ne.symm hne)
      (associated_affinePoly_iff.mpr ⟨c, Prod.ext ?_ ?_⟩)
    · refine LinearMap.ext fun v ↦ ?_
      have hv := LinearMap.congr_fun hc (v, 0); simpa [coneForm_apply] using hv.symm
    · have hv := LinearMap.congr_fun hc (0, -1)
      simpa [coneForm_apply, Units.smul_def, smul_eq_mul] using hv.symm
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_congr (Equiv.subtypeUnivEquiv hA')]

/-- **Coned Freeness Theorem** (Saito basis): homogenizing `θ` together with `eulerDeriv` gives a
homogeneous Saito basis of `logDerSubmodule (coneCoord A)`. -/
theorem saitoBasis_coneCoord_of_affine_leading {ι : Type*} [Fintype ι]
    {A : ι → ((Fin ℓ → K) →ₗ[K] K) × K} (hA : IsNonzeroAffine A)
    (hpair : PairwiseNonAssocAffine A)
    {θ : Fin ℓ → Derivation K (MvPolynomial (Fin ℓ) K) (MvPolynomial (Fin ℓ) K)} {d : Fin ℓ → ℕ}
    (hθ : ∀ j, θ j ∈ logDerAffineSubmodule A)
    (hdeg : ∀ i j : Fin ℓ, (θ j (X i)).totalDegree ≤ d j)
    (hlead : (saitoMatrix fun j ↦ homogComponentDeriv (d j) (θ j)).det ≠ 0)
    (hsum : ∑ j : Fin ℓ, d j = Fintype.card ι) :
    let θ' : Fin (ℓ + 1) →
        Derivation K (MvPolynomial (Fin (ℓ + 1)) K) (MvPolynomial (Fin (ℓ + 1)) K) :=
      Fin.snoc (fun j ↦ homogenizeDeriv (d j) (θ j)) (eulerDeriv K (Fin (ℓ + 1)))
    (∀ j, θ' j ∈ logDerSubmodule (coneCoord A) ∧
        IsHomogeneousDeriv (θ' j) (Fin.snoc (α := fun _ ↦ ℕ) d 1 j)) ∧
      Associated (saitoMatrix θ').det (definingPoly (coneCoord A)) := by
  intro θ'
  have hθ' : ∀ j, θ' j ∈ logDerSubmodule (coneCoord A) ∧
      IsHomogeneousDeriv (θ' j) (Fin.snoc (α := fun _ ↦ ℕ) d 1 j) := by
    refine Fin.lastCases ?_ fun j ↦ ?_
    · dsimp only [θ']; rw [Fin.snoc_last (α := fun _ ↦ _), Fin.snoc_last (α := fun _ ↦ ℕ)]
      exact ⟨eulerDeriv_mem_logDerSubmodule _, isHomogeneousDeriv_eulerDeriv⟩
    · dsimp only [θ']; rw [Fin.snoc_castSucc (α := fun _ ↦ _), Fin.snoc_castSucc (α := fun _ ↦ ℕ)]
      exact ⟨homogenizeDeriv_mem_logDerSubmodule_coneCoord (hθ j) (fun i ↦ hdeg i j),
        isHomogeneousDeriv_homogenizeDeriv (d j) (θ j)⟩
  refine ⟨hθ', (associated_det_saitoMatrix_iff_of_homogeneous (fun j ↦ (hθ' j).1)
    (fun j ↦ (hθ' j).2)).mpr ⟨?_, ?_⟩⟩
  · let M : Matrix (Fin ℓ) (Fin ℓ) (MvPolynomial (Fin (ℓ + 1)) K) :=
      Matrix.of fun i j ↦ homogenizePoly (d j) (θ j (X i))
    let e_sum : Fin ℓ ⊕ Fin 1 ≃ Fin (ℓ + 1) :=
      { toFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last ℓ)
        invFun := Fin.lastCases (Sum.inr 0) Sum.inl
        left_inv := by rintro (i | j) <;> simp [Fin.fin_one_eq_zero]
        right_inv := Fin.lastCases (by simp) (fun i ↦ by simp) }
    have hsub : (saitoMatrix θ').submatrix e_sum e_sum =
        Matrix.fromBlocks M (Matrix.of fun i (_ : Fin 1) ↦ X i.castSucc) 0
          (Matrix.of fun (_ _ : Fin 1) ↦ X (Fin.last ℓ)) := by
      ext (i | i) (j | j) <;> simp [θ', M, e_sum, saitoMatrix_apply]
    have hdet_eq : (saitoMatrix θ').det = M.det * X (Fin.last ℓ) := by
      rw [← Matrix.det_submatrix_equiv_self e_sum (saitoMatrix θ'), hsub,
        Matrix.det_fromBlocks_zero₂₁,
        Matrix.det_unique (Matrix.of fun (_ _ : Fin 1) ↦ X (Fin.last ℓ))]; simp
    let φ : MvPolynomial (Fin (ℓ + 1)) K →ₐ[K] MvPolynomial (Fin ℓ) K :=
      MvPolynomial.aeval (Fin.lastCases 0 X)
    have hφ_hom : ∀ (m : ℕ) (p : MvPolynomial (Fin ℓ) K),
        φ (homogenizePoly m p) = homogeneousComponent m p := fun m p ↦ by
      rw [homogenizePoly_def, map_sum, Finset.sum_eq_single m]
      · have hren : ∀ f : MvPolynomial (Fin ℓ) K, φ (MvPolynomial.rename Fin.castSucc f) = f := by
          intro f; induction f using MvPolynomial.induction_on with
          | C a => simp [φ]
          | add a b ha hb => simp [map_add, ha, hb]
          | mul_X a i ha => simp [φ, ha]
        simp [hren]
      · intro r hr hrm; rw [Finset.mem_range] at hr
        simp [φ, zero_pow (show 0 < m - r by omega).ne']
      · intro hm; exact (hm (Finset.mem_range.mpr (Nat.lt_succ_self m))).elim
    have hM_ne : M.det ≠ 0 := fun h0 ↦ hlead <| by
      have h1 : φ.toRingHom M.det = 0 := by simp [h0]
      rw [← ringHom_map_det_eq φ.toRingHom M, show M.map φ.toRingHom =
        saitoMatrix fun j ↦ homogComponentDeriv (d j) (θ j) from Matrix.ext fun i j ↦ by
          simp [M, saitoMatrix_apply, hφ_hom]] at h1
      exact h1
    rw [hdet_eq]; exact mul_ne_zero hM_ne (MvPolynomial.X_ne_zero (Fin.last ℓ))
  · rw [Fin.sum_univ_castSucc]; simp [hsum, card_coneCoord_eq_of_pairwiseNonAssocAffine hA hpair]

/-- **Coned Freeness Theorem**: under the hypotheses of `saitoBasis_coneCoord_of_affine_leading`,
the projective cone `cone A` is a free central arrangement. -/
theorem isFreeCentral_cone_of_affine_leading {ι : Type*} [Fintype ι]
    {A : ι → ((Fin ℓ → K) →ₗ[K] K) × K} (hA : IsNonzeroAffine A)
    (hpair : PairwiseNonAssocAffine A)
    {θ : Fin ℓ → Derivation K (MvPolynomial (Fin ℓ) K) (MvPolynomial (Fin ℓ) K)} {d : Fin ℓ → ℕ}
    (hθ : ∀ j, θ j ∈ logDerAffineSubmodule A)
    (hdeg : ∀ i j : Fin ℓ, (θ j (X i)).totalDegree ≤ d j)
    (hlead : (saitoMatrix fun j ↦ homogComponentDeriv (d j) (θ j)).det ≠ 0)
    (hsum : ∑ j : Fin ℓ, d j = Fintype.card ι) :
    IsFreeCentral (cone A) := by
  rw [← isFreeCentral_mapCentral_iff (snocLinearEquiv K ℓ) (cone A), ← coneCoord_def,
    isFreeCentral_coord_iff, isFreeCoord_def]
  have hs := saitoBasis_coneCoord_of_affine_leading hA hpair hθ hdeg hlead hsum
  exact ⟨_, Fin.snoc d 1, hs.1, hs.2⟩

/-- Exponents of the coned central arrangement `cone A` under the leading-term affine Saito
criterion: `1 ::ₘ Multiset.map d Finset.univ.val`. -/
theorem exponents_cone_of_affine_leading {ι : Type*} [Fintype ι]
    {A : ι → ((Fin ℓ → K) →ₗ[K] K) × K} (hA : IsNonzeroAffine A)
    (hpair : PairwiseNonAssocAffine A)
    {θ : Fin ℓ → Derivation K (MvPolynomial (Fin ℓ) K) (MvPolynomial (Fin ℓ) K)} {d : Fin ℓ → ℕ}
    (hθ : ∀ j, θ j ∈ logDerAffineSubmodule A)
    (hdeg : ∀ i j : Fin ℓ, (θ j (X i)).totalDegree ≤ d j)
    (hlead : (saitoMatrix fun j ↦ homogComponentDeriv (d j) (θ j)).det ≠ 0)
    (hsum : ∑ j : Fin ℓ, d j = Fintype.card ι) :
    exponents (cone A) = 1 ::ₘ Multiset.map d Finset.univ.val := by
  rw [← exponents_mapCentral (snocLinearEquiv K ℓ) (cone A), ← coneCoord_def, exponents_coord]
  have hs := saitoBasis_coneCoord_of_affine_leading hA hpair hθ hdeg hlead hsum
  rw [coordExponents_eq_of_saito hs.1 hs.2]
  have hval : (Finset.univ : Finset (Fin (ℓ + 1))).val =
      Fin.last ℓ ::ₘ Multiset.map Fin.castSucc (Finset.univ : Finset (Fin ℓ)).val := by
    rw [← Finset.insert_erase (Finset.mem_univ (Fin.last ℓ)),
      Finset.insert_val_of_notMem (Finset.notMem_erase _ _)]
    congr 1
    have hmap : Finset.univ.erase (Fin.last ℓ) =
        Finset.univ.map ⟨Fin.castSucc, Fin.castSucc_injective ℓ⟩ := by
      ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      exact ⟨fun hx ↦ ⟨_, trivial, Fin.exists_castSucc_eq.mpr hx |>.choose_spec⟩,
        by rintro ⟨y, -, rfl⟩; exact Fin.castSucc_ne_last y⟩
    rw [hmap]; rfl
  rw [hval, Multiset.map_cons, Fin.snoc_last, Multiset.map_map]
  congr 1; exact Multiset.map_congr rfl fun j _ ↦ by simp

/-! ### Counterexample: free affine deconing with non-free cone -/

/-- Coordinate non-freeness of `coneCoord A` when `A : Fin 3 → ((Fin 2 → K) →ₗ[K] K) × K`
consists of `{x₀ = 0, x₁ = 0, x₀ + x₁ + 1 = 0}`. -/
private lemma not_isFreeCoord_coneCoord_of_three_lines
    {A : Fin 3 → ((Fin 2 → K) →ₗ[K] K) × K} (hA : IsNonzeroAffine A)
    (hpair : PairwiseNonAssocAffine A)
    (h0 : homogenizePoly 1 (affinePoly (A 0)) = X 0)
    (h1 : homogenizePoly 1 (affinePoly (A 1)) = X 1)
    (h2 : homogenizePoly 1 (affinePoly (A 2)) = X 0 + X 1 + X 2) :
    ¬ IsFreeCoord (coneCoord A) := by
  classical
  intro hfree
  obtain ⟨θ, d, hθd, hdet⟩ := (isFreeCoord_def _).mp hfree
  have hli := ((saito_criterion (fun j ↦ (hθd j).1)).mpr hdet).2
  have hsum := ((associated_det_saitoMatrix_iff_of_homogeneous (fun j ↦ (hθd j).1)
    (fun j ↦ (hθd j).2)).mp hdet).2
  rw [card_coneCoord_eq_of_pairwiseNonAssocAffine hA hpair] at hsum
  have hA' := (isNonzeroAffine_def _).mp hA
  have hmem_proj : ∀ i j : Fin 3, (X i : MvPolynomial (Fin 3) K) ∣ θ j (X i) := fun i j ↦ by
    obtain ⟨hlast, hall⟩ := mem_logDerSubmodule_coneCoord_iff.mp (hθd j).1
    fin_cases i
    · have hd0 := hall 0 (hA' 0); rwa [h0] at hd0
    · have hd1 := hall 1 (hA' 1); rwa [h1] at hd1
    · exact hlast
  have hd_pos : ∀ j : Fin 3, 1 ≤ d j := fun j ↦ by
    by_contra h0'; have hd0 : d j = 0 := by omega
    refine hli.ne_zero j (deriv_ext_X fun i ↦ by
      by_contra hnz; obtain ⟨q, hq⟩ := hmem_proj i j
      have hq0 : q ≠ 0 := fun h ↦ hnz (by simp [hq, h])
      have htd := congrArg MvPolynomial.totalDegree hq
      rw [(isHomogeneousDeriv_iff.mp (hd0 ▸ (hθd j).2) i).totalDegree hnz,
        MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.X_ne_zero i) hq0,
        MvPolynomial.totalDegree_X] at htd; omega)
  have htwo : ∃ j₁ j₂ : Fin 3, j₁ ≠ j₂ ∧ d j₁ = 1 ∧ d j₂ = 1 := by
    have := hd_pos 0; have := hd_pos 1; have := hd_pos 2
    rw [Fin.sum_univ_three, Fintype.card_fin] at hsum
    by_cases a0 : d 0 = 1 <;> by_cases a1 : d 1 = 1 <;> by_cases a2 : d 2 = 1 <;>
      first | exact ⟨0, 1, by decide, a0, a1⟩ | exact ⟨0, 2, by decide, a0, a2⟩
            | exact ⟨1, 2, by decide, a1, a2⟩ | omega
  have hdeg1 : ∀ j : Fin 3, d j = 1 → ∃ c : K,
      θ j = (C c : MvPolynomial (Fin 3) K) • eulerDeriv K (Fin 3) := fun j hdj ↦ by
    have hcoord : ∀ i : Fin 3, ∃ a : K, θ j (X i) = C a * X i := fun i ↦ by
      obtain ⟨q, hq⟩ := hmem_proj i j
      by_cases hq0 : q = 0
      · exact ⟨0, by simp [hq, hq0]⟩
      · have htd := congrArg MvPolynomial.totalDegree hq
        rw [(isHomogeneousDeriv_iff.mp (hdj ▸ (hθd j).2) i).totalDegree (by
          rw [hq]; exact mul_ne_zero (MvPolynomial.X_ne_zero i) hq0),
          MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.X_ne_zero i) hq0,
          MvPolynomial.totalDegree_X] at htd
        have hqC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by omega : q.totalDegree = 0)
        refine ⟨q.coeff 0, ?_⟩
        rw [hq, mul_comm]; exact congrArg (· * X i) hqC
    choose a ha using hcoord
    have hds : X 0 + X 1 + X 2 ∣ θ j (X 0 + X 1 + X 2) := by
      have hd2 := (mem_logDerSubmodule_coneCoord_iff.mp (hθd j).1).2 2 (hA' 2)
      rwa [h2] at hd2
    rw [map_add, map_add, ha 0, ha 1, ha 2] at hds
    obtain ⟨q, hq⟩ := hds
    have hsum_hom : (X 0 + X 1 + X 2 : MvPolynomial (Fin 3) K).IsHomogeneous 1 :=
      ((MvPolynomial.isHomogeneous_X K 0).add (MvPolynomial.isHomogeneous_X K 1)).add
        (MvPolynomial.isHomogeneous_X K 2)
    have hsum_ne : (X 0 + X 1 + X 2 : MvPolynomial (Fin 3) K) ≠ 0 := fun hz ↦ by
      have hv := congrArg (MvPolynomial.eval (Pi.single (0 : Fin 3) (1 : K))) hz
      simp at hv
    have hqC : ∃ c : K, q = C c := by
      by_cases hq0 : q = 0
      · exact ⟨0, by simp [hq0]⟩
      · have hhom1 : (C (a 0) * X 0 + C (a 1) * X 1 + C (a 2) * X 2 :
            MvPolynomial (Fin 3) K).IsHomogeneous 1 :=
          ((MvPolynomial.isHomogeneous_C_mul_X _ 0).add
            (MvPolynomial.isHomogeneous_C_mul_X _ 1)).add (MvPolynomial.isHomogeneous_C_mul_X _ 2)
        have htd := congrArg MvPolynomial.totalDegree hq
        rw [hhom1.totalDegree (hq ▸ mul_ne_zero hsum_ne hq0),
          MvPolynomial.totalDegree_mul_of_isDomain hsum_ne hq0,
          hsum_hom.totalDegree hsum_ne] at htd
        exact ⟨q.coeff 0, MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by omega)⟩
    obtain ⟨c, rfl⟩ := hqC
    have heq_a : ∀ i : Fin 3, a i = c := fun i ↦ by
      have hv := congrArg (MvPolynomial.eval (Pi.single i (1 : K))) hq
      fin_cases i <;> simpa [Pi.single_apply] using hv
    exact ⟨c, deriv_ext_X fun i ↦ by
      rw [ha i, heq_a i, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, eulerDeriv_X]⟩
  obtain ⟨j₁, j₂, hne, hd1, hd2⟩ := htwo
  obtain ⟨c₁, hc₁⟩ := hdeg1 j₁ hd1; obtain ⟨c₂, hc₂⟩ := hdeg1 j₂ hd2
  have hc₁0 : c₁ ≠ 0 := fun h ↦ hli.ne_zero j₁ (by simp [hc₁, h])
  let coeff : Fin 3 → MvPolynomial (Fin 3) K :=
    fun j ↦ if j = j₁ then C c₂ else if j = j₂ then -C c₁ else 0
  have hdep : ∑ j : Fin 3, coeff j • θ j = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₂⟩)]
    have hrest : ∑ x ∈ (Finset.univ.erase j₁).erase j₂, coeff x • θ x = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        simp [coeff, Finset.ne_of_mem_erase hx, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)]
    rw [hrest, add_zero]
    simp [coeff, hne.symm, hc₁, hc₂, smul_smul, mul_comm]
  have hzero := Fintype.linearIndependent_iff.mp hli coeff hdep j₂
  simp only [coeff, hne.symm, ↓reduceIte, neg_eq_zero, map_eq_zero] at hzero
  exact hc₁0 hzero

end Homogenization

section NonFreeConeWitness
variable (K : Type*) [Field K]

/-- The three-line affine arrangement `{x₀ = 0, x₁ = 0, x₀ + x₁ + 1 = 0}` in `Fin 2 → K`, whose
affine logarithmic derivation module is free of rank `2` while its projective cone in `Fin 3 → K`
is not free over any field `K`. -/
def genericThreeLinesAffine : Fin 3 → ((Fin 2 → K) →ₗ[K] K) × K := fun i ↦
  let p₀ : Dual K (Fin 2 → K) := LinearMap.proj 0
  let p₁ : Dual K (Fin 2 → K) := LinearMap.proj 1
  if i = 0 then (p₀, 0) else if i = 1 then (p₁, 0) else (p₀ + p₁, -1)

lemma genericThreeLinesAffine_def (i : Fin 3) :
    genericThreeLinesAffine K i =
      let p₀ : Dual K (Fin 2 → K) := LinearMap.proj 0
      let p₁ : Dual K (Fin 2 → K) := LinearMap.proj 1
      if i = 0 then (p₀, 0) else if i = 1 then (p₁, 0) else (p₀ + p₁, -1) := by
  rfl

/-- Every line in `genericThreeLinesAffine K` has nonzero linear part. -/
theorem isNonzeroAffine_genericThreeLinesAffine :
    IsNonzeroAffine (genericThreeLinesAffine K) := (isNonzeroAffine_def _).mpr fun i ↦ by
  fin_cases i <;> intro h <;>
    [have := LinearMap.congr_fun h (Pi.single 0 1);
     have := LinearMap.congr_fun h (Pi.single 1 1);
     have := LinearMap.congr_fun h (Pi.single 0 1)] <;> simp [genericThreeLinesAffine] at this

/-- The three lines of `genericThreeLinesAffine K` define pairwise non-associated affine
polynomials over every field `K`. -/
theorem pairwiseNonAssocAffine_genericThreeLinesAffine :
    PairwiseNonAssocAffine (genericThreeLinesAffine K) :=
  (pairwiseNonAssocAffine_def _).mpr fun i j hij hassoc ↦ by
    obtain ⟨c, hc⟩ := associated_affinePoly_iff.mp hassoc
    have h1 := congrArg Prod.fst hc
    have h2 := congrArg Prod.snd hc
    fin_cases i <;> fin_cases j <;> try exact hij rfl
    · have hv := LinearMap.congr_fun h1 (Pi.single 0 1)
      simp [genericThreeLinesAffine, Units.smul_def] at hv; exact c.ne_zero hv.symm
    · simp [genericThreeLinesAffine] at h2
    · have hv := LinearMap.congr_fun h1 (Pi.single 1 1)
      simp [genericThreeLinesAffine, Units.smul_def] at hv; exact c.ne_zero hv.symm
    · simp [genericThreeLinesAffine] at h2
    · simp [genericThreeLinesAffine, c.ne_zero] at h2
    · simp [genericThreeLinesAffine, c.ne_zero] at h2

/-- Explicit affine logarithmic derivations `θ₀ = x₀(x₀ + 1)∂₀ + x₀ x₁ ∂₁` and
`θ₁ = x₀ x₁ ∂₀ + x₁(x₁ + 1)∂₁` forming an `MvPolynomial (Fin 2) K`-basis of
`logDerAffineSubmodule (genericThreeLinesAffine K)`. -/
noncomputable def genericThreeLinesBasisDeriv :
    Fin 2 → Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) := fun j ↦
  if j = 0 then coordDeriv fun i ↦ if i = 0 then X 0 * (X 0 + 1) else X 0 * X 1
  else coordDeriv fun i ↦ if i = 0 then X 0 * X 1 else X 1 * (X 1 + 1)

lemma genericThreeLinesBasisDeriv_def (j : Fin 2) :
    genericThreeLinesBasisDeriv K j =
      if j = 0 then coordDeriv fun i ↦ if i = 0 then X 0 * (X 0 + 1) else X 0 * X 1
      else coordDeriv fun i ↦ if i = 0 then X 0 * X 1 else X 1 * (X 1 + 1) := by rfl

/-- Both derivations in `genericThreeLinesBasisDeriv K` belong to
`logDerAffineSubmodule (genericThreeLinesAffine K)`. -/
theorem genericThreeLinesBasisDeriv_mem_logDerAffineSubmodule (j : Fin 2) :
    genericThreeLinesBasisDeriv K j ∈ logDerAffineSubmodule (genericThreeLinesAffine K) := by
  rw [mem_logDerAffineSubmodule_iff]; intro i
  fin_cases j <;> fin_cases i
  · simp [genericThreeLinesAffine, genericThreeLinesBasisDeriv, affinePoly_def]
  · simp [genericThreeLinesAffine, genericThreeLinesBasisDeriv, affinePoly_def]
  · simp only [Fin.reduceFinMk, Fin.isValue, Fin.zero_eta, genericThreeLinesAffine,
      genericThreeLinesBasisDeriv, affinePoly_def, Fin.reduceEq, ↓reduceIte, linearPoly_add,
      linearPoly_proj, map_neg, map_one, sub_neg_eq_add, map_add, Derivation.map_one_eq_zero,
      add_zero, coordDeriv_X]
    exact ⟨X 0, by ring⟩
  · simp [genericThreeLinesAffine, genericThreeLinesBasisDeriv, affinePoly_def]
  · simp [genericThreeLinesAffine, genericThreeLinesBasisDeriv, affinePoly_def]
  · simp only [Fin.reduceFinMk, Fin.isValue, Fin.mk_one, genericThreeLinesAffine,
      genericThreeLinesBasisDeriv, affinePoly_def, Fin.reduceEq, ↓reduceIte, linearPoly_add,
      linearPoly_proj, map_neg, map_one, sub_neg_eq_add, map_add, Derivation.map_one_eq_zero,
      add_zero, coordDeriv_X]
    exact ⟨X 1, by ring⟩

/-- The Saito determinant of `genericThreeLinesBasisDeriv K` equals the affine defining polynomial
`x₀ x₁ (x₀ + x₁ + 1)` of `genericThreeLinesAffine K`. -/
theorem det_saitoMatrix_genericThreeLinesBasisDeriv :
    (saitoMatrix (genericThreeLinesBasisDeriv K)).det =
      affineMultiDefiningPoly (genericThreeLinesAffine K) 1 := by
  rw [Matrix.det_fin_two, affineMultiDefiningPoly_def, Fin.prod_univ_three]
  simp [genericThreeLinesAffine, affinePoly_def, saitoMatrix_apply, genericThreeLinesBasisDeriv,
    linearPoly_add]
  ring

/-- `genericThreeLinesBasisDeriv K` spans `logDerAffineSubmodule (genericThreeLinesAffine K)` over
`MvPolynomial (Fin 2) K`. -/
theorem span_genericThreeLinesBasisDeriv_eq_logDerAffineSubmodule :
    Submodule.span (MvPolynomial (Fin 2) K) (Set.range (genericThreeLinesBasisDeriv K)) =
      logDerAffineSubmodule (genericThreeLinesAffine K) := by
  rw [logDerAffineSubmodule_def,
    (affine_saito_criterion_span (isNonzeroAffine_genericThreeLinesAffine K)
      (pairwiseNonAssocAffine_genericThreeLinesAffine K) (k := 1)).mpr
      ⟨fun j ↦ logDerAffineSubmodule_def (genericThreeLinesAffine K) ▸
        genericThreeLinesBasisDeriv_mem_logDerAffineSubmodule K j, ?_⟩]
  rw [det_saitoMatrix_genericThreeLinesBasisDeriv]

/-- `genericThreeLinesBasisDeriv K` is linearly independent over `MvPolynomial (Fin 2) K`. -/
theorem linearIndependent_genericThreeLinesBasisDeriv :
    LinearIndependent (MvPolynomial (Fin 2) K) (genericThreeLinesBasisDeriv K) :=
  linearIndependent_of_det_saitoMatrix_ne_zero (by
    rw [det_saitoMatrix_genericThreeLinesBasisDeriv]
    exact affineMultiDefiningPoly_ne_zero (isNonzeroAffine_genericThreeLinesAffine K) 1)

/-- Explicit `MvPolynomial (Fin 2) K`-basis of `logDerAffineSubmodule (genericThreeLinesAffine K)`,
witnessing that the affine logarithmic derivation module is free of rank `2`. -/
noncomputable def genericThreeLinesAffineBasis :
    Module.Basis (Fin 2) (MvPolynomial (Fin 2) K)
      (logDerAffineSubmodule (genericThreeLinesAffine K)) :=
  (affineMultiSaitoBasis (isNonzeroAffine_genericThreeLinesAffine K)
    (pairwiseNonAssocAffine_genericThreeLinesAffine K) (k := 1)
    (fun j ↦ logDerAffineSubmodule_def (genericThreeLinesAffine K) ▸
      genericThreeLinesBasisDeriv_mem_logDerAffineSubmodule K j)
    (by rw [det_saitoMatrix_genericThreeLinesBasisDeriv])).map
    (LinearEquiv.ofEq _ _ (logDerAffineSubmodule_def (genericThreeLinesAffine K)).symm)

@[simp] theorem genericThreeLinesAffineBasis_apply (j : Fin 2) :
    (genericThreeLinesAffineBasis K j :
      Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) =
      genericThreeLinesBasisDeriv K j := by
  simp [genericThreeLinesAffineBasis]

/-- Homogenizing `genericThreeLinesBasisDeriv K` at degree `2` together with `eulerDeriv` yields
Saito determinant `x₀ x₁ x₂² (x₀ + x₁ + x₂)` of degree `5 > 4`. -/
theorem det_saitoMatrix_homogenize_genericThreeLinesBasisDeriv :
    (saitoMatrix (Fin.snoc (α := fun _ ↦
        Derivation K (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K))
      (fun j ↦ homogenizeDeriv 2 (genericThreeLinesBasisDeriv K j))
      (eulerDeriv K (Fin 3)))).det =
      X 0 * X 1 * X 2 ^ 2 * (X 0 + X 1 + X 2) := by
  have hx : ∀ a b : Fin 2, (X a * X b : MvPolynomial (Fin 2) K).IsHomogeneous 2 := fun a b ↦ by
    simpa using (MvPolynomial.isHomogeneous_X K a).mul (MvPolynomial.isHomogeneous_X K b)
  have h00 : homogenizePoly 2 (genericThreeLinesBasisDeriv K 0 (X 0)) = X 0 * (X 0 + X 2) := by
    rw [show genericThreeLinesBasisDeriv K 0 (X 0) = X 0 * X 0 + X 0 by
        simp [genericThreeLinesBasisDeriv, mul_add],
      homogenizePoly_add, homogenizePoly_of_isHomogeneous (le_refl 2) (hx 0 0),
      homogenizePoly_of_isHomogeneous (by decide : 1 ≤ 2) (MvPolynomial.isHomogeneous_X K 0)]
    simp; ring
  have h01 : homogenizePoly 2 (genericThreeLinesBasisDeriv K 0 (X 1)) = X 0 * X 1 := by
    rw [show genericThreeLinesBasisDeriv K 0 (X 1) = X 0 * X 1 by
        simp [genericThreeLinesBasisDeriv],
      homogenizePoly_of_isHomogeneous (le_refl 2) (hx 0 1)]; simp
  have h10 : homogenizePoly 2 (genericThreeLinesBasisDeriv K 1 (X 0)) = X 0 * X 1 := by
    rw [show genericThreeLinesBasisDeriv K 1 (X 0) = X 0 * X 1 by
        simp [genericThreeLinesBasisDeriv],
      homogenizePoly_of_isHomogeneous (le_refl 2) (hx 0 1)]; simp
  have h11 : homogenizePoly 2 (genericThreeLinesBasisDeriv K 1 (X 1)) = X 1 * (X 1 + X 2) := by
    rw [show genericThreeLinesBasisDeriv K 1 (X 1) = X 1 * X 1 + X 1 by
        simp [genericThreeLinesBasisDeriv, mul_add],
      homogenizePoly_add, homogenizePoly_of_isHomogeneous (le_refl 2) (hx 1 1),
      homogenizePoly_of_isHomogeneous (by decide : 1 ≤ 2) (MvPolynomial.isHomogeneous_X K 1)]
    simp; ring
  let θ' : Fin 3 → Derivation K (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K) :=
    Fin.snoc (α := fun _ ↦ Derivation K (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K))
      (fun j ↦ homogenizeDeriv 2 (genericThreeLinesBasisDeriv K j)) (eulerDeriv K (Fin 3))
  have hc0 : θ' 0 = homogenizeDeriv 2 (genericThreeLinesBasisDeriv K 0) :=
    Fin.snoc_castSucc (α := fun _ ↦ _) _ _ 0
  have hc1 : θ' 1 = homogenizeDeriv 2 (genericThreeLinesBasisDeriv K 1) :=
    Fin.snoc_castSucc (α := fun _ ↦ _) _ _ 1
  have hc2 : θ' 2 = eulerDeriv K (Fin 3) := Fin.snoc_last (α := fun _ ↦ _) _ _
  have hX0 : (X (0 : Fin 3) : MvPolynomial (Fin 3) K) = X (0 : Fin 2).castSucc := rfl
  have hX1 : (X (1 : Fin 3) : MvPolynomial (Fin 3) K) = X (1 : Fin 2).castSucc := rfl
  have hX2 : (X (2 : Fin 3) : MvPolynomial (Fin 3) K) = X (Fin.last 2) := rfl
  change (saitoMatrix θ').det = _
  rw [Matrix.det_fin_three]
  simp only [saitoMatrix_apply, hc0, hc1, hc2, eulerDeriv_X]
  rw [hX0, hX1, hX2]
  simp only [homogenizeDeriv_castSucc, homogenizeDeriv_last, h00, h01, h10, h11]
  simp; ring

/-- Over **every** field `K`, the projective cone `cone (genericThreeLinesAffine K)` is not free,
even though its affine deconing `logDerAffineSubmodule (genericThreeLinesAffine K)` is free. -/
theorem not_isFreeCentral_cone_genericThreeLinesAffine :
    ¬ IsFreeCentral (cone (genericThreeLinesAffine K)) := by
  rw [← isFreeCentral_mapCentral_iff (snocLinearEquiv K 2) (cone (genericThreeLinesAffine K)),
    ← coneCoord_def, isFreeCentral_coord_iff]
  refine not_isFreeCoord_coneCoord_of_three_lines (isNonzeroAffine_genericThreeLinesAffine K)
    (pairwiseNonAssocAffine_genericThreeLinesAffine K) ?_ ?_ ?_
  · rw [show affinePoly (genericThreeLinesAffine K 0) = X 0 by
      simp [genericThreeLinesAffine, affinePoly_def],
      homogenizePoly_of_isHomogeneous le_rfl (MvPolynomial.isHomogeneous_X K 0)]; simp
  · rw [show affinePoly (genericThreeLinesAffine K 1) = X 1 by
      simp [genericThreeLinesAffine, affinePoly_def],
      homogenizePoly_of_isHomogeneous le_rfl (MvPolynomial.isHomogeneous_X K 1)]; simp
  · rw [show affinePoly (genericThreeLinesAffine K 2) = X 0 + X 1 + C 1 by
      simp [genericThreeLinesAffine, affinePoly_def, linearPoly_add, sub_neg_eq_add],
      homogenizePoly_add, homogenizePoly_add,
      homogenizePoly_of_isHomogeneous le_rfl (MvPolynomial.isHomogeneous_X K 0),
      homogenizePoly_of_isHomogeneous le_rfl (MvPolynomial.isHomogeneous_X K 1),
      homogenizePoly_of_isHomogeneous (Nat.zero_le 1) (MvPolynomial.isHomogeneous_C _ 1)]
    simp

end NonFreeConeWitness

end HyperplaneArrangement
