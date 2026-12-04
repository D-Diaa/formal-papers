/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ShimuraVariety.StabilizedShimuraTraceVirtual.TraceFormulaMatching

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PaperLib.RingTheory.HabiroRing.QAnalogue

/-!
# Concrete Spectral-Matching Examples and Sharpness Counterexample

This module instantiates the abstract algebraic spectral-matching theorem
`kht_middle_degree_complex_local_L_factor` on explicit diagonal cohomology models for
$\mathrm{GL}_2$ and $\mathrm{GL}_3$ over $\mathbb{C}$ with $q_w = 4$, and records a two-degree
opposite-parity cancellation counterexample demonstrating sharpness of the middle-degree
concentration hypothesis. All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `complexParamFour`: the complex unit $t = 4 \in \mathbb{C}^\times$.
* `diagHeckeAction`: diagonal algebra action of $\mathbb{C}^m$ on $\mathbb{C}^k$ induced by an
  ownership map `owner : Fin k → Fin m`.

## Main results

* `poincarePolyUniv_complex_four_two_isUnit`, `poincarePolyUniv_complex_four_three_isUnit`:
  invertibility of the universal Poincaré polynomials at $t = 4$ in $\mathbb{C}$, lifted from the
  rational units in `KottwitzBaseChange`.
* `diagHeckeAction_apply`, `commute_diag_diagHeckeAction`: evaluation formula and commutation with
  diagonal Frobenius endomorphisms.
* `gl2_isotypic_matching_example`, `gl3_isotypic_matching_example`: concrete $\mathrm{GL}_2$ and
  $\mathrm{GL}_3$ instantiations of `kht_middle_degree_complex_local_L_factor` recovering the
  automorphic multiplicity, middle-degree dimension, Frobenius traces, and local Hecke/Euler
  factorization.
* `graded_cancellation_counterexample`: negative sharpness example with $H^0 = H^1 = \mathbb{C}$
  showing that opposite-parity cancellation yields an identically vanishing graded virtual trace
  while $H^1$ remains one-dimensional.

## References

* R. P. Langlands, *On the Zeta-Functions of Some Simple Shimura Varieties*, Canad. J. Math. 31
  (1979), 1121–1216, `doi:10.4153/cjm-1979-102-1`.
* L. Clozel, *The fundamental lemma for stable base change*, Duke Math. J. 61 (1990), 255–302,
  `doi:10.1215/s0012-7094-90-06112-5`.
* R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. 5
  (1992), 373–444, `doi:10.1090/s0894-0347-1992-1124982-1`.
* M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*, Annals
  of Mathematics Studies 151, Princeton University Press (2002),
  `doi:10.1515/9781400837205`.
-/

public section

namespace PaperLib.AlgebraicGeometry.ShimuraVariety.StabilizedShimuraTraceVirtual

open HeckeAlgebra HeckeAlgebra.AffineGL HeckeAlgebra.FiniteGL
open Polynomial

/-! ### Section 1: Complex Poincaré Units and Diagonal Hecke Actions -/

section DiagonalSetup

/-- Complex Hecke parameter $t = 4 \in \mathbb{C}^\times$. -/
@[expose] noncomputable def complexParamFour : ℂˣ := Units.mk0 (4 : ℂ) (by norm_num)

/-- Underlying complex value of `complexParamFour`. -/
@[simp] theorem coe_complexParamFour : (complexParamFour : ℂ) = 4 := rfl

/-- The universal Poincaré polynomial of $\mathrm{GL}_2$ at $t = 4$ is a unit in $\mathbb{C}$. -/
theorem poincarePolyUniv_complex_four_two_isUnit :
    IsUnit (poincarePolyUniv complexParamFour 2) := by
  rw [poincarePolyUniv_eq_qFactorial, coe_complexParamFour,
    show (4 : ℂ) = algebraMap ℚ ℂ (ratParamFour : ℚ) by simp [coe_ratParamFour],
    ← QAnalogue.map_qFactorial, ← poincarePolyUniv_eq_qFactorial]
  exact poincarePolyUniv_four_two_isUnit.map (algebraMap ℚ ℂ)

/-- The universal Poincaré polynomial of $\mathrm{GL}_3$ at $t = 4$ is a unit in $\mathbb{C}$. -/
theorem poincarePolyUniv_complex_four_three_isUnit :
    IsUnit (poincarePolyUniv complexParamFour 3) := by
  rw [poincarePolyUniv_eq_qFactorial, coe_complexParamFour,
    show (4 : ℂ) = algebraMap ℚ ℂ (ratParamFour : ℚ) by simp [coe_ratParamFour],
    ← QAnalogue.map_qFactorial, ← poincarePolyUniv_eq_qFactorial]
  exact poincarePolyUniv_four_three_isUnit.map (algebraMap ℚ ℂ)

/-- Diagonal $\mathbb{C}$-algebra action of `Fin m → ℂ` on `Fin k → ℂ` along
`owner : Fin k → Fin m`, acting on coordinate `r` by multiplication by `f (owner r)`. -/
@[expose] noncomputable def diagHeckeAction {m k : ℕ} (owner : Fin k → Fin m) :
    (Fin m → ℂ) →ₐ[ℂ] Module.End ℂ (Fin k → ℂ) where
  toFun f := Matrix.toLin' (Matrix.diagonal fun r ↦ f (owner r))
  map_one' := by
    apply LinearMap.ext
    intro v
    ext r
    simp
  map_mul' f g := by
    apply LinearMap.ext
    intro v
    ext r
    simp [Matrix.toLin'_apply, Matrix.mulVec_diagonal, mul_assoc]
  map_zero' := by
    apply LinearMap.ext
    intro v
    ext r
    simp
  map_add' f g := by
    apply LinearMap.ext
    intro v
    ext r
    simp [Matrix.toLin'_apply, Matrix.mulVec_diagonal, add_mul]
  commutes' c := by
    apply LinearMap.ext
    intro v
    ext r
    simp [Matrix.toLin'_apply, Matrix.mulVec_diagonal, Algebra.algebraMap_eq_smul_one]

/-- Coordinatewise evaluation of `diagHeckeAction`. -/
@[simp, grind =]
theorem diagHeckeAction_apply {m k : ℕ} (owner : Fin k → Fin m)
    (f : Fin m → ℂ) (v : Fin k → ℂ) (r : Fin k) :
    diagHeckeAction owner f v r = f (owner r) * v r := by
  simp [diagHeckeAction, Matrix.toLin'_apply, Matrix.mulVec_diagonal]

/-- Every diagonal endomorphism `Matrix.toLin' (Matrix.diagonal d)` commutes with
`diagHeckeAction owner f`. -/
theorem commute_diag_diagHeckeAction {m k : ℕ} (owner : Fin k → Fin m)
    (d : Fin k → ℂ) (f : Fin m → ℂ) :
    Commute (Matrix.toLin' (Matrix.diagonal d)) (diagHeckeAction owner f) := by
  rw [commute_iff_eq]
  apply LinearMap.ext
  intro v
  ext r
  simp [Matrix.toLin'_apply, Matrix.mulVec_diagonal, mul_left_comm]

private theorem piEvalAlgHom_injective (m : ℕ) :
    Function.Injective (fun π : Fin m ↦ Pi.evalAlgHom ℂ (fun _ : Fin m ↦ ℂ) π) := by
  intro π₁ π₂ h
  have h1 := congrArg (fun φ ↦ φ (Pi.single π₁ (1 : ℂ))) h
  simp only [Pi.evalAlgHom_apply] at h1
  by_contra hne
  rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne)] at h1
  exact one_ne_zero h1

private theorem mem_isotypic_diagHeckeAction_iff {m k : ℕ} (owner : Fin k → Fin m)
    (π : Fin m) (v : Fin k → ℂ) :
    v ∈ isotypicSubspace (diagHeckeAction owner) (Pi.evalAlgHom ℂ (fun _ ↦ ℂ) π) ↔
      ∀ r : Fin k, owner r ≠ π → v r = 0 := by
  rw [mem_isotypicSubspace_iff]
  constructor
  · intro hv r hr
    have h1 := congrFun (hv (Pi.single π (1 : ℂ))) r
    simp only [diagHeckeAction_apply, Pi.evalAlgHom_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_eq_same, Pi.single_eq_of_ne hr, zero_mul, one_mul] at h1
    exact h1.symm
  · intro hv f
    ext r
    simp only [diagHeckeAction_apply, Pi.evalAlgHom_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hr : owner r = π
    · rw [hr]
    · rw [hv r hr, mul_zero, mul_zero]

private theorem coeLinearMap_eq_sum {m k : ℕ} (owner : Fin k → Fin m)
    (x : DirectSum (Fin m) fun π ↦
      isotypicSubspace (diagHeckeAction owner) (Pi.evalAlgHom ℂ (fun _ ↦ ℂ) π)) :
    (DirectSum.coeLinearMap
      (fun π : Fin m ↦ isotypicSubspace (diagHeckeAction owner)
        (Pi.evalAlgHom ℂ (fun _ ↦ ℂ) π)) x : Fin k → ℂ) =
      ∑ π : Fin m, (x π : Fin k → ℂ) := by
  rw [DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum]
  exact Finset.sum_subset (Finset.subset_univ _) fun π _ hmem ↦ by
    simp [DFinsupp.notMem_support_iff.mp hmem]

private theorem isInternal_isotypic_diagHeckeAction {m k : ℕ} (owner : Fin k → Fin m) :
    DirectSum.IsInternal
      (fun π : Fin m ↦ isotypicSubspace (diagHeckeAction owner)
        (Pi.evalAlgHom ℂ (fun _ ↦ ℂ) π)) := by
  constructor
  · intro x y hxy
    have hdiff :
        (DirectSum.coeLinearMap
          (fun π : Fin m ↦ isotypicSubspace (diagHeckeAction owner)
            (Pi.evalAlgHom ℂ (fun _ ↦ ℂ) π)) (x - y) : Fin k → ℂ) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hxy
    rw [coeLinearMap_eq_sum] at hdiff
    ext π r
    have hr := congrFun hdiff r
    simp only [Finset.sum_apply, Pi.zero_apply, DirectSum.sub_apply] at hr
    by_cases hown : owner r = π
    · have hcollapse : ∑ π' : Fin m, ((x π' - y π' : _) : Fin k → ℂ) r =
          ((x π - y π : _) : Fin k → ℂ) r := by
        refine Finset.sum_eq_single π (fun π' _ hne ↦ ?_)
          (fun hmem ↦ absurd (Finset.mem_univ π) hmem)
        exact (mem_isotypic_diagHeckeAction_iff owner π' _).mp (x π' - y π').2 r
          (fun h ↦ hne (h.symm.trans hown))
      rw [hcollapse] at hr
      simpa using sub_eq_zero.mp hr
    · have hx0 := (mem_isotypic_diagHeckeAction_iff owner π _).mp (x π).2 r hown
      have hy0 := (mem_isotypic_diagHeckeAction_iff owner π _).mp (y π).2 r hown
      exact hx0.trans hy0.symm
  · intro v
    refine ⟨DFinsupp.mk Finset.univ fun π ↦
      ⟨fun r ↦ if owner r = π then v r else 0,
        (mem_isotypic_diagHeckeAction_iff owner π _).mpr fun r hr ↦ ite_eq_right_iff.mpr
          (fun h ↦ absurd h hr)⟩, ?_⟩
    change (DirectSum.coeLinearMap
      (fun π : Fin m ↦ isotypicSubspace (diagHeckeAction owner)
        (Pi.evalAlgHom ℂ (fun _ ↦ ℂ) π))
      (DFinsupp.mk Finset.univ fun π ↦
        ⟨fun r ↦ if owner r = π then v r else 0,
          (mem_isotypic_diagHeckeAction_iff owner π _).mpr fun r hr ↦ ite_eq_right_iff.mpr
            (fun h ↦ absurd h hr)⟩) : Fin k → ℂ) = v
    rw [coeLinearMap_eq_sum]
    ext r
    simp only [Finset.sum_apply, DFinsupp.mk_apply, Finset.mem_univ, ↓reduceDIte]
    rw [Finset.sum_eq_single (owner r)]
    · simp
    · intro π _ hne
      simp [hne.symm]
    · intro hmem
      exact absurd (Finset.mem_univ (owner r)) hmem

private theorem trace_diag_comp_diagHeckeAction {m k : ℕ} (owner : Fin k → Fin m)
    (d : Fin k → ℂ) (f : Fin m → ℂ) (r : ℕ) :
    LinearMap.trace ℂ (Fin k → ℂ)
        (((Matrix.toLin' (Matrix.diagonal d)) ^ r) ∘ₗ diagHeckeAction owner f) =
      ∑ j : Fin k, (d j) ^ r * f (owner j) := by
  have hpow : (Matrix.toLin' (Matrix.diagonal d)) ^ r =
      Matrix.toLin' ((Matrix.diagonal d) ^ r) := by
    change ((Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin k)) (Matrix.diagonal d)) ^ r =
      (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin k)) ((Matrix.diagonal d) ^ r)
    exact (map_pow (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin k)) (Matrix.diagonal d) r).symm
  have hcomp :
      (((Matrix.toLin' (Matrix.diagonal d)) ^ r) ∘ₗ diagHeckeAction owner f) =
        Matrix.toLin' (Matrix.diagonal fun j ↦ (d j) ^ r * f (owner j)) := by
    apply LinearMap.ext
    intro v
    ext j
    simp [hpow, Matrix.diagonal_pow, Matrix.toLin'_apply, Matrix.mulVec_diagonal,
      diagHeckeAction_apply, mul_assoc]
  rw [hcomp, Matrix.trace_toLin'_eq, Matrix.trace_diagonal]

private theorem isUnit_diag_end {k : ℕ} {d : Fin k → ℂ} (hd : ∀ j, d j ≠ 0) :
    IsUnit (Matrix.toLin' (Matrix.diagonal d)) := by
  rw [LinearMap.isUnit_iff_isUnit_det, LinearMap.det_toLin', Matrix.det_diagonal,
    isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hd j

end DiagonalSetup

/-! ### Section 2: Concrete $\mathrm{GL}_2$ and $\mathrm{GL}_3$ Spectral-Matching Examples -/

section ConcreteExamples

/-- Concrete $n = 2$ instantiation of `kht_middle_degree_complex_local_L_factor` with $q_w = 4$,
two finite automorphic representations $\alpha(\pi_0) = (3, 5)$ ($m_{\mathrm{disc}} = 2$) and
$\alpha(\pi_1) = (2, 7)$ ($m_{\mathrm{disc}} = 1$), $\chi_{\mathrm{EP}} = -1$, and cohomology
concentrated in middle degree $i_0 = 1$ of dimension $6$. -/
theorem gl2_isotypic_matching_example :
    let α : Fin 2 → Fin 2 → ℂˣ :=
      ![![Units.mk0 (3 : ℂ) (by norm_num), Units.mk0 (5 : ℂ) (by norm_num)],
        ![Units.mk0 (2 : ℂ) (by norm_num), Units.mk0 (7 : ℂ) (by norm_num)]]
    let m_disc : Fin 2 → Fin 1 → ℕ := ![![2], ![1]]
    let ep : Fin 1 → ℤ := fun _ ↦ -1
    let owner : Fin 6 → Fin 2 := ![0, 0, 0, 0, 1, 1]
    let d : Fin 6 → ℂ := ![6, 6, 10, 10, 4, 14]
    let H : Fin 3 → Type := fun i ↦ Fin (![0, 6, 0] i) → ℂ
    let ρH : ∀ i : Fin 3, (Fin 2 → ℂ) →ₐ[ℂ] Module.End ℂ (H i) := fun
      | ⟨0, _⟩ => diagHeckeAction Fin.elim0
      | ⟨1, _⟩ => diagHeckeAction owner
      | ⟨2, _⟩ => diagHeckeAction Fin.elim0
    let Φ : ∀ i : Fin 3, Module.End ℂ (H i) := fun
      | ⟨0, _⟩ => Matrix.toLin' (Matrix.diagonal Fin.elim0)
      | ⟨1, _⟩ => Matrix.toLin' (Matrix.diagonal d)
      | ⟨2, _⟩ => Matrix.toLin' (Matrix.diagonal Fin.elim0)
    let χ : Fin 2 → ((Fin 2 → ℂ) →ₐ[ℂ] ℂ) := fun π ↦ Pi.evalAlgHom ℂ (fun _ ↦ ℂ) π
    let R := isotypicSubspace (ρH 1) (χ 0)
    let Φ_R : Module.End ℂ R :=
      (Φ 1).restrict
        (mem_isotypicSubspace_of_commute (ρH 1) (χ 0) (commute_diag_diagHeckeAction owner d))
    automorphicMultiplicity m_disc ep 2 0 = 2 ∧
      Module.finrank ℂ R = 4 ∧
      LinearMap.trace ℂ R Φ_R = 32 ∧
      LinearMap.trace ℂ R (Φ_R ^ 2) = 272 ∧
      LinearMap.projectiveCharpolyRev Φ_R =
        (heckeCharPoly complexParamFour 2 poincarePolyUniv_complex_four_two_isUnit
          (Real.sqrt (4 : ℝ) : ℂ) (α 0)) ^ 2 ∧
      LinearMap.projectiveCharpolyRev Φ_R =
        (1 - Polynomial.C (6 : ℂ) * Polynomial.X) ^ 2 *
          (1 - Polynomial.C (10 : ℂ) * Polynomial.X) ^ 2 := by
  intro α m_disc ep owner d H ρH Φ χ R Φ_R
  have hmult0 : automorphicMultiplicity m_disc ep 2 0 = 2 := by rfl
  have hmult1 : automorphicMultiplicity m_disc ep 2 1 = 1 := by rfl
  have hq : (0 : ℝ) < 4 := by norm_num
  have hsqrt4 : (Real.sqrt (4 : ℝ) : ℂ) = 2 := by
    have hs : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp [hs]
  have hΦ : ∀ i : Fin 3, IsUnit (Φ i) := by
    intro i
    fin_cases i
    · exact isUnit_diag_end (fun j ↦ Fin.elim0 j)
    · exact isUnit_diag_end (fun j ↦ by fin_cases j <;> dsimp [d] <;> norm_num)
    · exact isUnit_diag_end (fun j ↦ Fin.elim0 j)
  have hcomm : ∀ i : Fin 3, ∀ f : Fin 2 → ℂ, Commute (Φ i) (ρH i f) := by
    intro i f
    fin_cases i <;> exact commute_diag_diagHeckeAction _ _ f
  have hdec : ∀ i : Fin 3, DirectSum.IsInternal fun π ↦ isotypicSubspace (ρH i) (χ π) := by
    intro i
    fin_cases i <;> exact isInternal_isotypic_diagHeckeAction _
  have hconc : ∀ i : Fin 3, i ≠ 1 → Subsingleton (isotypicSubspace (ρH i) (χ 0)) := by
    intro i hi
    fin_cases i
    · dsimp [H]
      exact ⟨fun a b ↦ Subtype.ext (funext fun j ↦ Fin.elim0 j)⟩
    · exact absurd rfl hi
    · dsimp [H]
      exact ⟨fun a b ↦ Subtype.ext (funext fun j ↦ Fin.elim0 j)⟩
  have hmatch : ∀ fAway : Fin 2 → ℂ, ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
      gradedVirtualHeckeTrace H ρH Φ (2 - 1) r fAway =
        discreteAutomorphicTrace complexParamFour 2 poincarePolyUniv_complex_four_two_isUnit
          m_disc (fun π_inf ↦ eulerPoincareTrace 2 (ep π_inf)) α χ
          (kottwitzTransferHecke complexParamFour 2 poincarePolyUniv_complex_four_two_isUnit
            (Real.sqrt (4 : ℝ) : ℂ) r) fAway := by
    intro fAway
    refine ⟨7, fun r _ ↦ ?_⟩
    have h0 : LinearMap.trace ℂ (H 0) (((Φ 0) ^ r) ∘ₗ ρH 0 fAway) = 0 := by
      have hT : (((Φ 0) ^ r) ∘ₗ ρH 0 fAway) = 0 := by
        ext v j
        exact Fin.elim0 j
      rw [hT, map_zero]
    have h2 : LinearMap.trace ℂ (H 2) (((Φ 2) ^ r) ∘ₗ ρH 2 fAway) = 0 := by
      have hT : (((Φ 2) ^ r) ∘ₗ ρH 2 fAway) = 0 := by
        ext v j
        exact Fin.elim0 j
      rw [hT, map_zero]
    have h1 : LinearMap.trace ℂ (H 1) (((Φ 1) ^ r) ∘ₗ ρH 1 fAway) =
        ∑ j : Fin 6, (d j) ^ r * fAway (owner j) :=
      trace_diag_comp_diagHeckeAction owner d fAway r
    change ∑ i : Fin 3, (-1 : ℂ) ^ ((2 - 1) + i.1) *
        LinearMap.trace ℂ (H i) (((Φ i) ^ r) ∘ₗ ρH i fAway) = _
    rw [Fin.sum_univ_three]
    change (-1 : ℂ) ^ (2 - 1 + 0) * LinearMap.trace ℂ (H 0) (((Φ 0) ^ r) ∘ₗ ρH 0 fAway) +
        (-1 : ℂ) ^ (2 - 1 + 1) * LinearMap.trace ℂ (H 1) (((Φ 1) ^ r) ∘ₗ ρH 1 fAway) +
        (-1 : ℂ) ^ (2 - 1 + 2) * LinearMap.trace ℂ (H 2) (((Φ 2) ^ r) ∘ₗ ρH 2 fAway) = _
    rw [h0, h2, h1, discreteAutomorphicTrace_kottwitzTransfer, Fin.sum_univ_two, hmult0, hmult1,
      hsqrt4]
    simp only [Fin.isValue, Nat.reduceSub, pow_one, mul_one, Fin.sum_univ_six,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      d, owner, α, χ, Pi.evalAlgHom_apply, Units.val_mk0, Int.cast_ofNat, Int.cast_one,
      one_mul, mul_zero, zero_add, add_zero, show (-1 : ℂ) ^ (1 + 1) = 1 by norm_num]
    have hpow4 : (4 : ℂ) ^ r = (2 : ℂ) ^ (r * 2) := by
      rw [mul_comm, pow_mul]
      norm_num
    have h6 : (6 : ℂ) ^ r = (2 : ℂ) ^ r * (3 : ℂ) ^ r := by rw [← mul_pow]; norm_num
    have h10 : (10 : ℂ) ^ r = (2 : ℂ) ^ r * (5 : ℂ) ^ r := by rw [← mul_pow]; norm_num
    have h14 : (14 : ℂ) ^ r = (2 : ℂ) ^ r * (7 : ℂ) ^ r := by rw [← mul_pow]; norm_num
    rw [hpow4, h6, h10, h14]
    ring
  obtain ⟨_, hdim, hall, hrev_hecke, _⟩ :=
    kht_middle_degree_complex_local_L_factor hq complexParamFour (by norm_num : 0 < 2)
      poincarePolyUniv_complex_four_two_isUnit H ρH Φ hΦ hcomm χ (piEvalAlgHom_injective 2)
      hdec m_disc ep α hmatch 0 1 rfl hconc
  have ha : (automorphicMultiplicity m_disc ep 2 0).toNat = 2 := by
    rw [hmult0]
    rfl
  rw [ha] at hdim hall hrev_hecke
  have hrpow1 : ((4 : ℝ) ^ (((1 * (2 - 1) : ℕ) : ℝ) / 2) : ℝ) = 2 := by
    norm_num [← Real.sqrt_eq_rpow]
  have hrpow2 : ((4 : ℝ) ^ (((2 * (2 - 1) : ℕ) : ℝ) / 2) : ℝ) = 4 := by
    norm_num
  have htr1 : LinearMap.trace ℂ R Φ_R = 32 := by
    have h := hall 1
    rw [hrpow1] at h
    simp only [pow_one, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, α,
      Units.val_mk0, Nat.cast_ofNat] at h
    norm_num at h
    exact h
  have htr2 : LinearMap.trace ℂ R (Φ_R ^ 2) = 272 := by
    have h := hall 2
    rw [hrpow2] at h
    simp only [Nat.cast_ofNat, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, α,
      Units.val_mk0] at h
    norm_num at h
    exact h
  have hprod :
      heckeCharPoly complexParamFour 2 poincarePolyUniv_complex_four_two_isUnit
        (Real.sqrt (4 : ℝ) : ℂ) (α 0) =
        (1 - Polynomial.C (6 : ℂ) * Polynomial.X) * (1 - Polynomial.C (10 : ℂ) * Polynomial.X) := by
    rw [heckeCharPoly_eq_prod, Fin.prod_univ_two, hsqrt4]
    simp only [Nat.reduceSub, pow_one, Matrix.cons_val_zero, Matrix.cons_val_one, α, Units.val_mk0]
    norm_num
  refine ⟨hmult0, hdim, htr1, htr2, hrev_hecke, ?_⟩
  rw [hrev_hecke, hprod, mul_pow]

/-- Concrete $n = 3$ instantiation of `kht_middle_degree_complex_local_L_factor` with $q_w = 4$,
a single finite automorphic representation $\alpha(\pi_0) = (2, 3, 7)$ ($m_{\mathrm{disc}} = 1$),
$\chi_{\mathrm{EP}} = 1$, and cohomology concentrated in middle degree $i_0 = 2$ of
dimension $3$. -/
theorem gl3_isotypic_matching_example :
    let α : Fin 1 → Fin 3 → ℂˣ :=
      ![![Units.mk0 (2 : ℂ) (by norm_num), Units.mk0 (3 : ℂ) (by norm_num),
          Units.mk0 (7 : ℂ) (by norm_num)]]
    let m_disc : Fin 1 → Fin 1 → ℕ := fun _ _ ↦ 1
    let ep : Fin 1 → ℤ := fun _ ↦ 1
    let owner : Fin 3 → Fin 1 := fun _ ↦ 0
    let d : Fin 3 → ℂ := ![8, 12, 28]
    let H : Fin 4 → Type := fun i ↦ Fin (![0, 0, 3, 0] i) → ℂ
    let ρH : ∀ i : Fin 4, (Fin 1 → ℂ) →ₐ[ℂ] Module.End ℂ (H i) := fun
      | ⟨0, _⟩ => diagHeckeAction Fin.elim0
      | ⟨1, _⟩ => diagHeckeAction Fin.elim0
      | ⟨2, _⟩ => diagHeckeAction owner
      | ⟨3, _⟩ => diagHeckeAction Fin.elim0
    let Φ : ∀ i : Fin 4, Module.End ℂ (H i) := fun
      | ⟨0, _⟩ => Matrix.toLin' (Matrix.diagonal Fin.elim0)
      | ⟨1, _⟩ => Matrix.toLin' (Matrix.diagonal Fin.elim0)
      | ⟨2, _⟩ => Matrix.toLin' (Matrix.diagonal d)
      | ⟨3, _⟩ => Matrix.toLin' (Matrix.diagonal Fin.elim0)
    let χ : Fin 1 → ((Fin 1 → ℂ) →ₐ[ℂ] ℂ) := fun π ↦ Pi.evalAlgHom ℂ (fun _ ↦ ℂ) π
    let R := isotypicSubspace (ρH 2) (χ 0)
    let Φ_R : Module.End ℂ R :=
      (Φ 2).restrict
        (mem_isotypicSubspace_of_commute (ρH 2) (χ 0) (commute_diag_diagHeckeAction owner d))
    automorphicMultiplicity m_disc ep 3 0 = 1 ∧
      Module.finrank ℂ R = 3 ∧
      LinearMap.trace ℂ R Φ_R = 48 ∧
      LinearMap.projectiveCharpolyRev Φ_R =
        heckeCharPoly complexParamFour 3 poincarePolyUniv_complex_four_three_isUnit
          (Real.sqrt (4 : ℝ) : ℂ) (α 0) ∧
      LinearMap.projectiveCharpolyRev Φ_R =
        (1 - Polynomial.C (8 : ℂ) * Polynomial.X) *
          (1 - Polynomial.C (12 : ℂ) * Polynomial.X) *
          (1 - Polynomial.C (28 : ℂ) * Polynomial.X) := by
  intro α m_disc ep owner d H ρH Φ χ R Φ_R
  have hmult0 : automorphicMultiplicity m_disc ep 3 0 = 1 := by rfl
  have hq : (0 : ℝ) < 4 := by norm_num
  have hsqrt4 : (Real.sqrt (4 : ℝ) : ℂ) = 2 := by
    have hs : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp [hs]
  have hΦ : ∀ i : Fin 4, IsUnit (Φ i) := by
    intro i
    fin_cases i
    · exact isUnit_diag_end (fun j ↦ Fin.elim0 j)
    · exact isUnit_diag_end (fun j ↦ Fin.elim0 j)
    · exact isUnit_diag_end (fun j ↦ by fin_cases j <;> dsimp [d] <;> norm_num)
    · exact isUnit_diag_end (fun j ↦ Fin.elim0 j)
  have hcomm : ∀ i : Fin 4, ∀ f : Fin 1 → ℂ, Commute (Φ i) (ρH i f) := by
    intro i f
    fin_cases i <;> exact commute_diag_diagHeckeAction _ _ f
  have hdec : ∀ i : Fin 4, DirectSum.IsInternal fun π ↦ isotypicSubspace (ρH i) (χ π) := by
    intro i
    fin_cases i <;> exact isInternal_isotypic_diagHeckeAction _
  have hconc : ∀ i : Fin 4, i ≠ 2 → Subsingleton (isotypicSubspace (ρH i) (χ 0)) := by
    intro i hi
    fin_cases i
    · dsimp [H]
      exact ⟨fun a b ↦ Subtype.ext (funext fun j ↦ Fin.elim0 j)⟩
    · dsimp [H]
      exact ⟨fun a b ↦ Subtype.ext (funext fun j ↦ Fin.elim0 j)⟩
    · exact absurd rfl hi
    · dsimp [H]
      exact ⟨fun a b ↦ Subtype.ext (funext fun j ↦ Fin.elim0 j)⟩
  have hmatch : ∀ fAway : Fin 1 → ℂ, ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
      gradedVirtualHeckeTrace H ρH Φ (3 - 1) r fAway =
        discreteAutomorphicTrace complexParamFour 3 poincarePolyUniv_complex_four_three_isUnit
          m_disc (fun π_inf ↦ eulerPoincareTrace 3 (ep π_inf)) α χ
          (kottwitzTransferHecke complexParamFour 3 poincarePolyUniv_complex_four_three_isUnit
            (Real.sqrt (4 : ℝ) : ℂ) r) fAway := by
    intro fAway
    refine ⟨7, fun r _ ↦ ?_⟩
    have h0 : LinearMap.trace ℂ (H 0) (((Φ 0) ^ r) ∘ₗ ρH 0 fAway) = 0 := by
      have hT : (((Φ 0) ^ r) ∘ₗ ρH 0 fAway) = 0 := by
        ext v j
        exact Fin.elim0 j
      rw [hT, map_zero]
    have h1 : LinearMap.trace ℂ (H 1) (((Φ 1) ^ r) ∘ₗ ρH 1 fAway) = 0 := by
      have hT : (((Φ 1) ^ r) ∘ₗ ρH 1 fAway) = 0 := by
        ext v j
        exact Fin.elim0 j
      rw [hT, map_zero]
    have h3 : LinearMap.trace ℂ (H 3) (((Φ 3) ^ r) ∘ₗ ρH 3 fAway) = 0 := by
      have hT : (((Φ 3) ^ r) ∘ₗ ρH 3 fAway) = 0 := by
        ext v j
        exact Fin.elim0 j
      rw [hT, map_zero]
    have h2 : LinearMap.trace ℂ (H 2) (((Φ 2) ^ r) ∘ₗ ρH 2 fAway) =
        ∑ j : Fin 3, (d j) ^ r * fAway (owner j) :=
      trace_diag_comp_diagHeckeAction owner d fAway r
    change ∑ i : Fin 4, (-1 : ℂ) ^ ((3 - 1) + i.1) *
        LinearMap.trace ℂ (H i) (((Φ i) ^ r) ∘ₗ ρH i fAway) = _
    rw [Fin.sum_univ_four]
    change (-1 : ℂ) ^ (3 - 1 + 0) * LinearMap.trace ℂ (H 0) (((Φ 0) ^ r) ∘ₗ ρH 0 fAway) +
        (-1 : ℂ) ^ (3 - 1 + 1) * LinearMap.trace ℂ (H 1) (((Φ 1) ^ r) ∘ₗ ρH 1 fAway) +
        (-1 : ℂ) ^ (3 - 1 + 2) * LinearMap.trace ℂ (H 2) (((Φ 2) ^ r) ∘ₗ ρH 2 fAway) +
        (-1 : ℂ) ^ (3 - 1 + 3) * LinearMap.trace ℂ (H 3) (((Φ 3) ^ r) ∘ₗ ρH 3 fAway) = _
    rw [h0, h1, h3, h2, discreteAutomorphicTrace_kottwitzTransfer, Fin.sum_univ_one, hmult0,
      hsqrt4]
    simp only [Fin.isValue, Nat.reduceSub, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, d, owner, α, χ, Pi.evalAlgHom_apply, Units.val_mk0,
      Int.cast_one, one_mul, mul_zero, zero_add, add_zero,
      show (-1 : ℂ) ^ (2 + 2) = 1 by norm_num]
    have hpow2 : (2 : ℂ) ^ (r * 2) = 4 ^ r := by
      rw [mul_comm, pow_mul]
      norm_num
    have h8 : (8 : ℂ) ^ r = (2 : ℂ) ^ r * (4 : ℂ) ^ r := by rw [← mul_pow]; norm_num
    have h12 : (12 : ℂ) ^ r = (3 : ℂ) ^ r * (4 : ℂ) ^ r := by rw [← mul_pow]; norm_num
    have h28 : (28 : ℂ) ^ r = (7 : ℂ) ^ r * (4 : ℂ) ^ r := by rw [← mul_pow]; norm_num
    rw [hpow2, h8, h12, h28]
    ring
  obtain ⟨_, hdim, hall, hrev_hecke, _⟩ :=
    kht_middle_degree_complex_local_L_factor hq complexParamFour (by norm_num : 0 < 3)
      poincarePolyUniv_complex_four_three_isUnit H ρH Φ hΦ hcomm χ (piEvalAlgHom_injective 1)
      hdec m_disc ep α hmatch 0 2 rfl hconc
  have ha : (automorphicMultiplicity m_disc ep 3 0).toNat = 1 := by
    rw [hmult0]
    rfl
  rw [ha] at hdim hall hrev_hecke
  rw [mul_one] at hdim
  rw [pow_one] at hrev_hecke
  have htr1 : LinearMap.trace ℂ R Φ_R = 48 := by
    have h := hall 1
    simp only [pow_one, one_mul, Nat.cast_one, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, α, Units.val_mk0,
      show ((4 : ℝ) ^ (((1 * (3 - 1) : ℕ) : ℝ) / 2) : ℝ) = 4 by norm_num] at h
    norm_num at h
    exact h
  have hprod :
      heckeCharPoly complexParamFour 3 poincarePolyUniv_complex_four_three_isUnit
        (Real.sqrt (4 : ℝ) : ℂ) (α 0) =
        (1 - Polynomial.C (8 : ℂ) * Polynomial.X) *
          (1 - Polynomial.C (12 : ℂ) * Polynomial.X) *
          (1 - Polynomial.C (28 : ℂ) * Polynomial.X) := by
    rw [heckeCharPoly_eq_prod, Fin.prod_univ_three, hsqrt4]
    simp only [Nat.reduceSub, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      α, Units.val_mk0]
    norm_num
  refine ⟨hmult0, hdim, htr1, hrev_hecke, ?_⟩
  rw [hrev_hecke, hprod]

end ConcreteExamples

/-! ### Section 3: Opposite-Parity Graded Cancellation Counterexample -/

section SharpnessCounterexample

/-- Negative sharpness example: with $H^0 = H^1 = \mathbb{C}$, Frobenius acting by multiplication
by $6$ in both degrees, and `signShift = 1`, opposite-parity cancellation forces the graded virtual
trace to vanish identically for every `r : ℕ` even though `H 1` is one-dimensional. -/
theorem graded_cancellation_counterexample :
    let H : Fin 2 → Type := fun _ ↦ ℂ
    let Φ : ∀ i : Fin 2, Module.End ℂ (H i) := fun _ ↦ (6 : ℂ) • LinearMap.id
    (∀ r : ℕ, gradedVirtualTrace H Φ 1 r = 0) ∧
      Module.finrank ℂ (H 1) = 1 ∧
      ∑ i : Fin 2, (-1 : ℤ) ^ (1 + i.1) * (Module.finrank ℂ (H i) : ℤ) = 0 := by
  intro H Φ
  refine ⟨fun r ↦ ?_, ?_, ?_⟩
  · have hpow (i : Fin 2) : Φ i ^ r = (6 : ℂ) ^ r • LinearMap.id := by
      induction r with
      | zero =>
        ext
        simp
      | succ k ih =>
        rw [pow_succ, ih, Module.End.mul_eq_comp]
        ext
        simp [Φ, pow_succ', mul_comm]
    rw [gradedVirtualTrace_def, Fin.sum_univ_two]
    simp only [hpow, map_smul, LinearMap.trace_id, smul_eq_mul]
    have hf : Module.finrank ℂ ℂ = 1 := Module.finrank_self ℂ
    change (-1 : ℂ) ^ (1 + (0 : Fin 2).1) * ((6 : ℂ) ^ r * (Module.finrank ℂ ℂ : ℂ)) +
      (-1 : ℂ) ^ (1 + (1 : Fin 2).1) * ((6 : ℂ) ^ r * (Module.finrank ℂ ℂ : ℂ)) = 0
    rw [hf]
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_one, mul_one]
    ring
  · simp [H]
  · simp [H, Fin.sum_univ_two]

end SharpnessCounterexample

end PaperLib.AlgebraicGeometry.ShimuraVariety.StabilizedShimuraTraceVirtual
