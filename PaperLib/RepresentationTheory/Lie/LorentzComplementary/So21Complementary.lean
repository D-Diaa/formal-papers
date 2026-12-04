/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.RepresentationTheory.Lie.Lorentz.RootSpace
public import PaperLib.RepresentationTheory.Lie.LorentzComplementary.SphericalDual
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Data.Finsupp.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases

/-!
# Harish-Chandra $(\mathfrak{so}(2, 1), \mathrm{SO}(2))$-Module for the Complementary Series

This module constructs the genuine spherical complementary-series Harish-Chandra
$(\mathfrak{so}(2, 1), \mathrm{SO}(2))$-module $(\mathcal{H}_\nu, \mathrm{d}\pi_\nu)$ for
spectral parameter $\nu \in (0, 1 / 2)$ on the $\mathbb{Z}$-indexed $K = \mathrm{SO}(2)$
orthonormal weight basis $\{e_k\}_{k \in \mathbb{Z}}$ (`ℤ →₀ ℂ` for $K$-finite vectors and
weighted $\ell^2(\mathbb{Z}; \mathbb{C})$ for Sobolev completions $W^s(\mathcal{H}_\nu)$):

1. **Genuine $\mathfrak{so}(2, 1)$ Lie algebra representation (`so21ComplementaryRep`)**:
   a `LieHom ℝ (PaperLib.LieAlgebra.lorentzLieAlgebra 2 ℝ) (Module.End ℝ (ℤ →₀ ℂ))` acting via
   the exact Bargmann ladder weights $\lambda_k(\nu) = \sqrt{(k + 1 / 2)^2 - \nu^2}$, with compact
   rotation $\Theta = \frac{1}{2}(U - \tilde{U})$ diagonal ($L_\Theta(e_k) = i k e_k$), Cartan
   boost $L_Y(e_k) = \frac{1}{2}(\lambda_k e_{k + 1} - \lambda_{k - 1} e_{k - 1})$, and horocycle
   generators $L_U(e_k) = i k e_k + \frac{i}{2}(\lambda_k e_{k + 1} + \lambda_{k - 1} e_{k - 1})$,
   $L_{\tilde{U}}(e_k) = -i k e_k + \frac{i}{2}(\lambda_k e_{k + 1} + \lambda_{k - 1} e_{k - 1})$.
2. **Formal unitarity (skew-adjointness)**: $\langle L_X f, g \rangle + \langle f, L_X g \rangle
   = 0$ for all $X \in \mathfrak{so}(2, 1; \mathbb{R})$ and $f, g \in \mathbb{Z} \to_0 \mathbb{C}$
   (`so21ComplementaryRep_skewAdjoint`).
3. **Exact Casimir eigenvalue**: $\Box = -L_Y^2 - \frac{1}{2}(L_U L_{\tilde{U}} +
   L_{\tilde{U}} L_U)$ acts by $\frac{1}{4} - \nu^2 = \mathrm{sphericalCasimirG}\,2\,\nu$ on
   every $K$-finite vector (`so21ComplementaryCasimir_apply`).
4. **Exact $U$-invariant Flaminio–Forni distributions and sharp Sobolev thresholds**:
   explicit Gamma-ratio coefficient sequences $d^\pm_\nu : \mathbb{Z} \to \mathbb{R}$ satisfying
   $\mathcal{D}^\pm_\nu(L_U f) = 0$ and
   $\mathcal{D}^\pm_\nu(L_Y f) = -\frac{1 \pm 2\nu}{2} \mathcal{D}^\pm_\nu(f)$, with sharp
   two-sided asymptotics $d^\pm_\nu(k)^2 \asymp (1 + |k|)^{\pm 2\nu}$, sharp Sobolev threshold
   $s > \frac{1 \pm 2\nu}{2}$, and continuous extensions on `So21Sobolev s`.
5. **Geodesic non-invariance of $\mathcal{I}_U(\mathcal{H}_\nu)^\perp$**:
   an explicit $K$-finite vector $R \in \ker \mathcal{D}^+_\nu \cap \ker \mathcal{D}^-_\nu$
   orthogonal to both biorthogonal duals $g^\pm_\nu$ whose genuine $\mathfrak{so}(2, 1)$ geodesic
   Lie derivative $L_Y R$ has strictly nonzero pairing with $g^+_\nu$
   (`exists_kFinite_ker_and_perp_not_geodesic_invariant`).

## Main definitions

* `PaperLib.Representation.so21LadderWeight`, `PaperLib.Representation.so21OpY`,
  `PaperLib.Representation.so21OpU`, `PaperLib.Representation.so21OpUTilde`,
  `PaperLib.Representation.so21OpTheta`, `PaperLib.Representation.so21ComplementaryRep`,
  `PaperLib.Representation.so21Inner`, `PaperLib.Representation.so21ComplementaryCasimir`,
  `PaperLib.Representation.so21DistCoeffPlus`, `PaperLib.Representation.so21DistCoeffMinus`,
  `PaperLib.Representation.so21DistKFinitePlus`, `PaperLib.Representation.so21DistKFiniteMinus`,
  `PaperLib.Representation.So21Sobolev`, `PaperLib.Representation.so21DistPlusCLM`,
  `PaperLib.Representation.so21DistMinusCLM`, `PaperLib.Representation.so21BiorthDualPlus`,
  `PaperLib.Representation.so21BiorthDualMinus`.

## Main results

* `PaperLib.Representation.so21ComplementaryRep_skewAdjoint`,
  `PaperLib.Representation.so21ComplementaryCasimir_apply`,
  `PaperLib.Representation.so21DistKFinitePlus_opU`,
  `PaperLib.Representation.so21DistKFiniteMinus_opU`,
  `PaperLib.Representation.so21DistKFinitePlus_opY`,
  `PaperLib.Representation.so21DistKFiniteMinus_opY`,
  `PaperLib.Representation.summable_so21DistCoeffPlus_sq_div_iff`,
  `PaperLib.Representation.summable_so21DistCoeffMinus_sq_div_iff`,
  `PaperLib.Representation.exists_kFinite_perp_not_geodesic_invariant`,
  `PaperLib.Representation.exists_kFinite_ker_and_perp_not_geodesic_invariant`.

## References

* V. Bargmann, *Irreducible Unitary Representations of the Lorentz Group*, Ann. of Math. (2) 48
  (1947), 568–640, `doi:10.2307/1969129`.
* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Birkhäuser, 2002, ISBN: 9780817642594.
* L. Flaminio and G. Forni, *Invariant distributions and time averages for horocycle flows*, Duke
  Math. J. 119 (2003), no. 3, 465–526, `doi:10.1215/s0012-7094-03-11932-8`.
-/

public section

noncomputable section

open Complex Finset Real
open scoped ENNReal InnerProductSpace

namespace PaperLib.Representation

open PaperLib.LieAlgebra (lorentzHalfSumRoots lorentzHalfSumRoots_def)

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-! ### 1. Bargmann ladder weights and $\mathfrak{so}(2, 1)$ operators on $K$-finite vectors -/

section BargmannOperators

/-- The Bargmann ladder weight $\lambda_k(\nu) = \sqrt{(k + 1 / 2)^2 - \nu^2}$ for
$k \in \mathbb{Z}$ and complementary-series parameter $\nu \in \mathbb{R}$. -/
@[expose] def so21LadderWeight (ν : ℝ) (k : ℤ) : ℝ :=
  Real.sqrt (((k : ℝ) + 1 / 2) ^ 2 - ν ^ 2)

@[simp, grind =]
theorem so21LadderWeight_neg_param (ν : ℝ) (k : ℤ) :
    so21LadderWeight (-ν) k = so21LadderWeight ν k := by simp [so21LadderWeight]

/-- Positivity of the radicand $(k + 1 / 2)^2 - \nu^2 > 0$ for all $k \in \mathbb{Z}$ and
$|\nu| < 1 / 2$. -/
theorem so21LadderWeight_radicand_pos {ν : ℝ} (hν : |ν| < 1 / 2) (k : ℤ) :
    0 < ((k : ℝ) + 1 / 2) ^ 2 - ν ^ 2 := by
  have hk : (1 / 2 : ℝ) ≤ |(k : ℝ) + 1 / 2| := by
    by_cases h0 : (0 : ℤ) ≤ k
    · have hk0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h0
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt (not_le.mp h0)
      rw [abs_of_neg (by linarith)]; linarith
  have hsq : ν ^ 2 < ((k : ℝ) + 1 / 2) ^ 2 := by
    rw [← sq_abs ν, ← sq_abs ((k : ℝ) + 1 / 2)]
    exact pow_lt_pow_left₀ (lt_of_lt_of_le hν hk) (abs_nonneg ν) two_ne_zero
  linarith

theorem so21LadderWeight_pos {ν : ℝ} (hν : |ν| < 1 / 2) (k : ℤ) : 0 < so21LadderWeight ν k :=
  Real.sqrt_pos.mpr (so21LadderWeight_radicand_pos hν k)

theorem so21LadderWeight_sq {ν : ℝ} (hν : |ν| < 1 / 2) (k : ℤ) :
    so21LadderWeight ν k ^ 2 = ((k : ℝ) + 1 / 2) ^ 2 - ν ^ 2 :=
  Real.sq_sqrt (so21LadderWeight_radicand_pos hν k).le

theorem so21LadderWeight_neg_sub_one (ν : ℝ) (k : ℤ) :
    so21LadderWeight ν (-1 - k) = so21LadderWeight ν k := by
  dsimp only [so21LadderWeight]; congr 1; push_cast; ring

theorem so21LadderWeight_sq_sub_pred {ν : ℝ} (hν : |ν| < 1 / 2) (k : ℤ) :
    so21LadderWeight ν k ^ 2 - so21LadderWeight ν (k - 1) ^ 2 = 2 * (k : ℝ) := by
  rw [so21LadderWeight_sq hν k, so21LadderWeight_sq hν (k - 1)]; push_cast; ring

theorem so21LadderWeight_sq_add_pred {ν : ℝ} (hν : |ν| < 1 / 2) (k : ℤ) :
    so21LadderWeight ν k ^ 2 + so21LadderWeight ν (k - 1) ^ 2 =
      2 * (k : ℝ) ^ 2 + 1 / 2 - 2 * ν ^ 2 := by
  rw [so21LadderWeight_sq hν k, so21LadderWeight_sq hν (k - 1)]; push_cast; ring

/-- Complex-linear raising shift $E_+(e_k) = \lambda_k(\nu) e_{k + 1}$ on `ℤ →₀ ℂ`. -/
@[expose] def so21Raise (ν : ℝ) : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) :=
  Finsupp.lsum ℂ fun k ↦
    (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight
      (Finsupp.single (k + 1) ((so21LadderWeight ν k : ℝ) : ℂ))

/-- Complex-linear lowering shift $E_-(e_k) = \lambda_{k - 1}(\nu) e_{k - 1}$ on `ℤ →₀ ℂ`. -/
@[expose] def so21Lower (ν : ℝ) : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) :=
  Finsupp.lsum ℂ fun k ↦
    (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight
      (Finsupp.single (k - 1) ((so21LadderWeight ν (k - 1) : ℝ) : ℂ))

/-- Complex-linear compact rotation operator $L_\Theta(e_k) = i k e_k$ on `ℤ →₀ ℂ`. -/
@[expose] def so21OpThetaC : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) :=
  Finsupp.lsum ℂ fun k ↦
    (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (Finsupp.single k (Complex.I * (k : ℂ)))

@[simp]
theorem so21Raise_single (ν : ℝ) (k : ℤ) (c : ℂ) :
    so21Raise ν (Finsupp.single k c) =
      Finsupp.single (k + 1) (c * ((so21LadderWeight ν k : ℝ) : ℂ)) := by
  simp [so21Raise, Finsupp.lsum_single, Finsupp.smul_single]

@[simp]
theorem so21Lower_single (ν : ℝ) (k : ℤ) (c : ℂ) :
    so21Lower ν (Finsupp.single k c) =
      Finsupp.single (k - 1) (c * ((so21LadderWeight ν (k - 1) : ℝ) : ℂ)) := by
  simp [so21Lower, Finsupp.lsum_single, Finsupp.smul_single]

@[simp]
theorem so21OpThetaC_single (k : ℤ) (c : ℂ) :
    so21OpThetaC (Finsupp.single k c) = Finsupp.single k (c * (Complex.I * (k : ℂ))) := by
  simp [so21OpThetaC, Finsupp.lsum_single, Finsupp.smul_single]

/-- Complex-linear Cartan boost operator $L_Y = \frac{1}{2}(E_+ - E_-)$ on `ℤ →₀ ℂ`. -/
@[expose] def so21OpYC (ν : ℝ) : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) :=
  (1 / 2 : ℂ) • (so21Raise ν - so21Lower ν)

/-- Complex-linear horocycle operator $L_U = L_\Theta + \frac{i}{2}(E_+ + E_-)$ on `ℤ →₀ ℂ`. -/
@[expose] def so21OpUC (ν : ℝ) : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) :=
  so21OpThetaC + (Complex.I / 2 : ℂ) • (so21Raise ν + so21Lower ν)

/-- Complex-linear opposite horocycle operator $L_{\tilde{U}} = -L_\Theta + \frac{i}{2}(E_+ + E_-)$
on `ℤ →₀ ℂ`. -/
@[expose] def so21OpUTildeC (ν : ℝ) : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) :=
  -so21OpThetaC + (Complex.I / 2 : ℂ) • (so21Raise ν + so21Lower ν)

/-- Real-linear Cartan boost operator
$L_Y \in \mathrm{End}_{\mathbb{R}}(\mathbb{Z} \to_0 \mathbb{C})$. -/
@[expose] def so21OpY (ν : ℝ) : Module.End ℝ (ℤ →₀ ℂ) := (so21OpYC ν).restrictScalars ℝ

/-- Real-linear horocycle operator
$L_U \in \mathrm{End}_{\mathbb{R}}(\mathbb{Z} \to_0 \mathbb{C})$. -/
@[expose] def so21OpU (ν : ℝ) : Module.End ℝ (ℤ →₀ ℂ) := (so21OpUC ν).restrictScalars ℝ

/-- Real-linear opposite horocycle operator
$L_{\tilde{U}} \in \mathrm{End}_{\mathbb{R}}(\mathbb{Z} \to_0 \mathbb{C})$. -/
@[expose] def so21OpUTilde (ν : ℝ) : Module.End ℝ (ℤ →₀ ℂ) := (so21OpUTildeC ν).restrictScalars ℝ

/-- Real-linear compact rotation operator
$L_\Theta \in \mathrm{End}_{\mathbb{R}}(\mathbb{Z} \to_0 \mathbb{C})$. -/
@[expose] def so21OpTheta : Module.End ℝ (ℤ →₀ ℂ) := so21OpThetaC.restrictScalars ℝ

theorem so21OpY_apply_single (ν : ℝ) (k : ℤ) (c : ℂ) :
    so21OpY ν (Finsupp.single k c) =
      Finsupp.single (k + 1) ((1 / 2 : ℂ) * (c * ((so21LadderWeight ν k : ℝ) : ℂ))) -
      Finsupp.single (k - 1) ((1 / 2 : ℂ) * (c * ((so21LadderWeight ν (k - 1) : ℝ) : ℂ))) := by
  change (1 / 2 : ℂ) • (so21Raise ν (Finsupp.single k c) - so21Lower ν (Finsupp.single k c)) = _
  rw [so21Raise_single, so21Lower_single, smul_sub, Finsupp.smul_single, Finsupp.smul_single]; rfl

theorem so21OpU_apply_single (ν : ℝ) (k : ℤ) (c : ℂ) :
    so21OpU ν (Finsupp.single k c) =
      Finsupp.single k (c * (Complex.I * (k : ℂ))) +
      Finsupp.single (k + 1) ((Complex.I / 2 : ℂ) * (c * ((so21LadderWeight ν k : ℝ) : ℂ))) +
      Finsupp.single (k - 1)
        ((Complex.I / 2 : ℂ) * (c * ((so21LadderWeight ν (k - 1) : ℝ) : ℂ))) := by
  change so21OpThetaC (Finsupp.single k c) +
    (Complex.I / 2 : ℂ) • (so21Raise ν (Finsupp.single k c) + so21Lower ν (Finsupp.single k c)) = _
  rw [so21OpThetaC_single, so21Raise_single, so21Lower_single, smul_add, Finsupp.smul_single,
    Finsupp.smul_single, add_assoc]; rfl

theorem so21OpUTilde_apply_single (ν : ℝ) (k : ℤ) (c : ℂ) :
    so21OpUTilde ν (Finsupp.single k c) =
      Finsupp.single k (-(c * (Complex.I * (k : ℂ)))) +
      Finsupp.single (k + 1) ((Complex.I / 2 : ℂ) * (c * ((so21LadderWeight ν k : ℝ) : ℂ))) +
      Finsupp.single (k - 1)
        ((Complex.I / 2 : ℂ) * (c * ((so21LadderWeight ν (k - 1) : ℝ) : ℂ))) := by
  change -(so21OpThetaC (Finsupp.single k c)) +
    (Complex.I / 2 : ℂ) • (so21Raise ν (Finsupp.single k c) + so21Lower ν (Finsupp.single k c)) = _
  rw [so21OpThetaC_single, so21Raise_single, so21Lower_single, smul_add, Finsupp.smul_single,
    Finsupp.smul_single, Finsupp.single_neg, add_assoc]; rfl

theorem so21OpTheta_apply_single (k : ℤ) (c : ℂ) :
    so21OpTheta (Finsupp.single k c) = Finsupp.single k (c * (Complex.I * (k : ℂ))) :=
  so21OpThetaC_single k c

private lemma so21Raise_apply_coord (ν : ℝ) (f : ℤ →₀ ℂ) (j : ℤ) :
    so21Raise ν f j = ((so21LadderWeight ν (j - 1) : ℝ) : ℂ) * f (j - 1) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ => simp only [map_add, Finsupp.coe_add, Pi.add_apply, ih₁, ih₂]; ring
  | single k c =>
    rw [so21Raise_single, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : k = j - 1
    · subst h; simp [show j - 1 + 1 = j by omega, mul_comm]
    · simp [h, show k + 1 ≠ j by omega]

private lemma so21Lower_apply_coord (ν : ℝ) (f : ℤ →₀ ℂ) (j : ℤ) :
    so21Lower ν f j = ((so21LadderWeight ν j : ℝ) : ℂ) * f (j + 1) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ => simp only [map_add, Finsupp.coe_add, Pi.add_apply, ih₁, ih₂]; ring
  | single k c =>
    rw [so21Lower_single, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : k = j + 1
    · subst h; simp [show j + 1 - 1 = j by omega, mul_comm]
    · simp [h, show k - 1 ≠ j by omega]

private lemma so21OpThetaC_apply_coord (f : ℤ →₀ ℂ) (j : ℤ) :
    so21OpThetaC f j = Complex.I * (j : ℂ) * f j := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ => simp only [map_add, Finsupp.coe_add, Pi.add_apply, ih₁, ih₂]; ring
  | single k c =>
    rw [so21OpThetaC_single, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; ring
    · simp

private lemma so21OpYC_apply_coord (ν : ℝ) (f : ℤ →₀ ℂ) (j : ℤ) :
    so21OpYC ν f j =
      (1 / 2 : ℂ) * (((so21LadderWeight ν (j - 1) : ℝ) : ℂ) * f (j - 1) -
        ((so21LadderWeight ν j : ℝ) : ℂ) * f (j + 1)) := by
  simp [so21OpYC, so21Raise_apply_coord, so21Lower_apply_coord]

private lemma so21OpUC_apply_coord (ν : ℝ) (f : ℤ →₀ ℂ) (j : ℤ) :
    so21OpUC ν f j =
      Complex.I * (j : ℂ) * f j +
      (Complex.I / 2 : ℂ) * (((so21LadderWeight ν (j - 1) : ℝ) : ℂ) * f (j - 1) +
        ((so21LadderWeight ν j : ℝ) : ℂ) * f (j + 1)) := by
  simp [so21OpUC, so21OpThetaC_apply_coord, so21Raise_apply_coord, so21Lower_apply_coord]; ring

private lemma so21OpUTildeC_apply_coord (ν : ℝ) (f : ℤ →₀ ℂ) (j : ℤ) :
    so21OpUTildeC ν f j =
      -(Complex.I * (j : ℂ) * f j) +
      (Complex.I / 2 : ℂ) * (((so21LadderWeight ν (j - 1) : ℝ) : ℂ) * f (j - 1) +
        ((so21LadderWeight ν j : ℝ) : ℂ) * f (j + 1)) := by
  simp [so21OpUTildeC, so21OpThetaC_apply_coord, so21Raise_apply_coord, so21Lower_apply_coord]; ring

private lemma so21OpYC_comp_opUC_sub (ν : ℝ) (hν : |ν| < 1 / 2) :
    so21OpYC ν ∘ₗ so21OpUC ν - so21OpUC ν ∘ₗ so21OpYC ν = -so21OpUC ν := by
  apply LinearMap.ext; intro f; ext j
  have hdiff : ((so21LadderWeight ν j : ℝ) : ℂ) ^ 2 - ((so21LadderWeight ν (j - 1) : ℝ) : ℂ) ^ 2 =
      2 * (j : ℂ) := by
    have h := congrArg (fun r : ℝ ↦ (r : ℂ)) (so21LadderWeight_sq_sub_pred hν j)
    push_cast at h; exact h
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply, Finsupp.coe_sub,
    Finsupp.coe_neg, Pi.sub_apply, Pi.neg_apply, so21OpYC_apply_coord, so21OpUC_apply_coord,
    show j - 1 + 1 = j by omega, show j + 1 - 1 = j by omega]
  push_cast
  linear_combination -(Complex.I / 2 : ℂ) * f j * hdiff

private lemma so21OpYC_comp_opUTildeC_sub (ν : ℝ) (hν : |ν| < 1 / 2) :
    so21OpYC ν ∘ₗ so21OpUTildeC ν - so21OpUTildeC ν ∘ₗ so21OpYC ν = so21OpUTildeC ν := by
  apply LinearMap.ext; intro f; ext j
  have hdiff : ((so21LadderWeight ν j : ℝ) : ℂ) ^ 2 - ((so21LadderWeight ν (j - 1) : ℝ) : ℂ) ^ 2 =
      2 * (j : ℂ) := by
    have h := congrArg (fun r : ℝ ↦ (r : ℂ)) (so21LadderWeight_sq_sub_pred hν j)
    push_cast at h; exact h
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, Finsupp.coe_sub, Pi.sub_apply,
    so21OpYC_apply_coord, so21OpUTildeC_apply_coord,
    show j - 1 + 1 = j by omega, show j + 1 - 1 = j by omega]
  push_cast
  linear_combination -(Complex.I / 2 : ℂ) * f j * hdiff

private lemma so21OpUTildeC_comp_opUC_sub (ν : ℝ) :
    so21OpUTildeC ν ∘ₗ so21OpUC ν - so21OpUC ν ∘ₗ so21OpUTildeC ν = (2 : ℂ) • so21OpYC ν := by
  apply LinearMap.ext; intro f; ext j
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, Finsupp.coe_sub,
    Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, so21OpYC_apply_coord,
    so21OpUC_apply_coord, so21OpUTildeC_apply_coord,
    show j - 1 + 1 = j by omega, show j + 1 - 1 = j by omega]
  push_cast
  linear_combination
    (((so21LadderWeight ν j : ℝ) : ℂ) * f (j + 1) -
      ((so21LadderWeight ν (j - 1) : ℝ) : ℂ) * f (j - 1)) * Complex.I_sq

/-- Commutation relation $[L_Y, L_U] = -L_U$ in `Module.End ℝ (ℤ →₀ ℂ)`. -/
theorem lie_so21OpY_so21OpU {ν : ℝ} (hν : |ν| < 1 / 2) :
    ⁅so21OpY ν, so21OpU ν⁆ = -so21OpU ν := by
  apply LinearMap.ext; intro f
  have h := LinearMap.congr_fun (so21OpYC_comp_opUC_sub ν hν) f
  simpa [LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp, so21OpY, so21OpU] using h

/-- Commutation relation $[L_Y, L_{\tilde{U}}] = L_{\tilde{U}}$ in `Module.End ℝ (ℤ →₀ ℂ)`. -/
theorem lie_so21OpY_so21OpUTilde {ν : ℝ} (hν : |ν| < 1 / 2) :
    ⁅so21OpY ν, so21OpUTilde ν⁆ = so21OpUTilde ν := by
  apply LinearMap.ext; intro f
  have h := LinearMap.congr_fun (so21OpYC_comp_opUTildeC_sub ν hν) f
  simpa [LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp, so21OpY, so21OpUTilde] using h

/-- Commutation relation $[L_{\tilde{U}}, L_U] = 2 L_Y$ in `Module.End ℝ (ℤ →₀ ℂ)`. -/
theorem lie_so21OpUTilde_so21OpU (ν : ℝ) :
    ⁅so21OpUTilde ν, so21OpU ν⁆ = (2 : ℝ) • so21OpY ν := by
  apply LinearMap.ext; intro f; ext j
  have hj := congrArg (fun v : ℤ →₀ ℂ ↦ v j) (LinearMap.congr_fun (so21OpUTildeC_comp_opUC_sub ν) f)
  change (so21OpUTildeC ν (so21OpUC ν f) - so21OpUC ν (so21OpUTildeC ν f)) j =
    ((2 : ℝ) • so21OpYC ν f) j
  simpa [Complex.real_smul] using hj

/-! ### 2. Genuine `LieHom` from `PaperLib.LieAlgebra.lorentzLieAlgebra 2 ℝ` -/

/-- Cartan coordinate $c_Y(X)$ in the $\mathfrak{so}(2, 1)$ basis $\{Y, U, \tilde{U}\}$. -/
@[expose] def so21CoordY (X : PaperLib.LieAlgebra.lorentzLieAlgebra 2 ℝ) : ℝ :=
  X.1 (Sum.inl 1) (Sum.inr ())

/-- Horocycle coordinate $c_U(X)$ in the $\mathfrak{so}(2, 1)$ basis $\{Y, U, \tilde{U}\}$. -/
@[expose] def so21CoordU (X : PaperLib.LieAlgebra.lorentzLieAlgebra 2 ℝ) : ℝ :=
  (X.1 (Sum.inl 0) (Sum.inr ()) + X.1 (Sum.inl 0) (Sum.inl 1)) / 2

/-- Opposite horocycle coordinate $c_{\tilde{U}}(X)$ in $\{Y, U, \tilde{U}\}$. -/
@[expose] def so21CoordUTilde (X : PaperLib.LieAlgebra.lorentzLieAlgebra 2 ℝ) : ℝ :=
  (X.1 (Sum.inl 0) (Sum.inr ()) - X.1 (Sum.inl 0) (Sum.inl 1)) / 2

private lemma lorentzCartanGen_one_entry (x y : Fin 2 ⊕ Unit) :
    (PaperLib.LieAlgebra.lorentzCartanGen 1 ℝ : Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℝ) x y =
      if (x = Sum.inl 1 ∧ y = Sum.inr ()) ∨ (x = Sum.inr () ∧ y = Sum.inl 1) then 1 else 0 := by
  rw [PaperLib.LieAlgebra.lorentzCartanGen_def]
  rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
  · simp [PaperLib.LieAlgebra.lorentzBoostGen_apply_inl_inl]
  · fin_cases i <;> simp [PaperLib.LieAlgebra.lorentzBoostGen_apply_inl_inr]
  · fin_cases j <;> simp [PaperLib.LieAlgebra.lorentzBoostGen_apply_inr_inl]
  · simp [PaperLib.LieAlgebra.lorentzBoostGen_apply_inr_inr]

private lemma lorentzNilpotentU_zero_entry (x y : Fin 2 ⊕ Unit) :
    (PaperLib.LieAlgebra.lorentzNilpotentU 0 ℝ : Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℝ) x y =
      if (x = Sum.inl 0 ∧ y = Sum.inl 1) ∨ (x = Sum.inl 0 ∧ y = Sum.inr ()) ∨
        (x = Sum.inr () ∧ y = Sum.inl 0) then 1
      else if x = Sum.inl 1 ∧ y = Sum.inl 0 then -1 else 0 := by
  rw [PaperLib.LieAlgebra.lorentzNilpotentU_def]
  have h0 : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
  have h1 : (1 : Fin 2) = Fin.last 1 := rfl
  set e : Fin 1 → ℝ := Pi.single (Fin.last 0) (1 : ℝ)
  have he : e 0 = 1 := by simp [e]
  rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
  · fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, h0, h1]
    · simpa [he] using PaperLib.LieAlgebra.lorentzNegRootMap_apply_castSucc_castSucc 1 ℝ e 0 0
    · simpa [he] using PaperLib.LieAlgebra.lorentzNegRootMap_apply_castSucc_last 1 ℝ e 0
    · simpa [he] using PaperLib.LieAlgebra.lorentzNegRootMap_apply_last_castSucc 1 ℝ e 0
    · simpa [he] using PaperLib.LieAlgebra.lorentzNegRootMap_apply_last_last 1 ℝ e
  · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, h0, h1]
    · simpa [he] using PaperLib.LieAlgebra.lorentzNegRootMap_apply_castSucc_inr 1 ℝ e 0 ()
    · simpa [he] using PaperLib.LieAlgebra.lorentzNegRootMap_apply_last_inr 1 ℝ e ()
  · fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, h0, h1]
    · simpa [he] using PaperLib.LieAlgebra.lorentzNegRootMap_apply_inr_castSucc 1 ℝ e () 0
    · simpa [he] using PaperLib.LieAlgebra.lorentzNegRootMap_apply_inr_last 1 ℝ e ()
  · simp [PaperLib.LieAlgebra.lorentzNegRootMap_apply_inr_inr]

private lemma lorentzNilpotentUTilde_zero_entry (x y : Fin 2 ⊕ Unit) :
    (PaperLib.LieAlgebra.lorentzNilpotentUTilde 0 ℝ :
        Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℝ) x y =
      if (x = Sum.inl 1 ∧ y = Sum.inl 0) ∨ (x = Sum.inl 0 ∧ y = Sum.inr ()) ∨
        (x = Sum.inr () ∧ y = Sum.inl 0) then 1
      else if x = Sum.inl 0 ∧ y = Sum.inl 1 then -1 else 0 := by
  rw [PaperLib.LieAlgebra.lorentzNilpotentUTilde_def]
  have h0 : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
  have h1 : (1 : Fin 2) = Fin.last 1 := rfl
  set e : Fin 1 → ℝ := Pi.single (Fin.last 0) (1 : ℝ)
  have he : e 0 = 1 := by simp [e]
  rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
  · fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, h0, h1]
    · simpa [he] using PaperLib.LieAlgebra.lorentzPosRootMap_apply_castSucc_castSucc 1 ℝ e 0 0
    · simpa [he] using PaperLib.LieAlgebra.lorentzPosRootMap_apply_castSucc_last 1 ℝ e 0
    · simpa [he] using PaperLib.LieAlgebra.lorentzPosRootMap_apply_last_castSucc 1 ℝ e 0
    · simpa [he] using PaperLib.LieAlgebra.lorentzPosRootMap_apply_last_last 1 ℝ e
  · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, h0, h1]
    · simpa [he] using PaperLib.LieAlgebra.lorentzPosRootMap_apply_castSucc_inr 1 ℝ e 0 ()
    · simpa [he] using PaperLib.LieAlgebra.lorentzPosRootMap_apply_last_inr 1 ℝ e ()
  · fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, h0, h1]
    · simpa [he] using PaperLib.LieAlgebra.lorentzPosRootMap_apply_inr_castSucc 1 ℝ e () 0
    · simpa [he] using PaperLib.LieAlgebra.lorentzPosRootMap_apply_inr_last 1 ℝ e ()
  · simp [PaperLib.LieAlgebra.lorentzPosRootMap_apply_inr_inr]

private lemma so21_decomp (X : PaperLib.LieAlgebra.lorentzLieAlgebra 2 ℝ) :
    X = so21CoordY X • PaperLib.LieAlgebra.lorentzCartanGen 1 ℝ +
      so21CoordU X • PaperLib.LieAlgebra.lorentzNilpotentU 0 ℝ +
      so21CoordUTilde X • PaperLib.LieAlgebra.lorentzNilpotentUTilde 0 ℝ := by
  have hX := (PaperLib.LieAlgebra.mem_lorentzLieAlgebra_iff_entries 2 ℝ X.1).mp X.2
  have hdiag := PaperLib.LieAlgebra.diag_eq_zero_of_mem_lorentzLieAlgebra 2 ℝ X.2
  apply Subtype.ext; ext x y
  change X.1 x y =
    so21CoordY X * (PaperLib.LieAlgebra.lorentzCartanGen 1 ℝ : Matrix _ _ ℝ) x y +
    so21CoordU X * (PaperLib.LieAlgebra.lorentzNilpotentU 0 ℝ : Matrix _ _ ℝ) x y +
    so21CoordUTilde X * (PaperLib.LieAlgebra.lorentzNilpotentUTilde 0 ℝ : Matrix _ _ ℝ) x y
  rw [lorentzCartanGen_one_entry, lorentzNilpotentU_zero_entry, lorentzNilpotentUTilde_zero_entry]
  rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
  · fin_cases i <;> fin_cases j
    · simp [hdiag (Sum.inl 0)]
    · simp [so21CoordU, so21CoordUTilde]; ring
    · simp only [Fin.zero_eta, Fin.mk_one, so21CoordU, so21CoordUTilde, reduceCtorEq, false_and,
        or_self, ↓reduceIte, mul_zero, zero_add, Sum.inl.injEq, Fin.one_eq_zero_iff,
        OfNat.ofNat_ne_one, and_false, or_false, and_self, mul_neg, mul_one]
      have hskew := hX.1 0 1; linarith
    · simp [hdiag (Sum.inl 1)]
  · fin_cases i
    · simp [so21CoordU, so21CoordUTilde]; ring
    · simp [so21CoordY]
  · fin_cases j
    · simp [so21CoordU, so21CoordUTilde, hX.2.1 0]; ring
    · simp [so21CoordY, hX.2.1 1]
  · simp [hdiag (Sum.inr ())]

private lemma so21Coord_unique {a b c : ℝ}
    (h : a • PaperLib.LieAlgebra.lorentzCartanGen 1 ℝ +
      b • PaperLib.LieAlgebra.lorentzNilpotentU 0 ℝ +
      c • PaperLib.LieAlgebra.lorentzNilpotentUTilde 0 ℝ = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  let M_Y : Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℝ :=
    PaperLib.LieAlgebra.lorentzCartanGen 1 ℝ
  let M_U : Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℝ :=
    PaperLib.LieAlgebra.lorentzNilpotentU 0 ℝ
  let M_UT : Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℝ :=
    PaperLib.LieAlgebra.lorentzNilpotentUTilde 0 ℝ
  have hM : ∀ x y : Fin 2 ⊕ Unit, a * M_Y x y + b * M_U x y + c * M_UT x y = 0 := fun x y ↦
    congrFun (congrFun (congrArg Subtype.val h) x) y
  have h1 := hM (Sum.inl 1) (Sum.inr ())
  have h2 := hM (Sum.inl 0) (Sum.inr ())
  have h3 := hM (Sum.inl 0) (Sum.inl 1)
  dsimp only [M_Y, M_U, M_UT] at h1 h2 h3
  rw [lorentzCartanGen_one_entry, lorentzNilpotentU_zero_entry,
    lorentzNilpotentUTilde_zero_entry] at h1 h2 h3
  simp at h1 h2 h3
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma lie_linear_comb_so21 {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (Y U UT : L) (hYU : ⁅Y, U⁆ = -U) (hYUT : ⁅Y, UT⁆ = UT)
    (hUTU : ⁅UT, U⁆ = (2 : ℝ) • Y) (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    ⁅a₁ • Y + b₁ • U + c₁ • UT, a₂ • Y + b₂ • U + c₂ • UT⁆ =
      (2 * (c₁ * b₂ - b₁ * c₂)) • Y + (b₁ * a₂ - a₁ * b₂) • U + (a₁ * c₂ - c₁ * a₂) • UT := by
  have hUY : ⁅U, Y⁆ = U := by rw [← lie_skew, hYU, neg_neg]
  have hUTY : ⁅UT, Y⁆ = -UT := by rw [← lie_skew, hYUT]
  have hUUT : ⁅U, UT⁆ = -((2 : ℝ) • Y) := by rw [← lie_skew, hUTU]
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, add_zero, zero_add,
    hYU, hYUT, hUTU, hUY, hUTY, hUUT, smul_neg, smul_smul]
  module

private lemma so21Coord_lie (X₁ X₂ : PaperLib.LieAlgebra.lorentzLieAlgebra 2 ℝ) :
    so21CoordY ⁅X₁, X₂⁆ =
      2 * (so21CoordUTilde X₁ * so21CoordU X₂ - so21CoordU X₁ * so21CoordUTilde X₂) ∧
    so21CoordU ⁅X₁, X₂⁆ =
      so21CoordU X₁ * so21CoordY X₂ - so21CoordY X₁ * so21CoordU X₂ ∧
    so21CoordUTilde ⁅X₁, X₂⁆ =
      so21CoordY X₁ * so21CoordUTilde X₂ - so21CoordUTilde X₁ * so21CoordY X₂ := by
  have h1 := (PaperLib.LieAlgebra.mem_lorentzLieAlgebra_iff_entries 2 ℝ X₁.1).mp X₁.2
  have h2 := (PaperLib.LieAlgebra.mem_lorentzLieAlgebra_iff_entries 2 ℝ X₂.1).mp X₂.2
  have hd1 := PaperLib.LieAlgebra.diag_eq_zero_of_mem_lorentzLieAlgebra 2 ℝ X₁.2
  have hd2 := PaperLib.LieAlgebra.diag_eq_zero_of_mem_lorentzLieAlgebra 2 ℝ X₂.2
  have hmul : ∀ x y : Fin 2 ⊕ Unit,
      (⁅X₁, X₂⁆.1 : Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℝ) x y =
        (X₁.1 x (Sum.inl 0) * X₂.1 (Sum.inl 0) y + X₁.1 x (Sum.inl 1) * X₂.1 (Sum.inl 1) y +
          X₁.1 x (Sum.inr ()) * X₂.1 (Sum.inr ()) y) -
        (X₂.1 x (Sum.inl 0) * X₁.1 (Sum.inl 0) y + X₂.1 x (Sum.inl 1) * X₁.1 (Sum.inl 1) y +
          X₂.1 x (Sum.inr ()) * X₁.1 (Sum.inr ()) y) := fun x y ↦ by
    change (X₁.1 * X₂.1 - X₂.1 * X₁.1) x y = _
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      Fintype.sum_unique]
  have hY := hmul (Sum.inl 1) (Sum.inr ())
  have hU1 := hmul (Sum.inl 0) (Sum.inr ())
  have hU2 := hmul (Sum.inl 0) (Sum.inl 1)
  have h101 : X₁.1 (Sum.inl 1) (Sum.inl 0) = -X₁.1 (Sum.inl 0) (Sum.inl 1) := by
    linarith [h1.1 0 1]
  have h201 : X₂.1 (Sum.inl 1) (Sum.inl 0) = -X₂.1 (Sum.inl 0) (Sum.inl 1) := by
    linarith [h2.1 0 1]
  have h1r1 : X₁.1 (Sum.inr ()) (Sum.inl 1) = X₁.1 (Sum.inl 1) (Sum.inr ()) := h1.2.1 1
  have h2r1 : X₂.1 (Sum.inr ()) (Sum.inl 1) = X₂.1 (Sum.inl 1) (Sum.inr ()) := h2.2.1 1
  have h1d0 : X₁.1 (Sum.inl 0) (Sum.inl 0) = 0 := hd1 (Sum.inl 0)
  have h1d1 : X₁.1 (Sum.inl 1) (Sum.inl 1) = 0 := hd1 (Sum.inl 1)
  have h1dr : X₁.1 (Sum.inr ()) (Sum.inr ()) = 0 := hd1 (Sum.inr ())
  have h2d0 : X₂.1 (Sum.inl 0) (Sum.inl 0) = 0 := hd2 (Sum.inl 0)
  have h2d1 : X₂.1 (Sum.inl 1) (Sum.inl 1) = 0 := hd2 (Sum.inl 1)
  have h2dr : X₂.1 (Sum.inr ()) (Sum.inr ()) = 0 := hd2 (Sum.inr ())
  simp only [so21CoordY, so21CoordU, so21CoordUTilde]
  rw [hY, hU1, hU2, h101, h201, h1r1, h2r1, h1d0, h1d1, h1dr, h2d0, h2d1, h2dr]
  exact ⟨by ring, by ring, by ring⟩

/-- The genuine spherical complementary-series Lie algebra representation
$\mathrm{d}\pi_\nu : \mathfrak{so}(2, 1; \mathbb{R}) \to_{\mathrm{Lie}}
\mathrm{End}_{\mathbb{R}}(\mathbb{Z} \to_0 \mathbb{C})$ for $|\nu| < 1 / 2$. -/
@[expose] def so21ComplementaryRep {ν : ℝ} (hν : |ν| < 1 / 2) :
    PaperLib.LieAlgebra.lorentzLieAlgebra 2 ℝ →ₗ⁅ℝ⁆ Module.End ℝ (ℤ →₀ ℂ) where
  toFun X :=
    so21CoordY X • so21OpY ν + so21CoordU X • so21OpU ν + so21CoordUTilde X • so21OpUTilde ν
  map_add' X₁ X₂ := by
    have hY : so21CoordY (X₁ + X₂) = so21CoordY X₁ + so21CoordY X₂ := rfl
    have hU : so21CoordU (X₁ + X₂) = so21CoordU X₁ + so21CoordU X₂ := by
      simp only [so21CoordU]; change ((X₁.1 _ _ + X₂.1 _ _) + (X₁.1 _ _ + X₂.1 _ _)) / 2 = _; ring
    have hUT : so21CoordUTilde (X₁ + X₂) = so21CoordUTilde X₁ + so21CoordUTilde X₂ := by
      simp only [so21CoordUTilde]
      change ((X₁.1 _ _ + X₂.1 _ _) - (X₁.1 _ _ + X₂.1 _ _)) / 2 = _; ring
    rw [hY, hU, hUT, add_smul, add_smul, add_smul]; abel
  map_smul' r X := by
    have hY : so21CoordY (r • X) = r * so21CoordY X := rfl
    have hU : so21CoordU (r • X) = r * so21CoordU X := by
      simp only [so21CoordU]; change (r * X.1 _ _ + r * X.1 _ _) / 2 = _; ring
    have hUT : so21CoordUTilde (r • X) = r * so21CoordUTilde X := by
      simp only [so21CoordUTilde]; change (r * X.1 _ _ - r * X.1 _ _) / 2 = _; ring
    rw [hY, hU, hUT, RingHom.id_apply, smul_add, smul_add, mul_smul, mul_smul, mul_smul]
  map_lie' {X₁ X₂} := by
    have ⟨hcY, hcU, hcUT⟩ := so21Coord_lie X₁ X₂
    rw [hcY, hcU, hcUT]
    exact (lie_linear_comb_so21 (L := Module.End ℝ (ℤ →₀ ℂ))
      (so21OpY ν) (so21OpU ν) (so21OpUTilde ν)
      (lie_so21OpY_so21OpU hν) (lie_so21OpY_so21OpUTilde hν) (lie_so21OpUTilde_so21OpU ν)
      (so21CoordY X₁) (so21CoordU X₁) (so21CoordUTilde X₁)
      (so21CoordY X₂) (so21CoordU X₂) (so21CoordUTilde X₂)).symm

theorem so21ComplementaryRep_apply {ν : ℝ} (hν : |ν| < 1 / 2)
    (X : PaperLib.LieAlgebra.lorentzLieAlgebra 2 ℝ) :
    so21ComplementaryRep hν X =
      so21CoordY X • so21OpY ν + so21CoordU X • so21OpU ν +
        so21CoordUTilde X • so21OpUTilde ν := rfl

@[simp]
theorem so21ComplementaryRep_cartanGen {ν : ℝ} (hν : |ν| < 1 / 2) :
    so21ComplementaryRep hν (PaperLib.LieAlgebra.lorentzCartanGen 1 ℝ) = so21OpY ν := by
  have h1 := so21_decomp (PaperLib.LieAlgebra.lorentzCartanGen 1 ℝ)
  have ⟨hY, hU, hUT⟩ := so21Coord_unique (show
    (so21CoordY (PaperLib.LieAlgebra.lorentzCartanGen 1 ℝ) - 1) •
      PaperLib.LieAlgebra.lorentzCartanGen 1 ℝ +
    so21CoordU (PaperLib.LieAlgebra.lorentzCartanGen 1 ℝ) •
      PaperLib.LieAlgebra.lorentzNilpotentU 0 ℝ +
    so21CoordUTilde (PaperLib.LieAlgebra.lorentzCartanGen 1 ℝ) •
      PaperLib.LieAlgebra.lorentzNilpotentUTilde 0 ℝ = 0
    by rw [← sub_eq_zero.mpr h1.symm]; module)
  rw [so21ComplementaryRep_apply, sub_eq_zero.mp hY, hU, hUT]; simp

@[simp]
theorem so21ComplementaryRep_nilpotentU {ν : ℝ} (hν : |ν| < 1 / 2) :
    so21ComplementaryRep hν (PaperLib.LieAlgebra.lorentzNilpotentU 0 ℝ) = so21OpU ν := by
  have h1 := so21_decomp (PaperLib.LieAlgebra.lorentzNilpotentU 0 ℝ)
  have ⟨hY, hU, hUT⟩ := so21Coord_unique (show
    so21CoordY (PaperLib.LieAlgebra.lorentzNilpotentU 0 ℝ) •
      PaperLib.LieAlgebra.lorentzCartanGen 1 ℝ +
    (so21CoordU (PaperLib.LieAlgebra.lorentzNilpotentU 0 ℝ) - 1) •
      PaperLib.LieAlgebra.lorentzNilpotentU 0 ℝ +
    so21CoordUTilde (PaperLib.LieAlgebra.lorentzNilpotentU 0 ℝ) •
      PaperLib.LieAlgebra.lorentzNilpotentUTilde 0 ℝ = 0
    by rw [← sub_eq_zero.mpr h1.symm]; module)
  rw [so21ComplementaryRep_apply, hY, sub_eq_zero.mp hU, hUT]; simp

@[simp]
theorem so21ComplementaryRep_nilpotentUTilde {ν : ℝ} (hν : |ν| < 1 / 2) :
    so21ComplementaryRep hν (PaperLib.LieAlgebra.lorentzNilpotentUTilde 0 ℝ) =
      so21OpUTilde ν := by
  have h1 := so21_decomp (PaperLib.LieAlgebra.lorentzNilpotentUTilde 0 ℝ)
  have ⟨hY, hU, hUT⟩ := so21Coord_unique (show
    so21CoordY (PaperLib.LieAlgebra.lorentzNilpotentUTilde 0 ℝ) •
      PaperLib.LieAlgebra.lorentzCartanGen 1 ℝ +
    so21CoordU (PaperLib.LieAlgebra.lorentzNilpotentUTilde 0 ℝ) •
      PaperLib.LieAlgebra.lorentzNilpotentU 0 ℝ +
    (so21CoordUTilde (PaperLib.LieAlgebra.lorentzNilpotentUTilde 0 ℝ) - 1) •
      PaperLib.LieAlgebra.lorentzNilpotentUTilde 0 ℝ = 0
    by rw [← sub_eq_zero.mpr h1.symm]; module)
  rw [so21ComplementaryRep_apply, hY, hU, sub_eq_zero.mp hUT]; simp

/-- The compact rotation generator $\Theta = \frac{1}{2}(U - \tilde{U}) \in
\mathfrak{so}(2, 1; \mathbb{R})$ acts diagonally by $L_\Theta(e_k) = i k e_k$. -/
theorem so21ComplementaryRep_compactGen {ν : ℝ} (hν : |ν| < 1 / 2) :
    so21ComplementaryRep hν
        ((1 / 2 : ℝ) •
          (PaperLib.LieAlgebra.lorentzNilpotentU 0 ℝ -
            PaperLib.LieAlgebra.lorentzNilpotentUTilde 0 ℝ)) =
      so21OpTheta := by
  rw [map_smul, map_sub, so21ComplementaryRep_nilpotentU, so21ComplementaryRep_nilpotentUTilde]
  apply LinearMap.ext; intro f; ext j
  change ((1 / 2 : ℝ) • (so21OpUC ν f - so21OpUTildeC ν f)) j = so21OpThetaC f j
  simp only [Finsupp.coe_smul, Finsupp.coe_sub, Pi.smul_apply, Pi.sub_apply, Complex.real_smul,
    so21OpUC_apply_coord, so21OpUTildeC_apply_coord, so21OpThetaC_apply_coord]
  push_cast; ring

/-! ### 3. Formal unitarity (skew-adjointness) and exact Casimir eigenvalue -/

/-- Canonical Hermitian inner product $\langle f, g \rangle = \sum_{k \in \mathbb{Z}}
\overline{f_k} g_k$ on the $K$-finite space `ℤ →₀ ℂ`. -/
@[expose] def so21Inner (f g : ℤ →₀ ℂ) : ℂ := f.sum fun k a ↦ starRingEnd ℂ a * g k

theorem so21Inner_single_left (k : ℤ) (a : ℂ) (g : ℤ →₀ ℂ) :
    so21Inner (Finsupp.single k a) g = starRingEnd ℂ a * g k := by
  dsimp only [so21Inner]; rw [Finsupp.sum_single_index (by simp)]

theorem so21Inner_single_right (f : ℤ →₀ ℂ) (k : ℤ) (b : ℂ) :
    so21Inner f (Finsupp.single k b) = starRingEnd ℂ (f k) * b := by
  dsimp only [so21Inner]; rw [Finsupp.sum]
  by_cases hk : k ∈ f.support
  · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [Ne.symm hjk]) (fun h ↦ absurd hk h)]; simp
  · rw [Finsupp.notMem_support_iff.mp hk, map_zero, zero_mul]
    exact Finset.sum_eq_zero fun j hj ↦ by simp [show k ≠ j from fun h ↦ hk (h ▸ hj)]

theorem so21Inner_add_left (f₁ f₂ g : ℤ →₀ ℂ) :
    so21Inner (f₁ + f₂) g = so21Inner f₁ g + so21Inner f₂ g :=
  Finsupp.sum_add_index (fun _ _ ↦ by simp) (fun _ _ _ _ ↦ by rw [map_add, add_mul])

theorem so21Inner_add_right (f g₁ g₂ : ℤ →₀ ℂ) :
    so21Inner f (g₁ + g₂) = so21Inner f g₁ + so21Inner f g₂ := by
  simp only [so21Inner, Finsupp.sum, Finsupp.coe_add, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]

theorem so21Inner_smul_left (r : ℝ) (f g : ℤ →₀ ℂ) :
    so21Inner (r • f) g = (r : ℂ) * so21Inner f g := by
  induction f using Finsupp.induction_linear with
  | zero => simp [so21Inner]
  | add f₁ f₂ ih₁ ih₂ => rw [smul_add, so21Inner_add_left, so21Inner_add_left, ih₁, ih₂, mul_add]
  | single k a =>
    rw [Finsupp.smul_single, so21Inner_single_left, so21Inner_single_left, Complex.real_smul,
      map_mul, Complex.conj_ofReal, mul_assoc]

theorem so21Inner_smul_right (r : ℝ) (f g : ℤ →₀ ℂ) :
    so21Inner f (r • g) = (r : ℂ) * so21Inner f g := by
  simp only [so21Inner, Finsupp.sum, Finsupp.coe_smul, Pi.smul_apply, Complex.real_smul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma so21_skew_of_single (T : Module.End ℝ (ℤ →₀ ℂ))
    (hs : ∀ (k m : ℤ) (a b : ℂ), so21Inner (T (Finsupp.single k a)) (Finsupp.single m b) +
      so21Inner (Finsupp.single k a) (T (Finsupp.single m b)) = 0) (f g : ℤ →₀ ℂ) :
    so21Inner (T f) g + so21Inner f (T g) = 0 := by
  induction f using Finsupp.induction_linear with
  | zero => simp [so21Inner]
  | add f₁ f₂ ih₁ ih₂ =>
    rw [map_add, so21Inner_add_left, so21Inner_add_left]; linear_combination ih₁ + ih₂
  | single k a =>
    induction g using Finsupp.induction_linear with
    | zero => simp [so21Inner]
    | add g₁ g₂ ih₁ ih₂ =>
      rw [map_add, so21Inner_add_right, so21Inner_add_right]; linear_combination ih₁ + ih₂
    | single m b => exact hs k m a b

private lemma so21OpY_skewAdjoint (ν : ℝ) (f g : ℤ →₀ ℂ) :
    so21Inner (so21OpY ν f) g + so21Inner f (so21OpY ν g) = 0 := by
  refine so21_skew_of_single (so21OpY ν) (fun k m a b ↦ ?_) f g
  rw [so21OpY_apply_single, so21OpY_apply_single, so21Inner_single_right, so21Inner_single_left]
  simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
  by_cases h1 : k + 1 = m
  · subst h1; simp [show k - 1 ≠ k + 1 by omega, show k + 1 + 1 ≠ k by omega,
      show k + 1 - 1 = k by omega, map_ofNat]; ring
  · by_cases h2 : k - 1 = m
    · subst h2; simp [show k + 1 ≠ k - 1 by omega, show k - 1 - 1 ≠ k by omega,
        show k - 1 + 1 = k by omega, map_ofNat]; ring
    · simp [h1, h2, show m + 1 ≠ k by omega, show m - 1 ≠ k by omega]

private lemma so21OpUTilde_skewAdjoint_aux (ν s : ℝ) (f g : ℤ →₀ ℂ) (T : Module.End ℝ (ℤ →₀ ℂ))
    (hT : ∀ (k : ℤ) (c : ℂ), T (Finsupp.single k c) =
      Finsupp.single k ((s : ℂ) * (c * (Complex.I * (k : ℂ)))) +
      Finsupp.single (k + 1) ((Complex.I / 2 : ℂ) * (c * ((so21LadderWeight ν k : ℝ) : ℂ))) +
      Finsupp.single (k - 1) ((Complex.I / 2 : ℂ) * (c * ((so21LadderWeight ν (k - 1) : ℝ) : ℂ)))) :
    so21Inner (T f) g + so21Inner f (T g) = 0 := by
  refine so21_skew_of_single T (fun k m a b ↦ ?_) f g
  rw [hT, hT, so21Inner_single_right, so21Inner_single_left]
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
  by_cases h0 : k = m
  · subst h0; simp [show k + 1 ≠ k by omega, show k - 1 ≠ k by omega]; ring
  · by_cases h1 : k + 1 = m
    · subst h1; simp [show k ≠ k + 1 by omega, show k - 1 ≠ k + 1 by omega,
        show k + 1 ≠ k by omega, show k + 1 + 1 ≠ k by omega, show k + 1 - 1 = k by omega,
        map_ofNat]; ring
    · by_cases h2 : k - 1 = m
      · subst h2; simp [show k ≠ k - 1 by omega, show k + 1 ≠ k - 1 by omega,
          show k - 1 ≠ k by omega, show k - 1 - 1 ≠ k by omega, show k - 1 + 1 = k by omega,
          map_ofNat]; ring
      · simp [h0, Ne.symm h0, h1, h2, show m + 1 ≠ k by omega, show m - 1 ≠ k by omega]

/-- **Formal unitarity (skew-adjointness)**: $\langle L_X f, g \rangle + \langle f, L_X g \rangle
= 0$ for all $X \in \mathfrak{so}(2, 1; \mathbb{R})$ and $f, g \in \mathbb{Z} \to_0 \mathbb{C}$. -/
theorem so21ComplementaryRep_skewAdjoint {ν : ℝ} (hν : |ν| < 1 / 2)
    (X : PaperLib.LieAlgebra.lorentzLieAlgebra 2 ℝ) (f g : ℤ →₀ ℂ) :
    so21Inner (so21ComplementaryRep hν X f) g + so21Inner f (so21ComplementaryRep hν X g) = 0 := by
  have hU := so21OpUTilde_skewAdjoint_aux ν 1 f g (so21OpU ν) fun k c ↦ by
    rw [so21OpU_apply_single]; simp
  have hUT := so21OpUTilde_skewAdjoint_aux ν (-1) f g (so21OpUTilde ν) fun k c ↦ by
    rw [so21OpUTilde_apply_single]; simp
  rw [so21ComplementaryRep_apply]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, so21Inner_add_left, so21Inner_add_right,
    so21Inner_smul_left, so21Inner_smul_right]
  linear_combination (so21CoordY X : ℂ) * so21OpY_skewAdjoint ν f g +
    (so21CoordU X : ℂ) * hU + (so21CoordUTilde X : ℂ) * hUT

/-- The Casimir operator $\Box = -L_Y^2 - \frac{1}{2}(L_U L_{\tilde{U}} + L_{\tilde{U}} L_U)$ on
$K$-finite vectors `ℤ →₀ ℂ`. -/
@[expose] def so21ComplementaryCasimir (ν : ℝ) : Module.End ℝ (ℤ →₀ ℂ) :=
  -(so21OpY ν * so21OpY ν) - (1 / 2 : ℝ) • (so21OpU ν * so21OpUTilde ν + so21OpUTilde ν * so21OpU ν)

/-- **Exact Casimir eigenvalue**: for $|\nu| < 1 / 2$, $\Box f = (\frac{1}{4} - \nu^2) f$. -/
theorem so21ComplementaryCasimir_apply {ν : ℝ} (hν : |ν| < 1 / 2) (f : ℤ →₀ ℂ) :
    so21ComplementaryCasimir ν f = ((1 / 4 : ℝ) - ν ^ 2) • f := by
  ext j
  have hsum : ((so21LadderWeight ν j : ℝ) : ℂ) ^ 2 + ((so21LadderWeight ν (j - 1) : ℝ) : ℂ) ^ 2 =
      2 * (j : ℂ) ^ 2 + 1 / 2 - 2 * (ν : ℂ) ^ 2 := by
    have h := congrArg (fun r : ℝ ↦ (r : ℂ)) (so21LadderWeight_sq_add_pred hν j)
    push_cast at h; exact h
  change (-(so21OpYC ν (so21OpYC ν f)) -
      (1 / 2 : ℝ) • (so21OpUC ν (so21OpUTildeC ν f) + so21OpUTildeC ν (so21OpUC ν f))) j =
    (((1 / 4 : ℝ) - ν ^ 2) • f) j
  simp only [Finsupp.coe_sub, Finsupp.coe_neg, Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply,
    Pi.neg_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul, so21OpYC_apply_coord,
    so21OpUC_apply_coord, so21OpUTildeC_apply_coord,
    show j - 1 + 1 = j by omega, show j + 1 - 1 = j by omega]
  push_cast
  linear_combination (1 / 2 : ℂ) * f j * hsum -
    ((1 / 4 : ℂ) * (((so21LadderWeight ν j : ℝ) : ℂ) ^ 2 +
      ((so21LadderWeight ν (j - 1) : ℝ) : ℂ) ^ 2) * f j +
      (1 / 4 : ℂ) * ((so21LadderWeight ν (j - 1) : ℝ) : ℂ) *
        ((so21LadderWeight ν (j - 1 - 1) : ℝ) : ℂ) * f (j - 1 - 1) +
      (1 / 4 : ℂ) * ((so21LadderWeight ν j : ℝ) : ℂ) *
        ((so21LadderWeight ν (j + 1) : ℝ) : ℂ) * f (j + 1 + 1) -
      (j : ℂ) ^ 2 * f j) * Complex.I_sq

/-- Agreement with `sphericalCasimirG 2 ν = 1 / 4 - ν ^ 2`. -/
theorem so21ComplementaryCasimir_eigenvalue_eq_sphericalCasimirG (ν : ℝ) :
    (((1 / 4 : ℝ) - ν ^ 2 : ℝ) : ℂ) = sphericalCasimirG 2 (ν : ℂ) := by
  rw [sphericalCasimirG_ofReal, casimirScalarG_zero_left, lorentzHalfSumRoots_def]; push_cast; ring

end BargmannOperators

/-! ### 4. Exact $U$-invariant distributions, recurrences, and sharp Sobolev thresholds -/

section ExactDistributions

/-- Positive real magnitude $r_\sigma(k) =
\sqrt{\frac{\Gamma(|k| + 1/2 + \sigma)\Gamma(1/2 - \sigma)}
{\Gamma(|k| + 1/2 - \sigma)\Gamma(1/2 + \sigma)}}$. -/
@[expose] def so21DistMag (σ : ℝ) (k : ℤ) : ℝ :=
  Real.sqrt ((Real.Gamma ((k.natAbs : ℝ) + 1 / 2 + σ) * Real.Gamma (1 / 2 - σ)) /
    (Real.Gamma ((k.natAbs : ℝ) + 1 / 2 - σ) * Real.Gamma (1 / 2 + σ)))

/-- Sign factor $s(k) = (-1)^k$ for $k \ge 0$ and $s(k) = 1$ for $k < 0$. -/
@[expose] def so21DistSign (k : ℤ) : ℝ := if 0 ≤ k then (-1 : ℝ) ^ k.toNat else 1

/-- Exact real coefficient $d_\sigma(k) = s(k) r_\sigma(k)$ on the Bargmann basis. -/
@[expose] def so21DistCoeff (σ : ℝ) (k : ℤ) : ℝ := so21DistSign k * so21DistMag σ k

/-- Coefficient sequence of $\mathcal{D}^+_\nu$ ($\sigma = +\nu$, growing as $|k|^{+\nu}$). -/
@[expose] def so21DistCoeffPlus (ν : ℝ) (k : ℤ) : ℝ := so21DistCoeff ν k

/-- Coefficient sequence of $\mathcal{D}^-_\nu$ ($\sigma = -\nu$, decaying as $|k|^{-\nu}$). -/
@[expose] def so21DistCoeffMinus (ν : ℝ) (k : ℤ) : ℝ := so21DistCoeff (-ν) k

@[simp] theorem so21DistSign_sq (k : ℤ) : so21DistSign k ^ 2 = 1 := by
  rw [so21DistSign]; split_ifs
  · rw [← pow_mul, mul_comm, pow_mul]; norm_num
  · norm_num

theorem so21DistMag_zero {σ : ℝ} (hσ : |σ| < 1 / 2) : so21DistMag σ 0 = 1 := by
  have ⟨h1, h2⟩ := abs_lt.mp hσ
  have hp1 : Real.Gamma (1 / 2 + σ) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hp2 : Real.Gamma (1 / 2 - σ) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  dsimp only [so21DistMag]; simp only [Int.natAbs_zero, Nat.cast_zero, zero_add]
  rw [mul_comm (Real.Gamma (1 / 2 + σ)), div_self (mul_ne_zero hp2 hp1), Real.sqrt_one]

theorem so21DistCoeff_zero {σ : ℝ} (hσ : |σ| < 1 / 2) : so21DistCoeff σ 0 = 1 := by
  simp [so21DistCoeff, so21DistSign, so21DistMag_zero hσ]

theorem so21DistMag_neg (σ : ℝ) (k : ℤ) : so21DistMag σ (-k) = so21DistMag σ k := by
  simp [so21DistMag]

theorem so21DistMag_pos {σ : ℝ} (hσ : |σ| < 1 / 2) (k : ℤ) : 0 < so21DistMag σ k := by
  have ⟨h1, h2⟩ := abs_lt.mp hσ
  exact Real.sqrt_pos.mpr (div_pos
    (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
    (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))))

theorem so21DistMag_sq {σ : ℝ} (hσ : |σ| < 1 / 2) (k : ℤ) : so21DistMag σ k ^ 2 =
    (Real.Gamma ((k.natAbs : ℝ) + 1 / 2 + σ) * Real.Gamma (1 / 2 - σ)) /
      (Real.Gamma ((k.natAbs : ℝ) + 1 / 2 - σ) * Real.Gamma (1 / 2 + σ)) := by
  have ⟨h1, h2⟩ := abs_lt.mp hσ
  exact Real.sq_sqrt (div_nonneg
    (mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (Real.Gamma_pos_of_pos (by linarith)).le)
    (mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (Real.Gamma_pos_of_pos (by linarith)).le))

theorem so21DistCoeff_sq (σ : ℝ) (k : ℤ) : so21DistCoeff σ k ^ 2 = so21DistMag σ k ^ 2 := by
  dsimp only [so21DistCoeff]; rw [mul_pow, so21DistSign_sq, one_mul]

/-- One-step magnitude recurrence $\lambda_n(\sigma) r_\sigma(n + 1) = (n + 1/2 + \sigma)
r_\sigma(n)$. -/
theorem so21LadderWeight_mul_distMag_succ {σ : ℝ} (hσ : |σ| < 1 / 2) (n : ℕ) :
    so21LadderWeight σ (n : ℤ) * so21DistMag σ ((n : ℤ) + 1) =
      ((n : ℝ) + 1 / 2 + σ) * so21DistMag σ (n : ℤ) := by
  have ⟨h1, h2⟩ := abs_lt.mp hσ
  have hl : 0 ≤ so21LadderWeight σ (n : ℤ) * so21DistMag σ ((n : ℤ) + 1) :=
    mul_nonneg (so21LadderWeight_pos hσ _).le (so21DistMag_pos hσ _).le
  have hr : 0 ≤ ((n : ℝ) + 1 / 2 + σ) * so21DistMag σ (n : ℤ) :=
    mul_nonneg (by linarith) (so21DistMag_pos hσ _).le
  rw [← Real.sqrt_sq hl, ← Real.sqrt_sq hr]; congr 1
  rw [mul_pow, mul_pow, so21LadderWeight_sq hσ, so21DistMag_sq hσ, so21DistMag_sq hσ,
    show (((n : ℤ) + 1).natAbs : ℝ) = (n : ℝ) + 1 by
      rw [show ((n : ℤ) + 1).natAbs = n + 1 by omega]; push_cast; ring,
    show ((n : ℤ).natAbs : ℝ) = (n : ℝ) by simp,
    show (n : ℝ) + 1 + 1 / 2 + σ = ((n : ℝ) + 1 / 2 + σ) + 1 by ring,
    show (n : ℝ) + 1 + 1 / 2 - σ = ((n : ℝ) + 1 / 2 - σ) + 1 by ring,
    Real.Gamma_add_one (by linarith), Real.Gamma_add_one (by linarith),
    show (((n : ℤ) : ℝ) + 1 / 2) ^ 2 - σ ^ 2 =
      ((n : ℝ) + 1 / 2 + σ) * ((n : ℝ) + 1 / 2 - σ) by push_cast; ring,
    mul_div_assoc', show ((n : ℝ) + 1 / 2 + σ) * ((n : ℝ) + 1 / 2 - σ) *
      (((n : ℝ) + 1 / 2 + σ) * Real.Gamma ((n : ℝ) + 1 / 2 + σ) * Real.Gamma (1 / 2 - σ)) =
      ((n : ℝ) + 1 / 2 - σ) * (((n : ℝ) + 1 / 2 + σ) ^ 2 *
        (Real.Gamma ((n : ℝ) + 1 / 2 + σ) * Real.Gamma (1 / 2 - σ))) by ring,
    mul_assoc ((n : ℝ) + 1 / 2 - σ), mul_div_mul_left _ _ (by linarith : (n : ℝ) + 1 / 2 - σ ≠ 0),
    mul_div_assoc']

/-- Companion recurrence $\lambda_n(\sigma) r_\sigma(n) = (n + 1/2 - \sigma) r_\sigma(n + 1)$. -/
theorem so21LadderWeight_mul_distMag_pred {σ : ℝ} (hσ : |σ| < 1 / 2) (n : ℕ) :
    so21LadderWeight σ (n : ℤ) * so21DistMag σ (n : ℤ) =
      ((n : ℝ) + 1 / 2 - σ) * so21DistMag σ ((n : ℤ) + 1) := by
  have ⟨h1, _⟩ := abs_lt.mp hσ
  refine mul_left_cancel₀ (by linarith : (n : ℝ) + 1 / 2 + σ ≠ 0) ?_
  calc ((n : ℝ) + 1 / 2 + σ) * (so21LadderWeight σ (n : ℤ) * so21DistMag σ (n : ℤ))
      = so21LadderWeight σ (n : ℤ) * (((n : ℝ) + 1 / 2 + σ) * so21DistMag σ (n : ℤ)) := by ring
    _ = so21LadderWeight σ (n : ℤ) ^ 2 * so21DistMag σ ((n : ℤ) + 1) := by
          rw [← so21LadderWeight_mul_distMag_succ hσ n]; ring
    _ = (((n : ℝ) + 1 / 2) ^ 2 - σ ^ 2) * so21DistMag σ ((n : ℤ) + 1) := by
          rw [so21LadderWeight_sq hσ (n : ℤ)]; push_cast; rfl
    _ = ((n : ℝ) + 1 / 2 + σ) * (((n : ℝ) + 1 / 2 - σ) * so21DistMag σ ((n : ℤ) + 1)) := by ring

/-- **Exact universal step-up recurrence**:
$\lambda_k(\sigma) d_\sigma(k + 1) = -(k + 1 / 2 + \sigma) d_\sigma(k)$ for all $k \in \mathbb{Z}$.
-/
theorem so21LadderWeight_mul_distCoeff_add_one {σ : ℝ} (hσ : |σ| < 1 / 2) (k : ℤ) :
    so21LadderWeight σ k * so21DistCoeff σ (k + 1) =
      -((k : ℝ) + 1 / 2 + σ) * so21DistCoeff σ k := by
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk
    dsimp only [so21DistCoeff]; rw [so21DistSign, so21DistSign]
    simp only [Int.natCast_nonneg k, show (0 : ℤ) ≤ (k : ℤ) + 1 by omega, ↓reduceIte,
      Int.toNat_natCast, show ((k : ℤ) + 1).toNat = k + 1 by omega, pow_succ]
    push_cast; linear_combination (-(-1 : ℝ) ^ k) * so21LadderWeight_mul_distMag_succ hσ k
  · lift (-k - 1) to ℕ using (by omega : 0 ≤ -k - 1) with m hm
    dsimp only [so21DistCoeff]; rw [show k = -(m : ℤ) - 1 by omega,
      show -(m : ℤ) - 1 + 1 = -(m : ℤ) by omega,
      show so21DistSign (-(m : ℤ) - 1) = 1 by rw [so21DistSign]; split_ifs <;> [omega; rfl],
      show so21DistSign (-(m : ℤ)) = 1 by
        rw [so21DistSign]; rcases m with _ | _ <;> [simp; (split_ifs <;> [omega; rfl])],
      one_mul, one_mul, show -(m : ℤ) - 1 = -1 - (m : ℤ) by ring, so21LadderWeight_neg_sub_one,
      so21DistMag_neg σ (m : ℤ), show -1 - (m : ℤ) = -((m : ℤ) + 1) by ring, so21DistMag_neg]
    push_cast; linear_combination so21LadderWeight_mul_distMag_pred hσ m

/-- **Exact universal step-down recurrence**:
$\lambda_{k - 1}(\sigma) d_\sigma(k - 1) = -(k - 1 / 2 - \sigma) d_\sigma(k)$ for all
$k \in \mathbb{Z}$. -/
theorem so21LadderWeight_mul_distCoeff_sub_one {σ : ℝ} (hσ : |σ| < 1 / 2) (k : ℤ) :
    so21LadderWeight σ (k - 1) * so21DistCoeff σ (k - 1) =
      -((k : ℝ) - 1 / 2 - σ) * so21DistCoeff σ k := by
  have hup := so21LadderWeight_mul_distCoeff_add_one hσ (k - 1); rw [sub_add_cancel] at hup
  have hne : ((k - 1 : ℤ) : ℝ) + 1 / 2 + σ ≠ 0 := fun hz ↦ (lt_irrefl (0 : ℝ)) <| by
    have hpos := so21LadderWeight_radicand_pos hσ (k - 1)
    rw [show (((k - 1 : ℤ) : ℝ) + 1 / 2) ^ 2 - σ ^ 2 =
      ((((k - 1 : ℤ) : ℝ) + 1 / 2) + σ) * ((((k - 1 : ℤ) : ℝ) + 1 / 2) - σ) by ring,
      hz, zero_mul] at hpos; exact hpos
  refine mul_left_cancel₀ (neg_ne_zero.mpr hne) ?_
  calc -(((k - 1 : ℤ) : ℝ) + 1 / 2 + σ) * (so21LadderWeight σ (k - 1) * so21DistCoeff σ (k - 1))
      = so21LadderWeight σ (k - 1) *
          (-(((k - 1 : ℤ) : ℝ) + 1 / 2 + σ) * so21DistCoeff σ (k - 1)) := by ring
    _ = so21LadderWeight σ (k - 1) ^ 2 * so21DistCoeff σ k := by rw [← hup]; ring
    _ = ((((k - 1 : ℤ) : ℝ) + 1 / 2) ^ 2 - σ ^ 2) * so21DistCoeff σ k := by
          rw [so21LadderWeight_sq hσ (k - 1)]
    _ = -(((k - 1 : ℤ) : ℝ) + 1 / 2 + σ) * (-((k : ℝ) - 1 / 2 - σ) * so21DistCoeff σ k) := by
          push_cast; ring

/-- The $K$-finite distribution functional $\mathcal{D}_\sigma(f) = \sum_{k \in \mathbb{Z}}
d_\sigma(k) f_k$ on `ℤ →₀ ℂ`. -/
@[expose] def so21DistKFinite (σ : ℝ) : (ℤ →₀ ℂ) →ₗ[ℂ] ℂ :=
  Finsupp.lsum ℂ fun k ↦ (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight ((so21DistCoeff σ k : ℝ) : ℂ)

/-- Leading Flaminio–Forni distribution $\mathcal{D}^+_\nu$ on $K$-finite vectors. -/
@[expose] def so21DistKFinitePlus (ν : ℝ) : (ℤ →₀ ℂ) →ₗ[ℂ] ℂ := so21DistKFinite ν

/-- Subleading Flaminio–Forni distribution $\mathcal{D}^-_\nu$ on $K$-finite vectors. -/
@[expose] def so21DistKFiniteMinus (ν : ℝ) : (ℤ →₀ ℂ) →ₗ[ℂ] ℂ := so21DistKFinite (-ν)

@[simp] theorem so21DistKFinite_single (σ : ℝ) (k : ℤ) (c : ℂ) :
    so21DistKFinite σ (Finsupp.single k c) = c * ((so21DistCoeff σ k : ℝ) : ℂ) := by
  simp [so21DistKFinite, Finsupp.lsum_single]

/-- **Exact $U$-invariance on $K$-finite vectors**: $\mathcal{D}_\sigma(L_U f) = 0$. -/
theorem so21DistKFinite_opU {σ : ℝ} (hσ : |σ| < 1 / 2) (f : ℤ →₀ ℂ) :
    so21DistKFinite σ (so21OpU σ f) = 0 := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, add_zero]
  | single k c =>
    rw [so21OpU_apply_single, map_add, map_add, so21DistKFinite_single, so21DistKFinite_single,
      so21DistKFinite_single]
    have hup := congrArg (fun x : ℝ ↦ (x : ℂ)) (so21LadderWeight_mul_distCoeff_add_one hσ k)
    have hdn := congrArg (fun x : ℝ ↦ (x : ℂ)) (so21LadderWeight_mul_distCoeff_sub_one hσ k)
    push_cast at hup hdn
    linear_combination (Complex.I / 2 * c) * hup + (Complex.I / 2 * c) * hdn

/-- **Exact geodesic scaling law on $K$-finite vectors**:
$\mathcal{D}_\sigma(L_Y f) = -\frac{1 + 2\sigma}{2} \mathcal{D}_\sigma(f)$. -/
theorem so21DistKFinite_opY {σ : ℝ} (hσ : |σ| < 1 / 2) (f : ℤ →₀ ℂ) :
    so21DistKFinite σ (so21OpY σ f) = (-((1 + 2 * σ) / 2 : ℝ) : ℂ) * so21DistKFinite σ f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂, mul_add]
  | single k c =>
    rw [so21OpY_apply_single, map_sub, so21DistKFinite_single, so21DistKFinite_single,
      so21DistKFinite_single]
    have hup := congrArg (fun x : ℝ ↦ (x : ℂ)) (so21LadderWeight_mul_distCoeff_add_one hσ k)
    have hdn := congrArg (fun x : ℝ ↦ (x : ℂ)) (so21LadderWeight_mul_distCoeff_sub_one hσ k)
    push_cast at hup hdn ⊢
    linear_combination (1 / 2 * c) * hup - (1 / 2 * c) * hdn

private lemma so21OpU_neg_param (ν : ℝ) : so21OpU (-ν) = so21OpU ν := by
  apply LinearMap.ext; intro f; ext j
  change so21OpUC (-ν) f j = so21OpUC ν f j
  simp [so21OpUC_apply_coord]

private lemma so21OpY_neg_param (ν : ℝ) : so21OpY (-ν) = so21OpY ν := by
  apply LinearMap.ext; intro f; ext j
  change so21OpYC (-ν) f j = so21OpYC ν f j
  simp [so21OpYC_apply_coord]

theorem so21DistKFinitePlus_opU {ν : ℝ} (hν : |ν| < 1 / 2) (f : ℤ →₀ ℂ) :
    so21DistKFinitePlus ν
        (so21ComplementaryRep hν (PaperLib.LieAlgebra.lorentzNilpotentU 0 ℝ) f) = 0 := by
  rw [so21ComplementaryRep_nilpotentU]; exact so21DistKFinite_opU hν f

theorem so21DistKFiniteMinus_opU {ν : ℝ} (hν : |ν| < 1 / 2) (f : ℤ →₀ ℂ) :
    so21DistKFiniteMinus ν
        (so21ComplementaryRep hν (PaperLib.LieAlgebra.lorentzNilpotentU 0 ℝ) f) = 0 := by
  rw [so21ComplementaryRep_nilpotentU, ← so21OpU_neg_param ν]
  exact so21DistKFinite_opU (by rwa [abs_neg]) f

theorem so21DistKFinitePlus_opY {ν : ℝ} (hν : |ν| < 1 / 2) (f : ℤ →₀ ℂ) :
    so21DistKFinitePlus ν
        (so21ComplementaryRep hν (PaperLib.LieAlgebra.lorentzCartanGen 1 ℝ) f) =
      (-((1 + 2 * ν) / 2 : ℝ) : ℂ) * so21DistKFinitePlus ν f := by
  rw [so21ComplementaryRep_cartanGen]; exact so21DistKFinite_opY hν f

theorem so21DistKFiniteMinus_opY {ν : ℝ} (hν : |ν| < 1 / 2) (f : ℤ →₀ ℂ) :
    so21DistKFiniteMinus ν
        (so21ComplementaryRep hν (PaperLib.LieAlgebra.lorentzCartanGen 1 ℝ) f) =
      (-((1 - 2 * ν) / 2 : ℝ) : ℂ) * so21DistKFiniteMinus ν f := by
  rw [so21ComplementaryRep_cartanGen, ← so21OpY_neg_param ν, so21DistKFiniteMinus]
  have h := so21DistKFinite_opY (σ := -ν) (by rwa [abs_neg]) f
  rw [h]; congr 1; push_cast; ring

/-- Two-sided power-law asymptotics $d_\sigma(k)^2 \asymp_\sigma (1 + |k|)^{2\sigma}$ via
Gautschi's Gamma-ratio theorem (`exists_gamma_ratio_asymp`). -/
theorem exists_so21DistCoeff_sq_asymp {σ : ℝ} (hσ : |σ| < 1 / 2) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ k : ℤ,
      c₁ * (1 + (k.natAbs : ℝ)) ^ (2 * σ) ≤ so21DistCoeff σ k ^ 2 ∧
        so21DistCoeff σ k ^ 2 ≤ c₂ * (1 + (k.natAbs : ℝ)) ^ (2 * σ) := by
  have ⟨h1, h2⟩ := abs_lt.mp hσ
  obtain ⟨a₁, ha₁, a₂, ha₂, ha⟩ :=
    exists_gamma_ratio_asymp (a := 1 / 2 + σ) (b := 1 / 2 - σ) (by linarith) (by linarith)
  set g : ℝ := Real.Gamma (1 / 2 - σ) / Real.Gamma (1 / 2 + σ)
  have hg : 0 < g := div_pos (Real.Gamma_pos_of_pos (by linarith))
    (Real.Gamma_pos_of_pos (by linarith))
  refine ⟨g * a₁, mul_pos hg ha₁, g * a₂, mul_pos hg ha₂, fun k ↦ ?_⟩
  rw [so21DistCoeff_sq, so21DistMag_sq hσ,
    show (Real.Gamma ((k.natAbs : ℝ) + 1 / 2 + σ) * Real.Gamma (1 / 2 - σ)) /
        (Real.Gamma ((k.natAbs : ℝ) + 1 / 2 - σ) * Real.Gamma (1 / 2 + σ)) =
      g * (Real.Gamma ((k.natAbs : ℝ) + (1 / 2 + σ)) /
        Real.Gamma ((k.natAbs : ℝ) + (1 / 2 - σ))) by
      dsimp only [g]; rw [show (k.natAbs : ℝ) + 1 / 2 + σ = (k.natAbs : ℝ) + (1 / 2 + σ) by ring,
        show (k.natAbs : ℝ) + 1 / 2 - σ = (k.natAbs : ℝ) + (1 / 2 - σ) by ring]; ring]
  have hk := ha (k.natAbs : ℝ) (Nat.cast_nonneg _)
  rw [show (1 / 2 + σ) - (1 / 2 - σ) = 2 * σ by ring, add_comm ((k.natAbs : ℝ)) 1] at hk
  exact ⟨by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hk.1 hg.le,
    by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hk.2 hg.le⟩

/-- Sobolev weight $w_s(k) = (1 + k^2)^s$ on $k \in \mathbb{Z}$. -/
@[expose] def so21SobolevWeight (s : ℝ) (k : ℤ) : ℝ := (1 + (k : ℝ) ^ 2) ^ s

theorem so21SobolevWeight_pos (s : ℝ) (k : ℤ) : 0 < so21SobolevWeight s k := by
  dsimp only [so21SobolevWeight]; positivity

private lemma so21SobolevWeight_asymp (s : ℝ) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ k : ℤ,
      c₁ * (1 + (k.natAbs : ℝ)) ^ (2 * s) ≤ so21SobolevWeight s k ∧
        so21SobolevWeight s k ≤ c₂ * (1 + (k.natAbs : ℝ)) ^ (2 * s) := by
  have hcmp (k : ℤ) : (1 / 2 : ℝ) * (1 + (k.natAbs : ℝ)) ^ 2 ≤ 1 + (k : ℝ) ^ 2 ∧
      1 + (k : ℝ) ^ 2 ≤ (1 + (k.natAbs : ℝ)) ^ 2 := by
    have hk_sq : (k : ℝ) ^ 2 = (k.natAbs : ℝ) ^ 2 := by simp
    rw [hk_sq]
    exact ⟨by nlinarith [sq_nonneg ((k.natAbs : ℝ) - 1)],
      by nlinarith [Nat.cast_nonneg (α := ℝ) k.natAbs]⟩
  have hpow (k : ℤ) : ((1 + (k.natAbs : ℝ)) ^ 2) ^ s = (1 + (k.natAbs : ℝ)) ^ (2 * s) := by
    rw [← Real.rpow_natCast (1 + (k.natAbs : ℝ)) 2, ← Real.rpow_mul (by positivity), Nat.cast_ofNat]
  by_cases hs : 0 ≤ s
  · refine ⟨(1 / 2 : ℝ) ^ s, by positivity, 1, one_pos, fun k ↦ ?_⟩
    dsimp only [so21SobolevWeight]; rw [one_mul, ← hpow k]
    exact ⟨by rw [← Real.mul_rpow (by positivity) (by positivity)]
              exact Real.rpow_le_rpow (by positivity) (hcmp k).1 hs,
      Real.rpow_le_rpow (by positivity) (hcmp k).2 hs⟩
  · have hs_le : s ≤ 0 := le_of_not_ge hs
    refine ⟨1, one_pos, (1 / 2 : ℝ) ^ s, by positivity, fun k ↦ ?_⟩
    dsimp only [so21SobolevWeight]; rw [one_mul, ← hpow k]
    exact ⟨Real.rpow_le_rpow_of_nonpos (by positivity) (hcmp k).2 hs_le,
      by rw [← Real.mul_rpow (by positivity) (by positivity)]
         exact Real.rpow_le_rpow_of_nonpos (by positivity) (hcmp k).1 hs_le⟩

private lemma summable_int_one_add_natAbs_rpow_iff (p : ℝ) :
    (Summable fun k : ℤ ↦ (1 + (k.natAbs : ℝ)) ^ p) ↔ p < -1 := by
  constructor
  · intro h
    exact (summable_one_add_nat_rpow_iff p).mp
      ((h.comp_injective Int.ofNat_injective).congr fun n ↦ by simp)
  · intro hp
    have hnat := (summable_one_add_nat_rpow_iff p).mpr hp
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨hnat.congr fun n ↦ by simp, hnat.congr fun n ↦ by simp⟩

/-- **Sharp Sobolev order threshold**: for $|\sigma| < 1 / 2$, the dual-norm series
$\sum_{k \in \mathbb{Z}} d_\sigma(k)^2 / (1 + k^2)^s$ converges if and only if
$s > \frac{1 + 2\sigma}{2}$. -/
theorem summable_so21DistCoeff_sq_div_iff {σ : ℝ} (hσ : |σ| < 1 / 2) (s : ℝ) :
    (Summable fun k : ℤ ↦ so21DistCoeff σ k ^ 2 / so21SobolevWeight s k) ↔
      (1 + 2 * σ) / 2 < s := by
  obtain ⟨a₁, ha₁, a₂, ha₂, ha⟩ := exists_so21DistCoeff_sq_asymp hσ
  obtain ⟨b₁, hb₁, b₂, hb₂, hb⟩ := so21SobolevWeight_asymp s
  have hlow (k : ℤ) : (a₁ / b₂) * (1 + (k.natAbs : ℝ)) ^ (2 * σ - 2 * s) ≤
      so21DistCoeff σ k ^ 2 / so21SobolevWeight s k := by
    rw [Real.rpow_sub (by positivity), show a₁ / b₂ * ((1 + (k.natAbs : ℝ)) ^ (2 * σ) /
      (1 + (k.natAbs : ℝ)) ^ (2 * s)) =
      (a₁ * (1 + (k.natAbs : ℝ)) ^ (2 * σ)) / (b₂ * (1 + (k.natAbs : ℝ)) ^ (2 * s)) by ring]
    exact div_le_div₀ (sq_nonneg _) (ha k).1 (so21SobolevWeight_pos s k) (hb k).2
  have hhi (k : ℤ) : so21DistCoeff σ k ^ 2 / so21SobolevWeight s k ≤
      (a₂ / b₁) * (1 + (k.natAbs : ℝ)) ^ (2 * σ - 2 * s) := by
    rw [Real.rpow_sub (by positivity), show a₂ / b₁ * ((1 + (k.natAbs : ℝ)) ^ (2 * σ) /
      (1 + (k.natAbs : ℝ)) ^ (2 * s)) =
      (a₂ * (1 + (k.natAbs : ℝ)) ^ (2 * σ)) / (b₁ * (1 + (k.natAbs : ℝ)) ^ (2 * s)) by ring]
    exact div_le_div₀ (by positivity) (ha k).2 (by positivity) (hb k).1
  have hiff : (Summable fun k : ℤ ↦ so21DistCoeff σ k ^ 2 / so21SobolevWeight s k) ↔
      Summable fun k : ℤ ↦ (1 + (k.natAbs : ℝ)) ^ (2 * σ - 2 * s) :=
    ⟨fun h ↦ ((h.of_nonneg_of_le (fun _ ↦ by positivity) hlow).mul_left (b₂ / a₁)).congr fun k ↦ by
        have ha1' : a₁ ≠ 0 := ha₁.ne'; have hb2' : b₂ ≠ 0 := hb₂.ne'; field_simp [ha1', hb2'],
      fun h ↦ (h.mul_left (a₂ / b₁)).of_nonneg_of_le
        (fun k ↦ div_nonneg (sq_nonneg _) (so21SobolevWeight_pos s k).le) hhi⟩
  rw [hiff, summable_int_one_add_natAbs_rpow_iff]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

theorem summable_so21DistCoeffPlus_sq_div_iff {ν : ℝ} (hν : |ν| < 1 / 2) (s : ℝ) :
    (Summable fun k : ℤ ↦ so21DistCoeffPlus ν k ^ 2 / so21SobolevWeight s k) ↔
      (1 + 2 * ν) / 2 < s :=
  summable_so21DistCoeff_sq_div_iff hν s

theorem summable_so21DistCoeffMinus_sq_div_iff {ν : ℝ} (hν : |ν| < 1 / 2) (s : ℝ) :
    (Summable fun k : ℤ ↦ so21DistCoeffMinus ν k ^ 2 / so21SobolevWeight s k) ↔
      (1 - 2 * ν) / 2 < s := by
  simpa [so21DistCoeffMinus, sub_eq_add_neg, mul_neg] using
    summable_so21DistCoeff_sq_div_iff (σ := -ν) (by rwa [abs_neg]) s

/-! ### 5. Complex Sobolev Hilbert spaces $W^s(\mathcal{H}_\nu)$ and continuous extensions -/

/-- Complex weighted $\ell^2$ Sobolev Hilbert space $W^s(\mathcal{H}_\nu)$ on $\mathbb{Z}$
with weight $w_s(k) = (1 + k^2)^s$. -/
@[ext]
structure So21Sobolev (s : ℝ) where
  /-- The underlying unweighted complex $\ell^2(\mathbb{Z}; \mathbb{C})$ sequence. -/
  toLp : lp (fun _ : ℤ ↦ ℂ) 2

namespace So21Sobolev

variable {s : ℝ}

instance : Zero (So21Sobolev s) := ⟨⟨0⟩⟩

instance : Add (So21Sobolev s) := ⟨fun f g ↦ ⟨f.toLp + g.toLp⟩⟩

instance : Neg (So21Sobolev s) := ⟨fun f ↦ ⟨-f.toLp⟩⟩

instance : Sub (So21Sobolev s) := ⟨fun f g ↦ ⟨f.toLp - g.toLp⟩⟩

instance : SMul ℕ (So21Sobolev s) := ⟨fun n f ↦ ⟨n • f.toLp⟩⟩

instance : SMul ℤ (So21Sobolev s) := ⟨fun n f ↦ ⟨n • f.toLp⟩⟩

instance : SMul ℂ (So21Sobolev s) := ⟨fun c f ↦ ⟨c • f.toLp⟩⟩

instance : AddCommGroup (So21Sobolev s) :=
  Function.Injective.addCommGroup So21Sobolev.toLp (fun _ _ h ↦ So21Sobolev.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℂ (So21Sobolev s) :=
  Function.Injective.module ℂ (AddMonoidHom.mk' So21Sobolev.toLp fun _ _ ↦ rfl)
    (fun _ _ h ↦ So21Sobolev.ext h) (fun _ _ ↦ rfl)

instance : NormedAddCommGroup (So21Sobolev s) :=
  NormedAddCommGroup.induced (So21Sobolev s) (lp (fun _ : ℤ ↦ ℂ) 2)
    (AddMonoidHom.mk' So21Sobolev.toLp fun _ _ ↦ rfl) (fun _ _ h ↦ So21Sobolev.ext h)

instance : NormedSpace ℂ (So21Sobolev s) :=
  { (inferInstance : Module ℂ (So21Sobolev s)) with
    norm_smul_le := fun c f ↦ norm_smul_le c f.toLp }

instance : Inner ℂ (So21Sobolev s) := ⟨fun f g ↦ ⟪f.toLp, g.toLp⟫_ℂ⟩

instance : InnerProductSpace ℂ (So21Sobolev s) where
  norm_sq_eq_re_inner f := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) f.toLp
  conj_inner_symm f g := InnerProductSpace.conj_inner_symm (𝕜 := ℂ) f.toLp g.toLp
  add_left f₁ f₂ g := InnerProductSpace.add_left (𝕜 := ℂ) f₁.toLp f₂.toLp g.toLp
  smul_left f g c := InnerProductSpace.smul_left (𝕜 := ℂ) f.toLp g.toLp c

/-- Linear isometry identifying `So21Sobolev s` with `lp (fun _ : ℤ ↦ ℂ) 2`. -/
@[expose] def toLpEquiv : So21Sobolev s ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 where
  toFun := So21Sobolev.toLp; invFun := So21Sobolev.mk
  left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl; norm_map' _ := rfl

instance : CompleteSpace (So21Sobolev s) :=
  (toLpEquiv (s := s)).toIsometryEquiv.completeSpace_iff.mpr inferInstance

/-- Unweighted $k$-th Fourier/$K$-type coefficient $f_k = w_s(k)^{-1 / 2} (\mathrm{toLp}\,f)_k$. -/
@[expose] def coeff (f : So21Sobolev s) (k : ℤ) : ℂ :=
  ((Real.sqrt (so21SobolevWeight s k))⁻¹ : ℝ) * f.toLp k

theorem sqrt_mul_coeff (f : So21Sobolev s) (k : ℤ) :
    ((Real.sqrt (so21SobolevWeight s k) : ℝ) : ℂ) * f.coeff k = f.toLp k := by
  rw [coeff, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (so21SobolevWeight_pos s k)).ne',
    Complex.ofReal_one, one_mul]

/-- Canonical embedding of $K$-finite vectors `ℤ →₀ ℂ` into `So21Sobolev s`. -/
@[expose] def ofKFinite (s : ℝ) (f : ℤ →₀ ℂ) : So21Sobolev s :=
  ⟨⟨fun k ↦ ((Real.sqrt (so21SobolevWeight s k) : ℝ) : ℂ) * f k, by
    change Memℓp (fun k ↦ ((Real.sqrt (so21SobolevWeight s k) : ℝ) : ℂ) * f k) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    exact summable_of_ne_finset_zero (s := f.support) fun k hk ↦ by
      simp [Finsupp.notMem_support_iff.mp hk]⟩⟩

@[simp]
theorem coeff_ofKFinite (s : ℝ) (f : ℤ →₀ ℂ) (k : ℤ) : (ofKFinite s f).coeff k = f k := by
  change ((Real.sqrt (so21SobolevWeight s k))⁻¹ : ℝ) *
    (((Real.sqrt (so21SobolevWeight s k) : ℝ) : ℂ) * f k) = f k
  rw [← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (so21SobolevWeight_pos s k)).ne',
    Complex.ofReal_one, one_mul]

/-- Bounded linear functional $f \mapsto \sum_{k \in \mathbb{Z}} a_k f_k$ on `So21Sobolev s`
whenever $\sum_{k \in \mathbb{Z}} a_k^2 / w_s(k) < \infty$. -/
@[expose] def functionalCLM (s : ℝ) (a : ℤ → ℝ)
    (ha : Summable fun k : ℤ ↦ a k ^ 2 / so21SobolevWeight s k) :
    StrongDual ℂ (So21Sobolev s) :=
  InnerProductSpace.toDual ℂ (So21Sobolev s)
    ⟨⟨fun k ↦ ((a k / Real.sqrt (so21SobolevWeight s k) : ℝ) : ℂ), by
      change Memℓp (fun k ↦ ((a k / Real.sqrt (so21SobolevWeight s k) : ℝ) : ℂ)) 2
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
      exact ha.congr fun k ↦ by
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          div_pow, Real.sq_sqrt (so21SobolevWeight_pos s k).le]⟩⟩

theorem functionalCLM_apply (s : ℝ) (a : ℤ → ℝ)
    (ha : Summable fun k : ℤ ↦ a k ^ 2 / so21SobolevWeight s k) (f : So21Sobolev s) :
    functionalCLM s a ha f = ∑' k : ℤ, ((a k : ℝ) : ℂ) * f.coeff k := by
  rw [functionalCLM, InnerProductSpace.toDual_apply_apply]
  change ⟪_, f.toLp⟫_ℂ = _; rw [lp.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [RCLike.inner_apply, ← sqrt_mul_coeff f k]
  change (((Real.sqrt (so21SobolevWeight s k) : ℝ) : ℂ) * f.coeff k) *
      starRingEnd ℂ ((a k / Real.sqrt (so21SobolevWeight s k) : ℝ) : ℂ) = _
  rw [Complex.conj_ofReal, Complex.ofReal_div]
  have hneC : ((Real.sqrt (so21SobolevWeight s k) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (so21SobolevWeight_pos s k)).ne'
  field_simp [hneC]

theorem functionalCLM_ofKFinite (s : ℝ) (a : ℤ → ℝ)
    (ha : Summable fun k : ℤ ↦ a k ^ 2 / so21SobolevWeight s k) (f : ℤ →₀ ℂ) :
    functionalCLM s a ha (ofKFinite s f) = f.sum fun k c ↦ c * ((a k : ℝ) : ℂ) := by
  rw [functionalCLM_apply, Finsupp.sum, tsum_eq_sum (s := f.support)]
  · exact Finset.sum_congr rfl fun k _ ↦ by rw [coeff_ofKFinite, mul_comm]
  · intro k hk; rw [coeff_ofKFinite, Finsupp.notMem_support_iff.mp hk, mul_zero]

end So21Sobolev

/-- Continuous extension of $\mathcal{D}^+_\nu$ to $W^s(\mathcal{H}_\nu)$ for
$s > \frac{1 + 2\nu}{2}$. -/
@[expose] def so21DistPlusCLM {ν s : ℝ} (hν : |ν| < 1 / 2) (hs : (1 + 2 * ν) / 2 < s) :
    StrongDual ℂ (So21Sobolev s) :=
  So21Sobolev.functionalCLM s (so21DistCoeffPlus ν)
    ((summable_so21DistCoeffPlus_sq_div_iff hν s).mpr hs)

/-- Continuous extension of $\mathcal{D}^-_\nu$ to $W^s(\mathcal{H}_\nu)$ for
$s > \frac{1 - 2\nu}{2}$. -/
@[expose] def so21DistMinusCLM {ν s : ℝ} (hν : |ν| < 1 / 2) (hs : (1 - 2 * ν) / 2 < s) :
    StrongDual ℂ (So21Sobolev s) :=
  So21Sobolev.functionalCLM s (so21DistCoeffMinus ν)
    ((summable_so21DistCoeffMinus_sq_div_iff hν s).mpr hs)

theorem so21DistPlusCLM_ofKFinite {ν s : ℝ} (hν : |ν| < 1 / 2) (hs : (1 + 2 * ν) / 2 < s)
    (f : ℤ →₀ ℂ) :
    so21DistPlusCLM hν hs (So21Sobolev.ofKFinite s f) = so21DistKFinitePlus ν f := by
  rw [so21DistPlusCLM, So21Sobolev.functionalCLM_ofKFinite]; rfl

theorem so21DistMinusCLM_ofKFinite {ν s : ℝ} (hν : |ν| < 1 / 2) (hs : (1 - 2 * ν) / 2 < s)
    (f : ℤ →₀ ℂ) :
    so21DistMinusCLM hν hs (So21Sobolev.ofKFinite s f) = so21DistKFiniteMinus ν f := by
  rw [so21DistMinusCLM, So21Sobolev.functionalCLM_ofKFinite]; rfl

theorem so21DistPlusCLM_ofKFinite_opU {ν s : ℝ} (hν : |ν| < 1 / 2) (hs : (1 + 2 * ν) / 2 < s)
    (f : ℤ →₀ ℂ) :
    so21DistPlusCLM hν hs
        (So21Sobolev.ofKFinite s
          (so21ComplementaryRep hν (PaperLib.LieAlgebra.lorentzNilpotentU 0 ℝ) f)) =
      0 := by
  rw [so21DistPlusCLM_ofKFinite, so21DistKFinitePlus_opU hν f]

theorem so21DistMinusCLM_ofKFinite_opU {ν s : ℝ} (hν : |ν| < 1 / 2) (hs : (1 - 2 * ν) / 2 < s)
    (f : ℤ →₀ ℂ) :
    so21DistMinusCLM hν hs
        (So21Sobolev.ofKFinite s
          (so21ComplementaryRep hν (PaperLib.LieAlgebra.lorentzNilpotentU 0 ℝ) f)) =
      0 := by
  rw [so21DistMinusCLM_ofKFinite, so21DistKFiniteMinus_opU hν f]

theorem so21DistPlusCLM_ofKFinite_opY {ν s : ℝ} (hν : |ν| < 1 / 2) (hs : (1 + 2 * ν) / 2 < s)
    (f : ℤ →₀ ℂ) :
    so21DistPlusCLM hν hs
        (So21Sobolev.ofKFinite s
          (so21ComplementaryRep hν (PaperLib.LieAlgebra.lorentzCartanGen 1 ℝ) f)) =
      (-((1 + 2 * ν) / 2 : ℝ) : ℂ) * so21DistPlusCLM hν hs (So21Sobolev.ofKFinite s f) := by
  rw [so21DistPlusCLM_ofKFinite, so21DistPlusCLM_ofKFinite, so21DistKFinitePlus_opY hν f]

theorem so21DistMinusCLM_ofKFinite_opY {ν s : ℝ} (hν : |ν| < 1 / 2) (hs : (1 - 2 * ν) / 2 < s)
    (f : ℤ →₀ ℂ) :
    so21DistMinusCLM hν hs
        (So21Sobolev.ofKFinite s
          (so21ComplementaryRep hν (PaperLib.LieAlgebra.lorentzCartanGen 1 ℝ) f)) =
      (-((1 - 2 * ν) / 2 : ℝ) : ℂ) * so21DistMinusCLM hν hs (So21Sobolev.ofKFinite s f) := by
  rw [so21DistMinusCLM_ofKFinite, so21DistMinusCLM_ofKFinite, so21DistKFiniteMinus_opY hν f]

/-! ### 6. Biorthogonal duals and geodesic non-invariance of orthogonal complements -/

private lemma so21DistMag_one {σ : ℝ} (hσ : |σ| < 1 / 2) :
    so21DistMag σ 1 = Real.sqrt ((1 / 2 + σ) / (1 / 2 - σ)) := by
  have ⟨h1, h2⟩ := abs_lt.mp hσ
  dsimp only [so21DistMag]; simp only [Int.natAbs_one, Nat.cast_one]
  have hgp : Real.Gamma (1 + 1 / 2 + σ) = (1 / 2 + σ) * Real.Gamma (1 / 2 + σ) := by
    rw [show (1 : ℝ) + 1 / 2 + σ = (1 / 2 + σ) + 1 by ring, Real.Gamma_add_one (by linarith)]
  have hgm : Real.Gamma (1 + 1 / 2 - σ) = (1 / 2 - σ) * Real.Gamma (1 / 2 - σ) := by
    rw [show (1 : ℝ) + 1 / 2 - σ = (1 / 2 - σ) + 1 by ring, Real.Gamma_add_one (by linarith)]
  rw [hgp, hgm]; congr 1
  have hne1 : Real.Gamma (1 / 2 + σ) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hne2 : Real.Gamma (1 / 2 - σ) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hprod : Real.Gamma (1 / 2 + σ) * Real.Gamma (1 / 2 - σ) ≠ 0 := mul_ne_zero hne1 hne2
  rw [show (1 / 2 + σ) * Real.Gamma (1 / 2 + σ) * Real.Gamma (1 / 2 - σ) =
      (1 / 2 + σ) * (Real.Gamma (1 / 2 + σ) * Real.Gamma (1 / 2 - σ)) by ring,
    show (1 / 2 - σ) * Real.Gamma (1 / 2 - σ) * Real.Gamma (1 / 2 + σ) =
      (1 / 2 - σ) * (Real.Gamma (1 / 2 + σ) * Real.Gamma (1 / 2 - σ)) by ring,
    mul_div_mul_right _ _ hprod]

private lemma so21DistCoeff_one_ne_neg {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1 / 2) :
    so21DistCoeffPlus ν 1 ≠ so21DistCoeffMinus ν 1 := by
  have hν : |ν| < 1 / 2 := abs_lt.mpr ⟨by linarith, hν1⟩
  have hν' : |-ν| < 1 / 2 := by rwa [abs_neg]
  dsimp only [so21DistCoeffPlus, so21DistCoeffMinus, so21DistCoeff]
  rw [so21DistMag_one hν, so21DistMag_one hν']
  simp only [so21DistSign, show (0 : ℤ) ≤ 1 by omega, ↓reduceIte, Int.toNat_one, pow_one,
    neg_one_mul, neg_inj, ne_eq]
  intro heq
  have hsq := congrArg (fun x : ℝ ↦ x ^ 2) heq
  rw [Real.sq_sqrt (div_nonneg (by linarith) (by linarith)),
    Real.sq_sqrt (div_nonneg (by linarith) (by linarith))] at hsq
  have hcross := (div_eq_div_iff (by linarith : (1 / 2 : ℝ) - ν ≠ 0)
    (by linarith : (1 / 2 : ℝ) - -ν ≠ 0)).mp hsq
  linarith

/-- Explicit biorthogonal $K$-finite dual vector $g^+_\nu \in \mathrm{span}\{e_0, e_1\}$
satisfying $\mathcal{D}^+_\nu(g^+_\nu) = 1$ and $\mathcal{D}^-_\nu(g^+_\nu) = 0$. -/
@[expose] def so21BiorthDualPlus (ν : ℝ) : ℤ →₀ ℂ :=
  let Δ : ℝ := so21DistCoeffMinus ν 1 - so21DistCoeffPlus ν 1
  Finsupp.single 0 (((so21DistCoeffMinus ν 1 / Δ : ℝ) : ℂ)) +
    Finsupp.single 1 (((-(1 / Δ) : ℝ) : ℂ))

/-- Explicit biorthogonal $K$-finite dual vector $g^-_\nu \in \mathrm{span}\{e_0, e_1\}$
satisfying $\mathcal{D}^+_\nu(g^-_\nu) = 0$ and $\mathcal{D}^-_\nu(g^-_\nu) = 1$. -/
@[expose] def so21BiorthDualMinus (ν : ℝ) : ℤ →₀ ℂ :=
  let Δ : ℝ := so21DistCoeffMinus ν 1 - so21DistCoeffPlus ν 1
  Finsupp.single 0 (((-(so21DistCoeffPlus ν 1 / Δ) : ℝ) : ℂ)) +
    Finsupp.single 1 (((1 / Δ : ℝ) : ℂ))

/-- Biorthogonality $\mathcal{D}^+_\nu(g^+_\nu) = 1$, $\mathcal{D}^-_\nu(g^+_\nu) = 0$,
$\mathcal{D}^+_\nu(g^-_\nu) = 0$, $\mathcal{D}^-_\nu(g^-_\nu) = 1$ for $\nu \in (0, 1 / 2)$. -/
theorem so21BiorthDual_pairing {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1 / 2) :
    so21DistKFinitePlus ν (so21BiorthDualPlus ν) = 1 ∧
    so21DistKFiniteMinus ν (so21BiorthDualPlus ν) = 0 ∧
    so21DistKFinitePlus ν (so21BiorthDualMinus ν) = 0 ∧
    so21DistKFiniteMinus ν (so21BiorthDualMinus ν) = 1 := by
  have hν : |ν| < 1 / 2 := abs_lt.mpr ⟨by linarith, hν1⟩
  have hν' : |-ν| < 1 / 2 := by rwa [abs_neg]
  set p := so21DistCoeffPlus ν 1; set m := so21DistCoeffMinus ν 1
  have hneR : m - p ≠ 0 := sub_ne_zero.mpr (so21DistCoeff_one_ne_neg hν0 hν1).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [so21BiorthDualPlus, so21DistKFinitePlus, map_add, so21DistKFinite_single,
      so21DistCoeff_zero hν, Complex.ofReal_one, mul_one]
    change ((m / (m - p) : ℝ) : ℂ) + ((-(1 / (m - p)) : ℝ) : ℂ) * (p : ℂ) = 1
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_one]; congr 1
    rw [show m / (m - p) + -(1 / (m - p)) * p = (m - p) / (m - p) by ring, div_self hneR]
  · simp only [so21BiorthDualPlus, so21DistKFiniteMinus, map_add, so21DistKFinite_single,
      so21DistCoeff_zero hν', Complex.ofReal_one, mul_one]
    change ((m / (m - p) : ℝ) : ℂ) + ((-(1 / (m - p)) : ℝ) : ℂ) * (m : ℂ) = 0
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_zero]; congr 1; ring
  · simp only [so21BiorthDualMinus, so21DistKFinitePlus, map_add, so21DistKFinite_single,
      so21DistCoeff_zero hν, Complex.ofReal_one, mul_one]
    change ((-(p / (m - p)) : ℝ) : ℂ) + ((1 / (m - p) : ℝ) : ℂ) * (p : ℂ) = 0
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_zero]; congr 1; ring
  · simp only [so21BiorthDualMinus, so21DistKFiniteMinus, map_add, so21DistKFinite_single,
      so21DistCoeff_zero hν', Complex.ofReal_one, mul_one]
    change ((-(p / (m - p)) : ℝ) : ℂ) + ((1 / (m - p) : ℝ) : ℂ) * (m : ℂ) = 1
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_one]; congr 1
    rw [show -(p / (m - p)) + 1 / (m - p) * m = (m - p) / (m - p) by ring, div_self hneR]

/-- Linear independence of $\mathcal{D}^+_\nu$ and $\mathcal{D}^-_\nu$ on $K$-finite vectors
for $\nu \in (0, 1 / 2)$. -/
theorem so21DistKFinite_linearIndependent {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1 / 2)
    {c₁ c₂ : ℂ} (h : ∀ f : ℤ →₀ ℂ,
      c₁ * so21DistKFinitePlus ν f + c₂ * so21DistKFiniteMinus ν f = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  have ⟨hp1, hm1, hp2, hm2⟩ := so21BiorthDual_pairing hν0 hν1
  have h1 := h (so21BiorthDualPlus ν); have h2 := h (so21BiorthDualMinus ν)
  rw [hp1, hm1, mul_one, mul_zero, add_zero] at h1
  rw [hp2, hm2, mul_zero, mul_one, zero_add] at h2
  exact ⟨h1, h2⟩

private lemma so21Inner_opY_single_two_biorth_ne_zero {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1 / 2) :
    so21Inner (so21OpY ν (Finsupp.single 2 1)) (so21BiorthDualPlus ν) ≠ 0 ∧
    so21Inner (so21OpY ν (Finsupp.single 2 1)) (so21BiorthDualMinus ν) ≠ 0 := by
  have hν : |ν| < 1 / 2 := abs_lt.mpr ⟨by linarith, hν1⟩
  have hneR : so21DistCoeffMinus ν 1 - so21DistCoeffPlus ν 1 ≠ 0 :=
    sub_ne_zero.mpr (so21DistCoeff_one_ne_neg hν0 hν1).symm
  have hprodC : (((1 / 2 : ℝ) * so21LadderWeight ν 1 *
      (1 / (so21DistCoeffMinus ν 1 - so21DistCoeffPlus ν 1)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr <|
      mul_ne_zero (mul_ne_zero (by norm_num) (so21LadderWeight_pos hν 1).ne') (one_div_ne_zero hneR)
  constructor
  · rw [so21OpY_apply_single, so21BiorthDualPlus, sub_eq_add_neg, so21Inner_add_left,
      ← Finsupp.single_neg, so21Inner_single_left, so21Inner_single_left]
    simp only [show (2 : ℤ) - 1 = 1 by omega, show (2 : ℤ) + 1 = 3 by omega, Finsupp.coe_add,
      Pi.add_apply, Finsupp.single_apply, show (0 : ℤ) ≠ 3 by omega, show (1 : ℤ) ≠ 3 by omega,
      show (0 : ℤ) ≠ 1 by omega, ↓reduceIte, add_zero, zero_add, mul_zero, one_mul, map_neg,
      map_mul, Complex.conj_ofReal, map_div₀, map_one, map_ofNat]
    intro hzero; apply hprodC; push_cast at hzero ⊢; linear_combination hzero
  · rw [so21OpY_apply_single, so21BiorthDualMinus, sub_eq_add_neg, so21Inner_add_left,
      ← Finsupp.single_neg, so21Inner_single_left, so21Inner_single_left]
    simp only [show (2 : ℤ) - 1 = 1 by omega, show (2 : ℤ) + 1 = 3 by omega, Finsupp.coe_add,
      Pi.add_apply, Finsupp.single_apply, show (0 : ℤ) ≠ 3 by omega, show (1 : ℤ) ≠ 3 by omega,
      show (0 : ℤ) ≠ 1 by omega, ↓reduceIte, add_zero, zero_add, mul_zero, one_mul, map_neg,
      map_mul, Complex.conj_ofReal, map_div₀, map_one, map_ofNat]
    intro hzero; apply hprodC; push_cast at hzero ⊢; linear_combination -hzero

/-- **Geodesic non-invariance of $\mathcal{I}_U(\mathcal{H}_\nu)^\perp$ under the
actual $\mathfrak{so}(2, 1)$ geodesic generator $L_Y$**. -/
theorem exists_kFinite_perp_not_geodesic_invariant {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1 / 2) :
    ∃ R : ℤ →₀ ℂ,
      so21Inner R (so21BiorthDualPlus ν) = 0 ∧
      so21Inner R (so21BiorthDualMinus ν) = 0 ∧
      so21Inner (so21ComplementaryRep (abs_lt.mpr ⟨by linarith, hν1⟩)
        (PaperLib.LieAlgebra.lorentzCartanGen 1 ℝ) R) (so21BiorthDualPlus ν) ≠ 0 ∧
      so21Inner (so21ComplementaryRep (abs_lt.mpr ⟨by linarith, hν1⟩)
        (PaperLib.LieAlgebra.lorentzCartanGen 1 ℝ) R) (so21BiorthDualMinus ν) ≠ 0 := by
  have ⟨hp, hm⟩ := so21Inner_opY_single_two_biorth_ne_zero hν0 hν1
  exact ⟨Finsupp.single 2 1,
    by rw [so21BiorthDualPlus, so21Inner_single_left]; simp,
    by rw [so21BiorthDualMinus, so21Inner_single_left]; simp,
    by rwa [so21ComplementaryRep_cartanGen], by rwa [so21ComplementaryRep_cartanGen]⟩

/-- **Stronger geodesic complement non-invariance**:
for every $\nu \in (0, 1 / 2)$, there exists an explicit $K$-finite vector
$R \in \ker \mathcal{D}^+_\nu \cap \ker \mathcal{D}^-_\nu$ orthogonal to both biorthogonal duals
$g^+_\nu, g^-_\nu$ whose genuine $\mathfrak{so}(2, 1)$ geodesic derivative $L_Y R$ fails to vanish
on $g^+_\nu$. -/
theorem exists_kFinite_ker_and_perp_not_geodesic_invariant {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1 / 2) :
    ∃ R : ℤ →₀ ℂ,
      so21DistKFinitePlus ν R = 0 ∧
      so21DistKFiniteMinus ν R = 0 ∧
      so21Inner R (so21BiorthDualPlus ν) = 0 ∧
      so21Inner R (so21BiorthDualMinus ν) = 0 ∧
      so21Inner (so21ComplementaryRep (abs_lt.mpr ⟨by linarith, hν1⟩)
        (PaperLib.LieAlgebra.lorentzCartanGen 1 ℝ) R) (so21BiorthDualPlus ν) ≠ 0 := by
  have hν : |ν| < 1 / 2 := abs_lt.mpr ⟨by linarith, hν1⟩
  have hν' : |-ν| < 1 / 2 := by rwa [abs_neg]
  set p2 := so21DistCoeffPlus ν 2; set p3 := so21DistCoeffPlus ν 3; set p4 := so21DistCoeffPlus ν 4
  set m2 := so21DistCoeffMinus ν 2; set m3 := so21DistCoeffMinus ν 3
  set m4 := so21DistCoeffMinus ν 4
  set D : ℝ := p3 * m4 - m3 * p4
  have hdet_ne : D ≠ 0 := by
    intro hzero
    have hp := so21LadderWeight_mul_distCoeff_add_one hν 3
    have hm := so21LadderWeight_mul_distCoeff_add_one hν' 3
    rw [so21LadderWeight_neg_param] at hm
    rw [show (3 : ℤ) + 1 = 4 by omega] at hp hm
    have hstep : p3 * (so21LadderWeight ν 3 * m4) = m3 * (so21LadderWeight ν 3 * p4) := by
      linear_combination so21LadderWeight ν 3 * hzero
    change so21DistCoeff ν 3 * (so21LadderWeight ν 3 * so21DistCoeff (-ν) 4) =
      so21DistCoeff (-ν) 3 * (so21LadderWeight ν 3 * so21DistCoeff ν 4) at hstep
    rw [hp, hm] at hstep
    have hd3p : so21DistCoeff ν 3 ≠ 0 := by
      dsimp only [so21DistCoeff, so21DistSign]; simp only [show (0 : ℤ) ≤ 3 by omega, ↓reduceIte]
      exact mul_ne_zero (by norm_num) (so21DistMag_pos hν 3).ne'
    have hd3m : so21DistCoeff (-ν) 3 ≠ 0 := by
      dsimp only [so21DistCoeff, so21DistSign]; simp only [show (0 : ℤ) ≤ 3 by omega, ↓reduceIte]
      exact mul_ne_zero (by norm_num) (so21DistMag_pos hν' 3).ne'
    have hdiff : (2 * ν) * (so21DistCoeff ν 3 * so21DistCoeff (-ν) 3) = 0 := by
      push_cast at hstep; linear_combination hstep
    exact mul_ne_zero (by linarith) (mul_ne_zero hd3p hd3m) hdiff
  set a : ℝ := -(p2 * m4 - m2 * p4) / D; set b : ℝ := -(p3 * m2 - m3 * p2) / D
  set R : ℤ →₀ ℂ := Finsupp.single 2 1 + Finsupp.single 3 (a : ℂ) + Finsupp.single 4 (b : ℂ)
  refine ⟨R, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [R, so21DistKFinitePlus, map_add, so21DistKFinite_single, one_mul]
    change (p2 : ℂ) + (a : ℂ) * (p3 : ℂ) + (b : ℂ) * (p4 : ℂ) = 0
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_add,
      ← Complex.ofReal_zero]; congr 1
    dsimp only [a, b]
    rw [show p2 + -(p2 * m4 - m2 * p4) / D * p3 + -(p3 * m2 - m3 * p2) / D * p4 =
      (p2 * D - (p2 * m4 - m2 * p4) * p3 - (p3 * m2 - m3 * p2) * p4) / D by
        field_simp [hdet_ne]; ring,
      show p2 * D - (p2 * m4 - m2 * p4) * p3 - (p3 * m2 - m3 * p2) * p4 = 0 by dsimp only [D]; ring,
      zero_div]
  · simp only [R, so21DistKFiniteMinus, map_add, so21DistKFinite_single, one_mul]
    change (m2 : ℂ) + (a : ℂ) * (m3 : ℂ) + (b : ℂ) * (m4 : ℂ) = 0
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_add,
      ← Complex.ofReal_zero]; congr 1
    dsimp only [a, b]
    rw [show m2 + -(p2 * m4 - m2 * p4) / D * m3 + -(p3 * m2 - m3 * p2) / D * m4 =
      (m2 * D - (p2 * m4 - m2 * p4) * m3 - (p3 * m2 - m3 * p2) * m4) / D by
        field_simp [hdet_ne]; ring,
      show m2 * D - (p2 * m4 - m2 * p4) * m3 - (p3 * m2 - m3 * p2) * m4 = 0 by dsimp only [D]; ring,
      zero_div]
  · simp [R, so21BiorthDualPlus, so21Inner_add_left, so21Inner_single_left]
  · simp [R, so21BiorthDualMinus, so21Inner_add_left, so21Inner_single_left]
  · rw [so21ComplementaryRep_cartanGen]
    have h3 : so21Inner (so21OpY ν (Finsupp.single 3 (a : ℂ))) (so21BiorthDualPlus ν) = 0 := by
      rw [so21OpY_apply_single, sub_eq_add_neg, so21Inner_add_left, ← Finsupp.single_neg,
        so21Inner_single_left, so21Inner_single_left, so21BiorthDualPlus]
      simp [show (3 : ℤ) + 1 = 4 by omega, show (3 : ℤ) - 1 = 2 by omega]
    have h4 : so21Inner (so21OpY ν (Finsupp.single 4 (b : ℂ))) (so21BiorthDualPlus ν) = 0 := by
      rw [so21OpY_apply_single, sub_eq_add_neg, so21Inner_add_left, ← Finsupp.single_neg,
        so21Inner_single_left, so21Inner_single_left, so21BiorthDualPlus]
      simp [show (4 : ℤ) + 1 = 5 by omega, show (4 : ℤ) - 1 = 3 by omega]
    rw [show R = Finsupp.single 2 1 + Finsupp.single 3 (a : ℂ) + Finsupp.single 4 (b : ℂ) from rfl,
      map_add, map_add, so21Inner_add_left, so21Inner_add_left, h3, h4, add_zero, add_zero]
    exact (so21Inner_opY_single_two_biorth_ne_zero hν0 hν1).1

end ExactDistributions

end PaperLib.Representation
