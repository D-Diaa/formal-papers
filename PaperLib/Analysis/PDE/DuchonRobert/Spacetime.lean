/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.DuchonRobert.Spaces
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import TauCeti.Topology.Algebra.InfiniteSum.DiscreteConvolution

/-!
# Space-Time Duchon–Robert Wiener–Gevrey Algebras and Bielecki Seminorms

This module constructs the space-time Duchon–Robert Banach spaces and algebras
$\mathcal{B}_\rho^m([0, \infty) \times \mathbb{T}^d) := \ell^1_{\omega_{\rho,m}}(\mathbb{Z}^d,
C_b([0, \infty), \mathbb{C}))$ on top of `PaperLib.DuchonRobert.DuchonRobertSpace` and
`BoundedContinuousFunction (Ici (0 : ℝ)) ℂ`.

We develop the complete Banach space and convolution Banach algebra API, including time-slice
evaluations `slice : Ici (0 : ℝ) → DuchonRobertSpace d ρ m` (with continuity in time), spectral
mode projections `modeProj`, contractive parameter inclusions `inclusion`, constant-in-time
isometries `constTime`, time-modulated tensor profiles `ofProd`, bounded spatial partial
derivatives `partialDeriv` with Leibniz's rule, and the Bielecki finite-horizon seminorms
`bieleckiNorm T Λ` on $[0, T]$.

## Main declarations

* `PaperLib.DuchonRobert.DuchonRobertSpacetime`: space-time Duchon–Robert Banach space
  $\mathcal{B}_\rho^m([0, \infty) \times \mathbb{T}^d)$ wrapping
  `lp (fun _ : Fin d → ℤ ↦ (Ici (0 : ℝ) →ᵇ ℂ)) 1`.
* `PaperLib.DuchonRobert.DuchonRobertSpacetime.coeff`,
  `PaperLib.DuchonRobert.DuchonRobertSpacetime.ofCoeff`,
  `PaperLib.DuchonRobert.DuchonRobertSpacetime.single`,
  `PaperLib.DuchonRobert.DuchonRobertSpacetime.hasSum_single`: weighted coefficient API, point
  masses, and unconditional expansion.
* `PaperLib.DuchonRobert.DuchonRobertSpacetime.slice`,
  `PaperLib.DuchonRobert.DuchonRobertSpacetime.sliceCLM`,
  `PaperLib.DuchonRobert.DuchonRobertSpacetime.continuous_slice`: continuous time-slice map into
  `DuchonRobertSpace d ρ m`.
* `PaperLib.DuchonRobert.DuchonRobertSpacetime.modeProj`,
  `PaperLib.DuchonRobert.DuchonRobertSpacetime.inclusion`,
  `PaperLib.DuchonRobert.DuchonRobertSpacetime.constTime`,
  `PaperLib.DuchonRobert.DuchonRobertSpacetime.ofProd`: contractive projections, embeddings, and
  elementary time-modulated profiles.
* `PaperLib.DuchonRobert.DuchonRobertSpacetime.instNormedCommRing`,
  `PaperLib.DuchonRobert.DuchonRobertSpacetime.instNormOneClass`,
  `PaperLib.DuchonRobert.DuchonRobertSpacetime.instNormedAlgebra`: pointwise-in-time spatial
  convolution Banach algebra structure when `[Fact (0 ≤ ρ)]`.
* `PaperLib.DuchonRobert.DuchonRobertSpacetime.partialDeriv`: bounded spatial partial derivatives
  with Leibniz's rule and first-order norm characterization.
* `PaperLib.DuchonRobert.DuchonRobertSpacetime.bieleckiNorm`: Bielecki finite-horizon seminorms
  $\|g\|_{T,\Lambda,\rho,m}$ with product, projection, derivative, and slice bounds.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction
open DiscreteConvolution

namespace PaperLib.DuchonRobert

/-- The space-time Duchon–Robert Wiener–Gevrey space
$\mathcal{B}_\rho^m([0, \infty) \times \mathbb{T}^d)$, represented as
$\ell^1_{\omega_{\rho,m}}(\mathbb{Z}^d, C_b([0, \infty), \mathbb{C}))$ wrapping
`lp (fun _ : Fin d → ℤ ↦ (Ici (0 : ℝ) →ᵇ ℂ)) 1`. -/
@[ext]
structure DuchonRobertSpacetime (d : ℕ) (ρ : ℝ) (m : ℕ) where
  /-- Regard an `ℓ¹` family of bounded continuous time profiles as an element of
  `DuchonRobertSpacetime d ρ m`. -/
  toWeightedLp ::
  /-- The underlying `ℓ¹` family `k ↦ (duchonRobertWeight d ρ m k) • coeff g k`. -/
  ofWeightedLp : lp (fun _ : Fin d → ℤ ↦ (Ici (0 : ℝ) →ᵇ ℂ)) 1

namespace DuchonRobertSpacetime

/-! ### Banach space structure, weighted coefficients, and point masses -/

section BanachSpace

variable {d : ℕ} {ρ : ℝ} {m : ℕ}

@[simp] theorem ofWeightedLp_toWeightedLp (f : lp (fun _ : Fin d → ℤ ↦ (Ici (0 : ℝ) →ᵇ ℂ)) 1) :
    (toWeightedLp f : DuchonRobertSpacetime d ρ m).ofWeightedLp = f := rfl

@[simp] theorem toWeightedLp_ofWeightedLp (g : DuchonRobertSpacetime d ρ m) :
    toWeightedLp g.ofWeightedLp = g := rfl

/-- Injectivity of `ofWeightedLp` on `DuchonRobertSpacetime d ρ m`. -/
theorem ofWeightedLp_injective : Function.Injective
    (ofWeightedLp : DuchonRobertSpacetime d ρ m →
      lp (fun _ : Fin d → ℤ ↦ (Ici (0 : ℝ) →ᵇ ℂ)) 1) := fun _ _ ↦ DuchonRobertSpacetime.ext

variable (d ρ m) in
/-- Equivalence between `DuchonRobertSpacetime d ρ m` and `lp (fun _ : Fin d → ℤ ↦ (Ici 0 →ᵇ ℂ)) 1`.
-/
@[expose] def equiv : DuchonRobertSpacetime d ρ m ≃ lp (fun _ : Fin d → ℤ ↦ (Ici (0 : ℝ) →ᵇ ℂ)) 1 :=
  ⟨ofWeightedLp, toWeightedLp, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp] theorem equiv_apply (g : DuchonRobertSpacetime d ρ m) :
    equiv d ρ m g = g.ofWeightedLp := rfl

@[simp] theorem equiv_symm_apply (f : lp (fun _ : Fin d → ℤ ↦ (Ici (0 : ℝ) →ᵇ ℂ)) 1) :
    (equiv d ρ m).symm f = toWeightedLp f := rfl

instance instAddCommGroup : AddCommGroup (DuchonRobertSpacetime d ρ m) :=
  (equiv d ρ m).addCommGroup

variable (d ρ m) in
/-- Additive equivalence between `DuchonRobertSpacetime d ρ m` and `lp`. -/
@[expose]
def addEquiv :
    DuchonRobertSpacetime d ρ m ≃+ lp (fun _ : Fin d → ℤ ↦ (Ici (0 : ℝ) →ᵇ ℂ)) 1 :=
  { equiv d ρ m with map_add' _ _ := rfl }

@[simp] theorem addEquiv_apply (g : DuchonRobertSpacetime d ρ m) :
    addEquiv d ρ m g = g.ofWeightedLp := rfl

@[simp] theorem addEquiv_symm_apply (f : lp (fun _ : Fin d → ℤ ↦ (Ici (0 : ℝ) →ᵇ ℂ)) 1) :
    (addEquiv d ρ m).symm f = toWeightedLp f := rfl

instance instModule : Module ℂ (DuchonRobertSpacetime d ρ m) := (addEquiv d ρ m).module ℂ

@[simp] theorem ofWeightedLp_zero_apply (k : Fin d → ℤ) :
    (0 : DuchonRobertSpacetime d ρ m).ofWeightedLp k = 0 := rfl

@[simp] theorem ofWeightedLp_add_apply (g h : DuchonRobertSpacetime d ρ m) (k : Fin d → ℤ) :
    (g + h).ofWeightedLp k = g.ofWeightedLp k + h.ofWeightedLp k := rfl

@[simp] theorem ofWeightedLp_neg_apply (g : DuchonRobertSpacetime d ρ m) (k : Fin d → ℤ) :
    (-g).ofWeightedLp k = -g.ofWeightedLp k := rfl

@[simp] theorem ofWeightedLp_sub_apply (g h : DuchonRobertSpacetime d ρ m) (k : Fin d → ℤ) :
    (g - h).ofWeightedLp k = g.ofWeightedLp k - h.ofWeightedLp k := rfl

@[simp] theorem ofWeightedLp_smul_apply (c : ℂ) (g : DuchonRobertSpacetime d ρ m) (k : Fin d → ℤ) :
    (c • g).ofWeightedLp k = c • g.ofWeightedLp k := rfl

variable (d ρ m) in
/-- Complex linear equivalence between `DuchonRobertSpacetime d ρ m` and `lp`. -/
@[expose] def linearEquiv :
    DuchonRobertSpacetime d ρ m ≃ₗ[ℂ] lp (fun _ : Fin d → ℤ ↦ (Ici (0 : ℝ) →ᵇ ℂ)) 1 :=
  { addEquiv d ρ m with map_smul' _ _ := rfl }

@[simp] theorem linearEquiv_apply (g : DuchonRobertSpacetime d ρ m) :
    linearEquiv d ρ m g = g.ofWeightedLp := rfl

@[simp] theorem linearEquiv_symm_apply (f : lp (fun _ : Fin d → ℤ ↦ (Ici (0 : ℝ) →ᵇ ℂ)) 1) :
    (linearEquiv d ρ m).symm f = toWeightedLp f := rfl

instance instNormedAddCommGroup : NormedAddCommGroup (DuchonRobertSpacetime d ρ m) :=
  NormedAddCommGroup.induced _ _
    (linearEquiv d ρ m : DuchonRobertSpacetime d ρ m ≃ₗ[ℂ] _) (linearEquiv d ρ m).injective

instance instNormedSpace : NormedSpace ℂ (DuchonRobertSpacetime d ρ m) :=
  NormedSpace.induced ℂ _ _ (linearEquiv d ρ m : DuchonRobertSpacetime d ρ m ≃ₗ[ℂ] _)

/-- Defining equation `‖g‖ = ‖g.ofWeightedLp‖`. -/
theorem norm_def (g : DuchonRobertSpacetime d ρ m) : ‖g‖ = ‖g.ofWeightedLp‖ := rfl

@[simp] theorem norm_ofWeightedLp (g : DuchonRobertSpacetime d ρ m) : ‖g.ofWeightedLp‖ = ‖g‖ := rfl

@[simp] theorem norm_toWeightedLp (f : lp (fun _ : Fin d → ℤ ↦ (Ici (0 : ℝ) →ᵇ ℂ)) 1) :
    ‖(toWeightedLp f : DuchonRobertSpacetime d ρ m)‖ = ‖f‖ := rfl

variable (d ρ m) in
/-- Complex linear isometric equivalence between `DuchonRobertSpacetime d ρ m` and `lp`. -/
@[expose] def linearIsometryEquiv :
    DuchonRobertSpacetime d ρ m ≃ₗᵢ[ℂ] lp (fun _ : Fin d → ℤ ↦ (Ici (0 : ℝ) →ᵇ ℂ)) 1 :=
  { linearEquiv d ρ m with norm_map' := norm_ofWeightedLp }

@[simp] theorem linearIsometryEquiv_apply (g : DuchonRobertSpacetime d ρ m) :
    linearIsometryEquiv d ρ m g = g.ofWeightedLp := rfl

@[simp] theorem linearIsometryEquiv_symm_apply (f : lp (fun _ : Fin d → ℤ ↦ (Ici (0 : ℝ) →ᵇ ℂ)) 1) :
    (linearIsometryEquiv d ρ m).symm f = toWeightedLp f := rfl

instance instCompleteSpace : CompleteSpace (DuchonRobertSpacetime d ρ m) :=
  (linearIsometryEquiv d ρ m).toIsometryEquiv.completeSpace_iff.2 inferInstance

instance instNontrivial : Nontrivial (DuchonRobertSpacetime d ρ m) := by
  refine ⟨⟨toWeightedLp (lp.single 1 0 (1 : Ici (0 : ℝ) →ᵇ ℂ)), 0, fun h ↦ one_ne_zero (α := ℂ) ?_⟩⟩
  have h0 := congrArg (fun g : DuchonRobertSpacetime d ρ m ↦ g.ofWeightedLp 0 ⟨0, le_rfl⟩) h
  simp at h0

/-- The unweighted $C_b([0, \infty), \mathbb{C})$ mode profile `g.coeff k` at wavenumber `k`. -/
@[expose] def coeff (g : DuchonRobertSpacetime d ρ m) (k : Fin d → ℤ) : Ici (0 : ℝ) →ᵇ ℂ :=
  (duchonRobertWeight d ρ m k)⁻¹ • g.ofWeightedLp k

/-- Defining equation for `DuchonRobertSpacetime.coeff`. -/
theorem coeff_def (g : DuchonRobertSpacetime d ρ m) (k : Fin d → ℤ) :
    g.coeff k = (duchonRobertWeight d ρ m k)⁻¹ • g.ofWeightedLp k := rfl

/-- Pointwise evaluation formula for `g.coeff k t`. -/
theorem coeff_apply (g : DuchonRobertSpacetime d ρ m) (k : Fin d → ℤ) (t : Ici (0 : ℝ)) :
    g.coeff k t = ((duchonRobertWeight d ρ m k : ℝ)⁻¹ : ℂ) * g.ofWeightedLp k t := by
  rw [coeff_def, FunLike.coe_smul, Pi.smul_apply, Complex.real_smul, Complex.ofReal_inv]

/-- Recover `g.ofWeightedLp k` from `g.coeff k`. -/
theorem ofWeightedLp_eq_weight_smul_coeff (g : DuchonRobertSpacetime d ρ m) (k : Fin d → ℤ) :
    g.ofWeightedLp k = duchonRobertWeight d ρ m k • g.coeff k := by
  rw [coeff_def, smul_smul, mul_inv_cancel₀ (duchonRobertWeight_ne_zero d ρ m k), one_smul]

/-- Recover `g.ofWeightedLp k t` from `g.coeff k t`. -/
theorem ofWeightedLp_apply_eq_coeff_mul (g : DuchonRobertSpacetime d ρ m) (k : Fin d → ℤ)
    (t : Ici (0 : ℝ)) :
    g.ofWeightedLp k t = g.coeff k t * (duchonRobertWeight d ρ m k : ℂ) := by
  rw [ofWeightedLp_eq_weight_smul_coeff]; simp [mul_comm]

/-- Extensionality by mode profiles `coeff`. -/
theorem ext_coeff {g h : DuchonRobertSpacetime d ρ m}
    (hgh : ∀ k : Fin d → ℤ, g.coeff k = h.coeff k) : g = h := by
  ext k t; rw [ofWeightedLp_apply_eq_coeff_mul, ofWeightedLp_apply_eq_coeff_mul, hgh k]

/-- Norm relation `‖g.ofWeightedLp k‖ = ‖g.coeff k‖ * duchonRobertWeight d ρ m k`. -/
theorem norm_ofWeightedLp_apply (g : DuchonRobertSpacetime d ρ m) (k : Fin d → ℤ) :
    ‖g.ofWeightedLp k‖ = ‖g.coeff k‖ * duchonRobertWeight d ρ m k := by
  rw [ofWeightedLp_eq_weight_smul_coeff, norm_smul, Real.norm_of_nonneg
    (duchonRobertWeight_nonneg d ρ m k), mul_comm]

/-- The norm of `g` is the unconditional sum of `‖g.coeff k‖ * duchonRobertWeight d ρ m k`. -/
theorem hasSum_norm (g : DuchonRobertSpacetime d ρ m) :
    HasSum (fun k : Fin d → ℤ ↦ ‖g.coeff k‖ * duchonRobertWeight d ρ m k) ‖g‖ := by
  simpa only [← norm_ofWeightedLp_apply, norm_def, ENNReal.toReal_one, Real.rpow_one] using
    lp.hasSum_norm zero_lt_one g.ofWeightedLp

/-- The space-time norm equals `∑' k, ‖g.coeff k‖ * duchonRobertWeight d ρ m k`. -/
theorem tsum_norm_mul_weight (g : DuchonRobertSpacetime d ρ m) :
    (∑' k : Fin d → ℤ, ‖g.coeff k‖ * duchonRobertWeight d ρ m k) = ‖g‖ := (hasSum_norm g).tsum_eq

/-- The weighted mode norms `k ↦ ‖g.coeff k‖ * duchonRobertWeight d ρ m k` are summable. -/
theorem summable_norm_mul_weight (g : DuchonRobertSpacetime d ρ m) :
    Summable fun k : Fin d → ℤ ↦ ‖g.coeff k‖ * duchonRobertWeight d ρ m k :=
  (hasSum_norm g).summable

/-- Every weighted mode norm `‖g.coeff k‖ * duchonRobertWeight d ρ m k` is at most `‖g‖`. -/
theorem norm_coeff_mul_weight_le (g : DuchonRobertSpacetime d ρ m) (k : Fin d → ℤ) :
    ‖g.coeff k‖ * duchonRobertWeight d ρ m k ≤ ‖g‖ := by
  rw [← norm_ofWeightedLp_apply]; exact lp.norm_apply_le_norm one_ne_zero g.ofWeightedLp k

private lemma memℓp_ofCoeff (c : (Fin d → ℤ) → (Ici (0 : ℝ) →ᵇ ℂ))
    (hc : Summable fun k : Fin d → ℤ ↦ ‖c k‖ * duchonRobertWeight d ρ m k) :
    Memℓp (fun k : Fin d → ℤ ↦ duchonRobertWeight d ρ m k • c k) 1 := by
  refine memℓp_gen ?_; simp only [ENNReal.toReal_one, Real.rpow_one]
  refine hc.congr fun k ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg (duchonRobertWeight_nonneg d ρ m k), mul_comm]

/-- Construct an element of `DuchonRobertSpacetime d ρ m` from a family `c` of bounded continuous
time profiles with summable weighted $\ell^1$ norm. -/
def ofCoeff (c : (Fin d → ℤ) → (Ici (0 : ℝ) →ᵇ ℂ))
    (hc : Summable fun k : Fin d → ℤ ↦ ‖c k‖ * duchonRobertWeight d ρ m k) :
    DuchonRobertSpacetime d ρ m :=
  toWeightedLp ⟨fun k ↦ duchonRobertWeight d ρ m k • c k, by exact memℓp_ofCoeff c hc⟩

@[simp, grind =] theorem coeff_ofCoeff (c : (Fin d → ℤ) → (Ici (0 : ℝ) →ᵇ ℂ))
    (hc : Summable fun k : Fin d → ℤ ↦ ‖c k‖ * duchonRobertWeight d ρ m k) (k : Fin d → ℤ) :
    (ofCoeff c hc).coeff k = c k := by
  change (duchonRobertWeight d ρ m k)⁻¹ • (duchonRobertWeight d ρ m k • c k) = c k
  rw [smul_smul, inv_mul_cancel₀ (duchonRobertWeight_ne_zero d ρ m k), one_smul]

@[simp] theorem coeff_zero (k : Fin d → ℤ) : (0 : DuchonRobertSpacetime d ρ m).coeff k = 0 := by
  simp [coeff_def]

@[simp] theorem coeff_add (g h : DuchonRobertSpacetime d ρ m) (k : Fin d → ℤ) :
    (g + h).coeff k = g.coeff k + h.coeff k := by simp [coeff_def, smul_add]

@[simp] theorem coeff_neg (g : DuchonRobertSpacetime d ρ m) (k : Fin d → ℤ) :
    (-g).coeff k = -g.coeff k := by simp [coeff_def, smul_neg]

@[simp] theorem coeff_sub (g h : DuchonRobertSpacetime d ρ m) (k : Fin d → ℤ) :
    (g - h).coeff k = g.coeff k - h.coeff k := by simp [coeff_def, smul_sub]

@[simp] theorem coeff_smul (c : ℂ) (g : DuchonRobertSpacetime d ρ m) (k : Fin d → ℤ) :
    (c • g).coeff k = c • g.coeff k := by
  ext t; simp only [coeff_apply, ofWeightedLp_smul_apply, smul_apply, smul_eq_mul]; ring

/-- The point-mass element supported at wavenumber `k` with time profile `a : Ici 0 →ᵇ ℂ`. -/
def single (k : Fin d → ℤ) (a : Ici (0 : ℝ) →ᵇ ℂ) : DuchonRobertSpacetime d ρ m :=
  toWeightedLp (lp.single 1 k (duchonRobertWeight d ρ m k • a))

@[simp] theorem coeff_single_self (k : Fin d → ℤ) (a : Ici (0 : ℝ) →ᵇ ℂ) :
    (single (d := d) (ρ := ρ) (m := m) k a).coeff k = a := by
  rw [coeff_def, single, ofWeightedLp_toWeightedLp, lp.single_apply_self, smul_smul,
    inv_mul_cancel₀ (duchonRobertWeight_ne_zero d ρ m k), one_smul]

theorem coeff_single_of_ne {k l : Fin d → ℤ} (a : Ici (0 : ℝ) →ᵇ ℂ) (hne : l ≠ k) :
    (single (d := d) (ρ := ρ) (m := m) k a).coeff l = 0 := by
  rw [coeff_def, single, ofWeightedLp_toWeightedLp, lp.single_apply_ne _ _ _ hne, smul_zero]

@[simp] theorem norm_single (k : Fin d → ℤ) (a : Ici (0 : ℝ) →ᵇ ℂ) :
    ‖single (d := d) (ρ := ρ) (m := m) k a‖ = ‖a‖ * duchonRobertWeight d ρ m k := by
  rw [single, norm_toWeightedLp, lp.norm_single zero_lt_one, norm_smul,
    Real.norm_of_nonneg (duchonRobertWeight_nonneg d ρ m k), mul_comm]

/-- Unconditional `HasSum` expansion in `DuchonRobertSpacetime d ρ m`. -/
theorem hasSum_single (g : DuchonRobertSpacetime d ρ m) :
    HasSum (fun k : Fin d → ℤ ↦ single (d := d) (ρ := ρ) (m := m) k (g.coeff k)) g := by
  have hsingle (k : Fin d → ℤ) :
      (linearIsometryEquiv d ρ m).symm (lp.single 1 k (g.ofWeightedLp k)) =
        single (d := d) (ρ := ρ) (m := m) k (g.coeff k) := by
    rw [linearIsometryEquiv_symm_apply, single, ofWeightedLp_eq_weight_smul_coeff]
  simpa only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    linearIsometryEquiv_symm_apply, toWeightedLp_ofWeightedLp, hsingle] using
    (lp.hasSum_single (p := 1) ENNReal.one_ne_top g.ofWeightedLp).mapL
      (linearIsometryEquiv d ρ m).symm.toContinuousLinearEquiv.toContinuousLinearMap

end BanachSpace

section SpaceHelpers

variable {d : ℕ} {ρ : ℝ} {m : ℕ}

private lemma complex_duchonRobertWeight_ne_zero (d : ℕ) (ρ : ℝ) (m : ℕ) (k : Fin d → ℤ) :
    (duchonRobertWeight d ρ m k : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (duchonRobertWeight_ne_zero d ρ m k)

private lemma space_ofWeightedConv_eq_coeff_mul (f : DuchonRobertSpace d ρ m) (k : Fin d → ℤ) :
    f.ofWeightedConv k = f.coeff k * (duchonRobertWeight d ρ m k : ℂ) := by
  rw [WeightedAddLpOneAlgebra.coeff_def,
    div_mul_cancel₀ _ (complex_duchonRobertWeight_ne_zero d ρ m k)]

private lemma space_ext_coeff {f₁ f₂ : DuchonRobertSpace d ρ m}
    (h : ∀ k : Fin d → ℤ, f₁.coeff k = f₂.coeff k) : f₁ = f₂ := by
  ext k; rw [space_ofWeightedConv_eq_coeff_mul, space_ofWeightedConv_eq_coeff_mul, h k]

private lemma space_norm_ofWeightedConv_apply (f : DuchonRobertSpace d ρ m) (k : Fin d → ℤ) :
    ‖f.ofWeightedConv k‖ = ‖f.coeff k‖ * duchonRobertWeight d ρ m k := by
  rw [space_ofWeightedConv_eq_coeff_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (duchonRobertWeight_nonneg d ρ m k)]

private lemma space_summable_norm_mul_weight (f : DuchonRobertSpace d ρ m) :
    Summable fun k : Fin d → ℤ ↦ ‖f.coeff k‖ * duchonRobertWeight d ρ m k :=
  (WeightedAddLpOneAlgebra.summable_norm_ofWeightedConv f).congr fun k ↦
    space_norm_ofWeightedConv_apply f k

private lemma space_tsum_norm_mul_weight (f : DuchonRobertSpace d ρ m) :
    (∑' k : Fin d → ℤ, ‖f.coeff k‖ * duchonRobertWeight d ρ m k) = ‖f‖ := by
  simpa only [space_norm_ofWeightedConv_apply] using
    WeightedAddLpOneAlgebra.tsum_norm_ofWeightedConv f

private lemma space_coeff_single_self (k : Fin d → ℤ) (c : ℂ) :
    (WeightedAddLpOneAlgebra.single (ω := duchonRobertWeight d ρ m) k c).coeff k = c := by
  rw [WeightedAddLpOneAlgebra.coeff_def, WeightedAddLpOneAlgebra.ofWeightedConv_single_self,
    mul_div_cancel_right₀ _ (complex_duchonRobertWeight_ne_zero d ρ m k)]

private lemma space_norm_single (k : Fin d → ℤ) (c : ℂ) :
    ‖(WeightedAddLpOneAlgebra.single (ω := duchonRobertWeight d ρ m) k c)‖ =
      ‖c‖ * duchonRobertWeight d ρ m k := by
  classical
  rw [← WeightedAddLpOneAlgebra.norm_ofWeightedConv, WeightedAddLpOneAlgebra.ofWeightedConv_single,
    lp.norm_single zero_lt_one, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (duchonRobertWeight_nonneg d ρ m k)]

private lemma space_hasSum_single (f : DuchonRobertSpace d ρ m) :
    HasSum (fun k : Fin d → ℤ ↦
      WeightedAddLpOneAlgebra.single (ω := duchonRobertWeight d ρ m) k (f.coeff k)) f := by
  classical
  have hsingle (k : Fin d → ℤ) :
      (WeightedAddLpOneAlgebra.linearIsometryEquiv (Fin d → ℤ)
          (duchonRobertWeight d ρ m)).symm (lp.single 1 k (f.ofWeightedConv k)) =
        WeightedAddLpOneAlgebra.single (ω := duchonRobertWeight d ρ m) k (f.coeff k) := by
    rw [WeightedAddLpOneAlgebra.linearIsometryEquiv_symm_apply,
      WeightedAddLpOneAlgebra.single_def, space_ofWeightedConv_eq_coeff_mul]
  simpa only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    WeightedAddLpOneAlgebra.linearIsometryEquiv_symm_apply,
    WeightedAddLpOneAlgebra.toWeightedConv_ofWeightedConv, hsingle] using
    (lp.hasSum_single (p := 1) ENNReal.one_ne_top f.ofWeightedConv).mapL
      (WeightedAddLpOneAlgebra.linearIsometryEquiv (Fin d → ℤ)
        (duchonRobertWeight d ρ m)).symm.toContinuousLinearEquiv.toContinuousLinearMap

private def spaceSingleCLM (k : Fin d → ℤ) : ℂ →L[ℂ] DuchonRobertSpace d ρ m :=
  LinearMap.mkContinuous
    { toFun := WeightedAddLpOneAlgebra.single k
      map_add' := WeightedAddLpOneAlgebra.single_add k
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply, smul_eq_mul, WeightedAddLpOneAlgebra.single_smul] }
    (duchonRobertWeight d ρ m k) fun c ↦ by
      change ‖WeightedAddLpOneAlgebra.single (ω := duchonRobertWeight d ρ m) k c‖ ≤ _
      rw [space_norm_single, mul_comm]

private lemma spaceSingleCLM_apply (k : Fin d → ℤ) (c : ℂ) :
    spaceSingleCLM (d := d) (ρ := ρ) (m := m) k c = WeightedAddLpOneAlgebra.single k c := rfl

end SpaceHelpers

/-! ### Time slices, mode projections, inclusions, and elementary profiles -/

section SlicesAndOperators

variable {d : ℕ} {ρ : ℝ} {m : ℕ}

private lemma memℓp_slice (g : DuchonRobertSpacetime d ρ m) (t : Ici (0 : ℝ)) :
    Memℓp (fun k : Fin d → ℤ ↦ g.ofWeightedLp k t) 1 := by
  refine memℓp_gen ?_; simp only [ENNReal.toReal_one, Real.rpow_one]
  have hg_sum : Summable fun k : Fin d → ℤ ↦ ‖g.ofWeightedLp k‖ := by
    simpa only [ENNReal.toReal_one, Real.rpow_one] using
      (lp.hasSum_norm zero_lt_one g.ofWeightedLp).summable
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ (g.ofWeightedLp k).norm_coe_le_norm t) hg_sum

/-- Time-slice evaluation `g.slice t ∈ DuchonRobertSpace d ρ m` at `t : Ici (0 : ℝ)`. -/
def slice (g : DuchonRobertSpacetime d ρ m) (t : Ici (0 : ℝ)) : DuchonRobertSpace d ρ m :=
  WeightedAddLpOneAlgebra.toWeightedConv ⟨fun k ↦ g.ofWeightedLp k t, by exact memℓp_slice g t⟩

@[simp, grind =] theorem coeff_slice (g : DuchonRobertSpacetime d ρ m) (t : Ici (0 : ℝ))
    (k : Fin d → ℤ) : (g.slice t).coeff k = g.coeff k t := by
  rw [WeightedAddLpOneAlgebra.coeff_def, slice,
    WeightedAddLpOneAlgebra.ofWeightedConv_toWeightedConv]
  change g.ofWeightedLp k t / (duchonRobertWeight d ρ m k : ℂ) = _
  rw [coeff_apply, div_eq_inv_mul]

@[simp, grind =] theorem slice_zero (t : Ici (0 : ℝ)) :
    (0 : DuchonRobertSpacetime d ρ m).slice t = 0 := by apply space_ext_coeff; intro k; simp

@[simp, grind =] theorem slice_add (g h : DuchonRobertSpacetime d ρ m) (t : Ici (0 : ℝ)) :
    (g + h).slice t = g.slice t + h.slice t := by apply space_ext_coeff; intro k; simp

@[simp, grind =] theorem slice_neg (g : DuchonRobertSpacetime d ρ m) (t : Ici (0 : ℝ)) :
    (-g).slice t = -(g.slice t) := by apply space_ext_coeff; intro k; simp

@[simp, grind =] theorem slice_sub (g h : DuchonRobertSpacetime d ρ m) (t : Ici (0 : ℝ)) :
    (g - h).slice t = g.slice t - h.slice t := by apply space_ext_coeff; intro k; simp

@[simp, grind =] theorem slice_smul (c : ℂ) (g : DuchonRobertSpacetime d ρ m) (t : Ici (0 : ℝ)) :
    (c • g).slice t = c • g.slice t := by apply space_ext_coeff; intro k; simp

@[simp, grind =] theorem slice_single (k : Fin d → ℤ) (a : Ici (0 : ℝ) →ᵇ ℂ) (t : Ici (0 : ℝ)) :
    (single (d := d) (ρ := ρ) (m := m) k a).slice t = WeightedAddLpOneAlgebra.single k (a t) := by
  apply space_ext_coeff; intro l; by_cases hlk : l = k
  · subst hlk; simp [space_coeff_single_self]
  · simp [coeff_single_of_ne a hlk, WeightedAddLpOneAlgebra.coeff_single_of_ne _ hlk]

/-- Injectivity of time slices: `g = h` iff `g.slice t = h.slice t` for all `t : Ici (0 : ℝ)`. -/
theorem ext_slice {g h : DuchonRobertSpacetime d ρ m}
    (ht : ∀ t : Ici (0 : ℝ), g.slice t = h.slice t) : g = h := by
  refine ext_coeff fun k ↦ ?_; ext t
  simpa only [coeff_slice] using congrArg (fun f : DuchonRobertSpace d ρ m ↦ f.coeff k) (ht t)

/-- Time-slice norm bound `‖g.slice t‖ ≤ ‖g‖` for all `t : Ici (0 : ℝ)`. -/
theorem norm_slice_le (g : DuchonRobertSpacetime d ρ m) (t : Ici (0 : ℝ)) : ‖g.slice t‖ ≤ ‖g‖ := by
  have hg_has : HasSum (fun k : Fin d → ℤ ↦ ‖g.ofWeightedLp k‖) ‖g‖ := by
    simpa only [norm_def, ENNReal.toReal_one, Real.rpow_one] using
      lp.hasSum_norm zero_lt_one g.ofWeightedLp
  exact hasSum_le (fun k ↦ (g.ofWeightedLp k).norm_coe_le_norm t)
    (WeightedAddLpOneAlgebra.hasSum_norm_ofWeightedConv (g.slice t)) hg_has

/-- Continuous linear time-slice operator at `t : Ici (0 : ℝ)`. -/
@[expose]
def sliceCLM (t : Ici (0 : ℝ)) : DuchonRobertSpacetime d ρ m →L[ℂ] DuchonRobertSpace d ρ m :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ g.slice t
      map_add' := fun g h ↦ slice_add g h t
      map_smul' := fun c g ↦ slice_smul c g t }
    1 fun g ↦ by dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [one_mul]; exact norm_slice_le g t

@[simp] theorem sliceCLM_apply (t : Ici (0 : ℝ)) (g : DuchonRobertSpacetime d ρ m) :
    sliceCLM (d := d) (ρ := ρ) (m := m) t g = g.slice t := rfl

/-- Continuity of the trajectory `t ↦ g.slice t` from `Ici (0 : ℝ)` into
`DuchonRobertSpace d ρ m`. -/
theorem continuous_slice (g : DuchonRobertSpacetime d ρ m) :
    Continuous (fun t : Ici (0 : ℝ) ↦ g.slice t) := by
  have heq : (fun t : Ici (0 : ℝ) ↦ g.slice t) =
      fun t ↦ ∑' k : Fin d → ℤ, spaceSingleCLM k (g.coeff k t) := by
    funext t
    simp_rw [spaceSingleCLM_apply]
    have hs := space_hasSum_single (g.slice t)
    simp_rw [coeff_slice] at hs
    exact hs.tsum_eq.symm
  rw [heq]
  refine continuous_tsum (fun k ↦ (spaceSingleCLM k).continuous.comp (g.coeff k).continuous)
    g.summable_norm_mul_weight fun k t ↦ ?_
  rw [spaceSingleCLM_apply, space_norm_single]
  exact mul_le_mul_of_nonneg_right ((g.coeff k).norm_coe_le_norm t)
    (duchonRobertWeight_nonneg d ρ m k)

/-- Spectral mode projection onto `S : Set (Fin d → ℤ)` on `DuchonRobertSpacetime d ρ m`. -/
def modeProj (S : Set (Fin d → ℤ)) :
    DuchonRobertSpacetime d ρ m →L[ℂ] DuchonRobertSpacetime d ρ m :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ofCoeff (S.indicator g.coeff) (by
        refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _)
          (duchonRobertWeight_nonneg d ρ m _)) (fun k ↦ ?_) g.summable_norm_mul_weight
        by_cases hk : k ∈ S <;> simp [hk, mul_nonneg (norm_nonneg _)
          (duchonRobertWeight_nonneg d ρ m k)])
      map_add' := fun g h ↦ by apply ext_coeff; intro k; by_cases hk : k ∈ S <;> simp [hk]
      map_smul' := fun c g ↦ by apply ext_coeff; intro k; by_cases hk : k ∈ S <;> simp [hk] }
    1 fun g ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, ← g.tsum_norm_mul_weight, ← tsum_norm_mul_weight]
      refine (ofCoeff _ _).summable_norm_mul_weight.tsum_le_tsum (fun k ↦ ?_)
        g.summable_norm_mul_weight
      rw [coeff_ofCoeff]
      by_cases hk : k ∈ S <;> simp [hk, mul_nonneg (norm_nonneg _)
        (duchonRobertWeight_nonneg d ρ m k)]

@[simp, grind =] theorem coeff_modeProj (S : Set (Fin d → ℤ)) (g : DuchonRobertSpacetime d ρ m)
    (k : Fin d → ℤ) : (modeProj S g).coeff k = S.indicator g.coeff k := by simp [modeProj]

/-- Pointwise evaluation formula for `(modeProj S g).coeff k t`. -/
theorem coeff_modeProj_apply (S : Set (Fin d → ℤ))
    (g : DuchonRobertSpacetime d ρ m) (k : Fin d → ℤ) (t : Ici (0 : ℝ)) :
    (modeProj S g).coeff k t = S.indicator (fun l ↦ g.coeff l t) k := by
  rw [coeff_modeProj]; by_cases hk : k ∈ S <;> simp [hk]

@[simp, grind =] theorem slice_modeProj (S : Set (Fin d → ℤ)) (g : DuchonRobertSpacetime d ρ m)
    (t : Ici (0 : ℝ)) : (modeProj S g).slice t = duchonRobertModeProj S (g.slice t) := by
  apply space_ext_coeff; intro k; simp; by_cases hk : k ∈ S <;> simp [hk]

/-- `modeProj S` is norm-contractive on `DuchonRobertSpacetime d ρ m`. -/
theorem norm_modeProj_le (S : Set (Fin d → ℤ)) (g : DuchonRobertSpacetime d ρ m) :
    ‖modeProj S g‖ ≤ ‖g‖ := by
  rw [← tsum_norm_mul_weight, ← g.tsum_norm_mul_weight]
  refine (modeProj S g).summable_norm_mul_weight.tsum_le_tsum (fun k ↦ ?_)
    g.summable_norm_mul_weight
  rw [coeff_modeProj]
  by_cases hk : k ∈ S <;> simp [hk, mul_nonneg (norm_nonneg _) (duchonRobertWeight_nonneg d ρ m k)]

/-- Operator norm bound `‖modeProj S‖ ≤ 1`. -/
theorem opNorm_modeProj_le (S : Set (Fin d → ℤ)) :
    ‖modeProj (d := d) (ρ := ρ) (m := m) S‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g ↦ by
    simpa only [one_mul] using norm_modeProj_le S g

@[simp] theorem modeProj_idem (S : Set (Fin d → ℤ)) (g : DuchonRobertSpacetime d ρ m) :
    modeProj S (modeProj S g) = modeProj S g := by
  apply ext_coeff; intro k; by_cases hk : k ∈ S <;> simp [hk]

theorem modeProj_comp (S₁ S₂ : Set (Fin d → ℤ)) (g : DuchonRobertSpacetime d ρ m) :
    modeProj S₁ (modeProj S₂ g) = modeProj (S₁ ∩ S₂) g := by
  apply ext_coeff; intro k; by_cases h1 : k ∈ S₁ <;> by_cases h2 : k ∈ S₂ <;> simp [h1, h2]

theorem modeProj_add_compl (S : Set (Fin d → ℤ)) (g : DuchonRobertSpacetime d ρ m) :
    modeProj S g + modeProj Sᶜ g = g := by
  apply ext_coeff; intro k; by_cases hk : k ∈ S <;> simp [hk]

theorem norm_eq_norm_modeProj_add_compl (S : Set (Fin d → ℤ)) (g : DuchonRobertSpacetime d ρ m) :
    ‖g‖ = ‖modeProj S g‖ + ‖modeProj Sᶜ g‖ := by
  rw [← g.tsum_norm_mul_weight, ← (modeProj S g).tsum_norm_mul_weight,
    ← (modeProj Sᶜ g).tsum_norm_mul_weight,
    ← (modeProj S g).summable_norm_mul_weight.tsum_add (modeProj Sᶜ g).summable_norm_mul_weight]
  refine tsum_congr fun k ↦ ?_; by_cases hk : k ∈ S <;> simp [hk]

private lemma summable_inclusion {ρ₁ ρ₂ : ℝ} {m₁ m₂ : ℕ} (hρ : ρ₁ ≤ ρ₂) (hm : m₁ ≤ m₂)
    (g : DuchonRobertSpacetime d ρ₂ m₂) :
    Summable fun k : Fin d → ℤ ↦ ‖g.coeff k‖ * duchonRobertWeight d ρ₁ m₁ k :=
  Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _)
      (duchonRobertWeight_nonneg d ρ₁ m₁ _))
    (fun k ↦ mul_le_mul_of_nonneg_left (duchonRobertWeight_mono hρ hm k) (norm_nonneg _))
    g.summable_norm_mul_weight

/-- Contractive inclusion `DuchonRobertSpacetime d ρ₂ m₂ →L[ℂ] DuchonRobertSpacetime d ρ₁ m₁`
for `ρ₁ ≤ ρ₂` and `m₁ ≤ m₂`. -/
def inclusion {ρ₁ ρ₂ : ℝ} {m₁ m₂ : ℕ} (hρ : ρ₁ ≤ ρ₂) (hm : m₁ ≤ m₂) :
    DuchonRobertSpacetime d ρ₂ m₂ →L[ℂ] DuchonRobertSpacetime d ρ₁ m₁ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ofCoeff g.coeff (by exact summable_inclusion hρ hm g)
      map_add' := fun g h ↦ by apply ext_coeff; intro k; simp
      map_smul' := fun c g ↦ by apply ext_coeff; intro k; simp }
    1 fun g ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, ← tsum_norm_mul_weight, ← g.tsum_norm_mul_weight]
      refine (ofCoeff _ _).summable_norm_mul_weight.tsum_le_tsum (fun k ↦ ?_)
        g.summable_norm_mul_weight
      rw [coeff_ofCoeff]
      exact mul_le_mul_of_nonneg_left (duchonRobertWeight_mono hρ hm k) (norm_nonneg _)

@[simp, grind =] theorem coeff_inclusion {ρ₁ ρ₂ : ℝ} {m₁ m₂ : ℕ} (hρ : ρ₁ ≤ ρ₂) (hm : m₁ ≤ m₂)
    (g : DuchonRobertSpacetime d ρ₂ m₂) (k : Fin d → ℤ) :
    (inclusion hρ hm g).coeff k = g.coeff k := by simp [inclusion]

@[simp, grind =] theorem slice_inclusion {ρ₁ ρ₂ : ℝ} {m₁ m₂ : ℕ} (hρ : ρ₁ ≤ ρ₂) (hm : m₁ ≤ m₂)
    (g : DuchonRobertSpacetime d ρ₂ m₂) (t : Ici (0 : ℝ)) :
    (inclusion hρ hm g).slice t = duchonRobertInclusion hρ hm (g.slice t) := by
  apply space_ext_coeff; intro k; simp

/-- `inclusion hρ hm` is norm-contractive. -/
theorem norm_inclusion_le {ρ₁ ρ₂ : ℝ} {m₁ m₂ : ℕ} (hρ : ρ₁ ≤ ρ₂) (hm : m₁ ≤ m₂)
    (g : DuchonRobertSpacetime d ρ₂ m₂) : ‖inclusion hρ hm g‖ ≤ ‖g‖ := by
  rw [← tsum_norm_mul_weight, ← g.tsum_norm_mul_weight]
  refine (inclusion hρ hm g).summable_norm_mul_weight.tsum_le_tsum (fun k ↦ ?_)
    g.summable_norm_mul_weight
  rw [coeff_inclusion]
  exact mul_le_mul_of_nonneg_left (duchonRobertWeight_mono hρ hm k) (norm_nonneg _)

/-- Operator norm bound `‖inclusion hρ hm‖ ≤ 1`. -/
theorem opNorm_inclusion_le {ρ₁ ρ₂ : ℝ} {m₁ m₂ : ℕ} (hρ : ρ₁ ≤ ρ₂) (hm : m₁ ≤ m₂) :
    ‖inclusion (d := d) hρ hm‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g ↦ by
    simpa only [one_mul] using norm_inclusion_le hρ hm g

theorem inclusion_modeProj {ρ₁ ρ₂ : ℝ} {m₁ m₂ : ℕ} (hρ : ρ₁ ≤ ρ₂) (hm : m₁ ≤ m₂)
    (S : Set (Fin d → ℤ)) (g : DuchonRobertSpacetime d ρ₂ m₂) :
    inclusion hρ hm (modeProj S g) = modeProj S (inclusion hρ hm g) := by
  apply ext_coeff; intro k; by_cases hk : k ∈ S <;> simp [hk]

/-- Elementary time-modulated spatial profile `(a ⊗ f)_k(t) = a(t) f_k`. -/
def ofProd (a : Ici (0 : ℝ) →ᵇ ℂ) (f : DuchonRobertSpace d ρ m) :
    DuchonRobertSpacetime d ρ m :=
  ofCoeff (fun k ↦ f.coeff k • a) <| by
    refine ((space_summable_norm_mul_weight f).mul_left ‖a‖).congr fun k ↦ ?_
    rw [norm_smul]; ring

@[simp, grind =] theorem coeff_ofProd (a : Ici (0 : ℝ) →ᵇ ℂ) (f : DuchonRobertSpace d ρ m)
    (k : Fin d → ℤ) : (ofProd a f).coeff k = f.coeff k • a := by simp [ofProd]

@[simp, grind =] theorem slice_ofProd (a : Ici (0 : ℝ) →ᵇ ℂ) (f : DuchonRobertSpace d ρ m)
    (t : Ici (0 : ℝ)) : (ofProd a f).slice t = a t • f := by
  apply space_ext_coeff; intro k; simp [mul_comm]

@[simp] theorem norm_ofProd (a : Ici (0 : ℝ) →ᵇ ℂ) (f : DuchonRobertSpace d ρ m) :
    ‖ofProd a f‖ = ‖a‖ * ‖f‖ := by
  rw [← tsum_norm_mul_weight, ← space_tsum_norm_mul_weight f, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_; rw [coeff_ofProd, norm_smul]; ring

/-- Linear isometry embedding
`constTime : DuchonRobertSpace d ρ m →ₗᵢ[ℂ] DuchonRobertSpacetime d ρ m`
sending a stationary profile `f` to `t ↦ f`. -/
@[expose] def constTime : DuchonRobertSpace d ρ m →ₗᵢ[ℂ] DuchonRobertSpacetime d ρ m where
  toFun f := ofProd 1 f
  map_add' f g := by apply ext_coeff; intro k; simp [add_smul]
  map_smul' c f := by apply ext_coeff; intro k; simp [smul_smul]
  norm_map' f := by simp [norm_ofProd]

theorem constTime_eq_ofProd (f : DuchonRobertSpace d ρ m) : constTime f = ofProd 1 f := rfl

@[simp, grind =] theorem coeff_constTime (f : DuchonRobertSpace d ρ m) (k : Fin d → ℤ) :
    (constTime f).coeff k = BoundedContinuousFunction.const (Ici (0 : ℝ)) (f.coeff k) := by
  ext t; simp [constTime, smul_eq_mul]

@[simp, grind =] theorem slice_constTime (f : DuchonRobertSpace d ρ m) (t : Ici (0 : ℝ)) :
    (constTime f).slice t = f := by simp [constTime]

/-- `constTime` is isometric: `‖constTime f‖ = ‖f‖`. -/
theorem norm_constTime (f : DuchonRobertSpace d ρ m) : ‖constTime f‖ = ‖f‖ :=
  constTime.norm_map f

/-- Unit element `1 = constTime 1` in `DuchonRobertSpacetime d ρ m`. -/
instance instOne : One (DuchonRobertSpacetime d ρ m) where one := constTime 1

theorem one_def : (1 : DuchonRobertSpacetime d ρ m) = constTime 1 := rfl

@[simp, grind =] theorem slice_one (t : Ici (0 : ℝ)) :
    (1 : DuchonRobertSpacetime d ρ m).slice t = 1 := by simp [one_def]

/-- `constTime` maps `1` to `1`. -/
theorem constTime_one : constTime (1 : DuchonRobertSpace d ρ m) = 1 := rfl

end SlicesAndOperators

/-! ### Space-time discrete convolution Banach algebra -/

section BanachAlgebra

variable {d : ℕ} {ρ : ℝ} [Fact (0 ≤ ρ)] {m : ℕ}

private lemma summable_norm_coeff_spacetime (g : DuchonRobertSpacetime d ρ m) :
    Summable fun k : Fin d → ℤ ↦ ‖g.coeff k‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ le_mul_of_one_le_right (norm_nonneg _)
      (one_le_duchonRobertWeight (Fact.out : 0 ≤ ρ) m k))
    g.summable_norm_mul_weight

private lemma summable_norm_coeff_mul_sub (g h : DuchonRobertSpacetime d ρ m) (k : Fin d → ℤ) :
    Summable fun l : Fin d → ℤ ↦ ‖g.coeff l‖ * ‖h.coeff (k - l)‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun l ↦ mul_le_mul_of_nonneg_left (le_trans (le_mul_of_one_le_right (norm_nonneg _)
      (one_le_duchonRobertWeight (Fact.out : 0 ≤ ρ) m (k - l)))
      (h.norm_coeff_mul_weight_le (k - l))) (norm_nonneg _))
    ((summable_norm_coeff_spacetime g).mul_right ‖h‖)

omit [Fact (0 ≤ ρ)] in
private lemma hasSum_tsum_norm_ofWeightedLp_mul_sub (g h : DuchonRobertSpacetime d ρ m) :
    HasSum (fun k : Fin d → ℤ ↦ ∑' l : Fin d → ℤ, ‖g.ofWeightedLp l‖ * ‖h.ofWeightedLp (k - l)‖)
      (‖g‖ * ‖h‖) := by
  have hg_lp : HasSum (fun l : Fin d → ℤ ↦ ‖g.ofWeightedLp l‖) ‖g‖ := by
    simpa only [norm_def, ENNReal.toReal_one, Real.rpow_one] using
      lp.hasSum_norm zero_lt_one g.ofWeightedLp
  have hh_lp : HasSum (fun l : Fin d → ℤ ↦ ‖h.ofWeightedLp l‖) ‖h‖ := by
    simpa only [norm_def, ENNReal.toReal_one, Real.rpow_one] using
      lp.hasSum_norm zero_lt_one h.ofWeightedLp
  have hg : Summable fun l : Fin d → ℤ ↦ ‖‖g.ofWeightedLp l‖‖ := by
    simpa only [norm_norm] using hg_lp.summable
  have hh : Summable fun l : Fin d → ℤ ↦ ‖‖h.ofWeightedLp l‖‖ := by
    simpa only [norm_norm] using hh_lp.summable
  simpa only [norm_norm, hg_lp.tsum_eq, hh_lp.tsum_eq] using
    DiscreteConvolution.hasSum_tsum_mul_sub hg hh

omit [Fact (0 ≤ ρ)] in
private lemma summable_weighted_norm_mul_sub (g h : DuchonRobertSpacetime d ρ m) (k : Fin d → ℤ) :
    Summable fun l : Fin d → ℤ ↦ ‖g.ofWeightedLp l‖ * ‖h.ofWeightedLp (k - l)‖ := by
  have hg_sum : Summable fun l : Fin d → ℤ ↦ ‖g.ofWeightedLp l‖ := by
    simpa only [ENNReal.toReal_one, Real.rpow_one] using
      (lp.hasSum_norm zero_lt_one g.ofWeightedLp).summable
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun l ↦ mul_le_mul_of_nonneg_left
      (lp.norm_apply_le_norm one_ne_zero h.ofWeightedLp (k - l)) (norm_nonneg _))
    (hg_sum.mul_right ‖h‖)

private lemma continuous_convCoeff (g h : DuchonRobertSpacetime d ρ m) (k : Fin d → ℤ) :
    Continuous (fun t : Ici (0 : ℝ) ↦ ∑' l : Fin d → ℤ, g.coeff l t * h.coeff (k - l) t) :=
  continuous_tsum (fun l ↦ (g.coeff l).continuous.mul (h.coeff (k - l)).continuous)
    (summable_norm_coeff_mul_sub g h k) fun l t ↦ by
      rw [norm_mul]
      exact mul_le_mul ((g.coeff l).norm_coe_le_norm t) ((h.coeff (k - l)).norm_coe_le_norm t)
        (norm_nonneg _) (norm_nonneg _)

private lemma norm_convCoeff_le (g h : DuchonRobertSpacetime d ρ m) (k : Fin d → ℤ)
    (t : Ici (0 : ℝ)) :
    ‖∑' l : Fin d → ℤ, g.coeff l t * h.coeff (k - l) t‖ ≤
      ∑' l : Fin d → ℤ, ‖g.coeff l‖ * ‖h.coeff (k - l)‖ := by
  have hle (l : Fin d → ℤ) :
      ‖g.coeff l t * h.coeff (k - l) t‖ ≤ ‖g.coeff l‖ * ‖h.coeff (k - l)‖ := by
    rw [norm_mul]
    exact mul_le_mul ((g.coeff l).norm_coe_le_norm t) ((h.coeff (k - l)).norm_coe_le_norm t)
      (norm_nonneg _) (norm_nonneg _)
  have hs : Summable fun l : Fin d → ℤ ↦ ‖g.coeff l t * h.coeff (k - l) t‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle (summable_norm_coeff_mul_sub g h k)
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hle (summable_norm_coeff_mul_sub g h k))

private def convCoeff (g h : DuchonRobertSpacetime d ρ m) (k : Fin d → ℤ) :
    Ici (0 : ℝ) →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t : Ici (0 : ℝ) ↦ ∑' l : Fin d → ℤ, g.coeff l t * h.coeff (k - l) t)
    (continuous_convCoeff g h k) (∑' l : Fin d → ℤ, ‖g.coeff l‖ * ‖h.coeff (k - l)‖)
    (norm_convCoeff_le g h k)

private lemma norm_convCoeff_mul_weight_le (g h : DuchonRobertSpacetime d ρ m) (k : Fin d → ℤ) :
    ‖convCoeff g h k‖ * duchonRobertWeight d ρ m k ≤
      ∑' l : Fin d → ℤ, ‖g.ofWeightedLp l‖ * ‖h.ofWeightedLp (k - l)‖ := by
  have hω := isSubmultiplicativeWeight_duchonRobertWeight (d := d) (Fact.out : 0 ≤ ρ) m
  have h1 : ‖convCoeff g h k‖ ≤ ∑' l : Fin d → ℤ, ‖g.coeff l‖ * ‖h.coeff (k - l)‖ :=
    BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
      (tsum_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) _
  refine (mul_le_mul_of_nonneg_right h1 (duchonRobertWeight_nonneg d ρ m k)).trans ?_
  rw [← tsum_mul_right]
  refine ((summable_norm_coeff_mul_sub g h k).mul_right (duchonRobertWeight d ρ m k)).tsum_le_tsum
    (fun l ↦ ?_) (summable_weighted_norm_mul_sub g h k)
  have hsub : duchonRobertWeight d ρ m k ≤
      duchonRobertWeight d ρ m l * duchonRobertWeight d ρ m (k - l) := by
    simpa only [add_sub_cancel] using hω.submul l (k - l)
  calc ‖g.coeff l‖ * ‖h.coeff (k - l)‖ * duchonRobertWeight d ρ m k
      ≤ ‖g.coeff l‖ * ‖h.coeff (k - l)‖ *
          (duchonRobertWeight d ρ m l * duchonRobertWeight d ρ m (k - l)) :=
        mul_le_mul_of_nonneg_left hsub (by positivity)
    _ = ‖g.ofWeightedLp l‖ * ‖h.ofWeightedLp (k - l)‖ := by
        rw [norm_ofWeightedLp_apply g l, norm_ofWeightedLp_apply h (k - l)]; ring

private lemma summable_convCoeff (g h : DuchonRobertSpacetime d ρ m) :
    Summable fun k : Fin d → ℤ ↦ ‖convCoeff g h k‖ * duchonRobertWeight d ρ m k :=
  Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (duchonRobertWeight_nonneg d ρ m _))
    (norm_convCoeff_mul_weight_le g h) (hasSum_tsum_norm_ofWeightedLp_mul_sub g h).summable

/-- Pointwise-in-time spatial discrete convolution multiplication on `DuchonRobertSpacetime d ρ m`
when `[Fact (0 ≤ ρ)]`. -/
instance instMul : Mul (DuchonRobertSpacetime d ρ m) where
  mul g h := ofCoeff (fun k ↦ BoundedContinuousFunction.ofNormedAddCommGroup
      (fun t : Ici (0 : ℝ) ↦ ∑' l : Fin d → ℤ, g.coeff l t * h.coeff (k - l) t)
      (by exact continuous_convCoeff g h k)
      (∑' l : Fin d → ℤ, ‖g.coeff l‖ * ‖h.coeff (k - l)‖)
      (by exact norm_convCoeff_le g h k))
    (by exact summable_convCoeff g h)

@[simp, grind =] theorem coeff_mul_apply_eval (g h : DuchonRobertSpacetime d ρ m) (k : Fin d → ℤ)
    (t : Ici (0 : ℝ)) :
    (g * h).coeff k t = ∑' l : Fin d → ℤ, g.coeff l t * h.coeff (k - l) t := by
  change (ofCoeff (convCoeff g h) (summable_convCoeff g h)).coeff k t = _
  rw [coeff_ofCoeff]; rfl

@[simp, grind =] theorem slice_mul (g h : DuchonRobertSpacetime d ρ m) (t : Ici (0 : ℝ)) :
    (g * h).slice t = g.slice t * h.slice t := by
  apply space_ext_coeff; intro k
  rw [coeff_slice, WeightedAddLpOneAlgebra.coeff_mul_apply, coeff_mul_apply_eval]
  simp_rw [coeff_slice]

/-- Norm submultiplicativity `‖g * h‖ ≤ ‖g‖ * ‖h‖` in `DuchonRobertSpacetime d ρ m`. -/
theorem norm_mul_le (g h : DuchonRobertSpacetime d ρ m) : ‖g * h‖ ≤ ‖g‖ * ‖h‖ :=
  hasSum_le (fun k ↦ by
      change ‖(ofCoeff (convCoeff g h) (summable_convCoeff g h)).coeff k‖ *
        duchonRobertWeight d ρ m k ≤ _
      rw [coeff_ofCoeff]; exact norm_convCoeff_mul_weight_le g h k)
    (g * h).hasSum_norm (hasSum_tsum_norm_ofWeightedLp_mul_sub g h)

instance instNormOneClass : NormOneClass (DuchonRobertSpacetime d ρ m) where
  norm_one := by rw [one_def, norm_constTime, norm_one]

instance instNormedCommRing : NormedCommRing (DuchonRobertSpacetime d ρ m) where
  __ := instNormedAddCommGroup
  __ := instMul
  __ := instOne
  mul_assoc g₁ g₂ g₃ := by apply ext_slice; intro t; simp [mul_assoc]
  one_mul g := by apply ext_slice; intro t; simp
  mul_one g := by apply ext_slice; intro t; simp
  left_distrib g₁ g₂ g₃ := by apply ext_slice; intro t; simp [mul_add]
  right_distrib g₁ g₂ g₃ := by apply ext_slice; intro t; simp [add_mul]
  zero_mul g := by apply ext_slice; intro t; simp
  mul_zero g := by apply ext_slice; intro t; simp
  mul_comm g₁ g₂ := by apply ext_slice; intro t; simp [mul_comm]
  dist_eq := dist_eq_norm_neg_add
  norm_mul_le := norm_mul_le

instance instNormedAlgebra : NormedAlgebra ℂ (DuchonRobertSpacetime d ρ m) :=
  { Algebra.ofModule
      (fun c g h ↦ by apply ext_slice; intro t; simp)
      (fun c g h ↦ by apply ext_slice; intro t; simp) with
    norm_smul_le := norm_smul_le }

@[simp] theorem single_mul_single (k₁ k₂ : Fin d → ℤ) (a b : Ici (0 : ℝ) →ᵇ ℂ) :
    single (d := d) (ρ := ρ) (m := m) k₁ a * single k₂ b = single (k₁ + k₂) (a * b) := by
  apply ext_slice; intro t; simp

/-- `constTime` preserves multiplication when `[Fact (0 ≤ ρ)]`. -/
theorem constTime_mul (f₁ f₂ : DuchonRobertSpace d ρ m) :
    constTime (f₁ * f₂) = constTime f₁ * constTime f₂ := by apply ext_slice; intro t; simp

/-- Product formula `(a ⊗ f₁) * (b ⊗ f₂) = (a * b) ⊗ (f₁ * f₂)`. -/
theorem ofProd_mul_ofProd (a b : Ici (0 : ℝ) →ᵇ ℂ) (f₁ f₂ : DuchonRobertSpace d ρ m) :
    ofProd a f₁ * ofProd b f₂ = ofProd (a * b) (f₁ * f₂) := by
  apply ext_slice; intro t
  rw [slice_mul, slice_ofProd, slice_ofProd, slice_ofProd, mul_apply, smul_mul_smul_comm]

end BanachAlgebra

section InclusionAlgebra

variable {d : ℕ}

/-- Monotone inclusion preserves multiplication when `[Fact (0 ≤ ρ₁)]` and `[Fact (0 ≤ ρ₂)]`. -/
theorem inclusion_mul {ρ₁ ρ₂ : ℝ} {m₁ m₂ : ℕ} [Fact (0 ≤ ρ₁)] [Fact (0 ≤ ρ₂)]
    (hρ : ρ₁ ≤ ρ₂) (hm : m₁ ≤ m₂) (g h : DuchonRobertSpacetime d ρ₂ m₂) :
    inclusion hρ hm (g * h) = inclusion hρ hm g * inclusion hρ hm h := by
  apply ext_slice; intro t; simp [duchonRobertInclusion_mul hρ hm]

/-- Monotone inclusion maps `1` to `1` when `[Fact (0 ≤ ρ₁)]` and `[Fact (0 ≤ ρ₂)]`. -/
theorem inclusion_one {ρ₁ ρ₂ : ℝ} {m₁ m₂ : ℕ} [Fact (0 ≤ ρ₁)] [Fact (0 ≤ ρ₂)]
    (hρ : ρ₁ ≤ ρ₂) (hm : m₁ ≤ m₂) :
    inclusion hρ hm (1 : DuchonRobertSpacetime d ρ₂ m₂) = 1 := by
  apply ext_slice; intro t
  rw [slice_inclusion, slice_one, slice_one]
  apply space_ext_coeff; intro k; rw [coeff_duchonRobertInclusion]
  by_cases hk : k = 0
  · subst hk; simp
  · simp [WeightedAddLpOneAlgebra.coeff_one_of_ne hk]

end InclusionAlgebra

/-! ### Bounded spatial partial derivatives and Leibniz rule -/

section SpatialPartials

variable {d : ℕ} {ρ : ℝ} {m : ℕ}

private lemma norm_partialFactor_eq (L : Fin d → ℝ) (i : Fin d) (k : Fin d → ℤ) :
    ‖2 * (Real.pi : ℂ) * Complex.I * (k i : ℂ) / (L i : ℂ)‖ =
      2 * Real.pi * ((k i).natAbs : ℝ) / |L i| := by
  rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_intCast,
    ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, Complex.norm_real, Real.norm_eq_abs]

private lemma partialTerm_le (L : Fin d → ℝ) (i : Fin d) (g : DuchonRobertSpacetime d ρ (m + 1))
    (k : Fin d → ℤ) :
    ‖(2 * (Real.pi : ℂ) * Complex.I * (k i : ℂ) / (L i : ℂ)) • g.coeff k‖ *
        duchonRobertWeight d ρ m k ≤
      (2 * Real.pi / |L i|) * (‖g.coeff k‖ * duchonRobertWeight d ρ (m + 1) k) := by
  rw [norm_smul, norm_partialFactor_eq]
  have hk_le : ((k i).natAbs : ℝ) ≤ 1 + (duchonRobertL1Norm k : ℝ) := by
    have hle : ((k i).natAbs : ℝ) ≤ (duchonRobertL1Norm k : ℝ) := by
      exact_mod_cast Finset.single_le_sum (f := fun j : Fin d ↦ (k j).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    linarith
  rw [duchonRobertWeight_succ]
  calc (2 * Real.pi * ((k i).natAbs : ℝ) / |L i|) * ‖g.coeff k‖ * duchonRobertWeight d ρ m k
      = (2 * Real.pi / |L i|) * (‖g.coeff k‖ *
          (((k i).natAbs : ℝ) * duchonRobertWeight d ρ m k)) := by ring
    _ ≤ (2 * Real.pi / |L i|) * (‖g.coeff k‖ *
          ((1 + (duchonRobertL1Norm k : ℝ)) * duchonRobertWeight d ρ m k)) := by
        gcongr; exact duchonRobertWeight_nonneg d ρ m k
    _ = _ := rfl

private lemma summable_partialDeriv (L : Fin d → ℝ) (i : Fin d)
    (g : DuchonRobertSpacetime d ρ (m + 1)) :
    Summable fun k : Fin d → ℤ ↦
      ‖(2 * (Real.pi : ℂ) * Complex.I * (k i : ℂ) / (L i : ℂ)) • g.coeff k‖ *
        duchonRobertWeight d ρ m k :=
  Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (duchonRobertWeight_nonneg _ _ _ _))
    (partialTerm_le L i g) (g.summable_norm_mul_weight.mul_left (2 * Real.pi / |L i|))

/-- Bounded spatial partial derivative $\partial_{x_i}$ from
`DuchonRobertSpacetime d ρ (m + 1)` into `DuchonRobertSpacetime d ρ m`. -/
def partialDeriv (L : Fin d → ℝ) (i : Fin d) :
    DuchonRobertSpacetime d ρ (m + 1) →L[ℂ] DuchonRobertSpacetime d ρ m :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ofCoeff
        (fun k ↦ (2 * (Real.pi : ℂ) * Complex.I * (k i : ℂ) / (L i : ℂ)) • g.coeff k)
        (by exact summable_partialDeriv L i g)
      map_add' := fun g h ↦ by apply ext_coeff; intro k; simp [smul_add]
      map_smul' := fun c g ↦ by
        apply ext_coeff; intro k; ext t
        simp only [coeff_ofCoeff, coeff_smul, RingHom.id_apply, smul_apply, smul_eq_mul]; ring }
    (2 * Real.pi / |L i|)
    fun g ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [← tsum_norm_mul_weight, ← g.tsum_norm_mul_weight, ← tsum_mul_left]
      exact (ofCoeff _ _).summable_norm_mul_weight.tsum_le_tsum (fun k ↦ by
          simpa only [coeff_ofCoeff] using partialTerm_le L i g k)
        (g.summable_norm_mul_weight.mul_left (2 * Real.pi / |L i|))

@[simp, grind =] theorem coeff_partialDeriv (L : Fin d → ℝ) (i : Fin d)
    (g : DuchonRobertSpacetime d ρ (m + 1)) (k : Fin d → ℤ) :
    (partialDeriv L i g).coeff k =
      (2 * (Real.pi : ℂ) * Complex.I * (k i : ℂ) / (L i : ℂ)) • g.coeff k := by
  simp [partialDeriv]

/-- Pointwise evaluation formula for `(partialDeriv L i g).coeff k t`. -/
theorem coeff_partialDeriv_apply (L : Fin d → ℝ) (i : Fin d)
    (g : DuchonRobertSpacetime d ρ (m + 1)) (k : Fin d → ℤ) (t : Ici (0 : ℝ)) :
    (partialDeriv L i g).coeff k t =
      (2 * (Real.pi : ℂ) * Complex.I * (k i : ℂ) / (L i : ℂ)) * g.coeff k t := by
  simp [smul_eq_mul]

@[simp, grind =] theorem slice_partialDeriv (L : Fin d → ℝ) (i : Fin d)
    (g : DuchonRobertSpacetime d ρ (m + 1)) (t : Ici (0 : ℝ)) :
    (partialDeriv L i g).slice t = duchonRobertPartial L i (g.slice t) := by
  apply space_ext_coeff; intro k; simp

/-- Norm bound `‖partialDeriv L i g‖ ≤ (2 * Real.pi / L i) * ‖g‖` when `0 < L i`. -/
theorem norm_partialDeriv_le {L : Fin d → ℝ} {i : Fin d} (hL : 0 < L i)
    (g : DuchonRobertSpacetime d ρ (m + 1)) :
    ‖partialDeriv L i g‖ ≤ (2 * Real.pi / L i) * ‖g‖ := by
  rw [← tsum_norm_mul_weight, ← g.tsum_norm_mul_weight, ← tsum_mul_left]
  refine (partialDeriv L i g).summable_norm_mul_weight.tsum_le_tsum (fun k ↦ ?_)
    (g.summable_norm_mul_weight.mul_left (2 * Real.pi / L i))
  simpa only [abs_of_pos hL, coeff_partialDeriv] using partialTerm_le L i g k

/-- Operator norm bound `‖partialDeriv L i‖ ≤ 2 * Real.pi / L i` when `0 < L i`. -/
theorem opNorm_partialDeriv_le {L : Fin d → ℝ} {i : Fin d} (hL : 0 < L i) :
    ‖(partialDeriv L i :
        DuchonRobertSpacetime d ρ (m + 1) →L[ℂ] DuchonRobertSpacetime d ρ m)‖ ≤
      2 * Real.pi / L i :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (norm_partialDeriv_le hL)

/-- When `2 * Real.pi ≤ L i`, `‖partialDeriv L i g‖ ≤ ‖g‖`. -/
theorem norm_partialDeriv_le_self {L : Fin d → ℝ} {i : Fin d} (hL : 2 * Real.pi ≤ L i)
    (g : DuchonRobertSpacetime d ρ (m + 1)) : ‖partialDeriv L i g‖ ≤ ‖g‖ := by
  have hLpos : 0 < L i := lt_of_lt_of_le Real.two_pi_pos hL
  exact (norm_partialDeriv_le hLpos g).trans
    (mul_le_of_le_one_left (norm_nonneg _) (div_le_one_of_le₀ hL hLpos.le))

/-- `partialDeriv L i` commutes with `constTime`. -/
theorem partialDeriv_constTime (L : Fin d → ℝ) (i : Fin d) (f : DuchonRobertSpace d ρ (m + 1)) :
    partialDeriv L i (constTime f) = constTime (duchonRobertPartial L i f) := by
  apply ext_slice; intro t; simp

/-- `partialDeriv L i` commutes with `modeProj S`. -/
theorem partialDeriv_modeProj (L : Fin d → ℝ) (i : Fin d) (S : Set (Fin d → ℤ))
    (g : DuchonRobertSpacetime d ρ (m + 1)) :
    partialDeriv L i (modeProj S g) = modeProj S (partialDeriv L i g) := by
  apply ext_coeff; intro k; by_cases hk : k ∈ S <;> simp [hk]

/-- `partialDeriv L i` commutes with monotone inclusions. -/
theorem partialDeriv_inclusion {ρ₁ ρ₂ : ℝ} {m₁ m₂ : ℕ} (hρ : ρ₁ ≤ ρ₂) (hm : m₁ ≤ m₂)
    (L : Fin d → ℝ) (i : Fin d) (g : DuchonRobertSpacetime d ρ₂ (m₂ + 1)) :
    inclusion hρ hm (partialDeriv L i g) =
      partialDeriv L i (inclusion hρ (Nat.add_le_add_right hm 1) g) := by
  apply ext_coeff; intro k; simp

/-- First-order norm identity
`‖g‖ = ‖inclusion le_rfl (Nat.zero_le 1) g‖ + ∑ i, (L i / (2 * π)) * ‖partialDeriv L i g‖`. -/
theorem norm_one_eq_sum_partialDeriv {L : Fin d → ℝ} (hL : ∀ i, 0 < L i)
    (g : DuchonRobertSpacetime d ρ 1) :
    ‖g‖ = ‖inclusion le_rfl (Nat.zero_le 1) g‖ +
      ∑ i : Fin d, (L i / (2 * Real.pi)) * ‖partialDeriv L i g‖ := by
  rw [← g.tsum_norm_mul_weight, ← (inclusion le_rfl (Nat.zero_le 1) g).tsum_norm_mul_weight]
  have hs_coord (i : Fin d) :
      Summable fun k : Fin d → ℤ ↦ ((k i).natAbs : ℝ) *
        (‖g.coeff k‖ * duchonRobertWeight d ρ 0 k) := by
    refine ((partialDeriv L i g).summable_norm_mul_weight.mul_left (L i / (2 * Real.pi))).congr
      fun k ↦ ?_
    rw [coeff_partialDeriv, norm_smul, norm_partialFactor_eq, abs_of_pos (hL i)]
    have hLne : L i ≠ 0 := (hL i).ne'
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    field_simp [hLne, h2pi]
  have hterm (i : Fin d) :
      (L i / (2 * Real.pi)) * ‖partialDeriv L i g‖ =
        ∑' k : Fin d → ℤ, ((k i).natAbs : ℝ) * (‖g.coeff k‖ * duchonRobertWeight d ρ 0 k) := by
    rw [← (partialDeriv L i g).tsum_norm_mul_weight, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [coeff_partialDeriv, norm_smul, norm_partialFactor_eq, abs_of_pos (hL i)]
    have hLne : L i ≠ 0 := (hL i).ne'
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    field_simp [hLne, h2pi]
  simp_rw [hterm]
  have hsum_tsum :
      (∑ i : Fin d, ∑' k : Fin d → ℤ,
        ((k i).natAbs : ℝ) * (‖g.coeff k‖ * duchonRobertWeight d ρ 0 k)) =
      ∑' k : Fin d → ℤ, ∑ i : Fin d,
        ((k i).natAbs : ℝ) * (‖g.coeff k‖ * duchonRobertWeight d ρ 0 k) :=
    (Summable.tsum_finsetSum (s := Finset.univ) (f := fun (i : Fin d) (k : Fin d → ℤ) ↦
      ((k i).natAbs : ℝ) * (‖g.coeff k‖ * duchonRobertWeight d ρ 0 k))
      fun i _ ↦ hs_coord i).symm
  rw [hsum_tsum, ← (inclusion le_rfl (Nat.zero_le 1) g).summable_norm_mul_weight.tsum_add
      (summable_sum fun (i : Fin d) (_ : i ∈ Finset.univ) ↦ hs_coord i)]
  refine tsum_congr fun k ↦ ?_
  rw [coeff_inclusion, ← Finset.sum_mul, duchonRobertWeight_succ d ρ 0 k, duchonRobertL1Norm_def,
    Nat.cast_sum]
  ring

/-- Leibniz product rule for `partialDeriv L i` under `[Fact (0 ≤ ρ)]`. -/
theorem partialDeriv_mul (L : Fin d → ℝ) (i : Fin d) [Fact (0 ≤ ρ)]
    (g h : DuchonRobertSpacetime d ρ (m + 1)) :
    partialDeriv L i (g * h) =
      partialDeriv L i g * inclusion le_rfl (Nat.le_succ m) h +
        inclusion le_rfl (Nat.le_succ m) g * partialDeriv L i h := by
  apply ext_slice; intro t; simp [duchonRobertPartial_mul]

end SpatialPartials

/-! ### Bielecki finite-horizon seminorms -/

section BieleckiSeminorm

variable {d : ℕ} {ρ : ℝ} {m : ℕ}

/-- Modewise Bielecki finite-horizon supremum $\sup_{t \in [0, T]} e^{-\Lambda t} |a(t)|$ on
`Ici (0 : ℝ) →ᵇ ℂ`. Equal to `0` when `T < 0`. -/
@[expose] def bieleckiModeSup (T Λ : ℝ) (a : Ici (0 : ℝ) →ᵇ ℂ) : ℝ :=
  sSup (Set.range fun t : Icc (0 : ℝ) T ↦ Real.exp (-Λ * t.1) * ‖a ⟨t.1, t.2.1⟩‖)

theorem bieleckiModeSup_def (T Λ : ℝ) (a : Ici (0 : ℝ) →ᵇ ℂ) :
    bieleckiModeSup T Λ a =
      sSup (Set.range fun t : Icc (0 : ℝ) T ↦ Real.exp (-Λ * t.1) * ‖a ⟨t.1, t.2.1⟩‖) := rfl

private lemma bddAbove_bieleckiRange (T Λ : ℝ) (a : Ici (0 : ℝ) →ᵇ ℂ) :
    BddAbove (Set.range fun t : Icc (0 : ℝ) T ↦ Real.exp (-Λ * t.1) * ‖a ⟨t.1, t.2.1⟩‖) := by
  refine ⟨Real.exp (max (-Λ * T) 0) * ‖a‖, ?_⟩
  rintro _ ⟨t, rfl⟩
  have hexp : -Λ * t.1 ≤ max (-Λ * T) 0 := by
    by_cases hΛ : 0 ≤ -Λ
    · exact (mul_le_mul_of_nonneg_left t.2.2 hΛ).trans (le_max_left _ _)
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hΛ) t.2.1).trans (le_max_right _ _)
  exact mul_le_mul (Real.exp_le_exp.2 hexp) (a.norm_coe_le_norm _) (norm_nonneg _)
    (Real.exp_pos _).le

/-- Nonnegativity of `bieleckiModeSup T Λ a`. -/
theorem bieleckiModeSup_nonneg (T Λ : ℝ) (a : Ici (0 : ℝ) →ᵇ ℂ) : 0 ≤ bieleckiModeSup T Λ a := by
  by_cases hT : 0 ≤ T
  · refine le_csSup_of_le (bddAbove_bieleckiRange T Λ a) ⟨⟨0, le_rfl, hT⟩, rfl⟩ (by positivity)
  · have hEmp : IsEmpty (Icc (0 : ℝ) T) := ⟨fun t ↦ hT (t.2.1.trans t.2.2)⟩
    rw [bieleckiModeSup_def, Set.range_eq_empty, Real.sSup_empty]

@[simp] theorem bieleckiModeSup_zero (T Λ : ℝ) :
    bieleckiModeSup T Λ (0 : Ici (0 : ℝ) →ᵇ ℂ) = 0 := by
  by_cases hT : 0 ≤ T
  · refine le_antisymm (csSup_le ⟨_, ⟨⟨0, le_rfl, hT⟩, rfl⟩⟩ ?_) (bieleckiModeSup_nonneg T Λ 0)
    rintro _ ⟨t, rfl⟩; simp
  · have hEmp : IsEmpty (Icc (0 : ℝ) T) := ⟨fun t ↦ hT (t.2.1.trans t.2.2)⟩
    rw [bieleckiModeSup_def, Set.range_eq_empty, Real.sSup_empty]

@[simp] theorem bieleckiModeSup_neg (T Λ : ℝ) (a : Ici (0 : ℝ) →ᵇ ℂ) :
    bieleckiModeSup T Λ (-a) = bieleckiModeSup T Λ a := by simp [bieleckiModeSup_def]

/-- Pointwise bound `Real.exp (-Λ * t) * ‖a ⟨t, ht⟩‖ ≤ bieleckiModeSup T Λ a` for `t ∈ Icc 0 T`.
-/
theorem exp_neg_mul_norm_le_bieleckiModeSup {T : ℝ} (Λ : ℝ) {a : Ici (0 : ℝ) →ᵇ ℂ} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) (ht₀ : 0 ≤ t) :
    Real.exp (-Λ * t) * ‖a ⟨t, ht₀⟩‖ ≤ bieleckiModeSup T Λ a :=
  le_csSup (bddAbove_bieleckiRange T Λ a) ⟨⟨t, ht⟩, rfl⟩

/-- Upper bound for `bieleckiModeSup T Λ a` whenever `0 ≤ C` and the pointwise bound holds on
`[0, T]`. -/
theorem bieleckiModeSup_le {T Λ C : ℝ} {a : Ici (0 : ℝ) →ᵇ ℂ} (hC : 0 ≤ C)
    (h : ∀ t : ℝ, ∀ ht : 0 ≤ t, t ≤ T → Real.exp (-Λ * t) * ‖a ⟨t, ht⟩‖ ≤ C) :
    bieleckiModeSup T Λ a ≤ C := by
  by_cases hT : 0 ≤ T
  · refine csSup_le ⟨_, ⟨⟨0, le_rfl, hT⟩, rfl⟩⟩ ?_; rintro _ ⟨t, rfl⟩; exact h t.1 t.2.1 t.2.2
  · have hEmp : IsEmpty (Icc (0 : ℝ) T) := ⟨fun t ↦ hT (t.2.1.trans t.2.2)⟩
    rw [bieleckiModeSup_def, Set.range_eq_empty, Real.sSup_empty]; exact hC

/-- When `0 ≤ Λ`, `bieleckiModeSup T Λ a ≤ ‖a‖`. -/
theorem bieleckiModeSup_le_norm (T : ℝ) {Λ : ℝ} (hΛ : 0 ≤ Λ) (a : Ici (0 : ℝ) →ᵇ ℂ) :
    bieleckiModeSup T Λ a ≤ ‖a‖ :=
  bieleckiModeSup_le (norm_nonneg a) fun t ht _ ↦ by
    calc Real.exp (-Λ * t) * ‖a ⟨t, ht⟩‖
        ≤ 1 * ‖a‖ := mul_le_mul (Real.exp_le_one_iff.2 (by nlinarith))
          (a.norm_coe_le_norm _) (norm_nonneg _) zero_le_one
      _ = ‖a‖ := one_mul _

/-- General upper bound `bieleckiModeSup T Λ a ≤ Real.exp (max (-Λ * T) 0) * ‖a‖`. -/
theorem bieleckiModeSup_le_exp_mul_norm (T Λ : ℝ) (a : Ici (0 : ℝ) →ᵇ ℂ) :
    bieleckiModeSup T Λ a ≤ Real.exp (max (-Λ * T) 0) * ‖a‖ :=
  bieleckiModeSup_le (by positivity) fun t ht hT ↦ by
    have hexp : -Λ * t ≤ max (-Λ * T) 0 := by
      by_cases hΛ : 0 ≤ -Λ
      · exact (mul_le_mul_of_nonneg_left hT hΛ).trans (le_max_left _ _)
      · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hΛ) ht).trans (le_max_right _ _)
    exact mul_le_mul (Real.exp_le_exp.2 hexp) (a.norm_coe_le_norm _) (norm_nonneg _)
      (Real.exp_pos _).le

/-- Subadditivity of `bieleckiModeSup`. -/
theorem bieleckiModeSup_add_le (T Λ : ℝ) (a b : Ici (0 : ℝ) →ᵇ ℂ) :
    bieleckiModeSup T Λ (a + b) ≤ bieleckiModeSup T Λ a + bieleckiModeSup T Λ b :=
  bieleckiModeSup_le (add_nonneg (bieleckiModeSup_nonneg T Λ a) (bieleckiModeSup_nonneg T Λ b))
    fun t ht hT ↦ by
      have ha := exp_neg_mul_norm_le_bieleckiModeSup Λ (a := a) ⟨ht, hT⟩ ht
      have hb := exp_neg_mul_norm_le_bieleckiModeSup Λ (a := b) ⟨ht, hT⟩ ht
      calc Real.exp (-Λ * t) * ‖(a + b) ⟨t, ht⟩‖
          ≤ Real.exp (-Λ * t) * (‖a ⟨t, ht⟩‖ + ‖b ⟨t, ht⟩‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le
        _ = Real.exp (-Λ * t) * ‖a ⟨t, ht⟩‖ + Real.exp (-Λ * t) * ‖b ⟨t, ht⟩‖ := by ring
        _ ≤ bieleckiModeSup T Λ a + bieleckiModeSup T Λ b := add_le_add ha hb

/-- Homogeneity `bieleckiModeSup T Λ (c • a) = ‖c‖ * bieleckiModeSup T Λ a`. -/
theorem bieleckiModeSup_smul (T Λ : ℝ) (c : ℂ) (a : Ici (0 : ℝ) →ᵇ ℂ) :
    bieleckiModeSup T Λ (c • a) = ‖c‖ * bieleckiModeSup T Λ a := by
  by_cases hc : c = 0
  · subst hc; simp
  refine le_antisymm ?_ ?_
  · refine bieleckiModeSup_le (mul_nonneg (norm_nonneg c) (bieleckiModeSup_nonneg T Λ a))
      fun t ht hT ↦ ?_
    have ha := exp_neg_mul_norm_le_bieleckiModeSup Λ (a := a) ⟨ht, hT⟩ ht
    calc Real.exp (-Λ * t) * ‖(c • a) ⟨t, ht⟩‖
        = ‖c‖ * (Real.exp (-Λ * t) * ‖a ⟨t, ht⟩‖) := by rw [smul_apply, norm_smul]; ring
      _ ≤ ‖c‖ * bieleckiModeSup T Λ a := mul_le_mul_of_nonneg_left ha (norm_nonneg _)
  · rw [← le_div_iff₀' (norm_pos_iff.2 hc)]
    refine bieleckiModeSup_le (div_nonneg (bieleckiModeSup_nonneg _ _ _) (norm_nonneg _))
      fun t ht hT ↦ ?_
    have hca := exp_neg_mul_norm_le_bieleckiModeSup Λ (a := c • a) ⟨ht, hT⟩ ht
    rw [smul_apply, norm_smul] at hca
    rw [le_div_iff₀' (norm_pos_iff.2 hc)]
    linarith [show ‖c‖ * (Real.exp (-Λ * t) * ‖a ⟨t, ht⟩‖) =
      Real.exp (-Λ * t) * (‖c‖ * ‖a ⟨t, ht⟩‖) by ring]

/-- Monotonicity `bieleckiModeSup T Λ₂ a ≤ bieleckiModeSup T Λ₁ a` for `Λ₁ ≤ Λ₂`. -/
theorem bieleckiModeSup_anti {T Λ₁ Λ₂ : ℝ} (hΛ : Λ₁ ≤ Λ₂) (a : Ici (0 : ℝ) →ᵇ ℂ) :
    bieleckiModeSup T Λ₂ a ≤ bieleckiModeSup T Λ₁ a :=
  bieleckiModeSup_le (bieleckiModeSup_nonneg T Λ₁ a) fun t ht hT ↦
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith)) (norm_nonneg _)).trans
      (exp_neg_mul_norm_le_bieleckiModeSup Λ₁ ⟨ht, hT⟩ ht)

/-- Lower comparison `exp (-Λ * T) * bieleckiModeSup T 0 a ≤ bieleckiModeSup T Λ a` when
`0 ≤ Λ`. -/
theorem exp_neg_mul_bieleckiModeSup_zero_le (T : ℝ) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (a : Ici (0 : ℝ) →ᵇ ℂ) :
    Real.exp (-Λ * T) * bieleckiModeSup T 0 a ≤ bieleckiModeSup T Λ a := by
  by_cases hT : 0 ≤ T
  · rw [← le_div_iff₀' (Real.exp_pos (-Λ * T))]
    refine bieleckiModeSup_le (div_nonneg (bieleckiModeSup_nonneg _ _ _) (Real.exp_pos _).le)
      fun t ht hT' ↦ ?_
    rw [neg_zero, zero_mul, Real.exp_zero, one_mul, le_div_iff₀' (Real.exp_pos (-Λ * T))]
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith)) (norm_nonneg _)).trans
      (exp_neg_mul_norm_le_bieleckiModeSup Λ ⟨ht, hT'⟩ ht)
  · have hEmp : IsEmpty (Icc (0 : ℝ) T) := ⟨fun t ↦ hT (t.2.1.trans t.2.2)⟩
    simp [bieleckiModeSup_def, Set.range_eq_empty]

/-- Product estimate for `bieleckiModeSup`. -/
theorem bieleckiModeSup_mul_le (T Λ : ℝ) (a b : Ici (0 : ℝ) →ᵇ ℂ) :
    bieleckiModeSup T Λ (a * b) ≤ bieleckiModeSup T 0 a * bieleckiModeSup T Λ b :=
  bieleckiModeSup_le (mul_nonneg (bieleckiModeSup_nonneg _ _ _) (bieleckiModeSup_nonneg _ _ _))
    fun t ht hT ↦ by
      have ha : ‖a ⟨t, ht⟩‖ ≤ bieleckiModeSup T 0 a := by
        simpa only [neg_zero, zero_mul, Real.exp_zero, one_mul] using
          exp_neg_mul_norm_le_bieleckiModeSup 0 (a := a) ⟨ht, hT⟩ ht
      have hb := exp_neg_mul_norm_le_bieleckiModeSup Λ (a := b) ⟨ht, hT⟩ ht
      calc Real.exp (-Λ * t) * ‖(a * b) ⟨t, ht⟩‖
          = ‖a ⟨t, ht⟩‖ * (Real.exp (-Λ * t) * ‖b ⟨t, ht⟩‖) := by rw [mul_apply, norm_mul]; ring
        _ ≤ bieleckiModeSup T 0 a * bieleckiModeSup T Λ b :=
            mul_le_mul ha hb (by positivity) (bieleckiModeSup_nonneg _ _ _)

/-- The Bielecki finite-horizon seminorm
$\|g\|_{T,\Lambda,\rho,m} = \sum_{k \in \mathbb{Z}^d} \omega_{\rho,m}(k)
\sup_{t \in [0, T]} e^{-\Lambda t} |g_k(t)|$ on `DuchonRobertSpacetime d ρ m`. -/
@[expose] def bieleckiNorm (T Λ : ℝ) (g : DuchonRobertSpacetime d ρ m) : ℝ :=
  ∑' k : Fin d → ℤ, duchonRobertWeight d ρ m k * bieleckiModeSup T Λ (g.coeff k)

theorem bieleckiNorm_def (T Λ : ℝ) (g : DuchonRobertSpacetime d ρ m) :
    bieleckiNorm T Λ g =
      ∑' k : Fin d → ℤ, duchonRobertWeight d ρ m k * bieleckiModeSup T Λ (g.coeff k) := rfl

/-- Summability of the weighted Bielecki mode terms of any `g : DuchonRobertSpacetime d ρ m`. -/
theorem summable_bieleckiNorm (T Λ : ℝ) (g : DuchonRobertSpacetime d ρ m) :
    Summable fun k : Fin d → ℤ ↦ duchonRobertWeight d ρ m k * bieleckiModeSup T Λ (g.coeff k) :=
  Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (duchonRobertWeight_nonneg _ _ _ k) (bieleckiModeSup_nonneg _ _ _))
    (fun k ↦ by
      calc duchonRobertWeight d ρ m k * bieleckiModeSup T Λ (g.coeff k)
          ≤ duchonRobertWeight d ρ m k * (Real.exp (max (-Λ * T) 0) * ‖g.coeff k‖) :=
            mul_le_mul_of_nonneg_left (bieleckiModeSup_le_exp_mul_norm T Λ _)
              (duchonRobertWeight_nonneg _ _ _ k)
        _ = Real.exp (max (-Λ * T) 0) * (‖g.coeff k‖ * duchonRobertWeight d ρ m k) := by ring)
    (g.summable_norm_mul_weight.mul_left _)

/-- `HasSum` identity for `bieleckiNorm`. -/
theorem hasSum_bieleckiNorm (T Λ : ℝ) (g : DuchonRobertSpacetime d ρ m) :
    HasSum (fun k : Fin d → ℤ ↦ duchonRobertWeight d ρ m k * bieleckiModeSup T Λ (g.coeff k))
      (bieleckiNorm T Λ g) := (summable_bieleckiNorm T Λ g).hasSum

/-- Nonnegativity of `bieleckiNorm`. -/
theorem bieleckiNorm_nonneg (T Λ : ℝ) (g : DuchonRobertSpacetime d ρ m) :
    0 ≤ bieleckiNorm T Λ g :=
  tsum_nonneg fun k ↦ mul_nonneg (duchonRobertWeight_nonneg _ _ _ k) (bieleckiModeSup_nonneg _ _ _)

@[simp] theorem bieleckiNorm_zero (T Λ : ℝ) :
    bieleckiNorm T Λ (0 : DuchonRobertSpacetime d ρ m) = 0 := by simp [bieleckiNorm_def]

@[simp] theorem bieleckiNorm_neg (T Λ : ℝ) (g : DuchonRobertSpacetime d ρ m) :
    bieleckiNorm T Λ (-g) = bieleckiNorm T Λ g := by simp [bieleckiNorm_def]

/-- Homogeneity of `bieleckiNorm`. -/
theorem bieleckiNorm_smul (T Λ : ℝ) (c : ℂ) (g : DuchonRobertSpacetime d ρ m) :
    bieleckiNorm T Λ (c • g) = ‖c‖ * bieleckiNorm T Λ g := by
  rw [bieleckiNorm_def, bieleckiNorm_def, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_; rw [coeff_smul, bieleckiModeSup_smul]; ring

/-- Triangle inequality for `bieleckiNorm`. -/
theorem bieleckiNorm_add_le (T Λ : ℝ) (g h : DuchonRobertSpacetime d ρ m) :
    bieleckiNorm T Λ (g + h) ≤ bieleckiNorm T Λ g + bieleckiNorm T Λ h := by
  rw [bieleckiNorm_def, bieleckiNorm_def, bieleckiNorm_def,
    ← (summable_bieleckiNorm T Λ g).tsum_add (summable_bieleckiNorm T Λ h)]
  refine (summable_bieleckiNorm T Λ (g + h)).tsum_le_tsum (fun k ↦ ?_)
    ((summable_bieleckiNorm T Λ g).add (summable_bieleckiNorm T Λ h))
  calc duchonRobertWeight d ρ m k * bieleckiModeSup T Λ ((g + h).coeff k)
      ≤ duchonRobertWeight d ρ m k *
          (bieleckiModeSup T Λ (g.coeff k) + bieleckiModeSup T Λ (h.coeff k)) := by
        rw [coeff_add]
        exact mul_le_mul_of_nonneg_left (bieleckiModeSup_add_le T Λ _ _)
          (duchonRobertWeight_nonneg _ _ _ k)
    _ = _ := by ring

/-- Subtraction triangle inequality for `bieleckiNorm`. -/
theorem bieleckiNorm_sub_le (T Λ : ℝ) (g h : DuchonRobertSpacetime d ρ m) :
    bieleckiNorm T Λ (g - h) ≤ bieleckiNorm T Λ g + bieleckiNorm T Λ h := by
  simpa only [sub_eq_add_neg, bieleckiNorm_neg] using bieleckiNorm_add_le T Λ g (-h)

/-- Comparison `bieleckiNorm T Λ g ≤ ‖g‖` when `0 ≤ Λ`. -/
theorem bieleckiNorm_le_norm (T : ℝ) {Λ : ℝ} (hΛ : 0 ≤ Λ) (g : DuchonRobertSpacetime d ρ m) :
    bieleckiNorm T Λ g ≤ ‖g‖ := by
  rw [bieleckiNorm_def, ← g.tsum_norm_mul_weight]
  refine (summable_bieleckiNorm T Λ g).tsum_le_tsum (fun k ↦ ?_) g.summable_norm_mul_weight
  rw [mul_comm (‖g.coeff k‖)]
  exact mul_le_mul_of_nonneg_left (bieleckiModeSup_le_norm T hΛ _)
    (duchonRobertWeight_nonneg _ _ _ k)

/-- Antitonicity `bieleckiNorm T Λ₂ g ≤ bieleckiNorm T Λ₁ g` for `Λ₁ ≤ Λ₂`. -/
theorem bieleckiNorm_anti {T Λ₁ Λ₂ : ℝ} (hΛ : Λ₁ ≤ Λ₂) (g : DuchonRobertSpacetime d ρ m) :
    bieleckiNorm T Λ₂ g ≤ bieleckiNorm T Λ₁ g :=
  (summable_bieleckiNorm T Λ₂ g).tsum_le_tsum
    (fun k ↦ mul_le_mul_of_nonneg_left (bieleckiModeSup_anti hΛ _)
      (duchonRobertWeight_nonneg _ _ _ k))
    (summable_bieleckiNorm T Λ₁ g)

/-- Lower comparison `Real.exp (-Λ * T) * bieleckiNorm T 0 g ≤ bieleckiNorm T Λ g` when `0 ≤ Λ`.
-/
theorem exp_neg_mul_bieleckiNorm_zero_le (T : ℝ) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (g : DuchonRobertSpacetime d ρ m) :
    Real.exp (-Λ * T) * bieleckiNorm T 0 g ≤ bieleckiNorm T Λ g := by
  rw [bieleckiNorm_def, bieleckiNorm_def, ← tsum_mul_left]
  refine ((summable_bieleckiNorm T 0 g).mul_left _).tsum_le_tsum (fun k ↦ ?_)
    (summable_bieleckiNorm T Λ g)
  calc Real.exp (-Λ * T) * (duchonRobertWeight d ρ m k * bieleckiModeSup T 0 (g.coeff k))
      = duchonRobertWeight d ρ m k * (Real.exp (-Λ * T) * bieleckiModeSup T 0 (g.coeff k)) := by
        ring
    _ ≤ duchonRobertWeight d ρ m k * bieleckiModeSup T Λ (g.coeff k) :=
        mul_le_mul_of_nonneg_left (exp_neg_mul_bieleckiModeSup_zero_le T hΛ _)
          (duchonRobertWeight_nonneg _ _ _ k)

/-- Contraction of `modeProj S` under `bieleckiNorm`. -/
theorem bieleckiNorm_modeProj_le (T Λ : ℝ) (S : Set (Fin d → ℤ))
    (g : DuchonRobertSpacetime d ρ m) :
    bieleckiNorm T Λ (modeProj S g) ≤ bieleckiNorm T Λ g := by
  refine (summable_bieleckiNorm T Λ _).tsum_le_tsum (fun k ↦ ?_) (summable_bieleckiNorm T Λ g)
  rw [coeff_modeProj]
  by_cases hk : k ∈ S <;> simp [hk, mul_nonneg (duchonRobertWeight_nonneg _ _ _ k)
    (bieleckiModeSup_nonneg _ _ _)]

/-- Contraction of `inclusion` under `bieleckiNorm`. -/
theorem bieleckiNorm_inclusion_le {ρ₁ ρ₂ : ℝ} {m₁ m₂ : ℕ} (hρ : ρ₁ ≤ ρ₂) (hm : m₁ ≤ m₂)
    (T Λ : ℝ) (g : DuchonRobertSpacetime d ρ₂ m₂) :
    bieleckiNorm T Λ (inclusion hρ hm g) ≤ bieleckiNorm T Λ g := by
  refine (summable_bieleckiNorm T Λ _).tsum_le_tsum (fun k ↦ ?_) (summable_bieleckiNorm T Λ g)
  rw [coeff_inclusion]
  exact mul_le_mul_of_nonneg_right (duchonRobertWeight_mono hρ hm k)
    (bieleckiModeSup_nonneg _ _ _)

/-- Spatial partial derivative bound in `bieleckiNorm`:
`bieleckiNorm T Λ (partialDeriv L i g) ≤ (2 * Real.pi / L i) * bieleckiNorm T Λ g` when `0 < L i`.
-/
theorem bieleckiNorm_partialDeriv_le {L : Fin d → ℝ} {i : Fin d} (hL : 0 < L i) (T Λ : ℝ)
    (g : DuchonRobertSpacetime d ρ (m + 1)) :
    bieleckiNorm T Λ (partialDeriv L i g) ≤ (2 * Real.pi / L i) * bieleckiNorm T Λ g := by
  rw [bieleckiNorm_def, bieleckiNorm_def, ← tsum_mul_left]
  refine (summable_bieleckiNorm T Λ _).tsum_le_tsum (fun k ↦ ?_)
    ((summable_bieleckiNorm T Λ g).mul_left _)
  rw [coeff_partialDeriv, bieleckiModeSup_smul, norm_partialFactor_eq, abs_of_pos hL]
  have hk_le : ((k i).natAbs : ℝ) ≤ 1 + (duchonRobertL1Norm k : ℝ) := by
    have hle : ((k i).natAbs : ℝ) ≤ (duchonRobertL1Norm k : ℝ) := by
      exact_mod_cast Finset.single_le_sum (f := fun j : Fin d ↦ (k j).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    linarith
  rw [duchonRobertWeight_succ]
  calc duchonRobertWeight d ρ m k *
        (2 * Real.pi * ((k i).natAbs : ℝ) / L i * bieleckiModeSup T Λ (g.coeff k))
      = (2 * Real.pi / L i) * (((k i).natAbs : ℝ) * duchonRobertWeight d ρ m k *
          bieleckiModeSup T Λ (g.coeff k)) := by ring
    _ ≤ (2 * Real.pi / L i) * ((1 + (duchonRobertL1Norm k : ℝ)) * duchonRobertWeight d ρ m k *
          bieleckiModeSup T Λ (g.coeff k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hk_le (duchonRobertWeight_nonneg _ _ _ k))
          (bieleckiModeSup_nonneg _ _ _)) (by positivity)
    _ = _ := by ring

/-- Pointwise weighted coefficient bound by `bieleckiNorm`. -/
theorem exp_neg_mul_norm_coeff_le_bieleckiNorm {T : ℝ} (Λ : ℝ) (g : DuchonRobertSpacetime d ρ m)
    (k : Fin d → ℤ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (ht₀ : 0 ≤ t) :
    duchonRobertWeight d ρ m k * (Real.exp (-Λ * t) * ‖g.coeff k ⟨t, ht₀⟩‖) ≤
      bieleckiNorm T Λ g := by
  have h1 : duchonRobertWeight d ρ m k * (Real.exp (-Λ * t) * ‖g.coeff k ⟨t, ht₀⟩‖) ≤
      duchonRobertWeight d ρ m k * bieleckiModeSup T Λ (g.coeff k) :=
    mul_le_mul_of_nonneg_left (exp_neg_mul_norm_le_bieleckiModeSup Λ ht ht₀)
      (duchonRobertWeight_nonneg _ _ _ k)
  exact h1.trans <| (summable_bieleckiNorm T Λ g).le_tsum k fun l _ ↦
    mul_nonneg (duchonRobertWeight_nonneg _ _ _ l) (bieleckiModeSup_nonneg _ _ _)

/-- Time-slice norm bound `Real.exp (-Λ * t) * ‖g.slice ⟨t, ht₀⟩‖ ≤ bieleckiNorm T Λ g` for
`t ∈ Icc 0 T`. -/
theorem exp_neg_mul_norm_slice_le_bieleckiNorm {T : ℝ} (Λ : ℝ) (g : DuchonRobertSpacetime d ρ m)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (ht₀ : 0 ≤ t) :
    Real.exp (-Λ * t) * ‖g.slice ⟨t, ht₀⟩‖ ≤ bieleckiNorm T Λ g := by
  rw [← space_tsum_norm_mul_weight (g.slice ⟨t, ht₀⟩), ← tsum_mul_left, bieleckiNorm_def]
  refine ((space_summable_norm_mul_weight (g.slice ⟨t, ht₀⟩)).mul_left _).tsum_le_tsum
    (fun k ↦ ?_) (summable_bieleckiNorm T Λ g)
  rw [coeff_slice]
  calc Real.exp (-Λ * t) * (‖g.coeff k ⟨t, ht₀⟩‖ * duchonRobertWeight d ρ m k)
      = duchonRobertWeight d ρ m k * (Real.exp (-Λ * t) * ‖g.coeff k ⟨t, ht₀⟩‖) := by ring
    _ ≤ duchonRobertWeight d ρ m k * bieleckiModeSup T Λ (g.coeff k) :=
        mul_le_mul_of_nonneg_left (exp_neg_mul_norm_le_bieleckiModeSup Λ ht ht₀)
          (duchonRobertWeight_nonneg _ _ _ k)

/-- Multiplication estimate in `bieleckiNorm`:
`bieleckiNorm T Λ (g * h) ≤ bieleckiNorm T 0 g * bieleckiNorm T Λ h` when `[Fact (0 ≤ ρ)]`. -/
theorem bieleckiNorm_mul_le [Fact (0 ≤ ρ)] (T Λ : ℝ) (g h : DuchonRobertSpacetime d ρ m) :
    bieleckiNorm T Λ (g * h) ≤ bieleckiNorm T 0 g * bieleckiNorm T Λ h := by
  have hω := isSubmultiplicativeWeight_duchonRobertWeight (d := d) (Fact.out : 0 ≤ ρ) m
  have hg_sum : Summable fun l : Fin d → ℤ ↦
      ‖duchonRobertWeight d ρ m l * bieleckiModeSup T 0 (g.coeff l)‖ :=
    (summable_bieleckiNorm T 0 g).congr fun l ↦ (Real.norm_of_nonneg
      (mul_nonneg (duchonRobertWeight_nonneg _ _ _ l) (bieleckiModeSup_nonneg _ _ _))).symm
  have hh_sum : Summable fun l : Fin d → ℤ ↦
      ‖duchonRobertWeight d ρ m l * bieleckiModeSup T Λ (h.coeff l)‖ :=
    (summable_bieleckiNorm T Λ h).congr fun l ↦ (Real.norm_of_nonneg
      (mul_nonneg (duchonRobertWeight_nonneg _ _ _ l) (bieleckiModeSup_nonneg _ _ _))).symm
  have hconv : HasSum (fun k : Fin d → ℤ ↦ ∑' l : Fin d → ℤ,
      (duchonRobertWeight d ρ m l * bieleckiModeSup T 0 (g.coeff l)) *
        (duchonRobertWeight d ρ m (k - l) * bieleckiModeSup T Λ (h.coeff (k - l))))
      (bieleckiNorm T 0 g * bieleckiNorm T Λ h) := by
    have hs := DiscreteConvolution.hasSum_tsum_mul_sub hg_sum hh_sum
    simpa only [Real.norm_of_nonneg (mul_nonneg (duchonRobertWeight_nonneg _ _ _ _)
      (bieleckiModeSup_nonneg _ _ _)), ← bieleckiNorm_def] using hs
  have hg_sup : Summable fun l : Fin d → ℤ ↦ bieleckiModeSup T 0 (g.coeff l) :=
    Summable.of_nonneg_of_le (fun l ↦ bieleckiModeSup_nonneg _ _ _)
      (fun l ↦ le_mul_of_one_le_left (bieleckiModeSup_nonneg _ _ _)
        (one_le_duchonRobertWeight Fact.out m l)) (summable_bieleckiNorm T 0 g)
  have hterm (k : Fin d → ℤ) :
      duchonRobertWeight d ρ m k * bieleckiModeSup T Λ ((g * h).coeff k) ≤
        ∑' l : Fin d → ℤ,
          (duchonRobertWeight d ρ m l * bieleckiModeSup T 0 (g.coeff l)) *
            (duchonRobertWeight d ρ m (k - l) * bieleckiModeSup T Λ (h.coeff (k - l))) := by
    have hs_prod : Summable fun l : Fin d → ℤ ↦
        bieleckiModeSup T 0 (g.coeff l) * bieleckiModeSup T Λ (h.coeff (k - l)) :=
      Summable.of_nonneg_of_le (fun l ↦ mul_nonneg (bieleckiModeSup_nonneg _ _ _)
          (bieleckiModeSup_nonneg _ _ _))
        (fun l ↦ mul_le_mul_of_nonneg_left
          ((bieleckiModeSup_le_exp_mul_norm T Λ _).trans
            (mul_le_mul_of_nonneg_left (le_trans (le_mul_of_one_le_right (norm_nonneg _)
              (one_le_duchonRobertWeight Fact.out m _)) (h.norm_coeff_mul_weight_le _))
              (Real.exp_pos _).le)) (bieleckiModeSup_nonneg _ _ _))
        (hg_sup.mul_right (Real.exp (max (-Λ * T) 0) * ‖h‖))
    have hmode : bieleckiModeSup T Λ ((g * h).coeff k) ≤
        ∑' l : Fin d → ℤ,
          bieleckiModeSup T 0 (g.coeff l) * bieleckiModeSup T Λ (h.coeff (k - l)) := by
      refine bieleckiModeSup_le (tsum_nonneg fun l ↦ mul_nonneg (bieleckiModeSup_nonneg _ _ _)
          (bieleckiModeSup_nonneg _ _ _)) fun t ht htT ↦ ?_
      have hpt_le (l : Fin d → ℤ) :
          ‖g.coeff l ⟨t, ht⟩‖ * (Real.exp (-Λ * t) * ‖h.coeff (k - l) ⟨t, ht⟩‖) ≤
            bieleckiModeSup T 0 (g.coeff l) * bieleckiModeSup T Λ (h.coeff (k - l)) :=
        mul_le_mul
          (by simpa only [neg_zero, zero_mul, Real.exp_zero, one_mul] using
            exp_neg_mul_norm_le_bieleckiModeSup 0 (a := g.coeff l) ⟨ht, htT⟩ ht)
          (exp_neg_mul_norm_le_bieleckiModeSup Λ (a := h.coeff (k - l)) ⟨ht, htT⟩ ht)
          (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (bieleckiModeSup_nonneg _ _ _)
      have hs_pt_norm : Summable fun l : Fin d → ℤ ↦
          ‖g.coeff l ⟨t, ht⟩‖ * (Real.exp (-Λ * t) * ‖h.coeff (k - l) ⟨t, ht⟩‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ by positivity) hpt_le hs_prod
      have hs_pt : Summable fun l : Fin d → ℤ ↦
          ‖g.coeff l ⟨t, ht⟩ * h.coeff (k - l) ⟨t, ht⟩‖ :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ by
            rw [norm_mul]; exact mul_le_mul ((g.coeff l).norm_coe_le_norm _)
              ((h.coeff (k - l)).norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))
          (summable_norm_coeff_mul_sub g h k)
      have htsum_norm : ‖(g * h).coeff k ⟨t, ht⟩‖ ≤
          ∑' l : Fin d → ℤ, ‖g.coeff l ⟨t, ht⟩‖ * ‖h.coeff (k - l) ⟨t, ht⟩‖ := by
        rw [coeff_mul_apply_eval]
        exact (norm_tsum_le_tsum_norm hs_pt).trans_eq (tsum_congr fun l ↦ norm_mul _ _)
      calc Real.exp (-Λ * t) * ‖(g * h).coeff k ⟨t, ht⟩‖
          ≤ Real.exp (-Λ * t) *
              ∑' l : Fin d → ℤ, ‖g.coeff l ⟨t, ht⟩‖ * ‖h.coeff (k - l) ⟨t, ht⟩‖ :=
            mul_le_mul_of_nonneg_left htsum_norm (Real.exp_pos _).le
        _ = ∑' l : Fin d → ℤ,
              ‖g.coeff l ⟨t, ht⟩‖ * (Real.exp (-Λ * t) * ‖h.coeff (k - l) ⟨t, ht⟩‖) := by
            rw [← tsum_mul_left]; refine tsum_congr fun l ↦ by ring
        _ ≤ ∑' l : Fin d → ℤ,
              bieleckiModeSup T 0 (g.coeff l) * bieleckiModeSup T Λ (h.coeff (k - l)) :=
            hs_pt_norm.tsum_le_tsum hpt_le hs_prod
    have hweight_sum : Summable fun l : Fin d → ℤ ↦
        (duchonRobertWeight d ρ m l * bieleckiModeSup T 0 (g.coeff l)) *
          (duchonRobertWeight d ρ m (k - l) * bieleckiModeSup T Λ (h.coeff (k - l))) :=
      Summable.of_nonneg_of_le (fun l ↦ mul_nonneg
          (mul_nonneg (duchonRobertWeight_nonneg _ _ _ l) (bieleckiModeSup_nonneg _ _ _))
          (mul_nonneg (duchonRobertWeight_nonneg _ _ _ (k - l)) (bieleckiModeSup_nonneg _ _ _)))
        (fun l ↦ mul_le_mul_of_nonneg_left
          (by calc duchonRobertWeight d ρ m (k - l) * bieleckiModeSup T Λ (h.coeff (k - l))
                ≤ duchonRobertWeight d ρ m (k - l) *
                    (Real.exp (max (-Λ * T) 0) * ‖h.coeff (k - l)‖) :=
                  mul_le_mul_of_nonneg_left (bieleckiModeSup_le_exp_mul_norm T Λ _)
                    (duchonRobertWeight_nonneg _ _ _ _)
              _ = Real.exp (max (-Λ * T) 0) *
                    (‖h.coeff (k - l)‖ * duchonRobertWeight d ρ m (k - l)) := by ring
              _ ≤ Real.exp (max (-Λ * T) 0) * ‖h‖ :=
                  mul_le_mul_of_nonneg_left (h.norm_coeff_mul_weight_le _) (Real.exp_pos _).le)
          (mul_nonneg (duchonRobertWeight_nonneg _ _ _ l) (bieleckiModeSup_nonneg _ _ _)))
        ((summable_bieleckiNorm T 0 g).mul_right _)
    calc duchonRobertWeight d ρ m k * bieleckiModeSup T Λ ((g * h).coeff k)
        ≤ duchonRobertWeight d ρ m k * ∑' l : Fin d → ℤ,
            bieleckiModeSup T 0 (g.coeff l) * bieleckiModeSup T Λ (h.coeff (k - l)) :=
          mul_le_mul_of_nonneg_left hmode (duchonRobertWeight_nonneg _ _ _ k)
      _ = ∑' l : Fin d → ℤ, duchonRobertWeight d ρ m k *
            (bieleckiModeSup T 0 (g.coeff l) * bieleckiModeSup T Λ (h.coeff (k - l))) :=
          tsum_mul_left.symm
      _ ≤ ∑' l : Fin d → ℤ,
            (duchonRobertWeight d ρ m l * bieleckiModeSup T 0 (g.coeff l)) *
              (duchonRobertWeight d ρ m (k - l) * bieleckiModeSup T Λ (h.coeff (k - l))) := by
          refine (hs_prod.mul_left _).tsum_le_tsum (fun l ↦ ?_) hweight_sum
          have hsub : duchonRobertWeight d ρ m k ≤
              duchonRobertWeight d ρ m l * duchonRobertWeight d ρ m (k - l) := by
            simpa only [add_sub_cancel] using hω.submul l (k - l)
          calc duchonRobertWeight d ρ m k *
                (bieleckiModeSup T 0 (g.coeff l) * bieleckiModeSup T Λ (h.coeff (k - l)))
              ≤ (duchonRobertWeight d ρ m l * duchonRobertWeight d ρ m (k - l)) *
                  (bieleckiModeSup T 0 (g.coeff l) * bieleckiModeSup T Λ (h.coeff (k - l))) :=
                mul_le_mul_of_nonneg_right hsub
                  (mul_nonneg (bieleckiModeSup_nonneg _ _ _) (bieleckiModeSup_nonneg _ _ _))
            _ = _ := by ring
  exact hasSum_le hterm (hasSum_bieleckiNorm T Λ (g * h)) hconv

/-- Multiplication estimate `bieleckiNorm T Λ (g * h) ≤ ‖g‖ * bieleckiNorm T Λ h` when
`[Fact (0 ≤ ρ)]`. -/
theorem bieleckiNorm_mul_le_norm_mul [Fact (0 ≤ ρ)] (T Λ : ℝ) (g h : DuchonRobertSpacetime d ρ m) :
    bieleckiNorm T Λ (g * h) ≤ ‖g‖ * bieleckiNorm T Λ h :=
  (bieleckiNorm_mul_le T Λ g h).trans
    (mul_le_mul_of_nonneg_right (bieleckiNorm_le_norm T le_rfl g) (bieleckiNorm_nonneg T Λ h))

/-- Bound `bieleckiNorm T Λ (constTime f) ≤ ‖f‖` when `0 ≤ Λ`. -/
theorem bieleckiNorm_constTime_le (T : ℝ) {Λ : ℝ} (hΛ : 0 ≤ Λ) (f : DuchonRobertSpace d ρ m) :
    bieleckiNorm T Λ (constTime f) ≤ ‖f‖ :=
  (bieleckiNorm_le_norm T hΛ (constTime f)).trans_eq (norm_constTime f)

@[simp] theorem bieleckiNorm_single (T Λ : ℝ) (k : Fin d → ℤ) (a : Ici (0 : ℝ) →ᵇ ℂ) :
    bieleckiNorm T Λ (single (d := d) (ρ := ρ) (m := m) k a) =
      duchonRobertWeight d ρ m k * bieleckiModeSup T Λ a := by
  rw [bieleckiNorm_def, tsum_eq_single k (fun l hl ↦ by
    rw [coeff_single_of_ne a hl, bieleckiModeSup_zero, mul_zero]), coeff_single_self]

end BieleckiSeminorm

end DuchonRobertSpacetime
end PaperLib.DuchonRobert
