module

public import PaperLib.NumberTheory.ModularForms.UnitaryTubeFourierJacobi.SimilitudeTubeDomain
public import PaperLib.NumberTheory.ModularForms.SiegelTheta.Basic
public import Mathlib.Algebra.GroupWithZero.Subgroup
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Matrix.PosDef

/-!
# Hermitian Upper Half-Space Fourier Expansions, Torus Inversion, and Koecher Principle

Fourier theory on `Matrix.HermitianUpperHalfSpace I` over a finite index type `I` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): open Hermitian domain and
holomorphicity, trace dual lattices, PSD coercivity/finiteness, convergent `q`-expansions,
`[0, 1]^d` torus inversion uniqueness, congruence Koecher principle (`2 ≤ Fintype.card I`),
strip boundedness, Levi rescalings, and `R`-subring closure.

## Main definitions

* `PaperLib.HermitianModular.hermitianLeviAct`, `hermitianOpenDomain`, `hermitianExtend`,
  `IsHermitianHolomorphic`, `hermitianMatrixSubmodule`, `hermitianDualLattice`,
  `stdHermitianLattice`: Levi action, holomorphic domain, Hermitian submodule, and dual lattices.
* `PaperLib.HermitianModular.HasHermitianFourierExpansion`, `hermitianFourierConvolution`,
  `HasHermitianUnboundedFourierExpansion`, `unitCubeIntegral`, `IsBoundedOnHermitianStrip`,
  `HasHermitianSubringFourierExpansion`: `q`-expansions, convolution, torus integral, strips.
* `PaperLib.HermitianModular.gaussianTransvectionInt`, `gaussianTransvection`,
  `gaussianTransvectionGL`, `stdHermitianBasisFinTwo`, `stdHermitianDualBasisFinTwo`:
  `ℤ[i]`-transvections and `Fin 2` dual `ℤ`-bases.

## Main results

* `PaperLib.HermitianModular.isOpen_hermitianOpenDomain`, `exists_pos_smul_trace_le_trace_mul`,
  `norm_entry_le_trace_of_posSemidef`, `finite_hermitianDualLattice_posSemidef_trace_le`:
  openness, trace coercivity, PSD entrywise bounds, and bounded-trace PSD finiteness.
* `PaperLib.HermitianModular.hasHermitianFourierExpansion_mul`, `hermitianFourierInversion`,
  `hermitianFourierCoeff_unique`, `hasHermitianFourierExpansion_leviAct`,
  `hasHermitianFourierExpansion_conjGL`: product, torus inversion, and Levi covariance.
* `PaperLib.HermitianModular.hermitianKoecher_of_cong_invariance`,
  `hermitianFourier_posSemidef_of_bounded`, `hermitianFourier_subring_closed`,
  `hermitianDualLattice_stdHermitianLattice_fin_two_eq`: Koecher principle, strip criterion,
  `R`-subring closure, and `Fin 2` dual lattice basis.

## References

* G. Shimura, *Euler Products and Eisenstein Series*, CBMS Reg. Conf. Ser. Math. 93, AMS
  (1997), ISBN 0-8218-0574-6.
* G. Shimura, *Arithmeticity in the Theory of Automorphic Forms*, Math. Surveys Monogr. 82,
  AMS (2000), ISBN 0-8218-2671-9.
* M. Harris, J.-S. Li, and C. M. Skinner, *p-adic L-functions for unitary Shimura varieties I*,
  Doc. Math. Extra Vol. Coates (2006), 393–464.
* M.-L. Hsieh, *Eisenstein congruence on unitary groups and Iwasawa main conjectures for CM
  fields*, J. Amer. Math. Soc. 27 (2014), 753–862.

## Tags

Hermitian upper half-space, Fourier expansion, Koecher principle, trace dual lattice
-/

public section

open Complex Filter Matrix MeasureTheory Set Topology
open PaperLib.Complex PaperLib.UnitarySimilitude
open scoped ComplexConjugate ComplexOrder MatrixGroups MatrixOrder Pointwise

namespace PaperLib.HermitianModular

section LeviAct
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Left `GL I ℂ` congruence `A * Z * Aᴴ` preserves `IsHermitianUpperHalf`. -/
theorem isHermitianUpperHalf_leviAct (A : GL I ℂ) {Z : Matrix I I ℂ}
    (hZ : Z.IsHermitianUpperHalf) : (A.val * Z * A.valᴴ).IsHermitianUpperHalf := by
  rw [show A.val * Z * A.valᴴ = (A.valᴴ)ᴴ * Z * A.valᴴ by rw [conjTranspose_conjTranspose],
    isHermitianUpperHalf_iff, hermitianIm_conjTranspose_mul_mul]
  exact hZ.posDef_hermitianIm.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr
    ⟨⟨A.valᴴ, (A⁻¹.val)ᴴ, by rw [← conjTranspose_mul, Units.inv_mul, conjTranspose_one],
      by rw [← conjTranspose_mul, Units.mul_inv, conjTranspose_one]⟩, rfl⟩)

/-- Left `GL I ℂ` Levi action `A ↦ (Z ↦ A * Z * Aᴴ)` on `Matrix.HermitianUpperHalfSpace I`. -/
noncomputable def hermitianLeviAct (A : GL I ℂ)
    (Z : HermitianUpperHalfSpace I) : HermitianUpperHalfSpace I :=
  .ofIsHermitianUpperHalf (isHermitianUpperHalf_leviAct A Z.isHermitianUpperHalf)
theorem hermitianLeviAct_def (A : GL I ℂ) (Z : HermitianUpperHalfSpace I) :
    hermitianLeviAct A Z = HermitianUpperHalfSpace.ofIsHermitianUpperHalf
      (isHermitianUpperHalf_leviAct A Z.isHermitianUpperHalf) := by rfl
@[simp, grind =]
theorem val_hermitianLeviAct (A : GL I ℂ) (Z : HermitianUpperHalfSpace I) :
    (hermitianLeviAct A Z).val = A.val * Z.val * A.valᴴ := by
  rw [hermitianLeviAct_def, HermitianUpperHalfSpace.val_ofIsHermitianUpperHalf]
@[simp]
theorem hermitianLeviAct_one (Z : HermitianUpperHalfSpace I) :
    hermitianLeviAct (1 : GL I ℂ) Z = Z := by ext1; simp
theorem hermitianLeviAct_mul (A₁ A₂ : GL I ℂ) (Z : HermitianUpperHalfSpace I) :
    hermitianLeviAct (A₁ * A₂) Z =
      hermitianLeviAct A₁ (hermitianLeviAct A₂ Z) := by
  ext1; simp [conjTranspose_mul, Matrix.mul_assoc]
end LeviAct

/-! ### 1. Open Hermitian Half-Space and Holomorphicity -/

section OpenAndHolomorphic

/-- Open subset `{M : I → I → ℂ | (Matrix.of M).IsHermitianUpperHalf}` inside `I → I → ℂ`. -/
def hermitianOpenDomain (I : Type*) : Set (I → I → ℂ) := {M | (Matrix.of M).IsHermitianUpperHalf}
theorem hermitianOpenDomain_def (I : Type*) :
    hermitianOpenDomain I = {M : I → I → ℂ | (Matrix.of M).IsHermitianUpperHalf} := by rfl
@[simp, grind =]
theorem mem_hermitianOpenDomain_iff {I : Type*} {M : I → I → ℂ} :
    M ∈ hermitianOpenDomain I ↔ (Matrix.of M).IsHermitianUpperHalf := Iff.rfl

/-- Topological openness of `hermitianOpenDomain I` inside `I → I → ℂ` for finite `I`. -/
theorem isOpen_hermitianOpenDomain {I : Type*} [Finite I] : IsOpen (hermitianOpenDomain I) := by
  let f : (I → I → ℂ) → selfAdjoint (Matrix I I ℂ) := fun M ↦ ⟨(Matrix.of M).hermitianIm,
    isHermitian_iff_isSelfAdjoint.mp (Matrix.of M).isHermitian_hermitianIm⟩
  have hf : Continuous f := Continuous.subtype_mk (continuous_matrix fun i j ↦ by
    simp only [hermitianIm_apply]
    exact continuous_const.mul ((continuous_apply_apply i j).sub
      (continuous_conj.comp (continuous_apply_apply j i)))) _
  have hpre : hermitianOpenDomain I =
    f ⁻¹' {A : selfAdjoint (Matrix I I ℂ) | (A : Matrix I I ℂ).PosDef} := by
    ext M; rw [mem_hermitianOpenDomain_iff, isHermitianUpperHalf_iff]; rfl
  exact hpre ▸ isOpen_setOfPred_posDef_selfAdjoint.preimage hf

variable {I : Type*} [Fintype I]

/-- Extension of `F : Matrix.HermitianUpperHalfSpace I → V` to `I → I → ℂ`. -/
noncomputable def hermitianExtend {V : Type*} [Zero V]
    (F : HermitianUpperHalfSpace I → V) (M : I → I → ℂ) : V := by
  classical
  exact if h : M ∈ hermitianOpenDomain I then
    F (HermitianUpperHalfSpace.ofIsHermitianUpperHalf (mem_hermitianOpenDomain_iff.mp h))
  else 0
theorem hermitianExtend_def {V : Type*} [Zero V] (F : HermitianUpperHalfSpace I → V) :
    hermitianExtend F = fun M ↦ by
      classical
      exact if h : M ∈ hermitianOpenDomain I then
        F (HermitianUpperHalfSpace.ofIsHermitianUpperHalf (mem_hermitianOpenDomain_iff.mp h))
      else 0 := by rfl
@[simp]
theorem hermitianExtend_apply_mem {V : Type*} [Zero V] (F : HermitianUpperHalfSpace I → V)
    {M : I → I → ℂ} (h : M ∈ hermitianOpenDomain I) : hermitianExtend F M =
      F (HermitianUpperHalfSpace.ofIsHermitianUpperHalf (mem_hermitianOpenDomain_iff.mp h)) := by
  classical exact dite_eq_left h
theorem hermitianExtend_apply_of_not_mem {V : Type*} [Zero V]
    (F : HermitianUpperHalfSpace I → V) {M : I → I → ℂ} (h : M ∉ hermitianOpenDomain I) :
    hermitianExtend F M = 0 := by classical exact dite_eq_right h
theorem hermitianExtend_val {V : Type*} [Zero V] (F : HermitianUpperHalfSpace I → V)
    (Z : HermitianUpperHalfSpace I) : hermitianExtend F (Matrix.of.symm Z.val) = F Z := by
  have hZ : Matrix.of.symm Z.val ∈ hermitianOpenDomain I :=
    mem_hermitianOpenDomain_iff.mpr (by rw [Equiv.apply_symm_apply]; exact Z.isHermitianUpperHalf)
  rw [hermitianExtend_apply_mem F hZ]
  exact congrArg F
    (HermitianUpperHalfSpace.ext (HermitianUpperHalfSpace.val_ofIsHermitianUpperHalf _))

/-- Holomorphicity of `F : Matrix.HermitianUpperHalfSpace I → V` on `hermitianOpenDomain I`. -/
def IsHermitianHolomorphic {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (F : HermitianUpperHalfSpace I → V) : Prop :=
  DifferentiableOn ℂ (hermitianExtend F) (hermitianOpenDomain I)
theorem isHermitianHolomorphic_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (F : HermitianUpperHalfSpace I → V) : IsHermitianHolomorphic F =
      DifferentiableOn ℂ (hermitianExtend F) (hermitianOpenDomain I) := by rfl
@[simp, grind =]
theorem isHermitianHolomorphic_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (F : HermitianUpperHalfSpace I → V) : IsHermitianHolomorphic F ↔
      DifferentiableOn ℂ (hermitianExtend F) (hermitianOpenDomain I) := Iff.rfl
theorem IsHermitianHolomorphic.const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (v : V) : IsHermitianHolomorphic (fun _ : HermitianUpperHalfSpace I ↦ v) :=
  (differentiableOn_const v).congr fun _ hM ↦ hermitianExtend_apply_mem _ hM
theorem IsHermitianHolomorphic.add {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {F₁ F₂ : HermitianUpperHalfSpace I → V}
    (h₁ : IsHermitianHolomorphic F₁) (h₂ : IsHermitianHolomorphic F₂) :
    IsHermitianHolomorphic (F₁ + F₂) := (DifferentiableOn.add h₁ h₂).congr fun _ hM ↦ by
  simp only [Pi.add_apply, hermitianExtend_apply_mem _ hM]
theorem IsHermitianHolomorphic.smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (c : ℂ) {F : HermitianUpperHalfSpace I → V} (h : IsHermitianHolomorphic F) :
    IsHermitianHolomorphic (c • F) := (DifferentiableOn.const_smul h c).congr fun _ hM ↦ by
  simp only [Pi.smul_apply, hermitianExtend_apply_mem _ hM]
theorem IsHermitianHolomorphic.mul {F₁ F₂ : HermitianUpperHalfSpace I → ℂ}
    (h₁ : IsHermitianHolomorphic F₁) (h₂ : IsHermitianHolomorphic F₂) :
    IsHermitianHolomorphic (F₁ * F₂) := (DifferentiableOn.mul h₁ h₂).congr fun _ hM ↦ by
  simp only [Pi.mul_apply, hermitianExtend_apply_mem _ hM]
end OpenAndHolomorphic

/-! ### 2. Hermitian Subspace, Trace Dual Lattice, and PSD Coercivity/Finiteness -/

section LatticesAndDuals

/-- Real submodule of `I × I` complex Hermitian matrices inside `Matrix I I ℂ`. -/
def hermitianMatrixSubmodule (I : Type*) : Submodule ℝ (Matrix I I ℂ) where
  carrier := {X | X.IsHermitian}
  zero_mem' := isHermitian_zero
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' r _ h := h.smul (isSelfAdjoint_iff.mpr (star_trivial r))
theorem hermitianMatrixSubmodule_def (I : Type*) :
    (hermitianMatrixSubmodule I : Set (Matrix I I ℂ)) = {X | X.IsHermitian} := by rfl
@[simp, grind =]
theorem mem_hermitianMatrixSubmodule_iff {I : Type*} {X : Matrix I I ℂ} :
    X ∈ hermitianMatrixSubmodule I ↔ X.IsHermitian := Iff.rfl

variable {I : Type*} [Fintype I]

/-- For two Hermitian matrices `A, B : Matrix I I ℂ`, `Matrix.trace (A * B)` is purely real. -/
theorem im_trace_mul_eq_zero_of_isHermitian {A B : Matrix I I ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (Matrix.trace (A * B)).im = 0 :=
  conj_eq_iff_im.mp (by rw [← Complex.star_def, ← trace_conjTranspose,
    conjTranspose_mul, hA.eq, hB.eq, trace_mul_comm])
theorem trace_mul_eq_ofReal_re_of_isHermitian {A B : Matrix I I ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (A * B).trace = ((A * B).trace.re : ℂ) :=
  Complex.ext rfl (im_trace_mul_eq_zero_of_isHermitian hA hB)

/-- Trace dual lattice `L^∨ = {β : βᴴ = β ∧ ∀ X ∈ L, Tr(β X) ∈ ℤ}` of `L`. -/
def hermitianDualLattice (L : AddSubgroup (Matrix I I ℂ)) : AddSubgroup (Matrix I I ℂ) where
  carrier := {β | β.IsHermitian ∧ ∀ X ∈ L, ∃ k : ℤ, (β * X).trace = (k : ℂ)}
  zero_mem' := ⟨isHermitian_zero, fun _ _ ↦ ⟨0, by simp⟩⟩
  add_mem' {β₁ β₂} h₁ h₂ := ⟨h₁.1.add h₂.1, fun X hX ↦ by
    obtain ⟨k₁, hk₁⟩ := h₁.2 X hX; obtain ⟨k₂, hk₂⟩ := h₂.2 X hX
    exact ⟨k₁ + k₂, by rw [Matrix.add_mul, trace_add, hk₁, hk₂, Int.cast_add]⟩⟩
  neg_mem' {β} h := ⟨h.1.neg, fun X hX ↦ by
    obtain ⟨k, hk⟩ := h.2 X hX; exact ⟨-k, by rw [Matrix.neg_mul, trace_neg, hk, Int.cast_neg]⟩⟩
theorem hermitianDualLattice_def (L : AddSubgroup (Matrix I I ℂ)) :
    (hermitianDualLattice L : Set (Matrix I I ℂ)) =
      {β | β.IsHermitian ∧ ∀ X ∈ L, ∃ k : ℤ, (β * X).trace = (k : ℂ)} := by rfl
theorem mem_hermitianDualLattice_iff {L : AddSubgroup (Matrix I I ℂ)} {β : Matrix I I ℂ} :
    β ∈ hermitianDualLattice L ↔ β.IsHermitian ∧ ∀ X ∈ L, ∃ k : ℤ, (β * X).trace = (k : ℂ) :=
  Iff.rfl
theorem hermitianDualLattice.isHermitian {L : AddSubgroup (Matrix I I ℂ)} {β : Matrix I I ℂ}
    (hβ : β ∈ hermitianDualLattice L) : β.IsHermitian := hβ.1

/-- Dual lattice of a congruence rescaling `(N : ℤ) • L`. -/
theorem mem_hermitianDualLattice_zsmul_iff (L : AddSubgroup (Matrix I I ℂ)) (N : ℤ)
    (β : Matrix I I ℂ) : β ∈ hermitianDualLattice ((N : ℤ) • L) ↔
      β.IsHermitian ∧ (N : ℤ) • β ∈ hermitianDualLattice L := by
  simp only [mem_hermitianDualLattice_iff]; constructor
  · rintro ⟨hβ, h⟩
    refine ⟨hβ, hβ.smul (isSelfAdjoint_iff.mpr (star_trivial N)), fun X hX ↦ ?_⟩
    obtain ⟨k, hk⟩ := h (N • X) (AddSubgroup.smul_mem_pointwise_smul X N L hX)
    exact ⟨k, by simpa only [← Int.cast_smul_eq_zsmul ℂ, Matrix.smul_mul, Matrix.mul_smul,
      trace_smul] using hk⟩
  · rintro ⟨hβ, _, h⟩; refine ⟨hβ, fun Y hY ↦ ?_⟩
    rw [AddSubgroup.mem_smul_pointwise_iff_exists] at hY
    obtain ⟨X, hX, rfl⟩ := hY; obtain ⟨k, hk⟩ := h X hX
    exact ⟨k, by simpa only [← Int.cast_smul_eq_zsmul ℂ, Matrix.smul_mul, Matrix.mul_smul,
      trace_smul] using hk⟩

/-- Positive congruence rescaling: `N ≥ 1` and `β ∈ L^∨` imply `N⁻¹ • β ∈ ((N : ℤ) • L)^∨`. -/
theorem inv_natCast_smul_mem_hermitianDualLattice_zsmul {L : AddSubgroup (Matrix I I ℂ)} {N : ℕ}
    (hN : 0 < N) {β : Matrix I I ℂ} (hβ : β ∈ hermitianDualLattice L) :
    ((N : ℂ)⁻¹ • β) ∈ hermitianDualLattice ((N : ℤ) • L) := by
  rw [mem_hermitianDualLattice_zsmul_iff]
  refine ⟨hβ.1.smul (isSelfAdjoint_iff.mpr (by simp)), ?_⟩
  rwa [show (N : ℤ) • ((N : ℂ)⁻¹ • β) = β by
    rw [← Int.cast_smul_eq_zsmul ℂ, Int.cast_natCast, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_smul]]

/-- General matrix congruence covariance on `hermitianDualLattice`. -/
theorem conjTranspose_mul_mul_mem_hermitianDualLattice {L L' : AddSubgroup (Matrix I I ℂ)}
    {A : Matrix I I ℂ} (hA : ∀ X ∈ L', A * X * Aᴴ ∈ L) {β : Matrix I I ℂ}
    (hβ : β ∈ hermitianDualLattice L) : Aᴴ * β * A ∈ hermitianDualLattice L' := by
  refine ⟨isHermitian_conjTranspose_mul_mul A hβ.1, fun X hX ↦ ?_⟩
  obtain ⟨k, hk⟩ := hβ.2 (A * X * Aᴴ) (hA X hX)
  exact ⟨k, by rw [← hk, trace_mul_comm (Aᴴ * β * A) X,
    PaperLib.Matrix.trace_mul_conjTranspose_mul_mul A X β, trace_mul_comm (A * X * Aᴴ) β]⟩

/-- Exact `GL I ℂ` congruence equivalence on `hermitianDualLattice`. -/
theorem conjTranspose_mul_mul_mem_hermitianDualLattice_iff [DecidableEq I]
    {L L' : AddSubgroup (Matrix I I ℂ)} (A : GL I ℂ) (h1 : ∀ X ∈ L', A.val * X * A.valᴴ ∈ L)
    (h2 : ∀ Y ∈ L, A⁻¹.val * Y * A⁻¹.valᴴ ∈ L') (β : Matrix I I ℂ) :
    A.valᴴ * β * A.val ∈ hermitianDualLattice L' ↔ β ∈ hermitianDualLattice L :=
  ⟨fun h ↦ (PaperLib.Matrix.inv_conjTranspose_mul_conjTranspose_mul_mul_inv A β) ▸
    conjTranspose_mul_mul_mem_hermitianDualLattice h2 h,
      conjTranspose_mul_mul_mem_hermitianDualLattice h1⟩
end LatticesAndDuals

section PSDCoercivityAndFiniteness

/-- For `Y₀.PosDef`, there exists `c > 0` such that `Y₀ - (c : ℂ) • 1` is positive definite. -/
theorem exists_pos_sub_smul_one_posDef {I : Type*} [Finite I] [DecidableEq I]
    {Y₀ : Matrix I I ℂ} (hY₀ : Y₀.PosDef) : ∃ c : ℝ, 0 < c ∧ (Y₀ - (c : ℂ) • 1).PosDef := by
  let f : ℝ → selfAdjoint (Matrix I I ℂ) := fun t ↦ ⟨Y₀ - (t : ℂ) • 1,
    Matrix.isHermitian_iff_isSelfAdjoint.mp (hY₀.isHermitian.sub
      (Matrix.isHermitian_one.smul (isSelfAdjoint_iff.mpr (Complex.conj_ofReal t))))⟩
  have hf : Continuous f := Continuous.subtype_mk (continuous_const.sub
    (continuous_matrix fun _ _ ↦ Complex.continuous_ofReal.smul continuous_const)) _
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    ((Matrix.isOpen_setOfPred_posDef_selfAdjoint (n := I) (𝕜 := ℂ)).preimage hf) 0
    (show (f 0 : Matrix I I ℂ).PosDef from by simpa [f] using hY₀)
  refine ⟨r / 2, half_pos hr, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; linarith

variable {I : Type*} [Fintype I]

/-- For positive-semidefinite `β, Y₀ : Matrix I I ℂ`, `0 ≤ (β * Y₀).trace.re` and `.im = 0`. -/
theorem re_trace_mul_nonneg_of_posSemidef {β Y₀ : Matrix I I ℂ} (hβ : β.PosSemidef)
    (hY₀ : Y₀.PosSemidef) : 0 ≤ (β * Y₀).trace.re ∧ (β * Y₀).trace.im = 0 := by
  classical
  refine ⟨?_, im_trace_mul_eq_zero_of_isHermitian hβ.isHermitian hY₀.isHermitian⟩
  let R : Matrix I I ℂ := CFC.sqrt Y₀
  have hRR : R * Rᴴ = Y₀ := by
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y₀)).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self Y₀ hY₀.nonneg
  rw [show (β * Y₀).trace = (Rᴴ * β * R).trace by
    rw [← hRR, ← Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc], Matrix.trace]
  simp only [diag_apply, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ ↦
    (RCLike.nonneg_iff.mp ((hβ.conjTranspose_mul_mul_same R).diag_nonneg)).1

/-- Trace pairing positivity for `β.PosSemidef` and `Y₀.PosDef`. -/
theorem re_trace_mul_nonneg_of_posSemidef_posDef {β Y₀ : Matrix I I ℂ} (hβ : β.PosSemidef)
    (hY₀ : Y₀.PosDef) : 0 ≤ (β * Y₀).trace.re ∧ (β * Y₀).trace.im = 0 :=
  re_trace_mul_nonneg_of_posSemidef hβ hY₀.posSemidef

/-- Uniform trace coercivity for `Y₀.PosDef`: `c * β.trace.re ≤ (β * Y₀).trace.re`. -/
theorem exists_pos_smul_trace_le_trace_mul {Y₀ : Matrix I I ℂ} (hY₀ : Y₀.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ β : Matrix I I ℂ, β.PosSemidef → c * β.trace.re ≤ (β * Y₀).trace.re := by
  classical
  obtain ⟨c, hc, hYc⟩ := exists_pos_sub_smul_one_posDef hY₀
  refine ⟨c, hc, fun β hβ ↦ ?_⟩
  have hnn := (re_trace_mul_nonneg_of_posSemidef_posDef hβ hYc).1
  rw [Matrix.mul_sub, trace_sub, Matrix.mul_smul, Matrix.mul_one, trace_smul,
    Complex.sub_re, smul_eq_mul, re_ofReal_mul] at hnn; linarith

/-- Entrywise bound for positive semidefinite complex matrices: `‖β i j‖ ≤ β.trace.re`. -/
theorem norm_entry_le_trace_of_posSemidef {β : Matrix I I ℂ} (hβ : β.PosSemidef) (i j : I) :
    ‖β i j‖ ≤ β.trace.re := by
  classical
  have hdiag : ∀ k : I, 0 ≤ (β k k).re ∧ (β k k).im = 0 :=
    fun k ↦ RCLike.nonneg_iff.mp (hβ.diag_nonneg)
  have htr : β.trace.re = ∑ k : I, (β k k).re := by simp [Matrix.trace, Complex.re_sum]
  by_cases hij : i = j
  · subst hij; rw [show β i i = ((β i i).re : ℂ) from Complex.ext rfl (hdiag i).2,
      norm_real, Real.norm_of_nonneg (hdiag i).1, htr]
    exact Finset.single_le_sum (fun k _ ↦ (hdiag k).1) (Finset.mem_univ i)
  · by_cases h0 : β i j = 0
    · rw [h0, norm_zero, htr]; exact Finset.sum_nonneg fun k _ ↦ (hdiag k).1
    · let r := ‖β i j‖; have hr : 0 < r := norm_pos_iff.mpr h0
      let v : I → ℂ := (β i j) • Pi.single i 1 - (r : ℂ) • Pi.single j 1
      have hv_nn : 0 ≤ (star v ⬝ᵥ (β *ᵥ v)).re :=
        (RCLike.nonneg_iff.mp (hβ.dotProduct_mulVec_nonneg v)).1
      have hji : β j i = star (β i j) := (congrFun (congrFun hβ.isHermitian.eq j) i).symm
      have hv_mul : ∀ k : I, (β *ᵥ v) k = β i j * β k i - (r : ℂ) * β k j := fun k ↦ by
        simp only [v, mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
          Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_zero, mul_one]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
      have hdot : star v ⬝ᵥ (β *ᵥ v) = star (β i j) * (β i j * β i i - (r : ℂ) * β i j) -
          (r : ℂ) * (β i j * β j i - (r : ℂ) * β j j) := by
        have hstar_r : star (r : ℂ) = (r : ℂ) := by simp
        simp only [dotProduct, Pi.star_apply, v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, star_sub,
          hstar_r, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, apply_ite star, star_zero,
          mul_ite, mul_zero, mul_one, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true, hv_mul]
      have hzz : star (β i j) * β i j = (r : ℂ) ^ 2 := by
        rw [Complex.star_def, mul_comm, mul_conj, normSq_eq_norm_sq, ofReal_pow]
      have hquad : star v ⬝ᵥ (β *ᵥ v) = ((r ^ 2 : ℝ) : ℂ) * (β i i - 2 * (r : ℂ) + β j j) := by
        rw [hdot, hji, ofReal_pow]; linear_combination (β i i - 2 * (r : ℂ)) * hzz
      have hre : (star v ⬝ᵥ (β *ᵥ v)).re = r ^ 2 * ((β i i).re - 2 * r + (β j j).re) := by
        rw [hquad, re_ofReal_mul]; simp
      have hpair : (β i i).re + (β j j).re ≤ ∑ k : I, (β k k).re := by
        simpa [Finset.sum_pair hij] using Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ ({i, j} : Finset I)) fun k _ _ ↦ (hdiag k).1
      rw [hre] at hv_nn; have hle2 : 2 * r ≤ (β i i).re + (β j j).re := by
        nlinarith [sq_pos_of_pos hr]
      rw [htr]; linarith

private lemma finite_int_abs_le (M : ℝ) : Set.Finite {k : ℤ | |(k : ℝ)| ≤ M} :=
  (Set.finite_Icc (Int.floor (-M)) (Int.ceil M)).subset fun (k : ℤ) (hk : |(k : ℝ)| ≤ M) ↦
    have := abs_le.mp hk; ⟨Int.floor_le_iff.mpr (by linarith), Int.le_ceil_iff.mpr (by linarith)⟩

/-- Finiteness of bounded-trace positive-semidefinite lattice points. -/
theorem finite_posSemidef_trace_le {d : ℕ} (bDual : Fin d → Matrix I I ℂ)
    (hb_ind : LinearIndependent ℝ bDual) {Y₀ : Matrix I I ℂ} (hY₀ : Y₀.PosDef) (C : ℝ) :
    Set.Finite {β ∈ AddSubgroup.closure (Set.range bDual) | β.PosSemidef ∧
      (β * Y₀).trace.re ≤ C} := by
  classical
  by_cases hI : IsEmpty I
  · exact Set.toFinite _
  obtain ⟨c₀, hc₀, hcoerc⟩ := exists_pos_smul_trace_le_trace_mul hY₀
  let T : (Fin d → ℝ) →ₗ[ℝ] (I → I → ℂ) :=
    { toFun := fun x i j ↦ ∑ k : Fin d, x k • bDual k i j
      map_add' := fun x y ↦ by ext i j; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by ext i j; simp [real_smul, mul_assoc, Finset.mul_sum] }
  have hT_inj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']; intro x hx
    exact funext ((Fintype.linearIndependent_iff.mp hb_ind) x <| by
      ext i j; simpa [T, Matrix.sum_apply, Matrix.smul_apply, real_smul] using
        congrFun (congrFun hx i) j)
  let e := LinearEquiv.ofInjective T hT_inj
  let SL : LinearMap.range T →L[ℝ] (Fin d → ℝ) :=
    ⟨e.symm.toLinearMap, e.symm.toLinearMap.continuous_of_finiteDimensional⟩
  let M := ‖SL‖ * max (C / c₀) 0; let φ : (Fin d → ℤ) → Matrix I I ℂ := fun n ↦ ∑ k, n k • bDual k
  refine ((Set.Finite.pi fun _ : Fin d ↦ finite_int_abs_le M).image φ).subset fun β ⟨hm, hp,
    hl⟩ ↦ ?_
  rw [← Submodule.span_int_eq_addSubgroupClosure, Submodule.mem_toAddSubgroup,
    Submodule.mem_span_range_iff_exists_fun] at hm
  obtain ⟨n, rfl⟩ := hm; refine ⟨n, fun k _ ↦ ?_, rfl⟩; let x : Fin d → ℝ := fun j ↦ (n j : ℝ)
  have hTx_eq : T x = fun i j ↦ (∑ k : Fin d, n k • bDual k) i j := by
    ext i j; simp [T, x, Matrix.sum_apply, Matrix.smul_apply, real_smul, ← Int.cast_smul_eq_zsmul ℂ]
  have hnorm_Tx : ‖T x‖ ≤ max (C / c₀) 0 := by
    rw [pi_norm_le_iff_of_nonneg (le_max_right _ _)]; intro i
    rw [pi_norm_le_iff_of_nonneg (le_max_right _ _)]; intro j; rw [congrFun (congrFun hTx_eq i) j]
    exact (norm_entry_le_trace_of_posSemidef hp i j).trans
      (((le_div_iff₀' hc₀).mpr ((hcoerc _ hp).trans hl)).trans (le_max_left _ _))
  calc |(n k : ℝ)| ≤ ‖x‖ := by simpa [x, Real.norm_eq_abs] using norm_le_pi_norm x k
    _ = ‖SL ⟨T x, ⟨x, rfl⟩⟩‖ := by rw [show SL ⟨T x, ⟨x, rfl⟩⟩ = x from e.symm_apply_apply x]
    _ ≤ ‖SL‖ * ‖T x‖ := SL.le_opNorm _
    _ ≤ M := mul_le_mul_of_nonneg_left hnorm_Tx (norm_nonneg SL)

theorem finite_hermitianDualLattice_posSemidef_trace_le {d : ℕ} {L : AddSubgroup (Matrix I I ℂ)}
    (bDual : Fin d → Matrix I I ℂ) (hb_ind : LinearIndependent ℝ bDual)
    (hsub : hermitianDualLattice L ≤ AddSubgroup.closure (Set.range bDual))
    {Y₀ : Matrix I I ℂ} (hY₀ : Y₀.PosDef) (C : ℝ) :
    Set.Finite {β ∈ hermitianDualLattice L | β.PosSemidef ∧ (β * Y₀).trace.re ≤ C} :=
  (finite_posSemidef_trace_le bDual hb_ind hY₀ C).subset fun _ ⟨h1, h2⟩ ↦ ⟨hsub h1, h2⟩
end PSDCoercivityAndFiniteness

/-! ### 3. Convergent Hermitian `q`-Expansions and `[0, 1]^d` Torus Inversion -/

section FourierExpansions
section Definitions
variable {I : Type*} [Fintype I] {V : Type*} [AddCommMonoid V] [TopologicalSpace V] [Module ℂ V]

/-- Convergent Hermitian `q`-expansion supported on PSD elements of `hermitianDualLattice L`. -/
def HasHermitianFourierExpansion (L : AddSubgroup (Matrix I I ℂ))
    (F : HermitianUpperHalfSpace I → V) (a : Matrix I I ℂ → V) : Prop :=
  (∀ β : Matrix I I ℂ, a β ≠ 0 → β ∈ hermitianDualLattice L ∧ β.PosSemidef) ∧
    ∀ Z : HermitianUpperHalfSpace I,
      HasSum (fun β : Matrix I I ℂ ↦ expTwoPiI ((β * Z.val).trace) • a β) (F Z)
theorem hasHermitianFourierExpansion_def (L : AddSubgroup (Matrix I I ℂ))
    (F : HermitianUpperHalfSpace I → V) (a : Matrix I I ℂ → V) :
    HasHermitianFourierExpansion L F a =
      ((∀ β : Matrix I I ℂ, a β ≠ 0 → β ∈ hermitianDualLattice L ∧ β.PosSemidef) ∧
        ∀ Z : HermitianUpperHalfSpace I,
          HasSum (fun β ↦ expTwoPiI ((β * Z.val).trace) • a β) (F Z)) := by rfl
theorem hasHermitianFourierExpansion_iff (L : AddSubgroup (Matrix I I ℂ))
    (F : HermitianUpperHalfSpace I → V) (a : Matrix I I ℂ → V) :
    HasHermitianFourierExpansion L F a ↔
      (∀ β : Matrix I I ℂ, a β ≠ 0 → β ∈ hermitianDualLattice L ∧ β.PosSemidef) ∧
        ∀ Z : HermitianUpperHalfSpace I,
          HasSum (fun β ↦ expTwoPiI ((β * Z.val).trace) • a β) (F Z) := Iff.rfl

/-- Unbounded Hermitian `q`-expansion supported on `hermitianDualLattice L`. -/
def HasHermitianUnboundedFourierExpansion (L : AddSubgroup (Matrix I I ℂ))
    (F : HermitianUpperHalfSpace I → V) (a : Matrix I I ℂ → V) : Prop :=
  (∀ β : Matrix I I ℂ, a β ≠ 0 → β ∈ hermitianDualLattice L) ∧
    ∀ Z : HermitianUpperHalfSpace I,
      HasSum (fun β : Matrix I I ℂ ↦ expTwoPiI ((β * Z.val).trace) • a β) (F Z)
theorem hasHermitianUnboundedFourierExpansion_def (L : AddSubgroup (Matrix I I ℂ))
    (F : HermitianUpperHalfSpace I → V) (a : Matrix I I ℂ → V) :
    HasHermitianUnboundedFourierExpansion L F a =
      ((∀ β : Matrix I I ℂ, a β ≠ 0 → β ∈ hermitianDualLattice L) ∧
        ∀ Z : HermitianUpperHalfSpace I,
          HasSum (fun β ↦ expTwoPiI ((β * Z.val).trace) • a β) (F Z)) := by rfl
theorem hasHermitianUnboundedFourierExpansion_iff (L : AddSubgroup (Matrix I I ℂ))
    (F : HermitianUpperHalfSpace I → V) (a : Matrix I I ℂ → V) :
    HasHermitianUnboundedFourierExpansion L F a ↔
      (∀ β : Matrix I I ℂ, a β ≠ 0 → β ∈ hermitianDualLattice L) ∧
        ∀ Z : HermitianUpperHalfSpace I,
          HasSum (fun β ↦ expTwoPiI ((β * Z.val).trace) • a β) (F Z) := Iff.rfl
theorem HasHermitianFourierExpansion.hasHermitianUnboundedFourierExpansion
    {L : AddSubgroup (Matrix I I ℂ)} {F : HermitianUpperHalfSpace I → V}
    {a : Matrix I I ℂ → V} (h : HasHermitianFourierExpansion L F a) :
    HasHermitianUnboundedFourierExpansion L F a := ⟨fun β hβ ↦ (h.1 β hβ).1, h.2⟩
end Definitions

/-- Cauchy convolution `∑_{β₁ + β₂ = β} a₁(β₁) a₂(β₂)` of Hermitian Fourier coefficient maps. -/
noncomputable def hermitianFourierConvolution {I : Type*}
    (a₁ a₂ : Matrix I I ℂ → ℂ) (β : Matrix I I ℂ) : ℂ :=
  ∑' p : {p : Matrix I I ℂ × Matrix I I ℂ // p.1 + p.2 = β}, a₁ p.1.1 * a₂ p.1.2
theorem hermitianFourierConvolution_def {I : Type*} (a₁ a₂ : Matrix I I ℂ → ℂ) :
    hermitianFourierConvolution a₁ a₂ = fun β ↦
      ∑' p : {p : Matrix I I ℂ × Matrix I I ℂ // p.1 + p.2 = β}, a₁ p.1.1 * a₂ p.1.2 := by rfl
@[simp, grind =]
theorem hermitianFourierConvolution_apply {I : Type*}
    (a₁ a₂ : Matrix I I ℂ → ℂ) (β : Matrix I I ℂ) : hermitianFourierConvolution a₁ a₂ β =
      ∑' p : {p : Matrix I I ℂ × Matrix I I ℂ // p.1 + p.2 = β}, a₁ p.1.1 * a₂ p.1.2 := by rfl

variable {I : Type*} [Fintype I]
theorem hasHermitianFourierExpansion_const (L : AddSubgroup (Matrix I I ℂ)) (c : ℂ) :
    HasHermitianFourierExpansion L (fun _ ↦ c) (fun β ↦ if β = 0 then c else 0) := by
  classical
  refine ⟨fun β hβ ↦ ?_, fun Z ↦ ?_⟩
  · have h0 : β = 0 := by by_contra hne; simp [hne] at hβ
    subst h0; exact ⟨(hermitianDualLattice L).zero_mem, PosSemidef.zero⟩
  · convert hasSum_ite_eq (0 : Matrix I I ℂ) c with β
    by_cases h0 : β = 0 <;> simp [h0, expTwoPiI_zero]

section LinearOps
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : AddSubgroup (Matrix I I ℂ)}
theorem hasHermitianFourierExpansion_add {F₁ F₂ : HermitianUpperHalfSpace I → V}
    {a₁ a₂ : Matrix I I ℂ → V} (h₁ : HasHermitianFourierExpansion L F₁ a₁)
    (h₂ : HasHermitianFourierExpansion L F₂ a₂) :
    HasHermitianFourierExpansion L (F₁ + F₂) (a₁ + a₂) :=
  ⟨fun β hβ ↦ by
    by_cases ha1 : a₁ β = 0
    · exact h₂.1 β fun h2 ↦ hβ (by simp [ha1, h2])
    · exact h₁.1 β ha1, fun Z ↦ ((h₁.2 Z).add (h₂.2 Z)).congr_fun fun β ↦ by simp [smul_add]⟩
theorem hasHermitianFourierExpansion_neg {F : HermitianUpperHalfSpace I → V}
    {a : Matrix I I ℂ → V} (h : HasHermitianFourierExpansion L F a) :
    HasHermitianFourierExpansion L (-F) (-a) :=
  ⟨fun β hβ ↦ h.1 β (by simpa using hβ), fun Z ↦ (h.2 Z).neg.congr_fun fun β ↦ by simp [smul_neg]⟩
theorem hasHermitianFourierExpansion_smul (c : ℂ) {F : HermitianUpperHalfSpace I → V}
    {a : Matrix I I ℂ → V} (h : HasHermitianFourierExpansion L F a) :
    HasHermitianFourierExpansion L (c • F) (c • a) :=
  ⟨fun β hβ ↦ h.1 β fun h0 ↦ hβ (by simp [h0]),
    fun Z ↦ ((h.2 Z).const_smul c).congr_fun fun β ↦ by dsimp only [Pi.smul_apply]; rw [smul_comm]⟩
end LinearOps

/-- Cauchy multiplication of normally convergent scalar Hermitian Fourier expansions. -/
theorem hasHermitianFourierExpansion_mul {L : AddSubgroup (Matrix I I ℂ)}
    {F₁ F₂ : HermitianUpperHalfSpace I → ℂ} {a₁ a₂ : Matrix I I ℂ → ℂ}
    (h₁ : HasHermitianFourierExpansion L F₁ a₁) (h₂ : HasHermitianFourierExpansion L F₂ a₂)
    (hs₁ : ∀ Z : HermitianUpperHalfSpace I, Summable fun β ↦ ‖expTwoPiI ((β * Z.val).trace) • a₁ β‖)
    (hs₂ : ∀ Z : HermitianUpperHalfSpace I,
      Summable fun β ↦ ‖expTwoPiI ((β * Z.val).trace) • a₂ β‖) :
    HasHermitianFourierExpansion L (F₁ * F₂) (hermitianFourierConvolution a₁ a₂) ∧
      ∀ Z : HermitianUpperHalfSpace I, Summable fun β ↦
        ‖expTwoPiI ((β * Z.val).trace) • hermitianFourierConvolution a₁ a₂ β‖ := by
  classical
  have hsupp : ∀ β, hermitianFourierConvolution a₁ a₂ β ≠ 0 →
      β ∈ hermitianDualLattice L ∧ β.PosSemidef := fun β hβ ↦ by
    by_contra hnot; apply hβ
    have hz : ∀ p : {p : Matrix I I ℂ × Matrix I I ℂ // p.1 + p.2 = β},
        a₁ p.1.1 * a₂ p.1.2 = 0 := fun ⟨⟨β₁, β₂⟩, hp⟩ ↦ by
      by_cases ha1 : a₁ β₁ = 0; · simp [ha1]
      by_cases ha2 : a₂ β₂ = 0; · simp [ha2]
      exact (hnot ⟨hp ▸ (hermitianDualLattice L).add_mem (h₁.1 β₁ ha1).1 (h₂.1 β₂ ha2).1,
        hp ▸ (h₁.1 β₁ ha1).2.add (h₂.1 β₂ ha2).2⟩).elim
    simp_rw [hermitianFourierConvolution_apply, hz, tsum_zero]
  have hconv : ∀ Z : HermitianUpperHalfSpace I,
      HasSum (fun β ↦ expTwoPiI ((β * Z.val).trace) • hermitianFourierConvolution a₁ a₂ β)
        (F₁ Z * F₂ Z) ∧ Summable (fun β ↦
          ‖expTwoPiI ((β * Z.val).trace) • hermitianFourierConvolution a₁ a₂ β‖) := fun Z ↦ by
    let f₁ : Matrix I I ℂ → ℂ := fun β ↦ expTwoPiI ((β * Z.val).trace) * a₁ β
    let f₂ : Matrix I I ℂ → ℂ := fun β ↦ expTwoPiI ((β * Z.val).trace) * a₂ β
    have hs1' : HasSum f₁ (F₁ Z) := by simpa [f₁, smul_eq_mul] using h₁.2 Z
    have hs2' : HasSum f₂ (F₂ Z) := by simpa [f₂, smul_eq_mul] using h₂.2 Z
    have hs1_norm : Summable fun β ↦ ‖f₁ β‖ := by simpa [f₁, smul_eq_mul] using hs₁ Z
    have hs2_norm : Summable fun β ↦ ‖f₂ β‖ := by simpa [f₂, smul_eq_mul] using hs₂ Z
    have hprod_sum := summable_mul_of_summable_norm hs1_norm hs2_norm
    have hprod_norm : Summable fun p : Matrix I I ℂ × Matrix I I ℂ ↦ ‖f₁ p.1 * f₂ p.2‖ :=
      summable_norm_iff.mpr hprod_sum
    let eqv := Equiv.sigmaFiberEquiv (fun p : Matrix I I ℂ × Matrix I I ℂ ↦ p.1 + p.2)
    let g : (Σ β : Matrix I I ℂ, {p : Matrix I I ℂ × Matrix I I ℂ // p.1 + p.2 = β}) → ℂ :=
      fun s ↦ f₁ s.2.1.1 * f₂ s.2.1.2
    have hsig_norm : Summable fun s ↦ ‖g s‖ := by
      rw [show (fun s ↦ ‖g s‖) = (fun p ↦ ‖f₁ p.1 * f₂ p.2‖) ∘ eqv from rfl, eqv.summable_iff]
      exact hprod_norm
    have hterm_eq : ∀ β, expTwoPiI ((β * Z.val).trace) • hermitianFourierConvolution a₁ a₂ β =
        ∑' p : {p : Matrix I I ℂ × Matrix I I ℂ // p.1 + p.2 = β}, f₁ p.1.1 * f₂ p.1.2 := fun β ↦ by
      rw [smul_eq_mul, hermitianFourierConvolution_apply, ← tsum_mul_left]
      refine tsum_congr fun ⟨⟨β₁, β₂⟩, hp⟩ ↦ ?_
      have hadd : (β * Z.val).trace = (β₁ * Z.val).trace + (β₂ * Z.val).trace := by
        rw [← hp, Matrix.add_mul, trace_add]
      simp only [f₁, f₂, hadd, expTwoPiI_add]; ring
    have houter := hsig_norm.of_norm.hasSum.sigma fun β ↦ (hprod_sum.subtype _).hasSum
    rw [show (∑' b : (β : Matrix I I ℂ) × {p : Matrix I I ℂ × Matrix I I ℂ // p.1 + p.2 = β},
        g b) = ∑' p : Matrix I I ℂ × Matrix I I ℂ, f₁ p.1 * f₂ p.2 from
        eqv.tsum_eq (fun p ↦ f₁ p.1 * f₂ p.2),
      (tsum_mul_tsum_of_summable_norm hs1_norm hs2_norm).symm, hs1'.tsum_eq, hs2'.tsum_eq]
      at houter
    refine ⟨houter.congr_fun hterm_eq, (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun β ↦ norm_tsum_le_tsum_norm (hprod_norm.subtype _)) hsig_norm.sigma).congr
      fun β ↦ congrArg norm (hterm_eq β).symm⟩
  exact ⟨⟨hsupp, fun Z ↦ (hconv Z).1⟩, fun Z ↦ (hconv Z).2⟩

end FourierExpansions

section TorusInversion

/-- Iterated unit-cube integral `∫_{x ∈ [0, 1]^d} f(x) dx` by induction on `d : ℕ`. -/
noncomputable def unitCubeIntegral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ∀ (d : ℕ), ((Fin d → ℝ) → V) → V
  | 0, f => f Fin.elim0
  | d + 1, f => ∫ t in (0 : ℝ)..1, unitCubeIntegral d (fun x : Fin d → ℝ ↦ f (Fin.cons t x))

@[simp]
theorem unitCubeIntegral_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : (Fin 0 → ℝ) → V) : unitCubeIntegral 0 f = f Fin.elim0 := by rfl

@[simp]
theorem unitCubeIntegral_succ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (d : ℕ) (f : (Fin (d + 1) → ℝ) → V) : unitCubeIntegral (d + 1) f =
      ∫ t in (0 : ℝ)..1, unitCubeIntegral d (fun x : Fin d → ℝ ↦ f (Fin.cons t x)) := by rfl

/-- Uniform norm bound for `unitCubeIntegral d` on `[0, 1]^d`. -/
theorem norm_unitCubeIntegral_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ∀ (d : ℕ) {f : (Fin d → ℝ) → V} {C : ℝ},
      (∀ x : Fin d → ℝ, (∀ k : Fin d, x k ∈ Set.Icc (0 : ℝ) 1) → ‖f x‖ ≤ C) →
      ‖unitCubeIntegral d f‖ ≤ C
  | 0, _, _, hf => hf Fin.elim0 fun k ↦ Fin.elim0 k
  | d + 1, f, C, hf => by
      rw [unitCubeIntegral_succ]
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := C) (f := fun t ↦ unitCubeIntegral d (fun x ↦ f (Fin.cons t x))) fun t ht ↦ by
          rw [Set.uIoc_of_le zero_le_one] at ht
          exact norm_unitCubeIntegral_le d fun x hx ↦ hf _ (Fin.cases ⟨ht.1.le, ht.2⟩ hx)

private lemma intervalIntegral_expTwoPiI_intCast_mul (k : ℤ) :
    (∫ t in (0 : ℝ)..1, expTwoPiI ((k : ℂ) * (t : ℂ))) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp [expTwoPiI_zero]
  · have hc : (2 * Real.pi * I * (k : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero, hk]
    rw [show (fun t : ℝ ↦ expTwoPiI ((k : ℂ) * (t : ℂ))) =
        fun t : ℝ ↦ exp ((2 * Real.pi * I * (k : ℂ)) * (t : ℂ)) by
          ext t; rw [expTwoPiI_def]; ring_nf, integral_exp_mul_complex hc]
    have h1 : exp (2 * Real.pi * I * (k : ℂ)) = 1 := by
      simpa [expTwoPiI_def] using expTwoPiI_intCast k
    simp [hk, h1]

/-- Swapping `unitCubeIntegral d` with an absolutely convergent character series over `[0, 1]^d`. -/
theorem unitCubeIntegral_tsum_expTwoPiI {ι V : Type*} [Countable ι]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] :
    ∀ (d : ℕ) (r : ι → Fin d → ℤ) (c : ι → V), Summable (fun i ↦ ‖c i‖) →
      unitCubeIntegral d (fun x : Fin d → ℝ ↦
        ∑' i : ι, (∏ k : Fin d, expTwoPiI ((r i k : ℂ) * (x k : ℂ))) • c i) =
        ∑' i : ι, (if ∀ k : Fin d, r i k = 0 then c i else 0)
  | 0, _, _, _ => by simp
  | d + 1, r, c, hsum => by
      rw [unitCubeIntegral_succ]
      have hinner : ∀ t : ℝ, unitCubeIntegral d (fun x : Fin d → ℝ ↦ ∑' i : ι,
          (∏ k : Fin (d + 1), expTwoPiI
            ((r i k : ℂ) * (((Fin.cons t x : Fin (d + 1) → ℝ) k : ℝ) : ℂ))) • c i) =
          ∑' i : ι, expTwoPiI ((r i 0 : ℂ) * (t : ℂ)) •
            (if ∀ k : Fin d, r i k.succ = 0 then c i else 0) := fun t ↦ by
        let c' : ι → V := fun i ↦ expTwoPiI ((r i 0 : ℂ) * (t : ℂ)) • c i
        have hfun : (fun x : Fin d → ℝ ↦ ∑' i : ι, (∏ k : Fin (d + 1), expTwoPiI
            ((r i k : ℂ) * (((Fin.cons t x : Fin (d + 1) → ℝ) k : ℝ) : ℂ))) • c i) =
            fun x ↦ ∑' i, (∏ k : Fin d, expTwoPiI ((r i k.succ : ℂ) * (x k : ℂ))) • c' i := by
          ext x; refine tsum_congr fun i ↦ ?_
          rw [Fin.prod_univ_succ]; dsimp [c']; rw [smul_smul, mul_comm]; simp
        rw [hfun, unitCubeIntegral_tsum_expTwoPiI d (fun i k ↦ r i k.succ) c'
          (hsum.congr fun i ↦ by
            symm; dsimp [c']
            rw [norm_smul, show ((r i 0 : ℂ) * (t : ℂ)) = (((r i 0 : ℝ) * t : ℝ) : ℂ) by
              push_cast; ring, norm_expTwoPiI_ofReal, one_mul])]
        exact tsum_congr fun i ↦ by by_cases h0 : ∀ k : Fin d, r i k.succ = 0 <;> simp [c', h0]
      simp_rw [hinner]
      let w : ι → V := fun i ↦ if ∀ k : Fin d, r i k.succ = 0 then c i else 0
      let f : ι → C(ℝ, V) := fun i ↦ ⟨fun t ↦ expTwoPiI ((r i 0 : ℂ) * (t : ℂ)) • w i,
        ((by simp_rw [expTwoPiI_def]; exact continuous_exp.comp (by fun_prop)
          : Continuous fun t : ℝ ↦ expTwoPiI ((r i 0 : ℂ) * (t : ℂ)))).smul continuous_const⟩
      have hbound : Summable fun i : ι ↦
          ‖(f i).restrict (⟨Set.uIcc 0 1, isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖ := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hsum
        rw [ContinuousMap.norm_le _ (norm_nonneg _)]; intro t
        change ‖expTwoPiI ((r i 0 : ℂ) * (t.1 : ℂ)) • w i‖ ≤ ‖c i‖
        rw [norm_smul, show ((r i 0 : ℂ) * (t.1 : ℂ)) = (((r i 0 : ℝ) * t.1 : ℝ) : ℂ) by
          push_cast; ring, norm_expTwoPiI_ofReal, one_mul]
        dsimp [w]; split_ifs <;> simp [norm_nonneg]
      change (∫ t in (0 : ℝ)..1, ∑' i : ι, f i t) = _
      rw [← (intervalIntegral.hasSum_intervalIntegral_of_summable_norm hbound).tsum_eq]
      refine tsum_congr fun i ↦ ?_
      change (∫ t in (0 : ℝ)..1, expTwoPiI ((r i 0 : ℂ) * (t : ℂ)) • w i) = _
      rw [show (∫ t in (0 : ℝ)..1, expTwoPiI ((r i 0 : ℂ) * (t : ℂ)) • w i) =
          (∫ t in (0 : ℝ)..1, expTwoPiI ((r i 0 : ℂ) * (t : ℂ))) • w i by
        rw [intervalIntegral, intervalIntegral, integral_smul_const _ (w i),
          integral_smul_const _ (w i), ← sub_smul], intervalIntegral_expTwoPiI_intCast_mul]
      by_cases h0 : r i 0 = 0 <;> by_cases hsucc : ∀ k : Fin d, r i k.succ = 0 <;>
        simp [w, h0, hsucc, Fin.forall_fin_succ]

private lemma linearIndependent_of_trace_dual_pair {I : Type*} [Fintype I] {d : ℕ}
    {b bDual : Fin d → Matrix I I ℂ}
    (hpair : ∀ j k : Fin d, (bDual j * b k).trace = if j = k then 1 else 0) :
    LinearIndependent ℝ bDual := by
  rw [Fintype.linearIndependent_iff]; intro c hc j
  have htr : ((∑ k : Fin d, c k • bDual k) * b j).trace = 0 := by
    rw [hc, Matrix.zero_mul, trace_zero]
  rw [Matrix.sum_mul, trace_sum] at htr; simp only [Matrix.smul_mul, trace_smul] at htr
  rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hpair k j, hk])
    (fun hj ↦ (hj (Finset.mem_univ j)).elim)] at htr
  simpa [hpair j j, real_smul] using htr

/-- A real linear combination of Hermitian matrices is Hermitian. -/
theorem isHermitian_sum_real_smul {I : Type*} {d : ℕ} (b : Fin d → Matrix I I ℂ)
    (hb : ∀ k : Fin d, (b k).IsHermitian) (x : Fin d → ℝ) :
    (∑ k : Fin d, (x k : ℂ) • b k).IsHermitian := by
  rw [show ∑ k : Fin d, (x k : ℂ) • b k = ∑ k : Fin d, x k • b k from
    Finset.sum_congr rfl fun k _ ↦ (Complex.coe_smul (x k) (b k)).symm]
  exact (hermitianMatrixSubmodule I).sum_mem fun k _ ↦ Submodule.smul_mem _ _ (hb k)

section InversionTheorems
variable {I : Type*} [Fintype I] {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [CompleteSpace V] {L : AddSubgroup (Matrix I I ℂ)}

/-- `[0, 1]^d` torus Fourier inversion formula. -/
theorem hermitianFourierInversion (b bDual : Fin d → Matrix I I ℂ)
    (hb_herm : ∀ k : Fin d, (b k).IsHermitian)
    (hpair : ∀ j k : Fin d, (bDual j * b k).trace = if j = k then 1 else 0)
    (hLdual : hermitianDualLattice L = AddSubgroup.closure (Set.range bDual))
    {F : HermitianUpperHalfSpace I → V} {a : Matrix I I ℂ → V}
    (hF : HasHermitianUnboundedFourierExpansion L F a) (Z₀ : HermitianUpperHalfSpace I)
    (hsZ₀ : Summable fun β : Matrix I I ℂ ↦ ‖expTwoPiI ((β * Z₀.val).trace) • a β‖)
    {β₀ : Matrix I I ℂ} (hβ₀ : β₀ ∈ hermitianDualLattice L) :
    unitCubeIntegral d (fun x : Fin d → ℝ ↦
      expTwoPiI (-(β₀ * (∑ k : Fin d, (x k : ℂ) • b k)).trace) •
        F (Z₀.vaddHermitian (∑ k : Fin d, (x k : ℂ) • b k)
          (isHermitian_sum_real_smul b hb_herm x))) =
      expTwoPiI ((β₀ * Z₀.val).trace) • a β₀ := by
  classical
  let φ : (Fin d → ℤ) → Matrix I I ℂ := fun m ↦ ∑ j : Fin d, m j • bDual j
  have hφ_inj : Function.Injective φ := fun m₁ m₂ hm ↦ by
    have hdiff : ∑ j : Fin d, ((m₁ j - m₂ j : ℤ) : ℝ) • bDual j = 0 := by
      rw [← sub_eq_zero.mpr hm]; simp only [φ, ← Finset.sum_sub_distrib, ← sub_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; ext p q; simp [real_smul, zsmul_eq_mul]
    have hzero :=
      (Fintype.linearIndependent_iff.mp (linearIndependent_of_trace_dual_pair hpair)) _ hdiff
    ext j; exact sub_eq_zero.mp (Int.cast_eq_zero.mp (hzero j))
  have hmem_φ : ∀ β ∈ hermitianDualLattice L, ∃ m : Fin d → ℤ, φ m = β := fun β hβ ↦ by
    rwa [hLdual, ← Submodule.span_int_eq_addSubgroupClosure, Submodule.mem_toAddSubgroup,
      Submodule.mem_span_range_iff_exists_fun] at hβ
  obtain ⟨m₀, hm₀⟩ := hmem_φ β₀ hβ₀
  let c : (Fin d → ℤ) → V := fun m ↦ expTwoPiI ((φ m * Z₀.val).trace) • a (φ m)
  have hφ_trace_b : ∀ (m : Fin d → ℤ) (k : Fin d), (φ m * b k).trace = (m k : ℂ) := fun m k ↦ by
    simp only [φ, Matrix.sum_mul, trace_sum, ← Int.cast_smul_eq_zsmul ℂ, Matrix.smul_mul,
      trace_smul]
    rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hpair j k, hj])
      (fun hk ↦ (hk (Finset.mem_univ k)).elim)]; simp [hpair k k]
  have hfun_eq : (fun x : Fin d → ℝ ↦
      expTwoPiI (-(β₀ * (∑ k : Fin d, (x k : ℂ) • b k)).trace) •
        F (Z₀.vaddHermitian (∑ k : Fin d, (x k : ℂ) • b k)
          (isHermitian_sum_real_smul b hb_herm x))) =
      fun x : Fin d → ℝ ↦ ∑' m : Fin d → ℤ,
        (∏ k : Fin d, expTwoPiI (((m k - m₀ k : ℤ) : ℂ) * (x k : ℂ))) • c m := by
    ext x; let H := ∑ k : Fin d, (x k : ℂ) • b k
    let Zx := Z₀.vaddHermitian H (isHermitian_sum_real_smul b hb_herm x)
    let g : Matrix I I ℂ → V :=
      fun β ↦ expTwoPiI (-(β₀ * H).trace) • (expTwoPiI ((β * Zx.val).trace) • a β)
    have hsupp : Function.support g ⊆ Set.range φ := fun β hβ ↦
      hmem_φ β (hF.1 β fun h0 ↦ hβ (by simp [g, h0]))
    rw [← ((hF.2 Zx).const_smul (expTwoPiI (-(β₀ * H).trace))).tsum_eq]
    change ∑' β, g β = _
    rw [← tsum_subtype_eq_of_support_subset hsupp,
      ← (Equiv.ofInjective φ hφ_inj).tsum_eq (fun s ↦ g s.1)]
    refine tsum_congr fun m ↦ ?_
    have htr_m : (φ m * Zx.val).trace =
      (φ m * Z₀.val).trace + ∑ k : Fin d, (x k : ℂ) * (m k : ℂ) := by
      simp only [Zx, HermitianUpperHalfSpace.val_vaddHermitian, H, Matrix.mul_add, trace_add,
        Matrix.mul_sum, trace_sum, Matrix.mul_smul, trace_smul, smul_eq_mul, hφ_trace_b]
    have htr_0 : -(β₀ * H).trace = ∑ k : Fin d, -(x k : ℂ) * (m₀ k : ℂ) := by
      rw [← hm₀]; simp only [H, Matrix.mul_sum, trace_sum, Matrix.mul_smul, trace_smul, smul_eq_mul,
        hφ_trace_b, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hexp_prod : ∀ (s : Finset (Fin d)) (h : Fin d → ℂ),
        expTwoPiI (∑ k ∈ s, h k) = ∏ k ∈ s, expTwoPiI (h k) := fun s h ↦ by
      induction s using Finset.induction_on with
      | empty => simp [expTwoPiI_zero]
      | insert k s hk ih => rw [Finset.sum_insert hk, Finset.prod_insert hk, expTwoPiI_add, ih]
    dsimp [g]; rw [Equiv.ofInjective_apply, smul_smul, ← expTwoPiI_add, htr_0, htr_m,
      add_left_comm, ← Finset.sum_add_distrib, expTwoPiI_add, hexp_prod, mul_comm, smul_smul]
    congr 1; congr 1; exact Finset.prod_congr rfl fun k _ ↦ by congr 1; push_cast; ring
  rw [hfun_eq, unitCubeIntegral_tsum_expTwoPiI d (fun m k ↦ m k - m₀ k) c
    (hsZ₀.comp_injective hφ_inj), tsum_eq_single m₀]
  · simp [c, hm₀]
  · intro m hm; simp [show ¬ ∀ k : Fin d, m k - m₀ k =
    0 from fun h ↦ hm (funext fun k ↦ sub_eq_zero.mp (h k))]

/-- Uniqueness of Hermitian Fourier coefficients (`a₁ = a₂`). -/
theorem hermitianFourierCoeff_unique (b bDual : Fin d → Matrix I I ℂ)
    (hb_herm : ∀ k : Fin d, (b k).IsHermitian)
    (hpair : ∀ j k : Fin d, (bDual j * b k).trace = if j = k then 1 else 0)
    (hLdual : hermitianDualLattice L = AddSubgroup.closure (Set.range bDual))
    {F₁ F₂ : Matrix.HermitianUpperHalfSpace I → V} {a₁ a₂ : Matrix I I ℂ → V}
    (h₁ : HasHermitianUnboundedFourierExpansion L F₁ a₁)
    (h₂ : HasHermitianUnboundedFourierExpansion L F₂ a₂) (Z₀ : Matrix.HermitianUpperHalfSpace I)
    (hs₁ : Summable fun β : Matrix I I ℂ ↦ ‖Complex.expTwoPiI ((β * Z₀.val).trace) • a₁ β‖)
    (hs₂ : Summable fun β : Matrix I I ℂ ↦ ‖Complex.expTwoPiI ((β * Z₀.val).trace) • a₂ β‖)
    (heq : F₁ = F₂) : a₁ = a₂ := by
  subst heq; ext β
  by_cases hβ : β ∈ hermitianDualLattice L
  · exact smul_right_injective V (Complex.expTwoPiI_ne_zero _)
      ((hermitianFourierInversion b bDual hb_herm hpair hLdual h₁ Z₀ hs₁ hβ).symm.trans
        (hermitianFourierInversion b bDual hb_herm hpair hLdual h₂ Z₀ hs₂ hβ))
  · have ha1 : a₁ β = 0 := by by_contra hne; exact hβ (h₁.1 β hne)
    have ha2 : a₂ β = 0 := by by_contra hne; exact hβ (h₂.1 β hne)
    rw [ha1, ha2]

end InversionTheorems
end TorusInversion

/-! ### 4. Congruence-Level Hermitian Koecher Principle and Strip Boundedness -/

section GaussianTransvectionAndKoecher

private lemma quadForm_im_zero_of_isHermitian {I : Type*} [Fintype I]
    {β : Matrix I I ℂ} (hβ : β.IsHermitian) (w : I → ℂ) : (star w ⬝ᵥ (β *ᵥ w)).im = 0 :=
  Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hβ.star_dotProduct_mulVec_comm w w)

private lemma abs_floor_div_sub_lt {M : ℕ} (hM : 0 < M) (r : ℝ) :
    |(Int.floor ((M : ℝ) * r) : ℝ) / M - r| < 1 / M := by
  have hM0 : (0 : ℝ) < M := by positivity
  rw [show (Int.floor ((M : ℝ) * r) : ℝ) / M - r = ((Int.floor ((M : ℝ) * r) : ℝ) - M * r) / M by
      field_simp [hM0.ne'], abs_div, abs_of_pos hM0]
  refine div_lt_div_of_pos_right ?_ hM0
  rw [abs_sub_comm, show (M : ℝ) * r - (Int.floor ((M : ℝ) * r) : ℝ) = Int.fract ((M : ℝ) * r)
    from rfl, abs_of_nonneg (Int.fract_nonneg _)]
  exact Int.fract_lt_one _

/-- If Hermitian `β : Matrix I I ℂ` fails `PosSemidef`, its quadratic form is strictly negative
at some Gaussian-integer vector `u : I → GaussianInt`. -/
theorem exists_gaussianInt_dotProduct_mulVec_re_neg {I : Type*} [Fintype I]
    {β : Matrix I I ℂ} (hβ : β.IsHermitian) (hnot : ¬ β.PosSemidef) :
    ∃ u : I → GaussianInt, (star (fun k ↦ (u k : ℂ)) ⬝ᵥ (β *ᵥ (fun k ↦ (u k : ℂ)))).re < 0 := by
  classical
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hnot; push Not at hnot
  obtain ⟨z, hz⟩ := hnot hβ
  have hre_neg : (star z ⬝ᵥ (β *ᵥ z)).re < 0 := by
    by_contra hge; push Not at hge
    exact hz (RCLike.nonneg_iff.mpr ⟨hge, quadForm_im_zero_of_isHermitian hβ z⟩)
  let q : (I → ℂ) → ℝ := fun w ↦ (star w ⬝ᵥ (β *ᵥ w)).re
  have hq_cont : Continuous q := by dsimp [q, dotProduct, mulVec]; fun_prop
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt hq_cont continuous_const) z hre_neg
  obtain ⟨M₀, hMlt⟩ := exists_nat_one_div_lt (half_pos hδ)
  let M : ℕ := M₀ + 1
  let u : I → GaussianInt :=
    fun k ↦ ⟨Int.floor ((M : ℝ) * (z k).re), Int.floor ((M : ℝ) * (z k).im)⟩
  let w : I → ℂ := fun k ↦ ((M : ℂ)⁻¹) * (u k : ℂ)
  have hw_ball : dist w z < δ := by
    have hcoord : ∀ a : ℝ, |(Int.floor ((M : ℝ) * a) : ℝ) / M - a| < δ / 2 := fun a ↦
      (abs_floor_div_sub_lt (Nat.succ_pos M₀) a).trans (by simpa [M] using hMlt)
    rw [dist_pi_lt_iff hδ]; intro k; rw [Complex.dist_eq]
    have hre : |(w k - z k).re| < δ / 2 := by
      simpa [w, u, div_eq_inv_mul] using hcoord (z k).re
    have him : |(w k - z k).im| < δ / 2 := by
      simpa [w, u, div_eq_inv_mul] using hcoord (z k).im
    exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by linarith)
  have hqw : q w < 0 := hball hw_ball
  have hscale : q w =
    (M : ℝ)⁻¹ ^ 2 * (star (fun k ↦ (u k : ℂ)) ⬝ᵥ (β *ᵥ (fun k ↦ (u k : ℂ)))).re := by
    change (star (((M : ℂ)⁻¹) • (fun k ↦ (u k : ℂ))) ⬝ᵥ
      (β *ᵥ (((M : ℂ)⁻¹) • (fun k ↦ (u k : ℂ))))).re = _
    rw [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      Complex.star_def, Complex.conj_inv, Complex.conj_natCast, ← mul_assoc,
      show ((M : ℂ)⁻¹ * (M : ℂ)⁻¹) =
        (((M : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
  rw [hscale] at hqw; refine ⟨u, ?_⟩
  by_contra hnn; push Not at hnn; exact absurd (mul_nonneg (sq_nonneg (M : ℝ)⁻¹) hnn) hqw.not_ge

private lemma vecMulVec_mul_vecMulVec_eq_zero {I R : Type*} [Fintype I] [CommRing R]
    {u v : I → R} (huv : v ⬝ᵥ u = 0) : vecMulVec u v * vecMulVec u v = 0 := by
  refine Matrix.ext fun i j ↦ ?_; simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.zero_apply]
  have hsum : (∑ k : I, u i * v k * (u k * v j)) = u i * (v ⬝ᵥ u) * v j := by
    simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum, huv, mul_zero, zero_mul]

section TransvectionDefs
variable {I : Type*} [DecidableEq I]

/-- Rank-`1` Gaussian-integer congruence transvection `1 + (m * N) • (u ⊗ wᴴ)` over `ℤ[i]`. -/
def gaussianTransvectionInt (N : ℕ) (m : ℤ) (u w : I → GaussianInt) : Matrix I I GaussianInt :=
  1 + ((m * (N : ℤ) : ℤ) : GaussianInt) • vecMulVec u (star w)
theorem gaussianTransvectionInt_def (N : ℕ) (m : ℤ) (u w : I → GaussianInt) :
    gaussianTransvectionInt N m u w =
      1 + ((m * (N : ℤ) : ℤ) : GaussianInt) • vecMulVec u (star w) := by rfl

/-- Complex realization of `gaussianTransvectionInt N m u w` inside `Matrix I I ℂ`. -/
noncomputable def gaussianTransvection (N : ℕ) (m : ℤ) (u w : I → GaussianInt) : Matrix I I ℂ :=
  (gaussianTransvectionInt N m u w).map GaussianInt.toComplex
theorem gaussianTransvection_def (N : ℕ) (m : ℤ) (u w : I → GaussianInt) :
    gaussianTransvection N m u w = (gaussianTransvectionInt N m u w).map GaussianInt.toComplex := by
      rfl
theorem gaussianTransvection_eq (N : ℕ) (m : ℤ) (u w : I → GaussianInt) :
    gaussianTransvection N m u w = 1 + ((m * (N : ℤ) : ℤ) : ℂ) •
      vecMulVec (fun k ↦ (u k : ℂ)) (fun k ↦ star (w k : ℂ)) := by
  ext i j; by_cases hij : i = j <;> simp [gaussianTransvection, gaussianTransvectionInt,
    vecMulVec_apply, GaussianInt.toComplex_star, hij]

/-- Congruence level condition `A ≡ 1 [mod N]` over `ℤ[i]`. -/
theorem gaussianTransvectionInt_sub_one_mod (N : ℕ) (m : ℤ) (u w : I → GaussianInt) (i j : I) :
    ∃ r : GaussianInt,
      gaussianTransvectionInt N m u w i j - (1 : Matrix I I GaussianInt) i j =
        (N : GaussianInt) * r :=
  ⟨(m : GaussianInt) * (u i * star (w j)), by
    simp [gaussianTransvectionInt, vecMulVec_apply]; ring⟩

/-- Determinant `det (gaussianTransvectionInt N m u w) = 1` whenever `star w ⬝ᵥ u = 0`. -/
theorem det_gaussianTransvectionInt [Fintype I] (N : ℕ) (m : ℤ)
    {u w : I → GaussianInt} (hwu : star w ⬝ᵥ u = 0) :
    (gaussianTransvectionInt N m u w).det = 1 := by
  let c : GaussianInt := ((m * (N : ℤ) : ℤ) : GaussianInt)
  let Cmat : Matrix I (Fin 1) GaussianInt := Matrix.of fun i _ ↦ (c • u) i
  let Rmat : Matrix (Fin 1) I GaussianInt := Matrix.of fun _ j ↦ star w j
  have hmul : c • vecMulVec u (star w) = Cmat * Rmat := Matrix.ext fun i j ↦ by
    simp [Cmat, Rmat, Matrix.mul_apply, vecMulVec_apply, smul_eq_mul]; ring
  have hRC : Rmat * Cmat = Matrix.of fun _ _ : Fin 1 ↦ c * (star w ⬝ᵥ u) := Matrix.ext fun _ _ ↦ by
    simp only [Cmat, Rmat, Matrix.mul_apply, Matrix.of_apply, dotProduct, Finset.mul_sum,
      Pi.smul_apply, smul_eq_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [gaussianTransvectionInt_def, hmul, det_one_add_mul_comm, hRC, hwu, mul_zero]; simp

private lemma gaussianTransvection_mul_neg [Fintype I] (N : ℕ) (m : ℤ)
    {u w : I → GaussianInt} (hwu : star w ⬝ᵥ u = 0) :
    gaussianTransvection N m u w * gaussianTransvection N (-m) u w = 1 := by
  have hwuC : (fun k ↦ star (w k : ℂ)) ⬝ᵥ (fun k ↦ (u k : ℂ)) = 0 := by
    simpa [dotProduct, GaussianInt.toComplex_star] using congrArg GaussianInt.toComplex hwu
  let E : Matrix I I ℂ := vecMulVec (fun k ↦ (u k : ℂ)) (fun k ↦ star (w k : ℂ))
  have hE2 : E * E = 0 := vecMulVec_mul_vecMulVec_eq_zero hwuC
  rw [gaussianTransvection_eq, gaussianTransvection_eq]
  change (1 + ((m * (N : ℤ) : ℤ) : ℂ) • E) * (1 + ((-m * (N : ℤ) : ℤ) : ℂ) • E) = 1
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, hE2, smul_zero, add_zero]
  rw [add_assoc (1 : Matrix I I ℂ), ← add_smul]; push_cast; simp

/-- `gaussianTransvection N m u w` bundled in `GL I ℂ` whenever `star w ⬝ᵥ u = 0`. -/
noncomputable def gaussianTransvectionGL [Fintype I] (N : ℕ) (m : ℤ)
    (u w : I → GaussianInt) (hwu : star w ⬝ᵥ u = 0) : GL I ℂ where
  val := gaussianTransvection N m u w
  inv := gaussianTransvection N (-m) u w
  val_inv := gaussianTransvection_mul_neg N m hwu
  inv_val := by simpa only [neg_neg] using gaussianTransvection_mul_neg N (-m) hwu
@[simp, grind =]
theorem coe_gaussianTransvectionGL [Fintype I] (N : ℕ) (m : ℤ) (u w : I → GaussianInt)
    (hwu : star w ⬝ᵥ u = 0) :
    (gaussianTransvectionGL N m u w hwu : Matrix I I ℂ) = gaussianTransvection N m u w := by rfl
@[grind =]
theorem coe_inv_gaussianTransvectionGL [Fintype I] (N : ℕ) (m : ℤ) (u w : I → GaussianInt)
    (hwu : star w ⬝ᵥ u = 0) :
    (((gaussianTransvectionGL N m u w hwu)⁻¹ : GL I ℂ) : Matrix I I ℂ) =
      gaussianTransvection N (-m) u w := by rfl

private lemma trace_conjTranspose_transvection_mul [Fintype I] (c : ℝ) (u w : I → ℂ)
    (β : Matrix I I ℂ) : let E := vecMulVec u (star w); let A := (1 : Matrix I I ℂ) + (c : ℂ) • E
    (Aᴴ * β * A).trace = β.trace + (c : ℂ) * (Eᴴ * β + β * E).trace +
      ((c ^ 2 : ℝ) : ℂ) * ((star w ⬝ᵥ w) * (star u ⬝ᵥ (β *ᵥ u))) := by
  intro E A
  have hEHE : Eᴴ * β * E = (star u ⬝ᵥ (β *ᵥ u)) • vecMulVec w (star w) := by
    ext i j; simp only [E, Matrix.mul_apply, conjTranspose_apply, vecMulVec_apply,
      Matrix.smul_apply,
      smul_eq_mul, dotProduct, mulVec, Pi.star_apply, star_mul, star_star, Finset.sum_mul,
      Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  have htr_EHE : (Eᴴ * β * E).trace = (star w ⬝ᵥ w) * (star u ⬝ᵥ (β *ᵥ u)) := by
    rw [hEHE, trace_smul, smul_eq_mul, mul_comm]; congr 1
    simp [Matrix.trace, vecMulVec_apply, dotProduct, mul_comm]
  rw [show Aᴴ = 1 + (c : ℂ) • Eᴴ by simp [A, conjTranspose_add, conjTranspose_smul]]
  have hmat : (1 + (c : ℂ) • Eᴴ) * β * (1 + (c : ℂ) • E) =
      β + (c : ℂ) • (Eᴴ * β + β * E) + ((c : ℂ) * (c : ℂ)) • (Eᴴ * β * E) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]; abel
  rw [hmat, trace_add, trace_add, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, htr_EHE]
  push_cast; ring
end TransvectionDefs
end GaussianTransvectionAndKoecher

/-! ### 5. Levi Rescalings, Koecher Principle, Strip Boundedness, Subring Closure, and Witnesses -/

section LeviRescaling
variable {I : Type*} [Fintype I] [DecidableEq I]
private lemma gl_conj_inv_conj (A : GL I ℂ) (M : Matrix I I ℂ) :
    A.valᴴ * ((A⁻¹.val)ᴴ * M * A⁻¹.val) * A.val = M := by
  simpa using PaperLib.Matrix.inv_conjTranspose_mul_conjTranspose_mul_mul_inv A⁻¹ M
private def glConjEquiv (A : GL I ℂ) : Matrix I I ℂ ≃ Matrix I I ℂ where
  toFun β := (A⁻¹.val)ᴴ * β * A⁻¹.val
  invFun γ := A.valᴴ * γ * A.val
  left_inv β := PaperLib.Matrix.inv_conjTranspose_mul_conjTranspose_mul_mul_inv A⁻¹ β
  right_inv γ := PaperLib.Matrix.inv_conjTranspose_mul_conjTranspose_mul_mul_inv A γ
private lemma trace_glConjEquiv_leviAct (A : GL I ℂ) (Z : HermitianUpperHalfSpace I)
    (β : Matrix I I ℂ) :
    (glConjEquiv A β * (hermitianLeviAct A Z).val).trace = (β * Z.val).trace := by
  dsimp [glConjEquiv]
  rw [val_hermitianLeviAct, trace_mul_comm ((A⁻¹.val)ᴴ * β * A⁻¹.val),
    ← PaperLib.Matrix.trace_mul_conjTranspose_mul_mul A.val Z.val ((A⁻¹.val)ᴴ * β * A⁻¹.val),
    gl_conj_inv_conj A β, trace_mul_comm Z.val β]

section LeviActs
variable {V : Type*} [AddCommMonoid V] [TopologicalSpace V] [Module ℂ V]
  {L L' : AddSubgroup (Matrix I I ℂ)}

/-- Levi rescaling `Z ↦ A * Z * Aᴴ` on unbounded Hermitian Fourier expansions. -/
theorem hasHermitianUnboundedFourierExpansion_leviAct (A : GL I ℂ)
    (hL : ∀ X ∈ L', A.val * X * A.valᴴ ∈ L) {F : HermitianUpperHalfSpace I → V}
    {a : Matrix I I ℂ → V} (hF : HasHermitianUnboundedFourierExpansion L F a) :
    HasHermitianUnboundedFourierExpansion L' (fun Z ↦ F (hermitianLeviAct A Z))
      (fun β ↦ a ((A⁻¹.val)ᴴ * β * A⁻¹.val)) := by
  refine ⟨fun β hβ ↦ ?_, fun Z ↦ ?_⟩
  · have hcon := conjTranspose_mul_mul_mem_hermitianDualLattice hL (hF.1 _ hβ)
    rwa [gl_conj_inv_conj A β] at hcon
  · refine (((glConjEquiv A).hasSum_iff).mpr (hF.2 (hermitianLeviAct A Z))).congr_fun fun β ↦ ?_
    dsimp [glConjEquiv]; rw [← trace_glConjEquiv_leviAct A Z β]; rfl

/-- Levi rescaling `Z ↦ A * Z * Aᴴ` on PSD-supported Hermitian Fourier expansions. -/
theorem hasHermitianFourierExpansion_leviAct (A : GL I ℂ)
    (hL : ∀ X ∈ L', A.val * X * A.valᴴ ∈ L) {F : HermitianUpperHalfSpace I → V}
    {a : Matrix I I ℂ → V} (hF : HasHermitianFourierExpansion L F a) :
    HasHermitianFourierExpansion L' (fun Z ↦ F (hermitianLeviAct A Z))
      (fun β ↦ a ((A⁻¹.val)ᴴ * β * A⁻¹.val)) := by
  have hub :=
    hasHermitianUnboundedFourierExpansion_leviAct A hL hF.hasHermitianUnboundedFourierExpansion
  refine ⟨fun β hβ ↦ ⟨hub.1 β hβ, ?_⟩, hub.2⟩
  have hpsd := (hF.1 _ hβ).2.conjTranspose_mul_mul_same A.val
  rwa [gl_conj_inv_conj A β] at hpsd

/-- Right-conjugate Levi rescaling `Z ↦ A⁻¹ * Z * (A⁻¹)ᴴ` shifts `a(β) ↦ a(Aᴴ * β * A)`. -/
theorem hasHermitianFourierExpansion_leviAct_inv (A : GL I ℂ)
    (hL : ∀ X ∈ L', A⁻¹.val * X * A⁻¹.valᴴ ∈ L) {F : HermitianUpperHalfSpace I → V}
    {a : Matrix I I ℂ → V} (hF : HasHermitianFourierExpansion L F a) :
    HasHermitianFourierExpansion L' (fun Z ↦ F (hermitianLeviAct A⁻¹ Z))
      (fun β ↦ a (A.valᴴ * β * A.val)) := by
  simpa using hasHermitianFourierExpansion_leviAct A⁻¹ hL hF

/-- `conjGL A` (`Z ↦ Aᴴ * Z * A`) shifts Hermitian Fourier expansions
`a(β) ↦ a(A⁻¹ * β * (A⁻¹)ᴴ)`. -/
theorem hasHermitianFourierExpansion_conjGL (A : GL I ℂ)
    (hL : ∀ X ∈ L', A.valᴴ * X * A.val ∈ L) {F : HermitianUpperHalfSpace I → V}
    {a : Matrix I I ℂ → V} (hF : HasHermitianFourierExpansion L F a) :
    HasHermitianFourierExpansion L' (fun Z ↦ F (HermitianUpperHalfSpace.conjGL A Z))
      (fun β ↦ a (A⁻¹.val * β * A⁻¹.valᴴ)) := by
  let Aconj : GL I ℂ := ⟨A.valᴴ, A⁻¹.valᴴ,
    by rw [← conjTranspose_mul, Units.inv_mul, conjTranspose_one],
    by rw [← conjTranspose_mul, Units.mul_inv, conjTranspose_one]⟩
  have heq_act : ∀ Z, HermitianUpperHalfSpace.conjGL A Z =
      hermitianLeviAct Aconj Z := fun Z ↦ by
    ext1; simp [Aconj, conjTranspose_conjTranspose]
  have hL' : ∀ X ∈ L', Aconj.val * X * Aconj.valᴴ ∈ L := fun X hX ↦ by
    simpa [Aconj, conjTranspose_conjTranspose] using hL X hX
  simpa [heq_act, Aconj, conjTranspose_conjTranspose] using
    hasHermitianFourierExpansion_leviAct Aconj hL' hF
end LeviActs
end LeviRescaling

section KoecherAndStrip

/-- **Congruence-level Hermitian Koecher principle** (`2 ≤ Fintype.card I`, `N ≥ 1`). -/
theorem hermitianKoecher_of_cong_invariance {I : Type*} [Fintype I] [DecidableEq I]
    (hcard : 2 ≤ Fintype.card I) {N : ℕ} (hN : 0 < N)
    {d : ℕ} {L : AddSubgroup (Matrix I I ℂ)} (b bDual : Fin d → Matrix I I ℂ)
    (hb_herm : ∀ k : Fin d, (b k).IsHermitian)
    (hpair : ∀ j k : Fin d, (bDual j * b k).trace = if j = k then 1 else 0)
    (hLdual : hermitianDualLattice L = AddSubgroup.closure (Set.range bDual))
    (hL_pres : ∀ (u w : I → GaussianInt) (_hwu : star w ⬝ᵥ u = 0) (m : ℤ) (X : Matrix I I ℂ),
      X ∈ L → gaussianTransvection N m u w * X * (gaussianTransvection N m u w)ᴴ ∈ L)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {F : HermitianUpperHalfSpace I → V} {a : Matrix I I ℂ → V}
    (hF : HasHermitianUnboundedFourierExpansion L F a)
    (hs : ∀ Z : HermitianUpperHalfSpace I, Summable fun β ↦ ‖expTwoPiI ((β * Z.val).trace) • a β‖)
    (hinv : ∀ (u w : I → GaussianInt) (hwu : star w ⬝ᵥ u = 0) (m : ℤ)
      (Z : HermitianUpperHalfSpace I),
      F (hermitianLeviAct (gaussianTransvectionGL N m u w hwu) Z) = F Z) :
    ∀ β : Matrix I I ℂ, a β ≠ 0 → β.PosSemidef := by
  intro β₀ ha0; by_contra hnot
  have hβ₀_herm : β₀.IsHermitian := (hF.1 β₀ ha0).1
  obtain ⟨u, hu_neg⟩ := exists_gaussianInt_dotProduct_mulVec_re_neg hβ₀_herm hnot
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    simp [show (fun k : I ↦ (u k : ℂ)) = 0 from funext fun k ↦ by simp [h0]] at hu_neg
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu_ne
  have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨j₀, hj₀⟩ := exists_ne i₀
  let w : I → GaussianInt := star (u j₀) • Pi.single i₀ 1 - star (u i₀) • Pi.single j₀ 1
  have hwu : star w ⬝ᵥ u = 0 := by
    have hs1 : ∀ (c : GaussianInt) (k : I),
        (∑ x : I, star ((c • Pi.single k (1 : GaussianInt) : I → GaussianInt) x) * u x) =
          star c * u k := fun c k ↦ by
      rw [Finset.sum_eq_single k (fun x _ hx ↦ by simp [hx])
        (fun hk ↦ (hk (Finset.mem_univ k)).elim)]; simp
    simp only [w, dotProduct, Pi.sub_apply, Pi.star_apply, star_sub, sub_mul,
      Finset.sum_sub_distrib, hs1, star_star]; ring
  have hw_ne : w ≠ 0 := fun h0 ↦ hi₀ (by simpa [w, hj₀] using congrFun h0 j₀)
  let uC : I → ℂ := fun k ↦ (u k : ℂ); let wC : I → ℂ := fun k ↦ (w k : ℂ)
  have hwC_ne : wC ≠ 0 := fun h0 ↦
    hw_ne (funext fun k ↦ GaussianInt.toComplex_inj.mp (by simpa [wC] using congrFun h0 k))
  have hww_pos : 0 < (star wC ⬝ᵥ wC).re := by
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hwC_ne
    have hre : (star wC ⬝ᵥ wC).re = ∑ k : I, ‖wC k‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [mul_comm, mul_conj, normSq_eq_norm_sq, ofReal_re]
    exact hre ▸ lt_of_lt_of_le (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hk₀))
      (Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖wC k‖) (Finset.mem_univ k₀))
  have ha_eq : ∀ m : ℤ, a ((gaussianTransvectionGL N m u w hwu).valᴴ * β₀ *
      (gaussianTransvectionGL N m u w hwu).val) = a β₀ := fun m ↦ by
    let A := gaussianTransvectionGL N m u w hwu
    have hs_shift : Summable fun β : Matrix I I ℂ ↦
        ‖expTwoPiI ((β * HermitianUpperHalfSpace.imagOne.val).trace) •
          a ((A⁻¹.val)ᴴ * β * A⁻¹.val)‖ :=
      (((glConjEquiv A).summable_iff).mpr (hs (hermitianLeviAct A .imagOne))).congr fun β ↦ by
        dsimp [glConjEquiv]; rw [← trace_glConjEquiv_leviAct A _ β]; rfl
    have hβ' := congrFun (hermitianFourierCoeff_unique b bDual hb_herm hpair hLdual
      (hasHermitianUnboundedFourierExpansion_leviAct A (fun X hX ↦ hL_pres u w hwu m X hX) hF) hF
      .imagOne hs_shift (hs .imagOne) (funext (hinv u w hwu m))) (A.valᴴ * β₀ * A.val)
    exact (PaperLib.Matrix.inv_conjTranspose_mul_conjTranspose_mul_mul_inv A β₀ ▸ hβ').symm
  let Z₀ : HermitianUpperHalfSpace I := .imagOne
  let S : ℝ := ∑' β : Matrix I I ℂ, ‖expTwoPiI ((β * Z₀.val).trace) • a β‖
  have hle_S : ∀ m : ℤ, ‖expTwoPiI (((gaussianTransvectionGL N m u w hwu).valᴴ * β₀ *
      (gaussianTransvectionGL N m u w hwu).val * Z₀.val).trace) • a β₀‖ ≤ S := fun m ↦ by
    rw [← ha_eq m]; exact (hs Z₀).le_tsum _ (fun _ _ ↦ norm_nonneg _)
  let E := vecMulVec uC (star wC); let c₀ := β₀.trace.re
  let c₁ := (N : ℝ) * (Eᴴ * β₀ + β₀ * E).trace.re
  let c₂ := (N : ℝ) ^ 2 * ((star wC ⬝ᵥ wC).re * (star uC ⬝ᵥ (β₀ *ᵥ uC)).re)
  have hc₂_neg : c₂ < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg hww_pos hu_neg)
  have him_prod : (star wC ⬝ᵥ wC).im = 0 := by
    simp only [dotProduct, Complex.im_sum, Pi.star_apply, Complex.mul_im]
    exact Finset.sum_eq_zero fun k _ ↦ by simp; ring
  have hnorm_eq : ∀ m : ℕ, ‖expTwoPiI (((gaussianTransvectionGL N (m : ℤ) u w hwu).valᴴ *
      β₀ * (gaussianTransvectionGL N (m : ℤ) u w hwu).val * Z₀.val).trace) • a β₀‖ =
      Real.exp (-2 * Real.pi * (c₀ + c₁ * m + c₂ * m ^ 2)) * ‖a β₀‖ := fun m ↦ by
    rw [norm_smul, norm_expTwoPiI]; congr 1; congr 1; congr 1
    have hAm :
        (gaussianTransvectionGL N (m : ℤ) u w hwu).val = 1 + (((m : ℝ) * N : ℝ) : ℂ) • E := by
      rw [coe_gaussianTransvectionGL, gaussianTransvection_eq]; congr 1; congr 1; push_cast; rfl
    have htr_re : ((gaussianTransvectionGL N (m : ℤ) u w hwu).valᴴ * β₀ *
        (gaussianTransvectionGL N (m : ℤ) u w hwu).val).trace.re = c₀ + c₁ * m + c₂ * m ^ 2 := by
      rw [hAm, trace_conjTranspose_transvection_mul ((m : ℝ) * N) uC wC β₀]
      have hprod_re : ((star wC ⬝ᵥ wC) * (star uC ⬝ᵥ (β₀ *ᵥ uC))).re =
          (star wC ⬝ᵥ wC).re * (star uC ⬝ᵥ (β₀ *ᵥ uC)).re := by
        rw [Complex.mul_re, him_prod, quadForm_im_zero_of_isHermitian hβ₀_herm uC]; ring
      simp only [Complex.add_re, re_ofReal_mul, hprod_re, c₀, c₁, c₂]; ring
    rw [HermitianUpperHalfSpace.val_imagOne, Matrix.mul_smul, Matrix.mul_one,
      trace_smul, smul_eq_mul, I_mul_im, htr_re]
  have hquad_bot : Tendsto (fun m : ℕ ↦ c₀ + c₁ * m + c₂ * m ^ 2) atTop atBot := by
    rw [show (fun m : ℕ ↦ c₀ + c₁ * (m : ℝ) + c₂ * m ^ 2) = fun m : ℕ ↦ m * (c₁ + c₂ * m) + c₀ from
      by ext m; ring]
    exact Filter.Tendsto.atBot_add (Filter.Tendsto.atTop_mul_atBot₀ tendsto_natCast_atTop_atTop
      (Filter.Tendsto.add_atBot tendsto_const_nhds (Filter.Tendsto.const_mul_atTop_of_neg hc₂_neg
        tendsto_natCast_atTop_atTop))) tendsto_const_nhds
  obtain ⟨m, hm⟩ := ((((Real.tendsto_exp_atTop.comp (hquad_bot.const_mul_atBot_of_neg
    (mul_neg_of_neg_of_pos (by norm_num : (-2 : ℝ) < 0) Real.pi_pos))).atTop_mul_const
    (norm_pos_iff.mpr ha0))).eventually_gt_atTop S).exists
  dsimp only [Function.comp_apply] at hm
  have hle := hle_S (m : ℤ); rw [hnorm_eq m] at hle; linarith

/-- Boundedness on vertical Hermitian strips `{Z : Z.hermitianIm - Y₀ ≥ 0}` for all `Y₀ > 0`. -/
def IsBoundedOnHermitianStrip {I : Type*} [Fintype I] {V : Type*} [NormedAddCommGroup V]
    (F : HermitianUpperHalfSpace I → V) : Prop :=
  ∀ Y₀ : Matrix I I ℂ, Y₀.PosDef →
    ∃ C : ℝ, ∀ Z : HermitianUpperHalfSpace I, (Z.val.hermitianIm - Y₀).PosSemidef → ‖F Z‖ ≤ C
theorem isBoundedOnHermitianStrip_def {I : Type*} [Fintype I] {V : Type*} [NormedAddCommGroup V]
    (F : HermitianUpperHalfSpace I → V) : IsBoundedOnHermitianStrip F =
      ∀ Y₀ : Matrix I I ℂ, Y₀.PosDef → ∃ C : ℝ, ∀ Z : HermitianUpperHalfSpace I,
        (Z.val.hermitianIm - Y₀).PosSemidef → ‖F Z‖ ≤ C := by rfl
theorem isBoundedOnHermitianStrip_iff {I : Type*} [Fintype I] {V : Type*} [NormedAddCommGroup V]
    (F : HermitianUpperHalfSpace I → V) : IsBoundedOnHermitianStrip F ↔
      ∀ Y₀ : Matrix I I ℂ, Y₀.PosDef → ∃ C : ℝ, ∀ Z : HermitianUpperHalfSpace I,
        (Z.val.hermitianIm - Y₀).PosSemidef → ‖F Z‖ ≤ C := Iff.rfl

private lemma posSemidef_vecMulVec_self {I : Type*} [Finite I] (v : I → ℂ) :
    (vecMulVec v (star v)).PosSemidef := by
  cases nonempty_fintype I
  refine posSemidef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; simp [vecMulVec_apply, mul_comm], fun z ↦ ?_⟩
  have hdot :
      star z ⬝ᵥ (vecMulVec v (star v) *ᵥ z) = star (star v ⬝ᵥ z) * (star v ⬝ᵥ z) := by
    simp only [dotProduct, mulVec, vecMulVec_apply, star_sum, star_mul, Finset.mul_sum,
      Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp only [Pi.star_apply, star_star]; ring
  exact hdot ▸ star_mul_self_nonneg _

/-- Strip-boundedness criterion for arbitrary `I` (including `Fintype.card I = 1`). -/
theorem hermitianFourier_posSemidef_of_bounded {I : Type*} [Fintype I] {d : ℕ}
    {L : AddSubgroup (Matrix I I ℂ)} (b bDual : Fin d → Matrix I I ℂ)
    (hb_herm : ∀ k : Fin d, (b k).IsHermitian)
    (hpair : ∀ j k : Fin d, (bDual j * b k).trace = if j = k then 1 else 0)
    (hLdual : hermitianDualLattice L = AddSubgroup.closure (Set.range bDual))
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {F : HermitianUpperHalfSpace I → V} {a : Matrix I I ℂ → V}
    (hF : HasHermitianUnboundedFourierExpansion L F a)
    (hs : ∀ Z : HermitianUpperHalfSpace I, Summable fun β ↦ ‖expTwoPiI ((β * Z.val).trace) • a β‖)
    (hbdd : IsBoundedOnHermitianStrip F) : ∀ β : Matrix I I ℂ, a β ≠ 0 → β.PosSemidef := by
  classical
  intro β₀ ha0; have hβ₀_herm : β₀.IsHermitian := (hF.1 β₀ ha0).1
  obtain ⟨C, hC⟩ := hbdd 1 PosDef.one
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨hβ₀_herm, fun v ↦ ?_⟩
  refine RCLike.nonneg_iff.mpr ⟨?_, quadForm_im_zero_of_isHermitian hβ₀_herm v⟩
  rw [RCLike.re_to_complex]; by_contra hlt; push Not at hlt
  let P := vecMulVec v (star v); have hP : P.PosSemidef := posSemidef_vecMulVec_self v
  let Y : ℕ → Matrix I I ℂ := fun n ↦ 1 + (n : ℝ) • P
  have hY_pos : ∀ n : ℕ, (Y n).PosDef := fun n ↦ .add_posSemidef .one (hP.smul (Nat.cast_nonneg n))
  let Z : ℕ → HermitianUpperHalfSpace I := fun n ↦ .ofIsHermitianUpperHalf <| by
    rw [isHermitianUpperHalf_iff, hermitianIm_I_smul, (hY_pos n).isHermitian.hermitianRe]
    exact hY_pos n
  have hZ_strip : ∀ (n : ℕ) (x : Fin d → ℝ), ((Z n).vaddHermitian (∑ k : Fin d, (x k : ℂ) • b k)
      (isHermitian_sum_real_smul b hb_herm x)).val.hermitianIm - 1 = (n : ℝ) • P := fun n x ↦ by
    rw [HermitianUpperHalfSpace.val_vaddHermitian, hermitianIm_add,
      (isHermitian_sum_real_smul b hb_herm x).hermitianIm, add_zero]
    dsimp [Z]; rw [HermitianUpperHalfSpace.val_ofIsHermitianUpperHalf, hermitianIm_I_smul,
      (hY_pos n).isHermitian.hermitianRe]; simp [Y]
  have hbound : ∀ n : ℕ, ‖expTwoPiI ((β₀ * (Z n).val).trace) • a β₀‖ ≤ C := fun n ↦ by
    rw [← hermitianFourierInversion b bDual hb_herm hpair hLdual hF (Z n) (hs (Z n)) (hF.1 β₀ ha0)]
    refine norm_unitCubeIntegral_le d fun x _ ↦ ?_
    rw [norm_smul, norm_expTwoPiI, show (-(β₀ * ∑ k : Fin d, (x k : ℂ) • b k).trace).im = 0 by
      rw [neg_im, im_trace_mul_eq_zero_of_isHermitian hβ₀_herm
        (isHermitian_sum_real_smul b hb_herm x), neg_zero], mul_zero, Real.exp_zero, one_mul]
    exact hC _ (by rw [hZ_strip n x]; exact hP.smul (Nat.cast_nonneg n))
  have htr_P : (β₀ * P).trace = star v ⬝ᵥ (β₀ *ᵥ v) := by
    simp only [P, Matrix.trace, diag_apply, Matrix.mul_apply, vecMulVec_apply,
      dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hnorm_n : ∀ n : ℕ, ‖expTwoPiI ((β₀ * (Z n).val).trace) • a β₀‖ =
      Real.exp (-2 * Real.pi * (β₀.trace.re + n * (star v ⬝ᵥ (β₀ *ᵥ v)).re)) * ‖a β₀‖ := fun n ↦ by
    rw [norm_smul, norm_expTwoPiI]; congr 1; congr 1; congr 1
    rw [show (Z n).val = Complex.I • Y n from HermitianUpperHalfSpace.val_ofIsHermitianUpperHalf _,
      Matrix.mul_smul, trace_smul, smul_eq_mul, I_mul_im]
    simp [Y, Matrix.mul_add, trace_add, trace_smul, real_smul, htr_P]
  obtain ⟨n, hn⟩ := ((((Real.tendsto_exp_atTop.comp ((Filter.Tendsto.add_atBot
    (tendsto_const_nhds (x := β₀.trace.re))
    (Filter.Tendsto.atTop_mul_const_of_neg hlt tendsto_natCast_atTop_atTop)).const_mul_atBot_of_neg
    (mul_neg_of_neg_of_pos (by norm_num : (-2 : ℝ) < 0) Real.pi_pos))).atTop_mul_const
    (norm_pos_iff.mpr ha0))).eventually_gt_atTop C).exists
  dsimp only [Function.comp_apply] at hn; have hle := hbound n; rw [hnorm_n n] at hle; linarith
end KoecherAndStrip

section SubringAndFinTwoWitness

/-- Convolution of `R`-valued PSD-supported Fourier coefficients stays in `R : Subring ℂ`. -/
theorem hermitianFourierConvolution_mem_subring {I : Type*} [Fintype I] {d : ℕ}
    {L : AddSubgroup (Matrix I I ℂ)} (bDual : Fin d → Matrix I I ℂ)
    (hb_ind : LinearIndependent ℝ bDual)
    (hsub : hermitianDualLattice L ≤ AddSubgroup.closure (Set.range bDual))
    (R : Subring ℂ) {F₁ F₂ : HermitianUpperHalfSpace I → ℂ} {a₁ a₂ : Matrix I I ℂ → ℂ}
    (h₁ : HasHermitianFourierExpansion L F₁ a₁) (h₂ : HasHermitianFourierExpansion L F₂ a₂)
    (ha₁ : ∀ β, a₁ β ∈ R) (ha₂ : ∀ β, a₂ β ∈ R) (β : Matrix I I ℂ) :
    hermitianFourierConvolution a₁ a₂ β ∈ R := by
  classical
  have hfin :=
    finite_hermitianDualLattice_posSemidef_trace_le bDual hb_ind hsub PosDef.one β.trace.re
  let P : Type _ := {p : Matrix I I ℂ × Matrix I I ℂ // p.1 + p.2 = β}
  let ψ : Matrix I I ℂ → P := fun β₁ ↦ ⟨(β₁, β - β₁), add_sub_cancel β₁ β⟩
  have hS_fin : {p : P | a₁ p.1.1 * a₂ p.1.2 ≠ 0}.Finite := by
    refine (hfin.image ψ).subset fun ⟨⟨β₁, β₂⟩, hp⟩ hne ↦ ?_
    have h1 := h₁.1 β₁ (left_ne_zero_of_mul hne); have h2 := h₂.1 β₂ (right_ne_zero_of_mul hne)
    have hnn2 : 0 ≤ β₂.trace.re := by
      simpa using (re_trace_mul_nonneg_of_posSemidef_posDef h2.2 .one).1
    have hle : (β₁ * (1 : Matrix I I ℂ)).trace.re ≤ β.trace.re := by
      rw [Matrix.mul_one, ← hp, trace_add, Complex.add_re]; linarith
    exact ⟨β₁, ⟨h1.1, h1.2, hle⟩, Subtype.ext (Prod.ext rfl (by dsimp [ψ]; rw [← hp]; abel))⟩
  rw [hermitianFourierConvolution_apply, tsum_eq_sum (s := hS_fin.toFinset)]
  · exact R.sum_mem fun p _ ↦ R.mul_mem (ha₁ p.1.1) (ha₂ p.1.2)
  · intro p hp; by_contra hne; exact hp (hS_fin.mem_toFinset.mpr hne)

/-- `R`-subring closure predicate for normally convergent `R`-coefficient Hermitian expansions. -/
def HasHermitianSubringFourierExpansion {I : Type*} [Fintype I]
    (L : AddSubgroup (Matrix I I ℂ)) (R : Subring ℂ) (F : HermitianUpperHalfSpace I → ℂ) : Prop :=
  ∃ a : Matrix I I ℂ → ℂ, HasHermitianFourierExpansion L F a ∧
    (∀ Z : HermitianUpperHalfSpace I, Summable fun β ↦ ‖expTwoPiI ((β * Z.val).trace) • a β‖) ∧
    (∀ β, a β ∈ R)
theorem hasHermitianSubringFourierExpansion_def {I : Type*} [Fintype I]
    (L : AddSubgroup (Matrix I I ℂ)) (R : Subring ℂ) (F : HermitianUpperHalfSpace I → ℂ) :
    HasHermitianSubringFourierExpansion L R F = (∃ a : Matrix I I ℂ → ℂ,
      HasHermitianFourierExpansion L F a ∧
        (∀ Z : HermitianUpperHalfSpace I, Summable fun β ↦ ‖expTwoPiI ((β * Z.val).trace) • a β‖) ∧
        (∀ β, a β ∈ R)) := by rfl
theorem hasHermitianSubringFourierExpansion_iff {I : Type*} [Fintype I]
    (L : AddSubgroup (Matrix I I ℂ)) (R : Subring ℂ) (F : HermitianUpperHalfSpace I → ℂ) :
    HasHermitianSubringFourierExpansion L R F ↔ (∃ a : Matrix I I ℂ → ℂ,
      HasHermitianFourierExpansion L F a ∧
        (∀ Z : HermitianUpperHalfSpace I, Summable fun β ↦ ‖expTwoPiI ((β * Z.val).trace) • a β‖) ∧
        (∀ β, a β ∈ R)) := Iff.rfl

/-- `R`-subring closure of normally convergent Hermitian Fourier expansions. -/
theorem hermitianFourier_subring_closed {I : Type*} [Fintype I] {d : ℕ}
    {L : AddSubgroup (Matrix I I ℂ)} (bDual : Fin d → Matrix I I ℂ)
    (hb_ind : LinearIndependent ℝ bDual)
    (hsub : hermitianDualLattice L ≤ AddSubgroup.closure (Set.range bDual)) (R : Subring ℂ) :
    (∀ c ∈ R, HasHermitianSubringFourierExpansion L R (fun _ ↦ c)) ∧
    (∀ {F₁ F₂}, HasHermitianSubringFourierExpansion L R F₁ →
      HasHermitianSubringFourierExpansion L R F₂ →
      HasHermitianSubringFourierExpansion L R (F₁ + F₂)) ∧
    (∀ {F}, HasHermitianSubringFourierExpansion L R F →
      HasHermitianSubringFourierExpansion L R (-F)) ∧
    (∀ {c : ℂ} {F}, c ∈ R → HasHermitianSubringFourierExpansion L R F →
      HasHermitianSubringFourierExpansion L R (c • F)) ∧
    (∀ {F₁ F₂}, HasHermitianSubringFourierExpansion L R F₁ →
      HasHermitianSubringFourierExpansion L R F₂ →
      HasHermitianSubringFourierExpansion L R (F₁ * F₂)) := by
  classical
  refine ⟨fun c hc ↦ ⟨fun β ↦ if β = 0 then c else 0, hasHermitianFourierExpansion_const L c,
    fun Z ↦ ((hasSum_ite_eq (0 : Matrix I I ℂ) ‖c‖).congr_fun fun β ↦ by
      by_cases h0 : β = 0 <;> simp [h0, expTwoPiI_zero]).summable,
    fun β ↦ by by_cases h0 : β = 0 <;> simp [h0, hc, R.zero_mem]⟩,
    fun ⟨a₁, h₁, hs₁, ha₁⟩ ⟨a₂, h₂, hs₂, ha₂⟩ ↦ ⟨a₁ + a₂, hasHermitianFourierExpansion_add h₁ h₂,
      fun Z ↦ Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun β ↦ by rw [Pi.add_apply, smul_add]; exact norm_add_le _ _) ((hs₁ Z).add (hs₂ Z)),
      fun β ↦ R.add_mem (ha₁ β) (ha₂ β)⟩,
    fun ⟨a, h, hs, ha⟩ ↦ ⟨-a, hasHermitianFourierExpansion_neg h,
      fun Z ↦ (hs Z).congr fun β ↦ by simp [norm_neg], fun β ↦ R.neg_mem (ha β)⟩,
    fun {c} _ hc ⟨a, h, hs, ha⟩ ↦ ⟨c • a, hasHermitianFourierExpansion_smul c h,
      fun Z ↦ ((hs Z).mul_left ‖c‖).congr fun β ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, norm_mul]; ring,
      fun β ↦ R.mul_mem hc (ha β)⟩,
    fun ⟨a₁, h₁, hs₁, ha₁⟩ ⟨a₂, h₂, hs₂, ha₂⟩ ↦ by
      obtain ⟨hmul, hsmul⟩ := hasHermitianFourierExpansion_mul h₁ h₂ hs₁ hs₂
      exact ⟨hermitianFourierConvolution a₁ a₂, hmul, hsmul,
        hermitianFourierConvolution_mem_subring bDual hb_ind hsub R h₁ h₂ ha₁ ha₂⟩⟩

/-- Standard Gaussian-integer Hermitian lattice `M_I(ℤ[i]) ∩ Herm_I(ℂ)`. -/
def stdHermitianLattice (I : Type*) : AddSubgroup (Matrix I I ℂ) where
  carrier := {X | X.IsHermitian ∧ ∀ i j : I, ∃ g : GaussianInt, X i j = (g : ℂ)}
  zero_mem' := ⟨Matrix.isHermitian_zero, fun _ _ ↦ ⟨0, by simp⟩⟩
  add_mem' {X Y} hX hY := ⟨hX.1.add hY.1, fun i j ↦ by
    obtain ⟨gx, hx⟩ := hX.2 i j; obtain ⟨gy, hy⟩ := hY.2 i j
    exact ⟨gx + gy, by simp [hx, hy, GaussianInt.toComplex_add]⟩⟩
  neg_mem' {X} hX := ⟨hX.1.neg, fun i j ↦ by
    obtain ⟨gx, hx⟩ := hX.2 i j; exact ⟨-gx, by simp [hx, GaussianInt.toComplex_neg]⟩⟩

theorem stdHermitianLattice_def (I : Type*) :
    (stdHermitianLattice I : Set (Matrix I I ℂ)) =
      {X | X.IsHermitian ∧ ∀ i j : I, ∃ g : GaussianInt, X i j = (g : ℂ)} := by rfl

theorem mem_stdHermitianLattice_iff {I : Type*} {X : Matrix I I ℂ} :
    X ∈ stdHermitianLattice I ↔
      X.IsHermitian ∧ ∀ i j : I, ∃ g : GaussianInt, X i j = (g : ℂ) := Iff.rfl

/-- Every `gaussianTransvection N m u w` preserves `stdHermitianLattice I`. -/
theorem gaussianTransvection_mem_stdHermitianLattice {I : Type*} [Fintype I] [DecidableEq I]
    (N : ℕ) (m : ℤ) (u w : I → GaussianInt) {X : Matrix I I ℂ} (hX : X ∈ stdHermitianLattice I) :
    gaussianTransvection N m u w * X * (gaussianTransvection N m u w)ᴴ ∈ stdHermitianLattice I := by
  classical
  refine ⟨by simpa [Matrix.conjTranspose_conjTranspose] using
      Matrix.isHermitian_conjTranspose_mul_mul (gaussianTransvection N m u w)ᴴ hX.1, fun i j ↦ ?_⟩
  let G : Matrix I I GaussianInt := Matrix.of fun a b ↦ (hX.2 a b).choose
  have hG : ∀ a b, X a b = (G a b : ℂ) := fun a b ↦ (hX.2 a b).choose_spec
  let A := gaussianTransvectionInt N m u w
  have hA : ∀ a b, gaussianTransvection N m u w a b = (A a b : ℂ) := fun _ _ ↦ rfl
  have hAH : ∀ a b, (gaussianTransvection N m u w)ᴴ a b = (Aᴴ a b : ℂ) := fun a b ↦ by
    simp [Matrix.conjTranspose_apply, hA, GaussianInt.toComplex_star]
  refine ⟨(A * G * Aᴴ) i j, ?_⟩
  simp only [Matrix.mul_apply, hA, hAH, hG]; simp [Finset.sum_mul, mul_assoc]

/-- Explicit `ℤ`-basis `Fin 4 → Matrix (Fin 2) (Fin 2) ℂ` of `stdHermitianLattice (Fin 2)`. -/
def stdHermitianBasisFinTwo : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => Matrix.of ![![1, 0], ![0, 0]] | 1 => Matrix.of ![![0, 0], ![0, 1]]
  | 2 => Matrix.of ![![0, 1], ![1, 0]] | 3 => Matrix.of ![![0, Complex.I], ![-Complex.I, 0]]

/-- Explicit trace dual `ℤ`-basis `Fin 4 → Matrix (Fin 2) (Fin 2) ℂ` of
`hermitianDualLattice (stdHermitianLattice (Fin 2))`. -/
noncomputable def stdHermitianDualBasisFinTwo : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => Matrix.of ![![1, 0], ![0, 0]] | 1 => Matrix.of ![![0, 0], ![0, 1]]
  | 2 => Matrix.of ![![0, (2 : ℂ)⁻¹], ![(2 : ℂ)⁻¹, 0]]
  | 3 => Matrix.of ![![0, Complex.I / 2], ![-Complex.I / 2, 0]]

private lemma trace_fin_two_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (A * B).trace = A 0 0 * B 0 0 + A 0 1 * B 1 0 + A 1 0 * B 0 1 + A 1 1 * B 1 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]; ring

theorem stdHermitianBasisFinTwo_isHermitian (k : Fin 4) :
    (stdHermitianBasisFinTwo k).IsHermitian := by
  fin_cases k <;> rw [Matrix.IsHermitian.ext_iff] <;> intro i j <;>
    fin_cases i <;> fin_cases j <;> simp [stdHermitianBasisFinTwo]

theorem stdHermitianDualBasisFinTwo_pair (j k : Fin 4) :
    (stdHermitianDualBasisFinTwo j * stdHermitianBasisFinTwo k).trace =
      if j = k then 1 else 0 := by
  rw [trace_fin_two_mul]
  fin_cases j <;> fin_cases k <;>
    (apply Complex.ext <;> simp [stdHermitianDualBasisFinTwo, stdHermitianBasisFinTwo])
  all_goals norm_num

private lemma gaussianInt_diag_eq_re_of_isHermitian {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : X.IsHermitian) {G : Fin 2 → Fin 2 → GaussianInt}
    (hG : ∀ i j, X i j = (G i j : ℂ)) (i : Fin 2) : X i i = ((G i i).re : ℂ) := by
  have him : (X i i).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hX.eq i) i)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h; linarith
  have himG : (G i i).im = 0 := by
    have h := congrArg Complex.im (hG i i); rw [him, GaussianInt.toComplex_def₂] at h
    exact Int.cast_eq_zero.mp h.symm
  rw [hG i i, GaussianInt.toComplex_def, himG]; simp

theorem stdHermitianDualBasisFinTwo_mem (j : Fin 4) :
    stdHermitianDualBasisFinTwo j ∈ hermitianDualLattice (stdHermitianLattice (Fin 2)) := by
  refine ⟨?_, fun X hX ↦ ?_⟩
  · fin_cases j <;> rw [Matrix.IsHermitian.ext_iff] <;> intro i l <;>
      fin_cases i <;> fin_cases l <;> simp [stdHermitianDualBasisFinTwo]
  · choose G hG using hX.2
    have h10 : X 1 0 = star (X 0 1) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hX.1.eq 1) 0).symm
    rw [trace_fin_two_mul]; fin_cases j
    · exact ⟨(G 0 0).re, by simp [stdHermitianDualBasisFinTwo,
        gaussianInt_diag_eq_re_of_isHermitian hX.1 hG 0]⟩
    · exact ⟨(G 1 1).re, by simp [stdHermitianDualBasisFinTwo,
        gaussianInt_diag_eq_re_of_isHermitian hX.1 hG 1]⟩
    · refine ⟨(G 0 1).re, ?_⟩
      rw [h10, hG 0 1, GaussianInt.toComplex_def]; simp [stdHermitianDualBasisFinTwo]; ring
    · refine ⟨(G 0 1).im, ?_⟩
      rw [h10, hG 0 1, GaussianInt.toComplex_def]
      simp [stdHermitianDualBasisFinTwo]; ring_nf; rw [Complex.I_sq]; norm_num

theorem hermitianDualLattice_stdHermitianLattice_fin_two_eq :
    hermitianDualLattice (stdHermitianLattice (Fin 2)) =
      AddSubgroup.closure (Set.range stdHermitianDualBasisFinTwo) := by
  rw [le_antisymm_iff, AddSubgroup.closure_le]
  refine ⟨fun β hβ ↦ ?_, by rintro _ ⟨j, rfl⟩; exact stdHermitianDualBasisFinTwo_mem j⟩
  let bG : Fin 4 → Matrix (Fin 2) (Fin 2) GaussianInt :=
    ![Matrix.of ![![1, 0], ![0, 0]], Matrix.of ![![0, 0], ![0, 1]],
      Matrix.of ![![0, 1], ![1, 0]], Matrix.of ![![0, Zsqrtd.sqrtd], ![-Zsqrtd.sqrtd, 0]]]
  have hb_mem : ∀ k : Fin 4, stdHermitianBasisFinTwo k ∈ stdHermitianLattice (Fin 2) := fun k ↦
    ⟨stdHermitianBasisFinTwo_isHermitian k, fun i j ↦ ⟨bG k i j, by
      fin_cases k <;> fin_cases i <;> fin_cases j <;>
        apply Complex.ext <;> simp [bG, stdHermitianBasisFinTwo, GaussianInt.toComplex_def₂]⟩⟩
  choose k hk using fun m ↦ hβ.2 (stdHermitianBasisFinTwo m) (hb_mem m)
  have h10 : β 1 0 = star (β 0 1) := by
    simpa [conjTranspose_apply] using (congrFun (congrFun hβ.1.eq 1) 0).symm
  have h0 := hk 0; have h1 := hk 1; have h2 := hk 2; have h3 := hk 3
  simp only [trace_fin_two_mul, stdHermitianBasisFinTwo, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_zero, add_zero, zero_add, mul_one, h10] at h0 h1 h2 h3
  have hre := congrArg Complex.re h2; have him := congrArg Complex.re h3; simp at hre him
  have heq : β = ∑ j : Fin 4, k j • stdHermitianDualBasisFinTwo j := by
    rw [Fin.sum_univ_four]; ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, Matrix.smul_apply, ← Int.cast_smul_eq_zsmul ℂ, smul_eq_mul,
        stdHermitianDualBasisFinTwo, Matrix.of_apply]
    · simpa using h0
    · apply Complex.ext <;> simp <;> linarith
    · apply Complex.ext <;> simp [h10] <;> linarith
    · simpa using h1
  rw [heq, ← Submodule.span_int_eq_addSubgroupClosure, Submodule.mem_toAddSubgroup,
    Submodule.mem_span_range_iff_exists_fun]
  exact ⟨k, rfl⟩

private noncomputable def stdHermitianWitnessFn (Z : HermitianUpperHalfSpace (Fin 2)) : ℂ :=
  1 + expTwoPiI (((1 : Matrix (Fin 2) (Fin 2) ℂ) * Z.val).trace)

private noncomputable def stdHermitianWitnessCoeff (β : Matrix (Fin 2) (Fin 2) ℂ) : ℂ := by
  classical
  exact if β = 0 then 1 else if β = 1 then 1 else 0

-- Joint non-vacuity and sanity witness on `Fin 2`.
example :
    IsHermitianHolomorphic stdHermitianWitnessFn ∧
      IsBoundedOnHermitianStrip stdHermitianWitnessFn ∧
      HasHermitianFourierExpansion (stdHermitianLattice (Fin 2))
        stdHermitianWitnessFn stdHermitianWitnessCoeff ∧
      (∀ β, stdHermitianWitnessCoeff β ∈ (Int.castRingHom ℂ).range) ∧
      stdHermitianWitnessFn HermitianUpperHalfSpace.imagOne ≠
        stdHermitianWitnessFn (HermitianUpperHalfSpace.posRealSMul
          HermitianUpperHalfSpace.imagOne (r := 2) zero_lt_two) := by
  classical
  refine ⟨?_, fun _ _ ↦ ⟨2, fun Z _ ↦ ?_⟩, ?_, fun β ↦ ?_, fun heq ↦ ?_⟩
  · have htr : Differentiable ℂ (fun M : Fin 2 → Fin 2 → ℂ ↦ (Matrix.of M).trace) := by
      rw [show (fun M : Fin 2 → Fin 2 → ℂ ↦ (Matrix.of M).trace) =
        ∑ i : Fin 2, fun M : Fin 2 → Fin 2 → ℂ ↦ M i i from by ext M; simp [Matrix.trace]]
      exact Differentiable.sum fun i _ ↦ by fun_prop
    refine ((differentiable_const 1).add (Complex.differentiable_exp.comp
      (htr.const_mul (2 * Real.pi * I)))).differentiableOn.congr fun M hM ↦ ?_
    rw [hermitianExtend_apply_mem _ hM]; simp [stdHermitianWitnessFn, expTwoPiI_def]
  · rw [stdHermitianWitnessFn, Matrix.one_mul]
    refine (norm_add_le _ _).trans ?_; rw [norm_one, norm_expTwoPiI]
    have hnn : 0 ≤ Z.val.trace.im := by
      rw [show Z.val.trace.im = Z.val.hermitianIm.trace.re by
        simpa using Matrix.im_trace_conjTranspose_mul_mul_mul Z.val
          (1 : Matrix (Fin 2) (Fin 2) ℂ) isHermitian_one]
      simpa using (re_trace_mul_nonneg_of_posSemidef_posDef Z.posDef_im.posSemidef .one).1
    linarith [Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos] :
      -2 * Real.pi * Z.val.trace.im ≤ 0)]
  · have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈
        hermitianDualLattice (stdHermitianLattice (Fin 2)) := by
      refine ⟨isHermitian_one, fun X hX ↦ ?_⟩; choose G hG using hX.2
      exact ⟨(G 0 0).re + (G 1 1).re, by simp [Matrix.trace, Fin.sum_univ_two,
        gaussianInt_diag_eq_re_of_isHermitian hX.1 hG]⟩
    refine ⟨fun β hβ ↦ ?_, fun Z ↦ ((hasSum_ite_eq 0 1).add (hasSum_ite_eq 1
        (expTwoPiI ((1 * Z.val).trace)))).congr_fun fun β ↦ ?_⟩
    · by_cases h0 : β = 0
      · subst h0; exact ⟨(hermitianDualLattice _).zero_mem, PosSemidef.zero⟩
      · have h1' : β = 1 := by by_contra hne; simp [stdHermitianWitnessCoeff, h0, hne] at hβ
        subst h1'; exact ⟨h1, PosDef.one.posSemidef⟩
    · by_cases h0 : β = 0 <;> [ (subst h0; simp [stdHermitianWitnessCoeff, expTwoPiI_zero]);
        by_cases h1' : β = 1 <;> simp [stdHermitianWitnessCoeff, h0, h1'] ]
  · simp only [stdHermitianWitnessCoeff]
    split_ifs <;> [exact ⟨1, by simp⟩; exact ⟨1, by simp⟩; exact ⟨0, by simp⟩]
  · have hnorm := congrArg (fun z : ℂ ↦ ‖z - 1‖) heq
    simp only [stdHermitianWitnessFn, add_sub_cancel_left, HermitianUpperHalfSpace.val_imagOne,
      HermitianUpperHalfSpace.val_posRealSMul, Matrix.one_mul, norm_expTwoPiI,
      Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fin] at hnorm
    norm_num at hnorm

-- Non-vacuity witness instantiating `hermitianKoecher_of_cong_invariance` on `Fin 2`.
example :
    ∀ β : Matrix (Fin 2) (Fin 2) ℂ, (if β = 0 then (1 : ℂ) else 0) ≠ 0 → β.PosSemidef :=
  hermitianKoecher_of_cong_invariance (I := Fin 2) (by decide) (N := 1) one_pos
    stdHermitianBasisFinTwo stdHermitianDualBasisFinTwo stdHermitianBasisFinTwo_isHermitian
    stdHermitianDualBasisFinTwo_pair hermitianDualLattice_stdHermitianLattice_fin_two_eq
    (fun u w _ m _ hX ↦ gaussianTransvection_mem_stdHermitianLattice 1 m u w hX)
    (hasHermitianFourierExpansion_const (stdHermitianLattice (Fin 2))
      (1 : ℂ)).hasHermitianUnboundedFourierExpansion
    (fun _ ↦ ((hasSum_ite_eq (0 : Matrix (Fin 2) (Fin 2) ℂ) ‖(1 : ℂ)‖).congr_fun fun β ↦ by
      by_cases h0 : β = 0 <;> simp [h0, expTwoPiI_zero]).summable)
    (fun _ _ _ _ _ ↦ rfl)

end SubringAndFinTwoWitness

end PaperLib.HermitianModular
