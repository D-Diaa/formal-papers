/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteElement.HilbertComplex.DiscreteHodge
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Riesz Mass Isomorphisms, Dual Discrete Differentials, and Weighted `L²` Pairings

Dual-space operator calculus on conforming discrete Hilbert subcomplexes `V₀ → V₁ → V₂` and
bounded-multiplier subspaces of real `L²(μ)` spaces: Riesz mass isomorphisms
`rieszMass V : V ≃ₗᵢ[ℝ] StrongDual ℝ V`, strong-form dual differentials `dualDiffL`,
weak-form dual codifferentials `dualCodiffL`, dual cochain exactness, and continuous `L²(μ)`
weighted scalar/vector dual functionals `lpScalarMulDual`, `lpVecMulDual`, and `lpVecDotDual`.

## Main declarations
* `PaperLib.FiniteElement.HilbertComplex.rieszMass`, `rieszMass_apply_apply`,
  `rieszMass_symm_apply`.
* `PaperLib.FiniteElement.HilbertComplex.dualDiffL`, `dualCodiffL`,
  `dualCodiffL_apply_eq_dualDiffL`, `dualCodiffL_rieszMass_symm_dualCodiffL_eq_zero`.
* `PaperLib.FiniteElement.HilbertComplex.lpScalarMulDual`, `lpScalarMulDual_symm`,
  `lpScalarMulDual_right_comm`, `lpVecMulDual`, `lpVecMulDual_self_adjoint`, `lpVecDotDual`,
  `lpVecMulDual_eq_lpVecDotDual`.
* `PaperLib.FiniteElement.HilbertComplex.rieszMassWitnessFinTwo`.
-/

public section
noncomputable section
open MeasureTheory
open scoped InnerProductSpace LinearPMap ENNReal

namespace PaperLib.FiniteElement.HilbertComplex

/-! ### 1. Riesz Mass Isomorphisms and Dual Discrete Differentials -/

section RieszMass

/-- The Riesz mass isometric isomorphism `M_V : V ≃ₗᵢ[ℝ] StrongDual ℝ V` induced by the
inner product on a complete real inner product space `V`. -/
@[expose] def rieszMass (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] : V ≃ₗᵢ[ℝ] StrongDual ℝ V :=
  InnerProductSpace.toDual ℝ V

/-- Definitional unfolding of `PaperLib.FiniteElement.HilbertComplex.rieszMass`. -/
theorem rieszMass_def (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] : rieszMass V = InnerProductSpace.toDual ℝ V := rfl

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Evaluating `rieszMass V x` on `y` yields the inner product `⟪x, y⟫_ℝ`. -/
@[simp, grind =] theorem rieszMass_apply_apply (x y : V) :
    rieszMass V x y = ⟪x, y⟫_ℝ :=
  InnerProductSpace.toDual_apply_apply

/-- The inverse Riesz mass operator `(rieszMass V).symm ℓ` satisfies
`⟪(rieszMass V).symm ℓ, y⟫_ℝ = ℓ y`. -/
@[simp, grind =] theorem rieszMass_symm_apply (ℓ : StrongDual ℝ V) (y : V) :
    ⟪(rieszMass V).symm ℓ, y⟫_ℝ = ℓ y :=
  InnerProductSpace.toDual_symm_apply

/-- Left inverse cancellation `(rieszMass V).symm (rieszMass V x) = x`. -/
theorem rieszMass_symm_rieszMass (x : V) :
    (rieszMass V).symm (rieszMass V x) = x :=
  (rieszMass V).symm_apply_apply x

/-- Right inverse cancellation `rieszMass V ((rieszMass V).symm ℓ) = ℓ`. -/
theorem rieszMass_rieszMass_symm (ℓ : StrongDual ℝ V) :
    rieszMass V ((rieszMass V).symm ℓ) = ℓ :=
  (rieszMass V).apply_symm_apply ℓ

end RieszMass

section DualDiscreteDiff
variable {W₀ W₁ W₂ : Type*} [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀] [CompleteSpace W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [CompleteSpace W₁]
  [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂] [CompleteSpace W₂]

/-- Strong-form discrete differential `V₀ →L[ℝ] StrongDual ℝ V₁` mapping `u ↦ ⟪d u, ·⟫_ℝ`. -/
@[expose] def dualDiffL {d : W₀ →ₗ.[ℝ] W₁} {V₀ : Submodule ℝ W₀} {V₁ : Submodule ℝ W₁}
    (hcl : d.IsClosed) (hstep : IsDiscreteSubcomplexStep d V₀ V₁) :
    V₀ →L[ℝ] StrongDual ℝ V₁ :=
  (InnerProductSpace.toDualMap ℝ V₁).toContinuousLinearMap.comp (discreteDiffL hcl hstep)

/-- Definitional unfolding of `PaperLib.FiniteElement.HilbertComplex.dualDiffL`. -/
theorem dualDiffL_def {d : W₀ →ₗ.[ℝ] W₁} {V₀ : Submodule ℝ W₀} {V₁ : Submodule ℝ W₁}
    (hcl : d.IsClosed) (hstep : IsDiscreteSubcomplexStep d V₀ V₁) :
    dualDiffL hcl hstep =
      (InnerProductSpace.toDualMap ℝ V₁).toContinuousLinearMap.comp (discreteDiffL hcl hstep) :=
  rfl

/-- Evaluating `dualDiffL hcl hstep u` on `y : V₁` gives `⟪d u, y⟫_ℝ`. -/
@[simp, grind =] theorem dualDiffL_apply_apply {d : W₀ →ₗ.[ℝ] W₁} {V₀ : Submodule ℝ W₀}
    {V₁ : Submodule ℝ W₁} (hcl : d.IsClosed) (hstep : IsDiscreteSubcomplexStep d V₀ V₁)
    (u : V₀) (y : V₁) :
    dualDiffL hcl hstep u y = ⟪d ⟨u.1, hstep.le_domain u.2⟩, (y : W₁)⟫_ℝ := by
  rw [dualDiffL_def, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, InnerProductSpace.toDualMap_apply_apply]
  rfl

/-- Weak-form discrete codifferential `V₁ →L[ℝ] StrongDual ℝ V₀` mapping
`y ↦ ⟪y, d ·⟫_ℝ`, the transpose of `dualDiffL`. -/
@[expose] def dualCodiffL {d : W₀ →ₗ.[ℝ] W₁} {V₀ : Submodule ℝ W₀} {V₁ : Submodule ℝ W₁}
    (hcl : d.IsClosed) (hstep : IsDiscreteSubcomplexStep d V₀ V₁) :
    V₁ →L[ℝ] StrongDual ℝ V₀ :=
  (InnerProductSpace.toDualMap ℝ V₀).toContinuousLinearMap.comp (discreteCodiffL hcl hstep)

/-- Definitional unfolding of `PaperLib.FiniteElement.HilbertComplex.dualCodiffL`. -/
theorem dualCodiffL_def {d : W₀ →ₗ.[ℝ] W₁} {V₀ : Submodule ℝ W₀} {V₁ : Submodule ℝ W₁}
    (hcl : d.IsClosed) (hstep : IsDiscreteSubcomplexStep d V₀ V₁) :
    dualCodiffL hcl hstep =
      (InnerProductSpace.toDualMap ℝ V₀).toContinuousLinearMap.comp (discreteCodiffL hcl hstep) :=
  rfl

/-- Evaluating `dualCodiffL hcl hstep y` on `u : V₀` gives `⟪y, d u⟫_ℝ`. -/
@[simp, grind =] theorem dualCodiffL_apply_apply {d : W₀ →ₗ.[ℝ] W₁} {V₀ : Submodule ℝ W₀}
    {V₁ : Submodule ℝ W₁} (hcl : d.IsClosed) (hstep : IsDiscreteSubcomplexStep d V₀ V₁)
    (y : V₁) (u : V₀) :
    dualCodiffL hcl hstep y u = ⟪(y : W₁), d ⟨u.1, hstep.le_domain u.2⟩⟫_ℝ := by
  rw [dualCodiffL_def, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, InnerProductSpace.toDualMap_apply_apply]
  exact inner_discreteCodiffL hcl hstep y u

/-- Transpose symmetry between `dualCodiffL` and `dualDiffL`. -/
theorem dualCodiffL_apply_eq_dualDiffL {d : W₀ →ₗ.[ℝ] W₁} {V₀ : Submodule ℝ W₀}
    {V₁ : Submodule ℝ W₁} (hcl : d.IsClosed) (hstep : IsDiscreteSubcomplexStep d V₀ V₁)
    (y : V₁) (u : V₀) :
    dualCodiffL hcl hstep y u = dualDiffL hcl hstep u y := by
  rw [dualCodiffL_apply_apply, dualDiffL_apply_apply, real_inner_comm]

/-- Cochain exactness in dual form: on any conforming discrete subcomplex `(V₀, V₁, V₂)` of a
cochain pair `(d₀, d₁)`, the composition `dualCodiffL₀ ∘ M₁⁻¹ ∘ dualCodiffL₁` vanishes
identically. -/
theorem dualCodiffL_rieszMass_symm_dualCodiffL_eq_zero {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂}
    {V₀ : Submodule ℝ W₀} {V₁ : Submodule ℝ W₁} {V₂ : Submodule ℝ W₂}
    (hpair : IsCochainPair d₀ d₁) (hsub : IsDiscreteSubcomplex d₀ d₁ V₀ V₁ V₂) (z : V₂) :
    dualCodiffL hpair.isClosed_fst hsub.fst
      ((@rieszMass V₁ _ _ hsub.fst.isClosed_cod.completeSpace_coe).symm
        (dualCodiffL hpair.isClosed_snd hsub.snd z)) = 0 := by
  ext u
  rw [dualCodiffL_apply_apply, zero_apply]
  change ⟪(@rieszMass V₁ _ _ hsub.fst.isClosed_cod.completeSpace_coe).symm
      (dualCodiffL hpair.isClosed_snd hsub.snd z),
    ⟨d₀ ⟨u.1, hsub.fst.le_domain u.2⟩, hsub.fst.apply_mem u.2 _⟩⟫_ℝ = 0
  rw [@rieszMass_symm_apply V₁ _ _ hsub.fst.isClosed_cod.completeSpace_coe,
    dualCodiffL_apply_apply]
  have hzero : d₁ ⟨d₀ ⟨u.1, hsub.fst.le_domain u.2⟩,
      hsub.snd.le_domain (hsub.fst.apply_mem u.2 _)⟩ = 0 :=
    LinearPMap.coe_mem_ker_iff.mp
      (hpair.range_le_ker
        (PaperLib.LinearPMap.mem_range.mpr ⟨⟨u.1, hsub.fst.le_domain u.2⟩, rfl⟩))
  rw [hzero, inner_zero_right]

end DualDiscreteDiff

/-! ### 2. Weighted `L²(μ)` Dual Functionals on Bounded Measurable Subspaces -/

section WeightedLpDual
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

private lemma memLp_two_mul_of_memLp_top (a b : Lp ℝ 2 μ) (ha : MemLp (a : Ω → ℝ) ⊤ μ) :
    MemLp (fun x ↦ (a : Ω → ℝ) x * (b : Ω → ℝ) x) 2 μ :=
  ha.of_bilin (fun r s : ℝ ↦ r * s) 1 (Lp.memLp b) continuous_mul
    (Filter.Eventually.of_forall fun x ↦ by simp [nnNorm_mul])

private lemma memLp_two_smul_vec_of_memLp_top {d : ℕ} (φ : Lp ℝ 2 μ)
    (u : Lp (EuclideanSpace ℝ (Fin d)) 2 μ) (hφ : MemLp (φ : Ω → ℝ) ⊤ μ) :
    MemLp (fun x ↦ (φ : Ω → ℝ) x • (u : Ω → EuclideanSpace ℝ (Fin d)) x) 2 μ :=
  hφ.of_bilin (fun (r : ℝ) (v : EuclideanSpace ℝ (Fin d)) ↦ r • v) 1 (Lp.memLp u) continuous_smul
    (Filter.Eventually.of_forall fun x ↦ by simp [nnNorm_smul])

private lemma memLp_two_inner_vec_of_memLp_top {d : ℕ}
    (u v : Lp (EuclideanSpace ℝ (Fin d)) 2 μ)
    (hu : MemLp (u : Ω → EuclideanSpace ℝ (Fin d)) ⊤ μ) :
    MemLp (fun x ↦ ⟪(u : Ω → EuclideanSpace ℝ (Fin d)) x,
      (v : Ω → EuclideanSpace ℝ (Fin d)) x⟫_ℝ) 2 μ :=
  hu.of_bilin (fun x y : EuclideanSpace ℝ (Fin d) ↦ ⟪x, y⟫_ℝ) 1 (Lp.memLp v) continuous_inner
    (Filter.Eventually.of_forall fun x ↦ by
      rw [one_mul, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_mul, coe_nnNorm, coe_nnNorm,
        Real.norm_eq_abs]
      exact abs_real_inner_le_norm _ _)

/-- Weighted scalar `L²(μ)` dual functional `c ↦ ∫ (a * b) * c ∂μ` on a submodule
`V ≤ Lp ℝ 2 μ`, defined whenever `a` is essentially bounded (`MemLp a ⊤ μ`). -/
def lpScalarMulDual {V : Submodule ℝ (Lp ℝ 2 μ)} (a b : Lp ℝ 2 μ)
    (ha : MemLp (a : Ω → ℝ) ⊤ μ) : StrongDual ℝ V :=
  (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)
    ((memLp_two_mul_of_memLp_top μ a b ha).toLp _)).comp V.subtypeL

/-- Pointwise integral evaluation of `lpScalarMulDual`. -/
@[simp, grind =] theorem lpScalarMulDual_apply {V : Submodule ℝ (Lp ℝ 2 μ)}
    (a b : Lp ℝ 2 μ) (ha : MemLp (a : Ω → ℝ) ⊤ μ) (c : V) :
    lpScalarMulDual μ a b ha c =
      ∫ x, ((a : Ω → ℝ) x * (b : Ω → ℝ) x) * (c : Ω → ℝ) x ∂μ := by
  change InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)
    ((memLp_two_mul_of_memLp_top μ a b ha).toLp _) (c : Lp ℝ 2 μ) = _
  rw [InnerProductSpace.toDual_apply_apply, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_two_mul_of_memLp_top μ a b ha).coeFn_toLp] with x hx
  simp [hx, mul_comm]

/-- Commutativity of the two weight arguments in `lpScalarMulDual`. -/
theorem lpScalarMulDual_symm {V : Submodule ℝ (Lp ℝ 2 μ)} (a b : Lp ℝ 2 μ)
    (ha : MemLp (a : Ω → ℝ) ⊤ μ) (hb : MemLp (b : Ω → ℝ) ⊤ μ) (c : V) :
    lpScalarMulDual μ a b ha c = lpScalarMulDual μ b a hb c := by
  rw [lpScalarMulDual_apply, lpScalarMulDual_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  ring

/-- Symmetry between the second weight argument and the test function in `lpScalarMulDual`. -/
theorem lpScalarMulDual_right_comm {V : Submodule ℝ (Lp ℝ 2 μ)} (a : Lp ℝ 2 μ)
    (ha : MemLp (a : Ω → ℝ) ⊤ μ) (b c : V) :
    lpScalarMulDual μ a (b : Lp ℝ 2 μ) ha c =
      lpScalarMulDual μ a (c : Lp ℝ 2 μ) ha b := by
  rw [lpScalarMulDual_apply, lpScalarMulDual_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  ring

/-- Weighted vector `L²(μ)` dual functional `v ↦ ∫ ⟪φ • u, v⟫_ℝ ∂μ` on a submodule
`V_vec ≤ Lp (EuclideanSpace ℝ (Fin d)) 2 μ`, defined whenever `φ` is essentially bounded. -/
def lpVecMulDual {d : ℕ} {V_vec : Submodule ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2 μ)}
    (u : Lp (EuclideanSpace ℝ (Fin d)) 2 μ) (φ : Lp ℝ 2 μ)
    (hφ : MemLp (φ : Ω → ℝ) ⊤ μ) : StrongDual ℝ V_vec :=
  (InnerProductSpace.toDual ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2 μ)
    ((memLp_two_smul_vec_of_memLp_top μ φ u hφ).toLp _)).comp V_vec.subtypeL

/-- Pointwise integral evaluation of `lpVecMulDual`. -/
@[simp, grind =] theorem lpVecMulDual_apply {d : ℕ}
    {V_vec : Submodule ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2 μ)}
    (u : Lp (EuclideanSpace ℝ (Fin d)) 2 μ) (φ : Lp ℝ 2 μ)
    (hφ : MemLp (φ : Ω → ℝ) ⊤ μ) (v : V_vec) :
    lpVecMulDual μ u φ hφ v =
      ∫ x, ⟪(φ : Ω → ℝ) x • (u : Ω → EuclideanSpace ℝ (Fin d)) x,
        (v : Ω → EuclideanSpace ℝ (Fin d)) x⟫_ℝ ∂μ := by
  change InnerProductSpace.toDual ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2 μ)
    ((memLp_two_smul_vec_of_memLp_top μ φ u hφ).toLp _)
    (v : Lp (EuclideanSpace ℝ (Fin d)) 2 μ) = _
  rw [InnerProductSpace.toDual_apply_apply, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_two_smul_vec_of_memLp_top μ φ u hφ).coeFn_toLp] with x hx
  simp [hx]

/-- Self-adjointness of scalar multiplication `v ↦ φ • v` in `lpVecMulDual`. -/
theorem lpVecMulDual_self_adjoint {d : ℕ}
    {V_vec : Submodule ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2 μ)}
    (φ : Lp ℝ 2 μ) (hφ : MemLp (φ : Ω → ℝ) ⊤ μ) (u v : V_vec) :
    lpVecMulDual μ (u : Lp (EuclideanSpace ℝ (Fin d)) 2 μ) φ hφ v =
      lpVecMulDual μ (v : Lp (EuclideanSpace ℝ (Fin d)) 2 μ) φ hφ u := by
  rw [lpVecMulDual_apply, lpVecMulDual_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [real_inner_smul_left, real_inner_smul_left, real_inner_comm]

/-- Vector inner-product `L²(μ)` dual functional `φ ↦ ∫ ⟪u, v⟫_ℝ * φ ∂μ` on a submodule
`V : Submodule ℝ (Lp ℝ 2 μ)`, defined whenever `u` is essentially bounded. -/
def lpVecDotDual {d : ℕ} {V : Submodule ℝ (Lp ℝ 2 μ)}
    (u v : Lp (EuclideanSpace ℝ (Fin d)) 2 μ)
    (hu : MemLp (u : Ω → EuclideanSpace ℝ (Fin d)) ⊤ μ) : StrongDual ℝ V :=
  (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)
    ((memLp_two_inner_vec_of_memLp_top μ u v hu).toLp _)).comp V.subtypeL

/-- Pointwise integral evaluation of `lpVecDotDual`. -/
@[simp, grind =] theorem lpVecDotDual_apply {d : ℕ} {V : Submodule ℝ (Lp ℝ 2 μ)}
    (u v : Lp (EuclideanSpace ℝ (Fin d)) 2 μ)
    (hu : MemLp (u : Ω → EuclideanSpace ℝ (Fin d)) ⊤ μ) (φ : V) :
    lpVecDotDual μ u v hu φ =
      ∫ x, ⟪(u : Ω → EuclideanSpace ℝ (Fin d)) x,
        (v : Ω → EuclideanSpace ℝ (Fin d)) x⟫_ℝ * (φ : Ω → ℝ) x ∂μ := by
  change InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)
    ((memLp_two_inner_vec_of_memLp_top μ u v hu).toLp _) (φ : Lp ℝ 2 μ) = _
  rw [InnerProductSpace.toDual_apply_apply, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_two_inner_vec_of_memLp_top μ u v hu).coeFn_toLp] with x hx
  simp [hx, mul_comm]

/-- Fundamental duality `∫ ⟪φ • u, v⟫_ℝ ∂μ = ∫ ⟪u, v⟫_ℝ * φ ∂μ` linking `lpVecMulDual` and
`lpVecDotDual`. -/
theorem lpVecMulDual_eq_lpVecDotDual {d : ℕ}
    {V : Submodule ℝ (Lp ℝ 2 μ)}
    {V_vec : Submodule ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2 μ)}
    (u : Lp (EuclideanSpace ℝ (Fin d)) 2 μ)
    (hu : MemLp (u : Ω → EuclideanSpace ℝ (Fin d)) ⊤ μ)
    (v : V_vec) (φ : V) (hφ : MemLp ((φ : Lp ℝ 2 μ) : Ω → ℝ) ⊤ μ) :
    lpVecMulDual μ u (φ : Lp ℝ 2 μ) hφ v =
      lpVecDotDual μ u (v : Lp (EuclideanSpace ℝ (Fin d)) 2 μ) hu φ := by
  rw [lpVecMulDual_apply, lpVecDotDual_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [real_inner_smul_left, mul_comm]

end WeightedLpDual

/-! ### 3. Concrete Nontrivial Finite-Dimensional Witness -/

/-- Concrete nontrivial witness for `rieszMass` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem rieszMassWitnessFinTwo :
    let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (3 : ℝ)
    let y : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (2 : ℝ)
    (rieszMass (EuclideanSpace ℝ (Fin 2))).symm (rieszMass (EuclideanSpace ℝ (Fin 2)) x) = x ∧
      rieszMass (EuclideanSpace ℝ (Fin 2)) x y = 6 := by
  dsimp only
  refine ⟨rieszMass_symm_rieszMass _, ?_⟩
  rw [rieszMass_apply_apply, EuclideanSpace.inner_single_left]
  norm_num

end PaperLib.FiniteElement.HilbertComplex
