module

public import PaperLib.Analysis.PDE.SchrodingerSobolev.Algebra
public import PaperLib.Analysis.PDE.SchrodingerSobolev.Propagator
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
public import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
public import TauCeti.MeasureTheory.Function.Lp.Multiplication

import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.L2Multiplier
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions

/-!
# Bounded Real Potential Multiplication and Self-Adjointness of the Laplacian on `H²`

Constructs bounded real potential multiplication operators and the self-adjoint unbounded
Laplacian on `L²(E, ℂ)` with exact Bessel-potential Sobolev domain `H²(E, ℂ)`, proved
entirely under standard Lean axioms:

1. **Bounded real potential multiplication**: `potentialMulCLM`, `L^∞` operator norm bounds,
   Hilbert-space adjoint and inner-product symmetry, self-adjointness, the `LinearPMap` lift
   `potentialPMap` on `⊤`, and the continuous-potential specialization `potentialMulBCF` for
   `V : E →ᵇ ℝ` with exact norm `‖potentialMulBCF V‖ = ‖V‖`.
2. **Self-adjoint unbounded Laplacian**: injectivity `sobolevToLp2_injective` of the Sobolev
   embedding `H^s(E, ℂ) → L²(E, ℂ)`, the partial linear operator `laplacianPMap` on domain
   `range (sobolevToLp2 _) ≃ H²(E, ℂ)`, Plancherel symmetry and quadratic-form nonpositivity
   `re_inner_laplacianPMap_nonpos`, surjectivity of `laplacianPMap ± i`, and self-adjointness
   `isSelfAdjoint_laplacianPMap` via von Neumann's criterion.

## Main declarations

* `PDE.potentialMulCLM`, `PDE.potentialMulCLM_def`, `PDE.potentialMulCLM_ae`,
   `PDE.norm_potentialMulCLM_le`, `PDE.norm_potentialMulCLM_apply_le`,
   `PDE.norm_potentialMulCLM_le_of_bound`, `PDE.adjoint_potentialMulCLM`,
   `PDE.inner_potentialMulCLM_left`, `PDE.inner_potentialMulCLM_self_eq_integral`,
   `PDE.norm_inner_potentialMulCLM_self_le`, `PDE.isSelfAdjoint_potentialMulCLM`,
   `PDE.potentialPMap`, `PDE.potentialPMap_def`, `PDE.potentialPMap_domain`,
   `PDE.potentialPMap_apply`, `PDE.isFormalAdjoint_potentialPMap`,
   `PDE.isSelfAdjoint_potentialPMap`, `PDE.potentialMulBCF`, `PDE.potentialMulBCF_def`,
   `PDE.potentialMulBCF_ae`, `PDE.norm_potentialMulBCF`, `PDE.norm_potentialMulBCF_le`,
   `PDE.inner_potentialMulBCF_left`, `PDE.isSelfAdjoint_potentialMulBCF`.
* `PDE.sobolevToLp2_injective`, `PDE.laplacianPMap`, `PDE.laplacianPMap_domain`,
  `PDE.domainToSobolevTwo`, `PDE.domainToSobolevTwo_def`, `PDE.sobolevToLp2_domainToSobolevTwo`,
  `PDE.domainToSobolevTwo_sobolevToLp2`, `PDE.laplacianPMap_apply_sobolevToLp2`,
  `PDE.fourier_laplacianPMap_ae`, `PDE.inner_laplacianPMap_self_eq_neg_integral`,
  `PDE.norm_sq_le_two_mul_graphNorm_sq`, `PDE.graphNorm_sq_le_mul_norm_sq`,
  `PDE.norm_domainToSobolevTwo_sq_le`, `PDE.isFormalAdjoint_laplacianPMap`,
  `PDE.re_inner_laplacianPMap_nonpos`, `PDE.surjective_laplacianPMap_add_I`,
  `PDE.surjective_laplacianPMap_sub_I`, `PDE.isSelfAdjoint_laplacianPMap`.
-/

public section

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution TauCeti
open PaperLib.Analysis.PDE.SchrodingerSobolev
open scoped ENNReal SchwartzMap BesselPotentialSpace Laplacian InnerProductSpace
open scoped LinearPMap BoundedContinuousFunction

namespace PDE

/-! ### Part 1: Bounded real potential multiplication on `L²` -/

section PotentialMul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Multiplication by an essentially bounded real potential `V ∈ L^∞(E, ℝ)` as a bounded
complex-linear operator `ψ ↦ ((V x : ℂ) * ψ x)` on `L²(E, ℂ)`. -/
def potentialMulCLM (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E)) :
    Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  Lp.multiplicationOperator (E := ℂ) (Complex.ofRealCLM.compLp (hV.toLp V))

/-- Definitional formula for `potentialMulCLM`. -/
theorem potentialMulCLM_def (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E)) :
    potentialMulCLM V hV =
      Lp.multiplicationOperator (E := ℂ) (Complex.ofRealCLM.compLp (hV.toLp V)) := by rfl

/-- Almost-everywhere pointwise action of `potentialMulCLM`:
`(potentialMulCLM V hV ψ) x = (V x : ℂ) * ψ x` for almost every `x`. -/
theorem potentialMulCLM_ae (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E))
    (ψ : Lp ℂ 2 (volume : Measure E)) :
    (potentialMulCLM V hV ψ : E → ℂ) =ᵐ[volume] fun x ↦ (V x : ℂ) * ψ x := by
  rw [potentialMulCLM_def]
  filter_upwards [Lp.multiplicationOperator_ae (Complex.ofRealCLM.compLp (hV.toLp V)) ψ,
    Complex.ofRealCLM.coeFn_compLp (hV.toLp V), hV.coeFn_toLp] with x hmul hcomp hcoe
  rw [hmul, hcomp, Complex.ofRealCLM_apply, hcoe, smul_eq_mul]

private theorem norm_compLp_ofReal_le (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E)) :
    ‖Complex.ofRealCLM.compLp (hV.toLp V)‖ ≤ (eLpNorm V ∞ (volume : Measure E)).toReal :=
  (Lp.norm_le_norm_of_ae_le ((Complex.ofRealCLM.coeFn_compLp (hV.toLp V)).mono fun _ hx ↦ by
    simp [hx])).trans_eq (Lp.norm_toLp V hV)

/-- **Operator norm bound for `potentialMulCLM`**: `‖potentialMulCLM V hV‖ ≤ ‖V‖_{L^∞}`. -/
theorem norm_potentialMulCLM_le (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E)) :
    ‖potentialMulCLM (E := E) V hV‖ ≤ (eLpNorm V ∞ (volume : Measure E)).toReal :=
  (by rw [potentialMulCLM_def] : ‖potentialMulCLM (E := E) V hV‖ ≤ _).trans <|
    (Lp.norm_multiplicationOperator_le _).trans (norm_compLp_ofReal_le V hV)

/-- Pointwise `L²` norm bound `‖potentialMulCLM V hV ψ‖ ≤ ‖V‖_{L^∞} * ‖ψ‖`. -/
theorem norm_potentialMulCLM_apply_le (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E))
    (ψ : Lp ℂ 2 (volume : Measure E)) :
    ‖potentialMulCLM V hV ψ‖ ≤ (eLpNorm V ∞ (volume : Measure E)).toReal * ‖ψ‖ :=
  (by rw [potentialMulCLM_def] : ‖potentialMulCLM V hV ψ‖ ≤ _).trans <|
    (Lp.norm_multiplicationOperator_apply_le _ ψ).trans
      (mul_le_mul_of_nonneg_right (norm_compLp_ofReal_le V hV) (norm_nonneg ψ))

/-- Operator norm bound for `potentialMulCLM` from an almost-everywhere bound `|V x| ≤ C`. -/
theorem norm_potentialMulCLM_le_of_bound (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E))
    {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ᵐ x ∂(volume : Measure E), |V x| ≤ C) :
    ‖potentialMulCLM (E := E) V hV‖ ≤ C := by
  refine (norm_potentialMulCLM_le V hV).trans ?_
  rw [eLpNorm_exponent_top hV.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hC (eLpNormEssSup_le_of_ae_bound hbd)

private theorem star_compLp_ofReal (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E)) :
    star (Complex.ofRealCLM.compLp (hV.toLp V)) = Complex.ofRealCLM.compLp (hV.toLp V) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (Complex.ofRealCLM.compLp (hV.toLp V)),
    Complex.ofRealCLM.coeFn_compLp (hV.toLp V)] with x h1 h2
  simp [h1, h2]

/-- The Hilbert-space adjoint of multiplication by a real potential is itself. -/
@[simp] theorem adjoint_potentialMulCLM (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E)) :
    ContinuousLinearMap.adjoint (potentialMulCLM (E := E) V hV) = potentialMulCLM V hV := by
  rw [potentialMulCLM_def, Lp.adjoint_multiplicationOperator, star_compLp_ofReal]

/-- **Inner-product symmetry** of `potentialMulCLM`:
`⟪potentialMulCLM V hV ψ, φ⟫_ℂ = ⟪ψ, potentialMulCLM V hV φ⟫_ℂ`. -/
theorem inner_potentialMulCLM_left (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E))
    (ψ φ : Lp ℂ 2 (volume : Measure E)) :
    ⟪potentialMulCLM V hV ψ, φ⟫_ℂ = ⟪ψ, potentialMulCLM V hV φ⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_potentialMulCLM]

/-- Real Lebesgue integral representation of the quadratic form of `potentialMulCLM`:
`⟪ψ, potentialMulCLM V hV ψ⟫_ℂ = ((∫ x : E, V x * ‖ψ x‖ ^ 2 : ℝ) : ℂ)`. -/
theorem inner_potentialMulCLM_self_eq_integral (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E))
    (ψ : Lp ℂ 2 (volume : Measure E)) :
    ⟪ψ, potentialMulCLM V hV ψ⟫_ℂ = ((∫ x : E, V x * ‖(ψ : E → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
  rw [L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [potentialMulCLM_ae V hV ψ] with x hmul
  rw [hmul, RCLike.inner_apply']
  have hz : (starRingEnd ℂ) ((ψ : E → ℂ) x) * (ψ : E → ℂ) x =
      ((‖(ψ : E → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc (starRingEnd ℂ) ((ψ : E → ℂ) x) * ((V x : ℂ) * (ψ : E → ℂ) x)
      = (V x : ℂ) * ((starRingEnd ℂ) ((ψ : E → ℂ) x) * (ψ : E → ℂ) x) := by ring
    _ = ((V x * ‖(ψ : E → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by rw [hz]; push_cast; ring

/-- Quadratic-form bound `‖⟪ψ, potentialMulCLM V hV ψ⟫_ℂ‖ ≤ ‖V‖_{L^∞} * ‖ψ‖ ^ 2`. -/
theorem norm_inner_potentialMulCLM_self_le (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E))
    (ψ : Lp ℂ 2 (volume : Measure E)) :
    ‖⟪ψ, potentialMulCLM V hV ψ⟫_ℂ‖ ≤
      (eLpNorm V ∞ (volume : Measure E)).toReal * ‖ψ‖ ^ 2 := by
  calc ‖⟪ψ, potentialMulCLM V hV ψ⟫_ℂ‖
      ≤ ‖ψ‖ * ‖potentialMulCLM V hV ψ‖ := norm_inner_le_norm _ _
    _ ≤ ‖ψ‖ * ((eLpNorm V ∞ (volume : Measure E)).toReal * ‖ψ‖) :=
        mul_le_mul_of_nonneg_left (norm_potentialMulCLM_apply_le V hV ψ) (norm_nonneg ψ)
    _ = (eLpNorm V ∞ (volume : Measure E)).toReal * ‖ψ‖ ^ 2 := by ring

/-- Multiplication by an essentially bounded real potential is self-adjoint on `L²(E, ℂ)`. -/
theorem isSelfAdjoint_potentialMulCLM (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E)) :
    IsSelfAdjoint (potentialMulCLM (E := E) V hV) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, adjoint_potentialMulCLM]

/-- The bounded real potential multiplication operator lifted as a `LinearPMap` on `⊤`. -/
def potentialPMap (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E)) :
    Lp ℂ 2 (volume : Measure E) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure E) :=
  ((potentialMulCLM V hV : _ →ₗ[ℂ] _).toPMap ⊤)

/-- Definitional formula for `potentialPMap`. -/
theorem potentialPMap_def (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E)) :
    potentialPMap (E := E) V hV = ((potentialMulCLM V hV : _ →ₗ[ℂ] _).toPMap ⊤) := by rfl

/-- The domain of `potentialPMap V hV` is all of `L²(E, ℂ)`. -/
@[simp] theorem potentialPMap_domain (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E)) :
    (potentialPMap (E := E) V hV).domain = ⊤ := by rfl

/-- Pointwise evaluation of `potentialPMap` agrees with `potentialMulCLM`. -/
@[simp, grind =] theorem potentialPMap_apply (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E))
    (ψ : (potentialPMap (E := E) V hV).domain) :
    potentialPMap V hV ψ = potentialMulCLM V hV (ψ : Lp ℂ 2 (volume : Measure E)) := by rfl

/-- `potentialPMap V hV` is formally self-adjoint on `L²(E, ℂ)`. -/
theorem isFormalAdjoint_potentialPMap (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E)) :
    (potentialPMap (E := E) V hV).IsFormalAdjoint (potentialPMap V hV) := fun ψ φ ↦ by
  simpa using inner_potentialMulCLM_left V hV (ψ : Lp ℂ 2 volume) (φ : Lp ℂ 2 volume)

/-- `potentialPMap V hV` is self-adjoint as a partial linear map on `L²(E, ℂ)`. -/
theorem isSelfAdjoint_potentialPMap (V : E → ℝ) (hV : MemLp V ∞ (volume : Measure E)) :
    IsSelfAdjoint (potentialPMap (E := E) V hV) :=
  LinearPMap.isSelfAdjoint_toPMap_top (isSelfAdjoint_potentialMulCLM V hV)

/-- Specialization of `potentialMulCLM` to a continuous bounded real potential `V : E →ᵇ ℝ`. -/
def potentialMulBCF (V : E →ᵇ ℝ) :
    Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  potentialMulCLM V (BoundedContinuousFunction.memLp_top (μ := (volume : Measure E)) V)

/-- Definitional formula for `potentialMulBCF`. -/
theorem potentialMulBCF_def (V : E →ᵇ ℝ) :
    potentialMulBCF (E := E) V =
      potentialMulCLM V (BoundedContinuousFunction.memLp_top (μ := (volume : Measure E)) V) := by
  rfl

/-- Almost-everywhere pointwise action of `potentialMulBCF`. -/
theorem potentialMulBCF_ae (V : E →ᵇ ℝ) (ψ : Lp ℂ 2 (volume : Measure E)) :
    (potentialMulBCF V ψ : E → ℂ) =ᵐ[volume] fun x ↦ (V x : ℂ) * ψ x :=
  potentialMulCLM_ae V (BoundedContinuousFunction.memLp_top (μ := (volume : Measure E)) V) ψ

/-- The operator norm of `potentialMulBCF V` equals the supremum norm `‖V‖`. -/
@[simp] theorem norm_potentialMulBCF (V : E →ᵇ ℝ) : ‖potentialMulBCF (E := E) V‖ = ‖V‖ := by
  let Vc : E →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ (V x : ℂ))
    (Complex.continuous_ofReal.comp V.continuous) ‖V‖ fun x ↦ by
      simpa using V.norm_coe_le_norm x
  have hVc_norm : ‖Vc‖ = ‖V‖ := le_antisymm
    (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (norm_nonneg V) _)
    ((BoundedContinuousFunction.norm_le (norm_nonneg Vc)).2 fun x ↦ by
      simpa [Vc] using Vc.norm_coe_le_norm x)
  have hmul : potentialMulBCF (E := E) V =
      Lp.multiplicationOperator (E := ℂ) (BoundedContinuousFunction.toLpTop volume ℂ Vc) := by
    rw [potentialMulBCF_def, potentialMulCLM_def]; congr 1; apply Lp.ext
    filter_upwards [Complex.ofRealCLM.coeFn_compLp
        ((BoundedContinuousFunction.memLp_top (μ := (volume : Measure E)) V).toLp V),
      (BoundedContinuousFunction.memLp_top (μ := (volume : Measure E)) V).coeFn_toLp,
      BoundedContinuousFunction.coeFn_toLpTop volume (𝕜 := ℂ) Vc] with x h1 h2 h3
    simp [Vc, h1, h2, h3]
  rw [hmul, Lp.norm_multiplicationOperator, BoundedContinuousFunction.norm_toLpTop, hVc_norm]

/-- Operator norm bound `‖potentialMulBCF V‖ ≤ ‖V‖`. -/
theorem norm_potentialMulBCF_le (V : E →ᵇ ℝ) : ‖potentialMulBCF (E := E) V‖ ≤ ‖V‖ :=
  (norm_potentialMulBCF V).le

/-- Inner-product symmetry for `potentialMulBCF`. -/
theorem inner_potentialMulBCF_left (V : E →ᵇ ℝ) (ψ φ : Lp ℂ 2 (volume : Measure E)) :
    ⟪potentialMulBCF V ψ, φ⟫_ℂ = ⟪ψ, potentialMulBCF V φ⟫_ℂ :=
  inner_potentialMulCLM_left V
    (BoundedContinuousFunction.memLp_top (μ := (volume : Measure E)) V) ψ φ

/-- Multiplication by a continuous bounded real potential is self-adjoint on `L²(E, ℂ)`. -/
theorem isSelfAdjoint_potentialMulBCF (V : E →ᵇ ℝ) :
    IsSelfAdjoint (potentialMulBCF (E := E) V) :=
  isSelfAdjoint_potentialMulCLM V
    (BoundedContinuousFunction.memLp_top (μ := (volume : Measure E)) V)

end PotentialMul

/-! ### Part 2: Self-adjoint unbounded Laplacian on `L²(E, ℂ)` with domain `H²(E, ℂ)` -/

section LaplacianPMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The canonical Sobolev embedding `sobolevToLp2 : H^{s}(E, ℂ) →L[ℂ] L²(E, ℂ)` is injective
for every `s ≥ 0`. -/
theorem sobolevToLp2_injective {s : ℝ} (hs : 0 ≤ s) :
    Function.Injective (sobolevToLp2 (E := E) hs) := fun u v h ↦ by
  apply BesselPotentialSpace.ext
  rw [← toDistr_sobolevToLp2 hs u, ← toDistr_sobolevToLp2 hs v, h]

/-- The **unbounded Laplacian** `Δ` on `L²(E, ℂ)` with exact domain
`(sobolevToLp2 (E := E) (by norm_num : (0 : ℝ) ≤ 2)).toLinearMap.range`, sending
`sobolevToLp2 _ u` to `(laplacianH (E := E) ℂ 0 (u.copy (0 + 2) (zero_add 2).symm)).toLp`. -/
def laplacianPMap : Lp ℂ 2 (volume : Measure E) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure E) where
  domain := (sobolevToLp2 (E := E) (by norm_num : (0 : ℝ) ≤ 2)).toLinearMap.range
  toFun :=
    BesselPotentialSpace.toLpₗ E ℂ 0 2 ∘ₗ
      (laplacianH (E := E) ℂ 0).toLinearMap ∘ₗ
        ({ toFun := fun u : H^{2}(E, ℂ) ↦ u.copy (0 + 2) (zero_add 2).symm
           map_add' := fun _ _ ↦ BesselPotentialSpace.ext (by simp)
           map_smul' := fun _ _ ↦ BesselPotentialSpace.ext (by simp) } :
          H^{2}(E, ℂ) →ₗ[ℂ] H^{0 + 2}(E, ℂ)) ∘ₗ
          (LinearEquiv.ofInjective
            (sobolevToLp2 (E := E) (by norm_num : (0 : ℝ) ≤ 2)).toLinearMap
            (sobolevToLp2_injective (by norm_num : (0 : ℝ) ≤ 2))).symm.toLinearMap

/-- Definitional formula for the domain of `laplacianPMap`. -/
@[simp] theorem laplacianPMap_domain :
    (laplacianPMap (E := E)).domain =
      (sobolevToLp2 (E := E) (by norm_num : (0 : ℝ) ≤ 2)).toLinearMap.range := by rfl

/-- Canonical linear equivalence identifying `(laplacianPMap (E := E)).domain` in `L²(E, ℂ)` with
the Bessel-potential Sobolev space `H²(E, ℂ)`. -/
def domainToSobolevTwo : (laplacianPMap (E := E)).domain ≃ₗ[ℂ] H^{2}(E, ℂ) :=
  (LinearEquiv.ofInjective
    (sobolevToLp2 (E := E) (by norm_num : (0 : ℝ) ≤ 2)).toLinearMap
    (sobolevToLp2_injective (by norm_num : (0 : ℝ) ≤ 2))).symm

/-- Coercing `(domainToSobolevTwo (E := E)).symm u` to `L²(E, ℂ)` yields `sobolevToLp2 _ u`. -/
@[simp, grind =] theorem coe_domainToSobolevTwo_symm (u : H^{2}(E, ℂ)) :
    (((domainToSobolevTwo (E := E)).symm u : (laplacianPMap (E := E)).domain) :
      Lp ℂ 2 (volume : Measure E)) = sobolevToLp2 (E := E) (by norm_num : (0 : ℝ) ≤ 2) u := by
  rfl

/-- Embedding `domainToSobolevTwo ψ` back into `L²(E, ℂ)` recovers `ψ`. -/
@[simp, grind =] theorem sobolevToLp2_domainToSobolevTwo
    (ψ : (laplacianPMap (E := E)).domain) :
    sobolevToLp2 (E := E) (by norm_num : (0 : ℝ) ≤ 2) (domainToSobolevTwo ψ) =
      (ψ : Lp ℂ 2 (volume : Measure E)) := by
  let e := LinearEquiv.ofInjective
    (sobolevToLp2 (E := E) (by norm_num : (0 : ℝ) ≤ 2)).toLinearMap
    (sobolevToLp2_injective (by norm_num : (0 : ℝ) ≤ 2))
  have h := e.apply_symm_apply ψ
  exact congrArg Subtype.val h

/-- Applying `domainToSobolevTwo` to an embedded Sobolev element `sobolevToLp2 _ u` recovers `u`. -/
@[simp, grind =] theorem domainToSobolevTwo_sobolevToLp2 (u : H^{2}(E, ℂ))
    (hx : sobolevToLp2 (E := E) (by norm_num : (0 : ℝ) ≤ 2) u ∈
      (laplacianPMap (E := E)).domain) :
    domainToSobolevTwo ⟨sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u, hx⟩ = u := by
  apply sobolevToLp2_injective (by norm_num : (0 : ℝ) ≤ 2)
  rw [sobolevToLp2_domainToSobolevTwo]

/-- Evaluating `laplacianPMap` on a Sobolev element `sobolevToLp2 _ u` yields
`(laplacianH ℂ 0 (u.copy (0 + 2) (zero_add 2).symm)).toLp`. -/
@[simp, grind =] theorem laplacianPMap_apply_sobolevToLp2 (u : H^{2}(E, ℂ))
    (hx : sobolevToLp2 (E := E) (by norm_num : (0 : ℝ) ≤ 2) u ∈
      (laplacianPMap (E := E)).domain) :
    laplacianPMap ⟨sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u, hx⟩ =
      (laplacianH (E := E) ℂ 0 (u.copy (0 + 2) (zero_add 2).symm)).toLp := by
  have heq : (⟨sobolevToLp2 (E := E) (by norm_num : (0 : ℝ) ≤ 2) u, hx⟩ :
      (sobolevToLp2 (E := E) (by norm_num : (0 : ℝ) ≤ 2)).toLinearMap.range) =
      (LinearEquiv.ofInjective
        (sobolevToLp2 (E := E) (by norm_num : (0 : ℝ) ≤ 2)).toLinearMap
        (sobolevToLp2_injective (by norm_num : (0 : ℝ) ≤ 2))) u := rfl
  change (BesselPotentialSpace.toLpₗ E ℂ 0 2) (laplacianH (E := E) ℂ 0 (((LinearEquiv.ofInjective
    (sobolevToLp2 (E := E) (by norm_num : (0 : ℝ) ≤ 2)).toLinearMap
    (sobolevToLp2_injective (by norm_num : (0 : ℝ) ≤ 2))).symm
      ⟨sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u, hx⟩).copy (0 + 2) (zero_add 2).symm)) = _
  rw [heq, LinearEquiv.symm_apply_apply, BesselPotentialSpace.toLpₗ_apply]

private def besselInvWeight (ξ : E) : ℂ := (((1 + ‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ)

private def laplacianBesselSymbol (ξ : E) : ℂ :=
  (((-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) / (1 + ‖ξ‖ ^ 2)) : ℝ) : ℂ)

private theorem memLp_besselInvWeight :
    MemLp (besselInvWeight (E := E)) ∞ (volume : Measure E) := by
  have hcont : Continuous (besselInvWeight (E := E)) := Complex.continuous_ofReal.comp <|
    (by fun_prop : Continuous fun ξ : E ↦ 1 + ‖ξ‖ ^ 2).inv₀ fun ξ ↦
      (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2).ne'
  refine memLp_top_of_bound hcont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [besselInvWeight, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖ξ‖])

private theorem memLp_laplacianBesselSymbol :
    MemLp (laplacianBesselSymbol (E := E)) ∞ (volume : Measure E) := by
  have hcont : Continuous (laplacianBesselSymbol (E := E)) :=
    Complex.continuous_ofReal.comp <| Continuous.div (by fun_prop) (by fun_prop) fun ξ ↦
      (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2).ne'
  refine memLp_top_of_bound hcont.aestronglyMeasurable (4 * Real.pi ^ 2)
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [laplacianBesselSymbol, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg,
    abs_of_nonneg (by positivity), abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg ‖ξ‖, sq_nonneg Real.pi]

private theorem sobolevToLp2_two_eq_fourierMultiplierCLM (u : H^{2}(E, ℂ)) :
    sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u =
      Lp.fourierMultiplierCLM ℂ ((memLp_besselInvWeight (E := E)).toLp _) u.toLp := by
  have hw : (besselInvWeight (E := E)).HasTemperateGrowth := by
    have heq : (besselInvWeight (E := E)) =
        fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ ((-2 : ℝ) / 2) : ℝ) : ℂ) := by
      ext ξ; simp [besselInvWeight, show (-2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
    rw [heq]; fun_prop
  refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
    (μ := (volume : Measure E)) (p := 2)) ?_
  simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
  rw [toDistr_sobolevToLp2,
    ← Lp.fourierMultiplierCLM_toTemperedDistribution_eq u.toLp hw memLp_besselInvWeight]
  change u.toDistr = TemperedDistribution.fourierMultiplierCLM ℂ
    (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ)) (u.toLp : 𝓢'(E, ℂ))
  have hinv : TemperedDistribution.fourierMultiplierCLM ℂ
      (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ)) = besselPotential E ℂ (-2) := by
    rw [besselPotential]; congr 1; ext ξ
    simp [show (-2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
  rw [hinv, ← u.bessel_toDistr_eq_toLp, besselPotential_besselPotential_apply,
    show (2 : ℝ) + -2 = 0 by norm_num, besselPotential_zero, ContinuousLinearMap.id_apply]

private theorem toLp_laplacianH_zero_eq_fourierMultiplierCLM (u : H^{2}(E, ℂ)) :
    (laplacianH (E := E) ℂ 0 (u.copy (0 + 2) (zero_add 2).symm)).toLp =
      Lp.fourierMultiplierCLM ℂ ((memLp_laplacianBesselSymbol (E := E)).toLp _) u.toLp := by
  let v : H^{0 + 2}(E, ℂ) := u.copy (0 + 2) (zero_add 2).symm
  have hg : (fun x : E ↦ ((‖x‖ ^ 2 * (1 + ‖x‖ ^ 2) ^ (-1 : ℝ) : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  have hsymb : (laplacianBesselSymbol (E := E)) = ((-(2 * Real.pi) ^ 2 : ℝ) : ℂ) •
      fun x : E ↦ ((‖x‖ ^ 2 * (1 + ‖x‖ ^ 2) ^ (-1 : ℝ) : ℝ) : ℂ) := by
    ext ξ; simp only [laplacianBesselSymbol, Pi.smul_apply, smul_eq_mul, Real.rpow_neg_one]
    push_cast; ring
  have h2 : (laplacianBesselSymbol (E := E)).HasTemperateGrowth := by rw [hsymb]; fun_prop
  refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
    (μ := (volume : Measure E)) (p := 2)) ?_
  simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
  have hv_toLp : v.toLp = u.toLp := BesselPotentialSpace.toLp_copy u (zero_add 2).symm
  rw [← hv_toLp, ← (laplacianH (E := E) ℂ 0 v).bessel_toDistr_eq_toLp, besselPotential_zero,
    ContinuousLinearMap.id_apply, toDistr_laplacianH,
    ← Lp.fourierMultiplierCLM_toTemperedDistribution_eq v.toLp h2 memLp_laplacianBesselSymbol,
    ← v.bessel_toDistr_eq_toLp]
  have hcomp : Δ v.toDistr =
      besselPotential E ℂ (0 + 2) (besselPotential E ℂ (-2) (Δ v.toDistr)) := by
    rw [besselPotential_besselPotential_apply, show (-2 : ℝ) + (0 + 2) = 0 by ring,
      besselPotential_zero, ContinuousLinearMap.id_apply]
  rw [hcomp, besselPotential_neg_two_laplacian_eq, ContinuousLinearMap.map_smul_of_tower]
  have hcomm : besselPotential E ℂ (0 + 2) (TemperedDistribution.fourierMultiplierCLM ℂ
        (fun x : E ↦ ((‖x‖ ^ 2 * (1 + ‖x‖ ^ 2) ^ (-1 : ℝ) : ℝ) : ℂ)) v.toDistr) =
      TemperedDistribution.fourierMultiplierCLM ℂ
        (fun x : E ↦ ((‖x‖ ^ 2 * (1 + ‖x‖ ^ 2) ^ (-1 : ℝ) : ℝ) : ℂ))
        (besselPotential E ℂ (0 + 2) v.toDistr) := by
    rw [besselPotential, TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply hg
        (by fun_prop), mul_comm,
      ← TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) hg]
  rw [hcomm, ← Complex.coe_smul (-(2 * Real.pi) ^ 2), hsymb,
    TemperedDistribution.fourierMultiplierCLM_smul hg, smul_apply]

private theorem fourier_sobolevToLp2_two (u : H^{2}(E, ℂ)) :
    ((𝓕 (sobolevToLp2 (E := E) (by norm_num : (0 : ℝ) ≤ 2) u) :
        Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
      fun ξ ↦ besselInvWeight ξ * (𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) ξ := by
  rw [sobolevToLp2_two_eq_fourierMultiplierCLM, Lp.fourier_fourierMultiplierCLM]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) ((memLp_besselInvWeight (E := E)).toLp _) (𝓕 u.toLp),
    (memLp_besselInvWeight (E := E)).coeFn_toLp] with ξ h1 h2
  rw [h1, Pi.smul_apply', h2, smul_eq_mul]

private theorem fourier_laplacianPMap_sobolevToLp2 (u : H^{2}(E, ℂ))
    (hx : sobolevToLp2 (E := E) (by norm_num : (0 : ℝ) ≤ 2) u ∈
      (laplacianPMap (E := E)).domain) :
    ((𝓕 (laplacianPMap ⟨sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u, hx⟩) :
        Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
      fun ξ ↦ laplacianBesselSymbol ξ * (𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) ξ := by
  rw [laplacianPMap_apply_sobolevToLp2 u hx, toLp_laplacianH_zero_eq_fourierMultiplierCLM,
    Lp.fourier_fourierMultiplierCLM]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) ((memLp_laplacianBesselSymbol (E := E)).toLp _)
      (𝓕 u.toLp), (memLp_laplacianBesselSymbol (E := E)).coeFn_toLp] with ξ h1 h2
  rw [h1, Pi.smul_apply', h2, smul_eq_mul]

/-- Almost-everywhere Fourier multiplier action of `laplacianPMap`:
`𝓕(Δ ψ)(ξ) = -4 π² ‖ξ‖² (𝓕 ψ)(ξ)` for every `ψ ∈ (laplacianPMap (E := E)).domain`. -/
theorem fourier_laplacianPMap_ae (ψ : (laplacianPMap (E := E)).domain) :
    ((𝓕 (laplacianPMap ψ) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
      fun ξ ↦ ((-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
        (𝓕 (ψ : Lp ℂ 2 (volume : Measure E)) : Lp ℂ 2 (volume : Measure E)) ξ := by
  obtain ⟨u, hu⟩ := ψ.2
  have hx' : sobolevToLp2 (E := E) (by norm_num : (0 : ℝ) ≤ 2) u ∈
      (laplacianPMap (E := E)).domain := by rw [laplacianPMap_domain]; exact ⟨u, rfl⟩
  have hψ : ψ = ⟨sobolevToLp2 (E := E) (by norm_num : (0 : ℝ) ≤ 2) u, hx'⟩ := Subtype.ext hu.symm
  rw [hψ]
  filter_upwards [fourier_laplacianPMap_sobolevToLp2 u hx', fourier_sobolevToLp2_two u]
    with ξ hL hs
  rw [hL, hs, laplacianBesselSymbol, besselInvWeight]
  have h1_ne : (1 + (‖ξ‖ : ℂ) ^ 2) ≠ 0 :=
    by exact_mod_cast (by positivity : (1 + ‖ξ‖ ^ 2 : ℝ) ≠ 0)
  push_cast; field_simp [h1_ne]

private theorem lp2_norm_sq_eq_integral (f : Lp ℂ 2 (volume : Measure E)) :
    ‖f‖ ^ 2 = ∫ x : E, ‖(f : E → ℂ) x‖ ^ 2 ∧
      Integrable (fun x : E ↦ ‖(f : E → ℂ) x‖ ^ 2) (volume : Measure E) := by
  have hin : (⟪f, f⟫_ℂ).re = ‖f‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.ofReal_re]
  have hae : (fun x : E ↦ (⟪(f : E → ℂ) x, (f : E → ℂ) x⟫_ℂ).re) =
      fun x : E ↦ ‖(f : E → ℂ) x‖ ^ 2 := by
    ext x
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.ofReal_re]
  have hint : Integrable (fun x : E ↦ ‖(f : E → ℂ) x‖ ^ 2) (volume : Measure E) := by
    rw [← hae]; exact (L2.integrable_inner (𝕜 := ℂ) f f).re
  have hcomm : ∫ x : E, (⟪(f : E → ℂ) x, (f : E → ℂ) x⟫_ℂ).re =
      (∫ x : E, ⟪(f : E → ℂ) x, (f : E → ℂ) x⟫_ℂ).re :=
    Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) f f)
  refine ⟨?_, hint⟩
  rw [← hin, L2.inner_def, ← hcomm]
  exact integral_congr_ae (Filter.Eventually.of_forall (congrFun hae))

private theorem lp2_norm_sq_eq_integral_fourier (f : Lp ℂ 2 (volume : Measure E)) :
    ‖f‖ ^ 2 = ∫ ξ : E, ‖(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 ∧
      Integrable (fun ξ : E ↦ ‖(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2)
        (volume : Measure E) := by
  have hiso : ‖f‖ = ‖(𝓕 f : Lp ℂ 2 (volume : Measure E))‖ :=
    ((Lp.fourierTransformₗᵢ E ℂ).norm_map f).symm
  rw [hiso]; exact lp2_norm_sq_eq_integral (𝓕 f : Lp ℂ 2 (volume : Measure E))

/-- **Lower `H²` graph-norm bound**: for every `u ∈ H²(E, ℂ)`,
`‖u‖² ≤ 2 (‖sobolevToLp2 _ u‖² + ‖laplacianPMap ⟨sobolevToLp2 _ u, hx⟩‖²)`. -/
theorem norm_sq_le_two_mul_graphNorm_sq (u : H^{2}(E, ℂ))
    (hx : sobolevToLp2 (E := E) (by norm_num : (0 : ℝ) ≤ 2) u ∈
      (laplacianPMap (E := E)).domain) :
    ‖u‖ ^ 2 ≤ 2 * (‖sobolevToLp2 (E := E) (by norm_num : (0 : ℝ) ≤ 2) u‖ ^ 2 +
      ‖laplacianPMap ⟨sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u, hx⟩‖ ^ 2) := by
  rw [← BesselPotentialSpace.norm_toLp_eq u]
  obtain ⟨hu_eq, hu_int⟩ := lp2_norm_sq_eq_integral_fourier u.toLp
  obtain ⟨hs_eq, hs_int⟩ :=
    lp2_norm_sq_eq_integral_fourier (sobolevToLp2 (E := E) (by norm_num : (0 : ℝ) ≤ 2) u)
  obtain ⟨hL_eq, hL_int⟩ :=
    lp2_norm_sq_eq_integral_fourier (laplacianPMap ⟨sobolevToLp2 (by norm_num) u, hx⟩)
  rw [hu_eq, hs_eq, hL_eq, ← integral_add hs_int hL_int, ← integral_const_mul]
  refine integral_mono_ae hu_int ((hs_int.add hL_int).const_mul 2) ?_
  filter_upwards [fourier_sobolevToLp2_two u, fourier_laplacianPMap_sobolevToLp2 u hx]
    with ξ hs hL
  rw [hs, hL, norm_mul, norm_mul, mul_pow, mul_pow, besselInvWeight, laplacianBesselSymbol,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  set r : ℝ := ‖ξ‖ ^ 2
  set c : ℝ := 4 * Real.pi ^ 2
  have hr : 0 ≤ r := sq_nonneg ‖ξ‖
  have hc : 1 ≤ c := by dsimp only [c]; nlinarith [Real.two_le_pi]
  have hden : 0 < (1 + r) ^ 2 := by positivity
  have hcr : (1 + r) ^ 2 ≤ 2 * (1 + (c * r) ^ 2) := by
    have h1 : 1 + r ≤ 1 + c * r := by nlinarith
    have h2 : (1 + r) ^ 2 ≤ (1 + c * r) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (1 - c * r)]
  have hcoef : 1 ≤ 2 * (((1 + r)⁻¹) ^ 2 + (-(c * r) / (1 + r)) ^ 2) := by
    rw [show ((1 + r)⁻¹) ^ 2 + (-(c * r) / (1 + r)) ^ 2 =
      (1 + (c * r) ^ 2) / (1 + r) ^ 2 by field_simp [hden.ne']]
    rw [← mul_div_assoc, one_le_div hden]
    exact hcr
  nlinarith [sq_nonneg ‖(𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) ξ‖]

/-- **Upper `H²` graph-norm bound**: for every `u ∈ H²(E, ℂ)`,
`‖sobolevToLp2 _ u‖² + ‖laplacianPMap ⟨sobolevToLp2 _ u, hx⟩‖² ≤ (4 π²)² ‖u‖²`. -/
theorem graphNorm_sq_le_mul_norm_sq (u : H^{2}(E, ℂ))
    (hx : sobolevToLp2 (E := E) (by norm_num : (0 : ℝ) ≤ 2) u ∈
      (laplacianPMap (E := E)).domain) :
    ‖sobolevToLp2 (E := E) (by norm_num : (0 : ℝ) ≤ 2) u‖ ^ 2 +
      ‖laplacianPMap ⟨sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u, hx⟩‖ ^ 2 ≤
      (4 * Real.pi ^ 2) ^ 2 * ‖u‖ ^ 2 := by
  rw [← BesselPotentialSpace.norm_toLp_eq u]
  obtain ⟨hu_eq, hu_int⟩ := lp2_norm_sq_eq_integral_fourier u.toLp
  obtain ⟨hs_eq, hs_int⟩ :=
    lp2_norm_sq_eq_integral_fourier (sobolevToLp2 (E := E) (by norm_num : (0 : ℝ) ≤ 2) u)
  obtain ⟨hL_eq, hL_int⟩ :=
    lp2_norm_sq_eq_integral_fourier (laplacianPMap ⟨sobolevToLp2 (by norm_num) u, hx⟩)
  rw [hu_eq, hs_eq, hL_eq, ← integral_add hs_int hL_int, ← integral_const_mul]
  refine integral_mono_ae (hs_int.add hL_int) (hu_int.const_mul _) ?_
  filter_upwards [fourier_sobolevToLp2_two u, fourier_laplacianPMap_sobolevToLp2 u hx]
    with ξ hs hL
  rw [hs, hL, norm_mul, norm_mul, mul_pow, mul_pow, besselInvWeight, laplacianBesselSymbol,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  set r : ℝ := ‖ξ‖ ^ 2
  set c : ℝ := 4 * Real.pi ^ 2
  have hr : 0 ≤ r := sq_nonneg ‖ξ‖
  have hc : 1 ≤ c := by dsimp only [c]; nlinarith [Real.two_le_pi]
  have hden : 0 < (1 + r) ^ 2 := by positivity
  have hcr : 1 + (c * r) ^ 2 ≤ c ^ 2 * (1 + r) ^ 2 := by nlinarith [sq_nonneg r]
  have hcoef : ((1 + r)⁻¹) ^ 2 + (-(c * r) / (1 + r)) ^ 2 ≤ c ^ 2 := by
    rw [show ((1 + r)⁻¹) ^ 2 + (-(c * r) / (1 + r)) ^ 2 =
      (1 + (c * r) ^ 2) / (1 + r) ^ 2 by field_simp [hden.ne']]
    rwa [div_le_iff₀ hden]
  nlinarith [sq_nonneg ‖(𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) ξ‖]

/-- **Domain pullback `H²` bound**: for every `ψ ∈ (laplacianPMap (E := E)).domain`,
`‖domainToSobolevTwo ψ‖² ≤ 2 (‖ψ‖² + ‖laplacianPMap ψ‖²)`. -/
theorem norm_domainToSobolevTwo_sq_le (ψ : (laplacianPMap (E := E)).domain) :
    ‖domainToSobolevTwo ψ‖ ^ 2 ≤
      2 * (‖(ψ : Lp ℂ 2 (volume : Measure E))‖ ^ 2 + ‖laplacianPMap ψ‖ ^ 2) := by
  let u := domainToSobolevTwo ψ
  have hx : sobolevToLp2 (E := E) (by norm_num : (0 : ℝ) ≤ 2) u ∈
      (laplacianPMap (E := E)).domain := by
    rw [sobolevToLp2_domainToSobolevTwo]; exact ψ.2
  have hψ : (⟨sobolevToLp2 (E := E) (by norm_num : (0 : ℝ) ≤ 2) u, hx⟩ :
      (laplacianPMap (E := E)).domain) = ψ :=
    Subtype.ext (sobolevToLp2_domainToSobolevTwo ψ)
  simpa only [u, sobolevToLp2_domainToSobolevTwo, hψ] using norm_sq_le_two_mul_graphNorm_sq u hx

/-- `laplacianPMap` is formally self-adjoint (symmetric) on its `H²(E, ℂ)` domain. -/
theorem isFormalAdjoint_laplacianPMap :
    (laplacianPMap (E := E)).IsFormalAdjoint (laplacianPMap (E := E)) := by
  intro x y; obtain ⟨u, hu⟩ := x.2; obtain ⟨v, hv⟩ := y.2
  have hx' : sobolevToLp2 (E := E) (by norm_num : (0 : ℝ) ≤ 2) u ∈
      (laplacianPMap (E := E)).domain := by rw [laplacianPMap_domain]; exact ⟨u, rfl⟩
  have hy' : sobolevToLp2 (E := E) (by norm_num : (0 : ℝ) ≤ 2) v ∈
      (laplacianPMap (E := E)).domain := by rw [laplacianPMap_domain]; exact ⟨v, rfl⟩
  have hx : x = ⟨sobolevToLp2 (E := E) (by norm_num : (0 : ℝ) ≤ 2) u, hx'⟩ := Subtype.ext hu.symm
  have hy : y = ⟨sobolevToLp2 (E := E) (by norm_num : (0 : ℝ) ≤ 2) v, hy'⟩ := Subtype.ext hv.symm
  rw [hx, hy, ← Lp.inner_fourier_eq]
  conv_rhs => rw [← Lp.inner_fourier_eq]
  rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [fourier_laplacianPMap_sobolevToLp2 u hx', fourier_sobolevToLp2_two v,
    fourier_sobolevToLp2_two u, fourier_laplacianPMap_sobolevToLp2 v hy']
    with ξ hLu hvv huu hLv
  rw [hLu, hLv, huu, hvv]
  have hconj1 : (starRingEnd ℂ) (laplacianBesselSymbol ξ) = laplacianBesselSymbol ξ :=
    Complex.conj_ofReal _
  have hconj2 : (starRingEnd ℂ) (besselInvWeight ξ) = besselInvWeight ξ := Complex.conj_ofReal _
  simp only [RCLike.inner_apply', map_mul, hconj1, hconj2]; ring

/-- **Fourier quadratic-form identity** for `laplacianPMap`:
`⟪ψ, laplacianPMap ψ⟫_ℂ = -∫ 4 π² ‖ξ‖² ‖(𝓕 ψ)(ξ)‖² dξ`. -/
theorem inner_laplacianPMap_self_eq_neg_integral (ψ : (laplacianPMap (E := E)).domain) :
    ⟪(ψ : Lp ℂ 2 (volume : Measure E)), laplacianPMap ψ⟫_ℂ =
      -((∫ ξ : E, 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 *
        ‖(𝓕 (ψ : Lp ℂ 2 (volume : Measure E)) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 : ℝ) : ℂ) := by
  set f : Lp ℂ 2 (volume : Measure E) := 𝓕 (ψ : Lp ℂ 2 (volume : Measure E))
  rw [← Lp.inner_fourier_eq (ψ : Lp ℂ 2 (volume : Measure E)) (laplacianPMap ψ), L2.inner_def,
    ← Complex.ofReal_neg, ← integral_neg, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [fourier_laplacianPMap_ae ψ] with ξ hL
  rw [hL, RCLike.inner_apply']
  have hz : (starRingEnd ℂ) (f ξ) * f ξ = ((‖f ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc (starRingEnd ℂ) (f ξ) * (((-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * f ξ)
      = ((-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * ((starRingEnd ℂ) (f ξ) * f ξ) := by ring
    _ = _ := by rw [hz]; push_cast; ring

/-- Nonpositivity of the quadratic form of `laplacianPMap` (equivalently, nonnegativity of
`-Δ`): `Re ⟪ψ, laplacianPMap ψ⟫_ℂ ≤ 0` for every `ψ ∈ (laplacianPMap (E := E)).domain`. -/
theorem re_inner_laplacianPMap_nonpos (ψ : (laplacianPMap (E := E)).domain) :
    (⟪(ψ : Lp ℂ 2 (volume : Measure E)), laplacianPMap ψ⟫_ℂ).re ≤ 0 := by
  rw [inner_laplacianPMap_self_eq_neg_integral, Complex.neg_re, Complex.ofReal_re]
  exact neg_nonpos.mpr (integral_nonneg fun _ ↦ by positivity)

private def resolventSymbol (σ : ℝ) (ξ : E) : ℂ :=
  ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) /
    (((-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) + (σ : ℂ) * Complex.I)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem resolventSymbol_denom_ne_zero {σ : ℝ} (hσ : σ ≠ 0) (ξ : E) :
    (((-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) + (σ : ℂ) * Complex.I) ≠ 0 := fun h0 ↦ by
  have him := congrArg Complex.im h0
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.I_re,
    Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add] at him
  exact hσ him

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_resolventSymbol_le {σ : ℝ} (hσ : σ ≠ 0) (ξ : E) :
    ‖resolventSymbol σ ξ‖ ≤ |σ|⁻¹ + (4 * Real.pi ^ 2)⁻¹ := by
  set d : ℂ := (((-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) + (σ : ℂ) * Complex.I)
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr (resolventSymbol_denom_ne_zero hσ ξ)
  have him_val : d.im = σ := by
    simp only [d, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.I_re,
      Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add]
  have hre_val : d.re = -(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) := by
    simp only [d, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero]; ring
  have hσ_le : |σ| ≤ ‖d‖ := him_val ▸ Complex.abs_im_le_norm d
  have hre_le : 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 ≤ ‖d‖ := by
    have h1 : |d.re| ≤ ‖d‖ := Complex.abs_re_le_norm d
    rwa [hre_val, abs_neg, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4),
      abs_of_nonneg (sq_nonneg Real.pi), abs_of_nonneg (sq_nonneg ‖ξ‖)] at h1
  have h1_le : 1 / ‖d‖ ≤ |σ|⁻¹ := by rw [one_div]; exact inv_anti₀ (abs_pos.mpr hσ) hσ_le
  have h2_le : ‖ξ‖ ^ 2 / ‖d‖ ≤ (4 * Real.pi ^ 2)⁻¹ := by
    rw [div_le_iff₀ hd_pos]; have hc : 0 < 4 * Real.pi ^ 2 := by positivity
    calc ‖ξ‖ ^ 2 = (4 * Real.pi ^ 2)⁻¹ * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) := by field_simp [hc.ne']
      _ ≤ (4 * Real.pi ^ 2)⁻¹ * ‖d‖ := by gcongr
  rw [resolventSymbol, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    show (1 + ‖ξ‖ ^ 2) / ‖d‖ = 1 / ‖d‖ + ‖ξ‖ ^ 2 / ‖d‖ by ring]
  exact add_le_add h1_le h2_le

private theorem memLp_resolventSymbol {σ : ℝ} (hσ : σ ≠ 0) :
    MemLp (resolventSymbol (E := E) σ) ∞ (volume : Measure E) :=
  memLp_top_of_bound (Continuous.div (by fun_prop) (by fun_prop)
    (resolventSymbol_denom_ne_zero hσ)).aestronglyMeasurable
    (|σ|⁻¹ + (4 * Real.pi ^ 2)⁻¹) (Filter.Eventually.of_forall (norm_resolventSymbol_le hσ))

private theorem surjective_laplacianPMap_add_smul_I {σ : ℝ} (hσ : σ ≠ 0)
    (φ : Lp ℂ 2 (volume : Measure E)) :
    ∃ ψ : (laplacianPMap (E := E)).domain,
      laplacianPMap ψ + ((σ : ℂ) * Complex.I) • (ψ : Lp ℂ 2 (volume : Measure E)) = φ := by
  set g : Lp ℂ 2 (volume : Measure E) :=
    Lp.fourierMultiplierCLM ℂ ((memLp_resolventSymbol (E := E) hσ).toLp _) φ
  set u : H^{2}(E, ℂ) := (BesselPotentialSpace.toLpₗᵢ E ℂ 2 2).symm g
  have hu_toLp : u.toLp = g := by
    rw [← BesselPotentialSpace.toLpₗᵢ_apply, LinearIsometryEquiv.apply_symm_apply]
  set ψu : Lp ℂ 2 (volume : Measure E) := sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u
  have hmem : ψu ∈ (laplacianPMap (E := E)).domain := by rw [laplacianPMap_domain]; exact ⟨u, rfl⟩
  refine ⟨⟨ψu, hmem⟩, ?_⟩; apply (Lp.fourierTransformₗᵢ E ℂ).injective
  have hF : ∀ f : Lp ℂ 2 (volume : Measure E), (Lp.fourierTransformₗᵢ E ℂ) f = 𝓕 f := fun _ ↦ rfl
  rw [map_add, map_smul, hF, hF, hF]; apply Lp.ext
  filter_upwards [Lp.coeFn_add (𝓕 (laplacianPMap ⟨ψu, hmem⟩))
      (((σ : ℂ) * Complex.I) • 𝓕 ψu), Lp.coeFn_smul ((σ : ℂ) * Complex.I) (𝓕 ψu),
    fourier_laplacianPMap_sobolevToLp2 u hmem, fourier_sobolevToLp2_two u,
    show (𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
        fun ξ ↦ resolventSymbol σ ξ * (𝓕 φ : Lp ℂ 2 (volume : Measure E)) ξ by
      rw [hu_toLp, Lp.fourier_fourierMultiplierCLM]
      filter_upwards [Lp.coeFn_lpSMul (r := 2) ((memLp_resolventSymbol (E := E) hσ).toLp _) (𝓕 φ),
        (memLp_resolventSymbol (E := E) hσ).coeFn_toLp] with ξ h1 h2
      rw [h1, Pi.smul_apply', h2, smul_eq_mul]] with ξ hadd hs hLu hsu hgu
  simp only [hadd, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul]; rw [hLu, hsu, hgu]
  have h1_ne : (1 + (‖ξ‖ : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (by positivity : (1 + ‖ξ‖ ^ 2 : ℝ) ≠ 0)
  have hd_ne : (-(4 * (Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2) + (σ : ℂ) * Complex.I) ≠ 0 := by
    have h0 := resolventSymbol_denom_ne_zero hσ ξ; push_cast at h0; exact h0
  have hnum : laplacianBesselSymbol ξ + (σ : ℂ) * Complex.I * besselInvWeight ξ =
      (-(4 * (Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2) + (σ : ℂ) * Complex.I) /
        (1 + (‖ξ‖ : ℂ) ^ 2) := by
    simp only [laplacianBesselSymbol, besselInvWeight]; push_cast
    simp only [div_eq_mul_inv]; ring
  have hden : resolventSymbol σ ξ = (1 + (‖ξ‖ : ℂ) ^ 2) /
      (-(4 * (Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2) + (σ : ℂ) * Complex.I) := by
    simp only [resolventSymbol]; push_cast; ring
  have hprod : (laplacianBesselSymbol ξ + (σ : ℂ) * Complex.I * besselInvWeight ξ) *
      resolventSymbol σ ξ = 1 := by rw [hnum, hden, div_mul_div_cancel₀ h1_ne, div_self hd_ne]
  calc laplacianBesselSymbol ξ * (resolventSymbol σ ξ * (𝓕 φ : Lp ℂ 2 volume) ξ) +
        (σ : ℂ) * Complex.I *
          (besselInvWeight ξ * (resolventSymbol σ ξ * (𝓕 φ : Lp ℂ 2 volume) ξ))
      = (laplacianBesselSymbol ξ + (σ : ℂ) * Complex.I * besselInvWeight ξ) *
          resolventSymbol σ ξ * (𝓕 φ : Lp ℂ 2 volume) ξ := by ring
    _ = (𝓕 φ : Lp ℂ 2 volume) ξ := by rw [hprod, one_mul]

/-- Surjectivity of `laplacianPMap + i I`. -/
theorem surjective_laplacianPMap_add_I (φ : Lp ℂ 2 (volume : Measure E)) :
    ∃ ψ : (laplacianPMap (E := E)).domain,
      laplacianPMap ψ + Complex.I • (ψ : Lp ℂ 2 (volume : Measure E)) = φ := by
  simpa using surjective_laplacianPMap_add_smul_I (E := E) one_ne_zero φ

/-- Surjectivity of `laplacianPMap - i I`. -/
theorem surjective_laplacianPMap_sub_I (φ : Lp ℂ 2 (volume : Measure E)) :
    ∃ ψ : (laplacianPMap (E := E)).domain,
      laplacianPMap ψ - Complex.I • (ψ : Lp ℂ 2 (volume : Measure E)) = φ := by
  simpa [sub_eq_add_neg, neg_smul] using
    surjective_laplacianPMap_add_smul_I (E := E) (by norm_num : (-1 : ℝ) ≠ 0) φ

/-- **Self-adjointness of `laplacianPMap`** on `L²(E, ℂ)` with exact domain `H²(E, ℂ)`. -/
theorem isSelfAdjoint_laplacianPMap : IsSelfAdjoint (laplacianPMap (E := E)) := by
  rw [LinearPMap.isSelfAdjoint_def]
  refine (isFormalAdjoint_laplacianPMap (E := E)).adjoint_eq_of_smul_sub_surjective (c := Complex.I)
    (fun φ ↦ ?_) (fun φ ↦ ?_)
  · obtain ⟨ψ, hψ⟩ := surjective_laplacianPMap_sub_I (E := E) (-φ)
    exact ⟨ψ, by dsimp only; rw [← neg_sub, hψ, neg_neg]⟩
  · obtain ⟨ψ, hψ⟩ := surjective_laplacianPMap_add_I (E := E) (-φ)
    refine ⟨ψ, ?_⟩
    simp only [Complex.conj_I, neg_smul]
    calc -(Complex.I • (ψ : Lp ℂ 2 (volume : Measure E))) - laplacianPMap ψ
        = -(laplacianPMap ψ + Complex.I • (ψ : Lp ℂ 2 (volume : Measure E))) := by abel
      _ = φ := by rw [hψ, neg_neg]

end LaplacianPMap

end PDE

end
