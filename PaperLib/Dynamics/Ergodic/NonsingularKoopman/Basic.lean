module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Nonsingular $L^2$ Koopman Operators and Their $K^* \circ K$ Multiplication Law

This module develops $L^2(\mu)$ Koopman operators for nonsingular (quasi-measure-preserving) maps
whose pushforward measure is dominated by a finite scalar multiple of the reference measure,
together with their $K^* \circ K$ multiplication representation and concrete real-line witnesses:

1. **Measure domination and Radon--Nikodym bridges**:
   `PaperLib.MeasureTheory.Measure.quasiMeasurePreserving_of_map_le_smul`,
   `PaperLib.MeasureTheory.map_le_smul_of_rnDeriv_le`,
   `PaperLib.MeasureTheory.Measure.rnDeriv_le_of_le_smul`,
   `PaperLib.MeasureTheory.Measure.toReal_rnDeriv_le_of_le_smul`,
   `PaperLib.MeasureTheory.Measure.map_comp_le_smul`, and
   `PaperLib.MeasureTheory.Measure.map_iterate_le_smul`.
2. **Nonsingular $L^2(\mu)$ Koopman operators**: for a measurable self-map `f : X → X` on `(X, μ)`
   satisfying `Measure.map f μ ≤ (c : ℝ≥0∞) • μ` (`c : ℝ≥0`), the bounded `𝕜`-linear operator
   `PaperLib.MeasureTheory.nonsingularKoopmanL2` (`[RCLike 𝕜]`) on `Lp 𝕜 2 μ`, its
   Radon--Nikodym constructor `PaperLib.MeasureTheory.nonsingularKoopmanL2OfRnDeriv`, operator norm
   bound `√(c : ℝ)`, identity/composition/iterate laws, and agreement with
   `MeasureTheory.Lp.compMeasurePreserving` for measure-preserving maps.
3. **Multiplication representation of $K^* \circ K$**: when `μ` is σ-finite and
   `ρ x = ((Measure.map f μ).rnDeriv μ x).toReal`, the inner-product change-of-variables
   identities `PaperLib.MeasureTheory.inner_nonsingularKoopmanL2_eq_integral_withDensity` and
   `PaperLib.MeasureTheory.inner_nonsingularKoopmanL2_eq_integral_rnDeriv`, together with the
   pointwise multiplication identity
   `PaperLib.MeasureTheory.adjoint_comp_nonsingularKoopmanL2_ae_eq`:
   `⇑(K.adjoint (K g)) =ᵐ[μ] fun x ↦ ρ x • g x`.
4. **Concrete private witnesses**: scaling maps `x ↦ 2 * x` (strict contraction with `c = 1 / 2`
   and `K^* ∘ K = (2⁻¹ : 𝕜) • id`) and `x ↦ (1 / 2) * x` (strict expansion with `c = 2` and
   `K^* ∘ K = (2 : 𝕜) • id`) on `(ℝ, volume)`, plus the half-contraction `x ↦ x / 2` on the
   probability space `(ℝ, volume.restrict (Set.Ioc 0 1))` exhibiting a non-constant
   Radon--Nikodym density `2 * (Set.Ioc 0 (1 / 2)).indicator 1`.

## Main definitions

* `PaperLib.MeasureTheory.nonsingularKoopmanL2`: bounded `𝕜`-linear Koopman composition operator
  on `Lp 𝕜 2 μ` for a measurable self-map satisfying `Measure.map f μ ≤ (c : ℝ≥0∞) • μ`.
* `PaperLib.MeasureTheory.nonsingularKoopmanL2OfRnDeriv`: Radon--Nikodym constructor for the
  nonsingular $L^2(\mu)$ Koopman operator from a `μ`-a.e. bounded pushforward derivative.

## Main results

* `PaperLib.MeasureTheory.Measure.quasiMeasurePreserving_of_map_le_smul`,
  `PaperLib.MeasureTheory.map_le_smul_of_rnDeriv_le`,
  `PaperLib.MeasureTheory.Measure.rnDeriv_le_of_le_smul`,
  `PaperLib.MeasureTheory.Measure.toReal_rnDeriv_le_of_le_smul`,
  `PaperLib.MeasureTheory.Measure.map_comp_le_smul`,
  `PaperLib.MeasureTheory.Measure.map_iterate_le_smul`: pushforward domination and Radon--Nikodym
  bridges.
* `PaperLib.MeasureTheory.eLpNorm_compQuasiMeasurePreserving_le`,
  `PaperLib.MeasureTheory.AEEqFun.compQuasiMeasurePreserving_mem_Lp_nonsingular_koopman`:
  $L^2(\mu)$ seminorm bound and membership for quasi-measure-preserving pullbacks.
* `PaperLib.MeasureTheory.nonsingularKoopmanL2_def`,
  `PaperLib.MeasureTheory.coeFn_nonsingularKoopmanL2`,
  `PaperLib.MeasureTheory.norm_nonsingularKoopmanL2_le`,
  `PaperLib.MeasureTheory.norm_nonsingularKoopmanL2_apply_le`,
  `PaperLib.MeasureTheory.nonsingularKoopmanL2_congr`,
  `PaperLib.MeasureTheory.nonsingularKoopmanL2_id`,
  `PaperLib.MeasureTheory.nonsingularKoopmanL2_comp`,
  `PaperLib.MeasureTheory.nonsingularKoopmanL2_pow`,
  `PaperLib.MeasureTheory.nonsingularKoopmanL2_iterate_apply`,
  `PaperLib.MeasureTheory.coeFn_nonsingularKoopmanL2_iterate`,
  `PaperLib.MeasureTheory.nonsingularKoopmanL2OfRnDeriv_def`,
  `PaperLib.MeasureTheory.coeFn_nonsingularKoopmanL2OfRnDeriv`,
  `PaperLib.MeasureTheory.norm_nonsingularKoopmanL2OfRnDeriv_le`,
  `PaperLib.MeasureTheory.nonsingularKoopmanL2_of_measurePreserving`: basic API, operator norm
  bounds, functoriality, and measure-preserving comparison.
* `PaperLib.MeasureTheory.inner_nonsingularKoopmanL2_comp_left`,
  `PaperLib.MeasureTheory.inner_nonsingularKoopmanL2_eq_integral_map`,
  `PaperLib.MeasureTheory.inner_nonsingularKoopmanL2_eq_inner_map`,
  `PaperLib.MeasureTheory.inner_nonsingularKoopmanL2_eq_integral_withDensity`,
  `PaperLib.MeasureTheory.inner_nonsingularKoopmanL2_eq_integral_rnDeriv`,
  `PaperLib.MeasureTheory.inner_nonsingularKoopmanL2_eq_integral_rnDeriv_mul`,
  `PaperLib.MeasureTheory.norm_sq_nonsingularKoopmanL2_eq_integral_rnDeriv`,
  `PaperLib.MeasureTheory.inner_adjoint_comp_nonsingularKoopmanL2`,
  `PaperLib.MeasureTheory.memLp_toReal_rnDeriv_smul`,
  `PaperLib.MeasureTheory.adjoint_comp_nonsingularKoopmanL2_ae_eq`,
  `PaperLib.MeasureTheory.adjoint_comp_nonsingularKoopmanL2_eq_toLp`,
  `PaperLib.MeasureTheory.adjoint_comp_nonsingularKoopmanL2_of_withDensity`,
  `PaperLib.MeasureTheory.adjoint_comp_nonsingularKoopmanL2_of_measurePreserving`: weighted inner
  product identities and Radon--Nikodym multiplication representation of $K^* \circ K$.

## References

* T. Eisner, B. Farkas, M. Haase, and R. Nagel, *Operator Theoretic Aspects of Ergodic Theory*,
  Graduate Texts in Mathematics 272, Springer, 2015, DOI `10.1007/978-3-319-16898-2`,
  ISBN `978-3-319-16897-5`.
* R. K. Singh and J. S. Manhas, *Composition Operators on Function Spaces*, North-Holland
  Mathematics Studies 179, North-Holland, 1993, DOI `10.1016/S0304-0208(08)X7086-0`,
  ISBN `978-0-444-81593-4`.
* A. Lasota and M. C. Mackey, *Chaos, Fractals, and Noise*, 2nd ed., Applied Mathematical Sciences
  97, Springer, 1994, DOI `10.1007/978-1-4612-4286-4`, ISBN `978-1-4612-8723-0`.
* M. Korda and I. Mezić, *On Convergence of Extended Dynamic Mode Decomposition to the Koopman
  Operator*, J. Nonlinear Sci. 28 (2018), 687–710, DOI `10.1007/s00332-017-9423-0`.
-/

public section

open Filter Function Set _root_.MeasureTheory
open scoped ENNReal InnerProductSpace NNReal

namespace PaperLib

namespace MeasureTheory

/-! ### 1. Measure domination and Radon--Nikodym bridges -/

section MeasureBridges

/-- A measurable map whose pushforward is bounded by a multiple of `ν` is quasi-measure
preserving. -/
theorem Measure.quasiMeasurePreserving_of_map_le_smul {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} {f : X → Y} {C : ℝ≥0∞}
    (hf : Measurable f) (hbound : Measure.map f μ ≤ C • ν) :
    QuasiMeasurePreserving f μ ν :=
  ⟨hf.aemeasurable, Measure.absolutelyContinuous_of_le_smul hbound⟩

/-- A quasi-measure-preserving map whose Radon--Nikodym derivative is bounded `ν`-almost everywhere
by `C` has pushforward bounded by `C • ν`. -/
theorem map_le_smul_of_rnDeriv_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} {C : ℝ≥0∞}
    (hf : QuasiMeasurePreserving f μ ν) [Measure.HaveLebesgueDecomposition (Measure.map f μ) ν]
    (hrn : ∀ᵐ x ∂ν, (Measure.map f μ).rnDeriv ν x ≤ C) :
    Measure.map f μ ≤ C • ν := by
  rw [← Measure.withDensity_rnDeriv_eq (Measure.map f μ) ν hf.absolutelyContinuous,
    ← withDensity_const C]
  exact withDensity_mono hrn

/-- If `μ ≤ C • ν` and `ν` is σ-finite, then the Radon--Nikodym derivative `μ.rnDeriv ν` is
bounded `ν`-almost everywhere by `C`. -/
theorem Measure.rnDeriv_le_of_le_smul {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [SigmaFinite ν] {C : ℝ≥0∞} (hbound : μ ≤ C • ν) :
    ∀ᵐ x ∂ν, μ.rnDeriv ν x ≤ C := by
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv μ ν)
    fun s _ _ ↦ ?_
  calc
    ∫⁻ x in s, μ.rnDeriv ν x ∂ν ≤ μ s := Measure.setLIntegral_rnDeriv_le s
    _ ≤ (C • ν) s := hbound s
    _ = ∫⁻ _ in s, C ∂ν := by rw [setLIntegral_const, smul_apply, smul_eq_mul]

/-- If `μ ≤ (c : ℝ≥0∞) • ν` for `c : ℝ≥0` and `ν` is σ-finite, then the real Radon--Nikodym
density `(μ.rnDeriv ν x).toReal` is bounded `ν`-almost everywhere by `c`. -/
theorem Measure.toReal_rnDeriv_le_of_le_smul {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [SigmaFinite ν] {c : ℝ≥0} (hbound : μ ≤ (c : ℝ≥0∞) • ν) :
    ∀ᵐ x ∂ν, (μ.rnDeriv ν x).toReal ≤ (c : ℝ) := by
  filter_upwards [Measure.rnDeriv_le_of_le_smul hbound] with x hx
  simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hx

/-- Composition preserves pushforward domination by scalar multiples of measures. -/
theorem Measure.map_comp_le_smul {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {μ : Measure X} {ν : Measure Y} {ξ : Measure Z}
    {f : Y → Z} {g : X → Y} (hf : Measurable f) (hg : Measurable g)
    {cf cg : ℝ≥0∞} (hfb : Measure.map f ν ≤ cf • ξ) (hgb : Measure.map g μ ≤ cg • ν) :
    Measure.map (f ∘ g) μ ≤ (cf * cg) • ξ := by
  rw [← Measure.map_map hf hg]
  refine Measure.le_iff.2 fun s hs ↦ ?_
  calc
    Measure.map f (Measure.map g μ) s = (Measure.map g μ) (f ⁻¹' s) := Measure.map_apply hf hs
    _ ≤ (cg • ν) (f ⁻¹' s) := hgb (f ⁻¹' s)
    _ = cg * Measure.map f ν s := by rw [smul_apply, Measure.map_apply hf hs, smul_eq_mul]
    _ ≤ cg * (cf • ξ) s := mul_le_mul_right (hfb s) cg
    _ = ((cf * cg) • ξ) s := by rw [smul_apply, smul_eq_mul, smul_apply, smul_eq_mul,
      mul_comm cf cg, mul_assoc]

/-- Iterates of a measurable self-map with `Measure.map f μ ≤ (c : ℝ≥0∞) • μ` satisfy
`Measure.map (f^[n]) μ ≤ ((c ^ n : ℝ≥0) : ℝ≥0∞) • μ`. -/
theorem Measure.map_iterate_le_smul {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → X}
    (hf : Measurable f) {c : ℝ≥0} (hbound : Measure.map f μ ≤ (c : ℝ≥0∞) • μ) (n : ℕ) :
    Measure.map (f^[n]) μ ≤ ((c ^ n : ℝ≥0) : ℝ≥0∞) • μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ, pow_succ, ENNReal.coe_mul]
    exact Measure.map_comp_le_smul (hf.iterate n) hf ih hbound

end MeasureBridges

/-! ### 2. Nonsingular $L^2(\mu)$ Koopman operators -/

section NonsingularKoopman

variable (𝕜 : Type*) [RCLike 𝕜] {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The $L^2(\mu)$ seminorm of `φ` pulled back along a measurable map satisfying
`Measure.map f μ ≤ (c : ℝ≥0∞) • μ` is bounded by `c ^ (1 / 2) * eLpNorm ⇑φ 2 μ`. -/
theorem eLpNorm_compQuasiMeasurePreserving_le {f : X → X} (hf : Measurable f) {c : ℝ≥0}
    (hbound : Measure.map f μ ≤ (c : ℝ≥0∞) • μ) (φ : Lp 𝕜 2 μ) :
    eLpNorm ((φ : X →ₘ[μ] 𝕜).compQuasiMeasurePreserving f
        (Measure.quasiMeasurePreserving_of_map_le_smul hf hbound)) 2 μ ≤
      (c : ℝ≥0∞) ^ (1 / 2 : ℝ) * eLpNorm (⇑φ) 2 μ := by
  rw [eLpNorm_congr_ae (AEEqFun.coeFn_compQuasiMeasurePreserving _ _)]
  rw [← eLpNorm_map_measure (Lp.stronglyMeasurable φ).aestronglyMeasurable hf.aemeasurable]
  refine (eLpNorm_le_of_measure_le_smul hbound).trans_eq ?_
  simp [smul_eq_mul]

/-- Pulling back an $L^2(\mu)$ function along a measurable map satisfying
`Measure.map f μ ≤ (c : ℝ≥0∞) • μ` stays in `Lp 𝕜 2 μ`. -/
theorem AEEqFun.compQuasiMeasurePreserving_mem_Lp_nonsingular_koopman {f : X → X}
    (hf : Measurable f) {c : ℝ≥0} (hbound : Measure.map f μ ≤ (c : ℝ≥0∞) • μ) (φ : Lp 𝕜 2 μ) :
    (φ : X →ₘ[μ] 𝕜).compQuasiMeasurePreserving f
        (Measure.quasiMeasurePreserving_of_map_le_smul hf hbound) ∈ Lp 𝕜 2 μ := by
  rw [Lp.mem_Lp_iff_eLpNorm_lt_top]
  refine (eLpNorm_compQuasiMeasurePreserving_le 𝕜 hf hbound φ).trans_lt ?_
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.coe_ne_top)
    (Lp.eLpNorm_lt_top φ)

/-- The **nonsingular $L^2(\mu)$ Koopman operator** associated with a measurable self-map
`f : X → X` whose pushforward satisfies `Measure.map f μ ≤ (c : ℝ≥0∞) • μ`, acting on
`Lp 𝕜 2 μ` (`[RCLike 𝕜]`) by `φ ↦ φ ∘ f` with operator norm at most `√(c : ℝ)`. -/
@[expose]
noncomputable def nonsingularKoopmanL2 (f : X → X) (hf : Measurable f) {c : ℝ≥0}
    (hbound : Measure.map f μ ≤ (c : ℝ≥0∞) • μ) : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦
        ⟨(φ : X →ₘ[μ] 𝕜).compQuasiMeasurePreserving f
          (Measure.quasiMeasurePreserving_of_map_le_smul hf hbound),
          AEEqFun.compQuasiMeasurePreserving_mem_Lp_nonsingular_koopman 𝕜 hf hbound φ⟩
      map_add' := fun φ ψ ↦ by
        refine Lp.ext ?_
        have hqmp := Measure.quasiMeasurePreserving_of_map_le_smul hf hbound
        have h1 : ⇑((⟨((φ + ψ : Lp 𝕜 2 μ) : X →ₘ[μ] 𝕜).compQuasiMeasurePreserving f hqmp,
            AEEqFun.compQuasiMeasurePreserving_mem_Lp_nonsingular_koopman 𝕜 hf hbound (φ +
              ψ)⟩ : Lp 𝕜 2 μ)) =ᵐ[μ]
            ⇑(φ + ψ) ∘ f :=
          AEEqFun.coeFn_compQuasiMeasurePreserving ((φ + ψ : Lp 𝕜 2 μ) : X →ₘ[μ] 𝕜) hqmp
        have h2 : ⇑((⟨(φ : X →ₘ[μ] 𝕜).compQuasiMeasurePreserving f hqmp,
            AEEqFun.compQuasiMeasurePreserving_mem_Lp_nonsingular_koopman 𝕜 hf hbound φ⟩
              : Lp 𝕜 2 μ)) =ᵐ[μ]
            ⇑φ ∘ f :=
          AEEqFun.coeFn_compQuasiMeasurePreserving (φ : X →ₘ[μ] 𝕜) hqmp
        have h3 : ⇑((⟨(ψ : X →ₘ[μ] 𝕜).compQuasiMeasurePreserving f hqmp,
            AEEqFun.compQuasiMeasurePreserving_mem_Lp_nonsingular_koopman 𝕜 hf hbound ψ⟩
              : Lp 𝕜 2 μ)) =ᵐ[μ]
            ⇑ψ ∘ f :=
          AEEqFun.coeFn_compQuasiMeasurePreserving (ψ : X →ₘ[μ] 𝕜) hqmp
        filter_upwards [h1, h2, h3,
          Lp.coeFn_add (⟨_,
            AEEqFun.compQuasiMeasurePreserving_mem_Lp_nonsingular_koopman 𝕜 hf hbound φ⟩ :
            Lp 𝕜 2 μ) ⟨_,
              AEEqFun.compQuasiMeasurePreserving_mem_Lp_nonsingular_koopman 𝕜 hf hbound ψ⟩,
          hqmp.ae_eq_comp (Lp.coeFn_add φ ψ)] with x hx1 hx2 hx3 hx4 hx5
        rw [hx1, hx4, Pi.add_apply, hx2, hx3, hx5, Function.comp_apply, Pi.add_apply,
          Function.comp_apply, Function.comp_apply]
      map_smul' := fun a φ ↦ by
        refine Lp.ext ?_
        have hqmp := Measure.quasiMeasurePreserving_of_map_le_smul hf hbound
        have h1 : ⇑((⟨((a • φ : Lp 𝕜 2 μ) : X →ₘ[μ] 𝕜).compQuasiMeasurePreserving f hqmp,
            AEEqFun.compQuasiMeasurePreserving_mem_Lp_nonsingular_koopman 𝕜 hf hbound (a • φ)⟩
              : Lp 𝕜 2 μ)) =ᵐ[μ]
            ⇑(a • φ) ∘ f :=
          AEEqFun.coeFn_compQuasiMeasurePreserving ((a • φ : Lp 𝕜 2 μ) : X →ₘ[μ] 𝕜) hqmp
        have h2 : ⇑((⟨(φ : X →ₘ[μ] 𝕜).compQuasiMeasurePreserving f hqmp,
            AEEqFun.compQuasiMeasurePreserving_mem_Lp_nonsingular_koopman 𝕜 hf hbound φ⟩
              : Lp 𝕜 2 μ)) =ᵐ[μ]
            ⇑φ ∘ f :=
          AEEqFun.coeFn_compQuasiMeasurePreserving (φ : X →ₘ[μ] 𝕜) hqmp
        filter_upwards [h1, h2,
          Lp.coeFn_smul a (⟨_,
            AEEqFun.compQuasiMeasurePreserving_mem_Lp_nonsingular_koopman 𝕜 hf hbound φ⟩ :
            Lp 𝕜 2 μ),
          hqmp.ae_eq_comp (Lp.coeFn_smul a φ)] with x hx1 hx2 hx3 hx4
        simp only [RingHom.id_apply]
        rw [hx1, hx3, Pi.smul_apply, hx2, hx4, Function.comp_apply, Function.comp_apply,
          Pi.smul_apply] }
    √(c : ℝ)
    fun φ ↦ by
      rw [Lp.norm_def, Lp.norm_def, Real.sqrt_eq_rpow]
      have h1 : (c : ℝ≥0∞) ^ (1 / 2 : ℝ) ≠ ∞ :=
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.coe_ne_top).ne
      have h2 : eLpNorm (⇑φ) 2 μ ≠ ∞ := Lp.eLpNorm_ne_top φ
      have htoReal : ENNReal.toReal ((c : ℝ≥0∞) ^ (1 / 2 : ℝ) * eLpNorm (⇑φ) 2 μ) =
          (c : ℝ) ^ (1 / 2 : ℝ) * ENNReal.toReal (eLpNorm (⇑φ) 2 μ) := by
        rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.coe_toReal]
      rw [← htoReal]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top h1 h2)
        (eLpNorm_compQuasiMeasurePreserving_le 𝕜 hf hbound φ)

/-- Definitional unfolding of the underlying `AEEqFun` of
`PaperLib.MeasureTheory.nonsingularKoopmanL2`. -/
lemma nonsingularKoopmanL2_def (f : X → X) (hf : Measurable f) {c : ℝ≥0}
    (hbound : Measure.map f μ ≤ (c : ℝ≥0∞) • μ) (φ : Lp 𝕜 2 μ) :
    (nonsingularKoopmanL2 𝕜 f hf hbound φ : X →ₘ[μ] 𝕜) =
      (φ : X →ₘ[μ] 𝕜).compQuasiMeasurePreserving f
        (Measure.quasiMeasurePreserving_of_map_le_smul hf hbound) :=
  rfl

/-- Almost-everywhere evaluation of `PaperLib.MeasureTheory.nonsingularKoopmanL2`:
`⇑(nonsingularKoopmanL2 𝕜 f hf hbound φ) =ᵐ[μ] ⇑φ ∘ f`. -/
@[simp]
theorem coeFn_nonsingularKoopmanL2 (f : X → X) (hf : Measurable f) {c : ℝ≥0}
    (hbound : Measure.map f μ ≤ (c : ℝ≥0∞) • μ) (φ : Lp 𝕜 2 μ) :
    ⇑(nonsingularKoopmanL2 𝕜 f hf hbound φ) =ᵐ[μ] ⇑φ ∘ f :=
  AEEqFun.coeFn_compQuasiMeasurePreserving _
    (Measure.quasiMeasurePreserving_of_map_le_smul hf hbound)

/-- Operator norm bound for `PaperLib.MeasureTheory.nonsingularKoopmanL2`: `‖K‖ ≤ √(c : ℝ)`. -/
theorem norm_nonsingularKoopmanL2_le (f : X → X) (hf : Measurable f) {c : ℝ≥0}
    (hbound : Measure.map f μ ≤ (c : ℝ≥0∞) • μ) :
    ‖nonsingularKoopmanL2 𝕜 f hf hbound‖ ≤ √(c : ℝ) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

/-- Pointwise $L^2(\mu)$ norm bound for `PaperLib.MeasureTheory.nonsingularKoopmanL2`:
`‖K φ‖ ≤ √(c : ℝ) * ‖φ‖`. -/
theorem norm_nonsingularKoopmanL2_apply_le (f : X → X) (hf : Measurable f) {c : ℝ≥0}
    (hbound : Measure.map f μ ≤ (c : ℝ≥0∞) • μ) (φ : Lp 𝕜 2 μ) :
    ‖nonsingularKoopmanL2 𝕜 f hf hbound φ‖ ≤ √(c : ℝ) * ‖φ‖ :=
  (ContinuousLinearMap.le_opNorm _ φ).trans
    (mul_le_mul_of_nonneg_right (norm_nonsingularKoopmanL2_le 𝕜 f hf hbound) (norm_nonneg φ))

/-- Almost-everywhere equal maps induce equal `PaperLib.MeasureTheory.nonsingularKoopmanL2`
operators, independently of the domination constants and proofs. -/
theorem nonsingularKoopmanL2_congr {f g : X → X}
    (hf : Measurable f) {cf : ℝ≥0} (hfb : Measure.map f μ ≤ (cf : ℝ≥0∞) • μ)
    (hg : Measurable g) {cg : ℝ≥0} (hgb : Measure.map g μ ≤ (cg : ℝ≥0∞) • μ)
    (hfg : f =ᵐ[μ] g) :
    nonsingularKoopmanL2 𝕜 f hf hfb = nonsingularKoopmanL2 𝕜 g hg hgb := by
  ext1 φ
  refine Lp.ext ?_
  filter_upwards [coeFn_nonsingularKoopmanL2 𝕜 f hf hfb φ,
    coeFn_nonsingularKoopmanL2 𝕜 g hg hgb φ, hfg] with x h1 h2 hx
  rw [h1, h2, Function.comp_apply, Function.comp_apply, hx]

/-- The identity map induces the identity continuous linear operator on `Lp 𝕜 2 μ`. -/
@[simp]
theorem nonsingularKoopmanL2_id {c : ℝ≥0}
    (hbound : Measure.map (id : X → X) μ ≤ (c : ℝ≥0∞) • μ) :
    nonsingularKoopmanL2 𝕜 id measurable_id hbound = ContinuousLinearMap.id 𝕜 (Lp 𝕜 2 μ) := by
  ext1 φ
  refine Lp.ext ?_
  exact coeFn_nonsingularKoopmanL2 𝕜 id measurable_id hbound φ

/-- Contravariant composition law for `PaperLib.MeasureTheory.nonsingularKoopmanL2`. -/
theorem nonsingularKoopmanL2_comp {f g : X → X}
    (hf : Measurable f) {cf : ℝ≥0} (hfb : Measure.map f μ ≤ (cf : ℝ≥0∞) • μ)
    (hg : Measurable g) {cg : ℝ≥0} (hgb : Measure.map g μ ≤ (cg : ℝ≥0∞) • μ)
    {c : ℝ≥0} (hfg : Measure.map (f ∘ g) μ ≤ (c : ℝ≥0∞) • μ) :
    nonsingularKoopmanL2 𝕜 (f ∘ g) (hf.comp hg) hfg =
      (nonsingularKoopmanL2 𝕜 g hg hgb).comp (nonsingularKoopmanL2 𝕜 f hf hfb) := by
  ext1 φ
  refine Lp.ext ?_
  have hqg := Measure.quasiMeasurePreserving_of_map_le_smul hg hgb
  filter_upwards [coeFn_nonsingularKoopmanL2 𝕜 (f ∘ g) (hf.comp hg) hfg φ,
    coeFn_nonsingularKoopmanL2 𝕜 g hg hgb (nonsingularKoopmanL2 𝕜 f hf hfb φ),
    hqg.ae_eq_comp (coeFn_nonsingularKoopmanL2 𝕜 f hf hfb φ)] with x h1 h2 h3
  rw [ContinuousLinearMap.comp_apply, h1, h2, Function.comp_apply, h3, Function.comp_apply,
    Function.comp_apply, Function.comp_apply]

/-- Nonnegative powers of `PaperLib.MeasureTheory.nonsingularKoopmanL2` equal the Koopman
operator of the `n`-fold iterate `f^[n]`. -/
theorem nonsingularKoopmanL2_pow (f : X → X) (hf : Measurable f) {c : ℝ≥0}
    (hbound : Measure.map f μ ≤ (c : ℝ≥0∞) • μ) (n : ℕ) :
    nonsingularKoopmanL2 𝕜 f hf hbound ^ n =
      nonsingularKoopmanL2 𝕜 (f^[n]) (hf.iterate n) (Measure.map_iterate_le_smul hf hbound n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    ext1 φ
    exact Lp.ext (coeFn_nonsingularKoopmanL2 𝕜 (f^[0]) (hf.iterate 0) _ φ).symm
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ih]
    symm
    exact nonsingularKoopmanL2_comp 𝕜 (hf.iterate n) (Measure.map_iterate_le_smul hf hbound n)
      hf hbound (Measure.map_iterate_le_smul hf hbound (n + 1))

/-- Iterates of `PaperLib.MeasureTheory.nonsingularKoopmanL2` applied to `φ` agree with the
Koopman operator of `f^[n]` applied to `φ`. -/
theorem nonsingularKoopmanL2_iterate_apply (f : X → X) (hf : Measurable f) {c : ℝ≥0}
    (hbound : Measure.map f μ ≤ (c : ℝ≥0∞) • μ) (n : ℕ) (φ : Lp 𝕜 2 μ) :
    (nonsingularKoopmanL2 𝕜 f hf hbound ^ n) φ =
      nonsingularKoopmanL2 𝕜 (f^[n]) (hf.iterate n)
        (Measure.map_iterate_le_smul hf hbound n) φ :=
  DFunLike.congr_fun (nonsingularKoopmanL2_pow 𝕜 f hf hbound n) φ

/-- Almost-everywhere evaluation of iterates:
`⇑((nonsingularKoopmanL2 𝕜 f hf hbound ^ n) φ) =ᵐ[μ] ⇑φ ∘ f^[n]`. -/
theorem coeFn_nonsingularKoopmanL2_iterate (f : X → X) (hf : Measurable f) {c : ℝ≥0}
    (hbound : Measure.map f μ ≤ (c : ℝ≥0∞) • μ) (n : ℕ) (φ : Lp 𝕜 2 μ) :
    ⇑((nonsingularKoopmanL2 𝕜 f hf hbound ^ n) φ) =ᵐ[μ] ⇑φ ∘ f^[n] := by
  rw [nonsingularKoopmanL2_iterate_apply]
  exact coeFn_nonsingularKoopmanL2 𝕜 (f^[n]) (hf.iterate n) _ φ

/-- Nonsingular $L^2(\mu)$ Koopman operator constructed from a quasi-measure-preserving map whose
pushforward Radon--Nikodym derivative is bounded `μ`-almost everywhere by `c : ℝ≥0`. -/
@[expose]
noncomputable def nonsingularKoopmanL2OfRnDeriv (f : X → X) (hqmp : QuasiMeasurePreserving f μ μ)
    [Measure.HaveLebesgueDecomposition (Measure.map f μ) μ] {c : ℝ≥0}
    (hrn : ∀ᵐ x ∂μ, (Measure.map f μ).rnDeriv μ x ≤ (c : ℝ≥0∞)) :
    Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ :=
  nonsingularKoopmanL2 𝕜 (hqmp.aemeasurable.mk f) hqmp.aemeasurable.measurable_mk
    ((Measure.map_congr hqmp.aemeasurable.ae_eq_mk.symm).trans_le
      (map_le_smul_of_rnDeriv_le hqmp hrn))

/-- Definitional unfolding of `PaperLib.MeasureTheory.nonsingularKoopmanL2OfRnDeriv`. -/
lemma nonsingularKoopmanL2OfRnDeriv_def (f : X → X) (hqmp : QuasiMeasurePreserving f μ μ)
    [Measure.HaveLebesgueDecomposition (Measure.map f μ) μ] {c : ℝ≥0}
    (hrn : ∀ᵐ x ∂μ, (Measure.map f μ).rnDeriv μ x ≤ (c : ℝ≥0∞)) :
    nonsingularKoopmanL2OfRnDeriv 𝕜 f hqmp hrn =
      nonsingularKoopmanL2 𝕜 (hqmp.aemeasurable.mk f) hqmp.aemeasurable.measurable_mk
        ((Measure.map_congr hqmp.aemeasurable.ae_eq_mk.symm).trans_le
          (map_le_smul_of_rnDeriv_le hqmp hrn)) :=
  rfl

/-- Almost-everywhere evaluation of `PaperLib.MeasureTheory.nonsingularKoopmanL2OfRnDeriv`. -/
theorem coeFn_nonsingularKoopmanL2OfRnDeriv (f : X → X) (hqmp : QuasiMeasurePreserving f μ μ)
    [Measure.HaveLebesgueDecomposition (Measure.map f μ) μ] {c : ℝ≥0}
    (hrn : ∀ᵐ x ∂μ, (Measure.map f μ).rnDeriv μ x ≤ (c : ℝ≥0∞)) (φ : Lp 𝕜 2 μ) :
    ⇑(nonsingularKoopmanL2OfRnDeriv 𝕜 f hqmp hrn φ) =ᵐ[μ] ⇑φ ∘ f := by
  filter_upwards [coeFn_nonsingularKoopmanL2 𝕜 (hqmp.aemeasurable.mk f)
      hqmp.aemeasurable.measurable_mk
      ((Measure.map_congr hqmp.aemeasurable.ae_eq_mk.symm).trans_le
        (map_le_smul_of_rnDeriv_le hqmp hrn)) φ,
    hqmp.aemeasurable.ae_eq_mk] with x hx hfg
  exact hx.trans (congrArg φ hfg.symm)

/-- Operator norm bound for `PaperLib.MeasureTheory.nonsingularKoopmanL2OfRnDeriv`. -/
theorem norm_nonsingularKoopmanL2OfRnDeriv_le (f : X → X) (hqmp : QuasiMeasurePreserving f μ μ)
    [Measure.HaveLebesgueDecomposition (Measure.map f μ) μ] {c : ℝ≥0}
    (hrn : ∀ᵐ x ∂μ, (Measure.map f μ).rnDeriv μ x ≤ (c : ℝ≥0∞)) :
    ‖nonsingularKoopmanL2OfRnDeriv 𝕜 f hqmp hrn‖ ≤ √(c : ℝ) :=
  norm_nonsingularKoopmanL2_le 𝕜 (hqmp.aemeasurable.mk f) hqmp.aemeasurable.measurable_mk
    ((Measure.map_congr hqmp.aemeasurable.ae_eq_mk.symm).trans_le
      (map_le_smul_of_rnDeriv_le hqmp hrn))

/-- On a measure-preserving map `f`, `PaperLib.MeasureTheory.nonsingularKoopmanL2` agrees with
Mathlib's isometric pullback `MeasureTheory.Lp.compMeasurePreservingₗᵢ`. -/
theorem nonsingularKoopmanL2_of_measurePreserving {f : X → X}
    (hf : MeasurePreserving f μ μ) {c : ℝ≥0} (hbound : Measure.map f μ ≤ (c : ℝ≥0∞) • μ) :
    nonsingularKoopmanL2 𝕜 f hf.measurable hbound =
      (Lp.compMeasurePreservingₗᵢ 𝕜 f hf).toContinuousLinearMap := by
  ext1 φ
  refine Lp.ext ?_
  exact (coeFn_nonsingularKoopmanL2 𝕜 f hf.measurable hbound φ).trans
    (Lp.coeFn_compMeasurePreserving φ hf).symm

end NonsingularKoopman

/-! ### 3. Multiplication representation of $K^* \circ K$ -/

section MultiplicationLaw

variable {𝕜 X : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X}

private lemma sigmaFinite_map_of_le_smul [SigmaFinite μ] {f : X → X} {c : ℝ≥0}
    (hbound : Measure.map f μ ≤ (c : ℝ≥0∞) • μ) :
    SigmaFinite (Measure.map f μ) :=
  Measure.sigmaFinite_of_le ((c : ℝ≥0) • μ) (by rwa [ENNReal.smul_def])

/-- Inner-product representation of `K` by composition with `f`:
`⟪K φ, K ψ⟫_𝕜 = ∫ x, ⟪φ (f x), ψ (f x)⟫_𝕜 ∂μ`. -/
theorem inner_nonsingularKoopmanL2_comp_left {f : X → X} (hf : Measurable f) {c : ℝ≥0}
    (hbound : Measure.map f μ ≤ (c : ℝ≥0∞) • μ) (φ ψ : Lp 𝕜 2 μ) :
    ⟪nonsingularKoopmanL2 𝕜 f hf hbound φ, nonsingularKoopmanL2 𝕜 f hf hbound ψ⟫_𝕜 =
      ∫ x, ⟪φ (f x), ψ (f x)⟫_𝕜 ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_nonsingularKoopmanL2 𝕜 f hf hbound φ,
    coeFn_nonsingularKoopmanL2 𝕜 f hf hbound ψ] with x hφ hψ
  rw [hφ, hψ, Function.comp_apply, Function.comp_apply]

/-- Change-of-variables inner product formula via the pushforward measure `Measure.map f μ`. -/
theorem inner_nonsingularKoopmanL2_eq_integral_map {f : X → X} (hf : Measurable f) {c : ℝ≥0}
    (hbound : Measure.map f μ ≤ (c : ℝ≥0∞) • μ) (φ ψ : Lp 𝕜 2 μ) :
    ⟪nonsingularKoopmanL2 𝕜 f hf hbound φ, nonsingularKoopmanL2 𝕜 f hf hbound ψ⟫_𝕜 =
      ∫ y, ⟪φ y, ψ y⟫_𝕜 ∂Measure.map f μ := by
  rw [inner_nonsingularKoopmanL2_comp_left hf hbound φ ψ]
  have hsm : StronglyMeasurable (fun y ↦ ⟪φ y, ψ y⟫_𝕜) :=
    (Lp.stronglyMeasurable φ).inner (𝕜 := 𝕜) (Lp.stronglyMeasurable ψ)
  exact (integral_map hf.aemeasurable hsm.aestronglyMeasurable).symm

/-- Inner product of `K φ` and `K ψ` in `Lp 𝕜 2 μ` equals the inner product in
`Lp 𝕜 2 (Measure.map f μ)`. -/
theorem inner_nonsingularKoopmanL2_eq_inner_map {f : X → X} (hf : Measurable f) {c : ℝ≥0}
    (hbound : Measure.map f μ ≤ (c : ℝ≥0∞) • μ) (φ ψ : Lp 𝕜 2 μ) :
    ⟪nonsingularKoopmanL2 𝕜 f hf hbound φ, nonsingularKoopmanL2 𝕜 f hf hbound ψ⟫_𝕜 =
      ⟪((Lp.memLp φ).of_measure_le_smul ENNReal.coe_ne_top hbound).toLp φ,
       ((Lp.memLp ψ).of_measure_le_smul ENNReal.coe_ne_top hbound).toLp ψ⟫_𝕜 := by
  rw [inner_nonsingularKoopmanL2_eq_integral_map hf hbound φ ψ, L2.inner_def]
  refine integral_congr_ae ?_
  have hφ := ((Lp.memLp φ).of_measure_le_smul ENNReal.coe_ne_top hbound).coeFn_toLp
  have hψ := ((Lp.memLp ψ).of_measure_le_smul ENNReal.coe_ne_top hbound).coeFn_toLp
  filter_upwards [hφ, hψ] with y hyφ hyψ
  rw [hyφ, hyψ]

/-- Inner product of `K φ` and `K ψ` expressed as an integral with respect to the weighted measure
`μ.withDensity ((Measure.map f μ).rnDeriv μ)` when `μ` is σ-finite. -/
theorem inner_nonsingularKoopmanL2_eq_integral_withDensity [SigmaFinite μ] {f : X → X}
    (hf : Measurable f) {c : ℝ≥0} (hbound : Measure.map f μ ≤ (c : ℝ≥0∞) • μ) (φ ψ : Lp 𝕜 2 μ) :
    ⟪nonsingularKoopmanL2 𝕜 f hf hbound φ, nonsingularKoopmanL2 𝕜 f hf hbound ψ⟫_𝕜 =
      ∫ x, ⟪φ x, ψ x⟫_𝕜 ∂μ.withDensity ((Measure.map f μ).rnDeriv μ) := by
  have hqmp := Measure.quasiMeasurePreserving_of_map_le_smul hf hbound
  rw [inner_nonsingularKoopmanL2_eq_integral_map hf hbound φ ψ,
    Measure.withDensity_rnDeriv_eq (Measure.map f μ) μ hqmp.absolutelyContinuous]

/-- **Weighted inner product identity**: when `μ` is σ-finite,
`⟪K φ, K ψ⟫_𝕜 = ∫ x, ((Measure.map f μ).rnDeriv μ x).toReal • ⟪φ x, ψ x⟫_𝕜 ∂μ`. -/
theorem inner_nonsingularKoopmanL2_eq_integral_rnDeriv [SigmaFinite μ] {f : X → X}
    (hf : Measurable f) {c : ℝ≥0} (hbound : Measure.map f μ ≤ (c : ℝ≥0∞) • μ) (φ ψ : Lp 𝕜 2 μ) :
    ⟪nonsingularKoopmanL2 𝕜 f hf hbound φ, nonsingularKoopmanL2 𝕜 f hf hbound ψ⟫_𝕜 =
      ∫ x, ((Measure.map f μ).rnDeriv μ x).toReal • ⟪φ x, ψ x⟫_𝕜 ∂μ := by
  have hsf_map := sigmaFinite_map_of_le_smul hbound
  have hqmp := Measure.quasiMeasurePreserving_of_map_le_smul hf hbound
  rw [inner_nonsingularKoopmanL2_eq_integral_map hf hbound φ ψ,
    ← integral_rnDeriv_smul hqmp.absolutelyContinuous]

/-- **Weighted inner product identity (scalar multiplication form)**: when `μ` is σ-finite,
`⟪K φ, K ψ⟫_𝕜 = ∫ x, (((Measure.map f μ).rnDeriv μ x).toReal : 𝕜) * ⟪φ x, ψ x⟫_𝕜 ∂μ`. -/
theorem inner_nonsingularKoopmanL2_eq_integral_rnDeriv_mul [SigmaFinite μ] {f : X → X}
    (hf : Measurable f) {c : ℝ≥0} (hbound : Measure.map f μ ≤ (c : ℝ≥0∞) • μ) (φ ψ : Lp 𝕜 2 μ) :
    ⟪nonsingularKoopmanL2 𝕜 f hf hbound φ, nonsingularKoopmanL2 𝕜 f hf hbound ψ⟫_𝕜 =
      ∫ x, (((Measure.map f μ).rnDeriv μ x).toReal : 𝕜) * ⟪φ x, ψ x⟫_𝕜 ∂μ := by
  rw [inner_nonsingularKoopmanL2_eq_integral_rnDeriv hf hbound φ ψ]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  exact RCLike.real_smul_eq_coe_mul _ _

/-- **Squared norm / Rayleigh future-mass identity**: when `μ` is σ-finite,
`‖K φ‖ ^ 2 = ∫ x, ((Measure.map f μ).rnDeriv μ x).toReal * ‖φ x‖ ^ 2 ∂μ`. -/
theorem norm_sq_nonsingularKoopmanL2_eq_integral_rnDeriv [SigmaFinite μ] {f : X → X}
    (hf : Measurable f) {c : ℝ≥0} (hbound : Measure.map f μ ≤ (c : ℝ≥0∞) • μ) (φ : Lp 𝕜 2 μ) :
    ‖nonsingularKoopmanL2 𝕜 f hf hbound φ‖ ^ 2 =
      ∫ x, ((Measure.map f μ).rnDeriv μ x).toReal * ‖φ x‖ ^ 2 ∂μ := by
  have hsf_map := sigmaFinite_map_of_le_smul hbound
  have hqmp := Measure.quasiMeasurePreserving_of_map_le_smul hf hbound
  have hmem : MemLp (⇑φ) 2 (Measure.map f μ) :=
    (Lp.memLp φ).of_measure_le_smul ENNReal.coe_ne_top hbound
  have hint : Integrable (fun x ↦ ⟪φ x, φ x⟫_𝕜) (Measure.map f μ) := by
    refine (L2.integrable_inner (hmem.toLp φ) (hmem.toLp φ)).congr ?_
    filter_upwards [hmem.coeFn_toLp] with x hx
    rw [hx]
  have hint_rn : Integrable
      (fun x ↦ ((Measure.map f μ).rnDeriv μ x).toReal • ⟪φ x, φ x⟫_𝕜) μ :=
    (integrable_rnDeriv_smul_iff hqmp.absolutelyContinuous).2 hint
  rw [norm_sq_eq_re_inner (𝕜 := 𝕜), inner_nonsingularKoopmanL2_eq_integral_rnDeriv hf hbound φ φ,
    ← integral_re hint_rn]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [RCLike.smul_re, inner_self_eq_norm_sq (𝕜 := 𝕜)]

/-- **Bilinear form of $K^* \circ K$**: when `μ` is σ-finite,
`⟪φ, (K.adjoint ∘L K) ψ⟫_𝕜 = ∫ x, ((Measure.map f μ).rnDeriv μ x).toReal • ⟪φ x, ψ x⟫_𝕜 ∂μ`. -/
theorem inner_adjoint_comp_nonsingularKoopmanL2 [SigmaFinite μ] {f : X → X}
    (hf : Measurable f) {c : ℝ≥0} (hbound : Measure.map f μ ≤ (c : ℝ≥0∞) • μ)
    (φ ψ : Lp 𝕜 2 μ) :
    ⟪φ, ((nonsingularKoopmanL2 𝕜 f hf hbound).adjoint.comp
        (nonsingularKoopmanL2 𝕜 f hf hbound)) ψ⟫_𝕜 =
      ∫ x, ((Measure.map f μ).rnDeriv μ x).toReal • ⟪φ x, ψ x⟫_𝕜 ∂μ := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    inner_nonsingularKoopmanL2_eq_integral_rnDeriv hf hbound φ ψ]

/-- Pointwise multiplication by the real Radon--Nikodym density
`ρ x = ((Measure.map f μ).rnDeriv μ x).toReal` preserves membership in $L^2(\mu)$. -/
theorem memLp_toReal_rnDeriv_smul [SigmaFinite μ] {f : X → X} {c : ℝ≥0}
    (hbound : Measure.map f μ ≤ (c : ℝ≥0∞) • μ) (g : Lp 𝕜 2 μ) :
    MemLp (fun x ↦ ((Measure.map f μ).rnDeriv μ x).toReal • g x) 2 μ := by
  have hae : AEStronglyMeasurable
      (fun x ↦ ((Measure.map f μ).rnDeriv μ x).toReal • g x) μ :=
    ((Measure.measurable_rnDeriv _ _).ennreal_toReal.aemeasurable.aestronglyMeasurable).smul
      (Lp.aestronglyMeasurable g)
  refine (Lp.memLp g).of_le_mul (c := (c : ℝ)) hae ?_
  filter_upwards [Measure.toReal_rnDeriv_le_of_le_smul hbound] with x hx
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

/-- **Multiplication representation of $K^* \circ K$**: when `μ` is σ-finite and
`Measure.map f μ ≤ (c : ℝ≥0∞) • μ`, the self-adjoint operator `K.adjoint ∘L K` acts pointwise
`μ`-almost everywhere as multiplication by `ρ x = ((Measure.map f μ).rnDeriv μ x).toReal`. -/
theorem adjoint_comp_nonsingularKoopmanL2_ae_eq [SigmaFinite μ] {f : X → X} (hf : Measurable f)
    {c : ℝ≥0} (hbound : Measure.map f μ ≤ (c : ℝ≥0∞) • μ) (g : Lp 𝕜 2 μ) :
    ⇑((nonsingularKoopmanL2 𝕜 f hf hbound).adjoint (nonsingularKoopmanL2 𝕜 f hf hbound g)) =ᵐ[μ]
      fun x ↦ ((Measure.map f μ).rnDeriv μ x).toReal • g x := by
  let K := nonsingularKoopmanL2 𝕜 f hf hbound
  let ρ : X → ℝ := fun x ↦ ((Measure.map f μ).rnDeriv μ x).toReal
  have hg_mem : MemLp (fun x ↦ ρ x • g x) 2 μ := memLp_toReal_rnDeriv_smul hbound g
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s _ hμs ↦ integrableOn_Lp_of_measure_ne_top (K.adjoint (K g)) (by norm_num) hμs.ne)
    (fun s _ hμs ↦ by
      have hμs_fin : IsFiniteMeasure (μ.restrict s) := ⟨by simpa [lt_top_iff_ne_top] using hμs⟩
      exact memLp_one_iff_integrable.mp ((hg_mem.restrict s).mono_exponent (p := 1) (by norm_num)))
    fun s hs hμs ↦ ?_
  let ind := indicatorConstLp 2 hs hμs.ne (1 : 𝕜)
  have h_left : ∫ x in s, (K.adjoint (K g)) x ∂μ = ⟪ind, K.adjoint (K g)⟫_𝕜 :=
    (L2.inner_indicatorConstLp_one hs hμs.ne (K.adjoint (K g))).symm
  have h_adj : ⟪ind, K.adjoint (K g)⟫_𝕜 = ⟪K ind, K g⟫_𝕜 :=
    ContinuousLinearMap.adjoint_inner_right K ind (K g)
  have h_rn : ⟪K ind, K g⟫_𝕜 = ∫ x, ρ x • ⟪ind x, g x⟫_𝕜 ∂μ :=
    inner_nonsingularKoopmanL2_eq_integral_rnDeriv hf hbound ind g
  have h_ae : (fun x ↦ ρ x • ⟪ind x, g x⟫_𝕜) =ᵐ[μ] s.indicator (fun x ↦ ρ x • g x) := by
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne) (c := (1 : 𝕜))]
      with x hx
    rw [hx]
    by_cases hxs : x ∈ s
    · simp [Set.indicator_of_mem hxs]
    · simp [Set.indicator_of_notMem hxs]
  rw [h_left, h_adj, h_rn, integral_congr_ae h_ae, integral_indicator hs]

/-- Exact $L^2(\mu)$ equality identifying `K.adjoint (K g)` with the $L^2$ class of
`fun x ↦ ((Measure.map f μ).rnDeriv μ x).toReal • g x`. -/
theorem adjoint_comp_nonsingularKoopmanL2_eq_toLp [SigmaFinite μ] {f : X → X} (hf : Measurable f)
    {c : ℝ≥0} (hbound : Measure.map f μ ≤ (c : ℝ≥0∞) • μ) (g : Lp 𝕜 2 μ) :
    (nonsingularKoopmanL2 𝕜 f hf hbound).adjoint (nonsingularKoopmanL2 𝕜 f hf hbound g) =
      (memLp_toReal_rnDeriv_smul hbound g).toLp
        (fun x ↦ ((Measure.map f μ).rnDeriv μ x).toReal • g x) := by
  refine Lp.ext ?_
  exact (adjoint_comp_nonsingularKoopmanL2_ae_eq hf hbound g).trans
    (memLp_toReal_rnDeriv_smul hbound g).coeFn_toLp.symm

/-- When `Measure.map f μ = μ.withDensity d` with an `AEMeasurable` density `d`,
`(K.adjoint (K g)) x = (d x).toReal • g x` for `μ`-almost every `x`. -/
theorem adjoint_comp_nonsingularKoopmanL2_of_withDensity [SigmaFinite μ] {f : X → X}
    (hf : Measurable f) {c : ℝ≥0} (hbound : Measure.map f μ ≤ (c : ℝ≥0∞) • μ)
    {d : X → ℝ≥0∞} (hd : AEMeasurable d μ) (hwd : Measure.map f μ = μ.withDensity d)
    (g : Lp 𝕜 2 μ) :
    ⇑((nonsingularKoopmanL2 𝕜 f hf hbound).adjoint (nonsingularKoopmanL2 𝕜 f hf hbound g)) =ᵐ[μ]
      fun x ↦ (d x).toReal • g x := by
  have hrn : (Measure.map f μ).rnDeriv μ =ᵐ[μ] d := by
    rw [hwd]
    exact Measure.rnDeriv_withDensity₀ μ hd
  filter_upwards [adjoint_comp_nonsingularKoopmanL2_ae_eq hf hbound g, hrn] with x hx hdx
  rw [hx, hdx]

/-- For a measure-preserving map on a σ-finite space, `K.adjoint ∘L K = id`. -/
theorem adjoint_comp_nonsingularKoopmanL2_of_measurePreserving [SigmaFinite μ] {f : X → X}
    (hf : MeasurePreserving f μ μ) {c : ℝ≥0} (hbound : Measure.map f μ ≤ (c : ℝ≥0∞) • μ) :
    (nonsingularKoopmanL2 𝕜 f hf.measurable hbound).adjoint.comp
        (nonsingularKoopmanL2 𝕜 f hf.measurable hbound) =
      ContinuousLinearMap.id 𝕜 (Lp 𝕜 2 μ) := by
  ext1 g
  refine Lp.ext ?_
  have hrn : (Measure.map f μ).rnDeriv μ =ᵐ[μ] fun _ ↦ (1 : ℝ≥0∞) := by
    rw [hf.map_eq]
    exact Measure.rnDeriv_self μ
  filter_upwards [adjoint_comp_nonsingularKoopmanL2_ae_eq hf.measurable hbound g, hrn] with x hx h1
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hx, h1, ENNReal.toReal_one,
    one_smul]

end MultiplicationLaw

/-! ### 4. Concrete witnesses -/

section Witnesses

private lemma volume_map_mul_left_rnDeriv (a : ℝ) (ha : a ≠ 0) :
    let c : ℝ≥0 := Real.toNNReal |a⁻¹|
    Measure.map (a * ·) (volume : Measure ℝ) = (c : ℝ≥0∞) • (volume : Measure ℝ) ∧
      (Measure.map (a * ·) (volume : Measure ℝ)).rnDeriv volume =ᵐ[volume]
        fun _ ↦ (c : ℝ≥0∞) := by
  intro c
  have hmap : Measure.map (a * ·) (volume : Measure ℝ) = (c : ℝ≥0∞) • (volume : Measure ℝ) := by
    rw [Real.map_volume_mul_left ha, ENNReal.ofReal]
  refine ⟨hmap, ?_⟩
  rw [hmap, ← ENNReal.smul_def]
  have hrn := Measure.rnDeriv_smul_left' (volume : Measure ℝ) (volume : Measure ℝ) c
  filter_upwards [hrn, Measure.rnDeriv_self (volume : Measure ℝ)] with x hx1 hx2
  rw [hx1, Pi.smul_apply, hx2, ENNReal.smul_def, smul_eq_mul, mul_one]

private lemma nontrivial_Lp_volume (𝕜 : Type*) [RCLike 𝕜] :
    Nontrivial (Lp 𝕜 2 (volume : Measure ℝ)) := by
  refine ⟨⟨indicatorConstLp 2 (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) 1))
    (by simp) (1 : 𝕜), 0, fun h0 ↦ ?_⟩⟩
  have hnorm : ‖indicatorConstLp (μ := (volume : Measure ℝ)) 2
      (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) 1)) (by simp) (1 : 𝕜)‖ = 1 := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
    simp
  simp [h0] at hnorm

/-- **Scaling-doubling witness on `(ℝ, volume)`**: for `f x = 2 * x`, the pushforward satisfies
`Measure.map f volume = ((1 / 2 : ℝ≥0) : ℝ≥0∞) • volume`, yielding a strictly contractive
nonsingular Koopman operator `K` on `Lp 𝕜 2 volume` with `‖K‖ = √(1 / 2 : ℝ) < 1` and
`K.adjoint ∘L K = (2⁻¹ : 𝕜) • id`. -/
private theorem scalingDoubling_nonsingularKoopmanL2_witness (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (hbound : Measure.map (2 * ·) (volume : Measure ℝ) ≤
        ((1 / 2 : ℝ≥0) : ℝ≥0∞) • (volume : Measure ℝ)),
      let K := nonsingularKoopmanL2 𝕜 (2 * ·) (measurable_const_mul 2) hbound
      ‖K‖ = √(1 / 2 : ℝ) ∧
        ‖K‖ < 1 ∧
        (∀ g : Lp 𝕜 2 (volume : Measure ℝ),
          ⇑(K.adjoint (K g)) =ᵐ[volume] fun x ↦ (1 / 2 : ℝ) • g x) ∧
        K.adjoint.comp K = (2⁻¹ : 𝕜) • ContinuousLinearMap.id 𝕜 (Lp 𝕜 2 (volume : Measure ℝ)) := by
  obtain ⟨hmap, hrn⟩ := volume_map_mul_left_rnDeriv 2 (by norm_num)
  have hc : Real.toNNReal |(2 : ℝ)⁻¹| = 1 / 2 := by
    rw [← NNReal.coe_inj, Real.coe_toNNReal _ (abs_nonneg _), NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat]
    norm_num
  rw [hc] at hmap hrn
  have hbound : Measure.map (2 * ·) (volume : Measure ℝ) ≤
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) • (volume : Measure ℝ) := le_of_eq hmap
  refine ⟨hbound, ?_⟩
  intro K
  have hadj_ae : ∀ g : Lp 𝕜 2 (volume : Measure ℝ),
      ⇑(K.adjoint (K g)) =ᵐ[volume] fun x ↦ (1 / 2 : ℝ) • g x := fun g ↦ by
    filter_upwards [adjoint_comp_nonsingularKoopmanL2_ae_eq (measurable_const_mul 2) hbound g,
      hrn] with x hx hrx
    rw [hx, hrx]
    congr 1
  have hadj_eq : K.adjoint.comp K =
      (2⁻¹ : 𝕜) • ContinuousLinearMap.id 𝕜 (Lp 𝕜 2 (volume : Measure ℝ)) := by
    ext1 g
    refine Lp.ext ?_
    filter_upwards [hadj_ae g, Lp.coeFn_smul (2⁻¹ : 𝕜) g] with x hx hs
    rw [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, hx, hs,
      Pi.smul_apply, smul_eq_mul, RCLike.real_smul_eq_coe_mul]
    push_cast
    norm_num
  have : Nontrivial (Lp 𝕜 2 (volume : Measure ℝ)) := nontrivial_Lp_volume 𝕜
  have hnorm_sq : ‖K‖ * ‖K‖ = 1 / 2 := by
    rw [← ContinuousLinearMap.norm_adjoint_comp_self K, hadj_eq, norm_smul,
      ContinuousLinearMap.norm_id, mul_one]
    norm_num
  have hnorm : ‖K‖ = √(1 / 2 : ℝ) := by
    rw [← Real.sqrt_mul_self (norm_nonneg K), hnorm_sq]
  have hlt : ‖K‖ < 1 := by
    rw [hnorm]
    exact Real.sqrt_lt' (by norm_num) |>.2 (by norm_num)
  exact ⟨hnorm, hlt, hadj_ae, hadj_eq⟩

/-- **Scaling-halving witness on `(ℝ, volume)`**: for `f x = (1 / 2) * x`, the pushforward
satisfies `Measure.map f volume = ((2 : ℝ≥0) : ℝ≥0∞) • volume`, yielding a strictly expanding
nonsingular Koopman operator `K` on `Lp 𝕜 2 volume` with `‖K‖ = √2 > 1` and
`K.adjoint ∘L K = (2 : 𝕜) • id`. -/
private theorem scalingHalving_nonsingularKoopmanL2_witness (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (hbound : Measure.map ((1 / 2 : ℝ) * ·) (volume : Measure ℝ) ≤
        ((2 : ℝ≥0) : ℝ≥0∞) • (volume : Measure ℝ)),
      let K := nonsingularKoopmanL2 𝕜 ((1 / 2 : ℝ) * ·) (measurable_const_mul _) hbound
      ‖K‖ = √(2 : ℝ) ∧
        1 < ‖K‖ ∧
        (∀ g : Lp 𝕜 2 (volume : Measure ℝ),
          ⇑(K.adjoint (K g)) =ᵐ[volume] fun x ↦ (2 : ℝ) • g x) ∧
        K.adjoint.comp K = (2 : 𝕜) • ContinuousLinearMap.id 𝕜 (Lp 𝕜 2 (volume : Measure ℝ)) := by
  obtain ⟨hmap, hrn⟩ := volume_map_mul_left_rnDeriv (1 / 2) (by norm_num)
  have hc : Real.toNNReal |(1 / 2 : ℝ)⁻¹| = 2 := by
    rw [← NNReal.coe_inj, Real.coe_toNNReal _ (abs_nonneg _), NNReal.coe_ofNat]
    norm_num
  rw [hc] at hmap hrn
  have hbound : Measure.map ((1 / 2 : ℝ) * ·) (volume : Measure ℝ) ≤
      ((2 : ℝ≥0) : ℝ≥0∞) • (volume : Measure ℝ) := le_of_eq hmap
  refine ⟨hbound, ?_⟩
  intro K
  have hadj_ae : ∀ g : Lp 𝕜 2 (volume : Measure ℝ),
      ⇑(K.adjoint (K g)) =ᵐ[volume] fun x ↦ (2 : ℝ) • g x := fun g ↦ by
    filter_upwards [adjoint_comp_nonsingularKoopmanL2_ae_eq (measurable_const_mul _) hbound g,
      hrn] with x hx hrx
    rw [hx, hrx]
    congr 1
  have hadj_eq : K.adjoint.comp K =
      (2 : 𝕜) • ContinuousLinearMap.id 𝕜 (Lp 𝕜 2 (volume : Measure ℝ)) := by
    ext1 g
    refine Lp.ext ?_
    filter_upwards [hadj_ae g, Lp.coeFn_smul (2 : 𝕜) g] with x hx hs
    rw [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, hx, hs,
      Pi.smul_apply, smul_eq_mul, RCLike.real_smul_eq_coe_mul]
    push_cast
    rfl
  have : Nontrivial (Lp 𝕜 2 (volume : Measure ℝ)) := nontrivial_Lp_volume 𝕜
  have hnorm_sq : ‖K‖ * ‖K‖ = 2 := by
    rw [← ContinuousLinearMap.norm_adjoint_comp_self K, hadj_eq, norm_smul,
      ContinuousLinearMap.norm_id, mul_one]
    norm_num
  have hnorm : ‖K‖ = √(2 : ℝ) := by
    rw [← Real.sqrt_mul_self (norm_nonneg K), hnorm_sq]
  have hgt : 1 < ‖K‖ := by
    rw [hnorm]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  exact ⟨hnorm, hgt, hadj_ae, hadj_eq⟩

/-- **Non-constant density witness on the unit-interval probability space**: under
`μ = volume.restrict (Set.Ioc 0 1)` and `f x = x / 2`, the pushforward satisfies
`Measure.map f μ = μ.withDensity ((Set.Ioc 0 (1 / 2)).indicator fun _ ↦ 2) ≤ 2 • μ`, so
`K.adjoint (K g)` multiplies `g` by the non-constant density `2` on `(0, 1 / 2]` and `0` on
`(1 / 2, 1]`. -/
private theorem unitIntervalHalving_nonsingularKoopmanL2_witness (𝕜 : Type*) [RCLike 𝕜] :
    let μ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 1)
    IsProbabilityMeasure μ ∧
      ∃ (hbound : Measure.map (· / 2) μ ≤ ((2 : ℝ≥0) : ℝ≥0∞) • μ),
        let K := nonsingularKoopmanL2 𝕜 (· / 2) (measurable_div_const 2) hbound
        (Measure.map (· / 2) μ).rnDeriv μ =ᵐ[μ] (Set.Ioc 0 (1 / 2 : ℝ)).indicator (fun _ ↦ 2) ∧
          ∀ g : Lp 𝕜 2 μ,
            ⇑(K.adjoint (K g)) =ᵐ[μ]
              fun x ↦ (if x ∈ Set.Ioc 0 (1 / 2 : ℝ) then (2 : ℝ) else 0) • g x := by
  intro μ
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  have hmeas_div : Measurable (fun x : ℝ ↦ x / 2) := measurable_div_const 2
  have hmap : Measure.map (· / 2) μ =
      μ.withDensity ((Set.Ioc 0 (1 / 2 : ℝ)).indicator (fun _ ↦ 2)) := by
    ext s hs
    have hpre : ((· / 2) ⁻¹' s) ∩ Set.Ioc 0 1 =
        (· / 2) ⁻¹' (s ∩ Set.Ioc 0 (1 / 2 : ℝ)) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc]
      constructor
      · rintro ⟨hx1, hx2, hx3⟩
        exact ⟨hx1, by linarith, by linarith⟩
      · rintro ⟨hx1, hx2, hx3⟩
        exact ⟨hx1, by linarith, by linarith⟩
    have hdiv_eq : (fun x : ℝ ↦ x / 2) = ((1 / 2 : ℝ) * ·) := by
      ext x
      ring
    have hsub : Set.Ioc 0 (1 / 2 : ℝ) ⊆ Set.Ioc 0 1 :=
      Set.Ioc_subset_Ioc_right (by norm_num)
    calc
      Measure.map (· / 2) μ s = volume ((· / 2) ⁻¹' s ∩ Set.Ioc 0 1) := by
        rw [Measure.map_apply hmeas_div hs, Measure.restrict_apply (hmeas_div hs)]
      _ = volume ((· / 2) ⁻¹' (s ∩ Set.Ioc 0 (1 / 2 : ℝ))) := by rw [hpre]
      _ = Measure.map ((1 / 2 : ℝ) * ·) volume (s ∩ Set.Ioc 0 (1 / 2 : ℝ)) := by
        rw [Measure.map_apply (measurable_const_mul _) (hs.inter measurableSet_Ioc), hdiv_eq]
      _ = 2 * volume (s ∩ Set.Ioc 0 (1 / 2 : ℝ)) := by
        rw [Real.map_volume_mul_left (by norm_num), smul_apply, smul_eq_mul]
        norm_num
      _ = 2 * μ (s ∩ Set.Ioc 0 (1 / 2 : ℝ)) := by
        rw [Measure.restrict_apply (hs.inter measurableSet_Ioc), Set.inter_assoc,
          Set.inter_eq_left.mpr hsub]
      _ = μ.withDensity ((Set.Ioc 0 (1 / 2 : ℝ)).indicator (fun _ ↦ 2)) s := by
        rw [withDensity_indicator measurableSet_Ioc, withDensity_const, smul_apply,
          Measure.restrict_apply hs, smul_eq_mul]
  have hrn : (Measure.map (· / 2) μ).rnDeriv μ =ᵐ[μ]
      (Set.Ioc 0 (1 / 2 : ℝ)).indicator (fun _ ↦ 2) := by
    rw [hmap]
    exact Measure.rnDeriv_withDensity μ (measurable_const.indicator measurableSet_Ioc)
  have hbound : Measure.map (· / 2) μ ≤ ((2 : ℝ≥0) : ℝ≥0∞) • μ := by
    rw [hmap, ← withDensity_const ((2 : ℝ≥0) : ℝ≥0∞)]
    refine withDensity_mono (ae_of_all _ fun x ↦ ?_)
    rw [Set.indicator_apply]
    split_ifs <;> simp
  refine ⟨hprob, hbound, hrn, fun g ↦ ?_⟩
  filter_upwards [adjoint_comp_nonsingularKoopmanL2_ae_eq hmeas_div hbound g, hrn] with x hx hrx
  rw [hx, hrx, Set.indicator_apply]
  split_ifs
  · simp [ENNReal.toReal_ofNat]
  · simp

end Witnesses

end MeasureTheory

end PaperLib
