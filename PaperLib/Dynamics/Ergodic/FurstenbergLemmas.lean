module

public import PaperLib.Dynamics.Ergodic.BarycenterSL2
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Probability.Ergodic.BernoulliShift

import PaperLib.Analysis.ErgodicDualityPrinciple.MeasureDuality
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact
import TauCeti.MeasureTheory.Measure.Regular
import TauCeti.Probability.Independence.InfinitePi

/-!
# Stationary Measures and Lyapunov Exponents for Random Walks on $\mathrm{SL}^{\pm}(2, \mathbb{R})$

This module develops the foundational random-walk ergodic theory on `Dynamics.slPm2Subgroup`
($\mathrm{SL}^\pm(2, \mathbb{R})$) needed for Furstenberg's positivity theorem:

1. **Random-walk stationarity, closed generated subgroup, and i.i.d. cocycle**:
   - `Dynamics.IsRandomWalkStationary`: $\nu$-stationarity of a Borel measure $\mu$ on
     $\mathbb{P}^1(\mathbb{R})$, with its pushforward product characterization
     (`Dynamics.isRandomWalkStationary_iff_map_prod_eq`) and test-function characterization
     (`Dynamics.isRandomWalkStationary_iff_forall_continuousMap`).
   - `Dynamics.closedGeneratedSubgroup`: the closed subgroup
     $G_\nu = \overline{\langle \mathrm{supp}(\nu) \rangle} \le \mathrm{SL}^\pm(2, \mathbb{R})$.
   - `Dynamics.slPm2EuclideanCLE`, `Dynamics.iidPathMeasure`,
     `Dynamics.iidTopLyapunovExponent`: canonical Euclidean operator cocycle on
     `EuclideanSpace ℝ (Fin 2)` driven by $\mathbb{P}_\nu = \nu^{\otimes \mathbb{N}}$, with
     exact inverse symmetry `‖L.symm‖ = ‖L‖` and `1 ≤ ‖L‖`.
2. **Krylov--Bogolyubov existence, atomlessness, and Fekete/Kingman convergence**:
   - `Dynamics.exists_regular_isProbabilityMeasure_isRandomWalkStationary`: existence of a
     regular $\nu$-stationary Borel probability measure on $\mathbb{P}^1(\mathbb{R})$.
   - `Dynamics.nullSingletonClass_of_isRandomWalkStationary`: if $G_\nu$ preserves no nonempty
     finite subset of $\mathbb{P}^1(\mathbb{R})$, every $\nu$-stationary probability measure is
     atomless.
   - `Dynamics.iidTopLyapunovExponent_eq_iInf_and_ae_tendsto`: under $\log \|g\|_2 \in L^1(\nu)$,
     $\lambda_1(\nu) = \inf_{n \ge 1} \frac{1}{n} \mathbb{E}[\log \|A^{(n)}\|_2]$ and
     $\frac{1}{n} \log \|A^{(n)}(\omega)\|_2 \to \lambda_1(\nu)$ $\mathbb{P}_\nu$-a.e.

## Main declarations

- `Dynamics.IsRandomWalkStationary`, `Dynamics.closedGeneratedSubgroup`,
  `Dynamics.slPm2EuclideanCLE`, `Dynamics.iidPathMeasure`, `Dynamics.iidTopLyapunovExponent`.
- `Dynamics.exists_regular_isProbabilityMeasure_isRandomWalkStationary`,
  `Dynamics.nullSingletonClass_of_isRandomWalkStationary`,
  `Dynamics.integrable_log_norm_symm_of_integrable_log_norm`,
  `Dynamics.iidTopLyapunovExponent_eq_iInf_and_ae_tendsto`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti.Mostow
open scoped ENNReal InnerProductSpace LinearAlgebra.Projectivization Matrix
  Matrix.Norms.L2Operator MatrixGroups

namespace Dynamics

/-! ### 1. Random-walk stationarity, closed generated subgroup, and i.i.d. cocycle -/

section StationarityAndExponent

/-- A Borel measure `μ` on `ℙ ℝ (Fin 2 → ℝ)` is `ν`-stationary if
`μ(s) = ∫⁻ g, μ((g • ·)⁻¹' s) ∂ν` for every Borel set `s`. -/
@[expose] def IsRandomWalkStationary (ν : Measure slPm2Subgroup)
    (μ : Measure (ℙ ℝ (Fin 2 → ℝ))) : Prop :=
  ∀ s : Set (ℙ ℝ (Fin 2 → ℝ)), MeasurableSet s →
    μ s = ∫⁻ g : slPm2Subgroup, μ (((g : GL (Fin 2) ℝ) • ·) ⁻¹' s) ∂ν

/-- Definitional expansion of `IsRandomWalkStationary`. -/
lemma isRandomWalkStationary_def (ν : Measure slPm2Subgroup) (μ : Measure (ℙ ℝ (Fin 2 → ℝ))) :
    IsRandomWalkStationary ν μ =
      (∀ s : Set (ℙ ℝ (Fin 2 → ℝ)), MeasurableSet s →
        μ s = ∫⁻ g : slPm2Subgroup, μ (((g : GL (Fin 2) ℝ) • ·) ⁻¹' s) ∂ν) :=
  rfl

/-- Characterization of `IsRandomWalkStationary`. -/
@[simp, grind =]
lemma isRandomWalkStationary_iff (ν : Measure slPm2Subgroup) (μ : Measure (ℙ ℝ (Fin 2 → ℝ))) :
    IsRandomWalkStationary ν μ ↔
      ∀ s : Set (ℙ ℝ (Fin 2 → ℝ)), MeasurableSet s →
        μ s = ∫⁻ g : slPm2Subgroup, μ (((g : GL (Fin 2) ℝ) • ·) ⁻¹' s) ∂ν :=
  Iff.rfl

/-- Joint continuity of the `slPm2Subgroup`-action on `ℙ ℝ (Fin 2 → ℝ)`. -/
theorem continuous_slPm2_smul_proj :
    Continuous (fun p : slPm2Subgroup × ℙ ℝ (Fin 2 → ℝ) ↦ (p.1 : GL (Fin 2) ℝ) • p.2) :=
  continuous_smul.comp (continuous_subtype_val.prodMap continuous_id)

/-- For a finite Borel measure `μ` on `ℙ ℝ (Fin 2 → ℝ)`, `ν`-stationarity is equivalent to
`act_* (ν ⊗ μ) = μ`. -/
theorem isRandomWalkStationary_iff_map_prod_eq {ν : Measure slPm2Subgroup}
    {μ : Measure (ℙ ℝ (Fin 2 → ℝ))} [IsFiniteMeasure μ] :
    IsRandomWalkStationary ν μ ↔
      Measure.map (fun p : slPm2Subgroup × ℙ ℝ (Fin 2 → ℝ) ↦ (p.1 : GL (Fin 2) ℝ) • p.2)
        (ν.prod μ) = μ := by
  let act : slPm2Subgroup × ℙ ℝ (Fin 2 → ℝ) → ℙ ℝ (Fin 2 → ℝ) :=
    fun p ↦ (p.1 : GL (Fin 2) ℝ) • p.2
  have hact : Measurable act := continuous_slPm2_smul_proj.measurable
  rw [Measure.ext_iff]
  constructor
  · intro hstat s hs
    rw [Measure.map_apply hact hs, Measure.prod_apply (hs.preimage hact), hstat s hs]; rfl
  · intro hmap s hs
    have h1 := (hmap s hs).symm
    rwa [Measure.map_apply hact hs, Measure.prod_apply (hs.preimage hact)] at h1

/-- For finite Borel measures, `ν`-stationarity is equivalent to invariance on `C(ℙ¹, ℝ)`. -/
theorem isRandomWalkStationary_iff_forall_continuousMap {ν : Measure slPm2Subgroup}
    {μ : Measure (ℙ ℝ (Fin 2 → ℝ))} [IsFiniteMeasure ν] [IsFiniteMeasure μ] :
    IsRandomWalkStationary ν μ ↔
      ∀ f : C(ℙ ℝ (Fin 2 → ℝ), ℝ),
        ∫ p, f p ∂μ = ∫ g : slPm2Subgroup, ∫ p : ℙ ℝ (Fin 2 → ℝ),
          f ((g : GL (Fin 2) ℝ) • p) ∂μ ∂ν := by
  rw [isRandomWalkStationary_iff_map_prod_eq]
  let act : slPm2Subgroup × ℙ ℝ (Fin 2 → ℝ) → ℙ ℝ (Fin 2 → ℝ) :=
    fun p ↦ (p.1 : GL (Fin 2) ℝ) • p.2
  have hact_cont : Continuous act := continuous_slPm2_smul_proj
  have hint_prod : ∀ f : C(ℙ ℝ (Fin 2 → ℝ), ℝ), Integrable (f ∘ act) (ν.prod μ) := fun f ↦
    Integrable.of_bound (f.continuous.comp hact_cont).aestronglyMeasurable
      ‖BoundedContinuousFunction.mkOfCompact f‖ (Eventually.of_forall fun x ↦
        (BoundedContinuousFunction.mkOfCompact f).norm_coe_le_norm (act x))
  constructor
  · intro hmap f
    have heq : ∫ p, f p ∂μ = ∫ gp, (f ∘ act) gp ∂(ν.prod μ) := by
      conv_lhs => rw [← hmap]
      rw [integral_map hact_cont.measurable.aemeasurable f.continuous.aestronglyMeasurable]; rfl
    rw [heq, integral_prod _ (hint_prod f)]; rfl
  · intro hall
    refine MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun bf ↦ ?_
    rw [integral_map hact_cont.measurable.aemeasurable bf.continuous.aestronglyMeasurable]
    have hcomp := integral_prod (fun gp ↦ bf (act gp)) (hint_prod bf.toContinuousMap)
    change ∫ gp, bf (act gp) ∂(ν.prod μ) = ∫ p, bf p ∂μ
    rw [hcomp]
    exact (hall bf.toContinuousMap).symm

/-- Closed subgroup of `slPm2Subgroup` generated by `ν.support`. -/
@[expose] def closedGeneratedSubgroup (ν : Measure slPm2Subgroup) : Subgroup slPm2Subgroup :=
  (Subgroup.closure ν.support).topologicalClosure

/-- Definitional expansion of `closedGeneratedSubgroup`. -/
lemma closedGeneratedSubgroup_def (ν : Measure slPm2Subgroup) :
    closedGeneratedSubgroup ν = (Subgroup.closure ν.support).topologicalClosure := rfl

/-- `closedGeneratedSubgroup ν` is closed in `slPm2Subgroup`. -/
theorem isClosed_closedGeneratedSubgroup (ν : Measure slPm2Subgroup) :
    IsClosed (closedGeneratedSubgroup ν : Set slPm2Subgroup) :=
  Subgroup.isClosed_topologicalClosure _

/-- `ν.support` is contained in `closedGeneratedSubgroup ν`. -/
lemma support_subset_closedGeneratedSubgroup (ν : Measure slPm2Subgroup) :
    ν.support ⊆ (closedGeneratedSubgroup ν : Set slPm2Subgroup) :=
  Subset.trans Subgroup.subset_closure (Subgroup.le_topologicalClosure _)

/-- Continuous linear automorphism of `EuclideanSpace ℝ (Fin 2)` induced by `g : slPm2Subgroup`. -/
@[expose] def slPm2EuclideanCLE (g : slPm2Subgroup) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanCLE g.1.det_ne_zero

/-- Definitional expansion of `slPm2EuclideanCLE`. -/
lemma slPm2EuclideanCLE_def (g : slPm2Subgroup) :
    slPm2EuclideanCLE g =
      ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanCLE g.1.det_ne_zero := rfl

/-- Matrix-vector evaluation of `slPm2EuclideanCLE`. -/
@[simp, grind =]
lemma slPm2EuclideanCLE_apply (g : slPm2Subgroup) (x : EuclideanSpace ℝ (Fin 2)) :
    slPm2EuclideanCLE g x =
      WithLp.toLp 2 (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x.ofLp) := by
  ext i
  simp [slPm2EuclideanCLE, Matrix.toEuclideanCLE_apply, Matrix.toLpLin_apply]

/-- Coercion of `slPm2EuclideanCLE g` to a `ContinuousLinearMap` equals `toEuclideanCLM`. -/
lemma coe_slPm2EuclideanCLE (g : slPm2Subgroup) :
    (slPm2EuclideanCLE g : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
        ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext x i; simp [slPm2EuclideanCLE]

/-- Continuity of `g ↦ (slPm2EuclideanCLE g : _ →L[ℝ] _)`. -/
theorem continuous_slPm2EuclideanCLE :
    Continuous (fun g : slPm2Subgroup ↦
      (slPm2EuclideanCLE g : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) := by
  have hfun : (fun g : slPm2Subgroup ↦
      (slPm2EuclideanCLE g : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) =
      fun g : slPm2Subgroup ↦ Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
        ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) :=
    funext coe_slPm2EuclideanCLE
  rw [hfun]
  exact Matrix.continuous_toEuclideanCLM.comp
    ((Units.continuous_val : Continuous (Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)).comp
      continuous_subtype_val)

/-- Multiplicative composition law for `slPm2EuclideanCLE`. -/
@[simp, grind =]
lemma slPm2EuclideanCLE_mul (a b : slPm2Subgroup) :
    slPm2EuclideanCLE (a * b) = (slPm2EuclideanCLE b).trans (slPm2EuclideanCLE a) := by
  ext x i
  simp only [slPm2EuclideanCLE_apply, ContinuousLinearEquiv.trans_apply]
  change (WithLp.toLp 2 ((((a : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
      ((b : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ x.ofLp)) i =
    (WithLp.toLp 2 (((a : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
      (((b : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x.ofLp))) i
  rw [Matrix.mulVec_mulVec]

/-- Identity law for `slPm2EuclideanCLE`. -/
@[simp, grind =]
lemma slPm2EuclideanCLE_one :
    slPm2EuclideanCLE 1 = ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)) := by
  ext x i; simp [slPm2EuclideanCLE_apply]

/-- Inverse law for `slPm2EuclideanCLE`. -/
@[simp, grind =]
lemma slPm2EuclideanCLE_inv (g : slPm2Subgroup) :
    slPm2EuclideanCLE g⁻¹ = (slPm2EuclideanCLE g).symm := by
  ext x i
  apply congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i)
  apply (slPm2EuclideanCLE g).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  calc slPm2EuclideanCLE g (slPm2EuclideanCLE g⁻¹ x)
      = slPm2EuclideanCLE (g * g⁻¹) x := by rw [slPm2EuclideanCLE_mul]; rfl
    _ = x := by rw [mul_inv_cancel, slPm2EuclideanCLE_one]; rfl

/-- Exact norm symmetry for `slPm2EuclideanCLE`: `‖L.symm‖ = ‖L‖` since `|det g| = 1`. -/
theorem norm_slPm2EuclideanCLE_symm (g : slPm2Subgroup) :
    ‖((slPm2EuclideanCLE g).symm :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ =
      ‖(slPm2EuclideanCLE g : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ := by
  rw [ContinuousLinearEquiv.norm_symm_euclidean_fin_two (slPm2EuclideanCLE g)]
  have hdet : |LinearMap.det ((slPm2EuclideanCLE g :
        EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))| = 1 := by
    have hmat : LinearMap.det ((slPm2EuclideanCLE g :
          EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
        ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by
      have hcl : ((slPm2EuclideanCLE g :
            EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
          EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
          ((slPm2EuclideanCLE g :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
          EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := rfl
      rw [hcl, coe_slPm2EuclideanCLE, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
        Matrix.toEuclideanLin_eq_toLin_orthonormal]
      exact LinearMap.det_toLin (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis _
    rw [hmat]; exact g.2
  rw [hdet, div_one]

/-- Operator-norm lower bound `1 ≤ ‖slPm2EuclideanCLE g‖` for all `g : slPm2Subgroup`. -/
theorem one_le_norm_slPm2EuclideanCLE (g : slPm2Subgroup) :
    1 ≤ ‖(slPm2EuclideanCLE g : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ := by
  let L := slPm2EuclideanCLE g
  have h1 : (1 : ℝ) ≤
      ‖(L.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ *
      ‖(L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ := by
    have hid : (L.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
        (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
      ext x; simp
    have hle := ContinuousLinearMap.opNorm_comp_le
      (L.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    rwa [hid, ContinuousLinearMap.norm_id] at hle
  rw [norm_slPm2EuclideanCLE_symm g, ← sq] at h1
  nlinarith [norm_nonneg (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))]

/-- Infinite i.i.d. product measure `ν^{⊗ ℕ}` on `ℕ → slPm2Subgroup`. -/
@[expose] def iidPathMeasure (ν : Measure slPm2Subgroup) : Measure (ℕ → slPm2Subgroup) :=
  Measure.infinitePi fun _ : ℕ ↦ ν

/-- Definitional expansion of `iidPathMeasure`. -/
lemma iidPathMeasure_def (ν : Measure slPm2Subgroup) :
    iidPathMeasure ν = Measure.infinitePi fun _ : ℕ ↦ ν := rfl

instance instIsProbabilityMeasureIidPathMeasure (ν : Measure slPm2Subgroup)
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (iidPathMeasure ν) := by
  rw [iidPathMeasure_def]; infer_instance

/-- Integrability of `ω ↦ log ‖slPm2EuclideanCLE (ω k)‖` under `iidPathMeasure ν`. -/
lemma integrable_log_norm_eval_iid (ν : Measure slPm2Subgroup) [IsProbabilityMeasure ν]
    (hint : Integrable (fun g : slPm2Subgroup ↦
      Real.log ‖(slPm2EuclideanCLE g :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖) ν) (k : ℕ) :
    Integrable (fun ω : ℕ → slPm2Subgroup ↦
      Real.log ‖(slPm2EuclideanCLE (ω k) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖) (iidPathMeasure ν) := by
  have hmap : (iidPathMeasure ν).map (fun ω : ℕ → slPm2Subgroup ↦ ω k) = ν :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) k
  have hint_map : Integrable (fun g : slPm2Subgroup ↦
      Real.log ‖(slPm2EuclideanCLE g :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖)
      ((iidPathMeasure ν).map fun ω : ℕ → slPm2Subgroup ↦ ω k) := by
    rwa [hmap]
  exact hint_map.comp_measurable (measurable_pi_apply k)

/-- The i.i.d. top Lyapunov exponent `λ₁(ν)` of a probability measure `ν` on `slPm2Subgroup`. -/
@[expose] def iidTopLyapunovExponent (ν : Measure slPm2Subgroup) : ℝ :=
  MeasureTheory.subadditiveConstant
    (MeasureTheory.logOperatorCocycle (TauCeti.Probability.shift slPm2Subgroup)
      (fun ω ↦ slPm2EuclideanCLE (ω 0)))
    (iidPathMeasure ν)

/-- Definitional expansion of `iidTopLyapunovExponent`. -/
lemma iidTopLyapunovExponent_def (ν : Measure slPm2Subgroup) :
    iidTopLyapunovExponent ν =
      MeasureTheory.subadditiveConstant
        (MeasureTheory.logOperatorCocycle (TauCeti.Probability.shift slPm2Subgroup)
          (fun ω ↦ slPm2EuclideanCLE (ω 0)))
        (iidPathMeasure ν) := rfl

end StationarityAndExponent

/-! ### 2. Krylov–Bogolyubov existence, atomlessness, and Fekete/Kingman convergence -/

section StationaryAndFekete

private def kbMarkovOp (ν : Measure slPm2Subgroup) [IsProbabilityMeasure ν] :
    C(ℙ ℝ (Fin 2 → ℝ), ℝ) →L[ℝ] C(ℙ ℝ (Fin 2 → ℝ), ℝ) :=
  let Pfun : C(ℙ ℝ (Fin 2 → ℝ), ℝ) → ℙ ℝ (Fin 2 → ℝ) → ℝ :=
    fun f p ↦ ∫ g : slPm2Subgroup, f ((g : GL (Fin 2) ℝ) • p) ∂ν
  have hnorm : ∀ (f : C(ℙ ℝ (Fin 2 → ℝ), ℝ)) (p : ℙ ℝ (Fin 2 → ℝ)),
      ‖f p‖ ≤ ‖BoundedContinuousFunction.mkOfCompact f‖ :=
    fun f p ↦ (BoundedContinuousFunction.mkOfCompact f).norm_coe_le_norm p
  have hP_cont : ∀ f : C(ℙ ℝ (Fin 2 → ℝ), ℝ), Continuous (Pfun f) := fun f ↦ by
    have : TopologicalSpace.PseudoMetrizableSpace (ℙ ℝ (Fin 2 → ℝ)) := inferInstance
    rw [continuous_iff_seqContinuous]
    intro u p hu
    refine tendsto_integral_of_dominated_convergence
      (fun _ ↦ ‖BoundedContinuousFunction.mkOfCompact f‖)
      (fun n ↦ (f.continuous.comp (continuous_slPm2_smul_proj.comp
        (continuous_id.prodMk continuous_const))).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ Eventually.of_forall fun g ↦ hnorm f _)
      (Eventually.of_forall fun g ↦
        (f.continuous.comp (continuous_const_smul (g : GL (Fin 2) ℝ))).continuousAt.tendsto.comp hu)
  have hP_int : ∀ (f : C(ℙ ℝ (Fin 2 → ℝ), ℝ)) (p : ℙ ℝ (Fin 2 → ℝ)),
      Integrable (fun g : slPm2Subgroup ↦ f ((g : GL (Fin 2) ℝ) • p)) ν := fun f p ↦
    Integrable.of_bound (f.continuous.comp (continuous_slPm2_smul_proj.comp
        (continuous_id.prodMk continuous_const))).aestronglyMeasurable
      ‖BoundedContinuousFunction.mkOfCompact f‖ (Eventually.of_forall fun g ↦ hnorm f _)
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨Pfun f, hP_cont f⟩
      map_add' := fun f₁ f₂ ↦ by ext p; exact integral_add (hP_int f₁ p) (hP_int f₂ p)
      map_smul' := fun c f ↦ by ext p; exact integral_smul c _ }
    1 fun f ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg f)]
      intro p
      calc |Pfun f p| ≤ ∫ g : slPm2Subgroup, ‖f ((g : GL (Fin 2) ℝ) • p)‖ ∂ν :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _ : slPm2Subgroup, ‖f‖ ∂ν :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (integrable_const _) (Eventually.of_forall fun g ↦ f.norm_coe_le_norm _)
        _ = ‖f‖ := by simp [smul_eq_mul]

private lemma kbMarkovOp_norm_le (ν : Measure slPm2Subgroup) [IsProbabilityMeasure ν] :
    ‖kbMarkovOp ν‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg f)]
  intro p
  change |∫ g : slPm2Subgroup, f ((g : GL (Fin 2) ℝ) • p) ∂ν| ≤ ‖f‖
  calc |∫ g : slPm2Subgroup, f ((g : GL (Fin 2) ℝ) • p) ∂ν|
      ≤ ∫ g : slPm2Subgroup, ‖f ((g : GL (Fin 2) ℝ) • p)‖ ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ _ : slPm2Subgroup, ‖f‖ ∂ν :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const _) (Eventually.of_forall fun g ↦ f.norm_coe_le_norm _)
    _ = ‖f‖ := by simp [smul_eq_mul]

/-- **Krylov–Bogolyubov existence** of a regular `ν`-stationary Borel probability measure on
`ℙ ℝ (Fin 2 → ℝ)`. -/
theorem exists_regular_isProbabilityMeasure_isRandomWalkStationary (ν : Measure slPm2Subgroup)
    [IsProbabilityMeasure ν] :
    ∃ μ : Measure (ℙ ℝ (Fin 2 → ℝ)),
      μ.Regular ∧ IsProbabilityMeasure μ ∧ IsRandomWalkStationary ν μ := by
  let P := kbMarkovOp ν
  have hP_apply : ∀ f p, (P f) p = ∫ g : slPm2Subgroup, f ((g : GL (Fin 2) ℝ) • p) ∂ν :=
    fun _ _ ↦ rfl
  have hP1 : P 1 = 1 := by ext p; simp [hP_apply]
  have hP_nonneg : ∀ f : C(ℙ ℝ (Fin 2 → ℝ), ℝ), 0 ≤ f → 0 ≤ P f := fun f hf p ↦ by
    change (0 : ℝ) ≤ (P f) p
    rw [hP_apply]; exact integral_nonneg fun g ↦ hf _
  let p₀ : ℙ ℝ (Fin 2 → ℝ) := Projectivization.infty
  let ψseq : ℕ → WeakDual ℝ C(ℙ ℝ (Fin 2 → ℝ), ℝ) := fun N ↦
    { toFun := fun f ↦ ((N + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (N + 1), ((P ^ k) f) p₀
      map_add' := fun f₁ f₂ ↦ by simp [map_add, Finset.sum_add_distrib, mul_add]
      map_smul' := fun c f ↦ by
        simp only [map_smul, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
          ← Finset.mul_sum, RingHom.id_apply]; ring
      cont := continuous_const.mul (continuous_finsetSum _ fun k _ ↦
        (continuous_eval_const p₀).comp (P ^ k).continuous) }
  have hP_norm_le : ∀ (k : ℕ) (f : C(ℙ ℝ (Fin 2 → ℝ), ℝ)), ‖(P ^ k) f‖ ≤ ‖f‖ := fun k f ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      calc ‖(P ^ (k + 1)) f‖ = ‖P ((P ^ k) f)‖ := by rw [pow_succ']; rfl
        _ ≤ ‖P‖ * ‖(P ^ k) f‖ := P.le_opNorm _
        _ ≤ 1 * ‖f‖ := mul_le_mul (kbMarkovOp_norm_le ν) ih (norm_nonneg _) zero_le_one
        _ = ‖f‖ := one_mul _
  let B : Set (WeakDual ℝ C(ℙ ℝ (Fin 2 → ℝ), ℝ)) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1
  have hmem : ∀ N, ψseq N ∈ B := fun N ↦ by
    change WeakDual.toStrongDual (ψseq N) ∈ Metric.closedBall 0 1
    rw [Metric.mem_closedBall, dist_zero_right]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
    rw [one_mul]
    have hsum : |∑ k ∈ Finset.range (N + 1), ((P ^ k) f) p₀| ≤ (N + 1 : ℝ) * ‖f‖ :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦
        (ContinuousMap.norm_coe_le_norm _ _).trans (hP_norm_le k f)).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul]))
    change |(N + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (N + 1), ((P ^ k) f) p₀| ≤ ‖f‖
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (by positivity))]
    calc (N + 1 : ℝ)⁻¹ * |∑ k ∈ Finset.range (N + 1), ((P ^ k) f) p₀|
        ≤ (N + 1 : ℝ)⁻¹ * ((N + 1 : ℝ) * ‖f‖) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ‖f‖ := by rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hf_le : Filter.map ψseq atTop ≤ 𝓟 B := tendsto_principal.mpr (Eventually.of_forall hmem)
  obtain ⟨ψ, -, hψ_cl⟩ := (WeakDual.isCompact_closedBall 0 1).exists_clusterPt hf_le
  have hcl_eval : ∀ f : C(ℙ ℝ (Fin 2 → ℝ), ℝ), MapClusterPt (ψ f) atTop (fun N ↦ ψseq N f) :=
    fun f ↦ by
      rw [MapClusterPt, show (fun N ↦ ψseq N f) =
          (fun φ : WeakDual ℝ C(ℙ ℝ (Fin 2 → ℝ), ℝ) ↦ φ f) ∘ ψseq from rfl, ← Filter.map_map]
      exact hψ_cl.map (WeakDual.eval_continuous f).continuousAt tendsto_map
  have hψ1 : ψ 1 = 1 := by
    have hPpow1 : ∀ k : ℕ, (P ^ k) 1 = 1 := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ']; exact congrArg (fun g ↦ P g) ih |>.trans hP1
    have hconst : (fun N ↦ ψseq N 1) = fun _ ↦ (1 : ℝ) := funext fun N ↦ by
      change (N + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (N + 1), ((P ^ k) 1) p₀ = 1
      simp only [hPpow1, ContinuousMap.one_apply, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; field_simp
    obtain ⟨ns, hns_mono, hns⟩ := (hcl_eval 1).tendsto_subseq
    exact tendsto_nhds_unique hns ((hconst ▸ tendsto_const_nhds).comp hns_mono.tendsto_atTop)
  have hψ_pos : ∀ f : C(ℙ ℝ (Fin 2 → ℝ), ℝ), 0 ≤ f → 0 ≤ ψ f := fun f hf ↦ by
    have hPpow_nn : ∀ k : ℕ, 0 ≤ (P ^ k) f := fun k ↦ by
      induction k with
      | zero => exact hf
      | succ k ih => rw [pow_succ']; exact hP_nonneg _ ih
    have hnn : ∀ N, ψseq N f ∈ Set.Ici (0 : ℝ) := fun N ↦
      mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ hPpow_nn k p₀)
    exact isClosed_Ici.closure_subset
      (ClusterPt.mono (hcl_eval f) (tendsto_principal.mpr (Eventually.of_forall hnn))).mem_closure
  have hψ_inv : ∀ f : C(ℙ ℝ (Fin 2 → ℝ), ℝ), ψ (P f) = ψ f := fun f ↦ by
    have hdiff0 : Tendsto (fun N ↦ ψseq N (P f) - ψseq N f) atTop (𝓝 0) := by
      have hbd : Tendsto (fun N : ℕ ↦ (2 * ‖f‖) / ((N : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ 2 * ‖f‖) atTop (𝓝 (2 * ‖f‖))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      refine squeeze_zero_norm (fun N ↦ ?_) hbd
      have htel : ∑ k ∈ Finset.range (N + 1), ((P ^ k) (P f)) p₀ -
          ∑ k ∈ Finset.range (N + 1), ((P ^ k) f) p₀ = ((P ^ (N + 1)) f) p₀ - f p₀ := by
        have hstep : ∀ k, ((P ^ k) (P f)) p₀ = ((P ^ (k + 1)) f) p₀ := fun k ↦ by
          rw [pow_succ]; rfl
        simp_rw [hstep]
        rw [← Finset.sum_sub_distrib, Finset.sum_range_sub (fun k ↦ ((P ^ k) f) p₀) (N + 1)]
        rfl
      have heq : ψseq N (P f) - ψseq N f = (N + 1 : ℝ)⁻¹ * (((P ^ (N + 1)) f) p₀ - f p₀) := by
        change (N + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (N + 1), ((P ^ k) (P f)) p₀ -
          (N + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (N + 1), ((P ^ k) f) p₀ = _
        rw [← mul_sub, htel]
      rw [heq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (by positivity)),
        ← div_eq_inv_mul]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc |((P ^ (N + 1)) f) p₀ - f p₀| ≤ |((P ^ (N + 1)) f) p₀| + |f p₀| := abs_sub _ _
        _ ≤ ‖(P ^ (N + 1)) f‖ + ‖f‖ :=
            add_le_add (by simpa [Real.norm_eq_abs] using ((P ^ (N + 1)) f).norm_coe_le_norm p₀)
              (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm p₀)
        _ ≤ ‖f‖ + ‖f‖ := add_le_add (hP_norm_le (N + 1) f) le_rfl
        _ = 2 * ‖f‖ := by ring
    have hcl0 : MapClusterPt (ψ (P f) - ψ f) atTop (fun N ↦ ψseq N (P f) - ψseq N f) := by
      rw [MapClusterPt, show (fun N ↦ ψseq N (P f) - ψseq N f) =
          (fun φ : WeakDual ℝ C(ℙ ℝ (Fin 2 → ℝ), ℝ) ↦ φ (P f) - φ f) ∘ ψseq from rfl,
        ← Filter.map_map]
      exact hψ_cl.map ((WeakDual.eval_continuous (P f)).sub
        (WeakDual.eval_continuous f)).continuousAt tendsto_map
    obtain ⟨ns, hns_mono, hns⟩ := hcl0.tendsto_subseq
    exact sub_eq_zero.mp (tendsto_nhds_unique hns (hdiff0.comp hns_mono.tendsto_atTop))
  obtain ⟨μ, hprob, hreg, hμ_int⟩ := LinearMap.exists_isProbabilityMeasure_integral_eq_div
    (WeakDual.toStrongDual ψ).toLinearMap (by simp [hψ1]) hψ_pos
  have hμ_eq : ∀ f : C(ℙ ℝ (Fin 2 → ℝ), ℝ), ∫ p, f p ∂μ = ψ f := fun f ↦ by
    simpa [hψ1] using hμ_int f
  refine ⟨μ, hreg, hprob, isRandomWalkStationary_iff_forall_continuousMap.mpr fun f ↦ ?_⟩
  have hnorm : ∀ (f : C(ℙ ℝ (Fin 2 → ℝ), ℝ)) (p : ℙ ℝ (Fin 2 → ℝ)),
      ‖f p‖ ≤ ‖BoundedContinuousFunction.mkOfCompact f‖ :=
    fun f p ↦ (BoundedContinuousFunction.mkOfCompact f).norm_coe_le_norm p
  have hint_prod : Integrable (fun gp : slPm2Subgroup × ℙ ℝ (Fin 2 → ℝ) ↦
      f ((gp.1 : GL (Fin 2) ℝ) • gp.2)) (ν.prod μ) :=
    Integrable.of_bound (f.continuous.comp continuous_slPm2_smul_proj).aestronglyMeasurable
      ‖BoundedContinuousFunction.mkOfCompact f‖ (Eventually.of_forall fun gp ↦ hnorm f _)
  have hsw : ∫ g : slPm2Subgroup, ∫ p : ℙ ℝ (Fin 2 → ℝ), f ((g : GL (Fin 2) ℝ) • p) ∂μ ∂ν =
      ∫ p : ℙ ℝ (Fin 2 → ℝ), ∫ g : slPm2Subgroup, f ((g : GL (Fin 2) ℝ) • p) ∂ν ∂μ :=
    (integral_prod _ hint_prod).symm.trans (integral_prod_symm _ hint_prod)
  rw [hsw]; simp_rw [← hP_apply]
  rw [hμ_eq f, hμ_eq (P f), hψ_inv f]

/-- If `closedGeneratedSubgroup ν` preserves no nonempty finite subset of `ℙ ℝ (Fin 2 → ℝ)`,
then every `ν`-stationary Borel probability measure `μ` is atomless (`NullSingletonClass μ`). -/
theorem nullSingletonClass_of_isRandomWalkStationary {ν : Measure slPm2Subgroup}
    [IsProbabilityMeasure ν] {μ : Measure (ℙ ℝ (Fin 2 → ℝ))} [IsProbabilityMeasure μ]
    (hstat : IsRandomWalkStationary ν μ)
    (hnf : ¬ ∃ F : Finset (ℙ ℝ (Fin 2 → ℝ)), F.Nonempty ∧
      ∀ h ∈ closedGeneratedSubgroup ν,
        ((h : GL (Fin 2) ℝ) • ·) '' (F : Set (ℙ ℝ (Fin 2 → ℝ))) = F) :
    NullSingletonClass μ := by
  classical
  by_contra hnot
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : ℙ ℝ (Fin 2 → ℝ), μ {p₀} ≠ 0 := by
    by_contra hall; push Not at hall; exact hnot ⟨hall⟩
  have hc_pos : 0 < μ {p₀} := pos_iff_ne_zero.mpr hp₀
  let A₀ : Set (ℙ ℝ (Fin 2 → ℝ)) := {q | μ {p₀} ≤ μ {q}}
  have hA₀_fin : A₀.Finite := by
    by_contra hinf
    let N : ℕ := Nat.floor (1 / (μ {p₀}).toReal) + 1
    obtain ⟨T, hTA, hTcard⟩ := Set.Infinite.exists_subset_card_eq hinf N
    have hsum : (N : ℝ≥0∞) * μ {p₀} ≤ μ (T : Set (ℙ ℝ (Fin 2 → ℝ))) := by
      calc (N : ℝ≥0∞) * μ {p₀} = ∑ _ ∈ T, μ {p₀} := by rw [Finset.sum_const, hTcard, nsmul_eq_mul]
        _ ≤ ∑ q ∈ T, μ {q} := Finset.sum_le_sum fun q hq ↦ hTA hq
        _ = μ (T : Set (ℙ ℝ (Fin 2 → ℝ))) := by
            rw [← measure_biUnion_finset (fun a _ b _ hab ↦ disjoint_singleton.mpr hab)
              fun _ _ ↦ measurableSet_singleton _]
            congr 1; ext x; simp
    have hle1_real : (N : ℝ) * (μ {p₀}).toReal ≤ 1 := by
      simpa [ENNReal.toReal_mul] using
        ENNReal.toReal_mono ENNReal.one_ne_top (hsum.trans prob_le_one)
    have hlt : 1 < (N : ℝ) * (μ {p₀}).toReal := by
      rw [← div_lt_iff₀ (ENNReal.toReal_pos hc_pos.ne' (measure_ne_top μ {p₀}))]
      dsimp only [N]; push_cast; exact Nat.lt_floor_add_one _
    linarith
  let F₀ : Finset (ℙ ℝ (Fin 2 → ℝ)) := hA₀_fin.toFinset
  have hp₀_F₀ : p₀ ∈ F₀ := hA₀_fin.mem_toFinset.mpr (by simp [A₀])
  have hF₀_ne : F₀.Nonempty := ⟨p₀, hp₀_F₀⟩
  let cmax : ℝ≥0∞ := F₀.sup' hF₀_ne fun q ↦ μ {q}
  let F : Finset (ℙ ℝ (Fin 2 → ℝ)) := F₀.filter fun q ↦ μ {q} = cmax
  obtain ⟨q₀, hq₀_mem, hq₀_eq⟩ := Finset.exists_mem_eq_sup' hF₀_ne (fun q ↦ μ {q})
  have hF_ne : F.Nonempty := ⟨q₀, Finset.mem_filter.mpr ⟨hq₀_mem, hq₀_eq.symm⟩⟩
  have hF_iff : ∀ q : ℙ ℝ (Fin 2 → ℝ), q ∈ F ↔ μ {q} = cmax := fun q ↦ by
    simp only [F, Finset.mem_filter]
    constructor
    · intro h; exact h.2
    · intro h
      refine ⟨hA₀_fin.mem_toFinset.mpr ?_, h⟩
      exact (Finset.le_sup' (fun x ↦ μ {x}) hp₀_F₀).trans_eq h.symm
  have hmax_all : ∀ q : ℙ ℝ (Fin 2 → ℝ), μ {q} ≤ cmax := fun q ↦ by
    by_cases hq : μ {p₀} ≤ μ {q}
    · exact Finset.le_sup' (fun x ↦ μ {x}) (hA₀_fin.mem_toFinset.mpr hq)
    · exact (not_le.mp hq).le.trans (Finset.le_sup' (fun x ↦ μ {x}) hp₀_F₀)
  let H_F : Subgroup slPm2Subgroup :=
    { carrier := {g : slPm2Subgroup | ((g : GL (Fin 2) ℝ) • ·) '' (F : Set (ℙ ℝ (Fin 2 → ℝ))) = F}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb ↦ by
        simp only [mem_ofPred_eq, Subgroup.coe_mul] at ha hb ⊢
        have hcomp : ((fun x : ℙ ℝ (Fin 2 → ℝ) ↦ ((a : GL (Fin 2) ℝ) * (b : GL (Fin 2) ℝ)) • x) ''
            (F : Set (ℙ ℝ (Fin 2 → ℝ)))) =
            ((a : GL (Fin 2) ℝ) • ·) '' (((b : GL (Fin 2) ℝ) • ·) '' (F : Set _)) := by
          rw [← Set.image_comp]; congr 1; ext x; simp [mul_smul]
        rw [hcomp, hb, ha]
      inv_mem' := fun {a} ha ↦ by
        simp only [mem_ofPred_eq, Subgroup.coe_inv] at ha ⊢
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          rw [← ha] at hy; obtain ⟨z, hz, rfl⟩ := hy
          simpa [inv_smul_smul] using hz
        · intro hx
          refine ⟨(a : GL (Fin 2) ℝ) • x, ?_, inv_smul_smul _ _⟩
          rw [← ha]; exact ⟨x, hx, rfl⟩ }
  have hH_F_closed : IsClosed (H_F : Set slPm2Subgroup) := by
    have heq : (H_F : Set slPm2Subgroup) =
        ⋂ q ∈ F, {g : slPm2Subgroup | (g : GL (Fin 2) ℝ) • q ∈ (F : Set (ℙ ℝ (Fin 2 → ℝ)))} := by
      ext g
      simp only [SetLike.mem_coe, Subgroup.mem_mk, mem_ofPred_eq, mem_iInter, H_F]
      constructor
      · intro hg q hq; rw [← Finset.mem_coe, ← hg]; exact ⟨q, hq, rfl⟩
      · intro hq
        let Fimg : Finset (ℙ ℝ (Fin 2 → ℝ)) := F.image fun q ↦ (g : GL (Fin 2) ℝ) • q
        have hsub : Fimg ⊆ F := fun x hx ↦ by
          rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩; exact hq y hy
        have hfeq := Finset.eq_of_subset_of_card_le hsub
          (by rw [Finset.card_image_of_injective F (MulAction.injective (g : GL (Fin 2) ℝ))])
        simpa [Fimg] using Finset.coe_inj.mpr hfeq
    rw [heq]
    refine isClosed_biInter fun q _ ↦ F.finite_toSet.isClosed.preimage
      (continuous_slPm2_smul_proj.comp (continuous_id.prodMk continuous_const))
  have hsing_meas : Measurable (fun p : ℙ ℝ (Fin 2 → ℝ) ↦ μ {p}) := by
    let μS : Measure (LorentzGroup.HypSphere 1) := Measure.map projHomeoHypSphere μ
    have hS : Measurable (fun θ : LorentzGroup.HypSphere 1 ↦ μS {θ}) := by
      have hdiag : MeasurableSet (Set.diagonal (LorentzGroup.HypSphere 1)) :=
        isClosed_diagonal.measurableSet
      have hl : Measurable (fun θ : LorentzGroup.HypSphere 1 ↦
          ∫⁻ x : LorentzGroup.HypSphere 1, (Set.diagonal (LorentzGroup.HypSphere 1)).indicator
            (fun _ ↦ (1 : ℝ≥0∞)) (θ, x) ∂μS) :=
        Measurable.lintegral_prod_right (f := fun θ x ↦
          (Set.diagonal (LorentzGroup.HypSphere 1)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (θ, x))
          (measurable_const.indicator hdiag)
      have heq : (fun θ : LorentzGroup.HypSphere 1 ↦ μS {θ}) = fun θ ↦
          ∫⁻ x : LorentzGroup.HypSphere 1, (Set.diagonal (LorentzGroup.HypSphere 1)).indicator
            (fun _ ↦ (1 : ℝ≥0∞)) (θ, x) ∂μS := by
        funext θ
        have hind : (fun x : LorentzGroup.HypSphere 1 ↦
              (Set.diagonal (LorentzGroup.HypSphere 1)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (θ, x)) =
            ({θ} : Set (LorentzGroup.HypSphere 1)).indicator (fun _ ↦ 1) := by
          funext x; by_cases h : x = θ
          · subst h; simp [Set.diagonal]
          · simp [Set.diagonal, h, Ne.symm h]
        rw [hind, lintegral_indicator (measurableSet_singleton θ)]; simp
      rwa [heq]
    have heq : (fun p : ℙ ℝ (Fin 2 → ℝ) ↦ μ {p}) = (fun θ ↦ μS {θ}) ∘ projHomeoHypSphere := by
      funext p
      have hpre : projHomeoHypSphere ⁻¹' {projHomeoHypSphere p} = {p} := by
        ext q; simp [projHomeoHypSphere.injective.eq_iff]
      simp [μS, Measure.map_apply projHomeoHypSphere.continuous.measurable
        (measurableSet_singleton _), hpre]
    rw [heq]; exact hS.comp projHomeoHypSphere.continuous.measurable
  have hae_q : ∀ q ∈ F, ∀ᵐ g : slPm2Subgroup ∂ν, ((g : GL (Fin 2) ℝ)⁻¹) • q ∈ F := by
    intro q hq
    let φ : slPm2Subgroup → ℝ≥0∞ :=
      fun g ↦ μ ({((g⁻¹ : slPm2Subgroup) : GL (Fin 2) ℝ) • q} : Set (ℙ ℝ (Fin 2 → ℝ)))
    have hφ_meas : Measurable φ := hsing_meas.comp
      (continuous_slPm2_smul_proj.comp
        ((continuous_inv : Continuous fun g : slPm2Subgroup ↦ g⁻¹).prodMk
          continuous_const)).measurable
    have hcmax_top : cmax ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
      ((hF_iff q).mp hq ▸ prob_le_one)
    have hint_eq : ∫⁻ g : slPm2Subgroup, φ g ∂ν = cmax := by
      have hst := hstat {q} (measurableSet_singleton q)
      rw [(hF_iff q).mp hq] at hst
      rw [hst]
      refine lintegral_congr fun g ↦ ?_
      dsimp only [φ]
      congr 1; ext p; simp [mem_preimage, mem_singleton_iff, eq_inv_smul_iff]
    have hsub0 : ∫⁻ g : slPm2Subgroup, (cmax - φ g) ∂ν = 0 := by
      rw [lintegral_sub hφ_meas (by rw [hint_eq]; exact hcmax_top)
        (Eventually.of_forall fun g ↦ hmax_all _), lintegral_const, measure_univ, mul_one,
        hint_eq, tsub_self]
    have hae0 := (lintegral_eq_zero_iff (measurable_const.sub hφ_meas)).mp hsub0
    filter_upwards [hae0] with g hg
    rw [hF_iff]
    exact le_antisymm (hmax_all _) (tsub_eq_zero_iff_le.mp hg)
  have hae_H : ∀ᵐ g ∂ν, g ∈ (H_F : Set slPm2Subgroup) := by
    have hball : ∀ᵐ g : slPm2Subgroup ∂ν, ∀ q ∈ (F : Set (ℙ ℝ (Fin 2 → ℝ))),
        ((g : GL (Fin 2) ℝ)⁻¹) • q ∈ F :=
      (ae_ball_iff F.finite_toSet.countable).mpr fun q hq ↦ hae_q q hq
    filter_upwards [hball] with g hg
    have hg_inv : g⁻¹ ∈ H_F := by
      change (((g⁻¹ : slPm2Subgroup) : GL (Fin 2) ℝ) • ·) '' (F : Set (ℙ ℝ (Fin 2 → ℝ))) =
        (F : Set (ℙ ℝ (Fin 2 → ℝ)))
      have hinv_eq : ((g⁻¹ : slPm2Subgroup) : GL (Fin 2) ℝ) = (g : GL (Fin 2) ℝ)⁻¹ := rfl
      rw [hinv_eq]
      let Fimg : Finset (ℙ ℝ (Fin 2 → ℝ)) := F.image fun q ↦ (g : GL (Fin 2) ℝ)⁻¹ • q
      have hsub : Fimg ⊆ F := fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩; exact hg y hy
      have hfeq := Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_image_of_injective F (MulAction.injective (g : GL (Fin 2) ℝ)⁻¹)])
      simpa [Fimg] using Finset.coe_inj.mpr hfeq
    exact H_F.inv_mem_iff.mp hg_inv
  have hG_le : closedGeneratedSubgroup ν ≤ H_F := by
    rw [closedGeneratedSubgroup_def]
    exact Subgroup.topologicalClosure_minimal _
      ((Subgroup.closure_le H_F).mpr (Measure.support_subset_of_isClosed hH_F_closed hae_H))
      hH_F_closed
  exact hnf ⟨F, hF_ne, fun h hh ↦ hG_le hh⟩

/-- On `slPm2Subgroup`, `log ‖(slPm2EuclideanCLE g).symm‖ = log ‖slPm2EuclideanCLE g‖`,
so integrability of `log ‖g‖` automatically implies integrability of `log ‖g⁻¹‖`. -/
theorem integrable_log_norm_symm_of_integrable_log_norm {ν : Measure slPm2Subgroup}
    (hint : Integrable (fun g : slPm2Subgroup ↦
      Real.log ‖(slPm2EuclideanCLE g :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖) ν) :
    Integrable (fun g : slPm2Subgroup ↦
      Real.log ‖((slPm2EuclideanCLE g).symm :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖) ν := by
  simpa only [norm_slPm2EuclideanCLE_symm] using hint

/-- Under `log ‖g‖ ∈ L¹(ν)`, `iidTopLyapunovExponent ν` equals both the Fekete infimum over
`n : Set.Ici (1 : ℕ)` and the `iidPathMeasure ν`-almost-everywhere asymptotic exponential growth
rate. -/
theorem iidTopLyapunovExponent_eq_iInf_and_ae_tendsto (ν : Measure slPm2Subgroup)
    [IsProbabilityMeasure ν]
    (hint : Integrable (fun g : slPm2Subgroup ↦
      Real.log ‖(slPm2EuclideanCLE g :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖) ν) :
    iidTopLyapunovExponent ν =
      ⨅ n : Set.Ici (1 : ℕ), (n.1 : ℝ)⁻¹ *
        ∫ ω, MeasureTheory.logOperatorCocycle (TauCeti.Probability.shift slPm2Subgroup)
          (fun ω' ↦ slPm2EuclideanCLE (ω' 0)) n.1 ω ∂(iidPathMeasure ν) ∧
    ∀ᵐ ω ∂(iidPathMeasure ν),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        MeasureTheory.logOperatorCocycle (TauCeti.Probability.shift slPm2Subgroup)
          (fun ω' ↦ slPm2EuclideanCLE (ω' 0)) n ω)
        atTop (𝓝 (iidTopLyapunovExponent ν)) := by
  let T := TauCeti.Probability.shift slPm2Subgroup
  let A : (ℕ → slPm2Subgroup) → EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun ω ↦ slPm2EuclideanCLE (ω 0)
  let P := iidPathMeasure ν
  have herg : Ergodic T P := Measure.ergodic_shift_infinitePi_const ν
  have hA_meas : AEStronglyMeasurable
      (fun ω ↦ (A ω : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) P :=
    (continuous_slPm2EuclideanCLE.measurable.comp (measurable_pi_apply 0)).aestronglyMeasurable
  have hint_A := integrable_log_norm_eval_iid ν hint 0
  have hint_symm : Integrable (fun ω ↦ Real.log ‖((A ω).symm :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖) P := by
    simpa only [A, norm_slPm2EuclideanCLE_symm] using hint_A
  refine ⟨?_, ?_⟩
  · rw [iidTopLyapunovExponent_def, MeasureTheory.subadditiveConstant_def, iInf]
    congr 1; ext x; simp [div_eq_inv_mul]
  · filter_upwards [herg.ae_tendsto_logOperatorCocycle_div_subadditiveConstant
      hA_meas hint_A hint_symm] with ω hω
    simpa only [div_eq_inv_mul, iidTopLyapunovExponent_def] using hω

end StationaryAndFekete

end Dynamics
