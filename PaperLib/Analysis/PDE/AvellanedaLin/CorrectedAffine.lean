module

public import PaperLib.Analysis.PDE.AvellanedaLin.CellProblem

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.Analysis.PDE.Caccioppoli.Basic
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.Regularity.ConstantCoefficientDecay
import TauCeti.Analysis.PDE.Regularity.HolderContinuity
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Corrected Affine Solutions, Ball Rescaling, and Constant-Coefficient Approximation

This module constructs the corrected affine weak solutions, ball-rescaling invariance, and
constant-coefficient quadratic approximation lemmas used in the Avellaneda–Lin compactness
proof of uniform interior Lipschitz regularity for periodic divergence-form elliptic equations.

## Main Definitions and Results

* `PaperLib.AvellanedaLin.correctedAffineW1p`: corrected affine function
  `x ↦ a + ⟪p, x⟫ + ε ∑_j p_j χ_j(π(ε⁻¹ x + z))` in `W^{1,2}(Ω)`.
* `PaperLib.AvellanedaLin.value_correctedAffineW1p_ae`,
  `PaperLib.AvellanedaLin.gradient_correctedAffineW1p_ae`: almost-everywhere value and gradient.
* `PaperLib.AvellanedaLin.energyFormH1_correctedAffineW1p_eq_zero`: every corrected affine
  function is an exact weak solution of `-div (A (ε⁻¹ x + z) ∇ w) = 0`.
* `PaperLib.AvellanedaLin.exists_ae_abs_cellCorrector_le`: De Giorgi `L^∞` bound on all periodic
  cell correctors `χ_j`.
* `PaperLib.AvellanedaLin.rescaleBallW1p`: affine ball rescaling `y ↦ u(x₀ + r y)` from `Ω`
  to the unit ball `B(0, 1)`, preserving weak solutions and `L²` averages.
* `PaperLib.AvellanedaLin.ball_caccioppoli`: interior ball Caccioppoli estimate for homogeneous
  divergence-form weak solutions.
* `PaperLib.AvellanedaLin.constantCoeff_quadratic_approx`: `O(θ⁴)` mean-square affine
  approximation of constant-coefficient `A_hom`-harmonic functions on `B(0, θ)`.

## References

* M. Avellaneda and F.-H. Lin, *Compactness methods in the theory of homogenization*,
  Comm. Pure Appl. Math. **40** (1987), no. 6, 803–847.
  DOI: `10.1002/cpa.3160400607`.
* A. Bensoussan, J.-L. Lions, and G. Papanicolaou, *Asymptotic Analysis for Periodic Structures*,
  Studies in Mathematics and its Applications, vol. 5, North-Holland, Amsterdam, 1978.
  ISBN: `0-444-85172-0`.
* Z. Shen, *Periodic Homogenization of Elliptic Systems*, Operator Theory: Advances and
  Applications, vol. 269, Birkhäuser, Cham, 2018.
  DOI: `10.1007/978-3-319-91214-1`.
-/

public section

noncomputable section

open Filter MeasureTheory Topology TopologicalSpace TauCeti
open scoped Distributions InnerProductSpace ENNReal NNReal Matrix Gradient

namespace PaperLib.AvellanedaLin

private abbrev boxMeas (d : ℕ) : Measure (UnitAddTorus (Fin d)) :=
  UnitAddTorus.periodicBoxMeasure d (1 : ℝ)

private abbrev pGrad (d : ℕ) := UnitAddTorus.periodicGradL2 d (1 : ℝ)

private def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Ioc (0 : ℝ) 1}

private lemma measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) := by
  have heq : unitCube d = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹'
      Set.Ioc (0 : ℝ) 1 := by
    ext x; simp [unitCube]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Ioc.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable

private lemma lintegral_periodicBoxMeasure_one_eq_unitCube {d : ℕ}
    (f : UnitAddTorus (Fin d) → ℝ≥0∞) :
    ∫⁻ y : UnitAddTorus (Fin d), f y ∂(boxMeas d) =
      ∫⁻ x in unitCube d, f (torusProj x) := by
  have hbm : boxMeas d = Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle := by
    change UnitAddTorus.periodicBoxMeasure d (1 : ℝ) = _
    rw [UnitAddTorus.periodicBoxMeasure_def]
    simp [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  have hpre : ∫⁻ y : UnitAddTorus (Fin d), f y ∂(Measure.pi fun _ ↦ AddCircle.haarAddCircle) =
      ∫⁻ y in {y : Fin d → ℝ | ∀ i : Fin d, y i ∈ Set.Ioc (0 : ℝ) 1},
        f (fun i ↦ (y i : UnitAddCircle)) := by
    have h := UnitAddTorus.lintegral_preimage f 0
    have hvol : (@volume (UnitAddTorus (Fin d))
        (@MeasureSpace.pi (Fin d) _ _ fun _ ↦ instMeasureSpaceUnitAddCircle)) =
        Measure.pi fun _ ↦ AddCircle.haarAddCircle :=
      @MeasureTheory.volume_pi (Fin d) (fun _ ↦ UnitAddCircle) _
        (fun _ ↦ instMeasureSpaceUnitAddCircle)
    rw [hvol] at h
    simpa [Set.Ioc, zero_add] using h
  rw [hbm, hpre]
  let Q : Set (Fin d → ℝ) := {y | ∀ i : Fin d, y i ∈ Set.Ioc (0 : ℝ) 1}
  have hmp := (PiLp.volume_preserving_ofLp (Fin d)).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
    (fun y : Fin d → ℝ ↦ f (fun i ↦ (y i : UnitAddCircle))) Q
  have hfun : (fun a : EuclideanSpace ℝ (Fin d) ↦ f (fun i ↦ (a.ofLp i : UnitAddCircle))) =
      fun a ↦ f (torusProj a) := by
    ext a; congr 1; ext i; exact (torusProj_apply a i).symm
  rw [hfun] at hmp
  exact hmp.symm

private lemma matrixBilinearForm_eq_inner {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v w : EuclideanSpace ℝ (Fin d)) :
    TauCeti.PDE.matrixBilinearForm M v w = ⟪Matrix.toEuclideanLin M w, v⟫_ℝ := by
  rw [TauCeti.PDE.matrixBilinearForm_apply, PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change v.ofLp i * (M *ᵥ w.ofLp) i = v.ofLp i * (M *ᵥ w.ofLp) i
  rfl

private lemma memLp_of_continuous_compact {α F : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [BorelSpace α] {μ : Measure α} [IsFiniteMeasure μ] [NormedAddCommGroup F]
    [SecondCountableTopologyEither α F]
    {g : α → F} (hg : Continuous g) {K : Set α} (hK : IsCompact K)
    (hsupp : ∀ᵐ x ∂μ, x ∈ K) : MemLp g 2 μ := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable M (hsupp.mono fun x hx ↦ hM x hx)

private lemma memLp_integrable_inner {α : Type*} [MeasurableSpace α] {μ : Measure α} {d : ℕ}
    {f g : α → EuclideanSpace ℝ (Fin d)} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ ⟪f x, g x⟫_ℝ) μ := by
  have haesm : AEStronglyMeasurable (fun x ↦ ⟪f x, g x⟫_ℝ) μ :=
    hf.aestronglyMeasurable.inner hg.aestronglyMeasurable
  exact (hf.norm.integrable_mul hg.norm).mono' haesm
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm (f x) (g x))

private lemma memLp_pullback_restrict {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ε : ℝ) (hε : 0 < ε) (z : EuclideanSpace ℝ (Fin d))
    (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (boxMeas d)) :
    MemLp (fun x ↦ F (torusProj (ε⁻¹ • x + z))) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (Lp.memLp (pullbackL2 Ω hΩ ε hε z F)).ae_eq (pullbackL2_apply_ae Ω hΩ ε hε z F)

/-! ### 1. Corrected Affine Weak Solutions and De Giorgi `L^∞` Bound -/

section CorrectedAffine

/-- Corrected affine function `x ↦ a + ⟪p, x⟫ + ε ∑_j p_j χ_j(π(ε⁻¹ x + z))` in `W^{1,2}(Ω)`. -/
def correctedAffineW1p {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA_per : ∀ (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ),
      A (x + WithLp.toLp 2 fun i ↦ (k i : ℝ)) = A x)
    (hA_cont : Continuous A) {lam Lam : ℝ}
    (hEll : TauCeti.PDE.UniformlyEllipticOn Set.univ A lam Lam)
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ε : ℝ) (hε : 0 < ε) (z : EuclideanSpace ℝ (Fin d))
    (a : ℝ) (p : EuclideanSpace ℝ (Fin d)) : W1p volume Ω 2 :=
  let : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  let linW : W1p volume Ω 2 := Classical.choose
    (W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (Omega := Ω) (p := 2)
      hΩ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) p))
  W1p.const a + linW +
    ∑ j : Fin d, (ε * p j) •
      liftPeriodicSobolev Ω hΩ ε hε z (cellCorrector hA_per hA_cont hEll j).1

/-- Almost-everywhere value formula for `correctedAffineW1p`. -/
theorem value_correctedAffineW1p_ae {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA_per : ∀ (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ),
      A (x + WithLp.toLp 2 fun i ↦ (k i : ℝ)) = A x)
    (hA_cont : Continuous A) {lam Lam : ℝ}
    (hEll : TauCeti.PDE.UniformlyEllipticOn Set.univ A lam Lam)
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ε : ℝ) (hε : 0 < ε) (z : EuclideanSpace ℝ (Fin d))
    (a : ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    (W1p.value (correctedAffineW1p hA_per hA_cont hEll Ω hΩ ε hε z a p) :
      EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ a + ⟪p, x⟫_ℝ +
        ε * ∑ j : Fin d, p j *
          (cellCorrector hA_per hA_cont hEll j).1.val (torusProj (ε⁻¹ • x + z)) := by
  let : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  unfold correctedAffineW1p
  dsimp only
  set linW := Classical.choose
    (W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (Omega := Ω) (p := 2)
      hΩ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) p))
  have hlin_val : (W1p.value linW : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ ⟪p, x⟫_ℝ :=
    (Classical.choose_spec
      (W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (Omega := Ω) (p := 2)
        hΩ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) p))).1
  have hsum_val : ∀ S : Finset (Fin d),
      (W1p.value (∑ j ∈ S, (ε * p j) •
          liftPeriodicSobolev Ω hΩ ε hε z (cellCorrector hA_per hA_cont hEll j).1) :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ ∑ j ∈ S, (ε * p j) *
        (cellCorrector hA_per hA_cont hEll j).1.val (torusProj (ε⁻¹ • x + z)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, W1p.value_zero]
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
        with x hx
      rw [hx, Pi.zero_apply, Finset.sum_empty]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, W1p.value_add, W1p.value_smul]
      filter_upwards [
        Lp.coeFn_add
          ((ε * p j) • W1p.value
            (liftPeriodicSobolev Ω hΩ ε hε z (cellCorrector hA_per hA_cont hEll j).1))
          (W1p.value (∑ i ∈ s, (ε * p i) •
            liftPeriodicSobolev Ω hΩ ε hε z (cellCorrector hA_per hA_cont hEll i).1)),
        Lp.coeFn_smul (ε * p j) (W1p.value
          (liftPeriodicSobolev Ω hΩ ε hε z (cellCorrector hA_per hA_cont hEll j).1)), ih,
        value_liftPeriodicSobolev_ae Ω hΩ ε hε z (cellCorrector hA_per hA_cont hEll j).1]
        with x h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4, Finset.sum_insert hj]
  rw [W1p.value_add, W1p.value_add]
  have hconst_ae : (W1p.value (W1p.const a : W1p volume Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ a := by
    rw [W1p.value_const]
    exact Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) a
  filter_upwards [
    Lp.coeFn_add
      (W1p.value (W1p.const a : W1p volume Ω 2) + W1p.value linW)
      (W1p.value (∑ j : Fin d, (ε * p j) •
        liftPeriodicSobolev Ω hΩ ε hε z (cellCorrector hA_per hA_cont hEll j).1)),
    Lp.coeFn_add (W1p.value (W1p.const a : W1p volume Ω 2)) (W1p.value linW),
    hconst_ae, hlin_val, hsum_val Finset.univ] with x h1 h2 h3 h4 h5
  rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, h4, h5, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Almost-everywhere gradient formula for `correctedAffineW1p`. -/
theorem gradient_correctedAffineW1p_ae {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA_per : ∀ (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ),
      A (x + WithLp.toLp 2 fun i ↦ (k i : ℝ)) = A x)
    (hA_cont : Continuous A) {lam Lam : ℝ}
    (hEll : TauCeti.PDE.UniformlyEllipticOn Set.univ A lam Lam)
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ε : ℝ) (hε : 0 < ε) (z : EuclideanSpace ℝ (Fin d))
    (a : ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    (W1p.gradient (correctedAffineW1p hA_per hA_cont hEll Ω hΩ ε hε z a p) :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ∑ j : Fin d, p j • (EuclideanSpace.single j (1 : ℝ) +
        UnitAddTorus.periodicGradL2 d (1 : ℝ) (cellCorrector hA_per hA_cont hEll j).1
          (torusProj (ε⁻¹ • x + z))) := by
  let : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  unfold correctedAffineW1p
  dsimp only
  set linW := Classical.choose
    (W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (Omega := Ω) (p := 2)
      hΩ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) p))
  have hlin_grad : (W1p.gradient linW : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict (Ω : Set _)] fun _ ↦ p := by
    have h := (Classical.choose_spec
      (W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (Omega := Ω) (p := 2)
        hΩ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) p))).2
    filter_upwards [h] with x hx
    dsimp only [linW]
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hx
  have hsum_grad : ∀ S : Finset (Fin d),
      (W1p.gradient (∑ j ∈ S, (ε * p j) •
          liftPeriodicSobolev Ω hΩ ε hε z (cellCorrector hA_per hA_cont hEll j).1) :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ ∑ j ∈ S, p j •
        pGrad d (cellCorrector hA_per hA_cont hEll j).1 (torusProj (ε⁻¹ • x + z)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, W1p.gradient_zero]
      filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx
      rw [hx, Pi.zero_apply, Finset.sum_empty]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, W1p.gradient_add, W1p.gradient_smul]
      filter_upwards [
        Lp.coeFn_add
          ((ε * p j) • W1p.gradient
            (liftPeriodicSobolev Ω hΩ ε hε z (cellCorrector hA_per hA_cont hEll j).1))
          (W1p.gradient (∑ i ∈ s, (ε * p i) •
            liftPeriodicSobolev Ω hΩ ε hε z (cellCorrector hA_per hA_cont hEll i).1)),
        Lp.coeFn_smul (ε * p j) (W1p.gradient
          (liftPeriodicSobolev Ω hΩ ε hε z (cellCorrector hA_per hA_cont hEll j).1)), ih,
        gradient_liftPeriodicSobolev_ae Ω hΩ ε hε z (cellCorrector hA_per hA_cont hEll j).1]
        with x h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, smul_smul,
        show (ε * p j) * ε⁻¹ = p j by field_simp [hε.ne'], Finset.sum_insert hj]
  rw [W1p.gradient_add, W1p.gradient_add, W1p.gradient_const, zero_add]
  filter_upwards [
    Lp.coeFn_add (W1p.gradient linW)
      (W1p.gradient (∑ j : Fin d, (ε * p j) •
        liftPeriodicSobolev Ω hΩ ε hε z (cellCorrector hA_per hA_cont hEll j).1)),
    hlin_grad, hsum_grad Finset.univ] with x h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]
  have hp_sum : p = ∑ j : Fin d, p j • EuclideanSpace.single j (1 : ℝ) := by
    ext i; simp [EuclideanSpace.single, Pi.single_apply]
  conv_lhs => arg 1; rw [hp_sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ (smul_add _ _ _).symm

/-- Every corrected affine function `correctedAffineW1p` is an exact weak solution of
`-div (A (ε⁻¹ • x + z) ∇ w) = 0` on `Ω`. -/
theorem energyFormH1_correctedAffineW1p_eq_zero {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA_per : ∀ (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ),
      A (x + WithLp.toLp 2 fun i ↦ (k i : ℝ)) = A x)
    (hA_cont : Continuous A) {lam Lam : ℝ}
    (hEll : TauCeti.PDE.UniformlyEllipticOn Set.univ A lam Lam)
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ε : ℝ) (hε : 0 < ε) (z : EuclideanSpace ℝ (Fin d))
    (a : ℝ) (p : EuclideanSpace ℝ (Fin d))
    (v : W1p0 volume Ω 2) :
    TauCeti.PDE.energyFormH1 (fun x ↦ A (ε⁻¹ • x + z)) 0 0
      (correctedAffineW1p hA_per hA_cont hEll Ω hΩ ε hε z a p) (v : W1p volume Ω 2) = 0 := by
  let : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hA_ae : AEStronglyMeasurable (fun x ↦ A (ε⁻¹ • x + z))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (hA_cont.comp ((continuous_const_smul ε⁻¹).add continuous_const)).aestronglyMeasurable
  have hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A (ε⁻¹ • x + z)) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    TauCeti.PDE.memLp_energyIntegrand_of_bounds (beta := 0) (gamma := 0)
      hEll.upper_nonneg hA_ae aestronglyMeasurable_const aestronglyMeasurable_const
      (fun x _ η ξ ↦ hEll.upper_bound (Set.mem_univ _) η ξ)
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  suffices htest : ∀ φ : 𝓓(Ω, ℝ),
      TauCeti.PDE.energyFormH1 (fun x ↦ A (ε⁻¹ • x + z)) 0 0
        (correctedAffineW1p hA_per hA_cont hEll Ω hΩ ε hε z a p)
        (W1p.ofTestFunctionₗ volume Ω 2 φ) = 0 by
    have hiff := TauCeti.PDE.forall_energyFormH1_eq_setIntegral_iff_forall_testFunction
      (mu := volume) (Omega := Ω) (a := fun x ↦ A (ε⁻¹ • x + z)) (b := 0) (c := 0)
      hcoeff (0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
      (correctedAffineW1p hA_per hA_cont hEll Ω hΩ ε hε z a p)
    have h0 : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ,
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) x * g x) = 0 := by
      intro g
      have hae0 : (fun x ↦
          (0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) x * g x)
          =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ 0 := by
        filter_upwards [Lp.coeFn_zero ℝ 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx
        rw [hx, Pi.zero_apply, zero_mul]
      rw [integral_congr_ae hae0]
      simp
    have hall := hiff.mpr fun φ ↦ (htest φ).trans (h0 (φ : EuclideanSpace ℝ (Fin d) → ℝ)).symm
    exact (hall v).trans (h0 (W1p.value (v : W1p volume Ω 2)))
  intro φ
  rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]
  have hφ_grad :
      (W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ) :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) := by
    rw [W1p.gradient_ofTestFunctionₗ]
    exact TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ
  have hae : (fun x ↦ TauCeti.PDE.matrixBilinearForm (A (ε⁻¹ • x + z))
        (W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ) x)
        (W1p.gradient (correctedAffineW1p hA_per hA_cont hEll Ω hΩ ε hε z a p) x))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ∑ j : Fin d, p j *
        ⟪cellFluxL2 hA_per hA_cont hEll j (torusProj (ε⁻¹ • x + z)),
          ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ := by
    have hall_flux : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ∀ j : Fin d,
        cellFluxL2 hA_per hA_cont hEll j (torusProj (ε⁻¹ • x + z)) =
          Matrix.toEuclideanLin (A (ε⁻¹ • x + z))
            (EuclideanSpace.single j (1 : ℝ) +
              pGrad d (cellCorrector hA_per hA_cont hEll j).1 (torusProj (ε⁻¹ • x + z))) := by
      refine ae_all_iff.mpr fun j ↦ ?_
      filter_upwards [ae_pullback_eq_of_ae_eq hΩ ε hε z
        (cellFluxL2_apply_ae hA_per hA_cont hEll j)] with x hx
      rw [hx, descendPeriodic_torusProj hA_per]
    filter_upwards [hφ_grad,
      gradient_correctedAffineW1p_ae hA_per hA_cont hEll Ω hΩ ε hε z a p,
      hall_flux] with x hφ hgrad hflux
    rw [hφ, hgrad, matrixBilinearForm_eq_inner, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, real_inner_smul_left, ← hflux j]
  have hint_j : ∀ j : Fin d, Integrable (fun x ↦ p j *
      ⟪cellFluxL2 hA_per hA_cont hEll j (torusProj (ε⁻¹ • x + z)),
        ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := fun j ↦ by
    have hmemF : MemLp (fun x ↦ cellFluxL2 hA_per hA_cont hEll j (torusProj (ε⁻¹ • x + z))) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      memLp_pullback_restrict Ω hΩ ε hε z (cellFluxL2 hA_per hA_cont hEll j)
    let : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
    have hmemφ : MemLp (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      memLp_of_continuous_compact
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
          (φ.contDiff.continuous_fderiv (by simp)))
        hΩ.isCompact_closure
        ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun _ hx ↦ subset_closure hx)
    exact (memLp_integrable_inner hmemF hmemφ).const_mul _
  have hint_sum : ∀ S : Finset (Fin d), Integrable (fun x ↦ ∑ j ∈ S, p j *
      ⟪cellFluxL2 hA_per hA_cont hEll j (torusProj (ε⁻¹ • x + z)),
        ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      simp_rw [Finset.sum_insert hj]
      exact (hint_j j).add ih
  rw [integral_congr_ae hae]
  have hsum_int : ∀ S : Finset (Fin d),
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ∑ j ∈ S, p j *
        ⟪cellFluxL2 hA_per hA_cont hEll j (torusProj (ε⁻¹ • x + z)),
          ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ) = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      simp_rw [Finset.sum_insert hj]
      rw [integral_add (hint_j j) (hint_sum s), ih, add_zero,
        integral_const_mul,
        integral_pullback_inner_gradient_eq_zero_of_divFree Ω hΩ ε hε z
          (cellFluxL2 hA_per hA_cont hEll j) (cellFluxL2_divFree hA_per hA_cont hEll j) φ,
        mul_zero]
  exact hsum_int Finset.univ

/-- **De Giorgi `L^∞` Boundedness of Periodic Cell Correctors**: there exists `M_χ ≥ 0` such that
`|(cellCorrector j).val y| ≤ M_χ` for almost every `y ∈ 𝕋^d` and every `j : Fin d`. -/
theorem exists_ae_abs_cellCorrector_le {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA_per : ∀ (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ),
      A (x + WithLp.toLp 2 fun i ↦ (k i : ℝ)) = A x)
    (hA_cont : Continuous A) {lam Lam : ℝ}
    (hEll : TauCeti.PDE.UniformlyEllipticOn Set.univ A lam Lam) :
    ∃ M_χ : ℝ, 0 ≤ M_χ ∧ ∀ j : Fin d,
      ∀ᵐ y ∂(UnitAddTorus.periodicBoxMeasure d (1 : ℝ)),
        |(cellCorrector hA_per hA_cont hEll j).1.val y| ≤ M_χ := by
  cases d with
  | zero => exact ⟨0, le_rfl, fun j ↦ j.elim0⟩
  | succ n =>
    let d := n + 1
    let R : ℝ := Real.sqrt (d : ℝ) + 2
    let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
    have hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) := Metric.isBounded_ball
    let K : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1}
    have hK_cpt : IsCompact K := by
      have hK_eq : K = (EuclideanSpace.equiv (Fin d) ℝ).symm ''
          (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
        ext x; simp only [K, Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ_pi]
        exact ⟨fun h ↦ ⟨x.ofLp, h, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact hy⟩
      rw [hK_eq]
      exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
        (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous
    have hK_sub : K ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
      intro y hyK
      have hy_norm : ‖y‖ ≤ Real.sqrt (d : ℝ) := by
        rw [← Real.sqrt_sq (norm_nonneg y)]
        refine Real.sqrt_le_sqrt ?_
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i : Fin d, ‖y i‖ ^ 2
            ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (hyK i).1]
              nlinarith [(hyK i).1, (hyK i).2]
          _ = (d : ℝ) := by simp
      change y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    have hbound_j : ∀ j : Fin d, ∃ M : ℝ, 0 ≤ M ∧
        ∀ᵐ y ∂(boxMeas d), |(cellCorrector hA_per hA_cont hEll j).1.val y| ≤ M := by
      intro j
      let : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
        inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
      let w := correctedAffineW1p hA_per hA_cont hEll Ω hΩ_bdd 1 zero_lt_one 0 0
        (EuclideanSpace.single j 1)
      have hw_sol : ∀ v : W1p0 volume Ω 2,
          TauCeti.PDE.energyFormH1 A 0 0 w (v : W1p volume Ω 2) = 0 := by
        intro v
        have h := energyFormH1_correctedAffineW1p_eq_zero hA_per hA_cont hEll Ω hΩ_bdd
          1 zero_lt_one 0 0 (EuclideanSpace.single j 1) v
        simpa using h
      have hEll_Ω : TauCeti.PDE.UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin d)))
          A lam Lam :=
        TauCeti.PDE.UniformlyEllipticOn.of_bounds hEll.pos hEll.le
          (fun x _ ξ ↦ hEll.lower_bound (Set.mem_univ x) ξ)
          (fun x _ η ξ ↦ hEll.upper_bound (Set.mem_univ x) η ξ)
      have hcont_Ω :
          ContinuousOn (TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value w))
            (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
        TauCeti.PDE.continuousOn_preciseRepresentative hEll_Ω hA_cont.aestronglyMeasurable hw_sol
      obtain ⟨M₁, hM₁⟩ := hK_cpt.exists_bound_of_continuousOn (hcont_Ω.mono hK_sub)
      refine ⟨max M₁ 0 + 1, by positivity, ?_⟩
      have hae_Ω : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
          x ∈ unitCube d → |(cellCorrector hA_per hA_cont hEll j).1.val (torusProj x)| ≤
            max M₁ 0 + 1 := by
        have hw_val := value_correctedAffineW1p_ae hA_per hA_cont hEll Ω hΩ_bdd 1 zero_lt_one 0 0
          (EuclideanSpace.single j 1)
        filter_upwards [hw_val, W1p.ae_eq_preciseRepresentative w] with x hval hrep hx
        have hxK : x ∈ K := fun i ↦ Set.Ioc_subset_Icc_self (hx i)
        have hle : |TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value w) x| ≤ M₁ := by
          simpa [Real.norm_eq_abs] using hM₁ x hxK
        have hval' : W1p.value w x =
            x j + (cellCorrector hA_per hA_cont hEll j).1.val (torusProj x) := by
          rw [hval, zero_add, one_mul]
          have h1 : ⟪EuclideanSpace.single j (1 : ℝ), x⟫_ℝ = x j := by
            rw [PiLp.inner_apply]; simp [EuclideanSpace.single]
          have h2 : ∑ i : Fin d, (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d)) i *
              (cellCorrector hA_per hA_cont hEll i).1.val (torusProj ((1 : ℝ)⁻¹ • x + 0)) =
              (cellCorrector hA_per hA_cont hEll j).1.val (torusProj x) := by
            simp [EuclideanSpace.single]
          rw [h1, h2]
        have hxj : |x j| ≤ 1 := by
          rw [abs_of_pos (hx j).1]; exact (hx j).2
        have hdiff : |(cellCorrector hA_per hA_cont hEll j).1.val (torusProj x)| ≤
            |W1p.value w x| + |x j| := by
          simpa [hval'] using abs_sub (W1p.value w x) (x j)
        rw [hrep] at hdiff
        linarith [le_max_left M₁ 0]
      have hcube_sub : unitCube d ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) := fun x hx ↦
        hK_sub (fun i ↦ Set.Ioc_subset_Icc_self (hx i))
      have hae_cube : ∀ᵐ x ∂volume.restrict (unitCube d),
          |(cellCorrector hA_per hA_cont hEll j).1.val (torusProj x)| ≤ max M₁ 0 + 1 := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hcube_sub hae_Ω,
          ae_restrict_mem (measurableSet_unitCube d)] with x hx hmem
        exact hx hmem
      rcases Lp.aestronglyMeasurable (cellCorrector hA_per hA_cont hEll j).1.val with
        ⟨g, hg_meas, hfg⟩
      have hfg_cube : (fun x ↦ (cellCorrector hA_per hA_cont hEll j).1.val (torusProj x))
          =ᵐ[volume.restrict (unitCube d)] fun x ↦ g (torusProj x) := by
        have h1 := ae_pullback_eq_of_ae_eq hΩ_bdd 1 zero_lt_one 0 hfg
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hcube_sub h1] with x hx
        simpa using hx
      let bad : Set (UnitAddTorus (Fin d)) := {y | max M₁ 0 + 1 < |g y|}
      have hbad_meas : MeasurableSet bad :=
        measurableSet_lt measurable_const (continuous_abs.measurable.comp hg_meas.measurable)
      have hlin : ∫⁻ y : UnitAddTorus (Fin d),
          bad.indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂(boxMeas d) = 0 := by
        rw [lintegral_periodicBoxMeasure_one_eq_unitCube]
        have hae0 : (fun x ↦ bad.indicator (fun _ ↦ (1 : ℝ≥0∞)) (torusProj x))
            =ᵐ[volume.restrict (unitCube d)] fun _ ↦ 0 := by
          filter_upwards [hae_cube, hfg_cube] with x h1 h2
          rw [Set.mem_ofPred_eq] at h1
          rw [h2] at h1
          have hnot : torusProj x ∉ bad := not_lt.mpr h1
          simp [hnot]
        rw [lintegral_congr_ae hae0, lintegral_zero]
      rw [lintegral_indicator hbad_meas, lintegral_const, one_mul,
        Measure.restrict_apply_univ] at hlin
      have hbad_ae : ∀ᵐ y ∂(boxMeas d), y ∉ bad := by
        rw [ae_iff]; simpa using hlin
      filter_upwards [hfg, hbad_ae] with y hy hnb
      rw [hy]; exact not_lt.mp hnb
    choose M hM_nn hM_ae using hbound_j
    refine ⟨∑ j : Fin d, M j, Finset.sum_nonneg fun j _ ↦ hM_nn j, fun j ↦ ?_⟩
    filter_upwards [hM_ae j] with y hy
    exact hy.trans (Finset.single_le_sum (fun i _ ↦ hM_nn i) (Finset.mem_univ j))

end CorrectedAffine

/-! ### 2. Affine Ball Rescaling in `W^{1,2}` -/

section BallRescaling

private lemma hasFDerivAt_affineBall {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ x₀ + r • w)
      (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) y :=
  ((hasFDerivAt_id y).const_smul r).const_add x₀

private lemma fderiv_affineBall {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) ↦ x₀ + r • w) y =
      r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) :=
  (hasFDerivAt_affineBall x₀ r y).fderiv

private lemma det_smul_id {d : ℕ} (r : ℝ) :
    (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).det = r ^ d := by
  change LinearMap.det (r • LinearMap.id) = r ^ d
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]

private lemma norm_smul_id_le {d : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    ‖r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ ≤ r := by
  rw [norm_smul, Real.norm_of_nonneg hr]
  exact mul_le_of_le_one_right hr ContinuousLinearMap.norm_id_le

private lemma mapsTo_affineBall {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball x₀ r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    Set.MapsTo (fun y : EuclideanSpace ℝ (Fin d) ↦ x₀ + r • y)
      (Metric.ball 0 1) (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  intro y hy
  refine hball ?_
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
  rw [Metric.mem_ball, dist_zero_right] at hy
  nlinarith

private lemma image_affineBall {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    (fun y : EuclideanSpace ℝ (Fin d) ↦ x₀ + r • y) '' Metric.ball 0 1 = Metric.ball x₀ r := by
  ext x
  simp only [Set.mem_image, Metric.mem_ball, dist_eq_norm, sub_zero]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    nlinarith
  · intro hx
    refine ⟨r⁻¹ • (x - x₀), ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_lt_iff₀ hr, mul_one]
      exact hx
    · rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]

/-- Affine ball rescaling `y ↦ u(x₀ + r • y)` mapping `W^{1,2}(Ω)` to `W^{1,2}(B(0, 1))`. -/
def rescaleBallW1p {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball x₀ r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    W1p volume Ω 2 →L[ℝ]
      W1p volume (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, Metric.isOpen_ball⟩) 2 :=
  W1p.compL (mu := volume) (p := 2)
    (U := ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, Metric.isOpen_ball⟩) (V := Ω)
    (L := r) (c := r ^ d) (fun y ↦ x₀ + r • y) (by simp)
    (fun y _ ↦ (hasFDerivAt_affineBall x₀ r y).differentiableAt.differentiableWithinAt)
    (fun y₁ _ y₂ _ h ↦ smul_right_injective _ hr.ne' (add_left_cancel h))
    (mapsTo_affineBall hr hball)
    (fun y _ ↦ by rw [fderiv_affineBall]; exact norm_smul_id_le hr.le)
    (pow_pos hr d)
    (fun y _ ↦ by rw [fderiv_affineBall, det_smul_id, abs_of_pos (pow_pos hr d)])

/-- Almost-everywhere value formula for `rescaleBallW1p`. -/
theorem value_rescaleBallW1p_ae {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball x₀ r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : W1p volume Ω 2) :
    (W1p.value (rescaleBallW1p hr hball u) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)]
      fun y ↦ W1p.value u (x₀ + r • y) :=
  W1p.value_compL_ae (mu := volume) (p := 2) _ _ _ _ _ _ _ _ u

/-- Almost-everywhere gradient formula for `rescaleBallW1p`:
`∇(rescaleBallW1p u)(y) = r • ∇u(x₀ + r • y)`. -/
theorem gradient_rescaleBallW1p_ae {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball x₀ r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : W1p volume Ω 2) :
    (W1p.gradient (rescaleBallW1p hr hball u) :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)]
      fun y ↦ r • W1p.gradient u (x₀ + r • y) := by
  dsimp only [rescaleBallW1p]
  refine (W1p.gradient_compL_ae (mu := volume) (p := 2) _ _ _ _ _ _ _ _ u).trans
    (.of_forall fun y ↦ by
      dsimp only
      rw [fderiv_affineBall]
      simp [ContinuousLinearMap.adjoint_id])

/-- `L²` average invariance under `rescaleBallW1p`. -/
theorem setAverage_sq_rescaleBallW1p {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball x₀ r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : W1p volume Ω 2) :
    ⨍ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
        (W1p.value (rescaleBallW1p hr hball u) y) ^ 2 =
      ⨍ x in Metric.ball x₀ r, (W1p.value u x) ^ 2 := by
  have hvol_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hvol_r : volume.real (Metric.ball x₀ r) =
      r ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    simpa [finrank_euclideanSpace_fin] using
      Measure.addHaar_real_ball_of_pos (volume : Measure (EuclideanSpace ℝ (Fin d))) x₀ hr
  have hcov : ∫ x in Metric.ball x₀ r, (W1p.value u x) ^ 2 =
      r ^ d * ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
        (W1p.value u (x₀ + r • y)) ^ 2 := by
    rw [← image_affineBall x₀ hr,
      integral_image_eq_integral_abs_det_fderiv_smul (μ := volume)
        Metric.isOpen_ball.measurableSet
        (fun y _ ↦ (hasFDerivAt_affineBall x₀ r y).hasFDerivWithinAt)
        (fun y₁ _ y₂ _ h ↦ smul_right_injective _ hr.ne' (add_left_cancel h))
        (fun x ↦ (W1p.value u x) ^ 2)]
    simp_rw [det_smul_id, abs_of_pos (pow_pos hr d), smul_eq_mul, integral_const_mul]
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, hvol_r, hcov,
    integral_congr_ae ((value_rescaleBallW1p_ae hr hball u).mono fun y hy ↦ by rw [hy])]
  have hrp : r ^ d ≠ 0 := (pow_pos hr d).ne'
  field_simp [hrp, hvol_pos.ne']

/-- Weak-solution invariance under `rescaleBallW1p`: if `u` solves
`-div (A (ε⁻¹ x + z) ∇ u) = 0` on `Ω`, then `rescaleBallW1p hr hball u` solves
`-div (A ((ε / r)⁻¹ y + (ε⁻¹ x₀ + z)) ∇ w) = 0` on `B(0, 1)`. -/
theorem energyFormH1_rescaleBallW1p_eq_zero {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA_cont : Continuous A) {lam Lam : ℝ}
    (hEll : TauCeti.PDE.UniformlyEllipticOn Set.univ A lam Lam)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball x₀ r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ε : ℝ} (hε : 0 < ε) (z : EuclideanSpace ℝ (Fin d))
    {u : W1p volume Ω 2}
    (hu : ∀ v : W1p0 volume Ω 2,
      TauCeti.PDE.energyFormH1 (fun x ↦ A (ε⁻¹ • x + z)) 0 0 u (v : W1p volume Ω 2) = 0)
    (w : W1p0 volume (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, Metric.isOpen_ball⟩) 2) :
    TauCeti.PDE.energyFormH1 (fun y ↦ A ((ε / r)⁻¹ • y + (ε⁻¹ • x₀ + z))) 0 0
      (rescaleBallW1p hr hball u) (w : W1p volume _ 2) = 0 := by
  let : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let B₁ : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let A' : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun y ↦ A ((ε / r)⁻¹ • y + (ε⁻¹ • x₀ + z))
  have hA'_ae : AEStronglyMeasurable A' (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin d)))) :=
    (hA_cont.comp ((continuous_const_smul (ε / r)⁻¹).add continuous_const)).aestronglyMeasurable
  have hcoeff : MemLp (fun y ↦ TauCeti.PDE.energyIntegrand (A' y) 0 0) ⊤
      (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin d)))) :=
    TauCeti.PDE.memLp_energyIntegrand_of_bounds (beta := 0) (gamma := 0)
      hEll.upper_nonneg hA'_ae aestronglyMeasurable_const aestronglyMeasurable_const
      (fun y _ η ξ ↦ hEll.upper_bound (Set.mem_univ _) η ξ)
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  suffices htest : ∀ φ : 𝓓(B₁, ℝ),
      TauCeti.PDE.energyFormH1 A' 0 0 (rescaleBallW1p hr hball u)
        (W1p.ofTestFunctionₗ volume B₁ 2 φ) = 0 by
    have hiff := TauCeti.PDE.forall_energyFormH1_eq_setIntegral_iff_forall_testFunction
      (mu := volume) (Omega := B₁) (a := A') (b := 0) (c := 0)
      hcoeff (0 : Lp ℝ 2 (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin d)))))
      (rescaleBallW1p hr hball u)
    have h0 : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ,
        (∫ y in (B₁ : Set (EuclideanSpace ℝ (Fin d))),
          (0 : Lp ℝ 2 (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin d))))) y * g y) = 0 := by
      intro g
      have hae0 : (fun y ↦
          (0 : Lp ℝ 2 (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin d))))) y * g y)
          =ᵐ[volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ 0 := by
        filter_upwards [Lp.coeFn_zero ℝ 2
          (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin d))))] with y hy
        rw [hy, Pi.zero_apply, zero_mul]
      rw [integral_congr_ae hae0]
      simp
    exact ((hiff.mpr fun φ ↦ (htest φ).trans
      (h0 (φ : EuclideanSpace ℝ (Fin d) → ℝ)).symm) w).trans (h0 (W1p.value w.1))
  intro φ
  let Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ r⁻¹ • (x - x₀)
  have hΨ_cd : ContDiff ℝ (⊤ : ℕ∞) Ψ :=
    (contDiff_id.sub contDiff_const).const_smul r⁻¹
  let hΨ_homeo : Homeomorph (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
    { toFun := Ψ
      invFun := fun y ↦ x₀ + r • y
      left_inv := fun x ↦ by
        simp only [Ψ, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
      right_inv := fun y ↦ by
        simp only [Ψ, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
      continuous_toFun := hΨ_cd.continuous
      continuous_invFun := continuous_const.add (continuous_const_smul r) }
  have hsupp_eq : tsupport (fun x ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (Ψ x)) =
      hΨ_homeo ⁻¹' tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ) := by
    have hcomp : (fun x ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (Ψ x)) =
        (φ : EuclideanSpace ℝ (Fin d) → ℝ) ∘ (hΨ_homeo : _ → _) := by ext x; rfl
    rw [tsupport, hcomp, Function.support_comp_eq_preimage, ← hΨ_homeo.preimage_closure]
    rfl
  let ψ : 𝓓(Ω, ℝ) :=
    { toFun := fun x ↦ φ (Ψ x)
      contDiff' := φ.contDiff.comp hΨ_cd
      hasCompactSupport' := by
        rw [HasCompactSupport, hsupp_eq]
        exact hΨ_homeo.isClosedEmbedding.isCompact_preimage φ.hasCompactSupport
      tsupport_subset' := by
        rw [hsupp_eq]
        intro x hx
        have hmem : Ψ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 :=
          φ.tsupport_subset hx
        have hx_eq : x = x₀ + r • Ψ x := by
          simp only [Ψ, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
        rw [hx_eq]
        exact mapsTo_affineBall hr hball hmem }
  have hgrad_ψ : ∀ x, ∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x =
      r⁻¹ • ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (Ψ x) := fun x ↦ by
    have hdΨ : HasFDerivAt Ψ (r⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
      ((hasFDerivAt_id x).sub_const x₀).const_smul r⁻¹
    have hdψ : HasFDerivAt (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
        ((fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (Ψ x)).comp
          (r⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) x :=
      (φ.contDiff.differentiable (by simp) (Ψ x)).hasFDerivAt.comp x hdΨ
    apply ext_inner_right ℝ
    intro v
    rw [inner_gradient_left, hdψ.fderiv, ContinuousLinearMap.comp_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, map_smul,
      real_inner_smul_left, inner_gradient_left, smul_eq_mul]
  have hzero : TauCeti.PDE.energyFormH1 (fun x ↦ A (ε⁻¹ • x + z)) 0 0 u
      (W1p.ofTestFunctionₗ volume Ω 2 ψ) = 0 :=
    hu ⟨W1p.ofTestFunctionₗ volume Ω 2 ψ, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩
  rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral] at hzero
  have hψ_grad :
      (W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 ψ) :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      ∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) := by
    rw [W1p.gradient_ofTestFunctionₗ]
    exact TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 ψ
  have hzero_ball : ∫ x in Metric.ball x₀ r,
      TauCeti.PDE.matrixBilinearForm (A (ε⁻¹ • x + z))
        (∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x) (W1p.gradient u x) = 0 := by
    have h1 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.PDE.matrixBilinearForm (A (ε⁻¹ • x + z))
          (W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 ψ) x) (W1p.gradient u x) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          TauCeti.PDE.matrixBilinearForm (A (ε⁻¹ • x + z))
            (∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x) (W1p.gradient u x) :=
      integral_congr_ae (hψ_grad.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [h1] at hzero
    have hsdiff : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.PDE.matrixBilinearForm (A (ε⁻¹ • x + z))
          (∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x) (W1p.gradient u x) =
        ∫ x in Metric.ball x₀ r,
          TauCeti.PDE.matrixBilinearForm (A (ε⁻¹ • x + z))
            (∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x) (W1p.gradient u x) := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
        Ω.isOpen.measurableSet.nullMeasurableSet hball (Eventually.of_forall fun x hx ↦ ?_)
      have hnot : Ψ x ∉ tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ) := fun hmem ↦ by
        apply hx.2
        have hx_eq : x = x₀ + r • Ψ x := by
          simp only [Ψ, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
        rw [hx_eq, ← image_affineBall x₀ hr]
        exact Set.mem_image_of_mem _ (φ.tsupport_subset hmem)
      have hφ0 : ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (Ψ x) = 0 := by
        have hloc : (φ : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 (Ψ x)] 0 :=
          notMem_tsupport_iff_eventuallyEq.mp hnot
        have hfd : fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (Ψ x) = 0 := by
          rw [hloc.fderiv_eq]; simp
        simp [gradient, hfd]
      simp [hgrad_ψ x, hφ0]
    linarith
  rw [← image_affineBall x₀ hr,
    integral_image_eq_integral_abs_det_fderiv_smul (μ := volume)
      Metric.isOpen_ball.measurableSet
      (fun y _ ↦ (hasFDerivAt_affineBall x₀ r y).hasFDerivWithinAt)
      (fun y₁ _ y₂ _ h ↦ smul_right_injective _ hr.ne' (add_left_cancel h))] at hzero_ball
  have harg : ∀ y : EuclideanSpace ℝ (Fin d),
      ε⁻¹ • (x₀ + r • y) + z = (ε / r)⁻¹ • y + (ε⁻¹ • x₀ + z) := fun y ↦ by
    rw [smul_add, smul_smul, show ε⁻¹ * r = (ε / r)⁻¹ by field_simp [hε.ne', hr.ne']]
    abel
  have hφ_grad :
      (W1p.gradient (W1p.ofTestFunctionₗ volume B₁ 2 φ) :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin d)))]
      ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) := by
    rw [W1p.gradient_ofTestFunctionₗ]
    exact TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ
  have hscaled : r ^ d * (r⁻¹ * r⁻¹) *
      TauCeti.PDE.energyFormH1 A' 0 0 (rescaleBallW1p hr hball u)
        (W1p.ofTestFunctionₗ volume B₁ 2 φ) = 0 := by
    rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral, ← integral_const_mul]
    rw [← hzero_ball]
    refine integral_congr_ae ?_
    filter_upwards [gradient_rescaleBallW1p_ae hr hball u, hφ_grad] with y hgu hgφ
    have hΨy : Ψ (x₀ + r • y) = y := by
      simp only [Ψ, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    rw [hgφ, hgu, det_smul_id, abs_of_pos (pow_pos hr d),
      smul_eq_mul, hgrad_ψ, hΨy, harg y,
      matrixBilinearForm_eq_inner, matrixBilinearForm_eq_inner, map_smul, real_inner_smul_left,
      real_inner_smul_right]
    dsimp only [A']
    field_simp [hr.ne']
  have hfac : r ^ d * (r⁻¹ * r⁻¹) ≠ 0 := by positivity
  exact (mul_eq_zero.mp hscaled).resolve_left hfac

/-- Rescaling a corrected affine function `correctedAffineW1p ... Ω ε z a p` to `B(0, 1)`
yields `correctedAffineW1p ... B₁ (ε / r) (ε⁻¹ x₀ + z) (a + ⟪p, x₀⟫) (r • p)` a.e. -/
theorem value_rescaleBallW1p_correctedAffineW1p_ae {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA_per : ∀ (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ),
      A (x + WithLp.toLp 2 fun i ↦ (k i : ℝ)) = A x)
    (hA_cont : Continuous A) {lam Lam : ℝ}
    (hEll : TauCeti.PDE.UniformlyEllipticOn Set.univ A lam Lam)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball x₀ r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ε : ℝ) (hε : 0 < ε) (z : EuclideanSpace ℝ (Fin d))
    (a : ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    (W1p.value (rescaleBallW1p hr hball
      (correctedAffineW1p hA_per hA_cont hEll Ω hΩ ε hε z a p)) :
      EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)]
      W1p.value (correctedAffineW1p hA_per hA_cont hEll
        ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, Metric.isOpen_ball⟩
        Metric.isBounded_ball (ε / r) (div_pos hε hr) (ε⁻¹ • x₀ + z)
        (a + ⟪p, x₀⟫_ℝ) (r • p)) := by
  let Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ x₀ + r • y
  have hmap_ac : Measure.map Φ (volume.restrict (Metric.ball 0 1)) ≪
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    have hle := MeasureTheory.map_restrict_le_smul_restrict_of_differentiableOn
      (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (s := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
      (t := (Ω : Set (EuclideanSpace ℝ (Fin d))))
      (f := Φ) (c := r ^ d) Metric.isOpen_ball
      (fun y _ ↦ (hasFDerivAt_affineBall x₀ r y).differentiableAt.differentiableWithinAt)
      (fun y₁ _ y₂ _ h ↦ smul_right_injective _ hr.ne' (add_left_cancel h))
      (mapsTo_affineBall hr hball) (pow_pos hr d)
      (fun y _ ↦ by rw [fderiv_affineBall, det_smul_id, abs_of_pos (pow_pos hr d)])
    exact Measure.absolutelyContinuous_of_le_smul hle
  have hpull : ∀ᵐ y ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1),
      W1p.value (correctedAffineW1p hA_per hA_cont hEll Ω hΩ ε hε z a p) (Φ y) =
        a + ⟪p, Φ y⟫_ℝ + ε * ∑ j : Fin d, p j *
          (cellCorrector hA_per hA_cont hEll j).1.val (torusProj (ε⁻¹ • Φ y + z)) :=
    ae_comp_of_map_absolutelyContinuous
      (continuous_const.add (continuous_const_smul r)).aemeasurable hmap_ac
      (value_correctedAffineW1p_ae hA_per hA_cont hEll Ω hΩ ε hε z a p)
  filter_upwards [value_rescaleBallW1p_ae hr hball _, hpull,
    value_correctedAffineW1p_ae hA_per hA_cont hEll
      ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, Metric.isOpen_ball⟩
      Metric.isBounded_ball (ε / r) (div_pos hε hr) (ε⁻¹ • x₀ + z)
      (a + ⟪p, x₀⟫_ℝ) (r • p)] with y h1 h2 h3
  rw [h1, h2, h3]
  have harg : ε⁻¹ • (x₀ + r • y) + z = (ε / r)⁻¹ • y + (ε⁻¹ • x₀ + z) := by
    rw [smul_add, smul_smul, show ε⁻¹ * r = (ε / r)⁻¹ by field_simp [hε.ne', hr.ne']]
    abel
  have hsum : ε * ∑ j : Fin d, p j *
      (cellCorrector hA_per hA_cont hEll j).1.val (torusProj (ε⁻¹ • (x₀ + r • y) + z)) =
      (ε / r) * ∑ j : Fin d, (r • p) j *
        (cellCorrector hA_per hA_cont hEll j).1.val
          (torusProj ((ε / r)⁻¹ • y + (ε⁻¹ • x₀ + z))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [harg, PiLp.smul_apply, smul_eq_mul]
    field_simp [hr.ne']
  simp only [Φ, inner_add_right, real_inner_smul_right, real_inner_smul_left]
  linarith [hsum]

end BallRescaling

/-! ### 3. Ball Caccioppoli and Constant-Coefficient Quadratic Approximation -/

section ConstantCoeffApprox

/-- Interior ball Caccioppoli inequality for homogeneous divergence-form weak solutions. -/
theorem ball_caccioppoli {d : ℕ} {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ C_cacc : ℝ, 0 < C_cacc ∧
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin d))}
        {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ},
        TauCeti.PDE.UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin d))) a lam Lam →
        AEStronglyMeasurable a (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →
        ∀ {u : W1p volume Ω 2},
          (∀ v : W1p0 volume Ω 2,
            TauCeti.PDE.energyFormH1 a 0 0 u (v : W1p volume Ω 2) = 0) →
          ∀ {x₀ : EuclideanSpace ℝ (Fin d)} {r R : ℝ},
            r < R → Metric.ball x₀ R ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) →
            ∫ x in Metric.ball x₀ r, ‖W1p.gradient u x‖ ^ 2 ≤
              C_cacc / (R - r) ^ 2 * ∫ x in Metric.ball x₀ R, W1p.value u x ^ 2 := by
  obtain ⟨C, hC_pos, hC⟩ :=
    TauCeti.PDE.exists_setIntegral_ball_norm_gradient_sq_le_of_cutoff (ι := Fin d)
  have hLam_pos : 0 < Lam := hlam.trans_le hLam
  refine ⟨(2 * Lam / lam) ^ 2 * C ^ 2, by positivity, ?_⟩
  intro Ω a hEll ha u hu x₀ r R hrR hball
  have hc := hC u (A := (2 * Lam / lam) ^ 2) (B := 0) (by positivity) le_rfl hrR hball
    fun ψ hψ hcpt hts ↦ by
      obtain ⟨v, -, -, hv⟩ :=
        hEll.exists_setIntegral_sq_mul_norm_gradient_sq_le_energyFormH1 ha u hψ hcpt hts
      rw [hu v, mul_zero, add_zero] at hv
      simpa using hv
  have hcoeff : (2 * Lam / lam) ^ 2 * (C / (R - r)) ^ 2 + 0 =
      (2 * Lam / lam) ^ 2 * C ^ 2 / (R - r) ^ 2 := by
    rw [add_zero, div_pow, div_pow]; ring
  rwa [hcoeff] at hc

private lemma norm_setAverage_ball_sq_le {d : ℕ} {θ : ℝ} (hθ_pos : 0 < θ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin d) → E}
    (hf : MemLp f 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ))) :
    ‖⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ, f x‖ ^ 2 ≤
      ⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ, ‖f x‖ ^ 2 := by
  let μθ := volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ)
  let : IsFiniteMeasure μθ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hvolθ_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hθ_pos).ne' measure_ball_lt_top.ne
  have hnorm : ‖∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ, f x‖ ≤
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ, ‖f x‖ :=
    norm_integral_le_integral_norm _
  have hcs : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ, ‖f x‖) ^ 2 ≤
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ) *
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ, ‖f x‖ ^ 2 := by
    have h1Lp : MemLp (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) 2 μθ := memLp_const 1
    have hinner : ⟪h1Lp.toLp (fun _ ↦ (1 : ℝ)), hf.norm.toLp (fun x ↦ ‖f x‖)⟫_ℝ =
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ, ‖f x‖ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [h1Lp.coeFn_toLp, hf.norm.coeFn_toLp] with x h1 h2
      rw [h1, h2]; simp [RCLike.inner_apply]
    have habs := abs_real_inner_le_norm (h1Lp.toLp (fun _ ↦ (1 : ℝ)))
      (hf.norm.toLp (fun x ↦ ‖f x‖))
    rw [hinner] at habs
    have hsq1 : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ, ‖f x‖) ^ 2 ≤
        ‖h1Lp.toLp (fun _ ↦ (1 : ℝ))‖ ^ 2 * ‖hf.norm.toLp (fun x ↦ ‖f x‖)‖ ^ 2 := by
      rw [← mul_pow]
      exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) habs 2)
    have hn1 : ‖h1Lp.toLp (fun _ ↦ (1 : ℝ))‖ ^ 2 =
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ) := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have heq : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ,
          ⟪h1Lp.toLp (fun _ ↦ (1 : ℝ)) x, h1Lp.toLp (fun _ ↦ (1 : ℝ)) x⟫_ℝ) =
          ∫ _x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ, (1 : ℝ) := by
        refine integral_congr_ae ?_
        filter_upwards [h1Lp.coeFn_toLp] with x hx
        rw [hx]; simp
      rw [heq, integral_const, smul_eq_mul, mul_one, Measure.real_def,
        Measure.restrict_apply_univ, ← Measure.real_def]
    have hn2 : ‖hf.norm.toLp (fun x ↦ ‖f x‖)‖ ^ 2 =
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ, ‖f x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (hf.norm.coeFn_toLp.mono fun x hx ↦ by
        dsimp only; rw [hx, RCLike.inner_apply, conj_trivial, sq])
    rwa [hn1, hn2] at hsq1
  rw [setAverage_eq, setAverage_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvolθ_pos.le),
    mul_pow, smul_eq_mul]
  calc (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ))⁻¹ ^ 2 *
          ‖∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ, f x‖ ^ 2
      ≤ (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ))⁻¹ ^ 2 *
          (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ, ‖f x‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (by positivity)
    _ ≤ (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ))⁻¹ ^ 2 *
          (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ) *
            ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ, ‖f x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ))⁻¹ *
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ, ‖f x‖ ^ 2 := by
        field_simp [hvolθ_pos.ne']

/-- **Constant-Coefficient Quadratic Approximation**: for any uniformly elliptic constant matrix
`A_hom`, there exists `C₁ > 0` (independent of `θ`) such that for every `θ ∈ (0, 1/2]` there exists
`C₀ > 0` such that any `A_hom`-harmonic `v ∈ W^{1,2}(B(0, 3/4))` with
`⨍_{B(0, 3/4)} |v|² ≤ 1` admits `(a, p)` with `|a| + ‖p‖ ≤ C₀` and
`⨍_{B(0, θ)} |v(x) - (a + ⟪p, x⟫)|² ≤ C₁ * θ ^ 4`. -/
theorem constantCoeff_quadratic_approx {d : ℕ} {lam Lam : ℝ}
    {A_hom : Matrix (Fin d) (Fin d) ℝ}
    (hEll : TauCeti.PDE.UniformlyEllipticOn (Set.univ : Set (EuclideanSpace ℝ (Fin d)))
      (fun _ ↦ A_hom) lam Lam) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 / 2 →
        ∃ C₀ : ℝ, 0 < C₀ ∧
          ∀ (v : W1p volume
              (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4), Metric.isOpen_ball⟩) 2),
            (∀ w : W1p0 volume
              (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4), Metric.isOpen_ball⟩) 2,
              TauCeti.PDE.energyFormH1 (fun _ ↦ A_hom) 0 0 v (w : W1p volume _ 2) = 0) →
            (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4), W1p.value v x ^ 2) ≤ 1 →
            ∃ (a : ℝ) (p : EuclideanSpace ℝ (Fin d)),
              |a| + ‖p‖ ≤ C₀ ∧
              ⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ,
                (W1p.value v x - (a + ⟪p, x⟫_ℝ)) ^ 2 ≤ C₁ * θ ^ 4 := by
  have hlam : 0 < lam := hEll.pos
  have hLam : lam ≤ Lam := hEll.le
  have hLam_pos : 0 < Lam := hlam.trans_le hLam
  obtain ⟨C_cacc, hC_cacc_pos, hcacc⟩ := ball_caccioppoli (d := d) hlam hLam
  let B34 : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 (3 / 4), Metric.isOpen_ball⟩
  have hA_low : ∀ ξ : EuclideanSpace ℝ (Fin d), lam * ‖ξ‖ ^ 2 ≤ A_hom.toQuadraticForm' ξ :=
    fun ξ ↦ by
      simpa [Matrix.toQuadraticForm'_apply] using hEll.lower_bound (Set.mem_univ 0) ξ
  have hA_upp : ∀ ξ : EuclideanSpace ℝ (Fin d), A_hom.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2 :=
    fun ξ ↦ by
      have h := hEll.upper_bound (Set.mem_univ 0) ξ ξ
      rw [Matrix.toQuadraticForm'_apply]
      exact (le_abs_self _).trans
        (by simpa [TauCeti.PDE.matrixBilinearForm_apply, sq, mul_assoc] using h)
  let C_dec : ℝ := 2 ^ (3 * d + 10) * ((d : ℝ) + 1) ^ 2 * Real.sqrt (Lam / lam) ^ (d + 2)
  have hC_dec_pos : 0 < C_dec := by positivity
  let C_grad : ℝ := 2 ^ d * Real.sqrt (Lam / lam) ^ d * 2 ^ d * (16 * C_cacc) * (3 / 4 : ℝ) ^ d
  have hC_grad_pos : 0 < C_grad := by positivity
  let C₁ : ℝ := (2 ^ (d + 1) : ℝ) ^ 2 * C_dec * 2 ^ (d + 2) * (16 * C_cacc) * (3 / 4 : ℝ) ^ d
  refine ⟨C₁, by positivity, ?_⟩
  intro θ hθ_pos hθ_le
  let C_a : ℝ := (3 / (4 * θ)) ^ ((d : ℝ) / 2) + Real.sqrt C_grad
  refine ⟨C_a + Real.sqrt C_grad + 1, by positivity, ?_⟩
  intro v hv havg34
  have hvol1_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hvol_ball : ∀ {r : ℝ}, 0 < r →
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) =
        r ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := fun {r} hr ↦ by
    simpa [finrank_euclideanSpace_fin] using
      Measure.addHaar_real_ball_of_pos (volume : Measure (EuclideanSpace ℝ (Fin d))) 0 hr
  have hEll34 : TauCeti.PDE.UniformlyEllipticOn (B34 : Set (EuclideanSpace ℝ (Fin d)))
      (fun _ ↦ A_hom) lam Lam :=
    TauCeti.PDE.UniformlyEllipticOn.of_bounds hEll.pos hEll.le
      (fun _ _ ξ ↦ hEll.lower_bound (Set.mem_univ 0) ξ)
      (fun _ _ η ξ ↦ hEll.upper_bound (Set.mem_univ 0) η ξ)
  have hgrad12 : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
      ‖W1p.gradient v x‖ ^ 2 ≤
      16 * C_cacc * (3 / 4 : ℝ) ^ d *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    have hc := hcacc hEll34 aestronglyMeasurable_const hv (x₀ := 0) (r := 1 / 2) (R := 3 / 4)
      (by norm_num) subset_rfl
    have hint34 : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4),
        W1p.value v x ^ 2 ≤
        (3 / 4 : ℝ) ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      have hvr := hvol_ball (r := 3 / 4) (by norm_num)
      rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ (by rw [hvr]; positivity), mul_one,
        hvr] at havg34
      exact havg34
    calc ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), ‖W1p.gradient v x‖ ^ 2
        ≤ C_cacc / (3 / 4 - 1 / 2) ^ 2 *
            ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4), W1p.value v x ^ 2 := hc
      _ = 16 * C_cacc *
            ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4), W1p.value v x ^ 2 := by
          ring
      _ ≤ 16 * C_cacc * ((3 / 4 : ℝ) ^ d *
            volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) :=
          mul_le_mul_of_nonneg_left hint34 (by positivity)
      _ = 16 * C_cacc * (3 / 4 : ℝ) ^ d *
            volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by ring
  set p : EuclideanSpace ℝ (Fin d) :=
    ⨍ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ, W1p.gradient v y
  have hB34_bdd : Bornology.IsBounded (B34 : Set (EuclideanSpace ℝ (Fin d))) :=
    Metric.isBounded_ball
  let : IsFiniteMeasure (volume.restrict (B34 : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.mpr hB34_bdd.measure_lt_top.ne
  set linP : W1p volume B34 2 := Classical.choose
    (W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (Omega := B34) (p := 2)
      hB34_bdd (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) p))
  have hlinP_val : (W1p.value linP : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (B34 : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ⟪p, x⟫_ℝ :=
    (Classical.choose_spec
      (W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (Omega := B34) (p := 2)
        hB34_bdd (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) p))).1
  have hlinP_grad : (W1p.gradient linP : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict (B34 : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ p := by
    have h := (Classical.choose_spec
      (W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (Omega := B34) (p := 2)
        hB34_bdd (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) p))).2
    filter_upwards [h] with x hx
    dsimp only [linP]
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hx
  set w : W1p volume B34 2 := v - linP
  set a : ℝ := ⨍ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ, W1p.value w y
  have hθ34 : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ ⊆
      (B34 : Set (EuclideanSpace ℝ (Fin d))) :=
    Metric.ball_subset_ball (by linarith)
  have h12_34 : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) ⊆
      (B34 : Set (EuclideanSpace ℝ (Fin d))) :=
    Metric.ball_subset_ball (by norm_num)
  have hvolθ_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ) := by
    rw [hvol_ball hθ_pos]; positivity
  have hp_bound : ‖p‖ ≤ Real.sqrt C_grad := by
    have hgrad_dec :=
      TauCeti.PDE.setIntegral_ball_norm_gradient_sq_le_of_forall_energyFormH1_eq_zero
        hlam hA_low hA_upp hv h12_34 hθ_pos.le hθ_le
    simp only [Fintype.card_fin] at hgrad_dec
    have hdiv_pow : (θ / (1 / 2 : ℝ)) ^ d = 2 ^ d * θ ^ d := by
      rw [div_div_eq_mul_div, div_one, mul_comm, mul_pow]
    have hgrad_θ : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ, ‖W1p.gradient v x‖ ^ 2 ≤
        C_grad * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ) := by
      calc ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ, ‖W1p.gradient v x‖ ^ 2
          ≤ 2 ^ d * Real.sqrt (Lam / lam) ^ d * (θ / (1 / 2 : ℝ)) ^ d *
              ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
                ‖W1p.gradient v x‖ ^ 2 := hgrad_dec
        _ ≤ 2 ^ d * Real.sqrt (Lam / lam) ^ d * (2 ^ d * θ ^ d) *
              (16 * C_cacc * (3 / 4 : ℝ) ^ d *
                volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
            rw [hdiv_pow]
            exact mul_le_mul_of_nonneg_left hgrad12 (by positivity)
        _ = C_grad * (θ ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
            dsimp only [C_grad]; ring
        _ = C_grad * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ) := by
            rw [hvol_ball hθ_pos]
    have hp_sq : ‖p‖ ^ 2 ≤ C_grad := by
      have h1 := norm_setAverage_ball_sq_le hθ_pos ((Lp.memLp (W1p.gradient v)).mono_measure
        (Measure.restrict_mono hθ34 le_rfl))
      have h2 : ⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ, ‖W1p.gradient v x‖ ^ 2 ≤
          C_grad := by
        rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hvolθ_pos, mul_comm]
        exact hgrad_θ
      exact h1.trans h2
    exact le_of_sq_le_sq (hp_sq.trans_eq (Real.sq_sqrt hC_grad_pos.le).symm) (Real.sqrt_nonneg _)
  have hw_val_sub : (W1p.value w : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (B34 : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ W1p.value v x - W1p.value linP x := by
    dsimp only [w]
    rw [W1p.value_sub]
    exact Lp.coeFn_sub (W1p.value v) (W1p.value linP)
  have hw_val_ae : (W1p.value w : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ)]
      fun x ↦ W1p.value v x - ⟪p, x⟫_ℝ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hθ34 hw_val_sub,
      ae_restrict_of_ae_restrict_of_subset hθ34 hlinP_val] with x h1 h2
    rw [h1, h2]
  have ha_bound : |a| ≤ C_a := by
    have hv_memθ : MemLp (W1p.value v) 2
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ)) :=
      (Lp.memLp (W1p.value v)).mono_measure (Measure.restrict_mono hθ34 le_rfl)
    let : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    have hlin_memθ : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪p, x⟫_ℝ) 2
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ)) :=
      memLp_of_continuous_compact (continuous_const.inner continuous_id)
        Metric.isBounded_ball.isCompact_closure
        ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun _ hx ↦ subset_closure hx)
    have ha_eq : a = (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ, W1p.value v x) -
        (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ, ⟪p, x⟫_ℝ) := by
      dsimp only [a]
      rw [average_congr hw_val_ae, setAverage_eq, setAverage_eq, setAverage_eq,
        integral_sub (hv_memθ.integrable one_le_two) (hlin_memθ.integrable one_le_two), smul_sub]
    have havg_v : |⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ, W1p.value v x| ≤
        (3 / (4 * θ)) ^ ((d : ℝ) / 2) := by
      have h1 := norm_setAverage_ball_sq_le hθ_pos hv_memθ
      simp only [Real.norm_eq_abs, sq_abs] at h1
      have hsub34 : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ ⊆
          Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4) :=
        Metric.ball_subset_ball (by linarith)
      have hint_mono : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ, W1p.value v x ^ 2 ≤
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4), W1p.value v x ^ 2 :=
        setIntegral_mono_set ((Lp.memLp (W1p.value v)).integrable_sq)
          (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hsub34, measure_empty]))
      have havg_sq : ⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ, W1p.value v x ^ 2 ≤
          (3 / (4 * θ)) ^ d := by
        rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hvolθ_pos]
        rw [setAverage_eq, smul_eq_mul,
          inv_mul_le_iff₀ (by rw [hvol_ball (by norm_num)]; positivity),
          mul_one] at havg34
        calc ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ, W1p.value v x ^ 2
            ≤ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4), W1p.value v x ^ 2 :=
              hint_mono
          _ ≤ volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4)) := havg34
          _ = (3 / 4 : ℝ) ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
              hvol_ball (by norm_num)
          _ = (3 / (4 * θ)) ^ d * (θ ^ d *
                volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
              rw [← mul_assoc, ← mul_pow]
              congr 2; field_simp [hθ_pos.ne']
          _ = (3 / (4 * θ)) ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ) := by
              rw [hvol_ball hθ_pos]
          _ = volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ) * (3 / (4 * θ)) ^ d :=
              mul_comm _ _
      have hrhs : ((3 / (4 * θ)) ^ ((d : ℝ) / 2)) ^ 2 = (3 / (4 * θ)) ^ d := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      exact le_of_sq_le_sq (((sq_abs _).trans_le (h1.trans havg_sq)).trans_eq hrhs.symm)
        (by positivity)
    have havg_lin : |⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ, ⟪p, x⟫_ℝ| ≤
        Real.sqrt C_grad := by
      have hnorm_lin : ‖⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ, ⟪p, x⟫_ℝ‖ ≤
          ⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ, ‖p‖ := by
        rw [setAverage_eq, setAverage_eq, smul_eq_mul, norm_mul,
          Real.norm_of_nonneg (inv_nonneg.mpr hvolθ_pos.le), smul_eq_mul]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hvolθ_pos.le)
        refine (norm_integral_le_integral_norm _).trans
          (setIntegral_mono_on (hlin_memθ.integrable one_le_two).norm
            (integrableOn_const (hs := measure_ball_lt_top.ne))
            Metric.isOpen_ball.measurableSet fun x hx ↦ ?_)
        rw [Real.norm_eq_abs]
        have hx1 : ‖x‖ ≤ 1 := by
          rw [Metric.mem_ball, dist_zero_right] at hx; linarith
        exact (abs_real_inner_le_norm p x).trans (mul_le_of_le_one_right (norm_nonneg p) hx1)
      have havg_const : (⨍ _x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ, ‖p‖) = ‖p‖ := by
        rw [setAverage_eq, integral_const, smul_eq_mul, smul_eq_mul]
        simp_rw [Measure.real_def]
        rw [Measure.restrict_apply_univ, ← Measure.real_def]
        exact inv_mul_cancel_left₀ hvolθ_pos.ne' ‖p‖
      rw [Real.norm_eq_abs, havg_const] at hnorm_lin
      exact hnorm_lin.trans hp_bound
    rw [ha_eq]
    calc |(⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ, W1p.value v x) -
            (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ, ⟪p, x⟫_ℝ)|
        ≤ |⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ, W1p.value v x| +
            |⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ, ⟪p, x⟫_ℝ| := abs_sub _ _
      _ ≤ (3 / (4 * θ)) ^ ((d : ℝ) / 2) + Real.sqrt C_grad := add_le_add havg_v havg_lin
  refine ⟨a, p, by linarith, ?_⟩
  have hw_grad_sub : (W1p.gradient w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict (B34 : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ W1p.gradient v x - W1p.gradient linP x := by
    dsimp only [w]
    rw [W1p.gradient_sub]
    exact Lp.coeFn_sub (W1p.gradient v) (W1p.gradient linP)
  have hw_grad_ae : (W1p.gradient w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ)]
      fun x ↦ W1p.gradient v x - p := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hθ34 hw_grad_sub,
      ae_restrict_of_ae_restrict_of_subset hθ34 hlinP_grad] with x h1 h2
    rw [h1, h2]
  have hPW := W1p.setIntegral_value_sub_setAverage_sq_le_of_ball_subset hθ34 w
  rw [finrank_euclideanSpace_fin] at hPW
  have hosc :=
    TauCeti.PDE.setIntegral_ball_norm_gradient_sub_setAverage_sq_le_of_forall_energyFormH1_eq_zero
      hlam hA_low hA_upp hv h12_34 0 hθ_pos.le hθ_le
  simp only [Fintype.card_fin, sub_zero] at hosc
  have hlhs_eq : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ,
      (W1p.value v x - (a + ⟪p, x⟫_ℝ)) ^ 2 =
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ, (W1p.value w x - a) ^ 2 :=
    integral_congr_ae (hw_val_ae.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx]; ring)
  have hrhs_eq : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ, ‖W1p.gradient w x‖ ^ 2 =
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ, ‖W1p.gradient v x - p‖ ^ 2 :=
    integral_congr_ae (hw_grad_ae.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
  rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hvolθ_pos, hlhs_eq]
  have hdiv_pow2 : (θ / (1 / 2 : ℝ)) ^ (d + 2) = 2 ^ (d + 2) * θ ^ (d + 2) := by
    rw [div_div_eq_mul_div, div_one, mul_comm, mul_pow]
  calc ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ, (W1p.value w x - a) ^ 2
      ≤ (2 ^ (d + 1) * θ) ^ 2 *
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ, ‖W1p.gradient w x‖ ^ 2 := hPW
    _ = (2 ^ (d + 1) * θ) ^ 2 *
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ, ‖W1p.gradient v x - p‖ ^ 2 := by
        rw [hrhs_eq]
    _ ≤ (2 ^ (d + 1) * θ) ^ 2 *
          (C_dec * (θ / (1 / 2 : ℝ)) ^ (d + 2) *
            ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
              ‖W1p.gradient v x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hosc (by positivity)
    _ ≤ (2 ^ (d + 1) * θ) ^ 2 *
          (C_dec * (2 ^ (d + 2) * θ ^ (d + 2)) *
            (16 * C_cacc * (3 / 4 : ℝ) ^ d *
              volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))) := by
        rw [hdiv_pow2]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hgrad12 (by positivity)) (by positivity)
    _ = (θ ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) * (C₁ * θ ^ 4) := by
        dsimp only [C₁]; rw [pow_add]; ring
    _ = volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ) * (C₁ * θ ^ 4) := by
        rw [hvol_ball hθ_pos]

end ConstantCoeffApprox

end PaperLib.AvellanedaLin
