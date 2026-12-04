module

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Geometry.Lie.Exponential.Basic
public import TauCeti.Geometry.Manifold.PullbackGroupoid

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Geometry.Lie.Subgroup.Commutative

/-!
# Positive Real Numbers and Entrywise Positive Square Matrices

This module develops the strictly positive real numbers `PaperLib.PosReal` and the Hadamard
commutative Lie group `PaperLib.Matrix.PosMatrix ι` of entrywise strictly positive `ι × ι` real
matrices, equipped with their log-Euclidean / log-Frobenius metric geometry, real-analytic
manifold and Lie group structures, abelian Lie algebra identifications, and exponential maps.

## Main declarations

* `PaperLib.PosReal`: strictly positive real numbers `{x : ℝ | 0 < x}`, equipped with `CommGroup`,
  real powers `rpow`, square root `sqrt`, subspace `TopologicalSpace` and `MeasurableSpace`,
  `BorelSpace`, `PolishSpace`, the global chart `PaperLib.PosReal.logHomeomorph : PosReal ≃ₜ ℝ`,
  the translation-invariant logarithmic metric `dist x y = |Real.log x - Real.log y|` via
  `MetricSpace.replaceTopology`, `ProperSpace`, `CompleteSpace`, `ChartedSpace`,
  `IsManifold 𝓘(ℝ, ℝ) ω PosReal`, `LieGroup 𝓘(ℝ, ℝ) ω PosReal`, and real-analyticity of
  `PosReal.val`, `rpow`, and `sqrt`.
* `PaperLib.Matrix.PosMatrix`: entrywise strictly positive `ι × ι` real matrices equipped with the
  Hadamard `CommGroup` structure (`Matrix.hadamard`), entrywise `rpow`, `sqrt`, `transpose`,
  `submatrix`, ordinary matrix multiplication `PaperLib.Matrix.PosMatrix.matrixMul`, and subspace
  topology and Borel measurability.
* `PaperLib.Matrix.PosMatrix.entrywiseLog`, `PaperLib.Matrix.PosMatrix.entrywiseExp`,
  `PaperLib.Matrix.PosMatrix.entrywiseLogHomeomorph`: the global coordinate chart and group
  isomorphism between `(PaperLib.Matrix.PosMatrix ι, ⊙)` and `(Matrix ι ι ℝ, +)`.
* `PaperLib.Matrix.PosMatrix.logDist`, `PaperLib.Matrix.PosMatrix.instMetricSpace`,
  `PaperLib.Matrix.PosMatrix.instProperSpace`, `PaperLib.Matrix.PosMatrix.instPolishSpace`,
  `PaperLib.Matrix.PosMatrix.instBorelSpace`: the bi-invariant log-Frobenius metric space on
  `PaperLib.Matrix.PosMatrix ι` (`dist_one_right`, `dist_mul_left`).
* `PaperLib.Matrix.PosMatrix.instChartedSpace`, `PaperLib.Matrix.PosMatrix.instIsManifold`,
  `PaperLib.Matrix.PosMatrix.instLieGroup`: the real-analytic manifold and commutative Lie group
  structures modeled on `Matrix ι ι ℝ` with the Frobenius norm (`Matrix.Norms.Frobenius`),
  together with `ContMDiff` analyticity of `PosMatrix.val`, `entrywiseLog`, `entrywiseExp`,
  `rpow`, `sqrt`, `transpose`, `submatrix`, and `matrixMul`.
* `PaperLib.Matrix.PosMatrix.groupLieAlgebraEquivMatrix`, `PaperLib.Matrix.PosMatrix.lie_eq_zero`,
  `PaperLib.Matrix.PosMatrix.groupLieAlgebraLieEquivAddGroupLieAlgebra`,
  `PaperLib.Matrix.PosMatrix.hasDerivAt_entrywiseExp_smul`,
  `PaperLib.Matrix.PosMatrix.mfderiv_entrywiseExp_zero`,
  `PaperLib.Matrix.PosMatrix.mulInvariantExp_eq_entrywiseExp`,
  `PaperLib.Matrix.PosMatrix.lieExp_eq_entrywiseExp`: identification of the Lie algebra with the
  abelian zero-bracket Lie algebra on `Matrix ι ι ℝ`, differential of `entrywiseExp` at `0`, and
  agreement of `TauCeti`'s `mulInvariantExp` and `lieExp` with `entrywiseExp`.
* Concrete `Fin 2` witnesses (`PaperLib.Matrix.PosMatrix.nontrivial_finTwo`,
  `PaperLib.Matrix.PosMatrix.witnessTwo_hadamard_eq`,
  `PaperLib.Matrix.PosMatrix.witnessTwo_matrixMul_ne_comm`,
  `PaperLib.Matrix.PosMatrix.dist_witnessTwo_eq_five`).

## Source correspondence

Reusable infrastructure for the positive Hadamard Lie group and log-Frobenius Riemannian geometry.
Because Mathlib registers the Frobenius norm (`Matrix.Norms.Frobenius`) and its underlying topology
as scoped instances, consumers working with `Matrix ι ι ℝ` itself as a manifold should enable
`open scoped Matrix.Norms.Frobenius PaperLib.Matrix.PosMatrix` (or
`attribute [local instance] PaperLib.Matrix.PosMatrix.frobeniusTopologicalSpace`).
-/

public section

noncomputable section

open scoped Manifold ContDiff Matrix

namespace PaperLib

/-! ### 1. Strictly positive reals (`PosReal`) -/

/-- The type of strictly positive real numbers, bundled as a real value with a positivity proof. -/
@[ext]
structure PosReal : Type where
  /-- The underlying real number. -/
  val : ℝ
  /-- Strict positivity of the underlying real number. -/
  pos : 0 < val

namespace PosReal

section Algebraic

/-- Coercion from `PosReal` to `ℝ`. -/
instance instCoeOut : CoeOut PosReal ℝ := ⟨PosReal.val⟩

@[simp]
theorem coe_mk (x : ℝ) (hx : 0 < x) : ((⟨x, hx⟩ : PosReal) : ℝ) = x := rfl

@[simp]
theorem mk_coe (x : PosReal) : (⟨(x : ℝ), x.pos⟩ : PosReal) = x := rfl

/-- Positivity of the coerced real value of a `PosReal`. -/
theorem coe_pos (x : PosReal) : 0 < (x : ℝ) := x.pos

/-- The underlying real value of a `PosReal` is nonzero. -/
theorem ne_zero (x : PosReal) : (x : ℝ) ≠ 0 := x.pos.ne'

/-- Coercion `PosReal → ℝ` is injective. -/
theorem coe_injective : Function.Injective (PosReal.val : PosReal → ℝ) :=
  fun _ _ h ↦ PosReal.ext h

@[simp]
theorem coe_inj {a b : PosReal} : (a : ℝ) = (b : ℝ) ↔ a = b :=
  coe_injective.eq_iff

/-- Multiplication on `PosReal` inherited from `ℝ`. -/
instance instMul : Mul PosReal := ⟨fun a b ↦ ⟨a.val * b.val, mul_pos a.pos b.pos⟩⟩

/-- Multiplicative identity `1 : PosReal`. -/
instance instOne : One PosReal := ⟨⟨1, one_pos⟩⟩

/-- Multiplicative inverse on `PosReal`. -/
instance instInv : Inv PosReal := ⟨fun a ↦ ⟨a.val⁻¹, inv_pos.mpr a.pos⟩⟩

/-- Division on `PosReal`. -/
instance instDiv : Div PosReal := ⟨fun a b ↦ ⟨a.val / b.val, div_pos a.pos b.pos⟩⟩

/-- Natural-number powers on `PosReal`. -/
instance instPowNat : Pow PosReal ℕ := ⟨fun a n ↦ ⟨a.val ^ n, pow_pos a.pos n⟩⟩

/-- Integer powers on `PosReal`. -/
instance instPowInt : Pow PosReal ℤ := ⟨fun a n ↦ ⟨a.val ^ n, zpow_pos a.pos n⟩⟩

@[simp, grind =]
theorem coe_one : ((1 : PosReal) : ℝ) = 1 := rfl

@[simp, grind =]
theorem coe_mul (a b : PosReal) : ((a * b : PosReal) : ℝ) = a * b := rfl

@[simp, grind =]
theorem coe_inv (a : PosReal) : ((a⁻¹ : PosReal) : ℝ) = (a : ℝ)⁻¹ := rfl

@[simp, grind =]
theorem coe_div (a b : PosReal) : ((a / b : PosReal) : ℝ) = a / b := rfl

@[simp, grind =]
theorem coe_pow (a : PosReal) (n : ℕ) : ((a ^ n : PosReal) : ℝ) = (a : ℝ) ^ n := rfl

@[simp, grind =]
theorem coe_zpow (a : PosReal) (n : ℤ) : ((a ^ n : PosReal) : ℝ) = (a : ℝ) ^ n := rfl

/-- `PosReal` forms a commutative group under real multiplication. -/
instance instCommGroup : CommGroup PosReal where
  mul_assoc a b c := by ext; simp [mul_assoc]
  one_mul a := by ext; simp
  mul_one a := by ext; simp
  inv_mul_cancel a := by ext; simp [inv_mul_cancel₀ a.ne_zero]
  mul_comm a b := by ext; simp [mul_comm]
  div_eq_mul_inv a b := by ext; simp [div_eq_mul_inv]
  npow n a := a ^ n
  npow_zero a := by ext; simp
  npow_succ n a := by ext; simp [pow_succ]
  zpow n a := a ^ n
  zpow_zero' a := by ext; simp
  zpow_succ' n a := by ext; simp [zpow_add_one₀ a.ne_zero]
  zpow_neg' n a := by ext; simp [zpow_negSucc]; norm_cast

/-- `PosReal` is nontrivial, witnessed by `1 ≠ 2`. -/
instance instNontrivial : Nontrivial PosReal :=
  ⟨⟨1, ⟨2, zero_lt_two⟩, by simp [PosReal.ext_iff]⟩⟩

/-- Real power `a ^ t` of `a : PosReal` by `t : ℝ`. -/
def rpow (a : PosReal) (t : ℝ) : PosReal :=
  ⟨(a : ℝ) ^ t, Real.rpow_pos_of_pos a.pos t⟩

/-- Real power instance `a ^ t` on `PosReal`. -/
instance instPowReal : Pow PosReal ℝ := ⟨rpow⟩

/-- Definitional unfolding of `(a : PosReal) ^ (t : ℝ)`. -/
theorem rpow_def (a : PosReal) (t : ℝ) :
    a ^ t = ⟨(a : ℝ) ^ t, Real.rpow_pos_of_pos a.pos t⟩ := (rfl)

@[simp, grind =]
theorem coe_rpow (a : PosReal) (t : ℝ) : ((a ^ t : PosReal) : ℝ) = (a : ℝ) ^ t := (rfl)

@[simp] theorem rpow_zero (a : PosReal) : a ^ (0 : ℝ) = 1 := by ext; simp
@[simp] theorem rpow_one (a : PosReal) : a ^ (1 : ℝ) = a := by ext; simp
/-- Addition law for real powers on `PosReal`: `a ^ (s + t) = a ^ s * a ^ t`. -/
theorem rpow_add (a : PosReal) (s t : ℝ) : a ^ (s + t) = a ^ s * a ^ t := by
  ext; simp [Real.rpow_add a.pos]
/-- Multiplicative law for iterated real powers on `PosReal`: `(a ^ s) ^ t = a ^ (s * t)`. -/
theorem rpow_mul (a : PosReal) (s t : ℝ) : (a ^ s) ^ t = a ^ (s * t) := by
  ext; simp [Real.rpow_mul a.pos.le]
/-- Distributivity of real power over multiplication on `PosReal`: `(a * b) ^ t = a ^ t * b ^ t`. -/
theorem mul_rpow (a b : PosReal) (t : ℝ) : (a * b) ^ t = a ^ t * b ^ t := by
  ext; simp [Real.mul_rpow a.pos.le b.pos.le]
/-- Real power of inverse on `PosReal`: `(a⁻¹) ^ t = (a ^ t)⁻¹`. -/
theorem inv_rpow (a : PosReal) (t : ℝ) : (a⁻¹) ^ t = (a ^ t)⁻¹ := by
  ext; simp [Real.inv_rpow a.pos.le]
/-- Negated real exponent on `PosReal`: `a ^ (-t) = (a ^ t)⁻¹`. -/
theorem rpow_neg (a : PosReal) (t : ℝ) : a ^ (-t) = (a ^ t)⁻¹ := by
  ext; simp [Real.rpow_neg a.pos.le]
/-- Positive square root on `PosReal`. -/
def sqrt (a : PosReal) : PosReal := ⟨Real.sqrt a, Real.sqrt_pos.mpr a.pos⟩
/-- Definitional unfolding of `PosReal.sqrt`. -/
theorem sqrt_def (a : PosReal) : sqrt a = ⟨Real.sqrt a, Real.sqrt_pos.mpr a.pos⟩ := (rfl)
@[simp, grind =] theorem coe_sqrt (a : PosReal) : (sqrt a : ℝ) = Real.sqrt a := (rfl)
/-- The square root on `PosReal` equals the `1 / 2` power. -/
theorem sqrt_eq_rpow_half (a : PosReal) : sqrt a = a ^ (1 / 2 : ℝ) := by
  ext; simp [Real.sqrt_eq_rpow]
@[simp] theorem sqrt_sq (a : PosReal) : sqrt (a ^ (2 : ℕ)) = a := by
  ext; simp [Real.sqrt_sq a.pos.le]
@[simp] theorem sq_sqrt (a : PosReal) : sqrt a ^ (2 : ℕ) = a := by
  ext; simp [Real.sq_sqrt a.pos.le]
/-- Multiplicativity of square root on `PosReal`. -/
theorem sqrt_mul (a b : PosReal) : sqrt (a * b) = sqrt a * sqrt b := by
  ext; simp [Real.sqrt_mul a.pos.le]

end Algebraic

section TopologicalAndMetric

/-- Subspace topology on `PosReal` induced from `PosReal.val : PosReal → ℝ`. -/
instance instTopologicalSpace : TopologicalSpace PosReal :=
  TopologicalSpace.induced PosReal.val inferInstance

/-- `PosReal.val : PosReal → ℝ` is a topological embedding. -/
theorem isEmbedding_coe : Topology.IsEmbedding (PosReal.val : PosReal → ℝ) :=
  ⟨⟨rfl⟩, coe_injective⟩

/-- Coercion `PosReal.val : PosReal → ℝ` is continuous. -/
@[fun_prop]
theorem continuous_coe : Continuous (PosReal.val : PosReal → ℝ) :=
  isEmbedding_coe.continuous

instance instSecondCountableTopology : SecondCountableTopology PosReal :=
  isEmbedding_coe.isInducing.secondCountableTopology

instance instT2Space : T2Space PosReal :=
  isEmbedding_coe.t2Space

/-- Borel-compatible measurable space structure on `PosReal` pulled back from `ℝ`. -/
instance instMeasurableSpace : MeasurableSpace PosReal :=
  MeasurableSpace.comap PosReal.val inferInstance

instance instBorelSpace : BorelSpace PosReal :=
  ⟨by rw [borel_comap, ← BorelSpace.measurable_eq]; rfl⟩

/-- The global logarithmic homeomorphism `PosReal ≃ₜ ℝ` given by `Real.log` and `Real.exp`. -/
def logHomeomorph : PosReal ≃ₜ ℝ where
  toFun x := Real.log x
  invFun y := ⟨Real.exp y, Real.exp_pos y⟩
  left_inv x := PosReal.ext (Real.exp_log x.pos)
  right_inv y := Real.log_exp y
  continuous_toFun := Real.continuousOn_log.comp_continuous continuous_coe fun x ↦ x.ne_zero
  continuous_invFun := continuous_induced_rng.mpr Real.continuous_exp

@[simp, grind =]
theorem logHomeomorph_apply (x : PosReal) : logHomeomorph x = Real.log x := (rfl)

@[simp, grind =]
theorem coe_logHomeomorph_symm (y : ℝ) : (logHomeomorph.symm y : ℝ) = Real.exp y := (rfl)

/-- Unapplied evaluation of `PosReal.logHomeomorph.symm`. -/
theorem logHomeomorph_symm_apply (y : ℝ) :
    logHomeomorph.symm y = ⟨Real.exp y, Real.exp_pos y⟩ := (rfl)

/-- `PosReal.logHomeomorph` sends `1` to `0`. -/
theorem logHomeomorph_one : logHomeomorph 1 = 0 := by simp

/-- `PosReal.logHomeomorph` sends products to sums. -/
theorem logHomeomorph_mul (a b : PosReal) :
    logHomeomorph (a * b) = logHomeomorph a + logHomeomorph b := by
  simp [Real.log_mul a.ne_zero b.ne_zero]

/-- `PosReal.logHomeomorph` sends inverses to negations. -/
theorem logHomeomorph_inv (a : PosReal) : logHomeomorph a⁻¹ = -logHomeomorph a := by simp

/-- `PosReal.logHomeomorph` sends quotients to differences. -/
theorem logHomeomorph_div (a b : PosReal) :
    logHomeomorph (a / b) = logHomeomorph a - logHomeomorph b := by
  simp [Real.log_div a.ne_zero b.ne_zero]

/-- `PosReal.logHomeomorph` turns real powers into scalar multiplication. -/
theorem logHomeomorph_rpow (a : PosReal) (t : ℝ) :
    logHomeomorph (a ^ t) = t * logHomeomorph a := by
  simp [Real.log_rpow a.pos]

instance instPolishSpace : PolishSpace PosReal :=
  logHomeomorph.isClosedEmbedding.polishSpace

/-- The logarithmic metric on `PosReal`, `dist x y = |Real.log x - Real.log y|`, whose metric
topology equals the induced topology from `ℝ` definitionally. -/
instance instMetricSpace : MetricSpace PosReal :=
  let mAux : MetricSpace PosReal :=
    MetricSpace.induced logHomeomorph logHomeomorph.injective inferInstance
  mAux.replaceTopology logHomeomorph.isInducing.eq_induced

/-- Definitional formula for the logarithmic distance on `PosReal`. -/
theorem dist_def (x y : PosReal) : dist x y = |Real.log x - Real.log y| := (rfl)

/-- Distance to the identity `1 : PosReal` equals `|Real.log x|`. -/
theorem dist_one_right (x : PosReal) : dist x 1 = |Real.log x| := by
  simp [dist_def]

/-- Left multiplication is an isometry of `PosReal` for the logarithmic metric. -/
theorem dist_mul_left (c x y : PosReal) : dist (c * x) (c * y) = dist x y := by
  simp only [dist_def, coe_mul, Real.log_mul c.ne_zero x.ne_zero,
    Real.log_mul c.ne_zero y.ne_zero]
  ring_nf

/-- Closed balls in `PosReal` are compact under the logarithmic metric. -/
instance instProperSpace : ProperSpace PosReal where
  isCompact_closedBall x r := by
    have heq : Metric.closedBall x r = logHomeomorph ⁻¹' Metric.closedBall (Real.log x) r := by
      ext y
      simp only [Metric.mem_closedBall, Set.mem_preimage, logHomeomorph_apply, Real.dist_eq]
      rfl
    rw [heq]
    exact logHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)

/-- `PosReal` is complete for the logarithmic metric. -/
instance instCompleteSpace : CompleteSpace PosReal := inferInstance

end TopologicalAndMetric

section ManifoldAndLieGroup

/-- Global charted-space structure on `PosReal` pulled back along `logHomeomorph`. -/
@[instance_reducible]
instance instChartedSpace : ChartedSpace ℝ PosReal :=
  logHomeomorph.pullbackChartedSpace

/-- `PosReal` is a real-analytic (`C^ω`) 1-dimensional manifold. -/
instance instIsManifold : IsManifold 𝓘(ℝ, ℝ) ω PosReal :=
  logHomeomorph.pullback_isManifold 𝓘(ℝ, ℝ) ω

private def logDiffeomorph : PosReal ≃ₘ^ω⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ :=
  logHomeomorph.pullbackDiffeomorph 𝓘(ℝ, ℝ) ω

private lemma logDiffeomorph_coe (x : PosReal) : logDiffeomorph x = Real.log x := by
  change (logHomeomorph.pullbackDiffeomorph 𝓘(ℝ, ℝ) ω) x = Real.log x
  rw [Homeomorph.coe_pullbackDiffeomorph]
  rfl

private lemma logDiffeomorph_symm_coe (y : ℝ) : logDiffeomorph.symm y = logHomeomorph.symm y := by
  change (logHomeomorph.pullbackDiffeomorph 𝓘(ℝ, ℝ) ω).symm y = logHomeomorph.symm y
  rw [Homeomorph.coe_pullbackDiffeomorph_symm]

/-- `PosReal` is a real-analytic (`C^ω`) Lie group under multiplication. -/
instance instLieGroup : LieGroup 𝓘(ℝ, ℝ) ω PosReal where
  contMDiff_mul := by
    have h : (fun p : PosReal × PosReal ↦ p.1 * p.2) =
        fun p ↦ logDiffeomorph.symm (logDiffeomorph p.1 + logDiffeomorph p.2) := by
      ext ⟨a, b⟩
      simp [logDiffeomorph_coe, logDiffeomorph_symm_coe, Real.exp_add, Real.exp_log a.pos,
        Real.exp_log b.pos]
    rw [h]
    exact logDiffeomorph.symm.contMDiff.comp
      ((logDiffeomorph.contMDiff.comp contMDiff_fst).add
        (logDiffeomorph.contMDiff.comp contMDiff_snd))
  contMDiff_inv := by
    have h : (fun x : PosReal ↦ x⁻¹) = fun x ↦ logDiffeomorph.symm (-logDiffeomorph x) := by
      ext x
      simp [logDiffeomorph_coe, logDiffeomorph_symm_coe, Real.exp_neg, Real.exp_log x.pos]
    rw [h]
    exact logDiffeomorph.symm.contMDiff.comp logDiffeomorph.contMDiff.neg

/-- The chart map `PosReal.logHomeomorph` is real-analytic. -/
theorem contMDiff_logHomeomorph : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ω logHomeomorph := by
  have h : (logHomeomorph : PosReal → ℝ) = logDiffeomorph :=
    (funext logDiffeomorph_coe).symm
  rw [h]
  exact logDiffeomorph.contMDiff

/-- The inverse chart map `PosReal.logHomeomorph.symm` is real-analytic. -/
theorem contMDiff_logHomeomorph_symm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ω logHomeomorph.symm := by
  have h : (logHomeomorph.symm : ℝ → PosReal) = logDiffeomorph.symm :=
    (funext logDiffeomorph_symm_coe).symm
  rw [h]
  exact logDiffeomorph.symm.contMDiff

/-- The inclusion `PosReal.val : PosReal → ℝ` is real-analytic (`C^ω`). -/
theorem contMDiff_val : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ω PosReal.val := by
  have h : (PosReal.val : PosReal → ℝ) = Real.exp ∘ logHomeomorph := by
    ext x
    simp [Real.exp_log x.pos]
  rw [h]
  exact Real.contDiff_exp.contMDiff.comp contMDiff_logHomeomorph

/-- Joint real-analyticity of real powers `(a, t) ↦ a ^ t` on `PosReal × ℝ`. -/
theorem contMDiff_rpow :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ω (fun p : PosReal × ℝ ↦ p.1 ^ p.2) := by
  have h : (fun p : PosReal × ℝ ↦ p.1 ^ p.2) =
      fun p ↦ logDiffeomorph.symm (p.2 * logDiffeomorph p.1) := by
    ext ⟨a, t⟩
    simp [logDiffeomorph_coe, logDiffeomorph_symm_coe, Real.rpow_def_of_pos a.pos, mul_comm]
  rw [h]
  exact logDiffeomorph.symm.contMDiff.comp
    (contMDiff_snd.mul (logDiffeomorph.contMDiff.comp contMDiff_fst))

/-- Real-analyticity of `PosReal.sqrt : PosReal → PosReal`. -/
theorem contMDiff_sqrt : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ω sqrt := by
  have h : sqrt = fun a : PosReal ↦ a ^ (1 / 2 : ℝ) := funext sqrt_eq_rpow_half
  rw [h]
  exact contMDiff_rpow.comp (contMDiff_id.prodMk contMDiff_const)

end ManifoldAndLieGroup

end PosReal

/-! ### 2. Entrywise strictly positive square matrices (`Matrix.PosMatrix`) -/

namespace Matrix

/-- The type of `ι × ι` real matrices with strictly positive entries. -/
@[ext]
structure PosMatrix (ι : Type*) where
  /-- The underlying `ι × ι` real matrix. -/
  val : Matrix ι ι ℝ
  /-- Entrywise strict positivity. -/
  pos : ∀ i j, 0 < val i j

namespace PosMatrix

section Algebraic

/-- Coercion from `Matrix.PosMatrix ι` to `Matrix ι ι ℝ`. -/
instance instCoeOut {ι : Type*} : CoeOut (PosMatrix ι) (Matrix ι ι ℝ) := ⟨PosMatrix.val⟩

@[simp]
theorem coe_mk {ι : Type*} (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 < A i j) :
    ((⟨A, hA⟩ : PosMatrix ι) : Matrix ι ι ℝ) = A := rfl

@[simp]
theorem mk_coe {ι : Type*} (A : PosMatrix ι) :
    (⟨(A : Matrix ι ι ℝ), A.pos⟩ : PosMatrix ι) = A := rfl

/-- Every entry of a `PosMatrix` is strictly positive. -/
theorem apply_pos {ι : Type*} (A : PosMatrix ι) (i j : ι) : 0 < (A : Matrix ι ι ℝ) i j :=
  A.pos i j

/-- Every entry of a `PosMatrix` is nonzero. -/
theorem apply_ne_zero {ι : Type*} (A : PosMatrix ι) (i j : ι) : (A : Matrix ι ι ℝ) i j ≠ 0 :=
  (A.pos i j).ne'

/-- Coercion `PosMatrix ι → Matrix ι ι ℝ` is injective. -/
theorem coe_injective {ι : Type*} :
    Function.Injective (PosMatrix.val : PosMatrix ι → Matrix ι ι ℝ) :=
  fun _ _ h ↦ PosMatrix.ext h

@[simp]
theorem coe_inj {ι : Type*} {A B : PosMatrix ι} :
    (A : Matrix ι ι ℝ) = (B : Matrix ι ι ℝ) ↔ A = B :=
  coe_injective.eq_iff

/-- Entrywise Hadamard multiplication on `PosMatrix ι`. -/
instance instMul {ι : Type*} : Mul (PosMatrix ι) :=
  ⟨fun A B ↦ ⟨A.val ⊙ B.val, fun i j ↦ mul_pos (A.pos i j) (B.pos i j)⟩⟩

/-- The Hadamard identity matrix with all entries equal to `1`. -/
instance instOne {ι : Type*} : One (PosMatrix ι) :=
  ⟨⟨Matrix.of fun _ _ ↦ 1, fun _ _ ↦ one_pos⟩⟩

/-- Entrywise multiplicative inverse on `PosMatrix ι`. -/
instance instInv {ι : Type*} : Inv (PosMatrix ι) :=
  ⟨fun A ↦ ⟨Matrix.of fun i j ↦ (A.val i j)⁻¹, fun i j ↦ inv_pos.mpr (A.pos i j)⟩⟩

/-- Entrywise division on `PosMatrix ι`. -/
instance instDiv {ι : Type*} : Div (PosMatrix ι) :=
  ⟨fun A B ↦ ⟨Matrix.of fun i j ↦ A.val i j / B.val i j,
    fun i j ↦ div_pos (A.pos i j) (B.pos i j)⟩⟩

/-- Entrywise natural-number powers on `PosMatrix ι`. -/
instance instPowNat {ι : Type*} : Pow (PosMatrix ι) ℕ :=
  ⟨fun A n ↦ ⟨Matrix.of fun i j ↦ A.val i j ^ n, fun i j ↦ pow_pos (A.pos i j) n⟩⟩

/-- Entrywise integer powers on `PosMatrix ι`. -/
instance instPowInt {ι : Type*} : Pow (PosMatrix ι) ℤ :=
  ⟨fun A n ↦ ⟨Matrix.of fun i j ↦ A.val i j ^ n, fun i j ↦ zpow_pos (A.pos i j) n⟩⟩

@[simp, grind =]
theorem coe_one {ι : Type*} :
    ((1 : PosMatrix ι) : Matrix ι ι ℝ) = Matrix.of fun _ _ ↦ 1 := rfl

@[simp, grind =]
theorem coe_mul {ι : Type*} (A B : PosMatrix ι) :
    ((A * B : PosMatrix ι) : Matrix ι ι ℝ) = (A : Matrix ι ι ℝ) ⊙ (B : Matrix ι ι ℝ) := rfl

@[simp, grind =]
theorem coe_inv {ι : Type*} (A : PosMatrix ι) :
    ((A⁻¹ : PosMatrix ι) : Matrix ι ι ℝ) = Matrix.of fun i j ↦ ((A : Matrix ι ι ℝ) i j)⁻¹ := rfl

@[simp, grind =]
theorem coe_div {ι : Type*} (A B : PosMatrix ι) :
    ((A / B : PosMatrix ι) : Matrix ι ι ℝ) =
      Matrix.of fun i j ↦ (A : Matrix ι ι ℝ) i j / (B : Matrix ι ι ℝ) i j := rfl

@[simp, grind =]
theorem coe_pow {ι : Type*} (A : PosMatrix ι) (n : ℕ) :
    ((A ^ n : PosMatrix ι) : Matrix ι ι ℝ) = Matrix.of fun i j ↦ (A : Matrix ι ι ℝ) i j ^ n := rfl

@[simp, grind =]
theorem coe_zpow {ι : Type*} (A : PosMatrix ι) (n : ℤ) :
    ((A ^ n : PosMatrix ι) : Matrix ι ι ℝ) = Matrix.of fun i j ↦ (A : Matrix ι ι ℝ) i j ^ n := rfl

/-- `Matrix.PosMatrix ι` forms a commutative group under entrywise Hadamard multiplication. -/
instance instCommGroup {ι : Type*} : CommGroup (PosMatrix ι) where
  mul_assoc A B C := by ext i j; simp [Matrix.hadamard_apply, mul_assoc]
  one_mul A := by ext i j; simp [Matrix.hadamard_apply]
  mul_one A := by ext i j; simp [Matrix.hadamard_apply]
  inv_mul_cancel A := by
    ext i j; simp [Matrix.hadamard_apply, inv_mul_cancel₀ (A.apply_ne_zero i j)]
  mul_comm A B := by ext i j; simp [Matrix.hadamard_apply, mul_comm]
  div_eq_mul_inv A B := by ext i j; simp [Matrix.hadamard_apply, div_eq_mul_inv]
  npow n A := A ^ n
  npow_zero A := by ext i j; simp
  npow_succ n A := by ext i j; simp [Matrix.hadamard_apply, pow_succ]
  zpow n A := A ^ n
  zpow_zero' A := by ext i j; simp
  zpow_succ' n A := by
    ext i j; simp [Matrix.hadamard_apply, zpow_add_one₀ (A.apply_ne_zero i j)]
  zpow_neg' n A := by ext i j; simp [zpow_negSucc]; norm_cast

/-- Whenever `ι` is nonempty, `PosMatrix ι` is nontrivial, witnessed by all-ones vs all-twos. -/
instance instNontrivial {ι : Type*} [Nonempty ι] : Nontrivial (PosMatrix ι) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨⟨1, ⟨Matrix.of fun _ _ ↦ 2, fun _ _ ↦ zero_lt_two⟩, fun h ↦ ?_⟩⟩
  have he := congrFun (congrFun (congrArg PosMatrix.val h) i₀) i₀
  norm_num at he

/-- Entrywise real power `A ^ t` on `PosMatrix ι`. -/
def rpow {ι : Type*} (A : PosMatrix ι) (t : ℝ) : PosMatrix ι :=
  ⟨Matrix.of fun i j ↦ A.val i j ^ t, fun i j ↦ Real.rpow_pos_of_pos (A.pos i j) t⟩

/-- Entrywise real power instance `A ^ t` on `PosMatrix ι`. -/
instance instPowReal {ι : Type*} : Pow (PosMatrix ι) ℝ := ⟨rpow⟩

/-- Definitional unfolding of `(A : PosMatrix ι) ^ (t : ℝ)`. -/
theorem rpow_def {ι : Type*} (A : PosMatrix ι) (t : ℝ) :
    A ^ t = ⟨Matrix.of fun i j ↦ A.val i j ^ t,
      fun i j ↦ Real.rpow_pos_of_pos (A.pos i j) t⟩ := (rfl)

@[simp, grind =]
theorem coe_rpow {ι : Type*} (A : PosMatrix ι) (t : ℝ) :
    ((A ^ t : PosMatrix ι) : Matrix ι ι ℝ) =
      Matrix.of fun i j ↦ (A : Matrix ι ι ℝ) i j ^ t := (rfl)

@[simp] theorem rpow_zero {ι : Type*} (A : PosMatrix ι) : A ^ (0 : ℝ) = 1 := by ext i j; simp
@[simp] theorem rpow_one {ι : Type*} (A : PosMatrix ι) : A ^ (1 : ℝ) = A := by ext i j; simp
/-- Addition law for entrywise real powers: `A ^ (s + t) = A ^ s * A ^ t`. -/
theorem rpow_add {ι : Type*} (A : PosMatrix ι) (s t : ℝ) : A ^ (s + t) = A ^ s * A ^ t := by
  ext i j; simp [Matrix.hadamard_apply, Real.rpow_add (A.pos i j)]
/-- Multiplicative law for iterated entrywise real powers: `(A ^ s) ^ t = A ^ (s * t)`. -/
theorem rpow_mul {ι : Type*} (A : PosMatrix ι) (s t : ℝ) : (A ^ s) ^ t = A ^ (s * t) := by
  ext i j; simp [Real.rpow_mul (A.pos i j).le]
/-- Distributivity of entrywise real power over Hadamard multiplication. -/
theorem mul_rpow {ι : Type*} (A B : PosMatrix ι) (t : ℝ) : (A * B) ^ t = A ^ t * B ^ t := by
  ext i j; simp [Matrix.hadamard_apply, Real.mul_rpow (A.pos i j).le (B.pos i j).le]
/-- Entrywise square root on `PosMatrix ι`. -/
def sqrt {ι : Type*} (A : PosMatrix ι) : PosMatrix ι :=
  ⟨Matrix.of fun i j ↦ Real.sqrt (A.val i j), fun i j ↦ Real.sqrt_pos.mpr (A.pos i j)⟩
/-- Definitional unfolding of `PosMatrix.sqrt`. -/
theorem sqrt_def {ι : Type*} (A : PosMatrix ι) :
    A.sqrt = ⟨Matrix.of fun i j ↦ Real.sqrt (A.val i j),
      fun i j ↦ Real.sqrt_pos.mpr (A.pos i j)⟩ := (rfl)
@[simp, grind =] theorem coe_sqrt {ι : Type*} (A : PosMatrix ι) :
    ((A.sqrt : PosMatrix ι) : Matrix ι ι ℝ) =
      Matrix.of fun i j ↦ Real.sqrt ((A : Matrix ι ι ℝ) i j) := (rfl)
/-- Entrywise square root equals the `1 / 2` entrywise power. -/
theorem sqrt_eq_rpow_half {ι : Type*} (A : PosMatrix ι) : A.sqrt = A ^ (1 / 2 : ℝ) := by
  ext i j; simp [Real.sqrt_eq_rpow]
@[simp] theorem sqrt_sq {ι : Type*} (A : PosMatrix ι) : (A ^ (2 : ℕ)).sqrt = A := by
  ext i j; simp [Real.sqrt_sq (A.pos i j).le]
@[simp] theorem sq_sqrt {ι : Type*} (A : PosMatrix ι) : A.sqrt ^ (2 : ℕ) = A := by
  ext i j; simp [Real.sq_sqrt (A.pos i j).le]
/-- Matrix transpose on `PosMatrix ι`. -/
def transpose {ι : Type*} (A : PosMatrix ι) : PosMatrix ι := ⟨A.valᵀ, fun i j ↦ A.pos j i⟩
/-- Definitional unfolding of `PosMatrix.transpose`. -/
theorem transpose_def {ι : Type*} (A : PosMatrix ι) :
    A.transpose = ⟨A.valᵀ, fun i j ↦ A.pos j i⟩ := (rfl)
@[simp, grind =] theorem coe_transpose {ι : Type*} (A : PosMatrix ι) :
    ((A.transpose : PosMatrix ι) : Matrix ι ι ℝ) = (A : Matrix ι ι ℝ)ᵀ := (rfl)
@[simp] theorem transpose_transpose {ι : Type*} (A : PosMatrix ι) :
    A.transpose.transpose = A := by ext i j; simp
@[simp] theorem transpose_one {ι : Type*} : (1 : PosMatrix ι).transpose = 1 := by ext i j; simp
@[simp] theorem transpose_mul {ι : Type*} (A B : PosMatrix ι) :
    (A * B).transpose = A.transpose * B.transpose := by ext i j; simp [Matrix.hadamard_apply]
@[simp] theorem transpose_inv {ι : Type*} (A : PosMatrix ι) :
    A⁻¹.transpose = A.transpose⁻¹ := by ext i j; simp
@[simp] theorem transpose_rpow {ι : Type*} (A : PosMatrix ι) (t : ℝ) :
    (A ^ t).transpose = A.transpose ^ t := by ext i j; simp
/-- Square submatrix of a `PosMatrix`. -/
def submatrix {ι κ : Type*} (A : PosMatrix ι) (f g : κ → ι) : PosMatrix κ :=
  ⟨A.val.submatrix f g, fun i j ↦ A.pos (f i) (g j)⟩
/-- Definitional unfolding of `PosMatrix.submatrix`. -/
theorem submatrix_def {ι κ : Type*} (A : PosMatrix ι) (f g : κ → ι) :
    A.submatrix f g = ⟨A.val.submatrix f g, fun i j ↦ A.pos (f i) (g j)⟩ := (rfl)
@[simp, grind =] theorem coe_submatrix {ι κ : Type*} (A : PosMatrix ι) (f g : κ → ι) :
    ((A.submatrix f g : PosMatrix κ) : Matrix κ κ ℝ) =
      (A : Matrix ι ι ℝ).submatrix f g := (rfl)
@[simp] theorem submatrix_one {ι κ : Type*} (f g : κ → ι) :
    (1 : PosMatrix ι).submatrix f g = 1 := by ext i j; simp
@[simp] theorem submatrix_mul {ι κ : Type*} (A B : PosMatrix ι) (f g : κ → ι) :
    (A * B).submatrix f g = A.submatrix f g * B.submatrix f g := by
  ext i j; simp [Matrix.hadamard_apply]
@[simp] theorem submatrix_inv {ι κ : Type*} (A : PosMatrix ι) (f g : κ → ι) :
    A⁻¹.submatrix f g = (A.submatrix f g)⁻¹ := by ext i j; simp
@[simp] theorem submatrix_rpow {ι κ : Type*} (A : PosMatrix ι) (f g : κ → ι) (t : ℝ) :
    (A ^ t).submatrix f g = A.submatrix f g ^ t := by ext i j; simp

/-- Ordinary matrix multiplication on `PosMatrix ι`, which preserves entrywise strict positivity
whenever `ι` is finite and nonempty. -/
def matrixMul {ι : Type*} [Fintype ι] [Nonempty ι] (A B : PosMatrix ι) : PosMatrix ι :=
  ⟨A.val * B.val, fun i j ↦
    Finset.sum_pos (fun k _ ↦ mul_pos (A.pos i k) (B.pos k j)) Finset.univ_nonempty⟩

/-- Definitional unfolding of `PosMatrix.matrixMul`. -/
theorem matrixMul_def {ι : Type*} [Fintype ι] [Nonempty ι] (A B : PosMatrix ι) :
    A.matrixMul B = ⟨A.val * B.val, fun i j ↦
      Finset.sum_pos (fun k _ ↦ mul_pos (A.pos i k) (B.pos k j)) Finset.univ_nonempty⟩ := (rfl)

@[simp, grind =]
theorem coe_matrixMul {ι : Type*} [Fintype ι] [Nonempty ι] (A B : PosMatrix ι) :
    ((A.matrixMul B : PosMatrix ι) : Matrix ι ι ℝ) =
      (A : Matrix ι ι ℝ) * (B : Matrix ι ι ℝ) := (rfl)

/-- Associativity of ordinary matrix multiplication on `PosMatrix ι`. -/
theorem matrixMul_assoc {ι : Type*} [Fintype ι] [Nonempty ι] (A B C : PosMatrix ι) :
    (A.matrixMul B).matrixMul C = A.matrixMul (B.matrixMul C) := by
  apply PosMatrix.ext; simp [Matrix.mul_assoc]

/-- Transpose reverses ordinary matrix multiplication on `PosMatrix ι`. -/
theorem transpose_matrixMul {ι : Type*} [Fintype ι] [Nonempty ι] (A B : PosMatrix ι) :
    (A.matrixMul B).transpose = B.transpose.matrixMul A.transpose := by
  apply PosMatrix.ext; simp [Matrix.transpose_mul]

end Algebraic

section TopologicalLogExpAndMetric

/-- Subspace topology on `PosMatrix ι` induced from `PosMatrix.val : PosMatrix ι → Matrix ι ι ℝ`. -/
instance instTopologicalSpace {ι : Type*} : TopologicalSpace (PosMatrix ι) :=
  TopologicalSpace.induced PosMatrix.val inferInstance

/-- `PosMatrix.val : PosMatrix ι → Matrix ι ι ℝ` is a topological embedding. -/
theorem isEmbedding_coe {ι : Type*} :
    Topology.IsEmbedding (PosMatrix.val : PosMatrix ι → Matrix ι ι ℝ) :=
  ⟨⟨rfl⟩, coe_injective⟩

/-- Coercion `PosMatrix.val : PosMatrix ι → Matrix ι ι ℝ` is continuous. -/
@[fun_prop]
theorem continuous_coe {ι : Type*} : Continuous (PosMatrix.val : PosMatrix ι → Matrix ι ι ℝ) :=
  isEmbedding_coe.continuous

instance instT2Space {ι : Type*} : T2Space (PosMatrix ι) :=
  isEmbedding_coe.t2Space

instance instSecondCountableTopology {ι : Type*} [Finite ι] :
    SecondCountableTopology (PosMatrix ι) :=
  let _ : Countable ι := Finite.to_countable
  let _ : SecondCountableTopology (Matrix ι ι ℝ) :=
    inferInstanceAs (SecondCountableTopology (ι → ι → ℝ))
  isEmbedding_coe.isInducing.secondCountableTopology

instance instSeparableSpace {ι : Type*} [Finite ι] :
    TopologicalSpace.SeparableSpace (PosMatrix ι) :=
  TopologicalSpace.SecondCountableTopology.to_separableSpace

/-- Measurable space structure on `PosMatrix ι` pulled back from `Matrix ι ι ℝ`. -/
instance instMeasurableSpace {ι : Type*} : MeasurableSpace (PosMatrix ι) :=
  MeasurableSpace.comap PosMatrix.val inferInstance

instance instBorelSpace {ι : Type*} [Countable ι] : BorelSpace (PosMatrix ι) :=
  ⟨by rw [borel_comap, ← BorelSpace.measurable_eq]; rfl⟩

/-- Entrywise natural logarithm of an entrywise positive matrix. -/
def entrywiseLog {ι : Type*} (A : PosMatrix ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ Real.log (A.val i j)

/-- Entrywise exponential sending a real matrix to an entrywise positive matrix. -/
def entrywiseExp {ι : Type*} (B : Matrix ι ι ℝ) : PosMatrix ι :=
  ⟨Matrix.of fun i j ↦ Real.exp (B i j), fun i j ↦ Real.exp_pos (B i j)⟩

/-- Definitional unfolding of `PosMatrix.entrywiseLog`. -/
theorem entrywiseLog_def {ι : Type*} (A : PosMatrix ι) :
    entrywiseLog A = Matrix.of fun i j ↦ Real.log (A.val i j) := (rfl)

/-- Definitional unfolding of `PosMatrix.entrywiseExp`. -/
theorem entrywiseExp_def {ι : Type*} (B : Matrix ι ι ℝ) :
    entrywiseExp B =
      ⟨Matrix.of fun i j ↦ Real.exp (B i j), fun i j ↦ Real.exp_pos (B i j)⟩ := (rfl)

@[simp, grind =]
theorem entrywiseLog_apply {ι : Type*} (A : PosMatrix ι) (i j : ι) :
    A.entrywiseLog i j = Real.log (A.val i j) := (rfl)

@[simp, grind =]
theorem coe_entrywiseExp {ι : Type*} (B : Matrix ι ι ℝ) :
    ((entrywiseExp B : PosMatrix ι) : Matrix ι ι ℝ) = Matrix.of fun i j ↦ Real.exp (B i j) := (rfl)

/-- Entrywise evaluation of `entrywiseExp`. -/
theorem entrywiseExp_apply {ι : Type*} (B : Matrix ι ι ℝ) (i j : ι) :
    (entrywiseExp B).val i j = Real.exp (B i j) := (rfl)

@[simp]
theorem entrywiseLog_entrywiseExp {ι : Type*} (B : Matrix ι ι ℝ) :
    entrywiseLog (entrywiseExp B) = B := by
  ext i j; simp

@[simp]
theorem entrywiseExp_entrywiseLog {ι : Type*} (A : PosMatrix ι) :
    entrywiseExp (entrywiseLog A) = A := by
  ext i j; simp [Real.exp_log (A.pos i j)]

/-- Global homeomorphism `PosMatrix ι ≃ₜ Matrix ι ι ℝ` given by `entrywiseLog` and
`entrywiseExp`. -/
def entrywiseLogHomeomorph {ι : Type*} : PosMatrix ι ≃ₜ Matrix ι ι ℝ where
  toFun := entrywiseLog
  invFun := entrywiseExp
  left_inv := entrywiseExp_entrywiseLog
  right_inv := entrywiseLog_entrywiseExp
  continuous_toFun := by
    refine continuous_matrix fun i j ↦ ?_
    exact Real.continuousOn_log.comp_continuous
      ((continuous_apply_apply i j).comp continuous_coe) fun A ↦ A.apply_ne_zero i j
  continuous_invFun := continuous_induced_rng.mpr (continuous_matrix fun i j ↦
    Real.continuous_exp.comp (continuous_apply_apply i j))

@[simp, grind =]
theorem entrywiseLogHomeomorph_apply {ι : Type*} (A : PosMatrix ι) :
    entrywiseLogHomeomorph A = entrywiseLog A := (rfl)

@[simp, grind =]
theorem entrywiseLogHomeomorph_symm_apply {ι : Type*} (B : Matrix ι ι ℝ) :
    entrywiseLogHomeomorph.symm B = entrywiseExp B := (rfl)

@[simp] theorem entrywiseLog_one {ι : Type*} : entrywiseLog (1 : PosMatrix ι) = 0 := by
  ext i j; simp

@[simp]
theorem entrywiseLog_mul {ι : Type*} (A B : PosMatrix ι) :
    entrywiseLog (A * B) = entrywiseLog A + entrywiseLog B := by
  ext i j; simp [Matrix.hadamard_apply, Real.log_mul (A.apply_ne_zero i j) (B.apply_ne_zero i j)]

@[simp] theorem entrywiseLog_inv {ι : Type*} (A : PosMatrix ι) :
    entrywiseLog A⁻¹ = -entrywiseLog A := by ext i j; simp

@[simp]
theorem entrywiseLog_div {ι : Type*} (A B : PosMatrix ι) :
    entrywiseLog (A / B) = entrywiseLog A - entrywiseLog B := by
  ext i j; simp [Real.log_div (A.apply_ne_zero i j) (B.apply_ne_zero i j)]

@[simp]
theorem entrywiseLog_rpow {ι : Type*} (A : PosMatrix ι) (t : ℝ) :
    entrywiseLog (A ^ t) = t • entrywiseLog A := by
  ext i j; simp [Real.log_rpow (A.pos i j)]

@[simp]
theorem entrywiseLog_sqrt {ι : Type*} (A : PosMatrix ι) :
    entrywiseLog A.sqrt = (1 / 2 : ℝ) • entrywiseLog A := by
  rw [sqrt_eq_rpow_half, entrywiseLog_rpow]

@[simp] theorem entrywiseLog_transpose {ι : Type*} (A : PosMatrix ι) :
    entrywiseLog A.transpose = (entrywiseLog A)ᵀ := by ext i j; simp

@[simp] theorem entrywiseLog_submatrix {ι κ : Type*} (A : PosMatrix ι) (f g : κ → ι) :
    entrywiseLog (A.submatrix f g) = (entrywiseLog A).submatrix f g := by ext i j; simp

@[simp] theorem entrywiseExp_zero {ι : Type*} : entrywiseExp (0 : Matrix ι ι ℝ) = 1 := by
  ext i j; simp

@[simp]
theorem entrywiseExp_add {ι : Type*} (B C : Matrix ι ι ℝ) :
    entrywiseExp (B + C) = entrywiseExp B * entrywiseExp C := by
  ext i j; simp [Matrix.hadamard_apply, Real.exp_add]

@[simp] theorem entrywiseExp_neg {ι : Type*} (B : Matrix ι ι ℝ) :
    entrywiseExp (-B) = (entrywiseExp B)⁻¹ := by ext i j; simp [Real.exp_neg]

@[simp] theorem entrywiseExp_sub {ι : Type*} (B C : Matrix ι ι ℝ) :
    entrywiseExp (B - C) = entrywiseExp B / entrywiseExp C := by ext i j; simp [Real.exp_sub]

@[simp]
theorem entrywiseExp_smul {ι : Type*} (t : ℝ) (B : Matrix ι ι ℝ) :
    entrywiseExp (t • B) = entrywiseExp B ^ t := by
  ext i j; simp [← Real.exp_mul, mul_comm]

@[simp] theorem entrywiseExp_transpose {ι : Type*} (B : Matrix ι ι ℝ) :
    entrywiseExp Bᵀ = (entrywiseExp B).transpose := by ext i j; simp

@[simp] theorem entrywiseExp_submatrix {ι κ : Type*} (B : Matrix ι ι ℝ) (f g : κ → ι) :
    entrywiseExp (B.submatrix f g) = (entrywiseExp B).submatrix f g := by ext i j; simp

section LogFrobeniusMetric

open scoped Matrix.Norms.Frobenius

/-- The log-Frobenius distance `√(∑ i, ∑ j, (log (A i j) - log (B i j)) ^ 2)` on
`PosMatrix ι`. -/
def logDist {ι : Type*} [Fintype ι] (A B : PosMatrix ι) : ℝ :=
  √(∑ i, ∑ j, (Real.log (A.1 i j) - Real.log (B.1 i j)) ^ 2)

/-- Definitional unfolding of `PosMatrix.logDist`. -/
theorem logDist_def {ι : Type*} [Fintype ι] (A B : PosMatrix ι) :
    logDist A B = √(∑ i, ∑ j, (Real.log (A.1 i j) - Real.log (B.1 i j)) ^ 2) := (rfl)

/-- The log-Frobenius distance equals the Frobenius distance between entrywise logarithms. -/
theorem logDist_eq_frobenius_dist {ι : Type*} [Fintype ι] (A B : PosMatrix ι) :
    logDist A B = dist (entrywiseLog A) (entrywiseLog B) := by
  rw [logDist_def, dist_eq_norm, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.sub_apply, entrywiseLog_apply, Real.norm_eq_abs, Real.rpow_two, sq_abs]

/-- The bi-invariant log-Frobenius `MetricSpace` on `PosMatrix ι`, whose topology agrees
definitionally with the subspace topology from `Matrix ι ι ℝ`. -/
instance instMetricSpace {ι : Type*} [Fintype ι] : MetricSpace (PosMatrix ι) :=
  let mAux : MetricSpace (PosMatrix ι) :=
    { dist := logDist
      dist_self := fun A ↦ by rw [logDist_eq_frobenius_dist, dist_self]
      dist_comm := fun A B ↦ by rw [logDist_eq_frobenius_dist, logDist_eq_frobenius_dist, dist_comm]
      dist_triangle := fun A B C ↦ by
        simp only [logDist_eq_frobenius_dist]
        exact dist_triangle _ _ _
      eq_of_dist_eq_zero := fun {A B} h ↦ by
        rw [logDist_eq_frobenius_dist, dist_eq_zero] at h
        exact entrywiseLogHomeomorph.injective h }
  mAux.replaceTopology <| by
    let mInd : MetricSpace (PosMatrix ι) :=
      MetricSpace.induced entrywiseLogHomeomorph entrywiseLogHomeomorph.injective inferInstance
    have hmInd_top : (instTopologicalSpace (ι := ι)) = mInd.toUniformSpace.toTopologicalSpace := by
      change (instTopologicalSpace (ι := ι)) =
        TopologicalSpace.induced entrywiseLogHomeomorph
          (Matrix.frobeniusNormedAddCommGroup.toUniformSpace.toTopologicalSpace)
      have htop : (Matrix.frobeniusNormedAddCommGroup (m := ι) (n := ι)
          (α := ℝ)).toUniformSpace.toTopologicalSpace =
          (inferInstance : TopologicalSpace (Matrix ι ι ℝ)) := rfl
      rw [htop]
      exact entrywiseLogHomeomorph.isInducing.eq_induced
    rw [hmInd_top]
    have hdist : ∀ A B : PosMatrix ι,
        @dist _ mInd.toPseudoMetricSpace.toDist A B =
          @dist _ mAux.toPseudoMetricSpace.toDist A B :=
      fun A B ↦ (logDist_eq_frobenius_dist A B).symm
    refine le_antisymm ?_ ?_
    · exact @continuous_id_iff_le (PosMatrix ι) mInd.toUniformSpace.toTopologicalSpace
        mAux.toUniformSpace.toTopologicalSpace |>.mp
        (@Metric.continuous_iff (PosMatrix ι) (PosMatrix ι) mInd.toPseudoMetricSpace
          mAux.toPseudoMetricSpace id |>.mpr fun A ε hε ↦
          ⟨ε, hε, fun B hB ↦ by simpa [hdist] using hB⟩)
    · exact @continuous_id_iff_le (PosMatrix ι) mAux.toUniformSpace.toTopologicalSpace
        mInd.toUniformSpace.toTopologicalSpace |>.mp
        (@Metric.continuous_iff (PosMatrix ι) (PosMatrix ι) mAux.toPseudoMetricSpace
          mInd.toPseudoMetricSpace id |>.mpr fun A ε hε ↦
          ⟨ε, hε, fun B hB ↦ by simpa [hdist] using hB⟩)

/-- Definitional formula for the log-Frobenius distance on `PosMatrix ι`. -/
theorem dist_def {ι : Type*} [Fintype ι] (A B : PosMatrix ι) :
    dist A B = √(∑ i, ∑ j, (Real.log (A.1 i j) - Real.log (B.1 i j)) ^ 2) := (rfl)

/-- The metric distance `dist A B` on `PosMatrix ι` equals `PosMatrix.logDist A B`. -/
theorem dist_eq_logDist {ι : Type*} [Fintype ι] (A B : PosMatrix ι) :
    dist A B = logDist A B := rfl

/-- The log-Frobenius distance on `PosMatrix ι` equals the Frobenius norm of
`entrywiseLog A - entrywiseLog B`. -/
theorem dist_eq_frobenius_dist {ι : Type*} [Fintype ι] (A B : PosMatrix ι) :
    dist A B = ‖entrywiseLog A - entrywiseLog B‖ := by
  rw [dist_eq_logDist, logDist_eq_frobenius_dist, dist_eq_norm]

/-- Distance to the Hadamard identity `1 : PosMatrix ι`. -/
theorem dist_one_right {ι : Type*} [Fintype ι] (A : PosMatrix ι) :
    dist A 1 = √(∑ i, ∑ j, Real.log (A.1 i j) ^ 2) := by
  rw [dist_def]
  simp

/-- Hadamard left-translation invariance of the log-Frobenius metric. -/
theorem dist_mul_left {ι : Type*} [Fintype ι] (C A B : PosMatrix ι) :
    dist (C * A) (C * B) = dist A B := by
  simp only [dist_eq_frobenius_dist, entrywiseLog_mul, add_sub_add_left_eq_sub]

/-- Hadamard right-translation invariance of the log-Frobenius metric. -/
theorem dist_mul_right {ι : Type*} [Fintype ι] (A B C : PosMatrix ι) :
    dist (A * C) (B * C) = dist A B := by
  rw [mul_comm A C, mul_comm B C, dist_mul_left]

/-- Hadamard inversion is an isometry of `PosMatrix ι`. -/
theorem dist_inv {ι : Type*} [Fintype ι] (A B : PosMatrix ι) :
    dist A⁻¹ B⁻¹ = dist A B := by
  simp only [dist_eq_frobenius_dist, entrywiseLog_inv, neg_sub_neg, norm_sub_rev]

/-- Matrix transposition is an isometry of `PosMatrix ι`. -/
theorem dist_transpose {ι : Type*} [Fintype ι] (A B : PosMatrix ι) :
    dist A.transpose B.transpose = dist A B := by
  simp [dist_eq_frobenius_dist, ← Matrix.transpose_sub]

/-- Closed balls in `PosMatrix ι` are compact under the log-Frobenius metric. -/
instance instProperSpace {ι : Type*} [Fintype ι] : ProperSpace (PosMatrix ι) where
  isCompact_closedBall A r := by
    have heq : Metric.closedBall A r =
        entrywiseLogHomeomorph ⁻¹' Metric.closedBall (entrywiseLog A) r := by
      ext B
      simp only [Metric.mem_closedBall, Set.mem_preimage, entrywiseLogHomeomorph_apply]
      rw [dist_eq_logDist, logDist_eq_frobenius_dist]
    rw [heq]
    have hcomp : IsCompact (Metric.closedBall (entrywiseLog A) r) := isCompact_closedBall _ _
    exact entrywiseLogHomeomorph.isCompact_preimage.mpr hcomp

/-- `PosMatrix ι` is complete under the log-Frobenius metric. -/
instance instCompleteSpace {ι : Type*} [Fintype ι] : CompleteSpace (PosMatrix ι) := inferInstance

/-- `PosMatrix ι` is a Polish space for countable `ι` (in particular, finite `ι`). -/
instance instPolishSpace {ι : Type*} [Countable ι] : PolishSpace (PosMatrix ι) :=
  let _ : PolishSpace (Matrix ι ι ℝ) := inferInstanceAs (PolishSpace (ι → ι → ℝ))
  entrywiseLogHomeomorph.isClosedEmbedding.polishSpace

end LogFrobeniusMetric

end TopologicalLogExpAndMetric

section ManifoldLieGroupAndAlgebra

open scoped Matrix.Norms.Frobenius

/-- The Frobenius norm topology on finite matrices, matching
`Matrix.frobeniusSeminormedAddCommGroup` and definitionally equal to the product topology. Enable
`open scoped PaperLib.Matrix.PosMatrix` or
`attribute [local instance] PaperLib.Matrix.PosMatrix.frobeniusTopologicalSpace` when using
`Matrix m n ℝ` directly as a manifold modeled on itself. -/
protected abbrev frobeniusTopologicalSpace (m n : Type*) [Fintype m] [Fintype n]
    (α : Type*) [SeminormedAddCommGroup α] : TopologicalSpace (Matrix m n α) :=
  (Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := α)).toPseudoMetricSpace
    |>.toUniformSpace |>.toTopologicalSpace

/-- `PaperLib.Matrix.PosMatrix.frobeniusTopologicalSpace` agrees definitionally with the entrywise
product topology on matrices. -/
theorem frobeniusTopologicalSpace_eq (m n : Type*) [Fintype m] [Fintype n]
    (α : Type*) [SeminormedAddCommGroup α] :
    PosMatrix.frobeniusTopologicalSpace m n α =
      (inferInstance : TopologicalSpace (Matrix m n α)) := rfl

scoped[PaperLib.Matrix.PosMatrix]
  attribute [instance 2000] PaperLib.Matrix.PosMatrix.frobeniusTopologicalSpace

section ScopedManifold

open scoped PaperLib.Matrix.PosMatrix

/-- The global homeomorphism `PosMatrix ι ≃ₜ Matrix ι ι ℝ` equipped with the Frobenius topology on
`Matrix ι ι ℝ`. -/
def entrywiseLogFrobHomeomorph {ι : Type*} [Fintype ι] :
    PosMatrix ι ≃ₜ Matrix ι ι ℝ where
  toEquiv := entrywiseLogHomeomorph.toEquiv
  continuous_toFun := by
    rw [frobeniusTopologicalSpace_eq]
    exact entrywiseLogHomeomorph.continuous
  continuous_invFun := by
    rw [frobeniusTopologicalSpace_eq]
    exact entrywiseLogHomeomorph.symm.continuous

/-- Global charted-space structure on `PosMatrix ι` pulled back along `entrywiseLogHomeomorph`. -/
@[instance_reducible]
instance instChartedSpace {ι : Type*} [Fintype ι] :
    ChartedSpace (Matrix ι ι ℝ) (PosMatrix ι) :=
  entrywiseLogFrobHomeomorph.pullbackChartedSpace

/-- `PosMatrix ι` is a real-analytic (`C^ω`) manifold modeled on `Matrix ι ι ℝ`. -/
instance instIsManifold {ι : Type*} [Fintype ι] :
    IsManifold 𝓘(ℝ, Matrix ι ι ℝ) ω (PosMatrix ι) :=
  entrywiseLogFrobHomeomorph.pullback_isManifold 𝓘(ℝ, Matrix ι ι ℝ) ω

private def logDiffeomorph {ι : Type*} [Fintype ι] :
    PosMatrix ι ≃ₘ^ω⟮𝓘(ℝ, Matrix ι ι ℝ), 𝓘(ℝ, Matrix ι ι ℝ)⟯ Matrix ι ι ℝ :=
  entrywiseLogFrobHomeomorph.pullbackDiffeomorph 𝓘(ℝ, Matrix ι ι ℝ) ω

private lemma logDiffeomorph_coe {ι : Type*} [Fintype ι] (A : PosMatrix ι) :
    logDiffeomorph A = entrywiseLog A := by
  change (entrywiseLogFrobHomeomorph.pullbackDiffeomorph 𝓘(ℝ, Matrix ι ι ℝ) ω) A = entrywiseLog A
  rw [Homeomorph.coe_pullbackDiffeomorph]
  rfl

private lemma logDiffeomorph_symm_coe {ι : Type*} [Fintype ι] (B : Matrix ι ι ℝ) :
    logDiffeomorph.symm B = entrywiseExp B := by
  change (entrywiseLogFrobHomeomorph.pullbackDiffeomorph 𝓘(ℝ, Matrix ι ι ℝ) ω).symm B =
    entrywiseExp B
  rw [Homeomorph.coe_pullbackDiffeomorph_symm]
  rfl

/-- `Matrix.PosMatrix ι` is a real-analytic (`C^ω`) commutative Lie group under Hadamard
multiplication. -/
instance instLieGroup {ι : Type*} [Fintype ι] :
    LieGroup 𝓘(ℝ, Matrix ι ι ℝ) ω (PosMatrix ι) where
  contMDiff_mul := by
    have h : (fun p : PosMatrix ι × PosMatrix ι ↦ p.1 * p.2) =
        fun p ↦ logDiffeomorph.symm (logDiffeomorph p.1 + logDiffeomorph p.2) := by
      ext ⟨A, B⟩ i j
      simp only [logDiffeomorph_coe, logDiffeomorph_symm_coe, coe_mul, Matrix.hadamard_apply,
        entrywiseExp_apply, entrywiseLog_apply, Matrix.add_apply, Real.exp_add,
        Real.exp_log (A.pos i j), Real.exp_log (B.pos i j)]
    rw [h]
    exact logDiffeomorph.symm.contMDiff.comp
      ((logDiffeomorph.contMDiff.comp contMDiff_fst).add
        (logDiffeomorph.contMDiff.comp contMDiff_snd))
  contMDiff_inv := by
    have h : (fun A : PosMatrix ι ↦ A⁻¹) = fun A ↦ logDiffeomorph.symm (-logDiffeomorph A) := by
      ext A i j
      simp only [logDiffeomorph_coe, logDiffeomorph_symm_coe, coe_inv, entrywiseExp_apply,
        entrywiseLog_apply, Matrix.neg_apply, Matrix.of_apply, Real.exp_neg,
        Real.exp_log (A.pos i j)]
    rw [h]
    exact logDiffeomorph.symm.contMDiff.comp logDiffeomorph.contMDiff.neg

/-- `PosMatrix.entrywiseLog` is real-analytic (`C^ω`). -/
theorem contMDiff_entrywiseLog {ι : Type*} [Fintype ι] :
    ContMDiff 𝓘(ℝ, Matrix ι ι ℝ) 𝓘(ℝ, Matrix ι ι ℝ) ω (entrywiseLog (ι := ι)) := by
  have h : (entrywiseLog (ι := ι) : PosMatrix ι → Matrix ι ι ℝ) = logDiffeomorph :=
    (funext logDiffeomorph_coe).symm
  rw [h]
  exact logDiffeomorph.contMDiff

/-- `PosMatrix.entrywiseExp` is real-analytic (`C^ω`). -/
theorem contMDiff_entrywiseExp {ι : Type*} [Fintype ι] :
    ContMDiff 𝓘(ℝ, Matrix ι ι ℝ) 𝓘(ℝ, Matrix ι ι ℝ) ω (entrywiseExp (ι := ι)) := by
  have h : (entrywiseExp (ι := ι) : Matrix ι ι ℝ → PosMatrix ι) = logDiffeomorph.symm :=
    (funext logDiffeomorph_symm_coe).symm
  rw [h]
  exact logDiffeomorph.symm.contMDiff

private def entryCLM {m n : Type*} [Fintype m] [Fintype n] (i : m) (j : n) :
    Matrix m n ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun A ↦ by
      change ‖A i j‖ ≤ 1 * ‖A‖
      rw [one_mul]
      exact Matrix.norm_apply_le_frobenius_norm A i j)

private lemma entryCLM_apply {m n : Type*} [Fintype m] [Fintype n] (i : m) (j : n)
    (A : Matrix m n ℝ) : entryCLM i j A = A i j := rfl

private lemma matrix_eq_sum_single {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (f : m → n → ℝ) :
    Matrix.of f = ∑ i : m, ∑ j : n, f i j • Matrix.single i j (1 : ℝ) := by
  ext r c
  simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single r (fun _ _ hi ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hi]) (by simp),
    Finset.sum_eq_single c (fun _ _ hj ↦ by simp [hj]) (by simp)]
  simp

private lemma contDiffAt_matrixOf {E m n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype m] [Fintype n] {f : E → m → n → ℝ} {x : E}
    (hf : ∀ i j, ContDiffAt ℝ ω (fun y ↦ f y i j) x) :
    ContDiffAt ℝ ω (fun y ↦ Matrix.of (f y)) x := by
  classical
  have heq : (fun y ↦ Matrix.of (f y)) =
      fun y ↦ ∑ i : m, ∑ j : n, f y i j • Matrix.single i j (1 : ℝ) :=
    funext fun y ↦ matrix_eq_sum_single (f y)
  rw [heq]
  exact ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ (hf i j).smul contDiffAt_const

/-- The inclusion `PosMatrix.val : PosMatrix ι → Matrix ι ι ℝ` is real-analytic (`C^ω`). -/
theorem contMDiff_val {ι : Type*} [Fintype ι] :
    ContMDiff 𝓘(ℝ, Matrix ι ι ℝ) 𝓘(ℝ, Matrix ι ι ℝ) ω
      (PosMatrix.val : PosMatrix ι → Matrix ι ι ℝ) := by
  have hexp : ContDiff ℝ ω (fun B : Matrix ι ι ℝ ↦ Matrix.of fun i j ↦ Real.exp (B i j)) := by
    rw [contDiff_iff_contDiffAt]
    intro B
    exact contDiffAt_matrixOf fun i j ↦
      Real.contDiff_exp.contDiffAt.comp B (entryCLM i j).contDiff.contDiffAt
  have h : (PosMatrix.val : PosMatrix ι → Matrix ι ι ℝ) =
      (fun B : Matrix ι ι ℝ ↦ Matrix.of fun i j ↦ Real.exp (B i j)) ∘ entrywiseLog := by
    ext A i j
    simp [Real.exp_log (A.pos i j)]
  rw [h]
  exact hexp.contMDiff.comp contMDiff_entrywiseLog

/-- Joint real-analyticity of entrywise real powers `(A, t) ↦ A ^ t` on `PosMatrix ι × ℝ`. -/
theorem contMDiff_rpow {ι : Type*} [Fintype ι] :
    ContMDiff (𝓘(ℝ, Matrix ι ι ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix ι ι ℝ) ω
      (fun p : PosMatrix ι × ℝ ↦ p.1 ^ p.2) := by
  have h : (fun p : PosMatrix ι × ℝ ↦ p.1 ^ p.2) =
      fun p ↦ entrywiseExp (p.2 • entrywiseLog p.1) := by
    ext ⟨A, t⟩ i j
    simp [Real.rpow_def_of_pos (A.pos i j), mul_comm]
  rw [h]
  exact contMDiff_entrywiseExp.comp
    (contMDiff_snd.smul (contMDiff_entrywiseLog.comp contMDiff_fst))

/-- Real-analyticity of entrywise power `A ↦ A ^ t` for a fixed exponent `t : ℝ`. -/
theorem contMDiff_rpow_const {ι : Type*} [Fintype ι] (t : ℝ) :
    ContMDiff 𝓘(ℝ, Matrix ι ι ℝ) 𝓘(ℝ, Matrix ι ι ℝ) ω (fun A : PosMatrix ι ↦ A ^ t) :=
  contMDiff_rpow.comp (contMDiff_id.prodMk contMDiff_const)

/-- Real-analyticity of `PosMatrix.sqrt : PosMatrix ι → PosMatrix ι`. -/
theorem contMDiff_sqrt {ι : Type*} [Fintype ι] :
    ContMDiff 𝓘(ℝ, Matrix ι ι ℝ) 𝓘(ℝ, Matrix ι ι ℝ) ω (sqrt (ι := ι)) := by
  have h : (sqrt : PosMatrix ι → PosMatrix ι) = fun A ↦ A ^ (1 / 2 : ℝ) := funext sqrt_eq_rpow_half
  rw [h]
  exact contMDiff_rpow_const (1 / 2)

/-- Real-analyticity of `PosMatrix.transpose : PosMatrix ι → PosMatrix ι`. -/
theorem contMDiff_transpose {ι : Type*} [Fintype ι] :
    ContMDiff 𝓘(ℝ, Matrix ι ι ℝ) 𝓘(ℝ, Matrix ι ι ℝ) ω (transpose (ι := ι)) := by
  let trL : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
    LinearMap.mkContinuous
      { toFun := Matrix.transpose
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 (fun A ↦ by
        change ‖Aᵀ‖ ≤ 1 * ‖A‖
        rw [one_mul, Matrix.frobenius_norm_transpose])
  have h : (transpose : PosMatrix ι → PosMatrix ι) =
      fun A ↦ entrywiseExp (trL (entrywiseLog A)) := by
    ext A i j
    have htr : trL (entrywiseLog A) i j = Real.log (A.val j i) := rfl
    simp [htr, Real.exp_log (A.pos j i)]
  rw [h]
  exact contMDiff_entrywiseExp.comp (trL.contDiff.contMDiff.comp contMDiff_entrywiseLog)

/-- Real-analyticity of `PosMatrix.submatrix` between finite square matrix spaces. -/
theorem contMDiff_submatrix {ι κ : Type*} [Fintype ι] [Fintype κ] (f g : κ → ι) :
    ContMDiff 𝓘(ℝ, Matrix ι ι ℝ) 𝓘(ℝ, Matrix κ κ ℝ) ω
      (fun A : PosMatrix ι ↦ A.submatrix f g) := by
  have hsub : ContDiff ℝ ω (fun B : Matrix ι ι ℝ ↦ B.submatrix f g) := by
    rw [contDiff_iff_contDiffAt]
    intro B
    exact contDiffAt_matrixOf fun i j ↦ (entryCLM (f i) (g j)).contDiff.contDiffAt
  have h : (fun A : PosMatrix ι ↦ A.submatrix f g) =
      fun A ↦ entrywiseExp ((entrywiseLog A).submatrix f g) := by
    ext A i j
    simp
  rw [h]
  exact contMDiff_entrywiseExp.comp (hsub.contMDiff.comp contMDiff_entrywiseLog)

/-- Joint real-analyticity of ordinary matrix multiplication `PosMatrix.matrixMul` on
`PosMatrix ι × PosMatrix ι`. -/
theorem contMDiff_matrixMul {ι : Type*} [Fintype ι] [Nonempty ι] :
    ContMDiff (𝓘(ℝ, Matrix ι ι ℝ).prod 𝓘(ℝ, Matrix ι ι ℝ)) 𝓘(ℝ, Matrix ι ι ℝ) ω
      (fun p : PosMatrix ι × PosMatrix ι ↦ p.1.matrixMul p.2) := by
  intro ⟨A₀, B₀⟩
  have hlog : ContMDiffAt (𝓘(ℝ, Matrix ι ι ℝ).prod 𝓘(ℝ, Matrix ι ι ℝ)) 𝓘(ℝ, Matrix ι ι ℝ) ω
      (fun p : Matrix ι ι ℝ × Matrix ι ι ℝ ↦ Matrix.of fun i j ↦ Real.log ((p.1 * p.2) i j))
      (A₀.val, B₀.val) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiffAt_iff_contDiffAt]
    refine contDiffAt_matrixOf fun i j ↦ ?_
    have hmul_pos : 0 < (A₀.val * B₀.val) i j := (A₀.matrixMul B₀).pos i j
    have hsum : ContDiffAt ℝ ω
        (fun p : Matrix ι ι ℝ × Matrix ι ι ℝ ↦
          ∑ k : ι, entryCLM i k p.1 * entryCLM k j p.2) (A₀.val, B₀.val) :=
      ContDiffAt.sum fun k _ ↦
        ((entryCLM i k).contDiff.contDiffAt.comp _ contDiffAt_fst).mul
          ((entryCLM k j).contDiff.contDiffAt.comp _ contDiffAt_snd)
    have hpos : (∑ k : ι, entryCLM i k A₀.val * entryCLM k j B₀.val) ≠ 0 := by
      simpa [Matrix.mul_apply, entryCLM_apply] using hmul_pos.ne'
    have hlogAt : ContDiffAt ℝ ω Real.log (∑ k : ι, entryCLM i k A₀.val * entryCLM k j B₀.val) :=
      Real.contDiffAt_log.mpr hpos
    exact (hlogAt.comp (A₀.val, B₀.val) hsum).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p ↦ by simp [Matrix.mul_apply, entryCLM_apply])
  have hprod : ContMDiffAt (𝓘(ℝ, Matrix ι ι ℝ).prod 𝓘(ℝ, Matrix ι ι ℝ))
      (𝓘(ℝ, Matrix ι ι ℝ).prod 𝓘(ℝ, Matrix ι ι ℝ)) ω
      (fun p : PosMatrix ι × PosMatrix ι ↦ (p.1.val, p.2.val)) (A₀, B₀) :=
    (contMDiff_val.comp contMDiff_fst).prodMk (contMDiff_val.comp contMDiff_snd) (A₀, B₀)
  have hcomp : ContMDiffAt (𝓘(ℝ, Matrix ι ι ℝ).prod 𝓘(ℝ, Matrix ι ι ℝ)) 𝓘(ℝ, Matrix ι ι ℝ) ω
      (entrywiseExp ∘
        (fun p : Matrix ι ι ℝ × Matrix ι ι ℝ ↦ Matrix.of fun i j ↦ Real.log ((p.1 * p.2) i j)) ∘
        (fun p : PosMatrix ι × PosMatrix ι ↦ (p.1.val, p.2.val))) (A₀, B₀) :=
    contMDiff_entrywiseExp.contMDiffAt.comp (A₀, B₀) (hlog.comp (A₀, B₀) hprod)
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)
  ext i j
  simp only [Function.comp_apply, coe_entrywiseExp, Matrix.of_apply, coe_matrixMul]
  exact (Real.exp_log ((p.1.matrixMul p.2).pos i j)).symm

/-- Differential of `entrywiseExp` at every `B₀ : Matrix ι ι ℝ` is the identity map. -/
theorem hasMFDerivAt_entrywiseExp {ι : Type*} [Fintype ι] (B₀ : Matrix ι ι ℝ) :
    HasMFDerivAt 𝓘(ℝ, Matrix ι ι ℝ) 𝓘(ℝ, Matrix ι ι ℝ) entrywiseExp B₀
      (ContinuousLinearMap.id ℝ _) := by
  refine ⟨entrywiseLogFrobHomeomorph.symm.continuous.continuousAt, ?_⟩
  have hcomp : writtenInExtChartAt 𝓘(ℝ, Matrix ι ι ℝ) 𝓘(ℝ, Matrix ι ι ℝ) B₀ entrywiseExp =
      id := by
    ext B i j
    simp [writtenInExtChartAt, entrywiseLogFrobHomeomorph, entrywiseLogHomeomorph,
      entrywiseLog, entrywiseExp]
  rw [hcomp]
  convert (hasFDerivAt_id (𝕜 := ℝ) (E := Matrix ι ι ℝ)
    (extChartAt 𝓘(ℝ, Matrix ι ι ℝ) B₀ B₀)).hasFDerivWithinAt
    (s := Set.range 𝓘(ℝ, Matrix ι ι ℝ)) using 1
  ext v; rfl

/-- Differential of `entrywiseLog` at every `A₀ : PosMatrix ι` is the identity map. -/
theorem hasMFDerivAt_entrywiseLog {ι : Type*} [Fintype ι] (A₀ : PosMatrix ι) :
    HasMFDerivAt 𝓘(ℝ, Matrix ι ι ℝ) 𝓘(ℝ, Matrix ι ι ℝ) entrywiseLog A₀
      (ContinuousLinearMap.id ℝ _) := by
  refine ⟨entrywiseLogFrobHomeomorph.continuous.continuousAt, ?_⟩
  have hcomp : writtenInExtChartAt 𝓘(ℝ, Matrix ι ι ℝ) 𝓘(ℝ, Matrix ι ι ℝ) A₀ entrywiseLog =
      id := by
    ext B i j
    simp [writtenInExtChartAt, entrywiseLogFrobHomeomorph, entrywiseLogHomeomorph,
      entrywiseLog, entrywiseExp]
  rw [hcomp]
  convert (hasFDerivAt_id (𝕜 := ℝ) (E := Matrix ι ι ℝ)
    (extChartAt 𝓘(ℝ, Matrix ι ι ℝ) A₀ A₀)).hasFDerivWithinAt
    (s := Set.range 𝓘(ℝ, Matrix ι ι ℝ)) using 1
  ext v; rfl

/-- Canonical linear equivalence identifying the Lie algebra
`GroupLieAlgebra 𝓘(ℝ, Matrix ι ι ℝ) (PosMatrix ι)` with `Matrix ι ι ℝ`. -/
def groupLieAlgebraEquivMatrix {ι : Type*} [Fintype ι] :
    GroupLieAlgebra 𝓘(ℝ, Matrix ι ι ℝ) (PosMatrix ι) ≃ₗ[ℝ] Matrix ι ι ℝ :=
  LinearEquiv.refl ℝ (Matrix ι ι ℝ)

@[simp, grind =]
theorem groupLieAlgebraEquivMatrix_apply {ι : Type*} [Fintype ι]
    (v : GroupLieAlgebra 𝓘(ℝ, Matrix ι ι ℝ) (PosMatrix ι)) :
    groupLieAlgebraEquivMatrix v = v := (rfl)

@[simp, grind =]
theorem groupLieAlgebraEquivMatrix_symm_apply {ι : Type*} [Fintype ι] (B : Matrix ι ι ℝ) :
    groupLieAlgebraEquivMatrix.symm B = B := (rfl)

/-- The Lie algebra `GroupLieAlgebra 𝓘(ℝ, Matrix ι ι ℝ) (PosMatrix ι)` is abelian. -/
instance instIsLieAbelianGroupLieAlgebra {ι : Type*} [Fintype ι] :
    IsLieAbelian (GroupLieAlgebra 𝓘(ℝ, Matrix ι ι ℝ) (PosMatrix ι)) :=
  TauCeti.Lie.isLieAbelian_groupLieAlgebra_of_isMulCommutative

/-- Every Lie bracket in `GroupLieAlgebra 𝓘(ℝ, Matrix ι ι ℝ) (PosMatrix ι)` vanishes. -/
@[simp]
theorem lie_eq_zero {ι : Type*} [Fintype ι]
    (v w : GroupLieAlgebra 𝓘(ℝ, Matrix ι ι ℝ) (PosMatrix ι)) : ⁅v, w⁆ = 0 :=
  trivial_lie_zero _ _ v w

private theorem addGroupLieAlgebra_lie_eq_zero {ι : Type*} [Fintype ι]
    (v w : AddGroupLieAlgebra 𝓘(ℝ, Matrix ι ι ℝ) (Matrix ι ι ℝ)) : ⁅v, w⁆ = 0 := by
  rw [AddGroupLieAlgebra.bracket_def, ← VectorField.mlieBracketWithin_univ,
    VectorField.mlieBracketWithin_eq_lieBracketWithin]
  have hzero (u : AddGroupLieAlgebra 𝓘(ℝ, Matrix ι ι ℝ) (Matrix ι ι ℝ)) :
      fderivWithin ℝ (fun x : Matrix ι ι ℝ ↦ (addInvariantVectorField u x : Matrix ι ι ℝ))
        Set.univ 0 = 0 := by
    have hconst (x : Matrix ι ι ℝ) : (addInvariantVectorField u x : Matrix ι ι ℝ) = u := by
      change (mfderiv 𝓘(ℝ, Matrix ι ι ℝ) 𝓘(ℝ, Matrix ι ι ℝ)
        (fun b : Matrix ι ι ℝ ↦ x + b) 0) u = u
      have hfd : HasFDerivAt (fun b : Matrix ι ι ℝ ↦ x + b)
          (ContinuousLinearMap.id ℝ (Matrix ι ι ℝ)) 0 :=
        ((hasFDerivAt_const x (0 : Matrix ι ι ℝ)).add (hasFDerivAt_id 0)).congr_fderiv (by simp)
      rw [hfd.hasMFDerivAt.mfderiv]
      rfl
    exact (hasFDerivWithinAt_const (𝕜 := ℝ) (E := Matrix ι ι ℝ) (F := Matrix ι ι ℝ)
      u (0 : Matrix ι ι ℝ) Set.univ |>.congr (fun x _ ↦ hconst x) (hconst 0)).fderivWithin
      uniqueDiffWithinAt_univ
  let v₀ : Matrix ι ι ℝ := addInvariantVectorField v 0
  let w₀ : Matrix ι ι ℝ := addInvariantVectorField w 0
  change fderivWithin ℝ (fun x : Matrix ι ι ℝ ↦ (addInvariantVectorField w x : Matrix ι ι ℝ))
      Set.univ 0 v₀ -
    fderivWithin ℝ (fun x : Matrix ι ι ℝ ↦ (addInvariantVectorField v x : Matrix ι ι ℝ))
      Set.univ 0 w₀ = 0
  rw [hzero w, hzero v]
  simp

/-- Lie algebra isomorphism between `GroupLieAlgebra 𝓘(ℝ, Matrix ι ι ℝ) (PosMatrix ι)` and the
canonical abelian zero-bracket Lie algebra `AddGroupLieAlgebra 𝓘(ℝ, Matrix ι ι ℝ)
(Matrix ι ι ℝ)`. -/
def groupLieAlgebraLieEquivAddGroupLieAlgebra {ι : Type*} [Fintype ι] :
    GroupLieAlgebra 𝓘(ℝ, Matrix ι ι ℝ) (PosMatrix ι) ≃ₗ⁅ℝ⁆
      AddGroupLieAlgebra 𝓘(ℝ, Matrix ι ι ℝ) (Matrix ι ι ℝ) where
  toFun v := groupLieAlgebraEquivMatrix v
  invFun B := groupLieAlgebraEquivMatrix.symm B
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {v w} := by
    let v' : AddGroupLieAlgebra 𝓘(ℝ, Matrix ι ι ℝ) (Matrix ι ι ℝ) :=
      groupLieAlgebraEquivMatrix v
    let w' : AddGroupLieAlgebra 𝓘(ℝ, Matrix ι ι ℝ) (Matrix ι ι ℝ) :=
      groupLieAlgebraEquivMatrix w
    have hL : (groupLieAlgebraEquivMatrix ⁅v, w⁆ :
        AddGroupLieAlgebra 𝓘(ℝ, Matrix ι ι ℝ) (Matrix ι ι ℝ)) = 0 := by
      rw [lie_eq_zero]
      rfl
    exact hL.trans (addGroupLieAlgebra_lie_eq_zero v' w').symm

@[simp, grind =]
theorem groupLieAlgebraLieEquivAddGroupLieAlgebra_apply {ι : Type*} [Fintype ι]
    (v : GroupLieAlgebra 𝓘(ℝ, Matrix ι ι ℝ) (PosMatrix ι)) :
    (groupLieAlgebraLieEquivAddGroupLieAlgebra v : Matrix ι ι ℝ) = v := (rfl)

/-- Differential of `entrywiseExp` at `0 : Matrix ι ι ℝ` maps `B` to
`groupLieAlgebraEquivMatrix.symm B`. -/
@[simp]
theorem mfderiv_entrywiseExp_zero {ι : Type*} [Fintype ι] (B : Matrix ι ι ℝ) :
    mfderiv 𝓘(ℝ, Matrix ι ι ℝ) 𝓘(ℝ, Matrix ι ι ℝ) (entrywiseExp (ι := ι)) 0 B =
      groupLieAlgebraEquivMatrix.symm B := by
  rw [(hasMFDerivAt_entrywiseExp (ι := ι) 0).mfderiv]
  rfl

private theorem hasMFDerivAt_entrywiseExp_smul {ι : Type*} [Fintype ι] (B : Matrix ι ι ℝ)
    (t : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix ι ι ℝ) (fun s : ℝ ↦ entrywiseExp (s • B)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight B) := by
  refine ⟨(entrywiseLogFrobHomeomorph.symm.continuous.comp
    (continuous_id.smul continuous_const)).continuousAt, ?_⟩
  have hcomp : writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix ι ι ℝ) t
      (fun s : ℝ ↦ entrywiseExp (s • B)) = fun s : ℝ ↦ s • B := by
    ext s i j
    simp [writtenInExtChartAt, entrywiseLogFrobHomeomorph, entrywiseLogHomeomorph,
      entrywiseLog, entrywiseExp]
  rw [hcomp, show (extChartAt 𝓘(ℝ, ℝ) t t) = t by simp]
  change HasFDerivWithinAt (fun s : ℝ ↦ s • B) ((ContinuousLinearMap.id ℝ ℝ).smulRight B)
    (Set.range 𝓘(ℝ, ℝ)) t
  exact ((hasFDerivAt_id (𝕜 := ℝ) t).smul_const B).hasFDerivWithinAt

/-- Manifold derivative of the one-parameter curve `t ↦ entrywiseExp (t • B)` at `t = 0` equals
`groupLieAlgebraEquivMatrix.symm B` in the tangent direction `1`. -/
theorem hasMFDerivAt_entrywiseExp_smul_zero {ι : Type*} [Fintype ι] (B : Matrix ι ι ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix ι ι ℝ) (fun t : ℝ ↦ entrywiseExp (t • B)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (groupLieAlgebraEquivMatrix.symm B)) :=
  hasMFDerivAt_entrywiseExp_smul B 0

private theorem mulInvariantVectorField_eq {ι : Type*} [Fintype ι]
    (v : GroupLieAlgebra 𝓘(ℝ, Matrix ι ι ℝ) (PosMatrix ι)) (g : PosMatrix ι) :
    mulInvariantVectorField v g = v := by
  rw [mulInvariantVectorField]
  have hmul : (fun x : PosMatrix ι ↦ g * x) =
      entrywiseExp ∘ (fun B : Matrix ι ι ℝ ↦ entrywiseLog g + B) ∘ entrywiseLog := by
    ext x i j
    simp [Matrix.hadamard_apply]
  rw [hmul]
  have ha : HasMFDerivAt 𝓘(ℝ, Matrix ι ι ℝ) 𝓘(ℝ, Matrix ι ι ℝ)
      (fun B : Matrix ι ι ℝ ↦ entrywiseLog g + B) (entrywiseLog 1)
      (ContinuousLinearMap.id ℝ _) := by
    have hfd : HasFDerivAt (fun B : Matrix ι ι ℝ ↦ entrywiseLog g + B)
        (ContinuousLinearMap.id ℝ _) (entrywiseLog 1) :=
      ((hasFDerivAt_const (entrywiseLog g) _).add (hasFDerivAt_id _)).congr_fderiv (by simp)
    exact hfd.hasMFDerivAt
  have h1 := ha.comp 1 (hasMFDerivAt_entrywiseLog (1 : PosMatrix ι))
  have h2 := ((hasMFDerivAt_entrywiseExp (entrywiseLog g + entrywiseLog 1)).comp 1 h1).mfderiv
  change (mfderiv 𝓘(ℝ, Matrix ι ι ℝ) 𝓘(ℝ, Matrix ι ι ℝ)
    (entrywiseExp ∘ (fun B ↦ entrywiseLog g + B) ∘ entrywiseLog) 1) v = v
  rw [h2]
  rfl

/-- `TauCeti`'s tangent-space exponential `mulInvariantExp` on `PosMatrix ι` coincides with
`entrywiseExp ∘ groupLieAlgebraEquivMatrix`. -/
theorem mulInvariantExp_eq_entrywiseExp {ι : Type*} [Fintype ι]
    (v : GroupLieAlgebra 𝓘(ℝ, Matrix ι ι ℝ) (PosMatrix ι)) :
    mulInvariantExp v = entrywiseExp (groupLieAlgebraEquivMatrix v) := by
  rw [mulInvariantExp_eq_mulInvariantIntegralCurve]
  let B : Matrix ι ι ℝ := groupLieAlgebraEquivMatrix v
  have hcurve : (fun t : ℝ ↦ entrywiseExp (t • B)) = mulInvariantIntegralCurve v 1 := by
    apply eq_mulInvariantIntegralCurve v 1
    · ext i j; simp
    · intro t
      rw [mulInvariantVectorField_eq]
      exact hasMFDerivAt_entrywiseExp_smul B t
  have h1 := congrFun hcurve 1
  simp only [one_smul] at h1
  exact h1.symm

/-- `TauCeti`'s derivation-based Lie exponential `lieExp` on `PosMatrix ι` coincides with
`entrywiseExp` after evaluating the left-invariant derivation at the identity. -/
theorem lieExp_eq_entrywiseExp {ι : Type*} [Fintype ι]
    (X : LeftInvariantDerivation 𝓘(ℝ, Matrix ι ι ℝ) (PosMatrix ι)) :
    lieExp X =
      entrywiseExp
        (groupLieAlgebraEquivMatrix
          (leftInvariantDerivationEquivGroupLieAlgebra (I := 𝓘(ℝ, Matrix ι ι ℝ))
            BoundarylessManifold.isInteriorPoint X)) := by
  rw [lieExp_eq_mulInvariantExp]
  exact mulInvariantExp_eq_entrywiseExp _

end ScopedManifold

/-- Derivative of the coerced one-parameter curve `t ↦ (entrywiseExp (t • B) : Matrix ι ι ℝ)`
at time `t₀`. -/
theorem hasDerivAt_entrywiseExp_smul {ι : Type*} (B : Matrix ι ι ℝ) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (entrywiseExp (t • B) : Matrix ι ι ℝ))
      ((entrywiseExp (t₀ • B) : Matrix ι ι ℝ) ⊙ B) t₀ := by
  rw [HasDerivAt, HasDerivAtFilter, hasFDerivAtFilter_iff_isLittleOTVS]
  refine Asymptotics.isLittleOTVS_pi.mpr fun i ↦ Asymptotics.isLittleOTVS_pi.mpr fun j ↦ ?_
  have hmul : HasDerivAt (fun t : ℝ ↦ t * B i j) (B i j) t₀ := by
    simpa using (hasDerivAt_id t₀).mul_const (B i j)
  have hd := (Real.hasDerivAt_exp (t₀ * B i j)).comp t₀ hmul
  rw [HasDerivAt, HasDerivAtFilter, hasFDerivAtFilter_iff_isLittleOTVS] at hd
  simpa only [Matrix.sub_apply, ContinuousLinearMap.toSpanSingleton_apply, Matrix.smul_apply,
    smul_eq_mul, coe_entrywiseExp, Matrix.of_apply, Matrix.hadamard_apply,
    Function.comp_apply] using hd

/-- At `t = 0`, the derivative of `t ↦ (entrywiseExp (t • B) : Matrix ι ι ℝ)` equals `B`. -/
theorem hasDerivAt_entrywiseExp_smul_zero {ι : Type*} (B : Matrix ι ι ℝ) :
    HasDerivAt (fun t : ℝ ↦ (entrywiseExp (t • B) : Matrix ι ι ℝ)) B 0 := by
  convert hasDerivAt_entrywiseExp_smul B 0 using 1
  ext i j
  simp [Matrix.hadamard_apply]

end ManifoldLieGroupAndAlgebra

/-! ### 3. Concrete `Fin 2` witnesses -/

section Witnesses

/-- Nontriviality of `2 × 2` entrywise strictly positive real matrices. -/
theorem nontrivial_finTwo : Nontrivial (PosMatrix (Fin 2)) :=
  inferInstance

/-- First explicit `2 × 2` positive matrix witness `[[2, 3], [5, 7]]`. -/
def witnessTwoA : PosMatrix (Fin 2) :=
  ⟨Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 2
    | 0, 1 => 3
    | 1, 0 => 5
    | 1, 1 => 7,
   fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num⟩

/-- Second explicit `2 × 2` positive matrix witness `[[11, 13], [17, 19]]`. -/
def witnessTwoB : PosMatrix (Fin 2) :=
  ⟨Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 11
    | 0, 1 => 13
    | 1, 0 => 17
    | 1, 1 => 19,
   fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num⟩

/-- Explicit Hadamard product evaluation on `Fin 2`:
`[[2, 3], [5, 7]] ⊙ [[11, 13], [17, 19]] = [[22, 39], [85, 133]]`. -/
theorem witnessTwo_hadamard_eq :
    witnessTwoA * witnessTwoB =
      ⟨Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 22
        | 0, 1 => 39
        | 1, 0 => 85
        | 1, 1 => 133,
       fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num⟩ := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [witnessTwoA, witnessTwoB, Matrix.hadamard_apply]

/-- Ordinary matrix multiplication `matrixMul` on `PosMatrix (Fin 2)` is non-commutative,
contrasting with the commutative Hadamard product. -/
theorem witnessTwo_matrixMul_ne_comm :
    witnessTwoA.matrixMul witnessTwoB ≠ witnessTwoB.matrixMul witnessTwoA := by
  intro h
  have h00 := congrFun (congrFun (congrArg PosMatrix.val h) 0) 0
  norm_num [witnessTwoA, witnessTwoB, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Explicit log-Frobenius distance evaluation on `Fin 2`: the diagonal exponential matrix
`entrywiseExp (diag (3, 4))` sits at distance `5` from the Hadamard identity `1`. -/
theorem dist_witnessTwo_eq_five :
    dist (entrywiseExp (Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => 3
      | 0, 1 => 0
      | 1, 0 => 0
      | 1, 1 => 4)) 1 = 5 := by
  rw [dist_one_right]
  simp only [coe_entrywiseExp, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue,
    Real.log_exp]
  rw [show (3 : ℝ) ^ 2 + 0 ^ 2 + (0 ^ 2 + 4 ^ 2) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

end Witnesses

end PosMatrix

end Matrix

end PaperLib
