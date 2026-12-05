/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.FieldTheory.IsAlgClosed.AlgebraicSubfields
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Topology.Algebra.PontryaginDual

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.MetricSpace.Closeds
import TauCeti.Analysis.Fourier.Pontryagin.Continuity
import TauCeti.Analysis.Fourier.Pontryagin.Uniqueness

/-!
# Pontryagin Dual of the Discrete Algebraic Plane and Euclidean Characters

This module develops the Pontryagin dual `AlgebraicPlanarDual` of the discrete additive group
`DiscreteAlgPlanar` of complex algebraic numbers, together with its Haar probability measure,
Euclidean character embedding, algebraic rotation action, and sharpness counterexamples:

- `DiscreteAlgPlanar` and `AlgebraicPlanarDual`: the compact Polish dual group of the discrete
  complex algebraic subfield, with scoped Borel measurable structure.
- `algebraicDualHaar`, `integral_eval_algebraicDualHaar_eq_zero`: normalized Haar probability
  measure and character orthogonality on nonzero algebraic numbers.
- `euclideanPlanarChar`, `euclideanPlanarCharSet`, `measurableSet_euclideanPlanarCharSet`,
  `mem_euclideanPlanarCharSet_iff_continuous`: the $K_\sigma$ locus of Euclidean characters and its
  characterization via Euclidean continuity.
- `algebraicCircleMulEquiv`, `IsAlgebraicRotationInvariant`,
  `isAlgebraicRotationInvariant_algebraicDualHaar`, `algebraicDualHaar_euclideanPlanarCharSet`:
  algebraic rotation invariance and nullity of the Euclidean character locus under Haar measure.
- `not_eq_algebraicDualHaar_dirac_one`, `imaginaryAxisDualHaar`,
  `not_isAlgebraicRotationInvariant_imaginaryAxisDualHaar`,
  `not_eq_algebraicDualHaar_imaginaryAxisDualHaar`: sharpness counterexamples showing that neither
  rotation invariance nor Haar-nullity of the Euclidean character locus alone forces equality with
  `algebraicDualHaar`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory PaperLib.FieldTheory Polynomial Set TopologicalSpace
open scoped ENNReal NNReal Pointwise Real Topology

namespace PaperLib.Analysis.Fourier

/-! ### 1. Discrete algebraic plane and its Pontryagin dual -/

/-- Discrete additive group wrapper around `complexAlgebraicSubfield`, equipping the planar
algebraic field $\mathbb{C}_{\mathrm{alg}}$ with the discrete topology so that its Pontryagin dual
is compact and Polish. -/
structure DiscreteAlgPlanar where
  /-- Constructor wrapping an element of `complexAlgebraicSubfield`. -/
  ofAlg ::
  /-- Underlying complex algebraic number in `complexAlgebraicSubfield`. -/
  toAlg : complexAlgebraicSubfield

namespace DiscreteAlgPlanar

@[ext]
theorem ext {x y : DiscreteAlgPlanar} (h : x.toAlg = y.toAlg) : x = y := by
  cases x; cases y; congr

instance instAdd : Add DiscreteAlgPlanar := ⟨fun x y ↦ ⟨x.toAlg + y.toAlg⟩⟩

instance instZero : Zero DiscreteAlgPlanar := ⟨⟨0⟩⟩

instance instNeg : Neg DiscreteAlgPlanar := ⟨fun x ↦ ⟨-x.toAlg⟩⟩

instance instSub : Sub DiscreteAlgPlanar := ⟨fun x y ↦ ⟨x.toAlg - y.toAlg⟩⟩

instance instNSMul : SMul ℕ DiscreteAlgPlanar := ⟨fun n x ↦ ⟨n • x.toAlg⟩⟩

instance instZSMul : SMul ℤ DiscreteAlgPlanar := ⟨fun n x ↦ ⟨n • x.toAlg⟩⟩

/-- Additive commutative group structure inherited from `complexAlgebraicSubfield`. -/
instance instAddCommGroup : AddCommGroup DiscreteAlgPlanar :=
  Function.Injective.addCommGroup DiscreteAlgPlanar.toAlg (fun _ _ ↦ ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp, grind =] theorem toAlg_zero : (0 : DiscreteAlgPlanar).toAlg = 0 := rfl

@[simp, grind =] theorem toAlg_add (x y : DiscreteAlgPlanar) :
    (x + y).toAlg = x.toAlg + y.toAlg := rfl

@[simp, grind =] theorem toAlg_neg (x : DiscreteAlgPlanar) : (-x).toAlg = -x.toAlg := rfl

@[simp, grind =] theorem toAlg_sub (x y : DiscreteAlgPlanar) :
    (x - y).toAlg = x.toAlg - y.toAlg := rfl

@[simp, grind =] theorem ofAlg_zero : ofAlg 0 = 0 := rfl

@[simp, grind =] theorem ofAlg_add (x y : complexAlgebraicSubfield) :
    ofAlg (x + y) = ofAlg x + ofAlg y := rfl

@[simp, grind =] theorem ofAlg_neg (x : complexAlgebraicSubfield) :
    ofAlg (-x) = -ofAlg x := rfl

/-- Discrete topology on `DiscreteAlgPlanar`. -/
instance instTopologicalSpace : TopologicalSpace DiscreteAlgPlanar := ⊥

/-- `DiscreteAlgPlanar` carries the discrete topology. -/
instance instDiscreteTopology : DiscreteTopology DiscreteAlgPlanar := ⟨rfl⟩

/-- `DiscreteAlgPlanar` is a topological additive group under the discrete topology. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup DiscreteAlgPlanar where
  continuous_add := continuous_of_discreteTopology
  continuous_neg := continuous_of_discreteTopology

/-- `DiscreteAlgPlanar` is countable. -/
instance instCountable : Countable DiscreteAlgPlanar :=
  Function.Injective.countable (f := DiscreteAlgPlanar.toAlg) fun _ _ ↦ ext

/-- `DiscreteAlgPlanar` is second-countable since it is countable and discrete. -/
instance instSecondCountableTopology : SecondCountableTopology DiscreteAlgPlanar :=
  DiscreteTopology.secondCountableTopology_of_countable

/-- `Multiplicative DiscreteAlgPlanar` is countable. -/
instance instCountableMultiplicative : Countable (Multiplicative DiscreteAlgPlanar) :=
  Function.Injective.countable (f := Multiplicative.toAdd) Multiplicative.toAdd.injective

/-- `Multiplicative DiscreteAlgPlanar` is second-countable. -/
instance instSecondCountableTopologyMultiplicative :
    SecondCountableTopology (Multiplicative DiscreteAlgPlanar) :=
  DiscreteTopology.secondCountableTopology_of_countable

end DiscreteAlgPlanar

/-- The compact Polish Pontryagin dual $\widehat{\mathbb{C}_{\mathrm{alg}}}$ of the discrete
additive planar algebraic group `DiscreteAlgPlanar`. -/
abbrev AlgebraicPlanarDual : Type :=
  PontryaginDual (Multiplicative DiscreteAlgPlanar)

namespace AlgebraicPlanarDual

/-- Borel measurable space on `AlgebraicPlanarDual` induced by its compact-open topology. -/
scoped instance instMeasurableSpace : MeasurableSpace AlgebraicPlanarDual :=
  borel AlgebraicPlanarDual

/-- `AlgebraicPlanarDual` is a `BorelSpace` with respect to its compact-open topology. -/
scoped instance instBorelSpace : BorelSpace AlgebraicPlanarDual where
  measurable_eq := rfl

@[ext]
theorem ext {d₁ d₂ : AlgebraicPlanarDual}
    (h : ∀ z : DiscreteAlgPlanar, d₁ (Multiplicative.ofAdd z) = d₂ (Multiplicative.ofAdd z)) :
    d₁ = d₂ := PontryaginDual.ext fun g ↦ h g.toAdd

@[simp] theorem one_apply (g : Multiplicative DiscreteAlgPlanar) :
    (1 : AlgebraicPlanarDual) g = 1 := rfl

@[simp] theorem mul_apply (d₁ d₂ : AlgebraicPlanarDual) (g : Multiplicative DiscreteAlgPlanar) :
    (d₁ * d₂) g = d₁ g * d₂ g := rfl

@[simp] theorem inv_apply (d : AlgebraicPlanarDual) (g : Multiplicative DiscreteAlgPlanar) :
    d⁻¹ g = (d g)⁻¹ := rfl

/-- Evaluation at a group element is continuous on `AlgebraicPlanarDual`. -/
theorem continuous_eval (g : Multiplicative DiscreteAlgPlanar) :
    Continuous (fun d : AlgebraicPlanarDual ↦ d g) :=
  continuous_eval_const (F := Multiplicative DiscreteAlgPlanar →ₜ* Circle) g

end AlgebraicPlanarDual

open scoped AlgebraicPlanarDual

/-! ### 2. Haar measure, Euclidean characters, and algebraic rotation action -/

/-- Normalized Haar probability measure on `AlgebraicPlanarDual`. -/
def algebraicDualHaar : Measure AlgebraicPlanarDual := Measure.haarMeasure ⊤

/-- `algebraicDualHaar` is left-multiplication invariant. -/
instance instIsMulLeftInvariantAlgebraicDualHaar : algebraicDualHaar.IsMulLeftInvariant :=
  Measure.isMulLeftInvariant_haarMeasure ⊤

/-- `algebraicDualHaar` is a Haar measure on `AlgebraicPlanarDual`. -/
instance instIsHaarMeasureAlgebraicDualHaar : algebraicDualHaar.IsHaarMeasure :=
  Measure.isHaarMeasure_haarMeasure ⊤

/-- `algebraicDualHaar` is a probability measure on `AlgebraicPlanarDual`. -/
instance instIsProbabilityMeasureAlgebraicDualHaar : IsProbabilityMeasure algebraicDualHaar where
  measure_univ := by
    rw [← PositiveCompacts.coe_top (α := AlgebraicPlanarDual)]
    exact Measure.haarMeasure_self

/-- The continuous planar Euclidean character attached to $\xi \in \mathbb{R}^2$, sending
$z \in \mathbb{C}_{\mathrm{alg}}$ to $\exp(i(\xi_0 \mathrm{Re}(z) + \xi_1 \mathrm{Im}(z)))$ on
the unit circle. -/
def euclideanPlanarChar (ξ : EuclideanSpace ℝ (Fin 2)) : AlgebraicPlanarDual :=
  (⟨{ toFun := fun g ↦
        Circle.exp (ξ 0 * (g.toAdd.toAlg : ℂ).re + ξ 1 * (g.toAdd.toAlg : ℂ).im)
      map_one' := by simp
      map_mul' := fun g₁ g₂ ↦ by
        simp only [toAdd_mul, DiscreteAlgPlanar.toAlg_add, Subfield.coe_add, Complex.add_re,
          Complex.add_im, ← Circle.exp_add]
        congr 1; ring },
    continuous_of_discreteTopology⟩ : Multiplicative DiscreteAlgPlanar →ₜ* Circle)

@[simp, grind =]
theorem euclideanPlanarChar_apply (ξ : EuclideanSpace ℝ (Fin 2)) (z : DiscreteAlgPlanar) :
    euclideanPlanarChar ξ (Multiplicative.ofAdd z) =
      Circle.exp (ξ 0 * (z.toAlg : ℂ).re + ξ 1 * (z.toAlg : ℂ).im) := by
  unfold euclideanPlanarChar; rfl

/-- Character orthogonality for `algebraicDualHaar`: the integral of evaluation at any nonzero
element of `DiscreteAlgPlanar` vanishes. -/
theorem integral_eval_algebraicDualHaar_eq_zero {z : DiscreteAlgPlanar} (hz : z ≠ 0) :
    ∫ d : AlgebraicPlanarDual, (d (Multiplicative.ofAdd z) : ℂ) ∂algebraicDualHaar = 0 := by
  let w : ℂ := (z.toAlg : ℂ)
  have hw : w ≠ 0 := fun h0 ↦ hz (DiscreteAlgPlanar.ext (Subtype.ext h0))
  have hnorm_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
  let ξ : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![Real.pi * w.re / ‖w‖ ^ 2, Real.pi * w.im / ‖w‖ ^ 2]
  let a : AlgebraicPlanarDual := euclideanPlanarChar ξ
  have haz : (a (Multiplicative.ofAdd z) : ℂ) = -1 := by
    have hdot : ξ 0 * w.re + ξ 1 * w.im = Real.pi := by
      simp only [ξ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hre_im : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      field_simp [hnorm_sq_pos.ne']; linarith
    change (euclideanPlanarChar ξ (Multiplicative.ofAdd z) : ℂ) = -1
    rw [euclideanPlanarChar_apply]
    change (Circle.exp (ξ 0 * w.re + ξ 1 * w.im) : ℂ) = -1
    rw [hdot, Circle.coe_exp, Complex.exp_pi_mul_I]
  set I := ∫ d : AlgebraicPlanarDual, (d (Multiplicative.ofAdd z) : ℂ) ∂algebraicDualHaar
  have hshift : I = -I := by
    calc
      I = ∫ d : AlgebraicPlanarDual, ((a * d) (Multiplicative.ofAdd z) : ℂ) ∂algebraicDualHaar :=
        (integral_mul_left_eq_self
          (fun d : AlgebraicPlanarDual ↦ (d (Multiplicative.ofAdd z) : ℂ)) a).symm
      _ = ∫ d : AlgebraicPlanarDual,
            (a (Multiplicative.ofAdd z) : ℂ) * (d (Multiplicative.ofAdd z) : ℂ)
              ∂algebraicDualHaar := by congr with d
      _ = (a (Multiplicative.ofAdd z) : ℂ) * I := integral_const_mul _ _
      _ = -I := by rw [haz, neg_one_mul]
  have h2I : (2 : ℂ) * I = 0 := by
    calc (2 : ℂ) * I = I + I := two_mul I
      _ = -I + I := by nth_rw 1 [hshift]
      _ = 0 := neg_add_cancel I
  exact (mul_eq_zero.mp h2I).resolve_left two_ne_zero

/-- The map `euclideanPlanarChar` is continuous from `EuclideanSpace ℝ (Fin 2)` into
`AlgebraicPlanarDual`. -/
theorem continuous_euclideanPlanarChar : Continuous euclideanPlanarChar := by
  refine ContinuousMonoidHom.continuous_of_continuous_uncurry _ ?_
  rw [continuous_prod_of_discrete_right]
  intro g
  change Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦
    Circle.exp (ξ 0 * (g.toAdd.toAlg : ℂ).re + ξ 1 * (g.toAdd.toAlg : ℂ).im)
  have h0 : Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ξ 0 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have h1 : Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ξ 1 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  exact Circle.exp.continuous.comp ((h0.mul continuous_const).add (h1.mul continuous_const))

/-- `euclideanPlanarChar` is injective because `realAlgebraicSubfield` is dense in `ℝ` (in
particular containing arbitrarily small nonzero rationals). -/
theorem euclideanPlanarChar_injective : Function.Injective euclideanPlanarChar := by
  intro ξ η hξη
  have hcoord (b : Bool) : (if b then ξ 1 else ξ 0) = (if b then η 1 else η 0) := by
    by_contra hne
    let δ : ℝ := (if b then ξ 1 else ξ 0) - (if b then η 1 else η 0)
    have hδ : δ ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨N, hN⟩ := exists_nat_gt (|δ| / Real.pi)
    let q : ℚ := (N + 1 : ℚ)⁻¹
    have hq_pos : (0 : ℝ) < (q : ℝ) := by dsimp [q]; positivity
    have hq_alg : ((q : ℝ) : ℂ) ∈ complexAlgebraicSubfield :=
      mem_complexAlgebraicSubfield_iff.mpr (by simpa using isAlgebraic_ratCast ℚ q)
    let z : DiscreteAlgPlanar :=
      if b then ⟨⟨((q : ℝ) : ℂ) * Complex.I, mul_mem hq_alg I_mem_complexAlgebraicSubfield⟩⟩
      else ⟨⟨((q : ℝ) : ℂ), hq_alg⟩⟩
    have heval := DFunLike.congr_fun hξη (Multiplicative.ofAdd z)
    change euclideanPlanarChar ξ (Multiplicative.ofAdd z) =
      euclideanPlanarChar η (Multiplicative.ofAdd z) at heval
    rw [euclideanPlanarChar_apply, euclideanPlanarChar_apply, Circle.exp_eq_exp] at heval
    obtain ⟨m, hm⟩ := heval
    have hdiff : δ * (q : ℝ) = m * (2 * Real.pi) := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, z, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, add_zero, δ] at hm ⊢; linarith
      · simp only [↓reduceIte, z, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
          sub_self, add_zero, zero_add, δ] at hm ⊢
        linarith
    have habs_lt : |δ * (q : ℝ)| < Real.pi := by
      rw [abs_mul, abs_of_pos hq_pos]
      have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hq_eq : (q : ℝ) = 1 / ((N : ℝ) + 1) := by dsimp [q]; push_cast; ring
      rw [hq_eq, mul_one_div, div_lt_iff₀ hNpos]
      linarith [(div_lt_iff₀' Real.pi_pos).mp hN, Real.pi_pos]
    have hm0 : m = 0 := by
      by_contra hm_ne
      have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm_ne
      have hge : 2 * Real.pi ≤ |δ * (q : ℝ)| := by
        rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        nlinarith [Real.pi_pos]
      linarith [Real.pi_pos]
    rw [hm0, Int.cast_zero, zero_mul] at hdiff
    exact mul_ne_zero hδ hq_pos.ne' hdiff
  ext i; fin_cases i
  · simpa using hcoord false
  · simpa using hcoord true

/-- The subset of `AlgebraicPlanarDual` consisting of Euclidean characters
`euclideanPlanarChar ξ` for `ξ ∈ ℝ²`. -/
def euclideanPlanarCharSet : Set AlgebraicPlanarDual := Set.range euclideanPlanarChar

theorem euclideanPlanarCharSet_def : euclideanPlanarCharSet = Set.range euclideanPlanarChar := by
  unfold euclideanPlanarCharSet; rfl

@[grind =]
theorem mem_euclideanPlanarCharSet_iff {d : AlgebraicPlanarDual} :
    d ∈ euclideanPlanarCharSet ↔ ∃ ξ : EuclideanSpace ℝ (Fin 2), euclideanPlanarChar ξ = d := by
  unfold euclideanPlanarCharSet; exact Iff.rfl

private theorem euclideanPlanarCharSet_eq_iUnion_closedBall :
    euclideanPlanarCharSet =
      ⋃ N : ℕ, euclideanPlanarChar '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (N : ℝ) := by
  ext d
  simp only [euclideanPlanarCharSet, Set.mem_range, Set.mem_iUnion, Set.mem_image,
    Metric.mem_closedBall, dist_zero_right]
  exact ⟨fun ⟨ξ, hξ⟩ ↦ let ⟨N, hN⟩ := exists_nat_ge ‖ξ‖; ⟨N, ξ, hN, hξ⟩,
    fun ⟨_, ξ, _, hξ⟩ ↦ ⟨ξ, hξ⟩⟩

/-- `euclideanPlanarCharSet` is a Borel measurable ($K_\sigma$) subset of `AlgebraicPlanarDual`. -/
theorem measurableSet_euclideanPlanarCharSet : MeasurableSet euclideanPlanarCharSet := by
  rw [euclideanPlanarCharSet_eq_iUnion_closedBall]
  exact MeasurableSet.iUnion fun N ↦
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (N : ℝ)).image
      continuous_euclideanPlanarChar).isClosed.measurableSet

/-- Every continuous group homomorphism `ℝ → Circle` is of the form `t ↦ Circle.exp (ω * t)`. -/
private theorem exists_freq_of_continuous_real_char (χ : ℝ → Circle) (hχ_cont : Continuous χ)
    (hχ_zero : χ 0 = 1) (hχ_add : ∀ s t : ℝ, χ (s + t) = χ s * χ t) :
    ∃ ω : ℝ, ∀ t : ℝ, χ t = Circle.exp (ω * t) := by
  have hnhds : Circle.centeredArc (Real.pi / 2) ∈ 𝓝 (χ 0) := by
    rw [hχ_zero]
    refine (Circle.isOpen_centeredArc (Real.pi / 2)).mem_nhds ?_
    rw [Circle.mem_centeredArc (by linarith [Real.pi_pos])]; simp [Real.pi_pos]
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.mem_nhds_iff.mp (hχ_cont.continuousAt.preimage_mem_nhds hnhds)
  let t₀ : ℝ := δ / 2
  have ht₀_pos : 0 < t₀ := half_pos hδ
  have ht₀_arc (s : ℝ) (hs : |s| ≤ t₀) : |Complex.arg (χ s : ℂ)| < Real.pi / 2 := by
    have hmem : s ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hs.trans_lt (half_lt_self hδ)
    have hpre : χ s ∈ Circle.centeredArc (Real.pi / 2) := hball hmem
    exact (Circle.mem_centeredArc (by linarith [Real.pi_pos])).mp hpre
  let ω : ℝ := Complex.arg (χ t₀ : ℂ) / t₀
  have hdyadic_unit : ∀ k : ℕ, χ (t₀ / 2 ^ k) = Circle.exp (ω * (t₀ / 2 ^ k)) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, div_one]
      rw [div_mul_cancel₀ _ ht₀_pos.ne', Circle.exp_arg]
    | succ k ih =>
      have hpow_pos : (0 : ℝ) < 2 ^ (k + 1) := by positivity
      have harg_lhs : |Complex.arg (χ (t₀ / 2 ^ (k + 1)) : ℂ)| < Real.pi / 2 :=
        ht₀_arc _ <| by
          rw [abs_of_pos (div_pos ht₀_pos hpow_pos)]
          exact div_le_self ht₀_pos.le (one_le_pow₀ one_le_two)
      have hω_le : |ω * (t₀ / 2 ^ (k + 1))| < Real.pi / 2 := by
        have hωt₀ : |ω * t₀| < Real.pi / 2 := by
          rw [div_mul_cancel₀ _ ht₀_pos.ne']; exact ht₀_arc t₀ (by rw [abs_of_pos ht₀_pos])
        rw [show ω * (t₀ / 2 ^ (k + 1)) = (ω * t₀) / 2 ^ (k + 1) by ring,
          abs_div, abs_of_pos hpow_pos]
        exact (div_le_self (abs_nonneg _) (one_le_pow₀ one_le_two)).trans_lt hωt₀
      have hsq : χ (t₀ / 2 ^ (k + 1)) * χ (t₀ / 2 ^ (k + 1)) =
          Circle.exp (ω * (t₀ / 2 ^ (k + 1))) * Circle.exp (ω * (t₀ / 2 ^ (k + 1))) := by
        rw [← hχ_add, ← Circle.exp_add,
          show t₀ / 2 ^ (k + 1) + t₀ / 2 ^ (k + 1) = t₀ / 2 ^ k by rw [pow_succ]; ring,
          show ω * (t₀ / 2 ^ (k + 1)) + ω * (t₀ / 2 ^ (k + 1)) = ω * (t₀ / 2 ^ k) by
            rw [pow_succ]; ring,
          ih]
      have h2θ : Circle.exp (2 * Complex.arg (χ (t₀ / 2 ^ (k + 1)) : ℂ)) =
          Circle.exp (2 * (ω * (t₀ / 2 ^ (k + 1)))) := by
        rw [two_mul, two_mul, Circle.exp_add, Circle.exp_add, Circle.exp_arg, hsq]
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h2θ
      have habs_diff :
          |2 * Complex.arg (χ (t₀ / 2 ^ (k + 1)) : ℂ) - 2 * (ω * (t₀ / 2 ^ (k + 1)))| <
            2 * Real.pi := by
        have htri := abs_sub_le (2 * Complex.arg (χ (t₀ / 2 ^ (k + 1)) : ℂ)) 0
          (2 * (ω * (t₀ / 2 ^ (k + 1))))
        rw [sub_zero, zero_sub, abs_neg] at htri
        have h1 : |2 * Complex.arg (χ (t₀ / 2 ^ (k + 1)) : ℂ)| < Real.pi := by
          rw [abs_mul, abs_of_pos two_pos]; linarith
        have h2 : |2 * (ω * (t₀ / 2 ^ (k + 1)))| < Real.pi := by
          rw [abs_mul, abs_of_pos two_pos]; linarith
        linarith
      have hm0 : m = 0 := by
        by_contra hm_ne
        have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm_ne
        have hsub : 2 * Complex.arg (χ (t₀ / 2 ^ (k + 1)) : ℂ) -
            2 * (ω * (t₀ / 2 ^ (k + 1))) = m * (2 * Real.pi) := by linarith
        have hge : 2 * Real.pi ≤ |m * (2 * Real.pi)| := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]; nlinarith [Real.pi_pos]
        linarith [hsub ▸ habs_diff]
      rw [hm0] at hm
      rw [← Circle.exp_arg (χ (t₀ / 2 ^ (k + 1))),
        show Complex.arg (χ (t₀ / 2 ^ (k + 1)) : ℂ) = ω * (t₀ / 2 ^ (k + 1)) by linarith]
  have hdyadic_nat (k n : ℕ) : χ (n * (t₀ / 2 ^ k)) = Circle.exp (ω * (n * (t₀ / 2 ^ k))) := by
    induction n with
    | zero => simp [hχ_zero]
    | succ n ih =>
      push_cast; rw [add_mul, one_mul, hχ_add, ih, hdyadic_unit k, ← Circle.exp_add]; congr 1; ring
  have hdyadic_int (k : ℕ) (m : ℤ) :
      χ (m * (t₀ / 2 ^ k)) = Circle.exp (ω * (m * (t₀ / 2 ^ k))) := by
    rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
    · simpa using hdyadic_nat k n
    · have hneg : χ (-(n * (t₀ / 2 ^ k))) = (χ (n * (t₀ / 2 ^ k)))⁻¹ :=
        mul_left_cancel (a := χ (n * (t₀ / 2 ^ k)))
          (by rw [← hχ_add, add_neg_cancel, hχ_zero, mul_inv_cancel])
      push_cast; rw [neg_mul, hneg, hdyadic_nat k n, ← Circle.exp_neg]; congr 1; ring
  refine ⟨ω, fun t ↦ ?_⟩
  have hclosed_t : IsClosed {s : ℝ | χ s = Circle.exp (ω * s)} :=
    isClosed_eq hχ_cont (Circle.exp.continuous.comp (continuous_const.mul continuous_id))
  change t ∈ {s : ℝ | χ s = Circle.exp (ω * s)}
  rw [← hclosed_t.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (t₀ / ε)
  have h2k_gt : (k : ℝ) < 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
  have hstep_pos : 0 < t₀ / 2 ^ k := div_pos ht₀_pos (by positivity)
  have hstep_lt : t₀ / 2 ^ k < ε := by
    have hk_pos : (0 : ℝ) < k := lt_of_le_of_lt (div_nonneg ht₀_pos.le hε.le) hk
    exact (div_lt_div_of_pos_left ht₀_pos hk_pos h2k_gt).trans
      ((div_lt_iff₀ hk_pos).mpr (((div_lt_iff₀ hε).mp hk).trans_eq (mul_comm _ _)))
  let m : ℤ := ⌊t / (t₀ / 2 ^ k)⌋
  refine ⟨m * (t₀ / 2 ^ k), hdyadic_int k m, ?_⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ hstep_pos).mp (Int.floor_le _)))]
  linarith [(div_lt_iff₀ hstep_pos).mp (Int.lt_floor_add_one (t / (t₀ / 2 ^ k)))]

/-- A character `d : AlgebraicPlanarDual` belongs to `euclideanPlanarCharSet` if and only if
`z ↦ (d (ofAdd ⟨z⟩) : ℂ)` is continuous on `complexAlgebraicSubfield` equipped with the subspace
topology from `ℂ`. -/
theorem mem_euclideanPlanarCharSet_iff_continuous {d : AlgebraicPlanarDual} :
    d ∈ euclideanPlanarCharSet ↔
      Continuous (fun z : complexAlgebraicSubfield ↦
        (d (Multiplicative.ofAdd ⟨z⟩) : ℂ)) := by
  constructor
  · rintro ⟨ξ, rfl⟩
    have hcont_c : Continuous (fun w : ℂ ↦ (Circle.exp (ξ 0 * w.re + ξ 1 * w.im) : ℂ)) :=
      continuous_subtype_val.comp (Circle.exp.continuous.comp
        ((continuous_const.mul Complex.continuous_re).add
          (continuous_const.mul Complex.continuous_im)))
    exact hcont_c.comp continuous_subtype_val
  · intro hcont
    let φ : complexAlgebraicSubfield →+ Additive Circle :=
      { toFun := fun z ↦ Additive.ofMul (d (Multiplicative.ofAdd ⟨z⟩))
        map_zero' := by
          rw [show (⟨0⟩ : DiscreteAlgPlanar) = 0 from rfl, ofAdd_zero, map_one]; rfl
        map_add' := fun z₁ z₂ ↦ by
          rw [show (⟨z₁ + z₂⟩ : DiscreteAlgPlanar) = ⟨z₁⟩ + ⟨z₂⟩ from rfl,
            ofAdd_add, map_mul, ofMul_mul] }
    have hcont_circle : Continuous fun z : complexAlgebraicSubfield ↦
        d (Multiplicative.ofAdd ⟨z⟩) :=
      Topology.IsInducing.subtypeVal.continuous_iff.mpr hcont
    have huc_φ : UniformContinuous φ :=
      uniformContinuous_of_continuousAt_zero φ hcont_circle.continuousAt
    have huc_circle : UniformContinuous fun z : (complexAlgebraicSubfield : Set ℂ) ↦
        d (Multiplicative.ofAdd ⟨z⟩) := huc_φ
    let ψ_fun : ℂ → Circle := dense_complexAlgebraicSubfield.extend
      (fun z : (complexAlgebraicSubfield : Set ℂ) ↦ d (Multiplicative.ofAdd ⟨z⟩))
    have hcont_ψ : Continuous ψ_fun :=
      (dense_complexAlgebraicSubfield.uniformContinuous_extend huc_circle).continuous
    have hψ_eq (z : complexAlgebraicSubfield) :
        ψ_fun (z : ℂ) = d (Multiplicative.ofAdd ⟨z⟩) :=
      dense_complexAlgebraicSubfield.extend_of_ind huc_circle z
    have hψ_add (w₁ w₂ : ℂ) : ψ_fun (w₁ + w₂) = ψ_fun w₁ * ψ_fun w₂ := by
      have hclosed : IsClosed {p : ℂ × ℂ | ψ_fun (p.1 + p.2) = ψ_fun p.1 * ψ_fun p.2} :=
        isClosed_eq (hcont_ψ.comp (continuous_fst.add continuous_snd))
          ((hcont_ψ.comp continuous_fst).mul (hcont_ψ.comp continuous_snd))
      have hdense_prod :
          DenseRange (fun p : complexAlgebraicSubfield × complexAlgebraicSubfield ↦
            ((p.1 : ℂ), (p.2 : ℂ))) :=
        dense_complexAlgebraicSubfield.denseRange_val.prodMap
          dense_complexAlgebraicSubfield.denseRange_val
      refine DenseRange.induction_on hdense_prod
        (p := fun q ↦ ψ_fun (q.1 + q.2) = ψ_fun q.1 * ψ_fun q.2) (w₁, w₂) hclosed ?_
      rintro ⟨z₁, z₂⟩
      change ψ_fun (((z₁ + z₂ : complexAlgebraicSubfield) : ℂ)) = ψ_fun (z₁ : ℂ) * ψ_fun (z₂ : ℂ)
      rw [hψ_eq, hψ_eq, hψ_eq,
        show (⟨z₁ + z₂⟩ : DiscreteAlgPlanar) = ⟨z₁⟩ + ⟨z₂⟩ from rfl, ofAdd_add, map_mul]
    obtain ⟨ξ₀, hξ₀⟩ := exists_freq_of_continuous_real_char (fun t ↦ ψ_fun t)
      (hcont_ψ.comp Complex.continuous_ofReal) (by simpa using hψ_eq 0)
      (fun s t ↦ by push_cast; exact hψ_add _ _)
    obtain ⟨ξ₁, hξ₁⟩ := exists_freq_of_continuous_real_char (fun t ↦ ψ_fun ((t : ℂ) * Complex.I))
      (hcont_ψ.comp (Complex.continuous_ofReal.mul continuous_const)) (by simpa using hψ_eq 0)
      (fun s t ↦ by rw [show ((s + t : ℝ) : ℂ) * Complex.I = s * Complex.I + t * Complex.I by
        push_cast; ring]; exact hψ_add _ _)
    refine ⟨WithLp.toLp 2 ![ξ₀, ξ₁], AlgebraicPlanarDual.ext fun z ↦ ?_⟩
    rw [euclideanPlanarChar_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hsplit_z : (z.toAlg : ℂ) = ((z.toAlg : ℂ).re : ℂ) + ((z.toAlg : ℂ).im : ℂ) * Complex.I :=
      (Complex.re_add_im (z.toAlg : ℂ)).symm
    symm
    rw [← hψ_eq z.toAlg]
    nth_rw 1 [hsplit_z]
    rw [hψ_add, hξ₀, hξ₁, ← Circle.exp_add]

/-- Multiplication action of `AlgebraicCircle` on `AlgebraicPlanarDual`, defined by rotating the
algebraic planar argument: `(u • d) (ofAdd ⟨z⟩) = d (ofAdd ⟨u.toSubfield * z⟩)`. -/
instance instMulActionAlgebraicCircleAlgebraicPlanarDual :
    MulAction AlgebraicCircle AlgebraicPlanarDual where
  smul u d :=
    (⟨{ toFun := fun g ↦ d (Multiplicative.ofAdd ⟨u.toSubfield * g.toAdd.toAlg⟩)
        map_one' := by
          rw [toAdd_one, DiscreteAlgPlanar.toAlg_zero, mul_zero,
            show (⟨0⟩ : DiscreteAlgPlanar) = 0 from rfl, ofAdd_zero, map_one]
        map_mul' := fun g₁ g₂ ↦ by
          rw [toAdd_mul, DiscreteAlgPlanar.toAlg_add, mul_add,
            show (⟨u.toSubfield * g₁.toAdd.toAlg + u.toSubfield * g₂.toAdd.toAlg⟩ :
              DiscreteAlgPlanar) =
              ⟨u.toSubfield * g₁.toAdd.toAlg⟩ + ⟨u.toSubfield * g₂.toAdd.toAlg⟩ from rfl,
            ofAdd_add, map_mul] },
      continuous_of_discreteTopology⟩ : Multiplicative DiscreteAlgPlanar →ₜ* Circle)
  one_smul d := AlgebraicPlanarDual.ext fun z ↦ by
    change d (Multiplicative.ofAdd ⟨(1 : AlgebraicCircle).toSubfield * z.toAlg⟩) =
      d (Multiplicative.ofAdd z)
    rw [AlgebraicCircle.toSubfield_one, one_mul]
  mul_smul u v d := AlgebraicPlanarDual.ext fun z ↦ by
    change d (Multiplicative.ofAdd ⟨(u * v).toSubfield * z.toAlg⟩) =
      d (Multiplicative.ofAdd ⟨v.toSubfield * (u.toSubfield * z.toAlg)⟩)
    rw [AlgebraicCircle.toSubfield_mul, mul_comm u.toSubfield v.toSubfield, mul_assoc]

@[simp, grind =]
theorem algebraicCircle_smul_apply (u : AlgebraicCircle) (d : AlgebraicPlanarDual)
    (z : complexAlgebraicSubfield) :
    (u • d) (Multiplicative.ofAdd ⟨z⟩) =
      d (Multiplicative.ofAdd ⟨u.toSubfield * z⟩) := rfl

/-- For each `u : AlgebraicCircle`, the rotation map `d ↦ u • d` on `AlgebraicPlanarDual` is
continuous. -/
theorem continuous_algebraicCircle_smul (u : AlgebraicCircle) :
    Continuous (fun d : AlgebraicPlanarDual ↦ u • d) := by
  refine ContinuousMonoidHom.continuous_of_continuous_uncurry _ ?_
  rw [continuous_prod_of_discrete_right]
  intro g
  exact AlgebraicPlanarDual.continuous_eval
    (Multiplicative.ofAdd ⟨u.toSubfield * g.toAdd.toAlg⟩)

/-- For each `u : AlgebraicCircle`, rotation `d ↦ u • d` is a group automorphism (`MulEquiv`) of
`AlgebraicPlanarDual`. -/
@[expose]
def algebraicCircleMulEquiv (u : AlgebraicCircle) :
    AlgebraicPlanarDual ≃* AlgebraicPlanarDual where
  toFun d := u • d
  invFun d := u⁻¹ • d
  left_inv d := inv_smul_smul u d
  right_inv d := smul_inv_smul u d
  map_mul' _ _ := AlgebraicPlanarDual.ext fun _ ↦ rfl

@[simp, grind =]
theorem algebraicCircleMulEquiv_apply (u : AlgebraicCircle) (d : AlgebraicPlanarDual) :
    algebraicCircleMulEquiv u d = u • d := rfl

@[simp, grind =]
theorem algebraicCircleMulEquiv_symm (u : AlgebraicCircle) :
    (algebraicCircleMulEquiv u).symm = algebraicCircleMulEquiv u⁻¹ := by
  ext d z; rfl

/-- Algebraic rotation triggers dual rotation of Euclidean characters:
`u • euclideanPlanarChar ξ` is `euclideanPlanarChar` at the adjoint-rotated vector
`(ξ₀ Re u + ξ₁ Im u, -ξ₀ Im u + ξ₁ Re u)`. -/
theorem algebraicCircle_smul_euclideanPlanarChar (u : AlgebraicCircle)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    u • euclideanPlanarChar ξ =
      euclideanPlanarChar
        (WithLp.toLp 2 ![ξ 0 * (u : ℂ).re + ξ 1 * (u : ℂ).im,
          -ξ 0 * (u : ℂ).im + ξ 1 * (u : ℂ).re]) := by
  refine AlgebraicPlanarDual.ext fun z ↦ ?_
  rw [show z = ⟨z.toAlg⟩ from rfl, algebraicCircle_smul_apply,
    euclideanPlanarChar_apply, euclideanPlanarChar_apply]
  refine congrArg Circle.exp ?_
  simp only [Subfield.coe_mul, AlgebraicCircle.coe_toSubfield, Complex.mul_re, Complex.mul_im,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- A Borel measure `ν` on `AlgebraicPlanarDual` is invariant under the rotation action of
`AlgebraicCircle` if every `u : AlgebraicCircle` preserves `ν` under pushforward. -/
def IsAlgebraicRotationInvariant (ν : Measure AlgebraicPlanarDual) : Prop :=
  ∀ u : AlgebraicCircle, ν.map (u • ·) = ν

theorem isAlgebraicRotationInvariant_def (ν : Measure AlgebraicPlanarDual) :
    IsAlgebraicRotationInvariant ν = ∀ u : AlgebraicCircle, ν.map (u • ·) = ν := by
  unfold IsAlgebraicRotationInvariant; rfl

@[grind =]
theorem isAlgebraicRotationInvariant_iff {ν : Measure AlgebraicPlanarDual} :
    IsAlgebraicRotationInvariant ν ↔ ∀ u : AlgebraicCircle, ν.map (u • ·) = ν := by
  unfold IsAlgebraicRotationInvariant; exact Iff.rfl

/-! ### 3. Haar base properties and sharpness counterexamples -/

/-- Normalized Haar probability `algebraicDualHaar` is invariant under all `AlgebraicCircle`
rotations. -/
theorem isAlgebraicRotationInvariant_algebraicDualHaar :
    IsAlgebraicRotationInvariant algebraicDualHaar := fun u ↦
  ((algebraicCircleMulEquiv u).toMonoidHom.measurePreserving
    (show Continuous ⇑(algebraicCircleMulEquiv u).toMonoidHom from
      continuous_algebraicCircle_smul u)
    (algebraicCircleMulEquiv u).surjective rfl).map_eq

private def circleHaar : Measure Circle := Measure.haarMeasure ⊤

private instance : circleHaar.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure ⊤

private instance : IsProbabilityMeasure circleHaar where
  measure_univ := by
    rw [← PositiveCompacts.coe_top (α := Circle)]
    exact Measure.haarMeasure_self

private theorem map_toCircle_haarAddCircle :
    (@AddCircle.haarAddCircle (2 * Real.pi) ⟨by positivity⟩).map AddCircle.toCircle =
      circleHaar := by
  let hT : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  set μ : Measure Circle := (@AddCircle.haarAddCircle (2 * Real.pi) hT).map AddCircle.toCircle
  have hcont : Continuous (AddCircle.toCircle : AddCircle (2 * Real.pi) → Circle) :=
    AddCircle.continuous_toCircle
  have hsurj : Function.Surjective (AddCircle.toCircle : AddCircle (2 * Real.pi) → Circle) := by
    intro w
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
    refine ⟨(θ : AddCircle (2 * Real.pi)), ?_⟩
    rw [AddCircle.toCircle, Function.Periodic.lift_coe]
    congr 1; field_simp [Real.pi_ne_zero]
  have hleft : μ.IsMulLeftInvariant := by
    rw [← forall_measure_preimage_mul_iff]
    intro c s hs
    obtain ⟨a, rfl⟩ := hsurj c
    rw [Measure.map_apply hcont.measurable (measurable_const_mul _ hs),
      Measure.map_apply hcont.measurable hs]
    have hpre : AddCircle.toCircle ⁻¹' ((fun y ↦ AddCircle.toCircle a * y) ⁻¹' s) =
        (fun x ↦ a + x) ⁻¹' (AddCircle.toCircle ⁻¹' s) := by
      ext x; simp [AddCircle.toCircle_add]
    rw [hpre]
    exact measure_preimage_add (@AddCircle.haarAddCircle (2 * Real.pi) hT) a
      (AddCircle.toCircle ⁻¹' s)
  have hsmul : μ = Measure.haarScalarFactor μ circleHaar • circleHaar :=
    Measure.isMulLeftInvariant_eq_smul μ circleHaar
  have hscalar : Measure.haarScalarFactor μ circleHaar = 1 :=
    ENNReal.coe_eq_one.mp <| by
      simpa [measure_univ] using (congrArg (fun m : Measure Circle ↦ m Set.univ) hsmul).symm
  change μ = circleHaar
  rw [hsmul, hscalar, one_smul]

private theorem circleHaar_image_exp_Icc_le (c r : ℝ) :
    circleHaar (Circle.exp '' Set.Icc (c - r) (c + r)) ≤ ENNReal.ofReal (r / Real.pi) := by
  let hT : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  rw [← map_toCircle_haarAddCircle]
  have hmeas_arc : MeasurableSet (Circle.exp '' Set.Icc (c - r) (c + r)) :=
    (isCompact_Icc.image Circle.exp.continuous).isClosed.measurableSet
  rw [Measure.map_apply AddCircle.continuous_toCircle.measurable hmeas_arc]
  have hsub :
      AddCircle.toCircle ⁻¹' (Circle.exp '' Set.Icc (c - r) (c + r)) ⊆
        Metric.closedBall (c : AddCircle (2 * Real.pi)) r := by
    rintro x ⟨t, ⟨ht1, ht2⟩, htx⟩
    have htx' : AddCircle.toCircle (t : AddCircle (2 * Real.pi)) = AddCircle.toCircle x := by
      rw [← htx, AddCircle.toCircle, Function.Periodic.lift_coe]
      congr 1; field_simp [Real.pi_ne_zero]
    obtain rfl := AddCircle.injective_toCircle hT.out.ne' htx'
    rw [Metric.mem_closedBall, dist_eq_norm,
      show (t : AddCircle (2 * Real.pi)) - (c : AddCircle (2 * Real.pi)) =
        ((t - c : ℝ) : AddCircle (2 * Real.pi)) from rfl]
    exact QuotientAddGroup.norm_mk_le_norm.trans
      ((Real.norm_eq_abs _).le.trans (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩))
  refine (measure_mono (μ := @AddCircle.haarAddCircle (2 * Real.pi) hT) hsub).trans ?_
  have h1 := congrArg (fun m : Measure (AddCircle (2 * Real.pi)) ↦
    m (Metric.closedBall (c : AddCircle (2 * Real.pi)) r))
    (@AddCircle.volume_eq_smul_haarAddCircle (2 * Real.pi) hT)
  simp only [smul_apply, smul_eq_mul, AddCircle.volume_closedBall] at h1
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  refine (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr h2pi_pos).ne'
    ENNReal.ofReal_ne_top).mp ?_
  rw [← h1, ← ENNReal.ofReal_mul h2pi_pos.le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show 2 * Real.pi * (r / Real.pi) = 2 * r by field_simp [Real.pi_ne_zero]]
  exact min_le_right _ _

private theorem circleHaar_prod_curve_eq_zero (a₁ a₂ : ℝ) (N : ℕ) :
    (circleHaar.prod circleHaar)
      ((fun t : ℝ ↦ (Circle.exp (a₁ * t), Circle.exp (a₂ * t))) '' Set.Icc (-(N : ℝ)) (N : ℝ)) =
      0 := by
  set S := (fun t : ℝ ↦ (Circle.exp (a₁ * t), Circle.exp (a₂ * t))) ''
    Set.Icc (-(N : ℝ)) (N : ℝ)
  let L : ℝ := max (|a₁| + 1) (|a₂| + 1)
  have hL_pos : 0 < L := by positivity
  have hbound (M : ℕ) (hM : 1 ≤ M) :
      (circleHaar.prod circleHaar) S ≤
        ENNReal.ofReal ((L * (N : ℝ) / Real.pi) ^ 2 / (M : ℝ)) := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    let δ : ℝ := (N : ℝ) / (M : ℝ)
    have hδ_nonneg : 0 ≤ δ := div_nonneg (Nat.cast_nonneg N) hM_pos.le
    let center : ℕ → ℝ := fun j ↦ -(N : ℝ) + (2 * (j : ℝ) + 1) * δ
    have hcover : S ⊆ ⋃ j ∈ Finset.range M,
        (Circle.exp '' Set.Icc (a₁ * center j - L * δ) (a₁ * center j + L * δ)) ×ˢ
          (Circle.exp '' Set.Icc (a₂ * center j - L * δ) (a₂ * center j + L * δ)) := by
      rintro _ ⟨t, ht, rfl⟩
      by_cases hN0 : N = 0
      · subst hN0
        simp only [Nat.cast_zero, neg_zero, Set.Icc_self, Set.mem_singleton_iff] at ht
        subst ht
        simp only [Set.mem_iUnion, Finset.mem_range]
        exact ⟨0, hM, by simp [center, δ]⟩
      · have h2δ_pos : 0 < 2 * δ := by
          have : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
          dsimp [δ]; positivity
        let j : ℕ := min (M - 1) ⌊(t + (N : ℝ)) / (2 * δ)⌋₊
        have hj_lt : j < M := by omega
        have ht_dist : |t - center j| ≤ δ := by
          have ht_lo : 0 ≤ t + (N : ℝ) := by linarith [ht.1]
          have ht_hi : t + (N : ℝ) ≤ (M : ℝ) * (2 * δ) := by
            have : (M : ℝ) * (2 * δ) = 2 * (N : ℝ) := by dsimp [δ]; field_simp [hM_pos.ne']
            linarith [ht.2]
          rcases le_or_gt ⌊(t + (N : ℝ)) / (2 * δ)⌋₊ (M - 1) with hle | hgt
          · have hj_eq : j = ⌊(t + (N : ℝ)) / (2 * δ)⌋₊ := min_eq_right hle
            have h1 : (j : ℝ) * (2 * δ) ≤ t + (N : ℝ) :=
              (le_div_iff₀ h2δ_pos).mp (hj_eq ▸ Nat.floor_le (div_nonneg ht_lo h2δ_pos.le))
            have h2 : t + (N : ℝ) < ((j : ℝ) + 1) * (2 * δ) :=
              (div_lt_iff₀ h2δ_pos).mp (hj_eq ▸ Nat.lt_floor_add_one _)
            rw [abs_sub_le_iff]; dsimp [center]; constructor <;> linarith
          · have hj_eq : j = M - 1 := min_eq_left hgt.le
            have hM1 : (j : ℝ) + 1 = (M : ℝ) := hj_eq ▸ by exact_mod_cast Nat.sub_add_cancel hM
            have hge_M : (M : ℝ) ≤ (t + (N : ℝ)) / (2 * δ) :=
              le_trans (by exact_mod_cast (show M ≤ ⌊(t + (N : ℝ)) / (2 * δ)⌋₊ by omega))
                (Nat.floor_le (div_nonneg ht_lo h2δ_pos.le))
            have heq_end : t + (N : ℝ) = (M : ℝ) * (2 * δ) :=
              le_antisymm ht_hi ((le_div_iff₀ h2δ_pos).mp hge_M)
            rw [abs_sub_le_iff]; dsimp [center]
            rw [show -(N : ℝ) + (2 * (j : ℝ) + 1) * δ = (M : ℝ) * (2 * δ) - (N : ℝ) - δ by
              rw [← hM1]; ring]
            constructor <;> linarith
        simp only [Set.mem_iUnion, Finset.mem_range]
        refine ⟨j, hj_lt, ⟨a₁ * t, ?_, rfl⟩, ⟨a₂ * t, ?_, rfl⟩⟩
        · have habs1 : |a₁ * t - a₁ * center j| ≤ L * δ := by
            rw [← mul_sub, abs_mul]
            exact mul_le_mul (le_trans (by linarith) (le_max_left _ _)) ht_dist (abs_nonneg _)
              hL_pos.le
          exact ⟨by linarith [(abs_sub_le_iff.mp habs1).2],
            by linarith [(abs_sub_le_iff.mp habs1).1]⟩
        · have habs2 : |a₂ * t - a₂ * center j| ≤ L * δ := by
            rw [← mul_sub, abs_mul]
            exact mul_le_mul (le_trans (by linarith) (le_max_right _ _)) ht_dist (abs_nonneg _)
              hL_pos.le
          exact ⟨by linarith [(abs_sub_le_iff.mp habs2).2],
            by linarith [(abs_sub_le_iff.mp habs2).1]⟩
    calc
      (circleHaar.prod circleHaar) S ≤
          ∑ j ∈ Finset.range M, (circleHaar.prod circleHaar)
            ((Circle.exp '' Set.Icc (a₁ * center j - L * δ) (a₁ * center j + L * δ)) ×ˢ
              (Circle.exp '' Set.Icc (a₂ * center j - L * δ) (a₂ * center j + L * δ))) :=
        (measure_mono hcover).trans (measure_biUnion_finset_le _ _)
      _ ≤ ∑ _j ∈ Finset.range M,
            ENNReal.ofReal (L * δ / Real.pi) * ENNReal.ofReal (L * δ / Real.pi) :=
        Finset.sum_le_sum fun _ _ ↦ by
          rw [Measure.prod_prod]
          exact mul_le_mul' (circleHaar_image_exp_Icc_le _ _) (circleHaar_image_exp_Icc_le _ _)
      _ = ENNReal.ofReal ((L * (N : ℝ) / Real.pi) ^ 2 / (M : ℝ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg hL_pos.le hδ_nonneg) Real.pi_pos.le),
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg M)]
        congr 1; dsimp [δ]; field_simp [hM_pos.ne', Real.pi_ne_zero]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
  rw [zero_add]
  have hε_real : 0 < (ε : ℝ) := by exact_mod_cast hε
  obtain ⟨M, hM⟩ := exists_nat_gt ((L * (N : ℝ) / Real.pi) ^ 2 / (ε : ℝ))
  refine (hbound (M + 1) (Nat.succ_pos M)).trans ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by positivity)).mpr ?_)
  have hlt := (div_lt_iff₀ hε_real).mp
    (show (L * (N : ℝ) / Real.pi) ^ 2 / (ε : ℝ) < ((M + 1 : ℕ) : ℝ) by push_cast; linarith)
  linarith

/-- Given two `ℚ`-linearly independent elements `e₁, e₂` in a `ℚ`-vector space `V` and real phases
`θ₁, θ₂`, there exists a `ℚ`-linear functional `L : V →ₗ[ℚ] ℝ` sending `e₁ ↦ θ₁` and `e₂ ↦ θ₂`. -/
private theorem exists_rat_linearMap_pair {V : Type*} [AddCommGroup V] [Module ℚ V]
    {e₁ e₂ : V} (he₁ : e₁ ≠ 0) (he₂ : e₂ ∉ Submodule.span ℚ ({e₁} : Set V)) (θ₁ θ₂ : ℝ) :
    ∃ L : V →ₗ[ℚ] ℝ, L e₁ = θ₁ ∧ L e₂ = θ₂ := by
  obtain ⟨φ₁, hφ₁_ne, -⟩ :=
    Submodule.exists_le_ker_of_notMem (p := (⊥ : Submodule ℚ V)) (v := e₁) (by simp [he₁])
  let p₁ : Submodule ℚ V := Submodule.span ℚ {e₁}
  let f₀ : p₁ →ₗ[ℚ] ℝ :=
    { toFun := fun x ↦ ((φ₁ x.1 / φ₁ e₁ : ℚ) : ℝ) * θ₁
      map_add' := fun x y ↦ by simp only [Submodule.coe_add, map_add]; push_cast; ring
      map_smul' := fun q x ↦ by
        simp only [SetLike.val_smul, map_smul, smul_eq_mul, RingHom.id_apply, Rat.smul_def]
        push_cast; ring }
  obtain ⟨L, hL_comp, hL_e₂⟩ := LinearMap.exists_extend_of_notMem f₀ he₂ θ₂
  refine ⟨L, ?_, hL_e₂⟩
  have h1 := LinearMap.congr_fun hL_comp ⟨e₁, Submodule.subset_span (Set.mem_singleton e₁)⟩
  change L e₁ = ((φ₁ e₁ / φ₁ e₁ : ℚ) : ℝ) * θ₁ at h1
  rwa [div_self hφ₁_ne, Rat.cast_one, one_mul] at h1

private theorem sqrt_two_mem_complexAlgebraicSubfield :
    ((√2 : ℝ) : ℂ) ∈ complexAlgebraicSubfield :=
  ofReal_mem_complexAlgebraicSubfield_iff.mpr
    (sqrt_mem_realAlgebraicSubfield (by positivity) (ofNat_mem realAlgebraicSubfield 2))

private def twoPointEvalHom (u : AlgebraicCircle) :
    AlgebraicPlanarDual →* Circle × Circle where
  toFun d :=
    (d (Multiplicative.ofAdd ⟨u.toSubfield⟩),
      d (Multiplicative.ofAdd
        ⟨u.toSubfield * ⟨((√2 : ℝ) : ℂ), sqrt_two_mem_complexAlgebraicSubfield⟩⟩))
  map_one' := by simp
  map_mul' _ _ := by ext <;> rfl

private theorem continuous_twoPointEvalHom (u : AlgebraicCircle) :
    Continuous (twoPointEvalHom u) :=
  (AlgebraicPlanarDual.continuous_eval _).prodMk (AlgebraicPlanarDual.continuous_eval _)

private theorem surjective_twoPointEvalHom (u : AlgebraicCircle) :
    Function.Surjective (twoPointEvalHom u) := by
  rintro ⟨w₁, w₂⟩
  obtain ⟨θ₁, rfl⟩ := Circle.exp_surjective w₁
  obtain ⟨θ₂, rfl⟩ := Circle.exp_surjective w₂
  let e₁ : complexAlgebraicSubfield := u.toSubfield
  let e₂ : complexAlgebraicSubfield :=
    u.toSubfield * ⟨((√2 : ℝ) : ℂ), sqrt_two_mem_complexAlgebraicSubfield⟩
  have he₂_notMem : e₂ ∉ Submodule.span ℚ ({e₁} : Set complexAlgebraicSubfield) := by
    rw [Submodule.mem_span_singleton]
    rintro ⟨q, hq⟩
    have hval := congrArg (complexAlgebraicSubfield.subtype : complexAlgebraicSubfield →+* ℂ) hq
    rw [Rat.smul_def, map_mul, map_ratCast, map_mul] at hval
    simp only [Subfield.coe_subtype, AlgebraicCircle.coe_toSubfield, e₁] at hval
    have hcancel : (q : ℂ) = ((√2 : ℝ) : ℂ) :=
      mul_left_cancel₀ u.coe_complex_ne_zero (by linear_combination hval)
    exact irrational_sqrt_two ⟨q, Complex.ofReal_injective (by simpa using hcancel)⟩
  obtain ⟨L, hL₁, hL₂⟩ := exists_rat_linearMap_pair u.toSubfield_ne_zero he₂_notMem θ₁ θ₂
  refine ⟨(⟨{ toFun := fun g ↦ Circle.exp (L g.toAdd.toAlg)
              map_one' := by simp
              map_mul' := fun g₁ g₂ ↦ by
                simp only [toAdd_mul, DiscreteAlgPlanar.toAlg_add, map_add, Circle.exp_add] },
            continuous_of_discreteTopology⟩ : Multiplicative DiscreteAlgPlanar →ₜ* Circle), ?_⟩
  refine Prod.ext ?_ ?_
  · change Circle.exp (L e₁) = Circle.exp θ₁; rw [hL₁]
  · change Circle.exp (L e₂) = Circle.exp θ₂; rw [hL₂]

private theorem measure_euclideanPlanarCharSet_eq_zero_of_proj
    (ν : Measure AlgebraicPlanarDual) (u : AlgebraicCircle) (i : Fin 2)
    (hcoord : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      twoPointEvalHom u (euclideanPlanarChar ξ) =
        (Circle.exp (1 * ξ i), Circle.exp (√2 * ξ i)))
    (hmap : ν.map (twoPointEvalHom u) = circleHaar.prod circleHaar) :
    ν euclideanPlanarCharSet = 0 := by
  rw [euclideanPlanarCharSet_eq_iUnion_closedBall]
  refine measure_iUnion_null_iff.mpr fun N ↦ ?_
  set curve := (fun t : ℝ ↦ (Circle.exp (1 * t), Circle.exp (√2 * t))) ''
    Set.Icc (-(N : ℝ)) (N : ℝ)
  have hsub_pre :
      euclideanPlanarChar '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (N : ℝ) ⊆
        twoPointEvalHom u ⁻¹' curve := by
    rintro _ ⟨ξ, hξ, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hξ
    have hξi : |ξ i| ≤ (N : ℝ) :=
      (Real.norm_eq_abs _).symm.le.trans ((PiLp.norm_apply_le ξ i).trans hξ)
    exact ⟨ξ i, abs_le.mp hξi, (hcoord ξ).symm⟩
  have hmeas_curve : MeasurableSet curve :=
    (isCompact_Icc.image ((Circle.exp.continuous.comp (continuous_const.mul continuous_id)).prodMk
      (Circle.exp.continuous.comp (continuous_const.mul continuous_id)))).isClosed.measurableSet
  refine le_antisymm ?_ bot_le
  calc
    ν (euclideanPlanarChar '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (N : ℝ)) ≤
        ν (twoPointEvalHom u ⁻¹' curve) := measure_mono hsub_pre
    _ = (ν.map (twoPointEvalHom u)) curve :=
        (Measure.map_apply (continuous_twoPointEvalHom u).measurable hmeas_curve).symm
    _ = (circleHaar.prod circleHaar) curve := by rw [hmap]
    _ = 0 := circleHaar_prod_curve_eq_zero 1 √2 N

/-- Normalized Haar probability `algebraicDualHaar` assigns measure `0` to
`euclideanPlanarCharSet`. -/
theorem algebraicDualHaar_euclideanPlanarCharSet :
    algebraicDualHaar euclideanPlanarCharSet = 0 := by
  have hmp : MeasurePreserving (twoPointEvalHom 1) algebraicDualHaar (circleHaar.prod circleHaar) :=
    (twoPointEvalHom 1).measurePreserving (continuous_twoPointEvalHom 1)
      (surjective_twoPointEvalHom 1) (by rw [measure_univ, measure_univ])
  refine measure_euclideanPlanarCharSet_eq_zero_of_proj algebraicDualHaar 1 0 (fun ξ ↦ ?_)
    hmp.map_eq
  refine Prod.ext ?_ ?_
  · change euclideanPlanarChar ξ (Multiplicative.ofAdd ⟨(1 : AlgebraicCircle).toSubfield⟩) =
      Circle.exp (1 * ξ 0)
    rw [euclideanPlanarChar_apply]; refine congrArg Circle.exp ?_; simp
  · change euclideanPlanarChar ξ (Multiplicative.ofAdd
      ⟨(1 : AlgebraicCircle).toSubfield *
        ⟨((√2 : ℝ) : ℂ), sqrt_two_mem_complexAlgebraicSubfield⟩⟩) = Circle.exp (√2 * ξ 0)
    rw [euclideanPlanarChar_apply]; refine congrArg Circle.exp ?_; simp [mul_comm]

/-- **Sharpness counterexample 1 (omitting `ν euclideanPlanarCharSet = 0`)**: the Dirac point mass
at the trivial character `1 = euclideanPlanarChar 0` is an `AlgebraicCircle`-invariant Borel
probability measure on `AlgebraicPlanarDual` distinct from `algebraicDualHaar`. -/
theorem not_eq_algebraicDualHaar_dirac_one :
    IsProbabilityMeasure (Measure.dirac (1 : AlgebraicPlanarDual)) ∧
      IsAlgebraicRotationInvariant (Measure.dirac (1 : AlgebraicPlanarDual)) ∧
      Measure.dirac (1 : AlgebraicPlanarDual) ≠ algebraicDualHaar := by
  refine ⟨inferInstance, fun u ↦ ?_, fun heq ↦ ?_⟩
  · rw [Measure.map_dirac' (continuous_algebraicCircle_smul u).measurable,
      show u • (1 : AlgebraicPlanarDual) = 1 from AlgebraicPlanarDual.ext fun _ ↦ rfl]
  · have h1_mem : (1 : AlgebraicPlanarDual) ∈ euclideanPlanarCharSet :=
      ⟨0, AlgebraicPlanarDual.ext fun z ↦ by simp [euclideanPlanarChar_apply]⟩
    have h1 : Measure.dirac (1 : AlgebraicPlanarDual) euclideanPlanarCharSet = 1 := by
      rw [Measure.dirac_apply' _ measurableSet_euclideanPlanarCharSet]
      exact Set.indicator_of_mem h1_mem 1
    rw [heq, algebraicDualHaar_euclideanPlanarCharSet] at h1
    exact zero_ne_one h1

/-- Projection of an element of `Multiplicative DiscreteAlgPlanar` onto its imaginary part
`z ↦ i * Im(z)`. -/
def imagAxisArg (g : Multiplicative DiscreteAlgPlanar) : Multiplicative DiscreteAlgPlanar :=
  Multiplicative.ofAdd ⟨⟨((g.toAdd.toAlg : ℂ).im : ℂ) * Complex.I,
    mul_mem (ofReal_mem_complexAlgebraicSubfield_iff.mpr
      (mem_complexAlgebraicSubfield_iff_re_im.mp g.toAdd.toAlg.2).2)
      I_mem_complexAlgebraicSubfield⟩⟩

/-- Continuous group endomorphism of `AlgebraicPlanarDual` projecting onto the imaginary axis
`z ↦ i * Im(z)`. -/
def imagAxisProjHom : AlgebraicPlanarDual →* AlgebraicPlanarDual where
  toFun d :=
    (⟨{ toFun := fun g ↦ d (imagAxisArg g)
        map_one' := by
          have h0 : imagAxisArg 1 = 1 := by
            apply Multiplicative.toAdd.injective; ext; simp [imagAxisArg]
          rw [h0, map_one]
        map_mul' := fun g₁ g₂ ↦ by
          have harg : imagAxisArg (g₁ * g₂) = imagAxisArg g₁ * imagAxisArg g₂ := by
            apply Multiplicative.toAdd.injective; ext; simp [imagAxisArg, add_mul]
          rw [harg, map_mul] },
      continuous_of_discreteTopology⟩ : Multiplicative DiscreteAlgPlanar →ₜ* Circle)
  map_one' := AlgebraicPlanarDual.ext fun _ ↦ rfl
  map_mul' _ _ := AlgebraicPlanarDual.ext fun _ ↦ rfl

theorem continuous_imagAxisProjHom : Continuous imagAxisProjHom := by
  refine ContinuousMonoidHom.continuous_of_continuous_uncurry _ ?_
  rw [continuous_prod_of_discrete_right]
  intro g
  exact AlgebraicPlanarDual.continuous_eval (imagAxisArg g)

/-- The probability measure on `AlgebraicPlanarDual` obtained by pushing forward
`algebraicDualHaar` along the imaginary-axis projection `z ↦ i * Im(z)`. Characters drawn from
`imaginaryAxisDualHaar` vanish identically on `realAlgebraicSubfield` while varying uniformly
along the imaginary axis. -/
def imaginaryAxisDualHaar : Measure AlgebraicPlanarDual :=
  algebraicDualHaar.map imagAxisProjHom

/-- `imaginaryAxisDualHaar` is a Borel probability measure on `AlgebraicPlanarDual`. -/
instance instIsProbabilityMeasureImaginaryAxisDualHaar :
    IsProbabilityMeasure imaginaryAxisDualHaar :=
  inferInstanceAs (IsProbabilityMeasure (algebraicDualHaar.map imagAxisProjHom))

private def uI : AlgebraicCircle :=
  ⟨⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩,
    mem_algebraicCircleSubgroup_iff.mpr I_mem_complexAlgebraicSubfield⟩

/-- **Sharpness counterexample 2a**: `imaginaryAxisDualHaar` fails `IsAlgebraicRotationInvariant`
unconditionally, witnessed by rotation by `Complex.I`. -/
theorem not_isAlgebraicRotationInvariant_imaginaryAxisDualHaar :
    ¬ IsAlgebraicRotationInvariant imaginaryAxisDualHaar := by
  intro hrot
  let z₁ : DiscreteAlgPlanar := ⟨1⟩
  let zI : DiscreteAlgPlanar := ⟨⟨Complex.I, I_mem_complexAlgebraicSubfield⟩⟩
  have hzI : zI ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x : DiscreteAlgPlanar ↦ (x.toAlg : ℂ)) h0
    simp [zI] at h1
  have heval_cont : Continuous (fun d : AlgebraicPlanarDual ↦
      (d (Multiplicative.ofAdd z₁) : ℂ)) :=
    continuous_subtype_val.comp (AlgebraicPlanarDual.continuous_eval (Multiplicative.ofAdd z₁))
  have hint_imag : ∫ d : AlgebraicPlanarDual,
      (d (Multiplicative.ofAdd z₁) : ℂ) ∂imaginaryAxisDualHaar = 1 := by
    rw [imaginaryAxisDualHaar, integral_map continuous_imagAxisProjHom.aemeasurable
      heval_cont.aestronglyMeasurable]
    have hconst : (fun d : AlgebraicPlanarDual ↦
        (imagAxisProjHom d (Multiplicative.ofAdd z₁) : ℂ)) = fun _ ↦ (1 : ℂ) := by
      funext d
      change (d (imagAxisArg (Multiplicative.ofAdd z₁)) : ℂ) = 1
      have h0 : imagAxisArg (Multiplicative.ofAdd z₁) = 1 := by
        apply Multiplicative.toAdd.injective; ext; simp [imagAxisArg, z₁]
      rw [h0, map_one, Circle.coe_one]
    rw [hconst, integral_const]; simp
  have hint_rot : ∫ d : AlgebraicPlanarDual,
      (d (Multiplicative.ofAdd z₁) : ℂ) ∂(imaginaryAxisDualHaar.map (uI • ·)) = 0 := by
    rw [imaginaryAxisDualHaar,
      Measure.map_map (continuous_algebraicCircle_smul uI).measurable
        continuous_imagAxisProjHom.measurable,
      integral_map ((continuous_algebraicCircle_smul uI).comp
        continuous_imagAxisProjHom).aemeasurable heval_cont.aestronglyMeasurable]
    have hfun : (fun d : AlgebraicPlanarDual ↦
        (((uI • imagAxisProjHom d) : AlgebraicPlanarDual) (Multiplicative.ofAdd z₁) : ℂ)) =
        fun d ↦ (d (Multiplicative.ofAdd zI) : ℂ) := by
      funext d
      change (d (imagAxisArg (Multiplicative.ofAdd ⟨uI.toSubfield * z₁.toAlg⟩)) : ℂ) =
        (d (Multiplicative.ofAdd zI) : ℂ)
      have harg : imagAxisArg (Multiplicative.ofAdd ⟨uI.toSubfield * z₁.toAlg⟩) =
          Multiplicative.ofAdd zI := by
        apply Multiplicative.toAdd.injective; ext; simp [imagAxisArg, uI, z₁, zI]
      rw [harg]
    change ∫ d : AlgebraicPlanarDual,
        (((uI • imagAxisProjHom d) : AlgebraicPlanarDual) (Multiplicative.ofAdd z₁) : ℂ)
          ∂algebraicDualHaar = 0
    rw [hfun]
    exact integral_eval_algebraicDualHaar_eq_zero hzI
  rw [hrot uI] at hint_rot
  exact one_ne_zero (hint_imag.symm.trans hint_rot)

/-- **Sharpness counterexample 2b (omitting `IsAlgebraicRotationInvariant`)**:
`imaginaryAxisDualHaar` is a Borel probability measure on `AlgebraicPlanarDual` satisfying
`imaginaryAxisDualHaar euclideanPlanarCharSet = 0`, yet
`imaginaryAxisDualHaar ≠ algebraicDualHaar`. -/
theorem not_eq_algebraicDualHaar_imaginaryAxisDualHaar :
    IsProbabilityMeasure imaginaryAxisDualHaar ∧
      imaginaryAxisDualHaar euclideanPlanarCharSet = 0 ∧
      imaginaryAxisDualHaar ≠ algebraicDualHaar := by
  refine ⟨inferInstance, ?_, ?_⟩
  · have hcomp_eq : (twoPointEvalHom uI).comp imagAxisProjHom = twoPointEvalHom uI := by
      refine MonoidHom.ext fun d ↦ Prod.ext ?_ ?_
      · change d (imagAxisArg (Multiplicative.ofAdd ⟨uI.toSubfield⟩)) =
          d (Multiplicative.ofAdd ⟨uI.toSubfield⟩)
        congr 1; apply Multiplicative.toAdd.injective; ext; simp [imagAxisArg, uI]
      · change d (imagAxisArg (Multiplicative.ofAdd
            ⟨uI.toSubfield * ⟨((√2 : ℝ) : ℂ), sqrt_two_mem_complexAlgebraicSubfield⟩⟩)) =
          d (Multiplicative.ofAdd
            ⟨uI.toSubfield * ⟨((√2 : ℝ) : ℂ), sqrt_two_mem_complexAlgebraicSubfield⟩⟩)
        congr 1; apply Multiplicative.toAdd.injective; ext; simp [imagAxisArg, uI, mul_comm]
    have hmp : MeasurePreserving (twoPointEvalHom uI) algebraicDualHaar
        (circleHaar.prod circleHaar) :=
      (twoPointEvalHom uI).measurePreserving (continuous_twoPointEvalHom uI)
        (surjective_twoPointEvalHom uI) (by rw [measure_univ, measure_univ])
    have hmap : imaginaryAxisDualHaar.map (twoPointEvalHom uI) = circleHaar.prod circleHaar := by
      rw [imaginaryAxisDualHaar,
        Measure.map_map (continuous_twoPointEvalHom uI).measurable
          continuous_imagAxisProjHom.measurable]
      change (algebraicDualHaar.map ⇑((twoPointEvalHom uI).comp imagAxisProjHom)) = _
      rw [hcomp_eq, hmp.map_eq]
    refine measure_euclideanPlanarCharSet_eq_zero_of_proj imaginaryAxisDualHaar uI 1
      (fun ξ ↦ ?_) hmap
    refine Prod.ext ?_ ?_
    · change euclideanPlanarChar ξ (Multiplicative.ofAdd ⟨uI.toSubfield⟩) = Circle.exp (1 * ξ 1)
      rw [euclideanPlanarChar_apply]; refine congrArg Circle.exp ?_; simp [uI]
    · change euclideanPlanarChar ξ (Multiplicative.ofAdd
        ⟨uI.toSubfield * ⟨((√2 : ℝ) : ℂ), sqrt_two_mem_complexAlgebraicSubfield⟩⟩) =
        Circle.exp (√2 * ξ 1)
      rw [euclideanPlanarChar_apply]; refine congrArg Circle.exp ?_; simp [uI, mul_comm]
  · intro heq
    let z₁ : DiscreteAlgPlanar := ⟨1⟩
    have hz₁ : z₁ ≠ 0 := by
      intro h0
      have h1 := congrArg (fun x : DiscreteAlgPlanar ↦ (x.toAlg : ℂ)) h0
      simp [z₁] at h1
    have hint_haar := integral_eval_algebraicDualHaar_eq_zero hz₁
    have heval_cont : Continuous (fun d : AlgebraicPlanarDual ↦
        (d (Multiplicative.ofAdd z₁) : ℂ)) :=
      continuous_subtype_val.comp (AlgebraicPlanarDual.continuous_eval (Multiplicative.ofAdd z₁))
    have hint_imag : ∫ d : AlgebraicPlanarDual,
        (d (Multiplicative.ofAdd z₁) : ℂ) ∂imaginaryAxisDualHaar = 1 := by
      rw [imaginaryAxisDualHaar, integral_map continuous_imagAxisProjHom.aemeasurable
        heval_cont.aestronglyMeasurable]
      have hconst : (fun d : AlgebraicPlanarDual ↦
          (imagAxisProjHom d (Multiplicative.ofAdd z₁) : ℂ)) = fun _ ↦ (1 : ℂ) := by
        funext d
        change (d (imagAxisArg (Multiplicative.ofAdd z₁)) : ℂ) = 1
        have h0 : imagAxisArg (Multiplicative.ofAdd z₁) = 1 := by
          apply Multiplicative.toAdd.injective; ext; simp [imagAxisArg, z₁]
        rw [h0, map_one, Circle.coe_one]
      rw [hconst, integral_const]; simp
    rw [heq, hint_haar] at hint_imag
    exact one_ne_zero hint_imag.symm

end PaperLib.Analysis.Fourier

end
