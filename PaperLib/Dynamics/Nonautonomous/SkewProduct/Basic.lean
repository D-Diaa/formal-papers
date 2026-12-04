module

public import PaperLib.Dynamics.Semigroup.HausdorffSemidistance
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Discrete Skew-Product Cocycles, Weighted Shift Spaces, and Echo-State Maps

This module develops reusable discrete-time skew-product dynamics infrastructure in Lean with
standard axioms:

1. **Two-sided sequence shift**: the left shift `PaperLib.Dynamics.SkewProduct.leftShift`, right
   shift `PaperLib.Dynamics.SkewProduct.rightShift`, bijection
   `PaperLib.Dynamics.SkewProduct.shiftEquiv`, and product homeomorphism
   `PaperLib.Dynamics.SkewProduct.shiftHomeomorph` on `ℤ → E`, together with integer iterate
   formulas and coordinate evaluation continuity.
2. **Weighted two-sided sequence spaces**: admissible sequence weights
   `PaperLib.Dynamics.SkewProduct.IsSeqWeight`, geometric weights
   `PaperLib.Dynamics.SkewProduct.geomWeight`, the weighted supremum metric
   `PaperLib.Dynamics.SkewProduct.weightedDist` on `PaperLib.Dynamics.SkewProduct.WeightedSeq`,
   the homeomorphism `PaperLib.Dynamics.SkewProduct.weightedSeqHomeomorphPi` with the Tychonoff
   product `(ℤ → α)` (yielding compactness when `α` is compact), and shift homeomorphism and
   quantitative Lipschitz bounds.
3. **Discrete skew-product cocycles, pullback attractors, and entire solutions**: abstract cocycles
   `PaperLib.Dynamics.SkewProduct.IsCocycle`, input-driven cocycles
   `PaperLib.Dynamics.SkewProduct.cocycleStep`, cocycle invariance
   `PaperLib.Dynamics.SkewProduct.IsCocycleInvariant`, entire solutions
   `PaperLib.Dynamics.SkewProduct.IsEntireSolution`, the echo-state property
   `PaperLib.Dynamics.SkewProduct.HasEchoStateProperty`, pullback attractors
   `PaperLib.Dynamics.SkewProduct.IsPullbackAttractor`, and the Robinson entire-solution fiber
   characterization `PaperLib.Dynamics.SkewProduct.pullbackAttractor_fiber_eq_entireSolutions`.
4. **Contraction echo-state mapping theorem**: Banach contraction of
   `PaperLib.Dynamics.SkewProduct.echoStateOp` on `C(Ω, X)`, existence, uniqueness, and iterate
   convergence of the continuous echo-state map
   `PaperLib.Dynamics.SkewProduct.existsUnique_echoStateMap_of_contraction`, unique entire
   solutions `PaperLib.Dynamics.SkewProduct.isEntireSolution_echoStateMap`, the echo-state
   property `PaperLib.Dynamics.SkewProduct.hasEchoStateProperty_of_contraction`, and the singleton
   pullback attractor `PaperLib.Dynamics.SkewProduct.isPullbackAttractor_echoStateMap`.

## Main declarations

- `PaperLib.Dynamics.SkewProduct.leftShift`, `PaperLib.Dynamics.SkewProduct.shiftEquiv`,
  `PaperLib.Dynamics.SkewProduct.shiftHomeomorph`,
  `PaperLib.Dynamics.SkewProduct.shiftEquiv_zpow_apply`,
  `PaperLib.Dynamics.SkewProduct.shiftEquiv_symm_zpow_apply`,
  `PaperLib.Dynamics.SkewProduct.continuous_eval_pi`.
- `PaperLib.Dynamics.SkewProduct.IsSeqWeight`, `PaperLib.Dynamics.SkewProduct.geomWeight`,
  `PaperLib.Dynamics.SkewProduct.WeightedSeq`, `PaperLib.Dynamics.SkewProduct.weightedDist`,
  `PaperLib.Dynamics.SkewProduct.weightedSeqHomeomorphPi`,
  `PaperLib.Dynamics.SkewProduct.weightedShift`.
- `PaperLib.Dynamics.SkewProduct.IsCocycle`, `PaperLib.Dynamics.SkewProduct.cocycleStep`,
  `PaperLib.Dynamics.SkewProduct.cocycleStep_add`,
  `PaperLib.Dynamics.SkewProduct.IsCocycleInvariant`,
  `PaperLib.Dynamics.SkewProduct.IsEntireSolution`,
  `PaperLib.Dynamics.SkewProduct.HasEchoStateProperty`,
  `PaperLib.Dynamics.SkewProduct.IsPullbackAttractor`,
  `PaperLib.Dynamics.SkewProduct.pullbackAttractor_fiber_eq_entireSolutions`.
- `PaperLib.Dynamics.SkewProduct.echoStateOp`,
  `PaperLib.Dynamics.SkewProduct.contractingWith_echoStateOp`,
  `PaperLib.Dynamics.SkewProduct.echoStateMap`,
  `PaperLib.Dynamics.SkewProduct.existsUnique_echoStateMap_of_contraction`,
  `PaperLib.Dynamics.SkewProduct.isEntireSolution_echoStateMap`,
  `PaperLib.Dynamics.SkewProduct.hasEchoStateProperty_of_contraction`,
  `PaperLib.Dynamics.SkewProduct.isPullbackAttractor_echoStateMap`.

## References

- P. E. Kloeden and M. Rasmussen, *Nonautonomous Dynamical Systems*, Mathematical Surveys and
  Monographs **176**, American Mathematical Society, Providence, RI, 2011,
  doi:10.1090/surv/176, ISBN 978-0-8218-6840-9.
- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Encyclopedia of Mathematics and its Applications **54**, Cambridge University Press, Cambridge,
  1995, doi:10.1017/cbo9780511809187, ISBN 978-0-521-34187-5.
- L. Grigoryeva and J.-P. Ortega, *Echo state networks are universal*, Neural Networks (2018),
  doi:10.1016/j.neunet.2018.08.025.
-/

public section

open Bornology Filter Function Set Topology
open scoped ENNReal NNReal

namespace PaperLib.Dynamics.SkewProduct

/-! ### Two-Sided Sequence Shift -/

section TwoSidedShift

variable {E : Type*}

/-- Left shift on two-sided sequences `ℤ → E`, sending `u` to `fun n ↦ u (n + 1)`. -/
@[expose] def leftShift (u : ℤ → E) : ℤ → E := fun n ↦ u (n + 1)

/-- Definitional unfolding of `PaperLib.Dynamics.SkewProduct.leftShift`. -/
lemma leftShift_def (u : ℤ → E) : leftShift u = fun n ↦ u (n + 1) := rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.SkewProduct.leftShift`. -/
@[simp, grind =]
lemma leftShift_apply (u : ℤ → E) (n : ℤ) : leftShift u n = u (n + 1) := rfl

/-- Right shift on two-sided sequences `ℤ → E`, sending `u` to `fun n ↦ u (n - 1)`. -/
@[expose] def rightShift (u : ℤ → E) : ℤ → E := fun n ↦ u (n - 1)

/-- Definitional unfolding of `PaperLib.Dynamics.SkewProduct.rightShift`. -/
lemma rightShift_def (u : ℤ → E) : rightShift u = fun n ↦ u (n - 1) := rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.SkewProduct.rightShift`. -/
@[simp, grind =]
lemma rightShift_apply (u : ℤ → E) (n : ℤ) : rightShift u n = u (n - 1) := rfl

/-- `leftShift` and `rightShift` cancel on the right. -/
@[simp, grind =]
lemma leftShift_rightShift (u : ℤ → E) : leftShift (rightShift u) = u := by
  ext n; simp

/-- `rightShift` and `leftShift` cancel on the right. -/
@[simp, grind =]
lemma rightShift_leftShift (u : ℤ → E) : rightShift (leftShift u) = u := by
  ext n; simp

/-- Two-sided left-shift permutation on `ℤ → E` with inverse `rightShift`. -/
@[expose] def shiftEquiv : (ℤ → E) ≃ (ℤ → E) where
  toFun := leftShift
  invFun := rightShift
  left_inv := rightShift_leftShift
  right_inv := leftShift_rightShift

/-- Definitional unfolding of `PaperLib.Dynamics.SkewProduct.shiftEquiv` on elements. -/
lemma shiftEquiv_def (u : ℤ → E) : shiftEquiv u = leftShift u := rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.SkewProduct.shiftEquiv`. -/
@[simp, grind =]
lemma shiftEquiv_apply (u : ℤ → E) (n : ℤ) : shiftEquiv u n = u (n + 1) := rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.SkewProduct.shiftEquiv.symm`. -/
@[simp, grind =]
lemma shiftEquiv_symm_apply (u : ℤ → E) (n : ℤ) : shiftEquiv.symm u n = u (n - 1) := rfl

private lemma shiftEquiv_npow_apply (k : ℕ) (u : ℤ → E) (n : ℤ) :
    (shiftEquiv ^ k) u n = u (n + k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, shiftEquiv_apply, ih]
    congr 1
    omega

/-- Integer iterate formula for `PaperLib.Dynamics.SkewProduct.shiftEquiv` in
`Equiv.Perm (ℤ → E)`. -/
@[simp, grind =]
theorem shiftEquiv_zpow_apply (m : ℤ) (u : ℤ → E) (n : ℤ) :
    (shiftEquiv ^ m) u n = u (n + m) := by
  cases m with
  | ofNat k =>
    exact shiftEquiv_npow_apply k u n
  | negSucc k =>
    rw [zpow_negSucc]
    have hinv : ∀ (j : ℕ) (n : ℤ),
        ((shiftEquiv ^ j)⁻¹ : Equiv.Perm (ℤ → E)) u n = u (n - j) := by
      intro j
      induction j with
      | zero => intro n; simp
      | succ j ih =>
        intro n
        rw [pow_succ, mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.inv_def shiftEquiv,
          shiftEquiv_symm_apply, ih]
        congr 1
        omega
    rw [hinv (k + 1) n]
    congr 1

/-- Integer iterate formula for `PaperLib.Dynamics.SkewProduct.shiftEquiv.symm` in
`Equiv.Perm (ℤ → E)`. -/
@[simp, grind =]
theorem shiftEquiv_symm_zpow_apply (m : ℤ) (u : ℤ → E) (n : ℤ) :
    (shiftEquiv.symm ^ m) u n = u (n - m) := by
  have h : (shiftEquiv.symm : Equiv.Perm (ℤ → E)) ^ m = shiftEquiv ^ (-m) := by
    rw [← Equiv.Perm.inv_def, inv_zpow, zpow_neg]
  rw [h, shiftEquiv_zpow_apply, sub_eq_add_neg]

/-- Continuity of coordinate evaluation `u ↦ u k` on `(ℤ → E)` in the product topology. -/
theorem continuous_eval_pi [TopologicalSpace E] (k : ℤ) :
    Continuous (fun u : ℤ → E ↦ u k) :=
  continuous_apply k

/-- Two-sided left-shift homeomorphism on `(ℤ → E)` with the product topology. -/
@[expose] def shiftHomeomorph [TopologicalSpace E] : (ℤ → E) ≃ₜ (ℤ → E) where
  toEquiv := shiftEquiv
  continuous_toFun := continuous_pi fun n ↦ continuous_apply (n + 1)
  continuous_invFun := continuous_pi fun n ↦ continuous_apply (n - 1)

/-- Definitional underlying bijection of `PaperLib.Dynamics.SkewProduct.shiftHomeomorph`. -/
@[simp, grind =]
lemma shiftHomeomorph_toEquiv [TopologicalSpace E] :
    (shiftHomeomorph (E := E)).toEquiv = shiftEquiv := rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.SkewProduct.shiftHomeomorph`. -/
@[simp, grind =]
lemma shiftHomeomorph_apply [TopologicalSpace E] (u : ℤ → E) (n : ℤ) :
    shiftHomeomorph u n = u (n + 1) := rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.SkewProduct.shiftHomeomorph.symm`. -/
@[simp, grind =]
lemma shiftHomeomorph_symm_apply [TopologicalSpace E] (u : ℤ → E) (n : ℤ) :
    shiftHomeomorph.symm u n = u (n - 1) := rfl

/-- Compatibility of integer iterates between `Ω ≃ₜ Ω` and its underlying `Ω ≃ Ω`. -/
@[simp, grind =]
lemma homeomorph_toEquiv_zpow_apply {Ω : Type*} [TopologicalSpace Ω] (θ : Ω ≃ₜ Ω)
    (m : ℤ) (ω : Ω) : (θ.toEquiv ^ m) ω = (θ ^ m) ω := by
  let f : (Ω ≃ₜ Ω) →* Equiv.Perm Ω :=
    { toFun := Homeomorph.toEquiv
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  exact DFunLike.congr_fun (f.map_zpow θ m).symm ω

/-- Integer iterate formula for `PaperLib.Dynamics.SkewProduct.shiftHomeomorph`. -/
@[simp, grind =]
theorem shiftHomeomorph_zpow_apply [TopologicalSpace E] (m : ℤ) (u : ℤ → E) (n : ℤ) :
    (shiftHomeomorph ^ m) u n = u (n + m) := by
  rw [← homeomorph_toEquiv_zpow_apply, shiftHomeomorph_toEquiv, shiftEquiv_zpow_apply]

/-- Integer iterate formula for `PaperLib.Dynamics.SkewProduct.shiftHomeomorph.symm`. -/
@[simp, grind =]
theorem shiftHomeomorph_symm_zpow_apply [TopologicalSpace E] (m : ℤ) (u : ℤ → E) (n : ℤ) :
    (shiftHomeomorph.symm ^ m) u n = u (n - m) := by
  have h : (shiftHomeomorph.symm : (ℤ → E) ≃ₜ (ℤ → E)).toEquiv = shiftEquiv.symm := rfl
  rw [← homeomorph_toEquiv_zpow_apply, h, shiftEquiv_symm_zpow_apply]

end TwoSidedShift

/-! ### Admissible Sequence Weights and Weighted Product Metric -/

/-- An admissible weight sequence `w : ℕ → ℝ` for metrizing two-sided sequence spaces `ℤ → α`:
strictly positive, antitone, and converging to `0` at infinity. -/
class IsSeqWeight (w : ℕ → ℝ) : Prop where
  /-- Every weight term is strictly positive. -/
  pos : ∀ n : ℕ, 0 < w n
  /-- The weight sequence is nonincreasing. -/
  antitone : Antitone w
  /-- The weight sequence converges to `0` at infinity. -/
  tendsto_zero : Tendsto w atTop (𝓝 0)

/-- Logical characterization of `PaperLib.Dynamics.SkewProduct.IsSeqWeight`. -/
lemma isSeqWeight_iff {w : ℕ → ℝ} :
    IsSeqWeight w ↔ (∀ n : ℕ, 0 < w n) ∧ Antitone w ∧ Tendsto w atTop (𝓝 0) :=
  ⟨fun h ↦ ⟨h.pos, h.antitone, h.tendsto_zero⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Every term of an admissible sequence weight is nonnegative. -/
lemma IsSeqWeight.nonneg {w : ℕ → ℝ} [IsSeqWeight w] (n : ℕ) : 0 ≤ w n :=
  (IsSeqWeight.pos (w := w) n).le

/-- Every term of an admissible sequence weight is bounded above by `w 0`. -/
lemma IsSeqWeight.le_zero {w : ℕ → ℝ} [IsSeqWeight w] (n : ℕ) : w n ≤ w 0 :=
  IsSeqWeight.antitone (Nat.zero_le n)

/-- Geometric sequence weight `geomWeight r n = r ^ (n + 1)`. -/
@[expose] def geomWeight (r : ℝ) (n : ℕ) : ℝ := r ^ (n + 1)

/-- Definitional unfolding of `PaperLib.Dynamics.SkewProduct.geomWeight`. -/
lemma geomWeight_def (r : ℝ) : geomWeight r = fun n ↦ r ^ (n + 1) := rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.SkewProduct.geomWeight`. -/
@[simp, grind =]
lemma geomWeight_apply (r : ℝ) (n : ℕ) : geomWeight r n = r ^ (n + 1) := rfl

/-- For every `r ∈ (0, 1)`, `geomWeight r` is an admissible sequence weight. -/
theorem isSeqWeight_geomWeight {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    IsSeqWeight (geomWeight r) where
  pos n := pow_pos hr0 (n + 1)
  antitone _ _ hmn := Nat.le_induction le_rfl
    (fun k _ ih ↦ by
      rw [geomWeight_apply, pow_succ']
      exact (mul_le_of_le_one_left (pow_nonneg hr0.le (k + 1)) hr1.le).trans ih) _ hmn
  tendsto_zero := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).comp (tendsto_add_atTop_nat 1)

/-- Canonical dyadic geometric weight instance `geomWeight (1 / 2)`. -/
@[expose] instance instIsSeqWeightGeomHalf : IsSeqWeight (geomWeight (1 / 2)) :=
  isSeqWeight_geomWeight (by norm_num) (by norm_num)

/-- Consecutive-ratio identity for `geomWeight r` when `r ≠ 0`. -/
lemma geomWeight_eq_inv_mul_succ {r : ℝ} (hr : r ≠ 0) (n : ℕ) :
    geomWeight r n = r⁻¹ * geomWeight r (n + 1) := by
  simp [geomWeight, pow_succ', inv_mul_cancel_left₀ hr]

/-- Type wrapper for two-sided sequences `ℤ → α` endowed with the `w`-weighted supremum metric. -/
@[ext]
structure WeightedSeq (w : ℕ → ℝ) (α : Type*) where
  /-- Underlying two-sided sequence `ℤ → α`. -/
  toFun : ℤ → α

namespace WeightedSeq

variable {w : ℕ → ℝ} {α : Type*}

instance instFunLike : FunLike (WeightedSeq w α) ℤ α where
  coe := WeightedSeq.toFun
  coe_injective := fun ⟨_⟩ ⟨_⟩ h ↦ congrArg WeightedSeq.mk h

/-- Evaluation of `WeightedSeq.mk u` at `n : ℤ` is `u n`. -/
@[simp, grind =]
lemma mk_apply (u : ℤ → α) (n : ℤ) : (WeightedSeq.mk (w := w) u) n = u n := rfl

/-- Coercing `WeightedSeq.mk u` to `ℤ → α` yields `u`. -/
@[simp, grind =]
lemma coe_mk (u : ℤ → α) : ⇑(WeightedSeq.mk (w := w) u) = u := rfl

/-- Canonical bijection between `WeightedSeq w α` and `ℤ → α`. -/
@[expose] def equivPi (w : ℕ → ℝ) (α : Type*) : WeightedSeq w α ≃ (ℤ → α) where
  toFun u := ⇑u
  invFun u := ⟨u⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `WeightedSeq.equivPi` on a weighted sequence. -/
@[simp, grind =]
lemma equivPi_apply (u : WeightedSeq w α) : equivPi w α u = ⇑u := rfl

/-- Evaluation of `(WeightedSeq.equivPi w α).symm` on a raw sequence. -/
@[simp, grind =]
lemma equivPi_symm_apply (u : ℤ → α) : (equivPi w α).symm u = ⟨u⟩ := rfl

@[expose] instance instNonempty [Nonempty α] : Nonempty (WeightedSeq w α) :=
  ⟨⟨fun _ ↦ Classical.arbitrary α⟩⟩

instance instInhabited [Inhabited α] : Inhabited (WeightedSeq w α) :=
  ⟨⟨fun _ ↦ default⟩⟩

end WeightedSeq

section WeightedMetric

variable {w : ℕ → ℝ} {α : Type*}

/-- Weighted supremum distance `⨆ n : ℤ, w n.natAbs * dist (u n) (v n)` on `ℤ → α`. -/
@[expose] noncomputable def weightedDist [Dist α] (w : ℕ → ℝ) (u v : ℤ → α) : ℝ :=
  ⨆ n : ℤ, w n.natAbs * dist (u n) (v n)

/-- Definitional unfolding of `PaperLib.Dynamics.SkewProduct.weightedDist`. -/
lemma weightedDist_def [Dist α] (w : ℕ → ℝ) (u v : ℤ → α) :
    weightedDist w u v = ⨆ n : ℤ, w n.natAbs * dist (u n) (v n) := rfl

private lemma bddAbove_weightedDist_terms [PseudoMetricSpace α] [BoundedSpace α] [IsSeqWeight w]
    (u v : ℤ → α) : BddAbove (range fun n : ℤ ↦ w n.natAbs * dist (u n) (v n)) := by
  obtain ⟨C, hC⟩ := Metric.boundedSpace_iff.mp ‹BoundedSpace α›
  refine ⟨w 0 * C, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact mul_le_mul (IsSeqWeight.le_zero n.natAbs) (hC (u n) (v n)) dist_nonneg
    (IsSeqWeight.nonneg 0)

/-- Every weighted coordinate distance `w n.natAbs * dist (u n) (v n)` is bounded by
`weightedDist w u v`. -/
theorem mul_dist_le_weightedDist [PseudoMetricSpace α] [BoundedSpace α] [IsSeqWeight w]
    (u v : ℤ → α) (n : ℤ) :
    w n.natAbs * dist (u n) (v n) ≤ weightedDist w u v :=
  le_ciSup (bddAbove_weightedDist_terms u v) n

/-- Upper bound characterization of `weightedDist w u v ≤ r` across all `r : ℝ`. -/
theorem weightedDist_le_iff [PseudoMetricSpace α] [BoundedSpace α] [IsSeqWeight w]
    {u v : ℤ → α} {r : ℝ} :
    weightedDist w u v ≤ r ↔ ∀ n : ℤ, w n.natAbs * dist (u n) (v n) ≤ r := by
  refine ⟨fun h n ↦ (mul_dist_le_weightedDist u v n).trans h, fun h ↦ ?_⟩
  have _ : Nonempty ℤ := ⟨0⟩
  exact ciSup_le h

/-- `weightedDist` is nonnegative under `IsSeqWeight w`. -/
theorem weightedDist_nonneg [PseudoMetricSpace α] [BoundedSpace α] [IsSeqWeight w]
    (u v : ℤ → α) : 0 ≤ weightedDist w u v :=
  (mul_nonneg (IsSeqWeight.nonneg 0) dist_nonneg).trans (mul_dist_le_weightedDist u v 0)

/-- Reflexivity of `weightedDist`. -/
@[simp, grind =]
theorem weightedDist_self [PseudoMetricSpace α] (w : ℕ → ℝ) (u : ℤ → α) :
    weightedDist w u u = 0 := by
  simp [weightedDist]

/-- Symmetry of `weightedDist`. -/
theorem weightedDist_comm [PseudoMetricSpace α] (w : ℕ → ℝ) (u v : ℤ → α) :
    weightedDist w u v = weightedDist w v u := by
  simp only [weightedDist, dist_comm]

/-- Triangle inequality for `weightedDist`. -/
theorem weightedDist_triangle [PseudoMetricSpace α] [BoundedSpace α] [IsSeqWeight w]
    (u v z : ℤ → α) :
    weightedDist w u z ≤ weightedDist w u v + weightedDist w v z := by
  refine ciSup_le fun n ↦ ?_
  calc w n.natAbs * dist (u n) (z n)
    _ ≤ w n.natAbs * (dist (u n) (v n) + dist (v n) (z n)) :=
        mul_le_mul_of_nonneg_left (dist_triangle (u n) (v n) (z n)) (IsSeqWeight.nonneg n.natAbs)
    _ = w n.natAbs * dist (u n) (v n) + w n.natAbs * dist (v n) (z n) := mul_add _ _ _
    _ ≤ weightedDist w u v + weightedDist w v z :=
        add_le_add (mul_dist_le_weightedDist u v n) (mul_dist_le_weightedDist v z n)

/-- On a bounded metric space `α`, `weightedDist w u v = 0` if and only if `u = v`. -/
@[simp, grind =]
theorem weightedDist_eq_zero_iff [MetricSpace α] [BoundedSpace α] [IsSeqWeight w]
    {u v : ℤ → α} : weightedDist w u v = 0 ↔ u = v := by
  refine ⟨fun h ↦ funext fun n ↦ ?_, fun h ↦ h ▸ weightedDist_self w u⟩
  have hle : w n.natAbs * dist (u n) (v n) ≤ 0 := h ▸ mul_dist_le_weightedDist u v n
  have hd0 : dist (u n) (v n) ≤ 0 :=
    nonpos_of_mul_nonpos_right hle (IsSeqWeight.pos n.natAbs)
  exact dist_le_zero.mp hd0

noncomputable instance instPseudoMetricSpaceWeightedSeq
    [PseudoMetricSpace α] [BoundedSpace α] [IsSeqWeight w] :
    PseudoMetricSpace (WeightedSeq w α) where
  dist u v := weightedDist w u v
  dist_self u := weightedDist_self w u
  dist_comm u v := weightedDist_comm w u v
  dist_triangle u v z := weightedDist_triangle u v z

noncomputable instance instMetricSpaceWeightedSeq
    [MetricSpace α] [BoundedSpace α] [IsSeqWeight w] :
    MetricSpace (WeightedSeq w α) where
  eq_of_dist_eq_zero h := WeightedSeq.ext (weightedDist_eq_zero_iff.mp h)

/-- Explicit distance formula on `WeightedSeq w α`. -/
lemma dist_weightedSeq_def [PseudoMetricSpace α] [BoundedSpace α] [IsSeqWeight w]
    (u v : WeightedSeq w α) :
    dist u v = ⨆ n : ℤ, w n.natAbs * dist (u n) (v n) := rfl

/-- Weighted coordinate lower bound `w n.natAbs * dist (u n) (v n) ≤ dist u v` on
`WeightedSeq w α`. -/
theorem mul_dist_apply_le_dist [PseudoMetricSpace α] [BoundedSpace α] [IsSeqWeight w]
    (u v : WeightedSeq w α) (n : ℤ) :
    w n.natAbs * dist (u n) (v n) ≤ dist u v :=
  mul_dist_le_weightedDist u v n

/-- Coordinate Lipschitz bound `dist (u n) (v n) ≤ (w n.natAbs)⁻¹ * dist u v` on
`WeightedSeq w α`. -/
theorem dist_apply_le_inv_mul_dist [PseudoMetricSpace α] [BoundedSpace α] [IsSeqWeight w]
    (u v : WeightedSeq w α) (n : ℤ) :
    dist (u n) (v n) ≤ (w n.natAbs)⁻¹ * dist u v :=
  (le_inv_mul_iff₀ (IsSeqWeight.pos n.natAbs)).mpr (mul_dist_apply_le_dist u v n)

/-- Upper bound criterion for `dist u v ≤ r` across all `r : ℝ` on `WeightedSeq w α`. -/
theorem dist_weightedSeq_le_iff [PseudoMetricSpace α] [BoundedSpace α] [IsSeqWeight w]
    {u v : WeightedSeq w α} {r : ℝ} :
    dist u v ≤ r ↔ ∀ n : ℤ, w n.natAbs * dist (u n) (v n) ≤ r :=
  weightedDist_le_iff

@[expose] instance instBoundedSpaceWeightedSeq
    [PseudoMetricSpace α] [BoundedSpace α] [IsSeqWeight w] :
    BoundedSpace (WeightedSeq w α) := by
  obtain ⟨C, hC⟩ := Metric.boundedSpace_iff.mp ‹BoundedSpace α›
  refine Metric.boundedSpace_iff.mpr ⟨w 0 * max C 0, fun u v ↦ ?_⟩
  refine dist_weightedSeq_le_iff.mpr fun n ↦ ?_
  exact mul_le_mul (IsSeqWeight.le_zero n.natAbs) ((hC (u n) (v n)).trans (le_max_left C 0))
    dist_nonneg (IsSeqWeight.nonneg 0)

/-- Coordinate evaluation at `n : ℤ` on `WeightedSeq w α` is Lipschitz. -/
theorem lipschitzWith_eval_weightedSeq [PseudoMetricSpace α] [BoundedSpace α] [IsSeqWeight w]
    (n : ℤ) :
    LipschitzWith ⟨(w n.natAbs)⁻¹, inv_nonneg.mpr (IsSeqWeight.nonneg n.natAbs)⟩
      (fun u : WeightedSeq w α ↦ u n) :=
  LipschitzWith.of_dist_le_mul fun u v ↦ dist_apply_le_inv_mul_dist u v n

/-- Coordinate evaluation at `n : ℤ` on `WeightedSeq w α` is continuous. -/
theorem continuous_eval_weightedSeq [PseudoMetricSpace α] [BoundedSpace α] [IsSeqWeight w]
    (n : ℤ) : Continuous (fun u : WeightedSeq w α ↦ u n) :=
  (lipschitzWith_eval_weightedSeq n).continuous

/-- Homeomorphism between `(WeightedSeq w α, d^w)` and `(ℤ → α)` with the Tychonoff product
topology, for any bounded pseudometric space `α` and admissible sequence weight `w`. -/
@[expose] noncomputable def weightedSeqHomeomorphPi (w : ℕ → ℝ) (α : Type*)
    [PseudoMetricSpace α] [BoundedSpace α] [IsSeqWeight w] :
    WeightedSeq w α ≃ₜ (ℤ → α) where
  toEquiv := WeightedSeq.equivPi w α
  continuous_toFun := continuous_pi fun n ↦ continuous_eval_weightedSeq n
  continuous_invFun := by
    rw [continuous_iff_continuousAt]
    intro u
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨C, hC⟩ := Metric.boundedSpace_iff.mp ‹BoundedSpace α›
    let D : ℝ := max C 1
    have hD_pos : 0 < D := zero_lt_one.trans_le (le_max_right C 1)
    have hεD : 0 < ε / (2 * D) := div_pos hε (mul_pos two_pos hD_pos)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (IsSeqWeight.tendsto_zero (w := w)))
      (ε / (2 * D)) hεD
    let F : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
    have hw0_pos : 0 < w 0 := IsSeqWeight.pos 0
    let δ : ℝ := ε / (2 * w 0)
    have hδ_pos : 0 < δ := div_pos hε (mul_pos two_pos hw0_pos)
    have hmem : (⋂ n ∈ F, (fun v : ℤ → α ↦ v n) ⁻¹' Metric.ball (u n) δ) ∈ 𝓝 u := by
      refine (Finset.iInter_mem_sets F).mpr fun n _ ↦ ?_
      exact (continuous_apply n).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (u n) hδ_pos)
    filter_upwards [hmem] with v hv
    have hle : dist (⟨v⟩ : WeightedSeq w α) ⟨u⟩ ≤ ε / 2 := by
      refine dist_weightedSeq_le_iff.mpr fun n ↦ ?_
      by_cases hnF : n ∈ F
      · have hvn : v n ∈ Metric.ball (u n) δ := (mem_iInter₂.mp hv n hnF)
        have hdist : dist (v n) (u n) ≤ δ := (Metric.mem_ball.mp hvn).le
        calc w n.natAbs * dist (v n) (u n)
          _ ≤ w 0 * δ := mul_le_mul (IsSeqWeight.le_zero n.natAbs) hdist dist_nonneg hw0_pos.le
          _ = ε / 2 := by
              dsimp [δ]
              field_simp [hw0_pos.ne']
      · have hN_le : N ≤ n.natAbs := by
          simp only [F, Finset.mem_Icc] at hnF
          push Not at hnF
          omega
        have hw_lt : w n.natAbs < ε / (2 * D) := by
          have h1 := hN n.natAbs hN_le
          rwa [Real.dist_eq, sub_zero, abs_of_pos (IsSeqWeight.pos n.natAbs)] at h1
        have hd_le : dist (v n) (u n) ≤ D := (hC (v n) (u n)).trans (le_max_left C 1)
        calc w n.natAbs * dist (v n) (u n)
          _ ≤ (ε / (2 * D)) * D := mul_le_mul hw_lt.le hd_le dist_nonneg hεD.le
          _ = ε / 2 := by field_simp [hD_pos.ne']
    exact hle.trans_lt (half_lt_self hε)

/-- Evaluation of `weightedSeqHomeomorphPi` on a weighted sequence. -/
@[simp, grind =]
lemma weightedSeqHomeomorphPi_apply [PseudoMetricSpace α] [BoundedSpace α] [IsSeqWeight w]
    (u : WeightedSeq w α) : weightedSeqHomeomorphPi w α u = ⇑u := rfl

/-- Evaluation of `(weightedSeqHomeomorphPi w α).symm` on a raw sequence. -/
@[simp, grind =]
lemma weightedSeqHomeomorphPi_symm_apply [PseudoMetricSpace α] [BoundedSpace α] [IsSeqWeight w]
    (u : ℤ → α) : (weightedSeqHomeomorphPi w α).symm u = ⟨u⟩ := rfl

@[expose] instance instCompactSpaceWeightedSeq
    [PseudoMetricSpace α] [CompactSpace α] [IsSeqWeight w] :
    CompactSpace (WeightedSeq w α) :=
  (weightedSeqHomeomorphPi w α).symm.compactSpace

/-- Two-sided left-shift homeomorphism on `WeightedSeq w α`. -/
@[expose] noncomputable def weightedShift [PseudoMetricSpace α] [BoundedSpace α] [IsSeqWeight w] :
    WeightedSeq w α ≃ₜ WeightedSeq w α :=
  (weightedSeqHomeomorphPi w α).trans
    (shiftHomeomorph.trans (weightedSeqHomeomorphPi w α).symm)

/-- Pointwise evaluation of `PaperLib.Dynamics.SkewProduct.weightedShift`. -/
@[simp, grind =]
lemma weightedShift_apply [PseudoMetricSpace α] [BoundedSpace α] [IsSeqWeight w]
    (u : WeightedSeq w α) (n : ℤ) : weightedShift u n = u (n + 1) := rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.SkewProduct.weightedShift.symm`. -/
@[simp, grind =]
lemma weightedShift_symm_apply [PseudoMetricSpace α] [BoundedSpace α] [IsSeqWeight w]
    (u : WeightedSeq w α) (n : ℤ) : weightedShift.symm u n = u (n - 1) := rfl

/-- Integer iterate formula for `PaperLib.Dynamics.SkewProduct.weightedShift`. -/
@[simp, grind =]
theorem weightedShift_zpow_apply [PseudoMetricSpace α] [BoundedSpace α] [IsSeqWeight w]
    (m : ℤ) (u : WeightedSeq w α) (n : ℤ) :
    (weightedShift ^ m) u n = u (n + m) := by
  let f : ((ℤ → α) ≃ₜ (ℤ → α)) →* (WeightedSeq w α ≃ₜ WeightedSeq w α) :=
    { toFun := fun h ↦ (weightedSeqHomeomorphPi w α).trans
        (h.trans (weightedSeqHomeomorphPi w α).symm)
      map_one' := by ext x k; rfl
      map_mul' := fun h₁ h₂ ↦ by ext x k; simp }
  have heq : weightedShift (w := w) (α := α) ^ m = f (shiftHomeomorph ^ m) :=
    (f.map_zpow shiftHomeomorph m).symm
  rw [heq]
  exact shiftHomeomorph_zpow_apply m u n

private lemma weight_le_mul_of_le_succ {w : ℕ → ℝ} [IsSeqWeight w] {M : ℝ} (hM1 : 1 ≤ M)
    (hw : ∀ k : ℕ, w k ≤ M * w (k + 1)) {a b : ℕ} (hab : b ≤ a + 1) :
    w a ≤ M * w b := by
  rcases Nat.of_le_succ hab with hle | rfl
  · calc w a ≤ w b := IsSeqWeight.antitone hle
      _ = 1 * w b := (one_mul _).symm
      _ ≤ M * w b := mul_le_mul_of_nonneg_right hM1 (IsSeqWeight.nonneg b)
  · exact hw a

/-- Quantitative `M`-Lipschitz bound for `weightedShift` when `w k ≤ M * w (k + 1)` (`1 ≤ M`). -/
theorem dist_weightedShift_le [PseudoMetricSpace α] [BoundedSpace α] [IsSeqWeight w]
    {M : ℝ} (hM1 : 1 ≤ M) (hw : ∀ k : ℕ, w k ≤ M * w (k + 1))
    (u v : WeightedSeq w α) :
    dist (weightedShift u) (weightedShift v) ≤ M * dist u v := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  refine dist_weightedSeq_le_iff.mpr fun n ↦ ?_
  have hnat : (n + 1).natAbs ≤ n.natAbs + 1 := by omega
  calc w n.natAbs * dist (weightedShift u n) (weightedShift v n)
    _ = w n.natAbs * dist (u (n + 1)) (v (n + 1)) := rfl
    _ ≤ (M * w (n + 1).natAbs) * dist (u (n + 1)) (v (n + 1)) :=
        mul_le_mul_of_nonneg_right (weight_le_mul_of_le_succ hM1 hw hnat) dist_nonneg
    _ = M * (w (n + 1).natAbs * dist (u (n + 1)) (v (n + 1))) := mul_assoc _ _ _
    _ ≤ M * dist u v := mul_le_mul_of_nonneg_left (mul_dist_apply_le_dist u v (n + 1)) hM0

/-- Quantitative `M`-Lipschitz bound for `weightedShift.symm` when `w k ≤ M * w (k + 1)`
(`1 ≤ M`). -/
theorem dist_weightedShift_symm_le [PseudoMetricSpace α] [BoundedSpace α] [IsSeqWeight w]
    {M : ℝ} (hM1 : 1 ≤ M) (hw : ∀ k : ℕ, w k ≤ M * w (k + 1))
    (u v : WeightedSeq w α) :
    dist (weightedShift.symm u) (weightedShift.symm v) ≤ M * dist u v := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  refine dist_weightedSeq_le_iff.mpr fun n ↦ ?_
  have hnat : (n - 1).natAbs ≤ n.natAbs + 1 := by omega
  calc w n.natAbs * dist (weightedShift.symm u n) (weightedShift.symm v n)
    _ = w n.natAbs * dist (u (n - 1)) (v (n - 1)) := rfl
    _ ≤ (M * w (n - 1).natAbs) * dist (u (n - 1)) (v (n - 1)) :=
        mul_le_mul_of_nonneg_right (weight_le_mul_of_le_succ hM1 hw hnat) dist_nonneg
    _ = M * (w (n - 1).natAbs * dist (u (n - 1)) (v (n - 1))) := mul_assoc _ _ _
    _ ≤ M * dist u v := mul_le_mul_of_nonneg_left (mul_dist_apply_le_dist u v (n - 1)) hM0

end WeightedMetric

/-! ### Discrete Skew-Product Cocycles -/

section Cocycle

variable {Ω E F : Type*}

/-- Abstract discrete skew-product cocycle predicate over a base automorphism `θ : Ω ≃ Ω`. -/
structure IsCocycle (θ : Ω ≃ Ω) (Φ : ℕ → Ω → F → F) : Prop where
  /-- Identity law at step `0`. -/
  map_zero : ∀ (ω : Ω) (x : F), Φ 0 ω x = x
  /-- Semigroup cocycle law over `θ`. -/
  map_add : ∀ (n m : ℕ) (ω : Ω) (x : F),
    Φ (n + m) ω x = Φ n ((θ ^ (m : ℤ)) ω) (Φ m ω x)

/-- Logical characterization of `PaperLib.Dynamics.SkewProduct.IsCocycle`. -/
@[grind =]
lemma isCocycle_iff {θ : Ω ≃ Ω} {Φ : ℕ → Ω → F → F} :
    IsCocycle θ Φ ↔
      (∀ (ω : Ω) (x : F), Φ 0 ω x = x) ∧
      (∀ (n m : ℕ) (ω : Ω) (x : F), Φ (n + m) ω x = Φ n ((θ ^ (m : ℤ)) ω) (Φ m ω x)) :=
  ⟨fun h ↦ ⟨h.map_zero, h.map_add⟩, fun ⟨h0, ha⟩ ↦ ⟨h0, ha⟩⟩

/-- One-step forward unfolding `Φ (n + 1) ω x = Φ 1 ((θ ^ (n : ℤ)) ω) (Φ n ω x)`. -/
lemma IsCocycle.map_succ {θ : Ω ≃ Ω} {Φ : ℕ → Ω → F → F} (hΦ : IsCocycle θ Φ)
    (n : ℕ) (ω : Ω) (x : F) :
    Φ (n + 1) ω x = Φ 1 ((θ ^ (n : ℤ)) ω) (Φ n ω x) := by
  simpa [Nat.add_comm] using hΦ.map_add 1 n ω x

/-- One-step inner unfolding `Φ (n + 1) ω x = Φ n (θ ω) (Φ 1 ω x)`. -/
lemma IsCocycle.map_succ' {θ : Ω ≃ Ω} {Φ : ℕ → Ω → F → F} (hΦ : IsCocycle θ Φ)
    (n : ℕ) (ω : Ω) (x : F) :
    Φ (n + 1) ω x = Φ n (θ ω) (Φ 1 ω x) := by
  simpa using hΦ.map_add n 1 ω x

/-- Fiberwise continuity of `Φ 1 ω` for all `ω` propagates to `Φ n ω` for all `n : ℕ`. -/
lemma IsCocycle.continuous_of_one [TopologicalSpace F] {θ : Ω ≃ Ω} {Φ : ℕ → Ω → F → F}
    (hΦ : IsCocycle θ Φ) (h1 : ∀ ω : Ω, Continuous (Φ 1 ω)) (n : ℕ) (ω : Ω) :
    Continuous (Φ n ω) := by
  induction n with
  | zero =>
    have heq : Φ 0 ω = id := funext (hΦ.map_zero ω)
    rw [heq]
    exact continuous_id
  | succ n ih =>
    have heq : Φ (n + 1) ω = Φ 1 ((θ ^ (n : ℤ)) ω) ∘ Φ n ω :=
      funext fun x ↦ hΦ.map_succ n ω x
    rw [heq]
    exact (h1 ((θ ^ (n : ℤ)) ω)).comp ih

/-- Uniform `μ`-contraction (`μ ≥ 0`) of `Φ 1 ω` propagates to `μ ^ n`-Lipschitzness of `Φ n ω`. -/
lemma IsCocycle.dist_le_pow_of_one [PseudoMetricSpace F] {θ : Ω ≃ Ω} {Φ : ℕ → Ω → F → F}
    (hΦ : IsCocycle θ Φ) {μ : ℝ} (hμ0 : 0 ≤ μ)
    (h1 : ∀ (ω : Ω) (x y : F), dist (Φ 1 ω x) (Φ 1 ω y) ≤ μ * dist x y)
    (n : ℕ) (ω : Ω) (x y : F) :
    dist (Φ n ω x) (Φ n ω y) ≤ μ ^ n * dist x y := by
  induction n with
  | zero => simp [hΦ.map_zero]
  | succ n ih =>
    rw [hΦ.map_succ n ω x, hΦ.map_succ n ω y, pow_succ']
    calc dist (Φ 1 ((θ ^ (n : ℤ)) ω) (Φ n ω x)) (Φ 1 ((θ ^ (n : ℤ)) ω) (Φ n ω y))
      _ ≤ μ * dist (Φ n ω x) (Φ n ω y) := h1 ((θ ^ (n : ℤ)) ω) (Φ n ω x) (Φ n ω y)
      _ ≤ μ * (μ ^ n * dist x y) := mul_le_mul_of_nonneg_left ih hμ0
      _ = μ * μ ^ n * dist x y := (mul_assoc _ _ _).symm

/-- Input-driven discrete skew-product cocycle generated by base automorphism `θ : Ω ≃ Ω`,
input readout `π₀ : Ω → E`, and one-step state map `g : E → F → F`. -/
@[expose] def cocycleStep (θ : Ω ≃ Ω) (π₀ : Ω → E) (g : E → F → F) : ℕ → Ω → F → F
  | 0, _, x => x
  | n + 1, ω, x => g (π₀ ((θ ^ ((n : ℤ) + 1)) ω)) (cocycleStep θ π₀ g n ω x)

/-- Step-`0` identity for `PaperLib.Dynamics.SkewProduct.cocycleStep`. -/
@[simp, grind =]
lemma cocycleStep_zero (θ : Ω ≃ Ω) (π₀ : Ω → E) (g : E → F → F) (ω : Ω) (x : F) :
    cocycleStep θ π₀ g 0 ω x = x := rfl

/-- Step-`(n + 1)` recurrence for `PaperLib.Dynamics.SkewProduct.cocycleStep`. -/
@[simp, grind =]
lemma cocycleStep_succ (θ : Ω ≃ Ω) (π₀ : Ω → E) (g : E → F → F) (n : ℕ) (ω : Ω) (x : F) :
    cocycleStep θ π₀ g (n + 1) ω x =
      g (π₀ ((θ ^ ((n : ℤ) + 1)) ω)) (cocycleStep θ π₀ g n ω x) := rfl

/-- Step-`1` evaluation `cocycleStep θ π₀ g 1 ω x = g (π₀ (θ ω)) x`. -/
lemma cocycleStep_one (θ : Ω ≃ Ω) (π₀ : Ω → E) (g : E → F → F) (ω : Ω) (x : F) :
    cocycleStep θ π₀ g 1 ω x = g (π₀ (θ ω)) x := by
  rw [cocycleStep_succ, cocycleStep_zero]
  simp

/-- Semigroup cocycle law for `PaperLib.Dynamics.SkewProduct.cocycleStep`. -/
theorem cocycleStep_add (θ : Ω ≃ Ω) (π₀ : Ω → E) (g : E → F → F)
    (n m : ℕ) (ω : Ω) (x : F) :
    cocycleStep θ π₀ g (n + m) ω x =
      cocycleStep θ π₀ g n ((θ ^ (m : ℤ)) ω) (cocycleStep θ π₀ g m ω x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hadd : n + 1 + m = (n + m) + 1 := Nat.succ_add n m
    have hzpow : ((θ ^ (((n + m : ℕ) : ℤ) + 1)) ω) =
        (θ ^ ((n : ℤ) + 1)) ((θ ^ (m : ℤ)) ω) := by
      have hexp : (((n + m : ℕ) : ℤ) + 1) = ((n : ℤ) + 1) + (m : ℤ) := by omega
      rw [hexp, zpow_add, Equiv.Perm.mul_apply]
    rw [hadd, cocycleStep_succ, ih, hzpow, cocycleStep_succ]

/-- `cocycleStep θ π₀ g` satisfies `IsCocycle θ`. -/
theorem isCocycle_cocycleStep (θ : Ω ≃ Ω) (π₀ : Ω → E) (g : E → F → F) :
    IsCocycle θ (cocycleStep θ π₀ g) where
  map_zero := cocycleStep_zero θ π₀ g
  map_add := cocycleStep_add θ π₀ g

/-- Joint continuity of `(ω, x) ↦ cocycleStep θ.toEquiv π₀ g 1 ω x` when `π₀` and `uncurry g` are
continuous. -/
theorem continuous_cocycleStep_one [TopologicalSpace Ω] [TopologicalSpace E] [TopologicalSpace F]
    (θ : Ω ≃ₜ Ω) {π₀ : Ω → E} {g : E → F → F}
    (hπ₀ : Continuous π₀) (hg : Continuous (uncurry g)) :
    Continuous (uncurry (cocycleStep θ.toEquiv π₀ g 1)) := by
  have heq : uncurry (cocycleStep θ.toEquiv π₀ g 1) =
      fun p : Ω × F ↦ uncurry g (π₀ (θ p.1), p.2) := by
    ext ⟨ω, x⟩; simp [uncurry]
  rw [heq]
  exact hg.comp ((hπ₀.comp (θ.continuous.comp continuous_fst)).prodMk continuous_snd)

end Cocycle

/-! ### Nonautonomous Invariance, Entire Solutions, ESP, and Pullback Attractors -/

section AttractorsAndEntireSolutions

variable {Ω F : Type*}

/-- Nonautonomous cocycle invariance of a fibered set family `A : Ω → Set F`. -/
@[expose] def IsCocycleInvariant (θ : Ω ≃ Ω) (Φ : ℕ → Ω → F → F) (A : Ω → Set F) : Prop :=
  ∀ (n : ℕ) (ω : Ω), Φ n ω '' A ω = A ((θ ^ (n : ℤ)) ω)

/-- Definitional unfolding of `PaperLib.Dynamics.SkewProduct.IsCocycleInvariant`. -/
lemma isCocycleInvariant_def (θ : Ω ≃ Ω) (Φ : ℕ → Ω → F → F) (A : Ω → Set F) :
    IsCocycleInvariant θ Φ A =
      (∀ (n : ℕ) (ω : Ω), Φ n ω '' A ω = A ((θ ^ (n : ℤ)) ω)) := rfl

/-- Logical characterization of `PaperLib.Dynamics.SkewProduct.IsCocycleInvariant`. -/
@[grind =]
lemma isCocycleInvariant_iff {θ : Ω ≃ Ω} {Φ : ℕ → Ω → F → F} {A : Ω → Set F} :
    IsCocycleInvariant θ Φ A ↔ ∀ (n : ℕ) (ω : Ω), Φ n ω '' A ω = A ((θ ^ (n : ℤ)) ω) := Iff.rfl

/-- For a cocycle `Φ`, `IsCocycleInvariant` holds if and only if step-`1` invariance holds. -/
theorem IsCocycle.isCocycleInvariant_iff_one {θ : Ω ≃ Ω} {Φ : ℕ → Ω → F → F}
    (hΦ : IsCocycle θ Φ) {A : Ω → Set F} :
    IsCocycleInvariant θ Φ A ↔ ∀ ω : Ω, Φ 1 ω '' A ω = A (θ ω) := by
  refine ⟨fun h ω ↦ by simpa using h 1 ω, fun h1 n ↦ ?_⟩
  induction n with
  | zero =>
    intro ω
    ext y
    simp [hΦ.map_zero]
  | succ n ih =>
    intro ω
    have hcomp : Φ (n + 1) ω '' A ω = Φ 1 ((θ ^ (n : ℤ)) ω) '' (Φ n ω '' A ω) := by
      rw [← image_comp]
      exact image_congr fun x _ ↦ hΦ.map_succ n ω x
    rw [hcomp, ih ω, h1 ((θ ^ (n : ℤ)) ω)]
    have hexp : ((n + 1 : ℕ) : ℤ) = 1 + (n : ℤ) := by omega
    rw [hexp, zpow_add, zpow_one, Equiv.Perm.mul_apply]

/-- A two-sided trajectory `x : ℤ → F` is an entire solution of `(θ, Φ)` through `ω : Ω` if
`Φ (n - m).toNat ((θ ^ m) ω) (x m) = x n` for all `m ≤ n` in `ℤ`. -/
@[expose] def IsEntireSolution (θ : Ω ≃ Ω) (Φ : ℕ → Ω → F → F) (ω : Ω) (x : ℤ → F) : Prop :=
  ∀ ⦃m n : ℤ⦄, m ≤ n → Φ (n - m).toNat ((θ ^ m) ω) (x m) = x n

/-- Definitional unfolding of `PaperLib.Dynamics.SkewProduct.IsEntireSolution`. -/
lemma isEntireSolution_def (θ : Ω ≃ Ω) (Φ : ℕ → Ω → F → F) (ω : Ω) (x : ℤ → F) :
    IsEntireSolution θ Φ ω x =
      (∀ ⦃m n : ℤ⦄, m ≤ n → Φ (n - m).toNat ((θ ^ m) ω) (x m) = x n) := rfl

/-- Logical characterization of `PaperLib.Dynamics.SkewProduct.IsEntireSolution`. -/
@[grind =]
lemma isEntireSolution_iff {θ : Ω ≃ Ω} {Φ : ℕ → Ω → F → F} {ω : Ω} {x : ℤ → F} :
    IsEntireSolution θ Φ ω x ↔
      ∀ ⦃m n : ℤ⦄, m ≤ n → Φ (n - m).toNat ((θ ^ m) ω) (x m) = x n := Iff.rfl

/-- One-step characterization of entire solutions for any discrete cocycle `IsCocycle θ Φ`. -/
theorem IsCocycle.isEntireSolution_iff_step {θ : Ω ≃ Ω} {Φ : ℕ → Ω → F → F}
    (hΦ : IsCocycle θ Φ) {ω : Ω} {x : ℤ → F} :
    IsEntireSolution θ Φ ω x ↔ ∀ m : ℤ, Φ 1 ((θ ^ m) ω) (x m) = x (m + 1) := by
  refine ⟨fun hx m ↦ ?_, fun hstep m n hmn ↦ ?_⟩
  · have h := hx (Int.le_add_one le_rfl : m ≤ m + 1)
    simpa using h
  · have haux : ∀ k : ℕ, Φ k ((θ ^ m) ω) (x m) = x (m + k) := by
      intro k
      induction k with
      | zero => simp [hΦ.map_zero]
      | succ k ih =>
        rw [hΦ.map_succ k ((θ ^ m) ω) (x m), ih]
        have hz : (θ ^ (k : ℤ)) ((θ ^ m) ω) = (θ ^ (m + k)) ω := by
          rw [add_comm m (k : ℤ), zpow_add, Equiv.Perm.mul_apply]
        rw [hz, hstep (m + k)]
        congr 1
        omega
    have hk := haux (n - m).toNat
    have hmn_eq : m + ((n - m).toNat : ℤ) = n := by omega
    rwa [hmn_eq] at hk

/-- Time-translation covariance of `IsEntireSolution`. -/
theorem IsEntireSolution.shift {θ : Ω ≃ Ω} {Φ : ℕ → Ω → F → F} {ω : Ω} {x : ℤ → F}
    (hx : IsEntireSolution θ Φ ω x) (k : ℤ) :
    IsEntireSolution θ Φ ((θ ^ k) ω) (fun n ↦ x (n + k)) := by
  intro m n hmn
  have h1 : (n + k) - (m + k) = n - m := by omega
  have h2 : (θ ^ m) ((θ ^ k) ω) = (θ ^ (m + k)) ω := by
    rw [← Equiv.Perm.mul_apply, ← zpow_add]
  rw [h2, ← h1]
  exact hx (by omega : m + k ≤ n + k)

/-- The echo-state property: for every forcing history `ω : Ω`, there exists a unique entire
solution of `(θ, Φ)` through `ω`. -/
@[expose] def HasEchoStateProperty (θ : Ω ≃ Ω) (Φ : ℕ → Ω → F → F) : Prop :=
  ∀ ω : Ω, ∃! x : ℤ → F, IsEntireSolution θ Φ ω x

/-- Definitional unfolding of `PaperLib.Dynamics.SkewProduct.HasEchoStateProperty`. -/
lemma hasEchoStateProperty_def (θ : Ω ≃ Ω) (Φ : ℕ → Ω → F → F) :
    HasEchoStateProperty θ Φ = (∀ ω : Ω, ∃! x : ℤ → F, IsEntireSolution θ Φ ω x) := rfl

/-- Logical characterization of `PaperLib.Dynamics.SkewProduct.HasEchoStateProperty`. -/
@[grind =]
lemma hasEchoStateProperty_iff {θ : Ω ≃ Ω} {Φ : ℕ → Ω → F → F} :
    HasEchoStateProperty θ Φ ↔ ∀ ω : Ω, ∃! x : ℤ → F, IsEntireSolution θ Φ ω x := Iff.rfl

/-- Pullback attractor of a discrete skew-product system `(θ, Φ)` in a pseudometric space `F`:
a cocycle-invariant family `A` of nonempty compact subsets of `F` pullback-attracting every
nonempty bounded set `B ⊆ F` in directed extended Hausdorff semidistance `hausdorffESemidist`. -/
structure IsPullbackAttractor [PseudoMetricSpace F]
    (θ : Ω ≃ Ω) (Φ : ℕ → Ω → F → F) (A : Ω → Set F) : Prop where
  /-- Nonautonomous cocycle invariance `Φ n ω '' A ω = A ((θ ^ (n : ℤ)) ω)`. -/
  invariant : IsCocycleInvariant θ Φ A
  /-- Every fiber `A ω` is nonempty. -/
  nonempty : ∀ ω : Ω, (A ω).Nonempty
  /-- Every fiber `A ω` is compact. -/
  isCompact : ∀ ω : Ω, IsCompact (A ω)
  /-- Pullback attraction of every nonempty bounded subset `B ⊆ F`. -/
  pullback_tendsto : ∀ (ω : Ω) (B : Set F), B.Nonempty → IsBounded B →
    Tendsto (fun n : ℕ ↦ Metric.hausdorffESemidist (Φ n ((θ ^ (-(n : ℤ))) ω) '' B) (A ω))
      atTop (𝓝 0)

/-- Logical characterization of `PaperLib.Dynamics.SkewProduct.IsPullbackAttractor`. -/
@[grind =]
lemma isPullbackAttractor_iff [PseudoMetricSpace F]
    {θ : Ω ≃ Ω} {Φ : ℕ → Ω → F → F} {A : Ω → Set F} :
    IsPullbackAttractor θ Φ A ↔
      IsCocycleInvariant θ Φ A ∧
      (∀ ω : Ω, (A ω).Nonempty) ∧
      (∀ ω : Ω, IsCompact (A ω)) ∧
      (∀ (ω : Ω) (B : Set F), B.Nonempty → IsBounded B →
        Tendsto (fun n : ℕ ↦ Metric.hausdorffESemidist (Φ n ((θ ^ (-(n : ℤ))) ω) '' B) (A ω))
          atTop (𝓝 0)) :=
  ⟨fun h ↦ ⟨h.invariant, h.nonempty, h.isCompact, h.pullback_tendsto⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Real `sSup`-`infDist` reformulation of `IsPullbackAttractor` on a bounded pseudometric space
`F` (including any compact metric space `F`), where every image `Φ n ((θ ^ (-n)) ω) '' B` is
automatically bounded so `sSup` is never totalized. -/
theorem isPullbackAttractor_iff_sSup_infDist [PseudoMetricSpace F] [BoundedSpace F]
    {θ : Ω ≃ Ω} {Φ : ℕ → Ω → F → F} {A : Ω → Set F} :
    IsPullbackAttractor θ Φ A ↔
      IsCocycleInvariant θ Φ A ∧
      (∀ ω : Ω, (A ω).Nonempty) ∧
      (∀ ω : Ω, IsCompact (A ω)) ∧
      (∀ (ω : Ω) (B : Set F), B.Nonempty → IsBounded B →
        Tendsto (fun n : ℕ ↦
          sSup {r : ℝ | ∃ a ∈ Φ n ((θ ^ (-(n : ℤ))) ω) '' B, r = Metric.infDist a (A ω)})
          atTop (𝓝 0)) := by
  refine ⟨fun h ↦ ⟨h.invariant, h.nonempty, h.isCompact, fun ω B hBne hBbdd ↦ ?_⟩,
    fun ⟨hinv, hne, hcomp, htend⟩ ↦ ⟨hinv, hne, hcomp, fun ω B hBne hBbdd ↦ ?_⟩⟩
  · have h1 := h.pullback_tendsto ω B hBne hBbdd
    have hcont : ContinuousAt ENNReal.toReal 0 := ENNReal.continuousAt_toReal ENNReal.zero_ne_top
    have hreal : Tendsto (fun n : ℕ ↦
        Metric.hausdorffSemidist (Φ n ((θ ^ (-(n : ℤ))) ω) '' B) (A ω)) atTop (𝓝 0) := by
      have hcomp_t : Tendsto (fun n : ℕ ↦
          (Metric.hausdorffESemidist (Φ n ((θ ^ (-(n : ℤ))) ω) '' B) (A ω)).toReal)
          atTop (𝓝 (ENNReal.toReal 0)) := hcont.tendsto.comp h1
      rw [ENNReal.toReal_zero] at hcomp_t
      exact hcomp_t.congr fun n ↦ Metric.toReal_hausdorffESemidist _ _
    refine hreal.congr fun n ↦ ?_
    rw [Metric.hausdorffSemidist_eq_sSup_infDist]
    congr 1
    ext r
    simp [eq_comm]
  · have hreal : Tendsto (fun n : ℕ ↦
        Metric.hausdorffSemidist (Φ n ((θ ^ (-(n : ℤ))) ω) '' B) (A ω)) atTop (𝓝 0) := by
      refine (htend ω B hBne hBbdd).congr fun n ↦ ?_
      rw [Metric.hausdorffSemidist_eq_sSup_infDist]
      congr 1
      ext r
      simp [eq_comm]
    have hcont : Tendsto (fun n : ℕ ↦
        ENNReal.ofReal (Metric.hausdorffSemidist (Φ n ((θ ^ (-(n : ℤ))) ω) '' B) (A ω)))
        atTop (𝓝 (ENNReal.ofReal 0)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
    rw [ENNReal.ofReal_zero] at hcont
    refine hcont.congr fun n ↦ ?_
    exact Metric.ofReal_hausdorffSemidist (BoundedSpace.bounded_univ.subset (subset_univ _)) (hne ω)

/-- Any entire solution `x` through `ω` with bounded negative semiorbit `{x (-n) | n : ℕ}` has
`x 0 ∈ A ω` for every pullback attractor `A`. -/
theorem IsPullbackAttractor.eval_zero_mem_of_bounded_past [MetricSpace F]
    {θ : Ω ≃ Ω} {Φ : ℕ → Ω → F → F} {A : Ω → Set F}
    (hA : IsPullbackAttractor θ Φ A) {ω : Ω} {x : ℤ → F}
    (hx : IsEntireSolution θ Φ ω x) (hbdd : IsBounded (range fun n : ℕ ↦ x (-(n : ℤ)))) :
    x 0 ∈ A ω := by
  let B : Set F := range fun n : ℕ ↦ x (-(n : ℤ))
  have hBne : B.Nonempty := ⟨x 0, 0, by simp⟩
  have hmem : ∀ n : ℕ, x 0 ∈ Φ n ((θ ^ (-(n : ℤ))) ω) '' B := fun n ↦ by
    refine ⟨x (-(n : ℤ)), ⟨n, rfl⟩, ?_⟩
    have hstep := hx (by omega : -(n : ℤ) ≤ 0)
    simpa using hstep
  have hle : ∀ n : ℕ, Metric.infEDist (x 0) (A ω) ≤
      Metric.hausdorffESemidist (Φ n ((θ ^ (-(n : ℤ))) ω) '' B) (A ω) := fun n ↦
    Metric.infEDist_le_hausdorffESemidist (hmem n)
  have htend := hA.pullback_tendsto ω B hBne hbdd
  have hzero : Metric.infEDist (x 0) (A ω) ≤ 0 :=
    ge_of_tendsto htend (Eventually.of_forall hle)
  have hcl : x 0 ∈ closure (A ω) :=
    Metric.mem_closure_iff_infEDist_zero.mpr (le_antisymm hzero zero_le)
  rwa [(hA.isCompact ω).isClosed.closure_eq] at hcl

/-- Every element `y ∈ A ω` of a cocycle-invariant family extends coherently to a two-sided entire
solution `x : ℤ → F` with `x 0 = y` and `x m ∈ A ((θ ^ m) ω)` for all `m : ℤ`. -/
theorem IsCocycleInvariant.exists_entireSolution_mem {θ : Ω ≃ Ω} {Φ : ℕ → Ω → F → F}
    (hΦ : IsCocycle θ Φ) {A : Ω → Set F} (hinv : IsCocycleInvariant θ Φ A)
    {ω : Ω} {y : F} (hy : y ∈ A ω) :
    ∃ x : ℤ → F, IsEntireSolution θ Φ ω x ∧ x 0 = y ∧ ∀ m : ℤ, x m ∈ A ((θ ^ m) ω) := by
  classical
  have hsurj : ∀ (k : ℕ) (z : F), z ∈ A ((θ ^ (-(k : ℤ))) ω) →
      ∃ w ∈ A ((θ ^ (-((k + 1 : ℕ) : ℤ))) ω),
        Φ 1 ((θ ^ (-((k + 1 : ℕ) : ℤ))) ω) w = z := by
    intro k z hz
    have himg := hinv 1 ((θ ^ (-((k + 1 : ℕ) : ℤ))) ω)
    simp only [Nat.cast_one] at himg
    have hzpow : (θ ^ (1 : ℤ)) ((θ ^ (-((k + 1 : ℕ) : ℤ))) ω) = (θ ^ (-(k : ℤ))) ω := by
      rw [← Equiv.Perm.mul_apply, ← zpow_add]
      congr 2
      omega
    rw [hzpow] at himg
    rw [← himg] at hz
    rcases hz with ⟨w, hwA, hwz⟩
    exact ⟨w, hwA, hwz⟩
  let b : ∀ k : ℕ, {z : F // z ∈ A ((θ ^ (-(k : ℤ))) ω)} :=
    Nat.rec ⟨y, by simpa using hy⟩ fun k prev ↦
      ⟨(hsurj k prev.1 prev.2).choose, (hsurj k prev.1 prev.2).choose_spec.1⟩
  have hb_step : ∀ k : ℕ,
      Φ 1 ((θ ^ (-((k + 1 : ℕ) : ℤ))) ω) (b (k + 1)).1 = (b k).1 := fun k ↦
    (hsurj k (b k).1 (b k).2).choose_spec.2
  let x : ℤ → F := fun m ↦
    match m with
    | Int.ofNat k => Φ k ω y
    | Int.negSucc k => (b (k + 1)).1
  refine ⟨x, hΦ.isEntireSolution_iff_step.mpr fun m ↦ ?_, hΦ.map_zero ω y, fun m ↦ ?_⟩
  · cases m with
    | ofNat k =>
      have hm1 : (Int.ofNat k : ℤ) + 1 = Int.ofNat (k + 1) := rfl
      rw [hm1]
      change Φ 1 ((θ ^ (k : ℤ)) ω) (Φ k ω y) = Φ (k + 1) ω y
      exact (hΦ.map_succ k ω y).symm
    | negSucc k =>
      cases k with
      | zero =>
        change Φ 1 ((θ ^ (-1 : ℤ)) ω) (b 1).1 = Φ 0 ω y
        rw [hΦ.map_zero]
        exact hb_step 0
      | succ k =>
        have hm1 : Int.negSucc (k + 1) + 1 = Int.negSucc k := rfl
        rw [hm1]
        have hneg : Int.negSucc (k + 1) = -((k + 2 : ℕ) : ℤ) := rfl
        rw [hneg]
        exact hb_step (k + 1)
  · cases m with
    | ofNat k =>
      change Φ k ω y ∈ A ((θ ^ (k : ℤ)) ω)
      rw [← hinv k ω]
      exact ⟨y, hy, rfl⟩
    | negSucc k =>
      have hneg : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := rfl
      rw [hneg]
      exact (b (k + 1)).2

/-- Robinson entire-solution characterization of pullback attractor fibers on any bounded (in
particular, compact) metric space `X`: `A ω` is precisely the set of time-`0` values of entire
solutions of `(θ, Φ)` through `ω`. -/
theorem pullbackAttractor_fiber_eq_entireSolutions {X : Type*} [MetricSpace X] [BoundedSpace X]
    {θ : Ω ≃ Ω} {Φ : ℕ → Ω → X → X} (hΦ : IsCocycle θ Φ)
    {A : Ω → Set X} (hA : IsPullbackAttractor θ Φ A) (ω : Ω) :
    A ω = {y : X | ∃ x : ℤ → X, IsEntireSolution θ Φ ω x ∧ x 0 = y} := by
  ext y
  refine ⟨fun hy ↦ ?_, fun ⟨x, hx, hx0⟩ ↦ ?_⟩
  · obtain ⟨x, hx, hx0, _⟩ := hA.invariant.exists_entireSolution_mem hΦ hy
    exact ⟨x, hx, hx0⟩
  · rw [← hx0]
    exact hA.eval_zero_mem_of_bounded_past hx (BoundedSpace.bounded_univ.subset (subset_univ _))

/-- Uniqueness of pullback attractors on any bounded (in particular, compact) metric space `X`. -/
theorem IsPullbackAttractor.unique {X : Type*} [MetricSpace X] [BoundedSpace X]
    {θ : Ω ≃ Ω} {Φ : ℕ → Ω → X → X} (hΦ : IsCocycle θ Φ)
    {A₁ A₂ : Ω → Set X} (hA₁ : IsPullbackAttractor θ Φ A₁) (hA₂ : IsPullbackAttractor θ Φ A₂) :
    A₁ = A₂ := by
  ext ω y
  rw [pullbackAttractor_fiber_eq_entireSolutions hΦ hA₁ ω,
    pullbackAttractor_fiber_eq_entireSolutions hΦ hA₂ ω]

end AttractorsAndEntireSolutions

/-! ### Contraction Echo-State Mapping Theorem -/

section EchoStateContraction

variable {Ω E X : Type*} [TopologicalSpace Ω] [MetricSpace X]

/-- Echo-state operator `Ψ : C(Ω, X) → C(Ω, X)` sending `H` to `ω ↦ Φ₁ ω (H (θ.symm ω))`. -/
@[expose] def echoStateOp (θ : Ω ≃ₜ Ω) (Φ₁ : Ω → X → X) (hcont : Continuous (uncurry Φ₁))
    (H : C(Ω, X)) : C(Ω, X) where
  toFun ω := Φ₁ ω (H (θ.symm ω))
  continuous_toFun := hcont.comp (continuous_id.prodMk (H.continuous.comp θ.symm.continuous))

/-- Definitional unfolding of `PaperLib.Dynamics.SkewProduct.echoStateOp`. -/
lemma echoStateOp_def (θ : Ω ≃ₜ Ω) (Φ₁ : Ω → X → X) (hcont : Continuous (uncurry Φ₁))
    (H : C(Ω, X)) :
    ⇑(echoStateOp θ Φ₁ hcont H) = fun ω ↦ Φ₁ ω (H (θ.symm ω)) := rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.SkewProduct.echoStateOp`. -/
@[simp, grind =]
lemma echoStateOp_apply (θ : Ω ≃ₜ Ω) (Φ₁ : Ω → X → X) (hcont : Continuous (uncurry Φ₁))
    (H : C(Ω, X)) (ω : Ω) :
    echoStateOp θ Φ₁ hcont H ω = Φ₁ ω (H (θ.symm ω)) := rfl

/-- When `Ω` is compact and `Φ₁ ω` is uniformly `μ`-contracting (`μ < 1`), `echoStateOp` is a
`μ`-contraction (`ContractingWith μ`) on `C(Ω, X)`. -/
theorem contractingWith_echoStateOp [CompactSpace Ω] (θ : Ω ≃ₜ Ω)
    {Φ₁ : Ω → X → X} (hcont : Continuous (uncurry Φ₁))
    {μ : ℝ≥0} (hμ : μ < 1)
    (hcontr : ∀ (ω : Ω) (x y : X), dist (Φ₁ ω x) (Φ₁ ω y) ≤ μ * dist x y) :
    ContractingWith μ (echoStateOp θ Φ₁ hcont) := by
  refine ⟨hμ, LipschitzWith.of_dist_le_mul fun H₁ H₂ ↦ ?_⟩
  rw [ContinuousMap.dist_le (mul_nonneg μ.coe_nonneg dist_nonneg)]
  intro ω
  calc dist (echoStateOp θ Φ₁ hcont H₁ ω) (echoStateOp θ Φ₁ hcont H₂ ω)
    _ = dist (Φ₁ ω (H₁ (θ.symm ω))) (Φ₁ ω (H₂ (θ.symm ω))) := rfl
    _ ≤ μ * dist (H₁ (θ.symm ω)) (H₂ (θ.symm ω)) := hcontr ω _ _
    _ ≤ μ * dist H₁ H₂ :=
        mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist (θ.symm ω)) μ.coe_nonneg

/-- Unique continuous echo-state map `H ∈ C(Ω, X)` obtained as the Banach fixed point of
`echoStateOp`. -/
@[expose] noncomputable def echoStateMap [CompactSpace Ω] [CompactSpace X] [Nonempty X]
    (θ : Ω ≃ₜ Ω) {Φ₁ : Ω → X → X} (hcont : Continuous (uncurry Φ₁))
    {μ : ℝ≥0} (hμ : μ < 1)
    (hcontr : ∀ (ω : Ω) (x y : X), dist (Φ₁ ω x) (Φ₁ ω y) ≤ μ * dist x y) : C(Ω, X) :=
  have _ : Nonempty C(Ω, X) := ⟨ContinuousMap.const Ω (Classical.arbitrary X)⟩
  (contractingWith_echoStateOp θ hcont hμ hcontr).fixedPoint (echoStateOp θ Φ₁ hcont)

/-- Fixed-point equation `echoStateOp θ Φ₁ hcont (echoStateMap ...) = echoStateMap ...`. -/
@[simp, grind =]
theorem echoStateOp_echoStateMap [CompactSpace Ω] [CompactSpace X] [Nonempty X]
    (θ : Ω ≃ₜ Ω) {Φ₁ : Ω → X → X} (hcont : Continuous (uncurry Φ₁))
    {μ : ℝ≥0} (hμ : μ < 1)
    (hcontr : ∀ (ω : Ω) (x y : X), dist (Φ₁ ω x) (Φ₁ ω y) ≤ μ * dist x y) :
    echoStateOp θ Φ₁ hcont (echoStateMap θ hcont hμ hcontr) =
      echoStateMap θ hcont hμ hcontr := by
  let _ : Nonempty C(Ω, X) := ⟨ContinuousMap.const Ω (Classical.arbitrary X)⟩
  exact (contractingWith_echoStateOp θ hcont hμ hcontr).fixedPoint_isFixedPt

/-- Pointwise fixed-point equation `H ω = Φ₁ ω (H (θ.symm ω))` for `echoStateMap`. -/
theorem echoStateMap_apply [CompactSpace Ω] [CompactSpace X] [Nonempty X]
    (θ : Ω ≃ₜ Ω) {Φ₁ : Ω → X → X} (hcont : Continuous (uncurry Φ₁))
    {μ : ℝ≥0} (hμ : μ < 1)
    (hcontr : ∀ (ω : Ω) (x y : X), dist (Φ₁ ω x) (Φ₁ ω y) ≤ μ * dist x y) (ω : Ω) :
    echoStateMap θ hcont hμ hcontr ω =
      Φ₁ ω (echoStateMap θ hcont hμ hcontr (θ.symm ω)) :=
  (DFunLike.congr_fun (echoStateOp_echoStateMap θ hcont hμ hcontr) ω).symm

/-- Uniform convergence of iterates `(echoStateOp θ Φ₁ hcont)^[n] H₀ → echoStateMap` for every
initial continuous map `H₀ ∈ C(Ω, X)`. -/
theorem tendsto_iterate_echoStateOp [CompactSpace Ω] [CompactSpace X] [Nonempty X]
    (θ : Ω ≃ₜ Ω) {Φ₁ : Ω → X → X} (hcont : Continuous (uncurry Φ₁))
    {μ : ℝ≥0} (hμ : μ < 1)
    (hcontr : ∀ (ω : Ω) (x y : X), dist (Φ₁ ω x) (Φ₁ ω y) ≤ μ * dist x y)
    (H₀ : C(Ω, X)) :
    Tendsto (fun n : ℕ ↦ (echoStateOp θ Φ₁ hcont)^[n] H₀) atTop
      (𝓝 (echoStateMap θ hcont hμ hcontr)) := by
  let _ : Nonempty C(Ω, X) := ⟨H₀⟩
  exact (contractingWith_echoStateOp θ hcont hμ hcontr).tendsto_iterate_fixedPoint H₀

/-- **Contraction Echo-State Mapping Theorem**: under uniform `μ`-contraction (`0 ≤ μ < 1`), there
exists a unique continuous map `H ∈ C(Ω, X)` satisfying `∀ ω, H ω = Φ 1 ω (H (θ.symm ω))`, and
every iterate sequence `(echoStateOp θ (Φ 1) hcont)^[n] H₀` converges to `H` in `C(Ω, X)`. -/
theorem existsUnique_echoStateMap_of_contraction [CompactSpace Ω] [CompactSpace X] [Nonempty X]
    (θ : Ω ≃ₜ Ω) {Φ : ℕ → Ω → X → X} (hcont : Continuous (uncurry (Φ 1)))
    {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hcontr : ∀ (ω : Ω) (x y : X), dist (Φ 1 ω x) (Φ 1 ω y) ≤ μ * dist x y) :
    ∃! H : C(Ω, X), (∀ ω : Ω, H ω = Φ 1 ω (H (θ.symm ω))) ∧
      ∀ H₀ : C(Ω, X), Tendsto (fun n : ℕ ↦ (echoStateOp θ (Φ 1) hcont)^[n] H₀) atTop (𝓝 H) := by
  let μnn : ℝ≥0 := ⟨μ, hμ0⟩
  have hμnn : μnn < 1 := Subtype.mk_lt_mk.mpr hμ1
  have hcontr' : ∀ (ω : Ω) (x y : X), dist (Φ 1 ω x) (Φ 1 ω y) ≤ μnn * dist x y := hcontr
  let H := echoStateMap θ hcont hμnn hcontr'
  refine ⟨H, ⟨echoStateMap_apply θ hcont hμnn hcontr',
    tendsto_iterate_echoStateOp θ hcont hμnn hcontr'⟩, ?_⟩
  rintro H' ⟨hH', _⟩
  have hfp : IsFixedPt (echoStateOp θ (Φ 1) hcont) H' := by
    ext ω
    exact (hH' ω).symm
  let _ : Nonempty C(Ω, X) := ⟨H'⟩
  exact (contractingWith_echoStateOp θ hcont hμnn hcontr').fixedPoint_unique hfp

omit [MetricSpace X] in
/-- For any cocycle `Φ`, the sequence `n ↦ H ((θ ^ (n - 1 : ℤ)) ω)` built from a map `H : Ω → X`
satisfying `∀ ω, H ω = Φ 1 ω (H (θ.symm ω))` is an entire solution of `(θ, Φ)` through `ω`. -/
theorem isEntireSolution_echoStateMap (θ : Ω ≃ₜ Ω) {Φ : ℕ → Ω → X → X}
    (hΦ : IsCocycle θ.toEquiv Φ) {H : Ω → X}
    (hH : ∀ ω : Ω, H ω = Φ 1 ω (H (θ.symm ω))) (ω : Ω) :
    IsEntireSolution θ.toEquiv Φ ω (fun n : ℤ ↦ H ((θ ^ (n - 1 : ℤ)) ω)) := by
  refine hΦ.isEntireSolution_iff_step.mpr fun m ↦ ?_
  rw [homeomorph_toEquiv_zpow_apply]
  have hsymm : H ((θ ^ (m - 1 : ℤ)) ω) = H (θ.symm ((θ ^ m) ω)) := by
    congr 1
    have h1 : m - 1 = -1 + m := by omega
    rw [h1, zpow_add, Homeomorph.mul_apply, zpow_neg_one, Homeomorph.inv_apply]
  have hadd : (m + 1) - 1 = m := by omega
  rw [hsymm, ← hH ((θ ^ m) ω), hadd]

omit [MetricSpace X] in
/-- Pullback cocycle identity `H (θ.symm ω) = Φ n ((θ ^ (-n)) ω) (H (θ.symm ((θ ^ (-n)) ω)))` for
any fixed point of the echo-state equation. -/
theorem echoStateMap_pullback_eq (θ : Ω ≃ₜ Ω) {Φ : ℕ → Ω → X → X}
    (hΦ : IsCocycle θ.toEquiv Φ) {H : Ω → X}
    (hH : ∀ ω : Ω, H ω = Φ 1 ω (H (θ.symm ω))) (n : ℕ) (ω : Ω) :
    H (θ.symm ω) =
      Φ n ((θ.toEquiv ^ (-(n : ℤ))) ω) (H (θ.symm ((θ.toEquiv ^ (-(n : ℤ))) ω))) := by
  have hent := isEntireSolution_echoStateMap θ hΦ hH ω (m := -(n : ℤ)) (n := 0) (by omega)
  dsimp only at hent
  have h0 : (0 : ℤ) - 1 = -1 := by omega
  have hsub : ((0 : ℤ) - -(n : ℤ)).toNat = n := by omega
  have h0_apply : (θ ^ (-1 : ℤ)) ω = θ.symm ω := by simp
  have hn_apply : (θ ^ (-(n : ℤ) - 1)) ω = θ.symm ((θ.toEquiv ^ (-(n : ℤ))) ω) := by
    rw [homeomorph_toEquiv_zpow_apply]
    have h1 : -(n : ℤ) - 1 = -1 + -(n : ℤ) := by omega
    rw [h1, zpow_add, Homeomorph.mul_apply, zpow_neg_one, Homeomorph.inv_apply]
  rw [hsub, h0, h0_apply, hn_apply] at hent
  exact hent.symm

omit [TopologicalSpace Ω] in
/-- Uniqueness of entire solutions on a bounded (or compact) metric space `X` under uniform
`μ`-contraction (`0 ≤ μ < 1`). -/
theorem entireSolution_eq_of_contraction [BoundedSpace X]
    {θ : Ω ≃ Ω} {Φ : ℕ → Ω → X → X} (hΦ : IsCocycle θ Φ)
    {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hcontr : ∀ (ω : Ω) (x y : X), dist (Φ 1 ω x) (Φ 1 ω y) ≤ μ * dist x y)
    {ω : Ω} {x y : ℤ → X}
    (hx : IsEntireSolution θ Φ ω x) (hy : IsEntireSolution θ Φ ω y) :
    x = y := by
  obtain ⟨D, hD⟩ := Metric.boundedSpace_iff.mp ‹BoundedSpace X›
  ext k
  have hle : ∀ n : ℕ, dist (x k) (y k) ≤ μ ^ n * D := fun n ↦ by
    have hx' := hx (by omega : k - (n : ℤ) ≤ k)
    have hy' := hy (by omega : k - (n : ℤ) ≤ k)
    have hsub : (k - (k - (n : ℤ))).toNat = n := by omega
    rw [hsub] at hx' hy'
    rw [← hx', ← hy']
    exact (hΦ.dist_le_pow_of_one hμ0 hcontr n ((θ ^ (k - (n : ℤ))) ω) _ _).trans
      (mul_le_mul_of_nonneg_left (hD _ _) (pow_nonneg hμ0 n))
  have htend : Tendsto (fun n : ℕ ↦ μ ^ n * D) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hμ0 hμ1).mul_const D
  exact dist_le_zero.mp (ge_of_tendsto htend (Eventually.of_forall hle))

/-- Uniform `μ`-contraction (`0 ≤ μ < 1`) on a nonempty compact metric space `X` over a compact
base `(Ω, θ)` implies the echo-state property `HasEchoStateProperty`. -/
theorem hasEchoStateProperty_of_contraction [CompactSpace Ω] [CompactSpace X] [Nonempty X]
    (θ : Ω ≃ₜ Ω) {Φ : ℕ → Ω → X → X} (hΦ : IsCocycle θ.toEquiv Φ)
    (hcont : Continuous (uncurry (Φ 1)))
    {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hcontr : ∀ (ω : Ω) (x y : X), dist (Φ 1 ω x) (Φ 1 ω y) ≤ μ * dist x y) :
    HasEchoStateProperty θ.toEquiv Φ := by
  obtain ⟨H, ⟨hH, _⟩, _⟩ := existsUnique_echoStateMap_of_contraction θ hcont hμ0 hμ1 hcontr
  intro ω
  refine ⟨fun n : ℤ ↦ H ((θ ^ (n - 1 : ℤ)) ω), isEntireSolution_echoStateMap θ hΦ hH ω,
    fun y hy ↦ (entireSolution_eq_of_contraction hΦ hμ0 hμ1 hcontr
      (isEntireSolution_echoStateMap θ hΦ hH ω) hy).symm⟩

/-- For any fixed point `H` of `echoStateOp`, the singleton fiber family
`A ω := {H (θ.symm ω)}` is the unique pullback attractor of `(θ, Φ)` on `X`. -/
theorem isPullbackAttractor_echoStateMap [CompactSpace X]
    (θ : Ω ≃ₜ Ω) {Φ : ℕ → Ω → X → X} (hΦ : IsCocycle θ.toEquiv Φ)
    {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hcontr : ∀ (ω : Ω) (x y : X), dist (Φ 1 ω x) (Φ 1 ω y) ≤ μ * dist x y)
    {H : Ω → X} (hH : ∀ ω : Ω, H ω = Φ 1 ω (H (θ.symm ω))) :
    IsPullbackAttractor θ.toEquiv Φ (fun ω ↦ {H (θ.symm ω)}) where
  invariant n ω := by
    ext y
    simp only [mem_image, mem_singleton_iff, exists_eq_left]
    have hpb := echoStateMap_pullback_eq θ hΦ hH n ((θ.toEquiv ^ (n : ℤ)) ω)
    have hcancel : (θ.toEquiv ^ (-(n : ℤ))) ((θ.toEquiv ^ (n : ℤ)) ω) = ω := by
      rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
    rw [hcancel] at hpb
    rw [← hpb, eq_comm]
  nonempty ω := singleton_nonempty _
  isCompact ω := isCompact_singleton
  pullback_tendsto ω B _ _ := by
    obtain ⟨D, hD⟩ := Metric.boundedSpace_iff.mp (inferInstance : BoundedSpace X)
    have hle : ∀ n : ℕ,
        Metric.hausdorffESemidist (Φ n ((θ.toEquiv ^ (-(n : ℤ))) ω) '' B) {H (θ.symm ω)} ≤
          ENNReal.ofReal (μ ^ n * D) := fun n ↦ by
      refine Metric.hausdorffESemidist_le_iff.mpr ?_
      rintro _ ⟨b, _, rfl⟩
      rw [Metric.infEDist_singleton, edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpb := echoStateMap_pullback_eq θ hΦ hH n ω
      calc dist (Φ n ((θ.toEquiv ^ (-(n : ℤ))) ω) b) (H (θ.symm ω))
        _ = dist (Φ n ((θ.toEquiv ^ (-(n : ℤ))) ω) b)
              (Φ n ((θ.toEquiv ^ (-(n : ℤ))) ω) (H (θ.symm ((θ.toEquiv ^ (-(n : ℤ))) ω)))) := by
            rw [← hpb]
        _ ≤ μ ^ n * dist b (H (θ.symm ((θ.toEquiv ^ (-(n : ℤ))) ω))) :=
            hΦ.dist_le_pow_of_one hμ0 hcontr n ((θ.toEquiv ^ (-(n : ℤ))) ω) _ _
        _ ≤ μ ^ n * D := mul_le_mul_of_nonneg_left (hD _ _) (pow_nonneg hμ0 n)
    have htend_real : Tendsto (fun n : ℕ ↦ μ ^ n * D) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hμ0 hμ1).mul_const D
    have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (μ ^ n * D)) atTop (𝓝 (ENNReal.ofReal 0)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_real
    rw [ENNReal.ofReal_zero] at htend
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
      (fun _ ↦ zero_le) hle

/-- Specialization of `existsUnique_echoStateMap_of_contraction` to input-driven cocycles
`cocycleStep θ.toEquiv π₀ g`. -/
theorem existsUnique_echoStateMap_cocycleStep [TopologicalSpace E]
    [CompactSpace Ω] [CompactSpace X] [Nonempty X]
    (θ : Ω ≃ₜ Ω) {π₀ : Ω → E} {g : E → X → X}
    (hπ₀ : Continuous π₀) (hg : Continuous (uncurry g))
    {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hcontr : ∀ (u : E) (x y : X), dist (g u x) (g u y) ≤ μ * dist x y) :
    ∃! H : C(Ω, X), (∀ ω : Ω, H ω = g (π₀ (θ ω)) (H (θ.symm ω))) ∧
      ∀ H₀ : C(Ω, X),
        Tendsto (fun n : ℕ ↦ (echoStateOp θ (cocycleStep θ.toEquiv π₀ g 1)
          (continuous_cocycleStep_one θ hπ₀ hg))^[n] H₀) atTop (𝓝 H) :=
  existsUnique_echoStateMap_of_contraction θ (continuous_cocycleStep_one θ hπ₀ hg) hμ0 hμ1
    (fun ω x y ↦ hcontr (π₀ (θ ω)) x y)

/-- Specialization of `hasEchoStateProperty_of_contraction` to input-driven cocycles
`cocycleStep θ.toEquiv π₀ g`. -/
theorem hasEchoStateProperty_cocycleStep [TopologicalSpace E]
    [CompactSpace Ω] [CompactSpace X] [Nonempty X]
    (θ : Ω ≃ₜ Ω) {π₀ : Ω → E} {g : E → X → X}
    (hπ₀ : Continuous π₀) (hg : Continuous (uncurry g))
    {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hcontr : ∀ (u : E) (x y : X), dist (g u x) (g u y) ≤ μ * dist x y) :
    HasEchoStateProperty θ.toEquiv (cocycleStep θ.toEquiv π₀ g) :=
  hasEchoStateProperty_of_contraction θ (isCocycle_cocycleStep θ.toEquiv π₀ g)
    (continuous_cocycleStep_one θ hπ₀ hg) hμ0 hμ1 (fun ω x y ↦ hcontr (π₀ (θ ω)) x y)

end EchoStateContraction

end PaperLib.Dynamics.SkewProduct
