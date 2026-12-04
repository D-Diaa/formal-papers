module

public import PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.Probability.Concentration.HansonWright.Basic
public import PaperLib.Probability.Concentration.SubGamma
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import PaperLib.Probability.RandomMatrix.GaussianSubspace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Topology.MetricSpace.Cover

import PaperLib.Probability.RandomMatrix.SpectralConcentration
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Oblivious Subspace Embeddings, Johnson–Lindenstrauss Sketching, and Sketched Least Squares

Non-asymptotic theory of `ε`-subspace embeddings, oblivious subspace embeddings (OSEs),
sub-Gaussian and Gaussian Johnson–Lindenstrauss (JL) sketching, approximate matrix
multiplication (AMM), sketched least squares, and sketch-based preconditioning over `ℝ`:

1. `IsSubspaceEmbedding`, `IsObliviousSubspaceEmbedding`, definitional/simplification APIs,
   monotonicity in `(ε, δ, V, d)`, closedness/measurability, and `⊥`/`1` specializations.
2. `isSubspaceEmbedding_of_net` (quarter-net sphere lifting), `subgaussianJL_singleVector_prob`
   (Hanson–Wright row quadratic-form concentration), `subgaussianJL_subspaceEmbedding_prob`, and
   `gaussianJL_subspaceEmbedding_prob` (`scaledGaussianMatrix`).
3. Singular-value preservation `singVal_mul_orthonormal_mem_Icc_sqrt` and
   `singVal_mul_orthonormal_mem_Icc` for orthonormal columns `Uᵀ * U = 1`.
4. Polarization and AMM bounds `amm_opNorm_toEuclideanLin_le`, `amm_spectralOpNorm_le`, and
   `amm_l2OpNorm_le`.
5. Sarlós–Woodruff sketched least-squares bounds `sketchedLeastSquares_sqrt_relError_le`,
   `sketchedLeastSquares_relError_le`, and `obliviousSketch_leastSquares_prob`.
6. Blendenpik / LSRN preconditioning `preconditioned_norm_sq_bounds`,
   `preconditioned_singVal_bounds`, `preconditioned_condNumber_sqrt_le`, and
   `preconditioned_condNumber_le`.
7. Positive and negative non-vacuity and sharpness witnesses for the main results.

All results are proved unconditionally under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators InnerProductSpace Matrix NNReal

namespace NumericalAnalysis.RandomizedNLA

/-! ### 1. Subspace embeddings and oblivious subspace embeddings -/

section SubspaceEmbeddingAPI

/-- A real `m × n` matrix `S` is an `ε`-*subspace embedding* for a subspace
`V : Submodule ℝ (EuclideanSpace ℝ (Fin n))` if every `x ∈ V` satisfies
`(1 - ε) * ‖x‖ ^ 2 ≤ ‖S.toEuclideanLin x‖ ^ 2 ≤ (1 + ε) * ‖x‖ ^ 2`. -/
def IsSubspaceEmbedding {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (ε : ℝ) : Prop :=
  ∀ x ∈ V, (1 - ε) * ‖x‖ ^ 2 ≤ ‖S.toEuclideanLin x‖ ^ 2 ∧
    ‖S.toEuclideanLin x‖ ^ 2 ≤ (1 + ε) * ‖x‖ ^ 2

/-- Definitional unfolding of `IsSubspaceEmbedding`. -/
theorem isSubspaceEmbedding_def {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (ε : ℝ) :
    IsSubspaceEmbedding S V ε ↔
      ∀ x ∈ V, (1 - ε) * ‖x‖ ^ 2 ≤ ‖S.toEuclideanLin x‖ ^ 2 ∧
        ‖S.toEuclideanLin x‖ ^ 2 ≤ (1 + ε) * ‖x‖ ^ 2 :=
  Iff.rfl

/-- Simplification characterization of `IsSubspaceEmbedding`. -/
@[simp, grind =]
theorem isSubspaceEmbedding_iff {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℝ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {ε : ℝ} :
    IsSubspaceEmbedding S V ε ↔
      ∀ x ∈ V, (1 - ε) * ‖x‖ ^ 2 ≤ ‖S.toEuclideanLin x‖ ^ 2 ∧
        ‖S.toEuclideanLin x‖ ^ 2 ≤ (1 + ε) * ‖x‖ ^ 2 :=
  Iff.rfl

/-- Any matrix is an `ε`-subspace embedding for the trivial subspace `⊥`. -/
theorem isSubspaceEmbedding_bot {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) :
    IsSubspaceEmbedding S ⊥ ε := by
  intro x hx; rw [Submodule.mem_bot] at hx; subst hx; simp

/-- The `n × n` identity matrix is an `ε`-subspace embedding for any subspace whenever `0 ≤ ε`. -/
theorem isSubspaceEmbedding_one {n : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) {ε : ℝ}
    (hε : 0 ≤ ε) :
    IsSubspaceEmbedding (1 : Matrix (Fin n) (Fin n) ℝ) V ε := by
  intro x _
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
  exact ⟨by nlinarith [sq_nonneg ‖x‖], by nlinarith [sq_nonneg ‖x‖]⟩

/-- Monotonicity of `IsSubspaceEmbedding` in the distortion parameter `ε ≤ ε'`. -/
theorem IsSubspaceEmbedding.mono_eps {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℝ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {ε ε' : ℝ}
    (hS : IsSubspaceEmbedding S V ε) (hε : ε ≤ ε') :
    IsSubspaceEmbedding S V ε' := fun x hx ↦
  ⟨(mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans (hS x hx).1,
    (hS x hx).2.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))⟩

/-- Monotonicity of `IsSubspaceEmbedding` under restriction to a smaller subspace `V' ≤ V`. -/
theorem IsSubspaceEmbedding.mono_submodule {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℝ}
    {V V' : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {ε : ℝ}
    (hS : IsSubspaceEmbedding S V ε) (hV : V' ≤ V) :
    IsSubspaceEmbedding S V' ε := fun x hx ↦ hS x (hV hx)

/-- Monotonicity of `IsSubspaceEmbedding` simultaneously in `V' ≤ V` and `ε ≤ ε'`. -/
theorem IsSubspaceEmbedding.mono {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℝ}
    {V V' : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {ε ε' : ℝ}
    (hS : IsSubspaceEmbedding S V ε) (hV : V' ≤ V) (hε : ε ≤ ε') :
    IsSubspaceEmbedding S V' ε' :=
  (hS.mono_submodule hV).mono_eps hε

/-- Lower squared-norm bound from `IsSubspaceEmbedding`. -/
theorem IsSubspaceEmbedding.le_norm_sq {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℝ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {ε : ℝ}
    (hS : IsSubspaceEmbedding S V ε) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ V) :
    (1 - ε) * ‖x‖ ^ 2 ≤ ‖S.toEuclideanLin x‖ ^ 2 :=
  (hS x hx).1

/-- Upper squared-norm bound from `IsSubspaceEmbedding`. -/
theorem IsSubspaceEmbedding.norm_sq_le {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℝ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {ε : ℝ}
    (hS : IsSubspaceEmbedding S V ε) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ V) :
    ‖S.toEuclideanLin x‖ ^ 2 ≤ (1 + ε) * ‖x‖ ^ 2 :=
  (hS x hx).2

/-- Absolute squared-norm distortion bound `|‖S x‖ ^ 2 - ‖x‖ ^ 2| ≤ ε * ‖x‖ ^ 2`. -/
theorem IsSubspaceEmbedding.abs_norm_sq_sub_le {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℝ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {ε : ℝ}
    (hS : IsSubspaceEmbedding S V ε) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ V) :
    |‖S.toEuclideanLin x‖ ^ 2 - ‖x‖ ^ 2| ≤ ε * ‖x‖ ^ 2 :=
  abs_le.mpr ⟨by linarith [(hS x hx).1], by linarith [(hS x hx).2]⟩

/-- On any nontrivial subspace `V ≠ ⊥`, an `ε`-subspace embedding forces `0 ≤ ε`. -/
theorem IsSubspaceEmbedding.eps_nonneg_of_ne_bot {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℝ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {ε : ℝ}
    (hS : IsSubspaceEmbedding S V ε) (hV : V ≠ ⊥) : 0 ≤ ε := by
  obtain ⟨x, hxV, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
  exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hS.abs_norm_sq_sub_le hxV)) hpos

/-- Lower Euclidean-norm bound `√(1 - ε) * ‖x‖ ≤ ‖S x‖` for `x ∈ V`. -/
theorem IsSubspaceEmbedding.sqrt_mul_norm_le {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℝ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {ε : ℝ}
    (hS : IsSubspaceEmbedding S V ε) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ V) :
    Real.sqrt (1 - ε) * ‖x‖ ≤ ‖S.toEuclideanLin x‖ := by
  by_cases h1ε : 0 ≤ 1 - ε
  · refine (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mp ?_
    rw [mul_pow, Real.sq_sqrt h1ε]; exact hS.le_norm_sq hx
  · push Not at h1ε; rw [Real.sqrt_eq_zero_of_nonpos h1ε.le, zero_mul]; exact norm_nonneg _

/-- Upper Euclidean-norm bound `‖S x‖ ≤ √(1 + ε) * ‖x‖` for `x ∈ V`. -/
theorem IsSubspaceEmbedding.norm_le_sqrt_mul {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℝ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {ε : ℝ}
    (hS : IsSubspaceEmbedding S V ε) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ V) :
    ‖S.toEuclideanLin x‖ ≤ Real.sqrt (1 + ε) * ‖x‖ := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
  have h1ε : 0 ≤ 1 + ε :=
    nonneg_of_mul_nonneg_left ((sq_nonneg ‖S.toEuclideanLin x‖).trans (hS.norm_sq_le hx)) hpos
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt h1ε]; exact hS.norm_sq_le hx

/-- If `ε < 1`, an `ε`-subspace embedding has trivial kernel on `V`. -/
theorem IsSubspaceEmbedding.eq_zero_of_apply_eq_zero {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℝ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {ε : ℝ}
    (hS : IsSubspaceEmbedding S V ε) (hε : ε < 1) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ V) (h0 : S.toEuclideanLin x = 0) : x = 0 := by
  have hle := hS.le_norm_sq hx
  rw [h0, norm_zero, zero_pow two_ne_zero] at hle
  have hsq : ‖x‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle (sub_pos.mpr hε)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

/-- If `ε < 1`, an `ε`-subspace embedding acts injectively on `V`. -/
theorem IsSubspaceEmbedding.injOn {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℝ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {ε : ℝ}
    (hS : IsSubspaceEmbedding S V ε) (hε : ε < 1) :
    Set.InjOn S.toEuclideanLin V := fun x hx y hy hxy ↦
  sub_eq_zero.mp (hS.eq_zero_of_apply_eq_zero hε (V.sub_mem hx hy) (by rw [map_sub, hxy, sub_self]))

/-- If `ε < 1`, `S.toEuclideanLin` preserves the dimension of `V`. -/
theorem IsSubspaceEmbedding.finrank_map_eq {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℝ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {ε : ℝ}
    (hS : IsSubspaceEmbedding S V ε) (hε : ε < 1) :
    Module.finrank ℝ (V.map S.toEuclideanLin) = Module.finrank ℝ V := by
  have hmap : V.map S.toEuclideanLin = LinearMap.range (S.toEuclideanLin.comp V.subtype) := by
    ext y; simp only [Submodule.mem_map, LinearMap.mem_range, LinearMap.comp_apply,
      Submodule.coe_subtype, Subtype.exists, exists_prop]
  rw [hmap]
  exact LinearMap.finrank_range_of_inj fun x y h ↦ Subtype.ext (hS.injOn hε x.2 y.2 h)

/-- The subspace-embedding event `{S | IsSubspaceEmbedding S V ε}` is closed in `Matrix (Fin m)
(Fin n) ℝ`. -/
theorem isClosed_setOf_isSubspaceEmbedding {m n : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (ε : ℝ) :
    IsClosed {S : Matrix (Fin m) (Fin n) ℝ | IsSubspaceEmbedding S V ε} := by
  have hset : {S : Matrix (Fin m) (Fin n) ℝ | IsSubspaceEmbedding S V ε} =
      ⋂ x : V, {S : Matrix (Fin m) (Fin n) ℝ |
        (1 - ε) * ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤ ‖S.toEuclideanLin x‖ ^ 2 ∧
          ‖S.toEuclideanLin x‖ ^ 2 ≤ (1 + ε) * ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2} := by
    ext S; simp only [isSubspaceEmbedding_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h x ↦ h x.1 x.2, fun h x hx ↦ h ⟨x, hx⟩⟩
  rw [hset]; refine isClosed_iInter fun x ↦ ?_
  have hnorm_eq : (fun S : Matrix (Fin m) (Fin n) ℝ ↦ ‖S.toEuclideanLin x‖ ^ 2) =
      fun S ↦ ∑ i : Fin m, (∑ j : Fin n, S i j * (x : EuclideanSpace ℝ (Fin n)) j) ^ 2 := by
    funext S; rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Real.norm_eq_abs, sq_abs]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hcont : Continuous fun S : Matrix (Fin m) (Fin n) ℝ ↦ ‖S.toEuclideanLin x‖ ^ 2 := by
    rw [hnorm_eq]; fun_prop
  exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)

/-- The subspace-embedding event `{S | IsSubspaceEmbedding S V ε}` is measurable. -/
theorem measurableSet_setOf_isSubspaceEmbedding {m n : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (ε : ℝ) :
    MeasurableSet {S : Matrix (Fin m) (Fin n) ℝ | IsSubspaceEmbedding S V ε} :=
  (isClosed_setOf_isSubspaceEmbedding V ε).measurableSet

/-- A measure `μ` on real `m × n` sketching matrices is a `(d, ε, δ)`-*oblivious subspace
embedding* if every subspace `V : Submodule ℝ (EuclideanSpace ℝ (Fin n))` of dimension at most `d`
is `ε`-embedded by `S ~ μ` with probability at least `1 - δ`. -/
def IsObliviousSubspaceEmbedding {m n : ℕ} (μ : Measure (Matrix (Fin m) (Fin n) ℝ))
    (d : ℕ) (ε δ : ℝ) : Prop :=
  ∀ V : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ V ≤ d →
    1 - δ ≤ μ.real {S | IsSubspaceEmbedding S V ε}

/-- Definitional unfolding of `IsObliviousSubspaceEmbedding`. -/
theorem isObliviousSubspaceEmbedding_def {m n : ℕ} (μ : Measure (Matrix (Fin m) (Fin n) ℝ))
    (d : ℕ) (ε δ : ℝ) :
    IsObliviousSubspaceEmbedding μ d ε δ ↔
      ∀ V : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ V ≤ d →
        1 - δ ≤ μ.real {S | IsSubspaceEmbedding S V ε} :=
  Iff.rfl

/-- Simplification characterization of `IsObliviousSubspaceEmbedding`. -/
@[simp, grind =]
theorem isObliviousSubspaceEmbedding_iff {m n : ℕ} {μ : Measure (Matrix (Fin m) (Fin n) ℝ)}
    {d : ℕ} {ε δ : ℝ} :
    IsObliviousSubspaceEmbedding μ d ε δ ↔
      ∀ V : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ V ≤ d →
        1 - δ ≤ μ.real {S | IsSubspaceEmbedding S V ε} :=
  Iff.rfl

/-- Monotonicity of `IsObliviousSubspaceEmbedding` in the target dimension `d' ≤ d`. -/
theorem IsObliviousSubspaceEmbedding.mono_dim {m n : ℕ}
    {μ : Measure (Matrix (Fin m) (Fin n) ℝ)} {d d' : ℕ} {ε δ : ℝ}
    (hμ : IsObliviousSubspaceEmbedding μ d ε δ) (hd : d' ≤ d) :
    IsObliviousSubspaceEmbedding μ d' ε δ :=
  fun V hV ↦ hμ V (hV.trans hd)

/-- Monotonicity of `IsObliviousSubspaceEmbedding` in the failure probability `δ ≤ δ'`. -/
theorem IsObliviousSubspaceEmbedding.mono_delta {m n : ℕ}
    {μ : Measure (Matrix (Fin m) (Fin n) ℝ)} {d : ℕ} {ε δ δ' : ℝ}
    (hμ : IsObliviousSubspaceEmbedding μ d ε δ) (hδ : δ ≤ δ') :
    IsObliviousSubspaceEmbedding μ d ε δ' :=
  fun V hV ↦ (sub_le_sub_left hδ 1).trans (hμ V hV)

/-- Monotonicity of `IsObliviousSubspaceEmbedding` in the distortion `ε ≤ ε'`. -/
theorem IsObliviousSubspaceEmbedding.mono_eps {m n : ℕ}
    {μ : Measure (Matrix (Fin m) (Fin n) ℝ)} [IsFiniteMeasure μ] {d : ℕ} {ε ε' δ : ℝ}
    (hμ : IsObliviousSubspaceEmbedding μ d ε δ) (hε : ε ≤ ε') :
    IsObliviousSubspaceEmbedding μ d ε' δ :=
  fun V hV ↦ (hμ V hV).trans (measureReal_mono (fun _ hS ↦ hS.mono_eps hε) (measure_ne_top μ _))

/-- Combined monotonicity of `IsObliviousSubspaceEmbedding` in `d' ≤ d`, `ε ≤ ε'`, and `δ ≤ δ'`. -/
theorem IsObliviousSubspaceEmbedding.mono {m n : ℕ}
    {μ : Measure (Matrix (Fin m) (Fin n) ℝ)} [IsFiniteMeasure μ] {d d' : ℕ} {ε ε' δ δ' : ℝ}
    (hμ : IsObliviousSubspaceEmbedding μ d ε δ) (hd : d' ≤ d) (hε : ε ≤ ε') (hδ : δ ≤ δ') :
    IsObliviousSubspaceEmbedding μ d' ε' δ' :=
  ((hμ.mono_dim hd).mono_eps hε).mono_delta hδ

/-- Every probability measure on sketching matrices is a `(0, ε, δ)`-oblivious subspace
embedding whenever `0 ≤ δ`. -/
theorem isObliviousSubspaceEmbedding_zero_dim {m n : ℕ}
    (μ : Measure (Matrix (Fin m) (Fin n) ℝ)) [IsProbabilityMeasure μ] {ε δ : ℝ}
    (hδ : 0 ≤ δ) :
    IsObliviousSubspaceEmbedding μ 0 ε δ := by
  intro V hV
  have hbot : V = ⊥ := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hV)
  subst hbot
  have huniv : {S : Matrix (Fin m) (Fin n) ℝ | IsSubspaceEmbedding S ⊥ ε} = Set.univ := by
    ext S; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact isSubspaceEmbedding_bot S ε
  rw [huniv, probReal_univ]; linarith

/-- The Dirac measure at the `n × n` identity matrix is an oblivious subspace embedding for every
dimension `d` whenever `0 ≤ ε` and `0 ≤ δ`. -/
theorem isObliviousSubspaceEmbedding_dirac_one {n : ℕ} (d : ℕ) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    IsObliviousSubspaceEmbedding (Measure.dirac (1 : Matrix (Fin n) (Fin n) ℝ)) d ε δ := by
  intro V _
  have hmem : (1 : Matrix (Fin n) (Fin n) ℝ) ∈
      {S : Matrix (Fin n) (Fin n) ℝ | IsSubspaceEmbedding S V ε} :=
    isSubspaceEmbedding_one V hε
  have hmeas := measurableSet_setOf_isSubspaceEmbedding (m := n) V ε
  rw [Measure.real_def, Measure.dirac_apply' (1 : Matrix (Fin n) (Fin n) ℝ) hmeas,
    Set.indicator_of_mem hmem, Pi.one_apply, ENNReal.toReal_one]
  linarith

end SubspaceEmbeddingAPI

/-! ### 2. Quarter-net lifting and sub-Gaussian / Gaussian JL OSE bounds -/

section NetLifting

private def distortionLin {m n : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (S : Matrix (Fin m) (Fin n) ℝ) : V →ₗ[ℝ] V where
  toFun x :=
    let z : EuclideanSpace ℝ (Fin n) := (Sᵀ * S).toEuclideanLin x.1 - x.1
    ⟨V.starProjection z, Submodule.starProjection_apply_mem V z⟩
  map_add' x y := by
    apply Subtype.ext
    simp only [Submodule.coe_add, map_add, add_sub_add_comm]
  map_smul' c x := by
    apply Subtype.ext
    change V.starProjection ((Sᵀ * S).toEuclideanLin (c • x.1) - c • x.1) =
      c • V.starProjection ((Sᵀ * S).toEuclideanLin x.1 - x.1)
    rw [map_smul, ← smul_sub, map_smul]

private lemma inner_distortionLin {m n : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (S : Matrix (Fin m) (Fin n) ℝ) (x y : V) :
    ⟪distortionLin V S x, y⟫_ℝ =
      ⟪S.toEuclideanLin x.1, S.toEuclideanLin y.1⟫_ℝ - ⟪x.1, y.1⟫_ℝ := by
  set z : EuclideanSpace ℝ (Fin n) := (Sᵀ * S).toEuclideanLin x.1 - x.1
  have h0 : ⟪z - V.starProjection z, y.1⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal' V _).mp (Submodule.sub_starProjection_mem_orthogonal z) y.1 y.2
  rw [inner_sub_left, sub_eq_zero] at h0
  change ⟪V.starProjection z, y.1⟫_ℝ = _
  rw [← h0]; dsimp only [z]; rw [inner_sub_left]; congr 1
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  have hadj : Sᵀ.toEuclideanLin = LinearMap.adjoint S.toEuclideanLin := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (A := S))
  change ⟪Sᵀ.toEuclideanLin (S.toEuclideanLin x.1), y.1⟫_ℝ = _
  rw [hadj, LinearMap.adjoint_inner_left]

private lemma inner_distortionLin_self {m n : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (S : Matrix (Fin m) (Fin n) ℝ) (w : V) :
    ⟪distortionLin V S w, w⟫_ℝ = ‖S.toEuclideanLin w.1‖ ^ 2 - ‖w.1‖ ^ 2 := by
  rw [inner_distortionLin, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- **Quarter-net lifting theorem**: if `N ⊆ Metric.sphere (0 : V) 1` is a `(1 / 4)`-cover of the
unit sphere of `V` and `|‖S u‖ ^ 2 - 1| ≤ ε / 2` for every `u ∈ N`, then `S` is an
`ε`-subspace embedding for `V`. -/
theorem isSubspaceEmbedding_of_net {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {N : Set V}
    (hNs : N ⊆ Metric.sphere (0 : V) 1)
    (hcover : Metric.IsCover (1 / 4 : ℝ≥0) (Metric.sphere (0 : V) 1) N)
    {ε : ℝ} (hN : ∀ u ∈ N, |‖S.toEuclideanLin u.1‖ ^ 2 - 1| ≤ ε / 2) :
    IsSubspaceEmbedding S V ε := by
  have hsymm : ∀ x y : V, ⟪distortionLin V S x, y⟫_ℝ = ⟪x, distortionLin V S y⟫_ℝ := fun x y ↦ by
    rw [real_inner_comm (distortionLin V S y) x, inner_distortionLin, inner_distortionLin,
      real_inner_comm (S.toEuclideanLin y.1), real_inner_comm y.1]
  have hN_bound : ∀ u ∈ N, |⟪distortionLin V S u, u⟫_ℝ| ≤ ε / 2 := fun u hu ↦ by
    have hunorm : ‖u.1‖ = 1 := by
      simpa only [Submodule.norm_coe] using mem_sphere_zero_iff_norm.mp (hNs hu)
    rw [inner_distortionLin_self, hunorm, one_pow]; exact hN u hu
  intro v hv
  have hquad := ProbabilityTheory.abs_inner_self_le_of_isCover_sphere_quarter
    hsymm hcover hN_bound ⟨v, hv⟩
  rw [inner_distortionLin_self, show ‖(⟨v, hv⟩ : V)‖ = ‖v‖ from rfl,
    show 2 * (ε / 2) * ‖v‖ ^ 2 = ε * ‖v‖ ^ 2 by ring] at hquad
  obtain ⟨hlo, hhi⟩ := abs_sub_le_iff.mp hquad; exact ⟨by linarith, by linarith⟩

end NetLifting

section SubGaussianJL

/-- Exponential rate constant `1 / (512 * K ^ 2 + 8 * K)` in the single-vector sub-Gaussian JL
concentration bound for entry sub-Gaussian parameter `K > 0`. -/
def subgaussianJLRate (K : ℝ≥0) : ℝ := 1 / (512 * (K : ℝ) ^ 2 + 8 * (K : ℝ))

/-- Definitional unfolding of `subgaussianJLRate`. -/
theorem subgaussianJLRate_def (K : ℝ≥0) :
    subgaussianJLRate K = 1 / (512 * (K : ℝ) ^ 2 + 8 * (K : ℝ)) := by rfl

/-- Positivity of `subgaussianJLRate K` when `0 < K`. -/
theorem subgaussianJLRate_pos {K : ℝ≥0} (hK : 0 < K) : 0 < subgaussianJLRate K := by
  have hK' : (0 : ℝ) < K := hK; rw [subgaussianJLRate_def]; positivity

/-- Sample-complexity prefactor `4 * (512 * K ^ 2 + 8 * K)` in the sub-Gaussian JL OSE theorem. -/
def subgaussianJLExpConst (K : ℝ≥0) : ℝ := 4 * (512 * (K : ℝ) ^ 2 + 8 * (K : ℝ))

/-- Definitional unfolding of `subgaussianJLExpConst`. -/
theorem subgaussianJLExpConst_def (K : ℝ≥0) :
    subgaussianJLExpConst K = 4 * (512 * (K : ℝ) ^ 2 + 8 * (K : ℝ)) := by rfl

/-- Positivity of `subgaussianJLExpConst K` when `0 < K`. -/
theorem subgaussianJLExpConst_pos {K : ℝ≥0} (hK : 0 < K) : 0 < subgaussianJLExpConst K := by
  have hK' : (0 : ℝ) < K := hK; rw [subgaussianJLExpConst_def]; positivity

private lemma row_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m n : ℕ}
    {Z : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hindep : iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ Z ω p.1 p.2) P) (i : Fin m) :
    iIndepFun (fun j : Fin n ↦ fun ω ↦ Z ω i j) P :=
  hindep.precomp (g := fun j : Fin n ↦ (i, j)) fun _ _ h ↦ (Prod.ext_iff.mp h).2

private lemma rowSum_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m n : ℕ} {Z : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hindep : iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ Z ω p.1 p.2) P)
    {K : ℝ≥0} (hsubG : ∀ i j, HasSubgaussianMGF (fun ω ↦ Z ω i j) K P)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) (i : Fin m) :
    HasSubgaussianMGF (fun ω ↦ ∑ j : Fin n, x j * Z ω i j) K P := by
  have hindep_row : iIndepFun (fun j : Fin n ↦ fun ω ↦ x j * Z ω i j) P :=
    (row_iIndepFun hindep i).comp (fun j u ↦ x j * u) fun _ ↦ measurable_const_mul _
  let c : Fin n → ℝ≥0 := fun j ↦ ⟨x j ^ 2, sq_nonneg (x j)⟩
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hindep_row (s := Finset.univ)
    (c := fun j ↦ c j * K) fun j _ ↦ (hsubG i j).const_mul (x j)
  have hnorm : ∑ j : Fin n, x j ^ 2 = 1 := by
    have hsq := congrArg (· ^ 2) hx
    rw [one_pow, EuclideanSpace.norm_sq_eq] at hsq
    simpa only [Real.norm_eq_abs, sq_abs] using hsq
  have hc1 : ∑ j : Fin n, c j = 1 := NNReal.coe_injective <| by
    rw [NNReal.coe_sum]; simp only [c, NNReal.coe_one]; exact hnorm
  rwa [show ∑ j : Fin n, c j * K = K by rw [← Finset.sum_mul, hc1, one_mul]] at hsum

private lemma integral_rowSum_sq_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m n : ℕ} {Z : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hindep : iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ Z ω p.1 p.2) P)
    (hiso : ∀ i j, ∫ ω, Z ω i j ^ 2 ∂P = 1)
    {K : ℝ≥0} (hsubG : ∀ i j, HasSubgaussianMGF (fun ω ↦ Z ω i j) K P)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) (i : Fin m) :
    ∫ ω, (∑ j : Fin n, x j * Z ω i j) ^ 2 ∂P = 1 := by
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j k ↦ x j * x k
  have hquad : ∀ ω, (∑ j : Fin n, x j * Z ω i j) ^ 2 =
      quadForm A (fun j ω ↦ Z ω i j) ω := fun ω ↦ by
    rw [quadForm_def, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; simp [A]; ring
  simp_rw [hquad]
  rw [integral_quadForm_eq_sum_diag A (row_iIndepFun hindep i) (fun j ↦ (hsubG i j).integrable)
    (fun j ↦ ((hsubG i j).memLp 2).integrable_sq) (fun j ↦ (hsubG i j).integral_eq_zero)]
  have hnorm : ∑ j : Fin n, x j ^ 2 = 1 := by
    have hsq1 := congrArg (· ^ 2) hx
    rw [one_pow, EuclideanSpace.norm_sq_eq] at hsq1
    simpa only [Real.norm_eq_abs, sq_abs] using hsq1
  calc ∑ j : Fin n, A j j * ∫ ω, Z ω i j ^ 2 ∂P
      = ∑ j : Fin n, x j ^ 2 := Finset.sum_congr rfl fun j _ ↦ by
        rw [hiso i j, mul_one]; simp [A, sq]
    _ = 1 := hnorm

private lemma iIndepFun_rowSum_sq_sub_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m n : ℕ} {Z : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hindep : iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ Z ω p.1 p.2) P)
    (hZ_ae : ∀ p : Fin m × Fin n, AEMeasurable (fun ω ↦ Z ω p.1 p.2) P)
    (x : EuclideanSpace ℝ (Fin n)) :
    iIndepFun (fun (i : Fin m) ω ↦ (∑ j : Fin n, x j * Z ω i j) ^ 2 - 1) P := by
  let S : Fin m → Finset (Fin m × Fin n) := fun i ↦ Finset.univ.image fun j : Fin n ↦ (i, j)
  have hdisj : Pairwise (Function.onFun Disjoint S) := by
    intro i₁ i₂ hne; rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨_, hj1⟩ := h1; obtain ⟨_, hj2⟩ := h2
    exact hne ((Prod.ext_iff.mp hj1).1.trans (Prod.ext_iff.mp hj2).1.symm)
  let φ : (i : Fin m) → ((p : S i) → ℝ) → ℝ :=
    fun i u ↦ (∑ j : Fin n, x j * u ⟨(i, j), Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩) ^ 2 - 1
  exact ((hindep.finsets_comp hZ_ae S hdisj).comp φ fun i ↦ by dsimp [φ]; fun_prop).congr
    fun _ ↦ Filter.Eventually.of_forall fun _ ↦ rfl

private lemma norm_sq_scaledMatrix_eq {m n : ℕ} (Z : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (hm : 0 < m) :
    ‖((1 / Real.sqrt (m : ℝ)) • Z).toEuclideanLin x‖ ^ 2 =
      (1 / (m : ℝ)) * ∑ i : Fin m, (∑ j : Fin n, x j * Z i j) ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ i : Fin m,
      ‖(((1 / Real.sqrt (m : ℝ)) • Z).toEuclideanLin x) i‖ ^ 2 =
        (1 / (m : ℝ)) * (∑ j : Fin n, x j * Z i j) ^ 2 := fun i ↦ by
    have hcoord : (((1 / Real.sqrt (m : ℝ)) • Z).toEuclideanLin x) i =
        (1 / Real.sqrt (m : ℝ)) * ∑ j : Fin n, x j * Z i j := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hcoord, Real.norm_eq_abs, sq_abs, mul_pow, one_div, inv_pow,
      Real.sq_sqrt hm_pos.le, one_div]
  simp_rw [hterm, ← Finset.mul_sum]

/-- **Single-vector sub-Gaussian JL quadratic-form concentration**: for a probability space
`(Ω, P)` and random matrix `Z : Ω → Matrix (Fin m) (Fin n) ℝ` with independent, isotropic
(`∫ ω, Z ω i j ^ 2 ∂P = 1`), `K`-sub-Gaussian (`0 < K`) entries, let
`S ω = (1 / √m) • Z ω`. Then for every unit vector `x : EuclideanSpace ℝ (Fin n)` and every
`0 < t ≤ 1`,
`P.real {ω | |‖(S ω).toEuclideanLin x‖ ^ 2 - 1| > t} ≤
  2 * exp (-subgaussianJLRate K * t ^ 2 * m)`. -/
theorem subgaussianJL_singleVector_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m n : ℕ} {Z : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hindep : iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ Z ω p.1 p.2) P)
    (hiso : ∀ i j, ∫ ω, Z ω i j ^ 2 ∂P = 1)
    {K : ℝ≥0} (hK : 0 < K) (hsubG : ∀ i j, HasSubgaussianMGF (fun ω ↦ Z ω i j) K P)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    P.real {ω | t < |‖((1 / Real.sqrt (m : ℝ)) • Z ω).toEuclideanLin x‖ ^ 2 - 1|} ≤
      2 * Real.exp (-subgaussianJLRate K * t ^ 2 * (m : ℝ)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
    exact ((measureReal_mono (Set.subset_univ _) (measure_ne_top P _)).trans_eq
      probReal_univ).trans (by norm_num)
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hK' : (0 : ℝ) < K := hK
  have hZ_ae : ∀ p : Fin m × Fin n, AEMeasurable (fun ω ↦ Z ω p.1 p.2) P :=
    fun p ↦ (hsubG p.1 p.2).aemeasurable
  let R : Fin m → Ω → ℝ := fun i ω ↦ (∑ j : Fin n, x j * Z ω i j) ^ 2 - 1
  have hR_subG : ∀ i : Fin m, HasTwoSidedSubGammaMGF (R i) (256 * K ^ 2) (4 * K) P := fun i ↦ by
    have hsg := hasTwoSidedSubGammaMGF_sq_sub_integral_of_hasSubgaussianMGF
      (rowSum_hasSubgaussianMGF hindep hsubG hx i)
    simpa [R, integral_rowSum_sq_eq_one hindep hiso hsubG hx i] using hsg
  have hsum_sg : HasTwoSidedSubGammaMGF (fun ω ↦ ∑ i : Fin m, R i ω)
      (m * (256 * K ^ 2)) (4 * K) P := by
    refine (HasTwoSidedSubGammaMGF.sum_of_iIndepFun (iIndepFun_rowSum_sq_sub_one hindep hZ_ae x)
      fun i _ ↦ hR_subG i).mono ?_ (Finset.sup_le fun _ _ ↦ le_rfl)
    simp [Finset.sum_const, nsmul_eq_mul]
  have htail := hsum_sg.measureReal_abs_ge_le (t := (m : ℝ) * t) (by positivity)
  have hset_sub :
      {ω | t < |‖((1 / Real.sqrt (m : ℝ)) • Z ω).toEuclideanLin x‖ ^ 2 - 1|} ⊆
        {ω | (m : ℝ) * t ≤ |∑ i : Fin m, R i ω|} := by
    intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [norm_sq_scaledMatrix_eq (Z ω) x hm_pos] at hω
    have hsum_eq : ∑ i : Fin m, R i ω =
        (∑ i : Fin m, (∑ j : Fin n, x j * Z ω i j) ^ 2) - (m : ℝ) := by
      simp [R, Finset.sum_sub_distrib]
    have hdiff_eq : (1 / (m : ℝ)) * ∑ i : Fin m, (∑ j : Fin n, x j * Z ω i j) ^ 2 - 1 =
        (1 / (m : ℝ)) * ∑ i : Fin m, R i ω := by rw [hsum_eq]; field_simp [hm_real.ne']
    rw [hdiff_eq, abs_mul, abs_of_pos (one_div_pos.mpr hm_real), one_div, inv_mul_eq_div,
      lt_div_iff₀ hm_real] at hω
    linarith
  have hexp_le : -((m : ℝ) * t) ^ 2 / (2 * (((m * (256 * K ^ 2) : ℝ≥0) : ℝ) +
      ((4 * K : ℝ≥0) : ℝ) * ((m : ℝ) * t))) ≤ -subgaussianJLRate K * t ^ 2 * (m : ℝ) := by
    push_cast
    have hden_pos : 0 < 2 * ((m : ℝ) * (256 * (K : ℝ) ^ 2) + 4 * (K : ℝ) * ((m : ℝ) * t)) := by
      positivity
    have hden_le : 2 * ((m : ℝ) * (256 * (K : ℝ) ^ 2) + 4 * (K : ℝ) * ((m : ℝ) * t)) ≤
        (m : ℝ) * (512 * (K : ℝ) ^ 2 + 8 * (K : ℝ)) := by
      nlinarith [show 4 * (K : ℝ) * ((m : ℝ) * t) ≤ 4 * (K : ℝ) * (m : ℝ) by nlinarith]
    have hfrac : (t ^ 2 * (m : ℝ)) / (512 * (K : ℝ) ^ 2 + 8 * (K : ℝ)) ≤
        ((m : ℝ) * t) ^ 2 /
          (2 * ((m : ℝ) * (256 * (K : ℝ) ^ 2) + 4 * (K : ℝ) * ((m : ℝ) * t))) := by
      rw [div_le_div_iff₀ (by positivity) hden_pos]
      exact (mul_le_mul_of_nonneg_left hden_le (by positivity)).trans_eq (by ring)
    rw [subgaussianJLRate_def, neg_div, show -(1 / (512 * (K : ℝ) ^ 2 + 8 * (K : ℝ))) * t ^ 2 *
        (m : ℝ) = -(t ^ 2 * (m : ℝ) / (512 * (K : ℝ) ^ 2 + 8 * (K : ℝ))) by ring]
    exact neg_le_neg hfrac
  exact (measureReal_mono hset_sub (measure_ne_top P _)).trans
    (htail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) zero_le_two))

private lemma measurable_sketchMap {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hZ_ae : ∀ p : Fin m × Fin n, AEMeasurable (fun ω ↦ Z ω p.1 p.2) P) :
    AEMeasurable (fun ω ↦ (1 / Real.sqrt (m : ℝ)) • Z ω) P := by
  have hZ : AEMeasurable Z P := by
    rw [show Z = fun ω ↦ Matrix.of (fun i j ↦ Z ω i j) by funext ω; ext i j; rfl]
    exact (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      (measurable_pi_apply j).comp (measurable_pi_apply i)).comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ hZ_ae (i, j))
  exact hZ.const_smul (1 / Real.sqrt (m : ℝ))

/-- **Sub-Gaussian Johnson–Lindenstrauss Oblivious Subspace Embedding**: if `Z` has independent,
isotropic, `K`-sub-Gaussian (`0 < K`) entries under `P`, `0 < ε < 1`, `0 < δ`, and
`m ≥ subgaussianJLExpConst K * ε⁻¹ ^ 2 * (d * Real.log 9 + Real.log (2 / δ))`, then the
pushforward law `P.map (fun ω ↦ (1 / √(m : ℝ)) • Z ω)` is a `(d, ε, δ)`-oblivious subspace
embedding. -/
theorem subgaussianJL_subspaceEmbedding_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m n d : ℕ} {Z : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hindep : iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ Z ω p.1 p.2) P)
    (hiso : ∀ i j, ∫ ω, Z ω i j ^ 2 ∂P = 1)
    {K : ℝ≥0} (hK : 0 < K) (hsubG : ∀ i j, HasSubgaussianMGF (fun ω ↦ Z ω i j) K P)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (hm : subgaussianJLExpConst K * ε⁻¹ ^ 2 *
      ((d : ℝ) * Real.log 9 + Real.log (2 / δ)) ≤ (m : ℝ)) :
    IsObliviousSubspaceEmbedding (P.map (fun ω ↦ (1 / Real.sqrt (m : ℝ)) • Z ω)) d ε δ := by
  let sketch : Ω → Matrix (Fin m) (Fin n) ℝ := fun ω ↦ (1 / Real.sqrt (m : ℝ)) • Z ω
  have hsketch_ae := measurable_sketchMap fun p : Fin m × Fin n ↦ (hsubG p.1 p.2).aemeasurable
  intro V hV
  let good : Set (Matrix (Fin m) (Fin n) ℝ) := {S | IsSubspaceEmbedding S V ε}
  rw [Measure.real_def,
    Measure.map_apply_of_aemeasurable hsketch_ae (measurableSet_setOf_isSubspaceEmbedding V ε)]
  change 1 - δ ≤ P.real (sketch ⁻¹' good)
  obtain ⟨N, hNs, hcov, hNcard, _⟩ :=
    ProbabilityTheory.exists_finset_sphere_quarter_net_quadForm V
  let badVec : V → Set Ω := fun u ↦ {ω | ε / 2 < |‖(sketch ω).toEuclideanLin u.1‖ ^ 2 - 1|}
  have hcompl_sub : (sketch ⁻¹' good)ᶜ ⊆ ⋃ u ∈ N, badVec u := by
    intro ω hω; rw [Set.mem_compl_iff, Set.mem_preimage] at hω; rw [Set.mem_iUnion₂]
    by_contra hnot; push Not at hnot
    exact hω (isSubspaceEmbedding_of_net (sketch ω) hNs hcov fun u hu ↦ by
      simpa [badVec] using hnot u hu)
  have hpoint : ∀ u ∈ N,
      P.real (badVec u) ≤ 2 * Real.exp (-subgaussianJLRate K * (ε / 2) ^ 2 * (m : ℝ)) := by
    intro u hu
    have hu_norm : ‖u.1‖ = 1 := by
      simpa only [Submodule.norm_coe] using mem_sphere_zero_iff_norm.mp (hNs hu)
    exact subgaussianJL_singleVector_prob hindep hiso hK hsubG hu_norm (by linarith) (by linarith)
  have hbad_le : P.real (sketch ⁻¹' good)ᶜ ≤ δ := by
    have hC_pos : 0 < subgaussianJLExpConst K := subgaussianJLExpConst_pos hK
    have hrate_eq : subgaussianJLRate K * (ε / 2) ^ 2 * (m : ℝ) =
        (m : ℝ) / (subgaussianJLExpConst K * ε⁻¹ ^ 2) := by
      rw [subgaussianJLRate_def, subgaussianJLExpConst_def]; field_simp [hε0.ne']; ring
    have hexp_arg : (d : ℝ) * Real.log 9 + Real.log (2 / δ) ≤
        subgaussianJLRate K * (ε / 2) ^ 2 * (m : ℝ) := by
      rw [hrate_eq, le_div_iff₀ (by positivity)]; linarith
    have hexp_le : Real.exp (-subgaussianJLRate K * (ε / 2) ^ 2 * (m : ℝ)) ≤
        Real.exp (-((d : ℝ) * Real.log 9 + Real.log (2 / δ))) :=
      Real.exp_le_exp.mpr (by linarith)
    have hrhs_eq : (9 : ℝ) ^ d *
        (2 * Real.exp (-((d : ℝ) * Real.log 9 + Real.log (2 / δ)))) = δ := by
      rw [Real.exp_neg, Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num),
        Real.exp_log (by positivity)]; field_simp [hδ0.ne']
    calc P.real (sketch ⁻¹' good)ᶜ
        ≤ P.real (⋃ u ∈ N, badVec u) := measureReal_mono hcompl_sub (measure_ne_top P _)
      _ ≤ ∑ u ∈ N, P.real (badVec u) := measureReal_biUnion_finset_le N badVec
      _ ≤ ∑ _u ∈ N, (2 * Real.exp (-subgaussianJLRate K * (ε / 2) ^ 2 * (m : ℝ))) :=
          Finset.sum_le_sum fun u hu ↦ hpoint u hu
      _ = (N.card : ℝ) * (2 * Real.exp (-subgaussianJLRate K * (ε / 2) ^ 2 * (m : ℝ))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (9 : ℝ) ^ d * (2 * Real.exp (-subgaussianJLRate K * (ε / 2) ^ 2 * (m : ℝ))) :=
          mul_le_mul_of_nonneg_right (hNcard.trans (pow_le_pow_right₀ (by norm_num) hV))
            (by positivity)
      _ ≤ (9 : ℝ) ^ d * (2 * Real.exp (-((d : ℝ) * Real.log 9 + Real.log (2 / δ)))) := by gcongr
      _ = δ := hrhs_eq
  have huniv : (1 : ℝ) ≤ P.real (sketch ⁻¹' good) + P.real (sketch ⁻¹' good)ᶜ := by
    rw [← probReal_univ (μ := P), ← Set.union_compl_self (sketch ⁻¹' good)]
    exact measureReal_union_le (sketch ⁻¹' good) (sketch ⁻¹' good)ᶜ
  linarith

/-- **Sharp Gaussian Johnson–Lindenstrauss Oblivious Subspace Embedding**: for `0 < ε < 1`,
`0 < δ ≤ 1`, and `m ≥ 48 * ε⁻¹ ^ 2 * (d * Real.log 9 + Real.log (2 / δ))`, the scaled Gaussian
matrix measure `TauCeti.Probability.scaledGaussianMatrix m n (√(m : ℝ))⁻¹` is a
`(d, ε, δ)`-oblivious subspace embedding. -/
theorem gaussianJL_subspaceEmbedding_prob {m n d : ℕ} {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hm : 48 * ε⁻¹ ^ 2 * ((d : ℝ) * Real.log 9 + Real.log (2 / δ)) ≤ (m : ℝ)) :
    IsObliviousSubspaceEmbedding
      (TauCeti.Probability.scaledGaussianMatrix m n (Real.sqrt (m : ℝ))⁻¹) d ε δ := by
  have hlog9_nonneg : 0 ≤ Real.log 9 := Real.log_nonneg (by norm_num)
  have hlogδ_pos : 0 < Real.log (2 / δ) := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  have hm_pos : 0 < m := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hm)
  intro V hV
  rw [TauCeti.Probability.scaledGaussianMatrix_def, Measure.real_def,
    Measure.map_apply_of_aemeasurable (continuous_const_smul _).measurable.aemeasurable
      (measurableSet_setOf_isSubspaceEmbedding V ε)]
  change 1 - δ ≤ (TauCeti.Probability.stdGaussianMatrix m n).real
    ((fun G : Matrix (Fin m) (Fin n) ℝ ↦ (Real.sqrt (m : ℝ))⁻¹ • G) ⁻¹'
      {S | IsSubspaceEmbedding S V ε})
  have hset_eq : (fun G : Matrix (Fin m) (Fin n) ℝ ↦ (Real.sqrt (m : ℝ))⁻¹ • G) ⁻¹'
      {S | IsSubspaceEmbedding S V ε} =
      {P : Matrix (Fin m) (Fin n) ℝ |
        ∀ v ∈ V, (1 - ε) * ‖v‖ ^ 2 ≤ (1 / (m : ℝ)) * ‖WithLp.toLp 2 (P *ᵥ v.ofLp)‖ ^ 2 ∧
          (1 / (m : ℝ)) * ‖WithLp.toLp 2 (P *ᵥ v.ofLp)‖ ^ 2 ≤ (1 + ε) * ‖v‖ ^ 2} := by
    ext P; simp only [Set.mem_preimage, Set.mem_ofPred_eq, isSubspaceEmbedding_iff]
    refine forall₂_congr fun v _ ↦ ?_
    have hnorm : ‖((Real.sqrt (m : ℝ))⁻¹ • P).toEuclideanLin v‖ ^ 2 =
        (1 / (m : ℝ)) * ‖WithLp.toLp 2 (P *ᵥ v.ofLp)‖ ^ 2 := by
      rw [← one_div, norm_sq_scaledMatrix_eq P v hm_pos, one_div]; congr 1
      rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]; simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [hnorm]
  rw [hset_eq]
  have hgauss := ProbabilityTheory.measureReal_subspace_norm_sq_stdGaussianMatrix_ge m hε0 hε1 V
  have hexp_bound : 2 * (9 : ℝ) ^ (Module.finrank ℝ V) *
      Real.exp (-(ProbabilityTheory.johnsonConst / 4) * ε ^ 2 * (m : ℝ)) ≤ δ := by
    have hrate : -(ProbabilityTheory.johnsonConst / 4) * ε ^ 2 * (m : ℝ) ≤
        -((d : ℝ) * Real.log 9 + Real.log (2 / δ)) := by
      rw [ProbabilityTheory.johnsonConst_def]
      have harg : (d : ℝ) * Real.log 9 + Real.log (2 / δ) ≤ (1 / 48) * ε ^ 2 * (m : ℝ) :=
        (show (d : ℝ) * Real.log 9 + Real.log (2 / δ) = (1 / 48) * ε ^ 2 *
          (48 * ε⁻¹ ^ 2 * ((d : ℝ) * Real.log 9 + Real.log (2 / δ))) by
            field_simp [hε0.ne']).symm ▸ mul_le_mul_of_nonneg_left hm (by positivity)
      linarith
    calc 2 * (9 : ℝ) ^ (Module.finrank ℝ V) *
          Real.exp (-(ProbabilityTheory.johnsonConst / 4) * ε ^ 2 * (m : ℝ))
        ≤ 2 * (9 : ℝ) ^ d * Real.exp (-((d : ℝ) * Real.log 9 + Real.log (2 / δ))) := by
          have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 9) hV; gcongr
      _ = δ := by
          rw [Real.exp_neg, Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num),
            Real.exp_log (by positivity)]; field_simp [hδ0.ne']
  linarith

end SubGaussianJL

/-! ### 3. Singular-value preservation for orthonormal columns -/

section SingularValuePreservation

private lemma identity_singularValues_eq_one {d : ℕ} (k : ℕ) (hk : k < min d d) :
    ((1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin).singularValues k = 1 := by
  have h1 : Matrix.OrderedSVD.singVal (1 : Matrix (Fin d) (Fin d) ℝ) ⟨k, hk⟩ = 1 := by
    have hdiag : (1 : Matrix (Fin d) (Fin d) ℝ) =
        Matrix.OrderedSVD.rectDiag d d (fun _ ↦ (1 : ℝ)) := by
      ext a b; simp [Matrix.one_apply, Matrix.OrderedSVD.rectDiag_apply, Fin.ext_iff]
    rw [hdiag]
    exact Matrix.OrderedSVD.singVal_rectDiag d d (fun _ ↦ 1) (fun _ ↦ zero_le_one)
      (fun _ _ _ ↦ le_rfl) ⟨k, hk⟩
  simpa [Matrix.OrderedSVD.singVal_def] using h1

/-- **Square-root singular-value sandwich for `S * U`**: if `U : Matrix (Fin n) (Fin d) ℝ` has
orthonormal columns (`Uᵀ * U = 1`) and `S` is an `ε`-subspace embedding for
`LinearMap.range U.toEuclideanLin` with `ε ≤ 1`, then for every `i : Fin (min m d)` (with `d ≤ m`),
`√(1 - ε) ≤ singVal (S * U) i ≤ √(1 + ε)`. -/
theorem singVal_mul_orthonormal_mem_Icc_sqrt {m n d : ℕ} {S : Matrix (Fin m) (Fin n) ℝ}
    {U : Matrix (Fin n) (Fin d) ℝ} {ε : ℝ}
    (hU : Uᵀ * U = 1) (hS : IsSubspaceEmbedding S (LinearMap.range U.toEuclideanLin) ε)
    (hε1 : ε ≤ 1) (hdm : d ≤ m) (i : Fin (min m d)) :
    Real.sqrt (1 - ε) ≤ Matrix.OrderedSVD.singVal (S * U) i ∧
      Matrix.OrderedSVD.singVal (S * U) i ≤ Real.sqrt (1 + ε) := by
  have hU_isom : ∀ x : EuclideanSpace ℝ (Fin d), ‖U.toEuclideanLin x‖ = ‖x‖ := fun x ↦ by
    have hinner := U.inner_toEuclideanLin_toEuclideanLin 1 x
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
      Matrix.conjTranspose_eq_transpose_of_trivial, hU, real_inner_self_eq_norm_sq] at hinner
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hinner
  have hcomp : ∀ x : EuclideanSpace ℝ (Fin d),
      (S * U).toEuclideanLin x = S.toEuclideanLin (U.toEuclideanLin x) := fun x ↦ by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  have hlow : ∀ x : EuclideanSpace ℝ (Fin d),
      Real.sqrt (1 - ε) * ‖x‖ ≤ ‖(S * U).toEuclideanLin x‖ := fun x ↦ by
    rw [hcomp, ← hU_isom x]; exact hS.sqrt_mul_norm_le ⟨x, rfl⟩
  have hhigh : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖(S * U).toEuclideanLin x‖ ≤ Real.sqrt (1 + ε) * ‖x‖ := fun x ↦ by
    rw [hcomp, ← hU_isom x]; exact hS.norm_le_sqrt_mul ⟨x, rfl⟩
  refine ⟨?_, ?_⟩
  · by_cases h1ε : 1 - ε = 0
    · rw [h1ε, Real.sqrt_zero]; exact Matrix.OrderedSVD.singVal_nonneg (S * U) i
    · have hsqrt_pos : 0 < Real.sqrt (1 - ε) :=
        Real.sqrt_pos.mpr (lt_of_le_of_ne (sub_nonneg.mpr hε1) (Ne.symm h1ε))
      have hinv : ∀ x : EuclideanSpace ℝ (Fin d),
          ‖(1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x‖ ≤
            (Real.sqrt (1 - ε))⁻¹ * ‖(S * U).toEuclideanLin x‖ := fun x ↦ by
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
        exact (le_inv_mul_iff₀ hsqrt_pos).mpr (hlow x)
      have hle := LinearMap.singularValues_le_mul_of_norm_apply_le hinv i
      rw [identity_singularValues_eq_one i (by omega), ← Matrix.OrderedSVD.singVal_def] at hle
      simpa only [mul_one] using (le_inv_mul_iff₀ hsqrt_pos).mp hle
  · rw [Matrix.OrderedSVD.singVal_def]
    exact LinearMap.singularValues_le_of_norm_apply_le (Real.sqrt_nonneg _) hhigh i

/-- **Linear singular-value sandwich for `S * U`**: under the hypotheses of
`singVal_mul_orthonormal_mem_Icc_sqrt` with `0 ≤ ε ≤ 1`,
`1 - ε ≤ singVal (S * U) i ≤ 1 + ε` for every `i : Fin (min m d)`. -/
theorem singVal_mul_orthonormal_mem_Icc {m n d : ℕ} {S : Matrix (Fin m) (Fin n) ℝ}
    {U : Matrix (Fin n) (Fin d) ℝ} {ε : ℝ}
    (hU : Uᵀ * U = 1) (hS : IsSubspaceEmbedding S (LinearMap.range U.toEuclideanLin) ε)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hdm : d ≤ m) (i : Fin (min m d)) :
    1 - ε ≤ Matrix.OrderedSVD.singVal (S * U) i ∧
      Matrix.OrderedSVD.singVal (S * U) i ≤ 1 + ε := by
  obtain ⟨hlo, hhi⟩ := singVal_mul_orthonormal_mem_Icc_sqrt hU hS hε1 hdm i
  have h1 : 1 - ε ≤ Real.sqrt (1 - ε) := by
    calc 1 - ε = Real.sqrt (1 - ε) * Real.sqrt (1 - ε) :=
          (Real.mul_self_sqrt (sub_nonneg.mpr hε1)).symm
      _ ≤ Real.sqrt (1 - ε) * 1 :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr (by linarith)) (Real.sqrt_nonneg _)
      _ = Real.sqrt (1 - ε) := mul_one _
  have h2 : Real.sqrt (1 + ε) ≤ 1 + ε :=
    (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by linarith))
  exact ⟨h1.trans hlo, hhi.trans h2⟩

end SingularValuePreservation

/-! ### 4. Approximate matrix multiplication (AMM) -/

section ApproximateMatrixMultiplication

/-- **Inner-product polarization bound**: if `S` is an `ε`-subspace embedding for `V`, then for all
`x, y ∈ V`, `|⟪S x, S y⟫_ℝ - ⟪x, y⟫_ℝ| ≤ ε * ‖x‖ * ‖y‖`. -/
theorem IsSubspaceEmbedding.abs_inner_sub_le {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℝ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {ε : ℝ}
    (hS : IsSubspaceEmbedding S V ε) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ V) (hy : y ∈ V) :
    |⟪S.toEuclideanLin x, S.toEuclideanLin y⟫_ℝ - ⟪x, y⟫_ℝ| ≤ ε * ‖x‖ * ‖y‖ := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  by_cases hy0 : y = 0
  · subst hy0; simp
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  let u : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x
  let v : EuclideanSpace ℝ (Fin n) := ‖y‖⁻¹ • y
  have huV : u ∈ V := V.smul_mem _ hx
  have hvV : v ∈ V := V.smul_mem _ hy
  have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, hx_pos.ne']
  have hv_norm : ‖v‖ = 1 := by simp [v, norm_smul, hy_pos.ne']
  have hpol1 : 4 * ⟪S.toEuclideanLin u, S.toEuclideanLin v⟫_ℝ =
      ‖S.toEuclideanLin (u + v)‖ ^ 2 - ‖S.toEuclideanLin (u - v)‖ ^ 2 := by
    rw [map_add, map_sub, norm_add_sq_real, norm_sub_sq_real]; ring
  have hpol2 : 4 * ⟪u, v⟫_ℝ = ‖u + v‖ ^ 2 - ‖u - v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  have hpara : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 4 := by
    linarith [norm_add_sq_real u v, norm_sub_sq_real u v,
      show ‖u‖ ^ 2 = 1 by rw [hu_norm, one_pow], show ‖v‖ ^ 2 = 1 by rw [hv_norm, one_pow]]
  have h4 : 4 * |⟪S.toEuclideanLin u, S.toEuclideanLin v⟫_ℝ - ⟪u, v⟫_ℝ| ≤ 4 * ε := by
    calc 4 * |⟪S.toEuclideanLin u, S.toEuclideanLin v⟫_ℝ - ⟪u, v⟫_ℝ|
        = |4 * ⟪S.toEuclideanLin u, S.toEuclideanLin v⟫_ℝ - 4 * ⟪u, v⟫_ℝ| := by
          rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      _ = |(‖S.toEuclideanLin (u + v)‖ ^ 2 - ‖u + v‖ ^ 2) -
            (‖S.toEuclideanLin (u - v)‖ ^ 2 - ‖u - v‖ ^ 2)| := by rw [hpol1, hpol2]; ring_nf
      _ ≤ |‖S.toEuclideanLin (u + v)‖ ^ 2 - ‖u + v‖ ^ 2| +
            |‖S.toEuclideanLin (u - v)‖ ^ 2 - ‖u - v‖ ^ 2| := abs_sub _ _
      _ ≤ ε * ‖u + v‖ ^ 2 + ε * ‖u - v‖ ^ 2 := add_le_add
          (hS.abs_norm_sq_sub_le (V.add_mem huV hvV))
          (hS.abs_norm_sq_sub_le (V.sub_mem huV hvV))
      _ = 4 * ε := by rw [← mul_add, hpara]; ring
  have hunit : |⟪S.toEuclideanLin u, S.toEuclideanLin v⟫_ℝ - ⟪u, v⟫_ℝ| ≤ ε := by linarith
  have hscale : ⟪S.toEuclideanLin x, S.toEuclideanLin y⟫_ℝ - ⟪x, y⟫_ℝ =
      (‖x‖ * ‖y‖) * (⟪S.toEuclideanLin u, S.toEuclideanLin v⟫_ℝ - ⟪u, v⟫_ℝ) := by
    conv_lhs => rw [show x = ‖x‖ • u by simp [u, smul_smul, mul_inv_cancel₀ hx_pos.ne'],
      show y = ‖y‖ • v by simp [v, smul_smul, mul_inv_cancel₀ hy_pos.ne']]
    simp only [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
  rw [hscale, abs_mul, abs_of_nonneg (mul_nonneg hx_pos.le hy_pos.le)]
  calc ‖x‖ * ‖y‖ * |⟪S.toEuclideanLin u, S.toEuclideanLin v⟫_ℝ - ⟪u, v⟫_ℝ|
      ≤ ‖x‖ * ‖y‖ * ε := mul_le_mul_of_nonneg_left hunit (mul_nonneg hx_pos.le hy_pos.le)
    _ = ε * ‖x‖ * ‖y‖ := by ring

/-- **Approximate Matrix Multiplication (operator norm of `toEuclideanLin`)**: if `S` is an
`ε`-subspace embedding for `LinearMap.range A.toEuclideanLin ⊔ LinearMap.range B.toEuclideanLin`,
then `‖((S * A)ᵀ * (S * B) - Aᵀ * B).toEuclideanLin.toContinuousLinearMap‖ ≤`
`ε * ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖B.toEuclideanLin.toContinuousLinearMap‖`. -/
theorem amm_opNorm_toEuclideanLin_le {m n p q : ℕ} {S : Matrix (Fin m) (Fin n) ℝ}
    {A : Matrix (Fin n) (Fin p) ℝ} {B : Matrix (Fin n) (Fin q) ℝ} {ε : ℝ}
    (hS : IsSubspaceEmbedding S
      (LinearMap.range A.toEuclideanLin ⊔ LinearMap.range B.toEuclideanLin) ε) :
    ‖((S * A)ᵀ * (S * B) - Aᵀ * B).toEuclideanLin.toContinuousLinearMap‖ ≤
      ε * ‖A.toEuclideanLin.toContinuousLinearMap‖ *
        ‖B.toEuclideanLin.toContinuousLinearMap‖ := by
  let M : Matrix (Fin p) (Fin q) ℝ := (S * A)ᵀ * (S * B) - Aᵀ * B
  have hV_nonneg : 0 ≤ ε * ‖A.toEuclideanLin.toContinuousLinearMap‖ *
      ‖B.toEuclideanLin.toContinuousLinearMap‖ := by
    by_cases hV : LinearMap.range A.toEuclideanLin ⊔ LinearMap.range B.toEuclideanLin = ⊥
    · have hA0 : A.toEuclideanLin = 0 := by
        rw [← LinearMap.range_eq_bot]; exact le_bot_iff.mp (le_sup_left.trans hV.le)
      have hA_clm : A.toEuclideanLin.toContinuousLinearMap = 0 := by
        ext z; simp [DFunLike.congr_fun hA0 z]
      simp [hA_clm]
    · have hε : 0 ≤ ε := hS.eps_nonneg_of_ne_bot hV; positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hV_nonneg fun x ↦ ?_
  change ‖M.toEuclideanLin x‖ ≤ _
  set v : EuclideanSpace ℝ (Fin p) := M.toEuclideanLin x
  by_cases hv : v = 0
  · rw [hv, norm_zero]; exact mul_nonneg hV_nonneg (norm_nonneg x)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hM_eq : M = Aᵀ * (Sᵀ * S - 1) * B := by
    dsimp only [M]; rw [Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have hinner : ⟪v, M.toEuclideanLin x⟫_ℝ =
      ⟪S.toEuclideanLin (A.toEuclideanLin v), S.toEuclideanLin (B.toEuclideanLin x)⟫_ℝ -
        ⟪A.toEuclideanLin v, B.toEuclideanLin x⟫_ℝ := by
    have hMx : M.toEuclideanLin x =
        Aᵀ.toEuclideanLin (Sᵀ.toEuclideanLin (S.toEuclideanLin (B.toEuclideanLin x)) -
          B.toEuclideanLin x) := by
      simp only [hM_eq, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, map_sub,
        Matrix.toLpLin_one, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
    have hAadj : Aᵀ.toEuclideanLin = LinearMap.adjoint A.toEuclideanLin := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (A := A))
    have hSadj : Sᵀ.toEuclideanLin = LinearMap.adjoint S.toEuclideanLin := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (A := S))
    rw [hMx, hAadj, LinearMap.adjoint_inner_right, inner_sub_right, hSadj,
      LinearMap.adjoint_inner_right]
  have hAv : A.toEuclideanLin v ∈
      LinearMap.range A.toEuclideanLin ⊔ LinearMap.range B.toEuclideanLin :=
    Submodule.mem_sup_left ⟨v, rfl⟩
  have hBx : B.toEuclideanLin x ∈
      LinearMap.range A.toEuclideanLin ⊔ LinearMap.range B.toEuclideanLin :=
    Submodule.mem_sup_right ⟨x, rfl⟩
  have hAv_norm : ‖A.toEuclideanLin v‖ ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖v‖ :=
    A.toEuclideanLin.toContinuousLinearMap.le_opNorm v
  have hBx_norm : ‖B.toEuclideanLin x‖ ≤ ‖B.toEuclideanLin.toContinuousLinearMap‖ * ‖x‖ :=
    B.toEuclideanLin.toContinuousLinearMap.le_opNorm x
  have hε : 0 ≤ ε := by
    apply hS.eps_nonneg_of_ne_bot; intro hbot
    have hv_zero : A.toEuclideanLin v = 0 := by
      have : A.toEuclideanLin v ∈ (⊥ : Submodule ℝ _) := hbot ▸ hAv
      rwa [Submodule.mem_bot] at this
    have hvv : ‖v‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]; change ⟪v, M.toEuclideanLin x⟫_ℝ = 0
      rw [hinner, hv_zero, map_zero, inner_zero_left, inner_zero_left, sub_zero]
    exact hv (norm_eq_zero.mp (sq_eq_zero_iff.mp hvv))
  have hsq : ‖v‖ ^ 2 ≤ ε * ‖A.toEuclideanLin.toContinuousLinearMap‖ *
      ‖B.toEuclideanLin.toContinuousLinearMap‖ * ‖x‖ * ‖v‖ := by
    calc ‖v‖ ^ 2 = |⟪v, M.toEuclideanLin x⟫_ℝ| := by rw [real_inner_self_eq_norm_sq, abs_sq]
      _ = |⟪S.toEuclideanLin (A.toEuclideanLin v), S.toEuclideanLin (B.toEuclideanLin x)⟫_ℝ -
            ⟪A.toEuclideanLin v, B.toEuclideanLin x⟫_ℝ| := by rw [hinner]
      _ ≤ ε * ‖A.toEuclideanLin v‖ * ‖B.toEuclideanLin x‖ := hS.abs_inner_sub_le hAv hBx
      _ ≤ ε * (‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖v‖) *
            (‖B.toEuclideanLin.toContinuousLinearMap‖ * ‖x‖) := by gcongr
      _ = ε * ‖A.toEuclideanLin.toContinuousLinearMap‖ *
            ‖B.toEuclideanLin.toContinuousLinearMap‖ * ‖x‖ * ‖v‖ := by ring
  nlinarith

/-- **Approximate Matrix Multiplication (spectral norm)**: if `S` is an `ε`-subspace embedding for
`LinearMap.range A.toEuclideanLin ⊔ LinearMap.range B.toEuclideanLin`, then
`spectralOpNorm ((S * A)ᵀ * (S * B) - Aᵀ * B) ≤ ε * spectralOpNorm A * spectralOpNorm B`. -/
theorem amm_spectralOpNorm_le {m n p q : ℕ} {S : Matrix (Fin m) (Fin n) ℝ}
    {A : Matrix (Fin n) (Fin p) ℝ} {B : Matrix (Fin n) (Fin q) ℝ} {ε : ℝ}
    (hS : IsSubspaceEmbedding S
      (LinearMap.range A.toEuclideanLin ⊔ LinearMap.range B.toEuclideanLin) ε) :
    Matrix.OrderedSVD.spectralOpNorm ((S * A)ᵀ * (S * B) - Aᵀ * B) ≤
      ε * Matrix.OrderedSVD.spectralOpNorm A * Matrix.OrderedSVD.spectralOpNorm B := by
  simp only [Matrix.OrderedSVD.spectralOpNorm_eq_opNorm_toEuclideanLin]
  exact amm_opNorm_toEuclideanLin_le hS

open scoped Matrix.Norms.L2Operator in
/-- **Approximate Matrix Multiplication (`ℓ²`-operator matrix norm)**: under the hypotheses of
`amm_spectralOpNorm_le`, `‖(S * A)ᵀ * (S * B) - Aᵀ * B‖ ≤ ε * ‖A‖ * ‖B‖`. -/
theorem amm_l2OpNorm_le {m n p q : ℕ} {S : Matrix (Fin m) (Fin n) ℝ}
    {A : Matrix (Fin n) (Fin p) ℝ} {B : Matrix (Fin n) (Fin q) ℝ} {ε : ℝ}
    (hS : IsSubspaceEmbedding S
      (LinearMap.range A.toEuclideanLin ⊔ LinearMap.range B.toEuclideanLin) ε) :
    ‖(S * A)ᵀ * (S * B) - Aᵀ * B‖ ≤ ε * ‖A‖ * ‖B‖ := by
  simp only [← Matrix.OrderedSVD.spectralOpNorm_eq_l2OpNorm]
  exact amm_spectralOpNorm_le hS

end ApproximateMatrixMultiplication

/-! ### 5. Sarlós–Woodruff sketched least-squares optimality -/

section SketchedLeastSquares

/-- **Sarlós–Woodruff sketched least-squares square-root relative error bound**: if `0 ≤ ε < 1`,
`S` is an `ε`-subspace embedding for `LinearMap.range A.toEuclideanLin ⊔ Submodule.span ℝ {b}`,
and `xTilde` is a least-squares solution to the sketched problem `(S * A) x ≈ S b`, then for every
`x : EuclideanSpace ℝ (Fin d)`,
`‖A.toEuclideanLin xTilde - b‖ ≤ √((1 + ε) / (1 - ε)) * ‖A.toEuclideanLin x - b‖`. -/
theorem sketchedLeastSquares_sqrt_relError_le {m n d : ℕ}
    {A : Matrix (Fin n) (Fin d) ℝ} {b : EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin m) (Fin n) ℝ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hS : IsSubspaceEmbedding S
      (LinearMap.range A.toEuclideanLin ⊔ Submodule.span ℝ {b}) ε)
    {xTilde : EuclideanSpace ℝ (Fin d)}
    (hxTilde : (S * A).IsLeastSquaresSol (S.toEuclideanLin b) xTilde)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖A.toEuclideanLin xTilde - b‖ ≤
      Real.sqrt ((1 + ε) / (1 - ε)) * ‖A.toEuclideanLin x - b‖ := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have h1εp : 0 < 1 + ε := by linarith
  let V := LinearMap.range A.toEuclideanLin ⊔ Submodule.span ℝ {b}
  have hrTilde_mem : A.toEuclideanLin xTilde - b ∈ V :=
    V.sub_mem (Submodule.mem_sup_left ⟨xTilde, rfl⟩)
      (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton b)))
  have hrx_mem : A.toEuclideanLin x - b ∈ V :=
    V.sub_mem (Submodule.mem_sup_left ⟨x, rfl⟩)
      (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton b)))
  have hcomp_Tilde : S.toEuclideanLin (A.toEuclideanLin xTilde - b) =
      (S * A).toEuclideanLin xTilde - S.toEuclideanLin b := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, map_sub]
  have hcomp_x : S.toEuclideanLin (A.toEuclideanLin x - b) =
      (S * A).toEuclideanLin x - S.toEuclideanLin b := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, map_sub]
  have hopt_sq : ‖(S * A).toEuclideanLin xTilde - S.toEuclideanLin b‖ ^ 2 ≤
      ‖(S * A).toEuclideanLin x - S.toEuclideanLin b‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hxTilde x)
  have hlo := hS.le_norm_sq hrTilde_mem
  have hhi := hS.norm_sq_le hrx_mem
  rw [hcomp_Tilde] at hlo; rw [hcomp_x] at hhi
  have hsq : ‖A.toEuclideanLin xTilde - b‖ ^ 2 ≤
      ((1 + ε) / (1 - ε)) * ‖A.toEuclideanLin x - b‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h1ε, mul_comm _ (1 - ε)]; linarith
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt (div_nonneg h1εp.le h1ε.le)]; exact hsq

/-- **Sarlós–Woodruff sketched least-squares relative error bound**: under the hypotheses of
`sketchedLeastSquares_sqrt_relError_le`,
`‖A.toEuclideanLin xTilde - b‖ ≤ ((1 + ε) / (1 - ε)) * ‖A.toEuclideanLin x - b‖`. -/
theorem sketchedLeastSquares_relError_le {m n d : ℕ}
    {A : Matrix (Fin n) (Fin d) ℝ} {b : EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin m) (Fin n) ℝ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hS : IsSubspaceEmbedding S
      (LinearMap.range A.toEuclideanLin ⊔ Submodule.span ℝ {b}) ε)
    {xTilde : EuclideanSpace ℝ (Fin d)}
    (hxTilde : (S * A).IsLeastSquaresSol (S.toEuclideanLin b) xTilde)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖A.toEuclideanLin xTilde - b‖ ≤ ((1 + ε) / (1 - ε)) * ‖A.toEuclideanLin x - b‖ := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hratio_ge : 1 ≤ (1 + ε) / (1 - ε) := (one_le_div h1ε).mpr (by linarith)
  have hsqrt_le : Real.sqrt ((1 + ε) / (1 - ε)) ≤ (1 + ε) / (1 - ε) := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  exact (sketchedLeastSquares_sqrt_relError_le hε0 hε1 hS hxTilde x).trans
    (mul_le_mul_of_nonneg_right hsqrt_le (norm_nonneg _))

/-- **High-probability sketched least squares for an OSE**: if `μ` is a finite
`(d + 1, ε, δ)`-oblivious subspace embedding with `0 ≤ ε < 1`, then for any
`A : Matrix (Fin n) (Fin d) ℝ` and `b : EuclideanSpace ℝ (Fin n)`, with `μ`-probability at least
`1 - δ` every sketched least-squares solution `xTilde` satisfies the relative error guarantee
against every `x`. -/
theorem obliviousSketch_leastSquares_prob {m n d : ℕ}
    {μ : Measure (Matrix (Fin m) (Fin n) ℝ)} [IsFiniteMeasure μ] {ε δ : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hμ : IsObliviousSubspaceEmbedding μ (d + 1) ε δ)
    (A : Matrix (Fin n) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    1 - δ ≤ μ.real {S : Matrix (Fin m) (Fin n) ℝ |
      ∀ xTilde : EuclideanSpace ℝ (Fin d),
        (S * A).IsLeastSquaresSol (S.toEuclideanLin b) xTilde →
          ∀ x : EuclideanSpace ℝ (Fin d),
            ‖A.toEuclideanLin xTilde - b‖ ≤
              Real.sqrt ((1 + ε) / (1 - ε)) * ‖A.toEuclideanLin x - b‖} := by
  let V := LinearMap.range A.toEuclideanLin ⊔ Submodule.span ℝ {b}
  have hV_dim : Module.finrank ℝ V ≤ d + 1 := by
    change Module.finrank ℝ ↥(LinearMap.range A.toEuclideanLin ⊔ Submodule.span ℝ {b}) ≤ d + 1
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range A.toEuclideanLin) (Submodule.span ℝ {b})
    have h2 : Module.finrank ℝ (LinearMap.range A.toEuclideanLin) ≤ d := by
      simpa using LinearMap.finrank_range_le A.toEuclideanLin
    have h3 : Module.finrank ℝ (Submodule.span ℝ {b}) ≤ 1 :=
      (finrank_span_le_card ({b} : Set (EuclideanSpace ℝ (Fin n)))).trans (by simp)
    omega
  have hsub : {S : Matrix (Fin m) (Fin n) ℝ | IsSubspaceEmbedding S V ε} ⊆
      {S : Matrix (Fin m) (Fin n) ℝ |
        ∀ xTilde : EuclideanSpace ℝ (Fin d),
          (S * A).IsLeastSquaresSol (S.toEuclideanLin b) xTilde →
            ∀ x : EuclideanSpace ℝ (Fin d),
              ‖A.toEuclideanLin xTilde - b‖ ≤
                Real.sqrt ((1 + ε) / (1 - ε)) * ‖A.toEuclideanLin x - b‖} :=
    fun _ hS xTilde hxTilde x ↦ sketchedLeastSquares_sqrt_relError_le hε0 hε1 hS hxTilde x
  exact (hμ V hV_dim).trans (measureReal_mono hsub (measure_ne_top μ _))

end SketchedLeastSquares

/-! ### 6. Blendenpik / LSRN preconditioned condition number -/

section Preconditioning

/-- **Blendenpik / LSRN preconditioned quadratic conditioning**: if `S` is an `ε`-subspace
embedding (`0 ≤ ε < 1`) for `LinearMap.range A.toEuclideanLin` and `S * A = Q * R` with
orthonormal `Q` (`Qᵀ * Q = 1`) and invertible `R : Matrix (Fin d) (Fin d) ℝ` (`R.det ≠ 0`), then
for every `y : EuclideanSpace ℝ (Fin d)`,
`(1 / (1 + ε)) * ‖y‖ ^ 2 ≤ ‖(A * R⁻¹).toEuclideanLin y‖ ^ 2 ≤ (1 / (1 - ε)) * ‖y‖ ^ 2`. -/
theorem preconditioned_norm_sq_bounds {m n d : ℕ}
    {A : Matrix (Fin n) (Fin d) ℝ} {S : Matrix (Fin m) (Fin n) ℝ}
    {Q : Matrix (Fin m) (Fin d) ℝ} {R : Matrix (Fin d) (Fin d) ℝ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hS : IsSubspaceEmbedding S (LinearMap.range A.toEuclideanLin) ε)
    (hQR : S * A = Q * R) (hQ : Qᵀ * Q = 1) (hR : R.det ≠ 0)
    (y : EuclideanSpace ℝ (Fin d)) :
    (1 / (1 + ε)) * ‖y‖ ^ 2 ≤ ‖(A * R⁻¹).toEuclideanLin y‖ ^ 2 ∧
      ‖(A * R⁻¹).toEuclideanLin y‖ ^ 2 ≤ (1 / (1 - ε)) * ‖y‖ ^ 2 := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have h1εp : 0 < 1 + ε := by linarith
  have hRR : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R (isUnit_iff_ne_zero.mpr hR)
  let x : EuclideanSpace ℝ (Fin d) := R⁻¹.toEuclideanLin y
  have hx_eq : (A * R⁻¹).toEuclideanLin y = A.toEuclideanLin x := by
    simp [x, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  have hQ_isom : ‖Q.toEuclideanLin y‖ ^ 2 = ‖y‖ ^ 2 := by
    have hinner := Q.inner_toEuclideanLin_toEuclideanLin 1 y
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
      Matrix.conjTranspose_eq_transpose_of_trivial, hQ, real_inner_self_eq_norm_sq] at hinner
    exact hinner
  have hSAx : S.toEuclideanLin (A.toEuclideanLin x) = Q.toEuclideanLin y := by
    calc S.toEuclideanLin (A.toEuclideanLin x)
        = (S * A).toEuclideanLin x := by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
      _ = (Q * R).toEuclideanLin (R⁻¹.toEuclideanLin y) := by rw [hQR]
      _ = ((Q * R) * R⁻¹).toEuclideanLin y := by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
      _ = Q.toEuclideanLin y := by rw [Matrix.mul_assoc, hRR, Matrix.mul_one]
  have hAx_mem : A.toEuclideanLin x ∈ LinearMap.range A.toEuclideanLin := ⟨x, rfl⟩
  have hlo := hS.le_norm_sq hAx_mem; have hhi := hS.norm_sq_le hAx_mem
  rw [hSAx, hQ_isom, ← hx_eq] at hlo hhi
  refine ⟨?_, ?_⟩
  · rw [one_div, inv_mul_eq_div, div_le_iff₀ h1εp, mul_comm]; exact hhi
  · rw [one_div, inv_mul_eq_div, le_div_iff₀ h1ε, mul_comm]; exact hlo

/-- **Blendenpik / LSRN singular-value bounds for `A * R⁻¹`**: under the hypotheses of
`preconditioned_norm_sq_bounds`, every singular value of `A * R⁻¹` satisfies
`1 / √(1 + ε) ≤ singVal (A * R⁻¹) k ≤ 1 / √(1 - ε)`. -/
theorem preconditioned_singVal_bounds {m n d : ℕ}
    {A : Matrix (Fin n) (Fin d) ℝ} {S : Matrix (Fin m) (Fin n) ℝ}
    {Q : Matrix (Fin m) (Fin d) ℝ} {R : Matrix (Fin d) (Fin d) ℝ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hS : IsSubspaceEmbedding S (LinearMap.range A.toEuclideanLin) ε)
    (hQR : S * A = Q * R) (hQ : Qᵀ * Q = 1) (hR : R.det ≠ 0)
    (k : Fin (min n d)) :
    1 / Real.sqrt (1 + ε) ≤ Matrix.OrderedSVD.singVal (A * R⁻¹) k ∧
      Matrix.OrderedSVD.singVal (A * R⁻¹) k ≤ 1 / Real.sqrt (1 - ε) := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have h1εp : 0 < 1 + ε := by linarith
  have hbounds := fun y ↦ preconditioned_norm_sq_bounds hε0 hε1 hS hQR hQ hR y
  have hlow : ∀ y : EuclideanSpace ℝ (Fin d),
      (1 / Real.sqrt (1 + ε)) * ‖y‖ ≤ ‖(A * R⁻¹).toEuclideanLin y‖ := fun y ↦ by
    refine (sq_le_sq₀ (mul_nonneg (by positivity) (norm_nonneg _)) (norm_nonneg _)).mp ?_
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt h1εp.le]; exact (hbounds y).1
  have hhigh : ∀ y : EuclideanSpace ℝ (Fin d),
      ‖(A * R⁻¹).toEuclideanLin y‖ ≤ (1 / Real.sqrt (1 - ε)) * ‖y‖ := fun y ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))).mp ?_
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt h1ε.le]; exact (hbounds y).2
  refine ⟨?_, ?_⟩
  · have hinv : ∀ y : EuclideanSpace ℝ (Fin d),
        ‖(1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin y‖ ≤
          Real.sqrt (1 + ε) * ‖(A * R⁻¹).toEuclideanLin y‖ := fun y ↦ by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
      have hy := hlow y
      rw [one_div, inv_mul_eq_div, div_le_iff₀ (Real.sqrt_pos.mpr h1εp), mul_comm] at hy
      exact hy
    have hle := LinearMap.singularValues_le_mul_of_norm_apply_le hinv k
    rw [identity_singularValues_eq_one k (by omega), ← Matrix.OrderedSVD.singVal_def] at hle
    exact (div_le_iff₀ (Real.sqrt_pos.mpr h1εp)).mpr (by linarith)
  · rw [Matrix.OrderedSVD.singVal_def]
    exact LinearMap.singularValues_le_of_norm_apply_le (by positivity) hhigh k

/-- **Blendenpik / LSRN condition number bound (square-root form)**: if `1 ≤ d ≤ n`, `0 ≤ ε < 1`,
`S` is an `ε`-subspace embedding for `LinearMap.range A.toEuclideanLin`, and `S * A = Q * R` with
`Qᵀ * Q = 1` and `R.det ≠ 0`, then
`singVal (A * R⁻¹) ⟨0, _⟩ / singVal (A * R⁻¹) ⟨d - 1, _⟩ ≤ √((1 + ε) / (1 - ε))`. -/
theorem preconditioned_condNumber_sqrt_le {m n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    {A : Matrix (Fin n) (Fin d) ℝ} {S : Matrix (Fin m) (Fin n) ℝ}
    {Q : Matrix (Fin m) (Fin d) ℝ} {R : Matrix (Fin d) (Fin d) ℝ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hS : IsSubspaceEmbedding S (LinearMap.range A.toEuclideanLin) ε)
    (hQR : S * A = Q * R) (hQ : Qᵀ * Q = 1) (hR : R.det ≠ 0) :
    Matrix.OrderedSVD.singVal (A * R⁻¹) ⟨0, by omega⟩ /
        Matrix.OrderedSVD.singVal (A * R⁻¹) ⟨d - 1, by omega⟩ ≤
      Real.sqrt ((1 + ε) / (1 - ε)) := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have h1εp : 0 < 1 + ε := by linarith
  obtain ⟨_, htop⟩ := preconditioned_singVal_bounds hε0 hε1 hS hQR hQ hR ⟨0, by omega⟩
  obtain ⟨hbot, _⟩ := preconditioned_singVal_bounds hε0 hε1 hS hQR hQ hR ⟨d - 1, by omega⟩
  have hdiv : Matrix.OrderedSVD.singVal (A * R⁻¹) ⟨0, by omega⟩ /
      Matrix.OrderedSVD.singVal (A * R⁻¹) ⟨d - 1, by omega⟩ ≤
      (1 / Real.sqrt (1 - ε)) / (1 / Real.sqrt (1 + ε)) :=
    div_le_div₀ (by positivity) htop (by positivity) hbot
  exact hdiv.trans_eq (by rw [Real.sqrt_div h1εp.le]; field_simp)

/-- **Blendenpik / LSRN condition number bound**: under the hypotheses of
`preconditioned_condNumber_sqrt_le`,
`singVal (A * R⁻¹) ⟨0, _⟩ / singVal (A * R⁻¹) ⟨d - 1, _⟩ ≤ (1 + ε) / (1 - ε)`. -/
theorem preconditioned_condNumber_le {m n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    {A : Matrix (Fin n) (Fin d) ℝ} {S : Matrix (Fin m) (Fin n) ℝ}
    {Q : Matrix (Fin m) (Fin d) ℝ} {R : Matrix (Fin d) (Fin d) ℝ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hS : IsSubspaceEmbedding S (LinearMap.range A.toEuclideanLin) ε)
    (hQR : S * A = Q * R) (hQ : Qᵀ * Q = 1) (hR : R.det ≠ 0) :
    Matrix.OrderedSVD.singVal (A * R⁻¹) ⟨0, by omega⟩ /
        Matrix.OrderedSVD.singVal (A * R⁻¹) ⟨d - 1, by omega⟩ ≤
      (1 + ε) / (1 - ε) := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hratio_ge : 1 ≤ (1 + ε) / (1 - ε) := (one_le_div h1ε).mpr (by linarith)
  have hsqrt_le : Real.sqrt ((1 + ε) / (1 - ε)) ≤ (1 + ε) / (1 - ε) := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  exact (preconditioned_condNumber_sqrt_le hd hdn hε0 hε1 hS hQR hQ hR).trans hsqrt_le

end Preconditioning

/-! ### 7. Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma toEuclideanLin_ofLp_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (M.toEuclideanLin x).ofLp i = ∑ j : Fin n, M i j * x.ofLp j := rfl

private lemma norm_sq_fin2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma norm_sq_fin3 (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 + v.ofLp 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, add_assoc]

private lemma log_lt_of_pow_lt {a : ℝ} {k p : ℕ} (ha : 0 < a) (hk : k ≠ 0) (hp : (0 : ℝ) < p)
    (hpow : a ^ p < (2.7182818283 : ℝ) ^ k) : Real.log a < (k : ℝ) / p := by
  have hexp : a ^ p < Real.exp k := by
    have h := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) hk
    rw [← Real.exp_nat_mul, mul_one] at h; exact hpow.trans h
  have hr := Real.rpow_lt_rpow (by positivity) hexp (inv_pos.mpr hp)
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le, mul_inv_cancel₀ hp.ne', Real.rpow_one,
    ← Real.exp_mul, ← div_eq_mul_inv] at hr
  exact (Real.log_lt_iff_lt_exp ha).mpr hr

/-- Positive non-vacuity witness for `IsSubspaceEmbedding`: the `2 × 3` sketching matrix
`![![1, 0, 0], ![0, 3 / 4, 0]]` is a `(1 / 2)`-subspace embedding of the two-dimensional
coordinate plane in `ℝ³`, with `0 < 1 / 2 < 1` and `m < n`. -/
theorem exists_positive_isSubspaceEmbedding_witness :
    ∃ (m n : ℕ) (S : Matrix (Fin m) (Fin n) ℝ)
      (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (ε : ℝ),
      m < n ∧ Module.finrank ℝ V = m ∧ 0 < ε ∧ ε < 1 ∧ IsSubspaceEmbedding S V ε := by
  let S : Matrix (Fin 2) (Fin 3) ℝ := ![![1, 0, 0], ![0, 3 / 4, 0]]
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ
    (Set.range ![EuclideanSpace.single (0 : Fin 3) (1 : ℝ), EuclideanSpace.single 1 1])
  have hli : LinearIndependent ℝ
      ![EuclideanSpace.single (0 : Fin 3) (1 : ℝ), EuclideanSpace.single 1 1] := by
    rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
    · simpa [Fin.sum_univ_two, EuclideanSpace.single] using
        congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) hc
    · simpa [Fin.sum_univ_two, EuclideanSpace.single] using
        congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 1) hc
  refine ⟨2, 3, S, V, 1 / 2, by norm_num, by rw [finrank_span_eq_card hli, Fintype.card_fin],
    by norm_num, by norm_num, fun x hx ↦ ?_⟩
  have hx2 : x.ofLp 2 = 0 := by
    induction hx using Submodule.span_induction with
    | mem z hz => rcases hz with ⟨i, rfl⟩; fin_cases i <;> simp [EuclideanSpace.single]
    | zero => simp | add _ _ _ _ hu hv => simp [hu, hv] | smul _ _ _ hu => simp [hu]
  have hS0 : (S.toEuclideanLin x).ofLp 0 = x.ofLp 0 := by
    rw [toEuclideanLin_ofLp_apply, Fin.sum_univ_three]; simp [S]
  have hS1 : (S.toEuclideanLin x).ofLp 1 = 3 / 4 * x.ofLp 1 := by
    rw [toEuclideanLin_ofLp_apply, Fin.sum_univ_three]; simp [S]
  rw [norm_sq_fin3, norm_sq_fin2, hx2, zero_pow two_ne_zero, add_zero, hS0, hS1]
  constructor <;> nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]

/-- Negative non-vacuity witness for `IsSubspaceEmbedding`: the nonzero rank-1 matrix
`![![1, 0], ![0, 0]]` fails to be an `ε`-subspace embedding of `⊤` for every `ε < 1`. -/
theorem exists_negative_isSubspaceEmbedding_witness :
    ∃ (S : Matrix (Fin 2) (Fin 2) ℝ), S ≠ 0 ∧ ∀ ε < 1, ¬ IsSubspaceEmbedding S ⊤ ε := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![0, 0]]
  refine ⟨S, fun h ↦ by simpa [S] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h,
    fun ε hε hS ↦ ?_⟩
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hx0 : S.toEuclideanLin x = 0 := by
    ext i; rw [toEuclideanLin_ofLp_apply, Fin.sum_univ_two]
    fin_cases i <;> simp [S, x, EuclideanSpace.single]
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1)
    (hS.eq_zero_of_apply_eq_zero hε Submodule.mem_top hx0)
  simp [x, EuclideanSpace.single] at h1

/-- Positive non-vacuity witness for `IsObliviousSubspaceEmbedding`: a genuine dimension-reducing
scaled Gaussian matrix measure (`d = 1 < m = 700 < n = 1000`) is a `(1, 1 / 2, 1 / 2)`-OSE. -/
theorem exists_positive_obliviousSubspaceEmbedding_witness :
    ∃ (m n d : ℕ) (ε δ : ℝ),
      1 ≤ d ∧ d < m ∧ m < n ∧ 0 < ε ∧ ε < 1 ∧ 0 < δ ∧ δ < 1 ∧
        IsObliviousSubspaceEmbedding
          (TauCeti.Probability.scaledGaussianMatrix m n (Real.sqrt (m : ℝ))⁻¹) d ε δ := by
  refine ⟨700, 1000, 1, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num,
    gaussianJL_subspaceEmbedding_prob (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_⟩
  have hlog9 : Real.log 9 < (11 : ℝ) / 5 :=
    log_lt_of_pow_lt (by norm_num) (by decide) (by norm_num) (by norm_num)
  have hlog4 : Real.log (2 / (1 / 2 : ℝ)) < (7 : ℝ) / 5 := by
    rw [show (2 / (1 / 2 : ℝ)) = 4 by norm_num]
    exact log_lt_of_pow_lt (by norm_num) (by decide) (by norm_num) (by norm_num)
  norm_num; linarith

/-- Negative non-vacuity witness for `IsObliviousSubspaceEmbedding`: the Dirac measure at the zero
matrix fails to be an oblivious subspace embedding for `d = 1`, `ε = 1 / 2`, `δ = 1 / 2`. -/
theorem exists_negative_obliviousSubspaceEmbedding_witness :
    ∃ (m n d : ℕ) (μ : Measure (Matrix (Fin m) (Fin n) ℝ)) (ε δ : ℝ),
      IsProbabilityMeasure μ ∧ 1 ≤ d ∧ 0 < ε ∧ ε < 1 ∧ 0 < δ ∧ δ < 1 ∧
        ¬ IsObliviousSubspaceEmbedding μ d ε δ := by
  let μ : Measure (Matrix (Fin 2) (Fin 2) ℝ) := Measure.dirac 0
  refine ⟨2, 2, 1, μ, 1 / 2, 1 / 2, inferInstance, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, fun hμ ↦ ?_⟩
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {EuclideanSpace.single 0 1}
  have hv0 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ≠ 0 := fun h ↦ by
    simpa [EuclideanSpace.single] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
  have hprob := hμ V (finrank_span_singleton hv0).le
  have hnot : (0 : Matrix (Fin 2) (Fin 2) ℝ) ∉
      {S : Matrix (Fin 2) (Fin 2) ℝ | IsSubspaceEmbedding S V (1 / 2)} := fun hS ↦ by
    have hx := hS (EuclideanSpace.single 0 1) (Submodule.subset_span (Set.mem_singleton _))
    simp [Matrix.toEuclideanLin, EuclideanSpace.single] at hx; linarith
  rw [Measure.real_def, Measure.dirac_apply' (0 : Matrix (Fin 2) (Fin 2) ℝ)
      (measurableSet_setOf_isSubspaceEmbedding (m := 2) V (1 / 2)),
    Set.indicator_of_notMem hnot, ENNReal.toReal_zero] at hprob
  norm_num at hprob

/-- Positive non-vacuity witness for `sketchedLeastSquares_relError_le`: nontrivial `2 × 3`
sketch of a `3 × 1` least-squares system where `xTilde ≠ xOpt` and both the hypotheses and
relative error bound hold. -/
theorem exists_positive_sketchedLeastSquares_witness :
    ∃ (m n d : ℕ) (A : Matrix (Fin n) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin n))
      (S : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) (xTilde x : EuclideanSpace ℝ (Fin d)),
      m < n ∧ 0 < ε ∧ ε < 1 ∧
        IsSubspaceEmbedding S (LinearMap.range A.toEuclideanLin ⊔ Submodule.span ℝ {b}) ε ∧
        (S * A).IsLeastSquaresSol (S.toEuclideanLin b) xTilde ∧
        xTilde ≠ x ∧
        ‖A.toEuclideanLin xTilde - b‖ ≤ ((1 + ε) / (1 - ε)) * ‖A.toEuclideanLin x - b‖ := by
  let A : Matrix (Fin 3) (Fin 1) ℝ := ![![1], ![0], ![0]]
  let b : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let S : Matrix (Fin 2) (Fin 3) ℝ := ![![1, 1 / 2, 0], ![0, 1, 0]]
  let xTilde : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
  let x : EuclideanSpace ℝ (Fin 1) := 0
  have hS : IsSubspaceEmbedding S
      (LinearMap.range A.toEuclideanLin ⊔ Submodule.span ℝ {b}) (3 / 4) := by
    intro y hy; rw [Submodule.mem_sup] at hy
    obtain ⟨_, ⟨z, rfl⟩, _, hv, rfl⟩ := hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    have hy_vec : A.toEuclideanLin z + c • b = WithLp.toLp 2 ![z.ofLp 0, c, 0] := by
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toEuclideanLin_ofLp_apply,
        Fin.sum_univ_one]
      fin_cases i <;> simp [A, b, EuclideanSpace.single]
    have hSy : S.toEuclideanLin (A.toEuclideanLin z + c • b) =
        WithLp.toLp 2 ![z.ofLp 0 + 1 / 2 * c, c] := by
      ext i; rw [hy_vec, toEuclideanLin_ofLp_apply, Fin.sum_univ_three]
      fin_cases i <;> simp [S]
    have hnorm3 : ‖WithLp.toLp 2 ![z.ofLp 0, c, 0]‖ ^ 2 = z.ofLp 0 ^ 2 + c ^ 2 := by
      rw [norm_sq_fin3]; simp
    have hnorm2 : ‖WithLp.toLp 2 ![z.ofLp 0 + 1 / 2 * c, c]‖ ^ 2 =
        (z.ofLp 0 + 1 / 2 * c) ^ 2 + c ^ 2 := by rw [norm_sq_fin2]; simp
    rw [hSy, hy_vec, hnorm3, hnorm2]
    constructor <;> nlinarith [sq_nonneg (3 * z.ofLp 0 + 2 * c), sq_nonneg (3 * z.ofLp 0 - 2 * c),
      sq_nonneg c]
  have hxTilde : (S * A).IsLeastSquaresSol (S.toEuclideanLin b) xTilde := by
    intro y
    have hSA : S * A = ![![1], ![0]] := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp [S, A]
    have hSb : S.toEuclideanLin b = WithLp.toLp 2 ![1 / 2, 1] := by
      ext i; rw [toEuclideanLin_ofLp_apply, Fin.sum_univ_three]
      fin_cases i <;> simp [S, b, EuclideanSpace.single]
    have hres_T : (S * A).toEuclideanLin xTilde - S.toEuclideanLin b = WithLp.toLp 2 ![0, -1] := by
      ext i; rw [PiLp.sub_apply, toEuclideanLin_ofLp_apply, hSA, hSb, Fin.sum_univ_one]
      fin_cases i <;> simp [xTilde]
    have hres_y : (S * A).toEuclideanLin y - S.toEuclideanLin b =
        WithLp.toLp 2 ![y.ofLp 0 - 1 / 2, -1] := by
      ext i; rw [PiLp.sub_apply, toEuclideanLin_ofLp_apply, hSA, hSb, Fin.sum_univ_one]
      fin_cases i <;> simp
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_fin2, norm_sq_fin2, hres_T, hres_y]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (y.ofLp 0 - 1 / 2)]
  have hne : xTilde ≠ x := fun h ↦ by
    simpa [xTilde, x] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h
  refine ⟨2, 3, 1, A, b, S, 3 / 4, xTilde, x, by norm_num, by norm_num, by norm_num,
    hS, hxTilde, hne, sketchedLeastSquares_relError_le (by norm_num) (by norm_num) hS hxTilde x⟩

/-- Negative sharpness witness for `sketchedLeastSquares_relError_le`: when `S` embeds
`range A` (`ε = 0`) but distorts `b` outside `range A`, the sketched least-squares solution
violates the `ε = 0` relative error bound. -/
theorem exists_negative_sketchedLeastSquares_witness :
    ∃ (A : Matrix (Fin 2) (Fin 1) ℝ) (b : EuclideanSpace ℝ (Fin 2))
      (S : Matrix (Fin 1) (Fin 2) ℝ) (xTilde x : EuclideanSpace ℝ (Fin 1)),
      IsSubspaceEmbedding S (LinearMap.range A.toEuclideanLin) 0 ∧
        (S * A).IsLeastSquaresSol (S.toEuclideanLin b) xTilde ∧
        ¬ ‖A.toEuclideanLin xTilde - b‖ ≤ ((1 + 0) / (1 - 0)) * ‖A.toEuclideanLin x - b‖ := by
  let A : Matrix (Fin 2) (Fin 1) ℝ := ![![1], ![0]]
  let b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let S : Matrix (Fin 1) (Fin 2) ℝ := ![![1, 10]]
  let xTilde : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![10]
  let x : EuclideanSpace ℝ (Fin 1) := 0
  have hSA : S * A = ![![1]] := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i; fin_cases j; simp [S, A]
  have hSA_range : IsSubspaceEmbedding S (LinearMap.range A.toEuclideanLin) 0 := by
    rintro _ ⟨z, rfl⟩
    have hAz : A.toEuclideanLin z = WithLp.toLp 2 ![z.ofLp 0, 0] := by
      ext i; rw [toEuclideanLin_ofLp_apply, Fin.sum_univ_one]; fin_cases i <;> simp [A]
    have hSAz0 : (S.toEuclideanLin (A.toEuclideanLin z)).ofLp 0 = z.ofLp 0 := by
      rw [hAz, toEuclideanLin_ofLp_apply, Fin.sum_univ_two]; simp [S]
    rw [norm_sq_fin2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, hSAz0, hAz]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs,
      zero_pow two_ne_zero, add_zero, sub_zero, one_mul, le_refl, and_self]
  have hxTilde : (S * A).IsLeastSquaresSol (S.toEuclideanLin b) xTilde := by
    apply Matrix.isLeastSquaresSol_of_toEuclideanLin_eq
    ext i; fin_cases i
    rw [toEuclideanLin_ofLp_apply, toEuclideanLin_ofLp_apply, hSA, Fin.sum_univ_one,
      Fin.sum_univ_two]
    simp [S, b, xTilde, EuclideanSpace.single]
  refine ⟨A, b, S, xTilde, x, hSA_range, hxTilde, fun hle ↦ ?_⟩
  have h1 : ‖A.toEuclideanLin xTilde - b‖ ^ 2 = 101 := by
    rw [norm_sq_fin2]; simp only [PiLp.sub_apply, toEuclideanLin_ofLp_apply, Fin.sum_univ_one]
    simp [A, b, xTilde, EuclideanSpace.single]; norm_num
  have h2 : ‖A.toEuclideanLin x - b‖ ^ 2 = 1 := by
    rw [norm_sq_fin2]; simp only [PiLp.sub_apply, toEuclideanLin_ofLp_apply, Fin.sum_univ_one]
    simp [A, b, x, EuclideanSpace.single]
  norm_num at hle
  have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle; linarith

/-- Positive non-vacuity witness for Blendenpik preconditioning: a rectangular `3 × 2` system
`A = diag(10, 1)` preconditioned by `R` from `S * A = Q * R` with `S = diag(1, 1/2)` (`ε = 3/4`)
achieves preconditioned condition number at most `√7 < 10`. -/
theorem exists_positive_preconditioned_witness :
    ∃ (m n d : ℕ) (A : Matrix (Fin n) (Fin d) ℝ) (S : Matrix (Fin m) (Fin n) ℝ)
      (Q : Matrix (Fin m) (Fin d) ℝ) (R : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ),
      1 ≤ d ∧ m < n ∧ 0 < ε ∧ ε < 1 ∧
        IsSubspaceEmbedding S (LinearMap.range A.toEuclideanLin) ε ∧
        S * A = Q * R ∧ Qᵀ * Q = 1 ∧ R.det ≠ 0 ∧
        ∀ (h0 : 0 < min n d) (hlast : d - 1 < min n d),
          Matrix.OrderedSVD.singVal (A * R⁻¹) ⟨0, h0⟩ /
              Matrix.OrderedSVD.singVal (A * R⁻¹) ⟨d - 1, hlast⟩ ≤
            Real.sqrt ((1 + ε) / (1 - ε)) := by
  let A : Matrix (Fin 3) (Fin 2) ℝ := ![![10, 0], ![0, 1], ![0, 0]]
  let S : Matrix (Fin 2) (Fin 3) ℝ := ![![1, 0, 0], ![0, 1 / 2, 0]]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
  let R : Matrix (Fin 2) (Fin 2) ℝ := ![![10, 0], ![0, 1 / 2]]
  have hS : IsSubspaceEmbedding S (LinearMap.range A.toEuclideanLin) (3 / 4) := by
    rintro _ ⟨z, rfl⟩
    have hAz : A.toEuclideanLin z = WithLp.toLp 2 ![10 * z.ofLp 0, z.ofLp 1, 0] := by
      ext i; rw [toEuclideanLin_ofLp_apply, Fin.sum_univ_two]; fin_cases i <;> simp [A]
    have hSAz : S.toEuclideanLin (A.toEuclideanLin z) =
        WithLp.toLp 2 ![10 * z.ofLp 0, 1 / 2 * z.ofLp 1] := by
      ext i; rw [hAz, toEuclideanLin_ofLp_apply, Fin.sum_univ_three]; fin_cases i <;> simp [S]
    have hnorm3 : ‖WithLp.toLp 2 ![10 * z.ofLp 0, z.ofLp 1, 0]‖ ^ 2 =
        (10 * z.ofLp 0) ^ 2 + z.ofLp 1 ^ 2 := by rw [norm_sq_fin3]; simp
    have hnorm2 : ‖WithLp.toLp 2 ![10 * z.ofLp 0, 1 / 2 * z.ofLp 1]‖ ^ 2 =
        (10 * z.ofLp 0) ^ 2 + (1 / 2 * z.ofLp 1) ^ 2 := by rw [norm_sq_fin2]; simp
    rw [hSAz, hAz, hnorm3, hnorm2]
    constructor <;> nlinarith [sq_nonneg (10 * z.ofLp 0), sq_nonneg (z.ofLp 1)]
  have hQR : S * A = Q * R := by
    ext i j; rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [S, A, Q, R]
  have hQ : Qᵀ * Q = 1 := by simp [Q]
  have hR : R.det ≠ 0 := by rw [Matrix.det_fin_two]; simp [R]
  refine ⟨2, 3, 2, A, S, Q, R, 3 / 4, by norm_num, by norm_num, by norm_num, by norm_num,
    hS, hQR, hQ, hR, fun h0 hlast ↦ by
      simpa using preconditioned_condNumber_sqrt_le (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hS hQR hQ hR⟩

/-- Negative sharpness witness for Blendenpik preconditioning: when `S * A = Q * R` with
`Qᵀ * Q = 1` and `R.det ≠ 0` but `S` fails to be a `(1 / 2)`-subspace embedding
(`S = diag(1/10, 1)`), the preconditioned condition number is `10 > √3`. -/
theorem exists_negative_preconditioned_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (S Q R : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ),
      0 < ε ∧ ε < 1 ∧ S * A = Q * R ∧ Qᵀ * Q = 1 ∧ R.det ≠ 0 ∧
        ¬ IsSubspaceEmbedding S (LinearMap.range A.toEuclideanLin) ε ∧
        ¬ Matrix.OrderedSVD.singVal (A * R⁻¹) ⟨0, by decide⟩ /
            Matrix.OrderedSVD.singVal (A * R⁻¹) ⟨1, by decide⟩ ≤
          Real.sqrt ((1 + ε) / (1 - ε)) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 10, 1]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
  let R : Matrix (Fin 2) (Fin 2) ℝ := S
  have hQR : S * A = Q * R := by simp [A, Q, R]
  have hQ : Qᵀ * Q = 1 := by simp [Q]
  have hR : R.det ≠ 0 := by simp [R, S, Matrix.det_diagonal]
  have hnot_S : ¬ IsSubspaceEmbedding S (LinearMap.range A.toEuclideanLin) (1 / 2) := fun hS ↦ by
    have hx := hS (EuclideanSpace.single 0 1) ⟨EuclideanSpace.single 0 1, by
      simp [A, Matrix.toEuclideanLin, Matrix.toLpLin_one]⟩
    have hnorm1 : ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ ^ 2 = 1 := by
      simp [EuclideanSpace.single]
    have hnormS : ‖S.toEuclideanLin (EuclideanSpace.single 0 1)‖ ^ 2 = 1 / 100 := by
      rw [norm_sq_fin2, toEuclideanLin_ofLp_apply, toEuclideanLin_ofLp_apply,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp [S, EuclideanSpace.single]; norm_num
    rw [hnorm1, hnormS] at hx; linarith
  have hAR : A * R⁻¹ = Matrix.OrderedSVD.rectDiag 2 2 ![10, 1] := by
    have hinv : R⁻¹ = Matrix.diagonal ![10, 1] := Matrix.inv_eq_right_inv <| by
      rw [show R = Matrix.diagonal ![1 / 10, 1] from rfl, Matrix.diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [show A = 1 from rfl, Matrix.one_mul, hinv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.OrderedSVD.rectDiag_apply]
  have hsv : ∀ k : Fin 2, Matrix.OrderedSVD.singVal (A * R⁻¹) k = ![10, 1] k := fun k ↦ by
    rw [hAR]
    exact Matrix.OrderedSVD.singVal_rectDiag (𝕜 := ℝ) 2 2 ![10, 1]
      (fun i ↦ by fin_cases i <;> norm_num)
      (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all) k
  refine ⟨A, S, Q, R, 1 / 2, by norm_num, by norm_num, hQR, hQ, hR, hnot_S, fun hle ↦ ?_⟩
  rw [hsv ⟨0, by decide⟩, hsv ⟨1, by decide⟩] at hle; norm_num at hle
  have hsq := (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mpr hle
  rw [Real.sq_sqrt (by norm_num)] at hsq; linarith

end Witnesses

end NumericalAnalysis.RandomizedNLA

end
