module

public import PaperLib.Optimization.MatrixCompletion.Basic
public import Mathlib.Probability.Independence.Basic

import PaperLib.Optimization.Conic.MatrixCompletion.GolfingScheme
import PaperLib.Probability.Concentration.JohnsonLindenstrauss
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# Candès–Recht Probabilistic Exact Matrix Completion Theorem and Corollaries

Proves the foundational probabilistic nuclear-norm matrix completion theorem on the uniform
fixed-size sampling measure (`Matrix.uniformSampleMeasure`) developed in
`PaperLib.Optimization.MatrixCompletion.Basic` unconditionally under standard Lean axioms via
Gross's golfing scheme (`PaperLib.Optimization.Conic.MatrixCompletion.GolfingScheme`), proves
high-probability subspace and joint coherence of the Stiefel Haar Random Orthogonal Model
(`Matrix.stiefelHaarProb_prod_hasCoherence`), and derives the Random Orthogonal Model completion
theorem and accompanying corollaries:

1. **Incoherent matrix completion (`Matrix.candes_recht_incoherent_matrix_completion`)**:
   under Candès–Recht subspace coherence `(A0)` (`HasSubspaceCoherence r μ₀`) and joint coherence
   `(A1)` (`HasJointCoherence r μ₁`), `m ≥ C max(μ₀, μ₁²) n r (log n)²` uniformly sampled entries
   recover `M` uniquely via nuclear-norm minimization with probability at least `1 - c n⁻³`
   (Candès–Recht 2009, Thms. 1.2–1.3; Candès–Tao 2010, Thm. 1.2; Gross 2011; Recht 2011, Thm. 2).
2. **Stiefel Haar coherence concentration (`Matrix.stiefelHaarProb_prod_hasCoherence`, under
   standard Lean axioms)**: independent Stiefel Haar frames `(U, V)` satisfy `(A0)` and `(A1)`
   with parameter `80 log n` simultaneously with probability at least `1 - 7 n⁻³`
   (Candès–Recht 2009, Lemma 2.2).
3. **Corollaries (under standard Lean axioms, derived from
   `Matrix.candes_recht_incoherent_matrix_completion`)**:
   - `Matrix.candes_recht_random_orthogonal_matrix_completion`: for independent Stiefel Haar frames
     `(U, V)` and positive singular values `σ`, `m ≥ C n^{5/4} r log n` (and `m ≥ C n^{6/5} r log n`
     when `r ≤ n^{1/5}`) uniformly sampled entries recover `U * diagonal σ * Vᵀ` uniquely with
     probability at least `1 - c n⁻³` (Candès–Recht 2009, Thm. 1.1).
   - `Matrix.candes_recht_subspace_coherence_matrix_completion`: subspace-only `(A0)` sufficiency
     at `m ≥ C μ₀² n r² (log n)²` via Cauchy–Schwarz
     (`HasSubspaceCoherence.hasJointCoherence_mul_sqrt`).
   - `Matrix.candes_recht_incoherent_matrix_completion_rpow`: Candès–Recht polynomial-exponent
     `n^{6/5} r log n` and `n^{5/4} r log n` incoherent bounds across all `n₁, n₂ ≥ 1`.
   - `Matrix.candes_recht_random_orthogonal_vecMulVec`: rank-one outer-product synthesis form
     `∑ k : Fin r, σ k • vecMulVec (U · k) (V · k)` of the Random Orthogonal Model theorem.
   - `Matrix.candes_recht_random_orthogonal_probSpace`: pushforward transfer of the Random
     Orthogonal Model theorem to arbitrary probability spaces carrying mutually independent
     random variables `(U, V, Ω)` via `measurableSet_randomOrthogonalRecoveryEvent`.

## Main declarations

- Main theorem: `Matrix.candes_recht_incoherent_matrix_completion`.
- Unconditional coherence concentration and existence (under standard Lean axioms):
  `Matrix.stiefelHaarProb_prod_hasCoherence`, `Matrix.exists_hasCoherence_log`.
- Corollaries:
  `Matrix.candes_recht_random_orthogonal_matrix_completion`,
  `Matrix.candes_recht_subspace_coherence_matrix_completion`,
  `Matrix.candes_recht_incoherent_matrix_completion_rpow`,
  `Matrix.candes_recht_random_orthogonal_vecMulVec`,
  `Matrix.candes_recht_random_orthogonal_probSpace`.
-/

@[expose] public section

namespace Matrix

open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal NNReal RealInnerProductSpace

/-! ### 1. Candès–Recht–Tao Incoherent Matrix Completion Theorem -/

/-- **Candès–Recht–Tao incoherent matrix completion** (Candès–Recht 2009, Thms. 1.2–1.3;
Candès–Tao 2010, Thm. 1.2; Gross 2011; Recht 2011, Thm. 2): there exist universal constants
`C, c > 0` such that for every `n₁ × n₂` real matrix `M` of rank `r` (`1 ≤ r ≤ min n₁ n₂`,
`2 ≤ max n₁ n₂`) satisfying subspace coherence `(A0)` with `μ₀` and joint coherence `(A1)` with
`μ₁`, whenever `C * max μ₀ (μ₁ ^ 2) * n * r * (log n) ^ 2 ≤ m ≤ n₁ * n₂` (`n = max n₁ n₂`), `M` is
the unique nuclear-norm completion minimizer on a uniformly sampled `m`-entry mask `Ω` with
probability at least `1 - c * n ^ (-3 : ℤ)`. -/
theorem candes_recht_incoherent_matrix_completion :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
      ∀ {n₁ n₂ r m : ℕ}, 1 ≤ n₁ → 1 ≤ n₂ → 1 ≤ r → r ≤ min n₁ n₂ →
        2 ≤ max n₁ n₂ → m ≤ n₁ * n₂ →
        ∀ {M : Matrix (Fin n₁) (Fin n₂) ℝ} {μ₀ μ₁ : ℝ},
          M.HasSubspaceCoherence r μ₀ → M.HasJointCoherence r μ₁ →
          C * max μ₀ (μ₁ ^ 2) * (max n₁ n₂ : ℝ) * (r : ℝ) *
            (Real.log (max n₁ n₂ : ℝ)) ^ 2 ≤ (m : ℝ) →
          1 - c * (max n₁ n₂ : ℝ) ^ (-3 : ℤ) ≤
            (uniformSampleMeasure n₁ n₂ m).real
              {Ω : Finset (Fin n₁ × Fin n₂) |
                ∀ X, IsNuclearCompletionMinimizer (Ω : Set (Fin n₁ × Fin n₂)) M X ↔ X = M} :=
  PaperLib.MatrixCompletion.candes_recht_incoherent_matrix_completion_proof

/-! ### 2. Stiefel Haar Row-Sphere Law and Coherence Concentration (under standard Lean axioms) -/

section StiefelHaarCoherence

private lemma isHaarMeasure_orthogonalHaarProb (N : ℕ) :
    (orthogonalHaarProb N).IsHaarMeasure := by
  rw [orthogonalHaarProb_def]
  refine Measure.IsHaarMeasure.smul (TauCeti.orthogonalGroupMeasure N)
    (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) (ENNReal.inv_ne_top.mpr fun h0 ↦ ?_)
  have hpos := TauCeti.orthogonalGroupVolume_pos N
  rw [TauCeti.orthogonalGroupVolume_def, Measure.real, h0, ENNReal.toReal_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma map_mul_right_orthogonalHaarProb {N : ℕ}
    (g : Matrix.orthogonalGroup (Fin N) ℝ) :
    (orthogonalHaarProb N).map (· * g) = orthogonalHaarProb N := by
  let μ := orthogonalHaarProb N
  let _ : μ.IsHaarMeasure := isHaarMeasure_orthogonalHaarProb N
  let _ : (μ.map (· * g)).IsHaarMeasure := Measure.isHaarMeasure_map_mul_right μ g
  have h := Measure.isMulLeftInvariant_eq_smul_of_innerRegular (μ.map (· * g)) μ
  have hu := congrArg (fun ν : Measure (Matrix.orthogonalGroup (Fin N) ℝ) ↦ ν Set.univ) h
  rw [Measure.map_apply (measurable_mul_const g) MeasurableSet.univ, Set.preimage_univ,
    measure_univ, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one] at hu
  have hc : (μ.map (· * g)).haarScalarFactor μ = 1 := by exact_mod_cast hu.symm
  simpa only [hc, one_smul] using h

private lemma map_inv_orthogonalHaarProb (N : ℕ) :
    (orthogonalHaarProb N).map Inv.inv = orthogonalHaarProb N := by
  let μ := orthogonalHaarProb N
  let _ : μ.IsHaarMeasure := isHaarMeasure_orthogonalHaarProb N
  let _ : μ.IsMulRightInvariant := ⟨map_mul_right_orthogonalHaarProb⟩
  let _ : IsProbabilityMeasure μ.inv :=
    ⟨by rw [Measure.inv_def, Measure.map_apply continuous_inv.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have h := Measure.isMulLeftInvariant_eq_smul_of_innerRegular μ.inv μ
  have hu := congrArg (fun ν : Measure (Matrix.orthogonalGroup (Fin N) ℝ) ↦ ν Set.univ) h
  rw [measure_univ, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one] at hu
  have hc : μ.inv.haarScalarFactor μ = 1 := by exact_mod_cast hu.symm
  rw [← Measure.inv_def]
  simpa only [hc, one_smul] using h

private lemma map_lastColumn_orthogonalHaarProb (d : ℕ) :
    (orthogonalHaarProb (d + 1)).map (TauCeti.orthogonalGroupLastColumn d) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) := by
  have hm := (TauCeti.continuous_orthogonalGroupLastColumn d).measurable
  rw [orthogonalHaarProb_def, Measure.map_smul _ hm.aemeasurable,
    TauCeti.map_orthogonalGroupLastColumn_orthogonalGroupMeasure d, smul_smul,
    TauCeti.orthogonalGroupMeasure_univ_succ d, ENNReal.mul_inv (Or.inr (measure_ne_top _ _))
      (Or.inl (measure_ne_top _ _)), mul_assoc, ENNReal.inv_mul_cancel (fun h0 ↦ ?_)
      (measure_ne_top _ _), mul_one, ← TauCeti.Probability.uniformSphereMeasure_def]
  have hpos := TauCeti.orthogonalGroupVolume_pos d
  rw [TauCeti.orthogonalGroupVolume_def, Measure.real, h0, ENNReal.toReal_zero] at hpos
  exact lt_irrefl 0 hpos

private noncomputable def orthogonalRowSphere {d : ℕ} (i : Fin (d + 1))
    (g : Matrix.orthogonalGroup (Fin (d + 1)) ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
  TauCeti.orthogonalGroupLastColumn d
    ((⟨(Equiv.swap i (Fin.last d)).permMatrix ℝ,
      Matrix.permMatrix_mem_orthogonalGroup ℝ _⟩ * g)⁻¹)

private lemma measurable_orthogonalRowSphere {d : ℕ} (i : Fin (d + 1)) :
    Measurable (orthogonalRowSphere i) := by
  unfold orthogonalRowSphere
  exact (TauCeti.continuous_orthogonalGroupLastColumn d).measurable.comp
    (continuous_inv.measurable.comp (measurable_const_mul _))

private lemma coe_inv_orthogonalGroup {N : ℕ} (h : Matrix.orthogonalGroup (Fin N) ℝ) :
    ((h⁻¹ : Matrix.orthogonalGroup (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) =
      (h : Matrix (Fin N) (Fin N) ℝ)ᵀ := by
  have hmul : (h : Matrix (Fin N) (Fin N) ℝ) *
      ((h⁻¹ : Matrix.orthogonalGroup (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) = 1 :=
    congrArg Subtype.val (mul_inv_cancel h)
  calc ((h⁻¹ : Matrix.orthogonalGroup (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ)
      = ((h : Matrix (Fin N) (Fin N) ℝ)ᵀ * (h : Matrix (Fin N) (Fin N) ℝ)) *
          ((h⁻¹ : Matrix.orthogonalGroup (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) := by
          rw [(Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp h.2, Matrix.one_mul]
    _ = (h : Matrix (Fin N) (Fin N) ℝ)ᵀ *
          ((h : Matrix (Fin N) (Fin N) ℝ) *
            ((h⁻¹ : Matrix.orthogonalGroup (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ)) :=
          Matrix.mul_assoc _ _ _
    _ = (h : Matrix (Fin N) (Fin N) ℝ)ᵀ := by rw [hmul, Matrix.mul_one]

private lemma coe_orthogonalRowSphere_apply {d : ℕ} (i : Fin (d + 1))
    (g : Matrix.orthogonalGroup (Fin (d + 1)) ℝ) (k : Fin (d + 1)) :
    (orthogonalRowSphere i g : EuclideanSpace ℝ (Fin (d + 1))) k =
      (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) i k := by
  let P : Matrix.orthogonalGroup (Fin (d + 1)) ℝ :=
    ⟨(Equiv.swap i (Fin.last d)).permMatrix ℝ, Matrix.permMatrix_mem_orthogonalGroup ℝ _⟩
  change (TauCeti.orthogonalGroupLastColumn d ((P * g)⁻¹) : EuclideanSpace ℝ (Fin (d + 1))) k = _
  rw [TauCeti.coe_orthogonalGroupLastColumn, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply,
    PiLp.toLp_apply, coe_inv_orthogonalGroup (P * g), Submonoid.coe_mul]
  simp [P, EuclideanSpace.single, Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv]

private lemma map_orthogonalRowSphere_orthogonalHaarProb {d : ℕ} (i : Fin (d + 1)) :
    (orthogonalHaarProb (d + 1)).map (orthogonalRowSphere i) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) := by
  let P : Matrix.orthogonalGroup (Fin (d + 1)) ℝ :=
    ⟨(Equiv.swap i (Fin.last d)).permMatrix ℝ, Matrix.permMatrix_mem_orthogonalGroup ℝ _⟩
  have heq : orthogonalRowSphere i =
      TauCeti.orthogonalGroupLastColumn d ∘ Inv.inv ∘ (P * ·) := rfl
  rw [heq, ← Measure.map_map (TauCeti.continuous_orthogonalGroupLastColumn d).measurable
    (continuous_inv.measurable.comp (measurable_const_mul P)),
    ← Measure.map_map continuous_inv.measurable (measurable_const_mul P),
    map_mul_left_eq_self (orthogonalHaarProb (d + 1)) P, map_inv_orthogonalHaarProb,
    map_lastColumn_orthogonalHaarProb]

private noncomputable def unitBasisZero (d : ℕ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

private lemma map_sphereDirection_pi_gaussianReal (d : ℕ) :
    (Measure.pi fun _ : Fin (d + 1) ↦ gaussianReal (0 : ℝ) 1).map
        (fun x ↦ TauCeti.sphereDirection (unitBasisZero d) (WithLp.toLp 2 x)) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) := by
  rw [← TauCeti.Probability.stdGaussian_map_sphereDirection (unitBasisZero d),
    ← ProbabilityTheory.map_pi_eq_stdGaussian,
    Measure.map_map (TauCeti.measurable_sphereDirection _) (PiLp.continuous_toLp 2 _).measurable]
  rfl

private lemma half_lt_log_of_two_le {n : ℝ} (hn : 2 ≤ n) : (1 / 2 : ℝ) < Real.log n := by
  have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < (2 : ℝ) ^ 2 := by
      rw [sq, ← Real.exp_add]
      linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
    _ < Real.log n := Real.log_lt_log (Real.exp_pos _) (hexp.trans_le hn)

private lemma exp_neg_five_mul_log_eq_zpow {n : ℝ} (hn : 0 < n) :
    Real.exp (-5 * Real.log n) = n ^ (-5 : ℤ) := by
  calc Real.exp (-5 * Real.log n)
      = Real.exp (Real.log n * ((-5 : ℤ) : ℝ)) := by norm_num; ring_nf
    _ = n ^ ((-5 : ℤ) : ℝ) := (Real.rpow_def_of_pos hn _).symm
    _ = n ^ (-5 : ℤ) := Real.rpow_intCast n (-5)

private lemma zpow_neg_five_le_neg_four {n : ℝ} (hn : 1 ≤ n) :
    n ^ (-5 : ℤ) ≤ n ^ (-4 : ℤ) :=
  zpow_le_zpow_right₀ hn (by decide)

private lemma log_pow_four_le_rpow_one_fifth_mul_log {n : ℝ} (hn : 1 ≤ n) :
    (Real.log n) ^ 4 ≤ 3375 * n ^ (1 / 5 : ℝ) * Real.log n := by
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg hn
  have hy_pos : 0 < n ^ (1 / 15 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  have hlog_le : Real.log n ≤ 15 * n ^ (1 / 15 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos hy_pos
    rw [Real.log_rpow hn_pos] at h1
    linarith
  have hpow3 : (Real.log n) ^ 3 ≤ 3375 * n ^ (1 / 5 : ℝ) := by
    calc (Real.log n) ^ 3 ≤ (15 * n ^ (1 / 15 : ℝ)) ^ 3 := pow_le_pow_left₀ hlog_nn hlog_le 3
      _ = 3375 * (n ^ (1 / 15 : ℝ)) ^ (3 : ℕ) := by ring
      _ = 3375 * n ^ ((1 / 15 : ℝ) * 3) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      _ = 3375 * n ^ (1 / 5 : ℝ) := by norm_num
  calc (Real.log n) ^ 4 = (Real.log n) ^ 3 * Real.log n := by ring
    _ ≤ 3375 * n ^ (1 / 5 : ℝ) * Real.log n := mul_le_mul_of_nonneg_right hpow3 hlog_nn

private lemma pi_gaussianReal_sum_sq_le_half_le {d : ℕ} {n : ℝ} (hn : 2 ≤ n)
    (hd : 80 * Real.log n < ((d + 1 : ℕ) : ℝ)) :
    (Measure.pi fun _ : Fin (d + 1) ↦ gaussianReal (0 : ℝ) 1).real
      {x | ∑ j : Fin (d + 1), x j ^ 2 ≤ ((d + 1 : ℕ) : ℝ) / 2} ≤ n ^ (-5 : ℤ) := by
  let μ := Measure.pi fun _ : Fin (d + 1) ↦ gaussianReal (0 : ℝ) 1
  have hindep : iIndepFun (fun (j : Fin (d + 1)) (x : Fin (d + 1) → ℝ) ↦ x j) μ :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hlaw : ∀ j : Fin (d + 1), HasLaw (fun x : Fin (d + 1) → ℝ ↦ x j) (gaussianReal 0 1) μ :=
    fun j ↦ ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval _ j).map_eq⟩
  have htail := hindep.measureReal_sum_sq_gaussian_div_le_le_exp_sq hlaw
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hd_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have hset : {x : Fin (d + 1) → ℝ | ∑ j, x j ^ 2 ≤ ((d + 1 : ℕ) : ℝ) / 2} =
      {x : Fin (d + 1) → ℝ | (∑ j, x j ^ 2) / (Fintype.card (Fin (d + 1)) : ℝ) ≤ 1 - 1 / 2} := by
    ext x
    simp only [Set.mem_ofPred_eq, Fintype.card_fin, div_le_iff₀ hd_pos]
    constructor <;> intro h <;> linarith
  rw [hset]
  refine htail.trans ?_
  rw [Fintype.card_fin, ← exp_neg_five_mul_log_eq_zpow (by linarith)]
  exact Real.exp_le_exp.mpr (by linarith)

private lemma pi_gaussianReal_partial_sum_sq_ge_le {d r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ d + 1)
    {n : ℝ} (hn : 2 ≤ n) :
    (Measure.pi fun _ : Fin (d + 1) ↦ gaussianReal (0 : ℝ) 1).real
      {x | 40 * Real.log n * (r : ℝ) ≤ ∑ k : Fin r, x (Fin.castLE hr k) ^ 2} ≤ n ^ (-5 : ℤ) := by
  let μ := Measure.pi fun _ : Fin (d + 1) ↦ gaussianReal (0 : ℝ) 1
  let w : Fin (d + 1) → ℝ := fun j ↦ if j.val < r then 1 else 0
  have hw_lt : ∀ j : Fin (d + 1), 2 * (1 / 4 : ℝ) * w j < 1 := fun j ↦ by
    dsimp [w]; split_ifs <;> norm_num
  have hint : Integrable
      (fun x : Fin (d + 1) → ℝ ↦ Real.exp ((1 / 4 : ℝ) * ∑ j, w j * x j ^ 2)) μ :=
    (TauCeti.Probability.mem_integrableExpSet_sum_mul_sq_pi_gaussianReal_iff w (1 / 4)).mpr hw_lt
  have hsum_eq (x : Fin (d + 1) → ℝ) :
      ∑ k : Fin r, x (Fin.castLE hr k) ^ 2 = ∑ j, w j * x j ^ 2 := by
    have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦ j.val < r), x j ^ 2 =
        ∑ k : Fin r, x (Fin.castLE hr k) ^ 2 :=
      (Finset.sum_bij (fun k _ ↦ Fin.castLE hr k)
        (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩)
        (fun _ _ _ _ heq ↦ (Fin.castLE_injective hr) heq)
        (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)).symm
    rw [← hbij, Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [w]; split_ifs <;> ring
  simp_rw [hsum_eq]
  have hchernoff := measure_ge_le_exp_mul_mgf (μ := μ)
    (X := fun x : Fin (d + 1) → ℝ ↦ ∑ j, w j * x j ^ 2)
    (40 * Real.log n * (r : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 4) hint
  refine hchernoff.trans ?_
  rw [TauCeti.Probability.mgf_sum_mul_sq_pi_gaussianReal hw_lt]
  have hhalf_le : (1 - 2 * (1 / 4 : ℝ) * 1) ^ (-1 / 2 : ℝ) ≤ Real.exp 1 := by
    have h1 : (1 - 2 * (1 / 4 : ℝ) * 1) ^ (-1 / 2 : ℝ) = Real.sqrt 2 := by
      rw [show (1 - 2 * (1 / 4 : ℝ) * 1) = (2 : ℝ)⁻¹ by norm_num,
        Real.inv_rpow zero_le_two, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
        Real.rpow_neg zero_le_two, inv_inv, Real.sqrt_eq_rpow]
    have hs2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith [h1, Real.add_one_le_exp (1 : ℝ)]
  have hprod_eq : (∏ j : Fin (d + 1), (1 - 2 * (1 / 4 : ℝ) * w j) ^ (-1 / 2 : ℝ)) =
      ∏ _k : Fin r, (1 - 2 * (1 / 4 : ℝ) * 1) ^ (-1 / 2 : ℝ) := by
    have h1 : (∏ j : Fin (d + 1), (1 - 2 * (1 / 4 : ℝ) * w j) ^ (-1 / 2 : ℝ)) =
        ∏ j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦ j.val < r),
          (1 - 2 * (1 / 4 : ℝ) * 1) ^ (-1 / 2 : ℝ) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin (d + 1) ↦ j.val < r)]
      have hrest : (∏ j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦ ¬j.val < r),
          (1 - 2 * (1 / 4 : ℝ) * w j) ^ (-1 / 2 : ℝ)) = 1 :=
        Finset.prod_eq_one fun j hj ↦ by simp [w, (Finset.mem_filter.mp hj).2]
      rw [hrest, mul_one]
      exact Finset.prod_congr rfl fun j hj ↦ by simp [w, (Finset.mem_filter.mp hj).2]
    rw [h1]
    exact (Finset.prod_bij (fun k _ ↦ Fin.castLE hr k)
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩)
      (fun _ _ _ _ heq ↦ (Fin.castLE_injective hr) heq)
      (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)).symm
  have hprod_le : (∏ j : Fin (d + 1), (1 - 2 * (1 / 4 : ℝ) * w j) ^ (-1 / 2 : ℝ)) ≤
      Real.exp (r : ℝ) := by
    rw [hprod_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (pow_le_pow_left₀ (by positivity) hhalf_le r).trans_eq (by rw [← Real.exp_nat_mul]; simp)
  have hlog : (1 / 2 : ℝ) < Real.log n := half_lt_log_of_two_le hn
  have hr_cast : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr1
  calc Real.exp (-(1 / 4 : ℝ) * (40 * Real.log n * (r : ℝ))) *
        ∏ j : Fin (d + 1), (1 - 2 * (1 / 4 : ℝ) * w j) ^ (-1 / 2 : ℝ)
      ≤ Real.exp (-(1 / 4 : ℝ) * (40 * Real.log n * (r : ℝ))) * Real.exp (r : ℝ) :=
          mul_le_mul_of_nonneg_left hprod_le (Real.exp_nonneg _)
    _ = Real.exp (-10 * Real.log n * (r : ℝ) + (r : ℝ)) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-5 * Real.log n) := Real.exp_le_exp.mpr (by nlinarith)
    _ = n ^ (-5 : ℤ) := exp_neg_five_mul_log_eq_zpow (by linarith)

private lemma pi_gaussianReal_abs_dotProduct_ge_le {d : ℕ}
    (w : EuclideanSpace ℝ (Fin (d + 1))) {V t : ℝ} (hV : 0 < V) (ht : 0 ≤ t) (hw : ‖w‖ ^ 2 ≤ V) :
    (Measure.pi fun _ : Fin (d + 1) ↦ gaussianReal (0 : ℝ) 1).real
      {x | t ≤ |∑ j : Fin (d + 1), x j * w j|} ≤ 2 * Real.exp (-t ^ 2 / (2 * V)) := by
  let μ := Measure.pi fun _ : Fin (d + 1) ↦ gaussianReal (0 : ℝ) 1
  let Z : (Fin (d + 1) → ℝ) → ℝ := fun x ↦ ∑ j, x j * w j
  have hZ_law := ProbabilityTheory.hasLaw_dotProduct_pi_gaussianReal w
  let Vnn : ℝ≥0 := ⟨V, hV.le⟩
  have hsub : HasSubgaussianMGF Z Vnn μ := by
    refine (HasSubgaussianMGF.id_map_iff hZ_law.aemeasurable).mp ?_
    rw [hZ_law.map_eq]
    exact ⟨fun s ↦ by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := ‖w‖₊ ^ 2) s,
      fun s ↦ by
        rw [mgf_id_gaussianReal]
        refine Real.exp_le_exp.mpr ?_
        have hw' : ((‖w‖₊ ^ 2 : ℝ≥0) : ℝ) ≤ (Vnn : ℝ) := by
          rw [show (Vnn : ℝ) = V from rfl, NNReal.coe_pow, coe_nnNorm]
          exact hw
        nlinarith [sq_nonneg s]⟩
  have hsub_set : {x : Fin (d + 1) → ℝ | t ≤ |Z x|} ⊆
      {x | t ≤ Z x} ∪ {x | t ≤ (-Z) x} := fun x hx ↦ by
    rw [Set.mem_ofPred_eq] at hx
    rcases le_abs'.mp hx with h1 | h2
    · exact Or.inr (by simp only [Set.mem_ofPred_eq, Pi.neg_apply]; linarith)
    · exact Or.inl h2
  have h1 := hsub.measure_ge_le ht
  have h2 := hsub.neg.measure_ge_le ht
  rw [show (Vnn : ℝ) = V from rfl] at h1 h2
  calc μ.real {x | t ≤ |Z x|}
      ≤ μ.real {x | t ≤ Z x} + μ.real {x | t ≤ (-Z) x} :=
          (measureReal_mono hsub_set).trans (measureReal_union_le _ _)
    _ ≤ Real.exp (-t ^ 2 / (2 * V)) + Real.exp (-t ^ 2 / (2 * V)) := add_le_add h1 h2
    _ = 2 * Real.exp (-t ^ 2 / (2 * V)) := by ring

private lemma stiefelHaarProb_row_tail_le {d r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ d + 1)
    {n : ℝ} (hn : 2 ≤ n) (i : Fin (d + 1)) :
    (stiefelHaarProb (d + 1) r hr).real
      {U : Matrix (Fin (d + 1)) (Fin r) ℝ |
        80 * Real.log n * (r : ℝ) < ((d + 1 : ℕ) : ℝ) * (U * Uᵀ) i i} ≤
      2 * n ^ (-4 : ℤ) := by
  let B : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
    {u | 80 * Real.log n * (r : ℝ) <
      ((d + 1 : ℕ) : ℝ) * ∑ k : Fin r, (u : EuclideanSpace ℝ (Fin (d + 1))) (Fin.castLE hr k) ^ 2}
  have hB_meas : MeasurableSet B := measurableSet_lt measurable_const <|
    measurable_const.mul <| Finset.measurable_sum _ fun k _ ↦
      (((PiLp.continuous_apply 2 _ (Fin.castLE hr k)).comp continuous_subtype_val).pow 2).measurable
  have hE_meas : MeasurableSet {U : Matrix (Fin (d + 1)) (Fin r) ℝ |
      80 * Real.log n * (r : ℝ) < ((d + 1 : ℕ) : ℝ) * (U * Uᵀ) i i} :=
    IsOpen.measurableSet <| isOpen_lt continuous_const <| continuous_const.mul <|
      ((continuous_apply i).comp (continuous_apply i)).comp
        (continuous_id.matrix_mul (Continuous.matrix_transpose continuous_id))
  have hpre : stiefelProj hr ⁻¹' {U : Matrix (Fin (d + 1)) (Fin r) ℝ |
      80 * Real.log n * (r : ℝ) < ((d + 1 : ℕ) : ℝ) * (U * Uᵀ) i i} =
        orthogonalRowSphere i ⁻¹' B := by
    ext g
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, B, Matrix.mul_apply, Matrix.transpose_apply,
      stiefelProj_apply, coe_orthogonalRowSphere_apply, sq]
  have hprob_eq : (stiefelHaarProb (d + 1) r hr).real
      {U | 80 * Real.log n * (r : ℝ) < ((d + 1 : ℕ) : ℝ) * (U * Uᵀ) i i} =
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))).real B := by
    rw [Measure.real, stiefelHaarProb_def, Measure.map_apply (measurable_stiefelProj hr) hE_meas,
      hpre, ← Measure.map_apply (measurable_orthogonalRowSphere i) hB_meas,
      map_orthogonalRowSphere_orthogonalHaarProb, ← Measure.real]
  rw [hprob_eq]
  by_cases hd : ((d + 1 : ℕ) : ℝ) ≤ 80 * Real.log n * (r : ℝ)
  · have hB_empty : B = ∅ := by
      ext u
      simp only [B, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hsum_le :
          ∑ k : Fin r, (u : EuclideanSpace ℝ (Fin (d + 1))) (Fin.castLE hr k) ^ 2 ≤ 1 := by
        have hinj : Function.Injective (Fin.castLE hr) := Fin.castLE_injective hr
        calc ∑ k : Fin r, (u : EuclideanSpace ℝ (Fin (d + 1))) (Fin.castLE hr k) ^ 2
            = ∑ j ∈ Finset.univ.image (Fin.castLE hr),
                (u : EuclideanSpace ℝ (Fin (d + 1))) j ^ 2 :=
                (Finset.sum_image (f := fun j : Fin (d + 1) ↦
                  (u : EuclideanSpace ℝ (Fin (d + 1))) j ^ 2) fun _ _ _ _ h ↦ hinj h).symm
          _ ≤ ∑ j : Fin (d + 1), (u : EuclideanSpace ℝ (Fin (d + 1))) j ^ 2 :=
                Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
          _ = ‖(u : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 :=
                (EuclideanSpace.real_norm_sq_eq _).symm
          _ = 1 := by rw [norm_eq_of_mem_sphere u, one_pow]
      nlinarith [show (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) by positivity]
    rw [hB_empty, measureReal_empty]
    have hn_pos : 0 < n := by linarith
    positivity
  · push Not at hd
    have hd_log : 80 * Real.log n < ((d + 1 : ℕ) : ℝ) := by
      have hlog : 0 < Real.log n := lt_trans (by norm_num) (half_lt_log_of_two_le hn)
      have hr_cast : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr1
      nlinarith
    let γ := Measure.pi fun _ : Fin (d + 1) ↦ gaussianReal (0 : ℝ) 1
    let f : (Fin (d + 1) → ℝ) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
      fun x ↦ TauCeti.sphereDirection (unitBasisZero d) (WithLp.toLp 2 x)
    have hf : Measurable f :=
      (TauCeti.measurable_sphereDirection _).comp (PiLp.continuous_toLp 2 _).measurable
    have hmap_γ : (TauCeti.Probability.uniformSphereMeasure
        (EuclideanSpace ℝ (Fin (d + 1)))).real B = γ.real (f ⁻¹' B) := by
      rw [Measure.real, ← map_sphereDirection_pi_gaussianReal d,
        Measure.map_apply hf hB_meas, ← Measure.real]
    rw [hmap_γ]
    have hsub : f ⁻¹' B ⊆
        {x | ∑ j : Fin (d + 1), x j ^ 2 ≤ ((d + 1 : ℕ) : ℝ) / 2} ∪
        {x | 40 * Real.log n * (r : ℝ) ≤ ∑ k : Fin r, x (Fin.castLE hr k) ^ 2} := by
      intro x hx
      by_cases hlow : ∑ j : Fin (d + 1), x j ^ 2 ≤ ((d + 1 : ℕ) : ℝ) / 2
      · exact Or.inl hlow
      · refine Or.inr ?_
        push Not at hlow
        have hd_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
        have hnorm_sq : ‖WithLp.toLp 2 x‖ ^ 2 = ∑ j : Fin (d + 1), x j ^ 2 :=
          EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)
        have hx_ne : WithLp.toLp 2 x ≠ 0 := fun h0 ↦ by
          rw [h0, norm_zero, zero_pow two_ne_zero] at hnorm_sq
          linarith
        simp only [f, Set.mem_preimage, Set.mem_ofPred_eq, B,
          TauCeti.coe_sphereDirection_of_ne_zero _ hx_ne, NormedSpace.normalize,
          PiLp.smul_apply, smul_eq_mul, mul_pow, inv_pow, hnorm_sq] at hx
        have hsum_pos : 0 < ∑ j : Fin (d + 1), x j ^ 2 := by linarith
        have hrewrite : ∑ k : Fin r, (∑ j : Fin (d + 1), x j ^ 2)⁻¹ * x (Fin.castLE hr k) ^ 2 =
            (∑ k : Fin r, x (Fin.castLE hr k) ^ 2) / (∑ j : Fin (d + 1), x j ^ 2) := by
          rw [← Finset.mul_sum, div_eq_inv_mul]
        rw [hrewrite, ← mul_div_assoc, lt_div_iff₀ hsum_pos] at hx
        have hlog : 0 < Real.log n := lt_trans (by norm_num) (half_lt_log_of_two_le hn)
        have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
        have hmul_lt : ((d + 1 : ℕ) : ℝ) * (40 * Real.log n * (r : ℝ)) <
            ((d + 1 : ℕ) : ℝ) * ∑ k : Fin r, x (Fin.castLE hr k) ^ 2 := calc
          ((d + 1 : ℕ) : ℝ) * (40 * Real.log n * (r : ℝ))
              = 80 * Real.log n * (r : ℝ) * (((d + 1 : ℕ) : ℝ) / 2) := by ring
          _ < 80 * Real.log n * (r : ℝ) * ∑ j : Fin (d + 1), x j ^ 2 :=
              mul_lt_mul_of_pos_left hlow (by positivity)
          _ < ((d + 1 : ℕ) : ℝ) * ∑ k : Fin r, x (Fin.castLE hr k) ^ 2 := hx
        exact (lt_of_mul_lt_mul_left hmul_lt hd_pos.le).le
    have hn1 : 1 ≤ n := by linarith
    calc γ.real (f ⁻¹' B)
        ≤ γ.real {x | ∑ j : Fin (d + 1), x j ^ 2 ≤ ((d + 1 : ℕ) : ℝ) / 2} +
            γ.real {x | 40 * Real.log n * (r : ℝ) ≤ ∑ k : Fin r, x (Fin.castLE hr k) ^ 2} :=
            (measureReal_mono hsub).trans (measureReal_union_le _ _)
      _ ≤ n ^ (-5 : ℤ) + n ^ (-5 : ℤ) := add_le_add
            (pi_gaussianReal_sum_sq_le_half_le hn hd_log)
            (pi_gaussianReal_partial_sum_sq_ge_le hr1 hr hn)
      _ ≤ n ^ (-4 : ℤ) + n ^ (-4 : ℤ) :=
            add_le_add (zpow_neg_five_le_neg_four hn1) (zpow_neg_five_le_neg_four hn1)
      _ = 2 * n ^ (-4 : ℤ) := by ring

private lemma measurableSet_goodSubspace {N r : ℕ} (μ₀ : ℝ) :
    MeasurableSet {U : Matrix (Fin N) (Fin r) ℝ |
      Uᵀ * U = 1 ∧ ∀ i : Fin N, (N : ℝ) * (U * Uᵀ) i i ≤ μ₀ * (r : ℝ)} := by
  have heq : {U : Matrix (Fin N) (Fin r) ℝ |
      Uᵀ * U = 1 ∧ ∀ i : Fin N, (N : ℝ) * (U * Uᵀ) i i ≤ μ₀ * (r : ℝ)} =
      {U | Uᵀ * U = 1} ∩ ⋂ i : Fin N, {U | (N : ℝ) * (U * Uᵀ) i i ≤ μ₀ * (r : ℝ)} := by
    ext U; simp
  rw [heq]
  exact IsClosed.measurableSet <|
    (isClosed_eq ((Continuous.matrix_transpose continuous_id).matrix_mul continuous_id)
      continuous_const).inter <| isClosed_iInter fun i ↦ isClosed_le
        (continuous_const.mul <| ((continuous_apply i).comp (continuous_apply i)).comp
          (continuous_id.matrix_mul (Continuous.matrix_transpose continuous_id))) continuous_const

private lemma stiefelHaarProb_goodSubspace_ge {N r : ℕ} (hN : 1 ≤ N) (hr1 : 1 ≤ r) (hr : r ≤ N)
    {n : ℝ} (hn : 2 ≤ n) (hN_le : (N : ℝ) ≤ n) :
    1 - 2 * n ^ (-3 : ℤ) ≤
      (stiefelHaarProb N r hr).real
        {U : Matrix (Fin N) (Fin r) ℝ |
          Uᵀ * U = 1 ∧ ∀ i : Fin N, (N : ℝ) * (U * Uᵀ) i i ≤ 80 * Real.log n * (r : ℝ)} := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hN
  let P_μ := stiefelHaarProb (d + 1) r hr
  let Good : Set (Matrix (Fin (d + 1)) (Fin r) ℝ) :=
    {U | Uᵀ * U = 1 ∧ ∀ i : Fin (d + 1), ((d + 1 : ℕ) : ℝ) * (U * Uᵀ) i i ≤
      80 * Real.log n * (r : ℝ)}
  have hGood_meas : MeasurableSet Good := measurableSet_goodSubspace _
  have horth_compl : P_μ.real {U : Matrix (Fin (d + 1)) (Fin r) ℝ | Uᵀ * U = 1}ᶜ = 0 := by
    have hm : MeasurableSet {U : Matrix (Fin (d + 1)) (Fin r) ℝ | Uᵀ * U = 1} :=
      (isClosed_eq ((Continuous.matrix_transpose continuous_id).matrix_mul continuous_id)
        continuous_const).measurableSet
    rw [Measure.real, measure_compl hm (measure_ne_top _ _),
      stiefelHaarProb_orthonormalCols (d + 1) r hr, measure_univ, tsub_self, ENNReal.toReal_zero]
  have hcompl_sub : Goodᶜ ⊆ {U : Matrix (Fin (d + 1)) (Fin r) ℝ | Uᵀ * U = 1}ᶜ ∪
      ⋃ i : Fin (d + 1), {U | 80 * Real.log n * (r : ℝ) < ((d + 1 : ℕ) : ℝ) * (U * Uᵀ) i i} := by
    intro U hU
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or] at hU
    rcases hU with h1 | h2
    · exact Or.inl h1
    · push Not at h2
      obtain ⟨i, hi⟩ := h2
      exact Or.inr (Set.mem_iUnion.mpr ⟨i, hi⟩)
  have hn_pos : 0 < n := by linarith
  have hcompl_le : P_μ.real Goodᶜ ≤ 2 * n ^ (-3 : ℤ) := by
    calc P_μ.real Goodᶜ
        ≤ P_μ.real {U | Uᵀ * U = 1}ᶜ +
            P_μ.real (⋃ i : Fin (d + 1),
              {U | 80 * Real.log n * (r : ℝ) < ((d + 1 : ℕ) : ℝ) * (U * Uᵀ) i i}) :=
            (measureReal_mono hcompl_sub).trans (measureReal_union_le _ _)
      _ ≤ 0 + ∑ i : Fin (d + 1), P_μ.real
            {U | 80 * Real.log n * (r : ℝ) < ((d + 1 : ℕ) : ℝ) * (U * Uᵀ) i i} :=
            add_le_add horth_compl.le (measureReal_iUnion_fintype_le _)
      _ ≤ ∑ _i : Fin (d + 1), (2 * n ^ (-4 : ℤ)) := by
            rw [zero_add]
            exact Finset.sum_le_sum fun i _ ↦ stiefelHaarProb_row_tail_le hr1 hr hn i
      _ = ((d + 1 : ℕ) : ℝ) * (2 * n ^ (-4 : ℤ)) := by simp
      _ ≤ n * (2 * n ^ (-4 : ℤ)) := mul_le_mul_of_nonneg_right hN_le (by positivity)
      _ = 2 * (n ^ (1 : ℤ) * n ^ (-4 : ℤ)) := by rw [zpow_one]; ring
      _ = 2 * n ^ (-3 : ℤ) := by rw [← zpow_add₀ hn_pos.ne']; norm_num
  have hsum_one : P_μ.real Good + P_μ.real Goodᶜ = 1 := by
    rw [Measure.real, Measure.real, measure_compl hGood_meas (measure_ne_top _ _), measure_univ,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    ring
  linarith

private noncomputable def embedStiefelRow {n₁ N r : ℕ} (U : Matrix (Fin n₁) (Fin r) ℝ)
    (i : Fin n₁) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun m : Fin N ↦ if h : m.val < r then U i ⟨m.val, h⟩ else 0)

private lemma norm_sq_embedStiefelRow {n₁ N r : ℕ} (hr : r ≤ N)
    (U : Matrix (Fin n₁) (Fin r) ℝ) (i : Fin n₁) :
    ‖embedStiefelRow (N := N) U i‖ ^ 2 = (U * Uᵀ) i i := by
  rw [EuclideanSpace.real_norm_sq_eq, Matrix.mul_apply]
  have hbij : ∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ m.val < r),
      (embedStiefelRow (N := N) U i m) ^ 2 = ∑ k : Fin r, (U i k) ^ 2 :=
    (Finset.sum_bij (fun k _ ↦ Fin.castLE hr k)
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩)
      (fun _ _ _ _ heq ↦ (Fin.castLE_injective hr) heq)
      (fun m hm ↦ ⟨⟨m.val, (Finset.mem_filter.mp hm).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun k _ ↦ by simp [embedStiefelRow, k.isLt])).symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin N ↦ m.val < r)]
  have hrest : ∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ ¬m.val < r),
      (embedStiefelRow (N := N) U i m) ^ 2 = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by simp [embedStiefelRow, (Finset.mem_filter.mp hm).2]
  rw [hrest, add_zero, hbij]
  exact Finset.sum_congr rfl fun k _ ↦ sq (U i k)

private lemma inner_embedStiefelRow_orthogonalRowSphere {n₁ d₂ r : ℕ} (hr₂ : r ≤ d₂ + 1)
    (U : Matrix (Fin n₁) (Fin r) ℝ) (i : Fin n₁) (j : Fin (d₂ + 1))
    (g : Matrix.orthogonalGroup (Fin (d₂ + 1)) ℝ) :
    (U * (stiefelProj hr₂ g)ᵀ) i j =
      ⟪embedStiefelRow (N := d₂ + 1) U i,
        (orthogonalRowSphere j g : EuclideanSpace ℝ (Fin (d₂ + 1)))⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, stiefelProj_apply, coe_orthogonalRowSphere_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin (d₂ + 1) ↦ m.val < r)]
  have hrest : ∑ m ∈ Finset.univ.filter (fun m : Fin (d₂ + 1) ↦ ¬m.val < r),
      (g : Matrix _ _ ℝ) j m * embedStiefelRow (N := d₂ + 1) U i m = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by simp [embedStiefelRow, (Finset.mem_filter.mp hm).2]
  rw [hrest, add_zero]
  exact Finset.sum_bij (fun k _ ↦ Fin.castLE hr₂ k)
    (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩)
    (fun _ _ _ _ heq ↦ (Fin.castLE_injective hr₂) heq)
    (fun m hm ↦ ⟨⟨m.val, (Finset.mem_filter.mp hm).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun k _ ↦ by simp [embedStiefelRow, k.isLt, mul_comm])

private lemma stiefelHaarProb_cross_entry_tail_le {n₁ d₂ r : ℕ} (hn₁ : 1 ≤ n₁) (hr1 : 1 ≤ r)
    (hr₂ : r ≤ d₂ + 1) {n : ℝ} (hn : 2 ≤ n) {U : Matrix (Fin n₁) (Fin r) ℝ}
    (hU : ∀ i : Fin n₁, (n₁ : ℝ) * (U * Uᵀ) i i ≤ 80 * Real.log n * (r : ℝ))
    (i : Fin n₁) (j : Fin (d₂ + 1)) :
    (stiefelHaarProb (d₂ + 1) r hr₂).real
      {V : Matrix (Fin (d₂ + 1)) (Fin r) ℝ |
        80 * Real.log n * Real.sqrt ((r : ℝ) / ((n₁ : ℝ) * ((d₂ + 1 : ℕ) : ℝ))) <
          |(U * Vᵀ) i j|} ≤ 3 * n ^ (-5 : ℤ) := by
  let μ₀ : ℝ := 80 * Real.log n
  have hlog : (1 / 2 : ℝ) < Real.log n := half_lt_log_of_two_le hn
  have hμ₀_pos : 0 < μ₀ := by dsimp [μ₀]; linarith
  have hn₁_pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁
  have hd₂_pos : (0 : ℝ) < ((d₂ + 1 : ℕ) : ℝ) := by positivity
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  let w : EuclideanSpace ℝ (Fin (d₂ + 1)) := embedStiefelRow (N := d₂ + 1) U i
  let Vvar : ℝ := μ₀ * (r : ℝ) / (n₁ : ℝ)
  have hVvar_pos : 0 < Vvar := by positivity
  have hw_le : ‖w‖ ^ 2 ≤ Vvar := by
    rw [norm_sq_embedStiefelRow hr₂ U i, le_div_iff₀' hn₁_pos]
    exact hU i
  let θ : ℝ := μ₀ * Real.sqrt ((r : ℝ) / ((n₁ : ℝ) * ((d₂ + 1 : ℕ) : ℝ)))
  let B : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1) :=
    {u | θ < |⟪w, (u : EuclideanSpace ℝ (Fin (d₂ + 1)))⟫|}
  have hB_meas : MeasurableSet B := IsOpen.measurableSet <| isOpen_lt continuous_const <|
    continuous_abs.comp (continuous_const.inner continuous_subtype_val)
  have hE_meas : MeasurableSet
      {V : Matrix (Fin (d₂ + 1)) (Fin r) ℝ | θ < |(U * Vᵀ) i j|} :=
    IsOpen.measurableSet <| isOpen_lt continuous_const <| continuous_abs.comp <|
      ((continuous_apply j).comp (continuous_apply i)).comp
        (continuous_const.matrix_mul (Continuous.matrix_transpose continuous_id))
  have hpre : stiefelProj hr₂ ⁻¹' {V : Matrix (Fin (d₂ + 1)) (Fin r) ℝ | θ < |(U * Vᵀ) i j|} =
      orthogonalRowSphere j ⁻¹' B := by
    ext g
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, B, w,
      inner_embedStiefelRow_orthogonalRowSphere hr₂ U i j g]
  have hprob_eq : (stiefelHaarProb (d₂ + 1) r hr₂).real {V | θ < |(U * Vᵀ) i j|} =
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d₂ + 1)))).real B := by
    rw [Measure.real, stiefelHaarProb_def, Measure.map_apply (measurable_stiefelProj hr₂) hE_meas,
      hpre, ← Measure.map_apply (measurable_orthogonalRowSphere j) hB_meas,
      map_orthogonalRowSphere_orthogonalHaarProb, ← Measure.real]
  rw [hprob_eq]
  by_cases hd₂ : ((d₂ + 1 : ℕ) : ℝ) ≤ 80 * Real.log n
  · have hB_empty : B = ∅ := by
      ext u
      simp only [B, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hcs : |⟪w, (u : EuclideanSpace ℝ (Fin (d₂ + 1)))⟫| ≤ ‖w‖ := by
        simpa [norm_eq_of_mem_sphere u] using
          abs_real_inner_le_norm w (u : EuclideanSpace ℝ (Fin (d₂ + 1)))
      have hsq_le : ‖w‖ ^ 2 ≤ θ ^ 2 := by
        have hθ_sq : θ ^ 2 = μ₀ ^ 2 * ((r : ℝ) / ((n₁ : ℝ) * ((d₂ + 1 : ℕ) : ℝ))) := by
          dsimp [θ]
          rw [mul_pow, Real.sq_sqrt (by positivity)]
        rw [hθ_sq]
        have h1 : 1 ≤ μ₀ / ((d₂ + 1 : ℕ) : ℝ) := (one_le_div hd₂_pos).mpr hd₂
        calc ‖w‖ ^ 2 ≤ Vvar * 1 := by linarith
          _ ≤ Vvar * (μ₀ / ((d₂ + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left h1 hVvar_pos.le
          _ = μ₀ ^ 2 * ((r : ℝ) / ((n₁ : ℝ) * ((d₂ + 1 : ℕ) : ℝ))) := by dsimp [Vvar]; ring
      exact hcs.trans ((abs_le_of_sq_le_sq' hsq_le (by dsimp [θ]; positivity)).2)
    rw [hB_empty, measureReal_empty]
    have hn_pos : 0 < n := by linarith
    positivity
  · push Not at hd₂
    let γ := Measure.pi fun _ : Fin (d₂ + 1) ↦ gaussianReal (0 : ℝ) 1
    let f : (Fin (d₂ + 1) → ℝ) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 :=
      fun x ↦ TauCeti.sphereDirection (unitBasisZero d₂) (WithLp.toLp 2 x)
    have hf : Measurable f :=
      (TauCeti.measurable_sphereDirection _).comp (PiLp.continuous_toLp 2 _).measurable
    have hmap_γ : (TauCeti.Probability.uniformSphereMeasure
        (EuclideanSpace ℝ (Fin (d₂ + 1)))).real B = γ.real (f ⁻¹' B) := by
      rw [Measure.real, ← map_sphereDirection_pi_gaussianReal d₂,
        Measure.map_apply hf hB_meas, ← Measure.real]
    rw [hmap_γ]
    let t : ℝ := Real.sqrt (10 * Vvar * Real.log n)
    have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
    have hsub : f ⁻¹' B ⊆
        {x | ∑ m : Fin (d₂ + 1), x m ^ 2 ≤ ((d₂ + 1 : ℕ) : ℝ) / 2} ∪
        {x | t ≤ |∑ m : Fin (d₂ + 1), x m * w m|} := by
      intro x hx
      by_cases hlow : ∑ m : Fin (d₂ + 1), x m ^ 2 ≤ ((d₂ + 1 : ℕ) : ℝ) / 2
      · exact Or.inl hlow
      · refine Or.inr ?_
        push Not at hlow
        rw [Set.mem_ofPred_eq]
        refine le_of_not_gt fun hlt ↦ ?_
        have hnorm_sq : ‖WithLp.toLp 2 x‖ ^ 2 = ∑ m : Fin (d₂ + 1), x m ^ 2 :=
          EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)
        have hx_ne : WithLp.toLp 2 x ≠ 0 := fun h0 ↦ by
          rw [h0, norm_zero, zero_pow two_ne_zero] at hnorm_sq
          linarith
        have hinner : ⟪w, (f x : EuclideanSpace ℝ (Fin (d₂ + 1)))⟫ =
            (∑ m : Fin (d₂ + 1), x m * w m) / ‖WithLp.toLp 2 x‖ := by
          rw [show f x = TauCeti.sphereDirection (unitBasisZero d₂) (WithLp.toLp 2 x) from rfl,
            TauCeti.coe_sphereDirection_of_ne_zero _ hx_ne, NormedSpace.normalize,
            real_inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
            dotProduct, div_eq_inv_mul]
        have hxB : θ < |⟪w, (f x : EuclideanSpace ℝ (Fin (d₂ + 1)))⟫| := hx
        rw [hinner, abs_div, abs_norm] at hxB
        have hnorm_pos : 0 < ‖WithLp.toLp 2 x‖ := norm_pos_iff.mpr hx_ne
        have hmul_lt : θ * ‖WithLp.toLp 2 x‖ < t :=
          ((lt_div_iff₀ hnorm_pos).mp hxB).trans hlt
        have hsq_lt : θ ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 < t ^ 2 := by
          have h1 := pow_lt_pow_left₀ hmul_lt (by dsimp [θ]; positivity) two_ne_zero
          rwa [mul_pow] at h1
        have ht_sq : t ^ 2 = 10 * Vvar * Real.log n := Real.sq_sqrt (by positivity)
        have hθ_sq : θ ^ 2 = μ₀ ^ 2 * ((r : ℝ) / ((n₁ : ℝ) * ((d₂ + 1 : ℕ) : ℝ))) := by
          dsimp [θ]; rw [mul_pow, Real.sq_sqrt (by positivity)]
        rw [hnorm_sq, ht_sq, hθ_sq] at hsq_lt
        have hprod_ge : μ₀ ^ 2 * ((r : ℝ) / ((n₁ : ℝ) * ((d₂ + 1 : ℕ) : ℝ))) *
            (((d₂ + 1 : ℕ) : ℝ) / 2) ≤
              μ₀ ^ 2 * ((r : ℝ) / ((n₁ : ℝ) * ((d₂ + 1 : ℕ) : ℝ))) *
                (∑ m : Fin (d₂ + 1), x m ^ 2) :=
          mul_le_mul_of_nonneg_left hlow.le (by positivity)
        have halg : μ₀ ^ 2 * ((r : ℝ) / ((n₁ : ℝ) * ((d₂ + 1 : ℕ) : ℝ))) *
            (((d₂ + 1 : ℕ) : ℝ) / 2) = 40 * Vvar * Real.log n := by
          dsimp [Vvar, μ₀]
          field_simp
          ring
        have hpos_prod : 0 < Vvar * Real.log n := by positivity
        linarith
    have hgauss := pi_gaussianReal_abs_dotProduct_ge_le w hVvar_pos ht_nn hw_le
    have hexp_eq : -t ^ 2 / (2 * Vvar) = -5 * Real.log n := by
      have ht_sq : t ^ 2 = 10 * Vvar * Real.log n := Real.sq_sqrt (by positivity)
      rw [ht_sq]
      field_simp
      ring
    rw [hexp_eq, exp_neg_five_mul_log_eq_zpow (by linarith)] at hgauss
    calc γ.real (f ⁻¹' B)
        ≤ γ.real {x | ∑ m : Fin (d₂ + 1), x m ^ 2 ≤ ((d₂ + 1 : ℕ) : ℝ) / 2} +
            γ.real {x | t ≤ |∑ m : Fin (d₂ + 1), x m * w m|} :=
            (measureReal_mono hsub).trans (measureReal_union_le _ _)
      _ ≤ n ^ (-5 : ℤ) + 2 * n ^ (-5 : ℤ) :=
            add_le_add (pi_gaussianReal_sum_sq_le_half_le hn hd₂) hgauss
      _ = 3 * n ^ (-5 : ℤ) := by ring

private lemma measurableSet_goodJoint {n₁ n₂ r : ℕ} (U : Matrix (Fin n₁) (Fin r) ℝ) (μ₀ θ : ℝ) :
    MeasurableSet {V : Matrix (Fin n₂) (Fin r) ℝ |
      Vᵀ * V = 1 ∧ (∀ j : Fin n₂, (n₂ : ℝ) * (V * Vᵀ) j j ≤ μ₀ * (r : ℝ)) ∧
        ∀ (i : Fin n₁) (j : Fin n₂), |(U * Vᵀ) i j| ≤ θ} := by
  have heq : {V : Matrix (Fin n₂) (Fin r) ℝ |
      Vᵀ * V = 1 ∧ (∀ j : Fin n₂, (n₂ : ℝ) * (V * Vᵀ) j j ≤ μ₀ * (r : ℝ)) ∧
        ∀ (i : Fin n₁) (j : Fin n₂), |(U * Vᵀ) i j| ≤ θ} =
      {V | Vᵀ * V = 1 ∧ ∀ j : Fin n₂, (n₂ : ℝ) * (V * Vᵀ) j j ≤ μ₀ * (r : ℝ)} ∩
        ⋂ (i : Fin n₁) (j : Fin n₂), {V | |(U * Vᵀ) i j| ≤ θ} := by
    ext V; simp [and_assoc]
  rw [heq]
  exact (measurableSet_goodSubspace μ₀).inter <| IsClosed.measurableSet <|
    isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_le
      (continuous_abs.comp <| ((continuous_apply j).comp (continuous_apply i)).comp
        (continuous_const.matrix_mul (Continuous.matrix_transpose continuous_id))) continuous_const

private lemma stiefelHaarProb_goodJoint_ge {n₁ n₂ r : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (hr1 : 1 ≤ r) (hr₂ : r ≤ n₂) {n : ℝ} (hn : 2 ≤ n) (hn₁_le : (n₁ : ℝ) ≤ n)
    (hn₂_le : (n₂ : ℝ) ≤ n) {U : Matrix (Fin n₁) (Fin r) ℝ}
    (hU : ∀ i : Fin n₁, (n₁ : ℝ) * (U * Uᵀ) i i ≤ 80 * Real.log n * (r : ℝ)) :
    let μ₀ : ℝ := 80 * Real.log n
    let θ : ℝ := μ₀ * Real.sqrt ((r : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ)))
    1 - 5 * n ^ (-3 : ℤ) ≤
      (stiefelHaarProb n₂ r hr₂).real
        {V : Matrix (Fin n₂) (Fin r) ℝ |
          Vᵀ * V = 1 ∧ (∀ j : Fin n₂, (n₂ : ℝ) * (V * Vᵀ) j j ≤ μ₀ * (r : ℝ)) ∧
            ∀ (i : Fin n₁) (j : Fin n₂), |(U * Vᵀ) i j| ≤ θ} := by
  intro μ₀ θ
  obtain ⟨d₂, rfl⟩ := Nat.exists_eq_add_of_le' hn₂
  let P_V := stiefelHaarProb (d₂ + 1) r hr₂
  let GSub : Set (Matrix (Fin (d₂ + 1)) (Fin r) ℝ) :=
    {V | Vᵀ * V = 1 ∧ ∀ j : Fin (d₂ + 1), ((d₂ + 1 : ℕ) : ℝ) * (V * Vᵀ) j j ≤ μ₀ * (r : ℝ)}
  let GCross : Set (Matrix (Fin (d₂ + 1)) (Fin r) ℝ) :=
    {V | ∀ (i : Fin n₁) (j : Fin (d₂ + 1)), |(U * Vᵀ) i j| ≤ θ}
  have hBoth_eq : GSub ∩ GCross = {V : Matrix (Fin (d₂ + 1)) (Fin r) ℝ |
      Vᵀ * V = 1 ∧ (∀ j : Fin (d₂ + 1), ((d₂ + 1 : ℕ) : ℝ) * (V * Vᵀ) j j ≤ μ₀ * (r : ℝ)) ∧
        ∀ (i : Fin n₁) (j : Fin (d₂ + 1)), |(U * Vᵀ) i j| ≤ θ} := by
    ext V; simp [GSub, GCross, and_assoc]
  have hSub_meas : MeasurableSet GSub := measurableSet_goodSubspace μ₀
  have hBoth_meas : MeasurableSet (GSub ∩ GCross) := hBoth_eq ▸ measurableSet_goodJoint U μ₀ θ
  have hSub_compl : P_V.real GSubᶜ ≤ 2 * n ^ (-3 : ℤ) := by
    have hge := stiefelHaarProb_goodSubspace_ge hn₂ hr1 hr₂ hn hn₂_le
    have hsum : P_V.real GSub + P_V.real GSubᶜ = 1 := by
      rw [Measure.real, Measure.real, measure_compl hSub_meas (measure_ne_top _ _), measure_univ,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]; ring
    linarith
  have hCross_sub : GCrossᶜ ⊆
      ⋃ p : Fin n₁ × Fin (d₂ + 1), {V | θ < |(U * Vᵀ) p.1 p.2|} := by
    intro V hV
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq] at hV
    push Not at hV
    obtain ⟨i, j, hij⟩ := hV
    exact Set.mem_iUnion.mpr ⟨(i, j), hij⟩
  have hn_pos : 0 < n := by linarith
  have hCross_compl : P_V.real GCrossᶜ ≤ 3 * n ^ (-3 : ℤ) := by
    have hcard : ((n₁ : ℝ) * ((d₂ + 1 : ℕ) : ℝ)) ≤ n ^ 2 := by
      calc (n₁ : ℝ) * ((d₂ + 1 : ℕ) : ℝ) ≤ n * n :=
            mul_le_mul hn₁_le hn₂_le (by positivity) hn_pos.le
        _ = n ^ 2 := (sq n).symm
    calc P_V.real GCrossᶜ
        ≤ P_V.real (⋃ p : Fin n₁ × Fin (d₂ + 1), {V | θ < |(U * Vᵀ) p.1 p.2|}) :=
            measureReal_mono hCross_sub
      _ ≤ ∑ p : Fin n₁ × Fin (d₂ + 1), P_V.real {V | θ < |(U * Vᵀ) p.1 p.2|} :=
            measureReal_iUnion_fintype_le _
      _ ≤ ∑ _p : Fin n₁ × Fin (d₂ + 1), (3 * n ^ (-5 : ℤ)) :=
            Finset.sum_le_sum fun p _ ↦
              stiefelHaarProb_cross_entry_tail_le hn₁ hr1 hr₂ hn hU p.1 p.2
      _ = ((n₁ : ℝ) * ((d₂ + 1 : ℕ) : ℝ)) * (3 * n ^ (-5 : ℤ)) := by simp [mul_assoc]
      _ ≤ n ^ 2 * (3 * n ^ (-5 : ℤ)) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 3 * (n ^ (2 : ℤ) * n ^ (-5 : ℤ)) := by norm_cast; ring
      _ = 3 * n ^ (-3 : ℤ) := by rw [← zpow_add₀ hn_pos.ne']; norm_num
  have hBoth_compl : P_V.real (GSub ∩ GCross)ᶜ ≤ 5 * n ^ (-3 : ℤ) := by
    rw [Set.compl_inter]
    exact (measureReal_union_le _ _).trans (by linarith)
  have hsum : P_V.real (GSub ∩ GCross) + P_V.real (GSub ∩ GCross)ᶜ = 1 := by
    rw [Measure.real, Measure.real, measure_compl hBoth_meas (measure_ne_top _ _), measure_univ,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]; ring
  rw [← hBoth_eq]
  linarith

private lemma measureReal_prod_ge_one_sub_add {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Set (α × β)} (hS : MeasurableSet S) {G : Set α} (hG : MeasurableSet G)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hμ : 1 - δ₁ ≤ μ.real G)
    (hν : ∀ a ∈ G, 1 - δ₂ ≤ ν.real (Prod.mk a ⁻¹' S)) :
    1 - (δ₁ + δ₂) ≤ (μ.prod ν).real S := by
  by_cases h2 : 1 ≤ δ₂
  · exact (by linarith : 1 - (δ₁ + δ₂) ≤ 0).trans measureReal_nonneg
  · push Not at h2
    have h12_nn : 0 ≤ 1 - δ₂ := by linarith
    have hsec (a : α) (ha : a ∈ G) : ENNReal.ofReal (1 - δ₂) ≤ ν (Prod.mk a ⁻¹' S) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top ν (Prod.mk a ⁻¹' S))]
      exact ENNReal.ofReal_le_ofReal (hν a ha)
    have hprod_enn : ENNReal.ofReal (1 - δ₂) * μ G ≤ (μ.prod ν) S := by
      calc ENNReal.ofReal (1 - δ₂) * μ G
          = ∫⁻ _ in G, ENNReal.ofReal (1 - δ₂) ∂μ := by simp
        _ ≤ ∫⁻ a in G, ν (Prod.mk a ⁻¹' S) ∂μ :=
              lintegral_mono_ae (ae_restrict_of_forall_mem hG hsec)
        _ ≤ ∫⁻ a, ν (Prod.mk a ⁻¹' S) ∂μ := setLIntegral_le_lintegral G _
        _ = (μ.prod ν) S := (Measure.prod_apply hS).symm
    have hprod_real : (1 - δ₂) * μ.real G ≤ (μ.prod ν).real S := by
      have hm := ENNReal.toReal_mono (measure_ne_top (μ.prod ν) S) hprod_enn
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal h12_nn, ← Measure.real, ← Measure.real] at hm
    nlinarith

/-- **Candès–Recht Stiefel Haar coherence concentration** (Candès–Recht 2009, Lemma 2.2, proved
under standard Lean axioms): for `1 ≤ n₁, n₂`, `1 ≤ r`, `hr₁ : r ≤ n₁`, `hr₂ : r ≤ n₂`,
`2 ≤ max n₁ n₂`, and positive singular values `σ : Fin r → ℝ`, setting `n = (max n₁ n₂ : ℝ)`,
under `(U, V) ∼ stiefelHaarProb n₁ r hr₁ × stiefelHaarProb n₂ r hr₂`, the synthesized matrix
`U * diagonal σ * Vᵀ` simultaneously satisfies subspace coherence `(A0)` and joint coherence `(A1)`
with parameter `80 * log n` with probability at least `1 - 7 * n ^ (-3 : ℤ)`. -/
theorem stiefelHaarProb_prod_hasCoherence {n₁ n₂ r : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (hr1 : 1 ≤ r) (hr₁ : r ≤ n₁) (hr₂ : r ≤ n₂) (hn2 : 2 ≤ max n₁ n₂) {σ : Fin r → ℝ}
    (hσ : ∀ k, 0 < σ k) :
    let n : ℝ := (max n₁ n₂ : ℝ)
    let μ : ℝ := 80 * Real.log n
    1 - 7 * n ^ (-3 : ℤ) ≤
      ((stiefelHaarProb n₁ r hr₁).prod (stiefelHaarProb n₂ r hr₂)).real
        {p : Matrix (Fin n₁) (Fin r) ℝ × Matrix (Fin n₂) (Fin r) ℝ |
          (p.1 * Matrix.diagonal σ * p.2ᵀ).HasSubspaceCoherence r μ ∧
            (p.1 * Matrix.diagonal σ * p.2ᵀ).HasJointCoherence r μ} := by
  intro n μ
  have hn_cast : n = ((max n₁ n₂ : ℕ) : ℝ) := (Nat.cast_max n₁ n₂).symm
  have hn_ge2 : 2 ≤ n := hn_cast ▸ (by exact_mod_cast hn2)
  have hn_pos : 0 < n := by linarith
  have hlog_pos : 0 < Real.log n := lt_trans (by norm_num) (half_lt_log_of_two_le hn_ge2)
  have hμ_nn : 0 ≤ μ := by dsimp [μ]; positivity
  let θ : ℝ := μ * Real.sqrt ((r : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ)))
  let GU : Set (Matrix (Fin n₁) (Fin r) ℝ) :=
    {U | Uᵀ * U = 1 ∧ ∀ i : Fin n₁, (n₁ : ℝ) * (U * Uᵀ) i i ≤ μ * (r : ℝ)}
  let S : Set (Matrix (Fin n₁) (Fin r) ℝ × Matrix (Fin n₂) (Fin r) ℝ) :=
    {p | p.1 ∈ GU ∧ p.2ᵀ * p.2 = 1 ∧ (∀ j : Fin n₂, (n₂ : ℝ) * (p.2 * p.2ᵀ) j j ≤ μ * (r : ℝ)) ∧
      ∀ (i : Fin n₁) (j : Fin n₂), |(p.1 * p.2ᵀ) i j| ≤ θ}
  have hGU_meas : MeasurableSet GU := measurableSet_goodSubspace μ
  have hS_meas : MeasurableSet S := by
    have hS_eq : S = (Prod.fst ⁻¹' GU) ∩
        (Prod.snd ⁻¹' {V | Vᵀ * V = 1 ∧ ∀ j : Fin n₂, (n₂ : ℝ) * (V * Vᵀ) j j ≤ μ * (r : ℝ)}) ∩
        ⋂ (i : Fin n₁) (j : Fin n₂),
          {p | |∑ k : Fin r, p.1 i k * p.2 j k| ≤ θ} := by
      ext p; simp [S, GU, Matrix.mul_apply, and_assoc]
    rw [hS_eq]
    refine ((hGU_meas.preimage measurable_fst).inter
      ((measurableSet_goodSubspace μ).preimage measurable_snd)).inter ?_
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      measurableSet_le (continuous_abs.measurable.comp ?_) measurable_const
    exact Finset.measurable_sum _ fun k _ ↦
      measurable_fst.eval_matrix.mul measurable_snd.eval_matrix
  have hS_sub : S ⊆ {p : Matrix (Fin n₁) (Fin r) ℝ × Matrix (Fin n₂) (Fin r) ℝ |
      (p.1 * Matrix.diagonal σ * p.2ᵀ).HasSubspaceCoherence r μ ∧
        (p.1 * Matrix.diagonal σ * p.2ᵀ).HasJointCoherence r μ} := by
    rintro ⟨U, V⟩ ⟨⟨hU_orth, hU_row⟩, hV_orth, hV_row, hUV⟩
    have hsvd : IsPosCompactSVD U σ V (U * Matrix.diagonal σ * Vᵀ) :=
      ⟨hU_orth, hV_orth, hσ, rfl⟩
    exact ⟨hsvd.hasSubspaceCoherence_iff.mpr ⟨hμ_nn, hU_row, hV_row⟩,
      hsvd.hasJointCoherence_iff.mpr ⟨hμ_nn, hUV⟩⟩
  have hprod_ge := measureReal_prod_ge_one_sub_add (μ := stiefelHaarProb n₁ r hr₁)
    (ν := stiefelHaarProb n₂ r hr₂) hS_meas hGU_meas (δ₁ := 2 * n ^ (-3 : ℤ))
    (δ₂ := 5 * n ^ (-3 : ℤ)) (by positivity) (by positivity)
    (stiefelHaarProb_goodSubspace_ge hn₁ hr1 hr₁ hn_ge2 (le_max_left _ _))
    (fun U hU ↦ by
      have hsec : Prod.mk U ⁻¹' S = {V | Vᵀ * V = 1 ∧
          (∀ j : Fin n₂, (n₂ : ℝ) * (V * Vᵀ) j j ≤ μ * (r : ℝ)) ∧
          ∀ (i : Fin n₁) (j : Fin n₂), |(U * Vᵀ) i j| ≤ θ} := by
        ext V; simp [S, hU]
      rw [hsec]
      exact stiefelHaarProb_goodJoint_ge hn₁ hn₂ hr1 hr₂ hn_ge2 (le_max_left _ _)
        (le_max_right _ _) hU.2)
  exact (by ring_nf : 1 - 7 * n ^ (-3 : ℤ) =
    1 - (2 * n ^ (-3 : ℤ) + 5 * n ^ (-3 : ℤ))).trans_le
      (hprod_ge.trans (measureReal_mono hS_sub))

/-- **Existence of logarithmically coherent matrices of arbitrary rank** (proved under standard Lean
axioms via `stiefelHaarProb_prod_hasCoherence`): for all `1 ≤ n₁, n₂`, `1 ≤ r ≤ min n₁ n₂`, and
`2 ≤ max n₁ n₂`, there exists a rank-`r` matrix `M : Matrix (Fin n₁) (Fin n₂) ℝ` satisfying both
`HasSubspaceCoherence r (80 * log (max n₁ n₂))` and `HasJointCoherence r (80 * log (max n₁ n₂))`. -/
theorem exists_hasCoherence_log {n₁ n₂ r : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (hr1 : 1 ≤ r) (hrmin : r ≤ min n₁ n₂) (hn2 : 2 ≤ max n₁ n₂) :
    let μ : ℝ := 80 * Real.log (max n₁ n₂ : ℝ)
    ∃ M : Matrix (Fin n₁) (Fin n₂) ℝ,
      M.rank = r ∧ M.HasSubspaceCoherence r μ ∧ M.HasJointCoherence r μ := by
  intro μ
  have hr₁ : r ≤ n₁ := hrmin.trans (min_le_left n₁ n₂)
  have hr₂ : r ≤ n₂ := hrmin.trans (min_le_right n₁ n₂)
  let σ : Fin r → ℝ := fun _ ↦ 1
  have hprob := stiefelHaarProb_prod_hasCoherence hn₁ hn₂ hr1 hr₁ hr₂ hn2
    (σ := σ) (fun _ ↦ zero_lt_one)
  dsimp only at hprob
  have hn_ge2 : (2 : ℝ) ≤ (max n₁ n₂ : ℝ) := by
    rw [← Nat.cast_max]; exact_mod_cast hn2
  have hzpow_le : (max n₁ n₂ : ℝ) ^ (-3 : ℤ) ≤ 1 / 8 := by
    have hpow : (8 : ℝ) ≤ (max n₁ n₂ : ℝ) ^ 3 := by
      nlinarith [sq_nonneg ((max n₁ n₂ : ℝ) - 2)]
    rw [show (max n₁ n₂ : ℝ) ^ (-3 : ℤ) = ((max n₁ n₂ : ℝ) ^ 3)⁻¹ by simp]
    exact (inv_le_comm₀ (by positivity) (by positivity)).mpr (by linarith)
  have hpos : 0 < 1 - 7 * (max n₁ n₂ : ℝ) ^ (-3 : ℤ) := by linarith
  have hne : {p : Matrix (Fin n₁) (Fin r) ℝ × Matrix (Fin n₂) (Fin r) ℝ |
      (p.1 * Matrix.diagonal σ * p.2ᵀ).HasSubspaceCoherence r μ ∧
        (p.1 * Matrix.diagonal σ * p.2ᵀ).HasJointCoherence r μ}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hprob
    linarith
  obtain ⟨⟨U, V⟩, hsub, hjoint⟩ := hne
  exact ⟨U * Matrix.diagonal σ * Vᵀ, hsub.rank_eq, hsub, hjoint⟩

end StiefelHaarCoherence

/-! ### 3. Candès–Recht Random Orthogonal Model Matrix Completion Theorem -/

/-- **Candès–Recht Random Orthogonal Model matrix completion** (Candès–Recht 2009, Thm. 1.1,
derived under standard Lean axioms from `candes_recht_incoherent_matrix_completion` and
`stiefelHaarProb_prod_hasCoherence`):
there exist universal constants `C, c > 0` such that under independent Stiefel Haar frames `(U, V)`
and uniform fixed-size sampling `Ω` (`randomOrthogonalMeasure n₁ n₂ r m hr₁ hr₂`, `1 ≤ n₁, n₂`,
`r ≤ min n₁ n₂`, `m ≤ n₁ * n₂`) with positive singular values `σ : Fin r → ℝ`, setting
`n = max n₁ n₂`, unique nuclear-norm completion recovery of `U * diagonal σ * Vᵀ` holds with
probability at least `1 - c * n ^ (-3 : ℤ)` whenever `m ≥ C * n ^ (5 / 4) * r * log n`, and also
whenever `r ≤ n ^ (1 / 5)` and `m ≥ C * n ^ (6 / 5) * r * log n`. -/
theorem candes_recht_random_orthogonal_matrix_completion :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
      ∀ {n₁ n₂ r m : ℕ}, 1 ≤ n₁ → 1 ≤ n₂ → ∀ (hr₁ : r ≤ n₁) (hr₂ : r ≤ n₂),
        m ≤ n₁ * n₂ → ∀ {σ : Fin r → ℝ}, (∀ k, 0 < σ k) →
          let n : ℝ := (max n₁ n₂ : ℝ)
          let ev : Set (Matrix (Fin n₁) (Fin r) ℝ × Matrix (Fin n₂) (Fin r) ℝ ×
              Finset (Fin n₁ × Fin n₂)) :=
            {p | ∀ X, IsNuclearCompletionMinimizer (p.2.2 : Set (Fin n₁ × Fin n₂))
              (p.1 * Matrix.diagonal σ * p.2.1ᵀ) X ↔ X = p.1 * Matrix.diagonal σ * p.2.1ᵀ}
          (C * n ^ (5 / 4 : ℝ) * (r : ℝ) * Real.log n ≤ (m : ℝ) →
            1 - c * n ^ (-3 : ℤ) ≤ (randomOrthogonalMeasure n₁ n₂ r m hr₁ hr₂).real ev) ∧
          ((r : ℝ) ≤ n ^ (1 / 5 : ℝ) →
            C * n ^ (6 / 5 : ℝ) * (r : ℝ) * Real.log n ≤ (m : ℝ) →
            1 - c * n ^ (-3 : ℤ) ≤ (randomOrthogonalMeasure n₁ n₂ r m hr₁ hr₂).real ev) := by
  obtain ⟨C₀, c₀, hC₀, hc₀, hinc⟩ := candes_recht_incoherent_matrix_completion
  let C : ℝ := 6400 * 3375 * C₀
  let c : ℝ := max (7 + c₀) 1
  refine ⟨C, c, by positivity, by positivity,
    fun {n₁ n₂ r m} hn₁ hn₂ hr₁ hr₂ hm {σ} hσ ↦ ?_⟩
  intro n ev
  have hn_ge_one : 1 ≤ max n₁ n₂ := hn₁.trans (le_max_left n₁ n₂)
  have hn_cast : n = ((max n₁ n₂ : ℕ) : ℝ) := (Nat.cast_max n₁ n₂).symm
  have hn_one : (1 : ℝ) ≤ n := hn_cast ▸ Nat.one_le_cast.mpr hn_ge_one
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one hn_one
  have h65 : C * n ^ (6 / 5 : ℝ) * (r : ℝ) * Real.log n ≤ (m : ℝ) →
      1 - c * n ^ (-3 : ℤ) ≤ (randomOrthogonalMeasure n₁ n₂ r m hr₁ hr₂).real ev := by
    intro hsample
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · have hzero := randomOrthogonalMeasure_real_unique_zero (n₁ := n₁) (n₂ := n₂) hm σ
      have hprob_eq : (randomOrthogonalMeasure n₁ n₂ 0 m hr₁ hr₂).real ev = 1 := hzero
      rw [hprob_eq]
      have hc_pos : 0 ≤ c * n ^ (-3 : ℤ) := by positivity
      linarith
    · by_cases hn2 : 2 ≤ max n₁ n₂
      · have hn_ge2 : 2 ≤ n := hn_cast ▸ (by exact_mod_cast hn2)
        have hlog : (1 / 2 : ℝ) < Real.log n := half_lt_log_of_two_le hn_ge2
        let μ₀ : ℝ := 80 * Real.log n
        have hμ₀_one : 1 ≤ μ₀ := by dsimp [μ₀]; linarith
        have hmax_μ : max μ₀ (μ₀ ^ 2) = 6400 * (Real.log n) ^ 2 := by
          rw [max_eq_right (by nlinarith)]
          dsimp [μ₀]; ring
        have hrpow_eq : n * n ^ (1 / 5 : ℝ) = n ^ (6 / 5 : ℝ) := by
          calc n * n ^ (1 / 5 : ℝ) = n ^ (1 : ℝ) * n ^ (1 / 5 : ℝ) := by rw [Real.rpow_one]
            _ = n ^ (6 / 5 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
        have hsample_inc : C₀ * max μ₀ (μ₀ ^ 2) * n * (r : ℝ) * (Real.log n) ^ 2 ≤ (m : ℝ) := by
          calc C₀ * max μ₀ (μ₀ ^ 2) * n * (r : ℝ) * (Real.log n) ^ 2
              = 6400 * C₀ * n * (r : ℝ) * (Real.log n) ^ 4 := by rw [hmax_μ]; ring
            _ ≤ 6400 * C₀ * n * (r : ℝ) * (3375 * n ^ (1 / 5 : ℝ) * Real.log n) :=
                mul_le_mul_of_nonneg_left (log_pow_four_le_rpow_one_fifth_mul_log hn_one)
                  (by positivity)
            _ = C * (n * n ^ (1 / 5 : ℝ)) * (r : ℝ) * Real.log n := by dsimp [C]; ring
            _ = C * n ^ (6 / 5 : ℝ) * (r : ℝ) * Real.log n := by rw [hrpow_eq]
            _ ≤ (m : ℝ) := hsample
        let _ := isProbabilityMeasure_uniformSampleMeasure hm
        let GU : Set (Matrix (Fin n₁) (Fin r) ℝ) :=
          {U | Uᵀ * U = 1 ∧ ∀ i : Fin n₁, (n₁ : ℝ) * (U * Uᵀ) i i ≤ μ₀ * (r : ℝ)}
        let θ : ℝ := μ₀ * Real.sqrt ((r : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ)))
        have hev_meas : MeasurableSet ev := measurableSet_randomOrthogonalRecoveryEvent σ
        have hinner_ge (U : Matrix (Fin n₁) (Fin r) ℝ) (hU : U ∈ GU) :
            1 - (5 + c₀) * n ^ (-3 : ℤ) ≤
              ((stiefelHaarProb n₂ r hr₂).prod (uniformSampleMeasure n₁ n₂ m)).real
                (Prod.mk U ⁻¹' ev) := by
          let GV : Set (Matrix (Fin n₂) (Fin r) ℝ) :=
            {V | Vᵀ * V = 1 ∧ (∀ j : Fin n₂, (n₂ : ℝ) * (V * Vᵀ) j j ≤ μ₀ * (r : ℝ)) ∧
              ∀ (i : Fin n₁) (j : Fin n₂), |(U * Vᵀ) i j| ≤ θ}
          have hsec_meas : MeasurableSet (Prod.mk U ⁻¹' ev) :=
            hev_meas.preimage (measurable_const.prodMk measurable_id)
          have hGV_meas : MeasurableSet GV := measurableSet_goodJoint U μ₀ θ
          have hprod_V := measureReal_prod_ge_one_sub_add
            (μ := stiefelHaarProb n₂ r hr₂) (ν := uniformSampleMeasure n₁ n₂ m)
            hsec_meas hGV_meas (δ₁ := 5 * n ^ (-3 : ℤ)) (δ₂ := c₀ * n ^ (-3 : ℤ))
            (by positivity) (by positivity)
            (stiefelHaarProb_goodJoint_ge hn₁ hn₂ hr_pos hr₂ hn_ge2 (le_max_left _ _)
              (le_max_right _ _) hU.2)
            (fun V hV ↦ by
              have hsvd : IsPosCompactSVD U σ V (U * Matrix.diagonal σ * Vᵀ) :=
                ⟨hU.1, hV.1, hσ, rfl⟩
              have hsub : (U * Matrix.diagonal σ * Vᵀ).HasSubspaceCoherence r μ₀ :=
                hsvd.hasSubspaceCoherence_iff.mpr ⟨by positivity, hU.2, hV.2.1⟩
              have hjoint : (U * Matrix.diagonal σ * Vᵀ).HasJointCoherence r μ₀ :=
                hsvd.hasJointCoherence_iff.mpr ⟨by positivity, hV.2.2⟩
              exact hinc hn₁ hn₂ hr_pos (le_min hr₁ hr₂) hn2 hm hsub hjoint hsample_inc)
          exact (by ring_nf : 1 - (5 + c₀) * n ^ (-3 : ℤ) =
            1 - (5 * n ^ (-3 : ℤ) + c₀ * n ^ (-3 : ℤ))).trans_le hprod_V
        have houter := measureReal_prod_ge_one_sub_add
          (μ := stiefelHaarProb n₁ r hr₁)
          (ν := (stiefelHaarProb n₂ r hr₂).prod (uniformSampleMeasure n₁ n₂ m))
          hev_meas (measurableSet_goodSubspace μ₀) (δ₁ := 2 * n ^ (-3 : ℤ))
          (δ₂ := (5 + c₀) * n ^ (-3 : ℤ)) (by positivity) (by positivity)
          (stiefelHaarProb_goodSubspace_ge hn₁ hr_pos hr₁ hn_ge2 (le_max_left _ _)) hinner_ge
        rw [randomOrthogonalMeasure_def]
        have hc_le : 1 - c * n ^ (-3 : ℤ) ≤ 1 - (2 * n ^ (-3 : ℤ) + (5 + c₀) * n ^ (-3 : ℤ)) := by
          have hz_nn : 0 ≤ n ^ (-3 : ℤ) := zpow_nonneg hn_pos.le _
          nlinarith [le_max_left (7 + c₀) 1]
        exact hc_le.trans houter
      · have hn_eq_one : max n₁ n₂ = 1 := by omega
        have hn_real : n = 1 := by rw [hn_cast, hn_eq_one, Nat.cast_one]
        have h1 : 1 - c * n ^ (-3 : ℤ) ≤ 0 := by
          rw [hn_real]; dsimp [c]; norm_num
        exact h1.trans ENNReal.toReal_nonneg
  refine ⟨fun h54 ↦ h65 (le_trans ?_ h54), fun _ h65_in ↦ h65 h65_in⟩
  have hrpow_le : n ^ (6 / 5 : ℝ) ≤ n ^ (5 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn_one (by norm_num)
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg hn_one
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrpow_le (by positivity)) (Nat.cast_nonneg r)) hlog_nn

/-! ### 4. Additional Corollaries (under standard Lean axioms) of the Completion Pillar -/

/-- **Subspace-only coherence completion** (`(A0)` alone): by Cauchy–Schwarz
(`HasSubspaceCoherence.hasJointCoherence_mul_sqrt`), subspace coherence `HasSubspaceCoherence r μ₀`
alone implies unique nuclear-norm recovery with probability at least `1 - c * n ^ (-3 : ℤ)` once
`m ≥ C * μ₀ ^ 2 * n * r ^ 2 * (log n) ^ 2`. -/
theorem candes_recht_subspace_coherence_matrix_completion :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
      ∀ {n₁ n₂ r m : ℕ}, 1 ≤ n₁ → 1 ≤ n₂ → 1 ≤ r → r ≤ min n₁ n₂ →
        2 ≤ max n₁ n₂ → m ≤ n₁ * n₂ →
        ∀ {M : Matrix (Fin n₁) (Fin n₂) ℝ} {μ₀ : ℝ},
          M.HasSubspaceCoherence r μ₀ →
          C * μ₀ ^ 2 * (max n₁ n₂ : ℝ) * (r : ℝ) ^ 2 *
            (Real.log (max n₁ n₂ : ℝ)) ^ 2 ≤ (m : ℝ) →
          1 - c * (max n₁ n₂ : ℝ) ^ (-3 : ℤ) ≤
            (uniformSampleMeasure n₁ n₂ m).real
              {Ω : Finset (Fin n₁ × Fin n₂) |
                ∀ X, IsNuclearCompletionMinimizer (Ω : Set (Fin n₁ × Fin n₂)) M X ↔ X = M} := by
  obtain ⟨C, c, hC, hc, hmain⟩ := candes_recht_incoherent_matrix_completion
  refine ⟨C, c, hC, hc, fun {n₁ n₂ r m} hn₁ hn₂ hr hrmin hn2 hm {M μ₀} hμ₀ hsample ↦ ?_⟩
  have h1μ : 1 ≤ μ₀ := hμ₀.one_le hn₁ hr
  have h1r : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr
  have hmax : max μ₀ ((μ₀ * Real.sqrt (r : ℝ)) ^ 2) = μ₀ ^ 2 * (r : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
    exact max_eq_right (by nlinarith)
  refine hmain hn₁ hn₂ hr hrmin hn2 hm hμ₀ hμ₀.hasJointCoherence_mul_sqrt ?_
  calc C * max μ₀ ((μ₀ * Real.sqrt (r : ℝ)) ^ 2) * (max n₁ n₂ : ℝ) * (r : ℝ) *
        (Real.log (max n₁ n₂ : ℝ)) ^ 2
      = C * μ₀ ^ 2 * (max n₁ n₂ : ℝ) * (r : ℝ) ^ 2 * (Real.log (max n₁ n₂ : ℝ)) ^ 2 := by
          rw [hmax]; ring
    _ ≤ (m : ℝ) := hsample

/-- **Candès–Recht polynomial-exponent incoherent bounds** (`n^{6/5} r log n` and `n^{5/4} r log n`,
Candès–Recht 2009, Thm. 1.3): derived under standard Lean axioms from
`candes_recht_incoherent_matrix_completion` across
all `1 ≤ n₁, n₂` using `(log n)² ≤ 5 n^{1/5} log n` and `n^{6/5} ≤ n^{5/4}`. -/
theorem candes_recht_incoherent_matrix_completion_rpow :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
      ∀ {n₁ n₂ r m : ℕ}, 1 ≤ n₁ → 1 ≤ n₂ → 1 ≤ r → r ≤ min n₁ n₂ → m ≤ n₁ * n₂ →
        ∀ {M : Matrix (Fin n₁) (Fin n₂) ℝ} {μ₀ μ₁ : ℝ},
          M.HasSubspaceCoherence r μ₀ → M.HasJointCoherence r μ₁ →
          let n : ℝ := (max n₁ n₂ : ℝ)
          let ev : Set (Finset (Fin n₁ × Fin n₂)) :=
            {Ω | ∀ X, IsNuclearCompletionMinimizer (Ω : Set (Fin n₁ × Fin n₂)) M X ↔ X = M}
          (C * max μ₀ (μ₁ ^ 2) * n ^ (6 / 5 : ℝ) * (r : ℝ) * Real.log n ≤ (m : ℝ) →
            1 - c * n ^ (-3 : ℤ) ≤ (uniformSampleMeasure n₁ n₂ m).real ev) ∧
          (C * max μ₀ (μ₁ ^ 2) * n ^ (5 / 4 : ℝ) * (r : ℝ) * Real.log n ≤ (m : ℝ) →
            1 - c * n ^ (-3 : ℤ) ≤ (uniformSampleMeasure n₁ n₂ m).real ev) := by
  obtain ⟨C₀, c₀, hC₀, hc₀, hmain⟩ := candes_recht_incoherent_matrix_completion
  refine ⟨5 * C₀, max c₀ 1, by positivity, by positivity,
    fun {n₁ n₂ r m} hn₁ hn₂ hr hrmin hm {M μ₀ μ₁} hμ₀ hμ₁ ↦ ?_⟩
  intro n ev
  have hn_ge_one : 1 ≤ max n₁ n₂ := hn₁.trans (le_max_left n₁ n₂)
  have hn_cast : n = ((max n₁ n₂ : ℕ) : ℝ) := (Nat.cast_max n₁ n₂).symm
  have hn_one : (1 : ℝ) ≤ n := hn_cast ▸ Nat.one_le_cast.mpr hn_ge_one
  have h65 : 5 * C₀ * max μ₀ (μ₁ ^ 2) * n ^ (6 / 5 : ℝ) * (r : ℝ) * Real.log n ≤ (m : ℝ) →
      1 - max c₀ 1 * n ^ (-3 : ℤ) ≤ (uniformSampleMeasure n₁ n₂ m).real ev := by
    intro hsample
    by_cases hn2 : 2 ≤ max n₁ n₂
    · have hn_pos : 0 < n := hn_cast ▸ Nat.cast_pos.mpr hn_ge_one
      have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg hn_one
      have hy_pos : 0 < n ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hn_pos _
      have hlog_le : Real.log n ≤ 5 * n ^ (1 / 5 : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos hy_pos
        rw [Real.log_rpow hn_pos] at h1
        linarith
      have hlog_sq : (Real.log n) ^ 2 ≤ 5 * n ^ (1 / 5 : ℝ) * Real.log n := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hlog_le hlog_nn
      have hrpow_eq : n * n ^ (1 / 5 : ℝ) = n ^ (6 / 5 : ℝ) := by
        calc n * n ^ (1 / 5 : ℝ) = n ^ (1 : ℝ) * n ^ (1 / 5 : ℝ) := by rw [Real.rpow_one]
          _ = n ^ (6 / 5 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      have hμ_nn : 0 ≤ max μ₀ (μ₁ ^ 2) := le_max_of_le_right (sq_nonneg μ₁)
      have hbound : C₀ * max μ₀ (μ₁ ^ 2) * n * (r : ℝ) * (Real.log n) ^ 2 ≤ (m : ℝ) := by
        calc C₀ * max μ₀ (μ₁ ^ 2) * n * (r : ℝ) * (Real.log n) ^ 2
            ≤ C₀ * max μ₀ (μ₁ ^ 2) * n * (r : ℝ) * (5 * n ^ (1 / 5 : ℝ) * Real.log n) :=
                mul_le_mul_of_nonneg_left hlog_sq (by positivity)
          _ = 5 * C₀ * max μ₀ (μ₁ ^ 2) * (n * n ^ (1 / 5 : ℝ)) * (r : ℝ) * Real.log n := by ring
          _ = 5 * C₀ * max μ₀ (μ₁ ^ 2) * n ^ (6 / 5 : ℝ) * (r : ℝ) * Real.log n := by
                rw [hrpow_eq]
          _ ≤ (m : ℝ) := hsample
      have hc_le : 1 - max c₀ 1 * n ^ (-3 : ℤ) ≤ 1 - c₀ * n ^ (-3 : ℤ) := by
        have hz_nn : 0 ≤ n ^ (-3 : ℤ) := zpow_nonneg hn_pos.le _
        nlinarith [le_max_left c₀ 1]
      exact hc_le.trans (hmain hn₁ hn₂ hr hrmin hn2 hm hμ₀ hμ₁ hbound)
    · have hn_eq_one : max n₁ n₂ = 1 := by omega
      have hn_real : n = 1 := by rw [hn_cast, hn_eq_one, Nat.cast_one]
      have h1 : 1 - max c₀ 1 * n ^ (-3 : ℤ) ≤ 0 := by rw [hn_real]; norm_num
      exact h1.trans ENNReal.toReal_nonneg
  refine ⟨h65, fun h54 ↦ h65 (le_trans ?_ h54)⟩
  have hrpow_le : n ^ (6 / 5 : ℝ) ≤ n ^ (5 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn_one (by norm_num)
  have hμ_nn : 0 ≤ max μ₀ (μ₁ ^ 2) := le_max_of_le_right (sq_nonneg μ₁)
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg hn_one
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrpow_le (by positivity)) (Nat.cast_nonneg r)) hlog_nn

/-- **Rank-one outer-product form of the Random Orthogonal Model** (Candès–Recht 2009, Thm. 1.1):
equivalent formulation of `candes_recht_random_orthogonal_matrix_completion` writing the synthesized
matrix as `∑ k : Fin r, σ k • Matrix.vecMulVec (fun i ↦ U i k) (fun j ↦ V j k)`. -/
theorem candes_recht_random_orthogonal_vecMulVec :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
      ∀ {n₁ n₂ r m : ℕ}, 1 ≤ n₁ → 1 ≤ n₂ → ∀ (hr₁ : r ≤ n₁) (hr₂ : r ≤ n₂),
        m ≤ n₁ * n₂ → ∀ {σ : Fin r → ℝ}, (∀ k, 0 < σ k) →
          let n : ℝ := (max n₁ n₂ : ℝ)
          let M : Matrix (Fin n₁) (Fin r) ℝ → Matrix (Fin n₂) (Fin r) ℝ →
              Matrix (Fin n₁) (Fin n₂) ℝ :=
            fun U V ↦ ∑ k : Fin r, σ k • Matrix.vecMulVec (fun i ↦ U i k) (fun j ↦ V j k)
          let ev : Set (Matrix (Fin n₁) (Fin r) ℝ × Matrix (Fin n₂) (Fin r) ℝ ×
              Finset (Fin n₁ × Fin n₂)) :=
            {p | ∀ X, IsNuclearCompletionMinimizer (p.2.2 : Set (Fin n₁ × Fin n₂))
              (M p.1 p.2.1) X ↔ X = M p.1 p.2.1}
          (C * n ^ (5 / 4 : ℝ) * (r : ℝ) * Real.log n ≤ (m : ℝ) →
            1 - c * n ^ (-3 : ℤ) ≤ (randomOrthogonalMeasure n₁ n₂ r m hr₁ hr₂).real ev) ∧
          ((r : ℝ) ≤ n ^ (1 / 5 : ℝ) →
            C * n ^ (6 / 5 : ℝ) * (r : ℝ) * Real.log n ≤ (m : ℝ) →
            1 - c * n ^ (-3 : ℤ) ≤ (randomOrthogonalMeasure n₁ n₂ r m hr₁ hr₂).real ev) := by
  obtain ⟨C, c, hC, hc, hrom⟩ := candes_recht_random_orthogonal_matrix_completion
  refine ⟨C, c, hC, hc, fun {n₁ n₂ r m} hn₁ hn₂ hr₁ hr₂ hm {σ} hσ ↦ ?_⟩
  have hM_eq (U : Matrix (Fin n₁) (Fin r) ℝ) (V : Matrix (Fin n₂) (Fin r) ℝ) :
      (∑ k : Fin r, σ k • Matrix.vecMulVec (fun i ↦ U i k) (fun j ↦ V j k)) =
        U * Matrix.diagonal σ * Vᵀ :=
    (CompactSVD.eval_eq_sum_vecMulVec ⟨U, σ, V⟩).symm.trans (CompactSVD.eval_def ⟨U, σ, V⟩)
  simpa only [hM_eq] using hrom hn₁ hn₂ hr₁ hr₂ hm hσ

/-- **Abstract probability-space transfer for the Random Orthogonal Model**: on any probability
space `(S, P)` carrying mutually independent random variables `(U, V, Ω)` with marginal laws
`stiefelHaarProb n₁ r hr₁`, `stiefelHaarProb n₂ r hr₂`, and `uniformSampleMeasure n₁ n₂ m`, unique
nuclear-norm completion recovery of `U s * diagonal σ * (V s)ᵀ` holds with probability at least
`1 - c * n ^ (-3 : ℤ)` under either sample regime of
`candes_recht_random_orthogonal_matrix_completion`. -/
theorem candes_recht_random_orthogonal_probSpace :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
      ∀ {S : Type*} [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
        {n₁ n₂ r m : ℕ}, 1 ≤ n₁ → 1 ≤ n₂ → ∀ (hr₁ : r ≤ n₁) (hr₂ : r ≤ n₂),
        m ≤ n₁ * n₂ → ∀ {σ : Fin r → ℝ}, (∀ k, 0 < σ k) →
        ∀ {U : S → Matrix (Fin n₁) (Fin r) ℝ} {V : S → Matrix (Fin n₂) (Fin r) ℝ}
          {Ω : S → Finset (Fin n₁ × Fin n₂)},
          Measurable U → Measurable V → Measurable Ω →
          P.map U = stiefelHaarProb n₁ r hr₁ →
          P.map V = stiefelHaarProb n₂ r hr₂ →
          P.map Ω = uniformSampleMeasure n₁ n₂ m →
          IndepFun V Ω P → IndepFun U (fun s ↦ (V s, Ω s)) P →
          let n : ℝ := (max n₁ n₂ : ℝ)
          let evS : Set S :=
            {s | ∀ X, IsNuclearCompletionMinimizer (Ω s : Set (Fin n₁ × Fin n₂))
              (U s * Matrix.diagonal σ * (V s)ᵀ) X ↔ X = U s * Matrix.diagonal σ * (V s)ᵀ}
          (C * n ^ (5 / 4 : ℝ) * (r : ℝ) * Real.log n ≤ (m : ℝ) →
            1 - c * n ^ (-3 : ℤ) ≤ P.real evS) ∧
          ((r : ℝ) ≤ n ^ (1 / 5 : ℝ) →
            C * n ^ (6 / 5 : ℝ) * (r : ℝ) * Real.log n ≤ (m : ℝ) →
            1 - c * n ^ (-3 : ℤ) ≤ P.real evS) := by
  obtain ⟨C, c, hC, hc, hrom⟩ := candes_recht_random_orthogonal_matrix_completion
  refine ⟨C, c, hC, hc, fun {S _} P _ {n₁ n₂ r m} hn₁ hn₂ hr₁ hr₂ hm {σ} hσ
    {U V Ω} hUm hVm hΩm hU_law hV_law hΩ_law hindVΩ hindU ↦ ?_⟩
  intro n evS
  have hmap : P.map (fun s ↦ (U s, V s, Ω s)) = randomOrthogonalMeasure n₁ n₂ r m hr₁ hr₂ := by
    rw [hindU.map_prod_eq_prod_map_map hUm.aemeasurable (hVm.prodMk hΩm).aemeasurable,
      hindVΩ.map_prod_eq_prod_map_map hVm.aemeasurable hΩm.aemeasurable,
      hU_law, hV_law, hΩ_law, randomOrthogonalMeasure_def]
  have heq_prob : P.real evS = (randomOrthogonalMeasure n₁ n₂ r m hr₁ hr₂).real
      {p | ∀ X, IsNuclearCompletionMinimizer (p.2.2 : Set (Fin n₁ × Fin n₂))
        (p.1 * Matrix.diagonal σ * p.2.1ᵀ) X ↔ X = p.1 * Matrix.diagonal σ * p.2.1ᵀ} := by
    rw [Measure.real, Measure.real, ← hmap,
      Measure.map_apply (hUm.prodMk (hVm.prodMk hΩm))
        (measurableSet_randomOrthogonalRecoveryEvent σ)]
    rfl
  rw [heq_prob]
  exact hrom hn₁ hn₂ hr₁ hr₂ hm hσ

end Matrix
