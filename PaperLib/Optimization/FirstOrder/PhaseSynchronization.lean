module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Phase Synchronization, Wigner Noise Law, and Generalized Power Method Fixed Points

Foundations of complex unit-torus phase synchronization, the proper complex Hermitian Wigner noise
model, maximum-likelihood reformulation, and the generalized power method (GPM) fixed-point
theorem:

1. **Complex unit torus, torus projection, and phase-invariant distance**:
   `Optimization.complexUnitTorus`, `Optimization.torusProj`, `Optimization.phaseSyncDist`,
   compactness and norm identities, global phase equivariance, and exact noiseless phase
   synchronization recovery up to a unit global phase.
2. **Proper complex Hermitian Wigner noise law and leave-one-out matrices**:
   `Optimization.properComplexWignerMeasure`, probability/Dirac specializations, almost-sure
   Hermitianness and zero diagonal, off-diagonal second moments, `Optimization.zeroRowCol`, and
   leave-one-out column independence.
3. **Maximum-likelihood equivalence and GPM fixed-point theorem**:
   Exact equivalence between least-squares matrix-fit minimization and Hermitian quadratic-form
   maximization over `Optimization.complexUnitTorus`, MLE existence, `Optimization.gpmStep` and
   `Optimization.gpmIter`, fixed-point stability of every global maximizer when
   $\mathrm{Re}(C_{k,k}) > 0$, and negative-diagonal sharpness counterexample.

## Main declarations

- `Optimization.complexUnitTorus`, `Optimization.torusProj`, `Optimization.phaseSyncDist`,
  `Optimization.noiseless_phaseSync_col_eq`, `Optimization.noiseless_phaseSync_recovery`.
- `Optimization.StrictUpperFin`, `Optimization.hermitianOfStrictUpper`,
  `Optimization.properComplexWignerMeasure`,
  `Optimization.isProbabilityMeasure_properComplexWignerMeasure`,
  `Optimization.properComplexWignerMeasure_zero`,
  `Optimization.ae_isHermitian_properComplexWignerMeasure`,
  `Optimization.ae_diag_eq_zero_properComplexWignerMeasure`,
  `Optimization.integral_norm_sq_apply_properComplexWignerMeasure`,
  `Optimization.zeroRowCol`, `Optimization.indepFun_zeroRowCol_col_properComplexWignerMeasure`.
- `Optimization.isMinOn_mleLoss_iff_isMaxOn_quadForm`,
  `Optimization.exists_isMaxOn_quadForm_unitTorus`, `Optimization.gpmStep`, `Optimization.gpmIter`,
  `Optimization.mulVec_eq_pos_mul_of_isMaxOn_unitTorus`,
  `Optimization.gpmStep_eq_self_of_isMaxOn_unitTorus`,
  `Optimization.gpmStep_signal_add_noise_eq_self_of_isMaxOn_unitTorus`,
  `Optimization.exists_isMaxOn_unitTorus_gpmStep_ne_self`.
-/

@[expose] public section

noncomputable section

open Filter Function Matrix MeasureTheory Metric ProbabilityTheory Set
open scoped ComplexInnerProductSpace ComplexOrder ENNReal Matrix.Norms.L2Operator Topology

namespace Optimization

/-! ### 1. Complex unit torus, torus projection, phase distance, and noiseless recovery -/

section UnitTorus

/-- The complex unit $n$-torus $\{z \in \mathbb{C}^n : \forall k,\, \|z_k\| = 1\}$. -/
def complexUnitTorus (n : ℕ) : Set (EuclideanSpace ℂ (Fin n)) := {z | ∀ k : Fin n, ‖z k‖ = 1}

theorem complexUnitTorus_def (n : ℕ) : complexUnitTorus n = {z | ∀ k : Fin n, ‖z k‖ = 1} := rfl

@[simp, grind =]
theorem mem_complexUnitTorus_iff {n : ℕ} {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ complexUnitTorus n ↔ ∀ k : Fin n, ‖z k‖ = 1 := Iff.rfl

/-- Every coordinate of a vector in `complexUnitTorus n` is nonzero. -/
theorem apply_ne_zero_of_mem_unitTorus {n : ℕ} {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ complexUnitTorus n) (k : Fin n) : z k ≠ 0 := fun h0 ↦ by
  have h1 := hz k; rw [h0, norm_zero] at h1; exact zero_ne_one h1

/-- Every vector in `complexUnitTorus n` has Euclidean norm $\sqrt{n}$. -/
theorem norm_eq_sqrt_of_mem_unitTorus {n : ℕ} {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ complexUnitTorus n) : ‖z‖ = Real.sqrt n := by
  rw [EuclideanSpace.norm_eq]
  have hsum : (∑ k : Fin n, ‖z k‖ ^ 2) = n := by
    simp [hz _]
  rw [hsum]

/-- Squared Euclidean norm of a vector in `complexUnitTorus n` equals $n$. -/
theorem norm_sq_eq_of_mem_unitTorus {n : ℕ} {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ complexUnitTorus n) : ‖z‖ ^ 2 = (n : ℝ) := by
  rw [norm_eq_sqrt_of_mem_unitTorus hz, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- `complexUnitTorus n` is closed in `EuclideanSpace ℂ (Fin n)`. -/
theorem isClosed_unitTorus (n : ℕ) : IsClosed (complexUnitTorus n) := by
  have h : complexUnitTorus n = ⋂ k : Fin n, {z : EuclideanSpace ℂ (Fin n) | ‖z k‖ = 1} := by
    ext z; simp
  rw [h]; exact isClosed_iInter fun k ↦
    isClosed_eq ((EuclideanSpace.proj k).continuous.norm) continuous_const

/-- `complexUnitTorus n` is compact in `EuclideanSpace ℂ (Fin n)`. -/
theorem isCompact_unitTorus (n : ℕ) : IsCompact (complexUnitTorus n) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_unitTorus n) <|
    isBounded_iff_forall_norm_le.2 ⟨Real.sqrt n, fun _ hz ↦ (norm_eq_sqrt_of_mem_unitTorus hz).le⟩

/-- `complexUnitTorus n` is nonempty for every $n \in \mathbb{N}$
(witnessed by the all-ones vector). -/
theorem unitTorus_nonempty (n : ℕ) : (complexUnitTorus n).Nonempty :=
  ⟨WithLp.toLp 2 fun _ ↦ (1 : ℂ), fun _ ↦ norm_one⟩

/-- Global scaling by a unit-modulus complex scalar preserves `complexUnitTorus n`. -/
theorem smul_mem_unitTorus {n : ℕ} {u : ℂ} (hu : ‖u‖ = 1) {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ complexUnitTorus n) : u • z ∈ complexUnitTorus n := fun k ↦ by simp [hu, hz k]

/-- Coordinatewise projection onto `complexUnitTorus n`, mapping $0 \mapsto 1$ ($0 / 0 = 1$). -/
def torusProj {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun k ↦ if z k = 0 then 1 else ((‖z k‖⁻¹ : ℝ) : ℂ) * z k

theorem torusProj_def {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    torusProj z =
      WithLp.toLp 2 fun k ↦ if z k = 0 then 1 else ((‖z k‖⁻¹ : ℝ) : ℂ) * z k := rfl

@[simp, grind =]
theorem torusProj_apply {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) (k : Fin n) :
    torusProj z k = if z k = 0 then 1 else ((‖z k‖⁻¹ : ℝ) : ℂ) * z k := rfl

/-- `torusProj` always lands in `complexUnitTorus n`. -/
theorem torusProj_mem_unitTorus {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    torusProj z ∈ complexUnitTorus n := by
  intro k; rw [torusProj_apply]; split_ifs with h
  · exact norm_one
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (norm_pos_iff.2 h)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

/-- Every point of `complexUnitTorus n` is fixed by `torusProj`. -/
theorem torusProj_eq_self_of_mem_unitTorus {n : ℕ} {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ complexUnitTorus n) : torusProj z = z := by
  ext k; simp [torusProj_apply, apply_ne_zero_of_mem_unitTorus hz k, hz k]

@[simp]
theorem torusProj_idem {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    torusProj (torusProj z) = torusProj z :=
  torusProj_eq_self_of_mem_unitTorus (torusProj_mem_unitTorus z)

/-- `torusProj` is invariant under positive real scalar multiplication. -/
theorem torusProj_smul_pos {n : ℕ} {c : ℝ} (hc : 0 < c) (z : EuclideanSpace ℂ (Fin n)) :
    torusProj (c • z) = torusProj z := by
  ext k; have hc0 : c ≠ 0 := hc.ne'
  have hcz : (c • z) k = 0 ↔ z k = 0 := smul_eq_zero_iff_right hc0
  rw [torusProj_apply, torusProj_apply]
  by_cases hk : z k = 0
  · simp [hcz.2 hk, hk]
  · simp only [mt hcz.1 hk, hk, ↓reduceIte]
    change (((‖c • z k‖⁻¹ : ℝ) : ℂ) * (c • z k)) = ((‖z k‖⁻¹ : ℝ) : ℂ) * z k
    rw [norm_smul, Real.norm_of_nonneg hc.le, mul_inv, Complex.real_smul, Complex.ofReal_mul]
    calc ((c⁻¹ : ℝ) : ℂ) * ((‖z k‖⁻¹ : ℝ) : ℂ) * ((c : ℂ) * z k)
        = (((c⁻¹ : ℝ) : ℂ) * (c : ℂ)) * (((‖z k‖⁻¹ : ℝ) : ℂ) * z k) := by ring
      _ = ((‖z k‖⁻¹ : ℝ) : ℂ) * z k := by
          rw [← Complex.ofReal_mul, inv_mul_cancel₀ hc0, Complex.ofReal_one, one_mul]

/-- Global phase equivariance of `torusProj` on vectors with all nonzero coordinates. -/
theorem torusProj_phase_equiv {n : ℕ} {u : ℂ} (hu : ‖u‖ = 1)
    {z : EuclideanSpace ℂ (Fin n)} (hz : ∀ k : Fin n, z k ≠ 0) :
    torusProj (u • z) = u • torusProj z := by
  have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu; exact zero_ne_one hu
  ext k; have hk : z k ≠ 0 := hz k
  change (if u * z k = 0 then (1 : ℂ) else ((‖u * z k‖⁻¹ : ℝ) : ℂ) * (u * z k)) =
    u * (if z k = 0 then 1 else ((‖z k‖⁻¹ : ℝ) : ℂ) * z k)
  simp only [mul_ne_zero hu0 hk, hk, ↓reduceIte, norm_mul, hu, one_mul]; ring

/-- Phase-invariant Euclidean distance $\mathrm{dist}(u, v) = \inf_{\alpha \in \mathbb{R}}
\|u - e^{i \alpha} v\|$ on `EuclideanSpace ℂ (Fin n)`. -/
def phaseSyncDist {n : ℕ} (u v : EuclideanSpace ℂ (Fin n)) : ℝ :=
  ⨅ α : ℝ, ‖u - Complex.exp ((α : ℂ) * Complex.I) • v‖

theorem phaseSyncDist_def {n : ℕ} (u v : EuclideanSpace ℂ (Fin n)) :
    phaseSyncDist u v = ⨅ α : ℝ, ‖u - Complex.exp ((α : ℂ) * Complex.I) • v‖ := rfl

private lemma bddBelow_phaseSyncDist_range {n : ℕ} (u v : EuclideanSpace ℂ (Fin n)) :
    BddBelow (range fun α : ℝ ↦ ‖u - Complex.exp ((α : ℂ) * Complex.I) • v‖) :=
  ⟨0, by rintro _ ⟨α, rfl⟩; exact norm_nonneg _⟩

theorem phaseSyncDist_nonneg {n : ℕ} (u v : EuclideanSpace ℂ (Fin n)) :
    0 ≤ phaseSyncDist u v := Real.iInf_nonneg fun _ ↦ norm_nonneg _

theorem phaseSyncDist_le_norm_sub_exp_smul {n : ℕ} (u v : EuclideanSpace ℂ (Fin n)) (α : ℝ) :
    phaseSyncDist u v ≤ ‖u - Complex.exp ((α : ℂ) * Complex.I) • v‖ :=
  ciInf_le (bddBelow_phaseSyncDist_range u v) α

theorem phaseSyncDist_le_norm_sub_smul {n : ℕ} (u v : EuclideanSpace ℂ (Fin n)) {w : ℂ}
    (hw : ‖w‖ = 1) : phaseSyncDist u v ≤ ‖u - w • v‖ := by
  have hw_exp : Complex.exp ((Complex.arg w : ℂ) * Complex.I) = w := by
    have h := Complex.norm_mul_exp_arg_mul_I w; rwa [hw, Complex.ofReal_one, one_mul] at h
  simpa [hw_exp] using phaseSyncDist_le_norm_sub_exp_smul u v (Complex.arg w)

theorem phaseSyncDist_le_norm_sub {n : ℕ} (u v : EuclideanSpace ℂ (Fin n)) :
    phaseSyncDist u v ≤ ‖u - v‖ := by simpa using phaseSyncDist_le_norm_sub_exp_smul u v 0

@[simp]
theorem phaseSyncDist_self {n : ℕ} (u : EuclideanSpace ℂ (Fin n)) : phaseSyncDist u u = 0 :=
  le_antisymm ((phaseSyncDist_le_norm_sub u u).trans_eq (by simp)) (phaseSyncDist_nonneg u u)

/-- The infimum defining `phaseSyncDist u v` is attained at some angle $\alpha \in [0, 2\pi]$. -/
theorem exists_norm_sub_exp_smul_eq_phaseSyncDist {n : ℕ} (u v : EuclideanSpace ℂ (Fin n)) :
    ∃ α ∈ Icc (0 : ℝ) (2 * Real.pi),
      ‖u - Complex.exp ((α : ℂ) * Complex.I) • v‖ = phaseSyncDist u v := by
  let f : ℝ → ℝ := fun α ↦ ‖u - Complex.exp ((α : ℂ) * Complex.I) • v‖
  obtain ⟨α₀, hα₀_mem, hα₀_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 Real.two_pi_pos.le) (by fun_prop : Continuous f).continuousOn
  refine ⟨α₀, hα₀_mem, le_antisymm ?_ (phaseSyncDist_le_norm_sub_exp_smul u v α₀)⟩
  refine le_ciInf fun α ↦ ?_
  let k : ℤ := ⌊α / (2 * Real.pi)⌋
  let β : ℝ := Int.fract (α / (2 * Real.pi)) * (2 * Real.pi)
  have hβ_mem : β ∈ Icc (0 : ℝ) (2 * Real.pi) :=
    ⟨mul_nonneg (Int.fract_nonneg _) Real.two_pi_pos.le,
      mul_le_of_le_one_left Real.two_pi_pos.le (Int.fract_lt_one _).le⟩
  have hreal : α = β + k * (2 * Real.pi) := by
    dsimp [β, k]; have h := Int.fract_add_floor (α / (2 * Real.pi))
    calc α = (α / (2 * Real.pi)) * (2 * Real.pi) := (div_mul_cancel₀ α Real.two_pi_pos.ne').symm
      _ = (Int.fract (α / (2 * Real.pi)) + ↑⌊α / (2 * Real.pi)⌋) * (2 * Real.pi) := by rw [h]
      _ = Int.fract (α / (2 * Real.pi)) * (2 * Real.pi) +
            ↑⌊α / (2 * Real.pi)⌋ * (2 * Real.pi) := by ring
  have hαβ : (α : ℂ) * Complex.I = (β : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    conv_lhs => rw [hreal]
    push_cast; ring
  have hexp : Complex.exp ((α : ℂ) * Complex.I) = Complex.exp ((β : ℂ) * Complex.I) := by
    rw [hαβ, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simpa [f, hexp] using hα₀_min hβ_mem

/-- Symmetry of `phaseSyncDist`. -/
theorem phaseSyncDist_symm {n : ℕ} (u v : EuclideanSpace ℂ (Fin n)) :
    phaseSyncDist u v = phaseSyncDist v u := by
  have hle (a b : EuclideanSpace ℂ (Fin n)) : phaseSyncDist a b ≤ phaseSyncDist b a := by
    obtain ⟨α, -, hα⟩ := exists_norm_sub_exp_smul_eq_phaseSyncDist b a; rw [← hα]
    refine (phaseSyncDist_le_norm_sub_exp_smul a b (-α)).trans_eq ?_
    have h1 : ‖Complex.exp (((-α : ℝ) : ℂ) * Complex.I)‖ = 1 := by
      simpa using Complex.norm_exp_ofReal_mul_I (-α)
    calc ‖a - Complex.exp (((-α : ℝ) : ℂ) * Complex.I) • b‖
          = ‖Complex.exp (((-α : ℝ) : ℂ) * Complex.I) •
              (Complex.exp ((α : ℂ) * Complex.I) • a - b)‖ := by
            congr 1; rw [smul_sub, smul_smul, ← Complex.exp_add]
            have h0 : ((-α : ℝ) : ℂ) * Complex.I + (α : ℂ) * Complex.I = 0 := by push_cast; ring
            rw [h0, Complex.exp_zero, one_smul]
      _ = ‖b - Complex.exp ((α : ℂ) * Complex.I) • a‖ := by
          rw [norm_smul, h1, one_mul, norm_sub_rev]
  exact le_antisymm (hle u v) (hle v u)

/-- Triangle inequality for `phaseSyncDist`. -/
theorem phaseSyncDist_triangle {n : ℕ} (u v w : EuclideanSpace ℂ (Fin n)) :
    phaseSyncDist u w ≤ phaseSyncDist u v + phaseSyncDist v w := by
  obtain ⟨α, -, hα⟩ := exists_norm_sub_exp_smul_eq_phaseSyncDist u v
  obtain ⟨β, -, hβ⟩ := exists_norm_sub_exp_smul_eq_phaseSyncDist v w; rw [← hα, ← hβ]
  refine (phaseSyncDist_le_norm_sub_exp_smul u w (α + β)).trans ?_
  have hexp : Complex.exp (((α + β : ℝ) : ℂ) * Complex.I) • w =
      Complex.exp ((α : ℂ) * Complex.I) • (Complex.exp ((β : ℂ) * Complex.I) • w) := by
    rw [smul_smul, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hexp]; have h1 : ‖Complex.exp ((α : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I α
  calc ‖u - Complex.exp ((α : ℂ) * Complex.I) • (Complex.exp ((β : ℂ) * Complex.I) • w)‖
        ≤ ‖u - Complex.exp ((α : ℂ) * Complex.I) • v‖ +
            ‖Complex.exp ((α : ℂ) * Complex.I) • (v - Complex.exp ((β : ℂ) * Complex.I) • w)‖ := by
          rw [smul_sub]; exact norm_sub_le_norm_sub_add_norm_sub u _ _
    _ = ‖u - Complex.exp ((α : ℂ) * Complex.I) • v‖ +
          ‖v - Complex.exp ((β : ℂ) * Complex.I) • w‖ := by rw [norm_smul, h1, one_mul]

/-- `phaseSyncDist u v = 0` if and only if $u$ and $v$ differ by a global unit-modulus phase. -/
theorem phaseSyncDist_eq_zero_iff {n : ℕ} {u v : EuclideanSpace ℂ (Fin n)} :
    phaseSyncDist u v = 0 ↔ ∃ α : ℝ, u = Complex.exp ((α : ℂ) * Complex.I) • v := by
  constructor
  · intro h0; obtain ⟨α, -, hα⟩ := exists_norm_sub_exp_smul_eq_phaseSyncDist u v
    rw [h0, norm_eq_zero, sub_eq_zero] at hα; exact ⟨α, hα⟩
  · rintro ⟨α, rfl⟩
    exact le_antisymm ((phaseSyncDist_le_norm_sub_exp_smul _ v α).trans_eq (by simp))
      (phaseSyncDist_nonneg _ _)

/-- Exact noiseless column formula for $C = z_s z_s^*$: column $k_0$ equals
$\overline{z_{s, k_0}} \cdot z_s$. -/
theorem noiseless_phaseSync_col_eq {n : ℕ} (z_s : EuclideanSpace ℂ (Fin n)) (k₀ : Fin n) :
    WithLp.toLp 2 (fun k ↦ Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) k k₀) =
      star (z_s k₀) • z_s := by ext k; simp [Matrix.vecMulVec_apply, mul_comm]

/-- Exact noiseless phase synchronization recovery: for $z_s \in \mathrm{complexUnitTorus}\,n$
and $C = z_s z_s^*$, any column $k_0$ lies in `complexUnitTorus n`, recovers $z_s$ up to
$z_{s, k_0}$, and equals $z_s$ when $z_{s, k_0} = 1$. -/
theorem noiseless_phaseSync_recovery {n : ℕ} {z_s : EuclideanSpace ℂ (Fin n)}
    (hz : z_s ∈ complexUnitTorus n) (k₀ : Fin n) :
    let c := WithLp.toLp 2 (fun k ↦ Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) k k₀)
    ‖star (z_s k₀)‖ = 1 ∧ c ∈ complexUnitTorus n ∧ z_s k₀ • c = z_s ∧ phaseSyncDist c z_s = 0 ∧
      (z_s k₀ = 1 → c = z_s) := by
  dsimp only; rw [noiseless_phaseSync_col_eq]
  have hnorm : ‖star (z_s k₀)‖ = 1 := by simp [hz k₀]
  have hmul : z_s k₀ * star (z_s k₀) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hz k₀]; norm_num
  refine ⟨hnorm, smul_mem_unitTorus hnorm hz, ?_, ?_, fun h1 ↦ by simp [h1]⟩
  · rw [smul_smul, hmul, one_smul]
  · exact le_antisymm ((phaseSyncDist_le_norm_sub_smul _ z_s hnorm).trans_eq (by simp))
      (phaseSyncDist_nonneg _ _)

end UnitTorus

/-! ### 2. Proper complex Hermitian Wigner noise law -/

section ProperComplexWigner

/-- Strictly upper-triangular index pairs $(k, l)$ with $k < l$ in
$\mathrm{Fin}\,n \times \mathrm{Fin}\,n$. -/
abbrev StrictUpperFin (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}

/-- Deterministic zero-diagonal Hermitian matrix assembled from strictly upper-triangular entries
by conjugate reflection across the diagonal. -/
def hermitianOfStrictUpper {n : ℕ} (g : StrictUpperFin n → Fin 1 → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun k l ↦
    if hkl : k < l then g ⟨(k, l), hkl⟩ 0
    else if hlk : l < k then star (g ⟨(l, k), hlk⟩ 0) else 0

theorem hermitianOfStrictUpper_def {n : ℕ} (g : StrictUpperFin n → Fin 1 → ℂ) :
    hermitianOfStrictUpper g = Matrix.of fun k l ↦
      if hkl : k < l then g ⟨(k, l), hkl⟩ 0
      else if hlk : l < k then star (g ⟨(l, k), hlk⟩ 0) else 0 := rfl

@[simp]
theorem hermitianOfStrictUpper_apply_of_lt {n : ℕ} (g : StrictUpperFin n → Fin 1 → ℂ)
    {k l : Fin n} (h : k < l) :
    hermitianOfStrictUpper g k l = g ⟨(k, l), h⟩ 0 := by simp [hermitianOfStrictUpper, h]

@[simp]
theorem hermitianOfStrictUpper_apply_of_gt {n : ℕ} (g : StrictUpperFin n → Fin 1 → ℂ)
    {k l : Fin n} (h : l < k) :
    hermitianOfStrictUpper g k l = star (g ⟨(l, k), h⟩ 0) := by
  simp [hermitianOfStrictUpper, h.not_gt, h]

@[simp]
theorem hermitianOfStrictUpper_apply_self {n : ℕ} (g : StrictUpperFin n → Fin 1 → ℂ)
    (k : Fin n) : hermitianOfStrictUpper g k k = 0 := by simp [hermitianOfStrictUpper]

@[simp]
theorem hermitianOfStrictUpper_zero (n : ℕ) :
    hermitianOfStrictUpper (0 : StrictUpperFin n → Fin 1 → ℂ) = 0 := by
  ext k l; rcases lt_trichotomy k l with h | h | h
  · simp [h]
  · obtain rfl := h; simp
  · simp [h]

/-- Every matrix in the range of `hermitianOfStrictUpper` is Hermitian. -/
theorem isHermitian_hermitianOfStrictUpper {n : ℕ} (g : StrictUpperFin n → Fin 1 → ℂ) :
    (hermitianOfStrictUpper g).IsHermitian := by
  ext k l; rw [conjTranspose_apply]; rcases lt_trichotomy k l with h | h | h
  · simp [h]
  · obtain rfl := h; simp
  · simp [h]

@[fun_prop]
theorem measurable_hermitianOfStrictUpper (n : ℕ) :
    Measurable (hermitianOfStrictUpper (n := n)) := by
  refine Measurable.of_eval_matrix _ fun k l ↦ ?_
  rcases lt_trichotomy k l with h | h | h
  · have hp : Measurable (fun g : StrictUpperFin n → Fin 1 → ℂ ↦ g ⟨(k, l), h⟩ 0) :=
      (measurable_pi_apply (0 : Fin 1)).comp (measurable_pi_apply (⟨(k, l), h⟩ : StrictUpperFin n))
    simpa only [hermitianOfStrictUpper_apply_of_lt _ h] using hp
  · obtain rfl := h; simp only [hermitianOfStrictUpper_apply_self]; exact measurable_const
  · have hp : Measurable (fun g : StrictUpperFin n → Fin 1 → ℂ ↦ star (g ⟨(l, k), h⟩ 0)) :=
      continuous_star.measurable.comp
        ((measurable_pi_apply (0 : Fin 1)).comp
          (measurable_pi_apply (⟨(l, k), h⟩ : StrictUpperFin n)))
    simpa only [hermitianOfStrictUpper_apply_of_gt _ h] using hp

/-- Proper complex Hermitian Wigner noise law on $n \times n$ matrices with variance $\sigma^2$:
independent `properComplexGaussianMeasure 0 ((σ ^ 2 : ℝ) • 1)` above the diagonal, conjugate
reflection below, and zero diagonal. -/
def properComplexWignerMeasure (n : ℕ) (σ : ℝ) : Measure (Matrix (Fin n) (Fin n) ℂ) :=
  (Measure.pi fun _ : StrictUpperFin n ↦
    TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ)
      ((σ ^ 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))).map hermitianOfStrictUpper

theorem properComplexWignerMeasure_def (n : ℕ) (σ : ℝ) :
    properComplexWignerMeasure n σ =
      (Measure.pi fun _ : StrictUpperFin n ↦
        TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ)
          ((σ ^ 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))).map hermitianOfStrictUpper := rfl

instance isProbabilityMeasure_properComplexWignerMeasure (n : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (properComplexWignerMeasure n σ) := by
  rw [properComplexWignerMeasure_def]; infer_instance

/-- At $\sigma = 0$, `properComplexWignerMeasure n 0` collapses to `Measure.dirac 0`. -/
@[simp]
theorem properComplexWignerMeasure_zero (n : ℕ) :
    properComplexWignerMeasure n 0 = Measure.dirac 0 := by
  rw [properComplexWignerMeasure_def]
  have hfactor : (fun _ : StrictUpperFin n ↦
      TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ)
        (((0 : ℝ) ^ 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) =
      fun _ ↦ Measure.dirac (0 : Fin 1 → ℂ) := by ext p : 1; simp
  have hpi : Measure.pi (fun _ : StrictUpperFin n ↦ Measure.dirac (0 : Fin 1 → ℂ)) =
      Measure.dirac 0 := by
    symm; refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.dirac_apply' 0 (MeasurableSet.univ_pi hs)]
    by_cases hmem : (0 : StrictUpperFin n → Fin 1 → ℂ) ∈ Set.univ.pi s
    · simp only [Set.indicator_of_mem hmem]; symm
      refine Finset.prod_eq_one fun p _ ↦ ?_
      rw [Measure.dirac_apply' _ (hs p)]
      have hp : (0 : Fin 1 → ℂ) ∈ s p := hmem p trivial; simp [hp]
    · simp only [Set.indicator_of_notMem hmem]
      obtain ⟨p, -, hp⟩ :
          ∃ p ∈ (Finset.univ : Finset (StrictUpperFin n)), (0 : Fin 1 → ℂ) ∉ s p := by
        by_contra! hall; exact hmem fun p _ ↦ hall p (Finset.mem_univ p)
      symm; exact Finset.prod_eq_zero (Finset.mem_univ p)
        (by rw [Measure.dirac_apply' _ (hs p), Set.indicator_of_notMem hp])
  rw [hfactor, hpi, Measure.map_dirac' (measurable_hermitianOfStrictUpper n),
    hermitianOfStrictUpper_zero]

/-- Almost every sample from `properComplexWignerMeasure n σ` is Hermitian. -/
theorem ae_isHermitian_properComplexWignerMeasure (n : ℕ) (σ : ℝ) :
    ∀ᵐ W ∂properComplexWignerMeasure n σ, W.IsHermitian := by
  have hmeas : MeasurableSet {W : Matrix (Fin n) (Fin n) ℂ | W.IsHermitian} := by
    have heq : {W : Matrix (Fin n) (Fin n) ℂ | W.IsHermitian} =
        ⋂ i : Fin n, ⋂ j : Fin n, {W : Matrix (Fin n) (Fin n) ℂ | star (W j i) = W i j} := by
      ext W
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h i j ↦ h.apply i j, fun h ↦ Matrix.IsHermitian.ext h⟩
    rw [heq]; exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      measurableSet_eq_fun (continuous_star.measurable.comp Matrix.measurable_apply)
        Matrix.measurable_apply
  rw [properComplexWignerMeasure_def,
    ae_map_iff (measurable_hermitianOfStrictUpper n).aemeasurable hmeas]
  exact Eventually.of_forall isHermitian_hermitianOfStrictUpper

/-- Almost every sample from `properComplexWignerMeasure n σ` has zero diagonal. -/
theorem ae_diag_eq_zero_properComplexWignerMeasure (n : ℕ) (σ : ℝ) :
    ∀ᵐ W ∂properComplexWignerMeasure n σ, ∀ k : Fin n, W k k = 0 := by
  have hmeas : MeasurableSet {W : Matrix (Fin n) (Fin n) ℂ | ∀ k : Fin n, W k k = 0} := by
    have heq : {W : Matrix (Fin n) (Fin n) ℂ | ∀ k : Fin n, W k k = 0} =
        ⋂ k : Fin n, {W : Matrix (Fin n) (Fin n) ℂ | W k k = 0} := by ext W; simp
    rw [heq]
    exact MeasurableSet.iInter fun k ↦ measurableSet_eq_fun Matrix.measurable_apply measurable_const
  rw [properComplexWignerMeasure_def,
    ae_map_iff (measurable_hermitianOfStrictUpper n).aemeasurable hmeas]
  exact Eventually.of_forall fun g k ↦ hermitianOfStrictUpper_apply_self g k

/-- Each off-diagonal entry $W_{k,l}$ ($k \ne l$) under `properComplexWignerMeasure n σ` has mean
squared modulus $\sigma^2$. -/
theorem integral_norm_sq_apply_properComplexWignerMeasure {n : ℕ} (σ : ℝ) {k l : Fin n}
    (hkl : k ≠ l) :
    ∫ W, ‖W k l‖ ^ 2 ∂properComplexWignerMeasure n σ = σ ^ 2 := by
  let μ₀ : Measure (Fin 1 → ℂ) :=
    TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ)
      ((σ ^ 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
  have hpsd : ((σ ^ 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).PosSemidef := by
    have heq : ((σ ^ 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
        (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
      ext i j; simp [Complex.real_smul]
    rw [heq]
    exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (sq_nonneg σ))
  have h1 : ∫ z : Fin 1 → ℂ, ‖z 0‖ ^ 2 ∂μ₀ = σ ^ 2 := by
    have h := TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure
      (0 : Fin 1 → ℂ) hpsd (0 : Fin 1)
    have h' : ∫ z : Fin 1 → ℂ, ‖z 0‖ ^ 2 ∂μ₀ = (((σ ^ 2 : ℝ) : ℂ)).re := by
      simpa [μ₀, Complex.real_smul] using h
    exact h'.trans (Complex.ofReal_re (σ ^ 2))
  have hpi_eval (p : StrictUpperFin n) :
      ∫ g : StrictUpperFin n → Fin 1 → ℂ, ‖g p 0‖ ^ 2 ∂Measure.pi (fun _ ↦ μ₀) = σ ^ 2 := by
    have mp := MeasureTheory.measurePreserving_eval (fun _ : StrictUpperFin n ↦ μ₀) p
    have hm : AEStronglyMeasurable (fun z : Fin 1 → ℂ ↦ ‖z 0‖ ^ 2) μ₀ :=
      (by fun_prop : Measurable fun z : Fin 1 → ℂ ↦ ‖z 0‖ ^ 2).aestronglyMeasurable
    have hmap : ∫ g : StrictUpperFin n → Fin 1 → ℂ, ‖g p 0‖ ^ 2 ∂Measure.pi (fun _ ↦ μ₀) =
        ∫ z : Fin 1 → ℂ, ‖z 0‖ ^ 2 ∂((Measure.pi fun _ ↦ μ₀).map (Function.eval p)) :=
      (integral_map (measurable_pi_apply p).aemeasurable (by rw [mp.map_eq]; exact hm)).symm
    rw [hmap, mp.map_eq, h1]
  rw [properComplexWignerMeasure_def,
    integral_map (measurable_hermitianOfStrictUpper n).aemeasurable
      (((Matrix.measurable_apply (i := k) (j := l)).norm.pow_const 2).aestronglyMeasurable)]
  rcases lt_trichotomy k l with h | rfl | h
  · simp only [hermitianOfStrictUpper_apply_of_lt _ h]; exact hpi_eval ⟨(k, l), h⟩
  · exact absurd rfl hkl
  · simp only [hermitianOfStrictUpper_apply_of_gt _ h, norm_star]; exact hpi_eval ⟨(l, k), h⟩

/-- Zeroing out the $k$-th row and $k$-th column of $W$ to form $W^{(k)}$. -/
def zeroRowCol {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ if i = k ∨ j = k then 0 else W i j

theorem zeroRowCol_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) :
    zeroRowCol W k = Matrix.of fun i j ↦ if i = k ∨ j = k then 0 else W i j := rfl

@[simp, grind =]
theorem zeroRowCol_apply {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (k i j : Fin n) :
    zeroRowCol W k i j = if i = k ∨ j = k then 0 else W i j := rfl

/-- `zeroRowCol W k` preserves Hermitianness. -/
theorem IsHermitian.zeroRowCol {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ} (hW : W.IsHermitian)
    (k : Fin n) : (zeroRowCol W k).IsHermitian := by
  ext i j; rw [conjTranspose_apply, zeroRowCol_apply, zeroRowCol_apply]
  by_cases hi : i = k <;> by_cases hj : j = k
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]
  · simp only [hi, hj, or_self, ↓reduceIte]
    exact hW.apply i j

/-- Under `properComplexWignerMeasure n σ`, `zeroRowCol W k` is independent of column $W_{:, k}$. -/
theorem indepFun_zeroRowCol_col_properComplexWignerMeasure (n : ℕ) (σ : ℝ) (k : Fin n) :
    IndepFun (fun W : Matrix (Fin n) (Fin n) ℂ ↦ zeroRowCol W k)
      (fun W : Matrix (Fin n) (Fin n) ℂ ↦ fun l : Fin n ↦ W l k)
      (properComplexWignerMeasure n σ) := by
  classical
  let μ₀ : Measure (Fin 1 → ℂ) :=
    TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ)
      ((σ ^ 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
  let P := Measure.pi fun _ : StrictUpperFin n ↦ μ₀
  have hindep :
      iIndepFun (fun (p : StrictUpperFin n) (g : StrictUpperFin n → Fin 1 → ℂ) ↦ g p) P :=
    iIndepFun_pi (fun _ ↦ aemeasurable_id)
  let S : Finset (StrictUpperFin n) := Finset.univ.filter fun p ↦ p.1.1 ≠ k ∧ p.1.2 ≠ k
  let T : Finset (StrictUpperFin n) := Finset.univ.filter fun p ↦ p.1.1 = k ∨ p.1.2 = k
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]; intro p hpS hpT
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hpS hpT
    rcases hpT with h | h <;> [exact hpS.1 h; exact hpS.2 h]
  have hblock := hindep.indepFun_finset S T hST fun p ↦ measurable_pi_apply p
  let φ : (S → Fin 1 → ℂ) → Matrix (Fin n) (Fin n) ℂ := fun u ↦
    Matrix.of fun i j ↦
      if hi : i = k then 0 else if hj : j = k then 0
      else if hlt : i < j then u ⟨⟨(i, j), hlt⟩, by simp [S, hi, hj]⟩ 0
      else if hgt : j < i then star (u ⟨⟨(j, i), hgt⟩, by simp [S, hi, hj]⟩ 0) else 0
  let ψ : (T → Fin 1 → ℂ) → (Fin n → ℂ) := fun v l ↦
    if hlt : l < k then v ⟨⟨(l, k), hlt⟩, by simp [T]⟩ 0
    else if hgt : k < l then star (v ⟨⟨(k, l), hgt⟩, by simp [T]⟩ 0) else 0
  have hφ : Measurable φ := by
    refine Measurable.of_eval_matrix _ fun i j ↦ ?_
    by_cases hi : i = k
    · simp [φ, hi, measurable_const]
    · by_cases hj : j = k
      · simp [φ, hi, hj, measurable_const]
      · rcases lt_trichotomy i j with hlt | h_eq | hgt
        · have hsub : (fun u : S → Fin 1 → ℂ ↦ φ u i j) =
              fun u ↦ u ⟨⟨(i, j), hlt⟩, by simp [S, hi, hj]⟩ 0 := by
            ext u; simp [φ, hi, hj, hlt]
          rw [hsub]; exact (measurable_pi_apply (0 : Fin 1)).comp (measurable_pi_apply _)
        · obtain rfl := h_eq; simp [φ, hi, measurable_const]
        · have hsub : (fun u : S → Fin 1 → ℂ ↦ φ u i j) =
              fun u ↦ star (u ⟨⟨(j, i), hgt⟩, by simp [S, hi, hj]⟩ 0) := by
            ext u; simp [φ, hi, hj, hgt.not_gt, hgt]
          rw [hsub]
          exact continuous_star.measurable.comp
            ((measurable_pi_apply (0 : Fin 1)).comp (measurable_pi_apply _))
  have hψ : Measurable ψ := by
    refine measurable_pi_iff.2 fun l ↦ ?_
    rcases lt_trichotomy l k with hlt | h_eq | hgt
    · have hsub : (fun v : T → Fin 1 → ℂ ↦ ψ v l) =
          fun v ↦ v ⟨⟨(l, k), hlt⟩, by simp [T]⟩ 0 := by ext v; simp [ψ, hlt]
      rw [hsub]; exact (measurable_pi_apply (0 : Fin 1)).comp (measurable_pi_apply _)
    · obtain rfl := h_eq; simp [ψ, measurable_const]
    · have hsub : (fun v : T → Fin 1 → ℂ ↦ ψ v l) =
          fun v ↦ star (v ⟨⟨(k, l), hgt⟩, by simp [T]⟩ 0) := by
        ext v; simp [ψ, hgt.not_gt, hgt]
      rw [hsub]
      exact continuous_star.measurable.comp
        ((measurable_pi_apply (0 : Fin 1)).comp (measurable_pi_apply _))
  have heq1 : (fun g ↦ φ (fun p : S ↦ g p.1)) =
      fun g ↦ zeroRowCol (hermitianOfStrictUpper g) k := by
    ext g i j
    by_cases hi : i = k
    · simp [φ, hi]
    · by_cases hj : j = k
      · simp [φ, hj]
      · rcases lt_trichotomy i j with hlt | h_eq | hgt
        · simp [φ, hi, hj, hlt]
        · obtain rfl := h_eq; simp [φ, hi]
        · simp [φ, hi, hj, hgt.not_gt, hgt]
  have heq2 : (fun g ↦ ψ (fun p : T ↦ g p.1)) =
      fun g (l : Fin n) ↦ hermitianOfStrictUpper g l k := by
    ext g l; rcases lt_trichotomy l k with hlt | h_eq | hgt
    · simp [ψ, hlt]
    · obtain rfl := h_eq; simp [ψ]
    · simp [ψ, hgt.not_gt, hgt]
  have hcomp' : IndepFun (fun g ↦ zeroRowCol (hermitianOfStrictUpper g) k)
      (fun g (l : Fin n) ↦ hermitianOfStrictUpper g l k) P := by
    simpa only [Function.comp_def, heq1, heq2] using hblock.comp hφ hψ
  have hf : Measurable (fun W : Matrix (Fin n) (Fin n) ℂ ↦ zeroRowCol W k) := by
    refine Measurable.of_eval_matrix _ fun i j ↦ ?_
    by_cases h : i = k ∨ j = k
    · simp [zeroRowCol_apply, h, measurable_const]
    · simp [zeroRowCol_apply, h, Matrix.measurable_apply]
  have hg : Measurable (fun W : Matrix (Fin n) (Fin n) ℂ ↦ fun l : Fin n ↦ W l k) :=
    measurable_pi_iff.2 fun l ↦ Matrix.measurable_apply
  rw [properComplexWignerMeasure_def, indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable
    hg.aemeasurable, Measure.map_map (hf.prodMk hg) (measurable_hermitianOfStrictUpper n),
    Measure.map_map hf (measurable_hermitianOfStrictUpper n),
    Measure.map_map hg (measurable_hermitianOfStrictUpper n)]
  exact (indepFun_iff_map_prod_eq_prod_map_map
    (hf.comp (measurable_hermitianOfStrictUpper n)).aemeasurable
    (hg.comp (measurable_hermitianOfStrictUpper n)).aemeasurable).1 hcomp'

end ProperComplexWigner

/-! ### 3. MLE reformulation and Generalized Power Method fixed-point theorem -/

section GeneralizedPowerMethod

/-- Frobenius least-squares expansion over `complexUnitTorus n`:
$\sum_{k,l} \|C_{k,l} - z_k \overline{z_l}\|^2 = (\sum_{k,l} \|C_{k,l}\|^2 + n^2) -
2 \mathrm{Re}(z^* C z)$. -/
theorem sum_norm_sub_mul_star_sq_of_mem_unitTorus {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ complexUnitTorus n) :
    (∑ k : Fin n, ∑ l : Fin n, ‖C k l - z k * star (z l)‖ ^ 2) =
      ((∑ k : Fin n, ∑ l : Fin n, ‖C k l‖ ^ 2) + (n : ℝ) ^ 2) -
        2 * (star z.ofLp ⬝ᵥ (C *ᵥ z.ofLp)).re := by
  have hpoint (k l : Fin n) :
      ‖C k l - z k * star (z l)‖ ^ 2 =
        ‖C k l‖ ^ 2 + 1 - 2 * (star (z k) * (C k l * z l)).re := by
    have hnorm : ‖z k * star (z l)‖ = 1 := by simp [hz k, hz l]
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
      Complex.normSq_eq_norm_sq (z k * star (z l)), hnorm, one_pow]
    have hconj : (starRingEnd ℂ) (z k * star (z l)) = star (z k) * z l := by simp
    have hmul : C k l * (starRingEnd ℂ) (z k * star (z l)) = star (z k) * (C k l * z l) := by
      rw [hconj]; ring
    rw [hmul]
  simp_rw [hpoint, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← Finset.mul_sum]
  have hones : (∑ _k : Fin n, ∑ _l : Fin n, (1 : ℝ)) = (n : ℝ) ^ 2 := by simp [sq]
  have hquad : (star z.ofLp ⬝ᵥ (C *ᵥ z.ofLp)).re =
      ∑ k : Fin n, ∑ l : Fin n, (star (z k) * (C k l * z l)).re := by
    simp [dotProduct, mulVec, Finset.mul_sum, Complex.re_sum]
  rw [hones, hquad]

/-- Equivalence of maximum-likelihood minimization and quadratic-form maximization over
`complexUnitTorus n`. -/
theorem isMinOn_mleLoss_iff_isMaxOn_quadForm {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    {z_obj : EuclideanSpace ℂ (Fin n)} (hz_obj : z_obj ∈ complexUnitTorus n) :
    IsMinOn (fun z : EuclideanSpace ℂ (Fin n) ↦
        ∑ k : Fin n, ∑ l : Fin n, ‖C k l - z k * star (z l)‖ ^ 2) (complexUnitTorus n) z_obj ↔
      IsMaxOn (fun z : EuclideanSpace ℂ (Fin n) ↦
        (star z.ofLp ⬝ᵥ (C *ᵥ z.ofLp)).re) (complexUnitTorus n) z_obj := by
  simp only [IsMinOn, IsMaxOn]
  refine forall₂_congr fun z hz ↦ ?_
  change (∑ k : Fin n, ∑ l : Fin n, ‖C k l - z_obj k * star (z_obj l)‖ ^ 2 ≤
      ∑ k : Fin n, ∑ l : Fin n, ‖C k l - z k * star (z l)‖ ^ 2) ↔
    ((star z.ofLp ⬝ᵥ (C *ᵥ z.ofLp)).re ≤ (star z_obj.ofLp ⬝ᵥ (C *ᵥ z_obj.ofLp)).re)
  rw [sum_norm_sub_mul_star_sq_of_mem_unitTorus C hz_obj,
    sum_norm_sub_mul_star_sq_of_mem_unitTorus C hz]
  constructor <;> intro h <;> linarith

/-- Existence of a global maximizer $z_{\mathrm{obj}} \in \mathrm{complexUnitTorus}\,n$ of
$z \mapsto \mathrm{Re}(z^* C z)$. -/
theorem exists_isMaxOn_quadForm_unitTorus (n : ℕ) (C : Matrix (Fin n) (Fin n) ℂ) :
    ∃ z_obj ∈ complexUnitTorus n,
      IsMaxOn (fun z : EuclideanSpace ℂ (Fin n) ↦ (star z.ofLp ⬝ᵥ (C *ᵥ z.ofLp)).re)
        (complexUnitTorus n) z_obj := by
  have hcont : Continuous (fun z : EuclideanSpace ℂ (Fin n) ↦
      (star z.ofLp ⬝ᵥ (C *ᵥ z.ofLp)).re) := by
    simp only [dotProduct, mulVec]; fun_prop
  exact (isCompact_unitTorus n).exists_isMaxOn (unitTorus_nonempty n) hcont.continuousOn

/-- One step of the Generalized Power Method (GPM): $\mathcal{P}(C z)$. -/
def gpmStep {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin n) :=
  torusProj (WithLp.toLp 2 (C *ᵥ z.ofLp))

theorem gpmStep_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    gpmStep C z = torusProj (WithLp.toLp 2 (C *ᵥ z.ofLp)) := rfl

@[simp, grind =]
theorem gpmStep_apply {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (z : EuclideanSpace ℂ (Fin n))
    (k : Fin n) :
    gpmStep C z k =
      if (C *ᵥ z.ofLp) k = 0 then 1 else ((‖(C *ᵥ z.ofLp) k‖⁻¹ : ℝ) : ℂ) * (C *ᵥ z.ofLp) k :=
  rfl

/-- Every GPM step lands in `complexUnitTorus n`. -/
theorem gpmStep_mem_unitTorus {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (z : EuclideanSpace ℂ (Fin n)) : gpmStep C z ∈ complexUnitTorus n := torusProj_mem_unitTorus _

/-- Iterates $z^{(t)}$ of the Generalized Power Method starting from $z_0$. -/
def gpmIter {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (z₀ : EuclideanSpace ℂ (Fin n)) :
    ℕ → EuclideanSpace ℂ (Fin n)
  | 0 => z₀
  | t + 1 => gpmStep C (gpmIter C z₀ t)

@[simp, grind =]
theorem gpmIter_zero {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (z₀ : EuclideanSpace ℂ (Fin n)) :
    gpmIter C z₀ 0 = z₀ := rfl

@[simp, grind =]
theorem gpmIter_succ {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (z₀ : EuclideanSpace ℂ (Fin n))
    (t : ℕ) : gpmIter C z₀ (t + 1) = gpmStep C (gpmIter C z₀ t) := rfl

private lemma quadForm_update_unit {n : ℕ} {C : Matrix (Fin n) (Fin n) ℂ} (hC : C.IsHermitian)
    (z : EuclideanSpace ℂ (Fin n)) (k : Fin n) {u : ℂ} (hu : ‖u‖ = 1) :
    let v := Function.update z.ofLp k u
    (star v ⬝ᵥ (C *ᵥ v)).re =
      (C k k).re +
        (∑ l ∈ Finset.univ.erase k, ∑ l' ∈ Finset.univ.erase k,
          star (z l) * (C l l' * z l')).re +
        2 * (star u * ∑ l' ∈ Finset.univ.erase k, C k l' * z l').re := by
  intro v
  have hvk : v k = u := Function.update_self k u z.ofLp
  have hvn {l : Fin n} (hl : l ∈ Finset.univ.erase k) : v l = z l :=
    Function.update_of_ne (Finset.ne_of_mem_erase hl) u z.ofLp
  have hdiag : (star (v k) * (C k k * v k)).re = (C k k).re := by
    have huu : star u * u = 1 := by rw [Complex.star_def, Complex.conj_mul', hu]; norm_num
    rw [hvk, show star u * (C k k * u) = (star u * u) * C k k by ring, huu, one_mul]
  have hrow : ∑ l' ∈ Finset.univ.erase k, star (v k) * (C k l' * v l') =
      star u * ∑ l' ∈ Finset.univ.erase k, C k l' * z l' := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l' hl' ↦ ?_; rw [hvk, hvn hl']
  have hcol : ∑ l ∈ Finset.univ.erase k, star (v l) * (C l k * v k) =
      star (star u * ∑ l' ∈ Finset.univ.erase k, C k l' * z l') := by
    rw [star_mul, star_star, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hClk : C l k = star (C k l) := (hC.apply l k).symm
    rw [hvk, hvn hl, hClk, star_mul]; ring
  have hrest : ∑ l ∈ Finset.univ.erase k, ∑ l' ∈ Finset.univ.erase k,
      star (v l) * (C l l' * v l') =
      ∑ l ∈ Finset.univ.erase k, ∑ l' ∈ Finset.univ.erase k, star (z l) * (C l l' * z l') :=
    Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun l' hl' ↦ by rw [hvn hl, hvn hl']
  have hsplit : star v ⬝ᵥ (C *ᵥ v) =
      star (v k) * (C k k * v k) +
        (∑ l' ∈ Finset.univ.erase k, star (v k) * (C k l' * v l')) +
        (∑ l ∈ Finset.univ.erase k, star (v l) * (C l k * v k)) +
        ∑ l ∈ Finset.univ.erase k, ∑ l' ∈ Finset.univ.erase k,
          star (v l) * (C l l' * v l') := by
    have hexp : star v ⬝ᵥ (C *ᵥ v) =
        ∑ l : Fin n, ∑ l' : Fin n, star (v l) * (C l l' * v l') := by
      simp [dotProduct, mulVec, Finset.mul_sum]
    rw [hexp, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    have hinner1 : (∑ l' : Fin n, star (v k) * (C k l' * v l')) =
        star (v k) * (C k k * v k) +
          ∑ l' ∈ Finset.univ.erase k, star (v k) * (C k l' * v l') :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)).symm
    have hinner2 : (∑ l ∈ Finset.univ.erase k, ∑ l' : Fin n, star (v l) * (C l l' * v l')) =
        (∑ l ∈ Finset.univ.erase k, star (v l) * (C l k * v k)) +
          ∑ l ∈ Finset.univ.erase k, ∑ l' ∈ Finset.univ.erase k,
            star (v l) * (C l l' * v l') := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ ↦
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)).symm
    rw [hinner1, hinner2]; ring
  rw [hsplit, hrow, hcol, hrest]
  simp only [Complex.add_re, Complex.star_def, Complex.conj_re]
  have hdiag' : ((starRingEnd ℂ) (v k) * (C k k * v k)).re = (C k k).re := hdiag
  rw [hdiag']; ring

/-- First-order coordinate alignment at any global maximizer of $\mathrm{Re}(z^* C z)$ over
`complexUnitTorus n`: $(C z_{\mathrm{obj}})_k = (\mathrm{Re}(C_{k,k}) +
\|\sum_{l \ne k} C_{k,l} z_{\mathrm{obj}, l}\|) z_{\mathrm{obj}, k}$. -/
theorem mulVec_eq_pos_mul_of_isMaxOn_unitTorus {n : ℕ} {C : Matrix (Fin n) (Fin n) ℂ}
    (hC : C.IsHermitian) {z_obj : EuclideanSpace ℂ (Fin n)} (hz_obj : z_obj ∈ complexUnitTorus n)
    (hmax : IsMaxOn (fun z : EuclideanSpace ℂ (Fin n) ↦ (star z.ofLp ⬝ᵥ (C *ᵥ z.ofLp)).re)
      (complexUnitTorus n) z_obj)
    (k : Fin n) :
    (C *ᵥ z_obj.ofLp) k =
      (((C k k).re + ‖∑ l ∈ Finset.univ.erase k, C k l * z_obj l‖ : ℝ) : ℂ) * z_obj k := by
  let s : ℂ := ∑ l ∈ Finset.univ.erase k, C k l * z_obj l
  have hineq : ∀ u : ℂ, ‖u‖ = 1 → (star u * s).re ≤ (star (z_obj k) * s).re := by
    intro u hu
    let z' : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (Function.update z_obj.ofLp k u)
    have hz'_mem : z' ∈ complexUnitTorus n := fun j ↦ by
      change ‖Function.update z_obj.ofLp k u j‖ = 1
      by_cases hjk : j = k
      · subst hjk; simpa using hu
      · simpa [hjk] using hz_obj j
    have hle : (star z'.ofLp ⬝ᵥ (C *ᵥ z'.ofLp)).re ≤ (star z_obj.ofLp ⬝ᵥ (C *ᵥ z_obj.ofLp)).re :=
      hmax hz'_mem
    have h1 := quadForm_update_unit hC z_obj k hu
    have h2 := quadForm_update_unit hC z_obj k (hz_obj k)
    rw [Function.update_eq_self k z_obj.ofLp] at h2
    change (star (Function.update z_obj.ofLp k u) ⬝ᵥ
      (C *ᵥ Function.update z_obj.ofLp k u)).re ≤ _ at hle
    linarith
  have hs_align : s = (‖s‖ : ℂ) * z_obj k := by
    by_cases hs0 : s = 0
    · simp [hs0]
    · let u : ℂ := ((‖s‖⁻¹ : ℝ) : ℂ) * s
      have hu_norm : ‖u‖ = 1 := by simp [u, inv_mul_cancel₀ (norm_ne_zero_iff.2 hs0)]
      have hus : (star u * s).re = ‖s‖ := by
        have hcalc : star u * s = (‖s‖ : ℂ) := by
          simp only [u, star_mul, Complex.star_def, Complex.conj_ofReal]
          rw [mul_comm _ ((‖s‖⁻¹ : ℝ) : ℂ), mul_assoc, Complex.conj_mul',
            ← Complex.ofReal_pow, sq, ← Complex.ofReal_mul,
            inv_mul_cancel_left₀ (norm_ne_zero_iff.2 hs0)]
        rw [hcalc, Complex.ofReal_re]
      have hge : ‖s‖ ≤ (star (z_obj k) * s).re := by
        have h := hineq u hu_norm; rwa [hus] at h
      let w : ℂ := star (z_obj k) * s
      have hw_norm : ‖w‖ = ‖s‖ := by simp [w, hz_obj k]
      have hw_re : w.re = ‖s‖ := le_antisymm (hw_norm ▸ Complex.re_le_norm w) hge
      have hw_im : w.im = 0 := by
        have hsq : w.re ^ 2 + w.im ^ 2 = ‖s‖ ^ 2 := by
          rw [← hw_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        rw [hw_re] at hsq; exact sq_eq_zero_iff.1 (by linarith)
      have hw_eq : star (z_obj k) * s = (‖s‖ : ℂ) := Complex.ext hw_re hw_im
      have hzz : z_obj k * star (z_obj k) = 1 := by
        rw [Complex.star_def, Complex.mul_conj', hz_obj k]; norm_num
      calc s = (z_obj k * star (z_obj k)) * s := by rw [hzz, one_mul]
        _ = z_obj k * (star (z_obj k) * s) := by ring
        _ = (‖s‖ : ℂ) * z_obj k := by rw [hw_eq, mul_comm]
  have hCkk : C k k = ((C k k).re : ℂ) := by
    have h := congr_fun (congr_fun hC k) k
    rw [conjTranspose_apply, Complex.star_def] at h
    exact Complex.ext rfl (Complex.conj_eq_iff_im.1 h)
  have hmulvec : (C *ᵥ z_obj.ofLp) k = C k k * z_obj k + s := by
    simp only [mulVec, dotProduct, s]
    exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)).symm
  rw [hmulvec]
  conv_lhs => rw [hCkk, hs_align]
  push_cast; ring

/-- Every global maximizer $z_{\mathrm{obj}} \in \mathrm{complexUnitTorus}\,n$ of
$z \mapsto \mathrm{Re}(z^* C z)$ is a fixed point of `gpmStep C` (with nowhere-vanishing
pre-projection coordinates) whenever $C$ is Hermitian with $\mathrm{Re}(C_{k,k}) > 0$. -/
theorem gpmStep_eq_self_of_isMaxOn_unitTorus {n : ℕ} {C : Matrix (Fin n) (Fin n) ℂ}
    (hC : C.IsHermitian) (hdiag : ∀ k : Fin n, 0 < (C k k).re)
    {z_obj : EuclideanSpace ℂ (Fin n)} (hz_obj : z_obj ∈ complexUnitTorus n)
    (hmax : IsMaxOn (fun z : EuclideanSpace ℂ (Fin n) ↦ (star z.ofLp ⬝ᵥ (C *ᵥ z.ofLp)).re)
      (complexUnitTorus n) z_obj) :
    (∀ k : Fin n, (C *ᵥ z_obj.ofLp) k ≠ 0) ∧ gpmStep C z_obj = z_obj := by
  have hcoord (k : Fin n) := mulVec_eq_pos_mul_of_isMaxOn_unitTorus hC hz_obj hmax k
  have hpos (k : Fin n) : 0 < (C k k).re + ‖∑ l ∈ Finset.univ.erase k, C k l * z_obj l‖ :=
    add_pos_of_pos_of_nonneg (hdiag k) (norm_nonneg _)
  have hne (k : Fin n) : (C *ᵥ z_obj.ofLp) k ≠ 0 := by
    rw [hcoord k]; exact mul_ne_zero (Complex.ofReal_ne_zero.2 (hpos k).ne')
      (apply_ne_zero_of_mem_unitTorus hz_obj k)
  refine ⟨hne, ?_⟩; ext k
  rw [gpmStep_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (hne k)), hcoord k]
  set c : ℝ := (C k k).re + ‖∑ l ∈ Finset.univ.erase k, C k l * z_obj l‖
  have hc_pos : 0 < c := hpos k
  have hnorm : ‖(c : ℂ) * z_obj k‖ = c := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos, hz_obj k, mul_one]
  rw [hnorm, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hc_pos.ne', Complex.ofReal_one,
    one_mul]

/-- Fixed-point theorem for $C = z_s z_s^* + W$ ($z_s \in \mathrm{complexUnitTorus}\,n$,
$W$ Hermitian with zero diagonal): every MLE maximizer is fixed by `gpmStep C`. -/
theorem gpmStep_signal_add_noise_eq_self_of_isMaxOn_unitTorus {n : ℕ}
    {z_s : EuclideanSpace ℂ (Fin n)} (hz_s : z_s ∈ complexUnitTorus n)
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : W.IsHermitian) (hW_diag : ∀ k : Fin n, W k k = 0)
    {z_obj : EuclideanSpace ℂ (Fin n)} (hz_obj : z_obj ∈ complexUnitTorus n)
    (hmax : IsMaxOn (fun z : EuclideanSpace ℂ (Fin n) ↦
      (star z.ofLp ⬝ᵥ ((Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W) *ᵥ z.ofLp)).re)
      (complexUnitTorus n) z_obj) :
    gpmStep (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W) z_obj = z_obj := by
  have hrank1 : (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp)).IsHermitian := by
    ext i j; simp [conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  have hdiag (k : Fin n) :
      0 < ((Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W) k k).re := by
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply, hW_diag k, add_zero,
      Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz_s k, one_pow,
      Complex.ofReal_one, Complex.one_re]
    exact zero_lt_one
  exact (gpmStep_eq_self_of_isMaxOn_unitTorus (hrank1.add hW) hdiag hz_obj hmax).2

/-- Sharpness of $\mathrm{Re}(C_{k,k}) > 0$: for $n = 1$, $C = -I_1$, $z_{\mathrm{obj}} = 1$
maximizes $\mathrm{Re}(z^* C z)$ on `complexUnitTorus 1` yet `gpmStep (-1) 1 ≠ 1`. -/
theorem exists_isMaxOn_unitTorus_gpmStep_ne_self :
    let C : Matrix (Fin 1) (Fin 1) ℂ := -1
    let z_obj : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℂ)
    C.IsHermitian ∧ (C 0 0).re < 0 ∧ z_obj ∈ complexUnitTorus 1 ∧
      IsMaxOn (fun z : EuclideanSpace ℂ (Fin 1) ↦ (star z.ofLp ⬝ᵥ (C *ᵥ z.ofLp)).re)
        (complexUnitTorus 1) z_obj ∧
      gpmStep C z_obj ≠ z_obj := by
  dsimp only
  refine ⟨(Matrix.isHermitian_one (n := Fin 1) (α := ℂ)).neg, by simp, fun _ ↦ norm_one, ?_, ?_⟩
  · intro z hz
    have hval (w : EuclideanSpace ℂ (Fin 1)) (hw : w ∈ complexUnitTorus 1) :
        (star w.ofLp ⬝ᵥ ((-1 : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ w.ofLp)).re = -1 := by
      have h0 : star (w 0) * w 0 = 1 := by
        rw [Complex.star_def, Complex.conj_mul', hw 0]; norm_num
      have hquad : star w.ofLp ⬝ᵥ ((-1 : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ w.ofLp) =
          -(star (w 0) * w 0) := by simp [dotProduct, mulVec]
      rw [hquad, h0, Complex.neg_re, Complex.one_re]
    change (star z.ofLp ⬝ᵥ ((-1 : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ z.ofLp)).re ≤
      (star (WithLp.toLp 2 fun _ ↦ (1 : ℂ)).ofLp ⬝ᵥ
        ((-1 : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ (WithLp.toLp 2 fun _ ↦ (1 : ℂ)).ofLp)).re
    rw [hval z hz, hval _ (fun _ ↦ norm_one)]
  · intro heq
    have h0 := congr_arg (fun v : EuclideanSpace ℂ (Fin 1) ↦ v 0) heq
    change gpmStep (-1 : Matrix (Fin 1) (Fin 1) ℂ) (WithLp.toLp 2 fun _ ↦ (1 : ℂ)) 0 = 1 at h0
    simp [gpmStep_apply, mulVec, dotProduct] at h0; norm_num at h0

end GeneralizedPowerMethod

end Optimization
