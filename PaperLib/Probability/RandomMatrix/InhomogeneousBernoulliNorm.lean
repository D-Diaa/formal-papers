module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Sym.Sym2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Tactic
public import PaperLib.Probability.RandomMatrix.InhomogeneousBernoulliNormCore1
public import PaperLib.Probability.RandomMatrix.InhomogeneousBernoulliNormCore2

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

namespace PaperLib.Probability.RandomMatrix.InhomogeneousBernoulliNorm

/-!
# Spectral Norm Bound for Inhomogeneous Symmetric Random Matrices

This module develops the nonasymptotic trace-moment bound for the `ℓ²` operator norm of
an `n × n` real symmetric random matrix `X` with independent centered bounded entries
`|X_{ij}| ≤ K` a.s., `E[X_{ij}] = 0`, and `E[X_{ij}^2] ≤ σ_{ij}^2`.

Setting `σ = (max_i ∑_j σ_{ij}^2)^{1/2}`, we establish:
1. Even-moment trace bound via Rademacher symmetrization, canonical even closed walk
   factorization, spanning-tree weight peeling, and a finite Rademacher `1/4`-net bound
   for canonical even-walk counts:
   `E[‖X‖^{2p}] ≤ n * (5832 * σ + 5832 * K * √p)^{2p}`.
2. Expected operator norm bound (for `n ≥ 2`):
   `E[‖X‖] ≤ 17496 * σ + 34992 * K * √(log n)`.
3. High-probability sub-Gaussian tail bound (for `n ≥ 2`, `K > 0`, `t ≥ 0`):
   `P(‖X‖ ≥ 17496 * σ + 34992 * K * √(log n) + t) ≤ n * exp(-t^2 / (17496^2 * K^2))`.
4. Corollaries for centered inhomogeneous symmetric Bernoulli adjacency matrices `A - E[A]`.
-/

/-! ### Section 1: Symmetric Matrix Entry Extraction, Trace-Norm Bounds, and Parameters -/

/-- **Headline Theorem 1 (Even-Moment Bound)**:
Let `X` be an `n × n` real symmetric random matrix with independent centered bounded entries
`|X_{ij}| ≤ K` a.s., `E[X_{ij}] = 0`, and `E[X_{ij}^2] ≤ v_{ij}^2`. Set `σ = maxRowVar v`.
Then for every integer `p ≥ 1`:
`E[‖X‖^{2p}] ≤ n * (5832 * σ + 5832 * K * √p)^{2p}`. -/
theorem integral_opNorm_pow_two_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (n p : ℕ) (hp : 1 ≤ p)
    (X : Ω → Matrix (Fin n) (Fin n) ℝ) (v : Matrix (Fin n) (Fin n) ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hX_meas : AEStronglyMeasurable X μ)
    (hX_symm : ∀ᵐ ω ∂μ, (X ω).IsSymm)
    (hX_ind : iIndepFun (fun e : Sym2 (Fin n) => fun ω => upperEntry (X ω) e) μ)
    (hX_mean : ∀ i j, ∫ ω, X ω i j ∂μ = 0)
    (hX_bdd : ∀ i j, ∀ᵐ ω ∂μ, |X ω i j| ≤ K)
    (hX_var : ∀ i j, ∫ ω, (X ω i j) ^ 2 ∂μ ≤ (v i j) ^ 2) :
    ∫ ω, ‖X ω‖ ^ (2 * p) ∂μ ≤
      (n : ℝ) * (5832 * maxRowVar v + 5832 * K * Real.sqrt p) ^ (2 * p) := by
  have hX_op_bdd : ∃ B : ℝ, ∀ᵐ ω ∂μ, ‖X ω‖ ≤ B := by
    let S : Set (Matrix (Fin n) (Fin n) ℝ) :=
      Set.pi Set.univ fun _ : Fin n => Set.pi Set.univ fun _ : Fin n => Set.Icc (-K) K
    have hS_compact : IsCompact S :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    obtain ⟨B, hB⟩ := hS_compact.isBounded.subset_closedBall (0 : Matrix (Fin n) (Fin n) ℝ)
    refine ⟨B, ?_⟩
    have h_all : ∀ᵐ ω ∂μ, ∀ i j, |X ω i j| ≤ K :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hX_bdd i j
    filter_upwards [h_all] with ω hω
    have hmem : X ω ∈ S := fun i _ j _ => abs_le.mp (hω i j)
    exact mem_closedBall_zero_iff.mp (hB hmem)
  let ν : Measure (Ω × Ω) := μ.prod μ
  let Y : Ω × Ω → Matrix (Fin n) (Fin n) ℝ := fun z => X z.1 - X z.2
  have hY_meas : AEStronglyMeasurable Y ν :=
    (hX_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
      (hX_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hY_symm : ∀ᵐ z ∂ν, (Y z).IsSymm := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hX_symm,
      Measure.quasiMeasurePreserving_snd.ae hX_symm] with z hz1 hz2
    exact hz1.sub hz2
  have hY_ind : iIndepFun (fun e : Sym2 (Fin n) => fun z : Ω × Ω => upperEntry (Y z) e) ν :=
    iIndepFun_symmetrized_upperEntry X hX_meas hX_ind
  have hY_bdd : ∀ i j, ∀ᵐ z ∂ν, |Y z i j| ≤ 2 * K := by
    intro i j
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hX_bdd i j),
      Measure.quasiMeasurePreserving_snd.ae (hX_bdd i j)] with z hz1 hz2
    calc
      |X z.1 i j - X z.2 i j| ≤ |X z.1 i j| + |X z.2 i j| := abs_sub _ _
      _ ≤ K + K := add_le_add hz1 hz2
      _ = 2 * K := by ring
  have hY_odd : ∀ e : Sym2 (Fin n), ∀ a : ℕ,
      ∫ z, (upperEntry (Y z) e) ^ (2 * a + 1) ∂ν = 0 :=
    integral_symmetrized_odd_pow_eq_zero X hK hX_meas hX_bdd
  have hY_row : ∀ i : Fin n, ∑ j : Fin n, ∫ z, (Y z i j) ^ 2 ∂ν ≤ (2 * maxRowVar v) ^ 2 := by
    intro i
    calc
      ∑ j : Fin n, ∫ z, (Y z i j) ^ 2 ∂ν
          = ∑ j : Fin n, 2 * ∫ ω, (X ω i j) ^ 2 ∂μ := by
              refine Finset.sum_congr rfl fun j _ => ?_
              exact integral_symmetrized_sq_eq_two_mul X hK hX_meas hX_mean hX_bdd i j
      _ ≤ ∑ j : Fin n, 2 * (v i j) ^ 2 := by
              refine Finset.sum_le_sum fun j _ => ?_
              exact mul_le_mul_of_nonneg_left (hX_var i j) (by positivity)
      _ = 2 * ∑ j : Fin n, (v i j) ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ 2 * (maxRowVar v) ^ 2 :=
              mul_le_mul_of_nonneg_left (sum_sq_le_maxRowVar_sq v i) (by positivity)
      _ ≤ (2 * maxRowVar v) ^ 2 := by nlinarith [sq_nonneg (maxRowVar v)]
  obtain ⟨B, hB⟩ := hX_op_bdd
  have hY_norm_bdd : ∀ᵐ z ∂ν, ‖Y z‖ ≤ 2 * max B 0 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hB,
      Measure.quasiMeasurePreserving_snd.ae hB] with z hz1 hz2
    calc
      ‖X z.1 - X z.2‖ ≤ ‖X z.1‖ + ‖X z.2‖ := norm_sub_le _ _
      _ ≤ B + B := add_le_add hz1 hz2
      _ ≤ 2 * max B 0 := by linarith [le_max_left B 0]
  have hY_norm_int : Integrable (fun z => ‖Y z‖ ^ (2 * p)) ν := by
    refine Integrable.of_bound ((hY_meas.norm).pow (2 * p)) ((2 * max B 0) ^ (2 * p)) ?_
    filter_upwards [hY_norm_bdd] with z hz
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) hz (2 * p)
  have hY_tr_int : Integrable (fun z => ((Y z) ^ (2 * p)).trace) ν := by
    have htr_cont : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => (A ^ (2 * p)).trace) := by
      let trL : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ :=
        { toFun := Matrix.trace
          map_add' := Matrix.trace_add
          map_smul' := Matrix.trace_smul }
      exact trL.continuous_of_finiteDimensional.comp (continuous_pow (2 * p))
    refine Integrable.of_bound (htr_cont.comp_aestronglyMeasurable hY_meas)
      ((n : ℝ) * (2 * max B 0) ^ (2 * p)) ?_
    filter_upwards [hY_symm, hY_norm_bdd] with z hsymm hz
    have hnonneg : 0 ≤ ((Y z) ^ (2 * p)).trace :=
      le_trans (by positivity) (opNorm_pow_two_mul_le_trace (Y z) hsymm p hp)
    rw [Real.norm_of_nonneg hnonneg]
    calc
      ((Y z) ^ (2 * p)).trace ≤ (n : ℝ) * ‖Y z‖ ^ (2 * p) :=
        trace_pow_two_mul_le_card_mul_opNorm_pow (Y z) hsymm p
      _ ≤ (n : ℝ) * (2 * max B 0) ^ (2 * p) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz (2 * p)) (by positivity)
  calc
    ∫ ω, ‖X ω‖ ^ (2 * p) ∂μ
        ≤ ∫ z, ‖Y z‖ ^ (2 * p) ∂ν :=
          integral_opNorm_pow_two_mul_le_symm n p hp X hX_meas ⟨B, hB⟩ hX_mean
    _ ≤ ∫ z, ((Y z) ^ (2 * p)).trace ∂ν :=
          integral_mono_ae hY_norm_int hY_tr_int
            (hY_symm.mono fun z hz => opNorm_pow_two_mul_le_trace (Y z) hz p hp)
    _ ≤ (n : ℝ) * (2916 * (2 * maxRowVar v + 2 * K * Real.sqrt p)) ^ (2 * p) :=
          integral_trace_pow_two_mul_le_of_symm_dist n p hp Y (2 * K) (2 * maxRowVar v)
            (by positivity) (mul_nonneg (by positivity) (maxRowVar_nonneg v))
            hY_meas hY_symm hY_ind hY_bdd hY_odd hY_row
    _ = (n : ℝ) * (5832 * maxRowVar v + 5832 * K * Real.sqrt p) ^ (2 * p) := by ring

/-! ### Section 6: Expected Operator Norm and High-Probability Tail Bounds -/

/-- **Headline Theorem 2 (Expected Operator Norm Bound)**:
Under the hypotheses of `integral_opNorm_pow_two_mul_le` with `n ≥ 2`:
`E[‖X‖] ≤ 17496 * σ + 34992 * K * √(log n)`. -/
theorem integral_opNorm_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (n : ℕ) (hn : 2 ≤ n)
    (X : Ω → Matrix (Fin n) (Fin n) ℝ) (v : Matrix (Fin n) (Fin n) ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hX_meas : AEStronglyMeasurable X μ)
    (hX_symm : ∀ᵐ ω ∂μ, (X ω).IsSymm)
    (hX_ind : iIndepFun (fun e : Sym2 (Fin n) => fun ω => upperEntry (X ω) e) μ)
    (hX_mean : ∀ i j, ∫ ω, X ω i j ∂μ = 0)
    (hX_bdd : ∀ i j, ∀ᵐ ω ∂μ, |X ω i j| ≤ K)
    (hX_var : ∀ i j, ∫ ω, (X ω i j) ^ 2 ∂μ ≤ (v i j) ^ 2) :
    ∫ ω, ‖X ω‖ ∂μ ≤
      17496 * maxRowVar v + 34992 * K * Real.sqrt (Real.log n) := by
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hexp1_lt_3 : Real.exp 1 < 3 := by
    have h1 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
    rw [Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 6 : ℝ) := Real.exp_pos _
    have h2 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
      have := mul_le_mul_of_nonneg_right h1 hpos.le
      rw [inv_mul_cancel₀ hpos.ne'] at this
      linarith
    have h3 : (Real.exp (1 / 6 : ℝ)) ^ 6 ≤ (6 / 5 : ℝ) ^ 6 :=
      pow_le_pow_left₀ hpos.le h2 6
    rw [← Real.exp_nat_mul] at h3
    norm_num at h3 ⊢
    linarith
  have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
    have h1 : (Real.exp (1 / 2 : ℝ)) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
      linarith [hexp1_lt_3]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact hexp_half
  have hlog_ge : (1 / 2 : ℝ) < Real.log (n : ℝ) :=
    lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hn_real)
  set p : ℕ := ⌈Real.log (n : ℝ)⌉₊
  have hp : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have hlog_le_p : Real.log (n : ℝ) ≤ (p : ℝ) := Nat.le_ceil _
  have hp_lt : (p : ℝ) < Real.log (n : ℝ) + 1 := Nat.ceil_lt_add_one (by linarith)
  have hsqrt_p : Real.sqrt (p : ℝ) ≤ 2 * Real.sqrt (Real.log (n : ℝ)) := by
    have h1 : (p : ℝ) ≤ 4 * Real.log (n : ℝ) := by linarith
    calc
      Real.sqrt (p : ℝ) ≤ Real.sqrt (4 * Real.log (n : ℝ)) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt 4 * Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_mul (by norm_num) _
      _ = 2 * Real.sqrt (Real.log (n : ℝ)) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hn_le_3pow : (n : ℝ) ≤ (3 : ℝ) ^ (2 * p) := by
    have h1 : (n : ℝ) ≤ Real.exp (p : ℝ) := by
      rw [← Real.exp_log (by linarith : (0 : ℝ) < (n : ℝ))]
      exact Real.exp_le_exp.mpr hlog_le_p
    have h2 : Real.exp (p : ℝ) ≤ (3 : ℝ) ^ p := by
      rw [show (p : ℝ) = (p : ℕ) * (1 : ℝ) by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le hexp1_lt_3.le p
    have h3 : (3 : ℝ) ^ p ≤ (3 : ℝ) ^ (2 * p) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hX_norm_bdd : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ (n : ℝ) * K := by
    have hall : ∀ᵐ ω ∂μ, ∀ i j : Fin n, |X ω i j| ≤ K :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hX_bdd i j
    filter_upwards [hX_symm, hall] with ω hsymm hbdd
    have htr : ‖X ω‖ ^ 2 ≤ ((X ω) ^ 2).trace := by
      simpa using opNorm_pow_two_mul_le_trace (X ω) hsymm 1 le_rfl
    have htr_le : ((X ω) ^ 2).trace ≤ ((n : ℝ) * K) ^ 2 := by
      rw [sq, Matrix.trace]
      simp only [Matrix.diag_apply]
      calc
        ∑ i : Fin n, (X ω * X ω) i i
            = ∑ i : Fin n, ∑ j : Fin n, X ω i j * X ω j i := by
              simp [Matrix.mul_apply]
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, K ^ 2 := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              have h1 : X ω i j * X ω j i ≤ |X ω i j * X ω j i| := le_abs_self _
              rw [abs_mul] at h1
              calc
                X ω i j * X ω j i ≤ |X ω i j| * |X ω j i| := h1
                _ ≤ K * K := mul_le_mul (hbdd i j) (hbdd j i) (abs_nonneg _) hK
                _ = K ^ 2 := (sq K).symm
        _ = ((n : ℝ) * K) ^ 2 := by
              simp [Finset.sum_const, Finset.card_univ]
              ring
    have hsq : ‖X ω‖ ^ 2 ≤ ((n : ℝ) * K) ^ 2 := le_trans htr htr_le
    nlinarith [norm_nonneg (X ω), mul_nonneg (Nat.cast_nonneg n) hK]
  have hint1 : Integrable (fun ω => ‖X ω‖) μ := by
    refine Integrable.of_bound hX_meas.norm ((n : ℝ) * K) ?_
    filter_upwards [hX_norm_bdd] with ω hω
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hω
  have hint2p : Integrable (fun ω => ‖X ω‖ ^ (2 * p)) μ := by
    refine Integrable.of_bound (hX_meas.norm.pow (2 * p)) (((n : ℝ) * K) ^ (2 * p)) ?_
    filter_upwards [hX_norm_bdd] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hω (2 * p)
  set a : ℝ := ∫ ω, ‖X ω‖ ∂μ
  have ha_nonneg : 0 ≤ a := integral_nonneg fun ω => norm_nonneg (X ω)
  have hjensen : a ^ (2 * p) ≤ ∫ ω, ‖X ω‖ ^ (2 * p) ∂μ := by
    have hpt : ∀ x : ℝ, 0 ≤ x →
        a ^ (2 * p) + ((2 * p : ℕ) : ℝ) * a ^ (2 * p - 1) * (x - a) ≤ x ^ (2 * p) := by
      intro x hx
      have hgeom : (x - a) * ∑ i ∈ Finset.range (2 * p), x ^ i * a ^ (2 * p - 1 - i) =
          x ^ (2 * p) - a ^ (2 * p) := by
        simpa [mul_comm] using geom_sum₂_mul x a (2 * p)
      rcases le_total a x with hax | hxa
      · have hsum : ((2 * p : ℕ) : ℝ) * a ^ (2 * p - 1) ≤
            ∑ i ∈ Finset.range (2 * p), x ^ i * a ^ (2 * p - 1 - i) := by
          calc
            ((2 * p : ℕ) : ℝ) * a ^ (2 * p - 1)
                = ∑ _i ∈ Finset.range (2 * p), a ^ (2 * p - 1) := by
                  simp [Finset.sum_const]
            _ ≤ ∑ i ∈ Finset.range (2 * p), x ^ i * a ^ (2 * p - 1 - i) := by
                  refine Finset.sum_le_sum fun i hi => ?_
                  have hi' : i ≤ 2 * p - 1 := by
                    have := Finset.mem_range.mp hi
                    omega
                  have hexp : a ^ (2 * p - 1) = a ^ i * a ^ (2 * p - 1 - i) := by
                    rw [← pow_add, add_tsub_cancel_of_le hi']
                  rw [hexp]
                  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha_nonneg hax i)
                    (pow_nonneg ha_nonneg _)
        have hmul := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hax)
        linarith
      · have hsum : ∑ i ∈ Finset.range (2 * p), x ^ i * a ^ (2 * p - 1 - i) ≤
            ((2 * p : ℕ) : ℝ) * a ^ (2 * p - 1) := by
          calc
            ∑ i ∈ Finset.range (2 * p), x ^ i * a ^ (2 * p - 1 - i)
                ≤ ∑ _i ∈ Finset.range (2 * p), a ^ (2 * p - 1) := by
                  refine Finset.sum_le_sum fun i hi => ?_
                  have hi' : i ≤ 2 * p - 1 := by
                    have := Finset.mem_range.mp hi
                    omega
                  have hexp : a ^ (2 * p - 1) = a ^ i * a ^ (2 * p - 1 - i) := by
                    rw [← pow_add, add_tsub_cancel_of_le hi']
                  rw [hexp]
                  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hxa i)
                    (pow_nonneg ha_nonneg _)
            _ = ((2 * p : ℕ) : ℝ) * a ^ (2 * p - 1) := by
                  simp [Finset.sum_const]
        have hmul := mul_le_mul_of_nonpos_left hsum (sub_nonpos.mpr hxa)
        linarith
    have hint_sub : Integrable (fun ω => ‖X ω‖ - a) μ := hint1.sub (integrable_const a)
    have hint_mul : Integrable
        (fun ω => ((2 * p : ℕ) : ℝ) * a ^ (2 * p - 1) * (‖X ω‖ - a)) μ :=
      hint_sub.const_mul _
    have hint_lhs : Integrable
        (fun ω => a ^ (2 * p) + ((2 * p : ℕ) : ℝ) * a ^ (2 * p - 1) * (‖X ω‖ - a)) μ :=
      (integrable_const _).add hint_mul
    have hle := integral_mono hint_lhs hint2p fun ω => hpt ‖X ω‖ (norm_nonneg _)
    have hlhs_eq :
        ∫ ω, (a ^ (2 * p) + ((2 * p : ℕ) : ℝ) * a ^ (2 * p - 1) * (‖X ω‖ - a)) ∂μ =
          a ^ (2 * p) := by
      rw [integral_add (integrable_const _) hint_mul,
        integral_const, integral_const_mul, integral_sub hint1 (integrable_const a),
        integral_const]
      simp [measureReal_def, a]
    linarith
  have hmom := integral_opNorm_pow_two_mul_le n p hp X v K hK hX_meas hX_symm hX_ind hX_mean
    hX_bdd hX_var
  set B : ℝ := 17496 * maxRowVar v + 34992 * K * Real.sqrt (Real.log (n : ℝ))
  have hB_nonneg : 0 ≤ B := by
    positivity [maxRowVar_nonneg v, Real.sqrt_nonneg (Real.log (n : ℝ))]
  have hbase_le : 3 * (5832 * maxRowVar v + 5832 * K * Real.sqrt (p : ℝ)) ≤ B := by
    have h1 : 5832 * K * Real.sqrt (p : ℝ) ≤ 5832 * K * (2 * Real.sqrt (Real.log (n : ℝ))) :=
      mul_le_mul_of_nonneg_left hsqrt_p (by positivity)
    dsimp [B]
    linarith
  have hpow_le : a ^ (2 * p) ≤ B ^ (2 * p) := by
    have hinner_nonneg : 0 ≤ 5832 * maxRowVar v + 5832 * K * Real.sqrt (p : ℝ) := by
      have := maxRowVar_nonneg v
      positivity
    calc
      a ^ (2 * p) ≤ ∫ ω, ‖X ω‖ ^ (2 * p) ∂μ := hjensen
      _ ≤ (n : ℝ) * (5832 * maxRowVar v + 5832 * K * Real.sqrt (p : ℝ)) ^ (2 * p) := hmom
      _ ≤ (3 : ℝ) ^ (2 * p) * (5832 * maxRowVar v + 5832 * K * Real.sqrt (p : ℝ)) ^ (2 * p) :=
            mul_le_mul_of_nonneg_right hn_le_3pow (pow_nonneg hinner_nonneg _)
      _ = (3 * (5832 * maxRowVar v + 5832 * K * Real.sqrt (p : ℝ))) ^ (2 * p) := by
            rw [mul_pow]
      _ ≤ B ^ (2 * p) := pow_le_pow_left₀ (by positivity) hbase_le (2 * p)
  exact le_of_pow_le_pow_left₀ (by omega : 2 * p ≠ 0) hB_nonneg hpow_le

/-- **Headline Theorem 3 (High-Probability Tail Bound)**:
Under the hypotheses of `integral_opNorm_pow_two_mul_le` with `n ≥ 2`, `K > 0`, and `t ≥ 0`:
`P(‖X‖ ≥ 17496 * σ + 34992 * K * √(log n) + t) ≤ n * exp(-t^2 / (17496^2 * K^2))`. -/
theorem probReal_opNorm_ge_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (n : ℕ) (hn : 2 ≤ n)
    (X : Ω → Matrix (Fin n) (Fin n) ℝ) (v : Matrix (Fin n) (Fin n) ℝ) (K t : ℝ)
    (hK : 0 < K) (ht : 0 ≤ t)
    (hX_meas : AEStronglyMeasurable X μ)
    (hX_symm : ∀ᵐ ω ∂μ, (X ω).IsSymm)
    (hX_ind : iIndepFun (fun e : Sym2 (Fin n) => fun ω => upperEntry (X ω) e) μ)
    (hX_mean : ∀ i j, ∫ ω, X ω i j ∂μ = 0)
    (hX_bdd : ∀ i j, ∀ᵐ ω ∂μ, |X ω i j| ≤ K)
    (hX_var : ∀ i j, ∫ ω, (X ω i j) ^ 2 ∂μ ≤ (v i j) ^ 2) :
    μ.real {ω | 17496 * maxRowVar v + 34992 * K * Real.sqrt (Real.log n) + t ≤ ‖X ω‖} ≤
      (n : ℝ) * Real.exp (-(t ^ 2) / (17496 ^ 2 * K ^ 2)) := by
  have h_exp_le : Real.exp 1 ≤ 3 := by
    have h1 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
    have h2 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
      rw [Real.exp_neg] at h1
      have hpos : 0 < Real.exp (1 / 6 : ℝ) := Real.exp_pos _
      rw [inv_eq_one_div, le_div_iff₀ hpos] at h1
      linarith
    have h3 : (Real.exp (1 / 6 : ℝ)) ^ 6 ≤ (6 / 5 : ℝ) ^ 6 :=
      pow_le_pow_left₀ (Real.exp_pos _).le h2 6
    have h4 : (Real.exp (1 / 6 : ℝ)) ^ 6 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h4] at h3
    norm_num at h3
    linarith
  have hX_norm_bdd : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ (n : ℝ) * K := by
    have hall : ∀ᵐ ω ∂μ, ∀ i j : Fin n, |X ω i j| ≤ K :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hX_bdd i j
    filter_upwards [hX_symm, hall] with ω hsymm hbdd
    have h1 : ‖X ω‖ ^ 2 ≤ ((X ω) ^ 2).trace := by
      simpa using opNorm_pow_two_mul_le_trace (X ω) hsymm 1 le_rfl
    have h2 : ((X ω) ^ 2).trace ≤ ((n : ℝ) * K) ^ 2 := by
      have htr : ((X ω) ^ 2).trace = ∑ i : Fin n, ∑ j : Fin n, X ω i j * X ω j i := by
        simp [sq, Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [htr]
      calc
        ∑ i : Fin n, ∑ j : Fin n, X ω i j * X ω j i
            ≤ ∑ i : Fin n, ∑ j : Fin n, K * K := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              calc
                X ω i j * X ω j i ≤ |X ω i j * X ω j i| := le_abs_self _
                _ = |X ω i j| * |X ω j i| := abs_mul _ _
                _ ≤ K * K := mul_le_mul (hbdd i j) (hbdd j i) (abs_nonneg _) hK.le
        _ = ((n : ℝ) * K) ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]
              ring
    nlinarith [norm_nonneg (X ω), mul_nonneg (Nat.cast_nonneg n) hK.le]
  have hprob : ∀ p : ℕ, 1 ≤ p →
      μ.real {ω | Real.exp 1 * (5832 * maxRowVar v + 5832 * K * Real.sqrt p) ≤ ‖X ω‖} ≤
        (n : ℝ) * Real.exp (-(2 * (p : ℝ))) := by
    intro p hp
    set c : ℝ := 5832 * maxRowVar v + 5832 * K * Real.sqrt p
    set a : ℝ := Real.exp 1 * c
    have hc_pos : 0 < c := by
      have hp_pos : (0 : ℝ) < Real.sqrt p := Real.sqrt_pos.mpr (by exact_mod_cast hp)
      have hσ : 0 ≤ maxRowVar v := maxRowVar_nonneg v
      positivity
    have ha_pos : 0 < a := mul_pos (Real.exp_pos 1) hc_pos
    have hint : Integrable (fun ω => ‖X ω‖ ^ (2 * p)) μ := by
      refine (integrable_const (((n : ℝ) * K) ^ (2 * p))).mono'
        (hX_meas.norm.pow (2 * p)) ?_
      filter_upwards [hX_norm_bdd] with ω hω
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hω _
    have hmarkov : a ^ (2 * p) * μ.real {ω | a ^ (2 * p) ≤ ‖X ω‖ ^ (2 * p)} ≤
        ∫ ω, ‖X ω‖ ^ (2 * p) ∂μ :=
      mul_meas_ge_le_integral_of_nonneg
        (ae_of_all _ fun ω => pow_nonneg (norm_nonneg _) _) hint (a ^ (2 * p))
    have hsub : {ω | a ≤ ‖X ω‖} ⊆ {ω | a ^ (2 * p) ≤ ‖X ω‖ ^ (2 * p)} :=
      fun ω hω => pow_le_pow_left₀ ha_pos.le hω _
    have h1 : a ^ (2 * p) * μ.real {ω | a ≤ ‖X ω‖} ≤ (n : ℝ) * c ^ (2 * p) := by
      calc
        a ^ (2 * p) * μ.real {ω | a ≤ ‖X ω‖}
            ≤ a ^ (2 * p) * μ.real {ω | a ^ (2 * p) ≤ ‖X ω‖ ^ (2 * p)} :=
              mul_le_mul_of_nonneg_left (measureReal_mono hsub) (pow_nonneg ha_pos.le _)
        _ ≤ ∫ ω, ‖X ω‖ ^ (2 * p) ∂μ := hmarkov
        _ ≤ (n : ℝ) * c ^ (2 * p) :=
              integral_opNorm_pow_two_mul_le n p hp X v K hK.le hX_meas hX_symm hX_ind
                hX_mean hX_bdd hX_var
    have ha_pow : a ^ (2 * p) = Real.exp (2 * (p : ℝ)) * c ^ (2 * p) := by
      rw [show a = Real.exp 1 * c from rfl, mul_pow, ← Real.exp_nat_mul]
      push_cast
      ring_nf
    rw [ha_pow] at h1
    have hcp_pos : 0 < c ^ (2 * p) := pow_pos hc_pos _
    have hexp_pos : 0 < Real.exp (2 * (p : ℝ)) := Real.exp_pos _
    have h2 : Real.exp (2 * (p : ℝ)) * μ.real {ω | a ≤ ‖X ω‖} ≤ (n : ℝ) := by
      nlinarith
    rw [Real.exp_neg]
    calc
      μ.real {ω | a ≤ ‖X ω‖}
          = (Real.exp (2 * (p : ℝ)) * μ.real {ω | a ≤ ‖X ω‖}) * (Real.exp (2 * (p : ℝ)))⁻¹ := by
            field_simp [hexp_pos.ne']
      _ ≤ (n : ℝ) * (Real.exp (2 * (p : ℝ)))⁻¹ :=
            mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hexp_pos.le)
  have hlog_ge : (1 : ℝ) ≤ 2 * Real.sqrt (Real.log n) := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h16 : Real.exp 1 ≤ (2 : ℝ) ^ (4 : ℕ) := by
      have h24 : (2 : ℝ) ^ (4 : ℕ) = 16 := by norm_num
      linarith
    have h4log2 : (1 : ℝ) ≤ 4 * Real.log 2 := by
      have h := Real.log_le_log (Real.exp_pos 1) h16
      rw [Real.log_exp, Real.log_pow] at h
      simpa using h
    have hlog2_le : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2
    have hquarter : (1 / 4 : ℝ) ≤ Real.log n := by linarith
    have hsqrt : (1 / 2 : ℝ) ≤ Real.sqrt (Real.log n) := by
      have h := Real.sqrt_le_sqrt hquarter
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h
      exact h
    linarith
  set u : ℝ := t ^ 2 / (17496 ^ 2 * K ^ 2)
  have hden_pos : (0 : ℝ) < 17496 ^ 2 * K ^ 2 := by positivity
  by_cases hu : u < 1
  · have hthresh :
        Real.exp 1 * (5832 * maxRowVar v + 5832 * K * Real.sqrt (1 : ℕ)) ≤
          17496 * maxRowVar v + 34992 * K * Real.sqrt (Real.log n) + t := by
      have hσ : 0 ≤ maxRowVar v := maxRowVar_nonneg v
      have hsum_nonneg : 0 ≤ 5832 * maxRowVar v + 5832 * K * Real.sqrt (1 : ℕ) := by positivity
      calc
        Real.exp 1 * (5832 * maxRowVar v + 5832 * K * Real.sqrt (1 : ℕ))
            ≤ 3 * (5832 * maxRowVar v + 5832 * K * Real.sqrt (1 : ℕ)) :=
              mul_le_mul_of_nonneg_right h_exp_le hsum_nonneg
        _ = 17496 * maxRowVar v + 17496 * K := by simp; ring
        _ ≤ 17496 * maxRowVar v + 34992 * K * Real.sqrt (Real.log n) + t := by
              nlinarith [hK, ht, hlog_ge]
    have hsub :
        {ω | 17496 * maxRowVar v + 34992 * K * Real.sqrt (Real.log n) + t ≤ ‖X ω‖} ⊆
          {ω | Real.exp 1 * (5832 * maxRowVar v + 5832 * K * Real.sqrt (1 : ℕ)) ≤ ‖X ω‖} :=
      fun ω hω => hthresh.trans hω
    calc
      μ.real {ω | 17496 * maxRowVar v + 34992 * K * Real.sqrt (Real.log n) + t ≤ ‖X ω‖}
          ≤ μ.real {ω | Real.exp 1 * (5832 * maxRowVar v + 5832 * K * Real.sqrt (1 : ℕ)) ≤ ‖X ω‖} :=
            measureReal_mono hsub
      _ ≤ (n : ℝ) * Real.exp (-(2 * ((1 : ℕ) : ℝ))) := hprob 1 le_rfl
      _ ≤ (n : ℝ) * Real.exp (-t ^ 2 / (17496 ^ 2 * K ^ 2)) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg n)
            have hneg : -t ^ 2 / (17496 ^ 2 * K ^ 2) = -u := by
              simp only [u, neg_div]
            rw [hneg]
            norm_num
            linarith
  · push Not at hu
    set p : ℕ := Nat.floor u
    have hp : 1 ≤ p := Nat.le_floor (by simpa using hu)
    have hp_le_u : (p : ℝ) ≤ u := Nat.floor_le (by positivity)
    have hu_lt : u < (p : ℝ) + 1 := Nat.lt_floor_add_one u
    have hp_sqrt : Real.sqrt p ≤ t / (17496 * K) := by
      have hu_eq : u = (t / (17496 * K)) ^ 2 := by
        simp only [u]
        field_simp
      rw [hu_eq] at hp_le_u
      have h := Real.sqrt_le_sqrt hp_le_u
      rw [Real.sqrt_sq (by positivity)] at h
      exact h
    have hthresh :
        Real.exp 1 * (5832 * maxRowVar v + 5832 * K * Real.sqrt p) ≤
          17496 * maxRowVar v + 34992 * K * Real.sqrt (Real.log n) + t := by
      have hσ : 0 ≤ maxRowVar v := maxRowVar_nonneg v
      have hsum_nonneg : 0 ≤ 5832 * maxRowVar v + 5832 * K * Real.sqrt p := by positivity
      have hKp : 17496 * K * Real.sqrt p ≤ t := by
        have h := mul_le_mul_of_nonneg_left hp_sqrt (by positivity : (0 : ℝ) ≤ 17496 * K)
        have hcancel : 17496 * K * (t / (17496 * K)) = t := by field_simp
        linarith
      have hlog_nonneg : 0 ≤ 34992 * K * Real.sqrt (Real.log n) := by positivity
      calc
        Real.exp 1 * (5832 * maxRowVar v + 5832 * K * Real.sqrt p)
            ≤ 3 * (5832 * maxRowVar v + 5832 * K * Real.sqrt p) :=
              mul_le_mul_of_nonneg_right h_exp_le hsum_nonneg
        _ = 17496 * maxRowVar v + 17496 * K * Real.sqrt p := by ring
        _ ≤ 17496 * maxRowVar v + 34992 * K * Real.sqrt (Real.log n) + t := by linarith
    have hsub :
        {ω | 17496 * maxRowVar v + 34992 * K * Real.sqrt (Real.log n) + t ≤ ‖X ω‖} ⊆
          {ω | Real.exp 1 * (5832 * maxRowVar v + 5832 * K * Real.sqrt p) ≤ ‖X ω‖} :=
      fun ω hω => hthresh.trans hω
    calc
      μ.real {ω | 17496 * maxRowVar v + 34992 * K * Real.sqrt (Real.log n) + t ≤ ‖X ω‖}
          ≤ μ.real {ω | Real.exp 1 * (5832 * maxRowVar v + 5832 * K * Real.sqrt p) ≤ ‖X ω‖} :=
            measureReal_mono hsub
      _ ≤ (n : ℝ) * Real.exp (-(2 * (p : ℝ))) := hprob p hp
      _ ≤ (n : ℝ) * Real.exp (-t ^ 2 / (17496 ^ 2 * K ^ 2)) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg n)
            have hneg : -t ^ 2 / (17496 ^ 2 * K ^ 2) = -u := by
              simp only [u, neg_div]
            rw [hneg]
            have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
            linarith

/-! ### Section 7: Centered Inhomogeneous Symmetric Bernoulli Adjacency Matrix Corollaries -/

/-- For a `{0, 1}`-valued random variable `B` with mean `q = E[B]`, we have `0 ≤ q ≤ 1`,
`|B - q| ≤ 1` a.s., and `E[(B - q)^2] = q * (1 - q)`. -/
lemma centered_bernoulli_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (B : Ω → ℝ) (q : ℝ)
    (hB_meas : AEMeasurable B μ)
    (hB_val : ∀ᵐ ω ∂μ, B ω = 0 ∨ B ω = 1)
    (hB_mean : ∫ ω, B ω ∂μ = q) :
    0 ≤ q ∧ q ≤ 1 ∧ (∀ᵐ ω ∂μ, |B ω - q| ≤ 1) ∧
      ∫ ω, (B ω - q) ^ 2 ∂μ = q * (1 - q) := by
  have hB_int : Integrable B μ :=
    Integrable.of_bound hB_meas.aestronglyMeasurable 1
      (by
        filter_upwards [hB_val] with ω hω
        rcases hω with h | h <;> simp [h])
  have hq0 : 0 ≤ q := by
    rw [← hB_mean]
    exact integral_nonneg_of_ae
      (by
        filter_upwards [hB_val] with ω hω
        rcases hω with h | h <;> simp [h])
  have hq1 : q ≤ 1 := by
    rw [← hB_mean]
    calc
      ∫ ω, B ω ∂μ ≤ ∫ _ : Ω, (1 : ℝ) ∂μ :=
        integral_mono_ae hB_int (integrable_const 1)
          (by
            filter_upwards [hB_val] with ω hω
            rcases hω with h | h <;> simp [h])
      _ = 1 := by simp
  have habs : ∀ᵐ ω ∂μ, |B ω - q| ≤ 1 := by
    filter_upwards [hB_val] with ω hω
    rcases hω with h | h <;> rw [h, abs_le] <;> constructor <;> linarith
  have hvar : ∫ ω, (B ω - q) ^ 2 ∂μ = q * (1 - q) := by
    have h_ae : (fun ω => (B ω - q) ^ 2) =ᵐ[μ] fun ω => (1 - 2 * q) * B ω + q ^ 2 := by
      filter_upwards [hB_val] with ω hω
      rcases hω with h | h <;> rw [h] <;> ring
    rw [integral_congr_ae h_ae, integral_add (hB_int.const_mul _) (integrable_const _),
      integral_const_mul, hB_mean]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  exact ⟨hq0, hq1, habs, hvar⟩

/-- **Headline Corollary 4 (Bernoulli Adjacency Matrix Expected Norm Bound)**:
Let `A` be an `n × n` (`n ≥ 2`) symmetric random adjacency matrix with independent `{0, 1}`
upper-triangular entries and edge-probability matrix `p` (`E[A_{ij}] = p_{ij}`). Setting
`σ = (max_i ∑_j p_{ij}(1 - p_{ij}))^{1/2}`:
`E[‖A - p‖] ≤ 17496 * σ + 34992 * √(log n)`. -/
theorem bernoulli_integral_opNorm_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (n : ℕ) (hn : 2 ≤ n)
    (A : Ω → Matrix (Fin n) (Fin n) ℝ) (p : Matrix (Fin n) (Fin n) ℝ)
    (hA_meas : AEStronglyMeasurable A μ)
    (hA_symm : ∀ᵐ ω ∂μ, (A ω).IsSymm)
    (hA_ind : iIndepFun (fun e : Sym2 (Fin n) => fun ω => upperEntry (A ω) e) μ)
    (hA_val : ∀ i j, ∀ᵐ ω ∂μ, A ω i j = 0 ∨ A ω i j = 1)
    (hA_mean : ∀ i j, ∫ ω, A ω i j ∂μ = p i j) :
    ∫ ω, ‖A ω - p‖ ∂μ ≤
      17496 * bernoulliMaxRowStd p + 34992 * Real.sqrt (Real.log n) := by
  have hA_entry_meas : ∀ i j, AEMeasurable (fun ω => A ω i j) μ := fun i j => by
    let evalij : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun M => M i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact (evalij.continuous_of_finiteDimensional.comp_aestronglyMeasurable hA_meas).aemeasurable
  have hmom : ∀ i j, 0 ≤ p i j ∧ p i j ≤ 1 ∧ (∀ᵐ ω ∂μ, |A ω i j - p i j| ≤ 1) ∧
      ∫ ω, (A ω i j - p i j) ^ 2 ∂μ = p i j * (1 - p i j) := fun i j =>
    centered_bernoulli_moments (fun ω => A ω i j) (p i j) (hA_entry_meas i j) (hA_val i j)
      (hA_mean i j)
  have hp_symm : p.IsSymm := by
    ext i j
    rw [Matrix.transpose_apply, ← hA_mean j i, ← hA_mean i j]
    exact integral_congr_ae (hA_symm.mono fun ω hω => hω.apply i j)
  have hA_int : ∀ i j, Integrable (fun ω => A ω i j) μ := fun i j =>
    Integrable.of_bound (hA_entry_meas i j).aestronglyMeasurable 1
      ((hA_val i j).mono fun ω hω => by rcases hω with h | h <;> simp [h])
  let v : Matrix (Fin n) (Fin n) ℝ := fun i j => Real.sqrt (p i j * (1 - p i j))
  have hv_sq : ∀ i j, (v i j) ^ 2 = p i j * (1 - p i j) := fun i j =>
    Real.sq_sqrt (mul_nonneg (hmom i j).1 (sub_nonneg.mpr (hmom i j).2.1))
  have hv_eq : maxRowVar v = bernoulliMaxRowStd p := by
    unfold maxRowVar bernoulliMaxRowStd
    split_ifs with h
    · congr 1
      exact Finset.sup'_congr _ rfl fun i _ => Finset.sum_congr rfl fun j _ => hv_sq i j
    · rfl
  have hX_ind : iIndepFun (fun e : Sym2 (Fin n) => fun ω => upperEntry (A ω - p) e) μ := by
    have h_eq : (fun e : Sym2 (Fin n) => fun ω => upperEntry (A ω - p) e) =
        (fun e => (fun x => x - upperEntry p e) ∘ (fun ω => upperEntry (A ω) e)) := by
      funext e ω
      exact Sym2.inductionOn e fun i j => rfl
    rw [h_eq]
    exact hA_ind.comp (fun e x => x - upperEntry p e) (fun e => measurable_id.sub measurable_const)
  have h := integral_opNorm_le n hn (fun ω => A ω - p) v 1 zero_le_one
    (hA_meas.sub aestronglyMeasurable_const)
    (hA_symm.mono fun ω hω => hω.sub hp_symm)
    hX_ind
    (fun i j => by
      simp only [Matrix.sub_apply]
      rw [integral_sub (hA_int i j) (integrable_const (p i j)), hA_mean i j, integral_const,
        probReal_univ, one_smul, sub_self])
    (fun i j => (hmom i j).2.2.1)
    (fun i j => le_of_eq (by
      simp only [Matrix.sub_apply]
      rw [(hmom i j).2.2.2, hv_sq i j]))
  simpa only [hv_eq, mul_one] using h

/-- **Headline Corollary 5 (Bernoulli Adjacency Matrix Tail Bound)**:
Under the hypotheses of `bernoulli_integral_opNorm_le`, for every `t ≥ 0`:
`P(‖A - p‖ ≥ 17496 * σ + 34992 * √(log n) + t) ≤ n * exp(-t^2 / 17496^2)`. -/
theorem bernoulli_probReal_opNorm_ge_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (n : ℕ) (hn : 2 ≤ n)
    (A : Ω → Matrix (Fin n) (Fin n) ℝ) (p : Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) (ht : 0 ≤ t)
    (hA_meas : AEStronglyMeasurable A μ)
    (hA_symm : ∀ᵐ ω ∂μ, (A ω).IsSymm)
    (hA_ind : iIndepFun (fun e : Sym2 (Fin n) => fun ω => upperEntry (A ω) e) μ)
    (hA_val : ∀ i j, ∀ᵐ ω ∂μ, A ω i j = 0 ∨ A ω i j = 1)
    (hA_mean : ∀ i j, ∫ ω, A ω i j ∂μ = p i j) :
    μ.real {ω | 17496 * bernoulliMaxRowStd p + 34992 * Real.sqrt (Real.log n) + t ≤ ‖A ω - p‖} ≤
      (n : ℝ) * Real.exp (-(t ^ 2) / 17496 ^ 2) := by
  let X : Ω → Matrix (Fin n) (Fin n) ℝ := fun ω => A ω - p
  have hA_entry_meas : ∀ i j, AEStronglyMeasurable (fun ω => A ω i j) μ := fun i j =>
    (LinearMap.continuous_of_finiteDimensional
      ({ toFun := fun M : Matrix (Fin n) (Fin n) ℝ => M i j
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } :
        Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ)).comp_aestronglyMeasurable hA_meas
  have hmom : ∀ i j, 0 ≤ p i j ∧ p i j ≤ 1 ∧ (∀ᵐ ω ∂μ, |A ω i j - p i j| ≤ 1) ∧
      ∫ ω, (A ω i j - p i j) ^ 2 ∂μ = p i j * (1 - p i j) := fun i j =>
    centered_bernoulli_moments (fun ω => A ω i j) (p i j)
      (hA_entry_meas i j).aemeasurable (hA_val i j) (hA_mean i j)
  let v : Matrix (Fin n) (Fin n) ℝ := fun i j => Real.sqrt (p i j * (1 - p i j))
  have hv_sq : ∀ i j, (v i j) ^ 2 = p i j * (1 - p i j) := fun i j =>
    Real.sq_sqrt (mul_nonneg (hmom i j).1 (sub_nonneg.mpr (hmom i j).2.1))
  have hmax : maxRowVar v = bernoulliMaxRowStd p := by
    simp only [maxRowVar, bernoulliMaxRowStd, hv_sq]
  have hp_symm : p.IsSymm := by
    ext i j
    change p j i = p i j
    rw [← hA_mean j i, ← hA_mean i j]
    refine integral_congr_ae ?_
    filter_upwards [hA_symm] with ω hω
    exact hω.apply i j
  have hX_symm : ∀ᵐ ω ∂μ, (X ω).IsSymm := by
    filter_upwards [hA_symm] with ω hω
    exact hω.sub hp_symm
  have hX_ind : iIndepFun (fun e : Sym2 (Fin n) => fun ω => upperEntry (X ω) e) μ := by
    have hcomp := hA_ind.comp (fun e x => x - upperEntry p e)
      (fun e => measurable_id.sub measurable_const)
    have hfun : (fun e : Sym2 (Fin n) => fun ω => upperEntry (X ω) e) =
        (fun e : Sym2 (Fin n) => fun ω => upperEntry (A ω) e - upperEntry p e) := by
      ext e ω
      induction e using Sym2.ind with
      | _ i j => rfl
    rwa [hfun]
  have hX_mean : ∀ i j, ∫ ω, X ω i j ∂μ = 0 := by
    intro i j
    have hA_int : Integrable (fun ω => A ω i j) μ := by
      refine Integrable.of_bound (hA_entry_meas i j) 1 ?_
      filter_upwards [hA_val i j] with ω hω
      rcases hω with h0 | h0 <;> simp [h0]
    change ∫ ω, (A ω i j - p i j) ∂μ = 0
    rw [integral_sub hA_int (integrable_const _), hA_mean i j, integral_const]
    simp
  have hres := probReal_opNorm_ge_le n hn X v 1 t one_pos ht
    (hA_meas.sub aestronglyMeasurable_const)
    hX_symm hX_ind hX_mean
    (fun i j => (hmom i j).2.2.1)
    (fun i j => by rw [hv_sq]; exact le_of_eq (hmom i j).2.2.2)
  simpa [X, hmax] using hres

end PaperLib.Probability.RandomMatrix.InhomogeneousBernoulliNorm
