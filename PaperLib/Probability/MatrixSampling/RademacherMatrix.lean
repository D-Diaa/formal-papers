module

public import PaperLib.Analysis.BanachLocalTheory.Khintchine
public import PaperLib.Analysis.Matrix.LiebConcavity
public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Symmetric Matrix Rademacher Inequalities and Rank-One Matrix Khintchine Bounds

For real symmetric matrices under `Matrix.Norms.L2Operator` and `MatrixOrder`, this module proves:

1. **Symmetric Matrix Rademacher Hoeffding MGF, Tail, and $L^p$ Moment Bounds**:
   Combining `Real.cosh_le_exp_half_sq` with Lieb's concavity inequality
   (`Matrix.finset_sum_weight_trace_exp_add_le`) yields the Laplace-transform bound
   `𝔼_ε Tr exp(θ ∑ ε_i A_i) ≤ Tr exp((θ^2 / 2) ∑ A_i^2)`, the sub-Gaussian hypercube tail bound
   `≤ 2 |n| exp(-t^2 / (2 σ^2))`, and the Rudelson–Vershynin additive $L^p$ Rademacher bound
   `(𝔼_ε ‖∑ ε_i A_i‖_2^p)^(1/p) ≤ 64 √(p + log |n|) ‖∑ A_i^2‖_2^(1/2)` for all `1 ≤ p`.
2. **Sub-Gaussian $L^p$-Moment-to-Tail Inequalities**:
   If `(∫ |Z|^p ∂μ)^(1/p) ≤ K √p` for all `1 ≤ p`, optimizing Markov's inequality at
   `p = t^2 / (e K^2)` yields `μ.real {ω | t < |Z ω|} ≤ 2 exp(-t^2 / (2 e K^2))` for all `0 ≤ t`.
3. **Rank-One Matrix Khintchine Inequality and Subspace-Dimension Reduction**:
   Specializing to `vecMulVec (y i).ofLp (y i).ofLp` (`y : ι → EuclideanSpace ℝ n`) together with
   an orthonormal basis reduction onto `Submodule.span ℝ (Set.range y)` yields the dimension-optimal
   bound replacing `Fintype.card n` by `min (Fintype.card n) (Fintype.card ι)` (and hence by
   `Fintype.card ι`, independent of the ambient dimension `n`), plus a `Fin 2` non-vacuity witness.

## Main declarations

* `Matrix.expect_trace_exp_add_rademacher_sum_le`, `Matrix.expect_trace_exp_rademacher_sum_le`,
  `Matrix.rademacher_prob_l2OpNorm_sum_ge_le`, `Matrix.rademacher_lp_l2OpNorm_sum_le`
* `ProbabilityTheory.expect_rpow_le_of_subgaussian_tail`,
  `ProbabilityTheory.rpow_moment_le_of_measureReal_ge_le`,
  `ProbabilityTheory.measureReal_gt_le_of_rpow_moment_le`,
  `ProbabilityTheory.measureReal_ge_le_of_rpow_moment_le`
* `Matrix.vecMulVec_self_sq`,
  `Matrix.l2_opNorm_vecMulVec_self`, `Matrix.rademacher_lp_vecMulVec_sum_le`,
  `Matrix.rademacher_lp_vecMulVec_sum_le_finrank_span`,
  `Matrix.rademacher_lp_vecMulVec_sum_le_card_support`,
  `Matrix.rademacher_lp_vecMulVec_sum_le_min_card`,
  `Matrix.rademacher_lp_vecMulVec_sum_le_card_index`,
  `Matrix.exists_rademacher_rankOne_khintchine_witness`
-/

public section

noncomputable section

open Finset MeasureTheory NormedSpace ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

/-! ### 1. Symmetric Matrix Rademacher Hoeffding MGF, Tail, and $L^p$ Moment Bounds -/

section RademacherHoeffding

private lemma isSymm_finsetSum_local {d ι : Type*} {s : Finset ι} {f : ι → Matrix d d ℝ}
    (hf : ∀ i ∈ s, (f i).IsSymm) : (∑ i ∈ s, f i).IsSymm := by
  classical
  induction s using Finset.induction with
  | empty => simp [IsSymm]
  | @insert a s' ha ih =>
    rw [sum_insert ha]
    exact (hf a (mem_insert_self a s')).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma posSemidef_trace_nonneg_local {d : Type*} [Fintype d] {V : Matrix d d ℝ}
    (hV : V.PosSemidef) : 0 ≤ V.trace := by
  classical
  rw [hV.isHermitian.trace_eq_sum_eigenvalues]
  exact sum_nonneg fun i _ ↦ hV.eigenvalues_nonneg i

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

private lemma cfc_real_exp_eq_exp_symm {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    cfc Real.exp A = exp A := by
  let inst_na : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
  exact CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint

private lemma half_exp_add_exp_neg_le_exp_half_sq {A : Matrix n n ℝ} (hA : A.IsSymm) :
    (1 / 2 : ℝ) • exp A + (1 / 2 : ℝ) • exp (-A) ≤ exp ((1 / 2 : ℝ) • A ^ 2) := by
  let inst_na : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
  have hH : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  have hneg : (-A).IsHermitian := hH.neg
  have hsq : ((1 / 2 : ℝ) • A ^ 2).IsHermitian :=
    isHermitian_iff_isSymm.mpr ((by rw [sq, IsSymm, transpose_mul, hA.eq] : (A ^ 2).IsSymm).smul _)
  have hfin := A.finite_real_spectrum
  rw [← cfc_real_exp_eq_exp_symm hH, ← cfc_real_exp_eq_exp_symm hneg,
    ← cfc_real_exp_eq_exp_symm hsq]
  have hneg_cfc : cfc Real.exp (-A) = cfc (fun x : ℝ ↦ Real.exp (-x)) A := by
    rw [show -A = (-1 : ℝ) • A by simp,
      ← cfc_comp_smul (-1 : ℝ) Real.exp A Real.continuous_exp.continuousOn hH.isSelfAdjoint]
    exact cfc_congr fun x _ ↦ by simp
  have hsq_cfc : cfc Real.exp ((1 / 2 : ℝ) • A ^ 2) =
      cfc (fun x : ℝ ↦ Real.exp (x ^ 2 / 2)) A := by
    have h1 : (1 / 2 : ℝ) • A ^ 2 = cfc (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) A := by
      rw [← cfc_pow_id (R := ℝ) A 2 hH.isSelfAdjoint,
        ← cfc_const_mul (1 / 2 : ℝ) (fun x : ℝ ↦ x ^ 2) A (hfin.continuousOn _)]
    rw [h1, ← cfc_comp Real.exp (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) A]
    exact cfc_congr fun x _ ↦ by simp only [Function.comp_apply]; ring_nf
  have hlhs_cfc : (1 / 2 : ℝ) • cfc Real.exp A +
      (1 / 2 : ℝ) • cfc (fun x : ℝ ↦ Real.exp (-x)) A =
      cfc (fun x : ℝ ↦ (Real.exp x + Real.exp (-x)) / 2) A := by
    rw [← cfc_const_mul (1 / 2 : ℝ) Real.exp A (hfin.continuousOn _),
      ← cfc_const_mul (1 / 2 : ℝ) (fun x : ℝ ↦ Real.exp (-x)) A (hfin.continuousOn _),
      ← cfc_add A (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.exp x)
        (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-x)) (hfin.continuousOn _) (hfin.continuousOn _)]
    exact cfc_congr fun x _ ↦ by ring
  rw [hneg_cfc, hsq_cfc, hlhs_cfc]
  refine cfc_mono (fun x _ ↦ ?_) (hfin.continuousOn _) (hfin.continuousOn _)
  simpa only [Real.cosh_eq] using Real.cosh_le_exp_half_sq x

private lemma expect_trace_exp_add_single_le {H A : Matrix n n ℝ} (hH : H.IsSymm) (hA : A.IsSymm) :
    ((exp (H + A)).trace + (exp (H - A)).trace) / 2 ≤
      (exp (H + (1 / 2 : ℝ) • A ^ 2)).trace := by
  let inst_na : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
  have hne : (1 : ℤˣ) ≠ -1 := by decide
  let w : ℤˣ → ℝ := fun _ ↦ 1 / 2
  let Z : ℤˣ → Matrix n n ℝ := fun u ↦ (u : ℝ) • A
  have hw : ∀ u ∈ (Finset.univ : Finset ℤˣ), 0 ≤ w u := fun _ _ ↦ by norm_num [w]
  have hw1 : ∑ u ∈ (Finset.univ : Finset ℤˣ), w u = 1 := by
    rw [TauCeti.univ_units_int, Finset.sum_pair hne]; norm_num [w]
  have hZ : ∀ u ∈ (Finset.univ : Finset ℤˣ), (Z u).IsSymm := fun u _ ↦ hA.smul (u : ℝ)
  have hlieb := finset_sum_weight_trace_exp_add_le Finset.univ hH hw hw1 hZ
  have hlhs : ((exp (H + A)).trace + (exp (H - A)).trace) / 2 =
      ∑ u ∈ (Finset.univ : Finset ℤˣ), w u * (exp (H + Z u)).trace := by
    rw [TauCeti.univ_units_int, Finset.sum_pair hne]
    simp only [w, Z, Units.val_one, Int.cast_one, one_smul, Units.val_neg, Int.cast_neg,
      neg_smul, ← sub_eq_add_neg]
    ring
  have hsum_exp : ∑ u ∈ (Finset.univ : Finset ℤˣ), w u • exp (Z u) =
      (1 / 2 : ℝ) • exp A + (1 / 2 : ℝ) • exp (-A) := by
    rw [TauCeti.univ_units_int, Finset.sum_pair hne]
    simp [w, Z]
  have hpos : ((1 / 2 : ℝ) • exp A + (1 / 2 : ℝ) • exp (-A)).PosDef := by
    have hH_A : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
    exact (hH_A.posDef_exp.smul (by norm_num : (0 : ℝ) < 1 / 2)).add
      (hH_A.neg.posDef_exp.smul (by norm_num : (0 : ℝ) < 1 / 2))
  have hsq_herm : ((1 / 2 : ℝ) • A ^ 2).IsHermitian :=
    isHermitian_iff_isSymm.mpr ((by rw [sq, IsSymm, transpose_mul, hA.eq] : (A ^ 2).IsSymm).smul _)
  have hlog : cfc Real.log (∑ u ∈ (Finset.univ : Finset ℤˣ), w u • exp (Z u)) ≤
      (1 / 2 : ℝ) • A ^ 2 := by
    rw [hsum_exp]
    exact (cfc_log_le_cfc_log_of_le hpos (half_exp_add_exp_neg_le_exp_half_sq hA)).trans_eq
      hsq_herm.cfc_log_exp
  have hlog_symm : (cfc Real.log (∑ u ∈ (Finset.univ : Finset ℤˣ), w u • exp (Z u))).IsSymm :=
    isHermitian_iff_isSymm.mp (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _))
  rw [hlhs]
  exact hlieb.trans (trace_exp_le_of_le_real (hH.add hlog_symm) (add_le_add_right hlog H))

/-- **Iterated Rademacher matrix Hoeffding MGF inequality with background `H`.** For symmetric
`H : Matrix n n ℝ` and symmetric `A : ι → Matrix n n ℝ`, averaging `Tr exp(H + ∑ i, ε_i A_i)` over
uniform signs `ε : ι → ℤˣ` is bounded by `Tr exp(H + (1 / 2) ∑ i, A_i^2)`. -/
theorem expect_trace_exp_add_rademacher_sum_le {H : Matrix n n ℝ} (hH : H.IsSymm)
    {A : ι → Matrix n n ℝ} (hA : ∀ i, (A i).IsSymm) :
    (𝔼 ε : ι → ℤˣ, (exp (H + ∑ i, (ε i : ℝ) • A i)).trace) ≤
      (exp (H + (1 / 2 : ℝ) • ∑ i, (A i) ^ 2)).trace := by
  have hfin : ∀ (m : ℕ) (H₀ : Matrix n n ℝ), H₀.IsSymm →
      ∀ (B : Fin m → Matrix n n ℝ), (∀ j, (B j).IsSymm) →
        (𝔼 ε : Fin m → ℤˣ, (exp (H₀ + ∑ j, ε j • B j)).trace) ≤
          (exp (H₀ + (1 / 2 : ℝ) • ∑ j, (B j) ^ 2)).trace := by
    intro m
    induction m with
    | zero => intro H₀ _ B _; simp
    | succ m ih =>
      intro H₀ hH₀ B hB
      rw [TauCeti.expect_fin_succ_units B (fun M ↦ (exp (H₀ + M)).trace)]
      have hstep : (𝔼 δ : Fin m → ℤˣ,
            ((exp (H₀ + (∑ j, δ j • B j.succ + B 0))).trace +
              (exp (H₀ + (∑ j, δ j • B j.succ - B 0))).trace) / 2) =
          ((𝔼 δ : Fin m → ℤˣ, (exp ((H₀ + B 0) + ∑ j, δ j • B j.succ)).trace) +
            (𝔼 δ : Fin m → ℤˣ, (exp ((H₀ - B 0) + ∑ j, δ j • B j.succ)).trace)) / 2 := by
        simp_rw [div_eq_mul_inv, add_mul, Finset.expect_add_distrib, ← Finset.expect_mul]
        congr 2
        · refine Finset.expect_congr rfl fun δ _ ↦ ?_
          rw [show H₀ + (∑ j, δ j • B j.succ + B 0) = (H₀ + B 0) + ∑ j, δ j • B j.succ by abel]
        · refine Finset.expect_congr rfl fun δ _ ↦ ?_
          rw [show H₀ + (∑ j, δ j • B j.succ - B 0) = (H₀ - B 0) + ∑ j, δ j • B j.succ by abel]
      rw [hstep]
      have hi1 := ih (H₀ + B 0) (hH₀.add (hB 0)) (fun j ↦ B j.succ) (fun j ↦ hB j.succ)
      have hi2 := ih (H₀ - B 0) (hH₀.sub (hB 0)) (fun j ↦ B j.succ) (fun j ↦ hB j.succ)
      set S : Matrix n n ℝ := (1 / 2 : ℝ) • ∑ j : Fin m, (B j.succ) ^ 2
      have hS : S.IsSymm := (isSymm_finsetSum_local fun j _ ↦ by
        rw [sq, IsSymm, transpose_mul, (hB j.succ).eq]).smul _
      have hmid : ((exp ((H₀ + B 0) + S)).trace + (exp ((H₀ - B 0) + S)).trace) / 2 ≤
          (exp ((H₀ + S) + (1 / 2 : ℝ) • (B 0) ^ 2)).trace := by
        rw [show (H₀ + B 0) + S = (H₀ + S) + B 0 by abel,
          show (H₀ - B 0) + S = (H₀ + S) - B 0 by abel]
        exact expect_trace_exp_add_single_le (hH₀.add hS) (hB 0)
      have hgoal_eq : (H₀ + S) + (1 / 2 : ℝ) • (B 0) ^ 2 =
          H₀ + (1 / 2 : ℝ) • ∑ j : Fin (m + 1), (B j) ^ 2 := by
        dsimp only [S]
        rw [Fin.sum_univ_succ, smul_add]
        abel
      linarith [hgoal_eq ▸ hmid]
  let e := Fintype.equivFin ι
  have h := hfin (Fintype.card ι) H hH (A ∘ e.symm) (fun j ↦ hA (e.symm j))
  have hlhs : (𝔼 ε : Fin (Fintype.card ι) → ℤˣ,
        (exp (H + ∑ j, ε j • (A ∘ e.symm) j)).trace) =
      𝔼 ε : ι → ℤˣ, (exp (H + ∑ i, (ε i : ℝ) • A i)).trace := by
    refine Fintype.expect_equiv (e.symm.arrowCongr (Equiv.refl ℤˣ)) _ _ fun δ ↦ ?_
    congr 3
    rw [← e.symm.sum_comp (fun i ↦ (((e.symm.arrowCongr (Equiv.refl ℤˣ)) δ i : ℤˣ) : ℝ) • A i)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Function.comp_apply, Equiv.arrowCongr_apply, Equiv.refl_apply, Equiv.symm_symm,
      Equiv.apply_symm_apply, Units.smul_def, Int.cast_smul_eq_zsmul]
  have hrhs : ∑ j, ((A ∘ e.symm) j) ^ 2 = ∑ i, (A i) ^ 2 :=
    e.symm.sum_comp (fun i ↦ (A i) ^ 2)
  rwa [hlhs, hrhs] at h

/-- **Symmetric matrix Rademacher Hoeffding MGF bound.** For symmetric `A : ι → Matrix n n ℝ` and
`θ : ℝ`, `𝔼_ε Tr exp(θ ∑ ε_i A_i) ≤ Tr exp((θ^2 / 2) ∑ A_i^2)`. -/
theorem expect_trace_exp_rademacher_sum_le {A : ι → Matrix n n ℝ} (hA : ∀ i, (A i).IsSymm)
    (θ : ℝ) :
    (𝔼 ε : ι → ℤˣ, (exp (θ • ∑ i, (ε i : ℝ) • A i)).trace) ≤
      (exp ((θ ^ 2 / 2 : ℝ) • ∑ i, (A i) ^ 2)).trace := by
  have h := expect_trace_exp_add_rademacher_sum_le (H := 0) isSymm_zero
    (A := fun i ↦ θ • A i) (fun i ↦ (hA i).smul θ)
  simp only [zero_add] at h
  have hlhs : ∀ ε : ι → ℤˣ, (∑ i, (ε i : ℝ) • (θ • A i)) = θ • ∑ i, (ε i : ℝ) • A i := by
    intro ε; rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
  have hrhs : (1 / 2 : ℝ) • ∑ i, (θ • A i) ^ 2 = (θ ^ 2 / 2 : ℝ) • ∑ i, (A i) ^ 2 := by
    simp_rw [smul_pow, ← Finset.smul_sum, smul_smul]; ring_nf
  simpa only [hlhs, hrhs] using h

private lemma exp_lambdaMax_le_trace_exp [Nonempty n] {M : Matrix n n ℝ} (hM : M.IsSymm) :
    Real.exp M.lambdaMax ≤ (exp M).trace := by
  let inst_na : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
  have hH : M.IsHermitian := isHermitian_iff_isSymm.mpr hM
  obtain ⟨i₀, hi₀⟩ := hH.exists_eigenvalues_eq_lambdaMax
  rw [← cfc_real_exp_eq_exp_symm hH, hH.trace_cfc Real.exp, ← hi₀]
  exact Finset.single_le_sum (fun i _ ↦ Real.exp_nonneg _) (Finset.mem_univ i₀)

private lemma trace_exp_psd_le_card_mul_exp_norm {V : Matrix n n ℝ} (hV : V.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) :
    (exp (c • V)).trace ≤ (Fintype.card n : ℝ) * Real.exp (c * ‖V‖) := by
  let inst_na : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
  have hH : (c • V).IsHermitian :=
    isHermitian_iff_isSymm.mpr ((isHermitian_iff_isSymm.mp hV.1).smul c)
  have hle : exp (c • V) ≤ Real.exp (c * ‖V‖) • (1 : Matrix n n ℝ) := by
    have hfin := (c • V).finite_real_spectrum
    have hconst : Real.exp (c * ‖V‖) • (1 : Matrix n n ℝ) =
        cfc (fun _ : ℝ ↦ Real.exp (c * ‖V‖)) (c • V) := by
      rw [cfc_const (Real.exp (c * ‖V‖)) (c • V) hH.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
    rw [← cfc_real_exp_eq_exp_symm hH, hconst]
    refine cfc_mono (fun x hx ↦ Real.exp_le_exp.mpr ?_) (hfin.continuousOn _) (hfin.continuousOn _)
    rw [hH.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    calc hH.eigenvalues i ≤ |hH.eigenvalues i| := le_abs_self _
      _ ≤ ‖c • V‖ := by
          rw [hH.l2_opNorm_eq_norm_eigenvalues]
          simpa only [Real.norm_eq_abs] using norm_le_pi_norm hH.eigenvalues i
      _ = c * ‖V‖ := by rw [norm_smul, Real.norm_of_nonneg hc]
  have htr : (exp (c • V)).trace ≤ (Real.exp (c * ‖V‖) • (1 : Matrix n n ℝ)).trace := by
    have hpsd := Matrix.le_iff.mp hle
    linarith [posSemidef_trace_nonneg_local hpsd,
      trace_sub (Real.exp (c * ‖V‖) • (1 : Matrix n n ℝ)) (exp (c • V))]
  simpa [trace_smul, trace_one, mul_comm] using htr

private lemma rademacher_prob_lambdaMax_sum_ge_le [Nonempty n] {B : ι → Matrix n n ℝ}
    (hB : ∀ i, (B i).IsSymm) {σ : ℝ} (hσ : 0 < σ) (hBV : ‖∑ i, (B i) ^ 2‖ ≤ σ ^ 2)
    {t : ℝ} (ht : 0 ≤ t) :
    (𝔼 ε : ι → ℤˣ, if t ≤ (∑ i, (ε i : ℝ) • B i).lambdaMax then (1 : ℝ) else 0) ≤
      (Fintype.card n : ℝ) * Real.exp (-t ^ 2 / (2 * σ ^ 2)) := by
  set θ : ℝ := t / σ ^ 2
  have hθ : 0 ≤ θ := div_nonneg ht (sq_nonneg σ)
  have hpt (ε : ι → ℤˣ) :
      Real.exp (θ * t) * (if t ≤ (∑ i, (ε i : ℝ) • B i).lambdaMax then (1 : ℝ) else 0) ≤
        (exp (θ • ∑ i, (ε i : ℝ) • B i)).trace := by
    have hS0 : (∑ i, (ε i : ℝ) • B i).IsSymm :=
      isSymm_finsetSum_local fun i _ ↦ (hB i).smul _
    have hS : (θ • ∑ i, (ε i : ℝ) • B i).IsSymm := hS0.smul θ
    split_ifs with hge
    · rw [mul_one]
      calc Real.exp (θ * t)
          ≤ Real.exp (θ * (∑ i, (ε i : ℝ) • B i).lambdaMax) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hge hθ)
        _ = Real.exp (θ • ∑ i, (ε i : ℝ) • B i).lambdaMax := by
            rw [← hS0.lambdaMax_smul hθ]
        _ ≤ (exp (θ • ∑ i, (ε i : ℝ) • B i)).trace := exp_lambdaMax_le_trace_exp hS
    · rw [mul_zero]
      exact posSemidef_trace_nonneg_local (isHermitian_iff_isSymm.mpr hS).posDef_exp.posSemidef
  have hexp_le : Real.exp (θ * t) *
      (𝔼 ε : ι → ℤˣ, if t ≤ (∑ i, (ε i : ℝ) • B i).lambdaMax then (1 : ℝ) else 0) ≤
        (Fintype.card n : ℝ) * Real.exp (θ ^ 2 * σ ^ 2 / 2) := by
    rw [Finset.mul_expect]
    refine (Finset.expect_le_expect fun ε _ ↦ hpt ε).trans ?_
    refine (expect_trace_exp_rademacher_sum_le hB θ).trans ?_
    have hB_psd : (∑ i, (B i) ^ 2).PosSemidef := by
      refine posSemidef_sum _ fun i _ ↦ ?_
      simpa [sq, conjTranspose_eq_transpose_of_trivial, (hB i).eq] using
        posSemidef_conjTranspose_mul_self (B i)
    refine (trace_exp_psd_le_card_mul_exp_norm hB_psd
      (div_nonneg (sq_nonneg θ) zero_le_two)).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      have := mul_le_mul_of_nonneg_left hBV (div_nonneg (sq_nonneg θ) zero_le_two)
      linarith)) (Nat.cast_nonneg _)
  have hmul : (𝔼 ε : ι → ℤˣ, if t ≤ (∑ i, (ε i : ℝ) • B i).lambdaMax then (1 : ℝ) else 0) ≤
      (Fintype.card n : ℝ) * (Real.exp (θ ^ 2 * σ ^ 2 / 2) * Real.exp (-(θ * t))) := by
    have h1 := mul_le_mul_of_nonneg_right hexp_le (Real.exp_nonneg (-(θ * t)))
    set E_tail : ℝ := 𝔼 ε : ι → ℤˣ, if t ≤ (∑ i, (ε i : ℝ) • B i).lambdaMax then (1 : ℝ) else 0
    have hcancel : Real.exp (θ * t) * E_tail * Real.exp (-(θ * t)) = E_tail := by
      calc Real.exp (θ * t) * E_tail * Real.exp (-(θ * t))
          = (Real.exp (θ * t) * Real.exp (-(θ * t))) * E_tail := by ring
        _ = 1 * E_tail := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ = E_tail := one_mul E_tail
    rwa [hcancel, mul_assoc] at h1
  refine hmul.trans_eq ?_
  rw [← Real.exp_add]
  congr 2
  dsimp only [θ]
  have hσ2 : σ ≠ 0 := hσ.ne'
  field_simp [hσ2]
  ring

/-- **Sub-Gaussian hypercube tail bound for symmetric matrix Rademacher series.**
For `[Nonempty n]`,
symmetric `A : ι → Matrix n n ℝ`, `0 < σ` with `‖∑ i, (A i)^2‖ ≤ σ^2`, and `0 ≤ t`,
the uniform Rademacher tail `𝔼_ε 1_{t ≤ ‖∑ ε_i A_i‖}` is at most `2 |n| exp(-t^2 / (2 σ^2))`. -/
theorem rademacher_prob_l2OpNorm_sum_ge_le [Nonempty n] {A : ι → Matrix n n ℝ}
    (hA : ∀ i, (A i).IsSymm) {σ : ℝ} (hσ : 0 < σ) (hV : ‖∑ i, (A i) ^ 2‖ ≤ σ ^ 2)
    {t : ℝ} (ht : 0 ≤ t) :
    (𝔼 ε : ι → ℤˣ, if t ≤ ‖∑ i, (ε i : ℝ) • A i‖ then (1 : ℝ) else 0) ≤
      2 * (Fintype.card n : ℝ) * Real.exp (-t ^ 2 / (2 * σ ^ 2)) := by
  have hunion (ε : ι → ℤˣ) :
      (if t ≤ ‖∑ i, (ε i : ℝ) • A i‖ then (1 : ℝ) else 0) ≤
        (if t ≤ (∑ i, (ε i : ℝ) • A i).lambdaMax then (1 : ℝ) else 0) +
          (if t ≤ (∑ i, (ε i : ℝ) • (-A i)).lambdaMax then (1 : ℝ) else 0) := by
    have hS : (∑ i, (ε i : ℝ) • A i).IsSymm := isSymm_finsetSum_local fun i _ ↦ (hA i).smul _
    rw [hS.l2_opNorm_eq_max_lambdaMax,
      show -(∑ i, (ε i : ℝ) • A i) = ∑ i, (ε i : ℝ) • (-A i) by simp [Finset.sum_neg_distrib]]
    by_cases h1 : t ≤ max (∑ i, (ε i : ℝ) • A i).lambdaMax (∑ i, (ε i : ℝ) • -A i).lambdaMax
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
      rcases le_max_iff.mp h1 with ha | hb
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h]
        split_ifs <;> norm_num
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hb h]
        split_ifs <;> norm_num
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
      positivity
  have hsplit : (𝔼 ε : ι → ℤˣ, if t ≤ ‖∑ i, (ε i : ℝ) • A i‖ then (1 : ℝ) else 0) ≤
      (𝔼 ε : ι → ℤˣ, if t ≤ (∑ i, (ε i : ℝ) • A i).lambdaMax then (1 : ℝ) else 0) +
        (𝔼 ε : ι → ℤˣ, if t ≤ (∑ i, (ε i : ℝ) • (-A i)).lambdaMax then (1 : ℝ) else 0) := by
    rw [← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun ε _ ↦ hunion ε
  have h1 := rademacher_prob_lambdaMax_sum_ge_le hA hσ hV ht
  have h2 := rademacher_prob_lambdaMax_sum_ge_le (fun i ↦ (hA i).neg) hσ
    (by simpa [neg_sq] using hV) ht
  linarith

private lemma rpow_mul_exp_neg_quarter_sq_le {j p : ℝ} (hj : 0 ≤ j) (hp : 0 < p) :
    j ^ p * Real.exp (-j ^ 2 / 4) ≤ (Real.sqrt (2 * p)) ^ p := by
  have h2p : 0 < 2 * p := by positivity
  have hsq : 0 < Real.sqrt (2 * p) := Real.sqrt_pos.mpr h2p
  set y : ℝ := j / Real.sqrt (2 * p)
  have hy0 : 0 ≤ y := div_nonneg hj hsq.le
  have hy_le : y ≤ Real.exp (j ^ 2 / (4 * p)) := by
    have hquad : y ≤ y ^ 2 / 2 + 1 := by nlinarith [sq_nonneg (y - 1)]
    have hexp := Real.add_one_le_exp (y ^ 2 / 2)
    have hysq : y ^ 2 / 2 = j ^ 2 / (4 * p) := by
      dsimp only [y]
      rw [div_pow, Real.sq_sqrt h2p.le]
      ring
    rw [hysq] at hquad hexp
    linarith
  have hrpow : y ^ p ≤ Real.exp (j ^ 2 / 4) := by
    calc y ^ p ≤ (Real.exp (j ^ 2 / (4 * p))) ^ p := Real.rpow_le_rpow hy0 hy_le hp.le
      _ = Real.exp (j ^ 2 / (4 * p) * p) := (Real.exp_mul _ _).symm
      _ = Real.exp (j ^ 2 / 4) := by congr 1; field_simp [hp.ne']
  have hj_eq : j ^ p = y ^ p * (Real.sqrt (2 * p)) ^ p := by
    rw [← Real.mul_rpow hy0 hsq.le, div_mul_cancel₀ j hsq.ne']
  rw [hj_eq, mul_right_comm]
  calc y ^ p * Real.exp (-j ^ 2 / 4) * (Real.sqrt (2 * p)) ^ p
      ≤ Real.exp (j ^ 2 / 4) * Real.exp (-j ^ 2 / 4) * (Real.sqrt (2 * p)) ^ p :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrpow (Real.exp_nonneg _))
          (Real.rpow_nonneg hsq.le p)
    _ = (Real.sqrt (2 * p)) ^ p := by
        rw [← Real.exp_add, show j ^ 2 / 4 + -j ^ 2 / 4 = 0 by ring, Real.exp_zero, one_mul]

private lemma sum_exp_neg_quarter_sq_le (N : ℕ) :
    ∑ j ∈ Finset.range N, Real.exp (-(j : ℝ) ^ 2 / 4) ≤ 5 := by
  have hr_le : Real.exp (-(1 / 4 : ℝ)) ≤ 4 / 5 := by
    have h1 : (5 / 4 : ℝ) ≤ Real.exp (1 / 4) := by linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
    have hinv : (Real.exp (1 / 4))⁻¹ ≤ (5 / 4 : ℝ)⁻¹ := inv_anti₀ (by positivity) h1
    simpa [Real.exp_neg] using hinv
  have hterm (j : ℕ) : Real.exp (-(j : ℝ) ^ 2 / 4) ≤ (4 / 5 : ℝ) ^ j := by
    have hj2 : (j : ℝ) ≤ (j : ℝ) ^ 2 := by
      rcases j with _ | m
      · simp
      · push_cast; nlinarith
    calc Real.exp (-(j : ℝ) ^ 2 / 4)
        ≤ Real.exp (-(j : ℝ) / 4) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (-(1 / 4 : ℝ))) ^ j := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (4 / 5 : ℝ) ^ j := pow_le_pow_left₀ (Real.exp_nonneg _) hr_le j
  have hgeom : ((4 / 5 : ℝ) ^ N - 1) / ((4 / 5 : ℝ) - 1) = 5 * (1 - (4 / 5 : ℝ) ^ N) := by ring
  calc ∑ j ∈ Finset.range N, Real.exp (-(j : ℝ) ^ 2 / 4)
      ≤ ∑ j ∈ Finset.range N, (4 / 5 : ℝ) ^ j := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = ((4 / 5 : ℝ) ^ N - 1) / ((4 / 5 : ℝ) - 1) := geom_sum_eq (by norm_num) N
    _ = 5 * (1 - (4 / 5 : ℝ) ^ N) := hgeom
    _ ≤ 5 := by
        have hpow : 0 ≤ (4 / 5 : ℝ) ^ N := by positivity
        linarith

private lemma add_rpow_le_two_rpow_mul_add {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ (2 * a) ^ p + (2 * b) ^ p := by
  rcases le_total a b with hab | hba
  · have h1 : (a + b) ^ p ≤ (2 * b) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) hp
    linarith [Real.rpow_nonneg (by positivity : 0 ≤ 2 * a) p]
  · have h1 : (a + b) ^ p ≤ (2 * a) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) hp
    linarith [Real.rpow_nonneg (by positivity : 0 ≤ 2 * b) p]

private lemma finite_pointwise_shell_rpow_le {α : Type*} [Fintype α] {W : α → ℝ}
    (hW : ∀ a, 0 ≤ W a) {t₀ σ p : ℝ} (ht₀ : 0 ≤ t₀) (hσ : 0 < σ) (hp : 0 < p) :
    let N : ℕ := Finset.univ.sup (fun a ↦ ⌊(W a - t₀) / σ⌋₊) + 1
    ∀ a : α, W a ^ p ≤ t₀ ^ p +
      ∑ j ∈ Finset.range N, (t₀ + ((j + 1 : ℕ) : ℝ) * σ) ^ p *
        (if t₀ + (j : ℝ) * σ ≤ W a then (1 : ℝ) else 0) := by
  intro N a
  by_cases hle : W a ≤ t₀
  · have h1 : W a ^ p ≤ t₀ ^ p := Real.rpow_le_rpow (hW a) hle hp.le
    have hsum0 : 0 ≤ ∑ j ∈ Finset.range N, (t₀ + ((j + 1 : ℕ) : ℝ) * σ) ^ p *
        (if t₀ + (j : ℝ) * σ ≤ W a then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) p)
        (by split_ifs <;> norm_num)
    linarith
  · push Not at hle
    let m : ℕ := ⌊(W a - t₀) / σ⌋₊
    have hm_lt : m < N := Nat.lt_succ_of_le (Finset.le_sup (f := fun b ↦ ⌊(W b - t₀) / σ⌋₊)
      (Finset.mem_univ a))
    have hm_lo : t₀ + (m : ℝ) * σ ≤ W a := by
      have := (le_div_iff₀ hσ).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hle.le) hσ.le))
      linarith
    have hm_hi : W a ≤ t₀ + ((m + 1 : ℕ) : ℝ) * σ := by
      have := (div_le_iff₀ hσ).mp (Nat.lt_floor_add_one ((W a - t₀) / σ)).le
      push_cast; linarith
    have hterm : W a ^ p ≤ (t₀ + ((m + 1 : ℕ) : ℝ) * σ) ^ p *
        (if t₀ + (m : ℝ) * σ ≤ W a then (1 : ℝ) else 0) := by
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hm_lo hnot, mul_one]
      exact Real.rpow_le_rpow (hW a) hm_hi hp.le
    have hsingle := Finset.single_le_sum
      (f := fun j ↦ (t₀ + ((j + 1 : ℕ) : ℝ) * σ) ^ p *
        (if t₀ + (j : ℝ) * σ ≤ W a then (1 : ℝ) else 0))
      (fun j _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) p) (by split_ifs <;> norm_num))
      (Finset.mem_range.mpr hm_lt)
    linarith [Real.rpow_nonneg ht₀ p]

private lemma subgaussian_shell_term_le {K σ p : ℝ} (hK : 1 ≤ K) (hσ : 0 < σ) (hp : 1 ≤ p)
    {q : ℕ → ℝ} (hq0 : ∀ j, 0 ≤ q j)
    (htail : ∀ j : ℕ, q j ≤ K * Real.exp (-((σ * Real.sqrt (2 * Real.log K) + (j : ℝ) * σ) ^ 2) /
      (2 * σ ^ 2))) (j : ℕ) :
    let t₀ : ℝ := σ * Real.sqrt (2 * Real.log K)
    let B : ℝ := 4 * σ * Real.sqrt (p + Real.log K)
    (t₀ + ((j + 1 : ℕ) : ℝ) * σ) ^ p * q j ≤
      2 * B ^ p * Real.exp (-(j : ℝ) ^ 2 / 4) := by
  intro t₀ B
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  have ht₀ : 0 ≤ t₀ := by positivity
  have hB0 : 0 ≤ B := by positivity
  have h1p : 1 ≤ Real.sqrt p := Real.one_le_sqrt.mpr hp
  have ht₀_le : 2 * (t₀ + σ * Real.sqrt p) ≤ B := by
    dsimp only [t₀, B]
    have hsq1 : Real.sqrt (2 * Real.log K) + Real.sqrt p ≤ 2 * Real.sqrt (p + Real.log K) := by
      rw [← sq_le_sq₀ (by positivity) (by positivity), add_sq, mul_pow,
        Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.log K), Real.sq_sqrt hp0.le,
        Real.sq_sqrt (by positivity : 0 ≤ p + Real.log K)]
      have hcs : 2 * (Real.sqrt (2 * Real.log K) * Real.sqrt p) ≤ 2 * Real.log K + p := by
        have h0 := sq_nonneg (Real.sqrt (2 * Real.log K) - Real.sqrt p)
        rw [sub_sq, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.log K), Real.sq_sqrt hp0.le] at h0
        linarith
      linarith
    nlinarith
  have h2p_le : 2 * σ * Real.sqrt (2 * p) ≤ B := by
    dsimp only [B]
    have hle : Real.sqrt (2 * p) ≤ 2 * Real.sqrt (p + Real.log K) := by
      rw [← sq_le_sq₀ (by positivity) (by positivity)]
      nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 2 * p),
        Real.sq_sqrt (by positivity : 0 ≤ p + Real.log K)]
    nlinarith
  have hsplit_arg : t₀ + ((j + 1 : ℕ) : ℝ) * σ ≤ (t₀ + σ * Real.sqrt p) + (j : ℝ) * σ := by
    push_cast; nlinarith
  have hpow : (t₀ + ((j + 1 : ℕ) : ℝ) * σ) ^ p ≤
      (2 * (t₀ + σ * Real.sqrt p)) ^ p + (2 * ((j : ℝ) * σ)) ^ p :=
    (Real.rpow_le_rpow (by positivity) hsplit_arg hp0.le).trans
      (add_rpow_le_two_rpow_mul_add (by positivity) (by positivity) hp0.le)
  have ht_j : q j ≤ Real.exp (-(j : ℝ) ^ 2 / 2) := by
    refine (htail j).trans ?_
    have hexp_le : -(t₀ + (j : ℝ) * σ) ^ 2 / (2 * σ ^ 2) ≤
        -Real.log K + -((j : ℝ) ^ 2 / 2) := by
      have ht₀_sq : t₀ ^ 2 = 2 * σ ^ 2 * Real.log K := by
        dsimp only [t₀]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have hcross : 0 ≤ 2 * t₀ * ((j : ℝ) * σ) := by positivity
      have hpos_div : Real.log K + (j : ℝ) ^ 2 / 2 ≤ (t₀ + (j : ℝ) * σ) ^ 2 / (2 * σ ^ 2) := by
        rw [le_div_iff₀ (by positivity : 0 < 2 * σ ^ 2), add_sq, ht₀_sq]
        linarith
      linarith [neg_div (2 * σ ^ 2) ((t₀ + (j : ℝ) * σ) ^ 2)]
    calc K * Real.exp (-(t₀ + (j : ℝ) * σ) ^ 2 / (2 * σ ^ 2))
        ≤ K * Real.exp (-Real.log K + -((j : ℝ) ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
      _ = K * (Real.exp (-Real.log K) * Real.exp (-((j : ℝ) ^ 2 / 2))) := by rw [Real.exp_add]
      _ = Real.exp (-(j : ℝ) ^ 2 / 2) := by
          rw [Real.exp_neg, Real.exp_log (by positivity : 0 < K)]
          field_simp [(show K ≠ 0 by positivity)]
  have hexp_fac : Real.exp (-(j : ℝ) ^ 2 / 2) =
      Real.exp (-(j : ℝ) ^ 2 / 4) * Real.exp (-(j : ℝ) ^ 2 / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  have hp1 : (2 * (t₀ + σ * Real.sqrt p)) ^ p * Real.exp (-(j : ℝ) ^ 2 / 2) ≤
      B ^ p * Real.exp (-(j : ℝ) ^ 2 / 4) := by
    rw [hexp_fac]
    have hle1 : Real.exp (-(j : ℝ) ^ 2 / 4) ≤ 1 := by
      have hnn : 0 ≤ (j : ℝ) ^ 2 / 4 := by positivity
      exact Real.exp_le_one_iff.mpr (by linarith)
    calc (2 * (t₀ + σ * Real.sqrt p)) ^ p *
          (Real.exp (-(j : ℝ) ^ 2 / 4) * Real.exp (-(j : ℝ) ^ 2 / 4))
        ≤ B ^ p * (1 * Real.exp (-(j : ℝ) ^ 2 / 4)) :=
          mul_le_mul (Real.rpow_le_rpow (by positivity) ht₀_le hp0.le)
            (mul_le_mul_of_nonneg_right hle1 (Real.exp_nonneg _)) (by positivity)
            (Real.rpow_nonneg hB0 p)
      _ = B ^ p * Real.exp (-(j : ℝ) ^ 2 / 4) := by ring
  have hp2 : (2 * ((j : ℝ) * σ)) ^ p * Real.exp (-(j : ℝ) ^ 2 / 2) ≤
      B ^ p * Real.exp (-(j : ℝ) ^ 2 / 4) := by
    rw [hexp_fac, show 2 * ((j : ℝ) * σ) = (2 * σ) * (j : ℝ) by ring,
      Real.mul_rpow (by positivity) (Nat.cast_nonneg j)]
    calc (2 * σ) ^ p * (j : ℝ) ^ p *
          (Real.exp (-(j : ℝ) ^ 2 / 4) * Real.exp (-(j : ℝ) ^ 2 / 4))
        = (2 * σ) ^ p * ((j : ℝ) ^ p * Real.exp (-(j : ℝ) ^ 2 / 4)) *
            Real.exp (-(j : ℝ) ^ 2 / 4) := by ring
      _ ≤ (2 * σ) ^ p * (Real.sqrt (2 * p)) ^ p * Real.exp (-(j : ℝ) ^ 2 / 4) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (rpow_mul_exp_neg_quarter_sq_le (Nat.cast_nonneg j) hp0)
            (Real.rpow_nonneg (by positivity) p)) (Real.exp_nonneg _)
      _ = (2 * σ * Real.sqrt (2 * p)) ^ p * Real.exp (-(j : ℝ) ^ 2 / 4) := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]
      _ ≤ B ^ p * Real.exp (-(j : ℝ) ^ 2 / 4) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) h2p_le hp0.le)
            (Real.exp_nonneg _)
  calc (t₀ + ((j + 1 : ℕ) : ℝ) * σ) ^ p * q j
      ≤ ((2 * (t₀ + σ * Real.sqrt p)) ^ p + (2 * ((j : ℝ) * σ)) ^ p) *
          Real.exp (-(j : ℝ) ^ 2 / 2) :=
        mul_le_mul hpow ht_j (hq0 j) (by positivity)
    _ = (2 * (t₀ + σ * Real.sqrt p)) ^ p * Real.exp (-(j : ℝ) ^ 2 / 2) +
          (2 * ((j : ℝ) * σ)) ^ p * Real.exp (-(j : ℝ) ^ 2 / 2) := add_mul _ _ _
    _ ≤ 2 * B ^ p * Real.exp (-(j : ℝ) ^ 2 / 4) := by linarith

private lemma subgaussian_shell_sum_rpow_le {K σ p E : ℝ} (hE0 : 0 ≤ E) (hK : 1 ≤ K)
    (hσ : 0 < σ) (hp : 1 ≤ p) (N : ℕ) {q : ℕ → ℝ} (hq0 : ∀ j, 0 ≤ q j)
    (htail : ∀ j : ℕ, q j ≤ K * Real.exp (-((σ * Real.sqrt (2 * Real.log K) + (j : ℝ) * σ) ^ 2) /
      (2 * σ ^ 2)))
    (hE_le : E ≤ (σ * Real.sqrt (2 * Real.log K)) ^ p +
      ∑ j ∈ Finset.range N, (σ * Real.sqrt (2 * Real.log K) + ((j + 1 : ℕ) : ℝ) * σ) ^ p * q j) :
    E ^ (1 / p) ≤ 44 * σ * Real.sqrt (p + Real.log K) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set t₀ : ℝ := σ * Real.sqrt (2 * Real.log K)
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  have ht₀ : 0 ≤ t₀ := by positivity
  set B : ℝ := 4 * σ * Real.sqrt (p + Real.log K)
  have hB0 : 0 ≤ B := by positivity
  have htot : E ≤ (11 * B) ^ p := by
    have ht₀_le_B : t₀ ≤ B := by
      dsimp only [t₀, B]
      have hle : Real.sqrt (2 * Real.log K) ≤ 4 * Real.sqrt (p + Real.log K) := by
        rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow,
          Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        linarith
      nlinarith
    have ht₀_B : t₀ ^ p ≤ B ^ p := Real.rpow_le_rpow ht₀ ht₀_le_B hp0.le
    have hsum_B : ∑ j ∈ Finset.range N, (t₀ + ((j + 1 : ℕ) : ℝ) * σ) ^ p * q j ≤ 10 * B ^ p := by
      calc _ ≤ ∑ j ∈ Finset.range N, 2 * B ^ p * Real.exp (-(j : ℝ) ^ 2 / 4) :=
            Finset.sum_le_sum fun j _ ↦ subgaussian_shell_term_le hK hσ hp hq0 htail j
        _ = 2 * B ^ p * ∑ j ∈ Finset.range N, Real.exp (-(j : ℝ) ^ 2 / 4) := by
            rw [← Finset.mul_sum]
        _ ≤ 2 * B ^ p * 5 := mul_le_mul_of_nonneg_left (sum_exp_neg_quarter_sq_le N) (by positivity)
        _ = 10 * B ^ p := by ring
    have h11 : (11 : ℝ) ≤ (11 : ℝ) ^ p := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 11) hp
    calc E ≤ B ^ p + 10 * B ^ p := by linarith
      _ = 11 * B ^ p := by ring
      _ ≤ (11 : ℝ) ^ p * B ^ p := mul_le_mul_of_nonneg_right h11 (Real.rpow_nonneg hB0 p)
      _ = (11 * B) ^ p := (Real.mul_rpow (by norm_num) hB0).symm
  calc E ^ (1 / p)
      ≤ ((11 * B) ^ p) ^ (1 / p) := Real.rpow_le_rpow hE0 htot (by positivity)
    _ = 11 * B := by
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one]
    _ = 44 * σ * Real.sqrt (p + Real.log K) := by dsimp only [B]; ring

private lemma finite_subgaussian_lp_le {α : Type*} [Fintype α] [Nonempty α] {W : α → ℝ}
    (hW : ∀ a, 0 ≤ W a) {K σ p : ℝ} (hK : 1 ≤ K) (hσ : 0 < σ) (hp : 1 ≤ p)
    (htail : ∀ t : ℝ, 0 ≤ t →
      (𝔼 a : α, if t ≤ W a then (1 : ℝ) else 0) ≤ K * Real.exp (-t ^ 2 / (2 * σ ^ 2))) :
    (𝔼 a : α, W a ^ p) ^ (1 / p) ≤ 44 * σ * Real.sqrt (p + Real.log K) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set t₀ : ℝ := σ * Real.sqrt (2 * Real.log K)
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  have ht₀ : 0 ≤ t₀ := by positivity
  let N : ℕ := Finset.univ.sup (fun a ↦ ⌊(W a - t₀) / σ⌋₊) + 1
  have hpt := finite_pointwise_shell_rpow_le hW ht₀ hσ hp0
  have hexp_pt : (𝔼 a : α, W a ^ p) ≤ t₀ ^ p +
      ∑ j ∈ Finset.range N, (t₀ + ((j + 1 : ℕ) : ℝ) * σ) ^ p *
        (𝔼 a : α, if t₀ + (j : ℝ) * σ ≤ W a then (1 : ℝ) else 0) := by
    refine (Finset.expect_le_expect fun a _ ↦ hpt a).trans ?_
    rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty, Finset.expect_sum_comm]
    gcongr with j _
    rw [Finset.mul_expect]
  exact subgaussian_shell_sum_rpow_le
    (Finset.expect_nonneg fun a _ ↦ Real.rpow_nonneg (hW a) p) hK hσ hp N
    (fun j ↦ Finset.expect_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
    (fun j ↦ htail (t₀ + (j : ℝ) * σ) (by positivity))
    hexp_pt

/-- **Symmetric matrix Rademacher Khintchine $L^p$ inequality.** For `[Nonempty n]`, symmetric
`A : ι → Matrix n n ℝ`, and `1 ≤ p`,
`(𝔼_ε ‖∑ i, ε_i A_i‖_2^p)^(1/p) ≤ 64 √(p + log |n|) ‖∑ i, A_i^2‖_2^(1/2)`. -/
theorem rademacher_lp_l2OpNorm_sum_le [Nonempty n] {A : ι → Matrix n n ℝ}
    (hA : ∀ i, (A i).IsSymm) {p : ℝ} (hp : 1 ≤ p) :
    (𝔼 ε : ι → ℤˣ, ‖∑ i, (ε i : ℝ) • A i‖ ^ p) ^ (1 / p) ≤
      64 * Real.sqrt (p + Real.log (Fintype.card n : ℝ)) * Real.sqrt ‖∑ i, (A i) ^ 2‖ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set σ : ℝ := Real.sqrt ‖∑ i, (A i) ^ 2‖
  rcases eq_or_lt_of_le (Real.sqrt_nonneg ‖∑ i, (A i) ^ 2‖) with hσ0 | hσ_pos
  · have hnorm0 : ‖∑ i, (A i) ^ 2‖ = 0 :=
      le_antisymm (by have := Real.sq_sqrt (norm_nonneg (∑ i, (A i) ^ 2)); nlinarith [hσ0])
        (norm_nonneg _)
    have hsum0 : ∑ i, (A i) ^ 2 = 0 := norm_eq_zero.mp hnorm0
    have hAi0 : ∀ i, A i = 0 := fun i ↦ by
      have hpsd : ∀ j, ((A j) ^ 2).PosSemidef := fun j ↦ by
        simpa [sq, conjTranspose_eq_transpose_of_trivial, (hA j).eq] using
          posSemidef_conjTranspose_mul_self (A j)
      have htr0 : ((A i) ^ 2).trace = 0 := by
        have htr_sum : ∑ j, ((A j) ^ 2).trace = 0 := by rw [← trace_sum, hsum0, trace_zero]
        exact le_antisymm
          ((Finset.single_le_sum (fun j _ ↦ posSemidef_trace_nonneg_local (hpsd j))
            (Finset.mem_univ i)).trans_eq htr_sum)
          (posSemidef_trace_nonneg_local (hpsd i))
      ext r c
      have hdiag : ∑ r' : n, ∑ c' : n, (A i r' c') ^ 2 = 0 := by
        rw [← htr0, Matrix.trace]
        refine Finset.sum_congr rfl fun r' _ ↦ ?_
        rw [Matrix.diag_apply, sq, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun c' _ ↦ by rw [(hA i).apply c' r', sq]
      have hrc : (A i r c) ^ 2 ≤ ∑ r' : n, ∑ c' : n, (A i r' c') ^ 2 :=
        (Finset.single_le_sum (fun c' _ ↦ sq_nonneg _) (Finset.mem_univ c)).trans
          (Finset.single_le_sum (fun r' _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (Finset.mem_univ r))
      exact sq_eq_zero_iff.mp (le_antisymm (hrc.trans_eq hdiag) (sq_nonneg _))
    have hlhs : (𝔼 ε : ι → ℤˣ, ‖∑ i, (ε i : ℝ) • A i‖ ^ p) ^ (1 / p) = 0 := by
      have hinner : (𝔼 ε : ι → ℤˣ, ‖∑ i, (ε i : ℝ) • A i‖ ^ p) = 0 := by
        simp [hAi0, Real.zero_rpow hp0.ne']
      rw [hinner, Real.zero_rpow (one_div_ne_zero hp0.ne')]
    dsimp only [σ] at hσ0 ⊢
    rw [hlhs, ← hσ0]
    simp
  · have hK1 : (1 : ℝ) ≤ 2 * (Fintype.card n : ℝ) := by
      have hpos : 1 ≤ Fintype.card n := Fintype.card_pos
      exact_mod_cast (by omega : 1 ≤ 2 * Fintype.card n)
    have hV : ‖∑ i, (A i) ^ 2‖ ≤ σ ^ 2 := by
      dsimp only [σ]; rw [Real.sq_sqrt (norm_nonneg _)]
    have h44 := finite_subgaussian_lp_le (W := fun ε : ι → ℤˣ ↦ ‖∑ i, (ε i : ℝ) • A i‖)
      (fun _ ↦ norm_nonneg _) hK1 hσ_pos hp
      (fun t ht ↦ rademacher_prob_l2OpNorm_sum_ge_le hA hσ_pos hV ht)
    refine h44.trans ?_
    have hcard_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
    have hcard_ge1 : (1 : ℝ) ≤ Fintype.card n := Nat.one_le_cast.mpr Fintype.card_pos
    have hlog2 : Real.log 2 ≤ 1 :=
      (Real.log_le_iff_le_exp zero_lt_two).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have hlog_le : p + Real.log (2 * (Fintype.card n : ℝ)) ≤
        2 * (p + Real.log (Fintype.card n : ℝ)) := by
      rw [Real.log_mul two_ne_zero hcard_pos.ne']
      linarith [Real.log_nonneg hcard_ge1]
    have hsq_le : 44 * Real.sqrt (p + Real.log (2 * (Fintype.card n : ℝ))) ≤
        64 * Real.sqrt (p + Real.log (Fintype.card n : ℝ)) := by
      have h0a : 0 ≤ p + Real.log (2 * (Fintype.card n : ℝ)) :=
        add_nonneg hp0.le (Real.log_nonneg hK1)
      have h0b : 0 ≤ p + Real.log (Fintype.card n : ℝ) :=
        add_nonneg hp0.le (Real.log_nonneg hcard_ge1)
      rw [← sq_le_sq₀ (by positivity) (by positivity)]
      nlinarith [Real.sq_sqrt h0a, Real.sq_sqrt h0b]
    calc 44 * σ * Real.sqrt (p + Real.log (2 * (Fintype.card n : ℝ)))
        = σ * (44 * Real.sqrt (p + Real.log (2 * (Fintype.card n : ℝ)))) := by ring
      _ ≤ σ * (64 * Real.sqrt (p + Real.log (Fintype.card n : ℝ))) :=
          mul_le_mul_of_nonneg_left hsq_le hσ_pos.le
      _ = 64 * Real.sqrt (p + Real.log (Fintype.card n : ℝ)) * σ := by ring

end RademacherHoeffding

end Matrix

/-! ### 2. Equivalence of Sub-Gaussian Tails and $L^p$-Moment Growth -/

namespace ProbabilityTheory

section SubGaussianMomentsToTail

/-- **Sub-Gaussian tail implies `O(σ √(p + log K))` $L^p$-moment growth on finite uniform spaces.**
For `[Fintype α] [Nonempty α]`, nonnegative `W : α → ℝ`, `1 ≤ K`, `0 < σ`, and `1 ≤ p`, if
`𝔼 a, (if t ≤ W a then 1 else 0) ≤ K * exp(-t^2 / (2 * σ^2))` for all `t ≥ 0`, then
`(𝔼 a, W a ^ p) ^ (1 / p) ≤ 44 * σ * √(p + log K)`. -/
theorem expect_rpow_le_of_subgaussian_tail {α : Type*} [Fintype α] [Nonempty α] {W : α → ℝ}
    (hW : ∀ a, 0 ≤ W a) {K σ p : ℝ} (hK : 1 ≤ K) (hσ : 0 < σ) (hp : 1 ≤ p)
    (htail : ∀ t : ℝ, 0 ≤ t →
      (𝔼 a : α, if t ≤ W a then (1 : ℝ) else 0) ≤ K * Real.exp (-t ^ 2 / (2 * σ ^ 2))) :
    (𝔼 a : α, W a ^ p) ^ (1 / p) ≤ 44 * σ * Real.sqrt (p + Real.log K) :=
  Matrix.finite_subgaussian_lp_le hW hK hσ hp htail

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma integrable_finset_sum_ind {N : ℕ} {f : ℕ → Ω → ℝ}
    (hf : ∀ j ∈ Finset.range N, Integrable (f j) μ) :
    Integrable (fun ω ↦ ∑ j ∈ Finset.range N, f j ω) μ := by
  induction N with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    refine (ih fun j hj ↦
      hf j (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))).add
      (hf n (Finset.mem_range.mpr (Nat.lt_succ_self n)))

private lemma integral_finset_sum_ind {N : ℕ} {f : ℕ → Ω → ℝ}
    (hf : ∀ j ∈ Finset.range N, Integrable (f j) μ) :
    ∫ ω, (∑ j ∈ Finset.range N, f j ω) ∂μ = ∑ j ∈ Finset.range N, ∫ ω, f j ω ∂μ := by
  induction N with
  | zero => simp
  | succ n ih =>
    have h1 : Integrable (fun ω ↦ ∑ j ∈ Finset.range n, f j ω) μ :=
      integrable_finset_sum_ind fun j hj ↦
        hf j (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
    have h2 : Integrable (f n) μ := hf n (Finset.mem_range.mpr (Nat.lt_succ_self n))
    simp_rw [Finset.sum_range_succ]
    rw [integral_add h1 h2, ih fun j hj ↦
      hf j (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))]

/-- **Sub-Gaussian tail implies `O(σ √(p + log K))` $L^p$-moment growth.** On any probability
space `(Ω, μ)`, if a measurable random variable `Z : Ω → ℝ` satisfies `0 ≤ᵐ[μ] Z`, is essentially
bounded above (`∃ M, ∀ᵐ ω ∂μ, Z ω ≤ M`), and obeys
`μ.real {ω | t ≤ Z ω} ≤ K * exp(-t^2 / (2 * σ^2))` for all `t ≥ 0` (with `1 ≤ K` and `0 < σ`),
then `(∫ ω, Z ω ^ p ∂μ) ^ (1 / p) ≤ 44 * σ * √(p + log K)` for every `1 ≤ p`. -/
theorem rpow_moment_le_of_measureReal_ge_le {Z : Ω → ℝ} (hZ_meas : Measurable Z)
    (hZ0 : ∀ᵐ ω ∂μ, 0 ≤ Z ω) (hZ_bdd : ∃ M : ℝ, ∀ᵐ ω ∂μ, Z ω ≤ M)
    {K σ p : ℝ} (hK : 1 ≤ K) (hσ : 0 < σ) (hp : 1 ≤ p)
    (htail : ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ Z ω} ≤ K * Real.exp (-t ^ 2 / (2 * σ ^ 2))) :
    (∫ ω, Z ω ^ p ∂μ) ^ (1 / p) ≤ 44 * σ * Real.sqrt (p + Real.log K) := by
  obtain ⟨M, hZM⟩ := hZ_bdd
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set t₀ : ℝ := σ * Real.sqrt (2 * Real.log K)
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  have ht₀ : 0 ≤ t₀ := by positivity
  let Mpos : ℝ := max M 0
  let N : ℕ := ⌊(Mpos - t₀) / σ⌋₊ + 1
  let S (j : ℕ) : Set Ω := {ω | t₀ + (j : ℝ) * σ ≤ Z ω}
  let ind (j : ℕ) : Ω → ℝ := (S j).indicator fun _ ↦ (1 : ℝ)
  have hmS (j : ℕ) : MeasurableSet (S j) := measurableSet_le measurable_const hZ_meas
  have hZp_int : Integrable (fun ω ↦ Z ω ^ p) μ := by
    refine Integrable.of_bound (hZ_meas.pow_const p).aestronglyMeasurable (Mpos ^ p) ?_
    filter_upwards [hZ0, hZM] with ω h0 hle
    rw [Real.norm_of_nonneg (Real.rpow_nonneg h0 p)]
    exact Real.rpow_le_rpow h0 (hle.trans (le_max_left M 0)) hp0.le
  let term (j : ℕ) : Ω → ℝ := fun ω ↦ (t₀ + ((j + 1 : ℕ) : ℝ) * σ) ^ p * ind j ω
  have hterm_int (j : ℕ) : Integrable (term j) μ :=
    ((integrable_const (1 : ℝ)).indicator (hmS j)).const_mul _
  have hrhs_int : Integrable (fun ω ↦ t₀ ^ p + ∑ j ∈ Finset.range N, term j ω) μ :=
    (integrable_const (t₀ ^ p)).add (integrable_finset_sum_ind fun j _ ↦ hterm_int j)
  have hpt_ae : ∀ᵐ ω ∂μ, Z ω ^ p ≤ t₀ ^ p + ∑ j ∈ Finset.range N, term j ω := by
    filter_upwards [hZ0, hZM] with ω h0 hle
    have hle_pos : Z ω ≤ Mpos := hle.trans (le_max_left M 0)
    by_cases hzt : Z ω ≤ t₀
    · have h1 : Z ω ^ p ≤ t₀ ^ p := Real.rpow_le_rpow h0 hzt hp0.le
      have hsum0 : 0 ≤ ∑ j ∈ Finset.range N, term j ω := Finset.sum_nonneg fun j _ ↦
        mul_nonneg (Real.rpow_nonneg (by positivity) p)
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      linarith
    · push Not at hzt
      let m : ℕ := ⌊(Z ω - t₀) / σ⌋₊
      have hm_lt : m < N := Nat.lt_succ_of_le (Nat.floor_mono
        (div_le_div_of_nonneg_right (by linarith) hσ.le))
      have hm_lo : t₀ + (m : ℝ) * σ ≤ Z ω := by
        have := (le_div_iff₀ hσ).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hzt.le) hσ.le))
        linarith
      have hm_hi : Z ω ≤ t₀ + ((m + 1 : ℕ) : ℝ) * σ := by
        have := (div_le_iff₀ hσ).mp (Nat.lt_floor_add_one ((Z ω - t₀) / σ)).le
        push_cast; linarith
      have hind_m : ind m ω = 1 := Set.indicator_of_mem hm_lo _
      have htm : Z ω ^ p ≤ term m ω := by
        dsimp only [term]
        rw [hind_m, mul_one]
        exact Real.rpow_le_rpow h0 hm_hi hp0.le
      have hsingle := Finset.single_le_sum (f := fun j ↦ term j ω)
        (fun j _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) p)
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
        (Finset.mem_range.mpr hm_lt)
      linarith [Real.rpow_nonneg ht₀ p]
  have hint := integral_mono_ae hZp_int hrhs_int hpt_ae
  rw [integral_add (integrable_const (t₀ ^ p)) (integrable_finset_sum_ind fun j _ ↦ hterm_int j),
    integral_const, probReal_univ, one_smul,
    integral_finset_sum_ind fun j _ ↦ hterm_int j] at hint
  have hterm_eq (j : ℕ) : ∫ ω, term j ω ∂μ = (t₀ + ((j + 1 : ℕ) : ℝ) * σ) ^ p * μ.real (S j) := by
    dsimp only [term, ind]
    rw [integral_const_mul, integral_indicator_const (1 : ℝ) (hmS j), smul_eq_mul, mul_one]
  simp_rw [hterm_eq] at hint
  exact Matrix.subgaussian_shell_sum_rpow_le
    (integral_nonneg_of_ae (hZ0.mono fun ω h0 ↦ Real.rpow_nonneg h0 p))
    hK hσ hp N (fun j ↦ measureReal_nonneg)
    (fun j ↦ htail (t₀ + (j : ℝ) * σ) (by positivity))
    hint

/-- **Sub-Gaussian $L^p$-moment-to-tail inequality (`<` threshold).** If `Z : Ω → ℝ` satisfies
`(∫ |Z|^p ∂μ)^(1/p) ≤ K √p` for all `1 ≤ p` (`0 < K`), then for every `0 ≤ t`,
`μ.real {ω | t < |Z ω|} ≤ 2 * exp(-t^2 / (2 * e * K^2))`. -/
theorem measureReal_gt_le_of_rpow_moment_le {Z : Ω → ℝ} (hZ : AEMeasurable Z μ) {K : ℝ}
    (hK : 0 < K) (hZ_int : ∀ p : ℝ, 1 ≤ p → Integrable (fun ω ↦ |Z ω| ^ p) μ)
    (hmom : ∀ p : ℝ, 1 ≤ p → (∫ ω, |Z ω| ^ p ∂μ) ^ (1 / p) ≤ K * Real.sqrt p)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t < |Z ω|} ≤ 2 * Real.exp (-t ^ 2 / (2 * Real.exp 1 * K ^ 2)) := by
  have hprob_le1 (A : Set Ω) : μ.real A ≤ 1 :=
    (measureReal_mono (Set.subset_univ A)).trans_eq probReal_univ
  set p : ℝ := t ^ 2 / (Real.exp 1 * K ^ 2)
  have hden : 0 < Real.exp 1 * K ^ 2 := by positivity
  by_cases hp1 : p < 1
  · have hexp_ge : (1 : ℝ) ≤ 2 * Real.exp (-t ^ 2 / (2 * Real.exp 1 * K ^ 2)) := by
      have harg : -(1 / 2 : ℝ) ≤ -t ^ 2 / (2 * Real.exp 1 * K ^ 2) := by
        have hlt : t ^ 2 < Real.exp 1 * K ^ 2 := (div_lt_one hden).mp hp1
        rw [le_div_iff₀ (by positivity : 0 < 2 * Real.exp 1 * K ^ 2)]
        linarith
      have hinv : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      linarith [Real.exp_le_exp.mpr harg]
    exact (hprob_le1 _).trans hexp_ge
  · push Not at hp1
    have ht_pos : 0 < t := by
      by_contra ht0
      have ht_eq : t = 0 := le_antisymm (not_lt.mp ht0) ht
      simp [p, ht_eq] at hp1
      linarith [hp1]
    have hp0 : 0 < p := zero_lt_one.trans_le hp1
    let S : Set Ω := {ω | t < |Z ω|}
    have hmarkov : t ^ p * μ.real S ≤ ∫ ω, |Z ω| ^ p ∂μ := by
      have hle : S.indicator (fun _ ↦ t ^ p) ≤ᵐ[μ] fun ω ↦ |Z ω| ^ p := by
        refine Filter.Eventually.of_forall fun ω ↦ ?_
        by_cases hω : ω ∈ S
        · rw [Set.indicator_of_mem hω]
          exact Real.rpow_le_rpow ht_pos.le (le_of_lt hω) hp0.le
        · rw [Set.indicator_of_notMem hω]
          exact Real.rpow_nonneg (abs_nonneg _) p
      let S₀ : Set Ω := toMeasurable μ S
      have hnull : NullMeasurableSet S μ :=
        (continuous_abs.measurable.comp_aemeasurable hZ).nullMeasurable measurableSet_Ioi
      have hind_ae : S.indicator (fun _ : Ω ↦ t ^ p) =ᵐ[μ] S₀.indicator (fun _ ↦ t ^ p) :=
        indicator_ae_eq_of_ae_eq_set (NullMeasurableSet.toMeasurable_ae_eq hnull).symm
      have hint_S : Integrable (S.indicator (fun _ : Ω ↦ t ^ p)) μ :=
        ((integrable_const (t ^ p)).indicator (measurableSet_toMeasurable μ S)).congr hind_ae.symm
      have h1 := integral_mono_ae hint_S (hZ_int p hp1) hle
      rw [integral_congr_ae hind_ae, integral_indicator_const _ (measurableSet_toMeasurable μ S),
        smul_eq_mul, measureReal_def, measure_toMeasurable, ← measureReal_def, mul_comm] at h1
      exact h1
    have hmom_p : ∫ ω, |Z ω| ^ p ∂μ ≤ (K * Real.sqrt p) ^ p := by
      have h := Real.rpow_le_rpow
        (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _)
        (hmom p hp1) hp0.le
      rwa [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
        one_div_mul_cancel hp0.ne', Real.rpow_one] at h
    have hratio : K * Real.sqrt p / t = Real.exp (-(1 / 2 : ℝ)) := by
      have hsq : (K * Real.sqrt p / t) ^ 2 = (Real.exp (-(1 / 2 : ℝ))) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt hp0.le, sq (Real.exp _), ← Real.exp_add,
          show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by ring, Real.exp_neg]
        dsimp only [p]
        field_simp [ht_pos.ne', hK.ne', (Real.exp_pos 1).ne']
      exact (sq_eq_sq₀ (by positivity) (Real.exp_nonneg _)).mp hsq
    have hprob : μ.real S ≤ (K * Real.sqrt p / t) ^ p := by
      rw [Real.div_rpow (by positivity) ht_pos.le, le_div_iff₀ (Real.rpow_pos_of_pos ht_pos p)]
      linarith
    rw [hratio, ← Real.exp_mul] at hprob
    have hexp_eq : -(1 / 2 : ℝ) * p = -t ^ 2 / (2 * Real.exp 1 * K ^ 2) := by
      dsimp only [p]; ring
    rw [hexp_eq] at hprob
    linarith [Real.exp_nonneg (-t ^ 2 / (2 * Real.exp 1 * K ^ 2))]

/-- **Sub-Gaussian $L^p$-moment-to-tail inequality (`≤` threshold).** -/
theorem measureReal_ge_le_of_rpow_moment_le {Z : Ω → ℝ} (hZ : AEMeasurable Z μ) {K : ℝ}
    (hK : 0 < K) (hZ_int : ∀ p : ℝ, 1 ≤ p → Integrable (fun ω ↦ |Z ω| ^ p) μ)
    (hmom : ∀ p : ℝ, 1 ≤ p → (∫ ω, |Z ω| ^ p ∂μ) ^ (1 / p) ≤ K * Real.sqrt p)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |Z ω|} ≤ 2 * Real.exp (-t ^ 2 / (2 * Real.exp 1 * K ^ 2)) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · have hle1 : μ.real {ω | (0 : ℝ) ≤ |Z ω|} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      Real.exp_zero, mul_one]
    linarith
  · by_contra hlt
    push Not at hlt
    have hcont : ContinuousAt (fun s : ℝ ↦ 2 * Real.exp (-s ^ 2 / (2 * Real.exp 1 * K ^ 2))) t := by
      fun_prop
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont
      ((μ.real {ω | t ≤ |Z ω|} - 2 * Real.exp (-t ^ 2 / (2 * Real.exp 1 * K ^ 2))) / 2)
      (by linarith)
    set s : ℝ := max (t / 2) (t - δ / 2)
    have hs_pos : 0 ≤ s := le_trans (by positivity) (le_max_left _ _)
    have hs_lt : s < t := max_lt (by linarith) (by linarith)
    have hdist : dist s t < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt), neg_sub]
      have : t - δ / 2 ≤ s := le_max_right _ _
      linarith
    have hnear := abs_lt.mp (Real.dist_eq _ _ ▸ hδ hdist)
    have hmono : μ.real {ω | t ≤ |Z ω|} ≤ μ.real {ω | s < |Z ω|} :=
      measureReal_mono fun ω hω ↦ hs_lt.trans_le hω
    have hs_bd := measureReal_gt_le_of_rpow_moment_le hZ hK hZ_int hmom hs_pos
    linarith

end SubGaussianMomentsToTail

end ProbabilityTheory

/-! ### 3. Rank-One Matrix Khintchine Inequality and Subspace-Dimension Reduction -/

namespace Matrix

section RankOneAlgebra

private lemma isSymm_vecMulVec_self {n : Type*} (v : EuclideanSpace ℝ n) :
    (vecMulVec v.ofLp v.ofLp).IsSymm := by
  ext r c
  simp [vecMulVec_apply, mul_comm]

private lemma posSemidef_vecMulVec_self {n : Type*} [Finite n] (v : EuclideanSpace ℝ n) :
    (vecMulVec v.ofLp v.ofLp).PosSemidef := by
  let inst_ft : Fintype n := Fintype.ofFinite n
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (isSymm_vecMulVec_self v)) fun x ↦ ?_
  have hmul : vecMulVec v.ofLp v.ofLp *ᵥ x = (v.ofLp ⬝ᵥ x) • v.ofLp := by
    ext i
    simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [star_trivial, hmul, dotProduct_smul, smul_eq_mul, dotProduct_comm x v.ofLp]
  exact mul_self_nonneg _

/-- Exact square identity `(y yᵀ)^2 = ‖y‖_2^2 • (y yᵀ)` for `y : EuclideanSpace ℝ n`. -/
theorem vecMulVec_self_sq {n : Type*} [Fintype n] [DecidableEq n] (v : EuclideanSpace ℝ n) :
    (vecMulVec v.ofLp v.ofLp) ^ 2 = (‖v‖ ^ 2) • vecMulVec v.ofLp v.ofLp := by
  have hnorm : ‖v‖ ^ 2 = ∑ k : n, v.ofLp k ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using PiLp.norm_sq_eq_of_L2 (fun _ : n ↦ ℝ) v
  refine Matrix.ext fun i j ↦ ?_
  rw [sq, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hnorm, Finset.sum_mul]
  simp only [vecMulVec_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Spectral norm identity `‖vecMulVec v.ofLp v.ofLp‖_2 = ‖v‖_2^2`. -/
theorem l2_opNorm_vecMulVec_self {n : Type*} [Fintype n] [DecidableEq n]
    (v : EuclideanSpace ℝ n) :
    ‖vecMulVec v.ofLp v.ofLp‖ = ‖v‖ ^ 2 := by
  set P : Matrix n n ℝ := vecMulVec v.ofLp v.ofLp
  have hsq : ‖P‖ ^ 2 = ‖v‖ ^ 2 * ‖P‖ := by
    calc ‖P‖ ^ 2 = ‖P‖ * ‖P‖ := sq ‖P‖
      _ = ‖Pᴴ * P‖ := (l2_opNorm_conjTranspose_mul_self P).symm
      _ = ‖P ^ 2‖ := by rw [conjTranspose_eq_transpose_of_trivial, (isSymm_vecMulVec_self v).eq, sq]
      _ = ‖(‖v‖ ^ 2) • P‖ := by rw [vecMulVec_self_sq v]
      _ = ‖v‖ ^ 2 * ‖P‖ := by rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  rcases eq_or_ne v 0 with rfl | hv
  · simp [P]
  · have hP0 : P ≠ 0 := by
      intro h0
      have htr : P.trace = 0 := by rw [h0, trace_zero]
      have htr_eq : P.trace = ‖v‖ ^ 2 := by
        rw [Matrix.trace, show ‖v‖ ^ 2 = ∑ i : n, v.ofLp i ^ 2 by
          simpa [Real.norm_eq_abs, sq_abs] using PiLp.norm_sq_eq_of_L2 (fun _ : n ↦ ℝ) v]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [P, Matrix.diag_apply, vecMulVec_apply, sq]
      exact hv (norm_eq_zero.mp (sq_eq_zero_iff.mp (htr_eq.symm.trans htr)))
    have hPpos : 0 < ‖P‖ := norm_pos_iff.mpr hP0
    nlinarith

end RankOneAlgebra

section RankOneKhintchine

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

/-- **Rank-one matrix Khintchine inequality (ambient dimension `|n|`).** For `[Nonempty n]` and
`[Nonempty ι]`, `y : ι → EuclideanSpace ℝ n`, and `1 ≤ p`,
`(𝔼_ε ‖∑ ε_i y_i y_iᵀ‖_2^p)^(1/p) ≤ 64 √(p + log |n|) (max_i ‖y_i‖_2) ‖∑ y_i y_iᵀ‖_2^(1/2)`. -/
theorem rademacher_lp_vecMulVec_sum_le [Nonempty n] [Nonempty ι]
    (y : ι → EuclideanSpace ℝ n) {p : ℝ} (hp : 1 ≤ p) :
    (𝔼 ε : ι → ℤˣ, ‖∑ i, (ε i : ℝ) • vecMulVec (y i).ofLp (y i).ofLp‖ ^ p) ^ (1 / p) ≤
      64 * Real.sqrt (p + Real.log (Fintype.card n : ℝ)) *
        (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖y i‖) *
        Real.sqrt ‖∑ i, vecMulVec (y i).ofLp (y i).ofLp‖ := by
  let A : ι → Matrix n n ℝ := fun i ↦ vecMulVec (y i).ofLp (y i).ofLp
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖y i‖
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (y (Classical.arbitrary ι)))
    (Finset.le_sup' (fun i ↦ ‖y i‖) (Finset.mem_univ _))
  have hloewner : ∑ i, (A i) ^ 2 ≤ (M ^ 2) • ∑ i, A i := by
    rw [Finset.smul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Matrix.le_iff, show A i ^ 2 = (‖y i‖ ^ 2) • A i from vecMulVec_self_sq (y i), ← sub_smul]
    have hle : ‖y i‖ ≤ M := Finset.le_sup' (fun j ↦ ‖y j‖) (Finset.mem_univ i)
    exact (posSemidef_vecMulVec_self (y i)).smul
      (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hle 2))
  have hS_psd : (∑ i, A i).PosSemidef := posSemidef_sum _ fun i _ ↦ posSemidef_vecMulVec_self (y i)
  have hA2_psd : (∑ i, (A i) ^ 2).PosSemidef := posSemidef_sum _ fun i _ ↦ by
    dsimp only [A]
    rw [vecMulVec_self_sq (y i)]
    exact (posSemidef_vecMulVec_self (y i)).smul (sq_nonneg _)
  have hnorm_le : ‖∑ i, (A i) ^ 2‖ ≤ M ^ 2 * ‖∑ i, A i‖ := by
    have hSM_psd : ((M ^ 2) • ∑ i, A i).PosSemidef := hS_psd.smul (sq_nonneg M)
    have h1 : (∑ i, (A i) ^ 2).lambdaMax ≤ ((M ^ 2) • ∑ i, A i).lambdaMax := by
      rw [(isHermitian_iff_isSymm.mp hA2_psd.isHermitian).lambdaMax_le_iff_le_smul_one]
      exact hloewner.trans
        ((isHermitian_iff_isSymm.mp hSM_psd.isHermitian).lambdaMax_le_iff_le_smul_one _
          |>.mp le_rfl)
    rw [hA2_psd.lambdaMax_eq_norm, hSM_psd.lambdaMax_eq_norm, norm_smul,
      Real.norm_of_nonneg (sq_nonneg M)] at h1
    exact h1
  have hsq_le : Real.sqrt ‖∑ i, (A i) ^ 2‖ ≤ M * Real.sqrt ‖∑ i, A i‖ := by
    calc Real.sqrt ‖∑ i, (A i) ^ 2‖
        ≤ Real.sqrt (M ^ 2 * ‖∑ i, A i‖) := Real.sqrt_le_sqrt hnorm_le
      _ = M * Real.sqrt ‖∑ i, A i‖ := by rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM0]
  have hcard1 : (1 : ℝ) ≤ Fintype.card n := Nat.one_le_cast.mpr Fintype.card_pos
  have h0p : 0 ≤ p + Real.log (Fintype.card n : ℝ) :=
    add_nonneg (zero_le_one.trans hp) (Real.log_nonneg hcard1)
  have hrad := rademacher_lp_l2OpNorm_sum_le (A := A) (fun i ↦ isSymm_vecMulVec_self (y i)) hp
  calc (𝔼 ε : ι → ℤˣ, ‖∑ i, (ε i : ℝ) • A i‖ ^ p) ^ (1 / p)
      ≤ 64 * Real.sqrt (p + Real.log (Fintype.card n : ℝ)) * (M * Real.sqrt ‖∑ i, A i‖) :=
        hrad.trans (mul_le_mul_of_nonneg_left hsq_le (by positivity))
    _ = 64 * Real.sqrt (p + Real.log (Fintype.card n : ℝ)) * M * Real.sqrt ‖∑ i, A i‖ := by ring

private lemma l2OpNorm_isometry_conj {r : ℕ} {U : Matrix n (Fin r) ℝ} (hU : Uᵀ * U = 1)
    (B : Matrix (Fin r) (Fin r) ℝ) :
    ‖U * B * Uᵀ‖ = ‖B‖ := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hUB : U * B * Uᵀ = 0 := by ext i j; simp [Matrix.mul_apply]
    have hB0 : B = 0 := by ext a c; exact Fin.elim0 a
    rw [hUB, hB0, norm_zero, norm_zero]
  · have inst_ne : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    have hU_le : ‖U‖ ≤ 1 := by
      have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
        rw [← l2_opNorm_conjTranspose_mul_self U, conjTranspose_eq_transpose_of_trivial, hU]
        exact l2_opNorm_one_le
      nlinarith [norm_nonneg U]
    have hUt_le : ‖Uᵀ‖ ≤ 1 := by
      have h := l2_opNorm_conjTranspose U
      rw [conjTranspose_eq_transpose_of_trivial] at h
      linarith
    apply le_antisymm
    · calc ‖U * B * Uᵀ‖ ≤ ‖U * B‖ * ‖Uᵀ‖ := l2_opNorm_mul (U * B) Uᵀ
        _ ≤ (‖U‖ * ‖B‖) * 1 :=
            mul_le_mul (l2_opNorm_mul U B) hUt_le (norm_nonneg _) (by positivity)
        _ ≤ (1 * ‖B‖) * 1 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hU_le (norm_nonneg B)) zero_le_one
        _ = ‖B‖ := by ring
    · have hB_eq : B = Uᵀ * (U * B * Uᵀ) * U := by
        calc B = 1 * B * 1 := by simp
          _ = (Uᵀ * U) * B * (Uᵀ * U) := by rw [hU]
          _ = Uᵀ * (U * B * Uᵀ) * U := by simp only [Matrix.mul_assoc]
      calc ‖B‖ = ‖Uᵀ * (U * B * Uᵀ) * U‖ := congrArg norm hB_eq
        _ ≤ ‖Uᵀ * (U * B * Uᵀ)‖ * ‖U‖ := l2_opNorm_mul _ U
        _ ≤ (‖Uᵀ‖ * ‖U * B * Uᵀ‖) * 1 :=
            mul_le_mul (l2_opNorm_mul Uᵀ _) hU_le (norm_nonneg _) (by positivity)
        _ ≤ (1 * ‖U * B * Uᵀ‖) * 1 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hUt_le (norm_nonneg _)) zero_le_one
        _ = ‖U * B * Uᵀ‖ := by ring

/-- **Subspace-dimension rank-one matrix Khintchine inequality (`dim span ≤ s`).** If `1 ≤ s` and
`Submodule.span ℝ (Set.range y)` has dimension at most `s`, then `Fintype.card n` in
`rademacher_lp_vecMulVec_sum_le` may be replaced by `s` (even for empty `n`).
-/
theorem rademacher_lp_vecMulVec_sum_le_finrank_span [Nonempty ι]
    (y : ι → EuclideanSpace ℝ n) {s : ℕ} (hs : 1 ≤ s)
    (hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range y)) ≤ s) {p : ℝ} (hp : 1 ≤ p) :
    (𝔼 ε : ι → ℤˣ, ‖∑ i, (ε i : ℝ) • vecMulVec (y i).ofLp (y i).ofLp‖ ^ p) ^ (1 / p) ≤
      64 * Real.sqrt (p + Real.log (s : ℝ)) *
        (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖y i‖) *
        Real.sqrt ‖∑ i, vecMulVec (y i).ofLp (y i).ofLp‖ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let W : Submodule ℝ (EuclideanSpace ℝ n) := Submodule.span ℝ (Set.range y)
  let r : ℕ := Module.finrank ℝ W
  let b : OrthonormalBasis (Fin r) ℝ W := stdOrthonormalBasis ℝ W
  let z : ι → EuclideanSpace ℝ (Fin r) := fun i ↦
    b.repr ⟨y i, Submodule.subset_span ⟨i, rfl⟩⟩
  let U : Matrix n (Fin r) ℝ := Matrix.of fun k a ↦ ((b a : W) : EuclideanSpace ℝ n).ofLp k
  have hU : Uᵀ * U = 1 := by
    ext a c
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner : ⟪(b a : W), (b c : W)⟫_ℝ = ∑ k : n, U k a * U k c := by
      change ⟪((b a : W) : EuclideanSpace ℝ n), ((b c : W) : EuclideanSpace ℝ n)⟫_ℝ = _
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [U, mul_comm]
    have hkr : ⟪(b a : W), (b c : W)⟫_ℝ = if a = c then 1 else 0 := by
      by_cases hac : a = c
      · subst hac; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, real_inner_self_eq_norm_sq,
          b.orthonormal.1 a, one_pow]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hac, b.orthonormal.2 hac]
    simpa [U, transpose_apply] using hinner.symm.trans hkr
  have hy_eq (i : ι) : (y i).ofLp = U *ᵥ (z i).ofLp := by
    have hval := congrArg Subtype.val (b.sum_repr ⟨y i, Submodule.subset_span ⟨i, rfl⟩⟩)
    ext k
    have hk := congrArg (fun v : EuclideanSpace ℝ n ↦ v.ofLp k) hval
    rw [Submodule.coe_sum] at hk
    simp only [SetLike.val_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul] at hk
    rw [← hk, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun a _ ↦ by simp [U, z, mul_comm]
  have hv_conj (i : ι) :
      vecMulVec (y i).ofLp (y i).ofLp = U * vecMulVec (z i).ofLp (z i).ofLp * Uᵀ := by
    refine Matrix.ext fun k l ↦ ?_
    rw [vecMulVec_apply, hy_eq i, Matrix.mul_apply]
    simp only [Matrix.mul_apply, transpose_apply, vecMulVec_apply, mulVec, dotProduct]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  have hsum_norm (c : ι → ℝ) :
      ‖∑ i, c i • vecMulVec (y i).ofLp (y i).ofLp‖ =
        ‖∑ i, c i • vecMulVec (z i).ofLp (z i).ofLp‖ := by
    have hrew : ∑ i, c i • vecMulVec (y i).ofLp (y i).ofLp =
        U * (∑ i, c i • vecMulVec (z i).ofLp (z i).ofLp) * Uᵀ := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hv_conj i, Matrix.mul_smul, Matrix.smul_mul]
    rw [hrew, l2OpNorm_isometry_conj hU]
  have hznorm (i : ι) : ‖z i‖ = ‖y i‖ := by simp [z]
  have hM0 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖y i‖ :=
    le_trans (norm_nonneg (y (Classical.arbitrary ι)))
      (Finset.le_sup' (fun i ↦ ‖y i‖) (Finset.mem_univ _))
  rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
  · have hz0 : ∀ i, z i = 0 := fun i ↦ by ext a; exact Fin.elim0 (hr0 ▸ a)
    have hlhs : (𝔼 ε : ι → ℤˣ,
        ‖∑ i, (ε i : ℝ) • vecMulVec (y i).ofLp (y i).ofLp‖ ^ p) ^ (1 / p) = 0 := by
      have hinner : (𝔼 ε : ι → ℤˣ,
          ‖∑ i, (ε i : ℝ) • vecMulVec (y i).ofLp (y i).ofLp‖ ^ p) = 0 := by
        have hpt (ε : ι → ℤˣ) : ‖∑ i, (ε i : ℝ) • vecMulVec (y i).ofLp (y i).ofLp‖ ^ p = 0 := by
          rw [hsum_norm (fun i ↦ (ε i : ℝ))]
          simp [hz0, Real.zero_rpow hp0.ne']
        simp [hpt]
      rw [hinner, Real.zero_rpow (one_div_ne_zero hp0.ne')]
    rw [hlhs]
    have hs1 : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs
    have : 0 ≤ p + Real.log (s : ℝ) := add_nonneg hp0.le (Real.log_nonneg hs1)
    positivity
  · have inst_ne : Nonempty (Fin r) := ⟨⟨0, hr_pos⟩⟩
    have hz_bd := rademacher_lp_vecMulVec_sum_le z hp
    simp only [Fintype.card_fin] at hz_bd
    have hlhs_eq : (𝔼 ε : ι → ℤˣ,
        ‖∑ i, (ε i : ℝ) • vecMulVec (y i).ofLp (y i).ofLp‖ ^ p) ^ (1 / p) =
        (𝔼 ε : ι → ℤˣ, ‖∑ i, (ε i : ℝ) • vecMulVec (z i).ofLp (z i).ofLp‖ ^ p) ^ (1 / p) := by
      congr 2; ext ε; rw [hsum_norm]
    have hsup_eq : (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖z i‖) =
        Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖y i‖ := by simp_rw [hznorm]
    have hsum1_eq : ‖∑ i, vecMulVec (z i).ofLp (z i).ofLp‖ =
        ‖∑ i, vecMulVec (y i).ofLp (y i).ofLp‖ := by
      simpa using (hsum_norm (fun _ ↦ (1 : ℝ))).symm
    rw [hlhs_eq]
    refine hz_bd.trans ?_
    rw [hsup_eq, hsum1_eq]
    have hlog_mono : Real.log (r : ℝ) ≤ Real.log (s : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hr_pos) (Nat.cast_le.mpr hdim)
    have h0r : 0 ≤ p + Real.log (r : ℝ) :=
      add_nonneg hp0.le (Real.log_nonneg (Nat.one_le_cast.mpr hr_pos))
    gcongr

/-- **Support-cardinality rank-one matrix Khintchine inequality (`#{i | y_i ≠ 0} ≤ s`).** If `1 ≤ s`
and at most `s` vectors among `y : ι → EuclideanSpace ℝ n` are nonzero, then `Fintype.card n` in
`rademacher_lp_vecMulVec_sum_le` may be replaced by `s` (independent of the ambient dimension `n`).
-/
theorem rademacher_lp_vecMulVec_sum_le_card_support [Nonempty ι]
    (y : ι → EuclideanSpace ℝ n) {s : ℕ} (hs : 1 ≤ s)
    (hsupp : (Finset.univ.filter fun i : ι ↦ y i ≠ 0).card ≤ s) {p : ℝ} (hp : 1 ≤ p) :
    (𝔼 ε : ι → ℤˣ, ‖∑ i, (ε i : ℝ) • vecMulVec (y i).ofLp (y i).ofLp‖ ^ p) ^ (1 / p) ≤
      64 * Real.sqrt (p + Real.log (s : ℝ)) *
        (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖y i‖) *
        Real.sqrt ‖∑ i, vecMulVec (y i).ofLp (y i).ofLp‖ := by
  classical
  refine rademacher_lp_vecMulVec_sum_le_finrank_span y hs ?_ hp
  let S : Finset (EuclideanSpace ℝ n) := (Finset.univ.filter fun i : ι ↦ y i ≠ 0).image y
  have hspan_le :
      Submodule.span ℝ (Set.range y) ≤ Submodule.span ℝ (S : Set (EuclideanSpace ℝ n)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    by_cases hy0 : y i = 0
    · rw [hy0]; exact Submodule.zero_mem _
    · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem y
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hy0⟩)))
  refine (Submodule.finrank_mono hspan_le).trans ?_
  calc Module.finrank ℝ (Submodule.span ℝ (S : Set (EuclideanSpace ℝ n)))
      ≤ (S : Set (EuclideanSpace ℝ n)).toFinset.card := finrank_span_le_card _
    _ = S.card := by rw [Finset.toFinset_coe]
    _ ≤ s := Finset.card_image_le.trans hsupp

/-- **Dimension-optimal rank-one matrix Khintchine inequality (`min |n| |ι|`).** Since the `|ι|`
operators `y_i y_iᵀ` act on `Submodule.span ℝ (Set.range y)` of dimension at most
`min (Fintype.card n) (Fintype.card ι)`, `Fintype.card n` in `rademacher_lp_vecMulVec_sum_le`
may be replaced by `min (Fintype.card n) (Fintype.card ι)`. -/
theorem rademacher_lp_vecMulVec_sum_le_min_card [Nonempty n] [Nonempty ι]
    (y : ι → EuclideanSpace ℝ n) {p : ℝ} (hp : 1 ≤ p) :
    (𝔼 ε : ι → ℤˣ, ‖∑ i, (ε i : ℝ) • vecMulVec (y i).ofLp (y i).ofLp‖ ^ p) ^ (1 / p) ≤
      64 * Real.sqrt (p + Real.log ((min (Fintype.card n) (Fintype.card ι) : ℕ) : ℝ)) *
        (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖y i‖) *
        Real.sqrt ‖∑ i, vecMulVec (y i).ofLp (y i).ofLp‖ := by
  classical
  refine rademacher_lp_vecMulVec_sum_le_finrank_span y
    (Nat.le_min.mpr ⟨Fintype.card_pos, Fintype.card_pos⟩) (le_min ?_ ?_) hp
  · simpa [finrank_euclideanSpace] using (Submodule.span ℝ (Set.range y)).finrank_le
  · calc Module.finrank ℝ (Submodule.span ℝ (Set.range y))
        ≤ (Set.range y).toFinset.card := finrank_span_le_card (Set.range y)
      _ = (Finset.univ.image y).card := by congr 1; ext v; simp
      _ ≤ Finset.univ.card := Finset.card_image_le
      _ = Fintype.card ι := Finset.card_univ

/-- **Ambient-dimension-free rank-one matrix Khintchine inequality (`|ι|`).** Valid for every
finite ambient index type `n` (even when `n` is empty), depending only on `Fintype.card ι`. -/
theorem rademacher_lp_vecMulVec_sum_le_card_index [Nonempty ι]
    (y : ι → EuclideanSpace ℝ n) {p : ℝ} (hp : 1 ≤ p) :
    (𝔼 ε : ι → ℤˣ, ‖∑ i, (ε i : ℝ) • vecMulVec (y i).ofLp (y i).ofLp‖ ^ p) ^ (1 / p) ≤
      64 * Real.sqrt (p + Real.log (Fintype.card ι : ℝ)) *
        (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖y i‖) *
        Real.sqrt ‖∑ i, vecMulVec (y i).ofLp (y i).ofLp‖ := by
  classical
  exact rademacher_lp_vecMulVec_sum_le_card_support y Fintype.card_pos
    ((Finset.card_filter_le _ _).trans_eq Finset.card_univ) hp

/-- Non-vacuity witness on nontrivial `EuclideanSpace ℝ (Fin 2)` (`Matrix (Fin 2) (Fin 2) ℝ`),
verifying exact rank-one norm `1`, identity sum `1`, and the Rademacher Khintchine $L^2$ bound. -/
theorem exists_rademacher_rankOne_khintchine_witness :
    ∃ (y : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      ‖vecMulVec (y 0).ofLp (y 0).ofLp‖ = 1 ∧
      ‖∑ i : Fin 2, vecMulVec (y i).ofLp (y i).ofLp‖ = 1 ∧
      (𝔼 ε : Fin 2 → ℤˣ,
          ‖∑ i : Fin 2, (ε i : ℝ) • vecMulVec (y i).ofLp (y i).ofLp‖ ^ (2 : ℝ)) ^
        (1 / (2 : ℝ)) ≤
        64 * Real.sqrt (2 + Real.log 2) := by
  let y : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
  have hnontriv : Nontrivial (EuclideanSpace ℝ (Fin 2)) := inferInstance
  have hy_norm (i : Fin 2) : ‖y i‖ = 1 := by
    have hsq : ‖y i‖ ^ 2 = 1 := by
      rw [show ‖y i‖ ^ 2 = ∑ k : Fin 2, (y i).ofLp k ^ 2 by
        simpa [Real.norm_eq_abs, sq_abs] using PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ) (y i),
        Fin.sum_univ_two]
      fin_cases i <;> norm_num [y]
    nlinarith [norm_nonneg (y i)]
  have h0_norm : ‖vecMulVec (y 0).ofLp (y 0).ofLp‖ = 1 := by
    rw [l2_opNorm_vecMulVec_self, hy_norm 0, one_pow]
  have hsum_one :
      ∑ i : Fin 2, vecMulVec (y i).ofLp (y i).ofLp = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext r c
    rw [Fin.sum_univ_two]
    fin_cases r <;> fin_cases c <;> simp [y]
  have hsum_norm : ‖∑ i : Fin 2, vecMulVec (y i).ofLp (y i).ofLp‖ = 1 := by
    rw [hsum_one]
    apply le_antisymm l2_opNorm_one_le
    have h1 := (PosDef.one (n := Fin 2) (R := ℝ)).posSemidef.lambdaMax_eq_norm
    rw [lambdaMax_one] at h1
    linarith
  have hsup : (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 2 ↦ ‖y i‖) = 1 := by
    apply le_antisymm
    · exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ (hy_norm i).le
    · exact (hy_norm 0).symm.trans_le (Finset.le_sup' (fun i ↦ ‖y i‖) (Finset.mem_univ 0))
  have hkh := rademacher_lp_vecMulVec_sum_le y (p := 2) one_le_two
  simp only [Fintype.card_fin, Nat.cast_ofNat, hsup, hsum_norm, Real.sqrt_one, mul_one] at hkh
  exact ⟨y, hnontriv, h0_norm, hsum_norm, hkh⟩

end RankOneKhintchine

end Matrix

end
