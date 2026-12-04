module

public import PaperLib.Analysis.Spectral.TransferCocycle.Defs
public import Mathlib.NumberTheory.Real.Irrational

import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.CocycleProjections
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Uniform Exponential Dichotomy for Uniformly Hyperbolic $\mathrm{SL}(2, \mathbb{R})$ Cocycles

Pure-proof under standard Lean axioms of Yoccoz's uniform exponential dichotomy theorem for
continuous $1$-periodic
real-slice $\mathrm{SL}(2, \mathbb{C})$ cocycles over irrational circle rotations: uniform
exponential norm growth $\|A_n(\alpha, x)\| \ge C e^{\gamma n}$ produces continuous $1$-periodic
invariant stable and unstable line bundles with uniform exponential contraction/expansion and
uniformly bounded-away angle.

## Main declarations

- `Dynamics.exists_exponential_dichotomy_of_uniformlyHyperbolic`: existence of stable and unstable
  unit initial vectors at $x = 0$ whose orbits under a uniformly hyperbolic real-slice
  quasiperiodic $\mathrm{SL}(2, \mathbb{C})$ cocycle exhibit uniform forward/backward exponential
  decay and uniformly separated angle along the entire two-sided orbit.

## Source correspondence

Under standard Lean axioms, dynamical foundation supporting
`Dynamics.johnson_hyperbolicity_iff_notMem_spectrum` in
`PaperLib.Dynamics.HomogeneousTeichmullerRigidity.AvilaAlmostMathieu`.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Matrix Matrix.Norms.L2Operator

local notation "SL2ℂ" => Matrix.SpecialLinearGroup (Fin 2) ℂ
local notation "Mat2ℂ" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Mat2ℝ" => Matrix (Fin 2) (Fin 2) ℝ

namespace Dynamics

/-! ### 1. Auxiliary Helpers for Projections and Orbits -/

section AuxHelpers

private lemma periodic_fract_eq {β : Type*} {f : ℝ → β} (hf : Function.Periodic f 1) (x : ℝ) :
    f x = f (Int.fract x) := by
  have h := hf.int_mul ⌊x⌋ (Int.fract x)
  rwa [mul_one, Int.fract_add_floor] at h

private lemma realPartMat_inv_mul_self {M : SL2ℂ}
    (hreal : ∀ i j : Fin 2, ((M : Mat2ℂ) i j).im = 0) :
    realPartMat ((M⁻¹ : SL2ℂ) : Mat2ℂ) * realPartMat (M : Mat2ℂ) = 1 := by
  rw [← realPartMat_mul (isReal_inv_sl2 hreal) hreal, ← Matrix.SpecialLinearGroup.coe_mul,
    inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, realPartMat_one]

private lemma realPartMat_mul_inv_self {M : SL2ℂ}
    (hreal : ∀ i j : Fin 2, ((M : Mat2ℂ) i j).im = 0) :
    realPartMat (M : Mat2ℂ) * realPartMat ((M⁻¹ : SL2ℂ) : Mat2ℂ) = 1 := by
  rw [← realPartMat_mul hreal (isReal_inv_sl2 hreal), ← Matrix.SpecialLinearGroup.coe_mul,
    mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, realPartMat_one]

private lemma vecSq_orthFrame_transpose {e : Fin 2 → ℝ} (he : vecSq e = 1) (w : Fin 2 → ℝ) :
    vecSq ((Matrix.of ![![e 0, -(e 1)], ![e 1, e 0]])ᵀ *ᵥ w) = vecSq w := by
  have h1 : (e 0) ^ 2 + (e 1) ^ 2 = 1 := by rwa [vecSq_def] at he
  simp only [vecSq_def, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two]
  linear_combination ((w 0) ^ 2 + (w 1) ^ 2) * h1

private lemma rankOneProj_span_eq {P : Mat2ℝ} (hP : IsRankOneProj P) {w : Fin 2 → ℝ}
    (hw : P *ᵥ w = w) :
    w = (projUnitVec P 0 * w 0 + projUnitVec P 1 * w 1) • projUnitVec P := by
  obtain ⟨_, he_eq, _⟩ := projUnitVec_spec hP
  ext i
  have hi := congrFun hw i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, he_eq, Pi.smul_apply,
    smul_eq_mul] at hi ⊢
  linarith

private lemma rankOneProj_inv_step {P Q A B : Mat2ℝ} (hP : IsRankOneProj P) (hQ : IsRankOneProj Q)
    (hAB : A * B = 1) (hQBP : Q * B * P = B * P) {v : Fin 2 → ℝ} (hv : Q *ᵥ v = v) :
    P *ᵥ (A *ᵥ v) = A *ᵥ v := by
  let u := projUnitVec P
  obtain ⟨hu_sq, _, hu_fix⟩ := projUnitVec_spec hP
  have hBu_in : Q *ᵥ (B *ᵥ u) = B *ᵥ u := by
    calc Q *ᵥ (B *ᵥ u) = (Q * B * P) *ᵥ u := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hu_fix]
      _ = (B * P) *ᵥ u := by rw [hQBP]
      _ = B *ᵥ u := by rw [← Matrix.mulVec_mulVec, hu_fix]
  have hBu_ne : B *ᵥ u ≠ 0 := fun h0 ↦ by
    have h2 := congrArg (A *ᵥ ·) h0
    rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec, Matrix.mulVec_zero] at h2
    change vecSq u = 1 at hu_sq
    rw [h2] at hu_sq; simp [vecSq_def] at hu_sq
  have hBu_span := rankOneProj_span_eq hQ hBu_in
  have hv_span := rankOneProj_span_eq hQ hv
  set cB := projUnitVec Q 0 * (B *ᵥ u) 0 + projUnitVec Q 1 * (B *ᵥ u) 1
  have hcB_ne : cB ≠ 0 := fun h0 ↦ hBu_ne (by rw [hBu_span, h0, zero_smul])
  set cv := projUnitVec Q 0 * v 0 + projUnitVec Q 1 * v 1
  have hv_eq : v = (cv / cB) • (B *ᵥ u) := by
    rw [hv_span, hBu_span, smul_smul, div_mul_cancel₀ cv hcB_ne]
  rw [hv_eq, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec,
    Matrix.mulVec_smul, hu_fix]

private lemma qpIterate_backward_eq {α : ℝ} (A : ℝ → SL2ℂ) :
    ∀ (n : ℕ) (x : ℝ),
      TransferCocycle.qpIterate (-α) (fun y ↦ (A (y - α))⁻¹) (n : ℤ) x =
        TransferCocycle.qpIterate α A (-(n : ℤ)) x := by
  intro n
  induction n with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    rw [TransferCocycle.qpIterate_succ_natCast, ih x]
    have hstep := TransferCocycle.qpIterate_add_one α A (-((n + 1 : ℕ) : ℤ)) x
    rw [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by omega] at hstep
    apply mul_left_cancel (a := A (x + ((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) * α))
    rw [show x + (n : ℝ) * (-α) - α = x + ((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) * α by push_cast; ring,
      ← mul_assoc, mul_inv_cancel, one_mul]
    exact hstep

private lemma orbit_proj_invariant {α : ℝ} {A : ℝ → SL2ℂ}
    (hreal : ∀ x : ℝ, ∀ i j : Fin 2, ((A x : Mat2ℂ) i j).im = 0)
    {P : ℝ → Mat2ℝ}
    (hfwd : ∀ (x : ℝ) (v : Fin 2 → ℝ), P x *ᵥ v = v →
      P (x + α) *ᵥ (realPartMat (A x : Mat2ℂ) *ᵥ v) = realPartMat (A x : Mat2ℂ) *ᵥ v)
    (hbwd : ∀ (x : ℝ) (v : Fin 2 → ℝ), P x *ᵥ v = v →
      P (x - α) *ᵥ (realPartMat (((A (x - α))⁻¹ : SL2ℂ) : Mat2ℂ) *ᵥ v) =
        realPartMat (((A (x - α))⁻¹ : SL2ℂ) : Mat2ℂ) *ᵥ v) :
    ∀ (m : ℤ) (x : ℝ) (v : Fin 2 → ℝ), P x *ᵥ v = v →
      P (x + (m : ℝ) * α) *ᵥ
        (realPartMat (TransferCocycle.qpIterate α A m x : Mat2ℂ) *ᵥ v) =
        realPartMat (TransferCocycle.qpIterate α A m x : Mat2ℂ) *ᵥ v := by
  intro m x v hv
  induction m using Int.induction_on with
  | zero => simpa [realPartMat_one] using hv
  | succ k ih =>
    rw [show (((k : ℤ) + 1 : ℤ) : ℝ) = (k : ℝ) + 1 by push_cast; ring, add_mul, one_mul,
      ← add_assoc, TransferCocycle.qpIterate_add_one, Matrix.SpecialLinearGroup.coe_mul,
      realPartMat_mul (hreal _) (isReal_qpIterate hreal (k : ℤ) x), ← Matrix.mulVec_mulVec]
    exact hfwd (x + (k : ℝ) * α) _ ih
  | pred k ih =>
    have hstep := TransferCocycle.qpIterate_add_one α A (-(k : ℤ) - 1) x
    rw [sub_add_cancel] at hstep
    have hBstep : TransferCocycle.qpIterate α A (-(k : ℤ) - 1) x =
        (A (x + (-(k : ℤ) : ℝ) * α - α))⁻¹ * TransferCocycle.qpIterate α A (-(k : ℤ)) x := by
      apply mul_left_cancel (a := A (x + ((-(k : ℤ) - 1 : ℤ) : ℝ) * α))
      rw [show x + (-(k : ℤ) : ℝ) * α - α = x + ((-(k : ℤ) - 1 : ℤ) : ℝ) * α by push_cast; ring,
        ← mul_assoc, mul_inv_cancel, one_mul, ← hstep]
    rw [hBstep, Matrix.SpecialLinearGroup.coe_mul,
      realPartMat_mul (isReal_inv_sl2 (hreal _)) (isReal_qpIterate hreal (-(k : ℤ)) x),
      ← Matrix.mulVec_mulVec,
      show x + ((-(k : ℤ) - 1 : ℤ) : ℝ) * α = (x + (-(k : ℤ) : ℝ) * α) - α by push_cast; ring]
    exact hbwd (x + (-(k : ℤ) : ℝ) * α) _ (by simpa using ih)

end AuxHelpers

/-! ### 2. Stable Bundle Construction for Real-Slice Uniformly Hyperbolic Cocycles -/

section StableBundle

private lemma exists_invariant_proj_of_uniformlyHyperbolic {α : ℝ}
    {A : ℝ → SL2ℂ} (hA : Continuous A) (hper : Function.Periodic A 1)
    (hreal : ∀ x : ℝ, ∀ i j : Fin 2, ((A x : Mat2ℂ) i j).im = 0)
    (huh : TransferCocycle.IsUniformlyHyperbolic α A) :
    ∃ (P : ℝ → Mat2ℝ) (K₀ : ℝ) (N₀ : ℕ),
      1 ≤ K₀ ∧ (∀ x : ℝ, ‖(A x : Mat2ℂ)‖ ≤ K₀) ∧
      1 ≤ N₀ ∧ (∀ n ≥ N₀, ∀ x : ℝ, 1 < ‖(TransferCocycle.qpIterate α A (n : ℤ) x : Mat2ℂ)‖) ∧
      Continuous P ∧ Function.Periodic P 1 ∧
      (∀ x : ℝ, IsRankOneProj (P x)) ∧
      (∀ x : ℝ, P (x + α) * realPartMat (A x : Mat2ℂ) * P x =
        realPartMat (A x : Mat2ℂ) * P x) ∧
      Tendsto (fun k : ℕ ↦ Real.sqrt (frobSq (P 0 -
        minProj (realPartMat (TransferCocycle.qpIterate α A ((k + N₀ : ℕ) : ℤ) 0 : Mat2ℂ)))))
        atTop (𝓝 0) := by
  obtain ⟨C, hC, γ, hγ, hgrowth⟩ := huh
  let M : ℕ → ℝ → Mat2ℝ :=
    fun n x ↦ realPartMat (TransferCocycle.qpIterate α A (n : ℤ) x : Mat2ℂ)
  have hM_det : ∀ n x, (M n x).det = 1 := fun n x ↦
    det_realPartMat_of_sl2 (isReal_qpIterate hreal (n : ℤ) x)
  have hM_coe : ∀ n x, realToComplexMat (M n x) =
      (TransferCocycle.qpIterate α A (n : ℤ) x : Mat2ℂ) := fun n x ↦
    realToComplexMat_realPartMat (isReal_qpIterate hreal (n : ℤ) x)
  have hM_cont : ∀ n, Continuous (M n) := fun n ↦
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      simp_rw [M, realPartMat_apply]
      exact Complex.continuous_re.comp ((continuous_apply j).comp ((continuous_apply i).comp
        (continuous_qpIterate_nat hA n)))
  have hM_per : ∀ n, Function.Periodic (M n) 1 := fun n x ↦ by
    change realPartMat (TransferCocycle.qpIterate α A (n : ℤ) (x + 1) : Mat2ℂ) = _
    rw [periodic_qpIterate_nat hper n x]
  have hM1_eq : ∀ x, M 1 x = realPartMat (A x : Mat2ℂ) := fun x ↦ by
    change realPartMat (TransferCocycle.qpIterate α A ((1 : ℕ) : ℤ) x : Mat2ℂ) = _
    rw [Nat.cast_one, TransferCocycle.qpIterate_one]
  have hM_succ : ∀ n x, M (n + 1) x = M 1 (x + (n : ℝ) * α) * M n x := fun n x ↦ by
    rw [hM1_eq]
    change realPartMat (TransferCocycle.qpIterate α A ((n + 1 : ℕ) : ℤ) x : Mat2ℂ) = _
    rw [TransferCocycle.qpIterate_succ_natCast, Matrix.SpecialLinearGroup.coe_mul]
    exact realPartMat_mul (hreal _) (isReal_qpIterate hreal (n : ℤ) x)
  have hM_shift : ∀ n x, M (n + 1) x = M n (x + α) * M 1 x := fun n x ↦ by
    rw [hM1_eq]
    have hadd := TransferCocycle.qpIterate_add α A (n : ℤ) 1 x
    rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
      TransferCocycle.qpIterate_one, Int.cast_one, one_mul] at hadd
    change realPartMat (TransferCocycle.qpIterate α A ((n + 1 : ℕ) : ℤ) x : Mat2ℂ) = _
    rw [hadd, Matrix.SpecialLinearGroup.coe_mul]
    exact realPartMat_mul (isReal_qpIterate hreal (n : ℤ) (x + α)) (hreal x)
  -- Uniform upper bound K₀ ≥ 1 on ‖A x‖
  obtain ⟨K₀_raw, hK₀_raw⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((continuous_norm.comp (continuous_subtype_val.comp hA)).continuousOn)
  let K₀ : ℝ := max 1 K₀_raw
  have hK₀_ge1 : 1 ≤ K₀ := le_max_left 1 K₀_raw
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le zero_lt_one hK₀_ge1
  have hA_bound : ∀ x : ℝ, ‖(A x : Mat2ℂ)‖ ≤ K₀ := fun x ↦ by
    rw [periodic_fract_eq hper x]
    have h1 := hK₀_raw (Int.fract x) ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_right 1 K₀_raw)
  have hlamA_le : ∀ x : ℝ, lamPlus (M 1 x) ≤ K₀ ^ 2 := fun x ↦ by
    rw [← opNorm_realToComplexMat_sq (hM_det 1 x), hM_coe 1 x, Nat.cast_one,
      TransferCocycle.qpIterate_one]
    exact (sq_le_sq₀ (norm_nonneg _) hK₀_pos.le).mpr (hA_bound x)
  -- Choose N₀ ≥ 1 such that C * exp (γ * N₀) > 2
  obtain ⟨N₀_raw, hN₀_raw⟩ := exists_nat_gt (Real.log (2 / C) / γ)
  let N₀ : ℕ := max N₀_raw 1
  have hN₀_ge1 : 1 ≤ N₀ := le_max_right N₀_raw 1
  have hgt1 : ∀ n : ℕ, N₀ ≤ n → ∀ x : ℝ, 1 < ‖realToComplexMat (M n x)‖ := fun n hn x ↦ by
    rw [hM_coe n x]
    have h1 := hgrowth x n (hN₀_ge1.trans hn)
    have hlt : Real.log (2 / C) / γ < (n : ℝ) :=
      hN₀_raw.trans_le (by exact_mod_cast (le_max_left N₀_raw 1).trans hn)
    have hlog : Real.log (2 / C) < γ * (n : ℝ) := by linarith [(div_lt_iff₀ hγ).mp hlt]
    have hexp : 2 / C < Real.exp (γ * (n : ℝ)) := by
      rw [← Real.exp_log (div_pos two_pos hC)]; exact Real.exp_lt_exp.mpr hlog
    have h2 : 2 < C * Real.exp (γ * (n : ℝ)) := by linarith [(div_lt_iff₀ hC).mp hexp]
    linarith
  have hlam_ge : ∀ (k : ℕ) (x : ℝ) (m : ℕ), k ≤ m → N₀ ≤ m →
      C ^ 2 * Real.exp (2 * γ * (k : ℝ)) ≤ lamPlus (M m x) := fun k x m hkm hmN ↦ by
    rw [← opNorm_realToComplexMat_sq (hM_det m x), hM_coe m x]
    have hg := hgrowth x m (hN₀_ge1.trans hmN)
    have hmono : C * Real.exp (γ * (k : ℝ)) ≤ C * Real.exp (γ * (m : ℝ)) := by gcongr
    have hsq := (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr (hmono.trans hg)
    have hexp2 : Real.exp (γ * (k : ℝ)) ^ 2 = Real.exp (2 * γ * (k : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    simpa [mul_pow, hexp2] using hsq
  -- Sequence of minimal projections Pseq k x := minProj (M (k + N₀) x)
  let Pseq : ℕ → ℝ → Mat2ℝ := fun k x ↦ minProj (M (k + N₀) x)
  have hPseq_proj : ∀ k x, IsRankOneProj (Pseq k x) := fun k x ↦
    isRankOneProj_minProj (hM_det (k + N₀) x)
      (two_lt_frobSq_of_one_lt_norm (hM_det (k + N₀) x) (hgt1 (k + N₀) (Nat.le_add_left N₀ k) x))
  have hPseq_cont : ∀ k, Continuous (Pseq k) := fun k ↦ by
    have hent : ∀ a b : Fin 2, Continuous fun x ↦ M (k + N₀) x a b := fun a b ↦
      (continuous_apply b).comp ((continuous_apply a).comp (hM_cont (k + N₀)))
    have hfrob_cont : Continuous fun x ↦ frobSq (M (k + N₀) x) := by
      simp_rw [frobSq_def]; fun_prop
    have hdiff_cont : Continuous fun x ↦
        lamPlus (M (k + N₀) x) - lamMinus (M (k + N₀) x) := by
      simp_rw [lamPlus_sub_lamMinus]; fun_prop
    have hdiff_ne : ∀ x, lamPlus (M (k + N₀) x) - lamMinus (M (k + N₀) x) ≠ 0 := fun x ↦ by
      rw [lamPlus_sub_lamMinus]
      have ht := two_lt_frobSq_of_one_lt_norm (hM_det (k + N₀) x)
        (hgt1 (k + N₀) (Nat.le_add_left N₀ k) x)
      exact (Real.sqrt_pos.mpr (by nlinarith)).ne'
    have hlp_cont : Continuous fun x ↦ lamPlus (M (k + N₀) x) := by
      simp_rw [lamPlus_def]; fun_prop
    have hgram_cont : Continuous fun x ↦ (M (k + N₀) x)ᵀ * M (k + N₀) x := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
      exact ((hent 0 i).mul (hent 0 j)).add ((hent 1 i).mul (hent 1 j))
    change Continuous fun x ↦ minProj (M (k + N₀) x)
    simp_rw [minProj_def]
    exact (hdiff_cont.inv₀ hdiff_ne).smul ((hlp_cont.smul continuous_const).sub hgram_cont)
  have hPseq_per : ∀ k, Function.Periodic (Pseq k) 1 := fun k x ↦ by
    dsimp [Pseq]; rw [hM_per (k + N₀) x]
  -- Geometric step bound for Pseq
  let q : ℝ := Real.exp (-2 * γ)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let Bstep : ℝ := Real.sqrt 2 * K₀ / C ^ 2
  have hBstep_nn : 0 ≤ Bstep := by positivity
  have hstep_frob : ∀ k x,
      Real.sqrt (frobSq (Pseq (k + 1) x - Pseq k x)) ≤ Bstep * q ^ k := fun k x ↦ by
    have h1 := hgt1 (k + N₀) (Nat.le_add_left N₀ k) x
    have h2 := hgt1 (k + 1 + N₀) (by omega) x
    have hprod : M (k + 1 + N₀) x = M 1 (x + ((k + N₀ : ℕ) : ℝ) * α) * M (k + N₀) x := by
      rw [show k + 1 + N₀ = (k + N₀) + 1 by omega]; exact hM_succ (k + N₀) x
    have hf := frobSq_minProj_step_le (hM_det (k + N₀) x) (hM_det (k + 1 + N₀) x)
      (hM_det 1 _) h1 h2 hprod
    have hlam1 := hlam_ge k x (k + N₀) (Nat.le_add_right k N₀) (Nat.le_add_left N₀ k)
    have hlam2 := hlam_ge k x (k + 1 + N₀) (by omega) (by omega)
    have hdenom : (C ^ 2 * Real.exp (2 * γ * (k : ℝ))) ^ 2 ≤
        lamPlus (M (k + N₀) x) * lamPlus (M (k + 1 + N₀) x) := by
      rw [sq]
      exact mul_le_mul hlam1 hlam2 (by positivity) ((by positivity : (0 : ℝ) ≤ _).trans hlam1)
    have hle_sq : frobSq (Pseq (k + 1) x - Pseq k x) ≤ (Bstep * q ^ k) ^ 2 := by
      calc frobSq (Pseq (k + 1) x - Pseq k x)
          ≤ 2 * lamPlus (M 1 (x + ((k + N₀ : ℕ) : ℝ) * α)) /
              (lamPlus (M (k + N₀) x) * lamPlus (M (k + 1 + N₀) x)) := hf
        _ ≤ 2 * K₀ ^ 2 / (C ^ 2 * Real.exp (2 * γ * (k : ℝ))) ^ 2 := by
            gcongr; exact hlamA_le _
        _ = (Bstep * q ^ k) ^ 2 := by
            dsimp [Bstep, q]
            rw [mul_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt zero_le_two,
              ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
            have hexp1 : Real.exp ((2 : ℕ) * ((k : ℕ) * (-2 * γ))) =
                (Real.exp ((2 : ℕ) * (2 * γ * (k : ℝ))))⁻¹ := by
              rw [← Real.exp_neg]; congr 1; push_cast; ring
            rw [hexp1]; ring
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hle_sq⟩
  -- Telescoping bound and uniform limit P
  have hteles : ∀ (m n : ℕ) (x : ℝ), m ≤ n →
      Real.sqrt (frobSq (Pseq n x - Pseq m x)) ≤ Bstep / (1 - q) * q ^ m := by
    intro m n x hmn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have hsum_le : ∀ d : ℕ,
        Real.sqrt (frobSq (Pseq (m + d) x - Pseq m x)) ≤
          ∑ j ∈ Finset.range d, Bstep * q ^ (m + j) := by
      intro d
      induction d with
      | zero => simp [frobSq_def]
      | succ d ih =>
        rw [Finset.sum_range_succ,
          show Pseq (m + (d + 1)) x - Pseq m x =
            (Pseq (m + d) x - Pseq m x) + (Pseq (m + d + 1) x - Pseq (m + d) x) by
            rw [show m + (d + 1) = m + d + 1 by omega]; abel]
        exact (frobSq_add_le _ _).trans (add_le_add ih (hstep_frob (m + d) x))
    calc Real.sqrt (frobSq (Pseq (m + d) x - Pseq m x))
        ≤ ∑ j ∈ Finset.range d, Bstep * q ^ (m + j) := hsum_le d
      _ = Bstep * q ^ m * ∑ j ∈ Finset.range d, q ^ j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [pow_add]; ring
      _ ≤ Bstep * q ^ m * (1 - q)⁻¹ := by
          gcongr
          have hgeom : ∑ j ∈ Finset.range d, q ^ j = (1 - q ^ d) / (1 - q) := by
            rw [geom_sum_eq hq_lt1.ne, ← neg_div_neg_eq]; congr 1 <;> ring
          rw [hgeom, inv_eq_one_div]
          exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq_pos.le d])
            (sub_pos.mpr hq_lt1).le
      _ = Bstep / (1 - q) * q ^ m := by ring
  have hlim_geom : Tendsto (fun m : ℕ ↦ Bstep / (1 - q) * q ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt1).const_mul
      (Bstep / (1 - q))
  have hcauchy : ∀ x : ℝ, ∀ i j : Fin 2, CauchySeq (fun k : ℕ ↦ Pseq k x i j) := fun x i j ↦ by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨m₀, hm₀⟩ := Metric.tendsto_atTop.mp hlim_geom ε hε
    refine ⟨m₀, fun a ha b hb ↦ ?_⟩
    wlog hab : b ≤ a generalizing a b
    · rw [dist_comm]; exact this b hb a ha (le_of_not_ge hab)
    have h1 := abs_entry_le_sqrt_frobSq (Pseq a x - Pseq b x) i j
    have h2 := hteles b a x hab
    have h3 : Bstep / (1 - q) * q ^ b ≤ Bstep / (1 - q) * q ^ m₀ :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq_pos.le hq_lt1.le hb)
        (div_nonneg hBstep_nn (sub_pos.mpr hq_lt1).le)
    have h4 : Bstep / (1 - q) * q ^ m₀ < ε := by
      have := hm₀ m₀ le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg
        (div_nonneg hBstep_nn (sub_pos.mpr hq_lt1).le) (pow_nonneg hq_pos.le m₀))] at this
    rw [Real.dist_eq]
    exact (h1.trans h2).trans_lt (h3.trans_lt h4)
  let P : ℝ → Mat2ℝ := fun x i j ↦ limUnder atTop (fun k : ℕ ↦ Pseq k x i j)
  have hP_tendsto : ∀ x i j, Tendsto (fun k : ℕ ↦ Pseq k x i j) atTop (𝓝 (P x i j)) :=
    fun x i j ↦ (hcauchy x i j).tendsto_limUnder
  have hP_unif : ∀ (m : ℕ) (x : ℝ),
      Real.sqrt (frobSq (P x - Pseq m x)) ≤ Bstep / (1 - q) * q ^ m := fun m x ↦ by
    have hlim_frob : Tendsto (fun n : ℕ ↦ Real.sqrt (frobSq (Pseq n x - Pseq m x))) atTop
        (𝓝 (Real.sqrt (frobSq (P x - Pseq m x)))) := by
      refine Real.continuous_sqrt.continuousAt.tendsto.comp ?_
      simp_rw [frobSq_def, Matrix.sub_apply]
      exact (((((hP_tendsto x 0 0).sub tendsto_const_nhds).pow 2).add
        (((hP_tendsto x 0 1).sub tendsto_const_nhds).pow 2)).add
        (((hP_tendsto x 1 0).sub tendsto_const_nhds).pow 2)).add
        (((hP_tendsto x 1 1).sub tendsto_const_nhds).pow 2)
    exact le_of_tendsto hlim_frob (eventually_atTop.mpr ⟨m, fun n hn ↦ hteles m n x hn⟩)
  have hP_cont : Continuous P := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have hunif : TendstoUniformly (fun k x ↦ Pseq k x i j) (fun x ↦ P x i j) atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      obtain ⟨m₀, hm₀⟩ := Metric.tendsto_atTop.mp hlim_geom ε hε
      filter_upwards [eventually_ge_atTop m₀] with m hm x
      rw [Real.dist_eq]
      have h3 : Bstep / (1 - q) * q ^ m < ε := by
        have := hm₀ m hm
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg
          (div_nonneg hBstep_nn (sub_pos.mpr hq_lt1).le) (pow_nonneg hq_pos.le m))] at this
      exact ((abs_entry_le_sqrt_frobSq (P x - Pseq m x) i j).trans (hP_unif m x)).trans_lt h3
    exact hunif.continuous (Frequently.of_forall fun k ↦
      (continuous_apply j).comp ((continuous_apply i).comp (hPseq_cont k)))
  have hP_per : Function.Periodic P 1 := fun x ↦ by
    ext i j
    have h1 := hP_tendsto (x + 1) i j
    have heq : (fun k : ℕ ↦ Pseq k (x + 1) i j) = fun k : ℕ ↦ Pseq k x i j :=
      funext fun k ↦ by rw [hPseq_per k x]
    rw [heq] at h1
    exact tendsto_nhds_unique h1 (hP_tendsto x i j)
  have hP_proj : ∀ x : ℝ, IsRankOneProj (P x) := fun x ↦ by
    refine isRankOneProj_iff.mpr ⟨?_, ?_, ?_⟩
    · ext i j
      have h1 := hP_tendsto x j i
      have heq : (fun k : ℕ ↦ Pseq k x j i) = fun k : ℕ ↦ Pseq k x i j :=
        funext fun k ↦ by
          simpa using congrFun (congrFun (isRankOneProj_iff.mp (hPseq_proj k x)).1 i) j
      rw [heq] at h1
      exact tendsto_nhds_unique h1 (hP_tendsto x i j)
    · ext i j
      have h1 : Tendsto (fun k : ℕ ↦ (Pseq k x * Pseq k x) i j) atTop (𝓝 ((P x * P x) i j)) := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        exact ((hP_tendsto x i 0).mul (hP_tendsto x 0 j)).add
          ((hP_tendsto x i 1).mul (hP_tendsto x 1 j))
      have h2 : (fun k : ℕ ↦ (Pseq k x * Pseq k x) i j) = fun k : ℕ ↦ Pseq k x i j :=
        funext fun k ↦ by rw [(isRankOneProj_iff.mp (hPseq_proj k x)).2.1]
      rw [h2] at h1
      exact tendsto_nhds_unique h1 (hP_tendsto x i j)
    · have h1 : Tendsto (fun k : ℕ ↦ (Pseq k x).trace) atTop (𝓝 ((P x).trace)) := by
        simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
        exact (hP_tendsto x 0 0).add (hP_tendsto x 1 1)
      have h2 : (fun k : ℕ ↦ (Pseq k x).trace) = fun _ ↦ 1 :=
        funext fun k ↦ (isRankOneProj_iff.mp (hPseq_proj k x)).2.2
      rw [h2] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
  -- Invariance: (1 - P (x + α)) * M 1 x * P x = 0
  have hP_inv : ∀ x : ℝ, P (x + α) * realPartMat (A x : Mat2ℂ) * P x =
      realPartMat (A x : Mat2ℂ) * P x := fun x ↦ by
    have hzero : frobSq (((1 : Mat2ℝ) - P (x + α)) * M 1 x * P x) = 0 := by
      have htend : Tendsto
          (fun k : ℕ ↦ frobSq (((1 : Mat2ℝ) - Pseq k (x + α)) * M 1 x * Pseq (k + 1) x))
          atTop (𝓝 (frobSq (((1 : Mat2ℝ) - P (x + α)) * M 1 x * P x))) := by
        have hent : ∀ a b : Fin 2,
            Tendsto (fun k : ℕ ↦ (((1 : Mat2ℝ) - Pseq k (x + α)) * M 1 x * Pseq (k + 1) x) a b)
              atTop (𝓝 ((((1 : Mat2ℝ) - P (x + α)) * M 1 x * P x) a b)) := fun a b ↦ by
          simp only [Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_two]
          have hP1 : ∀ i j, Tendsto (fun k : ℕ ↦ Pseq (k + 1) x i j) atTop (𝓝 (P x i j)) :=
            fun i j ↦ (hP_tendsto x i j).comp (tendsto_add_atTop_nat 1)
          have hP0 : ∀ i j, Tendsto (fun k : ℕ ↦ Pseq k (x + α) i j) atTop (𝓝 (P (x + α) i j)) :=
            fun i j ↦ hP_tendsto (x + α) i j
          exact ((((tendsto_const_nhds.sub (hP0 a 0)).mul tendsto_const_nhds).add
              ((tendsto_const_nhds.sub (hP0 a 1)).mul tendsto_const_nhds)).mul (hP1 0 b)).add
            ((((tendsto_const_nhds.sub (hP0 a 0)).mul tendsto_const_nhds).add
              ((tendsto_const_nhds.sub (hP0 a 1)).mul tendsto_const_nhds)).mul (hP1 1 b))
        simp_rw [frobSq_def]
        exact ((((hent 0 0).pow 2).add ((hent 0 1).pow 2)).add ((hent 1 0).pow 2)).add
          ((hent 1 1).pow 2)
      have hbound : ∀ k : ℕ,
          frobSq (((1 : Mat2ℝ) - Pseq k (x + α)) * M 1 x * Pseq (k + 1) x) ≤
            (C ^ 4)⁻¹ * q ^ (2 * k) := fun k ↦ by
        have h1 := hgt1 (k + N₀) (Nat.le_add_left N₀ k) (x + α)
        have h2 := hgt1 (k + 1 + N₀) (by omega) x
        have hprod : M (k + 1 + N₀) x = M (k + N₀) (x + α) * M 1 x := by
          rw [show k + 1 + N₀ = (k + N₀) + 1 by omega]; exact hM_shift (k + N₀) x
        have hf := frobSq_invariance_step_le (hM_det (k + N₀) (x + α)) (hM_det (k + 1 + N₀) x)
          h1 h2 hprod
        have hlam1 := hlam_ge k (x + α) (k + N₀) (Nat.le_add_right k N₀) (Nat.le_add_left N₀ k)
        have hlam2 := hlam_ge k x (k + 1 + N₀) (by omega) (by omega)
        have hdenom : (C ^ 2 * Real.exp (2 * γ * (k : ℝ))) ^ 2 ≤
            lamPlus (M (k + N₀) (x + α)) * lamPlus (M (k + 1 + N₀) x) := by
          rw [sq]; exact mul_le_mul hlam1 hlam2 (by positivity)
            ((by positivity : (0 : ℝ) ≤ _).trans hlam1)
        calc frobSq (((1 : Mat2ℝ) - Pseq k (x + α)) * M 1 x * Pseq (k + 1) x)
            ≤ 1 / (lamPlus (M (k + N₀) (x + α)) * lamPlus (M (k + 1 + N₀) x)) := hf
          _ ≤ 1 / (C ^ 2 * Real.exp (2 * γ * (k : ℝ))) ^ 2 := by gcongr
          _ = (C ^ 4)⁻¹ * q ^ (2 * k) := by
              dsimp [q]
              rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
              have hexp1 : Real.exp (((2 * k : ℕ) : ℝ) * (-2 * γ)) =
                  (Real.exp ((2 : ℕ) * (2 * γ * (k : ℝ))))⁻¹ := by
                rw [← Real.exp_neg]; congr 1; push_cast; ring
              rw [hexp1]; ring
      have hlim0 : Tendsto (fun k : ℕ ↦ (C ^ 4)⁻¹ * q ^ (2 * k)) atTop (𝓝 0) := by
        have hq2 : q ^ 2 < 1 := by nlinarith
        have : (fun k : ℕ ↦ (C ^ 4)⁻¹ * q ^ (2 * k)) = fun k ↦ (C ^ 4)⁻¹ * (q ^ 2) ^ k :=
          funext fun k ↦ by rw [pow_mul]
        rw [this]
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg q) hq2).const_mul (C ^ 4)⁻¹
      exact le_antisymm (le_of_tendsto_of_tendsto htend hlim0 (Eventually.of_forall hbound))
        (frobSq_nonneg _)
    have hmat0 : ((1 : Mat2ℝ) - P (x + α)) * M 1 x * P x = 0 := (frobSq_eq_zero_iff _).mp hzero
    rw [sub_mul, one_mul, sub_mul, sub_eq_zero] at hmat0
    rw [← hM1_eq x]; exact hmat0.symm
  have hP_approx : Tendsto (fun k : ℕ ↦ Real.sqrt (frobSq (P 0 - Pseq k 0))) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ Real.sqrt_nonneg _) (fun k ↦ hP_unif k 0) hlim_geom
  exact ⟨P, K₀, N₀, hK₀_ge1, hA_bound, hN₀_ge1, fun n hn x ↦ hM_coe n x ▸ hgt1 n hn x,
    hP_cont, hP_per, hP_proj, hP_inv, hP_approx⟩

private lemma exists_stable_bundle_of_uniformlyHyperbolic {α : ℝ} (hα : Irrational α)
    {A : ℝ → SL2ℂ} (hA : Continuous A) (hper : Function.Periodic A 1)
    (hreal : ∀ x : ℝ, ∀ i j : Fin 2, ((A x : Mat2ℂ) i j).im = 0)
    (huh : TransferCocycle.IsUniformlyHyperbolic α A) :
    ∃ (P : ℝ → Mat2ℝ) (Cs γs : ℝ),
      Continuous P ∧ Function.Periodic P 1 ∧
      0 < Cs ∧ 0 < γs ∧
      (∀ x : ℝ, IsRankOneProj (P x)) ∧
      (∀ x : ℝ, P (x + α) * realPartMat (A x : Mat2ℂ) * P x =
        realPartMat (A x : Mat2ℂ) * P x) ∧
      (∀ (x : ℝ) (n : ℕ) (v : Fin 2 → ℝ), P x *ᵥ v = v →
        Real.sqrt (vecSq (realPartMat (TransferCocycle.qpIterate α A (n : ℤ) x : Mat2ℂ) *ᵥ v)) ≤
          Cs * Real.exp (-γs * (n : ℝ)) * Real.sqrt (vecSq v)) := by
  obtain ⟨C, hC, γ, hγ, hgrowth⟩ := huh
  obtain ⟨P, K₀, N₀, hK₀_ge1, hA_bound, hN₀_ge1, hgt1_coe, hP_cont, hP_per, hP_proj, hP_inv,
      hP_approx⟩ :=
    exists_invariant_proj_of_uniformlyHyperbolic hA hper hreal ⟨C, hC, γ, hγ, hgrowth⟩
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le zero_lt_one hK₀_ge1
  let M : ℕ → ℝ → Mat2ℝ :=
    fun n x ↦ realPartMat (TransferCocycle.qpIterate α A (n : ℤ) x : Mat2ℂ)
  have hM_det : ∀ n x, (M n x).det = 1 := fun n x ↦
    det_realPartMat_of_sl2 (isReal_qpIterate hreal (n : ℤ) x)
  have hM_coe : ∀ n x, realToComplexMat (M n x) =
      (TransferCocycle.qpIterate α A (n : ℤ) x : Mat2ℂ) := fun n x ↦
    realToComplexMat_realPartMat (isReal_qpIterate hreal (n : ℤ) x)
  have hM_cont : ∀ n, Continuous (M n) := fun n ↦
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      simp_rw [M, realPartMat_apply]
      exact Complex.continuous_re.comp ((continuous_apply j).comp ((continuous_apply i).comp
        (continuous_qpIterate_nat hA n)))
  have hM_per : ∀ n, Function.Periodic (M n) 1 := fun n x ↦ by
    change realPartMat (TransferCocycle.qpIterate α A (n : ℤ) (x + 1) : Mat2ℂ) = _
    rw [periodic_qpIterate_nat hper n x]
  have hM1_eq : ∀ x, M 1 x = realPartMat (A x : Mat2ℂ) := fun x ↦ by
    change realPartMat (TransferCocycle.qpIterate α A ((1 : ℕ) : ℤ) x : Mat2ℂ) = _
    rw [Nat.cast_one, TransferCocycle.qpIterate_one]
  have hM_succ : ∀ n x, M (n + 1) x = M 1 (x + (n : ℝ) * α) * M n x := fun n x ↦ by
    rw [hM1_eq]
    change realPartMat (TransferCocycle.qpIterate α A ((n + 1 : ℕ) : ℤ) x : Mat2ℂ) = _
    rw [TransferCocycle.qpIterate_succ_natCast, Matrix.SpecialLinearGroup.coe_mul,
      realPartMat_mul (hreal _) (isReal_qpIterate hreal (n : ℤ) x)]
  have hlamA_le : ∀ x, lamPlus (M 1 x) ≤ K₀ ^ 2 := fun x ↦ by
    rw [← opNorm_realToComplexMat_sq (hM_det 1 x), hM_coe 1 x, Nat.cast_one,
      TransferCocycle.qpIterate_one]
    exact (sq_le_sq₀ (norm_nonneg _) hK₀_pos.le).mpr (hA_bound x)
  have hgt1 : ∀ n ≥ N₀, ∀ x : ℝ, 1 < ‖realToComplexMat (M n x)‖ := fun n hn x ↦ by
    rw [hM_coe n x]; exact hgt1_coe n hn x
  let Pseq : ℕ → ℝ → Mat2ℝ := fun k x ↦ minProj (M (k + N₀) x)
  have hPseq_proj : ∀ k x, IsRankOneProj (Pseq k x) := fun k x ↦
    isRankOneProj_minProj (hM_det (k + N₀) x)
      (two_lt_frobSq_of_one_lt_norm (hM_det (k + N₀) x) (hgt1 (k + N₀) (Nat.le_add_left N₀ k) x))
  -- Continuous 1-periodic log-expansion φ(x) = (1/2) * log (tr(M 1 xᵀ * M 1 x * P x))
  let φ : ℝ → ℝ := fun x ↦ (1 / 2) * Real.log ((M 1 x)ᵀ * M 1 x * P x).trace
  have htr_bounds : ∀ x : ℝ, (K₀ ^ 2)⁻¹ ≤ ((M 1 x)ᵀ * M 1 x * P x).trace ∧
      ((M 1 x)ᵀ * M 1 x * P x).trace ≤ K₀ ^ 2 := fun x ↦ by
    rw [trace_gram_mul_rankOneProj (M 1 x) (hP_proj x)]
    set v := projUnitVec (P x)
    obtain ⟨hv_sq, _, _⟩ := projUnitVec_spec (hP_proj x)
    refine ⟨?_, (vecSq_mulVec_le (hM_det 1 x) v).trans (by rw [hv_sq, mul_one]; exact hlamA_le x)⟩
    have hinv_det : (realPartMat (((A x)⁻¹ : SL2ℂ) : Mat2ℂ)).det = 1 :=
      det_realPartMat_of_sl2 (isReal_inv_sl2 (hreal x))
    have hinv_mul : realPartMat (((A x)⁻¹ : SL2ℂ) : Mat2ℂ) * M 1 x = 1 := by
      rw [hM1_eq x]; exact realPartMat_inv_mul_self (hreal x)
    have hinv_lam : lamPlus (realPartMat (((A x)⁻¹ : SL2ℂ) : Mat2ℂ)) ≤ K₀ ^ 2 := by
      rw [← opNorm_realToComplexMat_sq hinv_det,
        realToComplexMat_realPartMat (isReal_inv_sl2 (hreal x)),
        Matrix.SpecialLinearGroup.l2_opNorm_coe_inv]
      exact (sq_le_sq₀ (norm_nonneg _) hK₀_pos.le).mpr (hA_bound x)
    have h1 : 1 ≤ lamPlus (realPartMat (((A x)⁻¹ : SL2ℂ) : Mat2ℂ)) * vecSq (M 1 x *ᵥ v) := by
      have hv1 : vecSq (realPartMat (((A x)⁻¹ : SL2ℂ) : Mat2ℂ) *ᵥ (M 1 x *ᵥ v)) = 1 := by
        rw [Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec]; exact hv_sq
      rw [← hv1]; exact vecSq_mulVec_le hinv_det (M 1 x *ᵥ v)
    have h2 : 1 ≤ K₀ ^ 2 * vecSq (M 1 x *ᵥ v) :=
      h1.trans (mul_le_mul_of_nonneg_right hinv_lam (vecSq_nonneg _))
    exact (inv_le_iff_one_le_mul₀' (sq_pos_of_pos hK₀_pos)).mpr h2
  have hφ_cont : Continuous φ := by
    have htr_cont : Continuous fun x ↦ ((M 1 x)ᵀ * M 1 x * P x).trace := by
      have hentM : ∀ a b : Fin 2, Continuous fun x ↦ M 1 x a b := fun a b ↦
        (continuous_apply b).comp ((continuous_apply a).comp (hM_cont 1))
      have hentP : ∀ a b : Fin 2, Continuous fun x ↦ P x a b := fun a b ↦
        (continuous_apply b).comp ((continuous_apply a).comp hP_cont)
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_two]
      fun_prop
    exact continuous_const.mul (htr_cont.log fun x ↦
      (lt_of_lt_of_le (inv_pos.mpr (sq_pos_of_pos hK₀_pos)) (htr_bounds x).1).ne')
  have hφ_per : Function.Periodic φ 1 := fun x ↦ by
    dsimp [φ]; rw [hM_per 1 x, hP_per x]
  have hφ_abs_le : ∀ x : ℝ, |φ x| ≤ Real.log K₀ := fun x ↦ by
    have ⟨hlo, hhi⟩ := htr_bounds x
    have htr_pos : 0 < ((M 1 x)ᵀ * M 1 x * P x).trace :=
      lt_of_lt_of_le (inv_pos.mpr (sq_pos_of_pos hK₀_pos)) hlo
    have h1 := Real.log_le_log (inv_pos.mpr (sq_pos_of_pos hK₀_pos)) hlo
    have h2 := Real.log_le_log htr_pos hhi
    rw [Real.log_inv, Real.log_pow] at h1
    rw [Real.log_pow] at h2
    push_cast at h1 h2
    dsimp [φ]; rw [abs_le]; constructor <;> linarith
  -- Upper-triangularization in orthonormal frame R x = [e x | e⊥ x]
  let e : ℝ → Fin 2 → ℝ := fun x ↦ projUnitVec (P x)
  let R : ℝ → Mat2ℝ := fun x ↦ Matrix.of ![![e x 0, -(e x 1)], ![e x 1, e x 0]]
  have hR_orth : ∀ x, (R x)ᵀ * R x = 1 ∧ R x * (R x)ᵀ = 1 ∧ (R x).det = 1 := fun x ↦ by
    have he1 : (e x 0) ^ 2 + (e x 1) ^ 2 = 1 := by
      simpa [vecSq_def] using (projUnitVec_spec (hP_proj x)).1
    refine ⟨?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [R, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [R, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
    · rw [Matrix.det_fin_two]; simp [R]; linarith
  have horth_vec : ∀ y (w : Fin 2 → ℝ), vecSq ((R y)ᵀ *ᵥ w) = vecSq w := fun y w ↦
    vecSq_orthFrame_transpose (projUnitVec_spec (hP_proj y)).1 w
  let T : ℝ → Mat2ℝ := fun x ↦ (R (x + α))ᵀ * M 1 x * R x
  let Tn : ℕ → ℝ → Mat2ℝ := fun n x ↦ (R (x + (n : ℝ) * α))ᵀ * M n x * R x
  have hT_lower0 : ∀ x, T x 1 0 = 0 := fun x ↦ by
    have hAv : P (x + α) *ᵥ (M 1 x *ᵥ e x) = M 1 x *ᵥ e x := by
      have hfix := (projUnitVec_spec (hP_proj x)).2.2
      calc P (x + α) *ᵥ (M 1 x *ᵥ e x)
          = (P (x + α) * M 1 x * P x) *ᵥ e x := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hfix]
        _ = (M 1 x * P x) *ᵥ e x := by rw [hM1_eq x, hP_inv x]
        _ = M 1 x *ᵥ e x := by rw [← Matrix.mulVec_mulVec, hfix]
    have hpe : ∀ i j, P (x + α) i j = e (x + α) i * e (x + α) j :=
      (projUnitVec_spec (hP_proj (x + α))).2.1
    have h0 := congrFun hAv 0
    have h1 := congrFun hAv 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hpe] at h0 h1
    have hgoal : T x 1 0 = -(e (x + α) 1) * (M 1 x *ᵥ e x) 0 +
        e (x + α) 0 * (M 1 x *ᵥ e x) 1 := by
      simp only [T, R, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
      ring
    rw [hgoal]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1 ⊢
    linear_combination e (x + α) 1 * h0 - e (x + α) 0 * h1
  have hT_det : ∀ x, (T x).det = 1 := fun x ↦ by
    dsimp [T]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, (hR_orth (x + α)).2.2,
      hM_det 1 x, (hR_orth x).2.2]; ring
  have hT_00_sq : ∀ x, (T x 0 0) ^ 2 = ((M 1 x)ᵀ * M 1 x * P x).trace := fun x ↦ by
    rw [trace_gram_mul_rankOneProj (M 1 x) (hP_proj x)]
    have hcol0 : (T x *ᵥ ![1, 0]) = ![T x 0 0, 0] := by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hT_lower0 x]
    have hR0 : R x *ᵥ ![1, 0] = e x := by
      ext i; fin_cases i <;> simp [R, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hcalc : vecSq (T x *ᵥ ![1, 0]) = vecSq (M 1 x *ᵥ e x) := by
      dsimp [T]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hR0, horth_vec]
    rw [hcol0] at hcalc
    simpa [vecSq_def] using hcalc
  have hT_00_abs : ∀ x, |T x 0 0| = Real.exp (φ x) := fun x ↦ by
    have htr_pos : 0 < ((M 1 x)ᵀ * M 1 x * P x).trace :=
      lt_of_lt_of_le (inv_pos.mpr (sq_pos_of_pos hK₀_pos)) (htr_bounds x).1
    have hsq : |T x 0 0| ^ 2 = (Real.exp (φ x)) ^ 2 := by
      rw [sq_abs, hT_00_sq x, ← Real.exp_nat_mul]
      dsimp [φ]
      rw [show (2 : ℝ) * (1 / 2 * Real.log ((M 1 x)ᵀ * M 1 x * P x).trace) =
          Real.log ((M 1 x)ᵀ * M 1 x * P x).trace by ring,
        Real.exp_log htr_pos]
    exact (sq_eq_sq₀ (abs_nonneg _) (Real.exp_pos _).le).mp hsq
  have hT_01_le : ∀ x, |T x 0 1| ≤ K₀ := fun x ↦ by
    have hcol1 : vecSq (T x *ᵥ ![0, 1]) = (T x 0 1) ^ 2 + (T x 1 1) ^ 2 := by
      simp [vecSq_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hR1_sq : vecSq (R x *ᵥ ![0, 1]) = 1 := by
      have he1 : (e x 0) ^ 2 + (e x 1) ^ 2 = 1 := by
        simpa [vecSq_def] using (projUnitVec_spec (hP_proj x)).1
      simp [vecSq_def, R]; linarith
    have hle : (T x 0 1) ^ 2 ≤ K₀ ^ 2 := by
      calc (T x 0 1) ^ 2 ≤ vecSq (T x *ᵥ ![0, 1]) := by
            rw [hcol1]; linarith [sq_nonneg (T x 1 1)]
        _ = vecSq (M 1 x *ᵥ (R x *ᵥ ![0, 1])) := by
            dsimp [T]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, horth_vec]
        _ ≤ lamPlus (M 1 x) * vecSq (R x *ᵥ ![0, 1]) := vecSq_mulVec_le (hM_det 1 x) _
        _ ≤ K₀ ^ 2 := by rw [hR1_sq, mul_one]; exact hlamA_le x
    exact (sq_le_sq₀ (abs_nonneg _) hK₀_pos.le).mp (by rwa [sq_abs])
  -- Induction formulas for Tn n x
  have hTn_succ : ∀ n x, Tn (n + 1) x = T (x + (n : ℝ) * α) * Tn n x := fun n x ↦ by
    dsimp [Tn, T]
    rw [hM_succ n x, show x + ((n + 1 : ℕ) : ℝ) * α = x + (n : ℝ) * α + α by push_cast; ring]
    calc (R (x + (n : ℝ) * α + α))ᵀ * (M 1 (x + (n : ℝ) * α) * M n x) * R x
        = (R (x + (n : ℝ) * α + α))ᵀ * M 1 (x + (n : ℝ) * α) *
            ((R (x + (n : ℝ) * α) * (R (x + (n : ℝ) * α))ᵀ) * M n x) * R x := by
          rw [(hR_orth _).2.1, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = (R (x + (n : ℝ) * α + α))ᵀ * M 1 (x + (n : ℝ) * α) * R (x + (n : ℝ) * α) *
            ((R (x + (n : ℝ) * α))ᵀ * M n x * R x) := by simp only [Matrix.mul_assoc]
  have hTn_zero : ∀ x, Tn 0 x = 1 := fun x ↦ by
    dsimp [Tn, M]; simp [realPartMat_one, (hR_orth x).1]
  have hTn_upper : ∀ n x, Tn n x 1 0 = 0 ∧ Tn n x 0 0 * Tn n x 1 1 = 1 ∧
      |Tn n x 0 0| = Real.exp (∑ k ∈ Finset.range n, φ (x + (k : ℝ) * α)) := by
    intro n
    induction n with
    | zero => intro x; simp [hTn_zero]
    | succ n ih =>
      intro x
      obtain ⟨h10, hdet_n, habs_n⟩ := ih x
      have hT10 := hT_lower0 (x + (n : ℝ) * α)
      have hTdet := hT_det (x + (n : ℝ) * α)
      rw [Matrix.det_fin_two, hT10, mul_zero, sub_zero] at hTdet
      rw [hTn_succ n x]
      refine ⟨?_, ?_, ?_⟩
      · simp [Matrix.mul_apply, Fin.sum_univ_two, hT10, h10]
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, hT10, h10, mul_zero, zero_mul, add_zero,
          zero_add]
        calc T (x + (n : ℝ) * α) 0 0 * Tn n x 0 0 * (T (x + (n : ℝ) * α) 1 1 * Tn n x 1 1)
            = (T (x + (n : ℝ) * α) 0 0 * T (x + (n : ℝ) * α) 1 1) * (Tn n x 0 0 * Tn n x 1 1) := by
              ring
          _ = 1 := by rw [hTdet, hdet_n, mul_one]
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, h10, mul_zero, add_zero, abs_mul,
          hT_00_abs, habs_n, Finset.sum_range_succ, Real.exp_add]
        exact mul_comm _ _
  have hTn_00_add : ∀ m n x, Tn (m + n) x 0 0 = Tn m (x + (n : ℝ) * α) 0 0 * Tn n x 0 0 := by
    intro m
    induction m with
    | zero => intro n x; simp [hTn_zero]
    | succ m ih =>
      intro n x
      rw [Nat.succ_add, hTn_succ (m + n) x, hTn_succ m (x + (n : ℝ) * α)]
      have h10_mn := (hTn_upper (m + n) x).1
      have h10_m := (hTn_upper m (x + (n : ℝ) * α)).1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, h10_mn, h10_m, mul_zero, add_zero]
      rw [ih n x, show x + ((m + n : ℕ) : ℝ) * α = x + (n : ℝ) * α + (m : ℝ) * α by
        push_cast; ring, mul_assoc]
  have hTn_01_formula : ∀ n x, Tn n x 0 1 =
      ∑ k ∈ Finset.range n,
        Tn (n - 1 - k) (x + ((k + 1 : ℕ) : ℝ) * α) 0 0 *
          T (x + (k : ℝ) * α) 0 1 * (Tn k x 0 0)⁻¹ := by
    intro n
    induction n with
    | zero => intro x; simp [hTn_zero]
    | succ n ih =>
      intro x
      rw [hTn_succ n x, Finset.sum_range_succ]
      have h11_n : Tn n x 1 1 = (Tn n x 0 0)⁻¹ := eq_inv_of_mul_eq_one_right (hTn_upper n x).2.1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, h11_n, ih x, Finset.mul_sum,
        Nat.add_sub_cancel, Nat.sub_self, hTn_zero, Matrix.one_apply_eq, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      have hidx : n - k = (n - 1 - k) + 1 := by omega
      have hstep : T (x + (n : ℝ) * α) 0 0 *
          Tn (n - 1 - k) (x + ((k + 1 : ℕ) : ℝ) * α) 0 0 =
          Tn (n - k) (x + ((k + 1 : ℕ) : ℝ) * α) 0 0 := by
        rw [hidx, hTn_succ (n - 1 - k) (x + ((k + 1 : ℕ) : ℝ) * α)]
        have h10' := (hTn_upper (n - 1 - k) (x + ((k + 1 : ℕ) : ℝ) * α)).1
        simp only [Matrix.mul_apply, Fin.sum_univ_two, h10', mul_zero, add_zero]
        have hcast : ((n - 1 - k : ℕ) : ℝ) + ((k : ℝ) + 1) = (n : ℝ) := by
          exact_mod_cast (by omega : n - 1 - k + (k + 1) = n)
        have harg : x + (n : ℝ) * α =
            x + ((k + 1 : ℕ) : ℝ) * α + ((n - 1 - k : ℕ) : ℝ) * α := by
          push_cast; linear_combination -α * hcast
        rw [harg]
      rw [← hstep]; ring
  -- Apply Weyl equidistribution to φ
  let I : ℝ := ∫ t in (0 : ℝ)..1, φ t
  have hweyl_exp : ∀ ε > 0, ∃ D ≥ 1, ∀ (n : ℕ) (x : ℝ),
      D⁻¹ * Real.exp ((I - ε) * (n : ℝ)) ≤ |Tn n x 0 0| ∧
      |Tn n x 0 0| ≤ D * Real.exp ((I + ε) * (n : ℝ)) := by
    intro ε hε
    obtain ⟨N₁, hN₁_ge1, hN₁⟩ := tendsto_uniformly_birkhoff_irrational hα hφ_cont hφ_per ε hε
    let D : ℝ := Real.exp ((N₁ : ℝ) * (|I| + ε + Real.log K₀))
    have hD_ge1 : 1 ≤ D := Real.one_le_exp (by have := Real.log_nonneg hK₀_ge1; positivity)
    refine ⟨D, hD_ge1, fun n x ↦ ?_⟩
    rw [(hTn_upper n x).2.2]
    by_cases hn : N₁ ≤ n
    · have h1 := abs_lt.mp (hN₁ n hn x)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlo : (I - ε) * (n : ℝ) ≤ ∑ k ∈ Finset.range n, φ (x + (k : ℝ) * α) :=
        ((lt_div_iff₀ hn_pos).mp (by linarith [h1.1] : I - ε < _)).le
      have hhi : ∑ k ∈ Finset.range n, φ (x + (k : ℝ) * α) ≤ (I + ε) * (n : ℝ) :=
        ((div_lt_iff₀ hn_pos).mp (by linarith [h1.2] : _ < I + ε)).le
      refine ⟨?_, ?_⟩
      · calc D⁻¹ * Real.exp ((I - ε) * (n : ℝ))
            ≤ 1 * Real.exp ((I - ε) * (n : ℝ)) := by
              gcongr; exact inv_le_one_of_one_le₀ hD_ge1
          _ ≤ Real.exp (∑ k ∈ Finset.range n, φ (x + (k : ℝ) * α)) := by
              rw [one_mul]; exact Real.exp_le_exp.mpr hlo
      · calc Real.exp (∑ k ∈ Finset.range n, φ (x + (k : ℝ) * α))
            ≤ Real.exp ((I + ε) * (n : ℝ)) := Real.exp_le_exp.mpr hhi
          _ ≤ D * Real.exp ((I + ε) * (n : ℝ)) :=
              le_mul_of_one_le_left (Real.exp_pos _).le hD_ge1
    · have hlt : (n : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast (not_le.mp hn).le
      have hsum_abs : |∑ k ∈ Finset.range n, φ (x + (k : ℝ) * α)| ≤ (n : ℝ) * Real.log K₀ := by
        calc |∑ k ∈ Finset.range n, φ (x + (k : ℝ) * α)|
            ≤ ∑ k ∈ Finset.range n, |φ (x + (k : ℝ) * α)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k ∈ Finset.range n, Real.log K₀ := Finset.sum_le_sum fun k _ ↦ hφ_abs_le _
          _ = (n : ℝ) * Real.log K₀ := by simp
      have hlogK_nn : 0 ≤ Real.log K₀ := Real.log_nonneg hK₀_ge1
      have hS := abs_le.mp hsum_abs
      have hI_abs : -|I| ≤ I ∧ I ≤ |I| := ⟨neg_abs_le I, le_abs_self I⟩
      refine ⟨?_, ?_⟩
      · rw [show D⁻¹ * Real.exp ((I - ε) * (n : ℝ)) =
            Real.exp ((I - ε) * (n : ℝ) - (N₁ : ℝ) * (|I| + ε + Real.log K₀)) by
          dsimp [D]; rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring]
        exact Real.exp_le_exp.mpr (by nlinarith)
      · rw [show D * Real.exp ((I + ε) * (n : ℝ)) =
            Real.exp ((I + ε) * (n : ℝ) + (N₁ : ℝ) * (|I| + ε + Real.log K₀)) by
          dsimp [D]; rw [← Real.exp_add]; congr 1; ring]
        exact Real.exp_le_exp.mpr (by nlinarith)
  -- Rule out I = 0
  have hI_ne_zero : I ≠ 0 := by
    intro hI0
    obtain ⟨D, hD1, hD⟩ := hweyl_exp (γ / 2) (half_pos hγ)
    rw [hI0, zero_sub, zero_add] at hD
    have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD1
    have hnorm_le : ∀ n : ℕ, 1 ≤ n →
        C * Real.exp (γ * (n : ℝ)) ≤
          2 * D * Real.exp (γ / 2 * (n : ℝ)) +
            (n : ℝ) * K₀ * D ^ 2 * Real.exp (γ / 2 * (n : ℝ)) := fun n hn ↦ by
      have ha_le : |Tn n 0 0 0| ≤ D * Real.exp (γ / 2 * (n : ℝ)) := (hD n 0).2
      have ha_inv_le : |(Tn n 0 0 0)⁻¹| ≤ D * Real.exp (γ / 2 * (n : ℝ)) := by
        rw [abs_inv]
        calc |Tn n 0 0 0|⁻¹ ≤ (D⁻¹ * Real.exp (-(γ / 2) * (n : ℝ)))⁻¹ :=
              inv_anti₀ (by positivity) (hD n 0).1
          _ = D * Real.exp (γ / 2 * (n : ℝ)) := by
              rw [mul_inv, inv_inv, ← Real.exp_neg]; congr 2; ring
      have hb_le : |Tn n 0 0 1| ≤ (n : ℝ) * K₀ * D ^ 2 * Real.exp (γ / 2 * (n : ℝ)) := by
        rw [hTn_01_formula n 0]
        calc |∑ k ∈ Finset.range n,
                Tn (n - 1 - k) (0 + ((k + 1 : ℕ) : ℝ) * α) 0 0 *
                  T (0 + (k : ℝ) * α) 0 1 * (Tn k 0 0 0)⁻¹|
            ≤ ∑ k ∈ Finset.range n,
                |Tn (n - 1 - k) (0 + ((k + 1 : ℕ) : ℝ) * α) 0 0 *
                  T (0 + (k : ℝ) * α) 0 1 * (Tn k 0 0 0)⁻¹| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k ∈ Finset.range n, K₀ * D ^ 2 * Real.exp (γ / 2 * (n : ℝ)) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hkn : k < n := Finset.mem_range.mp hk
              rw [abs_mul, abs_mul, abs_inv]
              have h1 := (hD (n - 1 - k) (0 + ((k + 1 : ℕ) : ℝ) * α)).2
              have h2 := hT_01_le (0 + (k : ℝ) * α)
              have h3 : |Tn k 0 0 0|⁻¹ ≤ D * Real.exp (γ / 2 * (k : ℝ)) := by
                calc |Tn k 0 0 0|⁻¹ ≤ (D⁻¹ * Real.exp (-(γ / 2) * (k : ℝ)))⁻¹ :=
                      inv_anti₀ (by positivity) (hD k 0).1
                  _ = D * Real.exp (γ / 2 * (k : ℝ)) := by
                      rw [mul_inv, inv_inv, ← Real.exp_neg]; congr 2; ring
              have hcast : ((n - 1 - k : ℕ) : ℝ) + (k : ℝ) ≤ (n : ℝ) := by
                exact_mod_cast (by omega : n - 1 - k + k ≤ n)
              calc |Tn (n - 1 - k) (0 + ((k + 1 : ℕ) : ℝ) * α) 0 0| *
                    |T (0 + (k : ℝ) * α) 0 1| * |Tn k 0 0 0|⁻¹
                  ≤ (D * Real.exp (γ / 2 * ((n - 1 - k : ℕ) : ℝ))) * K₀ *
                      (D * Real.exp (γ / 2 * (k : ℝ))) := by gcongr
                _ = K₀ * D ^ 2 * Real.exp (γ / 2 * (((n - 1 - k : ℕ) : ℝ) + (k : ℝ))) := by
                    have hexp : Real.exp (γ / 2 * ((n - 1 - k : ℕ) : ℝ)) *
                        Real.exp (γ / 2 * (k : ℝ)) =
                        Real.exp (γ / 2 * (((n - 1 - k : ℕ) : ℝ) + (k : ℝ))) := by
                      rw [← Real.exp_add]; congr 1; ring
                    linear_combination K₀ * D ^ 2 * hexp
                _ ≤ K₀ * D ^ 2 * Real.exp (γ / 2 * (n : ℝ)) := by gcongr
          _ = (n : ℝ) * K₀ * D ^ 2 * Real.exp (γ / 2 * (n : ℝ)) := by simp; ring
      have hfrob_eq : frobSq (Tn n 0) = frobSq (M n 0) := by
        rw [frobSq_eq_trace, frobSq_eq_trace]
        dsimp [Tn]
        have hT1 : ((R (0 + (n : ℝ) * α))ᵀ * M n 0 * R 0)ᵀ *
            ((R (0 + (n : ℝ) * α))ᵀ * M n 0 * R 0) =
            (R 0)ᵀ * ((M n 0)ᵀ * M n 0) * R 0 := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
          calc (R 0)ᵀ * ((M n 0)ᵀ * R (0 + (n : ℝ) * α)) *
                ((R (0 + (n : ℝ) * α))ᵀ * M n 0 * R 0)
              = (R 0)ᵀ * (M n 0)ᵀ * (R (0 + (n : ℝ) * α) * (R (0 + (n : ℝ) * α))ᵀ) *
                  M n 0 * R 0 := by simp only [Matrix.mul_assoc]
            _ = (R 0)ᵀ * ((M n 0)ᵀ * M n 0) * R 0 := by
                rw [(hR_orth _).2.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        rw [hT1, Matrix.trace_mul_cycle, (hR_orth 0).2.1, Matrix.one_mul]
      have hnorm_frob : ‖realToComplexMat (M n 0)‖ ≤ Real.sqrt (frobSq (Tn n 0)) := by
        have hsq : ‖realToComplexMat (M n 0)‖ ^ 2 ≤ frobSq (M n 0) := by
          rw [opNorm_realToComplexMat_sq (hM_det n 0)]
          linarith [lamPlus_add_lamMinus (M n 0), lamMinus_pos (hM_det n 0)]
        rw [hfrob_eq]
        exact Real.le_sqrt_of_sq_le hsq
      have h10 := (hTn_upper n 0).1
      have h11 : Tn n 0 1 1 = (Tn n 0 0 0)⁻¹ := eq_inv_of_mul_eq_one_right (hTn_upper n 0).2.1
      have hsqrt_le : Real.sqrt (frobSq (Tn n 0)) ≤
          |Tn n 0 0 0| + |Tn n 0 0 1| + |(Tn n 0 0 0)⁻¹| := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [frobSq_def, h10, h11]
        nlinarith [sq_abs (Tn n 0 0 0), sq_abs (Tn n 0 0 1), sq_abs ((Tn n 0 0 0)⁻¹),
          abs_nonneg (Tn n 0 0 0), abs_nonneg (Tn n 0 0 1), abs_nonneg ((Tn n 0 0 0)⁻¹)]
      have hg := hgrowth 0 n hn
      rw [← hM_coe n 0] at hg
      linarith [hg.trans (hnorm_frob.trans hsqrt_le)]
    have hcontra : ∀ n : ℕ, 1 ≤ n →
        C * Real.exp (γ / 2 * (n : ℝ)) ≤ 2 * D + (n : ℝ) * K₀ * D ^ 2 := fun n hn ↦ by
      have h1 := hnorm_le n hn
      have hexp_pos : 0 < Real.exp (γ / 2 * (n : ℝ)) := Real.exp_pos _
      have hsplit : Real.exp (γ * (n : ℝ)) =
          Real.exp (γ / 2 * (n : ℝ)) * Real.exp (γ / 2 * (n : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsplit] at h1
      nlinarith
    have hquad : ∀ n : ℕ, (γ / 2 * (n : ℝ)) ^ 2 / 2 ≤ Real.exp (γ / 2 * (n : ℝ)) := fun n ↦ by
      have ht : 0 ≤ γ / 2 * (n : ℝ) := by positivity
      have h2 := Real.sum_le_exp_of_nonneg ht 3
      simp [Finset.sum_range_succ, Nat.factorial] at h2
      linarith
    obtain ⟨n, hn⟩ := exists_nat_gt ((2 * D + K₀ * D ^ 2) / (C * (γ / 2) ^ 2 / 2) + 1)
    have hn1 : 1 ≤ n := by
      have hpos : 0 ≤ (2 * D + K₀ * D ^ 2) / (C * (γ / 2) ^ 2 / 2) := by positivity
      have : (1 : ℝ) < (n : ℝ) := by linarith
      exact_mod_cast this.le
    have h1 := hcontra n hn1
    have h2 := hquad n
    have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have h3 : (2 * D + K₀ * D ^ 2) * (n : ℝ) < C * ((γ / 2 * (n : ℝ)) ^ 2 / 2) := by
      have hden : 0 < C * (γ / 2) ^ 2 / 2 := by positivity
      have hmul := (div_lt_iff₀ hden).mp (by linarith :
        (2 * D + K₀ * D ^ 2) / (C * (γ / 2) ^ 2 / 2) < (n : ℝ))
      have hmul2 := mul_lt_mul_of_pos_right hmul (lt_of_lt_of_le zero_lt_one hn_pos)
      linarith [show C * (γ / 2) ^ 2 / 2 * (n : ℝ) * (n : ℝ) =
        C * ((γ / 2 * (n : ℝ)) ^ 2 / 2) by ring]
    have h4 : 2 * D + (n : ℝ) * K₀ * D ^ 2 ≤ (2 * D + K₀ * D ^ 2) * (n : ℝ) := by nlinarith
    have h5 : C * ((γ / 2 * (n : ℝ)) ^ 2 / 2) ≤ C * Real.exp (γ / 2 * (n : ℝ)) := by gcongr
    linarith
  -- Rule out I > 0
  have hI_not_pos : ¬ 0 < I := by
    intro hIpos
    obtain ⟨D, hD1, hD⟩ := hweyl_exp (I / 2) (half_pos hIpos)
    have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD1
    let r : ℝ := Real.exp (-I)
    have hr_pos : 0 < r := Real.exp_pos _
    have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hIpos)
    let Mratio : ℝ := K₀ ^ 2 * D ^ 2 / (1 - r)
    have hratio_le : ∀ n : ℕ, |Tn n 0 0 1| / |Tn n 0 0 0| ≤ Mratio := fun n ↦ by
      rw [← abs_div, hTn_01_formula n 0, Finset.sum_div]
      calc |∑ k ∈ Finset.range n,
              Tn (n - 1 - k) (0 + ((k + 1 : ℕ) : ℝ) * α) 0 0 *
                T (0 + (k : ℝ) * α) 0 1 * (Tn k 0 0 0)⁻¹ / Tn n 0 0 0|
          ≤ ∑ k ∈ Finset.range n,
              |Tn (n - 1 - k) (0 + ((k + 1 : ℕ) : ℝ) * α) 0 0 *
                T (0 + (k : ℝ) * α) 0 1 * (Tn k 0 0 0)⁻¹ / Tn n 0 0 0| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range n, K₀ ^ 2 * D ^ 2 * r ^ k := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hkn : k < n := Finset.mem_range.mp hk
            have hsplit_a : Tn n 0 0 0 =
                Tn (n - 1 - k) (0 + ((k + 1 : ℕ) : ℝ) * α) 0 0 *
                  T (0 + (k : ℝ) * α) 0 0 * Tn k 0 0 0 := by
              have hn_eq : n = (n - 1 - k) + (k + 1) := by omega
              conv_lhs => rw [hn_eq]
              rw [hTn_00_add (n - 1 - k) (k + 1) 0, hTn_succ k 0]
              have h10k := (hTn_upper k 0).1
              simp only [Matrix.mul_apply, Fin.sum_univ_two, h10k, mul_zero, add_zero]
              ring
            have hTn_rem_ne : Tn (n - 1 - k) (0 + ((k + 1 : ℕ) : ℝ) * α) 0 0 ≠ 0 := fun h0 ↦ by
              have := (hTn_upper (n - 1 - k) (0 + ((k + 1 : ℕ) : ℝ) * α)).2.1
              rw [h0, zero_mul] at this; norm_num at this
            have hT_k_ne : T (0 + (k : ℝ) * α) 0 0 ≠ 0 := fun h0 ↦ by
              have := hT_00_abs (0 + (k : ℝ) * α); rw [h0, abs_zero] at this
              linarith [Real.exp_pos (φ (0 + (k : ℝ) * α))]
            have hTk_ne : Tn k 0 0 0 ≠ 0 := fun h0 ↦ by
              have := (hTn_upper k 0).2.1; rw [h0, zero_mul] at this; norm_num at this
            have hsimp : Tn (n - 1 - k) (0 + ((k + 1 : ℕ) : ℝ) * α) 0 0 *
                T (0 + (k : ℝ) * α) 0 1 * (Tn k 0 0 0)⁻¹ / Tn n 0 0 0 =
                T (0 + (k : ℝ) * α) 0 1 / (T (0 + (k : ℝ) * α) 0 0 * (Tn k 0 0 0) ^ 2) := by
              rw [hsplit_a]; field_simp [hTn_rem_ne, hT_k_ne, hTk_ne]
            rw [hsimp, abs_div, abs_mul, abs_pow]
            have hT01 := hT_01_le (0 + (k : ℝ) * α)
            have hT00_lo : K₀⁻¹ ≤ |T (0 + (k : ℝ) * α) 0 0| := by
              rw [hT_00_abs]
              have h1 := (abs_le.mp (hφ_abs_le (0 + (k : ℝ) * α))).1
              calc K₀⁻¹ = Real.exp (-Real.log K₀) := by rw [Real.exp_neg, Real.exp_log hK₀_pos]
                _ ≤ Real.exp (φ (0 + (k : ℝ) * α)) := Real.exp_le_exp.mpr h1
            have hTk_lo : D⁻¹ * Real.exp (I / 2 * (k : ℝ)) ≤ |Tn k 0 0 0| := by
              simpa [show I - I / 2 = I / 2 by ring] using (hD k 0).1
            have hTk_sq : D⁻¹ ^ 2 * Real.exp (I * (k : ℝ)) ≤ |Tn k 0 0 0| ^ 2 := by
              have h1 := (sq_le_sq₀ (by positivity) (abs_nonneg _)).mpr hTk_lo
              have h2e : Real.exp (I / 2 * (k : ℝ)) ^ 2 = Real.exp (I * (k : ℝ)) := by
                rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
              simpa [mul_pow, h2e] using h1
            have hden_lo : K₀⁻¹ * (D⁻¹ ^ 2 * Real.exp (I * (k : ℝ))) ≤
                |T (0 + (k : ℝ) * α) 0 0| * |Tn k 0 0 0| ^ 2 :=
              mul_le_mul hT00_lo hTk_sq (by positivity) (by positivity)
            calc |T (0 + (k : ℝ) * α) 0 1| / (|T (0 + (k : ℝ) * α) 0 0| * |Tn k 0 0 0| ^ 2)
                ≤ K₀ / (K₀⁻¹ * (D⁻¹ ^ 2 * Real.exp (I * (k : ℝ)))) :=
                  div_le_div₀ hK₀_pos.le hT01 (by positivity) hden_lo
              _ = K₀ ^ 2 * D ^ 2 * r ^ k := by
                  dsimp [r]; rw [← Real.exp_nat_mul]
                  have hexp : Real.exp ((k : ℕ) * (-I)) = (Real.exp (I * (k : ℝ)))⁻¹ := by
                    rw [← Real.exp_neg]; congr 1; ring
                  rw [hexp]; field_simp [hK₀_pos.ne', hD_pos.ne']
        _ = K₀ ^ 2 * D ^ 2 * ∑ k ∈ Finset.range n, r ^ k := by rw [← Finset.mul_sum]
        _ ≤ Mratio := by
            dsimp [Mratio]
            have hgeom : ∑ k ∈ Finset.range n, r ^ k = (1 - r ^ n) / (1 - r) := by
              rw [geom_sum_eq hr_lt1.ne, ← neg_div_neg_eq]; congr 1 <;> ring
            rw [hgeom, ← mul_div_assoc]
            refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hr_lt1).le
            simpa only [mul_one] using
              mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hr_pos.le n] : 1 - r ^ n ≤ 1)
                (by positivity : 0 ≤ K₀ ^ 2 * D ^ 2)
    have hu_bound : ∀ k : ℕ,
        let s := projUnitVec (Pseq k 0)
        let u := (R 0)ᵀ *ᵥ s
        |u 0| ≤ Mratio * |u 1| + D * Real.exp (-(I / 2) * ((k + N₀ : ℕ) : ℝ)) ∧
        |u 1| ≤ Real.sqrt (frobSq (P 0 - Pseq k 0)) ∧
        (u 0) ^ 2 + (u 1) ^ 2 = 1 := fun k ↦ by
      set s := projUnitVec (Pseq k 0)
      set u := (R 0)ᵀ *ᵥ s
      obtain ⟨hs_sq, _, hs_fix⟩ := projUnitVec_spec (hPseq_proj k 0)
      have hu_sq : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
        simpa [vecSq_def, u] using (horth_vec 0 s).trans hs_sq
      have hu1_le : |u 1| ≤ Real.sqrt (frobSq (P 0 - Pseq k 0)) := by
        have hdet_u1 : u 1 = det2 (e 0) s := by
          simp only [u, R, det2_def, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two]; ring
        have h2 := (frobSq_sub_rankOneProj (hP_proj 0) (hPseq_proj k 0)).2
        rw [hdet_u1]
        have hsq : (det2 (e 0) s) ^ 2 ≤ frobSq (P 0 - Pseq k 0) := by
          dsimp [e]; linarith [sq_nonneg (det2 (projUnitVec (P 0)) s)]
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
      have hTnu_sq : vecSq (Tn (k + N₀) 0 *ᵥ u) ≤ 1 := by
        have h1 : Tn (k + N₀) 0 *ᵥ u =
            (R (0 + ((k + N₀ : ℕ) : ℝ) * α))ᵀ *ᵥ (M (k + N₀) 0 *ᵥ s) := by
          dsimp [Tn, u]
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          congr 2
          rw [Matrix.mulVec_mulVec, (hR_orth 0).2.1, Matrix.one_mulVec]
        rw [h1, horth_vec]
        have ht := two_lt_frobSq_of_one_lt_norm (hM_det (k + N₀) 0)
          (hgt1 (k + N₀) (Nat.le_add_left N₀ k) 0)
        have hQ0 : ((1 : Mat2ℝ) - Pseq k 0) *ᵥ s = 0 := by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, hs_fix, sub_self]
        rw [vecSq_mulVec_decomp (hM_det (k + N₀) 0) ht s,
          show minProj (M (k + N₀) 0) = Pseq k 0 from rfl, hs_fix, hQ0, hs_sq,
          lamMinus_eq_inv_lamPlus (hM_det (k + N₀) 0)]
        simp only [vecSq_def, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero, mul_zero, mul_one]
        exact inv_le_one_of_one_le₀ (one_le_lamPlus (hM_det (k + N₀) 0))
      have hcoord0 : |Tn (k + N₀) 0 0 0 * u 0 + Tn (k + N₀) 0 0 1 * u 1| ≤ 1 := by
        have hc : (Tn (k + N₀) 0 *ᵥ u) 0 = Tn (k + N₀) 0 0 0 * u 0 + Tn (k + N₀) 0 0 1 * u 1 := by
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        have hsq : ((Tn (k + N₀) 0 *ᵥ u) 0) ^ 2 ≤ 1 := by
          rw [vecSq_def] at hTnu_sq; linarith [sq_nonneg ((Tn (k + N₀) 0 *ᵥ u) 1)]
        rw [← hc]
        exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by simpa [sq_abs] using hsq)
      have ha_lo : D⁻¹ * Real.exp (I / 2 * ((k + N₀ : ℕ) : ℝ)) ≤ |Tn (k + N₀) 0 0 0| := by
        simpa [show I - I / 2 = I / 2 by ring] using (hD (k + N₀) 0).1
      have ha_pos : 0 < |Tn (k + N₀) 0 0 0| := lt_of_lt_of_le (by positivity) ha_lo
      have htri : |Tn (k + N₀) 0 0 0| * |u 0| ≤ 1 + |Tn (k + N₀) 0 0 1| * |u 1| := by
        have h1 := abs_sub_abs_le_abs_add (Tn (k + N₀) 0 0 0 * u 0) (Tn (k + N₀) 0 0 1 * u 1)
        rw [abs_mul, abs_mul] at h1
        linarith
      have hdiv : |u 0| ≤ (|Tn (k + N₀) 0 0 1| / |Tn (k + N₀) 0 0 0|) * |u 1| +
          |Tn (k + N₀) 0 0 0|⁻¹ := by
        have := div_le_div_of_nonneg_right htri ha_pos.le
        rw [mul_div_cancel_left₀ _ ha_pos.ne', add_div, mul_div_right_comm, one_div] at this
        linarith
      have hinv_a : |Tn (k + N₀) 0 0 0|⁻¹ ≤ D * Real.exp (-(I / 2) * ((k + N₀ : ℕ) : ℝ)) := by
        calc |Tn (k + N₀) 0 0 0|⁻¹
            ≤ (D⁻¹ * Real.exp (I / 2 * ((k + N₀ : ℕ) : ℝ)))⁻¹ := inv_anti₀ (by positivity) ha_lo
          _ = D * Real.exp (-(I / 2) * ((k + N₀ : ℕ) : ℝ)) := by
              rw [mul_inv, inv_inv, ← Real.exp_neg]; congr 2; ring
      have hu0_le : |u 0| ≤ Mratio * |u 1| + D * Real.exp (-(I / 2) * ((k + N₀ : ℕ) : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_right (hratio_le (k + N₀)) (abs_nonneg (u 1))
        linarith
      exact ⟨hu0_le, hu1_le, hu_sq⟩
    have hlim_E : Tendsto (fun k : ℕ ↦ D * Real.exp (-(I / 2) * ((k + N₀ : ℕ) : ℝ)))
        atTop (𝓝 0) := by
      have hr2 : Real.exp (-(I / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have heq : (fun k : ℕ ↦ D * Real.exp (-(I / 2) * ((k + N₀ : ℕ) : ℝ))) =
          fun k ↦ (D * Real.exp (-(I / 2) * (N₀ : ℝ))) * (Real.exp (-(I / 2))) ^ k :=
        funext fun k ↦ by
          rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]; congr 2; push_cast; ring
      rw [heq]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hr2).const_mul _
    have hMratio_nn : 0 ≤ Mratio := div_nonneg (by positivity) (sub_pos.mpr hr_lt1).le
    obtain ⟨k₁, hk₁⟩ := Metric.tendsto_atTop.mp hP_approx (1 / (4 * (Mratio + 1))) (by positivity)
    obtain ⟨k₂, hk₂⟩ := Metric.tendsto_atTop.mp hlim_E (1 / 4) (by norm_num)
    let k := max k₁ k₂
    obtain ⟨hu0, hu1, husq⟩ := hu_bound k
    have hP_small : Real.sqrt (frobSq (P 0 - Pseq k 0)) < 1 / (4 * (Mratio + 1)) := by
      have h2 := hk₁ k (le_max_left _ _)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at h2
    have hE_small : D * Real.exp (-(I / 2) * ((k + N₀ : ℕ) : ℝ)) < 1 / 4 := by
      have h2 := hk₂ k (le_max_right _ _)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
    have hu1_lt : |((R 0)ᵀ *ᵥ projUnitVec (Pseq k 0)) 1| < 1 / 4 := by
      have hle1 : 1 / (4 * (Mratio + 1)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      exact (hu1.trans_lt hP_small).trans_le hle1
    have hM_u1 : Mratio * |((R 0)ᵀ *ᵥ projUnitVec (Pseq k 0)) 1| < 1 / 4 := by
      have h1 := mul_le_mul_of_nonneg_left (hu1.trans hP_small.le) hMratio_nn
      have h2 : Mratio * (1 / (4 * (Mratio + 1))) < 1 / 4 := by
        rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      exact h1.trans_lt h2
    have hu0_lt : |((R 0)ᵀ *ᵥ projUnitVec (Pseq k 0)) 0| < 1 / 2 := by linarith
    have hsq0 : (((R 0)ᵀ *ᵥ projUnitVec (Pseq k 0)) 0) ^ 2 < 1 / 4 := by
      nlinarith [sq_abs (((R 0)ᵀ *ᵥ projUnitVec (Pseq k 0)) 0),
        abs_nonneg (((R 0)ᵀ *ᵥ projUnitVec (Pseq k 0)) 0)]
    have hsq1 : (((R 0)ᵀ *ᵥ projUnitVec (Pseq k 0)) 1) ^ 2 < 1 / 16 := by
      nlinarith [sq_abs (((R 0)ᵀ *ᵥ projUnitVec (Pseq k 0)) 1),
        abs_nonneg (((R 0)ᵀ *ᵥ projUnitVec (Pseq k 0)) 1)]
    linarith
  -- Therefore I < 0 and uniform exponential decay holds on im(P)
  have hI_neg : I < 0 := lt_of_le_of_ne (not_lt.mp hI_not_pos) hI_ne_zero
  obtain ⟨D, hD1, hD⟩ := hweyl_exp (-I / 2) (by linarith)
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD1
  refine ⟨P, D, -I / 2, hP_cont, hP_per, hD_pos, by linarith, hP_proj, hP_inv, ?_⟩
  intro x n v hv
  let c : ℝ := e x 0 * v 0 + e x 1 * v 1
  have hv_eq : v = c • e x := rankOneProj_span_eq (hP_proj x) hv
  have hv_norm : Real.sqrt (vecSq v) = |c| := by
    rw [hv_eq]
    have hsq : vecSq (c • e x) = c ^ 2 := by
      have he1 : (e x 0) ^ 2 + (e x 1) ^ 2 = 1 := by
        simpa [vecSq_def] using (projUnitVec_spec (hP_proj x)).1
      simp only [vecSq_def, Pi.smul_apply, smul_eq_mul]; linear_combination c ^ 2 * he1
    rw [hsq, Real.sqrt_sq_eq_abs]
  have hMv_norm : Real.sqrt (vecSq (M n x *ᵥ v)) = |c| * |Tn n x 0 0| := by
    have hR0 : R x *ᵥ ![1, 0] = e x := by
      ext i; fin_cases i <;> simp [R, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hcol0 : Tn n x *ᵥ ![1, 0] = ![Tn n x 0 0, 0] := by
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, (hTn_upper n x).1]
    have hMe_sq : vecSq (M n x *ᵥ e x) = (Tn n x 0 0) ^ 2 := by
      have h1 : vecSq (Tn n x *ᵥ ![1, 0]) = vecSq (M n x *ᵥ e x) := by
        dsimp [Tn]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hR0, horth_vec]
      rw [hcol0] at h1; simpa [vecSq_def] using h1.symm
    have hMv_sq : vecSq (M n x *ᵥ v) = (|c| * |Tn n x 0 0|) ^ 2 := by
      rw [hv_eq, Matrix.mulVec_smul]
      have hsc : vecSq (c • (M n x *ᵥ e x)) = c ^ 2 * vecSq (M n x *ᵥ e x) := by
        simp only [vecSq_def, Pi.smul_apply, smul_eq_mul]; ring
      rw [hsc, hMe_sq, mul_pow, sq_abs, sq_abs]
    rw [hMv_sq, Real.sqrt_sq (mul_nonneg (abs_nonneg c) (abs_nonneg _))]
  have hbound := (hD n x).2
  rw [show I + -I / 2 = -(-I / 2) by ring] at hbound
  change Real.sqrt (vecSq (M n x *ᵥ v)) ≤ _
  rw [hMv_norm, hv_norm]
  calc |c| * |Tn n x 0 0| ≤ |c| * (D * Real.exp (-(-I / 2) * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hbound (abs_nonneg c)
    _ = D * Real.exp (-(-I / 2) * (n : ℝ)) * |c| := by ring

end StableBundle

/-! ### 3. Two-Sided Exponential Dichotomy -/

section ExponentialDichotomy

/-- **Yoccoz Uniform Exponential Dichotomy for Real-Slice Cocycles**: every uniformly hyperbolic
continuous $1$-periodic real-slice $\mathrm{SL}(2, \mathbb{C})$ cocycle over an irrational
rotation admits unit real initial vectors `vS, vU : Fin 2 → ℝ` at $x = 0$ whose two-sided cocycle
orbits decay uniformly forward (`vS`) and backward (`vU`) and remain uniformly separated in angle
along the entire orbit. -/
theorem exists_exponential_dichotomy_of_uniformlyHyperbolic {α : ℝ} (hα : Irrational α)
    {A : ℝ → SL2ℂ} (hA : Continuous A) (hper : Function.Periodic A 1)
    (hreal : ∀ x : ℝ, ∀ i j : Fin 2, ((A x : Mat2ℂ) i j).im = 0)
    (huh : TransferCocycle.IsUniformlyHyperbolic α A) :
    ∃ (vS vU : Fin 2 → ℝ) (Cs Cu γs γu δ : ℝ),
      0 < Cs ∧ 0 < Cu ∧ 0 < γs ∧ 0 < γu ∧ 0 < δ ∧
      (vS 0) ^ 2 + (vS 1) ^ 2 = 1 ∧ (vU 0) ^ 2 + (vU 1) ^ 2 = 1 ∧
      (∀ m : ℤ,
        let wS : Fin 2 → ℝ := fun i ↦ (((TransferCocycle.qpIterate α A m 0 : Mat2ℂ) *ᵥ
          fun j ↦ (vS j : ℂ)) i).re
        let wU : Fin 2 → ℝ := fun i ↦ (((TransferCocycle.qpIterate α A m 0 : Mat2ℂ) *ᵥ
          fun j ↦ (vU j : ℂ)) i).re
        δ * Real.sqrt ((wS 0) ^ 2 + (wS 1) ^ 2) * Real.sqrt ((wU 0) ^ 2 + (wU 1) ^ 2) ≤
          |wS 0 * wU 1 - wS 1 * wU 0| ∧
        (∀ k : ℕ,
          let wSk : Fin 2 → ℝ := fun i ↦
            (((TransferCocycle.qpIterate α A (m + (k : ℤ)) 0 : Mat2ℂ) *ᵥ
              fun j ↦ (vS j : ℂ)) i).re
          Real.sqrt ((wSk 0) ^ 2 + (wSk 1) ^ 2) ≤
            Cs * Real.exp (-γs * (k : ℝ)) * Real.sqrt ((wS 0) ^ 2 + (wS 1) ^ 2)) ∧
        (∀ k : ℕ,
          let wUk : Fin 2 → ℝ := fun i ↦
            (((TransferCocycle.qpIterate α A (m - (k : ℤ)) 0 : Mat2ℂ) *ᵥ
              fun j ↦ (vU j : ℂ)) i).re
          Real.sqrt ((wUk 0) ^ 2 + (wUk 1) ^ 2) ≤
            Cu * Real.exp (-γu * (k : ℝ)) * Real.sqrt ((wU 0) ^ 2 + (wU 1) ^ 2))) := by
  obtain ⟨Ps, Cs, γs, hPs_cont, hPs_per, hCs, hγs, hPs_proj, hPs_inv, hPs_decay⟩ :=
    exists_stable_bundle_of_uniformlyHyperbolic hα hA hper hreal huh
  let B : ℝ → SL2ℂ := fun y ↦ (A (y - α))⁻¹
  have hB_cont : Continuous B := (hA.comp (continuous_id.sub continuous_const)).inv
  have hB_per : Function.Periodic B 1 := fun y ↦ by
    dsimp [B]; rw [show y + 1 - α = y - α + 1 by ring, hper]
  have hB_real : ∀ x i j, ((B x : Mat2ℂ) i j).im = 0 := fun x ↦ isReal_inv_sl2 (hreal (x - α))
  have hB_uh : TransferCocycle.IsUniformlyHyperbolic (-α) B := by
    obtain ⟨C, hC, γ, hγ, hg⟩ := huh
    refine ⟨C, hC, γ, hγ, fun x n hn ↦ ?_⟩
    rw [qpIterate_backward_eq A n x, TransferCocycle.qpIterate_neg_natCast,
      Matrix.SpecialLinearGroup.l2_opNorm_coe_inv]
    exact hg (x - (n : ℝ) * α) n hn
  obtain ⟨Pu, Cu, γu, hPu_cont, hPu_per, hCu, hγu, hPu_proj, hPu_inv, hPu_decay⟩ :=
    exists_stable_bundle_of_uniformlyHyperbolic hα.neg hB_cont hB_per hB_real hB_uh
  -- Forward and backward single-step invariance for both Ps and Pu
  have hPs_fwd : ∀ (x : ℝ) (v : Fin 2 → ℝ), Ps x *ᵥ v = v →
      Ps (x + α) *ᵥ (realPartMat (A x : Mat2ℂ) *ᵥ v) = realPartMat (A x : Mat2ℂ) *ᵥ v := by
    intro x v hv
    calc Ps (x + α) *ᵥ (realPartMat (A x : Mat2ℂ) *ᵥ v)
        = (Ps (x + α) * realPartMat (A x : Mat2ℂ) * Ps x) *ᵥ v := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv]
      _ = (realPartMat (A x : Mat2ℂ) * Ps x) *ᵥ v := by rw [hPs_inv x]
      _ = realPartMat (A x : Mat2ℂ) *ᵥ v := by rw [← Matrix.mulVec_mulVec, hv]
  have hPs_bwd : ∀ (x : ℝ) (v : Fin 2 → ℝ), Ps x *ᵥ v = v →
      Ps (x - α) *ᵥ (realPartMat (((A (x - α))⁻¹ : SL2ℂ) : Mat2ℂ) *ᵥ v) =
        realPartMat (((A (x - α))⁻¹ : SL2ℂ) : Mat2ℂ) *ᵥ v := fun x v hv ↦
    rankOneProj_inv_step (hPs_proj (x - α)) (hPs_proj x)
      (realPartMat_inv_mul_self (hreal (x - α)))
      (by simpa [sub_add_cancel] using hPs_inv (x - α)) hv
  have hPu_fwd : ∀ (x : ℝ) (v : Fin 2 → ℝ), Pu x *ᵥ v = v →
      Pu (x + α) *ᵥ (realPartMat (A x : Mat2ℂ) *ᵥ v) = realPartMat (A x : Mat2ℂ) *ᵥ v := by
    intro x v hv
    have hQBP : Pu x * realPartMat (B (x + α) : Mat2ℂ) * Pu (x + α) =
        realPartMat (B (x + α) : Mat2ℂ) * Pu (x + α) := by
      simpa [add_neg_cancel_right] using hPu_inv (x + α)
    have hAB : realPartMat (A x : Mat2ℂ) * realPartMat (B (x + α) : Mat2ℂ) = 1 := by
      dsimp [B]; rw [add_sub_cancel_right]; exact realPartMat_mul_inv_self (hreal x)
    exact rankOneProj_inv_step (hPu_proj (x + α)) (hPu_proj x) hAB hQBP hv
  have hPu_bwd : ∀ (x : ℝ) (v : Fin 2 → ℝ), Pu x *ᵥ v = v →
      Pu (x - α) *ᵥ (realPartMat (((A (x - α))⁻¹ : SL2ℂ) : Mat2ℂ) *ᵥ v) =
        realPartMat (((A (x - α))⁻¹ : SL2ℂ) : Mat2ℂ) *ᵥ v := by
    intro x v hv
    have hinv := hPu_inv x
    rw [← sub_eq_add_neg] at hinv
    calc Pu (x - α) *ᵥ (realPartMat (B x : Mat2ℂ) *ᵥ v)
        = (Pu (x - α) * realPartMat (B x : Mat2ℂ) * Pu x) *ᵥ v := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv]
      _ = (realPartMat (B x : Mat2ℂ) * Pu x) *ᵥ v := by rw [hinv]
      _ = realPartMat (B x : Mat2ℂ) *ᵥ v := by rw [← Matrix.mulVec_mulVec, hv]
  have hPs_orbit := orbit_proj_invariant hreal hPs_fwd hPs_bwd
  have hPu_orbit := orbit_proj_invariant hreal hPu_fwd hPu_bwd
  -- Transversality: Ps x ≠ Pu x for all x : ℝ
  have htrans : ∀ x : ℝ, Ps x ≠ Pu x := fun x heq ↦ by
    set v := projUnitVec (Ps x)
    obtain ⟨hv_sq, _, hv_Ps⟩ := projUnitVec_spec (hPs_proj x)
    have hv_Pu : Pu x *ᵥ v = v := by rw [← heq]; exact hv_Ps
    obtain ⟨n, hn⟩ := exists_nat_gt (Real.log (2 * Cs * Cu) / (γs + γu))
    set w := realPartMat (TransferCocycle.qpIterate α A (n : ℤ) x : Mat2ℂ) *ᵥ v
    have hw_norm : Real.sqrt (vecSq w) ≤ Cs * Real.exp (-γs * (n : ℝ)) := by
      have h1 := hPs_decay x n v hv_Ps
      rwa [hv_sq, Real.sqrt_one, mul_one] at h1
    have hw_Pu : Pu (x + (n : ℝ) * α) *ᵥ w = w := hPu_orbit (n : ℤ) x v hv_Pu
    have hinv_w : realPartMat (TransferCocycle.qpIterate (-α) B (n : ℤ)
        (x + (n : ℝ) * α) : Mat2ℂ) *ᵥ w = v := by
      rw [qpIterate_backward_eq A n (x + (n : ℝ) * α), TransferCocycle.qpIterate_neg_natCast,
        add_sub_cancel_right]
      change realPartMat (((TransferCocycle.qpIterate α A (n : ℤ) x)⁻¹ : SL2ℂ) : Mat2ℂ) *ᵥ
        (realPartMat (TransferCocycle.qpIterate α A (n : ℤ) x : Mat2ℂ) *ᵥ v) = v
      rw [Matrix.mulVec_mulVec, realPartMat_inv_mul_self (isReal_qpIterate hreal (n : ℤ) x),
        Matrix.one_mulVec]
    have h1_le : 1 ≤ Cu * Real.exp (-γu * (n : ℝ)) * (Cs * Real.exp (-γs * (n : ℝ))) := by
      have h2 := hPu_decay (x + (n : ℝ) * α) n w hw_Pu
      rw [hinv_w, hv_sq, Real.sqrt_one] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left hw_norm (by positivity))
    have hprod : Cu * Real.exp (-γu * (n : ℝ)) * (Cs * Real.exp (-γs * (n : ℝ))) =
        Cs * Cu * Real.exp (-((γs + γu) * (n : ℝ))) := by
      have hexp : Real.exp (-γu * (n : ℝ)) * Real.exp (-γs * (n : ℝ)) =
          Real.exp (-((γs + γu) * (n : ℝ))) := by rw [← Real.exp_add]; congr 1; ring
      linear_combination Cs * Cu * hexp
    rw [hprod] at h1_le
    have hlog : Real.log (2 * Cs * Cu) < (γs + γu) * (n : ℝ) := by
      linarith [(div_lt_iff₀ (add_pos hγs hγu)).mp hn]
    have hexp : 2 * Cs * Cu < Real.exp ((γs + γu) * (n : ℝ)) := by
      rw [← Real.exp_log (by positivity : 0 < 2 * Cs * Cu)]
      exact Real.exp_lt_exp.mpr hlog
    have hlt1 : Cs * Cu * Real.exp (-((γs + γu) * (n : ℝ))) < 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
      linarith [mul_pos hCs hCu]
    linarith
  -- Uniform lower bound δ > 0 on √(frobSq (Ps x - Pu x) / 2)
  have hfrob_cont : Continuous fun x : ℝ ↦ Real.sqrt (frobSq (Ps x - Pu x) / 2) := by
    have hent : ∀ i j : Fin 2, Continuous fun x ↦ (Ps x - Pu x) i j := fun i j ↦
      (continuous_apply j).comp ((continuous_apply i).comp (hPs_cont.sub hPu_cont))
    simp_rw [frobSq_def]; fun_prop
  obtain ⟨x₀, _, hx₀_min⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ hfrob_cont.continuousOn
  let δ : ℝ := Real.sqrt (frobSq (Ps x₀ - Pu x₀) / 2)
  have hδ_pos : 0 < δ := by
    refine Real.sqrt_pos.mpr (div_pos ?_ two_pos)
    exact lt_of_le_of_ne (frobSq_nonneg _) (fun h0 ↦
      htrans x₀ (sub_eq_zero.mp ((frobSq_eq_zero_iff _).mp h0.symm)))
  have hδ_le : ∀ x : ℝ, δ ≤ Real.sqrt (frobSq (Ps x - Pu x) / 2) := fun x ↦ by
    rw [periodic_fract_eq hPs_per x, periodic_fract_eq hPu_per x]
    exact hx₀_min ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  -- Initial vectors at x = 0
  let vS : Fin 2 → ℝ := projUnitVec (Ps 0)
  let vU : Fin 2 → ℝ := projUnitVec (Pu 0)
  obtain ⟨hvS_sq, _, hvS_fix⟩ := projUnitVec_spec (hPs_proj 0)
  obtain ⟨hvU_sq, _, hvU_fix⟩ := projUnitVec_spec (hPu_proj 0)
  refine ⟨vS, vU, Cs, Cu, γs, γu, δ, hCs, hCu, hγs, hγu, hδ_pos,
    by simpa [vecSq_def] using hvS_sq, by simpa [vecSq_def] using hvU_sq, fun m ↦ ?_⟩
  have hre_apply : ∀ (k : ℤ) (v : Fin 2 → ℝ) (i : Fin 2),
      (((TransferCocycle.qpIterate α A k 0 : Mat2ℂ) *ᵥ fun j ↦ (v j : ℂ)) i).re =
        (realPartMat (TransferCocycle.qpIterate α A k 0 : Mat2ℂ) *ᵥ v) i := fun k v i ↦ by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, isReal_qpIterate hreal k 0]
  dsimp only
  simp_rw [hre_apply]
  set wS := realPartMat (TransferCocycle.qpIterate α A m 0 : Mat2ℂ) *ᵥ vS
  set wU := realPartMat (TransferCocycle.qpIterate α A m 0 : Mat2ℂ) *ᵥ vU
  have hwS_Ps : Ps ((m : ℝ) * α) *ᵥ wS = wS := by
    have h1 := hPs_orbit m 0 vS hvS_fix; rwa [zero_add] at h1
  have hwU_Pu : Pu ((m : ℝ) * α) *ᵥ wU = wU := by
    have h1 := hPu_orbit m 0 vU hvU_fix; rwa [zero_add] at h1
  refine ⟨?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · -- Angle lower bound at site m
    set eS := projUnitVec (Ps ((m : ℝ) * α))
    set eU := projUnitVec (Pu ((m : ℝ) * α))
    obtain ⟨heS_sq, _, _⟩ := projUnitVec_spec (hPs_proj ((m : ℝ) * α))
    obtain ⟨heU_sq, _, _⟩ := projUnitVec_spec (hPu_proj ((m : ℝ) * α))
    let cS : ℝ := eS 0 * wS 0 + eS 1 * wS 1
    let cU : ℝ := eU 0 * wU 0 + eU 1 * wU 1
    have hwS_eq : wS = cS • eS := rankOneProj_span_eq (hPs_proj ((m : ℝ) * α)) hwS_Ps
    have hwU_eq : wU = cU • eU := rankOneProj_span_eq (hPu_proj ((m : ℝ) * α)) hwU_Pu
    have hnormS : Real.sqrt ((wS 0) ^ 2 + (wS 1) ^ 2) = |cS| := by
      rw [hwS_eq]
      have : (cS * eS 0) ^ 2 + (cS * eS 1) ^ 2 = cS ^ 2 := by
        rw [vecSq_def] at heS_sq; linear_combination cS ^ 2 * heS_sq
      simp only [Pi.smul_apply, smul_eq_mul, this, Real.sqrt_sq_eq_abs]
    have hnormU : Real.sqrt ((wU 0) ^ 2 + (wU 1) ^ 2) = |cU| := by
      rw [hwU_eq]
      have : (cU * eU 0) ^ 2 + (cU * eU 1) ^ 2 = cU ^ 2 := by
        rw [vecSq_def] at heU_sq; linear_combination cU ^ 2 * heU_sq
      simp only [Pi.smul_apply, smul_eq_mul, this, Real.sqrt_sq_eq_abs]
    have hdet_eq : |wS 0 * wU 1 - wS 1 * wU 0| = |cS| * |cU| * |det2 eS eU| := by
      rw [hwS_eq, hwU_eq, det2_def]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [show cS * eS 0 * (cU * eU 1) - cS * eS 1 * (cU * eU 0) =
        cS * cU * (eS 0 * eU 1 - eS 1 * eU 0) by ring, abs_mul, abs_mul]
    have hdet_frob : |det2 eS eU| =
        Real.sqrt (frobSq (Ps ((m : ℝ) * α) - Pu ((m : ℝ) * α)) / 2) := by
      have h2 := (frobSq_sub_rankOneProj (hPs_proj ((m : ℝ) * α)) (hPu_proj ((m : ℝ) * α))).2
      rw [h2, mul_div_cancel_left₀ _ two_ne_zero, Real.sqrt_sq_eq_abs]
    rw [hnormS, hnormU, hdet_eq, hdet_frob]
    have hδm := hδ_le ((m : ℝ) * α)
    calc δ * |cS| * |cU| = |cS| * |cU| * δ := by ring
      _ ≤ |cS| * |cU| * Real.sqrt (frobSq (Ps ((m : ℝ) * α) - Pu ((m : ℝ) * α)) / 2) :=
          mul_le_mul_of_nonneg_left hδm (mul_nonneg (abs_nonneg cS) (abs_nonneg cU))
  · -- Forward decay from site m to site m + k
    have hcoc : TransferCocycle.qpIterate α A (m + (k : ℤ)) 0 =
        TransferCocycle.qpIterate α A (k : ℤ) ((m : ℝ) * α) *
          TransferCocycle.qpIterate α A m 0 := by
      rw [add_comm, TransferCocycle.qpIterate_add, zero_add]
    rw [hcoc, Matrix.SpecialLinearGroup.coe_mul,
      realPartMat_mul (isReal_qpIterate hreal (k : ℤ) _) (isReal_qpIterate hreal m 0),
      ← Matrix.mulVec_mulVec]
    simpa only [vecSq_def] using hPs_decay ((m : ℝ) * α) k wS hwS_Ps
  · -- Backward decay from site m to site m - k
    have hcoc : TransferCocycle.qpIterate α A (m - (k : ℤ)) 0 =
        TransferCocycle.qpIterate (-α) B (k : ℤ) ((m : ℝ) * α) *
          TransferCocycle.qpIterate α A m 0 := by
      rw [qpIterate_backward_eq A k ((m : ℝ) * α), sub_eq_add_neg, add_comm,
        TransferCocycle.qpIterate_add, zero_add]
    rw [hcoc, Matrix.SpecialLinearGroup.coe_mul,
      realPartMat_mul (isReal_qpIterate hB_real (k : ℤ) _) (isReal_qpIterate hreal m 0),
      ← Matrix.mulVec_mulVec]
    simpa only [vecSq_def] using hPu_decay ((m : ℝ) * α) k wU hwU_Pu

end ExponentialDichotomy

end Dynamics
