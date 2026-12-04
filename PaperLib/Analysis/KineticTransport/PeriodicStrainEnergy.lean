/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.KineticTransport.PeriodicBox
public import PaperLib.Analysis.KineticTransport.PeriodicVlasovPoisson
public import PaperLib.Analysis.KineticTransport.VlasovMoments
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Symmetric Strain Matrix, Modulated Energy, and Macroscopic Discrepancy Bounds

In Lean with standard axioms, the symmetric velocity-gradient strain tensor, Brenier's periodic
modulated energy functional, macroscopic momentum-field discrepancy, and periodic $L^2$–$H^1$–$\dot
H^{-1}$ density interpolation on $[0, L]^d$:

1. **Symmetric strain tensor and norms**: `KineticTransport.strainMatrix`, symmetry, quadratic
   form identity `dotProduct (WithLp.ofLp w) (strainMatrix d u x *ᵥ WithLp.ofLp w)`,
   trace identity `(strainMatrix d u x).trace = spatialDiv d u x`, operator/spectral norm
   `KineticTransport.strainOpNorm` (equal to the spectral radius of `strainMatrix`), Frobenius norm
   `KineticTransport.strainFrobNorm`, and periodic box suprema `KineticTransport.strainOpSup` and
   `KineticTransport.strainFrobSup` (agreeing with global suprema on $\mathbb{R}^d$).
2. **Modulated energy and macroscopic discrepancy**:
   `KineticTransport.periodicKineticModulatedEnergy`,
   `KineticTransport.periodicElectricModulatedEnergy`, `KineticTransport.periodicModulatedEnergy`,
   `KineticTransport.periodicMacroDiscrepancySq`, nonnegativity, exact expansion relative to
   `KineticTransport.periodicTotalVlasovEnergy`, Cauchy–Schwarz inequality
   `KineticTransport.periodicMacroDiscrepancySq_le_two_mul_periodicModulatedEnergy`, and periodic
   $L^2$–$H^1$–$\dot H^{-1}$ density interpolation
   `KineticTransport.periodicBox_density_diff_L2_pow_four_le`.

## Main declarations

* `KineticTransport.strainMatrix`, `KineticTransport.strainOpNorm`,
  `KineticTransport.strainFrobNorm`, `KineticTransport.strainOpSup`,
  `KineticTransport.strainFrobSup`.
* `KineticTransport.periodicKineticModulatedEnergy`,
  `KineticTransport.periodicElectricModulatedEnergy`, `KineticTransport.periodicModulatedEnergy`,
  `KineticTransport.periodicMacroDiscrepancySq`,
  `KineticTransport.periodicModulatedEnergy_eq_totalVlasovEnergy_sub`,
  `KineticTransport.periodicMacroDiscrepancySq_le_two_mul_periodicModulatedEnergy`,
  `KineticTransport.periodicBox_density_diff_L2_pow_four_le`.
-/

@[expose] public section

noncomputable section

namespace KineticTransport

open Filter Function MeasureTheory Metric Module Set Topology
open PaperLib.Analysis.KineticTransport
open scoped ContDiff ENNReal InnerProductSpace Matrix RealInnerProductSpace

local notation "Ed(" d ")" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Symmetric Strain Matrix, Operator/Spectral Norm, and Frobenius Norm -/

section StrainMatrix

/-- Symmetric velocity-gradient strain tensor
$d(u)_{ij}(x) = \frac{1}{2}(\partial_{x_j} u_i(x) + \partial_{x_i} u_j(x))$. -/
def strainMatrix (d : ℕ) (u : Ed(d) → Ed(d)) (x : Ed(d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    (1 / 2 : ℝ) * (fderiv ℝ (fun y ↦ u y i) x (EuclideanSpace.single j 1) +
      fderiv ℝ (fun y ↦ u y j) x (EuclideanSpace.single i 1))

/-- Definitional unfolding of `strainMatrix`. -/
theorem strainMatrix_def (d : ℕ) (u : Ed(d) → Ed(d)) :
    strainMatrix d u = fun x ↦ Matrix.of fun i j ↦
      (1 / 2 : ℝ) * (fderiv ℝ (fun y ↦ u y i) x (EuclideanSpace.single j 1) +
        fderiv ℝ (fun y ↦ u y j) x (EuclideanSpace.single i 1)) := rfl

/-- Entrywise evaluation lemma for `strainMatrix`. -/
@[simp, grind =]
theorem strainMatrix_apply (d : ℕ) (u : Ed(d) → Ed(d)) (x : Ed(d)) (i j : Fin d) :
    strainMatrix d u x i j =
      (1 / 2 : ℝ) * (fderiv ℝ (fun y ↦ u y i) x (EuclideanSpace.single j 1) +
        fderiv ℝ (fun y ↦ u y j) x (EuclideanSpace.single i 1)) := rfl

/-- `strainMatrix d u x` is symmetric. -/
theorem isSymm_strainMatrix (d : ℕ) (u : Ed(d) → Ed(d)) (x : Ed(d)) :
    (strainMatrix d u x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, strainMatrix_apply]
  ring

/-- `strainMatrix d u x` is Hermitian (over `ℝ`). -/
theorem isHermitian_strainMatrix (d : ℕ) (u : Ed(d) → Ed(d)) (x : Ed(d)) :
    (strainMatrix d u x).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_strainMatrix d u x)

/-- Periodicity of `strainMatrix` for box-periodic `u`. -/
theorem IsBoxPeriodic.strainMatrix {d : ℕ} {L : ℝ} {u : Ed(d) → Ed(d)}
    (hu : IsBoxPeriodic d L u) : IsBoxPeriodic d L (strainMatrix d u) := by
  intro x k
  ext i j
  simp only [strainMatrix_apply]
  have hi := (hu.comp (fun v : Ed(d) ↦ v i)).fderiv_apply (EuclideanSpace.single j 1) x k
  have hj := (hu.comp (fun v : Ed(d) ↦ v j)).fderiv_apply (EuclideanSpace.single i 1) x k
  dsimp only at hi hj
  rw [hi, hj]

/-- Quadratic form identity: $w \cdot (d(u)(x) w) = \langle D u(x) w, w\rangle$. -/
theorem dotProduct_strainMatrix_mulVec {d : ℕ} {u : Ed(d) → Ed(d)} {x : Ed(d)}
    (hu : DifferentiableAt ℝ u x) (w : Ed(d)) :
    dotProduct (WithLp.ofLp w) (strainMatrix d u x *ᵥ WithLp.ofLp w) =
      ⟪fderiv ℝ u x w, w⟫ := by
  have hw_exp : w = ∑ j : Fin d, w j • EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hfd_w : ∀ i : Fin d, fderiv ℝ u x w i =
      ∑ j : Fin d, w j * fderiv ℝ (fun y ↦ u y i) x (EuclideanSpace.single j 1) := fun i ↦ by
    conv_lhs => rw [hw_exp]
    simp only [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, fderiv_coord_apply hu]
  have hinner : ⟪fderiv ℝ u x w, w⟫ =
      ∑ i : Fin d, ∑ j : Fin d,
        w i * w j * fderiv ℝ (fun y ↦ u y i) x (EuclideanSpace.single j 1) := by
    rw [PiLp.inner_apply]
    simp_rw [RCLike.inner_apply, conj_trivial, hfd_w, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hdot : dotProduct (WithLp.ofLp w) (strainMatrix d u x *ᵥ WithLp.ofLp w) =
      ∑ i : Fin d, ∑ j : Fin d,
        w i * w j * strainMatrix d u x i j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change w i * (strainMatrix d u x i j * w j) = w i * w j * strainMatrix d u x i j
    ring
  have hswap : ∑ i : Fin d, ∑ j : Fin d,
      w i * w j * fderiv ℝ (fun y ↦ u y j) x (EuclideanSpace.single i 1) =
      ∑ i : Fin d, ∑ j : Fin d,
        w i * w j * fderiv ℝ (fun y ↦ u y i) x (EuclideanSpace.single j 1) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hdot]
  simp_rw [strainMatrix_apply, show ∀ i j : Fin d,
      w i * w j * ((1 / 2 : ℝ) * (fderiv ℝ (fun y ↦ u y i) x (EuclideanSpace.single j 1) +
        fderiv ℝ (fun y ↦ u y j) x (EuclideanSpace.single i 1))) =
      (1 / 2 : ℝ) * (w i * w j * fderiv ℝ (fun y ↦ u y i) x (EuclideanSpace.single j 1)) +
        (1 / 2 : ℝ) * (w i * w j * fderiv ℝ (fun y ↦ u y j) x (EuclideanSpace.single i 1))
      from fun _ _ ↦ by ring,
    Finset.sum_add_distrib, ← Finset.mul_sum, hswap, hinner]
  ring

/-- Trace of `strainMatrix d u x` equals `spatialDiv d u x`. -/
theorem trace_strainMatrix_eq_spatialDiv (d : ℕ) (u : Ed(d) → Ed(d)) (x : Ed(d)) :
    (strainMatrix d u x).trace = spatialDiv d u x := by
  rw [Matrix.trace, spatialDiv_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, strainMatrix_apply]
  ring

/-- Operator norm (spectral radius) of the symmetric strain matrix `strainMatrix d u x`. -/
def strainOpNorm (d : ℕ) (u : Ed(d) → Ed(d)) (x : Ed(d)) : ℝ :=
  ‖(Matrix.toEuclideanLin (strainMatrix d u x)).toContinuousLinearMap‖

/-- Definitional unfolding of `strainOpNorm`. -/
theorem strainOpNorm_def (d : ℕ) (u : Ed(d) → Ed(d)) :
    strainOpNorm d u =
      fun x ↦ ‖(Matrix.toEuclideanLin (strainMatrix d u x)).toContinuousLinearMap‖ := rfl

/-- Pointwise evaluation lemma for `strainOpNorm`. -/
@[simp, grind =]
theorem strainOpNorm_apply (d : ℕ) (u : Ed(d) → Ed(d)) (x : Ed(d)) :
    strainOpNorm d u x =
      ‖(Matrix.toEuclideanLin (strainMatrix d u x)).toContinuousLinearMap‖ := rfl

/-- `strainOpNorm d u x` equals the `toReal` spectral radius of `strainMatrix d u x`. -/
theorem strainOpNorm_eq_spectralRadius (d : ℕ) (u : Ed(d) → Ed(d)) (x : Ed(d)) :
    ENNReal.ofReal (strainOpNorm d u x) =
      spectralRadius ℝ
        (Matrix.toEuclideanLin (strainMatrix d u x)).toContinuousLinearMap ∧
      strainOpNorm d u x = (spectralRadius ℝ
        (Matrix.toEuclideanLin (strainMatrix d u x)).toContinuousLinearMap).toReal := by
  have hsa : IsSelfAdjoint
      (Matrix.toEuclideanLin (strainMatrix d u x)).toContinuousLinearMap := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    change (Matrix.toEuclideanLin (strainMatrix d u x)).IsSymmetric
    rw [Matrix.isSymmetric_toEuclideanLin_iff]
    exact isHermitian_strainMatrix d u x
  have hsr := ContinuousLinearMap.spectralRadius_eq_nnNorm (𝕜 := ℝ)
    (T := (Matrix.toEuclideanLin (strainMatrix d u x)).toContinuousLinearMap) hsa
  have hcoe : ENNReal.ofReal (strainOpNorm d u x) =
      (‖(Matrix.toEuclideanLin (strainMatrix d u x)).toContinuousLinearMap‖₊ : ℝ≥0∞) := by
    rw [strainOpNorm_apply, ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]
    rfl
  refine ⟨hcoe.trans hsr.symm, ?_⟩
  rw [hsr, ENNReal.coe_toReal]
  rfl

/-- Spectral bound on the Rayleigh quotient of `strainMatrix d u x`. -/
theorem abs_dotProduct_strainMatrix_le_opNorm (d : ℕ) (u : Ed(d) → Ed(d)) (x w : Ed(d)) :
    |dotProduct (WithLp.ofLp w) (strainMatrix d u x *ᵥ WithLp.ofLp w)| ≤
      strainOpNorm d u x * ‖w‖ ^ 2 := by
  let T := (Matrix.toEuclideanLin (strainMatrix d u x)).toContinuousLinearMap
  have hinner : dotProduct (WithLp.ofLp w) (strainMatrix d u x *ᵥ WithLp.ofLp w) = ⟪w, T w⟫ := by
    simpa [T, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] using
      (Matrix.inner_toEuclideanCLM (strainMatrix d u x) w w).symm
  rw [hinner]
  calc |⟪w, T w⟫|
      ≤ ‖w‖ * ‖T w‖ := abs_real_inner_le_norm w (T w)
    _ ≤ ‖w‖ * (‖T‖ * ‖w‖) := mul_le_mul_of_nonneg_left (T.le_opNorm w) (norm_nonneg w)
    _ = strainOpNorm d u x * ‖w‖ ^ 2 := by rw [strainOpNorm_apply]; ring

/-- Frobenius (Hilbert–Schmidt) norm of the strain matrix `strainMatrix d u x`. -/
def strainFrobNorm (d : ℕ) (u : Ed(d) → Ed(d)) (x : Ed(d)) : ℝ :=
  Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (strainMatrix d u x i j) ^ 2)

/-- Definitional unfolding of `strainFrobNorm`. -/
theorem strainFrobNorm_def (d : ℕ) (u : Ed(d) → Ed(d)) :
    strainFrobNorm d u =
      fun x ↦ Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (strainMatrix d u x i j) ^ 2) := rfl

/-- Pointwise evaluation lemma for `strainFrobNorm`. -/
@[simp, grind =]
theorem strainFrobNorm_apply (d : ℕ) (u : Ed(d) → Ed(d)) (x : Ed(d)) :
    strainFrobNorm d u x =
      Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (strainMatrix d u x i j) ^ 2) := rfl

/-- Nonnegativity of `strainFrobNorm`. -/
theorem strainFrobNorm_nonneg (d : ℕ) (u : Ed(d) → Ed(d)) (x : Ed(d)) :
    0 ≤ strainFrobNorm d u x := Real.sqrt_nonneg _

/-- Nonnegativity of `strainOpNorm`. -/
theorem strainOpNorm_nonneg (d : ℕ) (u : Ed(d) → Ed(d)) (x : Ed(d)) :
    0 ≤ strainOpNorm d u x := norm_nonneg _

/-- Periodicity of `strainOpNorm` for box-periodic `u`. -/
theorem IsBoxPeriodic.strainOpNorm {d : ℕ} {L : ℝ} {u : Ed(d) → Ed(d)}
    (hu : IsBoxPeriodic d L u) : IsBoxPeriodic d L (strainOpNorm d u) := by
  intro x i
  simp only [strainOpNorm_apply, hu.strainMatrix x i]

/-- Periodicity of `strainFrobNorm` for box-periodic `u`. -/
theorem IsBoxPeriodic.strainFrobNorm {d : ℕ} {L : ℝ} {u : Ed(d) → Ed(d)}
    (hu : IsBoxPeriodic d L u) : IsBoxPeriodic d L (strainFrobNorm d u) := by
  intro x i
  simp only [strainFrobNorm_apply, hu.strainMatrix x i]

/-- Continuity of `strainMatrix` entries for `C^1` velocity fields. -/
theorem continuous_strainMatrix_entry {d : ℕ} {u : Ed(d) → Ed(d)} (hu : ContDiff ℝ 1 u)
    (i j : Fin d) : Continuous fun x ↦ strainMatrix d u x i j := by
  have hui : ContDiff ℝ 1 (fun y ↦ u y i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hu
  have huj : ContDiff ℝ 1 (fun y ↦ u y j) := (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hu
  have h1 : Continuous fun x ↦ fderiv ℝ (fun y ↦ u y i) x (EuclideanSpace.single j 1) :=
    (hui.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h2 : Continuous fun x ↦ fderiv ℝ (fun y ↦ u y j) x (EuclideanSpace.single i 1) :=
    (huj.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact continuous_const.mul (h1.add h2)

/-- Continuity of `strainFrobNorm` for `C^1` velocity fields. -/
theorem continuous_strainFrobNorm {d : ℕ} {u : Ed(d) → Ed(d)} (hu : ContDiff ℝ 1 u) :
    Continuous (strainFrobNorm d u) := by
  refine Real.continuous_sqrt.comp (continuous_finsetSum Finset.univ fun i _ ↦
    continuous_finsetSum Finset.univ fun j _ ↦
      (continuous_strainMatrix_entry hu i j).pow 2)

/-- Continuity of `strainOpNorm` for `C^1` velocity fields. -/
theorem continuous_strainOpNorm {d : ℕ} {u : Ed(d) → Ed(d)} (hu : ContDiff ℝ 1 u) :
    Continuous (strainOpNorm d u) := by
  have hmat : Continuous (strainMatrix d u) :=
    continuous_matrix fun i j ↦ continuous_strainMatrix_entry hu i j
  have hmap : Continuous fun x ↦
      (Matrix.toEuclideanLin (strainMatrix d u x)).toContinuousLinearMap :=
    ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin d) (n := Fin d)).trans
      LinearMap.toContinuousLinearMap).continuous_of_finiteDimensional.comp hmat
  exact continuous_norm.comp hmap

/-- Box supremum of the operator/spectral strain norm
$\sup_{x \in [0, L]^d} \|d(u)(x)\|_{\mathrm{op}}$. -/
def strainOpSup (d : ℕ) (L : ℝ) (u : Ed(d) → Ed(d)) : ℝ :=
  sSup (strainOpNorm d u '' periodicBox d L)

/-- Definitional unfolding of `strainOpSup`. -/
theorem strainOpSup_def (d : ℕ) (L : ℝ) :
    strainOpSup d L = fun u ↦ sSup (strainOpNorm d u '' periodicBox d L) := rfl

/-- Evaluation lemma for `strainOpSup`. -/
@[simp, grind =]
theorem strainOpSup_apply (d : ℕ) (L : ℝ) (u : Ed(d) → Ed(d)) :
    strainOpSup d L u = sSup (strainOpNorm d u '' periodicBox d L) := rfl

/-- Box supremum of the Frobenius strain norm
$\sup_{x \in [0, L]^d} \|d(u)(x)\|_{\mathrm{HS}}$. -/
def strainFrobSup (d : ℕ) (L : ℝ) (u : Ed(d) → Ed(d)) : ℝ :=
  sSup (strainFrobNorm d u '' periodicBox d L)

/-- Definitional unfolding of `strainFrobSup`. -/
theorem strainFrobSup_def (d : ℕ) (L : ℝ) :
    strainFrobSup d L = fun u ↦ sSup (strainFrobNorm d u '' periodicBox d L) := rfl

/-- Evaluation lemma for `strainFrobSup`. -/
@[simp, grind =]
theorem strainFrobSup_apply (d : ℕ) (L : ℝ) (u : Ed(d) → Ed(d)) :
    strainFrobSup d L u = sSup (strainFrobNorm d u '' periodicBox d L) := rfl

private lemma periodic_eq_mod_box {d : ℕ} {L : ℝ} (hL : 0 < L) {g : Ed(d) → ℝ}
    (hg : IsBoxPeriodic d L g) (x : Ed(d)) :
    ∃ y ∈ periodicBox d L, g x = g y := by
  have hshift : ∀ (i : Fin d) (z : Ed(d)) (k : ℤ),
      g (z + (k : ℝ) • (L • EuclideanSpace.single i (1 : ℝ))) = g z := by
    intro i z k
    have hp : Function.Periodic (fun t : ℝ ↦ g (z + t • EuclideanSpace.single i 1)) L := fun t ↦ by
      have heq : z + (t + L) • EuclideanSpace.single i (1 : ℝ) =
          (z + t • EuclideanSpace.single i 1) + L • EuclideanSpace.single i 1 := by
        rw [add_smul, add_assoc]
      change g (z + (t + L) • EuclideanSpace.single i 1) =
        g (z + t • EuclideanSpace.single i 1)
      rw [heq, hg]
    have hkz := hp.zsmul k 0
    have harg1 : (0 + k • L) • EuclideanSpace.single i (1 : ℝ) =
        (k : ℝ) • (L • EuclideanSpace.single i (1 : ℝ)) := by
      rw [zero_add, zsmul_eq_mul, mul_smul]
    have harg0 : z + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ) = z := by
      rw [zero_smul, add_zero]
    rw [harg1, harg0] at hkz
    exact hkz
  let k : Fin d → ℤ := fun i ↦ ⌊x i / L⌋
  let y : Ed(d) := (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦ x i - (k i : ℝ) * L
  have hy_mem : y ∈ periodicBox d L := fun i ↦ by
    change x i - (k i : ℝ) * L ∈ Icc 0 L
    have h1 := Int.floor_le (x i / L)
    have h2 := Int.lt_floor_add_one (x i / L)
    rw [le_div_iff₀ hL] at h1
    rw [div_lt_iff₀ hL] at h2
    exact ⟨by linarith, by linarith⟩
  have hstep : ∀ (m : ℕ), m ≤ d →
      g (x - ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < m),
        ((k j : ℝ) * L) • EuclideanSpace.single j (1 : ℝ)) = g x := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
        have hm' : m ≤ d := Nat.le_of_succ_le hm
        have hm_lt : m < d := Nat.lt_of_succ_le hm
        let jm : Fin d := ⟨m, hm_lt⟩
        have hsplit : Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < m + 1) =
            insert jm (Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < m)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, jm]
          omega
        have hj_not : jm ∉ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < m) := by
          simp [jm]
        let z := x - ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < m + 1),
          ((k j : ℝ) * L) • EuclideanSpace.single j (1 : ℝ)
        have hz_eq : x - ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < m),
            ((k j : ℝ) * L) • EuclideanSpace.single j (1 : ℝ) =
            z + (k jm : ℝ) • (L • EuclideanSpace.single jm (1 : ℝ)) := by
          dsimp only [z]
          rw [hsplit, Finset.sum_insert hj_not, smul_smul, sub_add_eq_sub_sub]
          abel
        change g z = g x
        rw [← ih hm', hz_eq, hshift]
  have hy_eq : y = x - ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < d),
      ((k j : ℝ) * L) • EuclideanSpace.single j (1 : ℝ) := by
    ext i
    simp only [y, PiLp.sub_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < d),
        (k j : ℝ) * L * EuclideanSpace.single j (1 : ℝ) i = (k i : ℝ) * L := by
      have hall : Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < d) = Finset.univ := by
        ext j; simp
      rw [hall, Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        have hs : EuclideanSpace.single j (1 : ℝ) i = 0 := by
          simp [hji.symm]
        rw [hs, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    rw [hsum]
    rfl
  exact ⟨y, hy_mem, (hy_eq ▸ hstep d le_rfl).symm⟩

private lemma sSup_image_periodicBox_eq_univ {d : ℕ} {L : ℝ} (hL : 0 < L) {g : Ed(d) → ℝ}
    (hg_per : IsBoxPeriodic d L g) (hg_cont : Continuous g) :
    sSup (g '' periodicBox d L) = sSup (g '' univ) := by
  have hK : IsCompact (periodicBox d L) := isCompact_periodicBox d L
  have hne_box : (g '' periodicBox d L).Nonempty := ⟨g 0, 0, zero_mem_periodicBox hL.le, rfl⟩
  have hne_univ : (g '' univ).Nonempty := ⟨g 0, 0, mem_univ _, rfl⟩
  have hbdd_box : BddAbove (g '' periodicBox d L) := (hK.image hg_cont).bddAbove
  have hbdd_univ : BddAbove (g '' univ) := by
    obtain ⟨M, hM⟩ := hbdd_box
    refine ⟨M, fun r hr ↦ ?_⟩
    obtain ⟨x, _, rfl⟩ := hr
    obtain ⟨y, hy, heq⟩ := periodic_eq_mod_box hL hg_per x
    exact heq ▸ hM ⟨y, hy, rfl⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le hne_box fun r hr ↦ ?_
    obtain ⟨x, _, rfl⟩ := hr
    exact le_csSup hbdd_univ ⟨x, mem_univ _, rfl⟩
  · refine csSup_le hne_univ fun r hr ↦ ?_
    obtain ⟨x, _, rfl⟩ := hr
    obtain ⟨y, hy, heq⟩ := periodic_eq_mod_box hL hg_per x
    exact heq ▸ le_csSup hbdd_box ⟨y, hy, rfl⟩

/-- For box-periodic $C^1$ `u`, `strainOpSup` equals the global supremum over all of
$\mathbb{R}^d$. -/
theorem strainOpSup_eq_univ {d : ℕ} {L : ℝ} (hL : 0 < L) {u : Ed(d) → Ed(d)}
    (hu_per : IsBoxPeriodic d L u) (hu_cd : ContDiff ℝ 1 u) :
    strainOpSup d L u = sSup (strainOpNorm d u '' univ) :=
  sSup_image_periodicBox_eq_univ hL hu_per.strainOpNorm (continuous_strainOpNorm hu_cd)

/-- For box-periodic $C^1$ `u`, `strainFrobSup` equals the global supremum over all of
$\mathbb{R}^d$. -/
theorem strainFrobSup_eq_univ {d : ℕ} {L : ℝ} (hL : 0 < L) {u : Ed(d) → Ed(d)}
    (hu_per : IsBoxPeriodic d L u) (hu_cd : ContDiff ℝ 1 u) :
    strainFrobSup d L u = sSup (strainFrobNorm d u '' univ) :=
  sSup_image_periodicBox_eq_univ hL hu_per.strainFrobNorm (continuous_strainFrobNorm hu_cd)

/-- Pointwise bound on `strainOpNorm` by `strainOpSup` when `u` is box-periodic and $C^1$. -/
theorem strainOpNorm_le_strainOpSup {d : ℕ} {L : ℝ} (hL : 0 < L) {u : Ed(d) → Ed(d)}
    (hu_per : IsBoxPeriodic d L u) (hu_cd : ContDiff ℝ 1 u) (x : Ed(d)) :
    strainOpNorm d u x ≤ strainOpSup d L u := by
  obtain ⟨y, hy, heq⟩ := periodic_eq_mod_box hL hu_per.strainOpNorm x
  rw [heq, strainOpSup_apply]
  exact le_csSup ((isCompact_periodicBox d L).image (continuous_strainOpNorm hu_cd)).bddAbove
    ⟨y, hy, rfl⟩

/-- Pointwise bound on `strainFrobNorm` by `strainFrobSup` when `u` is box-periodic and $C^1$. -/
theorem strainFrobNorm_le_strainFrobSup {d : ℕ} {L : ℝ} (hL : 0 < L) {u : Ed(d) → Ed(d)}
    (hu_per : IsBoxPeriodic d L u) (hu_cd : ContDiff ℝ 1 u) (x : Ed(d)) :
    strainFrobNorm d u x ≤ strainFrobSup d L u := by
  obtain ⟨y, hy, heq⟩ := periodic_eq_mod_box hL hu_per.strainFrobNorm x
  rw [heq, strainFrobSup_apply]
  exact le_csSup ((isCompact_periodicBox d L).image (continuous_strainFrobNorm hu_cd)).bddAbove
    ⟨y, hy, rfl⟩

end StrainMatrix

/-! ### 2. Modulated Energy, Macroscopic Discrepancy, and Interpolation Bounds -/

section ModulatedEnergyDefs

/-- Kinetic part of Brenier's modulated energy:
$\frac{1}{2} \int_{[0, L]^d} \int_{\mathbb{R}^d} \|v - u_e(t, x)\|^2 f(t, x, v)\, dv\, dx$. -/
def periodicKineticModulatedEnergy (d : ℕ) (L : ℝ) (f : ℝ → Ed(d) → Ed(d) → ℝ)
    (u_e : ℝ → Ed(d) → Ed(d)) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in periodicBox d L, ∫ v : Ed(d), ‖v - u_e t x‖ ^ 2 * f t x v

/-- Definitional unfolding of `periodicKineticModulatedEnergy`. -/
theorem periodicKineticModulatedEnergy_def (d : ℕ) (L : ℝ) (f : ℝ → Ed(d) → Ed(d) → ℝ)
    (u_e : ℝ → Ed(d) → Ed(d)) :
    periodicKineticModulatedEnergy d L f u_e = fun t ↦
      (1 / 2 : ℝ) * ∫ x in periodicBox d L, ∫ v : Ed(d), ‖v - u_e t x‖ ^ 2 * f t x v := rfl

/-- Evaluation lemma for `periodicKineticModulatedEnergy`. -/
@[simp, grind =]
theorem periodicKineticModulatedEnergy_apply (d : ℕ) (L : ℝ) (f : ℝ → Ed(d) → Ed(d) → ℝ)
    (u_e : ℝ → Ed(d) → Ed(d)) (t : ℝ) :
    periodicKineticModulatedEnergy d L f u_e t =
      (1 / 2 : ℝ) * ∫ x in periodicBox d L, ∫ v : Ed(d), ‖v - u_e t x‖ ^ 2 * f t x v := rfl

/-- Electrostatic part of Brenier's modulated energy:
$\frac{1}{2} \int_{[0, L]^d} \|(-\nabla \varphi(t, x)) - (-\nabla \psi_e(t, x))\|^2\, dx$. -/
def periodicElectricModulatedEnergy (d : ℕ) (L : ℝ) (φ ψ_e : ℝ → Ed(d) → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in periodicBox d L,
    ‖(-spatialGrad d (φ t) x) - (-spatialGrad d (ψ_e t) x)‖ ^ 2

/-- Definitional unfolding of `periodicElectricModulatedEnergy`. -/
theorem periodicElectricModulatedEnergy_def (d : ℕ) (L : ℝ) (φ ψ_e : ℝ → Ed(d) → ℝ) :
    periodicElectricModulatedEnergy d L φ ψ_e = fun t ↦
      (1 / 2 : ℝ) * ∫ x in periodicBox d L,
        ‖(-spatialGrad d (φ t) x) - (-spatialGrad d (ψ_e t) x)‖ ^ 2 := rfl

/-- Evaluation lemma for `periodicElectricModulatedEnergy`. -/
@[simp, grind =]
theorem periodicElectricModulatedEnergy_apply (d : ℕ) (L : ℝ) (φ ψ_e : ℝ → Ed(d) → ℝ)
    (t : ℝ) :
    periodicElectricModulatedEnergy d L φ ψ_e t =
      (1 / 2 : ℝ) * ∫ x in periodicBox d L,
        ‖(-spatialGrad d (φ t) x) - (-spatialGrad d (ψ_e t) x)‖ ^ 2 := rfl

/-- Total periodic modulated energy $\mathcal{H}(t) = \mathcal{H}_{\mathrm{kin}}(t) +
\mathcal{H}_{\mathrm{el}}(t)$. -/
def periodicModulatedEnergy (d : ℕ) (L : ℝ) (f : ℝ → Ed(d) → Ed(d) → ℝ)
    (φ : ℝ → Ed(d) → ℝ) (u_e : ℝ → Ed(d) → Ed(d)) (ψ_e : ℝ → Ed(d) → ℝ) (t : ℝ) : ℝ :=
  periodicKineticModulatedEnergy d L f u_e t + periodicElectricModulatedEnergy d L φ ψ_e t

/-- Definitional unfolding of `periodicModulatedEnergy`. -/
theorem periodicModulatedEnergy_def (d : ℕ) (L : ℝ) (f : ℝ → Ed(d) → Ed(d) → ℝ)
    (φ : ℝ → Ed(d) → ℝ) (u_e : ℝ → Ed(d) → Ed(d)) (ψ_e : ℝ → Ed(d) → ℝ) :
    periodicModulatedEnergy d L f φ u_e ψ_e = fun t ↦
      periodicKineticModulatedEnergy d L f u_e t + periodicElectricModulatedEnergy d L φ ψ_e t :=
  rfl

/-- Evaluation lemma for `periodicModulatedEnergy`. -/
@[simp, grind =]
theorem periodicModulatedEnergy_apply (d : ℕ) (L : ℝ) (f : ℝ → Ed(d) → Ed(d) → ℝ)
    (φ : ℝ → Ed(d) → ℝ) (u_e : ℝ → Ed(d) → Ed(d)) (ψ_e : ℝ → Ed(d) → ℝ) (t : ℝ) :
    periodicModulatedEnergy d L f φ u_e ψ_e t =
      periodicKineticModulatedEnergy d L f u_e t + periodicElectricModulatedEnergy d L φ ψ_e t :=
  rfl

/-- Macroscopic squared momentum-field discrepancy
$\int_{[0, L]^d} \rho \|u - u_e\|^2\, dx + \int_{[0, L]^d} \|E - E_e\|^2\, dx$. -/
def periodicMacroDiscrepancySq (d : ℕ) (L : ℝ) (f : ℝ → Ed(d) → Ed(d) → ℝ)
    (φ : ℝ → Ed(d) → ℝ) (u_e : ℝ → Ed(d) → Ed(d)) (ψ_e : ℝ → Ed(d) → ℝ) (t : ℝ) : ℝ :=
  (∫ x in periodicBox d L, vlasovMacroscopicDensity d f t x *
      ‖vlasovBulkVelocity d f t x - u_e t x‖ ^ 2) +
    ∫ x in periodicBox d L, ‖(-spatialGrad d (φ t) x) - (-spatialGrad d (ψ_e t) x)‖ ^ 2

/-- Definitional unfolding of `periodicMacroDiscrepancySq`. -/
theorem periodicMacroDiscrepancySq_def (d : ℕ) (L : ℝ) (f : ℝ → Ed(d) → Ed(d) → ℝ)
    (φ : ℝ → Ed(d) → ℝ) (u_e : ℝ → Ed(d) → Ed(d)) (ψ_e : ℝ → Ed(d) → ℝ) :
    periodicMacroDiscrepancySq d L f φ u_e ψ_e = fun t ↦
      (∫ x in periodicBox d L, vlasovMacroscopicDensity d f t x *
          ‖vlasovBulkVelocity d f t x - u_e t x‖ ^ 2) +
        ∫ x in periodicBox d L, ‖(-spatialGrad d (φ t) x) - (-spatialGrad d (ψ_e t) x)‖ ^ 2 :=
  rfl

/-- Evaluation lemma for `periodicMacroDiscrepancySq`. -/
@[simp, grind =]
theorem periodicMacroDiscrepancySq_apply (d : ℕ) (L : ℝ) (f : ℝ → Ed(d) → Ed(d) → ℝ)
    (φ : ℝ → Ed(d) → ℝ) (u_e : ℝ → Ed(d) → Ed(d)) (ψ_e : ℝ → Ed(d) → ℝ) (t : ℝ) :
    periodicMacroDiscrepancySq d L f φ u_e ψ_e t =
      (∫ x in periodicBox d L, vlasovMacroscopicDensity d f t x *
          ‖vlasovBulkVelocity d f t x - u_e t x‖ ^ 2) +
        ∫ x in periodicBox d L, ‖(-spatialGrad d (φ t) x) - (-spatialGrad d (ψ_e t) x)‖ ^ 2 :=
  rfl

/-- Nonnegativity of `periodicKineticModulatedEnergy` whenever $f \ge 0$. -/
theorem periodicKineticModulatedEnergy_nonneg {d : ℕ} {L : ℝ} {f : ℝ → Ed(d) → Ed(d) → ℝ}
    {u_e : ℝ → Ed(d) → Ed(d)} {t : ℝ} (hf_nn : ∀ x v, 0 ≤ f t x v) :
    0 ≤ periodicKineticModulatedEnergy d L f u_e t := by
  rw [periodicKineticModulatedEnergy_apply]
  refine mul_nonneg (by positivity) (integral_nonneg fun x ↦ integral_nonneg fun v ↦ ?_)
  exact mul_nonneg (sq_nonneg _) (hf_nn x v)

/-- Nonnegativity of `periodicElectricModulatedEnergy`. -/
theorem periodicElectricModulatedEnergy_nonneg (d : ℕ) (L : ℝ) (φ ψ_e : ℝ → Ed(d) → ℝ)
    (t : ℝ) : 0 ≤ periodicElectricModulatedEnergy d L φ ψ_e t := by
  rw [periodicElectricModulatedEnergy_apply]
  exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Nonnegativity of `periodicModulatedEnergy` whenever $f \ge 0$. -/
theorem periodicModulatedEnergy_nonneg {d : ℕ} {L : ℝ} {f : ℝ → Ed(d) → Ed(d) → ℝ}
    {φ : ℝ → Ed(d) → ℝ} {u_e : ℝ → Ed(d) → Ed(d)} {ψ_e : ℝ → Ed(d) → ℝ} {t : ℝ}
    (hf_nn : ∀ x v, 0 ≤ f t x v) :
    0 ≤ periodicModulatedEnergy d L f φ u_e ψ_e t :=
  add_nonneg (periodicKineticModulatedEnergy_nonneg hf_nn)
    (periodicElectricModulatedEnergy_nonneg d L φ ψ_e t)

/-- Algebraic expansion of `periodicKineticModulatedEnergy` in terms of kinetic energy, momentum
density, and macroscopic density. -/
theorem periodicKineticModulatedEnergy_eq_expansion {d : ℕ} {L : ℝ}
    {f : ℝ → Ed(d) → Ed(d) → ℝ} {u_e : ℝ → Ed(d) → Ed(d)} {t : ℝ}
    (hkin_int : IntegrableOn (vlasovKineticEnergyDensity d f t) (periodicBox d L))
    (hJ_int : IntegrableOn (fun x ↦ ⟪vlasovMomentumDensity d f t x, u_e t x⟫) (periodicBox d L))
    (hρ_int : IntegrableOn
      (fun x ↦ (1 / 2 : ℝ) * ‖u_e t x‖ ^ 2 * vlasovMacroscopicDensity d f t x) (periodicBox d L))
    (hf0 : ∀ x, Integrable (f t x))
    (hf1 : ∀ x, Integrable (fun v ↦ f t x v • v))
    (hf2 : ∀ x, Integrable (fun v ↦ ‖v‖ ^ 2 * f t x v)) :
    periodicKineticModulatedEnergy d L f u_e t =
      (∫ x in periodicBox d L, vlasovKineticEnergyDensity d f t x) -
        (∫ x in periodicBox d L, ⟪vlasovMomentumDensity d f t x, u_e t x⟫) +
        (1 / 2 : ℝ) * ∫ x in periodicBox d L,
          ‖u_e t x‖ ^ 2 * vlasovMacroscopicDensity d f t x := by
  have hpt : ∀ x : Ed(d), (1 / 2 : ℝ) * ∫ v : Ed(d), ‖v - u_e t x‖ ^ 2 * f t x v =
      vlasovKineticEnergyDensity d f t x - ⟪vlasovMomentumDensity d f t x, u_e t x⟫ +
        (1 / 2 : ℝ) * ‖u_e t x‖ ^ 2 * vlasovMacroscopicDensity d f t x := fun x ↦ by
    have hexp : (fun v : Ed(d) ↦ ‖v - u_e t x‖ ^ 2 * f t x v) =
        fun v ↦ ‖v‖ ^ 2 * f t x v - 2 * ⟪f t x v • v, u_e t x⟫ +
          ‖u_e t x‖ ^ 2 * f t x v := funext fun v ↦ by
      simp [norm_sub_sq_real, inner_smul_left]; ring
    have hin_int : Integrable (fun v : Ed(d) ↦ 2 * ⟪f t x v • v, u_e t x⟫) := by
      have h1 : Integrable (fun v : Ed(d) ↦ ⟪u_e t x, f t x v • v⟫) :=
        (innerSL ℝ (u_e t x)).integrable_comp (hf1 x)
      simpa [real_inner_comm] using h1.const_mul 2
    have hsub := integral_sub (hf2 x) hin_int
    have hadd_sub := integral_add (f := fun v ↦ ‖v‖ ^ 2 * f t x v - 2 * ⟪f t x v • v, u_e t x⟫)
      (g := fun v ↦ ‖u_e t x‖ ^ 2 * f t x v) ((hf2 x).sub hin_int)
      ((hf0 x).const_mul (‖u_e t x‖ ^ 2))
    have hcomm := (innerSL ℝ (u_e t x)).integral_comp_comm (hf1 x)
    simp only [innerSL_apply_apply] at hcomm
    have hJ_in : ∫ v : Ed(d), ⟪f t x v • v, u_e t x⟫ =
        ⟪vlasovMomentumDensity d f t x, u_e t x⟫ := by
      calc ∫ v : Ed(d), ⟪f t x v • v, u_e t x⟫
          = ∫ v : Ed(d), ⟪u_e t x, f t x v • v⟫ :=
            integral_congr_ae (Eventually.of_forall fun v ↦ real_inner_comm _ _)
        _ = ⟪u_e t x, ∫ v : Ed(d), f t x v • v⟫ := hcomm
        _ = ⟪vlasovMomentumDensity d f t x, u_e t x⟫ := by
            rw [real_inner_comm, vlasovMomentumDensity_apply]
    rw [hexp]
    have hsplit_int : ∫ v : Ed(d), (‖v‖ ^ 2 * f t x v - 2 * ⟪f t x v • v, u_e t x⟫ +
          ‖u_e t x‖ ^ 2 * f t x v) =
        (∫ v : Ed(d), ‖v‖ ^ 2 * f t x v) - (∫ v : Ed(d), 2 * ⟪f t x v • v, u_e t x⟫) +
          ∫ v : Ed(d), ‖u_e t x‖ ^ 2 * f t x v :=
      hadd_sub.trans (congrArg (· + ∫ v : Ed(d), ‖u_e t x‖ ^ 2 * f t x v) hsub)
    rw [hsplit_int, integral_const_mul, integral_const_mul, hJ_in,
      vlasovKineticEnergyDensity_apply, vlasovMacroscopicDensity_apply]
    ring
  rw [periodicKineticModulatedEnergy_apply, ← integral_const_mul]
  have hcon : ∫ x in periodicBox d L, (1 / 2 : ℝ) * ∫ v : Ed(d), ‖v - u_e t x‖ ^ 2 * f t x v =
      ∫ x in periodicBox d L, (vlasovKineticEnergyDensity d f t x -
        ⟪vlasovMomentumDensity d f t x, u_e t x⟫ +
        (1 / 2 : ℝ) * ‖u_e t x‖ ^ 2 * vlasovMacroscopicDensity d f t x) :=
    setIntegral_congr_fun (measurableSet_periodicBox d L) fun x _ ↦ hpt x
  have hadd_b := integral_add (hkin_int.sub hJ_int) hρ_int
  have hsub_b := integral_sub hkin_int hJ_int
  simp only [Pi.sub_apply] at hadd_b
  have hsplit_box : ∫ x in periodicBox d L, (vlasovKineticEnergyDensity d f t x -
        ⟪vlasovMomentumDensity d f t x, u_e t x⟫ +
        (1 / 2 : ℝ) * ‖u_e t x‖ ^ 2 * vlasovMacroscopicDensity d f t x) =
      (∫ x in periodicBox d L, vlasovKineticEnergyDensity d f t x) -
        (∫ x in periodicBox d L, ⟪vlasovMomentumDensity d f t x, u_e t x⟫) +
        ∫ x in periodicBox d L, (1 / 2 : ℝ) * ‖u_e t x‖ ^ 2 * vlasovMacroscopicDensity d f t x := by
    calc ∫ x in periodicBox d L, (vlasovKineticEnergyDensity d f t x -
            ⟪vlasovMomentumDensity d f t x, u_e t x⟫ +
            (1 / 2 : ℝ) * ‖u_e t x‖ ^ 2 * vlasovMacroscopicDensity d f t x)
        = (∫ x in periodicBox d L, vlasovKineticEnergyDensity d f t x -
            ⟪vlasovMomentumDensity d f t x, u_e t x⟫) +
            ∫ x in periodicBox d L,
              (1 / 2 : ℝ) * ‖u_e t x‖ ^ 2 * vlasovMacroscopicDensity d f t x := hadd_b
      _ = ((∫ x in periodicBox d L, vlasovKineticEnergyDensity d f t x) -
            ∫ x in periodicBox d L, ⟪vlasovMomentumDensity d f t x, u_e t x⟫) +
            ∫ x in periodicBox d L,
              (1 / 2 : ℝ) * ‖u_e t x‖ ^ 2 * vlasovMacroscopicDensity d f t x := by rw [hsub_b]
  rw [hcon, hsplit_box]
  simp_rw [mul_assoc]
  rw [integral_const_mul]

/-- Algebraic expansion of `periodicModulatedEnergy` relative to `periodicTotalVlasovEnergy`. -/
theorem periodicModulatedEnergy_eq_totalVlasovEnergy_sub {d : ℕ} {L : ℝ}
    {f : ℝ → Ed(d) → Ed(d) → ℝ} {φ : ℝ → Ed(d) → ℝ}
    {u_e : ℝ → Ed(d) → Ed(d)} {ψ_e : ℝ → Ed(d) → ℝ} {t : ℝ}
    (hkin_int : IntegrableOn (vlasovKineticEnergyDensity d f t) (periodicBox d L))
    (hJ_int : IntegrableOn (fun x ↦ ⟪vlasovMomentumDensity d f t x, u_e t x⟫) (periodicBox d L))
    (hρ_int : IntegrableOn
      (fun x ↦ (1 / 2 : ℝ) * ‖u_e t x‖ ^ 2 * vlasovMacroscopicDensity d f t x) (periodicBox d L))
    (hφ_int : IntegrableOn (fun x ↦ ‖spatialGrad d (φ t) x‖ ^ 2) (periodicBox d L))
    (hψ_int : IntegrableOn (fun x ↦ ‖spatialGrad d (ψ_e t) x‖ ^ 2) (periodicBox d L))
    (hφψ_int : IntegrableOn (fun x ↦ ⟪spatialGrad d (φ t) x, spatialGrad d (ψ_e t) x⟫)
      (periodicBox d L))
    (hf0 : ∀ x, Integrable (f t x))
    (hf1 : ∀ x, Integrable (fun v ↦ f t x v • v))
    (hf2 : ∀ x, Integrable (fun v ↦ ‖v‖ ^ 2 * f t x v)) :
    periodicModulatedEnergy d L f φ u_e ψ_e t =
      periodicTotalVlasovEnergy d L f φ t -
        (∫ x in periodicBox d L, ⟪vlasovMomentumDensity d f t x, u_e t x⟫) +
        (1 / 2 : ℝ) * (∫ x in periodicBox d L, ‖u_e t x‖ ^ 2 * vlasovMacroscopicDensity d f t x) -
        (∫ x in periodicBox d L, ⟪spatialGrad d (φ t) x, spatialGrad d (ψ_e t) x⟫) +
        (1 / 2 : ℝ) * ∫ x in periodicBox d L, ‖spatialGrad d (ψ_e t) x‖ ^ 2 := by
  have hel : periodicElectricModulatedEnergy d L φ ψ_e t =
      (1 / 2 : ℝ) * (∫ x in periodicBox d L, ‖spatialGrad d (φ t) x‖ ^ 2) -
        (∫ x in periodicBox d L, ⟪spatialGrad d (φ t) x, spatialGrad d (ψ_e t) x⟫) +
        (1 / 2 : ℝ) * ∫ x in periodicBox d L, ‖spatialGrad d (ψ_e t) x‖ ^ 2 := by
    have hsq : (fun x ↦ ‖(-spatialGrad d (φ t) x) - (-spatialGrad d (ψ_e t) x)‖ ^ 2) =
        fun x ↦ ‖spatialGrad d (φ t) x‖ ^ 2 -
          2 * ⟪spatialGrad d (φ t) x, spatialGrad d (ψ_e t) x⟫ +
          ‖spatialGrad d (ψ_e t) x‖ ^ 2 := funext fun x ↦ by
      rw [show (-spatialGrad d (φ t) x) - (-spatialGrad d (ψ_e t) x) =
          spatialGrad d (ψ_e t) x - spatialGrad d (φ t) x by abel,
        norm_sub_sq_real, real_inner_comm]
      ring
    rw [periodicElectricModulatedEnergy_apply]
    have hcon : ∫ x in periodicBox d L,
          ‖(-spatialGrad d (φ t) x) - (-spatialGrad d (ψ_e t) x)‖ ^ 2 =
        (∫ x in periodicBox d L, ‖spatialGrad d (φ t) x‖ ^ 2) -
          2 * (∫ x in periodicBox d L, ⟪spatialGrad d (φ t) x, spatialGrad d (ψ_e t) x⟫) +
          ∫ x in periodicBox d L, ‖spatialGrad d (ψ_e t) x‖ ^ 2 := by
      have h1 : IntegrableOn (fun x ↦ ‖spatialGrad d (φ t) x‖ ^ 2 -
          2 * ⟪spatialGrad d (φ t) x, spatialGrad d (ψ_e t) x⟫) (periodicBox d L) :=
        hφ_int.sub (hφψ_int.const_mul 2)
      have ha := integral_add h1 hψ_int
      have hs := integral_sub hφ_int (hφψ_int.const_mul 2)
      rw [hsq]
      calc ∫ x in periodicBox d L, (‖spatialGrad d (φ t) x‖ ^ 2 -
              2 * ⟪spatialGrad d (φ t) x, spatialGrad d (ψ_e t) x⟫ +
              ‖spatialGrad d (ψ_e t) x‖ ^ 2)
          = (∫ x in periodicBox d L, ‖spatialGrad d (φ t) x‖ ^ 2 -
              2 * ⟪spatialGrad d (φ t) x, spatialGrad d (ψ_e t) x⟫) +
              ∫ x in periodicBox d L, ‖spatialGrad d (ψ_e t) x‖ ^ 2 := ha
        _ = (∫ x in periodicBox d L, ‖spatialGrad d (φ t) x‖ ^ 2) -
              2 * (∫ x in periodicBox d L, ⟪spatialGrad d (φ t) x, spatialGrad d (ψ_e t) x⟫) +
              ∫ x in periodicBox d L, ‖spatialGrad d (ψ_e t) x‖ ^ 2 := by
            rw [hs, integral_const_mul]
    rw [hcon]
    ring
  rw [periodicModulatedEnergy_apply,
    periodicKineticModulatedEnergy_eq_expansion hkin_int hJ_int hρ_int hf0 hf1 hf2,
    hel, periodicTotalVlasovEnergy_apply]
  ring

/-- Pointwise Jensen/Cauchy–Schwarz inequality $\rho \|u - u_e\|^2 \le \int \|v - u_e\|^2 f\, dv$,
handling both $\rho > 0$ and $\rho = 0$. -/
theorem vlasovMacroscopicDensity_mul_norm_sub_sq_le {d : ℕ} {f : ℝ → Ed(d) → Ed(d) → ℝ}
    {t : ℝ} {x : Ed(d)} (w : Ed(d)) (hf_nn : ∀ v, 0 ≤ f t x v)
    (hf0 : Integrable (f t x)) (hf1 : Integrable (fun v ↦ f t x v • v))
    (hf2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f t x v)) :
    vlasovMacroscopicDensity d f t x * ‖vlasovBulkVelocity d f t x - w‖ ^ 2 ≤
      ∫ v : Ed(d), ‖v - w‖ ^ 2 * f t x v := by
  rcases eq_or_ne (vlasovMacroscopicDensity d f t x) 0 with hρ0 | hρne
  · rw [hρ0, zero_mul]
    exact integral_nonneg fun v ↦ mul_nonneg (sq_nonneg _) (hf_nn v)
  · let u := vlasovBulkVelocity d f t x
    have hJu : vlasovMomentumDensity d f t x = vlasovMacroscopicDensity d f t x • u :=
      (vlasovMacroscopicDensity_smul_vlasovBulkVelocity hρne).symm
    have hint_diff : Integrable (fun v : Ed(d) ↦ f t x v • (v - u)) := by
      have heq : (fun v : Ed(d) ↦ f t x v • (v - u)) = fun v ↦ f t x v • v - f t x v • u :=
        funext fun v ↦ smul_sub _ _ _
      rw [heq]
      exact hf1.sub (hf0.smul_const u)
    have hzero_vec : ∫ v : Ed(d), f t x v • (v - u) = 0 := by
      have hsplit : (fun v : Ed(d) ↦ f t x v • (v - u)) =
          fun v ↦ f t x v • v - f t x v • u := funext fun v ↦ smul_sub _ _ _
      rw [hsplit, integral_sub hf1 (hf0.smul_const u), integral_smul_const,
        ← vlasovMomentumDensity_apply, ← vlasovMacroscopicDensity_apply, hJu, sub_self]
    have hortho : ∫ v : Ed(d), ⟪v - u, u - w⟫ * f t x v = 0 := by
      have hrewrite : (fun v : Ed(d) ↦ ⟪v - u, u - w⟫ * f t x v) =
          fun v ↦ (innerSL ℝ (u - w)) (f t x v • (v - u)) := funext fun v ↦ by
        simp only [innerSL_apply_apply, real_inner_smul_right]
        rw [real_inner_comm (u - w), mul_comm]
      rw [hrewrite, (innerSL ℝ (u - w)).integral_comp_comm hint_diff, hzero_vec, map_zero]
    have hsplit : (fun v : Ed(d) ↦ ‖v - w‖ ^ 2 * f t x v) =
        fun v ↦ ‖v - u‖ ^ 2 * f t x v + 2 * (⟪v - u, u - w⟫ * f t x v) +
          ‖u - w‖ ^ 2 * f t x v := funext fun v ↦ by
      have hv : v - w = (v - u) + (u - w) := by abel
      rw [hv, norm_add_sq_real]
      ring
    have hint_vu : Integrable (fun v : Ed(d) ↦ ‖v - u‖ ^ 2 * f t x v) := by
      have hvw : (fun v : Ed(d) ↦ ‖v - u‖ ^ 2 * f t x v) =
          fun v ↦ ‖v‖ ^ 2 * f t x v - 2 * ⟪f t x v • v, u⟫ + ‖u‖ ^ 2 * f t x v :=
        funext fun v ↦ by simp [norm_sub_sq_real, inner_smul_left]; ring
      rw [hvw]
      have h1 : Integrable (fun v : Ed(d) ↦ 2 * ⟪f t x v • v, u⟫) := by
        have h' : Integrable (fun v : Ed(d) ↦ (innerSL ℝ u) (f t x v • v)) :=
          (innerSL ℝ u).integrable_comp hf1
        have heq : (fun v : Ed(d) ↦ 2 * ⟪f t x v • v, u⟫) =
            fun v ↦ 2 * (innerSL ℝ u) (f t x v • v) := funext fun v ↦ by
          simp only [innerSL_apply_apply]
          rw [real_inner_comm]
        rw [heq]
        exact h'.const_mul 2
      exact (hf2.sub h1).add ((hf0.const_mul (‖u‖ ^ 2)).congr (Eventually.of_forall fun _ ↦ rfl))
    have hint_or : Integrable (fun v : Ed(d) ↦ 2 * (⟪v - u, u - w⟫ * f t x v)) := by
      have hre : (fun v : Ed(d) ↦ 2 * (⟪v - u, u - w⟫ * f t x v)) =
          fun v ↦ 2 * (innerSL ℝ (u - w)) (f t x v • (v - u)) := funext fun v ↦ by
        simp only [innerSL_apply_apply, real_inner_smul_right]
        rw [real_inner_comm (u - w)]
        ring
      rw [hre]
      exact ((innerSL ℝ (u - w)).integrable_comp hint_diff).const_mul 2
    have hadd_main := integral_add (hint_vu.add hint_or) (hf0.const_mul (‖u - w‖ ^ 2))
    have hadd_sub := integral_add hint_vu hint_or
    simp only [Pi.add_apply] at hadd_main
    rw [hsplit]
    have hsplit_eq : ∫ v : Ed(d), (‖v - u‖ ^ 2 * f t x v + 2 * (⟪v - u, u - w⟫ * f t x v) +
          ‖u - w‖ ^ 2 * f t x v) =
        (∫ v : Ed(d), ‖v - u‖ ^ 2 * f t x v) +
          (∫ v : Ed(d), 2 * (⟪v - u, u - w⟫ * f t x v)) +
          ∫ v : Ed(d), ‖u - w‖ ^ 2 * f t x v := by
      calc ∫ v : Ed(d), (‖v - u‖ ^ 2 * f t x v + 2 * (⟪v - u, u - w⟫ * f t x v) +
              ‖u - w‖ ^ 2 * f t x v)
          = (∫ v : Ed(d), ‖v - u‖ ^ 2 * f t x v + 2 * (⟪v - u, u - w⟫ * f t x v)) +
              ∫ v : Ed(d), ‖u - w‖ ^ 2 * f t x v := hadd_main
        _ = ((∫ v : Ed(d), ‖v - u‖ ^ 2 * f t x v) +
              ∫ v : Ed(d), 2 * (⟪v - u, u - w⟫ * f t x v)) +
              ∫ v : Ed(d), ‖u - w‖ ^ 2 * f t x v := by rw [hadd_sub]
    rw [hsplit_eq, integral_const_mul, integral_const_mul, hortho, mul_zero,
      add_zero, mul_comm (‖u - w‖ ^ 2), ← vlasovMacroscopicDensity_apply]
    have hnn_rem : 0 ≤ ∫ v : Ed(d), ‖v - u‖ ^ 2 * f t x v :=
      integral_nonneg fun v ↦ mul_nonneg (sq_nonneg _) (hf_nn v)
    change vlasovMacroscopicDensity d f t x * ‖u - w‖ ^ 2 ≤ _
    linarith

/-- Macroscopic discrepancy is controlled by twice the modulated energy:
$\int \rho \|u - u_e\|^2\, dx + \int \|E - E_e\|^2\, dx \le 2 \mathcal{H}(t)$. -/
theorem periodicMacroDiscrepancySq_le_two_mul_periodicModulatedEnergy {d : ℕ} {L : ℝ}
    {f : ℝ → Ed(d) → Ed(d) → ℝ} {φ : ℝ → Ed(d) → ℝ}
    {u_e : ℝ → Ed(d) → Ed(d)} {ψ_e : ℝ → Ed(d) → ℝ} {t : ℝ}
    (hf_nn : ∀ x v, 0 ≤ f t x v)
    (hf0 : ∀ x, Integrable (f t x))
    (hf1 : ∀ x, Integrable (fun v ↦ f t x v • v))
    (hf2 : ∀ x, Integrable (fun v ↦ ‖v‖ ^ 2 * f t x v))
    (hdisc_int : IntegrableOn (fun x ↦ vlasovMacroscopicDensity d f t x *
      ‖vlasovBulkVelocity d f t x - u_e t x‖ ^ 2) (periodicBox d L))
    (hkin_int : IntegrableOn (fun x ↦ ∫ v : Ed(d), ‖v - u_e t x‖ ^ 2 * f t x v)
      (periodicBox d L)) :
    periodicMacroDiscrepancySq d L f φ u_e ψ_e t ≤
      2 * periodicModulatedEnergy d L f φ u_e ψ_e t := by
  have h1 : ∫ x in periodicBox d L,
      vlasovMacroscopicDensity d f t x * ‖vlasovBulkVelocity d f t x - u_e t x‖ ^ 2 ≤
      ∫ x in periodicBox d L, ∫ v : Ed(d), ‖v - u_e t x‖ ^ 2 * f t x v :=
    setIntegral_mono_on hdisc_int hkin_int (measurableSet_periodicBox d L) fun x _ ↦
      vlasovMacroscopicDensity_mul_norm_sub_sq_le (u_e t x) (hf_nn x) (hf0 x) (hf1 x) (hf2 x)
  rw [periodicMacroDiscrepancySq_apply, periodicModulatedEnergy_apply,
    periodicKineticModulatedEnergy_apply, periodicElectricModulatedEnergy_apply]
  linarith

/-- Periodic $L^2$–$H^1$–$\dot H^{-1}$ density interpolation: if periodic $C^2$ potentials
$\varphi, \psi_e$ satisfy $-\Delta(\varphi - \psi_e) = \rho - \rho_e$ and $\rho - \rho_e \in C^1$
is periodic, then $\|\rho - \rho_e\|_{L^2}^4 \le \|\nabla(\rho - \rho_e)\|_{L^2}^2
\|E - E_e\|_{L^2}^2$. -/
theorem periodicBox_density_diff_L2_pow_four_le {d : ℕ} {L : ℝ} (hL : 0 < L)
    {ρ ρ_e φ ψ_e : Ed(d) → ℝ}
    (hρ : ContDiff ℝ 1 ρ) (hρe : ContDiff ℝ 1 ρ_e)
    (hφ : ContDiff ℝ 2 φ) (hψe : ContDiff ℝ 2 ψ_e)
    (hρ_per : IsBoxPeriodic d L ρ) (hρe_per : IsBoxPeriodic d L ρ_e)
    (hφ_per : IsBoxPeriodic d L φ) (hψe_per : IsBoxPeriodic d L ψ_e)
    (h_poisson : ∀ x, -spatialLaplacian d (fun y ↦ φ y - ψ_e y) x = ρ x - ρ_e x) :
    (∫ x in periodicBox d L, (ρ x - ρ_e x) ^ 2) ^ 2 ≤
      (∫ x in periodicBox d L, ‖spatialGrad d (fun y ↦ ρ y - ρ_e y) x‖ ^ 2) *
        (∫ x in periodicBox d L, ‖(-spatialGrad d φ x) - (-spatialGrad d ψ_e x)‖ ^ 2) := by
  let δρ : Ed(d) → ℝ := fun x ↦ ρ x - ρ_e x
  let δφ : Ed(d) → ℝ := fun x ↦ φ x - ψ_e x
  have hδρ_cd : ContDiff ℝ 1 δρ := hρ.sub hρe
  have hδφ_cd : ContDiff ℝ 2 δφ := hφ.sub hψe
  have hδρ_per : IsBoxPeriodic d L δρ := hρ_per.sub hρe_per
  have hδφ_per : IsBoxPeriodic d L δφ := hφ_per.sub hψe_per
  have hibp := setIntegral_periodicBox_mul_neg_laplacian_eq_inner_grad hL
    hδρ_cd hδφ_cd hδρ_per hδφ_per
  have hlhs_eq : ∫ x in periodicBox d L, (ρ x - ρ_e x) ^ 2 =
      ∫ x in periodicBox d L, ⟪spatialGrad d δρ x, spatialGrad d δφ x⟫ := by
    calc ∫ x in periodicBox d L, (ρ x - ρ_e x) ^ 2
        = ∫ x in periodicBox d L, δρ x * (-spatialLaplacian d δφ x) := by
          refine setIntegral_congr_fun (measurableSet_periodicBox d L) fun x _ ↦ ?_
          dsimp only [δρ, δφ]
          rw [h_poisson x, sq]
      _ = ∫ x in periodicBox d L, ⟪spatialGrad d δρ x, spatialGrad d δφ x⟫ := hibp
  have hK := isCompact_periodicBox d L
  have hμ : IsFiniteMeasure (volume.restrict (periodicBox d L)) :=
    ⟨by simpa using measure_periodicBox_lt_top d L⟩
  have hg1_cont : Continuous (fun x ↦ ‖spatialGrad d δρ x‖) :=
    (contDiff_spatialGrad hδρ_cd (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous.norm
  have hg2_cont : Continuous (fun x ↦ ‖spatialGrad d δφ x‖) :=
    (contDiff_spatialGrad hδφ_cd (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous.norm
  have hg1_mem : MemLp (fun x ↦ ‖spatialGrad d δρ x‖) (ENNReal.ofReal (2 : ℝ))
      (volume.restrict (periodicBox d L)) := by
    rw [ENNReal.ofReal_ofNat]
    exact MemLp.of_bound hg1_cont.aestronglyMeasurable
      (sSup ((fun x ↦ ‖spatialGrad d δρ x‖) '' periodicBox d L)) (by
        filter_upwards [ae_restrict_mem (measurableSet_periodicBox d L)] with x hx
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact le_csSup (hK.image hg1_cont).bddAbove ⟨x, hx, rfl⟩)
  have hg2_mem : MemLp (fun x ↦ ‖spatialGrad d δφ x‖) (ENNReal.ofReal (2 : ℝ))
      (volume.restrict (periodicBox d L)) := by
    rw [ENNReal.ofReal_ofNat]
    exact MemLp.of_bound hg2_cont.aestronglyMeasurable
      (sSup ((fun x ↦ ‖spatialGrad d δφ x‖) '' periodicBox d L)) (by
        filter_upwards [ae_restrict_mem (measurableSet_periodicBox d L)] with x hx
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact le_csSup (hK.image hg2_cont).bddAbove ⟨x, hx, rfl⟩)
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩ : Real.HolderConjugate 2 2)
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hg1_mem hg2_mem
  have hle : |∫ x in periodicBox d L, (ρ x - ρ_e x) ^ 2| ≤
      ∫ x in periodicBox d L, ‖spatialGrad d δρ x‖ * ‖spatialGrad d δφ x‖ := by
    rw [hlhs_eq]
    calc |∫ x in periodicBox d L, ⟪spatialGrad d δρ x, spatialGrad d δφ x⟫|
        ≤ ∫ x in periodicBox d L, |⟪spatialGrad d δρ x, spatialGrad d δφ x⟫| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x in periodicBox d L, ‖spatialGrad d δρ x‖ * ‖spatialGrad d δφ x‖ := by
          refine setIntegral_mono_on ?_ ?_ (measurableSet_periodicBox d L) fun x _ ↦
            abs_real_inner_le_norm _ _
          · have hin_c : Continuous (fun x ↦ |⟪spatialGrad d δρ x, spatialGrad d δφ x⟫|) :=
              ((contDiff_spatialGrad hδρ_cd
                (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous.inner
                (contDiff_spatialGrad hδφ_cd
                  (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous).abs
            exact hin_c.continuousOn.integrableOn_compact hK
          · exact (hg1_cont.mul hg2_cont).continuousOn.integrableOn_compact hK
  have hgrad_sub : ∀ x, ‖spatialGrad d δφ x‖ = ‖(-spatialGrad d φ x) - (-spatialGrad d ψ_e x)‖ :=
    fun x ↦ by
      have heq : spatialGrad d δφ x = -((-spatialGrad d φ x) - (-spatialGrad d ψ_e x)) := by
        ext i; simp only [δφ, spatialGrad_apply, PiLp.neg_apply, PiLp.sub_apply]
        have hf1 : DifferentiableAt ℝ φ x := hφ.differentiable (by norm_num) x
        have hf2 : DifferentiableAt ℝ ψ_e x := hψe.differentiable (by norm_num) x
        rw [fderiv_fun_sub hf1 hf2]
        simp only [sub_apply]; ring
      rw [heq, norm_neg]
  have hcs' : ∫ x in periodicBox d L, ‖spatialGrad d δρ x‖ * ‖spatialGrad d δφ x‖ ≤
      (∫ x in periodicBox d L, ‖spatialGrad d δρ x‖ ^ 2) ^ (1 / 2 : ℝ) *
        (∫ x in periodicBox d L, ‖(-spatialGrad d φ x) - (-spatialGrad d ψ_e x)‖ ^ 2) ^
          (1 / 2 : ℝ) := by
    refine hcs.trans_eq ?_
    simp_rw [← Real.rpow_two, hgrad_sub]
  have hcomb : |∫ x in periodicBox d L, (ρ x - ρ_e x) ^ 2| ≤
      (∫ x in periodicBox d L, ‖spatialGrad d δρ x‖ ^ 2) ^ (1 / 2 : ℝ) *
        (∫ x in periodicBox d L, ‖(-spatialGrad d φ x) - (-spatialGrad d ψ_e x)‖ ^ 2) ^
          (1 / 2 : ℝ) := hle.trans hcs'
  have ha_nn : 0 ≤ ∫ x in periodicBox d L, ‖spatialGrad d δρ x‖ ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hb_nn : 0 ≤ ∫ x in periodicBox d L, ‖(-spatialGrad d φ x) - (-spatialGrad d ψ_e x)‖ ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hsq : (∫ x in periodicBox d L, (ρ x - ρ_e x) ^ 2) ^ 2 ≤
      ((∫ x in periodicBox d L, ‖spatialGrad d δρ x‖ ^ 2) ^ (1 / 2 : ℝ) *
        (∫ x in periodicBox d L, ‖(-spatialGrad d φ x) - (-spatialGrad d ψ_e x)‖ ^ 2) ^
          (1 / 2 : ℝ)) ^ 2 := by
    rw [← sq_abs (∫ x in periodicBox d L, (ρ x - ρ_e x) ^ 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hcomb 2
  refine hsq.trans_eq ?_
  rw [mul_pow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn]

end ModulatedEnergyDefs

end KineticTransport
