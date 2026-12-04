/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MIsometry.Basic
public import PaperLib.Analysis.OperatorTheory.SemispectralMeasure.Integral
public import PaperLib.Analysis.SubnormalOperator.Lambert
public import PaperLib.Analysis.SubnormalOperator.MomentSequence
public import PaperLib.Analysis.SubnormalOperator.Quasinormal

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.Instances.RealVectorSpace
import TauCeti.Analysis.InnerProductSpace.OperatorIdentities

/-!
# Conditionally Positive Definite Operators and Lévy–Khintchine Representation

Theory of conditionally positive definite (`CPD`) bounded linear operators on complex Hilbert
spaces:

- `ContinuousLinearMap.IsCPD`: an operator `T : H →L[ℂ] H` is conditionally positive definite
  if every orbit norm-squared sequence `n ↦ ‖(T ^ n) h‖ ^ 2` is conditionally positive definite
  (`MomentSequence.IsCPDSeq`).
- Closure and scaling characterizations: every subnormal operator is CPD (`IsSubnormal.isCPD`), CPD
  operators are closed under powers (`IsCPD.pow`), and scaling stability
  `∀ α > 0, ((α : ℂ) • T).IsCPD` implies subnormality (`isSubnormal_of_forall_smul_isCPD`).
- Defect semispectral measure representation: `T` is CPD if and only if there exists a compactly
  supported semispectral measure `M` on `ℝ≥0` satisfying
  `(T.adjoint ^ n) ∘L aglerDefect 2 T ∘L (T ^ n) = integral M (fun x : ℝ≥0 ↦ (x : ℂ) ^ n)` for all
  `n : ℕ` (`isCPD_iff_exists_semispectralMeasure_aglerDefect`), with uniqueness
  (`semispectralMeasure_aglerDefect_eq_of_moments`, `IsCPD.existsUnique_aglerDefect_measure`) and
  canonical measure `IsCPD.aglerDefectMeasure` supported in `Set.Icc 0 ⟨‖T‖ ^ 2, sq_nonneg ‖T‖⟩`.
- Lévy–Khintchine representing triplet `(B, C, F)` (`CPDRepresentingTriplet`): `T` is CPD if and
  only if it admits a unique triplet `(B, C, F)` with `B` self-adjoint, `C` positive, and `F`
  compactly supported on `ℝ≥0` with `F({1}) = 0` representing `(T†)^n T^n` via
  `MomentSequence.cpdPolyQ` (`isCPD_iff_exists_cpdRepresentingTriplet`,
  `IsCPD.existsUnique_cpdRepresentingTriplet`, `IsCPD.representingTriplet`), together with exact
  linkage formulas relating `(B, C, F)` and `IsCPD.aglerDefectMeasure`.

## Main declarations

- `ContinuousLinearMap.IsCPD`, `ContinuousLinearMap.isCPD_def`, `ContinuousLinearMap.isCPD_iff`,
  `ContinuousLinearMap.IsCPD.isCPDSeq`.
- `ContinuousLinearMap.IsSubnormal.isCPD`, `ContinuousLinearMap.IsCPD.pow`,
  `ContinuousLinearMap.isSubnormal_of_forall_smul_isCPD`.
- `ContinuousLinearMap.isCPD_iff_exists_semispectralMeasure_aglerDefect`,
  `ContinuousLinearMap.semispectralMeasure_aglerDefect_eq_of_moments`,
  `ContinuousLinearMap.IsCPD.existsUnique_aglerDefect_measure`,
  `ContinuousLinearMap.IsCPD.aglerDefectMeasure`,
  `ContinuousLinearMap.IsCPD.isSupportedIn_aglerDefectMeasure`,
  `ContinuousLinearMap.IsCPD.hasCompactSupport_aglerDefectMeasure`,
  `ContinuousLinearMap.IsCPD.adjoint_pow_comp_aglerDefect_two_comp_eq_integral`.
- `ContinuousLinearMap.CPDRepresentingTriplet`,
  `ContinuousLinearMap.isCPD_iff_exists_cpdRepresentingTriplet`,
  `ContinuousLinearMap.IsCPD.existsUnique_cpdRepresentingTriplet`,
  `ContinuousLinearMap.IsCPD.representingTriplet`, `ContinuousLinearMap.IsCPD.tripletB`,
  `ContinuousLinearMap.IsCPD.tripletC`, `ContinuousLinearMap.IsCPD.tripletF`,
  `ContinuousLinearMap.IsCPD.isSelfAdjoint_tripletB`,
  `ContinuousLinearMap.IsCPD.isPositive_tripletC`,
  `ContinuousLinearMap.IsCPD.hasCompactSupport_tripletF`,
  `ContinuousLinearMap.IsCPD.op_tripletF_singleton_one`,
  `ContinuousLinearMap.IsCPD.triplet_moment_eq`,
  `ContinuousLinearMap.IsCPD.tripletB_add_tripletC`, `ContinuousLinearMap.IsCPD.tripletC_eq`,
  `ContinuousLinearMap.IsCPD.aglerDefectMeasure_eq_tripletF_add_dirac`,
  `ContinuousLinearMap.IsCPD.tripletF_op_eq_diff_singleton`,
  `ContinuousLinearMap.IsCPD.tripletF_op_eq_sub_ite`.
-/

public section

noncomputable section

open MeasureTheory Filter Function Set Polynomial TauCeti PaperLib.MeasureTheory.SemispectralMeasure
open scoped InnerProduct InnerProductSpace ENNReal NNReal Topology ComplexOrder

namespace ContinuousLinearMap

universe u

/-! ### Section 1: Conditionally Positive Definite Operators -/

section BasicCPD

/-- A bounded linear operator `T : H →L[ℂ] H` is **conditionally positive definite** (`CPD`) if
for every `h : H`, the orbit norm-squared sequence `n ↦ ‖(T ^ n) h‖ ^ 2` is conditionally positive
definite. -/
def IsCPD {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : H →L[ℂ] H) : Prop :=
  ∀ h : H, MomentSequence.IsCPDSeq (fun n ↦ ‖(T ^ n) h‖ ^ 2)

/-- Definitional unfolding of `ContinuousLinearMap.IsCPD`. -/
theorem isCPD_def {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) :
    T.IsCPD = ∀ h : H, MomentSequence.IsCPDSeq (fun n ↦ ‖(T ^ n) h‖ ^ 2) := by
  rfl

/-- Characterization of `ContinuousLinearMap.IsCPD`. -/
@[simp, grind =]
theorem isCPD_iff {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) :
    T.IsCPD ↔ ∀ h : H, MomentSequence.IsCPDSeq (fun n ↦ ‖(T ^ n) h‖ ^ 2) :=
  Iff.rfl

/-- Extracting the conditionally positive definite orbit sequence at a vector `h : H`. -/
theorem IsCPD.isCPDSeq {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : H →L[ℂ] H} (hT : T.IsCPD) (h : H) :
    MomentSequence.IsCPDSeq (fun n ↦ ‖(T ^ n) h‖ ^ 2) :=
  hT h

/-- Every subnormal operator on a complex inner product space is conditionally positive definite. -/
theorem IsSubnormal.isCPD {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : H →L[ℂ] H} (hT : T.IsSubnormal) : T.IsCPD := by
  obtain ⟨K, _, _, _, ι, N, hN⟩ := hT
  have hN_sub : N.IsSubnormal := hN.1.isSubnormal
  intro h
  have hpd := (isSubnormal_iff_forall_isPDSeq N).mp hN_sub (ι h)
  have heq : (fun n : ℕ ↦ ‖(T ^ n) h‖ ^ 2) = fun n : ℕ ↦ ‖(N ^ n) (ι h)‖ ^ 2 := by
    ext n
    rw [← ι.norm_map ((T ^ n) h), hN.pow n h]
  rw [heq]
  exact hpd.isCPDSeq

/-- Every power `T ^ n` of a conditionally positive definite operator is conditionally positive
definite. -/
theorem IsCPD.pow {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : H →L[ℂ] H} (hT : T.IsCPD) (n : ℕ) : (T ^ n).IsCPD := by
  intro h
  have heq : (fun k : ℕ ↦ ‖((T ^ n) ^ k) h‖ ^ 2) = fun k : ℕ ↦ ‖(T ^ (n * k)) h‖ ^ 2 := by
    ext k
    rw [← pow_mul]
  rw [heq]
  exact (hT.isCPDSeq h).comp_mul n

/-- Positive-scaling criterion for subnormality: if `(α : ℂ) • T` is conditionally positive
definite for every `α > 0`, then `T` is subnormal. -/
theorem isSubnormal_of_forall_smul_isCPD {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}
    (h : ∀ α : ℝ, 0 < α → ((α : ℂ) • T).IsCPD) : T.IsSubnormal := by
  rw [isSubnormal_iff_forall_isPDSeq]
  intro x
  refine MomentSequence.isPDSeq_of_forall_isCPDSeq_mul_pow fun α hα ↦ ?_
  have hcpd := (h α hα).isCPDSeq x
  have heq : (fun n : ℕ ↦ α ^ (2 * n) * ‖(T ^ n) x‖ ^ 2) =
      fun n : ℕ ↦ ‖(((α : ℂ) • T) ^ n) x‖ ^ 2 := by
    ext n
    rw [smul_pow, smul_apply, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hα.le,
      mul_pow, ← pow_mul, mul_comm n 2]
  rwa [heq]

end BasicCPD

/-! ### Section 2: Polarization of Bounded Quadratic Forms and Defect Semispectral Measure -/

section Polarization

private def quadPolarReal {H : Type u} [AddCommGroup H] (q : H → ℝ) (u v : H) : ℝ :=
  (q (u + v) - q (u - v)) / 4

private lemma quadPolarReal_properties {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {q : H → ℝ} (hq_nn : ∀ x, 0 ≤ q x) (hq_le : ∀ x, q x ≤ ‖x‖ ^ 2)
    (hq_para : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)
    (hq_smul : ∀ (c : ℂ) (x : H), q (c • x) = ‖c‖ ^ 2 * q x) :
    (∀ u, quadPolarReal q u u = q u) ∧
    (∀ u v, quadPolarReal q u v = quadPolarReal q v u) ∧
    (∀ u₁ u₂ v, quadPolarReal q (u₁ + u₂) v = quadPolarReal q u₁ v + quadPolarReal q u₂ v) ∧
    (∀ (r : ℝ) (u v : H), quadPolarReal q (r • u) v = r * quadPolarReal q u v) ∧
    (∀ u v, quadPolarReal q (Complex.I • u) v = -quadPolarReal q u (Complex.I • v)) ∧
    (∀ u, quadPolarReal q u (Complex.I • u) = 0) ∧
    (∀ u v, |quadPolarReal q u v| ≤ ‖u‖ * ‖v‖) := by
  let s := quadPolarReal q
  have hq0 : q 0 = 0 := by
    have h := hq_smul 0 0
    simpa only [zero_smul, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul] using h
  have hq_neg : ∀ x, q (-x) = q x := fun x ↦ by
    have h := hq_smul (-1) x
    simpa using h
  have hq_I : ∀ x, q (Complex.I • x) = q x := fun x ↦ by
    have h := hq_smul Complex.I x
    simpa using h
  have hs_self : ∀ u, s u u = q u := fun u ↦ by
    dsimp only [s, quadPolarReal]
    have h2 : u + u = (2 : ℂ) • u := (two_smul ℂ u).symm
    have h2q := hq_smul 2 u
    norm_num at h2q
    rw [sub_self, hq0, h2, h2q]
    ring
  have hs_symm : ∀ u v, s u v = s v u := fun u v ↦ by
    dsimp only [s, quadPolarReal]
    rw [add_comm u v, ← neg_sub v u, hq_neg]
  have hs_zero_left : ∀ v, s 0 v = 0 := fun v ↦ by
    dsimp only [s, quadPolarReal]
    rw [zero_add, zero_sub, hq_neg, sub_self, zero_div]
  have hs_mid : ∀ u₁ u₂ v, s (u₁ + u₂) v + s (u₁ - u₂) v = 2 * s u₁ v := fun u₁ u₂ v ↦ by
    dsimp only [s, quadPolarReal]
    have hp1 := hq_para (u₁ + v) u₂
    have hp2 := hq_para (u₁ - v) u₂
    have ha1 : u₁ + v + u₂ = u₁ + u₂ + v := by abel
    have ha2 : u₁ + v - u₂ = u₁ - u₂ + v := by abel
    have hb1 : u₁ - v + u₂ = u₁ + u₂ - v := by abel
    have hb2 : u₁ - v - u₂ = u₁ - u₂ - v := by abel
    rw [ha1, ha2] at hp1
    rw [hb1, hb2] at hp2
    linarith
  have hs_neg_left : ∀ u v, s (-u) v = -s u v := fun u v ↦ by
    have hm := hs_mid 0 u v
    rw [zero_add, zero_sub, hs_zero_left, mul_zero] at hm
    linarith
  have hs_add_left : ∀ x y v, s (x + y) v = s x v + s y v := fun x y v ↦ by
    have h1 := hs_mid x y v
    have h2 := hs_mid y x v
    have hsub : y - x = -(x - y) := by abel
    rw [add_comm y x, hsub, hs_neg_left] at h2
    linarith
  have hs_quad_bnd : ∀ u v, |s u v| ≤ (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 := fun u v ↦ by
    have hp := hq_para u v
    have h1 := hq_nn (u + v)
    have h2 := hq_nn (u - v)
    have h3 := hq_le u
    have h4 := hq_le v
    dsimp only [s, quadPolarReal]
    rw [abs_le]
    constructor <;> linarith
  have hs_nsmul : ∀ (n : ℕ) (u v : H), s (n • u) v = (n : ℝ) * s u v := fun n u v ↦ by
    induction n with
    | zero => simp [hs_zero_left]
    | succ n ih =>
      rw [succ_nsmul, hs_add_left, ih]
      push_cast
      ring
  have hs_cont_left : ∀ v : H, Continuous (fun u : H ↦ s u v) := fun v ↦ by
    let f : H →+ ℝ :=
      { toFun := fun u ↦ s u v
        map_zero' := hs_zero_left v
        map_add' := fun x y ↦ hs_add_left x y v }
    change Continuous f
    refine continuous_of_continuousAt_zero f ?_
    rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt (‖v‖ ^ 2 / ε)
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hv_small : ‖v‖ ^ 2 / (2 * ((n : ℝ) + 1)) < ε / 2 := by
      have hlt : ‖v‖ ^ 2 < ((n : ℝ) + 1) * ε := by
        have hlt1 : ‖v‖ ^ 2 / ε < (n : ℝ) + 1 := hn.trans (by linarith)
        rwa [div_lt_iff₀ hε] at hlt1
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    let δ : ℝ := Real.sqrt (ε / ((n : ℝ) + 1))
    have hδ : 0 < δ := Real.sqrt_pos.mpr (by positivity)
    rw [Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun u hu ↦ ?_⟩
    rw [dist_zero_right] at hu
    rw [Real.dist_eq, sub_zero]
    have hbnd := hs_quad_bnd ((n + 1) • u) v
    have hnorm_n : ‖(n + 1) • u‖ = ((n : ℝ) + 1) * ‖u‖ := by
      rw [← Nat.cast_smul_eq_nsmul ℝ (n + 1) u, norm_smul, Real.norm_eq_abs, Nat.cast_add,
        Nat.cast_one, abs_of_pos hn_pos]
    rw [hs_nsmul (n + 1) u v, abs_mul, Nat.cast_add, Nat.cast_one,
      abs_of_pos hn_pos, hnorm_n] at hbnd
    have hdiv : |f u| ≤ (((n : ℝ) + 1) * ‖u‖ ^ 2 + ‖v‖ ^ 2 / ((n : ℝ) + 1)) / 2 := by
      have hmul : ((n : ℝ) + 1) * |f u| ≤
          (((n : ℝ) + 1) ^ 2 * ‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 := by
        simpa [f, mul_pow] using hbnd
      rw [le_div_iff₀ (by positivity)]
      have hmul' : 2 * (((n : ℝ) + 1) * |f u|) ≤ ((n : ℝ) + 1) ^ 2 * ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
        linarith
      have hrew : ((n : ℝ) + 1) * (((n : ℝ) + 1) * ‖u‖ ^ 2 + ‖v‖ ^ 2 / ((n : ℝ) + 1)) =
          ((n : ℝ) + 1) ^ 2 * ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
        field_simp [hn_pos.ne']
      exact le_of_mul_le_mul_left (by linarith) hn_pos
    have hu_sq : ‖u‖ ^ 2 < δ ^ 2 := (sq_lt_sq₀ (norm_nonneg u) hδ.le).mpr hu
    have hu_small : ((n : ℝ) + 1) * ‖u‖ ^ 2 / 2 < ε / 2 := by
      have hδ2 : δ ^ 2 = ε / ((n : ℝ) + 1) := Real.sq_sqrt (by positivity)
      have h1 : ((n : ℝ) + 1) * ‖u‖ ^ 2 < ((n : ℝ) + 1) * (ε / ((n : ℝ) + 1)) :=
        mul_lt_mul_of_pos_left (hu_sq.trans_eq hδ2) hn_pos
      rw [mul_div_cancel₀ _ hn_pos.ne'] at h1
      linarith
    have hdiv_split : (((n : ℝ) + 1) * ‖u‖ ^ 2 + ‖v‖ ^ 2 / ((n : ℝ) + 1)) / 2 =
        ((n : ℝ) + 1) * ‖u‖ ^ 2 / 2 + ‖v‖ ^ 2 / (2 * ((n : ℝ) + 1)) := by
      field_simp [hn_pos.ne']
    linarith
  have hs_rsmul : ∀ (r : ℝ) (u v : H), s (r • u) v = r * s u v := fun r u v ↦ by
    let f : H →+ ℝ :=
      { toFun := fun w ↦ s w v
        map_zero' := hs_zero_left v
        map_add' := fun x y ↦ hs_add_left x y v }
    simpa [f] using map_real_smul f (hs_cont_left v) r u
  have hs_II : ∀ u v, s (Complex.I • u) (Complex.I • v) = s u v := fun u v ↦ by
    dsimp only [s, quadPolarReal]
    rw [← smul_add, ← smul_sub, hq_I, hq_I]
  have hs_I_skew : ∀ u v, s (Complex.I • u) v = -s u (Complex.I • v) := fun u v ↦ by
    have h := hs_II (Complex.I • u) v
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, hs_neg_left] at h
    linarith
  have hs_I_self : ∀ u, s u (Complex.I • u) = 0 := fun u ↦ by
    have h1 := hs_I_skew u u
    rw [hs_symm (Complex.I • u) u] at h1
    linarith
  have hs_norm : ∀ u v, |s u v| ≤ ‖u‖ * ‖v‖ := fun u v ↦ by
    by_cases hu : u = 0
    · subst hu; simp [hs_zero_left]
    by_cases hv : v = 0
    · subst hv; rw [hs_symm, hs_zero_left, abs_zero, norm_zero, mul_zero]
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u' : H := ‖u‖⁻¹ • u
    let v' : H := ‖v‖⁻¹ • v
    have hu'_norm : ‖u'‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
    have hv'_norm : ‖v'‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
    have hb := hs_quad_bnd u' v'
    rw [hu'_norm, hv'_norm] at hb
    norm_num at hb
    have hscale : s u' v' = ‖u‖⁻¹ * (‖v‖⁻¹ * s u v) := by
      dsimp only [u', v']
      rw [hs_rsmul, hs_symm u v', hs_rsmul, hs_symm v u]
    rw [hscale, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hu_pos),
      abs_of_pos (inv_pos.mpr hv_pos), ← mul_assoc] at hb
    have hprod_pos : 0 < ‖u‖ * ‖v‖ := mul_pos hu_pos hv_pos
    have hb' := mul_le_mul_of_nonneg_left hb hprod_pos.le
    have hinv : (‖u‖ * ‖v‖) * (‖u‖⁻¹ * ‖v‖⁻¹ * |s u v|) = |s u v| := by
      field_simp [hu_pos.ne', hv_pos.ne']
    simpa [hinv] using hb'
  exact ⟨hs_self, hs_symm, hs_add_left, hs_rsmul, hs_I_skew, hs_I_self, hs_norm⟩

private def clmOfBoundedQuad {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (q : H → ℝ) (hq_nn : ∀ x, 0 ≤ q x) (hq_le : ∀ x, q x ≤ ‖x‖ ^ 2)
    (hq_para : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)
    (hq_smul : ∀ (c : ℂ) (x : H), q (c • x) = ‖c‖ ^ 2 * q x) : H →L[ℂ] H :=
  have hs := quadPolarReal_properties hq_nn hq_le hq_para hq_smul
  have hs_symm := hs.2.1
  have hs_add_l := hs.2.2.1
  have hs_rsmul_l := hs.2.2.2.1
  have hs_I_skew := hs.2.2.2.2.1
  have hs_norm := hs.2.2.2.2.2.2
  have hs_add_r : ∀ u v₁ v₂, quadPolarReal q u (v₁ + v₂) =
      quadPolarReal q u v₁ + quadPolarReal q u v₂ := fun u v₁ v₂ ↦ by
    rw [hs_symm, hs_add_l, hs_symm v₁ u, hs_symm v₂ u]
  have hs_rsmul_r : ∀ (r : ℝ) (u v : H), quadPolarReal q u (r • v) = r * quadPolarReal q u v :=
    fun r u v ↦ by rw [hs_symm, hs_rsmul_l, hs_symm v u]
  have hc_decomp : ∀ (c : ℂ) (w : H), c • w = c.re • w + c.im • (Complex.I • w) := fun c w ↦ by
    calc c • w = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) • w := by rw [Complex.re_add_im]
      _ = (c.re : ℂ) • w + ((c.im : ℂ) * Complex.I) • w := add_smul _ _ w
      _ = c.re • w + c.im • (Complex.I • w) := by
          rw [Complex.coe_smul, mul_smul, Complex.coe_smul]
  let b : H → H → ℂ := fun ψ ξ ↦
    (quadPolarReal q ξ ψ : ℂ) + Complex.I * (quadPolarReal q ξ (Complex.I • ψ) : ℂ)
  have hb_add_l : ∀ ψ₁ ψ₂ ξ, b (ψ₁ + ψ₂) ξ = b ψ₁ ξ + b ψ₂ ξ := fun ψ₁ ψ₂ ξ ↦ by
    dsimp only [b]
    rw [smul_add, hs_add_r, hs_add_r]
    push_cast
    ring
  have hb_add_r : ∀ ψ ξ₁ ξ₂, b ψ (ξ₁ + ξ₂) = b ψ ξ₁ + b ψ ξ₂ := fun ψ ξ₁ ξ₂ ↦ by
    dsimp only [b]
    rw [hs_add_l, hs_add_l]
    push_cast
    ring
  have hb_smul_l : ∀ (c : ℂ) (ψ ξ : H), b (c • ψ) ξ = starRingEnd ℂ c * b ψ ξ := fun c ψ ξ ↦ by
    dsimp only [b]
    have hI2 : Complex.I • (c • ψ) =
        (-c.im) • ψ + c.re • (Complex.I • ψ) := by
      rw [hc_decomp c ψ, smul_add, smul_comm Complex.I c.re ψ, smul_comm Complex.I c.im,
        smul_smul Complex.I Complex.I ψ, Complex.I_mul_I, neg_one_smul, smul_neg, ← neg_smul]
      abel
    rw [hI2, hc_decomp c ψ, hs_add_r, hs_rsmul_r, hs_rsmul_r, hs_add_r, hs_rsmul_r, hs_rsmul_r]
    apply Complex.ext <;> simp; ring
  have hb_smul_r : ∀ (c : ℂ) (ψ ξ : H), b ψ (c • ξ) = c * b ψ ξ := fun c ψ ξ ↦ by
    dsimp only [b]
    have hs1 : quadPolarReal q (Complex.I • ξ) ψ = -quadPolarReal q ξ (Complex.I • ψ) :=
      hs_I_skew ξ ψ
    have hs2 : quadPolarReal q (Complex.I • ξ) (Complex.I • ψ) = quadPolarReal q ξ ψ := by
      rw [hs_I_skew, smul_smul, Complex.I_mul_I, neg_one_smul, ← neg_one_smul ℝ ψ, hs_rsmul_r]
      ring
    rw [hc_decomp c ξ, hs_add_l, hs_rsmul_l, hs_rsmul_l, hs_add_l, hs_rsmul_l, hs_rsmul_l,
      hs1, hs2]
    apply Complex.ext <;> simp; ring
  have hb_norm : ∀ ψ ξ, ‖b ψ ξ‖ ≤ 2 * ‖ψ‖ * ‖ξ‖ := fun ψ ξ ↦ by
    dsimp only [b]
    have h1 : ‖(quadPolarReal q ξ ψ : ℂ)‖ ≤ ‖ξ‖ * ‖ψ‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hs_norm ξ ψ
    have h2 : ‖Complex.I * (quadPolarReal q ξ (Complex.I • ψ) : ℂ)‖ ≤ ‖ξ‖ * ‖ψ‖ := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have h := hs_norm ξ (Complex.I • ψ)
      rwa [norm_smul, Complex.norm_I, one_mul] at h
    calc ‖(quadPolarReal q ξ ψ : ℂ) + Complex.I * (quadPolarReal q ξ (Complex.I • ψ) : ℂ)‖
        ≤ ‖(quadPolarReal q ξ ψ : ℂ)‖ +
            ‖Complex.I * (quadPolarReal q ξ (Complex.I • ψ) : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖ξ‖ * ‖ψ‖ + ‖ξ‖ * ‖ψ‖ := add_le_add h1 h2
      _ = 2 * ‖ψ‖ * ‖ξ‖ := by ring
  let B : H →L⋆[ℂ] H →L[ℂ] ℂ :=
    (LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) b hb_add_l hb_smul_l hb_add_r
      (fun c ψ ξ ↦ by rw [hb_smul_r, RingHom.id_apply, smul_eq_mul])).mkContinuous₂ 2 hb_norm
  (InnerProductSpace.continuousLinearMapOfBilin B).adjoint

private lemma inner_clmOfBoundedQuad_self {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (q : H → ℝ) (hq_nn : ∀ x, 0 ≤ q x)
    (hq_le : ∀ x, q x ≤ ‖x‖ ^ 2)
    (hq_para : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)
    (hq_smul : ∀ (c : ℂ) (x : H), q (c • x) = ‖c‖ ^ 2 * q x) (ξ : H) :
    ⟪ξ, clmOfBoundedQuad q hq_nn hq_le hq_para hq_smul ξ⟫_ℂ = (q ξ : ℂ) := by
  dsimp only [clmOfBoundedQuad]
  rw [adjoint_inner_right, InnerProductSpace.continuousLinearMapOfBilin_apply]
  have hs := quadPolarReal_properties hq_nn hq_le hq_para hq_smul
  change (quadPolarReal q ξ ξ : ℂ) + Complex.I * (quadPolarReal q ξ (Complex.I • ξ) : ℂ) = (q ξ : ℂ)
  rw [hs.1 ξ, hs.2.2.2.2.2.1 ξ, Complex.ofReal_zero, mul_zero, add_zero]

end Polarization

section AglerDefectMeasure

private lemma adjoint_pow_comp_aglerDefect_two_comp_eq {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) (n : ℕ) :
    (T.adjoint ^ n) ∘L aglerDefect 2 T ∘L (T ^ n) =
      (T.adjoint ^ (n + 2)) ∘L (T ^ (n + 2)) -
        (2 : ℂ) • ((T.adjoint ^ (n + 1)) ∘L (T ^ (n + 1))) + (T.adjoint ^ n) ∘L (T ^ n) := by
  rw [aglerDefect_two, show (2 : ℕ) • (T.adjoint ∘L T) = (2 : ℂ) • (T.adjoint ∘L T) by
    rw [← Nat.cast_smul_eq_nsmul ℂ 2]; rfl]
  simp only [← mul_def, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    one_mul, ← mul_assoc]
  have h2 : T.adjoint ^ n * T.adjoint ^ 2 * T ^ 2 * T ^ n =
      T.adjoint ^ (n + 2) * T ^ (n + 2) := by
    calc T.adjoint ^ n * T.adjoint ^ 2 * T ^ 2 * T ^ n
        = (T.adjoint ^ n * T.adjoint ^ 2) * (T ^ 2 * T ^ n) := by simp only [mul_assoc]
      _ = T.adjoint ^ (n + 2) * T ^ (n + 2) := by rw [← pow_add, ← pow_add, add_comm 2 n]
  have h1 : T.adjoint ^ n * T.adjoint * T * T ^ n = T.adjoint ^ (n + 1) * T ^ (n + 1) := by
    calc T.adjoint ^ n * T.adjoint * T * T ^ n
        = (T.adjoint ^ n * T.adjoint) * (T * T ^ n) := by simp only [mul_assoc]
      _ = T.adjoint ^ (n + 1) * T ^ (n + 1) := by rw [← pow_succ, ← pow_succ']
  rw [h2, h1]

private lemma inner_adjoint_pow_comp_aglerDefect_two_comp_self {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) (n : ℕ) (h : H) :
    ⟪h, ((T.adjoint ^ n) ∘L aglerDefect 2 T ∘L (T ^ n)) h⟫_ℂ =
      ((MomentSequence.secondDiff (fun m ↦ ‖(T ^ m) h‖ ^ 2) n : ℝ) : ℂ) := by
  have hinner : ∀ (k : ℕ) (x : H),
      ⟪x, ((T.adjoint ^ k) ∘L (T ^ k)) x⟫_ℂ = ((‖(T ^ k) x‖ ^ 2 : ℝ) : ℂ) := fun k x ↦ by
    rw [comp_apply, ← adjoint_pow, adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  rw [adjoint_pow_comp_aglerDefect_two_comp_eq]
  simp only [add_apply, sub_apply, smul_apply, inner_add_right, inner_sub_right,
    inner_smul_right, hinner, MomentSequence.secondDiff_apply]
  push_cast
  ring

private lemma secondDiff_norm_sq_le {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (n : ℕ) (h : H) :
    MomentSequence.secondDiff (fun m ↦ ‖(T ^ m) h‖ ^ 2) n ≤
      (‖aglerDefect 2 T‖ * ‖h‖ ^ 2) * (‖T‖ ^ 2) ^ n := by
  let A : H →L[ℂ] H := (T.adjoint ^ n) ∘L aglerDefect 2 T ∘L (T ^ n)
  have hre : MomentSequence.secondDiff (fun m ↦ ‖(T ^ m) h‖ ^ 2) n = (⟪h, A h⟫_ℂ).re := by
    have heq := inner_adjoint_pow_comp_aglerDefect_two_comp_self T n h
    exact (Complex.ofReal_re _).symm.trans (congrArg Complex.re heq).symm
  have hAnorm : ‖A‖ ≤ ‖aglerDefect 2 T‖ * (‖T‖ ^ 2) ^ n := by
    have hadj : ‖T.adjoint ^ n‖ = ‖T ^ n‖ := by
      rw [← adjoint_pow, LinearIsometryEquiv.norm_map]
    have hpow_all : ∀ m : ℕ, ‖T ^ m‖ ≤ ‖T‖ ^ m := fun m ↦ by
      induction m with
      | zero => simpa [pow_zero] using opNorm_le_bound (1 : H →L[ℂ] H) zero_le_one fun x ↦ by simp
      | succ k ih =>
        rw [pow_succ, pow_succ]
        exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
    have hpow : ‖T ^ n‖ ≤ ‖T‖ ^ n := hpow_all n
    calc ‖A‖ ≤ ‖T.adjoint ^ n‖ * ‖aglerDefect 2 T ∘L (T ^ n)‖ := opNorm_comp_le _ _
      _ ≤ ‖T.adjoint ^ n‖ * (‖aglerDefect 2 T‖ * ‖T ^ n‖) :=
          mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ ‖T‖ ^ n * (‖aglerDefect 2 T‖ * ‖T‖ ^ n) :=
          mul_le_mul (hadj ▸ hpow) (mul_le_mul_of_nonneg_left hpow (norm_nonneg _))
            (by positivity) (by positivity)
      _ = ‖aglerDefect 2 T‖ * (‖T‖ ^ 2) ^ n := by ring
  rw [hre]
  calc (⟪h, A h⟫_ℂ).re
      ≤ ‖⟪h, A h⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖h‖ * ‖A h‖ := norm_inner_le_norm _ _
    _ ≤ ‖h‖ * (‖A‖ * ‖h‖) := mul_le_mul_of_nonneg_left (A.le_opNorm h) (norm_nonneg h)
    _ = ‖A‖ * ‖h‖ ^ 2 := by ring
    _ ≤ (‖aglerDefect 2 T‖ * (‖T‖ ^ 2) ^ n) * ‖h‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hAnorm (sq_nonneg _)
    _ = (‖aglerDefect 2 T‖ * ‖h‖ ^ 2) * (‖T‖ ^ 2) ^ n := by ring

private lemma secondDiff_norm_sq_para {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (n : ℕ) (x y : H) :
    MomentSequence.secondDiff (fun m ↦ ‖(T ^ m) (x + y)‖ ^ 2) n +
        MomentSequence.secondDiff (fun m ↦ ‖(T ^ m) (x - y)‖ ^ 2) n =
      2 * MomentSequence.secondDiff (fun m ↦ ‖(T ^ m) x‖ ^ 2) n +
        2 * MomentSequence.secondDiff (fun m ↦ ‖(T ^ m) y‖ ^ 2) n := by
  let A : H →L[ℂ] H := (T.adjoint ^ n) ∘L aglerDefect 2 T ∘L (T ^ n)
  have hid : ⟪x + y, A (x + y)⟫_ℂ + ⟪x - y, A (x - y)⟫_ℂ = 2 * ⟪x, A x⟫_ℂ + 2 * ⟪y, A y⟫_ℂ := by
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
    ring
  have hre := congrArg Complex.re hid
  simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    sub_zero] at hre
  simp only [A, inner_adjoint_pow_comp_aglerDefect_two_comp_self, Complex.ofReal_re] at hre
  exact hre

private lemma secondDiff_norm_sq_smul {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (n : ℕ) (c : ℂ) (x : H) :
    MomentSequence.secondDiff (fun m ↦ ‖(T ^ m) (c • x)‖ ^ 2) n =
      ‖c‖ ^ 2 * MomentSequence.secondDiff (fun m ↦ ‖(T ^ m) x‖ ^ 2) n := by
  simp only [MomentSequence.secondDiff_apply, map_smul, norm_smul, mul_pow]
  ring

private lemma memL1_nnreal_pow {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : SemispectralMeasure ℝ≥0 H} (hsupp : M.HasCompactSupport) (n : ℕ) :
    MemL1 M (fun x : ℝ≥0 ↦ (x : ℂ) ^ n) := by
  have hcont : Continuous (fun x : ℝ≥0 ↦ (x : ℂ) ^ n) :=
    (Complex.continuous_ofReal.comp NNReal.continuous_coe).pow n
  exact memL1_of_continuous_of_hasCompactSupport hsupp hcont.measurable hcont

private lemma integral_diag_pow_eq_secondDiff {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} {M : SemispectralMeasure ℝ≥0 H}
    (hsupp : M.HasCompactSupport)
    (hmom : ∀ n : ℕ, (T.adjoint ^ n) ∘L aglerDefect 2 T ∘L (T ^ n) =
      integral M (fun x : ℝ≥0 ↦ (x : ℂ) ^ n))
    (n : ℕ) (h : H) :
    ∫ x : ℝ≥0, (x : ℝ) ^ n ∂(M.diag h) =
      MomentSequence.secondDiff (fun m ↦ ‖(T ^ m) h‖ ^ 2) n := by
  have hL1 : MemL1 M (fun x : ℝ≥0 ↦ (x : ℂ) ^ n) := memL1_nnreal_pow hsupp n
  have h1 : ⟪h, ((T.adjoint ^ n) ∘L aglerDefect 2 T ∘L (T ^ n)) h⟫_ℂ =
      ∫ x : ℝ≥0, (x : ℂ) ^ n ∂(M.diag h) := by
    rw [hmom n, inner_integral_self M hL1 h]
  have hfun : (fun x : ℝ≥0 ↦ (x : ℂ) ^ n) = fun x : ℝ≥0 ↦ (((x : ℝ) ^ n : ℝ) : ℂ) := by
    ext x; push_cast; rfl
  rw [inner_adjoint_pow_comp_aglerDefect_two_comp_self, hfun, integral_complex_ofReal] at h1
  exact Complex.ofReal_injective h1.symm

private lemma exists_aglerDefectMeasure_aux {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : T.IsCPD) :
    ∃ M : SemispectralMeasure ℝ≥0 H,
      M.IsSupportedIn (Set.Icc 0 ⟨‖T‖ ^ 2, sq_nonneg ‖T‖⟩) ∧
      M.HasCompactSupport ∧
      ∀ n : ℕ, (T.adjoint ^ n) ∘L aglerDefect 2 T ∘L (T ^ n) =
        integral M (fun x : ℝ≥0 ↦ (x : ℂ) ^ n) := by
  have hstieltjes : ∀ h : H,
      MomentSequence.IsStieltjesMomentSeq (MomentSequence.secondDiff (fun m ↦ ‖(T ^ m) h‖ ^ 2)) :=
    fun h ↦ by
      rw [MomentSequence.isStieltjesMomentSeq_iff_isPDSeq]
      refine ⟨(MomentSequence.isCPDSeq_iff_isPDSeq_secondDiff _).mp (hT.isCPDSeq h), ?_⟩
      have hshift : (fun n : ℕ ↦ MomentSequence.secondDiff (fun m ↦ ‖(T ^ m) h‖ ^ 2) (n + 1)) =
          MomentSequence.secondDiff (fun m ↦ ‖(T ^ m) (T h)‖ ^ 2) := by
        ext n
        simp only [MomentSequence.secondDiff_apply]
        have hp : ∀ k : ℕ, (T ^ (k + 1)) h = (T ^ k) (T h) := fun k ↦ by
          rw [pow_succ T k, mul_apply_eq_comp]
        rw [hp (n + 2), hp (n + 1), hp n]
      rw [hshift]
      exact (MomentSequence.isCPDSeq_iff_isPDSeq_secondDiff _).mp (hT.isCPDSeq (T h))
  choose μ hμ_fin hμ_mom using fun h ↦ (MomentSequence.isStieltjesMomentSeq_iff _).mp (hstieltjes h)
  let R_T : ℝ≥0 := ⟨‖T‖ ^ 2, sq_nonneg ‖T‖⟩
  let S_T : Set ℝ≥0 := Set.Icc 0 R_T
  have hμ_supp : ∀ h : H, μ h S_Tᶜ = 0 := fun h ↦ by
    let _ := hμ_fin h
    refine MomentSequence.measure_Icc_compl_eq_zero_of_integral_pow_le
      (C := ‖aglerDefect 2 T‖ * ‖h‖ ^ 2) (R := R_T) fun n ↦ ⟨(hμ_mom h n).1, ?_⟩
    rw [(hμ_mom h n).2]
    exact secondDiff_norm_sq_le T n h
  let C_op : ℝ := ‖aglerDefect 2 T‖ + 1
  have hC_pos : 0 < C_op := by positivity
  have hμ_univ_le : ∀ h : H, (μ h).real Set.univ ≤ C_op * ‖h‖ ^ 2 := fun h ↦ by
    let _ := hμ_fin h
    have h0 := (hμ_mom h 0).2
    simp only [pow_zero, MeasureTheory.integral_const, smul_eq_mul, mul_one] at h0
    rw [h0]
    have hle := secondDiff_norm_sq_le T 0 h
    simp only [pow_zero, mul_one] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (by dsimp only [C_op]; linarith) (sq_nonneg ‖h‖))
  have hμ_para : ∀ x y : H, μ (x + y) + μ (x - y) = (μ x + μ x) + (μ y + μ y) := fun x y ↦ by
    let _ := hμ_fin (x + y)
    let _ := hμ_fin (x - y)
    let _ := hμ_fin x
    let _ := hμ_fin y
    have hs1 : (μ (x + y) + μ (x - y)) S_Tᶜ = 0 := by simp [hμ_supp]
    have hs2 : ((μ x + μ x) + (μ y + μ y)) S_Tᶜ = 0 := by simp [hμ_supp]
    refine MeasureTheory.Measure.ext_of_forall_integral_pow_eq_of_support_nnreal isCompact_Icc
      hs1 hs2 fun n ↦ ?_
    rw [integral_add_measure (hμ_mom (x + y) n).1 (hμ_mom (x - y) n).1,
      integral_add_measure ((hμ_mom x n).1.add_measure (hμ_mom x n).1)
        ((hμ_mom y n).1.add_measure (hμ_mom y n).1),
      integral_add_measure (hμ_mom x n).1 (hμ_mom x n).1,
      integral_add_measure (hμ_mom y n).1 (hμ_mom y n).1,
      (hμ_mom (x + y) n).2, (hμ_mom (x - y) n).2, (hμ_mom x n).2, (hμ_mom y n).2]
    simpa only [two_mul] using secondDiff_norm_sq_para T n x y
  have hμ_smul : ∀ (c : ℂ) (x : H), μ (c • x) = (Real.toNNReal (‖c‖ ^ 2) : ℝ≥0) • μ x :=
    fun c x ↦ by
      let _ := hμ_fin (c • x)
      let _ := hμ_fin x
      let a : ℝ≥0 := Real.toNNReal (‖c‖ ^ 2)
      have hs1 : μ (c • x) S_Tᶜ = 0 := hμ_supp (c • x)
      have hs2 : (a • μ x) S_Tᶜ = 0 := by simp [hμ_supp x]
      refine MeasureTheory.Measure.ext_of_forall_integral_pow_eq_of_support_nnreal isCompact_Icc
        hs1 hs2 fun n ↦ ?_
      rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
        (hμ_mom (c • x) n).2, (hμ_mom x n).2, Real.coe_toNNReal _ (sq_nonneg ‖c‖)]
      exact secondDiff_norm_sq_smul T n c x
  let q : Set ℝ≥0 → H → ℝ := fun Δ x ↦ (μ x).real Δ / C_op
  have hq_nn : ∀ Δ x, 0 ≤ q Δ x := fun _ _ ↦ div_nonneg measureReal_nonneg hC_pos.le
  have hq_le : ∀ Δ x, q Δ x ≤ ‖x‖ ^ 2 := fun Δ x ↦ by
    let _ := hμ_fin x
    have h1 : (μ x).real Δ ≤ (μ x).real Set.univ := measureReal_mono (Set.subset_univ Δ)
    have h2 : (μ x).real Δ ≤ C_op * ‖x‖ ^ 2 := h1.trans (hμ_univ_le x)
    exact (div_le_iff₀ hC_pos).mpr (by linarith)
  have hq_para : ∀ Δ x y, q Δ (x + y) + q Δ (x - y) = 2 * q Δ x + 2 * q Δ y := fun Δ x y ↦ by
    let _ := hμ_fin (x + y)
    let _ := hμ_fin (x - y)
    let _ := hμ_fin x
    let _ := hμ_fin y
    have heq := congrArg (fun ν : Measure ℝ≥0 ↦ ν.real Δ) (hμ_para x y)
    simp only [measureReal_def, FunLike.coe_add, Pi.add_apply] at heq
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at heq
    dsimp only [q]
    simp only [measureReal_def]
    field_simp [hC_pos.ne']
    linarith
  have hq_smul : ∀ Δ (c : ℂ) (x : H), q Δ (c • x) = ‖c‖ ^ 2 * q Δ x := fun Δ c x ↦ by
    let _ := hμ_fin x
    have heq := congrArg (fun ν : Measure ℝ≥0 ↦ ν.real Δ) (hμ_smul c x)
    rw [measureReal_nnreal_smul_apply, Real.coe_toNNReal _ (sq_nonneg ‖c‖)] at heq
    dsimp only [q]
    rw [heq]
    ring
  let M : SemispectralMeasure ℝ≥0 H :=
    { op := fun Δ _ ↦ (C_op : ℂ) • clmOfBoundedQuad (q Δ) (hq_nn Δ) (hq_le Δ)
        (hq_para Δ) (hq_smul Δ)
      diag := μ
      diag_finite := hμ_fin
      inner_op := fun Δ _ ξ ↦ by
        rw [smul_apply, inner_smul_right, inner_clmOfBoundedQuad_self]
        dsimp only [q]
        rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hC_pos.ne', measureReal_def] }
  have hM_supp : M.IsSupportedIn S_T := (M.isSupportedIn_iff S_T).mpr hμ_supp
  have hM_comp : M.HasCompactSupport :=
    (M.hasCompactSupport_iff).mpr ⟨S_T, isCompact_Icc, hM_supp⟩
  have hM_mom : ∀ n : ℕ, (T.adjoint ^ n) ∘L aglerDefect 2 T ∘L (T ^ n) =
      integral M (fun x : ℝ≥0 ↦ (x : ℂ) ^ n) := fun n ↦ by
    have hL1 : MemL1 M (fun x : ℝ≥0 ↦ (x : ℂ) ^ n) := memL1_nnreal_pow hM_comp n
    refine eq_integral_of_inner_self M hL1 fun ξ ↦ ?_
    rw [inner_adjoint_pow_comp_aglerDefect_two_comp_self]
    have hfun : (fun x : ℝ≥0 ↦ (x : ℂ) ^ n) = fun x : ℝ≥0 ↦ (((x : ℝ) ^ n : ℝ) : ℂ) := by
      ext x; push_cast; rfl
    rw [hfun, integral_complex_ofReal]
    exact congrArg Complex.ofReal ((hμ_mom ξ n).2.symm)
  exact ⟨M, hM_supp, hM_comp, hM_mom⟩

/-- Characterization of conditionally positive definite operators via existence of a compactly
supported semispectral measure on `ℝ≥0` representing `(T†)^n B₂(T) T^n`. -/
theorem isCPD_iff_exists_semispectralMeasure_aglerDefect {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) :
    T.IsCPD ↔ ∃ M : SemispectralMeasure ℝ≥0 H, M.HasCompactSupport ∧
      ∀ n : ℕ, (T.adjoint ^ n) ∘L aglerDefect 2 T ∘L (T ^ n) =
        integral M (fun x : ℝ≥0 ↦ (x : ℂ) ^ n) := by
  constructor
  · intro hT
    obtain ⟨M, _, hM_comp, hM_mom⟩ := exists_aglerDefectMeasure_aux hT
    exact ⟨M, hM_comp, hM_mom⟩
  · rintro ⟨M, hM_comp, hM_mom⟩ h
    rw [MomentSequence.isCPDSeq_iff_isPDSeq_secondDiff]
    have hst : MomentSequence.IsStieltjesMomentSeq
        (MomentSequence.secondDiff (fun m ↦ ‖(T ^ m) h‖ ^ 2)) := by
      rw [MomentSequence.isStieltjesMomentSeq_iff]
      refine ⟨M.diag h, M.diag_finite h, fun n ↦ ⟨?_, ?_⟩⟩
      · have hL1 := (memL1_nnreal_pow hM_comp n).integrable h
        refine hL1.re.congr (ae_of_all _ fun t ↦ ?_)
        change RCLike.re ((t : ℂ) ^ n) = (t : ℝ) ^ n
        rw [RCLike.re_eq_complex_re,
          show ((t : ℝ≥0) : ℂ) ^ n = Complex.ofReal ((t : ℝ) ^ n) by push_cast; rfl,
          Complex.ofReal_re]
      · exact integral_diag_pow_eq_secondDiff hM_comp hM_mom n h
    exact ((MomentSequence.isStieltjesMomentSeq_iff_isPDSeq _).mp hst).1

/-- Uniqueness of the compactly supported semispectral measure on `ℝ≥0` representing
`(T†)^n B₂(T) T^n`. -/
theorem semispectralMeasure_aglerDefect_eq_of_moments {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}
    {M₁ M₂ : SemispectralMeasure ℝ≥0 H} (h₁ : M₁.HasCompactSupport)
    (h₂ : M₂.HasCompactSupport)
    (hm₁ : ∀ n : ℕ, (T.adjoint ^ n) ∘L aglerDefect 2 T ∘L (T ^ n) =
      integral M₁ (fun x : ℝ≥0 ↦ (x : ℂ) ^ n))
    (hm₂ : ∀ n : ℕ, (T.adjoint ^ n) ∘L aglerDefect 2 T ∘L (T ^ n) =
      integral M₂ (fun x : ℝ≥0 ↦ (x : ℂ) ^ n)) :
    M₁ = M₂ := by
  refine SemispectralMeasure.ext_of_diag fun ξ ↦ ?_
  obtain ⟨K₁, hK₁c, hK₁s⟩ := (SemispectralMeasure.hasCompactSupport_iff M₁).mp h₁
  obtain ⟨K₂, hK₂c, hK₂s⟩ := (SemispectralMeasure.hasCompactSupport_iff M₂).mp h₂
  let K : Set ℝ≥0 := K₁ ∪ K₂
  have hKc : IsCompact K := hK₁c.union hK₂c
  have hμ₁ : M₁.diag ξ Kᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr Set.subset_union_left)
      ((M₁.isSupportedIn_iff K₁).mp hK₁s ξ)
  have hμ₂ : M₂.diag ξ Kᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr Set.subset_union_right)
      ((M₂.isSupportedIn_iff K₂).mp hK₂s ξ)
  refine MeasureTheory.Measure.ext_of_forall_integral_pow_eq_of_support_nnreal
    hKc hμ₁ hμ₂ fun n ↦ ?_
  rw [integral_diag_pow_eq_secondDiff h₁ hm₁ n ξ, integral_diag_pow_eq_secondDiff h₂ hm₂ n ξ]

/-- Existence and uniqueness of the compactly supported defect semispectral measure associated to
a conditionally positive definite operator `T`. -/
theorem IsCPD.existsUnique_aglerDefect_measure {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : T.IsCPD) :
    ∃! M : SemispectralMeasure ℝ≥0 H, M.HasCompactSupport ∧
      ∀ n : ℕ, (T.adjoint ^ n) ∘L aglerDefect 2 T ∘L (T ^ n) =
        integral M (fun x : ℝ≥0 ↦ (x : ℂ) ^ n) := by
  obtain ⟨M, _, hM_comp, hM_mom⟩ := exists_aglerDefectMeasure_aux hT
  refine ⟨M, ⟨hM_comp, hM_mom⟩, ?_⟩
  rintro M' ⟨hM'_comp, hM'_mom⟩
  exact semispectralMeasure_aglerDefect_eq_of_moments hM'_comp hM_comp hM'_mom hM_mom

/-- The canonical compactly supported semispectral measure `M` on `ℝ≥0` associated to a
conditionally positive definite operator `T`, representing `(T†)^n B₂(T) T^n = ∫ x^n dM(x)`. -/
def IsCPD.aglerDefectMeasure {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (hT : T.IsCPD) : SemispectralMeasure ℝ≥0 H :=
  hT.existsUnique_aglerDefect_measure.choose

/-- The canonical defect semispectral measure `hT.aglerDefectMeasure` has compact support in
`ℝ≥0`. -/
theorem IsCPD.hasCompactSupport_aglerDefectMeasure {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : T.IsCPD) :
    hT.aglerDefectMeasure.HasCompactSupport :=
  hT.existsUnique_aglerDefect_measure.choose_spec.1.1

/-- The canonical defect semispectral measure `hT.aglerDefectMeasure` satisfies the moment
identities `(T†)^n B₂(T) T^n = ∫ x^n dM(x)` for all `n : ℕ`. -/
theorem IsCPD.adjoint_pow_comp_aglerDefect_two_comp_eq_integral {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : T.IsCPD) (n : ℕ) :
    (T.adjoint ^ n) ∘L aglerDefect 2 T ∘L (T ^ n) =
      integral hT.aglerDefectMeasure (fun x : ℝ≥0 ↦ (x : ℂ) ^ n) :=
  hT.existsUnique_aglerDefect_measure.choose_spec.1.2 n

/-- The canonical defect semispectral measure `hT.aglerDefectMeasure` is supported in
`Set.Icc 0 ⟨‖T‖ ^ 2, sq_nonneg ‖T‖⟩`. -/
theorem IsCPD.isSupportedIn_aglerDefectMeasure {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : T.IsCPD) :
    hT.aglerDefectMeasure.IsSupportedIn (Set.Icc 0 ⟨‖T‖ ^ 2, sq_nonneg ‖T‖⟩) := by
  obtain ⟨M, hM_supp, hM_comp, hM_mom⟩ := exists_aglerDefectMeasure_aux hT
  have heq : hT.aglerDefectMeasure = M :=
    semispectralMeasure_aglerDefect_eq_of_moments hT.hasCompactSupport_aglerDefectMeasure hM_comp
      hT.adjoint_pow_comp_aglerDefect_two_comp_eq_integral hM_mom
  rwa [heq]

end AglerDefectMeasure

/-! ### Section 3: Lévy–Khintchine Representing Triplet `(B, C, F)` -/

section LevyKhintchine

private lemma memL1_dirac {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (x₀ : ℝ≥0) (A : H →L[ℂ] H) (hA : A.IsPositive)
    {f : ℝ≥0 → ℂ} (hf : Measurable f) :
    MemL1 (SemispectralMeasure.dirac x₀ A hA) f := by
  rw [memL1_iff]
  refine ⟨hf, fun ξ ↦ ?_⟩
  rw [SemispectralMeasure.dirac_diag]
  exact (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

private lemma integral_dirac {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (x₀ : ℝ≥0) (A : H →L[ℂ] H) (hA : A.IsPositive)
    {f : ℝ≥0 → ℂ} (hf : Measurable f) :
    integral (SemispectralMeasure.dirac x₀ A hA) f = f x₀ • A := by
  symm
  refine eq_integral_of_inner_self (SemispectralMeasure.dirac x₀ A hA)
    (memL1_dirac x₀ A hA hf) fun ξ ↦ ?_
  rw [smul_apply, inner_smul_right, SemispectralMeasure.dirac_diag, integral_smul_measure]
  have hnn : 0 ≤ (⟪ξ, A ξ⟫_ℂ).re := hA.re_inner_nonneg_right ξ
  have hre : ((⟪ξ, A ξ⟫_ℂ).re : ℂ) = ⟪ξ, A ξ⟫_ℂ :=
    RCLike.conj_eq_iff_re.mp ((inner_conj_symm _ _).trans (hA.isSymmetric ξ ξ))
  rw [ENNReal.toReal_ofReal hnn, MeasureTheory.integral_dirac' f x₀ hf.stronglyMeasurable,
    Complex.real_smul, hre, mul_comm]

private lemma integral_add_semispectral {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (F G : SemispectralMeasure ℝ≥0 H) {f : ℝ≥0 → ℂ}
    (hf : MemL1 F f) (hg : MemL1 G f) :
    integral (F + G) f = integral F f + integral G f := by
  have hadd : MemL1 (F + G) f :=
    (memL1_iff _ _).mpr ⟨hf.measurable, fun ξ ↦ by
      rw [SemispectralMeasure.add_diag]
      exact (hf.integrable ξ).add_measure (hg.integrable ξ)⟩
  symm
  refine eq_integral_of_inner_self (F + G) hadd fun ξ ↦ ?_
  rw [add_apply, inner_add_right, inner_integral_self F hf ξ, inner_integral_self G hg ξ,
    SemispectralMeasure.add_diag, integral_add_measure (hf.integrable ξ) (hg.integrable ξ)]

private lemma memL1_cpdPolyQ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {F : SemispectralMeasure ℝ≥0 H} (hF : F.HasCompactSupport) (n : ℕ) :
    MemL1 F (fun x : ℝ≥0 ↦ Complex.ofReal ((MomentSequence.cpdPolyQ n).eval (x : ℝ))) := by
  have hcont : Continuous
      (fun x : ℝ≥0 ↦ Complex.ofReal ((MomentSequence.cpdPolyQ n).eval (x : ℝ))) :=
    Complex.continuous_ofReal.comp
      ((MomentSequence.cpdPolyQ n).continuous.comp NNReal.continuous_coe)
  exact memL1_of_continuous_of_hasCompactSupport hF hcont.measurable hcont

private lemma cpdPolyQ_eval_one (n : ℕ) :
    (MomentSequence.cpdPolyQ n).eval (1 : ℝ) = ((n : ℝ) ^ 2 - (n : ℝ)) / 2 := by
  induction n using Nat.strongRecOn with | ind n ih =>
    rcases n with _ | _ | n
    · simp
    · simp
    · have ih1 := ih (n + 1) (by omega)
      have ih0 := ih n (by omega)
      have hsec := MomentSequence.secondDiff_cpdPolyQ n (1 : ℝ)
      rw [one_pow, ih1, ih0] at hsec
      have hcast : (n + 1 + 1 : ℕ) = n + 2 := rfl
      rw [hcast]
      push_cast at hsec ⊢
      linarith

private lemma integral_cpdPolyQ_add_eq {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} {M : SemispectralMeasure ℝ≥0 H}
    (hM_comp : M.HasCompactSupport)
    (hM_mom : ∀ n : ℕ, (T.adjoint ^ n) ∘L aglerDefect 2 T ∘L (T ^ n) =
      integral M (fun x : ℝ≥0 ↦ (x : ℂ) ^ n)) (n : ℕ) :
    (T.adjoint ^ n) ∘L (T ^ n) = 1 + (n : ℂ) • (T.adjoint ∘L T - 1) +
      integral M (fun x : ℝ≥0 ↦ Complex.ofReal ((MomentSequence.cpdPolyQ n).eval (x : ℝ))) := by
  induction n using Nat.strongRecOn with | ind n ih =>
    rcases n with _ | _ | n
    · simp [one_def]
    · simp
    · have ih1 := ih (n + 1) (by omega)
      have ih0 := ih n (by omega)
      have hsec := hM_mom n
      rw [adjoint_pow_comp_aglerDefect_two_comp_eq] at hsec
      have hop : (T.adjoint ^ (n + 2)) ∘L (T ^ (n + 2)) =
          (2 : ℂ) • ((T.adjoint ^ (n + 1)) ∘L (T ^ (n + 1))) - (T.adjoint ^ n) ∘L (T ^ n) +
            integral M (fun x : ℝ≥0 ↦ (x : ℂ) ^ n) := by
        rw [← hsec]; abel
      rw [hop, ih1, ih0]
      let q : ℕ → ℝ≥0 → ℂ := fun k x ↦ Complex.ofReal ((MomentSequence.cpdPolyQ k).eval (x : ℝ))
      let p : ℝ≥0 → ℂ := fun x ↦ (x : ℂ) ^ n
      have hq1 : MemL1 M (q (n + 1)) := memL1_cpdPolyQ hM_comp (n + 1)
      have hq0 : MemL1 M (q n) := memL1_cpdPolyQ hM_comp n
      have hp : MemL1 M p := memL1_nnreal_pow hM_comp n
      have hint_comb : (2 : ℂ) • integral M (q (n + 1)) - integral M (q n) + integral M p =
          integral M (q (n + 2)) := by
        rw [← integral_smul M (2 : ℂ) hq1, ← integral_sub M (hq1.smul (2 : ℂ)) hq0,
          ← integral_add M ((hq1.smul (2 : ℂ)).sub hq0) hp]
        congr 1
        ext x
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, q, p]
        have hsd := MomentSequence.secondDiff_cpdPolyQ n (x : ℝ)
        have hsdC := congrArg Complex.ofReal hsd
        push_cast at hsdC
        rw [← hsdC]
        ring
      have hlin : (2 : ℂ) • (1 + ((n + 1 : ℕ) : ℂ) • (T.adjoint ∘L T - 1)) -
            (1 + (n : ℂ) • (T.adjoint ∘L T - 1)) =
          1 + ((n + 2 : ℕ) : ℂ) • (T.adjoint ∘L T - 1) := by
        push_cast
        module
      calc (2 : ℂ) • (1 + ((n + 1 : ℕ) : ℂ) • (T.adjoint ∘L T - 1) + integral M (q (n + 1))) -
            (1 + (n : ℂ) • (T.adjoint ∘L T - 1) + integral M (q n)) + integral M p
          = ((2 : ℂ) • (1 + ((n + 1 : ℕ) : ℂ) • (T.adjoint ∘L T - 1)) -
              (1 + (n : ℂ) • (T.adjoint ∘L T - 1))) +
              ((2 : ℂ) • integral M (q (n + 1)) - integral M (q n) + integral M p) := by
            simp only [smul_add]; abel
        _ = 1 + ((n + 2 : ℕ) : ℂ) • (T.adjoint ∘L T - 1) + integral M (q (n + 2)) := by
            rw [hlin, hint_comb]

private def restrictComplOne {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : SemispectralMeasure ℝ≥0 H) : SemispectralMeasure ℝ≥0 H where
  op Δ hΔ := M.op (Δ \ {1}) (hΔ.diff (measurableSet_singleton 1))
  diag ξ := (M.diag ξ).restrict ({1}ᶜ)
  diag_finite ξ := inferInstance
  inner_op Δ hΔ ξ := by
    rw [M.inner_op, Measure.restrict_apply hΔ, Set.sdiff_eq_compl_inter, Set.inter_comm]

private lemma restrictComplOne_hasCompactSupport {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : SemispectralMeasure ℝ≥0 H}
    (hM : M.HasCompactSupport) : (restrictComplOne M).HasCompactSupport := by
  obtain ⟨K, hKc, hKs⟩ := (SemispectralMeasure.hasCompactSupport_iff M).mp hM
  refine (SemispectralMeasure.hasCompactSupport_iff _).mpr
    ⟨K, hKc, ((restrictComplOne M).isSupportedIn_iff K).mpr fun ξ ↦ ?_⟩
  change ((M.diag ξ).restrict {1}ᶜ) Kᶜ = 0
  exact measure_mono_null (fun _ hx ↦ hx) (le_antisymm
    ((Measure.restrict_apply_le _ _).trans ((M.isSupportedIn_iff K).mp hKs ξ).le) bot_le)

private lemma restrictComplOne_op_singleton_one {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : SemispectralMeasure ℝ≥0 H) :
    (restrictComplOne M).op {1} (measurableSet_singleton 1) = 0 := by
  change M.op ({1} \ {1}) _ = 0
  rw [M.op_congr (Set.sdiff_self : ({1} : Set ℝ≥0) \ {1} = ∅) _ MeasurableSet.empty, M.op_empty]

/-- **Lévy–Khintchine representing triplet** `(B, C, F)` of a conditionally positive definite
operator `T : H →L[ℂ] H`, consisting of a self-adjoint operator `B`, a positive operator `C`, and
a compactly supported semispectral measure `F` on `ℝ≥0` assigning zero mass to `{1}` such that
`(T†)^n T^n = 1 + n • B + n^2 • C + ∫ Q_n(x) dF(x)` for all `n : ℕ`. -/
@[ext]
structure CPDRepresentingTriplet {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) where
  /-- The linear-term self-adjoint operator `B`. -/
  B : H →L[ℂ] H
  /-- The quadratic-term positive operator `C`. -/
  C : H →L[ℂ] H
  /-- The compactly supported semispectral measure `F` on `ℝ≥0` with `F({1}) = 0`. -/
  F : SemispectralMeasure ℝ≥0 H
  /-- Self-adjointness of `B`. -/
  isSelfAdjoint_B : IsSelfAdjoint B
  /-- Positivity of `C`. -/
  isPositive_C : C.IsPositive
  /-- Compact support of `F` in `ℝ≥0`. -/
  hasCompactSupport_F : F.HasCompactSupport
  /-- Vanishing of `F` on `{1}`. -/
  op_F_singleton_one : F.op {1} (measurableSet_singleton 1) = 0
  /-- Moment representation for `(T†)^n T^n` in terms of `(B, C, F)` and `cpdPolyQ`. -/
  moment_eq : ∀ n : ℕ, (T.adjoint ^ n) ∘L (T ^ n) =
    1 + (n : ℂ) • B + ((n : ℂ) ^ 2) • C +
      integral F (fun x : ℝ≥0 ↦ Complex.ofReal ((MomentSequence.cpdPolyQ n).eval (x : ℝ)))

private def representingTripletOfMeasure {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}
    {M : SemispectralMeasure ℝ≥0 H} (hM_comp : M.HasCompactSupport)
    (hM_mom : ∀ n : ℕ, (T.adjoint ^ n) ∘L aglerDefect 2 T ∘L (T ^ n) =
      integral M (fun x : ℝ≥0 ↦ (x : ℂ) ^ n)) : CPDRepresentingTriplet T :=
  let C : H →L[ℂ] H := (1 / 2 : ℂ) • M.op {1} (measurableSet_singleton 1)
  let B : H →L[ℂ] H := (T.adjoint ∘L T - 1) - C
  let F : SemispectralMeasure ℝ≥0 H := restrictComplOne M
  have hC_pos : C.IsPositive :=
    (M.isPositive_op {1} (measurableSet_singleton 1)).smul_of_nonneg
      (Complex.le_def.mpr ⟨by norm_num, by norm_num⟩)
  have hB_sa : IsSelfAdjoint B :=
    ((isPositive_adjoint_comp_self T).isSelfAdjoint.sub (IsSelfAdjoint.one _)).sub
      hC_pos.isSelfAdjoint
  have hF_comp : F.HasCompactSupport := restrictComplOne_hasCompactSupport hM_comp
  have hF_one : F.op {1} (measurableSet_singleton 1) = 0 := restrictComplOne_op_singleton_one M
  have h2C_eq : (2 : ℂ) • C = M.op {1} (measurableSet_singleton 1) := by
    dsimp only [C]
    rw [smul_smul]
    norm_num
  have h2C_pos : ((2 : ℂ) • C).IsPositive :=
    h2C_eq ▸ M.isPositive_op {1} (measurableSet_singleton 1)
  have hM_split : M = F + SemispectralMeasure.dirac 1 ((2 : ℂ) • C) h2C_pos := by
    refine SemispectralMeasure.ext fun Δ hΔ ↦ ?_
    rw [SemispectralMeasure.add_op]
    by_cases h1 : (1 : ℝ≥0) ∈ Δ
    · rw [SemispectralMeasure.dirac_op_of_mem _ hΔ h1, h2C_eq]
      change M.op Δ hΔ = M.op (Δ \ {1}) (hΔ.diff (measurableSet_singleton 1)) +
        M.op {1} (measurableSet_singleton 1)
      rw [M.op_diff (Set.singleton_subset_iff.mpr h1) (measurableSet_singleton 1) hΔ]
      abel
    · rw [SemispectralMeasure.dirac_op_of_notMem _ hΔ h1, add_zero]
      change M.op Δ hΔ = M.op (Δ \ {1}) (hΔ.diff (measurableSet_singleton 1))
      exact M.op_congr (Set.sdiff_singleton_eq_self h1).symm hΔ _
  { B := B
    C := C
    F := F
    isSelfAdjoint_B := hB_sa
    isPositive_C := hC_pos
    hasCompactSupport_F := hF_comp
    op_F_singleton_one := hF_one
    moment_eq := fun n ↦ by
      rw [integral_cpdPolyQ_add_eq hM_comp hM_mom n]
      let f : ℝ≥0 → ℂ := fun x ↦ Complex.ofReal ((MomentSequence.cpdPolyQ n).eval (x : ℝ))
      have hf_meas : Measurable f :=
        (Complex.continuous_ofReal.comp
          ((MomentSequence.cpdPolyQ n).continuous.comp NNReal.continuous_coe)).measurable
      have hf_F : MemL1 F f := memL1_cpdPolyQ hF_comp n
      have hf_D : MemL1 (SemispectralMeasure.dirac 1 ((2 : ℂ) • C) h2C_pos) f :=
        memL1_dirac 1 ((2 : ℂ) • C) h2C_pos hf_meas
      have hM_int : integral M f = integral F f + f 1 • ((2 : ℂ) • C) := by
        rw [hM_split, integral_add_semispectral F _ hf_F hf_D,
          integral_dirac 1 ((2 : ℂ) • C) h2C_pos hf_meas]
      have hf1 : f 1 = (((n : ℂ) ^ 2 - (n : ℂ)) / 2) := by
        dsimp only [f]
        change Complex.ofReal ((MomentSequence.cpdPolyQ n).eval (1 : ℝ)) = _
        rw [cpdPolyQ_eval_one]
        push_cast
        rfl
      have hsmul_C : f 1 • ((2 : ℂ) • C) = ((n : ℂ) ^ 2 - (n : ℂ)) • C := by
        rw [hf1, smul_smul]
        congr 1
        ring
      have hBC : T.adjoint ∘L T - 1 = B + C := by
        dsimp only [B]
        abel
      rw [hM_int, hsmul_C, hBC]
      module }

private lemma aglerDefectMeasure_of_triplet_moments {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (t : CPDRepresentingTriplet T) :
    let h2C_pos : ((2 : ℂ) • t.C).IsPositive :=
      t.isPositive_C.smul_of_nonneg (Complex.le_def.mpr ⟨by norm_num, by norm_num⟩)
    let M : SemispectralMeasure ℝ≥0 H := t.F + SemispectralMeasure.dirac 1 ((2 : ℂ) • t.C) h2C_pos
    M.HasCompactSupport ∧
      ∀ n : ℕ, (T.adjoint ^ n) ∘L aglerDefect 2 T ∘L (T ^ n) =
        integral M (fun x : ℝ≥0 ↦ (x : ℂ) ^ n) := by
  have h2C_pos : ((2 : ℂ) • t.C).IsPositive :=
    t.isPositive_C.smul_of_nonneg (Complex.le_def.mpr ⟨by norm_num, by norm_num⟩)
  let D : SemispectralMeasure ℝ≥0 H := SemispectralMeasure.dirac 1 ((2 : ℂ) • t.C) h2C_pos
  let M : SemispectralMeasure ℝ≥0 H := t.F + D
  have hM_comp : M.HasCompactSupport := by
    obtain ⟨K, hKc, hKs⟩ := (SemispectralMeasure.hasCompactSupport_iff t.F).mp t.hasCompactSupport_F
    refine (SemispectralMeasure.hasCompactSupport_iff M).mpr
      ⟨insert (1 : ℝ≥0) K, hKc.insert 1, (M.isSupportedIn_iff _).mpr fun ξ ↦ ?_⟩
    rw [SemispectralMeasure.add_diag, add_apply]
    have hF0 : t.F.diag ξ (insert (1 : ℝ≥0) K)ᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr (Set.subset_insert 1 K))
        ((t.F.isSupportedIn_iff K).mp hKs ξ)
    have hD0 : D.diag ξ (insert (1 : ℝ≥0) K)ᶜ = 0 := by
      rw [SemispectralMeasure.dirac_diag, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (hKc.insert 1).isClosed.measurableSet.compl]
      simp [Set.mem_compl_iff, Set.mem_insert_iff]
    rw [hF0, hD0, add_zero]
  refine ⟨hM_comp, fun n ↦ ?_⟩
  rw [adjoint_pow_comp_aglerDefect_two_comp_eq, t.moment_eq (n + 2), t.moment_eq (n + 1),
    t.moment_eq n]
  let q : ℕ → ℝ≥0 → ℂ := fun k x ↦ Complex.ofReal ((MomentSequence.cpdPolyQ k).eval (x : ℝ))
  let p : ℝ≥0 → ℂ := fun x ↦ (x : ℂ) ^ n
  have hq2 : MemL1 t.F (q (n + 2)) := memL1_cpdPolyQ t.hasCompactSupport_F (n + 2)
  have hq1 : MemL1 t.F (q (n + 1)) := memL1_cpdPolyQ t.hasCompactSupport_F (n + 1)
  have hq0 : MemL1 t.F (q n) := memL1_cpdPolyQ t.hasCompactSupport_F n
  have hp_meas : Measurable p :=
    (Complex.continuous_ofReal.comp NNReal.continuous_coe).pow n |>.measurable
  have hp_F : MemL1 t.F p := memL1_nnreal_pow t.hasCompactSupport_F n
  have hp_D : MemL1 D p := memL1_dirac 1 ((2 : ℂ) • t.C) h2C_pos hp_meas
  have hF_comb :
      integral t.F (q (n + 2)) - (2 : ℂ) • integral t.F (q (n + 1)) + integral t.F (q n) =
        integral t.F p := by
    rw [← integral_smul t.F (2 : ℂ) hq1, ← integral_sub t.F hq2 (hq1.smul (2 : ℂ)),
      ← integral_add t.F (hq2.sub (hq1.smul (2 : ℂ))) hq0]
    congr 1
    ext x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, q, p]
    have hsd := MomentSequence.secondDiff_cpdPolyQ n (x : ℝ)
    have hsdC := congrArg Complex.ofReal hsd
    push_cast at hsdC
    exact hsdC
  have hD_int : integral D p = (2 : ℂ) • t.C := by
    rw [integral_dirac 1 ((2 : ℂ) • t.C) h2C_pos hp_meas]
    simp [p]
  have hM_int : integral M p = integral t.F p + (2 : ℂ) • t.C := by
    rw [integral_add_semispectral t.F D hp_F hp_D, hD_int]
  have hpoly_op : (1 + ((n + 2 : ℕ) : ℂ) • t.B + (((n + 2 : ℕ) : ℂ) ^ 2) • t.C) -
      (2 : ℂ) • (1 + ((n + 1 : ℕ) : ℂ) • t.B + (((n + 1 : ℕ) : ℂ) ^ 2) • t.C) +
      (1 + (n : ℂ) • t.B + ((n : ℂ) ^ 2) • t.C) = (2 : ℂ) • t.C := by
    push_cast
    module
  calc (1 + ((n + 2 : ℕ) : ℂ) • t.B + (((n + 2 : ℕ) : ℂ) ^ 2) • t.C + integral t.F (q (n + 2))) -
        (2 : ℂ) • (1 + ((n + 1 : ℕ) : ℂ) • t.B + (((n + 1 : ℕ) : ℂ) ^ 2) • t.C +
          integral t.F (q (n + 1))) +
        (1 + (n : ℂ) • t.B + ((n : ℂ) ^ 2) • t.C + integral t.F (q n))
      = ((1 + ((n + 2 : ℕ) : ℂ) • t.B + (((n + 2 : ℕ) : ℂ) ^ 2) • t.C) -
          (2 : ℂ) • (1 + ((n + 1 : ℕ) : ℂ) • t.B + (((n + 1 : ℕ) : ℂ) ^ 2) • t.C) +
          (1 + (n : ℂ) • t.B + ((n : ℂ) ^ 2) • t.C)) +
          (integral t.F (q (n + 2)) - (2 : ℂ) • integral t.F (q (n + 1)) +
            integral t.F (q n)) := by
        simp only [smul_add]; abel
    _ = (2 : ℂ) • t.C + integral t.F p := by rw [hpoly_op, hF_comb]
    _ = integral M p := by rw [hM_int, add_comm]

private lemma cpdRepresentingTriplet_subsingleton {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}
    (t₁ t₂ : CPDRepresentingTriplet T) : t₁ = t₂ := by
  have h1 := aglerDefectMeasure_of_triplet_moments t₁
  have h2 := aglerDefectMeasure_of_triplet_moments t₂
  have hM_eq := semispectralMeasure_aglerDefect_eq_of_moments h1.1 h2.1 h1.2 h2.2
  have h2C_eq : (2 : ℂ) • t₁.C = (2 : ℂ) • t₂.C := by
    have hop1 := congrArg (fun M : SemispectralMeasure ℝ≥0 H ↦ M.op {1} (measurableSet_singleton 1))
      hM_eq
    rw [SemispectralMeasure.add_op, SemispectralMeasure.add_op,
      t₁.op_F_singleton_one, t₂.op_F_singleton_one, zero_add, zero_add,
      SemispectralMeasure.dirac_op_of_mem _ (measurableSet_singleton 1) (Set.mem_singleton 1),
      SemispectralMeasure.dirac_op_of_mem _ (measurableSet_singleton 1) (Set.mem_singleton 1)]
      at hop1
    exact hop1
  have hC_eq : t₁.C = t₂.C := by
    have hsm := congrArg (fun A : H →L[ℂ] H ↦ (1 / 2 : ℂ) • A) h2C_eq
    simpa only [smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul] using hsm
  have hF_eq : t₁.F = t₂.F := by
    refine SemispectralMeasure.ext fun Δ hΔ ↦ ?_
    have hop_diff := congrArg (fun M : SemispectralMeasure ℝ≥0 H ↦
      M.op (Δ \ {1}) (hΔ.diff (measurableSet_singleton 1))) hM_eq
    have h1not : (1 : ℝ≥0) ∉ Δ \ {1} := fun hx ↦ hx.2 (Set.mem_singleton 1)
    rw [SemispectralMeasure.add_op, SemispectralMeasure.add_op,
      SemispectralMeasure.dirac_op_of_notMem _ (hΔ.diff (measurableSet_singleton 1)) h1not,
      SemispectralMeasure.dirac_op_of_notMem _ (hΔ.diff (measurableSet_singleton 1)) h1not,
      add_zero, add_zero] at hop_diff
    have hF_diff_eq : ∀ F : SemispectralMeasure ℝ≥0 H, F.op {1} (measurableSet_singleton 1) = 0 →
        F.op (Δ \ {1}) (hΔ.diff (measurableSet_singleton 1)) = F.op Δ hΔ := fun F hF1 ↦ by
      by_cases h1 : (1 : ℝ≥0) ∈ Δ
      · rw [F.op_diff (Set.singleton_subset_iff.mpr h1) (measurableSet_singleton 1) hΔ, hF1,
          sub_zero]
      · exact F.op_congr (Set.sdiff_singleton_eq_self h1) (hΔ.diff (measurableSet_singleton 1)) hΔ
    rw [← hF_diff_eq t₁.F t₁.op_F_singleton_one, ← hF_diff_eq t₂.F t₂.op_F_singleton_one]
    exact hop_diff
  have hB_eq : t₁.B = t₂.B := by
    have hm1 := t₁.moment_eq 1
    have hm2 := t₂.moment_eq 1
    simp only [pow_one, Nat.cast_one, one_smul, one_pow, MomentSequence.cpdPolyQ_one,
      Polynomial.eval_zero, Complex.ofReal_zero] at hm1 hm2
    rw [show (fun _ : ℝ≥0 ↦ (0 : ℂ)) = 0 from rfl,
      PaperLib.MeasureTheory.SemispectralMeasure.integral_zero, add_zero] at hm1 hm2
    have h12 : 1 + t₁.B + t₁.C = 1 + t₂.B + t₂.C := hm1.symm.trans hm2
    rw [hC_eq] at h12
    have h12' : t₁.B = t₂.B := by
      have hsub := congrArg (fun A : H →L[ℂ] H ↦ A - 1 - t₂.C) h12
      simpa [add_sub_cancel_left] using hsub
    exact h12'
  exact CPDRepresentingTriplet.ext hB_eq hC_eq hF_eq

/-- **Lévy–Khintchine characterization of CPD operators**: `T` is conditionally positive definite
if and only if it admits a representing triplet `(B, C, F)`. -/
theorem isCPD_iff_exists_cpdRepresentingTriplet {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) :
    T.IsCPD ↔ Nonempty (CPDRepresentingTriplet T) := by
  constructor
  · intro hT
    exact ⟨representingTripletOfMeasure hT.hasCompactSupport_aglerDefectMeasure
      hT.adjoint_pow_comp_aglerDefect_two_comp_eq_integral⟩
  · rintro ⟨t⟩
    rw [isCPD_iff_exists_semispectralMeasure_aglerDefect]
    have ht := aglerDefectMeasure_of_triplet_moments t
    exact ⟨_, ht.1, ht.2⟩

/-- Existence and uniqueness of the Lévy–Khintchine representing triplet for a conditionally
positive definite operator `T`. -/
theorem IsCPD.existsUnique_cpdRepresentingTriplet {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : T.IsCPD) :
    ∃! _ : CPDRepresentingTriplet T, True :=
  ⟨representingTripletOfMeasure hT.hasCompactSupport_aglerDefectMeasure
      hT.adjoint_pow_comp_aglerDefect_two_comp_eq_integral,
    trivial, fun t' _ ↦ cpdRepresentingTriplet_subsingleton t' _⟩

/-- The canonical Lévy–Khintchine representing triplet `(B, C, F)` of a conditionally positive
definite operator `T`. -/
def IsCPD.representingTriplet {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (hT : T.IsCPD) : CPDRepresentingTriplet T :=
  representingTripletOfMeasure hT.hasCompactSupport_aglerDefectMeasure
    hT.adjoint_pow_comp_aglerDefect_two_comp_eq_integral

/-- The canonical self-adjoint operator `B` in the Lévy–Khintchine representation of `T`. -/
def IsCPD.tripletB {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (hT : T.IsCPD) : H →L[ℂ] H :=
  hT.representingTriplet.B

/-- The canonical positive operator `C` in the Lévy–Khintchine representation of `T`. -/
def IsCPD.tripletC {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (hT : T.IsCPD) : H →L[ℂ] H :=
  hT.representingTriplet.C

/-- The canonical compactly supported semispectral measure `F` in the Lévy–Khintchine
representation of `T`. -/
def IsCPD.tripletF {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (hT : T.IsCPD) : SemispectralMeasure ℝ≥0 H :=
  hT.representingTriplet.F

/-- Self-adjointness of `hT.tripletB`. -/
theorem IsCPD.isSelfAdjoint_tripletB {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (hT : T.IsCPD) : IsSelfAdjoint hT.tripletB :=
  hT.representingTriplet.isSelfAdjoint_B

/-- Positivity of `hT.tripletC`. -/
theorem IsCPD.isPositive_tripletC {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (hT : T.IsCPD) : hT.tripletC.IsPositive :=
  hT.representingTriplet.isPositive_C

/-- Compact support of `hT.tripletF` in `ℝ≥0`. -/
theorem IsCPD.hasCompactSupport_tripletF {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : T.IsCPD) :
    hT.tripletF.HasCompactSupport :=
  hT.representingTriplet.hasCompactSupport_F

/-- Vanishing of `hT.tripletF` at `{1}`. -/
theorem IsCPD.op_tripletF_singleton_one {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : T.IsCPD) :
    hT.tripletF.op {1} (measurableSet_singleton 1) = 0 :=
  hT.representingTriplet.op_F_singleton_one

/-- Canonical Lévy–Khintchine moment formula for `(T†)^n T^n` in terms of `tripletB`,
`tripletC`, and `tripletF`. -/
theorem IsCPD.triplet_moment_eq {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (hT : T.IsCPD) (n : ℕ) :
    (T.adjoint ^ n) ∘L (T ^ n) =
      1 + (n : ℂ) • hT.tripletB + ((n : ℂ) ^ 2) • hT.tripletC +
        integral hT.tripletF
          (fun x : ℝ≥0 ↦ Complex.ofReal ((MomentSequence.cpdPolyQ n).eval (x : ℝ))) :=
  hT.representingTriplet.moment_eq n

/-- Linkage identity `B + C = T† T - 1` for the canonical Lévy–Khintchine triplet of `T`. -/
theorem IsCPD.tripletB_add_tripletC {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (hT : T.IsCPD) :
    hT.tripletB + hT.tripletC = T.adjoint ∘L T - 1 := by
  change ((T.adjoint ∘L T - 1) - hT.tripletC) + hT.tripletC = T.adjoint ∘L T - 1
  exact sub_add_cancel _ _

/-- Linkage identity `C = (1 / 2) • M({1})` between the canonical quadratic operator `C` and
the point mass of `hT.aglerDefectMeasure` at `1`. -/
theorem IsCPD.tripletC_eq {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (hT : T.IsCPD) :
    hT.tripletC = (1 / 2 : ℂ) • hT.aglerDefectMeasure.op {1} (measurableSet_singleton 1) := by
  rfl

/-- Decomposition `M = F + δ₁((2 : ℂ) • C)` linking `hT.aglerDefectMeasure` and the canonical
representing triplet `(B, C, F)`. -/
theorem IsCPD.aglerDefectMeasure_eq_tripletF_add_dirac {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : T.IsCPD) :
    hT.aglerDefectMeasure = hT.tripletF +
      SemispectralMeasure.dirac 1 ((2 : ℂ) • hT.tripletC)
        (hT.isPositive_tripletC.smul_of_nonneg
          (Complex.le_def.mpr ⟨by norm_num, by norm_num⟩)) := by
  have h2C : (2 : ℂ) • hT.tripletC = hT.aglerDefectMeasure.op {1} (measurableSet_singleton 1) := by
    rw [hT.tripletC_eq, smul_smul]
    norm_num
  refine SemispectralMeasure.ext fun Δ hΔ ↦ ?_
  rw [SemispectralMeasure.add_op]
  by_cases h1 : (1 : ℝ≥0) ∈ Δ
  · rw [SemispectralMeasure.dirac_op_of_mem _ hΔ h1, h2C]
    change hT.aglerDefectMeasure.op Δ hΔ =
      hT.aglerDefectMeasure.op (Δ \ {1}) (hΔ.diff (measurableSet_singleton 1)) +
        hT.aglerDefectMeasure.op {1} (measurableSet_singleton 1)
    rw [hT.aglerDefectMeasure.op_diff (Set.singleton_subset_iff.mpr h1)
      (measurableSet_singleton 1) hΔ]
    abel
  · rw [SemispectralMeasure.dirac_op_of_notMem _ hΔ h1, add_zero]
    change hT.aglerDefectMeasure.op Δ hΔ =
      hT.aglerDefectMeasure.op (Δ \ {1}) (hΔ.diff (measurableSet_singleton 1))
    exact hT.aglerDefectMeasure.op_congr (Set.sdiff_singleton_eq_self h1).symm hΔ _

/-- Set-evaluation linkage `F(Δ) = M(Δ \ {1})` for all Borel sets `Δ ⊆ ℝ≥0`. -/
theorem IsCPD.tripletF_op_eq_diff_singleton {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : T.IsCPD)
    (Δ : Set ℝ≥0) (hΔ : MeasurableSet Δ) :
    hT.tripletF.op Δ hΔ =
      hT.aglerDefectMeasure.op (Δ \ {1}) (hΔ.diff (measurableSet_singleton 1)) := by
  change hT.aglerDefectMeasure.op (Δ \ {1}) (hΔ.diff (measurableSet_singleton 1)) =
    hT.aglerDefectMeasure.op (Δ \ {1}) (hΔ.diff (measurableSet_singleton 1))
  rfl

/-- Set-evaluation linkage `F(Δ) = M(Δ) - [1 ∈ Δ] M({1})` for all Borel sets `Δ ⊆ ℝ≥0`. -/
theorem IsCPD.tripletF_op_eq_sub_ite {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : T.IsCPD)
    (Δ : Set ℝ≥0) (hΔ : MeasurableSet Δ) [Decidable ((1 : ℝ≥0) ∈ Δ)] :
    hT.tripletF.op Δ hΔ = hT.aglerDefectMeasure.op Δ hΔ -
      (if (1 : ℝ≥0) ∈ Δ then hT.aglerDefectMeasure.op {1} (measurableSet_singleton 1) else 0) := by
  rw [hT.tripletF_op_eq_diff_singleton Δ hΔ]
  split_ifs with h1
  · exact hT.aglerDefectMeasure.op_diff (Set.singleton_subset_iff.mpr h1)
      (measurableSet_singleton 1) hΔ
  · rw [sub_zero]
    exact hT.aglerDefectMeasure.op_congr (Set.sdiff_singleton_eq_self h1)
      (hΔ.diff (measurableSet_singleton 1)) hΔ

end LevyKhintchine

end ContinuousLinearMap
