/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_2_1P2.ExpSchwartz
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_2_1P2.SmoothMulCircle
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_2_1P2.Periodization
public import PaperLib.Analysis.LocallyConvex.Nuclear
public import PaperLib.Analysis.LocallyConvex.HomomorphismDuality
public import PaperLib.Analysis.LocallyConvex.KoetheSpace
public import Mathlib.Analysis.LocallyConvex.Montel

import PaperLib.Analysis.LocallyConvex.GrothendieckPietsch
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.PSeries

/-!
# Exponential Schauder Basis and Nuclearity on $\mathcal{S}_E(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})$

Canonical Section 4.2.1 (part 2/2) module completing the construction and structural analysis of
the exponential system $\{e_m\}_{m \in \mathbb{Z}}$ on the quotient Fréchet space
$\mathcal{S}_E(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}}) \cong
\mathcal{D}(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})$ for a scaling parameter $\gamma > 1$.

## Main results

1. **Quotient topological isomorphism**:
   With `periodizeKer γ = LinearMap.ker (periodizeCLM γ).toLinearMap` (closed in
   `ExpSchwartzPosReal`) and `ExpSchwartzQuotient γ := ExpSchwartzPosReal ⧸ periodizeKer γ`, the
   canonical induced map
   `expSchwartzQuotientEquiv γ : ExpSchwartzQuotient γ ≃L[ℂ] SmoothMulCircle γ`
   is a continuous linear topological isomorphism with inverse `mkQ ∘ periodizeSectionCLM γ`.
2. **Rapidly decreasing sequence isomorphism, nuclearity, and Montel property**:
   Via Fourier coefficients and the explicit enumeration $\mathbb{N} \simeq \mathbb{Z}$, we
   construct `smoothMulCircleEquivRapidlyDecreasing γ` identifying `SmoothMulCircle γ` with
   `KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix`, deducing
   `isNuclearSpace_smoothMulCircle`, `montelSpace_smoothMulCircle`,
   `isNuclearSpace_expSchwartzQuotient`, and `montelSpace_expSchwartzQuotient`.
3. **Absolute, regular, shrinking, unbounded Schauder basis $\{e_m\}_{m \in \mathbb{Z}}$**:
   - Absolute Schauder basis expansion on `SmoothMulCircle γ` and `ExpSchwartzQuotient γ`.
   - Shrinking property: every $u \in \mathcal{D}(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})'_\beta$
     admits the unconditional expansion $u = \sum_{m \in \mathbb{Z}} u(e_m) a_m$ in the strong
     dual topology with unique coefficients (and likewise on `ExpSchwartzQuotient γ`).
   - Uniform equicontinuity and strong boundedness of $\{a_m\}_{m \in \mathbb{Z}}$ and of
     $\{\Phi_\gamma'(a_m)\}_{m \in \mathbb{Z}}$ in `StrongDual ℂ ExpSchwartzPosReal`.
   - Regularity of $\{e_m\}_{m \in \mathbb{Z}}$: the zero-neighborhood $\{p_0 < 1\}$ excludes every
     $e_m$ since $p_0(e_m) = 1$.
   - Unboundedness of $\{e_m\}_{m \in \mathbb{Z}}$:
     $p_N(e_m) = (2\pi |m| / \log \gamma)^N$ grows polynomially in $|m|$ for $N \ge 1$, so
     $\{e_m\}_{m \in \mathbb{Z}}$ is not von Neumann bounded in either `SmoothMulCircle γ` or
     `ExpSchwartzQuotient γ`.
4. **Concrete intended-domain witness**:
   `sec4_2_1P2_gamma_two_witness` verifies all structural properties simultaneously at $\gamma = 2$.

## Main declarations

- `PeriodicSchauder.periodizeKer`, `PeriodicSchauder.ExpSchwartzQuotient`,
  `PeriodicSchauder.expSchwartzQuotientEquiv`
- `PeriodicSchauder.smoothMulCircleEquivRapidlyDecreasing`,
  `PeriodicSchauder.isNuclearSpace_smoothMulCircle`,
  `PeriodicSchauder.montelSpace_smoothMulCircle`,
  `PeriodicSchauder.isNuclearSpace_expSchwartzQuotient`,
  `PeriodicSchauder.montelSpace_expSchwartzQuotient`
- `PeriodicSchauder.hasSum_strongDual_fourierCoeffCLM`,
  `PeriodicSchauder.eq_eval_expMode_of_hasSum_strongDual`,
  `PeriodicSchauder.uniformEquicontinuous_fourierCoeffCLM`,
  `PeriodicSchauder.isVonNBounded_range_fourierCoeffCLM`,
  `PeriodicSchauder.uniformEquicontinuous_and_isVonNBounded_periodizeDualCLM_fourierCoeffCLM`
- `PeriodicSchauder.regular_expMode`,
  `PeriodicSchauder.not_isVonNBounded_range_expMode`,
  `PeriodicSchauder.quotientExpMode`,
  `PeriodicSchauder.quotientFourierCoeffCLM`,
  `PeriodicSchauder.hasSum_quotient_fourier_expansion`,
  `PeriodicSchauder.hasSum_strongDual_quotientFourierCoeffCLM`,
  `PeriodicSchauder.not_isVonNBounded_range_quotientExpMode`
- `PeriodicSchauder.sec4_2_1P2_gamma_two_witness`

## Source correspondence

- Section 4.2.1 (part 2/2): Completion of the continuity/smoothness/surjectivity proof for
  $\Phi_\gamma$, topological isomorphism
  $\mathcal{S}_E(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}}) \simeq_L
  \mathcal{D}(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})$, nuclear Fréchet and Montel structure,
  shrinking/equicontinuous/strongly-bounded dual basis $\{a_m\}_{m \in \mathbb{Z}}$, regularity,
  and unboundedness of $\{e_m\}_{m \in \mathbb{Z}}$.
-/

@[expose] public noncomputable section

open Bornology Filter Set Topology
open scoped BigOperators ContDiff ENNReal NNReal Topology

namespace PeriodicSchauder

/-! ### 1. Quotient space $\mathcal{S}_E(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})$ and isomorphism -/

section QuotientIdentification

variable (γ : ℝ) [hγ : Fact (1 < γ)]

/-- The kernel $\ker(\Phi_\gamma) \le \mathcal{S}_E(\mathbb{R}_{>0})$ of the periodization
operator $\Phi_\gamma$. -/
def periodizeKer : Submodule ℂ ExpSchwartzPosReal :=
  LinearMap.ker (periodizeCLM γ).toLinearMap

/-- `periodizeKer γ` is a closed submodule of `ExpSchwartzPosReal`. -/
theorem isClosed_periodizeKer : IsClosed (periodizeKer γ : Set ExpSchwartzPosReal) := by
  have heq : (periodizeKer γ : Set ExpSchwartzPosReal) = (periodizeCLM γ) ⁻¹' {0} := rfl
  rw [heq]
  exact isClosed_singleton.preimage (periodizeCLM γ).continuous

/-- The quotient Fréchet space $\mathcal{S}_E(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})$ realized as
the quotient `ExpSchwartzPosReal ⧸ periodizeKer γ`. -/
abbrev ExpSchwartzQuotient : Type :=
  ExpSchwartzPosReal ⧸ periodizeKer γ

/-- Canonical topological-group uniformity on `ExpSchwartzQuotient γ`. -/
instance instUniformSpaceExpSchwartzQuotient : UniformSpace (ExpSchwartzQuotient γ) :=
  IsTopologicalAddGroup.rightUniformSpace (ExpSchwartzQuotient γ)

instance instIsUniformAddGroupExpSchwartzQuotient : IsUniformAddGroup (ExpSchwartzQuotient γ) :=
  isUniformAddGroup_of_addCommGroup

/-- `ExpSchwartzQuotient γ` is a Fréchet space over `ℂ`. -/
instance instIsFrechetSpaceExpSchwartzQuotient : IsFrechetSpace ℂ (ExpSchwartzQuotient γ) :=
  IsFrechetSpace.quotient (periodizeKer γ) (isClosed_periodizeKer γ)

/-- `ExpSchwartzQuotient γ` is barrelled over `ℂ`. -/
instance instBarrelledSpaceExpSchwartzQuotient : BarrelledSpace ℂ (ExpSchwartzQuotient γ) :=
  IsFrechetSpace.barrelledSpace

/-- The canonical continuous linear topological isomorphism
$\mathcal{S}_E(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}}) \simeq_L
\mathcal{D}(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})$
induced by $\Phi_\gamma$ with continuous inverse $\pi \circ s_\gamma$. -/
def expSchwartzQuotientEquiv :
    ExpSchwartzQuotient γ ≃L[ℂ] SmoothMulCircle γ :=
  let fwdLin : ExpSchwartzQuotient γ →ₗ[ℂ] SmoothMulCircle γ :=
    (periodizeKer γ).liftQ (periodizeCLM γ).toLinearMap le_rfl
  let invLin : SmoothMulCircle γ →ₗ[ℂ] ExpSchwartzQuotient γ :=
    (periodizeKer γ).mkQ.comp (periodizeSectionCLM γ).toLinearMap
  have hleft : invLin.comp fwdLin = LinearMap.id := by
    ext f
    have hdiff : periodizeSectionCLM γ (periodizeCLM γ f) - f ∈ periodizeKer γ := by
      change periodizeCLM γ (periodizeSectionCLM γ (periodizeCLM γ f) - f) = 0
      rw [map_sub, periodizeCLM_sectionCLM, sub_self]
    exact (Submodule.Quotient.eq _).2 hdiff
  have hright : fwdLin.comp invLin = LinearMap.id := by
    ext φ
    exact congrArg (fun ψ : SmoothMulCircle γ ↦ ψ.logFun _) (periodizeCLM_sectionCLM (γ := γ) φ)
  { toLinearEquiv := LinearEquiv.ofLinearMap fwdLin invLin hright hleft
    continuous_toFun :=
      (Submodule.isQuotientMap_mkQ (periodizeKer γ)).continuous_iff.2 (periodizeCLM γ).continuous
    continuous_invFun :=
      continuous_quot_mk.comp (periodizeSectionCLM γ).continuous }

@[simp, grind =]
lemma expSchwartzQuotientEquiv_mkQ (f : ExpSchwartzPosReal) :
    expSchwartzQuotientEquiv γ (Submodule.Quotient.mk f) = periodizeCLM γ f := rfl

@[simp, grind =]
lemma expSchwartzQuotientEquiv_symm_apply (φ : SmoothMulCircle γ) :
    (expSchwartzQuotientEquiv γ).symm φ = (periodizeKer γ).mkQ (periodizeSectionCLM γ φ) := rfl

end QuotientIdentification

/-! ### 2. Rapidly decreasing sequence space isomorphism, nuclearity, and Montel property -/

section NuclearAndMontel

variable {γ : ℝ} [hγ : Fact (1 < γ)]

/-- Explicit bijection `ℕ ≃ ℤ` sending `2k ↦ k` and `2k + 1 ↦ -(k + 1)`. -/
def natEquivInt : ℕ ≃ ℤ where
  toFun n := if n % 2 = 0 then ((n / 2 : ℕ) : ℤ) else -((n / 2 + 1 : ℕ) : ℤ)
  invFun m := if 0 ≤ m then 2 * m.toNat else 2 * (-m - 1).toNat + 1
  left_inv n := by
    by_cases h : n % 2 = 0
    · simp only [h, ↓reduceIte, Int.natCast_nonneg, Int.toNat_natCast]
      omega
    · have hneg : ¬ (0 : ℤ) ≤ -((n / 2 + 1 : ℕ) : ℤ) := by omega
      simp only [h, ↓reduceIte, hneg]
      have hval : (- -((n / 2 + 1 : ℕ) : ℤ) - 1).toNat = n / 2 := by omega
      rw [hval]
      omega
  right_inv m := by
    by_cases hm : 0 ≤ m
    · simp only [hm, ↓reduceIte]
      have hmod : (2 * m.toNat) % 2 = 0 := by omega
      have hdiv : (2 * m.toNat) / 2 = m.toNat := by omega
      simp only [hmod, ↓reduceIte, hdiv]
      omega
    · simp only [hm, ↓reduceIte]
      have hmod : (2 * (-m - 1).toNat + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * (-m - 1).toNat + 1) / 2 = (-m - 1).toNat := by omega
      simp only [hmod, ↓reduceIte, hdiv]
      omega

private lemma natEquivInt_natAbs_le (n : ℕ) :
    |(natEquivInt n : ℝ)| ≤ (n : ℝ) + 1 := by
  have h1 : (natEquivInt n).natAbs ≤ n + 1 := by
    dsimp [natEquivInt]
    split_ifs <;> omega
  have h2 : |(natEquivInt n : ℝ)| = ((natEquivInt n).natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [h2]
  exact_mod_cast h1

private lemma nat_add_one_le_two_mul_abs_add_one (n : ℕ) :
    (n : ℝ) + 1 ≤ 2 * |(natEquivInt n : ℝ)| + 1 := by
  have h1 : n + 1 ≤ 2 * (natEquivInt n).natAbs + 1 := by
    dsimp [natEquivInt]
    split_ifs <;> omega
  have h2 : |(natEquivInt n : ℝ)| = ((natEquivInt n).natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [h2]
  exact_mod_cast h1

/-- Abbreviation for the rapidly decreasing `ℓ¹`-Köthe Fréchet space
`s(ℕ) = KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix`. -/
abbrev RapidlyDecreasingSeq : Type :=
  KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix

private lemma summable_one_div_nat_add_one_sq :
    Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) := by
  have h1 := Real.summable_one_div_nat_pow.mpr (show 1 < 2 by norm_num)
  rw [← summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) 1] at h1
  simpa only [Nat.cast_add, Nat.cast_one] using h1

private lemma fourierCoeff_rapidlyDecreasing_term_bound (k : ℕ) (φ : SmoothMulCircle γ) (n : ℕ) :
    ‖(rapidlyDecreasingMatrix n k : ℂ) *
      SmoothMulCircle.fourierCoeffCLM (natEquivInt n) φ‖ ≤
      ((4 * max (Real.log γ / (2 * Real.pi)) 1) ^ (k + 2) *
        (SmoothMulCircle.seminorm 0 φ + SmoothMulCircle.seminorm (k + 2) φ)) *
        (1 / ((n : ℝ) + 1) ^ 2) := by
  have hT : 0 < Real.log γ := Real.log_pos hγ.out
  have hpi : 0 < 2 * Real.pi := by positivity
  set α : ℝ := Real.log γ / (2 * Real.pi)
  have hα : 0 < α := div_pos hT hpi
  set r : ℝ := 2 * Real.pi * |(natEquivInt n : ℝ)| / Real.log γ
  have hr : 0 ≤ r := by positivity
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  have hle_abs := nat_add_one_le_two_mul_abs_add_one n
  have hbase : (n : ℝ) + 1 ≤ (2 * max α 1) * (1 + r) := by
    have h1 : 1 ≤ 2 * max α 1 := by linarith [le_max_right α 1]
    have h2 : 2 * |(natEquivInt n : ℝ)| ≤ (2 * max α 1) * r := by
      have hmul : α * r = |(natEquivInt n : ℝ)| := by
        simp only [α, r]; field_simp [hT.ne', hpi.ne']
      have hle : α ≤ max α 1 := le_max_left α 1
      nlinarith
    linarith
  have hpow1 : ((n : ℝ) + 1) ^ (k + 2) ≤ (2 * max α 1) ^ (k + 2) * (1 + r) ^ (k + 2) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hn1.le hbase (k + 2)
  have hbin : (1 + r) ^ (k + 2) ≤ 2 ^ (k + 2) * (1 + r ^ (k + 2)) := by
    have hmax : 1 + r ≤ 2 * max 1 r := by
      linarith [le_max_left 1 r, le_max_right 1 r]
    have hmpow : (max 1 r) ^ (k + 2) ≤ 1 + r ^ (k + 2) := by
      rcases le_total 1 r with h1r | hr1
      · rw [max_eq_right h1r]; linarith
      · rw [max_eq_left hr1, one_pow]; linarith [pow_nonneg hr (k + 2)]
    calc (1 + r) ^ (k + 2)
        ≤ (2 * max 1 r) ^ (k + 2) := pow_le_pow_left₀ (by positivity) hmax (k + 2)
      _ = 2 ^ (k + 2) * (max 1 r) ^ (k + 2) := mul_pow _ _ _
      _ ≤ 2 ^ (k + 2) * (1 + r ^ (k + 2)) := by gcongr
  have h0 := SmoothMulCircle.norm_fourierCoeffCLM_le (natEquivInt n) φ
  have hk2 := SmoothMulCircle.pow_mul_norm_fourierCoeffCLM_le (k + 2) (natEquivInt n) φ
  have hmul_sum : (1 + r ^ (k + 2)) * ‖SmoothMulCircle.fourierCoeffCLM (natEquivInt n) φ‖ ≤
      SmoothMulCircle.seminorm 0 φ + SmoothMulCircle.seminorm (k + 2) φ := by
    rw [add_mul, one_mul]
    exact add_le_add h0 hk2
  have hpow_total : ((n : ℝ) + 1) ^ (k + 2) * ‖SmoothMulCircle.fourierCoeffCLM (natEquivInt n) φ‖ ≤
      (4 * max α 1) ^ (k + 2) *
        (SmoothMulCircle.seminorm 0 φ + SmoothMulCircle.seminorm (k + 2) φ) := by
    have h4 : (2 * max α 1) ^ (k + 2) * 2 ^ (k + 2) = (4 * max α 1) ^ (k + 2) := by
      rw [← mul_pow]; congr 1; ring
    calc ((n : ℝ) + 1) ^ (k + 2) * ‖SmoothMulCircle.fourierCoeffCLM (natEquivInt n) φ‖
        ≤ ((2 * max α 1) ^ (k + 2) * (2 ^ (k + 2) * (1 + r ^ (k + 2)))) *
            ‖SmoothMulCircle.fourierCoeffCLM (natEquivInt n) φ‖ := by
          gcongr
          exact hpow1.trans (mul_le_mul_of_nonneg_left hbin (by positivity))
      _ = ((2 * max α 1) ^ (k + 2) * 2 ^ (k + 2)) *
            ((1 + r ^ (k + 2)) * ‖SmoothMulCircle.fourierCoeffCLM (natEquivInt n) φ‖) := by ring
      _ = (4 * max α 1) ^ (k + 2) *
            ((1 + r ^ (k + 2)) * ‖SmoothMulCircle.fourierCoeffCLM (natEquivInt n) φ‖) := by rw [h4]
      _ ≤ (4 * max α 1) ^ (k + 2) *
            (SmoothMulCircle.seminorm 0 φ + SmoothMulCircle.seminorm (k + 2) φ) := by gcongr
  rw [rapidlyDecreasingMatrix_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have hsplit : ((n : ℝ) + 1) ^ k * ‖SmoothMulCircle.fourierCoeffCLM (natEquivInt n) φ‖ =
      (((n : ℝ) + 1) ^ (k + 2) * ‖SmoothMulCircle.fourierCoeffCLM (natEquivInt n) φ‖) *
        (1 / ((n : ℝ) + 1) ^ 2) := by
    rw [pow_add]
    field_simp [hn1.ne']
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right hpow_total (by positivity)

private lemma memLp_one_of_summable_norm {g : ℕ → ℂ} (hg : Summable (fun n ↦ ‖g n‖)) :
    Memℓp g 1 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
  simpa using hg

private lemma norm_lp_one_eq_tsum (y : lp (fun _ : ℕ ↦ ℂ) 1) :
    ‖y‖ = ∑' n : ℕ, ‖y n‖ := by
  simpa using lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal) y

/-- Forward linear map sending $\phi \in \mathcal{D}(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})$ to
its re-indexed Fourier coefficient sequence $n \mapsto a_{\mathrm{natEquivInt}(n)}(\phi)$ in
the rapidly decreasing $\ell^1$-Köthe space `RapidlyDecreasingSeq`. -/
def fourierToRapidlyDecreasingLM :
    SmoothMulCircle γ →ₗ[ℂ] RapidlyDecreasingSeq where
  toFun φ :=
    { toFun := fun n ↦ SmoothMulCircle.fourierCoeffCLM (natEquivInt n) φ
      mem' := fun k ↦ by
        have hsum : Summable (fun n : ℕ ↦
            ‖(rapidlyDecreasingMatrix n k : ℂ) *
              SmoothMulCircle.fourierCoeffCLM (natEquivInt n) φ‖) :=
          Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
            (fourierCoeff_rapidlyDecreasing_term_bound (γ := γ) k φ)
            (summable_one_div_nat_add_one_sq.mul_left _)
        exact ⟨⟨fun n ↦ (rapidlyDecreasingMatrix n k : ℂ) *
            SmoothMulCircle.fourierCoeffCLM (natEquivInt n) φ,
          memLp_one_of_summable_norm hsum⟩, fun _ ↦ rfl⟩ }
  map_add' φ ψ := KoetheSpace.ext_of_forall fun n ↦ map_add _ φ ψ
  map_smul' c φ := KoetheSpace.ext_of_forall fun n ↦ map_smul _ c φ

private lemma summable_rapidlyDecreasing_expMode_deriv (x : RapidlyDecreasingSeq) (N : ℕ) :
    Summable (fun n : ℕ ↦
      ‖x n * (SmoothMulCircle.expFreq (γ := γ) (natEquivInt n)) ^ N‖) := by
  have hT : 0 < Real.log γ := Real.log_pos hγ.out
  set c : ℝ := 2 * Real.pi / Real.log γ
  have hc : 0 < c := div_pos (by positivity) hT
  have hlp : Summable (fun n : ℕ ↦ ‖(KoetheSpace.weightMap ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
      rapidlyDecreasingMatrix N x : ℕ → ℂ) n‖) := by
    have hmem := lp.memℓp (KoetheSpace.weightMap ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
      rapidlyDecreasingMatrix N x)
    rw [memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)] at hmem
    simpa using hmem
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hlp.mul_left (c ^ N))
  have hwcoord : (KoetheSpace.weightMap ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
      rapidlyDecreasingMatrix N x : ℕ → ℂ) n =
      (rapidlyDecreasingMatrix n N : ℂ) * x n :=
    KoetheSpace.weightMap_apply_coord ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
      rapidlyDecreasingMatrix N x n
  rw [hwcoord, rapidlyDecreasingMatrix_apply,
    norm_mul, norm_pow, SmoothMulCircle.norm_expFreq, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have hle : 2 * Real.pi * |(natEquivInt n : ℝ)| / Real.log γ ≤ c * ((n : ℝ) + 1) := by
    have hfactor : 2 * Real.pi * |(natEquivInt n : ℝ)| / Real.log γ =
        c * |(natEquivInt n : ℝ)| := by simp only [c]; ring
    rw [hfactor]
    exact mul_le_mul_of_nonneg_left (natEquivInt_natAbs_le n) hc.le
  have hpow : (2 * Real.pi * |(natEquivInt n : ℝ)| / Real.log γ) ^ N ≤
      c ^ N * ((n : ℝ) + 1) ^ N := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hle N
  calc ‖x n‖ * (2 * Real.pi * |(natEquivInt n : ℝ)| / Real.log γ) ^ N
      ≤ ‖x n‖ * (c ^ N * ((n : ℝ) + 1) ^ N) := mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ = c ^ N * (((n : ℝ) + 1) ^ N * ‖x n‖) := by ring

private lemma hasDerivAt_tsum_rapidlyDecreasing (x : RapidlyDecreasingSeq) (N : ℕ) (t : ℝ) :
    HasDerivAt
      (fun y : ℝ ↦ ∑' n : ℕ, x n * (SmoothMulCircle.expFreq (γ := γ) (natEquivInt n)) ^ N *
        (SmoothMulCircle.expMode (γ := γ) (natEquivInt n)).logFun y)
      (∑' n : ℕ, x n * (SmoothMulCircle.expFreq (γ := γ) (natEquivInt n)) ^ (N + 1) *
        (SmoothMulCircle.expMode (γ := γ) (natEquivInt n)).logFun t) t := by
  have hu := summable_rapidlyDecreasing_expMode_deriv (γ := γ) x (N + 1)
  have h0 : Summable (fun n : ℕ ↦
      x n * (SmoothMulCircle.expFreq (γ := γ) (natEquivInt n)) ^ N *
        (SmoothMulCircle.expMode (γ := γ) (natEquivInt n)).logFun t) := by
    refine Summable.of_norm_bounded (summable_rapidlyDecreasing_expMode_deriv (γ := γ) x N)
      fun n ↦ ?_
    rw [norm_mul, SmoothMulCircle.norm_logFun_expMode, mul_one]
  refine hasDerivAt_tsum (α := ℕ)
    (g := fun n y ↦ x n * (SmoothMulCircle.expFreq (γ := γ) (natEquivInt n)) ^ N *
      (SmoothMulCircle.expMode (γ := γ) (natEquivInt n)).logFun y)
    (g' := fun n y ↦ x n * (SmoothMulCircle.expFreq (γ := γ) (natEquivInt n)) ^ (N + 1) *
      (SmoothMulCircle.expMode (γ := γ) (natEquivInt n)).logFun y)
    hu (fun n y ↦ ?_) (fun n y ↦ ?_) h0 t
  · have hd := (SmoothMulCircle.hasDerivAt_expMode_logFun (γ := γ) (natEquivInt n) y).const_mul
      (x n * (SmoothMulCircle.expFreq (γ := γ) (natEquivInt n)) ^ N)
    convert hd using 1
    rw [pow_succ]; ring
  · rw [norm_mul, SmoothMulCircle.norm_logFun_expMode, mul_one]

private lemma iteratedDeriv_tsum_rapidlyDecreasing (x : RapidlyDecreasingSeq) (N : ℕ) (t : ℝ) :
    iteratedDeriv N
      (fun y : ℝ ↦ ∑' n : ℕ, x n * (SmoothMulCircle.expMode (γ := γ) (natEquivInt n)).logFun y) t =
      ∑' n : ℕ, x n * (SmoothMulCircle.expFreq (γ := γ) (natEquivInt n)) ^ N *
        (SmoothMulCircle.expMode (γ := γ) (natEquivInt n)).logFun t := by
  induction N generalizing t with
  | zero =>
    simp [iteratedDeriv_zero]
  | succ N ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv N
        (fun y : ℝ ↦ ∑' n : ℕ, x n *
          (SmoothMulCircle.expMode (γ := γ) (natEquivInt n)).logFun y) =
        fun y ↦ ∑' n : ℕ, x n * (SmoothMulCircle.expFreq (γ := γ) (natEquivInt n)) ^ N *
          (SmoothMulCircle.expMode (γ := γ) (natEquivInt n)).logFun y :=
      funext ih
    rw [heq]
    exact (hasDerivAt_tsum_rapidlyDecreasing (γ := γ) x N t).deriv

lemma contDiff_tsum_rapidlyDecreasing (x : RapidlyDecreasingSeq) :
    ContDiff ℝ ∞
      (fun y : ℝ ↦ ∑' n : ℕ, x n *
        (SmoothMulCircle.expMode (γ := γ) (natEquivInt n)).logFun y) := by
  have hstep : ∀ k : ℕ, ∀ N : ℕ,
      ContDiff ℝ k (fun y : ℝ ↦
        ∑' n : ℕ, x n * (SmoothMulCircle.expFreq (γ := γ) (natEquivInt n)) ^ N *
          (SmoothMulCircle.expMode (γ := γ) (natEquivInt n)).logFun y) := by
    intro k
    induction k with
    | zero =>
      intro N
      change ContDiff ℝ 0 _
      rw [contDiff_zero]
      exact continuous_iff_continuousAt.2 fun t ↦
        (hasDerivAt_tsum_rapidlyDecreasing (γ := γ) x N t).continuousAt
    | succ k ih =>
      intro N
      rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast,
        contDiff_succ_iff_deriv]
      refine ⟨fun t ↦ (hasDerivAt_tsum_rapidlyDecreasing (γ := γ) x N t).differentiableAt,
        by simp, ?_⟩
      have hderiv_eq : deriv (fun y : ℝ ↦
          ∑' n : ℕ, x n * (SmoothMulCircle.expFreq (γ := γ) (natEquivInt n)) ^ N *
            (SmoothMulCircle.expMode (γ := γ) (natEquivInt n)).logFun y) =
          fun y : ℝ ↦ ∑' n : ℕ, x n *
            (SmoothMulCircle.expFreq (γ := γ) (natEquivInt n)) ^ (N + 1) *
            (SmoothMulCircle.expMode (γ := γ) (natEquivInt n)).logFun y :=
        funext fun t ↦ (hasDerivAt_tsum_rapidlyDecreasing (γ := γ) x N t).deriv
      rw [hderiv_eq]
      exact ih (N + 1)
  rw [contDiff_infty]
  intro k
  have h0 : (fun y : ℝ ↦ ∑' n : ℕ, x n *
      (SmoothMulCircle.expFreq (γ := γ) (natEquivInt n)) ^ 0 *
      (SmoothMulCircle.expMode (γ := γ) (natEquivInt n)).logFun y) =
      fun y : ℝ ↦ ∑' n : ℕ, x n * (SmoothMulCircle.expMode (γ := γ) (natEquivInt n)).logFun y := by
    ext y; simp
  rw [← h0]
  exact hstep k 0

/-- Inverse linear map reconstructing
$\phi(e^t) = \sum_{n=0}^\infty x_n e_{\mathrm{natEquivInt}(n)}(e^t)$
from a rapidly decreasing sequence `x : RapidlyDecreasingSeq`. -/
def rapidlyDecreasingToFourierLM :
    RapidlyDecreasingSeq →ₗ[ℂ] SmoothMulCircle γ where
  toFun x :=
    { logFun := fun y ↦ ∑' n : ℕ, x n * (SmoothMulCircle.expMode (γ := γ) (natEquivInt n)).logFun y
      smooth' := contDiff_tsum_rapidlyDecreasing (γ := γ) x
      periodic' := fun y ↦ by
        refine tsum_congr fun n ↦ ?_
        rw [(SmoothMulCircle.expMode (γ := γ) (natEquivInt n)).periodic' y] }
  map_add' x y := by
    ext t
    have hx : Summable (fun n : ℕ ↦
        x n * (SmoothMulCircle.expMode (γ := γ) (natEquivInt n)).logFun t) := by
      refine Summable.of_norm_bounded (summable_rapidlyDecreasing_expMode_deriv (γ := γ) x 0)
        fun n ↦ by rw [norm_mul, SmoothMulCircle.norm_logFun_expMode, mul_one, pow_zero, mul_one]
    have hy : Summable (fun n : ℕ ↦
        y n * (SmoothMulCircle.expMode (γ := γ) (natEquivInt n)).logFun t) := by
      refine Summable.of_norm_bounded (summable_rapidlyDecreasing_expMode_deriv (γ := γ) y 0)
        fun n ↦ by rw [norm_mul, SmoothMulCircle.norm_logFun_expMode, mul_one, pow_zero, mul_one]
    change (∑' n : ℕ, (x n + y n) *
        (SmoothMulCircle.expMode (γ := γ) (natEquivInt n)).logFun t) =
      (∑' n : ℕ, x n * (SmoothMulCircle.expMode (γ := γ) (natEquivInt n)).logFun t) +
      (∑' n : ℕ, y n * (SmoothMulCircle.expMode (γ := γ) (natEquivInt n)).logFun t)
    simp_rw [add_mul]
    exact hx.tsum_add hy
  map_smul' c x := by
    ext t
    change (∑' n : ℕ, (c * x n) *
        (SmoothMulCircle.expMode (γ := γ) (natEquivInt n)).logFun t) =
      c * ∑' n : ℕ, x n * (SmoothMulCircle.expMode (γ := γ) (natEquivInt n)).logFun t
    simp_rw [mul_assoc]
    exact tsum_mul_left

private lemma sum_add_tsum_ite_eq {α G : Type*} [DecidableEq α] [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G] {f : α → G} (hf : Summable f)
    (s : Finset α) :
    (∑ a ∈ s, f a) + (∑' a : α, if a ∈ s then 0 else f a) = ∑' a : α, f a := by
  have hsub := hf.sum_add_tsum_compl (s := s)
  have hcompl : (∑' a : ↑((s : Set α)ᶜ), f a.1) = ∑' a : α, if a ∈ s then 0 else f a := by
    rw [← tsum_subtype_eq_of_support_subset (s := (s : Set α)ᶜ)]
    · refine tsum_congr fun a ↦ ?_
      have ha : a.1 ∉ s := a.2
      simp [ha]
    · intro a ha
      rw [Function.mem_support] at ha
      intro hmem
      apply ha
      have hmem' : a ∈ s := hmem
      simp [hmem']
  rwa [hcompl] at hsub

variable (γ) in
/-- Canonical topological linear isomorphism between `SmoothMulCircle γ` and the rapidly
decreasing $\ell^1$-Köthe Fréchet space `RapidlyDecreasingSeq`. -/
def smoothMulCircleEquivRapidlyDecreasing :
    SmoothMulCircle γ ≃L[ℂ] RapidlyDecreasingSeq :=
  have hleft : (rapidlyDecreasingToFourierLM (γ := γ)).comp
      (fourierToRapidlyDecreasingLM (γ := γ)) = LinearMap.id := by
    ext1 φ
    ext t
    change (∑' n : ℕ, SmoothMulCircle.fourierCoeffCLM (natEquivInt n) φ *
        (SmoothMulCircle.expMode (γ := γ) (natEquivInt n)).logFun t) = φ.logFun t
    have hpt := SmoothMulCircle.hasSum_iteratedDeriv_fourier 0 φ t
    simp only [iteratedDeriv_zero] at hpt
    rw [natEquivInt.tsum_eq
      (fun m : ℤ ↦ SmoothMulCircle.fourierCoeffCLM m φ *
        (SmoothMulCircle.expMode (γ := γ) m).logFun t)]
    exact hpt.tsum_eq
  have hright : (fourierToRapidlyDecreasingLM (γ := γ)).comp
      (rapidlyDecreasingToFourierLM (γ := γ)) = LinearMap.id := by
    ext1 x
    refine KoetheSpace.ext_of_forall fun n ↦ ?_
    change SmoothMulCircle.fourierCoeffCLM (natEquivInt n)
      (rapidlyDecreasingToFourierLM (γ := γ) x) = x n
    let φ : SmoothMulCircle γ := rapidlyDecreasingToFourierLM (γ := γ) x
    have hlog_sum (s : Finset ℕ) :
        (∑ k ∈ s, x k • SmoothMulCircle.expMode (γ := γ) (natEquivInt k)).logFun =
          ∑ k ∈ s, x k • (SmoothMulCircle.expMode (γ := γ) (natEquivInt k)).logFun := by
      induction s using Finset.cons_induction with
      | empty => rfl
      | cons a s' ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, SmoothMulCircle.logFun_add,
          SmoothMulCircle.logFun_smul, ih]
    have hhas : HasSum
        (fun m : ℤ ↦ x (natEquivInt.symm m) • SmoothMulCircle.expMode (γ := γ) m) φ := by
      have hhas_nat :
          HasSum (fun k : ℕ ↦ x k • SmoothMulCircle.expMode (γ := γ) (natEquivInt k)) φ := by
        rw [HasSum, SmoothMulCircle.withSeminorms.tendsto_nhds _ _]
        intro N ε hε
        have hsumm := summable_rapidlyDecreasing_expMode_deriv (γ := γ) x N
        have hfin : ∀ᶠ s : Finset ℕ in Filter.atTop,
            ∑' k : ℕ, (if k ∈ s then (0 : ℝ) else
              ‖x k * (SmoothMulCircle.expFreq (γ := γ) (natEquivInt k)) ^ N‖) < ε := by
          obtain ⟨s₀, hs₀⟩ := Metric.tendsto_atTop.mp hsumm.hasSum (ε / 2) (half_pos hε)
          refine Filter.eventually_atTop.2 ⟨s₀, fun s hs ↦ ?_⟩
          have hsub := sum_add_tsum_ite_eq hsumm s
          have hdist := hs₀ s hs
          rw [Real.dist_eq, abs_lt] at hdist
          linarith
        filter_upwards [hfin] with s hs
        refine lt_of_le_of_lt ?_ hs
        refine SmoothMulCircle.seminorm_le_bound N _ fun t ↦ ?_
        have hfin_deriv : iteratedDeriv N
            (∑ k ∈ s, x k • SmoothMulCircle.expMode (γ := γ) (natEquivInt k)).logFun t =
            ∑ k ∈ s, x k * (SmoothMulCircle.expFreq (γ := γ) (natEquivInt k)) ^ N *
              (SmoothMulCircle.expMode (γ := γ) (natEquivInt k)).logFun t := by
          rw [hlog_sum s]
          have hiter := iteratedDeriv_sum (𝕜 := ℝ) (n := N) (I := s)
            (f := fun k ↦ x k • (SmoothMulCircle.expMode (γ := γ) (natEquivInt k)).logFun) (x := t)
            (fun k _ ↦ (((SmoothMulCircle.expMode (γ := γ) (natEquivInt k)).smooth N).const_smul
              (x k)).contDiffAt)
          rw [hiter]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [iteratedDeriv_const_smul_field, SmoothMulCircle.iteratedDeriv_expMode, smul_eq_mul,
            mul_assoc]
        have hphi_deriv : iteratedDeriv N φ.logFun t =
            ∑' k : ℕ, x k * (SmoothMulCircle.expFreq (γ := γ) (natEquivInt k)) ^ N *
              (SmoothMulCircle.expMode (γ := γ) (natEquivInt k)).logFun t :=
          iteratedDeriv_tsum_rapidlyDecreasing (γ := γ) x N t
        have hsumm_t : Summable (fun k : ℕ ↦
            x k * (SmoothMulCircle.expFreq (γ := γ) (natEquivInt k)) ^ N *
              (SmoothMulCircle.expMode (γ := γ) (natEquivInt k)).logFun t) := by
          refine Summable.of_norm_bounded hsumm fun k ↦ ?_
          rw [norm_mul, SmoothMulCircle.norm_logFun_expMode, mul_one]
        have hsub_deriv : iteratedDeriv N
            ((∑ k ∈ s, x k • SmoothMulCircle.expMode (γ := γ) (natEquivInt k)) - φ).logFun t =
            -(∑' k : ℕ, if k ∈ s then (0 : ℂ) else
              x k * (SmoothMulCircle.expFreq (γ := γ) (natEquivInt k)) ^ N *
                (SmoothMulCircle.expMode (γ := γ) (natEquivInt k)).logFun t) := by
          have hsub := iteratedDeriv_sub (𝕜 := ℝ) (n := N)
            (((∑ k ∈ s, x k • SmoothMulCircle.expMode (γ := γ)
              (natEquivInt k)).smooth N).contDiffAt (x := t))
            ((φ.smooth N).contDiffAt (x := t))
          rw [SmoothMulCircle.logFun_sub]
          change iteratedDeriv N
            ((∑ k ∈ s, x k • SmoothMulCircle.expMode (γ := γ) (natEquivInt k)).logFun -
              φ.logFun) t = _
          rw [hsub, hfin_deriv, hphi_deriv]
          have hsplit := sum_add_tsum_ite_eq hsumm_t s
          rw [← hsplit]; ring
        rw [hsub_deriv, norm_neg]
        have hsumm_tail : Summable (fun k : ℕ ↦ if k ∈ s then (0 : ℝ) else
            ‖x k * (SmoothMulCircle.expFreq (γ := γ) (natEquivInt k)) ^ N‖) :=
          Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity)
            (fun k ↦ by
              split_ifs
              · exact norm_nonneg _
              · exact le_rfl) hsumm
        have hnorm_le : ∀ k : ℕ,
            ‖if k ∈ s then (0 : ℂ) else
              x k * (SmoothMulCircle.expFreq (γ := γ) (natEquivInt k)) ^ N *
                (SmoothMulCircle.expMode (γ := γ) (natEquivInt k)).logFun t‖ ≤
            if k ∈ s then (0 : ℝ) else
              ‖x k * (SmoothMulCircle.expFreq (γ := γ) (natEquivInt k)) ^ N‖ := by
          intro k
          split_ifs
          · simp
          · rw [norm_mul, SmoothMulCircle.norm_logFun_expMode, mul_one]
        have hsumm_lhs : Summable (fun k : ℕ ↦
            ‖if k ∈ s then (0 : ℂ) else
              x k * (SmoothMulCircle.expFreq (γ := γ) (natEquivInt k)) ^ N *
                (SmoothMulCircle.expMode (γ := γ) (natEquivInt k)).logFun t‖) :=
          Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le hsumm_tail
        exact (norm_tsum_le_tsum_norm hsumm_lhs).trans (hsumm_lhs.tsum_le_tsum hnorm_le hsumm_tail)
      have hhas_comp : HasSum
          ((fun m : ℤ ↦ x (natEquivInt.symm m) • SmoothMulCircle.expMode (γ := γ) m) ∘ natEquivInt)
          φ := by
        refine hhas_nat.congr_fun fun k ↦ ?_
        simp [Function.comp_apply]
      exact (natEquivInt.hasSum_iff (f := fun m : ℤ ↦
        x (natEquivInt.symm m) • SmoothMulCircle.expMode (γ := γ) m)).1 hhas_comp
    have huniq := SmoothMulCircle.eq_fourierCoeffCLM_of_hasSum hhas (natEquivInt n)
    simpa using huniq.symm
  have hcont_fwd : Continuous (fourierToRapidlyDecreasingLM (γ := γ)) :=
    WithSeminorms.continuous_of_isBounded SmoothMulCircle.withSeminorms
      (KoetheSpace.withSeminorms ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix)
      (fourierToRapidlyDecreasingLM (γ := γ)) fun k ↦ by
        let S : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2
        have hS0 : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
        let C : ℝ := 2 * (4 * max (Real.log γ / (2 * Real.pi)) 1) ^ (k + 2) * S
        have hC0 : 0 ≤ C := by positivity
        refine ⟨{0, k + 2}, ⟨C, hC0⟩, fun φ ↦ ?_⟩
        change KoetheSpace.seminorm ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
            rapidlyDecreasingMatrix k (fourierToRapidlyDecreasingLM (γ := γ) φ) ≤
          C * ({0, k + 2} : Finset ℕ).sup (SmoothMulCircle.seminormFamily (γ := γ)) φ
        rw [KoetheSpace.seminorm_apply, norm_lp_one_eq_tsum]
        have hterm (n : ℕ) :
            ‖(KoetheSpace.weightMapLM ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
              rapidlyDecreasingMatrix k
              (fourierToRapidlyDecreasingLM (γ := γ) φ) : ℕ → ℂ) n‖ ≤
            ((4 * max (Real.log γ / (2 * Real.pi)) 1) ^ (k + 2) *
              (2 * ({0, k + 2} : Finset ℕ).sup (SmoothMulCircle.seminormFamily (γ := γ)) φ)) *
              (1 / ((n : ℝ) + 1) ^ 2) := by
          have hwcoord : (KoetheSpace.weightMapLM ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
              rapidlyDecreasingMatrix k
              (fourierToRapidlyDecreasingLM (γ := γ) φ) : ℕ → ℂ) n =
              (rapidlyDecreasingMatrix n k : ℂ) *
                SmoothMulCircle.fourierCoeffCLM (natEquivInt n) φ :=
            KoetheSpace.weightMapLM_apply_coord ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
              rapidlyDecreasingMatrix k (fourierToRapidlyDecreasingLM (γ := γ) φ) n
          rw [hwcoord]
          have hbd := fourierCoeff_rapidlyDecreasing_term_bound (γ := γ) k φ n
          have h0 : SmoothMulCircle.seminorm 0 φ ≤
              ({0, k + 2} : Finset ℕ).sup (SmoothMulCircle.seminormFamily (γ := γ)) φ :=
            Seminorm.le_def.1 (Finset.le_sup (f := SmoothMulCircle.seminormFamily (γ := γ))
              (by simp)) φ
          have hk2 : SmoothMulCircle.seminorm (k + 2) φ ≤
              ({0, k + 2} : Finset ℕ).sup (SmoothMulCircle.seminormFamily (γ := γ)) φ :=
            Seminorm.le_def.1 (Finset.le_sup (f := SmoothMulCircle.seminormFamily (γ := γ))
              (by simp)) φ
          refine hbd.trans ?_
          gcongr
          linarith
        have hsum_lhs : Summable (fun n : ℕ ↦
            ‖(KoetheSpace.weightMapLM ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
              rapidlyDecreasingMatrix k
              (fourierToRapidlyDecreasingLM (γ := γ) φ) : ℕ → ℂ) n‖) :=
          Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
            (summable_one_div_nat_add_one_sq.mul_left _)
        calc ∑' n : ℕ, ‖(KoetheSpace.weightMapLM ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
              rapidlyDecreasingMatrix k
              (fourierToRapidlyDecreasingLM (γ := γ) φ) : ℕ → ℂ) n‖
            ≤ ∑' n : ℕ, ((4 * max (Real.log γ / (2 * Real.pi)) 1) ^ (k + 2) *
                (2 * ({0, k + 2} : Finset ℕ).sup (SmoothMulCircle.seminormFamily (γ := γ)) φ)) *
                (1 / ((n : ℝ) + 1) ^ 2) :=
              hsum_lhs.tsum_le_tsum hterm (summable_one_div_nat_add_one_sq.mul_left _)
          _ = ((4 * max (Real.log γ / (2 * Real.pi)) 1) ^ (k + 2) *
                (2 * ({0, k + 2} : Finset ℕ).sup (SmoothMulCircle.seminormFamily (γ := γ)) φ)) *
                S := tsum_mul_left
          _ = C * ({0, k + 2} : Finset ℕ).sup (SmoothMulCircle.seminormFamily (γ := γ)) φ := by
              simp only [C]; ring
  have hcont_inv : Continuous (rapidlyDecreasingToFourierLM (γ := γ)) :=
    WithSeminorms.continuous_of_isBounded
      (KoetheSpace.withSeminorms ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix)
      SmoothMulCircle.withSeminorms
      (rapidlyDecreasingToFourierLM (γ := γ)) fun N ↦ by
        have hT : 0 < Real.log γ := Real.log_pos hγ.out
        set c : ℝ := 2 * Real.pi / Real.log γ
        have hc : 0 < c := div_pos (by positivity) hT
        refine ⟨{N}, ⟨c ^ N, by positivity⟩, fun x ↦ ?_⟩
        change SmoothMulCircle.seminorm N (rapidlyDecreasingToFourierLM (γ := γ) x) ≤
          c ^ N * ({N} : Finset ℕ).sup
            (KoetheSpace.seminorm ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix) x
        simp only [Finset.sup_singleton, KoetheSpace.seminorm_apply, norm_lp_one_eq_tsum]
        refine SmoothMulCircle.seminorm_le_bound N _ fun t ↦ ?_
        change ‖iteratedDeriv N
            (fun y : ℝ ↦ ∑' n : ℕ, x n *
              (SmoothMulCircle.expMode (γ := γ) (natEquivInt n)).logFun y) t‖ ≤ _
        rw [iteratedDeriv_tsum_rapidlyDecreasing (γ := γ) x N t]
        have hsumm_d := summable_rapidlyDecreasing_expMode_deriv (γ := γ) x N
        have hsumm_t : Summable (fun n : ℕ ↦
            ‖x n * (SmoothMulCircle.expFreq (γ := γ) (natEquivInt n)) ^ N *
              (SmoothMulCircle.expMode (γ := γ) (natEquivInt n)).logFun t‖) := by
          refine hsumm_d.congr fun n ↦ ?_
          rw [norm_mul (x n * (SmoothMulCircle.expFreq (γ := γ) (natEquivInt n)) ^ N),
            SmoothMulCircle.norm_logFun_expMode, mul_one]
        have hlp : Summable (fun n : ℕ ↦
            ‖(KoetheSpace.weightMapLM ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
              rapidlyDecreasingMatrix N x : ℕ → ℂ) n‖) := by
          have hmem := lp.memℓp (KoetheSpace.weightMapLM ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
            rapidlyDecreasingMatrix N x)
          rw [memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)] at hmem
          simpa using hmem
        have hle_n : ∀ n : ℕ,
            ‖x n * (SmoothMulCircle.expFreq (γ := γ) (natEquivInt n)) ^ N *
              (SmoothMulCircle.expMode (γ := γ) (natEquivInt n)).logFun t‖ ≤
            c ^ N * ‖(KoetheSpace.weightMapLM ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
              rapidlyDecreasingMatrix N x : ℕ → ℂ) n‖ := by
          intro n
          have hwcoord : (KoetheSpace.weightMapLM ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
              rapidlyDecreasingMatrix N x : ℕ → ℂ) n =
              (rapidlyDecreasingMatrix n N : ℂ) * x n :=
            KoetheSpace.weightMapLM_apply_coord ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
              rapidlyDecreasingMatrix N x n
          rw [hwcoord, norm_mul, SmoothMulCircle.norm_logFun_expMode, mul_one, norm_mul, norm_pow,
            SmoothMulCircle.norm_expFreq, rapidlyDecreasingMatrix_apply, norm_mul,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          have h1 : 2 * Real.pi * |(natEquivInt n : ℝ)| / Real.log γ ≤ c * ((n : ℝ) + 1) := by
            have hfactor : 2 * Real.pi * |(natEquivInt n : ℝ)| / Real.log γ =
                c * |(natEquivInt n : ℝ)| := by simp only [c]; ring
            rw [hfactor]
            exact mul_le_mul_of_nonneg_left (natEquivInt_natAbs_le n) hc.le
          have hpow : (2 * Real.pi * |(natEquivInt n : ℝ)| / Real.log γ) ^ N ≤
              c ^ N * ((n : ℝ) + 1) ^ N := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (by positivity) h1 N
          calc ‖x n‖ * (2 * Real.pi * |(natEquivInt n : ℝ)| / Real.log γ) ^ N
              ≤ ‖x n‖ * (c ^ N * ((n : ℝ) + 1) ^ N) :=
                mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
            _ = c ^ N * (((n : ℝ) + 1) ^ N * ‖x n‖) := by ring
        calc ‖∑' n : ℕ, x n * (SmoothMulCircle.expFreq (γ := γ) (natEquivInt n)) ^ N *
                (SmoothMulCircle.expMode (γ := γ) (natEquivInt n)).logFun t‖
            ≤ ∑' n : ℕ, ‖x n * (SmoothMulCircle.expFreq (γ := γ) (natEquivInt n)) ^ N *
                (SmoothMulCircle.expMode (γ := γ) (natEquivInt n)).logFun t‖ :=
              norm_tsum_le_tsum_norm hsumm_t
          _ ≤ ∑' n : ℕ, c ^ N * ‖(KoetheSpace.weightMapLM ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
                rapidlyDecreasingMatrix N x : ℕ → ℂ) n‖ :=
              hsumm_t.tsum_le_tsum hle_n (hlp.mul_left _)
          _ = c ^ N * ∑' n : ℕ, ‖(KoetheSpace.weightMapLM ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
                rapidlyDecreasingMatrix N x : ℕ → ℂ) n‖ := tsum_mul_left
  { toLinearEquiv := LinearEquiv.ofLinearMap (fourierToRapidlyDecreasingLM (γ := γ))
      (rapidlyDecreasingToFourierLM (γ := γ)) hright hleft
    continuous_toFun := hcont_fwd
    continuous_invFun := hcont_inv }

variable (γ) in
/-- `SmoothMulCircle γ` is a nuclear Fréchet space over `ℂ`. -/
theorem isNuclearSpace_smoothMulCircle :
    IsNuclearSpace ℂ (SmoothMulCircle γ) := by
  have hnuc : IsNuclearSpace ℂ RapidlyDecreasingSeq :=
    (KoetheSpace.isNuclearSpace_rapidlyDecreasing ℂ (lp (fun _ : ℕ ↦ ℂ) 1)).2.1
  exact IsNuclearSpace.of_continuousLinearEquiv (smoothMulCircleEquivRapidlyDecreasing γ)

variable (γ) in
/-- `SmoothMulCircle γ` is a Montel space over `ℂ` (every closed von Neumann bounded subset is
compact). -/
theorem montelSpace_smoothMulCircle :
    MontelSpace ℂ (SmoothMulCircle γ) := by
  have : IsNuclearSpace ℂ (SmoothMulCircle γ) := isNuclearSpace_smoothMulCircle γ
  have : IsSchwartzSpace ℂ (SmoothMulCircle γ) := IsNuclearSpace.toIsSchwartzSpace
  exact ⟨fun {_} hs_closed hs_bdd ↦
    IsSchwartzSpace.isCompact_of_isClosed_isVonNBounded hs_closed hs_bdd⟩

variable (γ) in
/-- `ExpSchwartzQuotient γ` ($\mathcal{S}_E(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})$) is a nuclear
Fréchet space over `ℂ`. -/
theorem isNuclearSpace_expSchwartzQuotient :
    IsNuclearSpace ℂ (ExpSchwartzQuotient γ) := by
  have : IsNuclearSpace ℂ (SmoothMulCircle γ) := isNuclearSpace_smoothMulCircle γ
  exact IsNuclearSpace.of_continuousLinearEquiv (expSchwartzQuotientEquiv γ)

variable (γ) in
/-- `ExpSchwartzQuotient γ` ($\mathcal{S}_E(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})$) is a Montel
space over `ℂ`. -/
theorem montelSpace_expSchwartzQuotient :
    MontelSpace ℂ (ExpSchwartzQuotient γ) := by
  have : IsNuclearSpace ℂ (ExpSchwartzQuotient γ) := isNuclearSpace_expSchwartzQuotient γ
  have : IsSchwartzSpace ℂ (ExpSchwartzQuotient γ) := IsNuclearSpace.toIsSchwartzSpace
  have : PolynormableSpace ℂ (ExpSchwartzQuotient γ) :=
    (instIsFrechetSpaceExpSchwartzQuotient γ).polynormableSpace
  have : CompleteSpace (ExpSchwartzQuotient γ) :=
    (instIsFrechetSpaceExpSchwartzQuotient γ).completeSpace
  exact ⟨fun {_} hs_closed hs_bdd ↦
    IsSchwartzSpace.isCompact_of_isClosed_isVonNBounded hs_closed hs_bdd⟩

end NuclearAndMontel

/-! ### 3. Shrinking, equicontinuous, regular, and unbounded exponential Schauder basis -/

section DualBasisAndUnboundedness

variable {γ : ℝ} [hγ : Fact (1 < γ)]

/-- **Equicontinuity of the Fourier coefficient functionals**:
$\{a_m\}_{m \in \mathbb{Z}}$ is uniformly equicontinuous on `SmoothMulCircle γ`. -/
theorem uniformEquicontinuous_fourierCoeffCLM :
    UniformEquicontinuous (fun m : ℤ ↦ (SmoothMulCircle.fourierCoeffCLM (γ := γ) m :
      SmoothMulCircle γ → ℂ)) := by
  refine PolynormableSpace.banach_steinhaus (𝓕 := SmoothMulCircle.fourierCoeffCLM (γ := γ))
    fun φ ↦ ?_
  rw [NormedSpace.isVonNBounded_iff']
  refine ⟨SmoothMulCircle.seminorm 0 φ, ?_⟩
  rintro _ ⟨m, rfl⟩
  exact SmoothMulCircle.norm_fourierCoeffCLM_le m φ

/-- **Strong boundedness of the Fourier coefficient functionals**:
$\{a_m\}_{m \in \mathbb{Z}}$ is von Neumann bounded in `StrongDual ℂ (SmoothMulCircle γ)`. -/
theorem isVonNBounded_range_fourierCoeffCLM :
    IsVonNBounded ℂ (Set.range (SmoothMulCircle.fourierCoeffCLM (γ := γ))) := by
  have h := uniformEquicontinuous_and_isVonNBounded_of_pointwise_bounded (γ := γ)
    (SmoothMulCircle.fourierCoeffCLM (γ := γ)) fun φ ↦ by
      rw [NormedSpace.isVonNBounded_iff']
      refine ⟨SmoothMulCircle.seminorm 0 φ, ?_⟩
      rintro _ ⟨m, rfl⟩
      exact SmoothMulCircle.norm_fourierCoeffCLM_le m φ
  exact h.2.2.2

/-- **Strong boundedness and equicontinuity on $\mathcal{S}_E(\mathbb{R}_{>0})'_\beta$**:
the transpose image $\{\Phi_\gamma'(a_m)\}_{m \in \mathbb{Z}}$ is uniformly equicontinuous on
`ExpSchwartzPosReal` and von Neumann bounded in `StrongDual ℂ ExpSchwartzPosReal`. -/
theorem uniformEquicontinuous_and_isVonNBounded_periodizeDualCLM_fourierCoeffCLM :
    UniformEquicontinuous (fun m : ℤ ↦
      (periodizeDualCLM γ (SmoothMulCircle.fourierCoeffCLM (γ := γ) m) :
        ExpSchwartzPosReal → ℂ)) ∧
    IsVonNBounded ℂ (Set.range fun m : ℤ ↦
      periodizeDualCLM γ (SmoothMulCircle.fourierCoeffCLM (γ := γ) m)) := by
  have h := uniformEquicontinuous_and_isVonNBounded_of_pointwise_bounded (γ := γ)
    (SmoothMulCircle.fourierCoeffCLM (γ := γ)) fun φ ↦ by
      rw [NormedSpace.isVonNBounded_iff']
      refine ⟨SmoothMulCircle.seminorm 0 φ, ?_⟩
      rintro _ ⟨m, rfl⟩
      exact SmoothMulCircle.norm_fourierCoeffCLM_le m φ
  exact ⟨h.1, h.2.2.1⟩

/-- **Shrinking basis property**: every continuous linear functional
$u \in \mathcal{D}(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})'_\beta$ admits the unconditional
strong-dual expansion $u = \sum_{m \in \mathbb{Z}} u(e_m) a_m$ in
`StrongDual ℂ (SmoothMulCircle γ)`. -/
theorem hasSum_strongDual_fourierCoeffCLM (u : StrongDual ℂ (SmoothMulCircle γ)) :
    HasSum (fun m : ℤ ↦ u (SmoothMulCircle.expMode (γ := γ) m) •
      SmoothMulCircle.fourierCoeffCLM (γ := γ) m) u := by
  have hT : 0 < Real.log γ := Real.log_pos hγ.out
  have hcont_u : Continuous (fun φ : SmoothMulCircle γ ↦ ‖u φ‖) := continuous_norm.comp u.continuous
  obtain ⟨s_u, C_u, -, hC_u⟩ := Seminorm.bound_of_continuous SmoothMulCircle.withSeminorms
    ((normSeminorm ℂ ℂ).comp u.toLinearMap) hcont_u
  let N₀ : ℕ := s_u.sup id
  have hu_bound : ∀ φ : SmoothMulCircle γ, ‖u φ‖ ≤
      (C_u : ℝ) * (s_u.sup (SmoothMulCircle.seminormFamily (γ := γ))) φ := hC_u
  have hsem_exp (m : ℤ) :
      (s_u.sup (SmoothMulCircle.seminormFamily (γ := γ))) (SmoothMulCircle.expMode (γ := γ) m) ≤
        1 + (2 * Real.pi * |(m : ℝ)| / Real.log γ) ^ N₀ := by
    have hle : ∀ j ∈ s_u, SmoothMulCircle.seminorm j (SmoothMulCircle.expMode (γ := γ) m) ≤
        1 + (2 * Real.pi * |(m : ℝ)| / Real.log γ) ^ N₀ := by
      intro j hj
      rw [SmoothMulCircle.seminorm_expMode]
      have hjN : j ≤ N₀ := Finset.le_sup (f := id) hj
      set r : ℝ := 2 * Real.pi * |(m : ℝ)| / Real.log γ
      have hr : 0 ≤ r := by positivity
      rcases le_total r 1 with hr1 | h1r
      · have hp : r ^ j ≤ 1 := pow_le_one₀ hr hr1
        linarith [pow_nonneg hr N₀]
      · have hp : r ^ j ≤ r ^ N₀ := pow_le_pow_right₀ h1r hjN
        linarith
    exact Seminorm.finset_sup_apply_le (by positivity) hle
  rw [HasSum, ← tendsto_sub_nhds_zero_iff]
  rw [(ContinuousLinearMap.hasBasis_nhds_zero_of_basis Metric.nhds_basis_ball).tendsto_right_iff]
  rintro ⟨B, ε⟩ ⟨hB_bdd, hε⟩
  obtain ⟨M₀, hM₀_pos, hM₀⟩ :=
    (SmoothMulCircle.withSeminorms.isVonNBounded_iff_seminorm_bounded.1 hB_bdd) N₀
  obtain ⟨M₂, hM₂_pos, hM₂⟩ :=
    (SmoothMulCircle.withSeminorms.isVonNBounded_iff_seminorm_bounded.1 hB_bdd) (N₀ + 2)
  obtain ⟨M_00, hM_00_pos, hM_00⟩ :=
    (SmoothMulCircle.withSeminorms.isVonNBounded_iff_seminorm_bounded.1 hB_bdd) 0
  obtain ⟨M_02, hM_02_pos, hM_02⟩ :=
    (SmoothMulCircle.withSeminorms.isVonNBounded_iff_seminorm_bounded.1 hB_bdd) 2
  let K : ℝ := (C_u : ℝ) *
    ((M_00 + (Real.log γ / (2 * Real.pi)) ^ 2 * M_02) +
      (M₀ + (Real.log γ / (2 * Real.pi)) ^ 2 * M₂))
  have hK0 : 0 ≤ K := by positivity
  have hsumm : Summable (fun m : ℤ ↦ K * ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹) :=
    SmoothMulCircle.summable_inv_one_add_sq_int.mul_left K
  obtain ⟨s₀, hs₀⟩ := Metric.tendsto_atTop.mp hsumm.hasSum (ε / 2) (half_pos hε)
  refine Filter.eventually_atTop.2 ⟨s₀, fun s hs ↦ ?_⟩
  intro φ hφB
  rw [Metric.mem_ball, dist_zero_right]
  have hval : ((∑ m ∈ s, u (SmoothMulCircle.expMode (γ := γ) m) •
      SmoothMulCircle.fourierCoeffCLM (γ := γ) m) - u) φ =
      -(∑' m : ℤ, if m ∈ s then (0 : ℂ) else
        u (SmoothMulCircle.expMode (γ := γ) m) *
          SmoothMulCircle.fourierCoeffCLM (γ := γ) m φ) := by
    have hu_has : HasSum (fun m : ℤ ↦
        u (SmoothMulCircle.fourierCoeffCLM (γ := γ) m φ •
          SmoothMulCircle.expMode (γ := γ) m)) (u φ) :=
      u.hasSum (SmoothMulCircle.hasSum_fourier_expansion φ)
    have hu_has' : HasSum (fun m : ℤ ↦
        u (SmoothMulCircle.expMode (γ := γ) m) *
          SmoothMulCircle.fourierCoeffCLM (γ := γ) m φ) (u φ) :=
      hu_has.congr_fun fun m ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    have hsplit := sum_add_tsum_ite_eq hu_has'.summable s
    rw [hu_has'.tsum_eq] at hsplit
    simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    rw [← hsplit]; ring
  rw [hval, norm_neg]
  have hterm_le : ∀ m : ℤ,
      ‖u (SmoothMulCircle.expMode (γ := γ) m) *
        SmoothMulCircle.fourierCoeffCLM (γ := γ) m φ‖ ≤
      K * ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹ := by
    intro m
    rw [norm_mul]
    have hu_m : ‖u (SmoothMulCircle.expMode (γ := γ) m)‖ ≤
        (C_u : ℝ) * (1 + (2 * Real.pi * |(m : ℝ)| / Real.log γ) ^ N₀) :=
      (hu_bound _).trans (mul_le_mul_of_nonneg_left (hsem_exp m) C_u.coe_nonneg)
    have hfc0 : ‖SmoothMulCircle.fourierCoeffCLM (γ := γ) m φ‖ * 1 ≤
        (M_00 + (Real.log γ / (2 * Real.pi)) ^ 2 * M_02) * ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹ := by
      have h0 := SmoothMulCircle.norm_fourierCoeff_mul_seminorm_expMode_le (γ := γ) 0 m φ
      rw [SmoothMulCircle.seminorm_expMode, pow_zero] at h0
      refine h0.trans ?_
      have h1 : SmoothMulCircle.seminorm 0 φ ≤ M_00 := (hM_00 φ hφB).le
      have h2 : SmoothMulCircle.seminorm 2 φ ≤ M_02 := (hM_02 φ hφB).le
      gcongr
    have hfcN : ‖SmoothMulCircle.fourierCoeffCLM (γ := γ) m φ‖ *
        (2 * Real.pi * |(m : ℝ)| / Real.log γ) ^ N₀ ≤
        (M₀ + (Real.log γ / (2 * Real.pi)) ^ 2 * M₂) * ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹ := by
      have hN := SmoothMulCircle.norm_fourierCoeff_mul_seminorm_expMode_le (γ := γ) N₀ m φ
      rw [SmoothMulCircle.seminorm_expMode] at hN
      refine hN.trans ?_
      have h1 : SmoothMulCircle.seminorm N₀ φ ≤ M₀ := (hM₀ φ hφB).le
      have h2 : SmoothMulCircle.seminorm (N₀ + 2) φ ≤ M₂ := (hM₂ φ hφB).le
      gcongr
    calc ‖u (SmoothMulCircle.expMode (γ := γ) m)‖ *
          ‖SmoothMulCircle.fourierCoeffCLM (γ := γ) m φ‖
        ≤ ((C_u : ℝ) * (1 + (2 * Real.pi * |(m : ℝ)| / Real.log γ) ^ N₀)) *
            ‖SmoothMulCircle.fourierCoeffCLM (γ := γ) m φ‖ :=
          mul_le_mul_of_nonneg_right hu_m (norm_nonneg _)
      _ = (C_u : ℝ) * (‖SmoothMulCircle.fourierCoeffCLM (γ := γ) m φ‖ * 1 +
            ‖SmoothMulCircle.fourierCoeffCLM (γ := γ) m φ‖ *
              (2 * Real.pi * |(m : ℝ)| / Real.log γ) ^ N₀) := by ring
      _ ≤ (C_u : ℝ) * ((M_00 + (Real.log γ / (2 * Real.pi)) ^ 2 * M_02) *
              ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹ +
            (M₀ + (Real.log γ / (2 * Real.pi)) ^ 2 * M₂) *
              ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left (add_le_add hfc0 hfcN) C_u.coe_nonneg
      _ = K * ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹ := by simp only [K]; ring
  have hsumm_tail : Summable (fun m : ℤ ↦ if m ∈ s then (0 : ℝ) else
      K * ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹) :=
    Summable.of_nonneg_of_le (fun m ↦ by split_ifs <;> positivity)
      (fun m ↦ by
        split_ifs
        · positivity
        · exact le_rfl) hsumm
  have hnorm_le : ∀ m : ℤ,
      ‖if m ∈ s then (0 : ℂ) else
        u (SmoothMulCircle.expMode (γ := γ) m) *
          SmoothMulCircle.fourierCoeffCLM (γ := γ) m φ‖ ≤
      if m ∈ s then (0 : ℝ) else K * ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹ := by
    intro m; split_ifs
    · simp
    · exact hterm_le m
  have hsumm_lhs : Summable (fun m : ℤ ↦
      ‖if m ∈ s then (0 : ℂ) else
        u (SmoothMulCircle.expMode (γ := γ) m) *
          SmoothMulCircle.fourierCoeffCLM (γ := γ) m φ‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le hsumm_tail
  have htail_lt : (∑' m : ℤ, if m ∈ s then (0 : ℝ) else K * ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹) < ε := by
    have hsub := sum_add_tsum_ite_eq hsumm s
    have hdist := hs₀ s hs
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  exact ((norm_tsum_le_tsum_norm hsumm_lhs).trans
    (hsumm_lhs.tsum_le_tsum hnorm_le hsumm_tail)).trans_lt htail_lt

/-- Uniqueness of strong-dual basis coefficients in `StrongDual ℂ (SmoothMulCircle γ)`. -/
theorem eq_eval_expMode_of_hasSum_strongDual {c : ℤ → ℂ} {u : StrongDual ℂ (SmoothMulCircle γ)}
    (hc : HasSum (fun m : ℤ ↦ c m • SmoothMulCircle.fourierCoeffCLM (γ := γ) m) u) (n : ℤ) :
    c n = u (SmoothMulCircle.expMode (γ := γ) n) := by
  let evalCLM : StrongDual ℂ (SmoothMulCircle γ) →L[ℂ] ℂ :=
    { toFun := fun v ↦ v (SmoothMulCircle.expMode (γ := γ) n)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_eval_const (SmoothMulCircle.expMode (γ := γ) n) }
  have h1 : HasSum (fun m : ℤ ↦ (c m • SmoothMulCircle.fourierCoeffCLM (γ := γ) m)
      (SmoothMulCircle.expMode (γ := γ) n))
      (u (SmoothMulCircle.expMode (γ := γ) n)) :=
    evalCLM.hasSum hc
  have h2 : (fun m : ℤ ↦ (c m • SmoothMulCircle.fourierCoeffCLM (γ := γ) m)
      (SmoothMulCircle.expMode (γ := γ) n)) = fun m : ℤ ↦ if m = n then c n else 0 := by
    ext m
    simp only [smul_apply, smul_eq_mul, SmoothMulCircle.fourierCoeffCLM_expMode]
    by_cases hmn : m = n
    · subst hmn; simp
    · simp [hmn]
  rw [h2] at h1
  exact (hasSum_ite_eq n (c n)).unique h1

/-- **Regularity of the exponential Schauder basis**: there exists a neighborhood
$U \in \mathcal{N}(0)$ in `SmoothMulCircle γ` such that $e_m \notin U$ for every
$m \in \mathbb{Z}$. -/
theorem regular_expMode :
    ∃ U ∈ 𝓝 (0 : SmoothMulCircle γ), ∀ m : ℤ, SmoothMulCircle.expMode (γ := γ) m ∉ U := by
  refine ⟨(SmoothMulCircle.seminorm (γ := γ) 0).ball 0 1,
    Seminorm.ball_mem_nhds (SmoothMulCircle.withSeminorms.continuous_seminorm 0) one_pos,
    fun m hm ↦ ?_⟩
  rw [Seminorm.mem_ball_zero, SmoothMulCircle.seminorm_expMode, pow_zero] at hm
  exact lt_irrefl (1 : ℝ) hm

/-- **Unboundedness of the exponential system**: for every $N \ge 1$, the seminorm
$p_N(e_m) = (2\pi |m| / \log \gamma)^N$ is unbounded as $|m| \to \infty$, so
$\{e_m\}_{m \in \mathbb{Z}}$ is not von Neumann bounded in `SmoothMulCircle γ`. -/
theorem not_isVonNBounded_range_expMode :
    ¬ IsVonNBounded ℂ (Set.range (SmoothMulCircle.expMode (γ := γ))) := by
  intro hbdd
  obtain ⟨M, -, hM⟩ :=
    (SmoothMulCircle.withSeminorms.isVonNBounded_iff_seminorm_bounded.1 hbdd) 1
  have hT : 0 < Real.log γ := Real.log_pos hγ.out
  obtain ⟨k, hk⟩ := exists_nat_gt (M * Real.log γ / (2 * Real.pi))
  have hm := hM (SmoothMulCircle.expMode (γ := γ) (k : ℤ)) ⟨(k : ℤ), rfl⟩
  rw [SmoothMulCircle.seminormFamily_apply, SmoothMulCircle.seminorm_expMode, pow_one,
    Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg k)] at hm
  have h1 : M * Real.log γ < 2 * Real.pi * (k : ℝ) := by
    have h2 := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hk
    linarith
  have h2 : 2 * Real.pi * (k : ℝ) < M * Real.log γ := (div_lt_iff₀ hT).mp hm
  linarith

/-! ### 4. Transport of the exponential Schauder basis to quotient space -/

variable (γ) in
/-- The `m`-th exponential basis element in $\mathcal{S}_E(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})$
(`ExpSchwartzQuotient γ`), transported along `(expSchwartzQuotientEquiv γ).symm`. -/
def quotientExpMode (m : ℤ) : ExpSchwartzQuotient γ :=
  (expSchwartzQuotientEquiv γ).symm (SmoothMulCircle.expMode (γ := γ) m)

variable (γ) in
/-- The `m`-th continuous Fourier coefficient functional on
$\mathcal{S}_E(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})$ (`ExpSchwartzQuotient γ`). -/
def quotientFourierCoeffCLM (m : ℤ) :
    StrongDual ℂ (ExpSchwartzQuotient γ) :=
  (SmoothMulCircle.fourierCoeffCLM (γ := γ) m).comp
    (expSchwartzQuotientEquiv γ).toContinuousLinearMap

@[simp, grind =]
lemma quotientFourierCoeffCLM_quotientExpMode (m n : ℤ) :
    quotientFourierCoeffCLM γ m (quotientExpMode γ n) = if m = n then 1 else 0 := by
  change SmoothMulCircle.fourierCoeffCLM (γ := γ) m
      ((expSchwartzQuotientEquiv γ) ((expSchwartzQuotientEquiv γ).symm
        (SmoothMulCircle.expMode (γ := γ) n))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact SmoothMulCircle.fourierCoeffCLM_expMode m n

/-- Unconditional Schauder basis expansion in `ExpSchwartzQuotient γ`. -/
theorem hasSum_quotient_fourier_expansion (q : ExpSchwartzQuotient γ) :
    HasSum (fun m : ℤ ↦ quotientFourierCoeffCLM γ m q • quotientExpMode γ m) q := by
  have h := (expSchwartzQuotientEquiv γ).symm.toContinuousLinearMap.hasSum
    (SmoothMulCircle.hasSum_fourier_expansion (expSchwartzQuotientEquiv γ q))
  simpa [quotientFourierCoeffCLM, quotientExpMode] using h

/-- Shrinking basis expansion on `StrongDual ℂ (ExpSchwartzQuotient γ)`. -/
theorem hasSum_strongDual_quotientFourierCoeffCLM (v : StrongDual ℂ (ExpSchwartzQuotient γ)) :
    HasSum (fun m : ℤ ↦ v (quotientExpMode γ m) • quotientFourierCoeffCLM γ m) v := by
  let u : StrongDual ℂ (SmoothMulCircle γ) :=
    v.comp (expSchwartzQuotientEquiv γ).symm.toContinuousLinearMap
  have h := (ContinuousLinearMap.precomp ℂ
    (expSchwartzQuotientEquiv γ).toContinuousLinearMap).hasSum
    (hasSum_strongDual_fourierCoeffCLM (γ := γ) u)
  have htarget : (ContinuousLinearMap.precomp ℂ
      (expSchwartzQuotientEquiv γ).toContinuousLinearMap) u = v := by
    ext q
    simp [u]
  rw [htarget] at h
  refine h.congr_fun fun m ↦ ?_
  ext q
  simp [u, quotientExpMode, quotientFourierCoeffCLM]

/-- **Unboundedness of the exponential basis in
$\mathcal{S}_E(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})$**:
$\{e_m\}_{m \in \mathbb{Z}}$ is not von Neumann bounded in `ExpSchwartzQuotient γ`. -/
theorem not_isVonNBounded_range_quotientExpMode :
    ¬ IsVonNBounded ℂ (Set.range (quotientExpMode γ)) := by
  intro hbdd
  have himg := hbdd.image (expSchwartzQuotientEquiv γ).toContinuousLinearMap
  have heq : (expSchwartzQuotientEquiv γ).toContinuousLinearMap ''
      Set.range (quotientExpMode γ) = Set.range (SmoothMulCircle.expMode (γ := γ)) := by
    ext φ
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
      refine ⟨m, ?_⟩
      exact ((expSchwartzQuotientEquiv γ).apply_symm_apply _).symm
    · rintro ⟨m, rfl⟩
      refine ⟨quotientExpMode γ m, ⟨m, rfl⟩, ?_⟩
      exact (expSchwartzQuotientEquiv γ).apply_symm_apply _
  rw [heq] at himg
  exact not_isVonNBounded_range_expMode (γ := γ) himg

end DualBasisAndUnboundedness

/-! ### 5. Intended-domain witness at $\gamma = 2$ -/

section Witness

/-- Concrete intended-domain witness at $\gamma = 2 > 1$:
- $\Phi_2 : \mathcal{S}_E(\mathbb{R}_{>0}) \to \mathcal{D}(\mathbb{R}_{>0}/2^{\mathbb{Z}})$
  is surjective and open, inducing a topological linear isomorphism
  $\mathcal{S}_E(\mathbb{R}_{>0}/2^{\mathbb{Z}}) \simeq_L
  \mathcal{D}(\mathbb{R}_{>0}/2^{\mathbb{Z}})$;
- both spaces are nuclear Fréchet Montel spaces over `ℂ`;
- the exponential system $\{e_m\}_{m \in \mathbb{Z}}$ is a regular, shrinking, unbounded
  Schauder basis whose dual functionals $\{a_m\}_{m \in \mathbb{Z}}$ are equicontinuous and
  strongly bounded, with exact seminorm $p_1(e_1) = 2\pi / \log 2 > 0$. -/
theorem sec4_2_1P2_gamma_two_witness :
    let _ : Fact ((1 : ℝ) < 2) := ⟨by norm_num⟩
    Function.Surjective (periodizeCLM (2 : ℝ)) ∧
    IsOpenMap (periodizeCLM (2 : ℝ)) ∧
    IsNuclearSpace ℂ (SmoothMulCircle (2 : ℝ)) ∧
    MontelSpace ℂ (SmoothMulCircle (2 : ℝ)) ∧
    IsNuclearSpace ℂ (ExpSchwartzQuotient (2 : ℝ)) ∧
    MontelSpace ℂ (ExpSchwartzQuotient (2 : ℝ)) ∧
    IsVonNBounded ℂ (Set.range (SmoothMulCircle.fourierCoeffCLM (γ := (2 : ℝ)))) ∧
    ¬ IsVonNBounded ℂ (Set.range (SmoothMulCircle.expMode (γ := (2 : ℝ)))) ∧
    ¬ IsVonNBounded ℂ (Set.range (quotientExpMode (2 : ℝ))) ∧
    SmoothMulCircle.seminorm 1 (SmoothMulCircle.expMode (γ := (2 : ℝ)) 1) =
      2 * Real.pi / Real.log 2 := by
  dsimp only
  let _ : Fact ((1 : ℝ) < 2) := ⟨by norm_num⟩
  refine ⟨surjective_periodizeCLM, isOpenMap_periodizeCLM,
    isNuclearSpace_smoothMulCircle 2, montelSpace_smoothMulCircle 2,
    isNuclearSpace_expSchwartzQuotient 2, montelSpace_expSchwartzQuotient 2,
    isVonNBounded_range_fourierCoeffCLM,
    not_isVonNBounded_range_expMode,
    not_isVonNBounded_range_quotientExpMode, ?_⟩
  rw [SmoothMulCircle.seminorm_expMode, pow_one]
  simp

end Witness

end PeriodicSchauder
