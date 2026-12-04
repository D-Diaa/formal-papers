/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.KotheSeqSpace.Basic
public import PaperLib.Analysis.LocallyConvex.AnalyticSchwartz
public import PaperLib.Analysis.LocallyConvex.AnalyticSchwartz.PeriodDivision
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_2_1P1.SmoothPeriodic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Periodic Smooth Functions $S(\mathbb{R}_{>0} / \gamma^{\mathbb{Z}})$ and $\Phi_\gamma$

This module constructs the canonical Fréchet space of rapidly decreasing bilateral sequences
`RapidSeq` ($s(\mathbb{Z}) = \lambda_1(\mathrm{rapidlyDecreasingMatrix}, \mathbb{Z})$) and the
canonical periodized evaluation map
$$\Phi_\gamma : AS(\mathbb{C}) / (1 - \gamma^{-s}) AS(\mathbb{C}) \xrightarrow{\;\sim\;}
  s(\mathbb{Z}) \simeq S(\mathbb{R}_{>0} / \gamma^{\mathbb{Z}})$$
for every $\gamma > 1$, sending a class $[\varphi]$ to its evaluation sequence
$(\varphi(z_m))_{m \in \mathbb{Z}}$ at the periodic zeros $z_m = 2\pi i m / \log \gamma$
(equivalently, the Fourier coefficients of the smooth periodic function
$\sum_{m \in \mathbb{Z}} \varphi(z_m) e^{2\pi i m x / \log \gamma}$ on the compact circle
$\mathbb{R} / (\log \gamma)\mathbb{Z} \cong \mathbb{R}_{>0} / \gamma^{\mathbb{Z}}$).

1. **Rapidly decreasing sequence space `RapidSeq` and absolute Schauder basis**:
   `RapidSeq := KotheSeqSpace ℂ KotheSeqSpace.rapidlyDecreasingMatrix 1` is a complex Fréchet space
   whose canonical unit vectors `rapidSingle m` and coordinate functionals `rapidCoord m` form an
   **absolute Schauder basis** (`isAbsoluteSchauderBasis_rapidSeq`), and whose strong dual
   `StrongDual ℂ RapidSeq` admits the canonical biorthogonal dual basis (`rapidCoord m`) as an
   **unconditional Schauder basis** (`isUnconditionalSchauderBasis_strongDual_rapidSeq`).
2. **Smooth Fourier series reconstruction on `AddCircle (Real.log γ)`**:
   for every sequence `c : RapidSeq` and $\gamma > 1$, the Fourier series
   $x \mapsto \sum_{m \in \mathbb{Z}} c_m \, e^{2\pi i m x / \log \gamma}$ converges uniformly and
   absolutely on `AddCircle (Real.log γ)` to a continuous periodic function `fourierSeries hγ c`
   whose $m$-th Fourier coefficient equals `c m` (`fourierCoeff_fourierSeries`).
3. **The canonical Fréchet isomorphism $\Phi_\gamma$ for
   $AS(\mathbb{C}) / (1 - \gamma^{-s}) AS(\mathbb{C})$**:
   - The zero-lattice restriction map `evalZeroLatticeCLM hγ : AnalyticSchwartz →L[ℂ] RapidSeq`
     sending $\varphi \mapsto (\varphi(z_m))_{m \in \mathbb{Z}}$ has kernel precisely
     `LinearMap.range (mulGammaCLM γ).toLinearMap`.
   - Using explicit Gaussian Lagrange interpolants
     $L_{\gamma, m}(s) = e^{(s - z_m)^2} \cdot \frac{1 - \gamma^{-s}}{\log \gamma \cdot (s - z_m)}$,
     every rapidly decreasing sequence `c : RapidSeq` lifts continuously to an element
     `interpCLM hγ c : AnalyticSchwartz` satisfying `(interpCLM hγ c) z_m = c m` for all
     $m \in \mathbb{Z}$.
   - Consequently, `evalZeroLatticeCLM hγ` descends to a **topological linear isomorphism**
     `quotientGammaCLE hγ : (AS(ℂ) ⧸ (1 - γ^{-s}) AS(ℂ)) ≃L[ℂ] RapidSeq`
     with inverse `mkQ ∘ interpCLM hγ`, yielding:
     - an **absolute Schauder basis** of $AS(\mathbb{C}) / (1 - \gamma^{-s}) AS(\mathbb{C})$
       (pre-image of the exponential basis under $\Phi_\gamma$),
     - an **unconditional Schauder basis** of the strong dual
       `StrongDual ℂ (AS(ℂ) ⧸ (1 - γ^{-s}) AS(ℂ))` (image of the dual basis under $\Phi_\gamma'$),
     - and the renormalized absolute Schauder basis on the double quotient
       $(1 - \gamma^{-s}) AS(\mathbb{C}) / (1 - \gamma^{-s})^2 AS(\mathbb{C})$ with the exact
       derivative evaluation formula
       $\delta_{z_m}(P_\gamma^{-1} \varphi) = \varphi'(z_m) / (\log \gamma \cdot \gamma^{-z_m}) =
       \varphi'(z_m) / \log \gamma$.

## Main declarations

- `PeriodicSchauder.RapidSeq`, `PeriodicSchauder.isAbsoluteSchauderBasis_rapidSeq`,
  `PeriodicSchauder.isUnconditionalSchauderBasis_strongDual_rapidSeq`
- `PeriodicSchauder.fourierSeries`, `PeriodicSchauder.fourierCoeff_fourierSeries`
- `PeriodicSchauder.gammaZeroPoint`, `PeriodicSchauder.evalZeroLatticeCLM`,
  `PeriodicSchauder.ker_evalZeroLatticeCLM`, `PeriodicSchauder.lagrangeBasis`,
  `PeriodicSchauder.lagrangeBasis_apply_zeroPoint`, `PeriodicSchauder.interpCLM`,
  `PeriodicSchauder.evalZeroLatticeCLM_interpCLM`
- `PeriodicSchauder.quotientGammaCLE`,
  `PeriodicSchauder.quotientGamma_isAbsoluteSchauderBasis`,
  `PeriodicSchauder.quotientGamma_strongDual_isUnconditionalSchauderBasis`,
  `PeriodicSchauder.doubleQuotientGamma_isAbsoluteSchauderBasis`,
  `PeriodicSchauder.doubleQuotientGamma_strongDual_isUnconditionalSchauderBasis`,
  `PeriodicSchauder.doubleQuotientGamma_dualBasis_apply`

## Source correspondence

- Section 4.6.1, equations (4.6.1.29)–(4.6.1.30) and closing discussion of the
  $G = \mathbb{R}_{>0}$, $\chi = 1$, $S = (\gamma, \gamma)$ multiplicity-$2$ model.
-/

@[expose] public section

open Filter Function Metric PaperLib Set Topology
open scoped BigOperators NNReal Real

namespace PeriodicSchauder

open PaperLib.LocallyConvex

/-! ### 1. The rapidly decreasing sequence space `RapidSeq` ($s(\mathbb{Z})$) and its bases -/

/-- The nuclear Fréchet space `s(ℤ)` of rapidly decreasing bilateral complex sequences, realized
as `KotheSeqSpace ℂ KotheSeqSpace.rapidlyDecreasingMatrix 1`. -/
abbrev RapidSeq : Type := KotheSeqSpace ℂ KotheSeqSpace.rapidlyDecreasingMatrix 1

/-- Canonical `m`-th unit vector in `RapidSeq`. -/
noncomputable def rapidSingle (m : ℤ) : RapidSeq :=
  KotheSeqSpace.single (A := KotheSeqSpace.rapidlyDecreasingMatrix) (p := 1) m (1 : ℂ)

/-- Canonical `m`-th coordinate functional on `RapidSeq`. -/
noncomputable def rapidCoord (m : ℤ) : StrongDual ℂ RapidSeq :=
  KotheSeqSpace.coordCLM (𝕜 := ℂ) (A := KotheSeqSpace.rapidlyDecreasingMatrix) (p := 1) m

@[simp, grind =]
theorem rapidCoord_apply (m : ℤ) (x : RapidSeq) : rapidCoord m x = x m := rfl

/-- The canonical unit vectors `rapidSingle` and coordinate functionals `rapidCoord` form an
absolute Schauder basis of `RapidSeq`. -/
theorem isAbsoluteSchauderBasis_rapidSeq :
    IsAbsoluteSchauderBasis rapidSingle rapidCoord := by
  rw [isAbsoluteSchauderBasis_iff]
  refine ⟨⟨(isBiorthogonalSystem_iff _ _).mpr ⟨fun m ↦ KotheSeqSpace.single_apply_self
        (A := KotheSeqSpace.rapidlyDecreasingMatrix) (p := 1) m (1 : ℂ),
      fun m n hmn ↦ KotheSeqSpace.single_apply_ne
        (A := KotheSeqSpace.rapidlyDecreasingMatrix) (p := 1) hmn (1 : ℂ)⟩,
      fun x ↦ KotheSeqSpace.hasSum_smul_single_one x⟩, fun p hp x ↦ ?_⟩
  obtain ⟨s, C, hle⟩ :=
    Seminorm.bound_of_continuous (KotheSeqSpace.withSeminorms ℂ
      KotheSeqSpace.rapidlyDecreasingMatrix 1) p hp
  let k : ℕ := s.sup id
  have hle_k : ∀ j ∈ s,
      KotheSeqSpace.seminorm ℂ KotheSeqSpace.rapidlyDecreasingMatrix 1 j ≤
        KotheSeqSpace.seminorm ℂ KotheSeqSpace.rapidlyDecreasingMatrix 1 k :=
    fun j hj ↦ KotheSeqSpace.monotone_seminorm (Finset.le_sup (f := id) hj)
  have hsup_le : s.sup (KotheSeqSpace.seminorm ℂ KotheSeqSpace.rapidlyDecreasingMatrix 1) ≤
      KotheSeqSpace.seminorm ℂ KotheSeqSpace.rapidlyDecreasingMatrix 1 k :=
    Finset.sup_le hle_k
  have hsum : Summable (fun m : ℤ ↦ ‖x m‖ * KotheSeqSpace.rapidlyDecreasingMatrix m k) := by
    have hx := (KotheSeqSpace.isKotheSeq_of_one_le_iff le_rfl).mp x.mem k
    exact hx.congr fun m ↦ by simp only [Real.rpow_one]
  refine (hsum.mul_left (C : ℝ)).of_nonneg_of_le (fun m ↦ mul_nonneg (norm_nonneg _)
    (apply_nonneg p _)) fun m ↦ ?_
  have hp_le : p (rapidSingle m) ≤
      (C : ℝ) * KotheSeqSpace.rapidlyDecreasingMatrix m k := by
    have h1 := hle.2 (rapidSingle m)
    have h2 := hsup_le (rapidSingle m)
    have h3 : KotheSeqSpace.seminorm ℂ KotheSeqSpace.rapidlyDecreasingMatrix 1 k (rapidSingle m) =
        KotheSeqSpace.rapidlyDecreasingMatrix m k := by
      simpa only [rapidSingle, norm_one, one_mul] using
        KotheSeqSpace.seminorm_single (𝕜 := ℂ) (A := KotheSeqSpace.rapidlyDecreasingMatrix)
          (p := 1) k m (1 : ℂ)
    rw [_root_.smul_apply, NNReal.smul_def, smul_eq_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans_eq h3) C.coe_nonneg)
  calc ‖rapidCoord m x‖ * p (rapidSingle m)
      ≤ ‖x m‖ * ((C : ℝ) * KotheSeqSpace.rapidlyDecreasingMatrix m k) :=
        mul_le_mul_of_nonneg_left hp_le (norm_nonneg _)
    _ = (C : ℝ) * (‖x m‖ * KotheSeqSpace.rapidlyDecreasingMatrix m k) := by ring

/-- Evaluation of a strong-dual element `φ : StrongDual ℂ RapidSeq` at `rapidSingle m`,
bundled as a continuous linear functional on `StrongDual ℂ RapidSeq`. -/
noncomputable def rapidDualCoord (m : ℤ) : StrongDual ℂ (StrongDual ℂ RapidSeq) :=
  { toFun := fun φ ↦ φ (rapidSingle m)
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := continuous_eval_const (rapidSingle m) }

@[simp, grind =]
theorem rapidDualCoord_apply (m : ℤ) (φ : StrongDual ℂ RapidSeq) :
    rapidDualCoord m φ = φ (rapidSingle m) := rfl

/-- Bounded sets in `RapidSeq` are uniformly controlled in every weight seminorm, and for any
continuous functional `φ : StrongDual ℂ RapidSeq`, the finite partial sums
`∑ m ∈ s, φ (rapidSingle m) • rapidCoord m` converge uniformly on every von Neumann bounded set
to `φ` — establishing that `(rapidCoord, rapidDualCoord)` is an unconditional Schauder basis of
the strong dual `StrongDual ℂ RapidSeq`. -/
theorem isUnconditionalSchauderBasis_strongDual_rapidSeq :
    IsUnconditionalSchauderBasis rapidCoord rapidDualCoord := by
  refine ⟨(isBiorthogonalSystem_iff _ _).mpr ⟨fun m ↦ KotheSeqSpace.single_apply_self
        (A := KotheSeqSpace.rapidlyDecreasingMatrix) (p := 1) m (1 : ℂ),
    fun m n hmn ↦ KotheSeqSpace.single_apply_ne
      (A := KotheSeqSpace.rapidlyDecreasingMatrix) (p := 1) (Ne.symm hmn) (1 : ℂ)⟩, fun φ ↦ ?_⟩
  have hbasis := ContinuousLinearMap.hasBasis_nhds_zero_of_basis
    (𝕜₁ := ℂ) (𝕜₂ := ℂ) (E := RapidSeq) (F := ℂ) (σ := RingHom.id ℂ)
    Metric.nhds_basis_ball
  rw [HasSum, tendsto_iff_forall_eventually_mem]
  intro U hU
  have hmem0 : (fun ψ : StrongDual ℂ RapidSeq ↦ ψ + φ) ⁻¹' U ∈ 𝓝 (0 : StrongDual ℂ RapidSeq) := by
    have hcont : Continuous (fun ψ : StrongDual ℂ RapidSeq ↦ ψ + φ) :=
      continuous_id.add continuous_const
    exact hcont.continuousAt.preimage_mem_nhds (by simpa only [zero_add] using hU)
  obtain ⟨⟨B, ε⟩, ⟨hB_vonn, hε_pos⟩, hB_sub⟩ := hbasis.mem_iff.mp hmem0
  obtain ⟨s, C, hφ_le⟩ :=
    Seminorm.bound_of_continuous (KotheSeqSpace.withSeminorms ℂ
      KotheSeqSpace.rapidlyDecreasingMatrix 1) φ.toSeminorm
      (continuous_norm.comp φ.continuous)
  let k : ℕ := s.sup id
  have hφ_k : ∀ x : RapidSeq,
      ‖φ x‖ ≤ (C : ℝ) * KotheSeqSpace.seminorm ℂ KotheSeqSpace.rapidlyDecreasingMatrix 1 k x := by
    intro x
    have h1 := hφ_le.2 x
    have hsup : s.sup (KotheSeqSpace.seminorm ℂ KotheSeqSpace.rapidlyDecreasingMatrix 1) ≤
        KotheSeqSpace.seminorm ℂ KotheSeqSpace.rapidlyDecreasingMatrix 1 k :=
      Finset.sup_le fun j hj ↦ KotheSeqSpace.monotone_seminorm (Finset.le_sup (f := id) hj)
    have h2 := hsup x
    rw [_root_.smul_apply, NNReal.smul_def, smul_eq_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h2 C.coe_nonneg)
  have hB_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ B,
      KotheSeqSpace.seminorm ℂ KotheSeqSpace.rapidlyDecreasingMatrix 1 (k + 1) x ≤ M := by
    have hball :
        (KotheSeqSpace.seminorm ℂ KotheSeqSpace.rapidlyDecreasingMatrix 1 (k + 1)).ball 0 1 ∈
        𝓝 (0 : RapidSeq) :=
      (KotheSeqSpace.seminorm ℂ KotheSeqSpace.rapidlyDecreasingMatrix 1 (k + 1)).ball_mem_nhds
        ((KotheSeqSpace.withSeminorms ℂ KotheSeqSpace.rapidlyDecreasingMatrix 1).continuous_seminorm
          (k + 1)) one_pos
    obtain ⟨r, hr_pos, hr⟩ := (hB_vonn hball).exists_pos
    obtain ⟨a, ha⟩ := NormedField.exists_lt_norm ℂ r
    have ha_pos : 0 < ‖a‖ := hr_pos.trans ha
    refine ⟨‖a‖, ha_pos.le, fun x hx ↦ ?_⟩
    have hmem_ball := hr a (le_of_lt ha) hx
    rcases hmem_ball with ⟨y, hy, hyx⟩
    rw [Seminorm.mem_ball_zero] at hy
    rw [← hyx, map_smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left hy.le ha_pos.le).trans_eq (mul_one _)
  obtain ⟨M, -, hBM⟩ := hB_bdd
  obtain ⟨N, hN⟩ := exists_nat_gt (((C : ℝ) * M) / ε)
  let F₀ : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  change ∀ᶠ F : Finset ℤ in atTop, ∑ m ∈ F, rapidDualCoord m φ • rapidCoord m ∈ U
  rw [Filter.eventually_atTop]
  refine ⟨F₀, fun F hF ↦ ?_⟩
  have hmem_ball : (∑ m ∈ F, rapidDualCoord m φ • rapidCoord m) - φ ∈
      {f : StrongDual ℂ RapidSeq | ∀ x ∈ B, f x ∈ Metric.ball (0 : ℂ) ε} := by
    intro x hxB
    rw [Metric.mem_ball, dist_zero_right]
    have hsum_x : HasSum (fun m : ℤ ↦ x m * φ (rapidSingle m)) (φ x) := by
      have h := (KotheSeqSpace.hasSum_smul_single_one x).map φ.toLinearMap φ.continuous
      exact h.congr_fun fun m ↦ by simp [rapidSingle, map_smul, smul_eq_mul]
    have hsum_F : (∑ m ∈ F, rapidDualCoord m φ • rapidCoord m) x =
        ∑ m ∈ F, x m * φ (rapidSingle m) := by
      rw [_root_.sum_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [_root_.smul_apply, rapidDualCoord_apply, rapidCoord_apply, smul_eq_mul, mul_comm]
    rw [_root_.sub_apply, hsum_F]
    have htail_sum : HasSum (fun m : ℤ ↦ if m ∈ F then (0 : ℂ) else -(x m * φ (rapidSingle m)))
        ((∑ m ∈ F, x m * φ (rapidSingle m)) - φ x) := by
      have hfin : HasSum (fun m : ℤ ↦ if m ∈ F then x m * φ (rapidSingle m) else 0)
          (∑ m ∈ F, x m * φ (rapidSingle m)) := by
        simpa only [Finset.sum_ite_mem, Finset.inter_self] using
          hasSum_sum_of_ne_finset_zero (s := F)
            (f := fun m : ℤ ↦ if m ∈ F then x m * φ (rapidSingle m) else 0)
            fun b hb ↦ by simp [hb]
      have hsub := hfin.sub hsum_x
      refine hsub.congr_fun fun m ↦ ?_
      by_cases hm : m ∈ F <;> simp [hm]
    have hnorm_summable : Summable (fun m : ℤ ↦
        ‖if m ∈ F then (0 : ℂ) else -(x m * φ (rapidSingle m))‖) := by
      have hx_k : Summable (fun m : ℤ ↦ ‖x m‖ * KotheSeqSpace.rapidlyDecreasingMatrix m k) := by
        simpa only [Real.rpow_one] using
          (KotheSeqSpace.isKotheSeq_of_one_le_iff le_rfl).mp x.mem k
      refine (hx_k.mul_left (C : ℝ)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
      by_cases hm : m ∈ F
      · simp only [hm, ↓reduceIte, norm_zero]
        exact mul_nonneg C.coe_nonneg (mul_nonneg (norm_nonneg _)
          (KotheSeqSpace.isKotheMatrix_rapidlyDecreasing.nonneg m k))
      · simp only [hm, ↓reduceIte, norm_neg, norm_mul]
        have hφm : ‖φ (rapidSingle m)‖ ≤
            (C : ℝ) * KotheSeqSpace.rapidlyDecreasingMatrix m k := by
          have := hφ_k (rapidSingle m)
          simpa only [rapidSingle, KotheSeqSpace.seminorm_single, norm_one, one_mul] using this
        calc ‖x m‖ * ‖φ (rapidSingle m)‖
            ≤ ‖x m‖ * ((C : ℝ) * KotheSeqSpace.rapidlyDecreasingMatrix m k) :=
              mul_le_mul_of_nonneg_left hφm (norm_nonneg _)
          _ = (C : ℝ) * (‖x m‖ * KotheSeqSpace.rapidlyDecreasingMatrix m k) := by ring
    have hnorm_le_tsum : ‖(∑ m ∈ F, x m * φ (rapidSingle m)) - φ x‖ ≤
        ∑' m : ℤ, ‖if m ∈ F then (0 : ℂ) else -(x m * φ (rapidSingle m))‖ := by
      rw [← htail_sum.tsum_eq]
      exact norm_tsum_le_tsum_norm hnorm_summable
    have hx_k1 : Summable (fun m : ℤ ↦
        ‖x m‖ * KotheSeqSpace.rapidlyDecreasingMatrix m (k + 1)) := by
      simpa only [Real.rpow_one] using
        (KotheSeqSpace.isKotheSeq_of_one_le_iff le_rfl).mp x.mem (k + 1)
    have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hterm_le : ∀ m : ℤ,
        ‖if m ∈ F then (0 : ℂ) else -(x m * φ (rapidSingle m))‖ ≤
          ((C : ℝ) / ((N : ℝ) + 1)) *
            (‖x m‖ * KotheSeqSpace.rapidlyDecreasingMatrix m (k + 1)) := fun m ↦ by
      by_cases hm : m ∈ F
      · simp only [hm, ↓reduceIte, norm_zero]
        exact mul_nonneg (div_nonneg C.coe_nonneg hN1_pos.le)
          (mul_nonneg (norm_nonneg _)
            (KotheSeqSpace.isKotheMatrix_rapidlyDecreasing.nonneg m (k + 1)))
      · simp only [hm, ↓reduceIte, norm_neg, norm_mul]
        have hm_not : m ∉ F₀ := fun h0 ↦ hm (hF h0)
        have hm_gt : (N : ℝ) + 1 ≤ (|m| : ℝ) + 1 := by
          have : (N : ℤ) < |m| := by
            by_contra hle
            push Not at hle
            exact hm_not (Finset.mem_Icc.mpr (abs_le.mp hle))
          have hreal : (N : ℝ) < (|m| : ℝ) := by exact_mod_cast this
          linarith
        have hφm : ‖φ (rapidSingle m)‖ ≤
            (C : ℝ) * KotheSeqSpace.rapidlyDecreasingMatrix m k := by
          have := hφ_k (rapidSingle m)
          simpa only [rapidSingle, KotheSeqSpace.seminorm_single, norm_one, one_mul] using this
        have hmat_step : KotheSeqSpace.rapidlyDecreasingMatrix m (k + 1) =
            KotheSeqSpace.rapidlyDecreasingMatrix m k * ((|m| : ℝ) + 1) := by
          simp only [KotheSeqSpace.rapidlyDecreasingMatrix_apply, pow_succ]
        have hdiv_le : KotheSeqSpace.rapidlyDecreasingMatrix m k ≤
            KotheSeqSpace.rapidlyDecreasingMatrix m (k + 1) / ((N : ℝ) + 1) := by
          rw [le_div_iff₀ hN1_pos, hmat_step]
          exact mul_le_mul_of_nonneg_left hm_gt
            (KotheSeqSpace.isKotheMatrix_rapidlyDecreasing.nonneg m k)
        calc ‖x m‖ * ‖φ (rapidSingle m)‖
            ≤ ‖x m‖ * ((C : ℝ) * KotheSeqSpace.rapidlyDecreasingMatrix m k) :=
              mul_le_mul_of_nonneg_left hφm (norm_nonneg _)
          _ ≤ ‖x m‖ * ((C : ℝ) *
                (KotheSeqSpace.rapidlyDecreasingMatrix m (k + 1) / ((N : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hdiv_le C.coe_nonneg) (norm_nonneg _)
          _ = ((C : ℝ) / ((N : ℝ) + 1)) *
                (‖x m‖ * KotheSeqSpace.rapidlyDecreasingMatrix m (k + 1)) := by ring
    have htsum_eq : ∑' m : ℤ, ‖x m‖ * KotheSeqSpace.rapidlyDecreasingMatrix m (k + 1) =
        KotheSeqSpace.seminorm ℂ KotheSeqSpace.rapidlyDecreasingMatrix 1 (k + 1) x := by
      have h := KotheSeqSpace.seminorm_eq_tsum (𝕜 := ℂ)
        (A := KotheSeqSpace.rapidlyDecreasingMatrix) (p := 1) le_rfl (k + 1) x
      simpa only [Real.rpow_one, div_one] using h.symm
    have htsum_le : ∑' m : ℤ, ‖if m ∈ F then (0 : ℂ) else -(x m * φ (rapidSingle m))‖ ≤
        ((C : ℝ) / ((N : ℝ) + 1)) * M := by
      calc ∑' m : ℤ, ‖if m ∈ F then (0 : ℂ) else -(x m * φ (rapidSingle m))‖
          ≤ ∑' m : ℤ, ((C : ℝ) / ((N : ℝ) + 1)) *
              (‖x m‖ * KotheSeqSpace.rapidlyDecreasingMatrix m (k + 1)) :=
            hnorm_summable.tsum_le_tsum hterm_le (hx_k1.mul_left _)
        _ = ((C : ℝ) / ((N : ℝ) + 1)) *
              ∑' m : ℤ, ‖x m‖ * KotheSeqSpace.rapidlyDecreasingMatrix m (k + 1) := tsum_mul_left
        _ = ((C : ℝ) / ((N : ℝ) + 1)) *
              KotheSeqSpace.seminorm ℂ KotheSeqSpace.rapidlyDecreasingMatrix 1 (k + 1) x := by
            rw [htsum_eq]
        _ ≤ ((C : ℝ) / ((N : ℝ) + 1)) * M :=
            mul_le_mul_of_nonneg_left (hBM x hxB) (div_nonneg C.coe_nonneg hN1_pos.le)
    have hlt_eps : ((C : ℝ) / ((N : ℝ) + 1)) * M < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hN1_pos]
      have h1 : (C : ℝ) * M < (N : ℝ) * ε := (div_lt_iff₀ hε_pos).mp hN
      nlinarith [hε_pos]
    exact hnorm_le_tsum.trans_lt (htsum_le.trans_lt hlt_eps)
  have hmem_pre := hB_sub hmem_ball
  simpa only [mem_preimage, sub_add_cancel] using hmem_pre

/-! ### 2. Smooth Fourier series realization on `AddCircle (Real.log γ)` -/

section SmoothPeriodic

/-- For `γ > 1`, `0 < Real.log γ` packaged as `Fact` for `AddCircle (Real.log γ)`. -/
theorem fact_log_pos {γ : ℝ} (hγ : 1 < γ) : Fact (0 < Real.log γ) := ⟨Real.log_pos hγ⟩

/-- Every `c : RapidSeq` is summable in `ℂ`. -/
theorem RapidSeq.summable (c : RapidSeq) : Summable (fun m : ℤ ↦ c m) := by
  have h0 : Summable (fun m : ℤ ↦ ‖c m‖ * ((|m| : ℝ) + 1)) := by
    have hx := (KotheSeqSpace.isKotheSeq_of_one_le_iff le_rfl).mp c.mem 0
    exact hx.congr fun m ↦ by
      simp only [KotheSeqSpace.rapidlyDecreasingMatrix_apply, zero_add, pow_one, Real.rpow_one]
  refine Summable.of_norm (h0.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_)
  have hm : (1 : ℝ) ≤ (|m| : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (|m| : ℝ) := by exact_mod_cast abs_nonneg m
    linarith
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hm (norm_nonneg (c m))

/-- The smooth periodic function on `AddCircle (Real.log γ)` whose Fourier coefficients are
`c : RapidSeq`, i.e. `x ↦ ∑' m : ℤ, c m * fourier m x`. -/
noncomputable def fourierSeries {γ : ℝ} (hγ : 1 < γ) (c : RapidSeq) :
    C(AddCircle (Real.log γ), ℂ) :=
  let _ : Fact (0 < Real.log γ) := fact_log_pos hγ
  { toFun := fun x ↦ ∑' m : ℤ, c m * fourier m x
    continuous_toFun := by
      refine continuous_tsum (fun m ↦ continuous_const.mul (fourier m).continuous)
        c.summable.norm fun m x ↦ ?_
      rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one] }

@[simp, grind =]
theorem fourierSeries_apply {γ : ℝ} (hγ : 1 < γ) (c : RapidSeq) (x : AddCircle (Real.log γ)) :
    fourierSeries hγ c x = ∑' m : ℤ, c m * @fourier (Real.log γ) m x := rfl

/-- The `m`-th Fourier coefficient of `fourierSeries hγ c` equals `c m`. -/
theorem fourierCoeff_fourierSeries {γ : ℝ} (hγ : 1 < γ) (c : RapidSeq) (m : ℤ) :
    @fourierCoeff (Real.log γ) (fact_log_pos hγ) ℂ _ _ (fourierSeries hγ c) m = c m := by
  let _ : Fact (0 < Real.log γ) := fact_log_pos hγ
  have hnorm_sum : Summable (fun n : ℤ ↦ ‖c n • (fourier n : C(AddCircle (Real.log γ), ℂ))‖) :=
    c.summable.norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
      rw [norm_smul]
      have hfn : ‖(fourier n : C(AddCircle (Real.log γ), ℂ))‖ ≤ 1 := by
        rw [ContinuousMap.norm_le _ zero_le_one]
        intro x
        rw [fourier_apply, Circle.norm_coe]
      exact (mul_le_mul_of_nonneg_left hfn (norm_nonneg _)).trans_eq (mul_one _)
  have hs := hnorm_sum.of_norm.hasSum
  have hEq : ∑' n : ℤ, c n • (fourier n : C(AddCircle (Real.log γ), ℂ)) = fourierSeries hγ c := by
    ext x
    have hev := hs.map (ContinuousMap.evalCLM ℂ x).toLinearMap
      (ContinuousMap.evalCLM ℂ x).continuous
    exact hev.tsum_eq.symm
  have hsum : HasSum (fun n : ℤ ↦ c n • (fourier n : C(AddCircle (Real.log γ), ℂ)))
      (fourierSeries hγ c) := by
    rwa [hEq] at hs
  have hcoeff_cont : Continuous (fun f : C(AddCircle (Real.log γ), ℂ) ↦ fourierCoeff f m) := by
    have hnorm : ∀ f g : C(AddCircle (Real.log γ), ℂ),
        ‖fourierCoeff f m - fourierCoeff g m‖ ≤ ‖f - g‖ := fun f g ↦ by
      have hf_int : MeasureTheory.Integrable (fun t ↦ @fourier (Real.log γ) (-m) t • f t)
          AddCircle.haarAddCircle :=
        (f.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).fourier_smul (-m)
      have hg_int : MeasureTheory.Integrable (fun t ↦ @fourier (Real.log γ) (-m) t • g t)
          AddCircle.haarAddCircle :=
        (g.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).fourier_smul (-m)
      rw [fourierCoeff, fourierCoeff, ← MeasureTheory.integral_sub hf_int hg_int]
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      have hbd : ∀ x : AddCircle (Real.log γ),
          ‖@fourier (Real.log γ) (-m) x • f x - @fourier (Real.log γ) (-m) x • g x‖ ≤ ‖f - g‖ := by
        intro x
        rw [← smul_sub, norm_smul, fourier_apply, Circle.norm_coe, one_mul]
        exact ContinuousMap.norm_coe_le_norm (f - g) x
      calc ∫ x, ‖@fourier (Real.log γ) (-m) x • f x - @fourier (Real.log γ) (-m) x • g x‖
            ∂AddCircle.haarAddCircle
          ≤ ∫ _ : AddCircle (Real.log γ), ‖f - g‖ ∂AddCircle.haarAddCircle :=
            MeasureTheory.integral_mono_of_nonneg
              (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
              (MeasureTheory.integrable_const _) (Filter.Eventually.of_forall hbd)
        _ = ‖f - g‖ := by simp
    exact Metric.continuous_iff.mpr fun f ε hε ↦ ⟨ε, hε, fun g hgf ↦ by
      rw [dist_eq_norm] at hgf ⊢
      exact (hnorm g f).trans_lt hgf⟩
  let L : C(AddCircle (Real.log γ), ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ fourierCoeff f m
      map_add' := fun f g ↦
        congr_fun (fourierCoeff.add
          (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))) m
      map_smul' := fun a f ↦ fourierCoeff.const_smul f a m }
  have hmap : HasSum (fun n : ℤ ↦ L (c n • (fourier n : C(AddCircle (Real.log γ), ℂ))))
      (L (fourierSeries hγ c)) := hsum.map L hcoeff_cont
  have hterm : (fun n : ℤ ↦ L (c n • (fourier n : C(AddCircle (Real.log γ), ℂ)))) =
      (fun n : ℤ ↦ if n = m then c m else 0) := by
    funext n
    change fourierCoeff (fun x ↦ c n * @fourier (Real.log γ) n x) m = _
    rw [fourierCoeff.const_mul, fourierCoeff_fourier]
    by_cases hnm : n = m
    · subst hnm; simp
    · simp [hnm, Ne.symm hnm]
  rw [hterm] at hmap
  exact hmap.unique (hasSum_ite_eq m (c m))

end SmoothPeriodic

/-! ### 3. Zero-lattice evaluation and Gaussian Lagrange interpolation on `AnalyticSchwartz` -/

section GammaQuotientIsomorphism

/-- The `m`-th periodic zero `z_m = 2π i m / log γ` of `1 - γ ^ (-s)`. -/
noncomputable def gammaZeroPoint (γ : ℝ) (m : ℤ) : ℂ :=
  2 * Real.pi * Complex.I * (m : ℂ) / (Real.log γ : ℂ)

@[simp, grind =]
theorem gammaZeroPoint_zero (γ : ℝ) : gammaZeroPoint γ 0 = 0 := by
  simp [gammaZeroPoint]

@[simp]
theorem gammaZeroPoint_re (γ : ℝ) (m : ℤ) : (gammaZeroPoint γ m).re = 0 := by
  simp [gammaZeroPoint, Complex.div_ofReal_re]

theorem gammaZeroPoint_im (γ : ℝ) (m : ℤ) :
    (gammaZeroPoint γ m).im = 2 * Real.pi * (m : ℝ) / Real.log γ := by
  simp [gammaZeroPoint, Complex.div_ofReal_im]

/-- Every `gammaZeroPoint γ m` is a zero of `1 - γ ^ (-s)` for `γ > 1`. -/
theorem gammaZeroPoint_is_zero {γ : ℝ} (hγ : 1 < γ) (m : ℤ) :
    1 - (1 : ℂ) * Complex.exp (((-Real.log γ : ℝ) : ℂ) * gammaZeroPoint γ m) = 0 := by
  have hlog_ne : (Real.log γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hγ).ne'
  have hmul : ((-Real.log γ : ℝ) : ℂ) * gammaZeroPoint γ m =
      ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    simp only [gammaZeroPoint, Complex.ofReal_neg, Int.cast_neg]
    field_simp [hlog_ne]
  rw [one_mul, hmul, Complex.exp_int_mul_two_pi_mul_I, sub_self]

/-- The set of zeros of `1 - exp (-log γ * s)` for `γ > 1` is precisely
`{gammaZeroPoint γ m | m : ℤ}`. -/
theorem zero_mulGamma_iff {γ : ℝ} (hγ : 1 < γ) (z : ℂ) :
    1 - (1 : ℂ) * Complex.exp (((-Real.log γ : ℝ) : ℂ) * z) = 0 ↔
      ∃ m : ℤ, z = gammaZeroPoint γ m := by
  have hlog_pos : 0 < Real.log γ := Real.log_pos hγ
  have hlog_ne : (Real.log γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog_pos.ne'
  constructor
  · intro hz
    rw [one_mul, sub_eq_zero, eq_comm, Complex.exp_eq_one_iff] at hz
    obtain ⟨n, hn⟩ := hz
    refine ⟨-n, ?_⟩
    have hmul : ((-Real.log γ : ℝ) : ℂ) * z = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
    apply mul_left_cancel₀ (neg_ne_zero.mpr hlog_ne)
    rw [show -(Real.log γ : ℂ) = ((-Real.log γ : ℝ) : ℂ) by simp, hmul, gammaZeroPoint]
    push_cast
    field_simp [hlog_ne]
  · rintro ⟨m, rfl⟩
    exact gammaZeroPoint_is_zero hγ m

/-- Constant factor controlling `1 + |m|` by `1 + |Im(gammaZeroPoint γ m)|`. -/
private lemma one_add_abs_le_one_add_im {γ : ℝ} (hγ : 1 < γ) (m : ℤ) :
    (|m| : ℝ) + 1 ≤ max 1 (Real.log γ / (2 * Real.pi)) * (1 + |(gammaZeroPoint γ m).im|) := by
  have hlog_pos : 0 < Real.log γ := Real.log_pos hγ
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have him : |(gammaZeroPoint γ m).im| = (2 * Real.pi / Real.log γ) * (|m| : ℝ) := by
    rw [gammaZeroPoint_im, abs_div, abs_mul, abs_of_pos h2pi_pos, abs_of_pos hlog_pos]
    have habs : |(m : ℝ)| = (|m| : ℝ) := by exact_mod_cast (rfl : |m| = |m|)
    rw [habs]
    ring
  have hc1 : (1 : ℝ) ≤ max 1 (Real.log γ / (2 * Real.pi)) := le_max_left _ _
  have hc2 : Real.log γ / (2 * Real.pi) ≤ max 1 (Real.log γ / (2 * Real.pi)) := le_max_right _ _
  have hmul : (Real.log γ / (2 * Real.pi)) * |(gammaZeroPoint γ m).im| = (|m| : ℝ) := by
    rw [him]
    field_simp [hlog_pos.ne', h2pi_pos.ne']
  have h1 : (Real.log γ / (2 * Real.pi)) * |(gammaZeroPoint γ m).im| ≤
      max 1 (Real.log γ / (2 * Real.pi)) * |(gammaZeroPoint γ m).im| :=
    mul_le_mul_of_nonneg_right hc2 (abs_nonneg _)
  calc (|m| : ℝ) + 1
      = (Real.log γ / (2 * Real.pi)) * |(gammaZeroPoint γ m).im| + 1 := by rw [hmul]
    _ ≤ max 1 (Real.log γ / (2 * Real.pi)) * |(gammaZeroPoint γ m).im| +
          max 1 (Real.log γ / (2 * Real.pi)) * 1 := by linarith
    _ = max 1 (Real.log γ / (2 * Real.pi)) * (1 + |(gammaZeroPoint γ m).im|) := by ring

/-- Summability of `((|m| : ℝ) + 1) ^ (-2 : ℤ)` over `m : ℤ`. -/
private lemma summable_int_inv_sq : Summable (fun m : ℤ ↦ (((|m| : ℝ) + 1) ^ 2)⁻¹) := by
  have hnat : Summable (fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹) := by
    have h2 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
      simp
    exact ((summable_nat_add_iff 1).mpr h2).congr fun n ↦ by push_cast; rfl
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat.congr fun n ↦ by simp, hnat.congr fun n ↦ by simp⟩

/-- Continuous evaluation map `AnalyticSchwartz →L[ℂ] RapidSeq` sending `φ` to its values
`(φ (gammaZeroPoint γ m))_{m ∈ ℤ}` on the periodic zero lattice of `1 - γ ^ (-s)`. -/
noncomputable def evalZeroLatticeCLM {γ : ℝ} (hγ : 1 < γ) :
    AnalyticSchwartz →L[ℂ] RapidSeq :=
  let c₀ : ℝ := max 1 (Real.log γ / (2 * Real.pi))
  have hc₀_pos : 0 < c₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
  let S₂ : ℝ := ∑' m : ℤ, (((|m| : ℝ) + 1) ^ 2)⁻¹
  have hpt : ∀ (k : ℕ) (φ : AnalyticSchwartz) (m : ℤ),
      ‖φ (gammaZeroPoint γ m)‖ * KotheSeqSpace.rapidlyDecreasingMatrix m k ≤
        c₀ ^ (k + 3) * AnalyticSchwartz.imSeminorm 0 (k + 3) φ * (((|m| : ℝ) + 1) ^ 2)⁻¹ := by
    intro k φ m
    have hm_pos : (0 : ℝ) < (|m| : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (|m| : ℝ) := by exact_mod_cast abs_nonneg m
      linarith
    have hre : |(gammaZeroPoint γ m).re| ≤ ((0 : ℕ) : ℝ) := by simp
    have hsem := AnalyticSchwartz.le_imSeminorm 0 (k + 3) φ hre
    have hdom := one_add_abs_le_one_add_im hγ m
    have hpow : ((|m| : ℝ) + 1) ^ (k + 3) ≤
        c₀ ^ (k + 3) * (1 + |(gammaZeroPoint γ m).im|) ^ (k + 3) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hm_pos.le hdom (k + 3)
    have h1 : ((|m| : ℝ) + 1) ^ (k + 3) * ‖φ (gammaZeroPoint γ m)‖ ≤
        c₀ ^ (k + 3) * AnalyticSchwartz.imSeminorm 0 (k + 3) φ := by
      calc ((|m| : ℝ) + 1) ^ (k + 3) * ‖φ (gammaZeroPoint γ m)‖
          ≤ (c₀ ^ (k + 3) * (1 + |(gammaZeroPoint γ m).im|) ^ (k + 3)) *
              ‖φ (gammaZeroPoint γ m)‖ :=
            mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
        _ = c₀ ^ (k + 3) * ((1 + |(gammaZeroPoint γ m).im|) ^ (k + 3) *
              ‖φ (gammaZeroPoint γ m)‖) := by ring
        _ ≤ c₀ ^ (k + 3) * AnalyticSchwartz.imSeminorm 0 (k + 3) φ :=
            mul_le_mul_of_nonneg_left hsem (by positivity)
    rw [KotheSeqSpace.rapidlyDecreasingMatrix_apply]
    have hsq_pos : (0 : ℝ) < ((|m| : ℝ) + 1) ^ 2 := pow_pos hm_pos 2
    rw [← div_eq_mul_inv, le_div_iff₀ hsq_pos]
    have hexp : ((|m| : ℝ) + 1) ^ (k + 1) * ((|m| : ℝ) + 1) ^ 2 = ((|m| : ℝ) + 1) ^ (k + 3) := by
      rw [← pow_add]
    calc ‖φ (gammaZeroPoint γ m)‖ * ((|m| : ℝ) + 1) ^ (k + 1) * ((|m| : ℝ) + 1) ^ 2
        = ((|m| : ℝ) + 1) ^ (k + 3) * ‖φ (gammaZeroPoint γ m)‖ := by rw [mul_assoc, hexp, mul_comm]
      _ ≤ c₀ ^ (k + 3) * AnalyticSchwartz.imSeminorm 0 (k + 3) φ := h1
  let f : AnalyticSchwartz →ₗ[ℂ] RapidSeq :=
    { toFun := fun φ ↦
        ⟨fun m ↦ φ (gammaZeroPoint γ m), (KotheSeqSpace.isKotheSeq_of_one_le_iff le_rfl).mpr
          fun k ↦ by
            have hdom := summable_int_inv_sq.mul_left
              (c₀ ^ (k + 3) * AnalyticSchwartz.imSeminorm 0 (k + 3) φ)
            exact hdom.of_nonneg_of_le (fun m ↦ by
              rw [Real.rpow_one]
              exact mul_nonneg (norm_nonneg _)
                (KotheSeqSpace.isKotheMatrix_rapidlyDecreasing.nonneg m k))
              (fun m ↦ by simpa only [Real.rpow_one] using hpt k φ m)⟩
      map_add' := fun φ ψ ↦ KotheSeqSpace.ext_of_forall fun _ ↦ rfl
      map_smul' := fun a φ ↦ KotheSeqSpace.ext_of_forall fun _ ↦ rfl }
  ⟨f, WithSeminorms.continuous_of_isBounded AnalyticSchwartz.withSeminorms_imSeminorm
    (KotheSeqSpace.withSeminorms ℂ KotheSeqSpace.rapidlyDecreasingMatrix 1) f fun k ↦
    ⟨{⟨0, k + 3⟩}, (c₀ ^ (k + 3) * S₂).toNNReal, fun φ ↦ by
      simp only [Seminorm.comp_apply, _root_.smul_apply, Finset.sup_singleton, NNReal.smul_def,
        smul_eq_mul, Real.coe_toNNReal _ (by positivity : 0 ≤ c₀ ^ (k + 3) * S₂)]
      have hsum_eq := KotheSeqSpace.seminorm_eq_tsum (𝕜 := ℂ)
        (A := KotheSeqSpace.rapidlyDecreasingMatrix) (p := 1) le_rfl k (f φ)
      simp only [Real.rpow_one, div_one] at hsum_eq
      rw [hsum_eq]
      have hdom := summable_int_inv_sq.mul_left
        (c₀ ^ (k + 3) * AnalyticSchwartz.imSeminorm 0 (k + 3) φ)
      have hmem := (KotheSeqSpace.isKotheSeq_of_one_le_iff le_rfl).mp (f φ).mem k
      have hsum_f : Summable (fun m : ℤ ↦
          ‖(f φ) m‖ * KotheSeqSpace.rapidlyDecreasingMatrix m k) :=
        hmem.congr fun m ↦ by simp only [Real.rpow_one]
      calc ∑' m : ℤ, ‖(f φ) m‖ * KotheSeqSpace.rapidlyDecreasingMatrix m k
          ≤ ∑' m : ℤ, c₀ ^ (k + 3) * AnalyticSchwartz.imSeminorm 0 (k + 3) φ *
              (((|m| : ℝ) + 1) ^ 2)⁻¹ :=
            hsum_f.tsum_le_tsum (fun m ↦ hpt k φ m) hdom
        _ = c₀ ^ (k + 3) * AnalyticSchwartz.imSeminorm 0 (k + 3) φ * S₂ := tsum_mul_left
        _ = c₀ ^ (k + 3) * S₂ * AnalyticSchwartz.imSeminorm 0 (k + 3) φ := by ring⟩⟩

@[simp, grind =]
theorem evalZeroLatticeCLM_apply {γ : ℝ} (hγ : 1 < γ) (φ : AnalyticSchwartz) (m : ℤ) :
    evalZeroLatticeCLM hγ φ m = φ (gammaZeroPoint γ m) := rfl

/-- The kernel of `evalZeroLatticeCLM hγ` equals `LinearMap.range (mulGammaCLM γ).toLinearMap`. -/
theorem ker_evalZeroLatticeCLM {γ : ℝ} (hγ : 1 < γ) :
    LinearMap.ker (evalZeroLatticeCLM hγ).toLinearMap =
      LinearMap.range (AnalyticSchwartz.mulGammaCLM γ).toLinearMap := by
  ext φ
  rw [LinearMap.mem_ker, AnalyticSchwartz.mulGammaCLM_def,
    AnalyticSchwartz.mem_range_mulPeriodCLM_iff norm_one (AnalyticSchwartz.neg_log_ne_zero hγ)]
  constructor
  · intro hφ z hz
    obtain ⟨m, rfl⟩ := (zero_mulGamma_iff hγ z).mp hz
    have hm := congr_arg (fun x : RapidSeq ↦ x m) hφ
    simpa only [ContinuousLinearMap.coe_coe, evalZeroLatticeCLM_apply,
      KotheSeqSpace.coe_zero] using hm
  · intro hzero
    exact KotheSeqSpace.ext_of_forall fun m ↦
      hzero (gammaZeroPoint γ m) (gammaZeroPoint_is_zero hγ m)

/-! #### Explicit Gaussian Lagrange interpolants `L_{γ, m}` -/

/-- The raw Gaussian Lagrange basis function centered at `z_m = 2π i m / log γ`:
`L_{γ, m}(s) = exp((s - z_m)^2) * (1 - γ^(-s)) / (log γ * (s - z_m))` for `s ≠ z_m`,
and `1` at `s = z_m`. -/
noncomputable def rawLagrange (γ : ℝ) (m : ℤ) (s : ℂ) : ℂ :=
  if s = gammaZeroPoint γ m then 1
  else Complex.exp ((s - gammaZeroPoint γ m) ^ 2) *
    (1 - Complex.exp (((-Real.log γ : ℝ) : ℂ) * s)) /
    ((Real.log γ : ℂ) * (s - gammaZeroPoint γ m))

/-- Every raw Lagrange basis function `rawLagrange γ m` is entire for `γ > 1`. -/
theorem differentiable_rawLagrange {γ : ℝ} (hγ : 1 < γ) (m : ℤ) :
    Differentiable ℂ (rawLagrange γ m) := by
  let z := gammaZeroPoint γ m
  let L : ℝ := -Real.log γ
  have hlog_ne : (Real.log γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hγ).ne'
  let g : ℂ → ℂ := fun s ↦ 1 - Complex.exp ((L : ℂ) * s)
  have hg_diff : Differentiable ℂ g :=
    (differentiable_const (1 : ℂ)).sub
      (Complex.differentiable_exp.comp (Differentiable.const_mul differentiable_id (L : ℂ)))
  have hgz : g z = 0 := by
    simpa only [g, L, z, one_mul] using gammaZeroPoint_is_zero hγ m
  have hg_deriv : HasDerivAt g (Real.log γ : ℂ) z := by
    have h1 : HasDerivAt (fun s : ℂ ↦ (L : ℂ) * s) (L : ℂ) z := by
      have := (hasDerivAt_id z).const_mul (L : ℂ)
      rwa [mul_one] at this
    have h2 : HasDerivAt (fun s : ℂ ↦ Complex.exp ((L : ℂ) * s))
        (Complex.exp ((L : ℂ) * z) * (L : ℂ)) z := h1.cexp
    have h3 := (hasDerivAt_const z (1 : ℂ)).sub h2
    have hexp1 : Complex.exp ((L : ℂ) * z) = 1 := (sub_eq_zero.mp hgz).symm
    convert h3 using 1
    rw [hexp1, one_mul]
    simp [L]
  have hdslope_diff : Differentiable ℂ (dslope g z) := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope univ_mem).mpr hg_diff.differentiableOn
  have hgauss_diff : Differentiable ℂ (fun s : ℂ ↦ Complex.exp ((s - z) ^ 2)) :=
    Complex.differentiable_exp.comp
      (Differentiable.pow (differentiable_id.sub (differentiable_const z)) 2)
  have heq : rawLagrange γ m =
      fun s ↦ Complex.exp ((s - z) ^ 2) * dslope g z s / (Real.log γ : ℂ) := by
    funext s
    by_cases hsz : s = z
    · subst hsz
      simp only [rawLagrange, z, ↓reduceIte, sub_self, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, Complex.exp_zero, one_mul, dslope_same, hg_deriv.deriv,
        div_self hlog_ne]
    · simp only [rawLagrange, z, hsz, ↓reduceIte, dslope_of_ne _ hsz, slope_def_field, hgz,
        sub_zero]
      change Complex.exp ((s - gammaZeroPoint γ m) ^ 2) * g s /
          ((Real.log γ : ℂ) * (s - gammaZeroPoint γ m)) =
        Complex.exp ((s - gammaZeroPoint γ m) ^ 2) * (g s / (s - gammaZeroPoint γ m)) /
          (Real.log γ : ℂ)
      have hne : s - gammaZeroPoint γ m ≠ 0 := sub_ne_zero.mpr hsz
      field_simp [hlog_ne, hne]
  rw [heq]
  exact (hgauss_diff.mul hdslope_diff).div_const (Real.log γ : ℂ)

/-- Uniform strip estimate for `rawLagrange γ m` in terms of `|m|` (independent of `m` up to a
polynomial factor `(1 + |m|) ^ k`): for every `A, k : ℕ`, there is a constant `C_{A, k} ≥ 0`
such that for all `m : ℤ` and all `s : ℂ` with `|s.re| ≤ A`,
`(1 + |s.im|) ^ k * ‖rawLagrange γ m s‖ ≤ C_{A, k} * (|m| + 1) ^ k`. -/
theorem rawLagrange_uniform_strip_bound {γ : ℝ} (hγ : 1 < γ) (A k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℤ) (s : ℂ), |s.re| ≤ A →
      (1 + |s.im|) ^ k * ‖rawLagrange γ m s‖ ≤ C * ((|m| : ℝ) + 1) ^ k := by
  have hlog_pos : 0 < Real.log γ := Real.log_pos hγ
  let M₀ : ℝ := (1 + Real.exp (Real.log γ * (A + 1))) / Real.log γ
  have haway : ∀ (m : ℤ) (w : ℂ), |w.re| ≤ ((A + 1 : ℕ) : ℝ) →
      1 ≤ ‖w - gammaZeroPoint γ m‖ →
      ‖rawLagrange γ m w‖ ≤ M₀ * Real.exp (((A + 1 : ℕ) : ℝ) ^ 2) *
        Real.exp (-((w - gammaZeroPoint γ m).im ^ 2)) := by
    intro m w hw_re hw_far
    have hne : w ≠ gammaZeroPoint γ m := fun h ↦ by
      rw [h, sub_self, norm_zero] at hw_far; linarith
    simp only [rawLagrange, hne, ↓reduceIte, norm_div, norm_mul]
    have hre_diff : (w - gammaZeroPoint γ m).re = w.re := by simp
    have hexp_norm : ‖Complex.exp ((w - gammaZeroPoint γ m) ^ 2)‖ =
        Real.exp (w.re ^ 2) * Real.exp (-((w - gammaZeroPoint γ m).im ^ 2)) := by
      rw [Complex.norm_exp, show ((w - gammaZeroPoint γ m) ^ 2).re =
          (w - gammaZeroPoint γ m).re ^ 2 - (w - gammaZeroPoint γ m).im ^ 2 by
        simp [sq, Complex.mul_re], hre_diff, sub_eq_add_neg, Real.exp_add]
    have hre_sq : Real.exp (w.re ^ 2) ≤ Real.exp (((A + 1 : ℕ) : ℝ) ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_abs w.re, abs_nonneg w.re])
    have hper_le : ‖1 - Complex.exp (((-Real.log γ : ℝ) : ℂ) * w)‖ ≤
        1 + Real.exp (Real.log γ * (A + 1)) := by
      have hre_prod : (((-Real.log γ : ℝ) : ℂ) * w).re = -Real.log γ * w.re := by simp
      have hle_exp : -Real.log γ * w.re ≤ Real.log γ * ((A + 1 : ℕ) : ℝ) := by
        have h1 : -Real.log γ * w.re ≤ |-Real.log γ * w.re| := le_abs_self _
        rw [abs_mul, abs_neg, abs_of_pos hlog_pos] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hw_re hlog_pos.le)
      calc ‖1 - Complex.exp (((-Real.log γ : ℝ) : ℂ) * w)‖
          ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (((-Real.log γ : ℝ) : ℂ) * w)‖ := norm_sub_le _ _
        _ = 1 + Real.exp (-Real.log γ * w.re) := by rw [norm_one, Complex.norm_exp, hre_prod]
        _ ≤ 1 + Real.exp (Real.log γ * (A + 1)) := by
            push_cast at hle_exp
            gcongr
    have hden_ge : Real.log γ ≤ ‖(Real.log γ : ℂ)‖ * ‖w - gammaZeroPoint γ m‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlog_pos]
      nlinarith
    have hnum_le : ‖Complex.exp ((w - gammaZeroPoint γ m) ^ 2)‖ *
        ‖1 - Complex.exp (((-Real.log γ : ℝ) : ℂ) * w)‖ ≤
        (1 + Real.exp (Real.log γ * (A + 1))) *
          (Real.exp (((A + 1 : ℕ) : ℝ) ^ 2) * Real.exp (-((w - gammaZeroPoint γ m).im ^ 2))) := by
      rw [hexp_norm]
      have h1 : Real.exp (w.re ^ 2) * Real.exp (-((w - gammaZeroPoint γ m).im ^ 2)) ≤
          Real.exp (((A + 1 : ℕ) : ℝ) ^ 2) * Real.exp (-((w - gammaZeroPoint γ m).im ^ 2)) :=
        mul_le_mul_of_nonneg_right hre_sq (Real.exp_pos _).le
      calc Real.exp (w.re ^ 2) * Real.exp (-((w - gammaZeroPoint γ m).im ^ 2)) *
              ‖1 - Complex.exp (((-Real.log γ : ℝ) : ℂ) * w)‖
          ≤ Real.exp (((A + 1 : ℕ) : ℝ) ^ 2) * Real.exp (-((w - gammaZeroPoint γ m).im ^ 2)) *
              (1 + Real.exp (Real.log γ * (A + 1))) :=
            mul_le_mul h1 hper_le (norm_nonneg _) (by positivity)
        _ = _ := by ring
    calc ‖Complex.exp ((w - gammaZeroPoint γ m) ^ 2)‖ *
            ‖1 - Complex.exp (((-Real.log γ : ℝ) : ℂ) * w)‖ /
            (‖(Real.log γ : ℂ)‖ * ‖w - gammaZeroPoint γ m‖)
        ≤ (1 + Real.exp (Real.log γ * (A + 1))) *
            (Real.exp (((A + 1 : ℕ) : ℝ) ^ 2) * Real.exp (-((w - gammaZeroPoint γ m).im ^ 2))) /
            Real.log γ :=
          div_le_div₀ (by positivity) hnum_le hlog_pos hden_ge
      _ = M₀ * Real.exp (((A + 1 : ℕ) : ℝ) ^ 2) *
            Real.exp (-((w - gammaZeroPoint γ m).im ^ 2)) := by
          simp only [M₀]; ring
  let B₀ : ℝ := M₀ * Real.exp (((A + 1 : ℕ) : ℝ) ^ 2) * Real.exp 1
  have hpointwise : ∀ (m : ℤ) (s : ℂ), |s.re| ≤ A →
      ‖rawLagrange γ m s‖ ≤ B₀ * Real.exp (-((s - gammaZeroPoint γ m).im ^ 2)) := by
    intro m s hs
    by_cases hfar : 1 ≤ ‖s - gammaZeroPoint γ m‖
    · have hs1 : |s.re| ≤ ((A + 1 : ℕ) : ℝ) := hs.trans (Nat.cast_le.mpr (Nat.le_succ A))
      have h1 := haway m s hs1 hfar
      have hexp1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      calc ‖rawLagrange γ m s‖
          ≤ M₀ * Real.exp (((A + 1 : ℕ) : ℝ) ^ 2) *
              Real.exp (-((s - gammaZeroPoint γ m).im ^ 2)) := h1
        _ ≤ B₀ * Real.exp (-((s - gammaZeroPoint γ m).im ^ 2)) := by
            have hle : M₀ * Real.exp (((A + 1 : ℕ) : ℝ) ^ 2) ≤ B₀ := by
              simp only [B₀]
              exact le_mul_of_one_le_right (by positivity) hexp1
            exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    · push Not at hfar
      have hbd_front : ∀ w ∈ frontier (ball (gammaZeroPoint γ m) 1),
          ‖rawLagrange γ m w‖ ≤ M₀ * Real.exp (((A + 1 : ℕ) : ℝ) ^ 2) := by
        intro w hw
        rw [frontier_ball _ one_ne_zero, mem_sphere_iff_norm] at hw
        have hw_re : |w.re| ≤ ((A + 1 : ℕ) : ℝ) := by
          have h1 : |w.re| = |(w - gammaZeroPoint γ m).re| := by simp
          rw [h1]
          have h2 : |(w - gammaZeroPoint γ m).re| ≤ 1 := by
            simpa only [hw] using Complex.abs_re_le_norm (w - gammaZeroPoint γ m)
          push_cast; linarith
        have h1 := haway m w hw_re hw.ge
        have hexp_le1 : Real.exp (-((w - gammaZeroPoint γ m).im ^ 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
        exact h1.trans (mul_le_of_le_one_right (by positivity) hexp_le1)
      have hs_mem : s ∈ closure (ball (gammaZeroPoint γ m) 1) :=
        subset_closure (by rwa [mem_ball, dist_eq_norm])
      have hmmp := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
        (differentiable_rawLagrange hγ m).diffContOnCl hbd_front hs_mem
      have him_sq : (s - gammaZeroPoint γ m).im ^ 2 ≤ 1 := by
        have h1 : |(s - gammaZeroPoint γ m).im| ≤ 1 :=
          (Complex.abs_im_le_norm _).trans hfar.le
        nlinarith [sq_abs (s - gammaZeroPoint γ m).im, abs_nonneg (s - gammaZeroPoint γ m).im]
      have hexp_ge : 1 ≤ Real.exp 1 * Real.exp (-((s - gammaZeroPoint γ m).im ^ 2)) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith)
      calc ‖rawLagrange γ m s‖
          ≤ M₀ * Real.exp (((A + 1 : ℕ) : ℝ) ^ 2) := hmmp
        _ ≤ M₀ * Real.exp (((A + 1 : ℕ) : ℝ) ^ 2) *
              (Real.exp 1 * Real.exp (-((s - gammaZeroPoint γ m).im ^ 2))) :=
            le_mul_of_one_le_right (by positivity) hexp_ge
        _ = B₀ * Real.exp (-((s - gammaZeroPoint γ m).im ^ 2)) := by simp only [B₀]; ring
  let α : ℝ := max 1 (2 * Real.pi / Real.log γ)
  let K : ℝ := B₀ * (2 ^ k * (1 + (k.factorial : ℝ))) * α ^ k
  refine ⟨K, by positivity, fun m s hs ↦ ?_⟩
  let y : ℝ := (s - gammaZeroPoint γ m).im
  have hy_decay : (1 + |y|) ^ k * Real.exp (-(y ^ 2)) ≤ 2 ^ k * (1 + (k.factorial : ℝ)) := by
    have h1 : |y| ^ k * Real.exp (-(y ^ 2)) ≤ 1 + (k.factorial : ℝ) := by
      by_cases hy : |y| ≤ 1
      · have hp : |y| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) hy
        have he : Real.exp (-(y ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
        have hm : |y| ^ k * Real.exp (-(y ^ 2)) ≤ 1 :=
          (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le).trans (by rwa [one_mul])
        linarith [show (0 : ℝ) ≤ (k.factorial : ℝ) by positivity]
      · push Not at hy
        have hp : |y| ^ k ≤ (y ^ 2) ^ k :=
          pow_le_pow_left₀ (abs_nonneg _) (by rw [← sq_abs]; nlinarith) k
        have he := Real.pow_div_factorial_le_exp (y ^ 2) (sq_nonneg _) k
        have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
        have hmul : (y ^ 2) ^ k * Real.exp (-(y ^ 2)) ≤ (k.factorial : ℝ) := by
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
          exact (div_le_iff₀ hfac).mp he |>.trans_eq (mul_comm _ _)
        linarith [(mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le).trans hmul]
    have hmax : (max (1 : ℝ) |y|) ^ k * Real.exp (-(y ^ 2)) ≤ 1 + (k.factorial : ℝ) := by
      rcases le_total (1 : ℝ) |y| with h | h
      · rwa [max_eq_right h]
      · rw [max_eq_left h, one_pow, one_mul]
        have he : Real.exp (-(y ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
        linarith [show (0 : ℝ) ≤ (k.factorial : ℝ) by positivity]
    have h0 : (1 + |y|) ^ k ≤ 2 ^ k * (max (1 : ℝ) |y|) ^ k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity)
        (by linarith [le_max_left (1 : ℝ) |y|, le_max_right (1 : ℝ) |y|]) k
    calc (1 + |y|) ^ k * Real.exp (-(y ^ 2))
        ≤ 2 ^ k * (max (1 : ℝ) |y|) ^ k * Real.exp (-(y ^ 2)) :=
          mul_le_mul_of_nonneg_right h0 (Real.exp_pos _).le
      _ = 2 ^ k * ((max (1 : ℝ) |y|) ^ k * Real.exp (-(y ^ 2))) := by ring
      _ ≤ 2 ^ k * (1 + (k.factorial : ℝ)) := mul_le_mul_of_nonneg_left hmax (by positivity)
  have hzm_le : 1 + |(gammaZeroPoint γ m).im| ≤ α * ((|m| : ℝ) + 1) := by
    have him : |(gammaZeroPoint γ m).im| = (2 * Real.pi / Real.log γ) * (|m| : ℝ) := by
      rw [gammaZeroPoint_im, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
        abs_of_pos hlog_pos]
      have habs : |(m : ℝ)| = (|m| : ℝ) := by exact_mod_cast (rfl : |m| = |m|)
      rw [habs]; ring
    rw [him]
    have h1 : (1 : ℝ) ≤ α := le_max_left _ _
    have h2 : 2 * Real.pi / Real.log γ ≤ α := le_max_right _ _
    have hm_nn : (0 : ℝ) ≤ (|m| : ℝ) := by exact_mod_cast abs_nonneg m
    nlinarith
  have hsim_le : 1 + |s.im| ≤ (1 + |y|) * (α * ((|m| : ℝ) + 1)) := by
    have htri : |s.im| ≤ |y| + |(gammaZeroPoint γ m).im| := by
      have hEq : s.im = y + (gammaZeroPoint γ m).im := by simp [y]
      rw [hEq]; exact abs_add_le _ _
    have hprod : 1 + |s.im| ≤ (1 + |y|) * (1 + |(gammaZeroPoint γ m).im|) := by
      nlinarith [abs_nonneg y, abs_nonneg (gammaZeroPoint γ m).im]
    exact hprod.trans (mul_le_mul_of_nonneg_left hzm_le (by positivity))
  have hpow : (1 + |s.im|) ^ k ≤ (1 + |y|) ^ k * (α ^ k * ((|m| : ℝ) + 1) ^ k) := by
    rw [← mul_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hsim_le k
  calc (1 + |s.im|) ^ k * ‖rawLagrange γ m s‖
      ≤ ((1 + |y|) ^ k * (α ^ k * ((|m| : ℝ) + 1) ^ k)) * (B₀ * Real.exp (-(y ^ 2))) :=
        mul_le_mul hpow (hpointwise m s hs) (norm_nonneg _) (by positivity)
    _ = B₀ * ((1 + |y|) ^ k * Real.exp (-(y ^ 2))) * (α ^ k * ((|m| : ℝ) + 1) ^ k) := by ring
    _ ≤ B₀ * (2 ^ k * (1 + (k.factorial : ℝ))) * (α ^ k * ((|m| : ℝ) + 1) ^ k) := by
        gcongr
    _ = K * ((|m| : ℝ) + 1) ^ k := by simp only [K]; ring

/-- The `m`-th Gaussian Lagrange interpolant `L_{γ, m} ∈ AnalyticSchwartz` for `γ > 1`. -/
noncomputable def lagrangeBasis {γ : ℝ} (hγ : 1 < γ) (m : ℤ) : AnalyticSchwartz :=
  AnalyticSchwartz.ofImDecay (rawLagrange γ m) (differentiable_rawLagrange hγ m) fun A k ↦ by
    obtain ⟨C, -, hC⟩ := rawLagrange_uniform_strip_bound hγ A k
    exact ⟨C * ((|m| : ℝ) + 1) ^ k, hC m⟩

@[simp, grind =]
theorem lagrangeBasis_apply {γ : ℝ} (hγ : 1 < γ) (m : ℤ) (s : ℂ) :
    lagrangeBasis hγ m s = rawLagrange γ m s := rfl

/-- Biorthogonal interpolation property: `lagrangeBasis hγ m` evaluates to `1` at `z_m` and to `0`
at every other periodic zero `z_n` (`n ≠ m`). -/
theorem lagrangeBasis_apply_zeroPoint {γ : ℝ} (hγ : 1 < γ) (m n : ℤ) :
    lagrangeBasis hγ m (gammaZeroPoint γ n) = if n = m then 1 else 0 := by
  rw [lagrangeBasis_apply]
  by_cases hnm : n = m
  · subst hnm
    simp [rawLagrange]
  · have hne : gammaZeroPoint γ n ≠ gammaZeroPoint γ m := by
      intro hEq
      have him := congr_arg Complex.im hEq
      rw [gammaZeroPoint_im, gammaZeroPoint_im] at him
      have hlog_ne : Real.log γ ≠ 0 := (Real.log_pos hγ).ne'
      have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have h1 : 2 * Real.pi * (n : ℝ) = 2 * Real.pi * (m : ℝ) :=
        (div_left_inj₀ hlog_ne).mp him
      have h2 : (n : ℝ) = (m : ℝ) := mul_left_cancel₀ h2pi_ne h1
      exact hnm (by exact_mod_cast h2)
    have hzero : 1 - Complex.exp (((-Real.log γ : ℝ) : ℂ) * gammaZeroPoint γ n) = 0 := by
      simpa only [one_mul] using gammaZeroPoint_is_zero hγ n
    simp only [rawLagrange, hne, hnm, ↓reduceIte, hzero, mul_zero, zero_div]

/-- Continuous linear interpolation right inverse `RapidSeq →L[ℂ] AnalyticSchwartz` sending
`c : RapidSeq` to the entire function `s ↦ ∑' m : ℤ, c m * lagrangeBasis hγ m s`. -/
noncomputable def interpCLM {γ : ℝ} (hγ : 1 < γ) : RapidSeq →L[ℂ] AnalyticSchwartz :=
  have hterm_bd : ∀ (A k : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : RapidSeq) (m : ℤ) (s : ℂ), |s.re| ≤ A →
      (1 + |s.im|) ^ k * ‖c m * lagrangeBasis hγ m s‖ ≤
        C * (‖c m‖ * KotheSeqSpace.rapidlyDecreasingMatrix m k) := fun A k ↦ by
    obtain ⟨C, hC_nn, hC⟩ := rawLagrange_uniform_strip_bound hγ A k
    refine ⟨C, hC_nn, fun c m s hs ↦ ?_⟩
    have hm1 : (1 : ℝ) ≤ (|m| : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (|m| : ℝ) := by exact_mod_cast abs_nonneg m
      linarith
    have hpow_le : ((|m| : ℝ) + 1) ^ k ≤ KotheSeqSpace.rapidlyDecreasingMatrix m k := by
      rw [KotheSeqSpace.rapidlyDecreasingMatrix_apply]
      exact pow_le_pow_right₀ hm1 (Nat.le_succ k)
    calc (1 + |s.im|) ^ k * ‖c m * lagrangeBasis hγ m s‖
        = ‖c m‖ * ((1 + |s.im|) ^ k * ‖rawLagrange γ m s‖) := by
            rw [lagrangeBasis_apply, norm_mul]; ring
      _ ≤ ‖c m‖ * (C * ((|m| : ℝ) + 1) ^ k) :=
          mul_le_mul_of_nonneg_left (hC m s hs) (norm_nonneg _)
      _ ≤ ‖c m‖ * (C * KotheSeqSpace.rapidlyDecreasingMatrix m k) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le hC_nn) (norm_nonneg _)
      _ = C * (‖c m‖ * KotheSeqSpace.rapidlyDecreasingMatrix m k) := by ring
  have hsummable_pt : ∀ (c : RapidSeq) (s : ℂ),
      Summable (fun m : ℤ ↦ c m * lagrangeBasis hγ m s) := fun c s ↦ by
    obtain ⟨C, -, hC⟩ := hterm_bd ⌈|s.re|⌉₊ 0
    have hmem := (KotheSeqSpace.isKotheSeq_of_one_le_iff le_rfl).mp c.mem 0
    have hc0 : Summable (fun m : ℤ ↦ ‖c m‖ * KotheSeqSpace.rapidlyDecreasingMatrix m 0) :=
      hmem.congr fun m ↦ by simp only [Real.rpow_one]
    refine Summable.of_norm ((hc0.mul_left C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_)
    simpa only [pow_zero, one_mul] using hC c m s (Nat.le_ceil _)
  have hdiff : ∀ c : RapidSeq,
      Differentiable ℂ (fun s : ℂ ↦ ∑' m : ℤ, c m * lagrangeBasis hγ m s) := fun c ↦ by
    have hloc : TendstoLocallyUniformly
        (fun F : Finset ℤ ↦ fun s : ℂ ↦ ∑ m ∈ F, c m * lagrangeBasis hγ m s)
        (fun s : ℂ ↦ ∑' m : ℤ, c m * lagrangeBasis hγ m s) atTop := by
      rw [tendstoLocallyUniformly_iff_forall_isCompact]
      intro K hK
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
      let A : ℕ := ⌈max R 0⌉₊
      obtain ⟨C, -, hC⟩ := hterm_bd A 0
      have hc0 : Summable (fun m : ℤ ↦ ‖c m‖ * KotheSeqSpace.rapidlyDecreasingMatrix m 0) :=
        ((KotheSeqSpace.isKotheSeq_of_one_le_iff le_rfl).mp c.mem 0).congr
          fun m ↦ by simp only [Real.rpow_one]
      have hdom : Summable (fun m : ℤ ↦ C * (‖c m‖ * KotheSeqSpace.rapidlyDecreasingMatrix m 0)) :=
        hc0.mul_left C
      exact tendstoUniformlyOn_tsum hdom (f := fun m s ↦ c m * lagrangeBasis hγ m s)
        (s := K) fun m s hsK ↦ by
          have hsR : ‖s‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hR hsK
          have hsre : |s.re| ≤ (A : ℝ) :=
            (Complex.abs_re_le_norm s).trans (hsR.trans ((le_max_left R 0).trans (Nat.le_ceil _)))
          simpa only [pow_zero, one_mul] using hC c m s hsre
    rw [← differentiableOn_univ]
    exact hloc.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun F ↦
        (Differentiable.fun_sum fun m _ ↦
          Differentiable.const_mul (lagrangeBasis hγ m).differentiable (c m)).differentiableOn)
      isOpen_univ
  have hdecay : ∀ (A k : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : RapidSeq) (s : ℂ), |s.re| ≤ A →
      (1 + |s.im|) ^ k * ‖∑' m : ℤ, c m * lagrangeBasis hγ m s‖ ≤
        C * KotheSeqSpace.seminorm ℂ KotheSeqSpace.rapidlyDecreasingMatrix 1 k c := fun A k ↦ by
    obtain ⟨C, hC_nn, hC⟩ := hterm_bd A k
    refine ⟨C, hC_nn, fun c s hs ↦ ?_⟩
    have hck : Summable (fun m : ℤ ↦ ‖c m‖ * KotheSeqSpace.rapidlyDecreasingMatrix m k) :=
      ((KotheSeqSpace.isKotheSeq_of_one_le_iff le_rfl).mp c.mem k).congr
        fun m ↦ by simp only [Real.rpow_one]
    have hnorm_sum : Summable (fun m : ℤ ↦ ‖c m * lagrangeBasis hγ m s‖) :=
      (hsummable_pt c s).norm
    have h1 : ‖∑' m : ℤ, c m * lagrangeBasis hγ m s‖ ≤ ∑' m : ℤ, ‖c m * lagrangeBasis hγ m s‖ :=
      norm_tsum_le_tsum_norm hnorm_sum
    have hpow_nn : 0 ≤ (1 + |s.im|) ^ k := by positivity
    have hsem_eq : ∑' m : ℤ, ‖c m‖ * KotheSeqSpace.rapidlyDecreasingMatrix m k =
        KotheSeqSpace.seminorm ℂ KotheSeqSpace.rapidlyDecreasingMatrix 1 k c := by
      have h := KotheSeqSpace.seminorm_eq_tsum (𝕜 := ℂ)
        (A := KotheSeqSpace.rapidlyDecreasingMatrix) (p := 1) le_rfl k c
      simpa only [Real.rpow_one, div_one] using h.symm
    calc (1 + |s.im|) ^ k * ‖∑' m : ℤ, c m * lagrangeBasis hγ m s‖
        ≤ (1 + |s.im|) ^ k * ∑' m : ℤ, ‖c m * lagrangeBasis hγ m s‖ :=
          mul_le_mul_of_nonneg_left h1 hpow_nn
      _ = ∑' m : ℤ, (1 + |s.im|) ^ k * ‖c m * lagrangeBasis hγ m s‖ := tsum_mul_left.symm
      _ ≤ ∑' m : ℤ, C * (‖c m‖ * KotheSeqSpace.rapidlyDecreasingMatrix m k) :=
          (hnorm_sum.mul_left _).tsum_le_tsum (fun m ↦ hC c m s hs) (hck.mul_left C)
      _ = C * ∑' m : ℤ, ‖c m‖ * KotheSeqSpace.rapidlyDecreasingMatrix m k := tsum_mul_left
      _ = C * KotheSeqSpace.seminorm ℂ KotheSeqSpace.rapidlyDecreasingMatrix 1 k c := by
          rw [hsem_eq]
  let f : RapidSeq →ₗ[ℂ] AnalyticSchwartz :=
    { toFun := fun c ↦
        AnalyticSchwartz.ofImDecay (fun s ↦ ∑' m : ℤ, c m * lagrangeBasis hγ m s) (hdiff c)
          fun A k ↦ by
            obtain ⟨C, -, hC⟩ := hdecay A k
            exact ⟨C * KotheSeqSpace.seminorm ℂ KotheSeqSpace.rapidlyDecreasingMatrix 1 k c, hC c⟩
      map_add' := fun c₁ c₂ ↦ AnalyticSchwartz.ext fun s ↦ by
        change (∑' m : ℤ, (c₁ m + c₂ m) * lagrangeBasis hγ m s) =
          (∑' m : ℤ, c₁ m * lagrangeBasis hγ m s) + (∑' m : ℤ, c₂ m * lagrangeBasis hγ m s)
        simp_rw [add_mul]
        exact (hsummable_pt c₁ s).tsum_add (hsummable_pt c₂ s)
      map_smul' := fun a c ↦ AnalyticSchwartz.ext fun s ↦ by
        change (∑' m : ℤ, (a * c m) * lagrangeBasis hγ m s) =
          a * ∑' m : ℤ, c m * lagrangeBasis hγ m s
        simp_rw [mul_assoc]
        exact tsum_mul_left }
  ⟨f, WithSeminorms.continuous_of_isBounded
    (KotheSeqSpace.withSeminorms ℂ KotheSeqSpace.rapidlyDecreasingMatrix 1)
    AnalyticSchwartz.withSeminorms_imSeminorm f fun ⟨A, k⟩ ↦ by
      obtain ⟨C, hC_nn, hC⟩ := hdecay A k
      refine ⟨{k}, C.toNNReal, fun c ↦ ?_⟩
      simp only [Seminorm.comp_apply, _root_.smul_apply, Finset.sup_singleton, NNReal.smul_def,
        smul_eq_mul, Real.coe_toNNReal _ hC_nn]
      exact AnalyticSchwartz.imSeminorm_le_bound A k (f c) (hC c)⟩

@[simp, grind =]
theorem interpCLM_apply {γ : ℝ} (hγ : 1 < γ) (c : RapidSeq) (s : ℂ) :
    interpCLM hγ c s = ∑' m : ℤ, c m * lagrangeBasis hγ m s := rfl

/-- `interpCLM hγ` is a continuous right inverse to `evalZeroLatticeCLM hγ`. -/
@[simp, grind =]
theorem evalZeroLatticeCLM_interpCLM {γ : ℝ} (hγ : 1 < γ) (c : RapidSeq) :
    evalZeroLatticeCLM hγ (interpCLM hγ c) = c := by
  refine KotheSeqSpace.ext_of_forall fun n ↦ ?_
  rw [evalZeroLatticeCLM_apply, interpCLM_apply]
  have hterm : (fun m : ℤ ↦ c m * lagrangeBasis hγ m (gammaZeroPoint γ n)) =
      (fun m : ℤ ↦ if m = n then c n else 0) := by
    funext m
    rw [lagrangeBasis_apply_zeroPoint]
    by_cases hmn : m = n
    · subst hmn; simp
    · simp [hmn, Ne.symm hmn]
  rw [hterm, tsum_ite_eq]

/-- `interpCLM hγ` sends the canonical unit vector `rapidSingle m` to `lagrangeBasis hγ m`. -/
@[simp, grind =]
theorem interpCLM_rapidSingle {γ : ℝ} (hγ : 1 < γ) (m : ℤ) :
    interpCLM hγ (rapidSingle m) = lagrangeBasis hγ m := by
  refine AnalyticSchwartz.ext fun s ↦ ?_
  rw [interpCLM_apply]
  have hterm : (fun n : ℤ ↦ rapidSingle m n * lagrangeBasis hγ n s) =
      (fun n : ℤ ↦ if n = m then lagrangeBasis hγ m s else 0) := by
    funext n
    by_cases hnm : n = m
    · subst hnm
      simp [rapidSingle, KotheSeqSpace.single_apply_self]
    · simp [rapidSingle, hnm]
  rw [hterm, tsum_ite_eq]

/-- **Canonical Fréchet isomorphism $\Phi_\gamma$**:
`AS(ℂ) ⧸ (1 - γ^{-s}) AS(ℂ) ≃L[ℂ] RapidSeq` (equivalently
$S(\mathbb{R}_{>0} / \gamma^{\mathbb{Z}})$) induced by `evalZeroLatticeCLM hγ`, with continuous
inverse `mkQ ∘ interpCLM hγ`. -/
noncomputable def quotientGammaCLE {γ : ℝ} (hγ : 1 < γ) :
    (AnalyticSchwartz ⧸ LinearMap.range (AnalyticSchwartz.mulGammaCLM γ).toLinearMap) ≃L[ℂ]
      RapidSeq :=
  let K := LinearMap.range (AnalyticSchwartz.mulGammaCLM γ).toLinearMap
  have hker : K ≤ LinearMap.ker (evalZeroLatticeCLM hγ).toLinearMap :=
    (ker_evalZeroLatticeCLM hγ).ge
  let fwd : (AnalyticSchwartz ⧸ K) →ₗ[ℂ] RapidSeq :=
    K.liftQ (evalZeroLatticeCLM hγ).toLinearMap hker
  let mkQCLM : AnalyticSchwartz →L[ℂ] (AnalyticSchwartz ⧸ K) := ⟨K.mkQ, K.continuous_mkQ⟩
  let inv : RapidSeq →L[ℂ] (AnalyticSchwartz ⧸ K) := mkQCLM.comp (interpCLM hγ)
  { toLinearMap := fwd
    invFun := inv
    left_inv := fun q ↦ by
      obtain ⟨φ, rfl⟩ := K.mkQ_surjective q
      change K.mkQ (interpCLM hγ (evalZeroLatticeCLM hγ φ)) = K.mkQ φ
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      change interpCLM hγ (evalZeroLatticeCLM hγ φ) - φ ∈
        LinearMap.range (AnalyticSchwartz.mulGammaCLM γ).toLinearMap
      rw [← ker_evalZeroLatticeCLM hγ, LinearMap.mem_ker, map_sub,
        ContinuousLinearMap.coe_coe, evalZeroLatticeCLM_interpCLM, sub_self]
    right_inv := fun c ↦ by
      change evalZeroLatticeCLM hγ (interpCLM hγ c) = c
      exact evalZeroLatticeCLM_interpCLM hγ c
    continuous_toFun := K.isQuotientMap_mkQ.continuous_iff.mpr (evalZeroLatticeCLM hγ).continuous
    continuous_invFun := inv.continuous }

@[simp, grind =]
theorem quotientGammaCLE_apply_mk {γ : ℝ} (hγ : 1 < γ) (φ : AnalyticSchwartz) :
    quotientGammaCLE hγ
      (Submodule.Quotient.mk (p := LinearMap.range (AnalyticSchwartz.mulGammaCLM γ).toLinearMap)
        φ) =
      evalZeroLatticeCLM hγ φ := rfl

@[simp, grind =]
theorem quotientGammaCLE_symm_apply {γ : ℝ} (hγ : 1 < γ) (c : RapidSeq) :
    (quotientGammaCLE hγ).symm c =
      (LinearMap.range (AnalyticSchwartz.mulGammaCLM γ).toLinearMap).mkQ (interpCLM hγ c) := rfl

/-! ### 4. Absolute Schauder bases and dual bases for equations (4.6.1.29)–(4.6.1.30) -/

/-- The canonical basis vectors of `AS(ℂ) ⧸ (1 - γ^{-s}) AS(ℂ)` (pre-image of `rapidSingle`
under `quotientGammaCLE hγ`, i.e. classes of `lagrangeBasis hγ m`). -/
noncomputable def quotientGammaBasis {γ : ℝ} (hγ : 1 < γ) (m : ℤ) :
    AnalyticSchwartz ⧸ LinearMap.range (AnalyticSchwartz.mulGammaCLM γ).toLinearMap :=
  (quotientGammaCLE hγ).symm (rapidSingle m)

/-- The canonical biorthogonal functionals `a_m` on `AS(ℂ) ⧸ (1 - γ^{-s}) AS(ℂ)` (image of
`rapidCoord m` under the adjoint `Φ_γ'`), evaluating `[φ] ↦ φ (z_m)`. -/
noncomputable def quotientGammaDualBasis {γ : ℝ} (hγ : 1 < γ) (m : ℤ) :
    StrongDual ℂ
      (AnalyticSchwartz ⧸ LinearMap.range (AnalyticSchwartz.mulGammaCLM γ).toLinearMap) :=
  strongDualEquivOfCLE (quotientGammaCLE hγ) (rapidCoord m)

@[simp, grind =]
theorem quotientGammaDualBasis_apply_mk {γ : ℝ} (hγ : 1 < γ) (m : ℤ) (φ : AnalyticSchwartz) :
    quotientGammaDualBasis hγ m
      (Submodule.Quotient.mk (p := LinearMap.range (AnalyticSchwartz.mulGammaCLM γ).toLinearMap)
        φ) =
      φ (gammaZeroPoint γ m) := rfl

/-- **Absolute Schauder basis of `AS(ℂ) ⧸ (1 - γ^{-s}) AS(ℂ)`**:
the pre-image of the exponential basis under `Φ_γ` is an absolute Schauder basis of
`AS(ℂ) ⧸ (1 - γ^{-s}) AS(ℂ)`. -/
theorem quotientGamma_isAbsoluteSchauderBasis {γ : ℝ} (hγ : 1 < γ) :
    IsAbsoluteSchauderBasis (quotientGammaBasis hγ) (quotientGammaDualBasis hγ) :=
  isAbsoluteSchauderBasis_rapidSeq.map_equiv (quotientGammaCLE hγ).symm

/-- **Unconditional Schauder basis of the strong dual
`StrongDual ℂ (AS(ℂ) ⧸ (1 - γ^{-s}) AS(ℂ))`**:
the image of the dual basis under `Φ_γ'` is an unconditional Schauder basis of the strong dual. -/
theorem quotientGamma_strongDual_isUnconditionalSchauderBasis {γ : ℝ} (hγ : 1 < γ) :
    IsUnconditionalSchauderBasis (quotientGammaDualBasis hγ)
      (fun m ↦ (rapidDualCoord m).comp
        (strongDualEquivOfCLE (quotientGammaCLE hγ)).symm.toContinuousLinearMap) :=
  isUnconditionalSchauderBasis_strongDual_rapidSeq.map_equiv
    (strongDualEquivOfCLE (quotientGammaCLE hγ))

/-- The composite topological isomorphism
`((1 - γ^{-s}) AS(ℂ) ⧸ (1 - γ^{-s})² AS(ℂ)) ≃L[ℂ] RapidSeq` given by `Φ_γ ∘ P_γ⁻¹` from
equation (4.6.1.30). -/
noncomputable def doubleQuotientGammaCLE {γ : ℝ} (hγ : 1 < γ) :
    (LinearMap.range (AnalyticSchwartz.mulGammaCLM γ).toLinearMap ⧸
      ((LinearMap.range (AnalyticSchwartz.mulGammaCLM γ).toLinearMap).map
        (AnalyticSchwartz.mulGammaCLM γ).toLinearMap).comap
        (LinearMap.range (AnalyticSchwartz.mulGammaCLM γ).toLinearMap).subtype) ≃L[ℂ]
      RapidSeq :=
  (AnalyticSchwartz.mulGammaSqQuotientCLE hγ).trans (quotientGammaCLE hγ)

/-- The canonical basis of `(1 - γ^{-s}) AS(ℂ) ⧸ (1 - γ^{-s})² AS(ℂ)` renormalized by `log γ`. -/
noncomputable def doubleQuotientGammaBasis {γ : ℝ} (hγ : 1 < γ) (m : ℤ) :
    LinearMap.range (AnalyticSchwartz.mulGammaCLM γ).toLinearMap ⧸
      ((LinearMap.range (AnalyticSchwartz.mulGammaCLM γ).toLinearMap).map
        (AnalyticSchwartz.mulGammaCLM γ).toLinearMap).comap
        (LinearMap.range (AnalyticSchwartz.mulGammaCLM γ).toLinearMap).subtype :=
  (Real.log γ : ℂ) • (doubleQuotientGammaCLE hγ).symm (rapidSingle m)

/-- The unrenormalized image of the dual basis element `a_m` under `(P_γ⁻¹)' ∘ Φ_γ'`, acting on
`[φ] ∈ (1 - γ^{-s}) AS(ℂ) ⧸ (1 - γ^{-s})² AS(ℂ)` as `φ'(z_m) / log γ`. -/
noncomputable def doubleQuotientGammaDualBasis {γ : ℝ} (hγ : 1 < γ) (m : ℤ) :
    StrongDual ℂ
      (LinearMap.range (AnalyticSchwartz.mulGammaCLM γ).toLinearMap ⧸
        ((LinearMap.range (AnalyticSchwartz.mulGammaCLM γ).toLinearMap).map
          (AnalyticSchwartz.mulGammaCLM γ).toLinearMap).comap
          (LinearMap.range (AnalyticSchwartz.mulGammaCLM γ).toLinearMap).subtype) :=
  strongDualEquivOfCLE (doubleQuotientGammaCLE hγ) (rapidCoord m)

/-- **Derivative renormalization identity (closing formula of Section 4.6.1)**:
the image `doubleQuotientGammaDualBasis hγ m` of the dual basis element `a_m` under
`(P_γ⁻¹)' ∘ Φ_γ'` acts on the class of `φ ∈ (1 - γ^{-s}) AS(ℂ)` by
`φ'(z_m) / (log γ * γ ^ (-z_m)) = φ'(z_m) / log γ`, and rescaling by `log γ` recovers exact
derivative evaluation `φ ↦ φ'(z_m)`. -/
theorem doubleQuotientGamma_dualBasis_apply {γ : ℝ} (hγ : 1 < γ)
    (φ : LinearMap.range (AnalyticSchwartz.mulGammaCLM γ).toLinearMap) (m : ℤ) :
    let z : ℂ := gammaZeroPoint γ m
    let q := (((LinearMap.range (AnalyticSchwartz.mulGammaCLM γ).toLinearMap).map
      (AnalyticSchwartz.mulGammaCLM γ).toLinearMap).comap
      (LinearMap.range (AnalyticSchwartz.mulGammaCLM γ).toLinearMap).subtype).mkQ φ
    doubleQuotientGammaDualBasis hγ m q = deriv φ.1 z / ((Real.log γ : ℂ) * (γ : ℂ) ^ (-z)) ∧
      doubleQuotientGammaDualBasis hγ m q = deriv φ.1 z / (Real.log γ : ℂ) ∧
      ((Real.log γ : ℂ) • doubleQuotientGammaDualBasis hγ m) q = deriv φ.1 z := by
  intro z q
  have hlog_ne : (Real.log γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hγ).ne'
  have h1 : doubleQuotientGammaDualBasis hγ m q = AnalyticSchwartz.divGammaCLM hγ φ z := by
    let ψ := AnalyticSchwartz.divGammaCLM hγ φ
    have hφ : AnalyticSchwartz.mulGammaCLE hγ ψ = φ := by
      dsimp only [ψ]
      rw [← AnalyticSchwartz.mulGammaCLE_symm_apply hγ φ]
      exact (AnalyticSchwartz.mulGammaCLE hγ).apply_symm_apply φ
    have hmk : q =
        Submodule.Quotient.mk (p :=
          ((LinearMap.range (AnalyticSchwartz.mulGammaCLM γ).toLinearMap).map
          (AnalyticSchwartz.mulGammaCLM γ).toLinearMap).comap
          (LinearMap.range (AnalyticSchwartz.mulGammaCLM γ).toLinearMap).subtype)
          (AnalyticSchwartz.mulGammaCLE hγ ψ) := by
      rw [hφ]
      rfl
    change rapidCoord m
        (quotientGammaCLE hγ (AnalyticSchwartz.mulGammaSqQuotientCLE hγ q)) = ψ z
    rw [hmk, AnalyticSchwartz.mulGammaSqQuotientCLE_apply_mk, quotientGammaCLE_apply_mk,
      rapidCoord_apply, evalZeroLatticeCLM_apply]
  obtain ⟨hA, hB⟩ := AnalyticSchwartz.divGammaCLM_apply_zeroPoint hγ φ m
  change AnalyticSchwartz.divGammaCLM hγ φ z =
      deriv φ.1 z / ((Real.log γ : ℂ) * (γ : ℂ) ^ (-z)) at hA
  change AnalyticSchwartz.divGammaCLM hγ φ z = deriv φ.1 z / (Real.log γ : ℂ) at hB
  refine ⟨h1.trans hA, h1.trans hB, ?_⟩
  rw [_root_.smul_apply, smul_eq_mul, h1.trans hB, mul_div_cancel₀ _ hlog_ne]

/-- **Absolute Schauder basis of `(1 - γ^{-s}) AS(ℂ) ⧸ (1 - γ^{-s})² AS(ℂ)`** (renormalized by
`log γ` so that its dual functionals are exact derivative evaluations `[φ] ↦ φ'(z_m)`). -/
theorem doubleQuotientGamma_isAbsoluteSchauderBasis {γ : ℝ} (hγ : 1 < γ) :
    IsAbsoluteSchauderBasis (doubleQuotientGammaBasis hγ)
      (fun m ↦ (Real.log γ : ℂ)⁻¹ • doubleQuotientGammaDualBasis hγ m) := by
  have hlog_ne : (Real.log γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hγ).ne'
  exact (isAbsoluteSchauderBasis_rapidSeq.map_equiv (doubleQuotientGammaCLE hγ).symm).rescaled
    (c := fun _ ↦ (Real.log γ : ℂ)) (fun _ ↦ hlog_ne)

/-- **Unconditional Schauder basis of the strong dual of
`(1 - γ^{-s}) AS(ℂ) ⧸ (1 - γ^{-s})² AS(ℂ)`** via `(P_γ⁻¹)' ∘ Φ_γ'`. -/
theorem doubleQuotientGamma_strongDual_isUnconditionalSchauderBasis {γ : ℝ} (hγ : 1 < γ) :
    IsUnconditionalSchauderBasis (doubleQuotientGammaDualBasis hγ)
      (fun m ↦ (rapidDualCoord m).comp
        (strongDualEquivOfCLE (doubleQuotientGammaCLE hγ)).symm.toContinuousLinearMap) :=
  isUnconditionalSchauderBasis_strongDual_rapidSeq.map_equiv
    (strongDualEquivOfCLE (doubleQuotientGammaCLE hγ))

end GammaQuotientIsomorphism

end PeriodicSchauder
