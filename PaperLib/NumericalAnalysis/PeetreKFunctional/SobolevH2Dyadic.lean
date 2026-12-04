module

public import PaperLib.NumericalAnalysis.PeetreKFunctional.SobolevH2
public import Mathlib.Analysis.Fourier.FourierTransform
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.L2Multiplier
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Density
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Dyadic Multiscale Sobolev Series via the `(L^2, H^2)` Peetre `K`-Functional

Plancherel Fourier multiplier formula for `sobolevH2KFunctionalSq ⊤`, summable dyadic `H^1`
multiscale series estimates on `ℝ^d` and on bounded connected Lipschitz domains, and strict
positivity characterization on `L^2(ℝ^d)` (`d ≥ 1`) under standard Lean axioms.

## Main declarations

- `MeasureTheory.sobolevH2KFunctionalSq_top_eq_fourier_integral`,
  `MeasureTheory.summable_dyadic_sobolevH2KFunctionalSq_top`,
  `MeasureTheory.sobolevH2KFunctionalSq_dyadic_tsum_le`,
  `MeasureTheory.sobolevH2KFunctionalSq_dyadic_tsum_lipschitz_le`.
- `MeasureTheory.sobolevH2KFunctionalSq_top_eq_zero_iff`,
  `MeasureTheory.sobolevH2KFunctionalSq_pos_of_ne_zero`,
  `MeasureTheory.exists_w1p_top_sobolevH2KFunctionalSq_pos`.

## Source correspondence (`SobolevH2Dyadic.tex`)

- `\label{thm:peetre-sobolev-h2-fourier}`, `\label{thm:peetre-sobolev-h2-dyadic-top}`,
  `\label{thm:peetre-sobolev-h2-dyadic-lipschitz}`,
  `\label{prop:peetre-sobolev-h2-positivity}`.
- Classical references: E. M. Stein, *Singular Integrals and Differentiability Properties of
  Functions* (1970); F. A. Bornemann and H. Yserentant, *Numer. Math.* 64 (1993), 455–476.
-/

public section

open Filter Set TopologicalSpace
open scoped ContDiff Distributions ENNReal FourierTransform InnerProductSpace Laplacian
  LineDeriv NNReal Pointwise SchwartzMap Topology

namespace MeasureTheory

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private noncomputable def hessianEntryCLM (d : ℕ) :
    TauCeti.IteratedGradient (Euc d) 1 →L[ℝ] EuclideanSpace ℝ (Fin d × Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ WithLp.toLp 2 fun p : Fin d × Fin d ↦
        ⟪A (EuclideanSpace.single p.1 1), EuclideanSpace.single p.2 1⟫_ℝ
      map_add' := fun A B ↦ by ext p; simp [inner_add_left]
      map_smul' := fun c A ↦ by ext p; simp [inner_smul_left] }

private lemma norm_hessianEntryCLM_sq {d : ℕ} (A : TauCeti.IteratedGradient (Euc d) 1) :
    ‖hessianEntryCLM d A‖ ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d,
        ⟪A (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  change ‖⟪A (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ‖ ^ 2 = _
  rw [Real.norm_eq_abs, sq_abs]

private lemma sobolevH2SeminormSq_eq_norm_sq {d : ℕ}
    (Ω : Opens (Euc d)) (g : TauCeti.Wkp volume Ω 2 2) :
    sobolevH2SeminormSq Ω g =
      ‖(hessianEntryCLM d).compLpL 2 (volume.restrict (Ω : Set (Euc d)))
        (TauCeti.Wkp.iteratedGradient 1 g)‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq, sobolevH2SeminormSq_def]
  refine integral_congr_ae ?_
  filter_upwards [(hessianEntryCLM d).coeFn_compLpL (p := 2)
    (μ := volume.restrict (Ω : Set (Euc d))) (TauCeti.Wkp.iteratedGradient 1 g)] with x hx
  rw [hx, norm_hessianEntryCLM_sq]


section WholeSpaceFourierAndDyadic

private noncomputable def kSymbol {d : ℕ} (t : ℝ) (ξ : Euc d) : ℝ :=
  t ^ 2 * (2 * Real.pi * ‖ξ‖) ^ 4 / (1 + t ^ 2 * (2 * Real.pi * ‖ξ‖) ^ 4)

private lemma kSymbol_nonneg {d : ℕ} (t : ℝ) (ξ : Euc d) : 0 ≤ kSymbol t ξ :=
  div_nonneg (by positivity) (by positivity)

private lemma kSymbol_le_one {d : ℕ} (t : ℝ) (ξ : Euc d) : kSymbol t ξ ≤ 1 :=
  div_le_one_of_le₀ (by linarith [sq_nonneg t]) (by positivity)

private lemma continuous_kSymbol {d : ℕ} (t : ℝ) : Continuous (kSymbol (d := d) t) := by
  unfold kSymbol
  exact ((continuous_const.mul ((continuous_const.mul continuous_norm).pow 4))).div
    (continuous_const.add (continuous_const.mul ((continuous_const.mul continuous_norm).pow 4)))
    fun _ ↦ by positivity

private lemma dyadic_symbol_sum_range_le {ρ : ℝ} (hρ : 0 ≤ ρ) (N : ℕ) :
    ∑ j ∈ Finset.range N,
      (2 : ℝ) ^ (2 * j) *
        ((2 : ℝ) ^ (-(4 * j : ℤ)) * ρ ^ 4 / (1 + (2 : ℝ) ^ (-(4 * j : ℤ)) * ρ ^ 4)) ≤
      (8 / 3 : ℝ) * ρ ^ 2 := by
  rcases hρ.eq_or_lt with rfl | hρ_pos
  · simp
  · have hρ2 : 0 < ρ ^ 2 := sq_pos_of_pos hρ_pos
    let x : ℕ → ℝ := fun j ↦ (4 : ℝ) ^ j / ρ ^ 2
    have hx_pos (j : ℕ) : 0 < x j := div_pos (by positivity) hρ2
    have hterm (j : ℕ) :
        (2 : ℝ) ^ (2 * j) *
          ((2 : ℝ) ^ (-(4 * j : ℤ)) * ρ ^ 4 / (1 + (2 : ℝ) ^ (-(4 * j : ℤ)) * ρ ^ 4)) =
          ρ ^ 2 * (x j / (x j ^ 2 + 1)) := by
      have h2_2j : (2 : ℝ) ^ (2 * j) = (4 : ℝ) ^ j := by rw [pow_mul]; norm_num
      have h2_4j : (2 : ℝ) ^ (-(4 * j : ℤ)) = ((4 : ℝ) ^ (2 * j))⁻¹ := by
        rw [zpow_neg, show (4 * j : ℤ) = ((2 * (2 * j) : ℕ) : ℤ) by omega, zpow_natCast,
          pow_mul (2 : ℝ) 2 (2 * j)]
        norm_num
      have h4_2j : (4 : ℝ) ^ (2 * j) = ((4 : ℝ) ^ j) ^ 2 := by rw [mul_comm, pow_mul]
      rw [h2_2j, h2_4j, h4_2j]; dsimp only [x]
      have h4pos : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
      field_simp [hρ2.ne', h4pos.ne']
    simp_rw [hterm, ← Finset.mul_sum]
    have hgeom : Summable (fun k : ℕ ↦ (1 / 4 : ℝ) ^ k) ∧
        (∑' k : ℕ, (1 / 4 : ℝ) ^ k) = (4 / 3 : ℝ) :=
      ⟨summable_geometric_of_lt_one (by norm_num) (by norm_num), by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num⟩
    let S₁ := (Finset.range N).filter (fun j ↦ x j ≤ 1)
    let S₂ := (Finset.range N).filter (fun j ↦ ¬ x j ≤ 1)
    have hsplit : ∑ j ∈ Finset.range N, x j / (x j ^ 2 + 1) =
        (∑ j ∈ S₁, x j / (x j ^ 2 + 1)) + ∑ j ∈ S₂, x j / (x j ^ 2 + 1) :=
      (Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun j ↦ x j ≤ 1) _).symm
    have hS₁ : ∑ j ∈ S₁, x j / (x j ^ 2 + 1) ≤ (4 / 3 : ℝ) := by
      rcases S₁.eq_empty_or_nonempty with hE | hNE
      · rw [hE, Finset.sum_empty]; norm_num
      · let m := S₁.max' hNE
        have hm_le : x m ≤ 1 := (Finset.mem_filter.mp (S₁.max'_mem hNE)).2
        have hle_j : ∀ j ∈ S₁, x j / (x j ^ 2 + 1) ≤ (1 / 4 : ℝ) ^ (m - j) := fun j hj ↦ by
          have hjm : j ≤ m := S₁.le_max' j hj
          have hdiv : x j / (x j ^ 2 + 1) ≤ x j := div_le_self (hx_pos j).le (by nlinarith)
          have hxj : x j = (1 / 4 : ℝ) ^ (m - j) * x m := by
            dsimp only [x]
            have hm_eq : (4 : ℝ) ^ m = (4 : ℝ) ^ j * (4 : ℝ) ^ (m - j) := by
              rw [← pow_add, Nat.add_sub_of_le hjm]
            rw [one_div, inv_pow, hm_eq]; field_simp [hρ2.ne']
          exact hdiv.trans (hxj ▸ mul_le_of_le_one_right (by positivity) hm_le)
        have hinj : Set.InjOn (fun j ↦ m - j) S₁ := fun j₁ hj₁ j₂ hj₂ heq ↦ by
          change m - j₁ = m - j₂ at heq
          have h1 := S₁.le_max' j₁ hj₁; have h2 := S₁.le_max' j₂ hj₂; omega
        calc
          ∑ j ∈ S₁, x j / (x j ^ 2 + 1) ≤ ∑ j ∈ S₁, (1 / 4 : ℝ) ^ (m - j) :=
            Finset.sum_le_sum hle_j
          _ = ∑ k ∈ S₁.image (fun j ↦ m - j), (1 / 4 : ℝ) ^ k := (Finset.sum_image hinj).symm
          _ ≤ ∑' k : ℕ, (1 / 4 : ℝ) ^ k := hgeom.1.sum_le_tsum _ fun _ _ ↦ by positivity
          _ = (4 / 3 : ℝ) := hgeom.2
    have hS₂ : ∑ j ∈ S₂, x j / (x j ^ 2 + 1) ≤ (4 / 3 : ℝ) := by
      rcases S₂.eq_empty_or_nonempty with hE | hNE
      · rw [hE, Finset.sum_empty]; norm_num
      · let m := S₂.min' hNE
        have hm_gt : 1 < x m := not_le.mp (Finset.mem_filter.mp (S₂.min'_mem hNE)).2
        have hle_j : ∀ j ∈ S₂, x j / (x j ^ 2 + 1) ≤ (1 / 4 : ℝ) ^ (j - m) := fun j hj ↦ by
          have hmj : m ≤ j := S₂.min'_le j hj
          have hxj_pos := hx_pos j
          have hdiv : x j / (x j ^ 2 + 1) ≤ (x j)⁻¹ := by
            rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hxj_pos]; nlinarith
          have hxj : (x j)⁻¹ = (1 / 4 : ℝ) ^ (j - m) * (x m)⁻¹ := by
            dsimp only [x]
            have hj_eq : (4 : ℝ) ^ j = (4 : ℝ) ^ m * (4 : ℝ) ^ (j - m) := by
              rw [← pow_add, Nat.add_sub_of_le hmj]
            rw [one_div, inv_pow, hj_eq]; field_simp [hρ2.ne']
          exact hdiv.trans (hxj ▸ mul_le_of_le_one_right (by positivity)
            (inv_le_one_of_one_le₀ hm_gt.le))
        have hinj : Set.InjOn (fun j ↦ j - m) S₂ := fun j₁ hj₁ j₂ hj₂ heq ↦ by
          change j₁ - m = j₂ - m at heq
          have h1 := S₂.min'_le j₁ hj₁; have h2 := S₂.min'_le j₂ hj₂; omega
        calc
          ∑ j ∈ S₂, x j / (x j ^ 2 + 1) ≤ ∑ j ∈ S₂, (1 / 4 : ℝ) ^ (j - m) :=
            Finset.sum_le_sum hle_j
          _ = ∑ k ∈ S₂.image (fun j ↦ j - m), (1 / 4 : ℝ) ^ k := (Finset.sum_image hinj).symm
          _ ≤ ∑' k : ℕ, (1 / 4 : ℝ) ^ k := hgeom.1.sum_le_tsum _ fun _ _ ↦ by positivity
          _ = (4 / 3 : ℝ) := hgeom.2
    nlinarith

private lemma memLp_iteratedFDeriv_schwartz {d : ℕ} (f : 𝓢(Euc d, ℝ)) (k : ℕ) :
    MemLp (iteratedFDeriv ℝ k f) 2 (volume : Measure (Euc d)) := by
  have hcont : Continuous (iteratedFDeriv ℝ k f) :=
    (f.smooth ⊤).continuous_iteratedFDeriv (by exact_mod_cast le_top)
  have hint1 := f.integrable_norm_iteratedFDeriv (μ := volume) k
  let C := SchwartzMap.seminorm ℝ 0 k f
  have hbd (x : Euc d) : ‖iteratedFDeriv ℝ k f x‖ ≤ C :=
    SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ f k x
  refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr ?_
  refine (hint1.const_mul C).mono' (hcont.norm.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (hbd x) (norm_nonneg _)

private lemma schwartz_hessian_entry_eq {d : ℕ} (f : 𝓢(Euc d, ℝ)) (x : Euc d) (i j : Fin d) :
    ⟪TauCeti.iteratedGradientChain (f : Euc d → ℝ) 1 x (EuclideanSpace.single i 1),
      EuclideanSpace.single j 1⟫_ℝ =
      (∂_{EuclideanSpace.single i (1 : ℝ)} (∂_{EuclideanSpace.single j (1 : ℝ)} f) :
        𝓢(Euc d, ℝ)) x := by
  let ei : Euc d := EuclideanSpace.single i (1 : ℝ)
  let ej : Euc d := EuclideanSpace.single j (1 : ℝ)
  have hgrad_diff : DifferentiableAt ℝ (_root_.gradient (f : Euc d → ℝ)) x := by
    have h := (TauCeti.contDiffAt_iteratedGradientChain (m := 1)
      ((f.smooth 3).contDiffAt (x := x)) 0 (by decide)).differentiableAt one_ne_zero
    rwa [TauCeti.iteratedGradientChain_zero] at h
  have h1 : ⟪TauCeti.iteratedGradientChain (f : Euc d → ℝ) 1 x ei, ej⟫_ℝ =
      fderiv ℝ (fun y ↦ ⟪ej, _root_.gradient (f : Euc d → ℝ) y⟫_ℝ) x ei := by
    rw [TauCeti.iteratedGradientChain_succ, TauCeti.iteratedGradientChain_zero, real_inner_comm]
    change (innerSL ℝ ej) (fderiv ℝ (_root_.gradient (f : Euc d → ℝ)) x ei) = _
    rw [← ContinuousLinearMap.comp_apply, ← (innerSL ℝ ej).fderiv]
    exact congrArg (fun L ↦ L ei)
      (fderiv_comp x (innerSL ℝ ej).differentiableAt hgrad_diff).symm
  have h2 : (fun y ↦ ⟪ej, _root_.gradient (f : Euc d → ℝ) y⟫_ℝ) =
      ⇑(∂_{ej} f : 𝓢(Euc d, ℝ)) := by
    ext y
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, real_inner_comm, inner_gradient_left]
  rw [h1, h2, ← SchwartzMap.lineDerivOp_apply_eq_fderiv]

private lemma sobolevH2SeminormSq_top_of_ae_eq_schwartz {d : ℕ}
    {g : TauCeti.Wkp volume (⊤ : Opens (Euc d)) 2 2} {f : 𝓢(Euc d, ℝ)}
    (hg_val : (TauCeti.Wkp.value 2 g : Euc d → ℝ) =ᵐ[volume.restrict (⊤ : Opens (Euc d))] f) :
    sobolevH2SeminormSq ⊤ g =
      ∑ i : Fin d, ∑ j : Fin d,
        ∫ x : Euc d,
          ((∂_{EuclideanSpace.single i (1 : ℝ)} (∂_{EuclideanSpace.single j (1 : ℝ)} f) :
            𝓢(Euc d, ℝ)) x) ^ 2 := by
  have hf_cd : ContDiffOn ℝ 2 (f : Euc d → ℝ) (⊤ : Opens (Euc d)) := (f.smooth 2).contDiffOn
  have hD := TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 g hf_cd hg_val
  rw [sobolevH2SeminormSq_def]
  have hae : (fun x : Euc d ↦ ∑ i : Fin d, ∑ j : Fin d,
      ⟪TauCeti.Wkp.iteratedGradient 1 g x (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ ^ 2) =ᵐ[volume.restrict (⊤ : Opens (Euc d))]
      fun x : Euc d ↦ ∑ i : Fin d, ∑ j : Fin d,
        ((∂_{EuclideanSpace.single i (1 : ℝ)} (∂_{EuclideanSpace.single j (1 : ℝ)} f) :
          𝓢(Euc d, ℝ)) x) ^ 2 := by
    filter_upwards [hD] with x hx
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hx, schwartz_hessian_entry_eq]
  rw [integral_congr_ae hae, Opens.coe_top, Measure.restrict_univ]
  have hint (i j : Fin d) : Integrable (fun x : Euc d ↦
      ((∂_{EuclideanSpace.single i (1 : ℝ)} (∂_{EuclideanSpace.single j (1 : ℝ)} f) :
        𝓢(Euc d, ℝ)) x) ^ 2) volume := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (∂_{EuclideanSpace.single i (1 : ℝ)} (∂_{EuclideanSpace.single j (1 : ℝ)} f) :
        𝓢(Euc d, ℝ)).integrable_norm_pow_mul_norm_sq (μ := volume) 0
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hint i j

private lemma exists_wkp_top_of_schwartz {d : ℕ} (f : 𝓢(Euc d, ℝ)) :
    ∃ g : TauCeti.Wkp volume (⊤ : Opens (Euc d)) 2 2,
      (TauCeti.Wkp.value 2 g : Euc d → ℝ) =ᵐ[volume.restrict (⊤ : Opens (Euc d))] f ∧
      sobolevH2SeminormSq ⊤ g =
        ∑ i : Fin d, ∑ j : Fin d,
          ∫ x : Euc d,
            ((∂_{EuclideanSpace.single i (1 : ℝ)} (∂_{EuclideanSpace.single j (1 : ℝ)} f) :
              𝓢(Euc d, ℝ)) x) ^ 2 := by
  have hf_cd : ContDiffOn ℝ 2 (f : Euc d → ℝ) (⊤ : Opens (Euc d)) := (f.smooth 2).contDiffOn
  obtain ⟨g, hg_val⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn (mu := volume)
    (Omega := (⊤ : Opens (Euc d))) (p := 2) 2 hf_cd fun i _ ↦ by
      rw [Opens.coe_top, Measure.restrict_univ]; exact memLp_iteratedFDeriv_schwartz f i
  exact ⟨g, hg_val, sobolevH2SeminormSq_top_of_ae_eq_schwartz hg_val⟩

private lemma schwartz_hessian_fourier_sum {d : ℕ} (fℂ : 𝓢(Euc d, ℂ)) :
    (∑ i : Fin d, ∑ j : Fin d,
      ∫ x : Euc d,
        ‖(∂_{EuclideanSpace.single i (1 : ℝ)} (∂_{EuclideanSpace.single j (1 : ℝ)} fℂ) :
          𝓢(Euc d, ℂ)) x‖ ^ 2) =
      ∫ ξ : Euc d, (2 * Real.pi * ‖ξ‖) ^ 4 * ‖𝓕 fℂ ξ‖ ^ 2 := by
  let hb := EuclideanSpace.basisFun (Fin d) ℝ
  have htoLp (u : 𝓢(Euc d, ℂ)) : ∫ x : Euc d, ‖u x‖ ^ 2 = ‖u.toLp 2‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine (integral_congr_ae ?_).symm
    filter_upwards [u.coeFn_toLp 2 volume] with x hx
    rw [hx]
  have h1 : (∑ i : Fin d, ∑ j : Fin d,
      ∫ x : Euc d,
        ‖(∂_{EuclideanSpace.single i (1 : ℝ)} (∂_{EuclideanSpace.single j (1 : ℝ)} fℂ) :
          𝓢(Euc d, ℂ)) x‖ ^ 2) =
      ∑ i : Fin d, ∑ j : Fin d, ‖(∂_{hb i} (∂_{hb j} fℂ)).toLp 2‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [hb, EuclideanSpace.basisFun_apply, htoLp]
  rw [h1, SchwartzMap.sum_sum_norm_toLp_lineDerivOp_lineDerivOp_sq hb fℂ, ← htoLp (Δ fℂ),
    ← SchwartzMap.integral_norm_sq_fourier (Δ fℂ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  change ‖(𝓕 (Δ fℂ) : 𝓢(Euc d, ℂ)) ξ‖ ^ 2 = _
  rw [SchwartzMap.fourier_laplacian_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private lemma lineDerivOp_postcompCLM_apply {d : ℕ} {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) (u : 𝓢(Euc d, F)) (v x : Euc d) :
    (∂_{v} (u.postcompCLM L) : 𝓢(Euc d, G)) x = L ((∂_{v} u : 𝓢(Euc d, F)) x) := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hcomp : ⇑(u.postcompCLM L) = L ∘ ⇑u := by ext y; rfl
  rw [hcomp, fderiv_comp x L.differentiableAt ((u.smooth 1).contDiffAt.differentiableAt
    one_ne_zero), L.fderiv, ContinuousLinearMap.comp_apply]

private lemma hasTemperateGrowth_resolventSymbol {d : ℕ} (t : ℝ) :
    (fun ξ : Euc d ↦ (((1 + t ^ 2 * (2 * Real.pi * ‖ξ‖) ^ 4)⁻¹ : ℝ) : ℂ)).HasTemperateGrowth := by
  have hbase : (fun s : ℝ ↦ (1 + ‖s‖ ^ 2) ^ (-1 : ℝ)).HasTemperateGrowth :=
    Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ (-1 : ℝ)
  have harg : (fun ξ : Euc d ↦ |t| * (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2).HasTemperateGrowth := by
    have hmul := (Function.HasTemperateGrowth.const (|t| * (2 * Real.pi) ^ 2)).mul
      (Function.hasTemperateGrowth_norm_sq (H := Euc d))
    simpa [Pi.mul_def] using hmul
  have hreal : (fun ξ : Euc d ↦ (1 + t ^ 2 * (2 * Real.pi * ‖ξ‖) ^ 4)⁻¹).HasTemperateGrowth := by
    have hcomp := hbase.comp harg
    convert hcomp using 1
    ext ξ; dsimp only [Function.comp_apply]
    rw [Real.norm_eq_abs, sq_abs, Real.rpow_neg_one]
    congr 1; simp only [mul_pow, sq_abs]; ring
  exact Complex.hasTemperateGrowth_ofReal.comp hreal

private lemma schwartz_fourier_sub {d : ℕ} (u v : 𝓢(Euc d, ℂ)) :
    (𝓕 (u - v) : 𝓢(Euc d, ℂ)) = 𝓕 u - 𝓕 v := by
  rw [← SchwartzMap.fourierTransformCLM_apply ℂ, ← SchwartzMap.fourierTransformCLM_apply ℂ,
    ← SchwartzMap.fourierTransformCLM_apply ℂ, map_sub]

private lemma sobolevH2KFunctionalSq_top_schwartz_le {d : ℕ} (t : ℝ) (f : 𝓢(Euc d, ℝ))
    {w : Lp ℝ 2 (volume.restrict ((⊤ : Opens (Euc d)) : Set (Euc d)))}
    (hw : (w : Euc d → ℝ) =ᵐ[volume.restrict ((⊤ : Opens (Euc d)) : Set (Euc d))] f) :
    sobolevH2KFunctionalSq ⊤ t w ≤
      ∫ ξ : Euc d, kSymbol t ξ * ‖𝓕 (f.postcompCLM Complex.ofRealCLM) ξ‖ ^ 2 := by
  let fℂ : 𝓢(Euc d, ℂ) := f.postcompCLM Complex.ofRealCLM
  let m : Euc d → ℂ := fun ξ ↦ (((1 + t ^ 2 * (2 * Real.pi * ‖ξ‖) ^ 4)⁻¹ : ℝ) : ℂ)
  have hm : m.HasTemperateGrowth := hasTemperateGrowth_resolventSymbol t
  let ψℂ : 𝓢(Euc d, ℂ) := SchwartzMap.fourierMultiplierCLM ℂ m fℂ
  let gS : 𝓢(Euc d, ℝ) := ψℂ.postcompCLM Complex.reCLM
  obtain ⟨g, hg_val, hg_sem⟩ := exists_wkp_top_of_schwartz gS
  have hpsi_fourier (ξ : Euc d) : 𝓕 ψℂ ξ = m ξ • 𝓕 fℂ ξ := by
    change (𝓕 (SchwartzMap.fourierMultiplierCLM ℂ m fℂ) : 𝓢(Euc d, ℂ)) ξ = _
    rw [SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
      SchwartzMap.smulLeftCLM_apply_apply hm]
  have hval_le : ‖w - TauCeti.Wkp.value 2 g‖ ^ 2 ≤
      ∫ ξ : Euc d,
        ((t ^ 2 * (2 * Real.pi * ‖ξ‖) ^ 4 / (1 + t ^ 2 * (2 * Real.pi * ‖ξ‖) ^ 4)) ^ 2) *
          ‖𝓕 fℂ ξ‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    have hae : (fun x ↦ ‖(w - TauCeti.Wkp.value 2 g) x‖ ^ 2) =ᵐ[
          volume.restrict ((⊤ : Opens (Euc d)) : Set (Euc d))]
        fun x ↦ (f x - gS x) ^ 2 := by
      filter_upwards [Lp.coeFn_sub w (TauCeti.Wkp.value 2 g), hw, hg_val] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, Real.norm_eq_abs, sq_abs]
    rw [integral_congr_ae hae, Opens.coe_top, Measure.restrict_univ]
    have hpt_re : ∫ x : Euc d, (f x - gS x) ^ 2 ≤ ∫ x : Euc d, ‖(fℂ - ψℂ) x‖ ^ 2 := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        ((fℂ - ψℂ).integrable_norm_pow_mul_norm_sq 0 |>.congr
          (Filter.Eventually.of_forall fun x ↦ by simp))
        (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      have hre : f x - gS x = ((fℂ - ψℂ) x).re := rfl
      have habs : |((fℂ - ψℂ) x).re| ≤ ‖(fℂ - ψℂ) x‖ := Complex.abs_re_le_norm _
      rw [hre, ← sq_abs ((fℂ - ψℂ) x).re]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    refine hpt_re.trans ?_
    rw [← SchwartzMap.integral_norm_sq_fourier (fℂ - ψℂ)]
    refine le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_))
    have hdiff : (𝓕 (fℂ - ψℂ) : 𝓢(Euc d, ℂ)) ξ = ((1 : ℂ) - m ξ) • 𝓕 fℂ ξ := by
      rw [schwartz_fourier_sub, sub_apply, hpsi_fourier, sub_smul, one_smul]
    change ‖(𝓕 (fℂ - ψℂ) : 𝓢(Euc d, ℂ)) ξ‖ ^ 2 = _
    rw [hdiff, norm_smul, mul_pow]
    congr 1
    have hden : 0 < 1 + t ^ 2 * (2 * Real.pi * ‖ξ‖) ^ 4 := by positivity
    have h1m_real :
        (1 : ℝ) - (1 + t ^ 2 * (2 * Real.pi * ‖ξ‖) ^ 4)⁻¹ =
          t ^ 2 * (2 * Real.pi * ‖ξ‖) ^ 4 / (1 + t ^ 2 * (2 * Real.pi * ‖ξ‖) ^ 4) := by
      field_simp [hden.ne']; ring
    have h1m : (1 : ℂ) - m ξ =
        (((t ^ 2 * (2 * Real.pi * ‖ξ‖) ^ 4 / (1 + t ^ 2 * (2 * Real.pi * ‖ξ‖) ^ 4) : ℝ)) : ℂ) := by
      dsimp only [m]; exact_mod_cast h1m_real
    rw [h1m, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsem_le : sobolevH2SeminormSq ⊤ g ≤
      ∫ ξ : Euc d,
        ((2 * Real.pi * ‖ξ‖) ^ 4 / (1 + t ^ 2 * (2 * Real.pi * ‖ξ‖) ^ 4) ^ 2) *
          ‖𝓕 fℂ ξ‖ ^ 2 := by
    rw [hg_sem]
    have hpt (i j : Fin d) :
        ∫ x : Euc d,
          ((∂_{EuclideanSpace.single i (1 : ℝ)} (∂_{EuclideanSpace.single j (1 : ℝ)} gS) :
            𝓢(Euc d, ℝ)) x) ^ 2 ≤
          ∫ x : Euc d,
            ‖(∂_{EuclideanSpace.single i (1 : ℝ)} (∂_{EuclideanSpace.single j (1 : ℝ)} ψℂ) :
              𝓢(Euc d, ℂ)) x‖ ^ 2 := by
      let ei : Euc d := EuclideanSpace.single i (1 : ℝ)
      let ej : Euc d := EuclideanSpace.single j (1 : ℝ)
      change ∫ x : Euc d, (∂_{ei} (∂_{ej} gS) : 𝓢(Euc d, ℝ)) x ^ 2 ≤
        ∫ x : Euc d, ‖(∂_{ei} (∂_{ej} ψℂ) : 𝓢(Euc d, ℂ)) x‖ ^ 2
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        ((∂_{ei} (∂_{ej} ψℂ) : 𝓢(Euc d, ℂ)).integrable_norm_pow_mul_norm_sq 0 |>.congr
          (Filter.Eventually.of_forall fun x ↦ by simp))
        (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      have hre : (∂_{ei} (∂_{ej} gS) : 𝓢(Euc d, ℝ)) x =
          ((∂_{ei} (∂_{ej} ψℂ) : 𝓢(Euc d, ℂ)) x).re := by
        have h1 : ∂_{ej} gS = (∂_{ej} ψℂ).postcompCLM Complex.reCLM := by
          ext y; exact lineDerivOp_postcompCLM_apply Complex.reCLM ψℂ ej y
        rw [h1, lineDerivOp_postcompCLM_apply]; rfl
      have habs := Complex.abs_re_le_norm ((∂_{ei} (∂_{ej} ψℂ) : 𝓢(Euc d, ℂ)) x)
      rw [hre, ← sq_abs ((∂_{ei} (∂_{ej} ψℂ) : 𝓢(Euc d, ℂ)) x).re]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpt i j).trans ?_
    rw [schwartz_hessian_fourier_sum ψℂ]
    refine le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_))
    change (2 * Real.pi * ‖ξ‖) ^ 4 * ‖(𝓕 ψℂ : 𝓢(Euc d, ℂ)) ξ‖ ^ 2 = _
    rw [hpsi_fourier ξ, norm_smul, mul_pow]
    have hm_norm : ‖m ξ‖ ^ 2 = (1 + t ^ 2 * (2 * Real.pi * ‖ξ‖) ^ 4)⁻¹ ^ 2 := by
      dsimp only [m]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    dsimp only; simp_rw [mul_pow]; rw [hm_norm, div_eq_mul_inv, inv_pow]; ring
  have hint_f : Integrable (fun ξ : Euc d ↦ ‖𝓕 fℂ ξ‖ ^ 2) volume := by
    have h := (𝓕 fℂ).integrable_norm_pow_mul_norm_sq (μ := volume) 0
    simpa only [pow_zero, one_mul] using h
  have hint_a : Integrable (fun ξ : Euc d ↦
      ((t ^ 2 * (2 * Real.pi * ‖ξ‖) ^ 4 / (1 + t ^ 2 * (2 * Real.pi * ‖ξ‖) ^ 4)) ^ 2) *
        ‖𝓕 fℂ ξ‖ ^ 2) volume := by
    refine hint_f.mono' (((continuous_kSymbol t).pow 2).mul
      ((𝓕 fℂ).continuous.norm.pow 2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hk : kSymbol t ξ ^ 2 ≤ 1 := by nlinarith [kSymbol_nonneg t ξ, kSymbol_le_one t ξ]
    exact mul_le_of_le_one_left (sq_nonneg _) hk
  have hint_b : Integrable (fun ξ : Euc d ↦
      ((2 * Real.pi * ‖ξ‖) ^ 4 / (1 + t ^ 2 * (2 * Real.pi * ‖ξ‖) ^ 4) ^ 2) *
        ‖𝓕 fℂ ξ‖ ^ 2) volume := by
    have hbase4 := (𝓕 fℂ).integrable_norm_pow_mul_norm_sq (μ := volume) 4
    have hcont : Continuous (fun ξ : Euc d ↦
        ((2 * Real.pi * ‖ξ‖) ^ 4 / (1 + t ^ 2 * (2 * Real.pi * ‖ξ‖) ^ 4) ^ 2) *
          ‖𝓕 fℂ ξ‖ ^ 2) :=
      (((continuous_const.mul continuous_norm).pow 4).div
        ((continuous_const.add (continuous_const.mul
          ((continuous_const.mul continuous_norm).pow 4))).pow 2)
        fun ξ ↦ by have h : 0 < 1 + t ^ 2 * (2 * Real.pi * ‖ξ‖) ^ 4 := by positivity
                   exact pow_ne_zero 2 h.ne').mul ((𝓕 fℂ).continuous.norm.pow 2)
    refine (hbase4.const_mul ((2 * Real.pi) ^ 4)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hden1 : 1 ≤ (1 + t ^ 2 * (2 * Real.pi * ‖ξ‖) ^ 4) ^ 2 := by
      have h0 : 0 ≤ t ^ 2 * (2 * Real.pi * ‖ξ‖) ^ 4 := by positivity
      nlinarith
    have hdiv : (2 * Real.pi * ‖ξ‖) ^ 4 / (1 + t ^ 2 * (2 * Real.pi * ‖ξ‖) ^ 4) ^ 2 ≤
        (2 * Real.pi) ^ 4 * ‖ξ‖ ^ 4 :=
      (div_le_self (by positivity) hden1).trans_eq (by ring)
    nlinarith [sq_nonneg ‖𝓕 fℂ ξ‖]
  refine (sobolevH2KFunctionalSq_le ⊤ t w g).trans ?_
  refine (add_le_add hval_le (mul_le_mul_of_nonneg_left hsem_le (sq_nonneg t))).trans ?_
  rw [← integral_const_mul, ← integral_add hint_a (hint_b.const_mul _)]
  refine le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_))
  dsimp only [kSymbol]
  have hden : 0 < 1 + t ^ 2 * (2 * Real.pi * ‖ξ‖) ^ 4 := by positivity
  field_simp [hden.ne']
  ring

private lemma le_sobolevH2KFunctionalSq_top_schwartz {d : ℕ} (t : ℝ) (f : 𝓢(Euc d, ℝ))
    {w : Lp ℝ 2 (volume.restrict ((⊤ : Opens (Euc d)) : Set (Euc d)))}
    (hw : (w : Euc d → ℝ) =ᵐ[volume.restrict ((⊤ : Opens (Euc d)) : Set (Euc d))] f) :
    ∫ ξ : Euc d, kSymbol t ξ * ‖𝓕 (f.postcompCLM Complex.ofRealCLM) ξ‖ ^ 2 ≤
      sobolevH2KFunctionalSq ⊤ t w := by
  let fℂ : 𝓢(Euc d, ℂ) := f.postcompCLM Complex.ofRealCLM
  set B := ∫ ξ : Euc d, kSymbol t ξ * ‖𝓕 fℂ ξ‖ ^ 2
  refine le_sobolevH2KFunctionalSq_iff.mpr ?_
  have hclosed : IsClosed {g : TauCeti.Wkp volume (⊤ : Opens (Euc d)) 2 2 |
      B ≤ ‖w - TauCeti.Wkp.value 2 g‖ ^ 2 + t ^ 2 * sobolevH2SeminormSq ⊤ g} := by
    refine isClosed_le continuous_const ?_
    have hc1 : Continuous (fun g : TauCeti.Wkp volume (⊤ : Opens (Euc d)) 2 2 ↦
        ‖w - TauCeti.Wkp.value 2 g‖ ^ 2) := by
      have hsub : Continuous (fun g : TauCeti.Wkp volume (⊤ : Opens (Euc d)) 2 2 ↦
          w - TauCeti.Wkp.valueL 2 g) :=
        continuous_const.sub (TauCeti.Wkp.valueL 2).continuous
      exact (hsub.norm.pow 2).congr fun g ↦ by
        dsimp only [Pi.pow_apply]; rw [TauCeti.Wkp.valueL_apply]
    have hc2 : Continuous (fun g : TauCeti.Wkp volume (⊤ : Opens (Euc d)) 2 2 ↦
        sobolevH2SeminormSq ⊤ g) := by
      simp_rw [sobolevH2SeminormSq_eq_norm_sq, ← TauCeti.Wkp.iteratedGradientL_apply]
      exact (((hessianEntryCLM d).compLpL 2
        (volume.restrict ((⊤ : Opens (Euc d)) : Set (Euc d)))).continuous.comp
        (TauCeti.Wkp.iteratedGradientL 1).continuous).norm.pow 2
    exact hc1.add (continuous_const.mul hc2)
  have hdense := TauCeti.Wkp.denseRange_ofTestFunctionₗ_top (E := Euc d) (mu := volume)
    (p := 2) ENNReal.ofNat_ne_top 2
  intro g
  refine hdense.induction_on g hclosed fun η ↦ ?_
  let ηS : 𝓢(Euc d, ℝ) := η.hasCompactSupport.toSchwartzMap η.contDiff
  let ηℂ : 𝓢(Euc d, ℂ) := ηS.postcompCLM Complex.ofRealCLM
  have hη_val : (TauCeti.Wkp.value 2 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume)
      (Omega := (⊤ : Opens (Euc d))) (p := 2) 2 η) : Euc d → ℝ) =ᵐ[
        volume.restrict ((⊤ : Opens (Euc d)) : Set (Euc d))] ηS := by
    rw [TauCeti.Wkp.value_ofTestFunctionₗ]
    exact TauCeti.testFunctionLp_apply_ae 2 η
  have hval_eq : ‖w - TauCeti.Wkp.value 2
      (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := (⊤ : Opens (Euc d))) (p := 2) 2 η)‖ ^
      2 = ∫ ξ : Euc d, ‖𝓕 fℂ ξ - 𝓕 ηℂ ξ‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    have hae : (fun x ↦ ‖(w - TauCeti.Wkp.value 2 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume)
          (Omega := (⊤ : Opens (Euc d))) (p := 2) 2 η)) x‖ ^ 2) =ᵐ[
            volume.restrict ((⊤ : Opens (Euc d)) : Set (Euc d))]
        fun x ↦ ‖(fℂ - ηℂ) x‖ ^ 2 := by
      filter_upwards [Lp.coeFn_sub w (TauCeti.Wkp.value 2
          (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := (⊤ : Opens (Euc d))) (p := 2) 2 η)),
        hw, hη_val] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
      change ‖f x - ηS x‖ ^ 2 = ‖((f x : ℂ) - (ηS x : ℂ))‖ ^ 2
      rw [← Complex.ofReal_sub, Complex.norm_real]
    rw [integral_congr_ae hae, Opens.coe_top, Measure.restrict_univ,
      ← SchwartzMap.integral_norm_sq_fourier (fℂ - ηℂ)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    change ‖(𝓕 (fℂ - ηℂ) : 𝓢(Euc d, ℂ)) ξ‖ ^ 2 = _
    rw [schwartz_fourier_sub, sub_apply]
  have hsem_eq : sobolevH2SeminormSq ⊤ (TauCeti.Wkp.ofTestFunctionₗ (mu := volume)
      (Omega := (⊤ : Opens (Euc d))) (p := 2) 2 η) =
      ∫ ξ : Euc d, (2 * Real.pi * ‖ξ‖) ^ 4 * ‖𝓕 ηℂ ξ‖ ^ 2 := by
    rw [sobolevH2SeminormSq_top_of_ae_eq_schwartz hη_val, ← schwartz_hessian_fourier_sum ηℂ]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    let ei : Euc d := EuclideanSpace.single i (1 : ℝ)
    let ej : Euc d := EuclideanSpace.single j (1 : ℝ)
    have h1 : ∂_{ej} ηℂ = (∂_{ej} ηS).postcompCLM Complex.ofRealCLM := by
      ext y; rw [SchwartzMap.postcompCLM_apply]
      exact lineDerivOp_postcompCLM_apply Complex.ofRealCLM ηS ej y
    have h2 : (∂_{ei} (∂_{ej} ηℂ) : 𝓢(Euc d, ℂ)) x =
        (((∂_{ei} (∂_{ej} ηS) : 𝓢(Euc d, ℝ)) x : ℝ) : ℂ) := by
      rw [h1, lineDerivOp_postcompCLM_apply]; rfl
    change (∂_{ei} (∂_{ej} ηS) : 𝓢(Euc d, ℝ)) x ^ 2 = ‖(∂_{ei} (∂_{ej} ηℂ) : 𝓢(Euc d, ℂ)) x‖ ^ 2
    rw [h2, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  change B ≤ _
  rw [hval_eq, hsem_eq, ← integral_const_mul]
  have hint1 : Integrable (fun ξ : Euc d ↦ ‖𝓕 fℂ ξ - 𝓕 ηℂ ξ‖ ^ 2) volume := by
    have h := (𝓕 (fℂ - ηℂ)).integrable_norm_pow_mul_norm_sq (μ := volume) 0
    refine h.congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
    change ‖ξ‖ ^ 0 * ‖(𝓕 (fℂ - ηℂ) : 𝓢(Euc d, ℂ)) ξ‖ ^ 2 = _
    rw [pow_zero, one_mul, schwartz_fourier_sub, sub_apply]
  have hint2 : Integrable (fun ξ : Euc d ↦
      t ^ 2 * ((2 * Real.pi * ‖ξ‖) ^ 4 * ‖𝓕 ηℂ ξ‖ ^ 2)) volume := by
    have h := (𝓕 ηℂ).integrable_norm_pow_mul_norm_sq (μ := volume) 4
    refine (h.const_mul (t ^ 2 * (2 * Real.pi) ^ 4)).congr
      (Filter.Eventually.of_forall fun ξ ↦ by dsimp only; ring)
  rw [← integral_add hint1 hint2]
  have hintB : Integrable (fun ξ : Euc d ↦ kSymbol t ξ * ‖𝓕 fℂ ξ‖ ^ 2) volume := by
    have hf0 := (𝓕 fℂ).integrable_norm_pow_mul_norm_sq (μ := volume) 0
    refine hf0.mono' ((continuous_kSymbol t).mul
      ((𝓕 fℂ).continuous.norm.pow 2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (kSymbol_nonneg t ξ) (sq_nonneg _)), pow_zero, one_mul]
    exact mul_le_of_le_one_left (sq_nonneg _) (kSymbol_le_one t ξ)
  refine integral_mono hintB (hint1.add hint2) fun ξ ↦ ?_
  dsimp only [kSymbol]
  set a := t ^ 2 * (2 * Real.pi * ‖ξ‖) ^ 4
  have ha : 0 ≤ a := by positivity
  set u := ‖𝓕 fℂ ξ - 𝓕 ηℂ ξ‖
  set v := ‖𝓕 ηℂ ξ‖
  have htri : ‖𝓕 fℂ ξ‖ ≤ u + v := by
    simpa [sub_add_cancel] using norm_add_le (𝓕 fℂ ξ - 𝓕 ηℂ ξ) (𝓕 ηℂ ξ)
  have hsq_tri : ‖𝓕 fℂ ξ‖ ^ 2 ≤ (u + v) ^ 2 := by nlinarith [norm_nonneg (𝓕 fℂ ξ)]
  have hquad : a * ‖𝓕 fℂ ξ‖ ^ 2 ≤ (1 + a) * (u ^ 2 + a * v ^ 2) := by
    have h1 : a * ‖𝓕 fℂ ξ‖ ^ 2 ≤ a * (u + v) ^ 2 := mul_le_mul_of_nonneg_left hsq_tri ha
    have h2 : (1 + a) * (u ^ 2 + a * v ^ 2) - a * (u + v) ^ 2 = (u - a * v) ^ 2 := by ring
    linarith [sq_nonneg (u - a * v)]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  linarith

private noncomputable def toComplexL2 (d : ℕ) :
    Lp ℝ 2 (volume.restrict ((⊤ : Opens (Euc d)) : Set (Euc d))) →L[ℝ]
      Lp ℂ 2 (volume : Measure (Euc d)) :=
  (Complex.ofRealCLM.compLpL 2 (volume : Measure (Euc d))).comp
    (Lp.LpToLpOfMeasureLeSMul (c := (1 : ℝ≥0∞)) (by simp)
      (by simp [Opens.coe_top, Measure.restrict_univ]))

private lemma toComplexL2_ae {d : ℕ}
    (w : Lp ℝ 2 (volume.restrict ((⊤ : Opens (Euc d)) : Set (Euc d)))) :
    (toComplexL2 d w : Euc d → ℂ) =ᵐ[volume] fun x ↦ ((w x : ℝ) : ℂ) := by
  have h1 := Lp.coeFn_LpToLpOfMeasureLeSMul (c := (1 : ℝ≥0∞)) (by simp)
    (by simp [Opens.coe_top, Measure.restrict_univ] :
      (volume : Measure (Euc d)) ≤
        (1 : ℝ≥0∞) • volume.restrict ((⊤ : Opens (Euc d)) : Set (Euc d))) w
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (p := 2) (μ := volume)
    (Lp.LpToLpOfMeasureLeSMul (c := (1 : ℝ≥0∞)) (by simp)
      (by simp [Opens.coe_top, Measure.restrict_univ]) w), h1] with x hx1 hx2
  rw [toComplexL2, ContinuousLinearMap.comp_apply, hx1, hx2]; rfl

private lemma memLp_sqrt_kSymbol {d : ℕ} (t : ℝ) :
    MemLp (fun ξ : Euc d ↦ ((Real.sqrt (kSymbol t ξ) : ℝ) : ℂ)) ∞ volume := by
  refine memLp_top_of_bound
    (Complex.continuous_ofReal.comp (continuous_kSymbol t).sqrt).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_one.mpr (kSymbol_le_one t ξ)

private lemma sobolevH2KFunctionalSq_top_eq_norm_fourierMultiplier_sq {d : ℕ} (t : ℝ)
    (w : Lp ℝ 2 (volume.restrict ((⊤ : Opens (Euc d)) : Set (Euc d)))) :
    sobolevH2KFunctionalSq ⊤ t w =
      ‖Lp.fourierMultiplierCLM ℂ (memLp_sqrt_kSymbol t).toLp (toComplexL2 d w)‖ ^ 2 := by
  let mLp : Lp ℂ ∞ (volume : Measure (Euc d)) := (memLp_sqrt_kSymbol (d := d) t).toLp
  have hclosed : IsClosed
      {u : Lp ℝ 2 (volume.restrict ((⊤ : Opens (Euc d)) : Set (Euc d))) |
        sobolevH2KFunctionalSq ⊤ t u =
          ‖Lp.fourierMultiplierCLM ℂ mLp (toComplexL2 d u)‖ ^ 2} := by
    refine isClosed_eq ?_ ?_
    · have hlip : LipschitzWith 1 (sobolevH2KFunctional (⊤ : Opens (Euc d)) t) :=
        LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ by
          rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
          exact abs_sobolevH2KFunctional_sub_le ⊤ t u₁ u₂
      have hsq : sobolevH2KFunctionalSq (⊤ : Opens (Euc d)) t =
          fun u ↦ sobolevH2KFunctional (⊤ : Opens (Euc d)) t u ^ 2 := by
        ext u; exact (sobolevH2KFunctional_sq ⊤ t u).symm
      rw [hsq]
      exact hlip.continuous.pow 2
    · have hcont_mul : Continuous (fun z : Lp ℂ 2 (volume : Measure (Euc d)) ↦
          Lp.fourierMultiplierCLM ℂ mLp z) :=
        (Lp.fourierMultiplierCLM ℂ mLp).continuous
      exact ((hcont_mul.comp (toComplexL2 d).continuous).norm).pow 2
  have hμ_le₁ : volume.restrict ((⊤ : Opens (Euc d)) : Set (Euc d)) ≤
      (1 : ℝ≥0∞) • (volume : Measure (Euc d)) := by
    simp [Opens.coe_top, Measure.restrict_univ]
  have hμ_le₂ : (volume : Measure (Euc d)) ≤
      (1 : ℝ≥0∞) • volume.restrict ((⊤ : Opens (Euc d)) : Set (Euc d)) := by
    simp [Opens.coe_top, Measure.restrict_univ]
  let iso : Lp ℝ 2 (volume : Measure (Euc d)) →L[ℝ]
      Lp ℝ 2 (volume.restrict ((⊤ : Opens (Euc d)) : Set (Euc d))) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hμ_le₁
  have hiso_surj : Function.Surjective iso := fun u ↦ by
    let u₀ : Lp ℝ 2 (volume : Measure (Euc d)) :=
      Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hμ_le₂ u
    refine ⟨u₀, Lp.ext ?_⟩
    have h1 : (iso u₀ : Euc d → ℝ) =ᵐ[volume.restrict ((⊤ : Opens (Euc d)) : Set (Euc d))]
        (u₀ : Euc d → ℝ) :=
      Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hμ_le₁ u₀
    have h2 : (u₀ : Euc d → ℝ) =ᵐ[volume] (u : Euc d → ℝ) :=
      Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hμ_le₂ u
    exact h1.trans (h2.filter_mono (ae_mono Measure.restrict_le_self))
  have hdense : DenseRange (iso ∘ SchwartzMap.toLpCLM ℝ (E := Euc d) ℝ 2 volume) :=
    hiso_surj.denseRange.comp
      (SchwartzMap.denseRange_toLpCLM (E := Euc d) (F := ℝ) ENNReal.ofNat_ne_top) iso.continuous
  refine hdense.induction_on w hclosed fun f ↦ ?_
  dsimp only [Function.comp_apply]
  set wf := iso (SchwartzMap.toLpCLM ℝ (E := Euc d) ℝ 2 volume f)
  have hwf_vol : (wf : Euc d → ℝ) =ᵐ[volume] f := by
    have h1 : (wf : Euc d → ℝ) =ᵐ[volume]
        (SchwartzMap.toLpCLM ℝ (E := Euc d) ℝ 2 volume f : Euc d → ℝ) :=
      (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hμ_le₁ _).filter_mono
        (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))
    have h2 : (SchwartzMap.toLpCLM ℝ (E := Euc d) ℝ 2 volume f : Euc d → ℝ) =ᵐ[volume] f := by
      simpa only [SchwartzMap.toLpCLM_apply] using f.coeFn_toLp 2 volume
    exact h1.trans h2
  have hwf_ae : (wf : Euc d → ℝ) =ᵐ[volume.restrict ((⊤ : Opens (Euc d)) : Set (Euc d))] f :=
    hwf_vol.filter_mono (ae_mono Measure.restrict_le_self)
  have hK_eq : sobolevH2KFunctionalSq ⊤ t wf =
      ∫ ξ : Euc d, kSymbol t ξ * ‖𝓕 (f.postcompCLM Complex.ofRealCLM) ξ‖ ^ 2 :=
    le_antisymm (sobolevH2KFunctionalSq_top_schwartz_le t f hwf_ae)
      (le_sobolevH2KFunctionalSq_top_schwartz t f hwf_ae)
  rw [hK_eq]
  let fℂ : 𝓢(Euc d, ℂ) := f.postcompCLM Complex.ofRealCLM
  have htoC : toComplexL2 d wf = fℂ.toLp 2 := by
    apply Lp.ext
    refine (toComplexL2_ae wf).trans ?_
    filter_upwards [hwf_vol, fℂ.coeFn_toLp 2 volume] with x hx1 hx2
    rw [hx1, hx2]; rfl
  change _ = ‖Lp.fourierMultiplierCLM ℂ mLp (toComplexL2 d wf)‖ ^ 2
  have hnf := Lp.norm_fourier_eq (Lp.fourierMultiplierCLM ℂ mLp (fℂ.toLp 2 volume))
  rw [htoC, ← hnf, Lp.fourier_fourierMultiplierCLM, SchwartzMap.toLp_fourier_eq,
    ← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_lpSMul (p := ∞) (q := 2) (r := 2) mLp ((𝓕 fℂ).toLp 2),
    (memLp_sqrt_kSymbol (d := d) t).coeFn_toLp, (𝓕 fℂ).coeFn_toLp 2 volume]
    with ξ hsm hm hfour
  rw [hsm, Pi.smul_apply', hm, hfour, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (kSymbol_nonneg t ξ)]

/-- Exact Plancherel Fourier integral representation of `sobolevH2KFunctionalSq ⊤ t w` for
`w ∈ L^1(ℝ^d) ∩ L^2(ℝ^d)`. -/
theorem sobolevH2KFunctionalSq_top_eq_fourier_integral {d : ℕ} (t : ℝ)
    (w : Lp ℝ 2 (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set _)))
    (hw₁ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (w x : ℂ)) volume) :
    sobolevH2KFunctionalSq ⊤ t w =
      ∫ ξ : EuclideanSpace ℝ (Fin d),
        (t ^ 2 * (2 * Real.pi * ‖ξ‖) ^ 4 / (1 + t ^ 2 * (2 * Real.pi * ‖ξ‖) ^ 4)) *
          ‖𝓕 (fun x : EuclideanSpace ℝ (Fin d) ↦ (w x : ℂ)) ξ‖ ^ 2 := by
  rw [sobolevH2KFunctionalSq_top_eq_norm_fourierMultiplier_sq]
  let mLp : Lp ℂ ∞ (volume : Measure (Euc d)) := (memLp_sqrt_kSymbol (d := d) t).toLp
  change ‖Lp.fourierMultiplierCLM ℂ mLp (toComplexL2 d w)‖ ^ 2 = _
  have hnf := Lp.norm_fourier_eq (Lp.fourierMultiplierCLM ℂ mLp (toComplexL2 d w))
  rw [← hnf, Lp.fourier_fourierMultiplierCLM, ← Lp.integral_norm_sq_eq_norm_sq]
  have hw₂ : MemLp (fun x : Euc d ↦ (w x : ℂ)) 2 volume :=
    (Lp.memLp (toComplexL2 d w)).ae_eq (toComplexL2_ae w)
  have htoC : toComplexL2 d w = hw₂.toLp (fun x : Euc d ↦ (w x : ℂ)) :=
    Lp.ext ((toComplexL2_ae w).trans hw₂.coeFn_toLp.symm)
  have hF : (𝓕 (toComplexL2 d w) : Lp ℂ 2 volume) =ᵐ[volume]
      𝓕 (fun x : Euc d ↦ (w x : ℂ)) := by
    rw [htoC]; exact hw₁.coeFn_fourier_toLp hw₂
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_lpSMul (p := ∞) (q := 2) (r := 2) mLp (𝓕 (toComplexL2 d w)),
    (memLp_sqrt_kSymbol (d := d) t).coeFn_toLp, hF] with ξ hsm hm hfour
  rw [hsm, Pi.smul_apply', hm, hfour, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (kSymbol_nonneg t ξ)]
  rfl

private lemma norm_gradient_testFunction_eq_fourier {d : ℕ}
    (φ : 𝓓((⊤ : Opens (Euc d)), ℝ)) :
    ‖TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)‖ ^ 2 =
      ∫ ξ : Euc d,
        (2 * Real.pi * ‖ξ‖) ^ 2 *
          ‖𝓕 ((φ.hasCompactSupport.toSchwartzMap φ.contDiff).postcompCLM
            Complex.ofRealCLM) ξ‖ ^ 2 := by
  rw [TauCeti.W1p.norm_gradient_ofTestFunctionₗ_top_sq]
  let φS : 𝓢(Euc d, ℝ) := φ.hasCompactSupport.toSchwartzMap φ.contDiff
  let φℂ : 𝓢(Euc d, ℂ) := φS.postcompCLM Complex.ofRealCLM
  let hb := EuclideanSpace.basisFun (Fin d) ℝ
  have hpt (x : Euc d) :
      ‖fderiv ℝ (φ : Euc d → ℝ) x‖ ^ 2 =
        ∑ i : Fin d, ((∂_{hb i} φS : 𝓢(Euc d, ℝ)) x) ^ 2 := by
    rw [← TauCeti.norm_gradient_eq_norm_fderiv,
      ← hb.sum_sq_inner_right (_root_.gradient (φ : Euc d → ℝ) x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm, inner_gradient_left, SchwartzMap.lineDerivOp_apply_eq_fderiv]; rfl
  have hint_i (i : Fin d) : Integrable (fun x : Euc d ↦ ((∂_{hb i} φS : 𝓢(Euc d, ℝ)) x) ^ 2)
      volume := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (∂_{hb i} φS : 𝓢(Euc d, ℝ)).integrable_norm_pow_mul_norm_sq (μ := volume) 0
  have h1 : ∫ x : Euc d, ‖fderiv ℝ (φ : Euc d → ℝ) x‖ ^ 2 =
      ∑ i : Fin d, ∫ x : Euc d, ((∂_{hb i} φS : 𝓢(Euc d, ℝ)) x) ^ 2 := by
    simp_rw [hpt]
    exact integral_finsetSum _ fun i _ ↦ hint_i i
  have h2 (i : Fin d) : ∫ x : Euc d, ((∂_{hb i} φS : 𝓢(Euc d, ℝ)) x) ^ 2 =
      ∫ ξ : Euc d, (2 * Real.pi) ^ 2 * ⟪ξ, hb i⟫_ℝ ^ 2 * ‖𝓕 φℂ ξ‖ ^ 2 := by
    have hcomp : ∫ x : Euc d, ((∂_{hb i} φS : 𝓢(Euc d, ℝ)) x) ^ 2 =
        ∫ x : Euc d, ‖(∂_{hb i} φℂ : 𝓢(Euc d, ℂ)) x‖ ^ 2 := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      have happ : (∂_{hb i} φℂ : 𝓢(Euc d, ℂ)) x = (((∂_{hb i} φS : 𝓢(Euc d, ℝ)) x : ℝ) : ℂ) := by
        rw [lineDerivOp_postcompCLM_apply]; rfl
      rw [happ, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hcomp, ← SchwartzMap.integral_norm_sq_fourier (∂_{hb i} φℂ)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [SchwartzMap.fourier_lineDerivOp_apply, norm_smul, norm_mul, norm_mul,
      ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (mul_pos two_pos Real.pi_pos), mul_pow, mul_pow, sq_abs]
  have hint_f (i : Fin d) : Integrable (fun ξ : Euc d ↦
      (2 * Real.pi) ^ 2 * ⟪ξ, hb i⟫_ℝ ^ 2 * ‖𝓕 φℂ ξ‖ ^ 2) volume := by
    have hbase2 := (𝓕 φℂ).integrable_norm_pow_mul_norm_sq (μ := volume) 2
    have hcont : Continuous (fun ξ : Euc d ↦
        (2 * Real.pi) ^ 2 * ⟪ξ, hb i⟫_ℝ ^ 2 * ‖𝓕 φℂ ξ‖ ^ 2) :=
      (continuous_const.mul ((((innerSL ℝ).flip (hb i)).continuous).pow 2)).mul
        ((𝓕 φℂ).continuous.norm.pow 2)
    refine (hbase2.const_mul ((2 * Real.pi) ^ 2)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hci : ⟪ξ, hb i⟫_ℝ ^ 2 ≤ ‖ξ‖ ^ 2 := by
      have h := abs_real_inner_le_norm ξ (hb i)
      rw [hb.orthonormal.1 i, mul_one] at h
      nlinarith [abs_nonneg ⟪ξ, hb i⟫_ℝ, sq_abs ⟪ξ, hb i⟫_ℝ]
    calc (2 * Real.pi) ^ 2 * ⟪ξ, hb i⟫_ℝ ^ 2 * ‖𝓕 φℂ ξ‖ ^ 2
        ≤ (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 φℂ ξ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hci (sq_nonneg _)) (sq_nonneg _)
      _ = (2 * Real.pi) ^ 2 * (‖ξ‖ ^ 2 * ‖𝓕 φℂ ξ‖ ^ 2) := by ring
  rw [h1]
  simp_rw [h2]
  rw [← integral_finsetSum _ fun i _ ↦ hint_f i]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  have hsum : (∑ i : Fin d, (2 * Real.pi) ^ 2 * ⟪ξ, hb i⟫_ℝ ^ 2 * ‖𝓕 φℂ ξ‖ ^ 2) =
      (2 * Real.pi) ^ 2 * (∑ i : Fin d, ⟪hb i, ξ⟫_ℝ ^ 2) * ‖𝓕 φℂ ξ‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm]
  rw [hsum, hb.sum_sq_inner_right ξ]
  ring

private lemma dyadic_sum_range_ofTestFunction_le {d : ℕ}
    (φ : 𝓓((⊤ : Opens (Euc d)), ℝ)) (N : ℕ) :
    ∑ j ∈ Finset.range N,
      (2 : ℝ) ^ (2 * j) *
        sobolevH2KFunctionalSq ⊤ ((2 : ℝ) ^ (-(2 * j : ℤ)))
          (TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)) ≤
      (8 / 3 : ℝ) * ‖TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)‖ ^ 2 := by
  let φS : 𝓢(Euc d, ℝ) := φ.hasCompactSupport.toSchwartzMap φ.contDiff
  let φℂ : 𝓢(Euc d, ℂ) := φS.postcompCLM Complex.ofRealCLM
  have hφ_ae : (TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ) : Euc d → ℝ) =ᵐ[
      volume.restrict ((⊤ : Opens (Euc d)) : Set (Euc d))] φS :=
    TauCeti.W1p.value_ofTestFunctionₗ_ae φ
  have hK (j : ℕ) :
      sobolevH2KFunctionalSq ⊤ ((2 : ℝ) ^ (-(2 * j : ℤ)))
        (TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)) =
        ∫ ξ : Euc d, kSymbol ((2 : ℝ) ^ (-(2 * j : ℤ))) ξ * ‖𝓕 φℂ ξ‖ ^ 2 :=
    le_antisymm (sobolevH2KFunctionalSq_top_schwartz_le _ φS hφ_ae)
      (le_sobolevH2KFunctionalSq_top_schwartz _ φS hφ_ae)
  have hint_k (j : ℕ) : Integrable (fun ξ : Euc d ↦
      (2 : ℝ) ^ (2 * j) * (kSymbol ((2 : ℝ) ^ (-(2 * j : ℤ))) ξ * ‖𝓕 φℂ ξ‖ ^ 2)) volume := by
    have hf0 := (𝓕 φℂ).integrable_norm_pow_mul_norm_sq (μ := volume) 0
    refine (hf0.const_mul ((2 : ℝ) ^ (2 * j))).mono'
      (continuous_const.mul ((continuous_kSymbol _).mul
        ((𝓕 φℂ).continuous.norm.pow 2))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
      (mul_nonneg (kSymbol_nonneg _ _) (sq_nonneg _))), pow_zero, one_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (sq_nonneg _) (kSymbol_le_one _ _)) (by positivity)
  have hint_grad : Integrable (fun ξ : Euc d ↦
      (8 / 3 : ℝ) * ((2 * Real.pi * ‖ξ‖) ^ 2 * ‖𝓕 φℂ ξ‖ ^ 2)) volume := by
    have hf2 := (𝓕 φℂ).integrable_norm_pow_mul_norm_sq (μ := volume) 2
    refine (hf2.const_mul ((8 / 3 : ℝ) * (2 * Real.pi) ^ 2)).congr
      (Filter.Eventually.of_forall fun ξ ↦ by dsimp only; ring)
  simp_rw [hK, ← integral_const_mul]
  rw [← integral_finsetSum _ fun j _ ↦ hint_k j, norm_gradient_testFunction_eq_fourier,
    ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun j _ ↦ hint_k j) hint_grad fun ξ ↦ ?_
  have hpt :
      ∑ j ∈ Finset.range N, (2 : ℝ) ^ (2 * j) * (kSymbol ((2 : ℝ) ^ (-(2 * j : ℤ))) ξ *
        ‖𝓕 φℂ ξ‖ ^ 2) =
      (∑ j ∈ Finset.range N, (2 : ℝ) ^ (2 * j) *
        ((2 : ℝ) ^ (-(4 * j : ℤ)) * (2 * Real.pi * ‖ξ‖) ^ 4 /
          (1 + (2 : ℝ) ^ (-(4 * j : ℤ)) * (2 * Real.pi * ‖ξ‖) ^ 4))) * ‖𝓕 φℂ ξ‖ ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [kSymbol]
    have hsq : ((2 : ℝ) ^ (-(2 * j : ℤ))) ^ 2 = (2 : ℝ) ^ (-(4 * j : ℤ)) := by
      rw [← zpow_natCast, ← zpow_mul]; congr 1; omega
    rw [hsq]; ring
  rw [hpt]
  have hρ : 0 ≤ 2 * Real.pi * ‖ξ‖ := by positivity
  have hsym := dyadic_symbol_sum_range_le hρ N
  have hmul := mul_le_mul_of_nonneg_right hsym (sq_nonneg ‖𝓕 φℂ ξ‖)
  exact hmul.trans_eq (by ring)

private lemma dyadic_sum_range_top_le {d : ℕ}
    (w : TauCeti.W1p volume (⊤ : Opens (Euc d)) 2) (N : ℕ) :
    ∑ j ∈ Finset.range N,
      (2 : ℝ) ^ (2 * j) *
        sobolevH2KFunctionalSq ⊤ ((2 : ℝ) ^ (-(2 * j : ℤ))) (TauCeti.W1p.value w) ≤
      (8 / 3 : ℝ) * ‖TauCeti.W1p.gradient w‖ ^ 2 := by
  have hclosed : IsClosed {u : TauCeti.W1p volume (⊤ : Opens (Euc d)) 2 |
      ∑ j ∈ Finset.range N,
        (2 : ℝ) ^ (2 * j) *
          sobolevH2KFunctionalSq ⊤ ((2 : ℝ) ^ (-(2 * j : ℤ))) (TauCeti.W1p.value u) ≤
        (8 / 3 : ℝ) * ‖TauCeti.W1p.gradient u‖ ^ 2} := by
    refine isClosed_le ?_ ?_
    · refine continuous_finsetSum _ fun j _ ↦ continuous_const.mul ?_
      have hlip : LipschitzWith 1 (sobolevH2KFunctional (⊤ : Opens (Euc d))
          ((2 : ℝ) ^ (-(2 * j : ℤ)))) :=
        LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ by
          rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
          exact abs_sobolevH2KFunctional_sub_le ⊤ _ u₁ u₂
      have hsq : sobolevH2KFunctionalSq (⊤ : Opens (Euc d)) ((2 : ℝ) ^ (-(2 * j : ℤ))) =
          fun u ↦ sobolevH2KFunctional (⊤ : Opens (Euc d)) ((2 : ℝ) ^ (-(2 * j : ℤ))) u ^ 2 := by
        ext u; exact (sobolevH2KFunctional_sq ⊤ _ u).symm
      rw [hsq]
      simp_rw [← TauCeti.W1p.valueL_apply]
      exact (hlip.continuous.pow 2).comp
        (TauCeti.W1p.valueL (mu := volume) (Omega := ⊤) (p := 2)).continuous
    · simp_rw [← TauCeti.W1p.gradientL_apply]
      exact continuous_const.mul
        ((TauCeti.W1p.gradientL (mu := volume) (Omega := ⊤) (p := 2)).continuous.norm.pow 2)
  have hdense := TauCeti.W1p.denseRange_ofTestFunctionₗ_top (E := Euc d) (mu := volume)
    (p := 2) ENNReal.ofNat_ne_top
  exact hdense.induction_on w hclosed fun φ ↦ dyadic_sum_range_ofTestFunction_le φ N

/-- Summability of the dyadic multiscale `(L^2, H^2)` Peetre `K`-functional series for every
`w ∈ W^{1,2}(ℝ^d)`. -/
theorem summable_dyadic_sobolevH2KFunctionalSq_top {d : ℕ}
    (w : TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2) :
    Summable fun j : ℕ ↦
      (2 : ℝ) ^ (2 * j) *
        sobolevH2KFunctionalSq ⊤ ((2 : ℝ) ^ (-(2 * j : ℤ))) (TauCeti.W1p.value w) :=
  summable_of_sum_range_le
    (fun j ↦ mul_nonneg (by positivity) (sobolevH2KFunctionalSq_nonneg ⊤ _ _))
    (dyadic_sum_range_top_le w)

/-- Whole-space dyadic multiscale `(L^2, H^2)` Peetre `K`-functional estimate:
`∑' j, 2^(2j) K(2^{-2j}, w; ℝ^d)^2 ≤ (8 / 3) ‖∇w‖_{L^2(ℝ^d)}^2`. -/
theorem sobolevH2KFunctionalSq_dyadic_tsum_le {d : ℕ}
    (w : TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2) :
    ∑' j : ℕ,
      (2 : ℝ) ^ (2 * j) *
        sobolevH2KFunctionalSq ⊤ ((2 : ℝ) ^ (-(2 * j : ℤ))) (TauCeti.W1p.value w) ≤
      (8 / 3 : ℝ) * ‖TauCeti.W1p.gradient w‖ ^ 2 :=
  Real.tsum_le_of_sum_range_le
    (fun j ↦ mul_nonneg (by positivity) (sobolevH2KFunctionalSq_nonneg ⊤ _ _))
    (dyadic_sum_range_top_le w)

end WholeSpaceFourierAndDyadic

section LipschitzDomainAndPositivity

private def euclideanSplitFirstLIE {d : ℕ} (hd : 1 ≤ d) :
    Euc d ≃ₗᵢ[ℝ] WithLp 2 (ℝ × Euc (d - 1)) where
  toFun x := WithLp.toLp 2
    (x ⟨0, hd⟩, WithLp.toLp 2 (fun i : Fin (d - 1) ↦ x ⟨i.1 + 1, by omega⟩))
  map_add' x y := by
    refine WithLp.ofLp_injective 2 (Prod.ext rfl ?_); ext i; simp
  map_smul' c x := by
    refine WithLp.ofLp_injective 2 (Prod.ext rfl ?_); ext i; simp
  invFun p := WithLp.toLp 2 (fun k : Fin d ↦
    if hk : k.1 = 0 then (WithLp.ofLp p).1 else (WithLp.ofLp p).2 ⟨k.1 - 1, by omega⟩)
  left_inv x := by
    ext k; dsimp only; split_ifs with hk
    · exact congrArg x (Fin.ext hk.symm)
    · exact congrArg x (Fin.ext (by dsimp; omega))
  right_inv p := by
    refine WithLp.ofLp_injective 2 (Prod.ext (by simp) ?_); ext i
    simp only [Nat.add_one_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
  norm_map' x := by
    rw [← sq_eq_sq₀ (by positivity) (by positivity), WithLp.prod_norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    let e : Fin (d - 1 + 1) ≃ Fin d := finCongr (by omega)
    rw [← e.sum_comp (fun k ↦ ‖x k‖ ^ 2), Fin.sum_univ_succ]
    rfl

/-- Dyadic multiscale `(L^2, H^2)` Peetre `K`-functional estimate on any nonempty bounded
connected Lipschitz domain `Ω ⊆ ℝ^d` (`d ≥ 1`). -/
theorem sobolevH2KFunctionalSq_dyadic_tsum_lipschitz_le {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (d - 1)))) :
    ∃ C > 0, ∀ w : TauCeti.W1p volume Ω 2,
      Summable (fun j : ℕ ↦
        (2 : ℝ) ^ (2 * j) *
          sobolevH2KFunctionalSq Ω ((2 : ℝ) ^ (-(2 * j : ℤ))) (TauCeti.W1p.value w)) ∧
      ∑' j : ℕ,
        (2 : ℝ) ^ (2 * j) *
          sobolevH2KFunctionalSq Ω ((2 : ℝ) ^ (-(2 * j : ℤ))) (TauCeti.W1p.value w) ≤
        C * ‖TauCeti.W1p.gradient w‖ ^ 2 := by
  let g : Euc d ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × Euc (d - 1)) :=
    (euclideanSplitFirstLIE (NeZero.pos d)).toAffineIsometryEquiv
  let Ω' : Opens (WithLp 2 (ℝ × Euc (d - 1))) :=
    ⟨g '' (Ω : Set (Euc d)), g.toHomeomorph.isOpen_image.mpr Ω.isOpen⟩
  have hb' : Bornology.IsBounded (Ω' : Set (WithLp 2 (ℝ × Euc (d - 1)))) :=
    g.isometry.lipschitzWith.isBounded_image hb
  have hconn' : IsPreconnected (Ω' : Set (WithLp 2 (ℝ × Euc (d - 1)))) :=
    hconn.image g g.continuous.continuousOn
  have hne' : (Ω' : Set (WithLp 2 (ℝ × Euc (d - 1)))).Nonempty := hne.image g
  have hLip' : (Ω' : Set (WithLp 2 (ℝ × Euc (d - 1)))).IsLipschitzDomain (Euc (d - 1)) :=
    hΩ.image g
  have hcomp' : IsCompact (frontier (Ω' : Set (WithLp 2 (ℝ × Euc (d - 1))))) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hb'.closure.subset frontier_subset_closure)
  obtain ⟨L, hLipWith⟩ := hLip'.exists_isLipschitzDomainWith hcomp'
  have hvol' : (volume (Ω' : Set (WithLp 2 (ℝ × Euc (d - 1))))) ≠ 0 :=
    (Ω'.isOpen.measure_pos volume hne').ne'
  obtain ⟨C_PW, hC_PW0, hPW⟩ :=
    TauCeti.W1p.exists_eLpNorm_value_sub_setAverage_le_of_isLipschitzDomainWith (p := 2)
      hLipWith hb' hconn' subset_rfl hvol'
  obtain ⟨E_ext, hE_ext⟩ :=
    TauCeti.W1p.exists_extensionL_of_isLipschitzDomainWith (p := 2) hLipWith hb'
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Euc d))) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Ω' : Set (WithLp 2 (ℝ × Euc (d - 1))))) :=
    isFiniteMeasure_restrict.mpr hb'.measure_lt_top.ne
  let C_op := ‖E_ext‖
  let C₀ := (8 / 3 : ℝ) * (C_op ^ 2 * (C_PW ^ 2 + 1))
  refine ⟨max C₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun w ↦ ?_⟩
  have hPreΩ : (Ω : Set (Euc d)) = g ⁻¹' (Ω' : Set (WithLp 2 (ℝ × Euc (d - 1)))) := by
    ext x; change x ∈ (Ω : Set (Euc d)) ↔ g x ∈ g '' (Ω : Set (Euc d))
    exact g.injective.mem_set_image.symm
  have hPreΩ' : (Ω' : Set (WithLp 2 (ℝ × Euc (d - 1)))) = g.symm ⁻¹' (Ω : Set (Euc d)) := by
    ext y; change y ∈ g '' (Ω : Set (Euc d)) ↔ g.symm y ∈ (Ω : Set (Euc d))
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy, g.symm_apply_apply]; exact hx,
      fun hy ↦ ⟨g.symm y, hy, g.apply_symm_apply y⟩⟩
  have hPreTop : ((⊤ : Opens (Euc d)) : Set (Euc d)) =
      g ⁻¹' ((⊤ : Opens (WithLp 2 (ℝ × Euc (d - 1)))) : Set _) := by
    ext x; simp
  let c : ℝ := ⨍ x in (Ω : Set (Euc d)), TauCeti.W1p.value w x
  let w₀ : TauCeti.W1p volume Ω 2 := w - TauCeti.W1p.const c
  let u₀' : TauCeti.W1p volume Ω' 2 := TauCeti.W1p.compAffineIsometryEquivL g.symm hPreΩ' w₀
  let uExt' : TauCeti.W1p volume (⊤ : Opens (WithLp 2 (ℝ × Euc (d - 1)))) 2 := E_ext u₀'
  let wExt : TauCeti.W1p volume (⊤ : Opens (Euc d)) 2 :=
    TauCeti.W1p.compAffineIsometryEquivL g hPreTop uExt'
  have hw₀_val : TauCeti.W1p.value w₀ =
      TauCeti.W1p.value w - Lp.const 2 (volume.restrict (Ω : Set (Euc d))) c := by
    rw [← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply,
      TauCeti.W1p.valueL_apply, TauCeti.W1p.value_const]
  have hgrad_w₀ : TauCeti.W1p.gradient w₀ = TauCeti.W1p.gradient w := by
    rw [TauCeti.W1p.gradient_sub, TauCeti.W1p.gradient_const, sub_zero]
  have hgrad_u₀' : ‖TauCeti.W1p.gradient u₀'‖ ≤ ‖TauCeti.W1p.gradient w‖ := by
    have hsq : ‖TauCeti.W1p.gradient u₀'‖ ^ 2 ≤ ‖TauCeti.W1p.gradient w‖ ^ 2 := by
      rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
        ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, ← hgrad_w₀]
      have hae' : (fun y ↦ ‖TauCeti.W1p.gradient u₀' y‖ ^ 2) =ᵐ[volume.restrict Ω']
          fun y ↦ ‖TauCeti.W1p.gradient w₀ (g.symm y)‖ ^ 2 := by
        filter_upwards [TauCeti.W1p.gradient_compAffineIsometryEquivL_ae g.symm hPreΩ' w₀]
          with y hy
        rw [hy, LinearIsometryEquiv.norm_map]
      rw [integral_congr_ae hae']
      have hmp : MeasurePreserving g.symm volume volume := g.symm.measurePreserving
      have hset : ∫ y in (Ω' : Set _), ‖TauCeti.W1p.gradient w₀ (g.symm y)‖ ^ 2 =
          ∫ x in (Ω : Set _), ‖TauCeti.W1p.gradient w₀ x‖ ^ 2 := by
        rw [hPreΩ']
        exact hmp.setIntegral_preimage_emb g.symm.toHomeomorph.measurableEmbedding
          (fun x : Euc d ↦ ‖TauCeti.W1p.gradient w₀ x‖ ^ 2) (Ω : Set (Euc d))
      exact hset.le
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq
  have hc_eq : (⨍ y in (Ω' : Set (WithLp 2 (ℝ × Euc (d - 1)))), TauCeti.W1p.value u₀' y) =
      0 := by
    have hae' : (fun y ↦ TauCeti.W1p.value u₀' y) =ᵐ[volume.restrict Ω']
        fun y ↦ TauCeti.W1p.value w₀ (g.symm y) :=
      TauCeti.W1p.value_compAffineIsometryEquivL_ae g.symm hPreΩ' w₀
    have hmp : MeasurePreserving g.symm volume volume := g.symm.measurePreserving
    have hint_eq : (∫ y in (Ω' : Set _), TauCeti.W1p.value u₀' y) =
        ∫ x in (Ω : Set _), TauCeti.W1p.value w₀ x := by
      rw [integral_congr_ae hae', hPreΩ']
      exact hmp.setIntegral_preimage_emb g.symm.toHomeomorph.measurableEmbedding
        (fun x : Euc d ↦ TauCeti.W1p.value w₀ x) (Ω : Set (Euc d))
    have hmeas_eq : volume (Ω' : Set (WithLp 2 (ℝ × Euc (d - 1)))) = volume (Ω : Set (Euc d)) := by
      rw [hPreΩ']
      exact hmp.measure_preimage (s := (Ω : Set (Euc d)))
        Ω.isOpen.measurableSet.nullMeasurableSet
    have havg_w₀ : (⨍ x in (Ω : Set _), TauCeti.W1p.value w₀ x) = 0 := by
      have hae_w₀ : (fun x ↦ TauCeti.W1p.value w₀ x) =ᵐ[volume.restrict Ω]
          fun x ↦ TauCeti.W1p.value w x - c := by
        have hsub := Lp.coeFn_sub (TauCeti.W1p.value w)
          (Lp.const 2 (volume.restrict (Ω : Set (Euc d))) c)
        filter_upwards [hsub, Lp.coeFn_const 2 (volume.restrict (Ω : Set (Euc d))) c]
          with x hx1 hx2
        rw [hw₀_val, hx1, Pi.sub_apply, hx2]; rfl
      rw [setAverage_eq, integral_congr_ae hae_w₀]
      have hint_w : Integrable (TauCeti.W1p.value w : Euc d → ℝ) (volume.restrict Ω) :=
        (Lp.memLp (TauCeti.W1p.value w)).integrable one_le_two
      have hint_c : Integrable (fun _ : Euc d ↦ c) (volume.restrict Ω) := integrable_const c
      rw [integral_sub hint_w hint_c, integral_const, smul_eq_mul, smul_eq_mul]
      have hc_def : c = (volume.real (Ω : Set (Euc d)))⁻¹ *
          ∫ x in (Ω : Set (Euc d)), TauCeti.W1p.value w x := by
        dsimp only [c]; rw [setAverage_eq, smul_eq_mul]
      have hvr : volume.real (Ω : Set (Euc d)) ≠ 0 := by
        rw [measureReal_def]
        exact ENNReal.toReal_ne_zero.mpr ⟨(Ω.isOpen.measure_pos volume hne).ne',
          hb.measure_lt_top.ne⟩
      have huniv : (volume.restrict (Ω : Set (Euc d))).real Set.univ =
          volume.real (Ω : Set (Euc d)) := by simp [Measure.real]
      rw [huniv, hc_def, mul_inv_cancel_left₀ hvr, sub_self, mul_zero]
    have hvr_eq : volume.real (Ω' : Set (WithLp 2 (ℝ × Euc (d - 1)))) =
        volume.real (Ω : Set (Euc d)) := congrArg ENNReal.toReal hmeas_eq
    rw [setAverage_eq, hvr_eq, hint_eq, ← setAverage_eq, havg_w₀]
  have hval_u₀' : ‖TauCeti.W1p.value u₀'‖ ≤ C_PW * ‖TauCeti.W1p.gradient w‖ := by
    have hpw := hPW u₀'
    simp_rw [hc_eq, sub_zero] at hpw
    have hnorm : ‖TauCeti.W1p.value u₀'‖ ≤ C_PW * ‖TauCeti.W1p.gradient u₀'‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        eNorm_lt_top.ne) hpw
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_PW0, toReal_eNorm,
        ← Lp.norm_def] at hreal
    exact hnorm.trans (mul_le_mul_of_nonneg_left hgrad_u₀' hC_PW0)
  have hu₀'_sq : ‖u₀'‖ ^ 2 ≤ (C_PW ^ 2 + 1) * ‖TauCeti.W1p.gradient w‖ ^ 2 := by
    rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
    have h1 : ‖TauCeti.W1p.value u₀'‖ ^ 2 ≤ (C_PW * ‖TauCeti.W1p.gradient w‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hval_u₀' 2
    have h2 : ‖TauCeti.W1p.gradient u₀'‖ ^ 2 ≤ ‖TauCeti.W1p.gradient w‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hgrad_u₀' 2
    calc ‖TauCeti.W1p.value u₀'‖ ^ 2 + ‖TauCeti.W1p.gradient u₀'‖ ^ 2
        ≤ (C_PW * ‖TauCeti.W1p.gradient w‖) ^ 2 + ‖TauCeti.W1p.gradient w‖ ^ 2 := add_le_add h1 h2
      _ = (C_PW ^ 2 + 1) * ‖TauCeti.W1p.gradient w‖ ^ 2 := by ring
  have hgrad_wExt : ‖TauCeti.W1p.gradient wExt‖ ^ 2 ≤
      C_op ^ 2 * (C_PW ^ 2 + 1) * ‖TauCeti.W1p.gradient w‖ ^ 2 := by
    have h1 : ‖TauCeti.W1p.gradient wExt‖ ≤ ‖wExt‖ := TauCeti.W1p.norm_gradient_le wExt
    have h2 : ‖wExt‖ ≤ ‖uExt'‖ :=
      TauCeti.W1p.norm_compAffineIsometryEquivL_le g hPreTop uExt'
    have h3 : ‖uExt'‖ ≤ C_op * ‖u₀'‖ := E_ext.le_opNorm u₀'
    have h4 : ‖TauCeti.W1p.gradient wExt‖ ^ 2 ≤ (C_op * ‖u₀'‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (h1.trans (h2.trans h3)) 2
    calc
      ‖TauCeti.W1p.gradient wExt‖ ^ 2 ≤ C_op ^ 2 * ‖u₀'‖ ^ 2 := h4.trans_eq (mul_pow _ _ _)
      _ ≤ C_op ^ 2 * ((C_PW ^ 2 + 1) * ‖TauCeti.W1p.gradient w‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hu₀'_sq (sq_nonneg C_op)
      _ = C_op ^ 2 * (C_PW ^ 2 + 1) * ‖TauCeti.W1p.gradient w‖ ^ 2 := by ring
  have hw_eq_wExt : (TauCeti.W1p.value w₀ : Euc d → ℝ) =ᵐ[volume.restrict Ω]
      TauCeti.W1p.value wExt := by
    have hres : TauCeti.W1p.restrictL (le_top : Ω' ≤ ⊤) uExt' = u₀' := by
      simpa [uExt'] using DFunLike.congr_fun hE_ext.1 u₀'
    have hres_ae : (TauCeti.W1p.value uExt' : WithLp 2 (ℝ × Euc (d - 1)) → ℝ) =ᵐ[
        volume.restrict Ω'] TauCeti.W1p.value u₀' := by
      filter_upwards [TauCeti.W1p.value_restrictL_ae (le_top : Ω' ≤ ⊤) uExt'] with y hy
      rw [← hy, hres]
    have hback : TauCeti.W1p.compAffineIsometryEquivL g hPreΩ u₀' = w₀ :=
      TauCeti.W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL g.symm hPreΩ' hPreΩ w₀
    have hae1 : (TauCeti.W1p.value wExt : Euc d → ℝ) =ᵐ[volume.restrict Ω]
        fun x ↦ TauCeti.W1p.value uExt' (g x) :=
      (TauCeti.W1p.value_compAffineIsometryEquivL_ae
          g hPreTop uExt').filter_mono
        (ae_mono (Measure.restrict_mono_set volume (subset_univ _)))
    have hae2 : (fun x ↦ TauCeti.W1p.value uExt' (g x)) =ᵐ[volume.restrict Ω]
        fun x ↦ TauCeti.W1p.value u₀' (g x) := by
      have hmp : MeasurePreserving g volume volume := g.measurePreserving
      have hmp_res : MeasurePreserving g
          (volume.restrict (Ω : Set (Euc d))) (volume.restrict (Ω' : Set _)) := by
        refine ⟨g.continuous.measurable, ?_⟩
        ext s hs
        rw [Measure.map_apply g.continuous.measurable hs,
          Measure.restrict_apply hs, Measure.restrict_apply
          (hs.preimage g.continuous.measurable),
          ← hmp.measure_preimage (hs.inter Ω'.isOpen.measurableSet).nullMeasurableSet,
          Set.preimage_inter, hPreΩ]
      exact hmp_res.quasiMeasurePreserving.ae_eq_comp hres_ae
    have hae3 : (fun x ↦ TauCeti.W1p.value u₀' (g x)) =ᵐ[volume.restrict Ω]
        TauCeti.W1p.value w₀ := by
      have h := (TauCeti.W1p.value_compAffineIsometryEquivL_ae
        g hPreΩ u₀').symm
      rwa [hback] at h
    exact (hae1.trans (hae2.trans hae3)).symm
  have hK_le (j : ℕ) :
      sobolevH2KFunctionalSq Ω ((2 : ℝ) ^ (-(2 * j : ℤ))) (TauCeti.W1p.value w) ≤
        sobolevH2KFunctionalSq ⊤ ((2 : ℝ) ^ (-(2 * j : ℤ))) (TauCeti.W1p.value wExt) := by
    rw [← sobolevH2KFunctionalSq_sub_const Ω _ (TauCeti.W1p.value w) c, ← hw₀_val]
    exact sobolevH2KFunctionalSq_restrict_le le_top _ hw_eq_wExt
  have hsum_top := summable_dyadic_sobolevH2KFunctionalSq_top wExt
  have hterm_le (j : ℕ) :
      (2 : ℝ) ^ (2 * j) *
          sobolevH2KFunctionalSq Ω ((2 : ℝ) ^ (-(2 * j : ℤ))) (TauCeti.W1p.value w) ≤
        (2 : ℝ) ^ (2 * j) *
          sobolevH2KFunctionalSq ⊤ ((2 : ℝ) ^ (-(2 * j : ℤ))) (TauCeti.W1p.value wExt) :=
    mul_le_mul_of_nonneg_left (hK_le j) (by positivity)
  have hsum_Ω : Summable (fun j : ℕ ↦
      (2 : ℝ) ^ (2 * j) *
        sobolevH2KFunctionalSq Ω ((2 : ℝ) ^ (-(2 * j : ℤ))) (TauCeti.W1p.value w)) :=
    Summable.of_nonneg_of_le
      (fun j ↦ mul_nonneg (by positivity) (sobolevH2KFunctionalSq_nonneg Ω _ _))
      hterm_le hsum_top
  refine ⟨hsum_Ω, ?_⟩
  have htsum_le : (∑' j : ℕ, (2 : ℝ) ^ (2 * j) *
        sobolevH2KFunctionalSq Ω ((2 : ℝ) ^ (-(2 * j : ℤ))) (TauCeti.W1p.value w)) ≤
      ∑' j : ℕ, (2 : ℝ) ^ (2 * j) *
        sobolevH2KFunctionalSq ⊤ ((2 : ℝ) ^ (-(2 * j : ℤ))) (TauCeti.W1p.value wExt) :=
    hsum_Ω.tsum_le_tsum hterm_le hsum_top
  have hbd := sobolevH2KFunctionalSq_dyadic_tsum_le wExt
  have hC₀ : (8 / 3 : ℝ) * ‖TauCeti.W1p.gradient wExt‖ ^ 2 ≤
      C₀ * ‖TauCeti.W1p.gradient w‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hgrad_wExt (by norm_num : (0 : ℝ) ≤ 8 / 3)
    exact hmul.trans_eq (by dsimp only [C₀]; ring)
  exact htsum_le.trans (hbd.trans (hC₀.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (sq_nonneg _))))

/-- Characterization of the kernel of `sobolevH2KFunctionalSq ⊤ t`: for `d ≥ 1` and `t ≠ 0`,
`K(t, w; ℝ^d)^2 = 0` if and only if `w = 0` in `L^2(ℝ^d)`. -/
theorem sobolevH2KFunctionalSq_top_eq_zero_iff {d : ℕ} [NeZero d] {t : ℝ} (ht : t ≠ 0)
    (w : Lp ℝ 2 (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) :
      Set (EuclideanSpace ℝ (Fin d))))) :
    sobolevH2KFunctionalSq ⊤ t w = 0 ↔ w = 0 := by
  constructor
  · intro hK
    rw [sobolevH2KFunctionalSq_top_eq_norm_fourierMultiplier_sq, sq_eq_zero_iff, norm_eq_zero] at hK
    let mLp : Lp ℂ ∞ (volume : Measure (Euc d)) := (memLp_sqrt_kSymbol (d := d) t).toLp
    have hF0 : (mLp • 𝓕 (toComplexL2 d w) : Lp ℂ 2 volume) = 0 := by
      have h := Lp.fourier_fourierMultiplierCLM (E := Euc d) (F := ℂ) mLp (toComplexL2 d w)
      rw [hK, show (𝓕 (0 : Lp ℂ 2 volume) : Lp ℂ 2 volume) = 0 from
        (Lp.fourierTransformₗᵢ (Euc d) ℂ).map_zero] at h
      exact h.symm
    have hF_ae : ((𝓕 (toComplexL2 d w) : Lp ℂ 2 volume) : Euc d → ℂ) =ᵐ[volume] 0 := by
      have hne0 : ∀ᵐ ξ : Euc d ∂volume, ξ ≠ 0 := by
        rw [ae_iff]; simp only [ne_eq, not_not]
        exact measure_singleton (0 : Euc d)
      filter_upwards [Lp.coeFn_lpSMul (p := ∞) (q := 2) (r := 2) mLp (𝓕 (toComplexL2 d w)),
        (memLp_sqrt_kSymbol (d := d) t).coeFn_toLp,
        Lp.coeFn_zero ℂ 2 (volume : Measure (Euc d)), hne0] with ξ hsm hm hz0 hξ
      have h0 : (mLp • 𝓕 (toComplexL2 d w) : Lp ℂ 2 volume) ξ = 0 := by
        rw [hF0]; exact hz0
      have hmul :
          ((Real.sqrt (kSymbol t ξ) : ℝ) : ℂ) *
            ((𝓕 (toComplexL2 d w) : Lp ℂ 2 volume) : Euc d → ℂ) ξ = 0 := by
        rw [← h0, hsm, Pi.smul_apply', hm, smul_eq_mul]
      have hk_pos : 0 < kSymbol t ξ := by
        dsimp only [kSymbol]
        have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
        have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
        positivity
      have hm_ne : ((Real.sqrt (kSymbol t ξ) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hk_pos).ne'
      exact (mul_eq_zero.mp hmul).resolve_left hm_ne
    have hFour : (𝓕 (toComplexL2 d w) : Lp ℂ 2 volume) = 0 :=
      Lp.ext (hF_ae.trans (Lp.coeFn_zero ℂ 2 (volume : Measure (Euc d))).symm)
    have hC0 : toComplexL2 d w = 0 :=
      (Lp.fourierTransformₗᵢ (Euc d) ℂ).injective
        (hFour.trans ((Lp.fourierTransformₗᵢ (Euc d) ℂ).map_zero).symm)
    refine Lp.ext ?_
    filter_upwards [(toComplexL2_ae w).filter_mono (ae_mono Measure.restrict_le_self),
      (Lp.coeFn_zero ℂ 2 volume).filter_mono (ae_mono Measure.restrict_le_self),
      Lp.coeFn_zero ℝ 2 (volume.restrict (⊤ : Set (Euc d)))]
      with x hx1 hx0 hx2
    have hxC : ((w x : ℝ) : ℂ) = 0 := by
      have h0 : (toComplexL2 d w : Euc d → ℂ) x = 0 := by rw [hC0]; exact hx0
      simpa only [hx1] using h0
    have hxC' : ((w x : ℝ) : ℂ) = 0 := hxC
    exact (Complex.ofReal_eq_zero.mp hxC').trans hx2.symm
  · rintro rfl; exact sobolevH2KFunctionalSq_zero ⊤ t

/-- Strict positivity of `sobolevH2KFunctionalSq ⊤ t w` for any nonzero `w ∈ L^2(ℝ^d)`. -/
theorem sobolevH2KFunctionalSq_pos_of_ne_zero {d : ℕ} [NeZero d] {t : ℝ} (ht : t ≠ 0)
    {w : Lp ℝ 2 (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) :
      Set (EuclideanSpace ℝ (Fin d))))}
    (hw : w ≠ 0) :
    0 < sobolevH2KFunctionalSq ⊤ t w :=
  lt_of_le_of_ne (sobolevH2KFunctionalSq_nonneg ⊤ t w)
    (fun h ↦ hw ((sobolevH2KFunctionalSq_top_eq_zero_iff ht w).mp h.symm))

/-- Concrete non-vacuity witness: for every `d ≥ 1` and `t ≠ 0`, there exists a nonzero `W^{1,2}`
function on `ℝ^d` with strictly positive `(L^2, H^2)` Peetre `K`-functional. -/
theorem exists_w1p_top_sobolevH2KFunctionalSq_pos {d : ℕ} [NeZero d] {t : ℝ} (ht : t ≠ 0) :
    ∃ w : TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2,
      TauCeti.W1p.value w ≠ 0 ∧ 0 < sobolevH2KFunctionalSq ⊤ t (TauCeti.W1p.value w) := by
  obtain ⟨f, hf_supp, hf_cpt, hf_cd, -, hf0⟩ :=
    exists_contDiff_tsupport_subset (s := (Set.univ : Set (Euc d))) (x := (0 : Euc d))
      (n := (⊤ : ℕ∞)) Filter.univ_mem
  let φ : 𝓓((⊤ : Opens (Euc d)), ℝ) :=
    { toFun := f, contDiff' := hf_cd, hasCompactSupport' := hf_cpt,
      tsupport_subset' := by simp }
  let w : TauCeti.W1p volume (⊤ : Opens (Euc d)) 2 := TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ
  have hval_ne : TauCeti.W1p.value w ≠ 0 := by
    intro hzero
    have hae : (f : Euc d → ℝ) =ᵐ[volume.restrict ((⊤ : Opens (Euc d)) : Set (Euc d))] 0 := by
      filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ,
        Lp.coeFn_zero ℝ 2 (volume.restrict ((⊤ : Opens (Euc d)) : Set (Euc d)))] with x hx h0
      rw [hzero] at hx
      exact hx.symm.trans h0
    have hae_vol : f =ᵐ[volume] 0 := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using hae
    have hcont : Continuous f := hf_cd.continuous
    have heq0 : f = 0 := (hcont.ae_eq_iff_eq volume continuous_zero).mp hae_vol
    have h00 : f 0 = 0 := congrFun heq0 0
    linarith
  exact ⟨w, hval_ne, sobolevH2KFunctionalSq_pos_of_ne_zero ht hval_ne⟩

end LipschitzDomainAndPositivity

end MeasureTheory
