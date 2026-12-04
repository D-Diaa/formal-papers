module

public import PaperLib.Probability.Distributions.ComplexWishart.Moments
public import PaperLib.Statistics.Asymptotic.MultivariateSalicru
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Moments.Pi

/-!
# Sample Mean, 4D Wishart CLT, and Sample Complex Correlation Estimation

Shared sample-mean, finite-sample likelihood, and unstandardized sample correlation estimation
foundations for $2 \times 2$ scaled complex Wishart random matrices:

1. **Cone convexity, sample mean, and 4D i.i.d. Wishart CLT**: closure of `IsComplexPosDef2` under
   addition and positive real scaling, the $N$-sample Hermitian average `wishart2SampleMean`, its
   almost-sure cone membership under `(scaledComplexWishart2Measure L S)^N`, and the 4D multivariate
   Gaussian central limit theorem `tendstoInDistribution_sqrt_smul_wishart2SampleMean_sub`.
2. **Sample complex correlation (`hermitianComplexCorr`, `sampleComplexCorr`)**: unique global
   four-parameter finite-sample maximum-likelihood optimality over
   `(0, ∞)² × {ρ ∈ ℂ | ‖ρ‖ < 1}`, the $2 \times 2$ asymptotic covariance
   `sampleComplexCorrAsympCov`, consistency, 2D $\sqrt{N}$-CLT across the full open unit disk
   (including $\rho_0 = 0$), and radial modulus $\sqrt{N}$-CLT for $0 < \lVert \rho_0 \rVert < 1$.

## Main declarations

- `IsComplexPosDef2.add`, `IsComplexPosDef2.smul`, `wishart2SampleMean`,
  `isComplexPosDef2_wishart2SampleMean`, `ae_isComplexPosDef2_wishart2SampleMean`,
  `tendstoInDistribution_sqrt_smul_wishart2SampleMean_sub`
- `hermitianComplexCorr`, `sampleComplexCorr`, `sampleComplexCorrAsympCov`,
  `prod_scaledComplexWishart2PDFReal_le_sampleComplexCorr`,
  `prod_scaledComplexWishart2PDFReal_eq_sampleComplexCorr_iff`,
  `posDef_sampleComplexCorrAsympCov`, `tendsto_measureReal_norm_sampleComplexCorr_sub_ge`,
  `tendstoInDistribution_sqrt_smul_sampleComplexCorr_sub`,
  `tendstoInDistribution_sqrt_mul_norm_sampleComplexCorr_sub`
-/

@[expose] public section

namespace ProbabilityTheory

open Filter Matrix MeasureTheory Real Set WithLp
open scoped BigOperators ComplexOrder ENNReal NNReal RealInnerProductSpace Topology

/-! ### Section 1: Sample Mean, Cone Convexity, and 4D i.i.d. Wishart CLT -/

private lemma hermitianFin2_add (x y : (ℝ × ℝ) × ℂ) :
    hermitianFin2 (x + y) = hermitianFin2 x + hermitianFin2 y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma hermitianFin2_smul (c : ℝ) (x : (ℝ × ℝ) × ℂ) :
    hermitianFin2 (c • x) = c • hermitianFin2 x := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.real_smul]

private lemma hermitianFin2_sum {ι : Type*} (s : Finset ι) (f : ι → (ℝ × ℝ) × ℂ) :
    hermitianFin2 (∑ i ∈ s, f i) = ∑ i ∈ s, hermitianFin2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext i j; fin_cases i <;> fin_cases j <;> simp
  | insert a s ha ih => rw [Finset.sum_insert ha, hermitianFin2_add, ih, Finset.sum_insert ha]

/-- Closure of the positive-definite $2 \times 2$ Hermitian cone `IsComplexPosDef2` under
addition. -/
theorem IsComplexPosDef2.add {x y : (ℝ × ℝ) × ℂ} (hx : IsComplexPosDef2 x)
    (hy : IsComplexPosDef2 y) : IsComplexPosDef2 (x + y) := by
  rw [← posDef_hermitianFin2_iff, hermitianFin2_add]
  exact ((posDef_hermitianFin2_iff x).mpr hx).add ((posDef_hermitianFin2_iff y).mpr hy)

/-- Closure of `IsComplexPosDef2` under positive real scalar multiplication. -/
theorem IsComplexPosDef2.smul {c : ℝ} (hc : 0 < c) {x : (ℝ × ℝ) × ℂ}
    (hx : IsComplexPosDef2 x) : IsComplexPosDef2 (c • x) := by
  obtain ⟨h1, h2, hdet⟩ := (isComplexPosDef2_def x).mp hx
  rw [isComplexPosDef2_def]
  refine ⟨by simpa using mul_pos hc h1, by simpa using mul_pos hc h2, ?_⟩
  change ‖(c : ℂ) * x.2‖ ^ 2 < (c * x.1.1) * (c * x.1.2)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, mul_pow]
  nlinarith [sq_pos_of_pos hc]

/-- Empirical $N$-sample mean $\overline{x}_N(\omega) = N^{-1} \sum_{k=0}^{N-1} \omega_k$ in
$2 \times 2$ Hermitian coordinates (vanishing at $N = 0$). -/
noncomputable def wishart2SampleMean {N : ℕ} (ω : Fin N → (ℝ × ℝ) × ℂ) : (ℝ × ℝ) × ℂ :=
  (N : ℝ)⁻¹ • ∑ k : Fin N, ω k

lemma wishart2SampleMean_def {N : ℕ} (ω : Fin N → (ℝ × ℝ) × ℂ) :
    wishart2SampleMean ω = (N : ℝ)⁻¹ • ∑ k : Fin N, ω k := rfl

@[simp, grind =]
lemma wishart2SampleMean_zero (ω : Fin 0 → (ℝ × ℝ) × ℂ) : wishart2SampleMean ω = 0 := by
  simp [wishart2SampleMean_def]

/-- Continuity of `wishart2SampleMean`. -/
@[fun_prop]
theorem continuous_wishart2SampleMean {N : ℕ} : Continuous (wishart2SampleMean (N := N)) := by
  unfold wishart2SampleMean; fun_prop

/-- Measurability of `wishart2SampleMean`. -/
@[fun_prop]
theorem measurable_wishart2SampleMean {N : ℕ} : Measurable (wishart2SampleMean (N := N)) :=
  continuous_wishart2SampleMean.measurable

/-- Convex-cone preservation: for $N > 0$, if every sample $\omega_k$ lies in `IsComplexPosDef2`,
then `wishart2SampleMean ω` lies in `IsComplexPosDef2`. -/
theorem isComplexPosDef2_wishart2SampleMean {N : ℕ} (hN : 0 < N)
    {ω : Fin N → (ℝ × ℝ) × ℂ} (hω : ∀ k, IsComplexPosDef2 (ω k)) :
    IsComplexPosDef2 (wishart2SampleMean ω) := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hsum : IsComplexPosDef2 (∑ k : Fin N, ω k) :=
    Finset.sum_induction_nonempty ω IsComplexPosDef2 (fun _ _ ha hb ↦ ha.add hb) hne fun k _ ↦ hω k
  rw [wishart2SampleMean_def]
  exact hsum.smul (inv_pos.mpr (Nat.cast_pos.mpr hN))

/-- Almost-sure positive-definite cone membership of `wishart2SampleMean` under the $N$-fold
product of `scaledComplexWishart2Measure L S` for $N > 0$. -/
theorem ae_isComplexPosDef2_wishart2SampleMean {N : ℕ} (hN : 0 < N) (L : ℝ)
    (S : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ᵐ ω ∂(Measure.pi fun _ : Fin N ↦ scaledComplexWishart2Measure L S),
      IsComplexPosDef2 (wishart2SampleMean ω) := by
  by_cases h : 1 < L ∧ S.PosDef
  · let _ : IsProbabilityMeasure (scaledComplexWishart2Measure L S) :=
      isProbabilityMeasure_scaledComplexWishart2Measure h.1 h.2
    have hall : ∀ᵐ ω ∂(Measure.pi fun _ : Fin N ↦ scaledComplexWishart2Measure L S),
        ∀ k : Fin N, IsComplexPosDef2 (ω k) :=
      ae_all_iff.mpr fun k ↦
        (measurePreserving_eval (fun _ : Fin N ↦ scaledComplexWishart2Measure L S)
          k).quasiMeasurePreserving.ae (ae_isComplexPosDef2_scaledComplexWishart2Measure L S)
    exact hall.mono fun _ ↦ isComplexPosDef2_wishart2SampleMean hN
  · have hpdf : scaledComplexWishart2PDFReal L S = 0 := funext fun x ↦ by
      have h' : ¬ (((2 : ℕ) : ℝ) - 1 < L ∧ S.PosDef ∧ (hermitianFin2 x).PosDef) :=
        fun hx ↦ h ⟨by norm_num at hx; exact hx.1, hx.2.1⟩
      rw [scaledComplexWishart2PDFReal_def, scaledComplexWishartPDFReal_def,
        Set.indicator_of_notMem h', Pi.zero_apply]
    have hμ0 : scaledComplexWishart2Measure L S = 0 := by
      rw [scaledComplexWishart2Measure_def, hpdf]; simp
    have hpi0 : (Measure.pi fun _ : Fin N ↦ scaledComplexWishart2Measure L S) = 0 := by
      rw [hμ0, ← Measure.measure_univ_eq_zero, Measure.pi_univ]
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hN⟩) (by simp)
    simp [hpi0]

private lemma measurePreserving_takeFin_infinitePi {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ) :
    MeasurePreserving (fun (ω : ℕ → α) (i : Fin n) ↦ ω i.val)
      (Measure.infinitePi fun _ : ℕ ↦ μ) (Measure.pi fun _ : Fin n ↦ μ) := by
  refine ⟨measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val,
    (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val)
    (MeasurableSet.univ_pi hs)]
  have hpre : (fun (ω : ℕ → α) (i : Fin n) ↦ ω i.val) ⁻¹' (Set.univ.pi s) =
      ((Finset.range n : Finset ℕ) : Set ℕ).pi
        (fun k ↦ if hk : k < n then s ⟨k, hk⟩ else Set.univ) := by
    ext ω; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Finset.mem_coe,
      Finset.mem_range]
    exact ⟨fun h k hk ↦ by simpa [dite_eq_left hk] using h ⟨k, hk⟩,
      fun h i ↦ by simpa [dite_eq_left i.isLt] using h i.val i.isLt⟩
  rw [hpre, Measure.infinitePi_pi _ fun k hk ↦ by
    rw [dite_eq_left (Finset.mem_range.mp hk)]; exact hs _]
  exact (Finset.prod_bij (fun (i : Fin n) _ ↦ i.val) (fun i _ ↦ Finset.mem_range.mpr i.isLt)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
    fun _ _ ↦ by simp).symm

private lemma sqrt_smul_wishart2SampleMean_sub_eq (n : ℕ) (ω : Fin n → (ℝ × ℝ) × ℂ)
    (θ₀ : EuclideanSpace ℝ (Fin 4)) :
    √(n : ℝ) • (wishart2CoordVec (wishart2SampleMean ω) - θ₀) =
      (√(n : ℝ))⁻¹ • (∑ k : Fin n, wishart2CoordVec (ω k) - (n : ℝ) • θ₀) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsq : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hcoord : wishart2CoordVec (wishart2SampleMean ω) =
        (n : ℝ)⁻¹ • ∑ k : Fin n, wishart2CoordVec (ω k) := by
      rw [wishart2SampleMean_def, ← wishart2CoordCLM_apply, map_smul, map_sum]; rfl
    rw [hcoord, smul_sub, smul_smul, smul_sub, smul_smul]
    have h1 : √(n : ℝ) * (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ := by
      apply mul_right_cancel₀ hsq
      rw [inv_mul_cancel₀ hsq, mul_right_comm, Real.mul_self_sqrt hn_pos.le,
        mul_inv_cancel₀ hn_pos.ne']
    have h2 : (√(n : ℝ))⁻¹ * (n : ℝ) = √(n : ℝ) := by
      rw [inv_mul_eq_iff_eq_mul₀ hsq, Real.mul_self_sqrt hn_pos.le]
    rw [h1, h2]

/-- **4D i.i.d. central limit theorem for `wishart2SampleMean`**: for $L > 1$ and $S \succ 0$,
along any filter `l` with `Tendsto N l atTop`, the $\sqrt{N_i}$-scaled centered 4D Euclidean
coordinates of `wishart2SampleMean` under `(scaledComplexWishart2Measure L S)^(N i)` converge in
distribution to `multivariateGaussian 0 (scaledComplexWishart2CovMatrix L S)`. -/
theorem tendstoInDistribution_sqrt_smul_wishart2SampleMean_sub
    {J : Type*} {l : Filter J} {N : J → ℕ} (hN : Tendsto N l atTop)
    {L : ℝ} (hL : 1 < L) {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    let _ : IsProbabilityMeasure (scaledComplexWishart2Measure L S) :=
      isProbabilityMeasure_scaledComplexWishart2Measure hL hS
    TendstoInDistribution
      (fun i (ω : Fin (N i) → (ℝ × ℝ) × ℂ) ↦
        √(N i : ℝ) •
          (wishart2CoordVec (wishart2SampleMean ω) -
            wishart2CoordVec (((S 0 0).re, (S 1 1).re), S 0 1)))
      l (id : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (fun i ↦ Measure.pi fun _ : Fin (N i) ↦ scaledComplexWishart2Measure L S)
      (multivariateGaussian 0 (scaledComplexWishart2CovMatrix L S)) := by
  let μ := scaledComplexWishart2Measure L S
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_scaledComplexWishart2Measure hL hS
  let θ₀ : EuclideanSpace ℝ (Fin 4) := wishart2CoordVec (((S 0 0).re, (S 1 1).re), S 0 1)
  have hLp : MemLp wishart2CoordVec 2 μ := memLp_wishart2CoordVec_scaledComplexWishart2Measure hL hS
  have hmean : ∫ x, wishart2CoordVec x ∂μ = θ₀ :=
    (integral_wishart2CoordVec_scaledComplexWishart2Measure hL hS).trans
      (wishart2CoordVec_def (((S 0 0).re, (S 1 1).re), S 0 1)).symm
  have hcov : TauCeti.covMatrix (μ.map wishart2CoordVec) = scaledComplexWishart2CovMatrix L S :=
    covMatrix_map_wishart2CoordVec_scaledComplexWishart2Measure hL hS
  let Pinf : Measure (ℕ → (ℝ × ℝ) × ℂ) := Measure.infinitePi fun _ : ℕ ↦ μ
  have hmk (k : ℕ) := measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ μ) k
  have hmap_k (k : ℕ) : Pinf.map (fun ω : ℕ → (ℝ × ℝ) × ℂ ↦ wishart2CoordVec (ω k)) =
      μ.map wishart2CoordVec := by
    change Pinf.map (wishart2CoordVec ∘ Function.eval k) = μ.map wishart2CoordVec
    rw [← AEMeasurable.map_map_of_aemeasurable
      ((hmk k).map_eq.symm ▸ measurable_wishart2CoordVec.aemeasurable)
      (hmk k).measurable.aemeasurable, (hmk k).map_eq]
  have hclt_inf : TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → (ℝ × ℝ) × ℂ) ↦
        (√(n : ℝ))⁻¹ • (∑ k ∈ Finset.range n, wishart2CoordVec (ω k) - (n : ℝ) • θ₀))
      atTop (id : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) (fun _ ↦ Pinf)
      (multivariateGaussian 0 (scaledComplexWishart2CovMatrix L S)) := by
    have hm0 : ∫ ω : ℕ → (ℝ × ℝ) × ℂ, wishart2CoordVec (ω 0) ∂Pinf = θ₀ := by
      rw [← hmean, ← (hmk 0).map_eq, integral_map (hmk 0).measurable.aemeasurable
        ((hmk 0).map_eq.symm ▸ hLp.aestronglyMeasurable)]
    have hident (k : ℕ) : IdentDistrib (fun ω : ℕ → (ℝ × ℝ) × ℂ ↦ wishart2CoordVec (ω k))
        (fun ω : ℕ → (ℝ × ℝ) × ℂ ↦ wishart2CoordVec (ω 0)) Pinf Pinf :=
      ⟨(measurable_wishart2CoordVec.comp (measurable_pi_apply k)).aemeasurable,
        (measurable_wishart2CoordVec.comp (measurable_pi_apply 0)).aemeasurable,
        (hmap_k k).trans (hmap_k 0).symm⟩
    have hind : iIndepFun (fun k (ω : ℕ → (ℝ × ℝ) × ℂ) ↦ wishart2CoordVec (ω k)) Pinf :=
      iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ ↦ wishart2CoordVec)
        fun _ ↦ measurable_wishart2CoordVec
    have hZ : HasLaw (id : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
        (multivariateGaussian 0 (TauCeti.covMatrix (Pinf.map fun ω ↦ wishart2CoordVec (ω 0))))
        (multivariateGaussian 0 (scaledComplexWishart2CovMatrix L S)) := by
      rw [hmap_k 0, hcov]; exact HasLaw.id
    simpa only [hm0] using tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
      hind hident (hLp.comp_measurePreserving (hmk 0)) hZ
  have hae_nat (n : ℕ) : AEMeasurable
      (fun ω : Fin n → (ℝ × ℝ) × ℂ ↦ √(n : ℝ) • (wishart2CoordVec (wishart2SampleMean ω) - θ₀))
      (Measure.pi fun _ : Fin n ↦ μ) :=
    ((measurable_const_smul √(n : ℝ)).comp
      ((measurable_wishart2CoordVec.comp measurable_wishart2SampleMean).sub_const θ₀)).aemeasurable
  have hclt_nat : TendstoInDistribution
      (fun (n : ℕ) (ω : Fin n → (ℝ × ℝ) × ℂ) ↦
        √(n : ℝ) • (wishart2CoordVec (wishart2SampleMean ω) - θ₀))
      atTop (id : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
      (multivariateGaussian 0 (scaledComplexWishart2CovMatrix L S)) := by
    refine ⟨hae_nat, aemeasurable_id, ?_⟩
    have hlaw (n : ℕ) :
        (Measure.pi fun _ : Fin n ↦ μ).map
            (fun ω : Fin n → (ℝ × ℝ) × ℂ ↦
              √(n : ℝ) • (wishart2CoordVec (wishart2SampleMean ω) - θ₀)) =
          Pinf.map (fun ω : ℕ → (ℝ × ℝ) × ℂ ↦
            (√(n : ℝ))⁻¹ • (∑ k ∈ Finset.range n, wishart2CoordVec (ω k) - (n : ℝ) • θ₀)) := by
      have hmp := measurePreserving_takeFin_infinitePi μ n
      rw [← hmp.map_eq, AEMeasurable.map_map_of_aemeasurable (hmp.map_eq.symm ▸ hae_nat n)
        hmp.measurable.aemeasurable]
      congr 1; funext ω
      rw [Function.comp_apply, sqrt_smul_wishart2SampleMean_sub_eq]
      exact congrArg (fun v ↦ (√(n : ℝ))⁻¹ • (v - (n : ℝ) • θ₀))
        (Fin.sum_univ_eq_sum_range (fun k ↦ wishart2CoordVec (ω k)) n)
    have hpm (n : ℕ) :
        (⟨(Measure.pi fun _ : Fin n ↦ μ).map
            (fun ω : Fin n → (ℝ × ℝ) × ℂ ↦
              √(n : ℝ) • (wishart2CoordVec (wishart2SampleMean ω) - θ₀)), inferInstance⟩ :
            ProbabilityMeasure (EuclideanSpace ℝ (Fin 4))) =
        ⟨Pinf.map (fun ω : ℕ → (ℝ × ℝ) × ℂ ↦
            (√(n : ℝ))⁻¹ • (∑ k ∈ Finset.range n, wishart2CoordVec (ω k) - (n : ℝ) • θ₀)),
          inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective (hlaw n)
    simpa only [hpm] using hclt_inf.tendsto
  exact hclt_nat.comp_tendsto hN

/-! ### Section 2: Sample Complex Correlation (`hermitianComplexCorr`, `sampleComplexCorr`) -/

/-- Hermitian channel correlation $\varrho_{\mathrm{samp}}((s_1, s_2), z) = z / \sqrt{s_1 s_2}$ for
$s_1 > 0$ and $s_2 > 0$, totalized to $0$ outside the positive-diagonal quadrant. -/
noncomputable def hermitianComplexCorr (x : (ℝ × ℝ) × ℂ) : ℂ :=
  if 0 < x.1.1 ∧ 0 < x.1.2 then x.2 / ((√(x.1.1 * x.1.2) : ℝ) : ℂ) else 0

lemma hermitianComplexCorr_def (x : (ℝ × ℝ) × ℂ) :
    hermitianComplexCorr x =
      if 0 < x.1.1 ∧ 0 < x.1.2 then x.2 / ((√(x.1.1 * x.1.2) : ℝ) : ℂ) else 0 := rfl

@[simp, grind =]
lemma hermitianComplexCorr_zero : hermitianComplexCorr 0 = 0 := by
  simp [hermitianComplexCorr_def]

/-- Evaluation of `hermitianComplexCorr` when both diagonal entries are strictly positive. -/
theorem hermitianComplexCorr_of_pos {x : (ℝ × ℝ) × ℂ} (h₁ : 0 < x.1.1) (h₂ : 0 < x.1.2) :
    hermitianComplexCorr x = x.2 / ((√(x.1.1 * x.1.2) : ℝ) : ℂ) :=
  ite_eq_left ⟨h₁, h₂⟩

/-- Every point in `IsComplexPosDef2` has `‖hermitianComplexCorr x‖ < 1`. -/
theorem norm_hermitianComplexCorr_lt_one_of_isComplexPosDef2 {x : (ℝ × ℝ) × ℂ}
    (hx : IsComplexPosDef2 x) : ‖hermitianComplexCorr x‖ < 1 := by
  obtain ⟨h₁, h₂, hdet⟩ := (isComplexPosDef2_def x).mp hx
  have hsq_pos : 0 < √(x.1.1 * x.1.2) := Real.sqrt_pos.mpr (mul_pos h₁ h₂)
  rw [hermitianComplexCorr_of_pos h₁ h₂, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hsq_pos.le, div_lt_one hsq_pos]
  exact (Real.lt_sqrt (norm_nonneg x.2)).mpr hdet

/-- Measurability of `hermitianComplexCorr`. -/
@[fun_prop]
theorem measurable_hermitianComplexCorr : Measurable hermitianComplexCorr := by
  unfold hermitianComplexCorr
  refine Measurable.ite ?_ (by fun_prop) measurable_const
  exact ((isOpen_lt continuous_const (continuous_fst.comp continuous_fst)).inter
    (isOpen_lt continuous_const (continuous_snd.comp continuous_fst))).measurableSet

/-- Positive-diagonal factorization `hermitianFin2 x = corrCovMatrix2 x.1.1 x.1.2
(hermitianComplexCorr x)`. -/
theorem hermitianFin2_eq_corrCovMatrix2 {x : (ℝ × ℝ) × ℂ} (h₁ : 0 < x.1.1) (h₂ : 0 < x.1.2) :
    hermitianFin2 x = corrCovMatrix2 x.1.1 x.1.2 (hermitianComplexCorr x) := by
  have hne : (((√(x.1.1 * x.1.2) : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos h₁ h₂)).ne'
  rw [corrCovMatrix2_def, hermitianComplexCorr_of_pos h₁ h₂, mul_div_cancel₀ _ hne]

/-- Empirical $N$-sample complex correlation estimator
$\widehat{\rho}_N^{\mathrm{samp}}(\omega) = \varrho_{\mathrm{samp}}(\overline{x}_N(\omega))$. -/
noncomputable def sampleComplexCorr {N : ℕ} (ω : Fin N → (ℝ × ℝ) × ℂ) : ℂ :=
  hermitianComplexCorr (wishart2SampleMean ω)

lemma sampleComplexCorr_def {N : ℕ} (ω : Fin N → (ℝ × ℝ) × ℂ) :
    sampleComplexCorr ω = hermitianComplexCorr (wishart2SampleMean ω) := rfl

@[simp, grind =]
lemma sampleComplexCorr_zero (ω : Fin 0 → (ℝ × ℝ) × ℂ) : sampleComplexCorr ω = 0 := by
  simp [sampleComplexCorr_def]

/-- Measurability of `sampleComplexCorr`. -/
@[fun_prop]
theorem measurable_sampleComplexCorr {N : ℕ} : Measurable (sampleComplexCorr (N := N)) :=
  measurable_hermitianComplexCorr.comp measurable_wishart2SampleMean

/-- Whenever $N > 0$ and every sample $\omega_k$ lies in `IsComplexPosDef2`,
`‖sampleComplexCorr ω‖ < 1`. -/
theorem norm_sampleComplexCorr_lt_one_of_forall_isComplexPosDef2 {N : ℕ} (hN : 0 < N)
    {ω : Fin N → (ℝ × ℝ) × ℂ} (hω : ∀ k, IsComplexPosDef2 (ω k)) :
    ‖sampleComplexCorr ω‖ < 1 :=
  norm_hermitianComplexCorr_lt_one_of_isComplexPosDef2 (isComplexPosDef2_wishart2SampleMean hN hω)

/-- Almost surely under `(scaledComplexWishart2Measure L S)^N` ($N > 0$),
`‖sampleComplexCorr ω‖ < 1`. -/
theorem ae_norm_sampleComplexCorr_lt_one {N : ℕ} (hN : 0 < N) (L : ℝ)
    (S : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ᵐ ω ∂(Measure.pi fun _ : Fin N ↦ scaledComplexWishart2Measure L S),
      ‖sampleComplexCorr ω‖ < 1 :=
  (ae_isComplexPosDef2_wishart2SampleMean hN L S).mono fun _ ↦
    norm_hermitianComplexCorr_lt_one_of_isComplexPosDef2

/-! #### Exact Finite-Sample Likelihood Factorization and 4-Parameter Global MLE -/

lemma re_det_pos_of_posDef {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.PosDef) : 0 < A.det.re := by
  rw [show A.det = ((∏ i : Fin 2, hA.isHermitian.eigenvalues i : ℝ) : ℂ) by
    rw [hA.isHermitian.det_eq_prod_eigenvalues, Complex.ofReal_prod]; rfl, Complex.ofReal_re]
  exact Finset.prod_pos fun i _ ↦ hA.eigenvalues_pos i

lemma log_lt_sub_one_of_pos_ne_one {x : ℝ} (hx : 0 < x) (hne : x ≠ 1) : Real.log x < x - 1 := by
  have hlog_ne : Real.log x ≠ 0 := fun h0 ↦ hne (by
    have := congrArg Real.exp h0; rwa [Real.exp_log hx, Real.exp_zero] at this)
  linarith [Real.add_one_lt_exp hlog_ne, Real.exp_log hx]

/-- Sample-dependent base density factor in the $N$-sample scaled $2 \times 2$ complex Wishart
joint likelihood, independent of the covariance parameter $S$. -/
noncomputable def wishart2SampleBaseFactor {N : ℕ} (L : ℝ) (ω : Fin N → (ℝ × ℝ) × ℂ) : ℝ :=
  ∏ k : Fin N, L ^ (2 * L) * (hermitianFin2 (ω k)).det.re ^ (L - 2) / complexMultivariateGamma 2 L

lemma wishart2SampleBaseFactor_pos {N : ℕ} {L : ℝ} (hL : 1 < L)
    {ω : Fin N → (ℝ × ℝ) × ℂ} (hω : ∀ k, IsComplexPosDef2 (ω k)) :
    0 < wishart2SampleBaseFactor L ω := by
  refine Finset.prod_pos fun k _ ↦ ?_
  have hLk : 0 < L := by linarith
  have hdet := re_det_pos_of_posDef ((posDef_hermitianFin2_iff (ω k)).mpr (hω k))
  have hgam := complexMultivariateGamma_pos (p := 2) (by norm_num; exact hL)
  positivity

lemma prod_scaledComplexWishart2PDFReal_eq_exp {N : ℕ} (hN : 0 < N) {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) {ω : Fin N → (ℝ × ℝ) × ℂ}
    (hω : ∀ k, IsComplexPosDef2 (ω k)) :
    ∏ k : Fin N, scaledComplexWishart2PDFReal L S (ω k) =
      wishart2SampleBaseFactor L ω *
        Real.exp (-(N : ℝ) * L *
          (Real.log S.det.re + (S⁻¹ * hermitianFin2 (wishart2SampleMean ω)).trace.re)) := by
  have hd : 0 < S.det.re := re_det_pos_of_posDef hS
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hgam : complexMultivariateGamma 2 L ≠ 0 :=
    complexMultivariateGamma_ne_zero (p := 2) (by norm_num; exact hL)
  have hterm (k : Fin N) : scaledComplexWishart2PDFReal L S (ω k) =
      (L ^ (2 * L) * (hermitianFin2 (ω k)).det.re ^ (L - 2) / complexMultivariateGamma 2 L) *
        Real.exp (-(L * Real.log S.det.re) + -L * (S⁻¹ * hermitianFin2 (ω k)).trace.re) := by
    rw [scaledComplexWishart2PDFReal_of_posDef hL hS (hω k), Real.exp_add, Real.exp_neg,
      mul_comm L (Real.log S.det.re), ← Real.rpow_def_of_pos hd L]
    field_simp [(Real.rpow_pos_of_pos hd L).ne', hgam]
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, wishart2SampleBaseFactor]
  congr 2
  have hsum_mat : ∑ k : Fin N, hermitianFin2 (ω k) =
      (N : ℝ) • hermitianFin2 (wishart2SampleMean ω) := by
    rw [wishart2SampleMean_def, hermitianFin2_smul, hermitianFin2_sum, smul_smul,
      mul_inv_cancel₀ hN_pos.ne', one_smul]
  have hsum_tr : ∑ k : Fin N, (S⁻¹ * hermitianFin2 (ω k)).trace.re =
      (N : ℝ) * (S⁻¹ * hermitianFin2 (wishart2SampleMean ω)).trace.re := by
    have hlin : ∑ k : Fin N, (S⁻¹ * hermitianFin2 (ω k)).trace =
        (S⁻¹ * ∑ k : Fin N, hermitianFin2 (ω k)).trace := by
      rw [Matrix.mul_sum, Matrix.trace_sum]
    have hre : ∑ k : Fin N, (S⁻¹ * hermitianFin2 (ω k)).trace.re =
        (∑ k : Fin N, (S⁻¹ * hermitianFin2 (ω k)).trace).re := (Complex.re_sum _ _).symm
    rw [hre, hlin, hsum_mat, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul]
    simp [Complex.mul_re]
  calc ∑ k : Fin N, (-(L * Real.log S.det.re) + -L * (S⁻¹ * hermitianFin2 (ω k)).trace.re)
      = (N : ℝ) * -(L * Real.log S.det.re) +
          -L * ∑ k : Fin N, (S⁻¹ * hermitianFin2 (ω k)).trace.re := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]
    _ = -(N : ℝ) * L *
          (Real.log S.det.re + (S⁻¹ * hermitianFin2 (wishart2SampleMean ω)).trace.re) := by
        rw [hsum_tr]; ring

private lemma sampleCorr_nll_diff_eq {σ₁₁ σ₂₂ s₁ s₂ : ℝ} (hσ₁ : 0 < σ₁₁) (hσ₂ : 0 < σ₂₂)
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) {ρc ρhat : ℂ} (hρc : ‖ρc‖ < 1) (hρhat : ‖ρhat‖ < 1) :
    (Real.log (corrCovMatrix2 σ₁₁ σ₂₂ ρc).det.re +
        ((corrCovMatrix2 σ₁₁ σ₂₂ ρc)⁻¹ * corrCovMatrix2 s₁ s₂ ρhat).trace.re) -
      (Real.log (corrCovMatrix2 s₁ s₂ ρhat).det.re +
        ((corrCovMatrix2 s₁ s₂ ρhat)⁻¹ * corrCovMatrix2 s₁ s₂ ρhat).trace.re) =
      (s₁ / σ₁₁ - 1 - Real.log (s₁ / σ₁₁)) +
        ((s₂ / σ₂₂) * (1 - ‖ρhat‖ ^ 2) / (1 - ‖ρc‖ ^ 2) - 1 -
          Real.log ((s₂ / σ₂₂) * (1 - ‖ρhat‖ ^ 2) / (1 - ‖ρc‖ ^ 2))) +
        ‖(√(s₁ / σ₁₁) : ℂ) * ρc - (√(s₂ / σ₂₂) : ℂ) * ρhat‖ ^ 2 / (1 - ‖ρc‖ ^ 2) := by
  let u := √(s₁ / σ₁₁)
  let v := √(s₂ / σ₂₂)
  let A := s₁ / σ₁₁
  let B₀ := (s₂ / σ₂₂) * (1 - ‖ρhat‖ ^ 2) / (1 - ‖ρc‖ ^ 2)
  have hd_c : 0 < 1 - ‖ρc‖ ^ 2 := by nlinarith [norm_nonneg ρc]
  have hd_hat : 0 < 1 - ‖ρhat‖ ^ 2 := by nlinarith [norm_nonneg ρhat]
  have hA_pos : 0 < A := div_pos hs₁ hσ₁
  have hB₀_pos : 0 < B₀ := div_pos (mul_pos (div_pos hs₂ hσ₂) hd_hat) hd_c
  have hu_sq : u ^ 2 = s₁ / σ₁₁ := Real.sq_sqrt hA_pos.le
  have hv_sq : v ^ 2 = s₂ / σ₂₂ := Real.sq_sqrt (div_pos hs₂ hσ₂).le
  have hW_pos : (corrCovMatrix2 s₁ s₂ ρhat).PosDef :=
    (posDef_corrCovMatrix2_iff s₁ s₂ ρhat).mpr ⟨hs₁, hs₂, hρhat⟩
  have htr_self : ((corrCovMatrix2 s₁ s₂ ρhat)⁻¹ * corrCovMatrix2 s₁ s₂ ρhat).trace.re = 2 := by
    rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hW_pos.isUnit)]
    simp [Matrix.trace]
  have hlog : Real.log (corrCovMatrix2 σ₁₁ σ₂₂ ρc).det.re -
      Real.log (corrCovMatrix2 s₁ s₂ ρhat).det.re = -(Real.log A + Real.log B₀) := by
    rw [re_det_corrCovMatrix2 hσ₁.le hσ₂.le, re_det_corrCovMatrix2 hs₁.le hs₂.le,
      ← Real.log_mul hA_pos.ne' hB₀_pos.ne']
    have hprod : A * B₀ = (s₁ * s₂ * (1 - ‖ρhat‖ ^ 2)) / (σ₁₁ * σ₂₂ * (1 - ‖ρc‖ ^ 2)) := by
      dsimp only [A, B₀]; field_simp [hσ₁.ne', hσ₂.ne', hd_c.ne']
    rw [hprod, Real.log_div (by positivity) (by positivity)]; ring
  have htr : ((corrCovMatrix2 σ₁₁ σ₂₂ ρc)⁻¹ * corrCovMatrix2 s₁ s₂ ρhat).trace.re =
      (u ^ 2 + v ^ 2 - 2 * u * v * (star ρc * ρhat).re) / (1 - ‖ρc‖ ^ 2) := by
    rw [corrCovMatrix2_def, corrCovMatrix2_def, re_trace_inv_mul_hermitianFin2]
    have h1 : ‖((√(σ₁₁ * σ₂₂) : ℝ) : ℂ) * ρc‖ ^ 2 = σ₁₁ * σ₂₂ * ‖ρc‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (mul_nonneg hσ₁.le hσ₂.le)]
    have h2 : (star (((√(σ₁₁ * σ₂₂) : ℝ) : ℂ) * ρc) * (((√(s₁ * s₂) : ℝ) : ℂ) * ρhat)).re =
        √(σ₁₁ * σ₂₂) * √(s₁ * s₂) * (star ρc * ρhat).re := by
      simp only [star_mul', RCLike.star_def, Complex.conj_ofReal, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      ring
    have h3 : √(s₁ * s₂) = √(σ₁₁ * σ₂₂) * (u * v) := by
      dsimp only [u, v]
      rw [← Real.sqrt_mul (div_pos hs₁ hσ₁).le, ← Real.sqrt_mul (mul_nonneg hσ₁.le hσ₂.le)]
      congr 1; field_simp [hσ₁.ne', hσ₂.ne']
    rw [h1, h2, h3, hu_sq, hv_sq,
      show √(σ₁₁ * σ₂₂) * (√(σ₁₁ * σ₂₂) * (u * v)) = σ₁₁ * σ₂₂ * (u * v) by
        rw [← mul_assoc, Real.mul_self_sqrt (mul_nonneg hσ₁.le hσ₂.le)]]
    field_simp [hσ₁.ne', hσ₂.ne', hd_c.ne']
  have hnorm_id : u ^ 2 + v ^ 2 - 2 * u * v * (star ρc * ρhat).re =
      u ^ 2 * (1 - ‖ρc‖ ^ 2) + v ^ 2 * (1 - ‖ρhat‖ ^ 2) +
        ‖(u : ℂ) * ρc - (v : ℂ) * ρhat‖ ^ 2 := by
    have hn : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hn ρc, hn ρhat, hn ((u : ℂ) * ρc - (v : ℂ) * ρhat)]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, RCLike.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [htr_self, htr, hnorm_id]
  have hlin : Real.log (corrCovMatrix2 σ₁₁ σ₂₂ ρc).det.re +
        (u ^ 2 * (1 - ‖ρc‖ ^ 2) + v ^ 2 * (1 - ‖ρhat‖ ^ 2) +
          ‖(u : ℂ) * ρc - (v : ℂ) * ρhat‖ ^ 2) / (1 - ‖ρc‖ ^ 2) -
      (Real.log (corrCovMatrix2 s₁ s₂ ρhat).det.re + 2) =
      (Real.log (corrCovMatrix2 σ₁₁ σ₂₂ ρc).det.re -
        Real.log (corrCovMatrix2 s₁ s₂ ρhat).det.re) +
        ((u ^ 2 * (1 - ‖ρc‖ ^ 2) + v ^ 2 * (1 - ‖ρhat‖ ^ 2) +
          ‖(u : ℂ) * ρc - (v : ℂ) * ρhat‖ ^ 2) / (1 - ‖ρc‖ ^ 2) - 2) := by ring
  rw [hlin, hlog, hu_sq, hv_sq]
  dsimp only [u, v, A, B₀]; field_simp [hd_c.ne']; ring

/-- **Global finite-sample maximum-likelihood optimality in the 4-parameter PolSAR Wishart
family**: for $N > 0$, $L > 1$, and $\omega_k \in \mathcal{C}_2^+$, the joint $N$-sample scaled
complex Wishart likelihood over $(\sigma_{11}, \sigma_{22}, \rho_c) \in (0, \infty)^2 \times
\mathbb{D}$ is globally maximized at `(wishart2SampleMean ω).1.1`, `(wishart2SampleMean ω).1.2`,
and `sampleComplexCorr ω`. -/
theorem prod_scaledComplexWishart2PDFReal_le_sampleComplexCorr {N : ℕ} (hN : 0 < N)
    {L : ℝ} (hL : 1 < L) {ω : Fin N → (ℝ × ℝ) × ℂ} (hω : ∀ k, IsComplexPosDef2 (ω k))
    {σ₁₁ σ₂₂ : ℝ} (h₁ : 0 < σ₁₁) (h₂ : 0 < σ₂₂) {ρc : ℂ} (hρ : ‖ρc‖ < 1) :
    ∏ k : Fin N, scaledComplexWishart2PDFReal L (corrCovMatrix2 σ₁₁ σ₂₂ ρc) (ω k) ≤
      ∏ k : Fin N, scaledComplexWishart2PDFReal L
        (corrCovMatrix2 (wishart2SampleMean ω).1.1 (wishart2SampleMean ω).1.2
          (sampleComplexCorr ω)) (ω k) := by
  have hxbar := isComplexPosDef2_wishart2SampleMean hN hω
  obtain ⟨hs₁, hs₂, _⟩ := (isComplexPosDef2_def _).mp hxbar
  have hρhat := norm_sampleComplexCorr_lt_one_of_forall_isComplexPosDef2 hN hω
  have hS : (corrCovMatrix2 σ₁₁ σ₂₂ ρc).PosDef :=
    (posDef_corrCovMatrix2_iff σ₁₁ σ₂₂ ρc).mpr ⟨h₁, h₂, hρ⟩
  have hShat : (corrCovMatrix2 (wishart2SampleMean ω).1.1 (wishart2SampleMean ω).1.2
      (sampleComplexCorr ω)).PosDef := (posDef_corrCovMatrix2_iff _ _ _).mpr ⟨hs₁, hs₂, hρhat⟩
  rw [prod_scaledComplexWishart2PDFReal_eq_exp hN hL hS hω,
    prod_scaledComplexWishart2PDFReal_eq_exp hN hL hShat hω]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (wishart2SampleBaseFactor_pos hL hω).le
  have hNL : 0 < (N : ℝ) * L := mul_pos (Nat.cast_pos.mpr hN) (by linarith)
  rw [hermitianFin2_eq_corrCovMatrix2 hs₁ hs₂, ← sampleComplexCorr_def]
  have hdiff := sampleCorr_nll_diff_eq h₁ h₂ hs₁ hs₂ hρ hρhat
  have hd_c : 0 < 1 - ‖ρc‖ ^ 2 := by nlinarith [norm_nonneg ρc]
  have hd_hat : 0 < 1 - ‖sampleComplexCorr ω‖ ^ 2 := by
    nlinarith [norm_nonneg (sampleComplexCorr ω)]
  have hA := Real.log_le_sub_one_of_pos (div_pos hs₁ h₁)
  have hB₀ := Real.log_le_sub_one_of_pos (div_pos (mul_pos (div_pos hs₂ h₂) hd_hat) hd_c)
  have hnorm_nn : 0 ≤ ‖((√((wishart2SampleMean ω).1.1 / σ₁₁) : ℝ) : ℂ) * ρc -
      ((√((wishart2SampleMean ω).1.2 / σ₂₂) : ℝ) : ℂ) * sampleComplexCorr ω‖ ^ 2 /
      (1 - ‖ρc‖ ^ 2) := div_nonneg (sq_nonneg _) hd_c.le
  nlinarith

/-- **Strict uniqueness of the 4-parameter global Wishart MLE**: for $N > 0$, $L > 1$, and
$\omega_k \in \mathcal{C}_2^+$, the $N$-sample likelihood at $(\sigma_{11}, \sigma_{22}, \rho_c) \in
(0, \infty)^2 \times \mathbb{D}$ equals its maximum if and only if
$\sigma_{11} = \overline{s}_1$, $\sigma_{22} = \overline{s}_2$, and
$\rho_c = \widehat{\rho}_N^{\mathrm{samp}}(\omega)$. -/
theorem prod_scaledComplexWishart2PDFReal_eq_sampleComplexCorr_iff {N : ℕ} (hN : 0 < N)
    {L : ℝ} (hL : 1 < L) {ω : Fin N → (ℝ × ℝ) × ℂ} (hω : ∀ k, IsComplexPosDef2 (ω k))
    {σ₁₁ σ₂₂ : ℝ} (h₁ : 0 < σ₁₁) (h₂ : 0 < σ₂₂) {ρc : ℂ} (hρ : ‖ρc‖ < 1) :
    (∏ k : Fin N, scaledComplexWishart2PDFReal L (corrCovMatrix2 σ₁₁ σ₂₂ ρc) (ω k) =
      ∏ k : Fin N, scaledComplexWishart2PDFReal L
        (corrCovMatrix2 (wishart2SampleMean ω).1.1 (wishart2SampleMean ω).1.2
          (sampleComplexCorr ω)) (ω k)) ↔
      (σ₁₁ = (wishart2SampleMean ω).1.1 ∧ σ₂₂ = (wishart2SampleMean ω).1.2 ∧
        ρc = sampleComplexCorr ω) := by
  refine ⟨fun heq ↦ ?_, fun ⟨rfl, rfl, rfl⟩ ↦ rfl⟩
  have hxbar := isComplexPosDef2_wishart2SampleMean hN hω
  obtain ⟨hs₁, hs₂, _⟩ := (isComplexPosDef2_def _).mp hxbar
  have hρhat := norm_sampleComplexCorr_lt_one_of_forall_isComplexPosDef2 hN hω
  have hS : (corrCovMatrix2 σ₁₁ σ₂₂ ρc).PosDef :=
    (posDef_corrCovMatrix2_iff σ₁₁ σ₂₂ ρc).mpr ⟨h₁, h₂, hρ⟩
  have hShat : (corrCovMatrix2 (wishart2SampleMean ω).1.1 (wishart2SampleMean ω).1.2
      (sampleComplexCorr ω)).PosDef := (posDef_corrCovMatrix2_iff _ _ _).mpr ⟨hs₁, hs₂, hρhat⟩
  rw [prod_scaledComplexWishart2PDFReal_eq_exp hN hL hS hω,
    prod_scaledComplexWishart2PDFReal_eq_exp hN hL hShat hω] at heq
  have hexp_arg :=
    Real.exp_injective (mul_left_cancel₀ (wishart2SampleBaseFactor_pos hL hω).ne' heq)
  have hNL : -(N : ℝ) * L ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (Nat.cast_pos.mpr hN).ne') (by linarith)
  have hphi_eq := mul_left_cancel₀ hNL hexp_arg
  rw [hermitianFin2_eq_corrCovMatrix2 hs₁ hs₂, ← sampleComplexCorr_def] at hphi_eq
  have hdiff := sampleCorr_nll_diff_eq h₁ h₂ hs₁ hs₂ hρ hρhat
  rw [sub_eq_zero.mpr hphi_eq] at hdiff
  set s₁ := (wishart2SampleMean ω).1.1
  set s₂ := (wishart2SampleMean ω).1.2
  set ρhat := sampleComplexCorr ω
  set A := s₁ / σ₁₁
  set B₀ := (s₂ / σ₂₂) * (1 - ‖ρhat‖ ^ 2) / (1 - ‖ρc‖ ^ 2)
  have hd_c : 0 < 1 - ‖ρc‖ ^ 2 := by nlinarith [norm_nonneg ρc]
  have hd_hat : 0 < 1 - ‖ρhat‖ ^ 2 := by nlinarith [norm_nonneg ρhat]
  have hA_pos : 0 < A := div_pos hs₁ h₁
  have hB₀_pos : 0 < B₀ := div_pos (mul_pos (div_pos hs₂ h₂) hd_hat) hd_c
  have hA_nn : 0 ≤ A - 1 - Real.log A := by linarith [Real.log_le_sub_one_of_pos hA_pos]
  have hB₀_nn : 0 ≤ B₀ - 1 - Real.log B₀ := by linarith [Real.log_le_sub_one_of_pos hB₀_pos]
  have hC_nn : 0 ≤ ‖(√A : ℂ) * ρc - (√(s₂ / σ₂₂) : ℂ) * ρhat‖ ^ 2 / (1 - ‖ρc‖ ^ 2) :=
    div_nonneg (sq_nonneg _) hd_c.le
  have hA_eq : A = 1 := by by_contra hne; linarith [log_lt_sub_one_of_pos_ne_one hA_pos hne]
  have hB₀_eq : B₀ = 1 := by by_contra hne; linarith [log_lt_sub_one_of_pos_ne_one hB₀_pos hne]
  have hC_zero : ‖(√A : ℂ) * ρc - (√(s₂ / σ₂₂) : ℂ) * ρhat‖ ^ 2 = 0 :=
    (div_eq_zero_iff.mp (by linarith :
      ‖(√A : ℂ) * ρc - (√(s₂ / σ₂₂) : ℂ) * ρhat‖ ^ 2 / (1 - ‖ρc‖ ^ 2) = 0)).resolve_right
      hd_c.ne'
  have hσ₁_eq : σ₁₁ = s₁ := ((div_eq_one_iff_eq h₁.ne').mp hA_eq).symm
  have hvec_eq : ρc = (√(s₂ / σ₂₂) : ℂ) * ρhat := by
    simpa [hA_eq] using sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hC_zero))
  have hv_sq : s₂ / σ₂₂ = 1 := by
    have hn_eq : ‖ρc‖ ^ 2 = (s₂ / σ₂₂) * ‖ρhat‖ ^ 2 := by
      rw [hvec_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (div_pos hs₂ h₂).le]
    linarith [(div_eq_one_iff_eq hd_c.ne').mp hB₀_eq]
  exact ⟨hσ₁_eq, ((div_eq_one_iff_eq h₂.ne').mp hv_sq).symm, by simpa [hv_sq] using hvec_eq⟩

/-! #### Asymptotic Covariance, Consistency, and $\sqrt{N}$-CLTs of `sampleComplexCorr` -/

/-- Asymptotic $2 \times 2$ real covariance matrix $\Sigma_{\mathrm{samp}}(L, \rho_c)$ of
$\sqrt{N}(\Phi_{\mathbb{C}}(\widehat{\rho}_N^{\mathrm{samp}}) - \Phi_{\mathbb{C}}(\rho_c))$. -/
noncomputable def sampleComplexCorrAsympCov (L : ℝ) (ρc : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ((1 - ‖ρc‖ ^ 2) / (2 * L)) •
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 - ρc.re ^ 2 else -(ρc.re * ρc.im))
      else (if j = 0 then -(ρc.re * ρc.im) else 1 - ρc.im ^ 2)

lemma sampleComplexCorrAsympCov_def (L : ℝ) (ρc : ℂ) :
    sampleComplexCorrAsympCov L ρc =
      ((1 - ‖ρc‖ ^ 2) / (2 * L)) •
        Matrix.of fun i j ↦
          if i = 0 then (if j = 0 then 1 - ρc.re ^ 2 else -(ρc.re * ρc.im))
          else (if j = 0 then -(ρc.re * ρc.im) else 1 - ρc.im ^ 2) := rfl

@[simp, grind =]
lemma sampleComplexCorrAsympCov_apply_zero_zero (L : ℝ) (ρc : ℂ) :
    sampleComplexCorrAsympCov L ρc 0 0 = (1 - ‖ρc‖ ^ 2) / (2 * L) * (1 - ρc.re ^ 2) := rfl

@[simp, grind =]
lemma sampleComplexCorrAsympCov_apply_zero_one (L : ℝ) (ρc : ℂ) :
    sampleComplexCorrAsympCov L ρc 0 1 = (1 - ‖ρc‖ ^ 2) / (2 * L) * -(ρc.re * ρc.im) := rfl

@[simp, grind =]
lemma sampleComplexCorrAsympCov_apply_one_zero (L : ℝ) (ρc : ℂ) :
    sampleComplexCorrAsympCov L ρc 1 0 = (1 - ‖ρc‖ ^ 2) / (2 * L) * -(ρc.re * ρc.im) := rfl

@[simp, grind =]
lemma sampleComplexCorrAsympCov_apply_one_one (L : ℝ) (ρc : ℂ) :
    sampleComplexCorrAsympCov L ρc 1 1 = (1 - ‖ρc‖ ^ 2) / (2 * L) * (1 - ρc.im ^ 2) := rfl

/-- Symmetry of `sampleComplexCorrAsympCov L ρc`. -/
theorem isSymm_sampleComplexCorrAsympCov (L : ℝ) (ρc : ℂ) :
    (sampleComplexCorrAsympCov L ρc).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma sampleComplexCorrAsympCov_quadForm (L : ℝ) (ρc : ℂ) (w : Fin 2 → ℝ) :
    star w ⬝ᵥ (sampleComplexCorrAsympCov L ρc *ᵥ w) =
      (1 - ‖ρc‖ ^ 2) / (2 * L) *
        ((1 - ‖ρc‖ ^ 2) * (w 0 ^ 2 + w 1 ^ 2) + (ρc.im * w 0 - ρc.re * w 1) ^ 2) := by
  have hn : ‖ρc‖ ^ 2 = ρc.re ^ 2 + ρc.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def,
    conj_trivial, sampleComplexCorrAsympCov_apply_zero_zero,
    sampleComplexCorrAsympCov_apply_zero_one, sampleComplexCorrAsympCov_apply_one_zero,
    sampleComplexCorrAsympCov_apply_one_one]
  rw [hn]; ring

/-- Positive definiteness of `sampleComplexCorrAsympCov L ρc` for $L > 0$ and
$\lVert \rho_c \rVert < 1$. -/
theorem posDef_sampleComplexCorrAsympCov {L : ℝ} (hL : 0 < L) {ρc : ℂ} (hρ : ‖ρc‖ < 1) :
    (sampleComplexCorrAsympCov L ρc).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    ((Matrix.isHermitian_iff_isSymm).mpr (isSymm_sampleComplexCorrAsympCov L ρc)) fun w hw ↦ ?_
  rw [sampleComplexCorrAsympCov_quadForm]
  have hd : 0 < 1 - ‖ρc‖ ^ 2 := by nlinarith [norm_nonneg ρc]
  have hw_pos : 0 < w 0 ^ 2 + w 1 ^ 2 := by
    by_contra! hle
    have h0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    have h1 : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    exact hw (by ext i; fin_cases i <;> assumption)
  have hinner : 0 < (1 - ‖ρc‖ ^ 2) * (w 0 ^ 2 + w 1 ^ 2) + (ρc.im * w 0 - ρc.re * w 1) ^ 2 :=
    add_pos_of_pos_of_nonneg (mul_pos hd hw_pos) (sq_nonneg _)
  exact mul_pos (div_pos hd (by positivity)) hinner

/-- Positive semidefiniteness of `sampleComplexCorrAsympCov L ρc` for $L \ge 0$ and
$\lVert \rho_c \rVert \le 1$. -/
theorem posSemidef_sampleComplexCorrAsympCov {L : ℝ} (hL : 0 ≤ L) {ρc : ℂ} (hρ : ‖ρc‖ ≤ 1) :
    (sampleComplexCorrAsympCov L ρc).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((Matrix.isHermitian_iff_isSymm).mpr (isSymm_sampleComplexCorrAsympCov L ρc)) fun w ↦ ?_
  rw [sampleComplexCorrAsympCov_quadForm]
  have hd : 0 ≤ 1 - ‖ρc‖ ^ 2 := by nlinarith [norm_nonneg ρc]
  rcases hL.eq_or_lt with rfl | hL_pos
  · simp
  · exact mul_nonneg (div_nonneg hd (by positivity))
      (add_nonneg (mul_nonneg hd (add_nonneg (sq_nonneg _) (sq_nonneg _))) (sq_nonneg _))

/-- Inverse coordinate map $\mathbb{R}^4 \to (\mathbb{R} \times \mathbb{R}) \times \mathbb{C}$
sending $(y_0, y_1, y_2, y_3)$ to $((y_0, y_1), y_2 + i y_3)$, left-inverse to
`wishart2CoordVec`. -/
def wishart2CoordInv (y : EuclideanSpace ℝ (Fin 4)) : (ℝ × ℝ) × ℂ :=
  ((y 0, y 1), ⟨y 2, y 3⟩)

lemma wishart2CoordInv_def (y : EuclideanSpace ℝ (Fin 4)) :
    wishart2CoordInv y = ((y 0, y 1), ⟨y 2, y 3⟩) := rfl

lemma wishart2CoordInv_wishart2CoordVec (x : (ℝ × ℝ) × ℂ) :
    wishart2CoordInv (wishart2CoordVec x) = x := by
  rcases x with ⟨⟨s₁, s₂⟩, ⟨u, v⟩⟩; rfl

private noncomputable def sampleCorrCoordMap (y : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 2) :=
  complexEuclideanEquiv (hermitianComplexCorr (wishart2CoordInv y))

private noncomputable def sampleCorrJacobian (σ₁₁ σ₂₂ : ℝ) (ρ₀ : ℂ) :
    Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then -ρ₀.re / (2 * σ₁₁)
      else if j = 1 then -ρ₀.re / (2 * σ₂₂)
      else if j = 2 then (√(σ₁₁ * σ₂₂))⁻¹
      else 0
    else
      if j = 0 then -ρ₀.im / (2 * σ₁₁)
      else if j = 1 then -ρ₀.im / (2 * σ₂₂)
      else if j = 2 then 0
      else (√(σ₁₁ * σ₂₂))⁻¹

private lemma hasFDerivAt_sampleCorrCoordMap {σ₁₁ σ₂₂ : ℝ} (h₁ : 0 < σ₁₁) (h₂ : 0 < σ₂₂)
    (ρ₀ : ℂ) :
    HasFDerivAt sampleCorrCoordMap
      (LinearMap.toContinuousLinearMap (sampleCorrJacobian σ₁₁ σ₂₂ ρ₀).toEuclideanLin)
      (wishart2CoordVec ((σ₁₁, σ₂₂), ((√(σ₁₁ * σ₂₂) : ℝ) : ℂ) * ρ₀)) := by
  let θ₀ := wishart2CoordVec ((σ₁₁, σ₂₂), ((√(σ₁₁ * σ₂₂) : ℝ) : ℂ) * ρ₀)
  let p0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let zProj : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        if i = 0 then EuclideanSpace.proj 2 else EuclideanSpace.proj 3)
  have hp0 : p0 θ₀ = σ₁₁ := rfl
  have hp1 : p1 θ₀ = σ₂₂ := rfl
  have hθ0 : θ₀.ofLp 0 = σ₁₁ := rfl
  have hθ1 : θ₀.ofLp 1 = σ₂₂ := rfl
  have hz_0 (v : EuclideanSpace ℝ (Fin 4)) : (zProj v).ofLp 0 = v.ofLp 2 := rfl
  have hz_1 (v : EuclideanSpace ℝ (Fin 4)) : (zProj v).ofLp 1 = v.ofLp 3 := rfl
  have hz0 : (zProj θ₀).ofLp 0 = √(σ₁₁ * σ₂₂) * ρ₀.re := by
    rw [hz_0]; change (((√(σ₁₁ * σ₂₂) : ℝ) : ℂ) * ρ₀).re = _; simp
  have hz1 : (zProj θ₀).ofLp 1 = √(σ₁₁ * σ₂₂) * ρ₀.im := by
    rw [hz_1]; change (((√(σ₁₁ * σ₂₂) : ℝ) : ℂ) * ρ₀).im = _; simp
  have hprod_ne : (⇑p0 * ⇑p1) θ₀ ≠ 0 := by change p0 θ₀ * p1 θ₀ ≠ 0; rw [hp0, hp1]; positivity
  have hsqrt_pos : 0 < √(σ₁₁ * σ₂₂) := Real.sqrt_pos.mpr (mul_pos h₁ h₂)
  have hsqrt_d := ((p0.hasFDerivAt (x := θ₀)).mul (p1.hasFDerivAt (x := θ₀))).sqrt hprod_ne
  have hsqrt_ne : √((⇑p0 * ⇑p1) θ₀) ≠ 0 := by
    change √(p0 θ₀ * p1 θ₀) ≠ 0; rw [hp0, hp1]; exact hsqrt_pos.ne'
  have hinv_d := (hasDerivAt_inv hsqrt_ne).comp_hasFDerivAt θ₀ hsqrt_d
  have hsmul_d := hinv_d.smul (zProj.hasFDerivAt (x := θ₀))
  have hev : sampleCorrCoordMap =ᶠ[𝓝 θ₀] fun y : EuclideanSpace ℝ (Fin 4) ↦
      ((Inv.inv ∘ fun z ↦ √((⇑p0 * ⇑p1) z)) y) • zProj y := by
    have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 4) | 0 < y 0 ∧ 0 < y 1} :=
      (isOpen_lt continuous_const p0.continuous).inter (isOpen_lt continuous_const p1.continuous)
    filter_upwards [hopen.mem_nhds ⟨h₁, h₂⟩] with y ⟨hy0, hy1⟩
    have hcorr : hermitianComplexCorr ((y.ofLp 0, y.ofLp 1), ⟨y.ofLp 2, y.ofLp 3⟩) =
        (⟨y.ofLp 2, y.ofLp 3⟩ : ℂ) / ((√(y.ofLp 0 * y.ofLp 1) : ℝ) : ℂ) :=
      hermitianComplexCorr_of_pos (x := ((y.ofLp 0, y.ofLp 1), ⟨y.ofLp 2, y.ofLp 3⟩)) hy0 hy1
    ext i; fin_cases i
    · change (hermitianComplexCorr ((y.ofLp 0, y.ofLp 1), ⟨y.ofLp 2, y.ofLp 3⟩)).re =
        (√(y.ofLp 0 * y.ofLp 1))⁻¹ * (zProj y).ofLp 0
      rw [hcorr, hz_0, Complex.div_ofReal_re]; ring
    · change (hermitianComplexCorr ((y.ofLp 0, y.ofLp 1), ⟨y.ofLp 2, y.ofLp 3⟩)).im =
        (√(y.ofLp 0 * y.ofLp 1))⁻¹ * (zProj y).ofLp 1
      rw [hcorr, hz_1, Complex.div_ofReal_im]; ring
  refine (hsmul_d.congr_of_eventuallyEq hev).congr_fderiv ?_
  ext h i
  have hsq : √(σ₁₁ * σ₂₂) ^ 2 = σ₁₁ * σ₂₂ := Real.sq_sqrt (mul_nonneg h₁.le h₂.le)
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Function.comp_apply, Pi.mul_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, sampleCorrJacobian,
      Matrix.of_apply, Fin.reduceEq, ↓reduceIte, hp0, hp1, EuclideanSpace.coe_proj, p0, p1]
    rw [hθ0, hθ1, hz0, hz_0, hsq]; field_simp [h₁.ne', h₂.ne', hsqrt_pos.ne']; ring
  · simp only [Fin.mk_one, Fin.isValue, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Function.comp_apply, Pi.mul_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, sampleCorrJacobian,
      Matrix.of_apply, Fin.reduceEq, ↓reduceIte, hp0, hp1, EuclideanSpace.coe_proj, p0, p1]
    rw [hθ0, hθ1, hz1, hz_1, hsq]; field_simp [h₁.ne', h₂.ne', hsqrt_pos.ne']; ring

private lemma sampleCorrJacobian_cov_eq {L σ₁₁ σ₂₂ : ℝ} (hL : 0 < L) (h₁ : 0 < σ₁₁)
    (h₂ : 0 < σ₂₂) (ρ₀ : ℂ) :
    sampleCorrJacobian σ₁₁ σ₂₂ ρ₀ *
        scaledComplexWishart2CovMatrix L (corrCovMatrix2 σ₁₁ σ₂₂ ρ₀) *
        (sampleCorrJacobian σ₁₁ σ₂₂ ρ₀).transpose =
      sampleComplexCorrAsympCov L ρ₀ := by
  obtain ⟨c00, c11, c01, c02, c03, c12, c13, c22, c33, c23⟩ :=
    scaledComplexWishart2CovMatrix_corrCovMatrix2 h₁.le h₂.le L ρ₀
  have hsymm := isSymm_scaledComplexWishart2CovMatrix L (corrCovMatrix2 σ₁₁ σ₂₂ ρ₀)
  have c10 := (hsymm.apply 0 1).trans c01
  have c20 := (hsymm.apply 0 2).trans c02
  have c30 := (hsymm.apply 0 3).trans c03
  have c21 := (hsymm.apply 1 2).trans c12
  have c31 := (hsymm.apply 1 3).trans c13
  have c32 := (hsymm.apply 2 3).trans c23
  have hsqrt_ne : √(σ₁₁ * σ₂₂) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos h₁ h₂)).ne'
  have hsq : √(σ₁₁ * σ₂₂) ^ 2 = σ₁₁ * σ₂₂ := Real.sq_sqrt (mul_nonneg h₁.le h₂.le)
  have hnorm : ‖ρ₀‖ ^ 2 = ρ₀.re ^ 2 + ρ₀.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_four, c00, c01, c02, c03, c10, c11, c12, c13, c20, c21, c22, c23, c30, c31,
        c32, c33, sampleComplexCorrAsympCov_apply_zero_zero,
        sampleComplexCorrAsympCov_apply_zero_one, sampleComplexCorrAsympCov_apply_one_zero,
        sampleComplexCorrAsympCov_apply_one_one, sampleCorrJacobian, Matrix.of_apply,
        Fin.reduceEq, ↓reduceIte]
      rw [hnorm]; field_simp [hL.ne', h₁.ne', h₂.ne', hsqrt_ne]
      ring_nf; rw [hsq]; ring

private lemma aemeasurable_sampleCorrCoordMap {J : Type*} {N : J → ℕ} {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) (i : J) :
    let _ : IsProbabilityMeasure (scaledComplexWishart2Measure L S) :=
      isProbabilityMeasure_scaledComplexWishart2Measure hL hS
    AEMeasurable (fun ω : Fin (N i) → (ℝ × ℝ) × ℂ ↦
        sampleCorrCoordMap (wishart2CoordVec (wishart2SampleMean ω)))
      (Measure.pi fun _ : Fin (N i) ↦ scaledComplexWishart2Measure L S) := by
  have heq : (fun ω : Fin (N i) → (ℝ × ℝ) × ℂ ↦
        sampleCorrCoordMap (wishart2CoordVec (wishart2SampleMean ω))) =
      fun ω ↦ complexEuclideanEquiv (sampleComplexCorr ω) := by
    funext ω; rw [sampleCorrCoordMap, wishart2CoordInv_wishart2CoordVec, sampleComplexCorr_def]
  rw [heq]
  exact (complexEuclideanEquiv.continuous.measurable.comp measurable_sampleComplexCorr).aemeasurable

/-- **2D $\sqrt{N}$-CLT for `sampleComplexCorr` across the full open unit disk** (including
$\rho_0 = 0$): for $L > 1$, $\sigma_{11}, \sigma_{22} > 0$, $\lVert \rho_0 \rVert < 1$, and
$N_i \to \infty$, $\sqrt{N_i}\,\Phi_{\mathbb{C}}(\widehat{\rho}_{N_i}^{\mathrm{samp}} - \rho_0)$
converges in distribution to `multivariateGaussian 0 (sampleComplexCorrAsympCov L ρ₀)`. -/
theorem tendstoInDistribution_sqrt_smul_sampleComplexCorr_sub
    {J : Type*} {l : Filter J} [l.IsCountablyGenerated] {N : J → ℕ} (hN : Tendsto N l atTop)
    {L σ₁₁ σ₂₂ : ℝ} (hL : 1 < L) (h₁ : 0 < σ₁₁) (h₂ : 0 < σ₂₂) {ρ₀ : ℂ} (hρ : ‖ρ₀‖ < 1) :
    let _ : IsProbabilityMeasure (scaledComplexWishart2Measure L (corrCovMatrix2 σ₁₁ σ₂₂ ρ₀)) :=
      isProbabilityMeasure_scaledComplexWishart2Measure hL
        ((posDef_corrCovMatrix2_iff σ₁₁ σ₂₂ ρ₀).mpr ⟨h₁, h₂, hρ⟩)
    TendstoInDistribution
      (fun i (ω : Fin (N i) → (ℝ × ℝ) × ℂ) ↦
        √(N i : ℝ) • complexEuclideanEquiv (sampleComplexCorr ω - ρ₀))
      l (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun i ↦ Measure.pi fun _ : Fin (N i) ↦
        scaledComplexWishart2Measure L (corrCovMatrix2 σ₁₁ σ₂₂ ρ₀))
      (multivariateGaussian 0 (sampleComplexCorrAsympCov L ρ₀)) := by
  let S := corrCovMatrix2 σ₁₁ σ₂₂ ρ₀
  have hS : S.PosDef := (posDef_corrCovMatrix2_iff σ₁₁ σ₂₂ ρ₀).mpr ⟨h₁, h₂, hρ⟩
  let _ : IsProbabilityMeasure (scaledComplexWishart2Measure L S) :=
    isProbabilityMeasure_scaledComplexWishart2Measure hL hS
  let θ₀ := wishart2CoordVec ((σ₁₁, σ₂₂), ((√(σ₁₁ * σ₂₂) : ℝ) : ℂ) * ρ₀)
  have hθ₀_eq : wishart2CoordVec (((S 0 0).re, (S 1 1).re), S 0 1) = θ₀ := by
    simp [S, θ₀, corrCovMatrix2_apply_zero_zero, corrCovMatrix2_apply_one_one,
      corrCovMatrix2_apply_zero_one]
  have hclt4 : TendstoInDistribution
      (fun i (ω : Fin (N i) → (ℝ × ℝ) × ℂ) ↦
        √(N i : ℝ) • (wishart2CoordVec (wishart2SampleMean ω) - θ₀))
      l (id : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (fun i ↦ Measure.pi fun _ : Fin (N i) ↦ scaledComplexWishart2Measure L S)
      (multivariateGaussian 0 (scaledComplexWishart2CovMatrix L S)) :=
    hθ₀_eq ▸ tendstoInDistribution_sqrt_smul_wishart2SampleMean_sub hN hL hS
  have hr : Tendsto (fun i ↦ √(N i : ℝ)) l atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hcov_psd : (scaledComplexWishart2CovMatrix L S).PosSemidef :=
    posSemidef_scaledComplexWishart2CovMatrix (by linarith) hS
  have hg := hasFDerivAt_sampleCorrCoordMap h₁ h₂ ρ₀
  have hJac := sampleCorrJacobian_cov_eq (by linarith : 0 < L) h₁ h₂ ρ₀
  have hW : HasLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (multivariateGaussian 0
        (sampleCorrJacobian σ₁₁ σ₂₂ ρ₀ * scaledComplexWishart2CovMatrix L S *
          (sampleCorrJacobian σ₁₁ σ₂₂ ρ₀).transpose))
      (multivariateGaussian 0 (sampleComplexCorrAsympCov L ρ₀)) := by
    dsimp only [S]; rw [hJac]; exact HasLaw.id
  have hdelta := tendstoInDistribution_smul_sub_multivariateGaussian_toEuclideanLin
    (S := scaledComplexWishart2CovMatrix L S) (D := sampleCorrJacobian σ₁₁ σ₂₂ ρ₀)
    (g := sampleCorrCoordMap) (W := id) hcov_psd hr hclt4 HasLaw.id
    (aemeasurable_sampleCorrCoordMap hL hS) hg hW
  refine hdelta.congr (fun i ↦ .of_forall fun ω ↦ ?_) (.of_forall fun _ ↦ rfl)
  have hg_θ₀ : sampleCorrCoordMap θ₀ = complexEuclideanEquiv ρ₀ := by
    have hne : (((√(σ₁₁ * σ₂₂) : ℝ) : ℂ)) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos h₁ h₂)).ne'
    dsimp only [θ₀]
    rw [sampleCorrCoordMap, wishart2CoordInv_wishart2CoordVec,
      hermitianComplexCorr_of_pos (x := ((σ₁₁, σ₂₂), ((√(σ₁₁ * σ₂₂) : ℝ) : ℂ) * ρ₀)) h₁ h₂]
    dsimp only
    rw [mul_div_cancel_left₀ _ hne]
  have hgy : sampleCorrCoordMap (wishart2CoordVec (wishart2SampleMean ω)) =
      complexEuclideanEquiv (sampleComplexCorr ω) := by
    rw [sampleCorrCoordMap, wishart2CoordInv_wishart2CoordVec, sampleComplexCorr_def]
  rw [hgy, hg_θ₀, ← map_sub]

/-- **Consistency in probability of `sampleComplexCorr`**: under
`(scaledComplexWishart2Measure L (corrCovMatrix2 σ₁₁ σ₂₂ ρ₀))^(N i)`,
`sampleComplexCorr` converges in probability to `ρ₀`. -/
theorem tendsto_measureReal_norm_sampleComplexCorr_sub_ge
    {J : Type*} {l : Filter J} [l.IsCountablyGenerated] {N : J → ℕ} (hN : Tendsto N l atTop)
    {L σ₁₁ σ₂₂ : ℝ} (hL : 1 < L) (h₁ : 0 < σ₁₁) (h₂ : 0 < σ₂₂) {ρ₀ : ℂ} (hρ : ‖ρ₀‖ < 1)
    {ε : ℝ} (hε : 0 < ε) :
    let _ : IsProbabilityMeasure (scaledComplexWishart2Measure L (corrCovMatrix2 σ₁₁ σ₂₂ ρ₀)) :=
      isProbabilityMeasure_scaledComplexWishart2Measure hL
        ((posDef_corrCovMatrix2_iff σ₁₁ σ₂₂ ρ₀).mpr ⟨h₁, h₂, hρ⟩)
    Tendsto (fun i ↦
      (Measure.pi fun _ : Fin (N i) ↦
        scaledComplexWishart2Measure L (corrCovMatrix2 σ₁₁ σ₂₂ ρ₀)).real
        {ω | ε ≤ ‖sampleComplexCorr ω - ρ₀‖}) l (𝓝 0) := by
  let _ : IsProbabilityMeasure (scaledComplexWishart2Measure L (corrCovMatrix2 σ₁₁ σ₂₂ ρ₀)) :=
    isProbabilityMeasure_scaledComplexWishart2Measure hL
      ((posDef_corrCovMatrix2_iff σ₁₁ σ₂₂ ρ₀).mpr ⟨h₁, h₂, hρ⟩)
  have hr : Tendsto (fun i ↦ √(N i : ℝ)) l atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hclt := tendstoInDistribution_sqrt_smul_sampleComplexCorr_sub hN hL h₁ h₂ hρ
  have hclt' : TendstoInDistribution
      (fun i (ω : Fin (N i) → (ℝ × ℝ) × ℂ) ↦
        √(N i : ℝ) • (complexEuclideanEquiv (sampleComplexCorr ω) - complexEuclideanEquiv ρ₀))
      l (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun i ↦ Measure.pi fun _ : Fin (N i) ↦
        scaledComplexWishart2Measure L (corrCovMatrix2 σ₁₁ σ₂₂ ρ₀))
      (multivariateGaussian 0 (sampleComplexCorrAsympCov L ρ₀)) :=
    hclt.congr (fun _ ↦ .of_forall fun _ ↦ by rw [map_sub]) (.of_forall fun _ ↦ rfl)
  have hprob := tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul hr hclt' hε
  refine hprob.congr fun i ↦ congrArg _ ?_
  ext ω
  simp only [Set.mem_ofPred_eq, ← map_sub, LinearIsometryEquiv.norm_map]

/-- **Radial modulus $\sqrt{N}$-CLT for `sampleComplexCorr`**: when $L > 1$,
$\sigma_{11}, \sigma_{22} > 0$, $0 < \lVert \rho_0 \rVert < 1$, and $N_i \to \infty$,
$\sqrt{N_i}(\lVert \widehat{\rho}_{N_i}^{\mathrm{samp}} \rVert - \lVert \rho_0 \rVert)$ converges
in distribution to $\mathcal{N}(0, (1 - \lVert \rho_0 \rVert^2)^2 / (2 L))$. -/
theorem tendstoInDistribution_sqrt_mul_norm_sampleComplexCorr_sub
    {J : Type*} {l : Filter J} [l.IsCountablyGenerated] {N : J → ℕ} (hN : Tendsto N l atTop)
    {L σ₁₁ σ₂₂ : ℝ} (hL : 1 < L) (h₁ : 0 < σ₁₁) (h₂ : 0 < σ₂₂) {ρ₀ : ℂ}
    (hρ_pos : 0 < ‖ρ₀‖) (hρ : ‖ρ₀‖ < 1) :
    let _ : IsProbabilityMeasure (scaledComplexWishart2Measure L (corrCovMatrix2 σ₁₁ σ₂₂ ρ₀)) :=
      isProbabilityMeasure_scaledComplexWishart2Measure hL
        ((posDef_corrCovMatrix2_iff σ₁₁ σ₂₂ ρ₀).mpr ⟨h₁, h₂, hρ⟩)
    let v : ℝ≥0 := NNReal.mk ((1 - ‖ρ₀‖ ^ 2) ^ 2 / (2 * L))
      (div_nonneg (sq_nonneg _) (by linarith))
    let _ : IsProbabilityMeasure (gaussianReal 0 v) := instIsProbabilityMeasureGaussianReal 0 v
    TendstoInDistribution
      (fun i (ω : Fin (N i) → (ℝ × ℝ) × ℂ) ↦ √(N i : ℝ) * (‖sampleComplexCorr ω‖ - ‖ρ₀‖))
      l (id : ℝ → ℝ)
      (fun i ↦ Measure.pi fun _ : Fin (N i) ↦
        scaledComplexWishart2Measure L (corrCovMatrix2 σ₁₁ σ₂₂ ρ₀))
      (gaussianReal 0 v) := by
  let S := corrCovMatrix2 σ₁₁ σ₂₂ ρ₀
  have hS : S.PosDef := (posDef_corrCovMatrix2_iff σ₁₁ σ₂₂ ρ₀).mpr ⟨h₁, h₂, hρ⟩
  let _ : IsProbabilityMeasure (scaledComplexWishart2Measure L S) :=
    isProbabilityMeasure_scaledComplexWishart2Measure hL hS
  let v : ℝ≥0 := NNReal.mk ((1 - ‖ρ₀‖ ^ 2) ^ 2 / (2 * L))
    (div_nonneg (sq_nonneg _) (by linarith))
  let _ : IsProbabilityMeasure (gaussianReal 0 v) := instIsProbabilityMeasureGaussianReal 0 v
  have hclt2 := tendstoInDistribution_sqrt_smul_sampleComplexCorr_sub hN hL h₁ h₂ hρ
  have hr : Tendsto (fun i ↦ √(N i : ℝ)) l atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  let u₀ : EuclideanSpace ℝ (Fin 2) := complexEuclideanEquiv ρ₀
  have hu₀_norm : ‖u₀‖ = ‖ρ₀‖ := complexEuclideanEquiv.norm_map ρ₀
  have hsq_d := (hasStrictFDerivAt_norm_sq u₀).hasFDerivAt
  have hgrad_norm : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖)
      (innerSL ℝ (‖u₀‖⁻¹ • u₀)) u₀ := by
    have hsq_ne : ‖u₀‖ ^ 2 ≠ 0 := (sq_pos_of_pos (hu₀_norm ▸ hρ_pos)).ne'
    have hsqrt := HasFDerivAt.sqrt hsq_d hsq_ne
    refine (hsqrt.congr_of_eventuallyEq
      (.of_forall fun x ↦ (Real.sqrt_sq (norm_nonneg x)).symm)).congr_fderiv ?_
    ext h
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_smul_left]
    rw [Real.sqrt_sq (norm_nonneg u₀)]; ring
  have hclt_base : TendstoInDistribution
      (fun i (ω : Fin (N i) → (ℝ × ℝ) × ℂ) ↦
        √(N i : ℝ) • (complexEuclideanEquiv (sampleComplexCorr ω) - u₀))
      l (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun i ↦ Measure.pi fun _ : Fin (N i) ↦ scaledComplexWishart2Measure L S)
      (multivariateGaussian 0 (sampleComplexCorrAsympCov L ρ₀)) :=
    hclt2.congr (fun _ ↦ .of_forall fun _ ↦ by rw [map_sub]) (.of_forall fun _ ↦ rfl)
  let g_grad := ‖u₀‖⁻¹ • u₀
  let v_rad : ℝ≥0 := ⟨g_grad.ofLp ⬝ᵥ (sampleComplexCorrAsympCov L ρ₀).mulVec g_grad.ofLp,
    (posSemidef_sampleComplexCorrAsympCov (by linarith) hρ.le).dotProduct_mulVec_nonneg _⟩
  let _ : IsProbabilityMeasure (gaussianReal 0 v_rad) :=
    instIsProbabilityMeasureGaussianReal 0 v_rad
  have hv_eq : v_rad = v := by
    apply NNReal.coe_injective
    change g_grad.ofLp ⬝ᵥ (sampleComplexCorrAsympCov L ρ₀).mulVec g_grad.ofLp =
      (1 - ‖ρ₀‖ ^ 2) ^ 2 / (2 * L)
    have hg0 : g_grad 0 = ρ₀.re / ‖ρ₀‖ := by
      change ‖u₀‖⁻¹ * u₀ 0 = ρ₀.re / ‖ρ₀‖; rw [hu₀_norm]; simp [u₀, div_eq_inv_mul]
    have hg1 : g_grad 1 = ρ₀.im / ‖ρ₀‖ := by
      change ‖u₀‖⁻¹ * u₀ 1 = ρ₀.im / ‖ρ₀‖; rw [hu₀_norm]; simp [u₀, div_eq_inv_mul]
    have hqf := sampleComplexCorrAsympCov_quadForm L ρ₀ g_grad.ofLp
    have hstar : star g_grad.ofLp ⬝ᵥ (sampleComplexCorrAsympCov L ρ₀ *ᵥ g_grad.ofLp) =
        g_grad.ofLp ⬝ᵥ (sampleComplexCorrAsympCov L ρ₀).mulVec g_grad.ofLp := rfl
    rw [← hstar, hqf, hg0, hg1]
    have hn : ‖ρ₀‖ ^ 2 = ρ₀.re ^ 2 + ρ₀.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hLpos : (0 : ℝ) < L := by linarith
    field_simp [hLpos.ne', hρ_pos.ne']; nlinarith [hn]
  have hW : HasLaw (id : ℝ → ℝ) (gaussianReal 0 v_rad) (gaussianReal 0 v) := hv_eq ▸ HasLaw.id
  have hdelta := tendstoInDistribution_smul_sub_gaussianReal_of_hasFDerivAt
    (S := sampleComplexCorrAsympCov L ρ₀) (grad := g_grad)
    (g := fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) (W := id)
    (posSemidef_sampleComplexCorrAsympCov (by linarith) hρ.le) hr hclt_base HasLaw.id
    (fun _ ↦ ((continuous_norm.comp complexEuclideanEquiv.continuous).measurable.comp
      measurable_sampleComplexCorr).aemeasurable) hgrad_norm hW
  refine hdelta.congr (fun _ ↦ .of_forall fun _ ↦ ?_) (.of_forall fun _ ↦ rfl)
  dsimp only; rw [complexEuclideanEquiv.norm_map, hu₀_norm]

end ProbabilityTheory
end
