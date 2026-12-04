module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Uniform

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Vanilla and Stratified Monte Carlo Integral Estimators

Reusable Monte Carlo integration and variance analysis infrastructure on general measure
spaces and real intervals:

1. **Vanilla uniform Monte Carlo estimator**: `PaperLib.Quadrature.vanillaMCEstimator`, algebraic
   APIs, conditioned uniform measure identity `PaperLib.Quadrature.cond_volume_eq_ofReal_inv_smul`,
   $L^2$-transfer `PaperLib.Quadrature.memLp_restrict_iff_memLp_comp_isUniform`, unbiasedness
   (`PaperLib.Quadrature.integral_vanillaMCEstimator`), and exact variance formulas
   (`PaperLib.Quadrature.variance_vanillaMCEstimator_eq_mul_variance`,
   `PaperLib.Quadrature.variance_vanillaMCEstimator`).
2. **Stratified Monte Carlo estimator and affine interval pullback**:
   `PaperLib.Quadrature.setIntegral_iUnion_partition`,
   `PaperLib.Quadrature.intervalIntegral_affine_pullback_symm`,
   `PaperLib.Quadrature.integral_Ioo_affine_pullback`,
   `PaperLib.Quadrature.stratifiedMCEstimator`, unbiasedness and variance additivity for general
   independent stratum estimators (`PaperLib.Quadrature.integral_sum_stratified`,
   `PaperLib.Quadrature.variance_sum_of_pairwise_indepFun`,
   `PaperLib.Quadrature.variance_sum_of_iIndepFun`), and concrete stratified Monte Carlo formulas
   (`PaperLib.Quadrature.integral_stratifiedMCEstimator`,
   `PaperLib.Quadrature.variance_stratifiedMCEstimator`,
   `PaperLib.Quadrature.variance_stratifiedMCEstimator_eq_sum`).
3. **Product-space Monte Carlo witness**:
   `PaperLib.Quadrature.vanillaMC_unitInterval_witness_integral` and
   `PaperLib.Quadrature.vanillaMC_unitInterval_witness_variance` on $(0, 1)^N$.

## Main definitions

- `PaperLib.Quadrature.vanillaMCEstimator`, `PaperLib.Quadrature.stratifiedMCEstimator`.

## Main results

- `PaperLib.Quadrature.cond_volume_eq_ofReal_inv_smul`,
  `PaperLib.Quadrature.memLp_restrict_iff_memLp_comp_isUniform`,
  `PaperLib.Quadrature.integrable_vanillaMCEstimator`,
  `PaperLib.Quadrature.integral_vanillaMCEstimator`,
  `PaperLib.Quadrature.memLp_vanillaMCEstimator`,
  `PaperLib.Quadrature.variance_vanillaMCEstimator_eq_mul_variance`,
  `PaperLib.Quadrature.variance_vanillaMCEstimator`.
- `PaperLib.Quadrature.setIntegral_iUnion_partition`,
  `PaperLib.Quadrature.intervalIntegral_affine_pullback_symm`,
  `PaperLib.Quadrature.integral_Ioo_affine_pullback`,
  `PaperLib.Quadrature.integral_sum_stratified`,
  `PaperLib.Quadrature.variance_sum_of_pairwise_indepFun`,
  `PaperLib.Quadrature.variance_sum_of_iIndepFun`,
  `PaperLib.Quadrature.integral_stratifiedMCEstimator`,
  `PaperLib.Quadrature.variance_stratifiedMCEstimator`,
  `PaperLib.Quadrature.variance_stratifiedMCEstimator_eq_sum`.
- `PaperLib.Quadrature.vanillaMC_unitInterval_witness_integral`,
  `PaperLib.Quadrature.vanillaMC_unitInterval_witness_variance`.

## References

- P. Glasserman, *Monte Carlo Methods in Financial Engineering*, Springer (2003),
  doi:10.1007/978-0-387-21617-1.
- S. Asmussen and P. W. Glynn, *Stochastic Simulation: Algorithms and Analysis*, Springer (2007),
  doi:10.1007/978-0-387-69033-9.
- P. J. Davis and P. Rabinowitz, *Methods of Numerical Integration*, 2nd ed., Academic Press (1984),
  doi:10.1016/c2013-0-10566-1.
- R. E. Caflisch, *Monte Carlo and quasi-Monte Carlo methods*, Acta Numer. **7** (1998), 1–49,
  doi:10.1017/s0962492900002804.
- S. Haber, *Stochastic quadrature formulas*, Math. Comp. **23** (1969), 751–764,
  doi:10.1090/s0025-5718-1969-0260139-1.
-/

public section

noncomputable section

namespace PaperLib.Quadrature

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

/-! ### Vanilla Uniform Monte Carlo Estimator -/

section VanillaMC

/-- The $N$-sample vanilla Monte Carlo integral estimator of $\int_s L$ using samples
$X_0, \dots, X_{N-1}$: $\frac{\mathrm{vol}(s)}{N} \sum_{i = 0}^{N - 1} L(X_i(\omega))$. -/
def vanillaMCEstimator {E Ω : Type*} [MeasureSpace E] {N : ℕ} (s : Set E) (L : E → ℝ)
    (X : Fin N → Ω → E) (ω : Ω) : ℝ :=
  (volume.real s / N) * ∑ i : Fin N, L (X i ω)

theorem vanillaMCEstimator_def {E Ω : Type*} [MeasureSpace E] {N : ℕ} (s : Set E) (L : E → ℝ)
    (X : Fin N → Ω → E) (ω : Ω) :
    vanillaMCEstimator s L X ω = (volume.real s / N) * ∑ i : Fin N, L (X i ω) := by rfl

@[simp] theorem vanillaMCEstimator_zero_samples {E Ω : Type*} [MeasureSpace E] (s : Set E)
    (L : E → ℝ) (X : Fin 0 → Ω → E) (ω : Ω) :
    vanillaMCEstimator s L X ω = 0 := by simp [vanillaMCEstimator_def]

@[simp] theorem vanillaMCEstimator_zero {E Ω : Type*} [MeasureSpace E] {N : ℕ} (s : Set E)
    (X : Fin N → Ω → E) (ω : Ω) :
    vanillaMCEstimator s (0 : E → ℝ) X ω = 0 := by simp [vanillaMCEstimator_def]

@[simp] theorem vanillaMCEstimator_const {E Ω : Type*} [MeasureSpace E] {N : ℕ} (hN : 1 ≤ N)
    (s : Set E) (c : ℝ) (X : Fin N → Ω → E) (ω : Ω) :
    vanillaMCEstimator s (fun _ ↦ c) X ω = volume.real s * c := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [vanillaMCEstimator_def, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp [hN0]

theorem vanillaMCEstimator_add {E Ω : Type*} [MeasureSpace E] {N : ℕ} (s : Set E)
    (L₁ L₂ : E → ℝ) (X : Fin N → Ω → E) (ω : Ω) :
    vanillaMCEstimator s (fun x ↦ L₁ x + L₂ x) X ω =
      vanillaMCEstimator s L₁ X ω + vanillaMCEstimator s L₂ X ω := by
  simp only [vanillaMCEstimator_def, Finset.sum_add_distrib, mul_add]

theorem vanillaMCEstimator_smul {E Ω : Type*} [MeasureSpace E] {N : ℕ} (s : Set E)
    (c : ℝ) (L : E → ℝ) (X : Fin N → Ω → E) (ω : Ω) :
    vanillaMCEstimator s (fun x ↦ c * L x) X ω = c * vanillaMCEstimator s L X ω := by
  simp only [vanillaMCEstimator_def, ← Finset.mul_sum]; ring

/-- On a set $s$ with $0 < \mathrm{vol}(s) < \infty$, the conditioned uniform measure `volume[|s]`
equals `ENNReal.ofReal (volume.real s)⁻¹ • volume.restrict s`. -/
theorem cond_volume_eq_ofReal_inv_smul {E : Type*} [MeasureSpace E] {s : Set E}
    (hs0 : 0 < volume s) (hst : volume s < ⊤) :
    volume[|s] = ENNReal.ofReal (volume.real s)⁻¹ • volume.restrict s := by
  rw [ProbabilityTheory.cond, Measure.real, ENNReal.ofReal_inv_of_pos
    (ENNReal.toReal_pos hs0.ne' hst.ne), ENNReal.ofReal_toReal hst.ne]

/-- Equivalence between `MemLp L 2 (volume.restrict s)` and `MemLp (L ∘ X) 2 P` for a uniform
random variable $X$ on $s$ with $0 < \mathrm{vol}(s) < \infty$, assuming $L$ is a.e. strongly
measurable on $s$. -/
theorem memLp_restrict_iff_memLp_comp_isUniform {E Ω : Type*} [MeasureSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} {s : Set E} (hs0 : 0 < volume s) (hst : volume s < ⊤) {L : E → ℝ}
    (hLm : AEStronglyMeasurable L (volume.restrict s)) {X : Ω → E}
    (hX : pdf.IsUniform X s P) :
    MemLp L 2 (volume.restrict s) ↔ MemLp (L ∘ X) 2 P := by
  have hm_cond : AEStronglyMeasurable L volume[|s] := hLm.smul_measure (volume s)⁻¹
  constructor
  · exact fun hL ↦ hX.memLp_comp (hL.smul_measure (ENNReal.inv_ne_top.mpr hs0.ne'))
  · intro hLX
    have hcond : MemLp L 2 volume[|s] := by
      rw [← hX.map_eq, memLp_map_measure_iff (hX.map_eq ▸ hm_cond) hX.aemeasurable]
      exact hLX
    have hsm : volume s • volume[|s] = volume.restrict s := by
      rw [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel hs0.ne' hst.ne, one_smul]
    simpa only [hsm] using hcond.smul_measure hst.ne

/-- The vanilla Monte Carlo estimator is $P$-integrable whenever $L$ is integrable on $s$
with $0 < \mathrm{vol}(s)$ and every $X_i$ is uniform on $s$. -/
theorem integrable_vanillaMCEstimator {E Ω : Type*} [MeasureSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} {s : Set E} (hs0 : 0 < volume s) {L : E → ℝ}
    (hL : IntegrableOn L s volume) {X : Fin N → Ω → E} (hX : ∀ i, pdf.IsUniform (X i) s P) :
    Integrable (vanillaMCEstimator s L X) P := by
  have hLc : Integrable L volume[|s] := hL.smul_measure (ENNReal.inv_ne_top.mpr hs0.ne')
  exact (integrable_finsetSum _ fun i _ ↦ (hX i).integrable_fun_comp hLc).const_mul _

/-- **Unbiasedness of vanilla Monte Carlo**: for $N \ge 1$ uniform samples $X_i$ on $s$ with
$0 < \mathrm{vol}(s) < \infty$ and $L \in L^1(s)$,
$\mathbb{E}_{P}[\widehat{I}_N(s, L; X)] = \int_s L$. -/
theorem integral_vanillaMCEstimator {E Ω : Type*} [MeasureSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} (hN : 1 ≤ N) {s : Set E} (hs0 : 0 < volume s) (hst : volume s < ⊤)
    {L : E → ℝ} (hL : IntegrableOn L s volume) {X : Fin N → Ω → E}
    (hX : ∀ i, pdf.IsUniform (X i) s P) :
    ∫ ω, vanillaMCEstimator s L X ω ∂P = ∫ x in s, L x := by
  have hLc : Integrable L volume[|s] := hL.smul_measure (ENNReal.inv_ne_top.mpr hs0.ne')
  have hvol_ne : volume.real s ≠ 0 := (ENNReal.toReal_pos hs0.ne' hst.ne).ne'
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm (i : Fin N) : ∫ ω, L (X i ω) ∂P = (volume.real s)⁻¹ * ∫ x in s, L x := by
    change P[L ∘ X i] = _
    rw [(hX i).integral_comp hLc.aestronglyMeasurable, ProbabilityTheory.cond,
      integral_smul_measure, ENNReal.toReal_inv, Measure.real, smul_eq_mul]
  simp only [vanillaMCEstimator_def, integral_const_mul,
    integral_finsetSum _ fun i _ ↦ (hX i).integrable_fun_comp hLc, hterm, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul]
  field_simp [hvol_ne, hN0]

/-- Square-integrability of `vanillaMCEstimator` under `MemLp L 2 (volume.restrict s)`. -/
theorem memLp_vanillaMCEstimator {E Ω : Type*} [MeasureSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} {s : Set E} (hs0 : 0 < volume s) {L : E → ℝ}
    (hL : MemLp L 2 (volume.restrict s)) {X : Fin N → Ω → E}
    (hX : ∀ i, pdf.IsUniform (X i) s P) :
    MemLp (vanillaMCEstimator s L X) 2 P := by
  have hLc : MemLp L 2 volume[|s] := hL.smul_measure (ENNReal.inv_ne_top.mpr hs0.ne')
  have heq : vanillaMCEstimator s L X = (volume.real s / N) • ∑ i : Fin N, (L ∘ X i) := by
    ext ω; simp [vanillaMCEstimator_def, Finset.sum_apply]
  rw [heq]
  exact (memLp_finsetSum' _ fun i _ ↦ (hX i).memLp_comp hLc).const_smul _

/-- **Variance of vanilla Monte Carlo (in terms of single-sample variance)**:
$\mathrm{Var}_{P}[\widehat{I}_N(s, L; X)] = \frac{\mathrm{vol}(s)^2}{N}
\mathrm{Var}_{P}[L \circ X_0]$. -/
theorem variance_vanillaMCEstimator_eq_mul_variance {E Ω : Type*} [MeasureSpace E]
    [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ} [NeZero N] {s : Set E} (hs0 : 0 < volume s)
    (hst : volume s < ⊤) {L : E → ℝ} {X : Fin N → Ω → E} (hX : ∀ i, pdf.IsUniform (X i) s P)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hL : MemLp L 2 (volume.restrict s)) :
    Var[vanillaMCEstimator s L X; P] = (volume.real s) ^ 2 / N * Var[L ∘ X 0; P] := by
  have hLc : MemLp L 2 volume[|s] := hL.smul_measure (ENNReal.inv_ne_top.mpr hs0.ne')
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hcomp_indep : Set.Pairwise (↑(Finset.univ : Finset (Fin N)))
      fun i j ↦ (L ∘ X i) ⟂ᵢ[P] (L ∘ X j) := by
    intro i _ j _ hij
    exact (hindep hij).comp₀ (hX i).aemeasurable (hX j).aemeasurable
      ((hX i).map_eq ▸ hLc.aestronglyMeasurable.aemeasurable)
      ((hX j).map_eq ▸ hLc.aestronglyMeasurable.aemeasurable)
  have hvar_i (i : Fin N) : Var[L ∘ X i; P] = Var[L ∘ X 0; P] := by
    have hpi (j : Fin N) : Var[L ∘ X j; P] = Var[L; volume[|s]] := by
      rw [← (hX j).map_eq, variance_map ((hX j).map_eq ▸ hLc.aestronglyMeasurable.aemeasurable)
        (hX j).aemeasurable]
    rw [hpi i, hpi 0]
  have hfun : vanillaMCEstimator s L X =
      fun ω ↦ (volume.real s / N) * (∑ i : Fin N, (L ∘ X i)) ω := by
    ext ω; simp [vanillaMCEstimator_def, Finset.sum_apply]
  have hvol_fin : 0 < volume.real s := ENNReal.toReal_pos hs0.ne' hst.ne
  rw [hfun, variance_const_mul, IndepFun.variance_sum (fun i _ ↦ (hX i).memLp_comp hLc)
    hcomp_indep]
  simp_rw [hvar_i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp [hN0, hvol_fin.ne']

/-- **Variance of vanilla Monte Carlo (closed-form integral identity)**:
$\mathrm{Var}_{P}[\widehat{I}_N(s, L; X)] = \frac{\mathrm{vol}(s)}{N} \int_s L^2 -
\frac{1}{N} \left(\int_s L\right)^2$. -/
theorem variance_vanillaMCEstimator {E Ω : Type*} [MeasureSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} (hN : 1 ≤ N) {s : Set E} (hs0 : 0 < volume s) (hst : volume s < ⊤)
    {L : E → ℝ} {X : Fin N → Ω → E} (hX : ∀ i, pdf.IsUniform (X i) s P)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hL : MemLp L 2 (volume.restrict s)) :
    Var[vanillaMCEstimator s L X; P] =
      (volume.real s / N) * (∫ x in s, (L x) ^ 2) - (1 / (N : ℝ)) * (∫ x in s, L x) ^ 2 := by
  have : NeZero N := ⟨by omega⟩
  have hLc : MemLp L 2 volume[|s] := hL.smul_measure (ENNReal.inv_ne_top.mpr hs0.ne')
  have hprob_cond : IsProbabilityMeasure volume[|s] :=
    cond_isProbabilityMeasure_of_finite hs0.ne' hst.ne
  have hvar0 : Var[L ∘ X 0; P] = Var[L; volume[|s]] := by
    rw [← (hX 0).map_eq, variance_map ((hX 0).map_eq ▸ hLc.aestronglyMeasurable.aemeasurable)
      (hX 0).aemeasurable]
  rw [variance_vanillaMCEstimator_eq_mul_variance hs0 hst hX hindep hL, hvar0,
    variance_eq_sub hLc]
  have hint2 : ∫ x, (L ^ 2) x ∂volume[|s] = (volume.real s)⁻¹ * ∫ x in s, (L x) ^ 2 := by
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, Measure.real,
      smul_eq_mul]
    simp [Pi.pow_apply]
  have hint1 : ∫ x, L x ∂volume[|s] = (volume.real s)⁻¹ * ∫ x in s, L x := by
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, Measure.real,
      smul_eq_mul]
  have hvol_ne : volume.real s ≠ 0 := (ENNReal.toReal_pos hs0.ne' hst.ne).ne'
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hint2, hint1]
  field_simp [hvol_ne, hN0]

end VanillaMC

/-! ### Stratified Monte Carlo Estimator and Affine Pullback -/

section StratifiedMC

/-- Exact integral decomposition over a finite pairwise disjoint measurable partition
$s = \bigcup_k I_k$. -/
theorem setIntegral_iUnion_partition {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {ι : Type*} [Fintype ι] {I : ι → Set E} {s : Set E} (hs : s = ⋃ k, I k)
    (hmeas : ∀ k, MeasurableSet (I k)) (hdisj : Pairwise fun k₁ k₂ ↦ Disjoint (I k₁) (I k₂))
    {L : E → ℝ} (hL : IntegrableOn L s μ) :
    ∫ x in s, L x ∂μ = ∑ k, ∫ x in I k, L x ∂μ := by
  subst hs
  rw [integral_iUnion hmeas hdisj hL, tsum_fintype]

/-- Affine pullback of any interval integral $\int_a^b L(x)\,dx$ onto $[-1, 1]$. -/
theorem intervalIntegral_affine_pullback_symm (a b : ℝ) (L : ℝ → ℝ) :
    ∫ x in a..b, L x =
      ((b - a) / 2) * ∫ y in (-1 : ℝ)..1, L (((b - a) / 2) * y + (a + b) / 2) := by
  have h := intervalIntegral.smul_integral_comp_mul_add (a := (-1 : ℝ)) (b := 1) L
    ((b - a) / 2) ((a + b) / 2)
  have hleft : ((b - a) / 2) * (-1 : ℝ) + (a + b) / 2 = a := by ring
  have hright : ((b - a) / 2) * (1 : ℝ) + (a + b) / 2 = b := by ring
  rw [hleft, hright, smul_eq_mul] at h
  exact h.symm

/-- Affine pullback of the set integral on `Ioo a b` ($a \le b$) onto the reference interval
`Ioo (-1) 1`: $\int_{(a, b)} L(x)\,dx = \frac{b - a}{2} \int_{(-1, 1)} L(\frac{b - a}{2} y +
\frac{a + b}{2})\,dy$. -/
theorem integral_Ioo_affine_pullback {a b : ℝ} (hab : a ≤ b) (L : ℝ → ℝ) :
    ∫ x in Ioo a b, L x =
      ((b - a) / 2) * ∫ y in Ioo (-1) 1, L (((b - a) / 2) * y + (a + b) / 2) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral_affine_pullback_symm a b L,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo]

/-- The stratified Monte Carlo estimator summing per-stratum vanilla Monte Carlo estimators over
all strata $k$. -/
def stratifiedMCEstimator {E Ω ι : Type*} [MeasureSpace E] [Fintype ι] (I : ι → Set E)
    (N : ι → ℕ) (L : E → ℝ) (X : ∀ k, Fin (N k) → Ω → E) (ω : Ω) : ℝ :=
  ∑ k, vanillaMCEstimator (I k) L (X k) ω

theorem stratifiedMCEstimator_def {E Ω ι : Type*} [MeasureSpace E] [Fintype ι] (I : ι → Set E)
    (N : ι → ℕ) (L : E → ℝ) (X : ∀ k, Fin (N k) → Ω → E) (ω : Ω) :
    stratifiedMCEstimator I N L X ω = ∑ k, vanillaMCEstimator (I k) L (X k) ω := by rfl

@[simp] theorem stratifiedMCEstimator_zero {E Ω ι : Type*} [MeasureSpace E] [Fintype ι]
    (I : ι → Set E) (N : ι → ℕ) (X : ∀ k, Fin (N k) → Ω → E) (ω : Ω) :
    stratifiedMCEstimator I N (0 : E → ℝ) X ω = 0 := by simp [stratifiedMCEstimator_def]

theorem stratifiedMCEstimator_add {E Ω ι : Type*} [MeasureSpace E] [Fintype ι]
    (I : ι → Set E) (N : ι → ℕ) (L₁ L₂ : E → ℝ) (X : ∀ k, Fin (N k) → Ω → E) (ω : Ω) :
    stratifiedMCEstimator I N (fun x ↦ L₁ x + L₂ x) X ω =
      stratifiedMCEstimator I N L₁ X ω + stratifiedMCEstimator I N L₂ X ω := by
  simp only [stratifiedMCEstimator_def, vanillaMCEstimator_add, Finset.sum_add_distrib]

theorem stratifiedMCEstimator_smul {E Ω ι : Type*} [MeasureSpace E] [Fintype ι]
    (I : ι → Set E) (N : ι → ℕ) (c : ℝ) (L : E → ℝ) (X : ∀ k, Fin (N k) → Ω → E) (ω : Ω) :
    stratifiedMCEstimator I N (fun x ↦ c * L x) X ω = c * stratifiedMCEstimator I N L X ω := by
  simp only [stratifiedMCEstimator_def, vanillaMCEstimator_smul, Finset.mul_sum]

/-- **Unbiasedness of general stratified estimators**: if each per-stratum integrable estimator
`est k` has expectation $\int_{I_k} L$ over a disjoint measurable partition $s = \bigcup_k I_k$,
then their sum is unbiased for $\int_s L$. -/
theorem integral_sum_stratified {E Ω ι : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    {μ : Measure E} {P : Measure Ω} [Fintype ι] {I : ι → Set E} {s : Set E}
    (hs : s = ⋃ k, I k) (hmeas : ∀ k, MeasurableSet (I k))
    (hdisj : Pairwise fun k₁ k₂ ↦ Disjoint (I k₁) (I k₂))
    {L : E → ℝ} (hL : IntegrableOn L s μ) {est : ι → Ω → ℝ}
    (hint : ∀ k, Integrable (est k) P) (hunbiased : ∀ k, ∫ ω, est k ω ∂P = ∫ x in I k, L x ∂μ) :
    ∫ ω, ∑ k, est k ω ∂P = ∫ x in s, L x ∂μ := by
  rw [integral_finsetSum _ fun k _ ↦ hint k]
  simp_rw [hunbiased]
  exact (setIntegral_iUnion_partition μ hs hmeas hdisj hL).symm

/-- **Variance additivity under pairwise independence**: for pairwise independent $L^2(P)$
estimators `est k`, $\mathrm{Var}_{P}[\sum_k \mathrm{est}_k] =
\sum_k \mathrm{Var}_{P}[\mathrm{est}_k]$. -/
theorem variance_sum_of_pairwise_indepFun {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] {est : ι → Ω → ℝ} (hL2 : ∀ k, MemLp (est k) 2 P)
    (hindep : Pairwise fun k₁ k₂ ↦ IndepFun (est k₁) (est k₂) P) :
    Var[fun ω ↦ ∑ k, est k ω; P] = ∑ k, Var[est k; P] := by
  have heq : (fun ω ↦ ∑ k, est k ω) = ∑ k, est k := by ext ω; simp [Finset.sum_apply]
  rw [heq]
  exact IndepFun.variance_sum (fun k _ ↦ hL2 k) (fun _ _ _ _ hk ↦ hindep hk)

/-- **Variance additivity under mutual independence (`iIndepFun`)**: for mutually independent
$L^2(P)$ estimators `est k`, $\mathrm{Var}_{P}[\sum_k \mathrm{est}_k] =
\sum_k \mathrm{Var}_{P}[\mathrm{est}_k]$. -/
theorem variance_sum_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] {est : ι → Ω → ℝ} (hL2 : ∀ k, MemLp (est k) 2 P)
    (hindep : iIndepFun est P) :
    Var[fun ω ↦ ∑ k, est k ω; P] = ∑ k, Var[est k; P] :=
  variance_sum_of_pairwise_indepFun hL2 fun _ _ hij ↦ hindep.indepFun hij

/-- **Unbiasedness of `stratifiedMCEstimator`** over a finite disjoint measurable partition
$s = \bigcup_k I_k$. -/
theorem integral_stratifiedMCEstimator {E Ω ι : Type*} [MeasureSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] {I : ι → Set E} {s : Set E} (hs : s = ⋃ k, I k)
    (hmeas : ∀ k, MeasurableSet (I k)) (hdisj : Pairwise fun k₁ k₂ ↦ Disjoint (I k₁) (I k₂))
    (hvol : ∀ k, 0 < volume (I k) ∧ volume (I k) < ⊤) {N : ι → ℕ} (hN : ∀ k, 1 ≤ N k)
    {L : E → ℝ} (hL : IntegrableOn L s volume) {X : ∀ k, Fin (N k) → Ω → E}
    (hX : ∀ k i, pdf.IsUniform (X k i) (I k) P) :
    ∫ ω, stratifiedMCEstimator I N L X ω ∂P = ∫ x in s, L x := by
  have hLk (k : ι) : IntegrableOn L (I k) volume := hL.mono_set (hs ▸ subset_iUnion I k)
  exact integral_sum_stratified hs hmeas hdisj hL
    (fun k ↦ integrable_vanillaMCEstimator (hvol k).1 (hLk k) (hX k))
    (fun k ↦ integral_vanillaMCEstimator (hN k) (hvol k).1 (hvol k).2 (hLk k) (hX k))

private lemma indepFun_stratified_blocks {E Ω ι : Type*} [MeasureSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} {I : ι → Set E} {N : ι → ℕ} {L : E → ℝ}
    (hL_meas : ∀ k, AEStronglyMeasurable L (volume.restrict (I k)))
    {X : ∀ k, Fin (N k) → Ω → E} (hX : ∀ k i, pdf.IsUniform (X k i) (I k) P)
    (hindep : iIndepFun (fun (p : Σ k, Fin (N k)) ω ↦ X p.1 p.2 ω) P) :
    Pairwise fun k₁ k₂ ↦
      IndepFun (vanillaMCEstimator (I k₁) L (X k₁)) (vanillaMCEstimator (I k₂) L (X k₂)) P := by
  classical
  intro k₁ k₂ hne
  let mkEmb (k : ι) : Fin (N k) ↪ (Σ j, Fin (N j)) :=
    ⟨fun i ↦ ⟨k, i⟩, fun _ _ h ↦ by cases h; rfl⟩
  let S₁ : Finset (Σ k, Fin (N k)) := Finset.univ.map (mkEmb k₁)
  let S₂ : Finset (Σ k, Fin (N k)) := Finset.univ.map (mkEmb k₂)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [S₁, S₂, mkEmb, Finset.mem_map, Finset.mem_univ, true_and] at hp₁ hp₂
    rcases hp₁ with ⟨_, rfl⟩
    rcases hp₂ with ⟨_, hj⟩
    exact hne (congrArg Sigma.fst hj).symm
  have hind_blocks := hindep.indepFun_finset₀ S₁ S₂ hdisj fun p ↦ (hX p.1 p.2).aemeasurable
  let blockFn (k : ι) (S : Finset (Σ j, Fin (N j)))
      (hS : ∀ i : Fin (N k), (⟨k, i⟩ : Σ j, Fin (N j)) ∈ S) (f : S → E) : ℝ :=
    (volume.real (I k) / N k) * ∑ i : Fin (N k), L (f ⟨⟨k, i⟩, hS i⟩)
  have hS₁ : ∀ i, (⟨k₁, i⟩ : Σ j, Fin (N j)) ∈ S₁ :=
    fun i ↦ Finset.mem_map.2 ⟨i, Finset.mem_univ i, rfl⟩
  have hS₂ : ∀ i, (⟨k₂, i⟩ : Σ j, Fin (N j)) ∈ S₂ :=
    fun i ↦ Finset.mem_map.2 ⟨i, Finset.mem_univ i, rfl⟩
  have hae (S : Finset (Σ j, Fin (N j))) :
      AEMeasurable (fun ω (p : S) ↦ X p.1.1 p.1.2 ω) P :=
    aemeasurable_pi_iff.2 fun p ↦ (hX p.1.1 p.1.2).aemeasurable
  have hφ (k : ι) (S : Finset (Σ j, Fin (N j)))
      (hS : ∀ i : Fin (N k), (⟨k, i⟩ : Σ j, Fin (N j)) ∈ S) :
      AEMeasurable (blockFn k S hS) (P.map fun ω (p : S) ↦ X p.1.1 p.1.2 ω) := by
    change AEMeasurable (fun f : S → E ↦
      (volume.real (I k) / N k) * ∑ i : Fin (N k), L (f ⟨⟨k, i⟩, hS i⟩)) _
    refine AEMeasurable.const_mul (Finset.aemeasurable_fun_sum _ fun i _ ↦ ?_) _
    let ev : (S → E) → E := fun f ↦ f ⟨⟨k, i⟩, hS i⟩
    have hev : Measurable ev := measurable_pi_apply _
    have hmap : Measure.map ev (P.map fun ω (p : S) ↦ X p.1.1 p.1.2 ω) = volume[|I k] := by
      rw [AEMeasurable.map_map_of_aemeasurable hev.aemeasurable (hae S)]; exact (hX k i).map_eq
    have hL_cond : AEMeasurable L volume[|I k] := (hL_meas k).aemeasurable.smul_measure _
    exact (hmap ▸ hL_cond).comp_measurable hev
  exact hind_blocks.comp₀ (hae S₁) (hae S₂) (hφ k₁ S₁ hS₁) (hφ k₂ S₂ hS₂)

/-- **Variance decomposition of `stratifiedMCEstimator`** across strata under mutual
independence of all samples across all strata. -/
theorem variance_stratifiedMCEstimator {E Ω ι : Type*} [MeasureSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] {I : ι → Set E} (hvol : ∀ k, 0 < volume (I k))
    {N : ι → ℕ} {L : E → ℝ} (hL : ∀ k, MemLp L 2 (volume.restrict (I k)))
    {X : ∀ k, Fin (N k) → Ω → E} (hX : ∀ k i, pdf.IsUniform (X k i) (I k) P)
    (hindep : iIndepFun (fun (p : Σ k, Fin (N k)) ω ↦ X p.1 p.2 ω) P) :
    Var[stratifiedMCEstimator I N L X; P] = ∑ k, Var[vanillaMCEstimator (I k) L (X k); P] :=
  variance_sum_of_pairwise_indepFun
    (fun k ↦ memLp_vanillaMCEstimator (hvol k) (hL k) (hX k))
    (indepFun_stratified_blocks (fun k ↦ (hL k).aestronglyMeasurable) hX hindep)

/-- **Closed-form variance of `stratifiedMCEstimator`**:
$\mathrm{Var}_{P}[\widehat{I}_{\mathrm{strat}}] = \sum_k \bigl(\frac{\mathrm{vol}(I_k)}
{N_k} \int_{I_k} L^2 - \frac{1}{N_k}(\int_{I_k} L)^2\bigr)$. -/
theorem variance_stratifiedMCEstimator_eq_sum {E Ω ι : Type*} [MeasureSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] {I : ι → Set E}
    (hvol : ∀ k, 0 < volume (I k) ∧ volume (I k) < ⊤) {N : ι → ℕ} (hN : ∀ k, 1 ≤ N k)
    {L : E → ℝ} (hL : ∀ k, MemLp L 2 (volume.restrict (I k)))
    {X : ∀ k, Fin (N k) → Ω → E} (hX : ∀ k i, pdf.IsUniform (X k i) (I k) P)
    (hindep : iIndepFun (fun (p : Σ k, Fin (N k)) ω ↦ X p.1 p.2 ω) P) :
    Var[stratifiedMCEstimator I N L X; P] =
      ∑ k, ((volume.real (I k) / N k) * (∫ x in I k, (L x) ^ 2) -
        (1 / (N k : ℝ)) * (∫ x in I k, L x) ^ 2) := by
  rw [variance_stratifiedMCEstimator (fun k ↦ (hvol k).1) hL hX hindep]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine variance_vanillaMCEstimator (hN k) (hvol k).1 (hvol k).2 (hX k) ?_ (hL k)
  intro i j hij
  exact hindep.indepFun (i := ⟨k, i⟩) (j := ⟨k, j⟩)
    (fun h ↦ hij (eq_of_heq (Sigma.ext_iff.mp h).2))

end StratifiedMC

/-! ### Product-Space Monte Carlo Witness -/

section Witnesses

/-- **Product-space vanilla Monte Carlo expectation witness** on $(0, 1)^N$ ($N \ge 1$):
$\mathbb{E}[\widehat{I}_N((0, 1), \mathrm{id}; \omega \mapsto \omega)] = 1/2$. -/
theorem vanillaMC_unitInterval_witness_integral {N : ℕ} (hN : 1 ≤ N) :
    let P : Measure (Fin N → ℝ) := Measure.pi fun _ ↦ volume[|Ioo (0 : ℝ) 1]
    ∫ ω, vanillaMCEstimator (Ioo (0 : ℝ) 1) id (fun i ω ↦ ω i) ω ∂P = 1 / 2 := by
  intro P
  have hvol0 : (0 : ℝ≥0∞) < volume (Ioo (0 : ℝ) 1) := by simp
  have hvolt : volume (Ioo (0 : ℝ) 1) < ⊤ := by simp
  have hprob : IsProbabilityMeasure (volume[|Ioo (0 : ℝ) 1]) :=
    cond_isProbabilityMeasure_of_finite hvol0.ne' hvolt.ne
  have hX (i : Fin N) : pdf.IsUniform (fun ω : Fin N → ℝ ↦ ω i) (Ioo (0 : ℝ) 1) P :=
    (measurePreserving_eval (fun _ : Fin N ↦ volume[|Ioo (0 : ℝ) 1]) i).hasLaw
  have hL : IntegrableOn id (Ioo (0 : ℝ) 1) volume :=
    continuous_id.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [integral_vanillaMCEstimator hN hvol0 hvolt hL hX, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  simp only [id_eq, integral_id]; norm_num

/-- **Product-space vanilla Monte Carlo variance witness** on $(0, 1)^N$ ($N \ge 1$):
$\mathrm{Var}[\widehat{I}_N((0, 1), \mathrm{id}; \omega \mapsto \omega)] = \frac{1}{12 N}$. -/
theorem vanillaMC_unitInterval_witness_variance {N : ℕ} (hN : 1 ≤ N) :
    let P : Measure (Fin N → ℝ) := Measure.pi fun _ ↦ volume[|Ioo (0 : ℝ) 1]
    Var[vanillaMCEstimator (Ioo (0 : ℝ) 1) id (fun i ω ↦ ω i); P] = 1 / (12 * (N : ℝ)) := by
  intro P
  have hvol0 : (0 : ℝ≥0∞) < volume (Ioo (0 : ℝ) 1) := by simp
  have hvolt : volume (Ioo (0 : ℝ) 1) < ⊤ := by simp
  have hprob : IsProbabilityMeasure (volume[|Ioo (0 : ℝ) 1]) :=
    cond_isProbabilityMeasure_of_finite hvol0.ne' hvolt.ne
  have hX (i : Fin N) : pdf.IsUniform (fun ω : Fin N → ℝ ↦ ω i) (Ioo (0 : ℝ) 1) P :=
    (measurePreserving_eval (fun _ : Fin N ↦ volume[|Ioo (0 : ℝ) 1]) i).hasLaw
  have hindep : Pairwise fun i j ↦
      IndepFun (fun ω : Fin N → ℝ ↦ ω i) (fun ω : Fin N → ℝ ↦ ω j) P := by
    have hi := iIndepFun_pi (μ := fun _ : Fin N ↦ volume[|Ioo (0 : ℝ) 1])
      (X := fun _ x ↦ x) (fun _ ↦ aemeasurable_id)
    intro i j hij; exact hi.indepFun hij
  have hL : MemLp (id : ℝ → ℝ) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2
      (((continuous_id.pow 2).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self)
  rw [variance_vanillaMCEstimator hN hvol0 hvolt hX hindep hL]
  have hvol_real : volume.real (Ioo (0 : ℝ) 1) = 1 := by simp [Measure.real]
  have hint1 : ∫ x in Ioo (0 : ℝ) 1, id x = 1 / 2 := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    simp only [id_eq, integral_id]; norm_num
  have hint2 : ∫ x in Ioo (0 : ℝ) 1, (id x) ^ 2 = 1 / 3 := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    simp only [id_eq, integral_pow]; norm_num
  rw [hvol_real, hint1, hint2]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hN0]; ring

end Witnesses

end PaperLib.Quadrature
