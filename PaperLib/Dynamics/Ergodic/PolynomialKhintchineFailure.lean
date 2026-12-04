module

public import PaperLib.Analysis.LectureErgodicTransformations.Mixing
public import PaperLib.Combinatorics.IPSet.NormDivergent
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

import PaperLib.Analysis.LectureErgodicTransformations.MeanDecorrelation
import PaperLib.Analysis.LectureErgodicTransformations.ProductMixing
import PaperLib.Dynamics.Ergodic.KroneckerSigmaAlgebra.KhintchineRecurrence
import PaperLib.Dynamics.Ergodic.PolynomialSpectralMeasure
import PaperLib.Dynamics.Ergodic.SkewShiftMixing
import PaperLib.Dynamics.NilfactorGowers.HostKraCube
import PaperLib.NumberTheory.Equidistribution.MvPolynomialWeyl
import PaperLib.Probability.Ergodic.BilateralGaussianSpectral
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Probability.Independence.InfinitePi

/-!
# Failure of Polynomial Khintchine Recurrence Along $\mathrm{IP}_0^*$ Sets

While Khintchine's recurrence theorem guarantees that for every invertible probability-preserving
system $(X, \mathcal{B}, \mu, T)$, measurable set $A \in \mathcal{B}$, and $\varepsilon > 0$, the
linear large-return set $\{n \in \mathbb{Z} \mid \mu(A \cap T^{-n} A) > \mu(A)^2 - \varepsilon\}$
is an integer $\Delta_r^*$ (hence $\mathrm{IP}_0^*$) set, and Bergelson--Host--Kra established the
corresponding $\mathrm{IP}^*$ phenomenon along polynomials $p \in \mathbb{Z}[x]$ with $p(0) = 0$
for ergodic systems (up to the nilfactor), Zelada proved that strengthening $\mathrm{IP}^*$ to
$\mathrm{IP}_0^*$ fails dramatically for every integer polynomial of degree $\ge 2$, even within
the class of weakly mixing systems where the asymptotic correlation floor is $\mu(A)^2$.

This module develops:

1. **Uniform integer Cesàro decorrelation for ergodic and weakly mixing automorphisms**:
   `MeasureTheory.tendsto_uniform_cesaro_zpow_of_ergodic`,
   `MeasureTheory.IsWeaklyMixing.tendsto_uniform_cesaro_zpow`, and the equivalence
   `MeasureTheory.MeasurePreserving.isWeaklyMixing_iff_uniform_cesaro_zpow` characterizing weak
   mixing of an invertible probability-preserving transformation by uniform integer Cesàro
   convergence of $|\mu(A \cap T^{-n} B) - \mu(A)\mu(B)|$ over intervals $(M, N] \cap \mathbb{Z}$
   as $N - M \to \infty$.
2. **Zelada's polynomial $\mathrm{IP}_0^*$ Khintchine failure theorem and multivariate lifting**:
   - `MeasureTheory.zelada_not_ip0Star_poly_khintchine`: for every $p \in \mathbb{Z}[x]$ with
     $p(0) = 0$ and $\deg(p) > 1$, there exist a probability space $(X, \mu)$, a weakly mixing
     measurable automorphism $T : X \simeq_{\mathrm{m}} X$, a measurable set $A$ with
     $\mu(A) = 1/2$, and $\varepsilon > 0$ such that
     $\{n \in \mathbb{Z} \mid \mu(A)^2 - \varepsilon < \mu(A \cap T^{-p(n)} A)\}$ is not
     $\mathrm{IP}_0^*$.
   - `MeasureTheory.zelada_exists_ip0Set_le_poly_khintchine`: dual $\mathrm{IP}_0$-set witness
     $\Gamma \subseteq \mathbb{Z}$ on which $\mu(A \cap T^{-p(n)} A) \le \mu(A)^2 - \varepsilon$.
   - `MeasureTheory.zelada_not_ip0Star_mvPolynomial_khintchine` and
     `MeasureTheory.zelada_exists_ip0Set_le_mvPolynomial_khintchine`: multivariate lifting to
     $p \in \mathbb{Z}[x_0, \dots, x_{d-1}]$ with $p(0) = 0$ and $\deg(p) > 1$ via degree-preserving
     integral ray restrictions and injective $\mathbb{Z} \hookrightarrow \mathbb{Z}^d$ transport of
     $\mathrm{IP}_0$ sets.
3. **Hypothesis-sharpness and boundary theorems under standard Lean axioms**:
   - `MeasureTheory.isIP0Star_poly_khintchine_of_natDegree_le_one`,
     `MeasureTheory.not_exists_poly_khintchine_failure_of_natDegree_le_one`, and
     `MeasureTheory.isIP0Star_mvPolynomial_khintchine_of_totalDegree_le_one`: when $\deg(p) \le 1$
     and $p(0) = 0$, the polynomial return-time set is universally $\mathrm{IP}_0^*$ for *every*
     probability-preserving automorphism $T$, measurable $A$, and $\varepsilon > 0$, proving
     sharpness of the degree bound $\deg(p) > 1$.
   - `MeasureTheory.exists_isWeaklyMixing_not_ip0Star_eps_zero` and
     `MeasureTheory.exists_isWeaklyMixing_not_ip0Star_mvPolynomial_eps_zero`: at the boundary
     $\varepsilon = 0$, the bilateral fair Bernoulli shift witnesses failure of $\mathrm{IP}_0^*$
     unconditionally for every nonzero polynomial $p$ with $p(0) = 0$ (including $\deg(p) = 1$).

## Main declarations

- `MeasureTheory.tendsto_uniform_cesaro_zpow_of_ergodic`,
  `MeasureTheory.IsWeaklyMixing.tendsto_uniform_cesaro_zpow`,
  `MeasureTheory.MeasurePreserving.isWeaklyMixing_iff_uniform_cesaro_zpow`.
- `MeasureTheory.zelada_not_ip0Star_poly_khintchine`,
  `MeasureTheory.zelada_exists_ip0Set_le_poly_khintchine`,
  `MeasureTheory.zelada_not_ip0Star_mvPolynomial_khintchine`,
  `MeasureTheory.zelada_exists_ip0Set_le_mvPolynomial_khintchine`.
- `MeasureTheory.isIP0Star_poly_khintchine_of_natDegree_le_one`,
  `MeasureTheory.not_exists_poly_khintchine_failure_of_natDegree_le_one`,
  `MeasureTheory.isIP0Star_mvPolynomial_khintchine_of_totalDegree_le_one`,
  `MeasureTheory.exists_isWeaklyMixing_not_ip0Star_eps_zero`,
  `MeasureTheory.exists_isWeaklyMixing_not_ip0Star_mvPolynomial_eps_zero`.

## References

- R. Zelada, *Failure of Khintchine-type results along the polynomial image of $\mathrm{IP}_0$
  sets*, Discrete Contin. Dyn. Syst. **44** (2024), no. 5, 1475–1494, Theorem A.
- V. Bergelson, H. Furstenberg, and R. McCutcheon, *IP-sets and polynomial recurrence*, Ergodic
  Theory Dynam. Systems **16** (1996), no. 5, 963–974.
-/

public section

open Filter Finset Function Set
open scoped BigOperators ENNReal Topology

namespace MeasureTheory

universe u

/-! ### 1. Uniform integer Cesàro decorrelation for ergodic and weakly mixing automorphisms -/

section UniformCesaro

private lemma prodCongr_zpow_apply {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (m : ℤ)
    (p : X × X) :
    ((T.prodCongr T).toEquiv ^ m) p = ((T.toEquiv ^ m) p.1, (T.toEquiv ^ m) p.2) := by
  let diagHom : Equiv.Perm X →* Equiv.Perm (X × X) :=
    { toFun := fun e ↦ Equiv.prodCongr e e
      map_one' := by ext ⟨x, y⟩ <;> rfl
      map_mul' := fun e₁ e₂ ↦ by ext ⟨x, y⟩ <;> rfl }
  have hmap : (T.prodCongr T).toEquiv ^ m = diagHom (T.toEquiv ^ m) :=
    (map_zpow diagHom T.toEquiv m).symm
  rw [hmap]
  rfl

private lemma integrable_comp_mp {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : X → X}
    (hS : MeasurePreserving S μ μ) {g : X → ℝ} (hg : Integrable g μ) :
    Integrable (fun x ↦ g (S x)) μ :=
  memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hg).comp_measurePreserving hS)

/-- **Uniform integer Cesàro convergence for ergodic automorphisms**: if `T : X ≃ᵐ X` is ergodic
with respect to a probability measure `μ`, then for all measurable sets `A, B ⊆ X`, the two-sided
interval averages `(N - M)⁻¹ ∑_{n ∈ Ioc M N} μ.real (A ∩ (T.toEquiv ^ (-n)) ⁻¹' B)` converge to
`μ.real A * μ.real B` uniformly over `M, N : ℤ` as `N - M → ∞`. -/
theorem tendsto_uniform_cesaro_zpow_of_ergodic {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X ≃ᵐ X} (hT : Ergodic (⇑T) μ) {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ M N : ℤ, (K : ℤ) ≤ N - M →
      |((N - M : ℝ)⁻¹ * ∑ n ∈ Finset.Ioc M N,
          μ.real (A ∩ (T.toEquiv ^ (-n)) ⁻¹' B)) - μ.real A * μ.real B| < ε := by
  let f : X → ℝ := B.indicator fun _ ↦ (1 : ℝ)
  have hf : Integrable f μ := (integrable_const (1 : ℝ)).indicator hB
  have hf_nonneg : ∀ y : X, 0 ≤ f y := fun y ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
  have havg_f : ⨍ y, f y ∂μ = μ.real B := by
    rw [average_eq_integral, integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one]
  have hlim := hT.tendsto_integral_abs_birkhoffAverage_sub_average hf
  rw [havg_f, Metric.tendsto_atTop] at hlim
  obtain ⟨K₀, hK₀⟩ := hlim ε hε
  refine ⟨max K₀ 1, le_max_right K₀ 1, fun M N hMN ↦ ?_⟩
  set k : ℕ := (N - M).toNat
  have hk_ge_K₀ : K₀ ≤ k := by omega
  have hk_pos : 1 ≤ k := by omega
  have hk_coe : (k : ℤ) = N - M := Int.toNat_of_nonneg (by omega)
  have hIoc : Finset.Ioc M N = (Finset.range k).image fun j : ℕ ↦ N - (j : ℤ) := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun hn ↦ ⟨(N - n).toNat,
        Int.ofNat_lt.mp
          (by rw [Int.toNat_of_nonneg (sub_nonneg.mpr hn.2), hk_coe]; linarith [hn.1]),
        by rw [Int.toNat_of_nonneg (sub_nonneg.mpr hn.2)]; ring⟩,
      fun ⟨j, hj, hjn⟩ ↦ ⟨by linarith [(Nat.cast_lt (α := ℤ)).mpr hj, hk_coe, hjn],
        by linarith [Nat.cast_nonneg (α := ℤ) j, hjn]⟩⟩
  let S : X → X := ⇑(T.toEquiv ^ (-N))
  have hS : MeasurePreserving S μ μ :=
    measurePreserving_zpow_of_measurableEquiv hT.toMeasurePreserving (-N)
  have hterm : ∀ j : ℕ, μ.real (A ∩ (T.toEquiv ^ (-(N - (j : ℤ)))) ⁻¹' B) =
      ∫ x, A.indicator (fun _ ↦ (1 : ℝ)) x * f ((⇑T)^[j] (S x)) ∂μ := fun j ↦ by
    have hzpow : ∀ x : X, (T.toEquiv ^ (-(N - (j : ℤ)))) x = (⇑T)^[j] (S x) := fun x ↦ by
      have hsub : -(N - (j : ℤ)) = (j : ℤ) + (-N) := by omega
      rw [hsub, zpow_add, Equiv.Perm.mul_apply, zpow_natCast_apply]
    have hind : (fun x ↦ A.indicator (fun _ ↦ (1 : ℝ)) x * f ((⇑T)^[j] (S x))) =
        (A ∩ (T.toEquiv ^ (-(N - (j : ℤ)))) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) := by
      ext x
      dsimp only [f]
      rw [← hzpow x]
      simp only [neg_sub]
      by_cases hxA : x ∈ A
      · by_cases hxB : (T.toEquiv ^ ((j : ℤ) - N)) x ∈ B <;> simp [hxA, hxB]
      · simp [hxA]
    have hm : MeasurableSet (A ∩ (T.toEquiv ^ (-(N - (j : ℤ)))) ⁻¹' B) :=
      hA.inter (hB.preimage (measurable_zpow_measurableEquiv T (-(N - (j : ℤ)))))
    rw [hind, integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one]
  have hbirk_eq : birkhoffAverage ℝ (⇑T) f k =
      fun y ↦ (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, f ((⇑T)^[j] y) := by
    ext y
    simp [birkhoffAverage, birkhoffSum]
  have hbirk_nonneg : ∀ y : X, 0 ≤ birkhoffAverage ℝ (⇑T) f k y := fun y ↦ by
    rw [hbirk_eq]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k))
      (Finset.sum_nonneg fun j _ ↦ hf_nonneg ((⇑T)^[j] y))
  have hbirk_meas : Measurable (birkhoffAverage ℝ (⇑T) f k) := by
    rw [hbirk_eq]
    refine measurable_const.mul (Finset.measurable_sum (Finset.range k) fun j _ ↦ ?_)
    exact (measurable_const.indicator hB).comp (T.measurable.iterate j)
  have hbirk_int_y : Integrable (birkhoffAverage ℝ (⇑T) f k) μ := by
    rw [hbirk_eq]
    exact (integrable_finsetSum (Finset.range k) fun j _ ↦
      integrable_comp_mp (hT.toMeasurePreserving.iterate j) hf).const_mul _
  have hbirk_int : Integrable (fun x ↦ A.indicator (fun _ ↦ (1 : ℝ)) x *
      birkhoffAverage ℝ (⇑T) f k (S x)) μ := by
    refine (integrable_comp_mp hS hbirk_int_y).mono'
      ((measurable_const.indicator hA).mul (hbirk_meas.comp hS.measurable)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    by_cases hxA : x ∈ A
    · simp [hxA, abs_of_nonneg (hbirk_nonneg (S x))]
    · simp [hxA, hbirk_nonneg (S x)]
  have hsum_int : ((N - M : ℝ)⁻¹ * ∑ n ∈ Finset.Ioc M N,
      μ.real (A ∩ (T.toEquiv ^ (-n)) ⁻¹' B)) =
      ∫ x, A.indicator (fun _ ↦ (1 : ℝ)) x * birkhoffAverage ℝ (⇑T) f k (S x) ∂μ := by
    rw [hIoc, Finset.sum_image (fun _ _ _ _ h ↦ by omega),
      show (N - M : ℝ) = (k : ℝ) by exact_mod_cast hk_coe.symm]
    simp_rw [hterm]
    have hint_j : ∀ j ∈ Finset.range k,
        Integrable (fun x ↦ A.indicator (fun _ ↦ (1 : ℝ)) x * f ((⇑T)^[j] (S x))) μ :=
      fun j _ ↦ (integrable_comp_mp ((hT.toMeasurePreserving.iterate j).comp hS) hf).mono'
        ((measurable_const.indicator hA).mul
          ((measurable_const.indicator hB).comp
            ((T.measurable.iterate j).comp hS.measurable))).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          by_cases hxA : x ∈ A
          · simp [hxA, abs_of_nonneg (hf_nonneg _)]
          · simp [hxA, hf_nonneg _])
    rw [← integral_finsetSum (Finset.range k) hint_j, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, mul_sum, mul_left_comm]
  have hprod_int : μ.real A * μ.real B =
      ∫ x, A.indicator (fun _ ↦ (1 : ℝ)) x * μ.real B ∂μ := by
    rw [integral_mul_const, integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
  have hconst_int : Integrable (fun x ↦ A.indicator (fun _ ↦ (1 : ℝ)) x * μ.real B) μ :=
    ((integrable_const (1 : ℝ)).indicator hA).mul_const (μ.real B)
  rw [hsum_int, hprod_int, ← integral_sub hbirk_int hconst_int]
  have habs_y : Integrable (fun y ↦ |birkhoffAverage ℝ (⇑T) f k y - μ.real B|) μ :=
    (hbirk_int_y.sub (integrable_const _)).norm
  have habs_int : Integrable (fun x ↦ |birkhoffAverage ℝ (⇑T) f k (S x) - μ.real B|) μ :=
    integrable_comp_mp hS habs_y
  have hshift_eq : ∫ x, |birkhoffAverage ℝ (⇑T) f k (S x) - μ.real B| ∂μ =
      ∫ y, |birkhoffAverage ℝ (⇑T) f k y - μ.real B| ∂μ := by
    have hmap := integral_map hS.measurable.aemeasurable
      (hS.map_eq.symm ▸ habs_y.aestronglyMeasurable)
    rw [hS.map_eq] at hmap
    exact hmap.symm
  calc |∫ x, (A.indicator (fun _ ↦ (1 : ℝ)) x * birkhoffAverage ℝ (⇑T) f k (S x) -
          A.indicator (fun _ ↦ (1 : ℝ)) x * μ.real B) ∂μ|
      ≤ ∫ x, |A.indicator (fun _ ↦ (1 : ℝ)) x *
          (birkhoffAverage ℝ (⇑T) f k (S x) - μ.real B)| ∂μ := by
        simpa only [mul_sub, Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun x ↦
            A.indicator (fun _ ↦ (1 : ℝ)) x * birkhoffAverage ℝ (⇑T) f k (S x) -
              A.indicator (fun _ ↦ (1 : ℝ)) x * μ.real B)
    _ ≤ ∫ x, |birkhoffAverage ℝ (⇑T) f k (S x) - μ.real B| ∂μ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _) habs_int
          (Eventually.of_forall fun x ↦ ?_)
        by_cases hxA : x ∈ A <;> simp [hxA]
    _ = ∫ y, |birkhoffAverage ℝ (⇑T) f k y - μ.real B| ∂μ := hshift_eq
    _ < ε := by
        have hdist := hK₀ k hk_ge_K₀
        rw [Real.dist_eq, sub_zero,
          abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hdist
        exact hdist

/-- **Uniform integer Cesàro absolute decorrelation for weakly mixing automorphisms**: if
`T : X ≃ᵐ X` is weakly mixing on a probability space `(X, μ)`, then for all measurable sets
`A, B ⊆ X`, the interval Cesàro absolute deviations
`(N - M)⁻¹ ∑_{n ∈ Ioc M N} |μ.real (A ∩ (T.toEquiv ^ (-n)) ⁻¹' B) - μ.real A * μ.real B|`
converge to `0` uniformly over `M, N : ℤ` as `N - M → ∞`. -/
theorem IsWeaklyMixing.tendsto_uniform_cesaro_zpow {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X} (hT : IsWeaklyMixing (⇑T) μ)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ M N : ℤ, (K : ℤ) ≤ N - M →
      (N - M : ℝ)⁻¹ * ∑ n ∈ Finset.Ioc M N,
        |μ.real (A ∩ (T.toEquiv ^ (-n)) ⁻¹' B) - μ.real A * μ.real B| < ε := by
  let m : ℝ := μ.real A * μ.real B
  let c : ℤ → ℝ := fun n ↦ μ.real (A ∩ (T.toEquiv ^ (-n)) ⁻¹' B)
  let T₂ : (X × X) ≃ᵐ (X × X) := T.prodCongr T
  have hT₂_erg : Ergodic (⇑T₂) (μ.prod μ) :=
    (hT.measurePreserving.isWeaklyMixing_iff_ergodic_prod_self).mp hT
  have η_pos : 0 < ε ^ 2 / 4 := by positivity
  obtain ⟨K₁, hK₁_pos, hK₁⟩ := tendsto_uniform_cesaro_zpow_of_ergodic hT₂_erg (hA.prod hA)
    (hB.prod hB) (half_pos η_pos)
  have hden_pos : 0 < 2 * |m| + 1 := by positivity
  obtain ⟨K₂, _, hK₂⟩ := tendsto_uniform_cesaro_zpow_of_ergodic hT.ergodic hA hB
    (div_pos (half_pos η_pos) hden_pos)
  refine ⟨max K₁ K₂, le_trans hK₁_pos (le_max_left K₁ K₂), fun M N hMN ↦ ?_⟩
  have hMN₁ : (K₁ : ℤ) ≤ N - M := le_trans (Nat.cast_le.mpr (le_max_left K₁ K₂)) hMN
  have hMN₂ : (K₂ : ℤ) ≤ N - M := le_trans (Nat.cast_le.mpr (le_max_right K₁ K₂)) hMN
  have hL_pos : (0 : ℝ) < (N - M : ℝ) := by
    have : (1 : ℤ) ≤ N - M := by omega
    exact_mod_cast lt_of_lt_of_le Int.zero_lt_one this
  have hcard_Ioc : ((Finset.Ioc M N).card : ℝ) = N - M := by
    rw [Int.card_Ioc]
    exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ N - M)
  have hprod_inter : ∀ n : ℤ,
      (μ.prod μ).real ((A ×ˢ A) ∩ (T₂.toEquiv ^ (-n)) ⁻¹' (B ×ˢ B)) = (c n) ^ 2 := fun n ↦ by
    have hset : (A ×ˢ A) ∩ (T₂.toEquiv ^ (-n)) ⁻¹' (B ×ˢ B) =
        (A ∩ (T.toEquiv ^ (-n)) ⁻¹' B) ×ˢ (A ∩ (T.toEquiv ^ (-n)) ⁻¹' B) := by
      ext ⟨x, y⟩
      simp only [T₂, Set.mem_inter_iff, Set.mem_prod, Set.mem_preimage, prodCongr_zpow_apply]
      tauto
    rw [hset, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, sq]
  have hprod_AA : (μ.prod μ).real (A ×ˢ A) = (μ.real A) ^ 2 := by
    rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, sq]
  have hprod_BB : (μ.prod μ).real (B ×ˢ B) = (μ.real B) ^ 2 := by
    rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, sq]
  have hb₁ := hK₁ M N hMN₁
  simp only [hprod_inter, hprod_AA, hprod_BB, ← mul_pow] at hb₁
  have hb₂ := hK₂ M N hMN₂
  let avg1 : ℝ := (N - M : ℝ)⁻¹ * ∑ n ∈ Finset.Ioc M N, c n
  let avg2 : ℝ := (N - M : ℝ)⁻¹ * ∑ n ∈ Finset.Ioc M N, (c n) ^ 2
  have hsq_avg : (N - M : ℝ)⁻¹ * ∑ n ∈ Finset.Ioc M N, (c n - m) ^ 2 =
      (avg2 - m ^ 2) - 2 * m * (avg1 - m) := by
    have hsum : ∑ n ∈ Finset.Ioc M N, (c n - m) ^ 2 =
        (∑ n ∈ Finset.Ioc M N, (c n) ^ 2) - 2 * m * (∑ n ∈ Finset.Ioc M N, c n) +
          (N - M : ℝ) * m ^ 2 := by
      calc ∑ n ∈ Finset.Ioc M N, (c n - m) ^ 2
          = ∑ n ∈ Finset.Ioc M N, ((c n) ^ 2 - 2 * m * c n + m ^ 2) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (∑ n ∈ Finset.Ioc M N, (c n) ^ 2) - 2 * m * (∑ n ∈ Finset.Ioc M N, c n) +
              ∑ _n ∈ Finset.Ioc M N, m ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = (∑ n ∈ Finset.Ioc M N, (c n) ^ 2) - 2 * m * (∑ n ∈ Finset.Ioc M N, c n) +
              (N - M : ℝ) * m ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_Ioc]
    rw [hsum]
    dsimp only [avg1, avg2]
    have hne : (N - M : ℝ) ≠ 0 := hL_pos.ne'
    field_simp [hne]
    ring
  have hsq_lt : (N - M : ℝ)⁻¹ * ∑ n ∈ Finset.Ioc M N, (c n - m) ^ 2 < ε ^ 2 / 4 := by
    have h2_bound : |2 * m * (avg1 - m)| ≤ (2 * |m| + 1) * |avg1 - m| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have h2_lt : |2 * m * (avg1 - m)| < ε ^ 2 / 4 / 2 :=
      lt_of_le_of_lt h2_bound ((lt_div_iff₀' hden_pos).mp hb₂)
    rw [hsq_avg]
    linarith [(abs_lt.mp hb₁).2, (abs_lt.mp h2_lt).1]
  have hpt : ∀ n ∈ Finset.Ioc M N, ε * |c n - m| ≤ (c n - m) ^ 2 + ε ^ 2 / 4 := fun n _ ↦ by
    nlinarith [sq_nonneg (|c n - m| - ε / 2), sq_abs (c n - m)]
  have hsum_le : ε * ((N - M : ℝ)⁻¹ * ∑ n ∈ Finset.Ioc M N, |c n - m|) ≤
      ((N - M : ℝ)⁻¹ * ∑ n ∈ Finset.Ioc M N, (c n - m) ^ 2) + ε ^ 2 / 4 := by
    have h1 := Finset.sum_le_sum hpt
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard_Ioc] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hL_pos.le)
    have hne : (N - M : ℝ) ≠ 0 := hL_pos.ne'
    calc ε * ((N - M : ℝ)⁻¹ * ∑ n ∈ Finset.Ioc M N, |c n - m|)
        = (N - M : ℝ)⁻¹ * (ε * ∑ n ∈ Finset.Ioc M N, |c n - m|) := by ring
      _ ≤ (N - M : ℝ)⁻¹ * ((∑ n ∈ Finset.Ioc M N, (c n - m) ^ 2) + (N - M : ℝ) * (ε ^ 2 / 4)) := h2
      _ = ((N - M : ℝ)⁻¹ * ∑ n ∈ Finset.Ioc M N, (c n - m) ^ 2) + ε ^ 2 / 4 := by
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  nlinarith

/-- **Uniform integer Cesàro characterization of weak mixing**: on a probability space `(X, μ)`, a
measure-preserving measurable equivalence `T : X ≃ᵐ X` is weakly mixing if and only if its
interval Cesàro absolute deviations from independence vanish uniformly as `N - M → ∞`. -/
theorem MeasurePreserving.isWeaklyMixing_iff_uniform_cesaro_zpow {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) :
    IsWeaklyMixing (⇑T) μ ↔
      ∀ ⦃A B : Set X⦄, MeasurableSet A → MeasurableSet B → ∀ ε : ℝ, 0 < ε →
        ∃ K : ℕ, 1 ≤ K ∧ ∀ M N : ℤ, (K : ℤ) ≤ N - M →
          (N - M : ℝ)⁻¹ * ∑ n ∈ Finset.Ioc M N,
            |μ.real (A ∩ (T.toEquiv ^ (-n)) ⁻¹' B) - μ.real A * μ.real B| < ε := by
  refine ⟨fun hwm _ _ hA hB _ hε ↦ hwm.tendsto_uniform_cesaro_zpow hA hB hε, fun huni ↦ ?_⟩
  rw [isWeaklyMixing_prob_iff]
  refine ⟨hT, fun A B hA hB ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, _, hK⟩ := huni hB hA ε hε
  refine ⟨K, fun k hk ↦ ?_⟩
  have hspec := hK (-(k : ℤ)) 0 (by omega)
  have hIoc : Finset.Ioc (-(k : ℤ)) 0 = (Finset.range k).image fun m : ℕ ↦ -(m : ℤ) := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun hn ↦ ⟨(-n).toNat,
        Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg (neg_nonneg.mpr hn.2)]; linarith [hn.1]),
        by rw [Int.toNat_of_nonneg (neg_nonneg.mpr hn.2)]; ring⟩,
      fun ⟨m, hm, hmn⟩ ↦ ⟨by linarith [(Nat.cast_lt (α := ℤ)).mpr hm, hmn],
        by linarith [Nat.cast_nonneg (α := ℤ) m, hmn]⟩⟩
  have hlen : (((0 : ℤ) : ℝ) - (((-(k : ℤ)) : ℤ) : ℝ)) = (k : ℝ) := by push_cast; ring
  rw [hIoc, Finset.sum_image (fun _ _ _ _ h ↦ by omega), hlen] at hspec
  have hsum_eq : (∑ m ∈ Finset.range k,
      |μ.real (B ∩ (T.toEquiv ^ (- -(m : ℤ))) ⁻¹' A) - μ.real B * μ.real A|) =
      ∑ m ∈ Finset.range k, |μ.real ((⇑T)^[m] ⁻¹' A ∩ B) - μ.real A * μ.real B| := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hpre : (T.toEquiv ^ (- -(m : ℤ))) ⁻¹' A = (⇑T)^[m] ⁻¹' A := by
      rw [neg_neg]
      ext x
      simp only [Set.mem_preimage, zpow_natCast_apply]
    rw [hpre, Set.inter_comm B, mul_comm (μ.real B)]
  rw [hsum_eq] at hspec
  have hnonneg : 0 ≤ (k : ℝ)⁻¹ * ∑ m ∈ Finset.range k,
      |μ.real ((⇑T)^[m] ⁻¹' A ∩ B) - μ.real A * μ.real B| :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k)) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact hspec

end UniformCesaro

/-! ### 2. Zelada's polynomial $\mathrm{IP}_0^*$ Khintchine failure and multivariate lifting -/

/-- **Zelada's polynomial $\mathrm{IP}_0^*$ Khintchine failure theorem** (R. Zelada, *"Failure of
Khintchine-type results along the polynomial image of $\mathrm{IP}_0$ sets"*, *Discrete and
Continuous Dynamical Systems* **44** (2024), no. 5, 1475–1494, Theorem A): for every integer
polynomial `p : Polynomial ℤ` with `p.eval 0 = 0` and `1 < p.natDegree`, there exist a probability
space `(X, μ)`, a weakly mixing measurable equivalence `T : X ≃ᵐ X`, a measurable set `A ⊆ X` with
`μ.real A = 1 / 2`, and `ε > 0` such that the polynomial Khintchine large-return set
`{n : ℤ | (μ.real A) ^ 2 - ε < μ.real (A ∩ (T.toEquiv ^ (-p.eval n)) ⁻¹' A)}` fails to be an
`IP_0*` set in `ℤ`, proved under standard Lean axioms. -/
theorem zelada_not_ip0Star_poly_khintchine
    {p : Polynomial ℤ} (hp0 : p.eval 0 = 0) (hdeg : 1 < p.natDegree) :
    ∃ (X : Type u) (_ : MeasurableSpace X) (mu : Measure X) (_ : IsProbabilityMeasure mu)
      (T : X ≃ᵐ X) (A : Set X) (eps : ℝ),
      IsWeaklyMixing (⇑T) mu ∧ MeasurableSet A ∧ mu.real A = 1 / 2 ∧ 0 < eps ∧
        ¬ ({n : ℤ |
          (mu.real A) ^ 2 - eps <
            mu.real (A ∩ (T.toEquiv ^ (-p.eval n)) ⁻¹' A)}).IsIP0Star := by
  obtain ⟨σ, hσ_prob, hσ_null, hσ_fourier⟩ :=
    PaperLib.MeasureTheory.exists_prob_nullSingletonClass_spectralMeasure_poly_fourier_le hp0 hdeg
  have _ : IsProbabilityMeasure σ := hσ_prob
  have _ : NullSingletonClass σ := hσ_null
  obtain ⟨X, mX, μ, hμ_prob, T, A, ε, hwm, hA, hμA, hε, hneg⟩ :=
    PaperLib.ProbabilityTheory.exists_isWeaklyMixing_gaussian_halfSpace_of_nullSingletonClass.{u} σ
  refine ⟨X, mX, μ, hμ_prob, T, A, ε, hwm, hA, hμA, hε, ?_⟩
  rw [Set.not_isIP0Star_iff_compl_isIP0Set, Set.isIP0Set_iff]
  intro r
  rcases r with _ | r
  · exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun _ hs ↦ False.elim (Hindman.not_fsFin_zero _ _ hs)⟩
  · obtain ⟨x, hx_mono, hx_neg⟩ := hσ_fourier (r + 1) (Nat.succ_pos r)
    refine ⟨x, hx_mono.injective, fun z hz ↦ ?_⟩
    obtain ⟨s, hs, rfl⟩ := Hindman.fsFin_iff_exists_finsetSum.mp hz
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
    exact hneg (p.eval (∑ i ∈ s, x i)) (hx_neg s hs)

/-- **Dual $\mathrm{IP}_0$-set formulation of Zelada's Theorem A**: for every `p : Polynomial ℤ`
with `p.eval 0 = 0` and `1 < p.natDegree`, there exist a weakly mixing probability-preserving
system `(X, μ, T)`, a measurable set `A` with `μ.real A = 1 / 2`, `ε > 0`, and an `IP_0` set
`Γ ⊆ ℤ` along which `μ.real (A ∩ (T.toEquiv ^ (-p.eval n)) ⁻¹' A) ≤ (μ.real A) ^ 2 - ε`. -/
theorem zelada_exists_ip0Set_le_poly_khintchine
    {p : Polynomial ℤ} (hp0 : p.eval 0 = 0) (hdeg : 1 < p.natDegree) :
    ∃ (X : Type u) (_ : MeasurableSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
      (T : X ≃ᵐ X) (A : Set X) (ε : ℝ) (Γ : Set ℤ),
      IsWeaklyMixing (⇑T) μ ∧ MeasurableSet A ∧ μ.real A = 1 / 2 ∧ 0 < ε ∧
        Γ.IsIP0Set ∧
        ∀ n ∈ Γ,
          μ.real (A ∩ (T.toEquiv ^ (-p.eval n)) ⁻¹' A) ≤ (μ.real A) ^ 2 - ε := by
  obtain ⟨X, mX, μ, hprob, T, A, ε, hwm, hA, hμA, hε, hnot⟩ :=
    zelada_not_ip0Star_poly_khintchine.{u} hp0 hdeg
  refine ⟨X, mX, μ, hprob, T, A, ε,
    {n : ℤ | (μ.real A) ^ 2 - ε < μ.real (A ∩ (T.toEquiv ^ (-p.eval n)) ⁻¹' A)}ᶜ,
    hwm, hA, hμA, hε, Set.not_isIP0Star_iff_compl_isIP0Set.mp hnot, fun n hn ↦ ?_⟩
  exact not_lt.mp hn

private lemma eval_aeval_C_mul_X {d : ℕ} (a : Fin d → ℤ) (p : MvPolynomial (Fin d) ℤ) (t : ℤ) :
    (MvPolynomial.aeval (fun i : Fin d ↦ Polynomial.C (a i) * Polynomial.X) p).eval t =
      MvPolynomial.eval (t • a) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, Polynomial.eval_add, map_add, ih₁, ih₂]
  | mul_X q i ih =>
    rw [map_mul, MvPolynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, map_mul, MvPolynomial.eval_X, ih,
      Pi.smul_apply, smul_eq_mul, mul_comm (a i) t]

private lemma isIP0Set_image_zsmul_of_ne_zero {d : ℕ} {a : Fin d → ℤ} (ha : a ≠ 0)
    {Γ : Set ℤ} (hΓ : Γ.IsIP0Set) :
    ((fun t : ℤ ↦ t • a) '' Γ).IsIP0Set := by
  let rayHom : ℤ →+ (Fin d → ℤ) :=
    { toFun := fun t ↦ t • a
      map_zero' := zero_smul ℤ a
      map_add' := fun s t ↦ add_smul s t a }
  have hray_inj : Function.Injective rayHom := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    intro s t hst
    have hi_eq : s * a i = t * a i := by
      simpa [rayHom, Pi.smul_apply, zsmul_eq_mul] using congrFun hst i
    exact mul_right_cancel₀ hi hi_eq
  rw [Set.isIP0Set_iff] at hΓ ⊢
  intro r
  exact (hΓ r).map_addHom_of_injective (f := rayHom.toAddHom) hray_inj

/-- **Multivariate $\mathrm{IP}_0$-set witness for polynomial Khintchine failure**: for every
`p : MvPolynomial (Fin d) ℤ` with `MvPolynomial.eval 0 p = 0` and `1 < p.totalDegree`, there exist
a weakly mixing probability-preserving system `(X, μ, T)`, measurable `A` with `μ.real A = 1 / 2`,
`ε > 0`, and an `IP_0` set `Γ ⊆ Fin d → ℤ` on which
`μ.real (A ∩ (T.toEquiv ^ (-MvPolynomial.eval n p)) ⁻¹' A) ≤ (μ.real A) ^ 2 - ε`. -/
theorem zelada_exists_ip0Set_le_mvPolynomial_khintchine
    {d : ℕ} {p : MvPolynomial (Fin d) ℤ} (hp0 : MvPolynomial.eval 0 p = 0)
    (hdeg : 1 < p.totalDegree) :
    ∃ (X : Type u) (_ : MeasurableSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
      (T : X ≃ᵐ X) (A : Set X) (ε : ℝ) (Γ : Set (Fin d → ℤ)),
      IsWeaklyMixing (⇑T) μ ∧ MeasurableSet A ∧ μ.real A = 1 / 2 ∧ 0 < ε ∧
        Γ.IsIP0Set ∧
        ∀ n ∈ Γ,
          μ.real (A ∩ (T.toEquiv ^ (-MvPolynomial.eval n p)) ⁻¹' A) ≤ (μ.real A) ^ 2 - ε := by
  obtain ⟨a, ha_ne, ha_deg⟩ :=
    Dynamics.exists_intVec_natDegree_linearRestriction_of_pos (by omega : 0 < p.totalDegree)
  let q : Polynomial ℤ := MvPolynomial.aeval (fun i : Fin d ↦ Polynomial.C (a i) * Polynomial.X) p
  have hq0 : q.eval 0 = 0 := by
    rw [MvPolynomial.eval_zero_aeval_C_mul_X, hp0]
  have hqdeg : 1 < q.natDegree := by
    simpa only [q, ha_deg] using hdeg
  obtain ⟨X, mX, μ, hprob, T, A, ε, Γ₀, hwm, hA, hμA, hε, hΓ₀, hle⟩ :=
    zelada_exists_ip0Set_le_poly_khintchine.{u} hq0 hqdeg
  refine ⟨X, mX, μ, hprob, T, A, ε, (fun t : ℤ ↦ t • a) '' Γ₀, hwm, hA, hμA, hε,
    isIP0Set_image_zsmul_of_ne_zero ha_ne hΓ₀, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rw [← eval_aeval_C_mul_X a p t]
  exact hle t ht

/-- **Multivariate polynomial $\mathrm{IP}_0^*$ Khintchine failure**: for every multivariate integer
polynomial `p : MvPolynomial (Fin d) ℤ` with `MvPolynomial.eval 0 p = 0` and `1 < p.totalDegree`,
there exist a probability space `(X, μ)`, a weakly mixing measurable equivalence `T : X ≃ᵐ X`,
measurable `A ⊆ X` with `μ.real A = 1 / 2`, and `ε > 0` such that
`{n : Fin d → ℤ | (μ.real A) ^ 2 - ε < μ.real (A ∩ (T.toEquiv ^ (-MvPolynomial.eval n p)) ⁻¹' A)}`
fails to be an `IP_0*` set in `Fin d → ℤ`. -/
theorem zelada_not_ip0Star_mvPolynomial_khintchine
    {d : ℕ} {p : MvPolynomial (Fin d) ℤ} (hp0 : MvPolynomial.eval 0 p = 0)
    (hdeg : 1 < p.totalDegree) :
    ∃ (X : Type u) (_ : MeasurableSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
      (T : X ≃ᵐ X) (A : Set X) (ε : ℝ),
      IsWeaklyMixing (⇑T) μ ∧ MeasurableSet A ∧ μ.real A = 1 / 2 ∧ 0 < ε ∧
        ¬ ({n : Fin d → ℤ |
          (μ.real A) ^ 2 - ε <
            μ.real (A ∩ (T.toEquiv ^ (-MvPolynomial.eval n p)) ⁻¹' A)}).IsIP0Star := by
  obtain ⟨X, mX, μ, hprob, T, A, ε, Γ, hwm, hA, hμA, hε, hΓ, hle⟩ :=
    zelada_exists_ip0Set_le_mvPolynomial_khintchine.{u} hp0 hdeg
  refine ⟨X, mX, μ, hprob, T, A, ε, hwm, hA, hμA, hε, ?_⟩
  rw [Set.not_isIP0Star_iff_compl_isIP0Set]
  refine hΓ.mono fun n hn ↦ ?_
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
  exact hle n hn

/-! ### 3. Degree-`≤ 1` sharpness under standard Lean axioms -/

section DegreeOneSharpness

private lemma isIPrStar_preimage_addMonoidHom {G H : Type*} [AddCommMonoid G] [AddCommMonoid H]
    (f : G →+ H) {r : ℕ} {E : Set H} (hE : E.IsIPrStar r) :
    (f ⁻¹' E).IsIPrStar r := by
  rw [Set.isIPrStar_iff] at hE ⊢
  intro B hB
  rw [Set.isIPrSet_iff] at hB
  obtain ⟨x, hx⟩ := hB
  have hB' : ({t : H | Hindman.FSFin (f ∘ x) t}).IsIPrSet r :=
    Set.isIPrSet_iff.mpr ⟨f ∘ x, fun _ ht ↦ ht⟩
  obtain ⟨t, htE, htFS⟩ := hE hB'
  obtain ⟨S, hSne, rfl⟩ := Hindman.fsFin_iff_exists_finsetSum.mp htFS
  refine ⟨∑ i ∈ S, x i, ?_, hx _ (Hindman.fsFin_iff_exists_finsetSum.mpr ⟨S, hSne, rfl⟩)⟩
  simpa only [Set.mem_preimage, map_sum, Function.comp_apply] using htE

private lemma isIPrStar_khintchineReturnTimesStrict {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ)
    {A : Set X} (hA : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    (khintchineReturnTimesStrict T μ A ε).IsIPrStar (⌊1 / (4 * ε)⌋₊ + 2) := by
  have hdelta := (khintchine_delta_r_star hT hA hε).1
  have h0 : (0 : ℤ) ∈ khintchineReturnTimesStrict T μ A ε := by
    rw [mem_khintchineReturnTimesStrict_iff]
    simp only [neg_zero, zpow_zero, Equiv.Perm.coe_one, Set.preimage_id_eq, id_eq, Set.inter_self]
    have hle1 : μ.real A ≤ 1 := by
      simpa only [probReal_univ] using measureReal_mono (Set.subset_univ A) (measure_ne_top μ _)
    have hnonneg : 0 ≤ μ.real A := measureReal_nonneg
    nlinarith
  exact hdelta.isIPrStar h0

private lemma poly_eval_eq_mul_of_natDegree_le_one {p : Polynomial ℤ} (hp0 : p.eval 0 = 0)
    (hdeg : p.natDegree ≤ 1) (n : ℤ) :
    p.eval n = p.coeff 1 * n := by
  have hp_eq : p = Polynomial.C (p.coeff 1) * Polynomial.X := by
    ext k
    rcases k with _ | _ | k
    · simpa [Polynomial.coeff_zero_eq_eval_zero] using hp0
    · simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k + 2),
        Polynomial.coeff_C_mul, Polynomial.coeff_X]
      simp
  conv_lhs => rw [hp_eq]
  simp

private lemma mvPoly_eval_add_of_totalDegree_le_one {d : ℕ} {p : MvPolynomial (Fin d) ℤ}
    (hp0 : MvPolynomial.eval 0 p = 0) (hdeg : p.totalDegree ≤ 1) (x y : Fin d → ℤ) :
    MvPolynomial.eval (x + y) p = MvPolynomial.eval x p + MvPolynomial.eval y p := by
  rw [p.as_sum]
  simp only [map_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : (∑ i : Fin d, m i) ≤ 1 := by
    have h1 : (m.sum fun _ e ↦ e) ≤ p.totalDegree := MvPolynomial.le_totalDegree hm
    simpa [Finsupp.sum_fintype] using h1.trans hdeg
  by_cases hm0 : m = 0
  · subst hm0
    exfalso
    have hc0 : p.coeff 0 = 0 := by
      change MvPolynomial.constantCoeff p = 0
      rwa [← MvPolynomial.eval_zero]
    exact (MvPolynomial.mem_support_iff.mp hm) hc0
  · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, m i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hm0 (Finsupp.ext hall)
    have hm_single : m = Finsupp.single i₀ 1 := by
      ext j
      by_cases hj : j = i₀
      · subst hj
        have hle_sum : m j ≤ ∑ i : Fin d, m i :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        simp only [Finsupp.single_eq_same]
        omega
      · have hpair : m i₀ + m j ≤ ∑ i : Fin d, m i := by
          simpa [Finset.sum_pair (Ne.symm hj)] using
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ ({i₀, j} : Finset (Fin d))) (fun _ _ _ ↦ Nat.zero_le _)
        simp only [Finsupp.single_eq_of_ne hj]
        omega
    rw [hm_single]
    simp [MvPolynomial.eval_monomial, Finsupp.prod_single_index, mul_add]

/-- **Sharpness of `1 < p.natDegree` (universal degree-`≤ 1` Khintchine $\mathrm{IP}_0^*$
recurrence)**: if `p : Polynomial ℤ` satisfies `p.eval 0 = 0` and `p.natDegree ≤ 1`, then for
*every* probability space `(X, μ)`, invertible measure-preserving `T : X ≃ᵐ X`, measurable `A ⊆ X`,
and `ε > 0`, `{n : ℤ | (μ.real A) ^ 2 - ε < μ.real (A ∩ (T.toEquiv ^ (-p.eval n)) ⁻¹' A)}` is an
`IP_0*` set in `ℤ`. -/
theorem isIP0Star_poly_khintchine_of_natDegree_le_one
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) {A : Set X} (hA : MeasurableSet A)
    {ε : ℝ} (hε : 0 < ε) {p : Polynomial ℤ} (hp0 : p.eval 0 = 0) (hdeg : p.natDegree ≤ 1) :
    ({n : ℤ |
      (μ.real A) ^ 2 - ε <
        μ.real (A ∩ (T.toEquiv ^ (-p.eval n)) ⁻¹' A)}).IsIP0Star := by
  let linHom : ℤ →+ ℤ :=
    { toFun := fun n ↦ p.coeff 1 * n
      map_zero' := mul_zero _
      map_add' := mul_add _ }
  have hpre : {n : ℤ | (μ.real A) ^ 2 - ε < μ.real (A ∩ (T.toEquiv ^ (-p.eval n)) ⁻¹' A)} =
      linHom ⁻¹' khintchineReturnTimesStrict T μ A ε := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_khintchineReturnTimesStrict_iff, linHom,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, poly_eval_eq_mul_of_natDegree_le_one hp0 hdeg n]
  rw [hpre]
  exact (isIPrStar_preimage_addMonoidHom linHom
    (isIPrStar_khintchineReturnTimesStrict hT hA hε)).isDistinctIPrStar.isIP0Star

/-- **Refutation of Zelada's conclusion when `1 < p.natDegree` is dropped**: for every
`p : Polynomial ℤ` with `p.eval 0 = 0` and `p.natDegree ≤ 1`, no probability-preserving system
`(X, μ, T)` (weakly mixing or otherwise) can violate the `IP_0*` property of the polynomial
Khintchine return-time set at any `ε > 0`. -/
theorem not_exists_poly_khintchine_failure_of_natDegree_le_one
    {p : Polynomial ℤ} (hp0 : p.eval 0 = 0) (hdeg : p.natDegree ≤ 1) :
    ¬ ∃ (X : Type u) (_ : MeasurableSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
        (T : X ≃ᵐ X) (A : Set X) (ε : ℝ),
        IsWeaklyMixing (⇑T) μ ∧ MeasurableSet A ∧ μ.real A = 1 / 2 ∧ 0 < ε ∧
          ¬ ({n : ℤ |
            (μ.real A) ^ 2 - ε <
              μ.real (A ∩ (T.toEquiv ^ (-p.eval n)) ⁻¹' A)}).IsIP0Star := by
  rintro ⟨X, mX, μ, hprob, T, A, ε, hwm, hA, _, hε, hnot⟩
  exact hnot (@isIP0Star_poly_khintchine_of_natDegree_le_one X mX μ hprob T
    hwm.measurePreserving A hA ε hε p hp0 hdeg)

/-- **Multivariate degree-`≤ 1` Khintchine $\mathrm{IP}_0^*$ recurrence**: if
`p : MvPolynomial (Fin d) ℤ` satisfies `MvPolynomial.eval 0 p = 0` and `p.totalDegree ≤ 1`, then
for every probability-preserving `T : X ≃ᵐ X`, measurable `A ⊆ X`, and `ε > 0`,
`{n : Fin d → ℤ | (μ.real A) ^ 2 - ε < μ.real (A ∩ (T.toEquiv ^ (-MvPolynomial.eval n p)) ⁻¹' A)}`
is an `IP_0*` set in `Fin d → ℤ`, showing sharpness of `1 < p.totalDegree` in
`MeasureTheory.zelada_not_ip0Star_mvPolynomial_khintchine`. -/
theorem isIP0Star_mvPolynomial_khintchine_of_totalDegree_le_one
    {d : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) {A : Set X} (hA : MeasurableSet A)
    {ε : ℝ} (hε : 0 < ε) {p : MvPolynomial (Fin d) ℤ} (hp0 : MvPolynomial.eval 0 p = 0)
    (hdeg : p.totalDegree ≤ 1) :
    ({n : Fin d → ℤ |
      (μ.real A) ^ 2 - ε <
        μ.real (A ∩ (T.toEquiv ^ (-MvPolynomial.eval n p)) ⁻¹' A)}).IsIP0Star := by
  let evalHom : (Fin d → ℤ) →+ ℤ :=
    { toFun := fun n ↦ MvPolynomial.eval n p
      map_zero' := hp0
      map_add' := mvPoly_eval_add_of_totalDegree_le_one hp0 hdeg }
  have hpre : {n : Fin d → ℤ |
      (μ.real A) ^ 2 - ε < μ.real (A ∩ (T.toEquiv ^ (-MvPolynomial.eval n p)) ⁻¹' A)} =
      evalHom ⁻¹' khintchineReturnTimesStrict T μ A ε := by
    ext n
    simp [evalHom]
  rw [hpre]
  exact (isIPrStar_preimage_addMonoidHom evalHom
    (isIPrStar_khintchineReturnTimesStrict hT hA hε)).isDistinctIPrStar.isIP0Star

end DegreeOneSharpness

/-! ### 4. Unconditional boundary base case at `ε = 0` under standard Lean axioms -/

section BoundaryEpsZero

private local instance instMeasurableSpaceULiftBool : MeasurableSpace (ULift.{u} Bool) :=
  MeasurableSpace.comap ULift.down (inferInstance : MeasurableSpace Bool)

private lemma measurable_ulift_up_bool : Measurable (ULift.up : Bool → ULift.{u} Bool) :=
  fun _ _ ↦ trivial

private lemma measurableSet_singleton_ulift_true :
    MeasurableSet ({ULift.up true} : Set (ULift.{u} Bool)) := by
  have heq : ({ULift.up true} : Set (ULift.{u} Bool)) = ULift.down ⁻¹' ({true} : Set Bool) := by
    ext ⟨b⟩
    simp
  rw [heq]
  exact ⟨{true}, measurableSet_singleton true, rfl⟩

private noncomputable def bernoulliULiftShiftEquiv :
    (ℤ → ULift.{u} Bool) ≃ᵐ (ℤ → ULift.{u} Bool) where
  toFun := coordShift (· + (1 : ℤ))
  invFun := coordShift (· + (-1 : ℤ))
  left_inv := fun s ↦ by
    ext i
    simp [coordShift_apply, add_assoc]
  right_inv := fun s ↦ by
    ext i
    simp [coordShift_apply, add_assoc]
  measurable_toFun := measurable_coordShift (· + (1 : ℤ))
  measurable_invFun := measurable_coordShift (· + (-1 : ℤ))

private lemma bernoulliULiftShiftEquiv_zpow_apply (m : ℤ) (s : ℤ → ULift.{u} Bool) (i : ℤ) :
    (bernoulliULiftShiftEquiv.{u}.toEquiv ^ m) s i = s (i + m) := by
  have hnat : ∀ k : ℕ, ∀ s' : ℤ → ULift.{u} Bool, ∀ j : ℤ,
      (bernoulliULiftShiftEquiv.{u}.toEquiv ^ (k : ℤ)) s' j = s' (j + (k : ℤ)) := by
    intro k
    induction k with
    | zero => intro s' j; simp
    | succ k ih =>
      intro s' j
      rw [Nat.cast_succ, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih]
      change bernoulliULiftShiftEquiv.{u} s' (j + (k : ℤ)) = _
      simp only [bernoulliULiftShiftEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
        coordShift_apply]
      exact congrArg s' (by omega)
  cases m with
  | ofNat k => exact hnat k s i
  | negSucc k =>
    let s' : ℤ → ULift.{u} Bool := fun j ↦ s (j - ((k + 1 : ℕ) : ℤ))
    have hfwd : (bernoulliULiftShiftEquiv.{u}.toEquiv ^ ((k + 1 : ℕ) : ℤ)) s' = s := by
      funext j
      rw [hnat (k + 1) s' j]
      exact congrArg s (add_sub_cancel_right j ((k + 1 : ℕ) : ℤ))
    have hneg : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := by omega
    have hinv : (bernoulliULiftShiftEquiv.{u}.toEquiv ^ Int.negSucc k) s = s' := by
      rw [← hfwd, hneg, zpow_neg, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    rw [hinv]
    exact congrArg s (by omega)

private lemma fsFin_ge_of_forall_ge {r : ℕ} {x : Fin r → ℤ} {M : ℤ} (hM : 0 ≤ M)
    (hx : ∀ i : Fin r, M ≤ x i) {z : ℤ} (hz : Hindman.FSFin x z) :
    M ≤ z := by
  induction hz with
  | head y => exact hx 0
  | of_tail y _ ih => exact ih (fun i ↦ hx i.succ)
  | cons y _ ih =>
    have h0 := hx 0
    have hs := ih (fun i ↦ hx i.succ)
    omega

private lemma not_isIP0Star_of_finite_int {F : Set ℤ} (hF : F.Finite) : ¬ F.IsIP0Star := by
  classical
  rw [Set.isIP0Star_iff]
  rintro ⟨r, hr⟩
  rcases r with _ | r
  · exact Set.not_isDistinctIPrStar_zero F hr
  · let M : ℕ := (hF.toFinset.sup Int.natAbs) + 1
    let x : Fin (r + 1) → ℤ := fun i ↦ (((i.1 + 1) * M : ℕ) : ℤ)
    have hx_inj : Function.Injective x := by
      intro i j hij
      have hnat : (i.1 + 1) * M = (j.1 + 1) * M := Int.ofNat.inj hij
      have hM_pos : 0 < M := Nat.succ_pos _
      exact Fin.ext (Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hM_pos hnat))
    have hx_ge : ∀ i : Fin (r + 1), (M : ℤ) ≤ x i := fun i ↦ by
      dsimp only [x]
      exact_mod_cast Nat.le_mul_of_pos_left M (Nat.succ_pos i.1)
    have hB : ({z : ℤ | Hindman.FSFin x z}).IsDistinctIPrSet (r + 1) :=
      Set.isDistinctIPrSet_iff.mpr ⟨x, hx_inj, fun _ hz ↦ hz⟩
    obtain ⟨z, hzF, hzFS⟩ := Set.isDistinctIPrStar_iff.mp hr hB
    have hz_ge : (M : ℤ) ≤ z := fsFin_ge_of_forall_ge (Nat.cast_nonneg M) hx_ge hzFS
    have hz_le_abs : z.natAbs ≤ hF.toFinset.sup Int.natAbs :=
      Finset.le_sup (hF.mem_toFinset.mpr hzF)
    have hz_lt : z < (M : ℤ) :=
      lt_of_le_of_lt Int.le_natAbs (by dsimp only [M]; exact_mod_cast Nat.lt_succ_of_le hz_le_abs)
    exact absurd hz_ge (not_le_of_gt hz_lt)

/-- **Unconditional boundary base case at `ε = 0`**: for *every* nonzero integer polynomial
`p : Polynomial ℤ` with `p.eval 0 = 0` (including degree `1`), the bilateral fair Bernoulli shift
provides a probability space `(X, μ)` in any universe `Type u`, a weakly mixing measurable
equivalence `T : X ≃ᵐ X`, and a measurable cylinder `A ⊆ X` with `μ.real A = 1 / 2` such that the
strict return-time set `{n : ℤ | (μ.real A) ^ 2 < μ.real (A ∩ (T.toEquiv ^ (-p.eval n)) ⁻¹' A)}`
at `ε = 0` contains `0`, is finite (coinciding with `{n : ℤ | p.eval n = 0}`), and hence fails
`Set.IsIP0Star`, proved under standard Lean axioms alone. -/
theorem exists_isWeaklyMixing_not_ip0Star_eps_zero
    {p : Polynomial ℤ} (hp : p ≠ 0) (hp0 : p.eval 0 = 0) :
    ∃ (X : Type u) (_ : MeasurableSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
      (T : X ≃ᵐ X) (A : Set X),
      IsWeaklyMixing (⇑T) μ ∧ MeasurableSet A ∧ μ.real A = 1 / 2 ∧
        (0 : ℤ) ∈ {n : ℤ |
          (μ.real A) ^ 2 <
            μ.real (A ∩ (T.toEquiv ^ (-p.eval n)) ⁻¹' A)} ∧
        ({n : ℤ |
          (μ.real A) ^ 2 <
            μ.real (A ∩ (T.toEquiv ^ (-p.eval n)) ⁻¹' A)}).Finite ∧
        ¬ ({n : ℤ |
          (μ.real A) ^ 2 <
            μ.real (A ∩ (T.toEquiv ^ (-p.eval n)) ⁻¹' A)}).IsIP0Star := by
  let ρ : Measure (ULift.{u} Bool) := Measure.map ULift.up uniformBoolMeasure
  have hρ_true : ρ {ULift.up true} = (2 : ℝ≥0∞)⁻¹ := by
    rw [Measure.map_apply measurable_ulift_up_bool measurableSet_singleton_ulift_true]
    have hpre : (ULift.up : Bool → ULift.{u} Bool) ⁻¹' {ULift.up true} = {true} := by
      ext b
      simp
    rw [hpre, uniformBoolMeasure_singleton]
  let μ : Measure (ℤ → ULift.{u} Bool) := Measure.infinitePi fun _ : ℤ ↦ ρ
  let T : (ℤ → ULift.{u} Bool) ≃ᵐ (ℤ → ULift.{u} Bool) := bernoulliULiftShiftEquiv.{u}
  let A : Set (ℤ → ULift.{u} Bool) := {s | s 0 = ULift.up true}
  have hwm : IsWeaklyMixing (⇑T) μ := by
    have hsm : IsStronglyMixing (coordShift (· + (1 : ℤ))) μ :=
      isStronglyMixing_coordShift_add_infinitePi ρ fun n hn ↦ by
        simpa only [nsmul_eq_mul, mul_one] using Nat.cast_ne_zero.mpr hn
    exact hsm.isWeaklyMixing
  have hA_meas : MeasurableSet A :=
    (measurable_pi_apply (X := fun _ : ℤ ↦ ULift.{u} Bool) (0 : ℤ))
      measurableSet_singleton_ulift_true
  have hA_pi : A = Set.pi ({(0 : ℤ)} : Finset ℤ) (fun _ ↦ {ULift.up true}) := by
    ext s
    simp [A]
  have hμA_ennreal : μ A = (2 : ℝ≥0∞)⁻¹ := by
    rw [hA_pi, Measure.infinitePi_pi (fun _ : ℤ ↦ ρ)
      (fun _ _ ↦ measurableSet_singleton_ulift_true)]
    simp [hρ_true]
  have hμA : μ.real A = 1 / 2 := by
    rw [measureReal_def, hμA_ennreal, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
  have h0_mem : (0 : ℤ) ∈ {n : ℤ |
      (μ.real A) ^ 2 < μ.real (A ∩ (T.toEquiv ^ (-p.eval n)) ⁻¹' A)} := by
    simp only [Set.mem_ofPred_eq, hp0, neg_zero, zpow_zero, Equiv.Perm.coe_one,
      Set.preimage_id_eq, id_eq, Set.inter_self, hμA]
    norm_num
  have h_inter_ne : ∀ m : ℤ, m ≠ 0 →
      μ.real (A ∩ (T.toEquiv ^ m) ⁻¹' A) = (μ.real A) ^ 2 := fun m hm ↦ by
    have hset : A ∩ (T.toEquiv ^ m) ⁻¹' A =
        Set.pi ({(0 : ℤ), m} : Finset ℤ) (fun _ ↦ {ULift.up true}) := by
      ext s
      simp [A, T, bernoulliULiftShiftEquiv_zpow_apply]
    have h0m : (0 : ℤ) ≠ m := hm.symm
    have hmeas : μ (A ∩ (T.toEquiv ^ m) ⁻¹' A) = (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ := by
      rw [hset, Measure.infinitePi_pi (fun _ : ℤ ↦ ρ)
        (fun _ _ ↦ measurableSet_singleton_ulift_true), Finset.prod_pair h0m, hρ_true]
    rw [measureReal_def, hmeas, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      hμA, one_div, sq]
  have hret_sub : {n : ℤ | (μ.real A) ^ 2 < μ.real (A ∩ (T.toEquiv ^ (-p.eval n)) ⁻¹' A)} ⊆
      (p.roots.toFinset : Set ℤ) := by
    intro n hn
    rw [Set.mem_ofPred_eq] at hn
    have hp_zero : p.eval n = 0 := by
      by_contra hne
      have hm_ne : -p.eval n ≠ 0 := neg_ne_zero.mpr hne
      rw [h_inter_ne (-p.eval n) hm_ne] at hn
      exact lt_irrefl _ hn
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact hp_zero
  have hfin : ({n : ℤ |
      (μ.real A) ^ 2 < μ.real (A ∩ (T.toEquiv ^ (-p.eval n)) ⁻¹' A)}).Finite :=
    p.roots.toFinset.finite_toSet.subset hret_sub
  refine ⟨ℤ → ULift.{u} Bool, inferInstance, μ, inferInstance, T, A, hwm, hA_meas, hμA,
    h0_mem, hfin, not_isIP0Star_of_finite_int hfin⟩

/-- **Multivariate unconditional boundary base case at `ε = 0`**: for every
`p : MvPolynomial (Fin d) ℤ` with `MvPolynomial.eval 0 p = 0` and `0 < p.totalDegree`, the
bilateral fair Bernoulli shift witnesses that the strict polynomial return-time set at `ε = 0`
contains `0` yet fails `Set.IsIP0Star` in `Fin d → ℤ`, proved under standard Lean axioms. -/
theorem exists_isWeaklyMixing_not_ip0Star_mvPolynomial_eps_zero
    {d : ℕ} {p : MvPolynomial (Fin d) ℤ} (hp0 : MvPolynomial.eval 0 p = 0)
    (hdeg : 0 < p.totalDegree) :
    ∃ (X : Type u) (_ : MeasurableSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
      (T : X ≃ᵐ X) (A : Set X),
      IsWeaklyMixing (⇑T) μ ∧ MeasurableSet A ∧ μ.real A = 1 / 2 ∧
        (0 : Fin d → ℤ) ∈ {n : Fin d → ℤ |
          (μ.real A) ^ 2 <
            μ.real (A ∩ (T.toEquiv ^ (-MvPolynomial.eval n p)) ⁻¹' A)} ∧
        ¬ ({n : Fin d → ℤ |
          (μ.real A) ^ 2 <
            μ.real (A ∩ (T.toEquiv ^ (-MvPolynomial.eval n p)) ⁻¹' A)}).IsIP0Star := by
  obtain ⟨a, ha_ne, ha_deg⟩ := Dynamics.exists_intVec_natDegree_linearRestriction_of_pos hdeg
  let q : Polynomial ℤ := MvPolynomial.aeval (fun i : Fin d ↦ Polynomial.C (a i) * Polynomial.X) p
  have hq0 : q.eval 0 = 0 := by rw [MvPolynomial.eval_zero_aeval_C_mul_X, hp0]
  have hq_ne : q ≠ 0 := by
    intro hq_zero
    have hdeg_pos : 0 < q.natDegree := by simpa only [q, ha_deg] using hdeg
    rw [hq_zero, Polynomial.natDegree_zero] at hdeg_pos
    exact lt_irrefl 0 hdeg_pos
  obtain ⟨X, mX, μ, hprob, T, A, hwm, hA, hμA, h0_mem, _, hnot⟩ :=
    exists_isWeaklyMixing_not_ip0Star_eps_zero.{u} hq_ne hq0
  have h0_mv : (0 : Fin d → ℤ) ∈ {n : Fin d → ℤ |
      (μ.real A) ^ 2 < μ.real (A ∩ (T.toEquiv ^ (-MvPolynomial.eval n p)) ⁻¹' A)} := by
    simpa only [Set.mem_ofPred_eq, hp0, hq0] using h0_mem
  refine ⟨X, mX, μ, hprob, T, A, hwm, hA, hμA, h0_mv, ?_⟩
  rw [Set.not_isIP0Star_iff_compl_isIP0Set] at hnot ⊢
  refine (isIP0Set_image_zsmul_of_ne_zero ha_ne hnot).mono ?_
  rintro _ ⟨t, ht, rfl⟩
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, ← eval_aeval_C_mul_X a p t] at ht ⊢
  exact ht

end BoundaryEpsZero

end MeasureTheory
