/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FractionalEvolution.FractionalCosine
public import PaperLib.Analysis.InnerProductSpace.SpectralScale
public import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Spectral Mittag–Leffler Fractional Cosine Families on Hilbert Spaces

Constructs canonical strongly continuous $q$-order fractional cosine operator families
$\{C_q(\theta)\}_{\theta \ge 0}$ ($1 < q < 2$) on real Hilbert spaces via spectral Mittag–Leffler
multipliers associated with an orthonormal `HilbertBasis` $\{e_i\}_{i \in \iota}$ and nonnegative
eigenvalues $\{\mu_i\}_{i \in \iota}$:

* Negative-axis sectorial decay $|E_{q, \beta}(-\xi)| \le C / (1 + \xi)$ ($C \ge 1$, $\xi \ge 0$,
  $0 < q < 2$) and the termwise Euler–Beta Riemann–Liouville fractional integral formula
  $I_{0^+}^\beta(\nu \mapsto E_{q, 1}(w \nu^q))(\theta) = \theta^\beta E_{q, \beta + 1}(w \theta^q)$
  (`Real.riemannLiouvilleIntegral_mittagLeffler_one`).
* Unbounded negative diagonal generator $A = -\sum_{i \in \iota} \mu_i \langle e_i, \cdot \rangle
  e_i$ (`HilbertBasis.negSpectralGen`) on the $\ell^2$-weighted domain
  $D(A) = \{\xi \in H : \sum_i \mu_i^2 |\langle e_i, \xi \rangle|^2 < \infty\}$, together with
  basis membership, eigenvalue action, orthogonal series expansion, and domain density in $H$.
* Coordinate commutation `HilbertBasis.repr_setIntegral_apply` and
  `HilbertBasis.repr_riemannLiouvilleIntegral_apply` for Bochner and Riemann–Liouville integrals.
* Spectral $q$-order fractional cosine family `HilbertBasis.fractionalCosineFamily` with symbol
  $E_{q, 1}(-\mu_i \theta^q)$ ($\theta \ge 0$), coordinate evaluation, orthogonal expansion, and
  basis vector action.

## Main declarations

- `Real.exists_one_le_abs_mittagLeffler_neg_le_div_one_add`,
  `Real.riemannLiouvilleIntegral_mittagLeffler_one`,
  `Real.one_add_riemannLiouvilleIntegral_mul_mittagLeffler_one`: negative-axis sectorial decay with
  $C \ge 1$ and Riemann–Liouville Beta identities for $E_{q, 1}(w \nu^q)$.
- `HilbertBasis.negSpectralGen`, `HilbertBasis.negSpectralGen_def`,
  `HilbertBasis.mem_negSpectralGen_domain_iff`,
  `HilbertBasis.mem_negSpectralGen_domain_iff_summable`, `HilbertBasis.repr_negSpectralGen_apply`,
  `HilbertBasis.hasSum_negSpectralGen`, `HilbertBasis.mem_negSpectralGen_domain_basis`,
  `HilbertBasis.negSpectralGen_basis`, `HilbertBasis.dense_negSpectralGen_domain`: unbounded
  negative diagonal spectral generator $A$ and density of $D(A)$.
- `HilbertBasis.repr_setIntegral_apply`, `HilbertBasis.repr_riemannLiouvilleIntegral_apply`:
  commutation of Hilbert-basis coordinates with Bochner and Riemann–Liouville integrals.
- `HilbertBasis.exists_one_le_abs_mittagLeffler_neg_symbol`,
  `HilbertBasis.bdd_mittagLeffler_one_symbol`, `HilbertBasis.fractionalCosineFamily`,
  `HilbertBasis.cosOp_fractionalCosineFamily_of_nonneg`,
  `HilbertBasis.cosOp_fractionalCosineFamily_of_nonpos`, `HilbertBasis.repr_cosOp_apply`,
  `HilbertBasis.hasSum_cosOp_apply`, `HilbertBasis.cosOp_basis`: spectral $q$-order fractional
  cosine family $C_q(\theta)$ ($1 < q < 2$).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace lp Topology

/-! ### Scalar Sectorial Decay and Riemann–Liouville Mittag–Leffler Identities -/

namespace Real

/-- Uniform negative-axis decay of $E_{q, \beta}(-\xi)$ normalized with $C \ge 1$: for $0 < q < 2$
and $\beta \in \mathbb{R}$, there exists $C \ge 1$ such that
$|E_{q, \beta}(-\xi)| \le C / (1 + \xi)$ for all $\xi \ge 0$. -/
theorem exists_one_le_abs_mittagLeffler_neg_le_div_one_add {q : ℝ} (hq₀ : 0 < q) (hq₂ : q < 2)
    (β : ℝ) :
    ∃ C ≥ 1, ∀ ξ : ℝ, 0 ≤ ξ → |mittagLeffler q β (-ξ)| ≤ C / (1 + ξ) := by
  obtain ⟨C₀, _, hbd⟩ := exists_abs_mittagLeffler_neg_le_div_one_add hq₀ hq₂ β
  refine ⟨max 1 C₀, le_max_left 1 C₀, fun ξ hξ ↦ (hbd ξ hξ).trans ?_⟩
  exact div_le_div_of_nonneg_right (le_max_right 1 C₀) (by linarith)

/-- Termwise Euler–Beta Riemann–Liouville fractional integral of $E_{q, 1}(w \nu^q)$: for $q > 0$,
$\beta > 0$, $w \in \mathbb{R}$, and $\theta \ge 0$,
$I_{0^+}^\beta(\nu \mapsto E_{q, 1}(w \nu^q))(\theta) = \theta^\beta E_{q, \beta + 1}(w \theta^q)$.
-/
theorem riemannLiouvilleIntegral_mittagLeffler_one {q β : ℝ} (hq : 0 < q) (hβ : 0 < β)
    (w : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    riemannLiouvilleIntegral β 0 (fun ν ↦ mittagLeffler q 1 (w * ν ^ q)) θ =
      θ ^ β * mittagLeffler q (β + 1) (w * θ ^ q) := by
  rcases eq_or_lt_of_le hθ with rfl | hθ_pos
  · simp [Real.zero_rpow hβ.ne']
  · let μ₀ : Measure ℝ := volume.restrict (Ioo 0 θ)
    let F : ℕ → ℝ → ℝ := fun n ν ↦
      ((θ - ν) ^ (β - 1) / Gamma β) * ((w * ν ^ q) ^ n / Gamma (q * n + 1))
    let bound : ℕ → ℝ → ℝ := fun n ν ↦
      ((θ - ν) ^ (β - 1) / Gamma β) * ((|w| * θ ^ q) ^ n / Gamma (q * n + 1))
    have hGβ : 0 < Gamma β := Gamma_pos_of_pos hβ
    have hF_meas : ∀ n, AEStronglyMeasurable (F n) μ₀ := fun n ↦ by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      have hc₁ : ContinuousOn (fun ν : ℝ ↦ (θ - ν) ^ (β - 1) / Gamma β) (Ioo 0 θ) :=
        (((continuousOn_const (s := Ioo 0 θ)).sub continuousOn_id).rpow_const fun ν hν ↦
          Or.inl (sub_pos.mpr hν.2).ne').div_const _
      have hc₂ : ContinuousOn (fun ν : ℝ ↦ (w * ν ^ q) ^ n / Gamma (q * n + 1)) (Ioo 0 θ) :=
        ((((continuousOn_id (s := Ioo 0 θ)).rpow_const fun _ _ ↦
          Or.inr hq.le).const_mul w).pow n).div_const _
      exact hc₁.mul hc₂
    have h_bound : ∀ n, ∀ᵐ ν ∂μ₀, ‖F n ν‖ ≤ bound n ν := fun n ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ν hν
      have hθν : 0 < θ - ν := sub_pos.mpr hν.2
      have hGn : 0 < Gamma (q * n + 1) := Gamma_pos_of_pos (by positivity)
      dsimp only [F, bound]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (rpow_pos_of_pos hθν _), abs_of_pos hGβ,
        abs_div, abs_of_pos hGn, abs_pow, abs_mul, abs_of_pos (rpow_pos_of_pos hν.1 _)]
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hGn.le) (by positivity)
      exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg w) (rpow_nonneg hν.1.le q))
        (mul_le_mul_of_nonneg_left (rpow_le_rpow hν.1.le hν.2.le hq.le) (abs_nonneg w)) n
    have hsum_c : HasSum (fun n : ℕ ↦ (|w| * θ ^ q) ^ n / Gamma (q * n + 1))
        (mittagLeffler q 1 (|w| * θ ^ q)) :=
      hasSum_mittagLeffler hq 1 (|w| * θ ^ q)
    have h_summable : ∀ᵐ ν ∂μ₀, Summable fun n ↦ bound n ν :=
      Eventually.of_forall fun ν ↦ hsum_c.summable.mul_left _
    have h_int : Integrable (fun ν ↦ ∑' n, bound n ν) μ₀ := by
      have heq : (fun ν : ℝ ↦ ∑' n, bound n ν) = fun ν ↦
          ((θ - ν) ^ (β - 1) / Gamma β) * mittagLeffler q 1 (|w| * θ ^ q) := by
        ext ν; dsimp only [bound]; rw [tsum_mul_left, hsum_c.tsum_eq]
      rw [heq]
      exact ((integrableOn_sub_rpow_Ioo hβ θ).div_const _).mul_const _
    have h_lim : ∀ᵐ ν ∂μ₀, HasSum (fun n ↦ F n ν)
        (((θ - ν) ^ (β - 1) / Gamma β) • mittagLeffler q 1 (w * ν ^ q)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ν _
      rw [smul_eq_mul]
      exact (hasSum_mittagLeffler hq 1 (w * ν ^ q)).mul_left _
    have hint_sum := MeasureTheory.hasSum_integral_of_dominated_convergence
      bound hF_meas h_bound h_summable h_int h_lim
    rw [← riemannLiouvilleIntegral_def] at hint_sum
    have hterm : ∀ n : ℕ, (∫ ν in Ioo 0 θ, F n ν) =
        θ ^ β * ((w * θ ^ q) ^ n / Gamma (q * n + (β + 1))) := fun n ↦ by
      have hcongr : ∫ ν in Ioo 0 θ, F n ν =
          (w ^ n / Gamma (q * n + 1)) *
            riemannLiouvilleIntegral β 0 (fun ν ↦ (ν - 0) ^ (q * n)) θ := by
        rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun ν hν ↦ ?_
        dsimp only [F]
        rw [smul_eq_mul, sub_zero, mul_pow, ← rpow_natCast (ν ^ q) n, ← rpow_mul hν.1.le q n]
        ring
      have hqn_gt : -1 < q * (n : ℝ) := by linarith [mul_nonneg hq.le (Nat.cast_nonneg (α := ℝ) n)]
      have hGn : Gamma (q * n + 1) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
      rw [hcongr, riemannLiouvilleIntegral_sub_rpow hβ hqn_gt hθ_pos, sub_zero,
        rpow_add hθ_pos, rpow_mul hθ_pos.le, rpow_natCast,
        show β + q * (n : ℝ) + 1 = q * (n : ℝ) + (β + 1) by ring]
      field_simp [hGn]
      rw [← mul_pow]
      ring
    have hrhs : HasSum (fun n : ℕ ↦ ∫ ν in Ioo 0 θ, F n ν)
        (θ ^ β * mittagLeffler q (β + 1) (w * θ ^ q)) :=
      ((hasSum_mittagLeffler hq (β + 1) (w * θ ^ q)).mul_left (θ ^ β)).congr_fun hterm
    exact hint_sum.unique hrhs

/-- Scalar Volterra resolvent identity for $E_{q, 1}(w \theta^q)$: for $q > 0$, $w \in \mathbb{R}$,
and $\theta \ge 0$,
$1 + I_{0^+}^q(\nu \mapsto w E_{q, 1}(w \nu^q))(\theta) = E_{q, 1}(w \theta^q)$. -/
theorem one_add_riemannLiouvilleIntegral_mul_mittagLeffler_one {q : ℝ} (hq : 0 < q) (w : ℝ)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    1 + riemannLiouvilleIntegral q 0 (fun ν ↦ w * mittagLeffler q 1 (w * ν ^ q)) θ =
      mittagLeffler q 1 (w * θ ^ q) := by
  have hsmul : (fun ν : ℝ ↦ w * mittagLeffler q 1 (w * ν ^ q)) =
      w • fun ν ↦ mittagLeffler q 1 (w * ν ^ q) := rfl
  rw [hsmul, riemannLiouvilleIntegral_const_smul, smul_eq_mul,
    riemannLiouvilleIntegral_mittagLeffler_one hq hq w hθ, ← mul_assoc]
  have hshift := mul_mittagLeffler_add_left hq 1 (w * θ ^ q)
  rw [Gamma_one, inv_one] at hshift
  linarith

end Real

/-! ### Unbounded Negative Diagonal Spectral Generator -/

namespace HilbertBasis

section NegSpectralGen

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (b : HilbertBasis ι ℝ H)

/-- The unbounded negative diagonal spectral generator
$A \xi = -\sum_{i \in \iota} \mu_i \langle e_i, \xi \rangle e_i$ associated with a Hilbert basis
`b` and eigenvalues `μ : ι → ℝ`, defined on the submodule
$\{\xi \in H : (-\mu_i \langle e_i, \xi \rangle)_{i \in \iota} \in \ell^2(\iota, \mathbb{R})\}$. -/
def negSpectralGen (μ : ι → ℝ) : H →ₗ.[ℝ] H where
  domain :=
    { carrier := {x : H | Memℓp (fun i ↦ -μ i * b.repr x i) 2}
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, map_zero, lp.coeFn_zero, Pi.zero_apply, mul_zero]
        exact zero_memℓp
      add_mem' := fun {x y} hx hy ↦ by
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        convert hx.add hy using 1
        ext i
        simp only [Pi.add_apply, map_add, lp.coeFn_add]
        ring
      smul_mem' := fun c {x} hx ↦ by
        simp only [Set.mem_ofPred_eq] at hx ⊢
        convert hx.const_smul c using 1
        ext i
        simp only [Pi.smul_apply, smul_eq_mul, map_smul, lp.coeFn_smul]
        ring }
  toFun :=
    { toFun := fun x ↦ b.repr.symm ⟨fun i ↦ -μ i * b.repr (x : H) i, x.2⟩
      map_add' := fun x y ↦ by
        apply b.repr.injective
        ext i
        simp only [map_add, LinearIsometryEquiv.apply_symm_apply, Submodule.coe_add, lp.coeFn_add,
          Pi.add_apply]
        ring
      map_smul' := fun c x ↦ by
        apply b.repr.injective
        ext i
        simp only [RingHom.id_apply, map_smul, LinearIsometryEquiv.apply_symm_apply,
          SetLike.val_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        ring }

@[simp, grind =]
theorem mem_negSpectralGen_domain_iff (μ : ι → ℝ) (x : H) :
    x ∈ (b.negSpectralGen μ).domain ↔ Memℓp (fun i ↦ -μ i * b.repr x i) 2 := Iff.rfl

/-- Pointwise evaluation formula for `HilbertBasis.negSpectralGen`. -/
lemma negSpectralGen_def (μ : ι → ℝ) (x : (b.negSpectralGen μ).domain) :
    b.negSpectralGen μ x =
      b.repr.symm ⟨fun i ↦ -μ i * b.repr (x : H) i,
        (b.mem_negSpectralGen_domain_iff μ (x : H)).mp x.2⟩ := by rfl

/-- Summability characterization of the domain of `HilbertBasis.negSpectralGen`:
$x \in D(A) \iff \sum_{i \in \iota} \mu_i^2 |\langle e_i, x \rangle|^2 < \infty$. -/
theorem mem_negSpectralGen_domain_iff_summable (μ : ι → ℝ) (x : H) :
    x ∈ (b.negSpectralGen μ).domain ↔ Summable fun i ↦ (μ i) ^ 2 * (b.repr x i) ^ 2 := by
  rw [mem_negSpectralGen_domain_iff, memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  refine summable_congr fun i ↦ ?_
  rw [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs]
  ring

@[simp, grind =]
theorem repr_negSpectralGen_apply (μ : ι → ℝ) (x : (b.negSpectralGen μ).domain) (i : ι) :
    b.repr (b.negSpectralGen μ x) i = -μ i * b.repr (x : H) i := by
  simp [negSpectralGen_def]

/-- Orthogonal series representation $A x = \sum_{i \in \iota} (-\mu_i \langle e_i, x \rangle) e_i$
for every $x \in D(A)$. -/
theorem hasSum_negSpectralGen (μ : ι → ℝ) (x : (b.negSpectralGen μ).domain) :
    HasSum (fun i ↦ (-μ i * b.repr (x : H) i) • b i) (b.negSpectralGen μ x) := by
  simpa using b.hasSum_repr (b.negSpectralGen μ x)

/-- Every basis vector $e_i$ belongs to the domain of `HilbertBasis.negSpectralGen`. -/
theorem mem_negSpectralGen_domain_basis (μ : ι → ℝ) (i : ι) :
    b i ∈ (b.negSpectralGen μ).domain := by
  classical
  rw [mem_negSpectralGen_domain_iff_summable]
  exact summable_of_ne_finset_zero (s := {i}) fun j hj ↦ by
    simp [b.repr_self, lp.single_apply, Finset.mem_singleton.not.mp hj]

/-- Eigenvalue action of `HilbertBasis.negSpectralGen` on basis vectors:
$A e_i = -\mu_i e_i$. -/
@[simp]
theorem negSpectralGen_basis (μ : ι → ℝ) (i : ι) :
    b.negSpectralGen μ ⟨b i, b.mem_negSpectralGen_domain_basis μ i⟩ = (-μ i) • b i := by
  classical
  apply b.repr.injective
  ext j
  simp only [repr_negSpectralGen_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    b.repr_self, lp.single_apply, Pi.single_apply]
  by_cases h : j = i <;> simp [h]

/-- The domain of `HilbertBasis.negSpectralGen` is dense in $H$. -/
theorem dense_negSpectralGen_domain (μ : ι → ℝ) :
    Dense ((b.negSpectralGen μ).domain : Set H) := by
  have hle : Submodule.span ℝ (Set.range b) ≤ (b.negSpectralGen μ).domain :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr (b.mem_negSpectralGen_domain_basis μ))
  intro x
  have hx : x ∈ ((Submodule.span ℝ (Set.range b)).topologicalClosure : Set H) := by
    rw [b.dense_span]
    trivial
  rw [Submodule.topologicalClosure_coe] at hx
  exact closure_mono hle hx

end NegSpectralGen

/-! ### Coordinate Commutation with Bochner and Riemann–Liouville Integrals -/

section IntegralHelpers

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (b : HilbertBasis ι ℝ H)

/-- Hilbert-basis coordinate evaluation commutes with Bochner set integrals. -/
theorem repr_setIntegral_apply {s : Set ℝ} {φ : ℝ → H} (hφ : IntegrableOn φ s) (i : ι) :
    b.repr (∫ ν in s, φ ν) i = ∫ ν in s, b.repr (φ ν) i := by
  have h1 : b.repr (∫ ν in s, φ ν) = ∫ ν in s, b.repr (φ ν) :=
    (b.repr.toContinuousLinearEquiv.integral_comp_comm φ).symm
  have hint : IntegrableOn (fun ν ↦ b.repr (φ ν)) s :=
    b.repr.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hφ
  rw [h1]
  exact ((lp.evalCLM ℝ (fun _ : ι ↦ ℝ) 2 i).integral_comp_comm hint).symm

/-- Hilbert-basis coordinate evaluation commutes with Riemann–Liouville fractional integrals. -/
theorem repr_riemannLiouvilleIntegral_apply {α a θ : ℝ} {φ : ℝ → H}
    (hφ : RiemannLiouvilleIntegrable α a φ θ) (i : ι) :
    b.repr (riemannLiouvilleIntegral α a φ θ) i =
      riemannLiouvilleIntegral α a (fun ν ↦ b.repr (φ ν) i) θ := by
  rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, b.repr_setIntegral_apply hφ]
  exact setIntegral_congr_fun measurableSet_Ioo fun ν _ ↦ by
    simp [smul_eq_mul]

end IntegralHelpers

/-! ### Spectral Mittag–Leffler Fractional Cosine Family -/

section CosineFamily

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (b : HilbertBasis ι ℝ H)

/-- Uniform sectorial decay bound on the spectral Mittag–Leffler symbol
$i \mapsto E_{q, \beta}(-\mu_i \theta^q)$ for $1 < q < 2$, $\mu_i \ge 0$, and $\theta \ge 0$. -/
theorem exists_one_le_abs_mittagLeffler_neg_symbol {q : ℝ} (hq₁ : 1 < q) (hq₂ : q < 2)
    {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) (β : ℝ) :
    ∃ C ≥ 1, ∀ (i : ι) ⦃θ : ℝ⦄, 0 ≤ θ →
      |Real.mittagLeffler q β (-μ i * θ ^ q)| ≤ C / (1 + μ i * θ ^ q) ∧
        |Real.mittagLeffler q β (-μ i * θ ^ q)| ≤ C := by
  have hq₀ : 0 < q := zero_lt_one.trans hq₁
  obtain ⟨C, hC₁, hbd⟩ := Real.exists_one_le_abs_mittagLeffler_neg_le_div_one_add hq₀ hq₂ β
  refine ⟨C, hC₁, fun i θ hθ ↦ ?_⟩
  have hξ : 0 ≤ μ i * θ ^ q := mul_nonneg (hμ i) (Real.rpow_nonneg hθ q)
  have h1 : |Real.mittagLeffler q β (-μ i * θ ^ q)| ≤ C / (1 + μ i * θ ^ q) := by
    simpa [neg_mul] using hbd (μ i * θ ^ q) hξ
  exact ⟨h1, h1.trans (div_le_self (zero_le_one.trans hC₁) (by linarith))⟩

/-- Uniform boundedness of the Mittag–Leffler symbol $i \mapsto E_{q, 1}(-\mu_i \theta^q)$ across
$\iota$ for $\theta \ge 0$, $1 < q < 2$, and $\mu_i \ge 0$. -/
theorem bdd_mittagLeffler_one_symbol {q : ℝ} (hq₁ : 1 < q) (hq₂ : q < 2)
    {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∃ C, ∀ i : ι, |Real.mittagLeffler q 1 (-μ i * θ ^ q)| ≤ C := by
  obtain ⟨C, _, hC⟩ := exists_one_le_abs_mittagLeffler_neg_symbol hq₁ hq₂ hμ 1
  exact ⟨C, fun i ↦ (hC i hθ).2⟩

private noncomputable def spectralCosOp (q : ℝ) (hq₁ : 1 < q) (hq₂ : q < 2)
    (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (θ : ℝ) : H →L[ℝ] H := by
  classical
  exact if hθ : 0 ≤ θ then
    b.spectralMultiplier (fun i ↦ Real.mittagLeffler q 1 (-μ i * θ ^ q))
      (bdd_mittagLeffler_one_symbol hq₁ hq₂ hμ hθ)
  else
    ContinuousLinearMap.id ℝ H

private lemma spectralCosOp_of_nonneg (q : ℝ) (hq₁ : 1 < q) (hq₂ : q < 2)
    (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) {θ : ℝ} (hθ : 0 ≤ θ) :
    b.spectralCosOp q hq₁ hq₂ μ hμ θ =
      b.spectralMultiplier (fun i ↦ Real.mittagLeffler q 1 (-μ i * θ ^ q))
        (bdd_mittagLeffler_one_symbol hq₁ hq₂ hμ hθ) := by
  simp [spectralCosOp, hθ]

private lemma spectralCosOp_zero (q : ℝ) (hq₁ : 1 < q) (hq₂ : q < 2)
    (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) :
    b.spectralCosOp q hq₁ hq₂ μ hμ 0 = ContinuousLinearMap.id ℝ H := by
  rw [b.spectralCosOp_of_nonneg q hq₁ hq₂ μ hμ le_rfl]
  have hq_ne : q ≠ 0 := (zero_lt_one.trans hq₁).ne'
  rw [b.spectralMultiplier_congr (g := fun _ ↦ 1) _ ⟨1, fun _ ↦ by norm_num⟩ fun i ↦ by
    simp [Real.zero_rpow hq_ne]]
  exact b.spectralMultiplier_one

private lemma spectralCosOp_of_nonpos (q : ℝ) (hq₁ : 1 < q) (hq₂ : q < 2)
    (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) {θ : ℝ} (hθ : θ ≤ 0) :
    b.spectralCosOp q hq₁ hq₂ μ hμ θ = ContinuousLinearMap.id ℝ H := by
  rcases eq_or_lt_of_le hθ with rfl | hneg
  · exact b.spectralCosOp_zero q hq₁ hq₂ μ hμ
  · simp [spectralCosOp, not_le.mpr hneg]

private lemma continuousOn_spectralCosOp_orbit (q : ℝ) (hq₁ : 1 < q) (hq₂ : q < 2)
    (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (x : H) :
    ContinuousOn (fun θ ↦ b.spectralCosOp q hq₁ hq₂ μ hμ θ x) (Ici 0) := by
  have hq₀ : 0 < q := zero_lt_one.trans hq₁
  obtain ⟨M, hM₁, hM_spec⟩ := exists_one_le_abs_mittagLeffler_neg_symbol hq₁ hq₂ hμ 1
  let m : ℝ → ι → ℝ := fun θ i ↦ Real.mittagLeffler q 1 (-μ i * θ ^ q)
  intro θ₀ hθ₀
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_sq : ∀ᶠ θ in 𝓝[Ici 0] θ₀,
      ‖b.spectralCosOp q hq₁ hq₂ μ hμ θ x - b.spectralCosOp q hq₁ hq₂ μ hμ θ₀ x‖ =
        Real.sqrt (∑' i, ((m θ i - m θ₀ i) * b.repr x i) ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    rw [b.spectralCosOp_of_nonneg q hq₁ hq₂ μ hμ hθ,
      b.spectralCosOp_of_nonneg q hq₁ hq₂ μ hμ hθ₀, ← sub_apply,
      b.spectralMultiplier_sub, ← Real.sqrt_sq (norm_nonneg _), b.norm_sq_spectralMultiplier]
    congr 1
    exact tsum_congr fun i ↦ by ring
  have htsum : Tendsto (fun θ ↦ ∑' i, ((m θ i - m θ₀ i) * b.repr x i) ^ 2)
      (𝓝[Ici 0] θ₀) (𝓝 0) := by
    have hbx : Summable fun i ↦ (b.repr x i) ^ 2 := by
      simpa [b.repr_apply_apply, Real.norm_eq_abs, sq_abs] using b.summable_norm_sq_inner x
    have hdom : Summable fun i ↦ (2 * M) ^ 2 * (b.repr x i) ^ 2 := hbx.mul_left _
    have hpt : ∀ i : ι, Tendsto (fun θ ↦ ((m θ i - m θ₀ i) * b.repr x i) ^ 2)
        (𝓝[Ici 0] θ₀) (𝓝 0) := fun i ↦ by
      have hcont_m : ContinuousOn (fun θ ↦ m θ i) (Ici 0) :=
        (Real.contDiff_mittagLeffler hq₀ 1).continuous.comp_continuousOn
          (((continuousOn_id (s := Ici 0)).rpow_const fun _ _ ↦ Or.inr hq₀.le).const_mul (-μ i))
      have hc : ContinuousOn (fun θ ↦ ((m θ i - m θ₀ i) * b.repr x i) ^ 2) (Ici 0) :=
        (((hcont_m.sub continuousOn_const).mul continuousOn_const).pow 2)
      have h0 : ((m θ₀ i - m θ₀ i) * b.repr x i) ^ 2 = 0 := by ring
      exact h0 ▸ hc θ₀ hθ₀
    have hbd : ∀ᶠ θ in 𝓝[Ici 0] θ₀, ∀ i : ι,
        ‖((m θ i - m θ₀ i) * b.repr x i) ^ 2‖ ≤ (2 * M) ^ 2 * (b.repr x i) ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with θ hθ i
      rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, ← sq_abs (m θ i - m θ₀ i)]
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ?_ 2) (sq_nonneg _)
      calc |m θ i - m θ₀ i| ≤ |m θ i| + |m θ₀ i| := abs_sub _ _
        _ ≤ M + M := add_le_add (hM_spec i hθ).2 (hM_spec i hθ₀).2
        _ = 2 * M := by ring
    simpa using tendsto_tsum_of_dominated_convergence (g := fun _ ↦ (0 : ℝ)) hdom hpt hbd
  have hsqrt : Tendsto (fun θ ↦ Real.sqrt (∑' i, ((m θ i - m θ₀ i) * b.repr x i) ^ 2))
      (𝓝[Ici 0] θ₀) (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp htsum
  exact hsqrt.congr' (hnorm_sq.mono fun _ h ↦ h.symm)

/-- The canonical Hilbert-space $q$-order fractional cosine family ($1 < q < 2$) generated by
`b.negSpectralGen μ` ($\mu_i \ge 0$), acting by the Mittag–Leffler spectral multiplier
$E_{q, 1}(-\mu_i \theta^q)$ for $\theta \ge 0$ and the identity operator for $\theta \le 0$. -/
def fractionalCosineFamily (q : ℝ) (hq₁ : 1 < q) (hq₂ : q < 2)
    (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) :
    FractionalEvolution.FractionalCosineFamily q (b.negSpectralGen μ) where
  cosOp := b.spectralCosOp q hq₁ hq₂ μ hμ
  cosOp_zero := b.spectralCosOp_zero q hq₁ hq₂ μ hμ
  continuousOn_cosOp_orbit := b.continuousOn_spectralCosOp_orbit q hq₁ hq₂ μ hμ
  mapsTo_domain := fun {θ} hθ {ξ} hξ ↦ by
    obtain ⟨M, hM₁, hM_spec⟩ := exists_one_le_abs_mittagLeffler_neg_symbol hq₁ hq₂ hμ 1
    rw [mem_negSpectralGen_domain_iff_summable] at hξ ⊢
    rw [b.spectralCosOp_of_nonneg q hq₁ hq₂ μ hμ hθ]
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun i ↦ ?_) (hξ.mul_left (M ^ 2))
    rw [b.repr_spectralMultiplier, mul_pow, ← mul_assoc, mul_comm ((μ i) ^ 2), mul_assoc,
      ← sq_abs (Real.mittagLeffler q 1 (-μ i * θ ^ q))]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (hM_spec i hθ).2 2)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  apply_cosOp_eq := fun {θ} hθ ξ ↦ by
    apply b.repr.injective; ext i
    simp only [repr_negSpectralGen_apply, b.spectralCosOp_of_nonneg q hq₁ hq₂ μ hμ hθ,
      b.repr_spectralMultiplier]
    ring
  cosOp_eq_add_riemannLiouvilleIntegral := fun {θ} hθ ξ ↦ by
    have hq₀ : 0 < q := zero_lt_one.trans hq₁
    have horbit_cont : ContinuousOn
        (fun ν ↦ b.spectralCosOp q hq₁ hq₂ μ hμ ν (b.negSpectralGen μ ξ)) (Icc 0 θ) :=
      (b.continuousOn_spectralCosOp_orbit q hq₁ hq₂ μ hμ (b.negSpectralGen μ ξ)).mono
        Icc_subset_Ici_self
    have hrl_int : RiemannLiouvilleIntegrable q 0
        (fun ν ↦ b.spectralCosOp q hq₁ hq₂ μ hμ ν (b.negSpectralGen μ ξ)) θ :=
      horbit_cont.riemannLiouvilleIntegrable hq₀
    apply b.repr.injective; ext i
    rw [map_add, lp.coeFn_add, Pi.add_apply, b.repr_riemannLiouvilleIntegral_apply hrl_int i,
      b.spectralCosOp_of_nonneg q hq₁ hq₂ μ hμ hθ, b.repr_spectralMultiplier]
    have hcongr : riemannLiouvilleIntegral q 0
        (fun ν ↦ b.repr (b.spectralCosOp q hq₁ hq₂ μ hμ ν (b.negSpectralGen μ ξ)) i) θ =
        b.repr (ξ : H) i * riemannLiouvilleIntegral q 0
          (fun ν ↦ (-μ i) * Real.mittagLeffler q 1 (-μ i * ν ^ q)) θ := by
      have h1 : riemannLiouvilleIntegral q 0
          (fun ν ↦ b.repr (b.spectralCosOp q hq₁ hq₂ μ hμ ν (b.negSpectralGen μ ξ)) i) θ =
          riemannLiouvilleIntegral q 0
            ((b.repr (ξ : H) i) • fun ν ↦ (-μ i) * Real.mittagLeffler q 1 (-μ i * ν ^ q)) θ := by
        refine riemannLiouvilleIntegral_congr fun ν hν ↦ ?_
        rw [b.spectralCosOp_of_nonneg q hq₁ hq₂ μ hμ hν.1.le, b.repr_spectralMultiplier,
          repr_negSpectralGen_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [h1, riemannLiouvilleIntegral_const_smul, smul_eq_mul]
    rw [hcongr]
    have hml := Real.one_add_riemannLiouvilleIntegral_mul_mittagLeffler_one hq₀ (-μ i) hθ
    linear_combination -((b.repr (ξ : H) i) * hml)

/-- For $\theta \ge 0$, `(b.fractionalCosineFamily q hq₁ hq₂ μ hμ).cosOp θ` equals the spectral
multiplier with symbol $i \mapsto E_{q, 1}(-\mu_i \theta^q)$. -/
theorem cosOp_fractionalCosineFamily_of_nonneg (q : ℝ) (hq₁ : 1 < q) (hq₂ : q < 2)
    (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) {θ : ℝ} (hθ : 0 ≤ θ)
    (hf : ∃ C, ∀ i : ι, |Real.mittagLeffler q 1 (-μ i * θ ^ q)| ≤ C :=
      bdd_mittagLeffler_one_symbol hq₁ hq₂ hμ hθ) :
    (b.fractionalCosineFamily q hq₁ hq₂ μ hμ).cosOp θ =
      b.spectralMultiplier (fun i ↦ Real.mittagLeffler q 1 (-μ i * θ ^ q)) hf := by
  change b.spectralCosOp q hq₁ hq₂ μ hμ θ = _
  rw [b.spectralCosOp_of_nonneg q hq₁ hq₂ μ hμ hθ]

/-- For $\theta \le 0$, `(b.fractionalCosineFamily q hq₁ hq₂ μ hμ).cosOp θ` equals the identity
operator on $H$. -/
theorem cosOp_fractionalCosineFamily_of_nonpos (q : ℝ) (hq₁ : 1 < q) (hq₂ : q < 2)
    (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) {θ : ℝ} (hθ : θ ≤ 0) :
    (b.fractionalCosineFamily q hq₁ hq₂ μ hμ).cosOp θ = ContinuousLinearMap.id ℝ H :=
  b.spectralCosOp_of_nonpos q hq₁ hq₂ μ hμ hθ

/-- Coordinate evaluation of $C_q(\theta) x$ ($\theta \ge 0$):
$\langle e_i, C_q(\theta) x \rangle = E_{q, 1}(-\mu_i \theta^q) \langle e_i, x \rangle$. -/
theorem repr_cosOp_apply (q : ℝ) (hq₁ : 1 < q) (hq₂ : q < 2)
    (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) {θ : ℝ} (hθ : 0 ≤ θ) (x : H) (i : ι) :
    b.repr ((b.fractionalCosineFamily q hq₁ hq₂ μ hμ).cosOp θ x) i =
      Real.mittagLeffler q 1 (-μ i * θ ^ q) * b.repr x i := by
  rw [b.cosOp_fractionalCosineFamily_of_nonneg q hq₁ hq₂ μ hμ hθ, b.repr_spectralMultiplier]

/-- Unconditional orthogonal series expansion of $C_q(\theta) x$ ($\theta \ge 0$):
$C_q(\theta) x = \sum_{i \in \iota} E_{q, 1}(-\mu_i \theta^q) \langle e_i, x \rangle e_i$. -/
theorem hasSum_cosOp_apply (q : ℝ) (hq₁ : 1 < q) (hq₂ : q < 2)
    (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) {θ : ℝ} (hθ : 0 ≤ θ) (x : H) :
    HasSum (fun i ↦ (Real.mittagLeffler q 1 (-μ i * θ ^ q) * b.repr x i) • b i)
      ((b.fractionalCosineFamily q hq₁ hq₂ μ hμ).cosOp θ x) :=
  (b.hasSum_repr ((b.fractionalCosineFamily q hq₁ hq₂ μ hμ).cosOp θ x)).congr_fun fun i ↦ by
    rw [b.repr_cosOp_apply q hq₁ hq₂ μ hμ hθ]

/-- Action of $C_q(\theta)$ ($\theta \ge 0$) on basis vectors:
$C_q(\theta) e_i = E_{q, 1}(-\mu_i \theta^q) e_i$. -/
@[simp]
theorem cosOp_basis (q : ℝ) (hq₁ : 1 < q) (hq₂ : q < 2)
    (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) {θ : ℝ} (hθ : 0 ≤ θ) (i : ι) :
    (b.fractionalCosineFamily q hq₁ hq₂ μ hμ).cosOp θ (b i) =
      Real.mittagLeffler q 1 (-μ i * θ ^ q) • b i := by
  rw [b.cosOp_fractionalCosineFamily_of_nonneg q hq₁ hq₂ μ hμ hθ,
    b.spectralMultiplier_apply_basis]

end CosineFamily

end HilbertBasis

end
