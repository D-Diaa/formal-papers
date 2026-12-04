module

public import PaperLib.Probability.ParabolicSPDE.CovarianceModes
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.Floor

/-!
# `L²` Martingale Calculus for Random-Environment Superprocesses

This module derives the foundational pairing, covariance-positivity, Fubini, and `L²` martingale
identities for any solution `X` of `IsSuperprocessMartingaleSolution ℱ P μ g X` with admissible
covariance kernel `g`:

* **Pairing, `nnvolume`, and covariance positivity**:
  `setIntegral_Ioc_nnvolume_eq_intervalIntegral`, `tendsto_sum_sq_measurePairing_cov`,
  `integral_integral_cov_nonneg`, `abs_integral_integral_cov_le`, and
  `aestronglyMeasurable_uncurry_of_ae_continuous`.
* **`L²` martingale calculus**: `martingale_integral_mul_sub_eq_zero`,
  `IsSuperprocessMartingaleSolution.integral_mul_testMartingale_sub_eq_zero`,
  `IsSuperprocessMartingaleSolution.integral_mul_sq_testMartingale_sub_eq`,
  `IsSuperprocessMartingaleSolution.integral_totalMass_sq_le`, and
  `IsSuperprocessMartingaleSolution.integral_sq_measurePairing_sub_le`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace Laplacian TauCeti
open scoped NNReal ENNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Basic Pairing, `nnvolume`, Covariance, and Fubini Lemmas -/

section BasicLemmas

variable {d : ℕ}

/-- Convert a `nnvolume` set integral over `Ioc a b` to a real interval integral. -/
theorem setIntegral_Ioc_nnvolume_eq_intervalIntegral {a b : ℝ≥0} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ s in Ioc a b, f (s : ℝ) ∂nnvolume = ∫ s in (a : ℝ)..(b : ℝ), f s := by
  rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hab)]
  have hsub : Ioc (a : ℝ) (b : ℝ) ⊆ Ici (0 : ℝ) := fun x hx ↦
    le_trans (NNReal.coe_nonneg a) hx.1.le
  have hrestr : (volume : Measure ℝ).restrict (Ioc (a : ℝ) (b : ℝ)) =
      (nnvolume.map ((↑) : ℝ≥0 → ℝ)).restrict (Ioc (a : ℝ) (b : ℝ)) := by
    rw [TauCeti.map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr hsub]
  have he : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isEmbedding_coe.measurableEmbedding (NNReal.range_coe ▸ measurableSet_Ici)
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (a : ℝ) (b : ℝ) = Ioc a b := by
    ext x; simp [mem_Ioc]
  rw [hrestr, he.setIntegral_map f (Ioc (a : ℝ) (b : ℝ)), hpre]

/-- Bounded measurable functions are integrable against any finite measure. -/
private lemma integrable_of_measurable_bdd {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hC x)

/-- Upper bound `|⟨f, ν⟩| ≤ C * ν.real univ` for `|f| ≤ C`. -/
theorem measurePairing_abs_le {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {f : α → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    |measurePairing f ν| ≤ C * ν.real Set.univ := by
  rw [measurePairing_apply]
  have h1 : ‖∫ x, f x ∂ν‖ ≤ C * ν.real Set.univ :=
    norm_integral_le_of_norm_le_const (ae_of_all _ fun x ↦ by
      simpa only [Real.norm_eq_abs] using hC x)
  simpa only [Real.norm_eq_abs] using h1

/-- Nonnegativity of `⟨f, ν⟩` for nonnegative `f`. -/
theorem measurePairing_nonneg {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ measurePairing f ν :=
  integral_nonneg hf

/-- Linearity of `measurePairing` under addition. -/
theorem measurePairing_add {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {f₁ f₂ : α → ℝ} (hf₁ : Measurable f₁) (hb₁ : ∃ C, ∀ x, |f₁ x| ≤ C)
    (hf₂ : Measurable f₂) (hb₂ : ∃ C, ∀ x, |f₂ x| ≤ C) :
    measurePairing (fun x ↦ f₁ x + f₂ x) ν = measurePairing f₁ ν + measurePairing f₂ ν := by
  obtain ⟨C₁, hC₁⟩ := hb₁
  obtain ⟨C₂, hC₂⟩ := hb₂
  exact integral_add (integrable_of_measurable_bdd hf₁ hC₁) (integrable_of_measurable_bdd hf₂ hC₂)

/-- Linearity of `measurePairing` under subtraction. -/
theorem measurePairing_sub {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {f₁ f₂ : α → ℝ} (hf₁ : Measurable f₁) (hb₁ : ∃ C, ∀ x, |f₁ x| ≤ C)
    (hf₂ : Measurable f₂) (hb₂ : ∃ C, ∀ x, |f₂ x| ≤ C) :
    measurePairing (fun x ↦ f₁ x - f₂ x) ν = measurePairing f₁ ν - measurePairing f₂ ν := by
  obtain ⟨C₁, hC₁⟩ := hb₁
  obtain ⟨C₂, hC₂⟩ := hb₂
  exact integral_sub (integrable_of_measurable_bdd hf₁ hC₁) (integrable_of_measurable_bdd hf₂ hC₂)

/-- Linearity of `measurePairing` under scalar multiplication. -/
theorem measurePairing_const_mul {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (c : ℝ) (f : α → ℝ) :
    measurePairing (fun x ↦ c * f x) ν = c * measurePairing f ν :=
  integral_const_mul c f

/-- Mode expansion of the quadratic covariance form `∫∫ g(x, y) f(x) f(y) dν dν`. -/
theorem tendsto_sum_sq_measurePairing_cov
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hCg : 0 ≤ C_g) (hh_cont : ∀ k, Continuous (h k))
    (hh_sq : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (hh_bdd : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g)
    (hh_lim : ∀ x y, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, h k x * h k y) atTop (𝓝 (g (x, y))))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (measurePairing (fun x ↦ h k x * f x) ν) ^ 2)
      atTop (𝓝 (∫ x, (∫ y, g (x, y) * f x * f y ∂ν) ∂ν)) := by
  have hM_nn : 0 ≤ M := (abs_nonneg (f 0)).trans (hM 0)
  have hh_single : ∀ k x, |h k x| ≤ Real.sqrt C_g := fun k x ↦ by
    have h1 : (h k x) ^ 2 ≤ C_g := by
      have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
      exact (Finset.single_le_sum (f := fun j ↦ (h j x) ^ 2)
        (fun j _ ↦ sq_nonneg _) hmem).trans (hh_sq (k + 1) x)
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt h1
  have hhf_int : ∀ k, Integrable (fun x ↦ h k x * f x) ν := fun k ↦ by
    refine integrable_of_measurable_bdd ((hh_cont k).measurable.mul hf) (C := Real.sqrt C_g * M)
      fun x ↦ ?_
    rw [abs_mul]
    exact mul_le_mul (hh_single k x) (hM x) (abs_nonneg _) (Real.sqrt_nonneg _)
  have hinner : ∀ x, Tendsto
      (fun N ↦ ∑ k ∈ Finset.range N, h k x * f x * measurePairing (fun y ↦ h k y * f y) ν)
      atTop (𝓝 (∫ y, g (x, y) * f x * f y ∂ν)) := by
    intro x
    have hrew : ∀ N, ∑ k ∈ Finset.range N, h k x * f x * measurePairing (fun y ↦ h k y * f y) ν =
        ∫ y, (∑ k ∈ Finset.range N, h k x * h k y) * f x * f y ∂ν := by
      intro N
      have hterm : ∀ k ∈ Finset.range N,
          h k x * f x * measurePairing (fun y ↦ h k y * f y) ν =
          ∫ y, (h k x * h k y) * f x * f y ∂ν := fun k _ ↦ by
        rw [measurePairing_apply, ← integral_const_mul]
        congr 1; ext y; ring
      rw [Finset.sum_congr rfl hterm, ← integral_finsetSum]
      · congr 1; ext y; rw [Finset.sum_mul, Finset.sum_mul]
      · intro k _
        have h1 := (hhf_int k).const_mul (h k x * f x)
        exact h1.congr (ae_of_all _ fun y ↦ by ring)
    simp_rw [hrew]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C_g * M ^ 2) ?_ (integrable_const _)
      ?_ ?_
    · intro N
      have hmeas : Measurable (fun y ↦ (∑ k ∈ Finset.range N, h k x * h k y) * f x * f y) :=
        ((Finset.measurable_sum _ fun k _ ↦
          measurable_const.mul (hh_cont k).measurable).mul measurable_const).mul hf
      exact hmeas.aestronglyMeasurable
    · intro N
      refine ae_of_all _ fun y ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |∑ k ∈ Finset.range N, h k x * h k y| * |f x| * |f y|
          ≤ C_g * M * M := mul_le_mul (mul_le_mul (hh_bdd N x y) (hM x) (abs_nonneg _) hCg)
            (hM y) (abs_nonneg _) (mul_nonneg hCg hM_nn)
        _ = C_g * M ^ 2 := by ring
    · refine ae_of_all _ fun y ↦ ((hh_lim x y).mul_const (f x)).mul_const (f y)
  have houter : ∀ N, ∑ k ∈ Finset.range N, (measurePairing (fun x ↦ h k x * f x) ν) ^ 2 =
      ∫ x, (∑ k ∈ Finset.range N, h k x * f x * measurePairing (fun y ↦ h k y * f y) ν) ∂ν := by
    intro N
    rw [integral_finsetSum _ fun k _ ↦ (hhf_int k).mul_const _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_mul_const, measurePairing_apply, sq]
  simp_rw [houter]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ C_g * M ^ 2 * ν.real Set.univ) ?_
    (integrable_const _) ?_ (ae_of_all _ hinner)
  · intro N
    have hmeas : Measurable (fun x ↦ ∑ k ∈ Finset.range N,
        h k x * f x * measurePairing (fun y ↦ h k y * f y) ν) :=
      Finset.measurable_sum _ fun k _ ↦ (((hh_cont k).measurable.mul hf).mul measurable_const)
    exact hmeas.aestronglyMeasurable
  · intro N
    refine ae_of_all _ fun x ↦ ?_
    have hrew : ∑ k ∈ Finset.range N, h k x * f x * measurePairing (fun y ↦ h k y * f y) ν =
        ∫ y, (∑ k ∈ Finset.range N, h k x * h k y) * f x * f y ∂ν := by
      have hterm : ∀ k ∈ Finset.range N,
          h k x * f x * measurePairing (fun y ↦ h k y * f y) ν =
          ∫ y, (h k x * h k y) * f x * f y ∂ν := fun k _ ↦ by
        rw [measurePairing_apply, ← integral_const_mul]
        congr 1; ext y; ring
      rw [Finset.sum_congr rfl hterm, ← integral_finsetSum]
      · congr 1; ext y; rw [Finset.sum_mul, Finset.sum_mul]
      · intro k _; exact ((hhf_int k).const_mul (h k x * f x)).congr (ae_of_all _ fun y ↦ by ring)
    rw [hrew]
    refine norm_integral_le_of_norm_le_const (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |∑ k ∈ Finset.range N, h k x * h k y| * |f x| * |f y|
        ≤ C_g * M * M := mul_le_mul (mul_le_mul (hh_bdd N x y) (hM x) (abs_nonneg _) hCg)
          (hM y) (abs_nonneg _) (mul_nonneg hCg hM_nn)
      _ = C_g * M ^ 2 := by ring

/-- Nonnegativity of `∫∫ g(x, y) f(x) f(y) dν dν` for any admissible covariance `g`. -/
theorem integral_integral_cov_nonneg
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsEnvironmentCovariance g)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (hM : ∃ M, ∀ x, |f x| ≤ M) :
    0 ≤ ∫ x, (∫ y, g (x, y) * f x * f y ∂ν) ∂ν := by
  obtain ⟨M, hM⟩ := hM
  obtain ⟨C_g, h, hCg_nn, hCg, hh_cont, hh_sq, hh_bdd, hh_lim, _, _⟩ := exists_covariance_modes hg
  have hsq' : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g := fun N x ↦
    (hh_sq N x).trans ((le_abs_self _).trans (hCg (x, x)))
  have htend := tendsto_sum_sq_measurePairing_cov hCg_nn hh_cont hsq' hh_bdd hh_lim ν hf hM
  exact ge_of_tendsto' htend fun N ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _

/-- Upper bound `|∫∫ g(x, y) f(x) f(y) dν dν| ≤ C_g * M^2 * (ν.real univ)^2`. -/
theorem abs_integral_integral_cov_le
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {C_g : ℝ} (hCg_nn : 0 ≤ C_g) (hCg : ∀ p, |g p| ≤ C_g)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    |∫ x, (∫ y, g (x, y) * f x * f y ∂ν) ∂ν| ≤ C_g * M ^ 2 * (ν.real Set.univ) ^ 2 := by
  have hM_nn : 0 ≤ M := (abs_nonneg (f 0)).trans (hM 0)
  have h1 : ∀ x, ‖∫ y, g (x, y) * f x * f y ∂ν‖ ≤ C_g * M ^ 2 * ν.real Set.univ := fun x ↦ by
    refine norm_integral_le_of_norm_le_const (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |g (x, y)| * |f x| * |f y|
        ≤ C_g * M * M := mul_le_mul (mul_le_mul (hCg (x, y)) (hM x) (abs_nonneg _) hCg_nn)
          (hM y) (abs_nonneg _) (mul_nonneg hCg_nn hM_nn)
      _ = C_g * M ^ 2 := by ring
  have h2 : ‖∫ x, (∫ y, g (x, y) * f x * f y ∂ν) ∂ν‖ ≤
      (C_g * M ^ 2 * ν.real Set.univ) * ν.real Set.univ :=
    norm_integral_le_of_norm_le_const (ae_of_all ν h1)
  rw [Real.norm_eq_abs] at h2
  calc |∫ x, (∫ y, g (x, y) * f x * f y ∂ν) ∂ν|
      ≤ C_g * M ^ 2 * ν.real Set.univ * ν.real Set.univ := h2
    _ = C_g * M ^ 2 * (ν.real Set.univ) ^ 2 := by ring

/-- Joint `AEStronglyMeasurable` for a process that is measurable at each time and a.s. continuous
in time. -/
theorem aestronglyMeasurable_uncurry_of_ae_continuous {Ω : Type*} [MeasurableSpace Ω]
    {μt : Measure ℝ≥0} {P : Measure Ω}
    {H : ℝ≥0 → Ω → ℝ} (hmeas : ∀ t, StronglyMeasurable (H t))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ H t ω)) :
    AEStronglyMeasurable (Function.uncurry H) (μt.prod P) := by
  let tgrid : ℕ → ℕ → ℝ≥0 := fun n k ↦ ⟨(k : ℝ) / ((n : ℝ) + 1), by positivity⟩
  let Hn : ℕ → ℝ≥0 × Ω → ℝ := fun n p ↦
    H (tgrid n (Nat.floor (((n : ℝ) + 1) * (p.1 : ℝ)))) p.2
  have hHn_meas : ∀ n, AEStronglyMeasurable (Hn n) (μt.prod P) := by
    intro n
    have hcomp : Measurable (fun p : ℝ≥0 × Ω ↦ (Nat.floor (((n : ℝ) + 1) * (p.1 : ℝ)), p.2)) :=
      (Nat.measurable_floor.comp
        ((measurable_const.mul NNReal.continuous_coe.measurable).comp measurable_fst)).prodMk
        measurable_snd
    have hpair : Measurable (fun q : ℕ × Ω ↦ H (tgrid n q.1) q.2) := by
      intro s hs
      have heq : (fun q : ℕ × Ω ↦ H (tgrid n q.1) q.2) ⁻¹' s =
          ⋃ k : ℕ, ({k} : Set ℕ) ×ˢ (H (tgrid n k) ⁻¹' s) := by
        ext ⟨k, ω⟩; simp
      rw [heq]
      exact MeasurableSet.iUnion fun k ↦
        (measurableSet_singleton k).prod ((hmeas (tgrid n k)).measurable hs)
    exact (hpair.comp hcomp).aestronglyMeasurable
  have hae : ∀ᵐ p ∂(μt.prod P), Tendsto (fun n ↦ Hn n p) atTop (𝓝 (Function.uncurry H p)) := by
    have hprod : ∀ᵐ p : ℝ≥0 × Ω ∂(μt.prod P), Continuous (fun t : ℝ≥0 ↦ H t p.2) :=
      Measure.quasiMeasurePreserving_snd.ae hcont
    filter_upwards [hprod] with ⟨t, ω⟩ hω
    have ht_lim : Tendsto (fun n : ℕ ↦ tgrid n (Nat.floor (((n : ℝ) + 1) * (t : ℝ))))
        atTop (𝓝 t) := by
      rw [← NNReal.tendsto_coe]
      refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq]
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hfl1 : (Nat.floor (((n : ℝ) + 1) * (t : ℝ)) : ℝ) ≤ ((n : ℝ) + 1) * (t : ℝ) :=
        Nat.floor_le (by positivity)
      have hfl2 : ((n : ℝ) + 1) * (t : ℝ) - 1 < (Nat.floor (((n : ℝ) + 1) * (t : ℝ)) : ℝ) := by
        linarith [Nat.lt_floor_add_one (((n : ℝ) + 1) * (t : ℝ))]
      have hdiv1 : (Nat.floor (((n : ℝ) + 1) * (t : ℝ)) : ℝ) / ((n : ℝ) + 1) ≤ (t : ℝ) := by
        rw [div_le_iff₀ hpos]; linarith
      have hdiv2 : (t : ℝ) - 1 / ((n : ℝ) + 1) <
          (Nat.floor (((n : ℝ) + 1) * (t : ℝ)) : ℝ) / ((n : ℝ) + 1) := by
        rw [lt_div_iff₀ hpos, sub_mul, div_mul_cancel₀ _ hpos.ne']; linarith
      have habs : |(tgrid n (Nat.floor (((n : ℝ) + 1) * (t : ℝ))) : ℝ) - (t : ℝ)| <
          1 / ((n : ℝ) + 1) := by
        change |(Nat.floor (((n : ℝ) + 1) * (t : ℝ)) : ℝ) / ((n : ℝ) + 1) - (t : ℝ)| < _
        rw [abs_lt]; constructor <;> linarith
      have hlt : 1 / ((n : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ hpos]
        have hN' : (1 : ℝ) / ε < (n : ℝ) + 1 :=
          hN.trans_le (by exact_mod_cast (Nat.le_succ n).trans' hn)
        have := (div_lt_iff₀ hε).mp hN'
        linarith
      exact habs.trans hlt
    exact (hω.tendsto t).comp ht_lim
  exact aestronglyMeasurable_of_tendsto_ae atTop hHn_meas hae

end BasicLemmas

/-! ### 2. `L²` Martingale Calculus, Total-Mass Bounds, and Increment Estimates -/

section L2MartingaleCalculus

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {μ : Measure (EuclideanSpace ℝ (Fin d))}
  {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
  {X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))}

/-- Orthogonality of martingale increments against `ℱ_s`-measurable weights. -/
theorem martingale_integral_mul_sub_eq_zero [IsProbabilityMeasure P]
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P) {s t : ℝ≥0} (hst : s ≤ t)
    {W : Ω → ℝ} (hW : StronglyMeasurable[ℱ s] W)
    (hWt : Integrable (fun ω ↦ W ω * M t ω) P) (hWs : Integrable (fun ω ↦ W ω * M s ω) P) :
    ∫ ω, W ω * (M t ω - M s ω) ∂P = 0 := by
  have hint : Integrable (W * (M t - M s)) P := by
    have : W * (M t - M s) = (fun ω ↦ W ω * M t ω) - (fun ω ↦ W ω * M s ω) := by
      ext ω; simp [mul_sub]
    rw [this]; exact hWt.sub hWs
  have hMs : P[M s | ℱ s] =ᵐ[P] M s :=
    Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le s) (hM.stronglyAdapted s)
      (hM.integrable s))
  have hce_sub : P[M t - M s | ℱ s] =ᵐ[P] 0 := by
    filter_upwards [condExp_sub (hM.integrable t) (hM.integrable s) (ℱ s),
      hM.condExp_ae_eq hst, hMs] with ω h1 h2 h3
    simp [h1, h2, h3]
  have hpull : P[W * (M t - M s) | ℱ s] =ᵐ[P] W * P[M t - M s | ℱ s] :=
    condExp_mul_of_stronglyMeasurable_left hW hint ((hM.integrable t).sub (hM.integrable s))
  calc ∫ ω, W ω * (M t ω - M s ω) ∂P
      = ∫ ω, (W * (M t - M s)) ω ∂P := rfl
    _ = ∫ ω, P[W * (M t - M s) | ℱ s] ω ∂P := (integral_condExp (ℱ.le s)).symm
    _ = ∫ ω, (W * P[M t - M s | ℱ s]) ω ∂P := integral_congr_ae hpull
    _ = ∫ _, (0 : ℝ) ∂P := integral_congr_ae (by filter_upwards [hce_sub] with ω hω; simp [hω])
    _ = 0 := integral_zero _ _

/-- Orthogonality of test-martingale increments against bounded `ℱ_s`-measurable weights. -/
theorem IsSuperprocessMartingaleSolution.integral_mul_testMartingale_sub_eq_zero
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsBoundedC2 f) {s t : ℝ≥0} (hst : s ≤ t) {W : Ω → ℝ}
    (hW : StronglyMeasurable[ℱ s] W) {C_W : ℝ} (hCW : ∀ ω, |W ω| ≤ C_W) :
    ∫ ω, W ω * (superprocessTestMartingale X f t ω - superprocessTestMartingale X f s ω) ∂P =
      0 := by
  have : IsProbabilityMeasure P := hX.1
  have hmp := hX.2.2.2.2.2.2 f hf
  have hW_int : ∀ r, Integrable (fun ω ↦ W ω * superprocessTestMartingale X f r ω) P := fun r ↦
    ((hmp.2.1 r).1.integrable one_le_two).bdd_mul (hW.mono (ℱ.le s)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hCW ω)
  exact martingale_integral_mul_sub_eq_zero hmp.1 hst hW (hW_int t) (hW_int s)

/-- Conditional quadratic-variation identity for test-martingale increments against bounded
`ℱ_s`-measurable weights. -/
theorem IsSuperprocessMartingaleSolution.integral_mul_sq_testMartingale_sub_eq
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsBoundedC2 f) {s t : ℝ≥0} (hst : s ≤ t) {W : Ω → ℝ}
    (hW : StronglyMeasurable[ℱ s] W) {C_W : ℝ} (hCW : ∀ ω, |W ω| ≤ C_W) :
    ∫ ω, W ω * (superprocessTestMartingale X f t ω - superprocessTestMartingale X f s ω) ^ 2 ∂P =
      ∫ ω, W ω * (superprocessQuadVar g X f t ω - superprocessQuadVar g X f s ω) ∂P := by
  have : IsProbabilityMeasure P := hX.1
  have hmp := hX.2.2.2.2.2.2 f hf
  have hW_meas : AEStronglyMeasurable W P := (hW.mono (ℱ.le s)).aestronglyMeasurable
  have hW_bdd : ∀ᵐ ω ∂P, ‖W ω‖ ≤ C_W :=
    ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hCW ω
  let M := superprocessTestMartingale X f
  let Q := superprocessQuadVar g X f
  have hMQ_int : ∀ r, Integrable (fun ω ↦ W ω * ((M r ω) ^ 2 - Q r ω)) P := fun r ↦
    (((hmp.2.1 r).1.integrable_sq).sub (hmp.2.1 r).2).bdd_mul hW_meas hW_bdd
  have h1 : ∫ ω, W ω * (((M t ω) ^ 2 - Q t ω) - ((M s ω) ^ 2 - Q s ω)) ∂P = 0 :=
    martingale_integral_mul_sub_eq_zero hmp.2.2 hst hW (hMQ_int t) (hMQ_int s)
  have hWMs_meas : StronglyMeasurable[ℱ s] (fun ω ↦ 2 * W ω * M s ω) :=
    (stronglyMeasurable_const.mul hW).mul (hmp.1.stronglyAdapted s)
  have hWMs_L2 : MemLp (fun ω ↦ 2 * W ω * M s ω) 2 P := by
    have h2W : MemLp (fun ω ↦ 2 * W ω) ⊤ P :=
      memLp_top_of_bound (hW_meas.const_mul 2) (2 * max C_W 0) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_mul_of_nonneg_left ((hCW ω).trans (le_max_left _ _)) (by norm_num))
    have hmul : MemLp (M s * fun ω ↦ 2 * W ω) 2 P := (hmp.2.1 s).1.mul h2W
    exact hmul.ae_eq (ae_of_all _ fun ω ↦ by simp [mul_comm])
  have h2 : ∫ ω, (2 * W ω * M s ω) * (M t ω - M s ω) ∂P = 0 :=
    martingale_integral_mul_sub_eq_zero hmp.1 hst hWMs_meas
      (hWMs_L2.integrable_mul (hmp.2.1 t).1) (hWMs_L2.integrable_mul (hmp.2.1 s).1)
  have hsq_int : Integrable (fun ω ↦ W ω * (M t ω - M s ω) ^ 2) P :=
    (((hmp.2.1 t).1.sub (hmp.2.1 s).1).integrable_sq).bdd_mul hW_meas hW_bdd
  have hQ_int : Integrable (fun ω ↦ W ω * (Q t ω - Q s ω)) P :=
    ((hmp.2.1 t).2.sub (hmp.2.1 s).2).bdd_mul hW_meas hW_bdd
  have h1_int : Integrable (fun ω ↦ W ω * (((M t ω) ^ 2 - Q t ω) - ((M s ω) ^ 2 - Q s ω))) P :=
    ((hMQ_int t).sub (hMQ_int s)).congr (ae_of_all _ fun ω ↦ by simp only [Pi.sub_apply]; ring)
  have h2_int : Integrable (fun ω ↦ (2 * W ω * M s ω) * (M t ω - M s ω)) P :=
    hWMs_L2.integrable_mul ((hmp.2.1 t).1.sub (hmp.2.1 s).1)
  have halg : ∀ ω, W ω * (M t ω - M s ω) ^ 2 - W ω * (Q t ω - Q s ω) =
      W ω * (((M t ω) ^ 2 - Q t ω) - ((M s ω) ^ 2 - Q s ω)) -
        (2 * W ω * M s ω) * (M t ω - M s ω) := fun ω ↦ by ring
  have hdiff : ∫ ω, (W ω * (M t ω - M s ω) ^ 2 - W ω * (Q t ω - Q s ω)) ∂P = 0 := by
    simp_rw [halg]
    rw [integral_sub h1_int h2_int, h1, h2, sub_self]
  rw [integral_sub hsq_int hQ_int] at hdiff
  linarith

/-- Total mass second moment is nondecreasing in time: `E[X_s(ℝ^d)^2] ≤ E[X_t(ℝ^d)^2]` for `s ≤ t`.
-/
theorem IsSuperprocessMartingaleSolution.integral_totalMass_sq_le
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, ((X s ω).real Set.univ) ^ 2 ∂P ≤ ∫ ω, ((X t ω).real Set.univ) ^ 2 ∂P := by
  have : IsProbabilityMeasure P := hX.1
  have h1_c2 := isBoundedC2_one d
  have hmp := hX.2.2.2.2.2.2 _ h1_c2
  have hY_ad := (hX.2.2.2.2.1 (fun _ ↦ (1 : ℝ)) measurable_const ⟨1, fun _ ↦ by norm_num⟩).1
  have hY_L2 := (hX.2.2.2.2.1 (fun _ ↦ (1 : ℝ)) measurable_const ⟨1, fun _ ↦ by norm_num⟩).2
  let M1 := superprocessTestMartingale X (fun _ ↦ (1 : ℝ))
  have hM1_eq : ∀ r ω, M1 r ω = (X r ω).real Set.univ - (X 0 ω).real Set.univ := fun r ω ↦ by
    simp [M1, superprocessTestMartingale_def]
  have hstep : ∀ ω, (X t ω).real Set.univ = (X s ω).real Set.univ + (M1 t ω - M1 s ω) := fun ω ↦ by
    rw [hM1_eq t ω, hM1_eq s ω]; ring
  have hYs_meas : StronglyMeasurable[ℱ s] (fun ω ↦ (X s ω).real Set.univ) := by
    simpa [measurePairing_const_one] using (hY_ad s).stronglyMeasurable
  have hYs_L2 : MemLp (fun ω ↦ (X s ω).real Set.univ) 2 P := by
    simpa [measurePairing_const_one] using hY_L2 s
  have hcross : ∫ ω, (X s ω).real Set.univ * (M1 t ω - M1 s ω) ∂P = 0 :=
    martingale_integral_mul_sub_eq_zero hmp.1 hst hYs_meas
      (hYs_L2.integrable_mul (hmp.2.1 t).1) (hYs_L2.integrable_mul (hmp.2.1 s).1)
  have hsq : ∀ ω, ((X t ω).real Set.univ) ^ 2 = ((X s ω).real Set.univ) ^ 2 +
      2 * ((X s ω).real Set.univ * (M1 t ω - M1 s ω)) + (M1 t ω - M1 s ω) ^ 2 := fun ω ↦ by
    rw [hstep ω]; ring
  have hinc_L2 : MemLp (fun ω ↦ M1 t ω - M1 s ω) 2 P := (hmp.2.1 t).1.sub (hmp.2.1 s).1
  have hYs_sq : Integrable (fun ω ↦ ((X s ω).real Set.univ) ^ 2) P := hYs_L2.integrable_sq
  have hinc_sq : Integrable (fun ω ↦ (M1 t ω - M1 s ω) ^ 2) P := hinc_L2.integrable_sq
  have hcr_int : Integrable (fun ω ↦ 2 * ((X s ω).real Set.univ * (M1 t ω - M1 s ω))) P :=
    (hYs_L2.integrable_mul hinc_L2).const_mul 2
  have hadd1 : Integrable (fun ω ↦ ((X s ω).real Set.univ) ^ 2 +
      2 * ((X s ω).real Set.univ * (M1 t ω - M1 s ω))) P := hYs_sq.add hcr_int
  rw [integral_congr_ae (ae_of_all _ hsq), integral_add hadd1 hinc_sq,
    integral_add hYs_sq hcr_int, integral_const_mul, hcross, mul_zero, add_zero]
  have hnn : 0 ≤ ∫ ω, (M1 t ω - M1 s ω) ^ 2 ∂P :=
    integral_nonneg fun ω ↦ sq_nonneg (M1 t ω - M1 s ω)
  linarith

/-- Joint measurability of `(s, ω) ↦ ∫∫ g(x, y) f(x) f(y) dX_s dX_s` for continuous bounded `f`. -/
lemma aestronglyMeasurable_cov_uncurry
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X) (hg : IsEnvironmentCovariance g)
    {μt : Measure ℝ≥0}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) (hM : ∃ M, ∀ x, |f x| ≤ M) :
    AEStronglyMeasurable
      (fun p : ℝ≥0 × Ω ↦ ∫ x, (∫ y, g (x, y) * f x * f y ∂(X p.1 p.2)) ∂(X p.1 p.2))
      (μt.prod P) := by
  have : IsProbabilityMeasure P := hX.1
  obtain ⟨M, hM⟩ := hM
  obtain ⟨C_g, h, hCg_nn, hCg, hh_cont, hh_sq, hh_bdd, hh_lim, _, _⟩ := exists_covariance_modes hg
  have hsq' : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g := fun N x ↦
    (hh_sq N x).trans ((le_abs_self _).trans (hCg (x, x)))
  have hterm_meas : ∀ k, AEStronglyMeasurable
      (fun p : ℝ≥0 × Ω ↦ (measurePairing (fun x ↦ h k x * f x) (X p.1 p.2)) ^ 2) (μt.prod P) := by
    intro k
    have hhk_bdd : ∃ C, ∀ x, |h k x * f x| ≤ C := by
      refine ⟨Real.sqrt C_g * max M 0, fun x ↦ ?_⟩
      have h1 : (h k x) ^ 2 ≤ C_g :=
        (Finset.single_le_sum (f := fun j ↦ (h j x) ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans (hsq' (k + 1) x)
      rw [abs_mul]
      exact mul_le_mul (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1)
        ((hM x).trans (le_max_left _ _)) (abs_nonneg _) (Real.sqrt_nonneg _)
    have hcont_k : Continuous (fun x ↦ h k x * f x) := (hh_cont k).mul hf
    have had := (hX.2.2.2.2.1 _ hcont_k.measurable hhk_bdd).1
    have hpath := ae_of_all P (hX.2.2.2.2.2.1 _ hcont_k hhk_bdd)
    exact (aestronglyMeasurable_uncurry_of_ae_continuous
      (fun t ↦ ((had t).mono (ℱ.le t) le_rfl).stronglyMeasurable) hpath).pow 2
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
    (fun N ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun k _ ↦ hterm_meas k)
    (ae_of_all _ fun ⟨s, ω⟩ ↦ ?_)
  have : IsFiniteMeasure (X s ω) := hX.2.2.1 s ω
  exact tendsto_sum_sq_measurePairing_cov hCg_nn hh_cont hsq' hh_bdd hh_lim (X s ω)
    hf.measurable hM

/-- Integrability of the quadratic variation integrand on `Ioc a b × Ω`. -/
lemma integrable_quadVar_integrand_prod
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X) (hg : IsEnvironmentCovariance g)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) (hM : ∃ M, ∀ x, |f x| ≤ M)
    (a b : ℝ≥0) :
    Integrable (fun p : ℝ≥0 × Ω ↦
      measurePairing (fun x ↦ (f x) ^ 2) (X p.1 p.2) +
        ∫ x, (∫ y, g (x, y) * f x * f y ∂(X p.1 p.2)) ∂(X p.1 p.2))
      ((nnvolume.restrict (Ioc a b)).prod P) := by
  have : IsProbabilityMeasure P := hX.1
  have : IsFiniteMeasure (nnvolume.restrict (Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  obtain ⟨M, hM⟩ := hM
  obtain ⟨C_g, hCg⟩ := hg.2.1
  set Cg := max C_g 0
  set M0 := max M 0
  have hCg_nn : 0 ≤ Cg := le_max_right _ _
  have hM0_nn : 0 ≤ M0 := le_max_right _ _
  have hf2_cont : Continuous (fun x ↦ (f x) ^ 2) := hf.pow 2
  have hf2_bdd : ∃ C, ∀ x, |(f x) ^ 2| ≤ C := by
    refine ⟨M0 ^ 2, fun x ↦ ?_⟩
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((hM x).trans (le_max_left _ _)) 2
  have hmeas1 : AEStronglyMeasurable
      (fun p : ℝ≥0 × Ω ↦ measurePairing (fun x ↦ (f x) ^ 2) (X p.1 p.2))
      ((nnvolume.restrict (Ioc a b)).prod P) :=
    aestronglyMeasurable_uncurry_of_ae_continuous
      (fun t ↦ (((hX.2.2.2.2.1 _ hf2_cont.measurable hf2_bdd).1 t).mono (ℱ.le t)
        le_rfl).stronglyMeasurable)
      (ae_of_all P (hX.2.2.2.2.2.1 _ hf2_cont hf2_bdd))
  have hmeas2 := aestronglyMeasurable_cov_uncurry hX hg
    (μt := nnvolume.restrict (Ioc a b)) hf ⟨M, hM⟩
  have hmeas12 : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦
      measurePairing (fun x ↦ (f x) ^ 2) (X p.1 p.2) +
        ∫ x, (∫ y, g (x, y) * f x * f y ∂(X p.1 p.2)) ∂(X p.1 p.2))
      ((nnvolume.restrict (Ioc a b)).prod P) := hmeas1.add hmeas2
  rw [integrable_prod_iff hmeas12]
  have hY2_int : ∀ r, Integrable (fun ω ↦ ((X r ω).real Set.univ) ^ 2) P := fun r ↦ by
    simpa [measurePairing_const_one] using
      ((hX.2.2.2.2.1 (fun _ ↦ (1 : ℝ)) measurable_const ⟨1, fun _ ↦ by norm_num⟩).2 r).integrable_sq
  have hY_int : ∀ r, Integrable (fun ω ↦ (X r ω).real Set.univ) P := fun r ↦ by
    simpa [measurePairing_const_one] using
      ((hX.2.2.2.2.1 (fun _ ↦ (1 : ℝ)) measurable_const
        ⟨1, fun _ ↦ by norm_num⟩).2 r).integrable one_le_two
  have hpt : ∀ s ω, ‖measurePairing (fun x ↦ (f x) ^ 2) (X s ω) +
      ∫ x, (∫ y, g (x, y) * f x * f y ∂(X s ω)) ∂(X s ω)‖ ≤
      M0 ^ 2 * (X s ω).real Set.univ + Cg * M0 ^ 2 * ((X s ω).real Set.univ) ^ 2 := by
    intro s ω
    have : IsFiniteMeasure (X s ω) := hX.2.2.1 s ω
    have hf2_le : ∀ x, |(f x) ^ 2| ≤ M0 ^ 2 := fun x ↦ by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((hM x).trans (le_max_left _ _)) 2
    have h1 := measurePairing_abs_le (ν := X s ω) hf2_le
    have h2 := abs_integral_integral_cov_le hCg_nn (fun p ↦ (hCg p).trans (le_max_left C_g 0))
      (X s ω) (fun x ↦ (hM x).trans (le_max_left M 0))
    rw [Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hslice_meas : ∀ s, AEStronglyMeasurable
      (fun ω ↦ measurePairing (fun x ↦ (f x) ^ 2) (X s ω) +
        ∫ x, (∫ y, g (x, y) * f x * f y ∂(X s ω)) ∂(X s ω)) P := by
    intro s
    have hm1 : AEStronglyMeasurable (fun ω ↦ measurePairing (fun x ↦ (f x) ^ 2) (X s ω)) P :=
      (((hX.2.2.2.2.1 _ hf2_cont.measurable hf2_bdd).1 s).mono (ℱ.le s)
        le_rfl).aestronglyMeasurable
    obtain ⟨Cg', h, hCg'_nn, hCg', hh_cont, hh_sq, hh_bdd, hh_lim, _, _⟩ :=
      exists_covariance_modes hg
    have hsq' : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ Cg' := fun N x ↦
      (hh_sq N x).trans ((le_abs_self _).trans (hCg' (x, x)))
    have hm2 : AEStronglyMeasurable
        (fun ω ↦ ∫ x, (∫ y, g (x, y) * f x * f y ∂(X s ω)) ∂(X s ω)) P := by
      refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
        (f := fun N ω ↦ ∑ k ∈ Finset.range N,
          (measurePairing (fun x ↦ h k x * f x) (X s ω)) ^ 2)
        (fun N ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun k _ ↦ ?_)
        (ae_of_all _ fun ω ↦ ?_)
      · have hhk_bdd : ∃ C, ∀ x, |h k x * f x| ≤ C := by
          refine ⟨Real.sqrt Cg' * M0, fun x ↦ ?_⟩
          have h1 : (h k x) ^ 2 ≤ Cg' :=
            (Finset.single_le_sum (f := fun j ↦ (h j x) ^ 2) (fun _ _ ↦ sq_nonneg _)
              (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans (hsq' (k + 1) x)
          rw [abs_mul]
          exact mul_le_mul (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1)
            ((hM x).trans (le_max_left _ _)) (abs_nonneg _) (Real.sqrt_nonneg _)
        exact ((((hX.2.2.2.2.1 _ ((hh_cont k).measurable.mul hf.measurable) hhk_bdd).1 s).mono
          (ℱ.le s) le_rfl).aestronglyMeasurable).pow 2
      · have : IsFiniteMeasure (X s ω) := hX.2.2.1 s ω
        exact tendsto_sum_sq_measurePairing_cov hCg'_nn hh_cont hsq' hh_bdd hh_lim (X s ω)
          hf.measurable hM
    exact hm1.add hm2
  constructor
  · exact ae_of_all _ fun s ↦ Integrable.mono'
      (((hY_int s).const_mul (M0 ^ 2)).add ((hY2_int s).const_mul (Cg * M0 ^ 2)))
      (hslice_meas s) (ae_of_all _ fun ω ↦ hpt s ω)
  · refine Integrable.of_bound hmeas12.norm.integral_prod_right'
      (M0 ^ 2 * μ.real Set.univ + Cg * M0 ^ 2 * ∫ ω, ((X b ω).real Set.univ) ^ 2 ∂P) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hdom := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
      (((hY_int s).const_mul (M0 ^ 2)).add ((hY2_int s).const_mul (Cg * M0 ^ 2)))
      (ae_of_all _ fun ω ↦ hpt s ω)
    rw [integral_add' ((hY_int s).const_mul _) ((hY2_int s).const_mul _),
      integral_const_mul, integral_const_mul, hX.integral_totalMass_eq s] at hdom
    have hle := hX.integral_totalMass_sq_le hs.2
    exact hdom.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hle (by positivity)))

/-- Additivity of `superprocessQuadVar` over subintervals `Ioc s t` for a.e. `ω`. -/
lemma superprocessQuadVar_sub_eq_setIntegral
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X) (hg : IsEnvironmentCovariance g)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) (hM : ∃ M, ∀ x, |f x| ≤ M)
    {s t : ℝ≥0} (hst : s ≤ t) :
    ∀ᵐ ω ∂P, superprocessQuadVar g X f t ω - superprocessQuadVar g X f s ω =
      ∫ r in Ioc s t, (measurePairing (fun x ↦ (f x) ^ 2) (X r ω) +
        ∫ x, (∫ y, g (x, y) * f x * f y ∂(X r ω)) ∂(X r ω)) ∂nnvolume := by
  have : IsProbabilityMeasure P := hX.1
  have hprod := integrable_quadVar_integrand_prod hX hg hf hM 0 t
  have hint := ((integrable_prod_iff' hprod.aestronglyMeasurable).mp hprod).1
  filter_upwards [hint] with ω hω
  have hω' : IntegrableOn (fun r ↦ measurePairing (fun x ↦ (f x) ^ 2) (X r ω) +
      ∫ x, (∫ y, g (x, y) * f x * f y ∂(X r ω)) ∂(X r ω)) (Ioc (0 : ℝ≥0) t) nnvolume := hω
  rw [superprocessQuadVar_def, superprocessQuadVar_def]
  have hunion : Ioc (0 : ℝ≥0) s ∪ Ioc s t = Ioc (0 : ℝ≥0) t := Ioc_union_Ioc_eq_Ioc bot_le hst
  have hdisj : Disjoint (Ioc (0 : ℝ≥0) s) (Ioc s t) :=
    Ioc_disjoint_Ioc_of_le (le_refl s)
  have h1 : IntegrableOn (fun r ↦ measurePairing (fun x ↦ (f x) ^ 2) (X r ω) +
      ∫ x, (∫ y, g (x, y) * f x * f y ∂(X r ω)) ∂(X r ω)) (Ioc (0 : ℝ≥0) s) nnvolume :=
    hω'.mono_set (Ioc_subset_Ioc_right hst)
  have h2 : IntegrableOn (fun r ↦ measurePairing (fun x ↦ (f x) ^ 2) (X r ω) +
      ∫ x, (∫ y, g (x, y) * f x * f y ∂(X r ω)) ∂(X r ω)) (Ioc s t) nnvolume :=
    hω'.mono_set (Ioc_subset_Ioc_left bot_le)
  rw [← hunion, setIntegral_union hdisj measurableSet_Ioc h1 h2]
  ring

/-- Quantitative `L²` increment bound for `⟨f, X_t⟩ - ⟨f, X_s⟩` when `f ∈ IsBoundedC2`. -/
theorem IsSuperprocessMartingaleSolution.integral_sq_measurePairing_sub_le
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X) (hg : IsEnvironmentCovariance g)
    {C_g : ℝ} (hCg_nn : 0 ≤ C_g) (hCg : ∀ p, |g p| ≤ C_g)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsBoundedC2 f)
    {M₀ M₂ : ℝ} (hM₀ : ∀ x, |f x| ≤ M₀) (hM₂ : ∀ x, |Δ f x| ≤ M₂)
    {s t T : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) :
    ∫ ω, (measurePairing f (X t ω) - measurePairing f (X s ω)) ^ 2 ∂P ≤
      2 * M₀ ^ 2 * (μ.real Set.univ + C_g * ∫ ω, ((X T ω).real Set.univ) ^ 2 ∂P) *
        ((t : ℝ) - (s : ℝ)) +
      2 * M₂ ^ 2 * (∫ ω, ((X T ω).real Set.univ) ^ 2 ∂P) * ((t : ℝ) - (s : ℝ)) ^ 2 := by
  have : IsProbabilityMeasure P := hX.1
  have : IsFiniteMeasure (nnvolume.restrict (Ioc s t)) :=
    ⟨by rw [Measure.restrict_apply_univ, TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  have hmp := hX.2.2.2.2.2.2 f hf
  have hΔ_cont : Continuous (Δ f) := hf.1.continuous_laplacian
  have hΔ_path := ae_of_all P (hX.2.2.2.2.2.1 (Δ f) hΔ_cont ⟨M₂, hM₂⟩)
  have hdecomp : ∀ᵐ ω ∂P, measurePairing f (X t ω) - measurePairing f (X s ω) =
      (superprocessTestMartingale X f t ω - superprocessTestMartingale X f s ω) +
        ∫ r in Ioc s t, measurePairing (Δ f) (X r ω) ∂nnvolume := by
    filter_upwards [hΔ_path] with ω hω
    have hint : IntegrableOn (fun r ↦ measurePairing (Δ f) (X r ω)) (Ioc (0 : ℝ≥0) t) nnvolume :=
      (hω.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hunion : Ioc (0 : ℝ≥0) s ∪ Ioc s t = Ioc (0 : ℝ≥0) t := Ioc_union_Ioc_eq_Ioc bot_le hst
    have hsplit := setIntegral_union (Ioc_disjoint_Ioc_of_le (le_refl s)) measurableSet_Ioc
      (hint.mono_set (Ioc_subset_Ioc_right hst)) (hint.mono_set (Ioc_subset_Ioc_left bot_le))
    rw [hunion] at hsplit
    simp only [superprocessTestMartingale_def, hsplit]; ring
  have hM_sq : ∫ ω, (superprocessTestMartingale X f t ω -
      superprocessTestMartingale X f s ω) ^ 2 ∂P ≤
      M₀ ^ 2 * (μ.real Set.univ + C_g * ∫ ω, ((X T ω).real Set.univ) ^ 2 ∂P) *
        ((t : ℝ) - (s : ℝ)) := by
    have heq := hX.integral_mul_sq_testMartingale_sub_eq hf hst
      (W := fun _ ↦ (1 : ℝ)) stronglyMeasurable_const (C_W := 1) (fun _ ↦ by norm_num)
    simp only [one_mul] at heq
    rw [heq, integral_congr_ae (superprocessQuadVar_sub_eq_setIntegral hX hg hf.continuous
      ⟨M₀, hM₀⟩ hst)]
    have hprod := integrable_quadVar_integrand_prod hX hg hf.continuous ⟨M₀, hM₀⟩ s t
    rw [(integral_prod_symm _ hprod).symm.trans (integral_prod _ hprod)]
    have hY_int : ∀ r, Integrable (fun ω ↦ (X r ω).real Set.univ) P := fun r ↦ by
      simpa [measurePairing_const_one] using
        ((hX.2.2.2.2.1 (fun _ ↦ (1 : ℝ)) measurable_const
          ⟨1, fun _ ↦ by norm_num⟩).2 r).integrable one_le_two
    have hY2_int : ∀ r, Integrable (fun ω ↦ ((X r ω).real Set.univ) ^ 2) P := fun r ↦ by
      simpa [measurePairing_const_one] using
        ((hX.2.2.2.2.1 (fun _ ↦ (1 : ℝ)) measurable_const
          ⟨1, fun _ ↦ by norm_num⟩).2 r).integrable_sq
    have hbd_r : ∀ r ∈ Ioc s t, ∫ ω, (measurePairing (fun x ↦ (f x) ^ 2) (X r ω) +
        ∫ x, (∫ y, g (x, y) * f x * f y ∂(X r ω)) ∂(X r ω)) ∂P ≤
        M₀ ^ 2 * (μ.real Set.univ + C_g * ∫ ω, ((X T ω).real Set.univ) ^ 2 ∂P) := by
      intro r hr
      have hdom : ∀ ω, measurePairing (fun x ↦ (f x) ^ 2) (X r ω) +
          ∫ x, (∫ y, g (x, y) * f x * f y ∂(X r ω)) ∂(X r ω) ≤
          M₀ ^ 2 * (X r ω).real Set.univ + C_g * M₀ ^ 2 * ((X r ω).real Set.univ) ^ 2 := by
        intro ω
        have : IsFiniteMeasure (X r ω) := hX.2.2.1 r ω
        have h1 := (le_abs_self _).trans (measurePairing_abs_le (ν := X r ω)
          (f := fun x ↦ (f x) ^ 2) (C := M₀ ^ 2)
          (fun x ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM₀ x) 2))
        have h2 := (le_abs_self _).trans (abs_integral_integral_cov_le hCg_nn hCg (X r ω) hM₀)
        linarith
      have hslice_int : Integrable (fun ω ↦ measurePairing (fun x ↦ (f x) ^ 2) (X r ω) +
          ∫ x, (∫ y, g (x, y) * f x * f y ∂(X r ω)) ∂(X r ω)) P := by
        have h1 : Integrable (fun ω ↦ measurePairing (fun x ↦ (f x) ^ 2) (X r ω)) P :=
          ((hX.2.2.2.2.1 _ (hf.measurable.pow_const 2)
            ⟨M₀ ^ 2, fun x ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM₀ x) 2⟩).2
              r).integrable one_le_two
        have h2 : Integrable (fun ω ↦ ∫ x, (∫ y, g (x, y) * f x * f y ∂(X r ω)) ∂(X r ω)) P := by
          obtain ⟨Cg', h, hCg'_nn, hCg', hh_cont, hh_sq, hh_bdd, hh_lim, _, _⟩ :=
            exists_covariance_modes hg
          have hsq' : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ Cg' := fun N x ↦
            (hh_sq N x).trans ((le_abs_self _).trans (hCg' (x, x)))
          have hm2 : AEStronglyMeasurable
              (fun ω ↦ ∫ x, (∫ y, g (x, y) * f x * f y ∂(X r ω)) ∂(X r ω)) P := by
            refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
              (f := fun N ω ↦ ∑ k ∈ Finset.range N,
                (measurePairing (fun x ↦ h k x * f x) (X r ω)) ^ 2)
              (fun N ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun k _ ↦ ?_)
              (ae_of_all _ fun ω ↦ ?_)
            · have hhk_bdd : ∃ C, ∀ x, |h k x * f x| ≤ C := by
                refine ⟨Real.sqrt Cg' * M₀, fun x ↦ ?_⟩
                have h1' : (h k x) ^ 2 ≤ Cg' :=
                  (Finset.single_le_sum (f := fun j ↦ (h j x) ^ 2) (fun _ _ ↦ sq_nonneg _)
                    (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans (hsq' (k + 1) x)
                rw [abs_mul]
                exact mul_le_mul (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1')
                  (hM₀ x) (abs_nonneg _) (Real.sqrt_nonneg _)
              exact ((((hX.2.2.2.2.1 _ ((hh_cont k).measurable.mul hf.measurable) hhk_bdd).1 r).mono
                (ℱ.le r) le_rfl).aestronglyMeasurable).pow 2
            · have : IsFiniteMeasure (X r ω) := hX.2.2.1 r ω
              exact tendsto_sum_sq_measurePairing_cov hCg'_nn hh_cont hsq' hh_bdd hh_lim (X r ω)
                hf.measurable hM₀
          refine Integrable.mono' ((hY2_int r).const_mul (C_g * M₀ ^ 2)) hm2
            (ae_of_all _ fun ω ↦ ?_)
          have : IsFiniteMeasure (X r ω) := hX.2.2.1 r ω
          rw [Real.norm_eq_abs]
          exact abs_integral_integral_cov_le hCg_nn hCg (X r ω) hM₀
        exact h1.add h2
      have := integral_mono hslice_int
        (((hY_int r).const_mul (M₀ ^ 2)).add ((hY2_int r).const_mul (C_g * M₀ ^ 2))) hdom
      rw [integral_add' ((hY_int r).const_mul _) ((hY2_int r).const_mul _),
        integral_const_mul, integral_const_mul, hX.integral_totalMass_eq r] at this
      have hle := hX.integral_totalMass_sq_le (hr.2.trans htT)
      have hmul : C_g * M₀ ^ 2 * ∫ ω, ((X r ω).real Set.univ) ^ 2 ∂P ≤
          C_g * M₀ ^ 2 * ∫ ω, ((X T ω).real Set.univ) ^ 2 ∂P :=
        mul_le_mul_of_nonneg_left hle (by positivity)
      linarith
    have hle_int := setIntegral_mono_on hprod.integral_prod_left
      (integrableOn_const (hs := by rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_ne_top))
      measurableSet_Ioc hbd_r
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, TauCeti.nnvolume_Ioc,
      ENNReal.coe_toReal, NNReal.coe_sub hst] at hle_int
    linarith
  have hY2_prod : Integrable (fun p : ℝ≥0 × Ω ↦ ((X p.1 p.2).real Set.univ) ^ 2)
      ((nnvolume.restrict (Ioc s t)).prod P) := by
    have hY_meas : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ ((X p.1 p.2).real Set.univ) ^ 2)
        ((nnvolume.restrict (Ioc s t)).prod P) := by
      have hm : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ (X p.1 p.2).real Set.univ)
          ((nnvolume.restrict (Ioc s t)).prod P) := by
        simpa only [Function.uncurry_def, measurePairing_const_one] using
          aestronglyMeasurable_uncurry_of_ae_continuous
            (μt := nnvolume.restrict (Ioc s t))
            (fun r ↦ (((hX.2.2.2.2.1 (fun _ ↦ (1 : ℝ)) measurable_const
              ⟨1, fun _ ↦ by norm_num⟩).1 r).mono (ℱ.le r) le_rfl).stronglyMeasurable)
            (ae_of_all P (hX.2.2.2.2.2.1 (fun _ ↦ (1 : ℝ)) continuous_const
              ⟨1, fun _ ↦ by norm_num⟩))
      exact hm.pow 2
    rw [integrable_prod_iff hY_meas]
    constructor
    · refine ae_of_all _ fun r ↦ ?_
      simpa [measurePairing_const_one] using
        ((hX.2.2.2.2.1 (fun _ ↦ (1 : ℝ)) measurable_const
          ⟨1, fun _ ↦ by norm_num⟩).2 r).integrable_sq
    · refine Integrable.of_bound hY_meas.norm.integral_prod_right'
        (∫ ω, ((X T ω).real Set.univ) ^ 2 ∂P) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have heq : (fun ω ↦ ‖((X r ω).real Set.univ) ^ 2‖) = fun ω ↦ ((X r ω).real Set.univ) ^ 2 := by
        ext ω; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      rw [heq]
      exact hX.integral_totalMass_sq_le (hr.2.trans htT)
  have hfL2 := (hX.2.2.2.2.1 f hf.measurable ⟨M₀, hM₀⟩).2
  have hD_int_sq : Integrable (fun ω ↦ (∫ r in Ioc s t, measurePairing (Δ f) (X r ω) ∂nnvolume) ^ 2)
      P := by
    have hD_eq : (fun ω ↦ ∫ r in Ioc s t, measurePairing (Δ f) (X r ω) ∂nnvolume) =ᵐ[P]
        fun ω ↦ (measurePairing f (X t ω) - measurePairing f (X s ω)) -
          (superprocessTestMartingale X f t ω - superprocessTestMartingale X f s ω) := by
      filter_upwards [hdecomp] with ω hω; linarith
    exact (((hfL2 t).sub (hfL2 s)).sub ((hmp.2.1 t).1.sub (hmp.2.1 s).1)).ae_eq hD_eq.symm
      |>.integrable_sq
  have hD_sq : ∫ ω, (∫ r in Ioc s t, measurePairing (Δ f) (X r ω) ∂nnvolume) ^ 2 ∂P ≤
      M₂ ^ 2 * (∫ ω, ((X T ω).real Set.univ) ^ 2 ∂P) * ((t : ℝ) - (s : ℝ)) ^ 2 := by
    have hpt : ∀ᵐ ω ∂P, (∫ r in Ioc s t, measurePairing (Δ f) (X r ω) ∂nnvolume) ^ 2 ≤
        M₂ ^ 2 * ((t : ℝ) - (s : ℝ)) *
          ∫ r in Ioc s t, ((X r ω).real Set.univ) ^ 2 ∂nnvolume := by
      filter_upwards [hΔ_path,
        ((integrable_prod_iff' hY2_prod.aestronglyMeasurable).mp hY2_prod).1] with ω hω hωY
      have hcs : (∫ r in Ioc s t, |measurePairing (Δ f) (X r ω)| ∂nnvolume) ^ 2 ≤
          ((t : ℝ) - (s : ℝ)) *
            ∫ r in Ioc s t, (measurePairing (Δ f) (X r ω)) ^ 2 ∂nnvolume := by
        have hhint : Integrable (fun r ↦ |measurePairing (Δ f) (X r ω)|)
            (nnvolume.restrict (Ioc s t)) :=
          ((hω.abs.continuousOn).integrableOn_Icc).mono_set Ioc_subset_Icc_self
        have hhint2 : Integrable (fun r ↦ (measurePairing (Δ f) (X r ω)) ^ 2)
            (nnvolume.restrict (Ioc s t)) :=
          (((hω.pow 2).continuousOn).integrableOn_Icc).mono_set Ioc_subset_Icc_self
        have hL2 : MemLp (fun r ↦ |measurePairing (Δ f) (X r ω)|) (ENNReal.ofReal 2)
            (nnvolume.restrict (Ioc s t)) := by
          simpa [ENNReal.ofReal_ofNat] using
            (memLp_two_iff_integrable_sq hhint.aestronglyMeasurable).mpr
              (by simpa [sq_abs] using hhint2)
        have hcs1 := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
          (Real.HolderConjugate.two_two) (μ := nnvolume.restrict (Ioc s t))
          (ae_of_all _ fun _ ↦ zero_le_one) (ae_of_all _ fun _ ↦ abs_nonneg _)
          (memLp_const 1) hL2
        simp only [one_mul, Real.one_rpow, integral_const, smul_eq_mul, mul_one,
          Measure.restrict_apply_univ, Measure.real_def, TauCeti.nnvolume_Ioc, ENNReal.coe_toReal,
          NNReal.coe_sub hst, one_div] at hcs1
        have hnn1 : 0 ≤ (t : ℝ) - (s : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
        have hnn2 : 0 ≤ ∫ r in Ioc s t, |measurePairing (Δ f) (X r ω)| ^ (2 : ℝ) ∂nnvolume :=
          integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
        have hr1 : (((t : ℝ) - (s : ℝ)) ^ ((2 : ℝ)⁻¹)) ^ (2 : ℕ) = (t : ℝ) - (s : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hnn1]; norm_num
        have hr2 : ((∫ r in Ioc s t, |measurePairing (Δ f) (X r ω)| ^ (2 : ℝ) ∂nnvolume) ^
            ((2 : ℝ)⁻¹)) ^ (2 : ℕ) =
            ∫ r in Ioc s t, (measurePairing (Δ f) (X r ω)) ^ 2 ∂nnvolume := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hnn2]; norm_num
        calc (∫ r in Ioc s t, |measurePairing (Δ f) (X r ω)| ∂nnvolume) ^ 2
            ≤ (((t : ℝ) - (s : ℝ)) ^ ((2 : ℝ)⁻¹) *
                (∫ r in Ioc s t, |measurePairing (Δ f) (X r ω)| ^ (2 : ℝ) ∂nnvolume) ^
                  ((2 : ℝ)⁻¹)) ^ 2 :=
              pow_le_pow_left₀ (integral_nonneg fun _ ↦ abs_nonneg _) hcs1 2
          _ = ((t : ℝ) - (s : ℝ)) *
                ∫ r in Ioc s t, (measurePairing (Δ f) (X r ω)) ^ 2 ∂nnvolume := by
              rw [mul_pow, hr1, hr2]
      have habs : (∫ r in Ioc s t, measurePairing (Δ f) (X r ω) ∂nnvolume) ^ 2 ≤
          (∫ r in Ioc s t, |measurePairing (Δ f) (X r ω)| ∂nnvolume) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) abs_integral_le_integral_abs 2
      have hmon : ∫ r in Ioc s t, (measurePairing (Δ f) (X r ω)) ^ 2 ∂nnvolume ≤
          M₂ ^ 2 * ∫ r in Ioc s t, ((X r ω).real Set.univ) ^ 2 ∂nnvolume := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on
          ((((hω.pow 2).continuousOn).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
          (hωY.const_mul _) measurableSet_Ioc fun r _ ↦ ?_
        have : IsFiniteMeasure (X r ω) := hX.2.2.1 r ω
        have h1 := measurePairing_abs_le (ν := X r ω) hM₂
        rw [← sq_abs]
        calc |measurePairing (Δ f) (X r ω)| ^ 2
            ≤ (M₂ * (X r ω).real Set.univ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          _ = M₂ ^ 2 * ((X r ω).real Set.univ) ^ 2 := by ring
      have hnn1 : 0 ≤ (t : ℝ) - (s : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
      calc (∫ r in Ioc s t, measurePairing (Δ f) (X r ω) ∂nnvolume) ^ 2
          ≤ ((t : ℝ) - (s : ℝ)) *
              ∫ r in Ioc s t, (measurePairing (Δ f) (X r ω)) ^ 2 ∂nnvolume := habs.trans hcs
        _ ≤ ((t : ℝ) - (s : ℝ)) *
              (M₂ ^ 2 * ∫ r in Ioc s t, ((X r ω).real Set.univ) ^ 2 ∂nnvolume) :=
            mul_le_mul_of_nonneg_left hmon hnn1
        _ = M₂ ^ 2 * ((t : ℝ) - (s : ℝ)) *
              ∫ r in Ioc s t, ((X r ω).real Set.univ) ^ 2 ∂nnvolume := by ring
    have hmonP := integral_mono_ae hD_int_sq
      (hY2_prod.integral_prod_right.const_mul (M₂ ^ 2 * ((t : ℝ) - (s : ℝ)))) hpt
    rw [integral_const_mul,
      (integral_prod_symm _ hY2_prod).symm.trans (integral_prod _ hY2_prod)] at hmonP
    have hle_r := setIntegral_mono_on hY2_prod.integral_prod_left
      (integrableOn_const (hs := by rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_ne_top))
      measurableSet_Ioc fun r hr ↦ hX.integral_totalMass_sq_le (hr.2.trans htT)
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, TauCeti.nnvolume_Ioc,
      ENNReal.coe_toReal, NNReal.coe_sub hst] at hle_r
    have hnn1 : 0 ≤ M₂ ^ 2 * ((t : ℝ) - (s : ℝ)) :=
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))
    calc ∫ ω, (∫ r in Ioc s t, measurePairing (Δ f) (X r ω) ∂nnvolume) ^ 2 ∂P
        ≤ M₂ ^ 2 * ((t : ℝ) - (s : ℝ)) *
            (((t : ℝ) - (s : ℝ)) * ∫ ω, ((X T ω).real Set.univ) ^ 2 ∂P) :=
          hmonP.trans (mul_le_mul_of_nonneg_left hle_r hnn1)
      _ = M₂ ^ 2 * (∫ ω, ((X T ω).real Set.univ) ^ 2 ∂P) * ((t : ℝ) - (s : ℝ)) ^ 2 := by ring
  have hcomb : ∫ ω, (measurePairing f (X t ω) - measurePairing f (X s ω)) ^ 2 ∂P ≤
      2 * ∫ ω, (superprocessTestMartingale X f t ω -
        superprocessTestMartingale X f s ω) ^ 2 ∂P +
      2 * ∫ ω, (∫ r in Ioc s t, measurePairing (Δ f) (X r ω) ∂nnvolume) ^ 2 ∂P := by
    have hX_sq : Integrable (fun ω ↦ (measurePairing f (X t ω) - measurePairing f (X s ω)) ^ 2) P :=
      ((hfL2 t).sub (hfL2 s)).integrable_sq
    have hM_int_sq : Integrable (fun ω ↦ 2 * (superprocessTestMartingale X f t ω -
        superprocessTestMartingale X f s ω) ^ 2) P :=
      (((hmp.2.1 t).1.sub (hmp.2.1 s).1).integrable_sq).const_mul 2
    have hD2_int : Integrable (fun ω ↦
        2 * (∫ r in Ioc s t, measurePairing (Δ f) (X r ω) ∂nnvolume) ^ 2) P :=
      hD_int_sq.const_mul 2
    have hle := integral_mono_ae hX_sq (hM_int_sq.add hD2_int)
      (by filter_upwards [hdecomp] with ω hω
          change (measurePairing f (X t ω) - measurePairing f (X s ω)) ^ 2 ≤
            2 * (superprocessTestMartingale X f t ω - superprocessTestMartingale X f s ω) ^ 2 +
            2 * (∫ r in Ioc s t, measurePairing (Δ f) (X r ω) ∂nnvolume) ^ 2
          rw [hω]; nlinarith [sq_nonneg
            ((superprocessTestMartingale X f t ω - superprocessTestMartingale X f s ω) -
              ∫ r in Ioc s t, measurePairing (Δ f) (X r ω) ∂nnvolume)])
    rwa [integral_add' hM_int_sq hD2_int, integral_const_mul, integral_const_mul] at hle
  linarith

end L2MartingaleCalculus


end ProbabilityTheory
