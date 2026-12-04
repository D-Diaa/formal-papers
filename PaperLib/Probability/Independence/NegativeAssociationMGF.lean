module

public import PaperLib.Probability.Independence.NegativeAssociation
public import Mathlib.Probability.Moments.Basic
public import TauCeti.Probability.Distributions.PoissonBinomial.Transforms

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Shao Exponential Moment Generating Function Bounds for Negatively Associated Families

This module proves Shao's (2000) exponential moment generating function comparison inequality for
negatively associated real random families (`ProbabilityTheory.IsNegAssociated`): for any finite
index subset `s : Finset ι` and real tilt `t : ℝ` such that `exp (t * X i)` is `P`-integrable for
all `i ∈ s`, the sum exponential `exp (t * ∑ i ∈ s, X i)` is `P`-integrable and satisfies

`mgf (fun ω ↦ ∑ i ∈ s, X i ω) P t ≤ ∏ i ∈ s, mgf (X i) P t`.

From this general inequality we derive bounded and `[0, 1]`/`{0, 1}` specializations, Poisson–
binomial and binomial MGF majorants, real-base power bounds `r ^ (∑ i ∈ s, X i)` and
`r ^ (-(∑ i ∈ s, X i))`, Chernoff tail bounds, and strict-inequality and non-NA sharpness
witnesses.

## Main declarations

* `ProbabilityTheory.IsNegAssociated.integrable_exp_mul_sum`,
  `ProbabilityTheory.IsNegAssociated.integral_exp_mul_sum_le_prod_of_integrable`,
  `ProbabilityTheory.IsNegAssociated.mgf_sum_le_prod`,
  `ProbabilityTheory.IsNegAssociated.cgf_sum_le_sum`:
  Shao's exponential integrability, MGF sub-multiplicativity, and CGF subadditivity theorems.
* `ProbabilityTheory.IsNegAssociated.integral_exp_mul_sum_le_prod_of_ae_mem_Icc`,
  `ProbabilityTheory.IsNegAssociated.mgf_sum_le_prod_of_ae_mem_Icc`,
  `ProbabilityTheory.IsNegAssociated.mgf_sum_le_prod_one_add_integral`,
  `ProbabilityTheory.IsNegAssociated.mgf_sum_le_prod_one_add_prob`,
  `ProbabilityTheory.IsNegAssociated.mgf_sum_le_mgf_poissonBinomial`,
  `ProbabilityTheory.IsNegAssociated.mgf_sum_le_mgf_binomial`:
  bounded, `[0, 1]`-valued, `{0, 1}`-valued, Poisson–binomial, and binomial MGF majorants.
* `ProbabilityTheory.IsNegAssociated.integral_rpow_sum_le_prod`,
  `ProbabilityTheory.IsNegAssociated.integral_rpow_neg_sum_le_prod`,
  `ProbabilityTheory.IsNegAssociated.integral_rpow_neg_sum_le_prod_one_add_prob`,
  `ProbabilityTheory.IsNegAssociated.integral_inv_rpow_sum_le_pow_of_prob_eq`:
  positive real-base power comparison bounds.
* `ProbabilityTheory.IsNegAssociated.measureReal_sum_ge_le_exp_mul_prod_mgf`,
  `ProbabilityTheory.IsNegAssociated.measureReal_sum_le_le_exp_mul_prod_mgf`:
  Chernoff upper- and lower-tail bounds for negatively associated sums.
* `ProbabilityTheory.exists_isNegAssociated_mgf_strict_lt`,
  `ProbabilityTheory.exists_not_isNegAssociated_mgf_gt`:
  strict-gap non-vacuity and non-NA counterexample witnesses.
-/

public section

open Filter Function MeasureTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

namespace ProbabilityTheory

/-! ### Shao's exponential moment generating function comparison -/

section ShaoMGFCore

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- **Shao's MGF inequality (square-integrable subset form)**: if `X` is negatively associated
under a probability measure `P` with `AEMeasurable` coordinates and every partial sum exponential
over `A ⊆ s` belongs to `L^2(P)`, then
`∫ ω, exp (t * ∑ i ∈ s, X i ω) ∂P ≤ ∏ i ∈ s, ∫ ω, exp (t * X i ω) ∂P`. -/
theorem IsNegAssociated.integral_exp_mul_sum_le_prod_of_memLp {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hX : IsNegAssociated X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) (s : Finset ι) (t : ℝ)
    (h2 : ∀ ⦃A : Finset ι⦄, A ⊆ s → MemLp (fun ω ↦ Real.exp (t * ∑ i ∈ A, X i ω)) 2 P) :
    ∫ ω, Real.exp (t * ∑ i ∈ s, X i ω) ∂P ≤ ∏ i ∈ s, ∫ ω, Real.exp (t * X i ω) ∂P := by
  classical
  let Y : ι → Ω → ℝ := fun i ↦ (hX_meas i).mk (X i)
  have hXY : ∀ i, X i =ᵐ[P] Y i := fun i ↦ (hX_meas i).ae_eq_mk
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ (hX_meas i).measurable_mk
  have hY : IsNegAssociated Y P := hX.congr hXY
  have hY_ae (A : Finset ι) :
      (fun ω ↦ Real.exp (t * ∑ i ∈ A, X i ω)) =ᵐ[P] fun ω ↦ Real.exp (t * ∑ i ∈ A, Y i ω) := by
    have hall : ∀ᵐ ω ∂P, ∀ i : A, X i.1 ω = Y i.1 ω := ae_all_iff.mpr fun i ↦ hXY i.1
    filter_upwards [hall] with ω hω
    congr 2; exact Finset.sum_congr rfl fun i hi ↦ hω ⟨i, hi⟩
  have hY2 : ∀ ⦃A : Finset ι⦄, A ⊆ s → MemLp (fun ω ↦ Real.exp (t * ∑ i ∈ A, Y i ω)) 2 P :=
    fun A hAs ↦ (h2 hAs).ae_eq (hY_ae A)
  have hX_int_eq (i : ι) :
      ∫ ω, Real.exp (t * X i ω) ∂P = ∫ ω, Real.exp (t * Y i ω) ∂P :=
    integral_congr_ae <| (hXY i).mono fun _ hω ↦ by simp [hω]
  rw [integral_congr_ae (hY_ae s), Finset.prod_congr rfl fun i _ ↦ hX_int_eq i]
  suffices hmain : ∀ A : Finset ι,
      (∀ ⦃B : Finset ι⦄, B ⊆ A → MemLp (fun ω ↦ Real.exp (t * ∑ i ∈ B, Y i ω)) 2 P) →
      ∫ ω, Real.exp (t * ∑ i ∈ A, Y i ω) ∂P ≤ ∏ i ∈ A, ∫ ω, Real.exp (t * Y i ω) ∂P from
    hmain s hY2
  intro A hA2
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A haA ih =>
    have hA_sub : ∀ ⦃B : Finset ι⦄, B ⊆ A →
        MemLp (fun ω ↦ Real.exp (t * ∑ i ∈ B, Y i ω)) 2 P :=
      fun B hBA ↦ hA2 (hBA.trans (Finset.subset_insert a A))
    have ihA := ih hA_sub
    have ha_mem : MemLp (fun ω ↦ Real.exp (t * Y a ω)) 2 P := by
      have h := hA2 (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a A))
      simpa only [Finset.sum_singleton] using h
    have hA_mem : MemLp (fun ω ↦ Real.exp (t * ∑ i ∈ A, Y i ω)) 2 P :=
      hA_sub Finset.Subset.rfl
    let pt : ({a} : Finset ι) := ⟨a, Finset.mem_singleton_self a⟩
    let U : Ω → ℝ := fun ω ↦ Real.exp (t * Y a ω)
    let V : Ω → ℝ := fun ω ↦ Real.exp (t * ∑ i ∈ A, Y i ω)
    have hmul_eq : (fun ω ↦ Real.exp (t * ∑ i ∈ insert a A, Y i ω)) = fun ω ↦ U ω * V ω := by
      ext ω; rw [Finset.sum_insert haA, mul_add, Real.exp_add]
    have hcov : cov[U, V; P] ≤ 0 := by
      rcases le_total 0 t with ht | ht
      · let f : ((u : ({a} : Finset ι)) → ℝ) → ℝ := fun x ↦ Real.exp (t * x pt)
        let g : ((v : A) → ℝ) → ℝ := fun y ↦ Real.exp (t * ∑ v : A, y v)
        have hf_mono : Monotone f := fun _ _ hxy ↦
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hxy pt) ht)
        have hg_mono : Monotone g := fun _ _ hxy ↦
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦ hxy v) ht)
        have hf_meas : Measurable f := by dsimp only [f]; fun_prop
        have hg_meas : Measurable g := by dsimp only [g]; fun_prop
        have hf_eq : (fun ω ↦ f (fun u ↦ Y u.1 ω)) = U := rfl
        have hg_eq : (fun ω ↦ g (fun v ↦ Y v.1 ω)) = V := by
          ext ω; dsimp [g, V]; congr 2; exact Finset.sum_attach A (fun i ↦ Y i ω)
        have h := hY.covariance_comp_disjoint_nonpos (Finset.disjoint_singleton_left.mpr haA)
          hf_mono hg_mono hf_meas hg_meas (hf_eq ▸ ha_mem) (hg_eq ▸ hA_mem)
        rwa [hf_eq, hg_eq] at h
      · let f : ((u : ({a} : Finset ι)) → ℝ) → ℝ := fun x ↦ -Real.exp (t * x pt)
        let g : ((v : A) → ℝ) → ℝ := fun y ↦ -Real.exp (t * ∑ v : A, y v)
        have hf_mono : Monotone f := fun _ _ hxy ↦
          neg_le_neg (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hxy pt) ht))
        have hg_mono : Monotone g := fun _ _ hxy ↦
          neg_le_neg (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonpos_left (Finset.sum_le_sum fun v _ ↦ hxy v) ht))
        have hf_meas : Measurable f := by dsimp only [f]; fun_prop
        have hg_meas : Measurable g := by dsimp only [g]; fun_prop
        have hf_eq : (fun ω ↦ f (fun u ↦ Y u.1 ω)) = -U := rfl
        have hg_eq : (fun ω ↦ g (fun v ↦ Y v.1 ω)) = -V := by
          ext ω; dsimp [g, V]; congr 3; exact Finset.sum_attach A (fun i ↦ Y i ω)
        have h := hY.covariance_comp_disjoint_nonpos (Finset.disjoint_singleton_left.mpr haA)
          hf_mono hg_mono hf_meas hg_meas (hf_eq ▸ ha_mem.neg) (hg_eq ▸ hA_mem.neg)
        rwa [hf_eq, hg_eq, covariance_neg_left, covariance_neg_right, neg_neg] at h
    rw [covariance_eq_sub ha_mem hA_mem] at hcov
    have hU_nonneg : 0 ≤ ∫ ω, U ω ∂P := integral_nonneg fun _ ↦ (Real.exp_pos _).le
    have hUV : ∫ ω, U ω * V ω ∂P ≤ (∫ ω, U ω ∂P) * ∫ ω, V ω ∂P := sub_nonpos.mp hcov
    rw [hmul_eq, Finset.prod_insert haA]
    exact hUV.trans (mul_le_mul_of_nonneg_left ihA hU_nonneg)

private lemma upper_clamp_shao_nonneg {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (hX : IsNegAssociated X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    (s : Finset ι) {t : ℝ} (ht : 0 ≤ t)
    (h_int : ∀ i ∈ s, Integrable (fun ω ↦ Real.exp (t * X i ω)) P) :
    Integrable (fun ω ↦ Real.exp (t * ∑ i ∈ s, X i ω)) P ∧
      ∫ ω, Real.exp (t * ∑ i ∈ s, X i ω) ∂P ≤ ∏ i ∈ s, ∫ ω, Real.exp (t * X i ω) ∂P := by
  classical
  let Y : ι → Ω → ℝ := fun i ↦ (hX_meas i).mk (X i)
  have hXY : ∀ i, X i =ᵐ[P] Y i := fun i ↦ (hX_meas i).ae_eq_mk
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ (hX_meas i).measurable_mk
  have hY : IsNegAssociated Y P := hX.congr hXY
  have hY_int : ∀ i ∈ s, Integrable (fun ω ↦ Real.exp (t * Y i ω)) P := fun i hi ↦
    (h_int i hi).congr ((hXY i).mono fun _ hω ↦ by simp [hω])
  have hY_ae : (fun ω ↦ Real.exp (t * ∑ i ∈ s, X i ω)) =ᵐ[P]
      fun ω ↦ Real.exp (t * ∑ i ∈ s, Y i ω) := by
    have hall : ∀ᵐ ω ∂P, ∀ i : s, X i.1 ω = Y i.1 ω := ae_all_iff.mpr fun i ↦ hXY i.1
    filter_upwards [hall] with ω hω
    congr 2; exact Finset.sum_congr rfl fun i hi ↦ hω ⟨i, hi⟩
  have hX_int_eq (i : ι) :
      ∫ ω, Real.exp (t * X i ω) ∂P = ∫ ω, Real.exp (t * Y i ω) ∂P :=
    integral_congr_ae <| (hXY i).mono fun _ hω ↦ by simp [hω]
  let f : ℕ → Ω → ℝ := fun n ω ↦ Real.exp (t * ∑ i ∈ s, min (n : ℝ) (Y i ω))
  have hf_meas : ∀ n, Measurable (f n) := fun n ↦ by dsimp only [f]; fun_prop
  have hf_nonneg : ∀ n ω, 0 ≤ f n ω := fun _ _ ↦ (Real.exp_pos _).le
  have hf_mono : Monotone f := fun m n hmn ω ↦ Real.exp_le_exp.mpr <|
    mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ ↦ min_le_min (by exact_mod_cast hmn) le_rfl) ht
  have hf_bdd : ∀ n, ∀ᵐ ω ∂P, |f n ω| ≤ Real.exp (t * (s.card * (n : ℝ))) := fun n ↦
    Eventually.of_forall fun ω ↦ by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      refine mul_le_mul_of_nonneg_left ?_ ht
      calc ∑ i ∈ s, min (n : ℝ) (Y i ω)
          ≤ ∑ _i ∈ s, (n : ℝ) := Finset.sum_le_sum fun _ _ ↦ min_le_left _ _
        _ = s.card * (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hf_na : ∀ n : ℕ, IsNegAssociated (fun i ω ↦ min (n : ℝ) (Y i ω)) P := fun n ↦
    hY.comp_monotone_coord (fun _ x ↦ min (n : ℝ) x)
      (fun _ _ _ hxy ↦ min_le_min le_rfl hxy) (fun _ ↦ measurable_const.min measurable_id)
  have hf_memLp : ∀ n : ℕ, ∀ ⦃A : Finset ι⦄, A ⊆ s →
      MemLp (fun ω ↦ Real.exp (t * ∑ i ∈ A, min (n : ℝ) (Y i ω))) 2 P := fun n A _ ↦
    MemLp.of_bound
      ((Finset.measurable_sum A fun i _ ↦
        measurable_const.min (hY_meas i)).const_mul t).exp.aestronglyMeasurable
      (Real.exp (t * (A.card * (n : ℝ))))
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
        refine mul_le_mul_of_nonneg_left ?_ ht
        calc ∑ i ∈ A, min (n : ℝ) (Y i ω)
            ≤ ∑ _i ∈ A, (n : ℝ) := Finset.sum_le_sum fun _ _ ↦ min_le_left _ _
          _ = A.card * (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul])
  have hf_int_bound (n : ℕ) :
      ∫ ω, f n ω ∂P ≤ ∏ i ∈ s, ∫ ω, Real.exp (t * Y i ω) ∂P := by
    have h1 := (hf_na n).integral_exp_mul_sum_le_prod_of_memLp
      (fun i ↦ (measurable_const.min (hY_meas i)).aemeasurable) s t (hf_memLp n)
    refine h1.trans (Finset.prod_le_prod₀ ?_ ?_)
    · intro i _; exact integral_nonneg fun _ ↦ (Real.exp_pos _).le
    · intro i hi
      refine integral_mono ?_ (hY_int i hi) fun ω ↦
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_right _ _) ht)
      exact (hf_memLp n (Finset.singleton_subset_iff.mpr hi) |>.integrable one_le_two).congr
        (Eventually.of_forall fun ω ↦ by simp)
  let g : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal (f n ω)
  let F : Ω → ℝ := fun ω ↦ Real.exp (t * ∑ i ∈ s, Y i ω)
  let G : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (F ω)
  have hF_meas : Measurable F := by dsimp only [F]; fun_prop
  have hg_meas : ∀ n, Measurable (g n) := fun n ↦ (hf_meas n).ennreal_ofReal
  have hg_mono : Monotone g := fun m n hmn ω ↦ ENNReal.ofReal_le_ofReal (hf_mono hmn ω)
  have hg_tendsto : ∀ ω, Tendsto (fun n ↦ g n ω) atTop (𝓝 (G ω)) := fun ω ↦ by
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i ∈ s, Y i ω ≤ N := by
      refine ⟨s.sup fun i ↦ Nat.ceil (max (Y i ω) 0), fun i hi ↦ ?_⟩
      exact (le_max_left (Y i ω) 0).trans <| (Nat.le_ceil _).trans <| by
        exact_mod_cast Finset.le_sup (f := fun i ↦ Nat.ceil (max (Y i ω) 0)) hi
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    have hsum_eq : ∑ i ∈ s, min (n : ℝ) (Y i ω) = ∑ i ∈ s, Y i ω :=
      Finset.sum_congr rfl fun i hi ↦ min_eq_right ((hN i hi).trans (by exact_mod_cast hn))
    simp [g, G, f, F, hsum_eq]
  have hg_iSup : ∀ ω, (⨆ n, g n ω) = G ω := fun ω ↦
    iSup_eq_of_tendsto (fun m n hmn ↦ hg_mono hmn ω) (hg_tendsto ω)
  let C : ℝ := ∏ i ∈ s, ∫ ω, Real.exp (t * Y i ω) ∂P
  have hC_nonneg : 0 ≤ C :=
    Finset.prod_nonneg fun i _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hlint_le : ∀ n, ∫⁻ ω, g n ω ∂P ≤ ENNReal.ofReal C := fun n ↦ by
    have hfn_int : Integrable (f n) P :=
      (hf_memLp n Finset.Subset.rfl).integrable one_le_two
    rw [← ofReal_integral_eq_lintegral_ofReal hfn_int (Eventually.of_forall (hf_nonneg n))]
    exact ENNReal.ofReal_le_ofReal (hf_int_bound n)
  have hG_lint : ∫⁻ ω, G ω ∂P ≤ ENNReal.ofReal C := by
    simp_rw [← hg_iSup]
    rw [lintegral_iSup hg_meas hg_mono]
    exact iSup_le hlint_le
  have hF_int : Integrable F P := by
    refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have h_enorm : (∫⁻ ω, ‖F ω‖ₑ ∂P) = ∫⁻ ω, G ω ∂P := by
      congr 1; ext ω; rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]
    rw [h_enorm]
    exact hG_lint.trans_lt ENNReal.ofReal_lt_top
  have hF_le : ∫ ω, F ω ∂P ≤ C := by
    rw [← ENNReal.ofReal_le_ofReal_iff hC_nonneg,
      ofReal_integral_eq_lintegral_ofReal hF_int
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact hG_lint
  refine ⟨hF_int.congr hY_ae.symm, ?_⟩
  rw [integral_congr_ae hY_ae, Finset.prod_congr rfl fun i _ ↦ hX_int_eq i]
  exact hF_le

/-- **Shao's (2000) exponential integrability theorem**: for a negatively associated real family
`X` with `AEMeasurable` coordinates on a probability space `(Ω, P)`, if `exp (t * X i)` is
integrable for all `i ∈ s`, then `exp (t * ∑ i ∈ s, X i)` is integrable. -/
theorem IsNegAssociated.integrable_exp_mul_sum {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (hX : IsNegAssociated X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    (s : Finset ι) (t : ℝ)
    (h_int : ∀ i ∈ s, Integrable (fun ω ↦ Real.exp (t * X i ω)) P) :
    Integrable (fun ω ↦ Real.exp (t * ∑ i ∈ s, X i ω)) P := by
  rcases le_total 0 t with ht | ht
  · exact (upper_clamp_shao_nonneg hX hX_meas s ht h_int).1
  · have h_int' : ∀ i ∈ s, Integrable (fun ω ↦ Real.exp ((-t) * (-X i ω))) P := by
      intro i hi; simpa [neg_mul_neg] using h_int i hi
    have h := (upper_clamp_shao_nonneg hX.neg (fun i ↦ (hX_meas i).neg) s
      (neg_nonneg.mpr ht) h_int').1
    simpa [Finset.sum_neg_distrib, mul_neg, neg_mul] using h

/-- **Shao's (2000) exponential MGF comparison theorem**: for a negatively associated real family
`X` with `AEMeasurable` coordinates on a probability space `(Ω, P)`, if `exp (t * X i)` is
integrable for all `i ∈ s`, then
`∫ ω, Real.exp (t * ∑ i ∈ s, X i ω) ∂P ≤ ∏ i ∈ s, ∫ ω, Real.exp (t * X i ω) ∂P` . -/
theorem IsNegAssociated.integral_exp_mul_sum_le_prod_of_integrable
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (hX : IsNegAssociated X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    (s : Finset ι) (t : ℝ)
    (h_int : ∀ i ∈ s, Integrable (fun ω ↦ Real.exp (t * X i ω)) P) :
    ∫ ω, Real.exp (t * ∑ i ∈ s, X i ω) ∂P ≤ ∏ i ∈ s, ∫ ω, Real.exp (t * X i ω) ∂P := by
  rcases le_total 0 t with ht | ht
  · exact (upper_clamp_shao_nonneg hX hX_meas s ht h_int).2
  · have h_int' : ∀ i ∈ s, Integrable (fun ω ↦ Real.exp ((-t) * (-X i ω))) P := by
      intro i hi; simpa [neg_mul_neg] using h_int i hi
    have h := (upper_clamp_shao_nonneg hX.neg (fun i ↦ (hX_meas i).neg) s
      (neg_nonneg.mpr ht) h_int').2
    simpa [Finset.sum_neg_distrib, mul_neg, neg_mul] using h

/-- **Shao's (2000) MGF inequality** stated in terms of `ProbabilityTheory.mgf`. -/
theorem IsNegAssociated.mgf_sum_le_prod {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (hX : IsNegAssociated X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    (s : Finset ι) (t : ℝ)
    (h_int : ∀ i ∈ s, Integrable (fun ω ↦ Real.exp (t * X i ω)) P) :
    mgf (fun ω ↦ ∑ i ∈ s, X i ω) P t ≤ ∏ i ∈ s, mgf (X i) P t :=
  hX.integral_exp_mul_sum_le_prod_of_integrable hX_meas s t h_int

/-- **Shao's (2000) MGF inequality** using the Pi-sum notation `∑ i ∈ s, X i`. -/
theorem IsNegAssociated.mgf_finset_sum_le_prod {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (hX : IsNegAssociated X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    (s : Finset ι) (t : ℝ)
    (h_int : ∀ i ∈ s, Integrable (fun ω ↦ Real.exp (t * X i ω)) P) :
    mgf (∑ i ∈ s, X i) P t ≤ ∏ i ∈ s, mgf (X i) P t := by
  rw [show (∑ i ∈ s, X i) = fun ω ↦ ∑ i ∈ s, X i ω from funext fun ω ↦ Finset.sum_apply ω s X]
  exact hX.mgf_sum_le_prod hX_meas s t h_int

/-- **Shao's (2000) CGF subadditivity inequality** stated in terms of `ProbabilityTheory.cgf`. -/
theorem IsNegAssociated.cgf_sum_le_sum {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (hX : IsNegAssociated X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    (s : Finset ι) (t : ℝ)
    (h_int : ∀ i ∈ s, Integrable (fun ω ↦ Real.exp (t * X i ω)) P) :
    cgf (fun ω ↦ ∑ i ∈ s, X i ω) P t ≤ ∑ i ∈ s, cgf (X i) P t := by
  simp only [cgf]
  have hpos_sum : 0 < mgf (fun ω ↦ ∑ i ∈ s, X i ω) P t :=
    mgf_pos (hX.integrable_exp_mul_sum hX_meas s t h_int)
  have hne : ∀ i ∈ s, mgf (X i) P t ≠ 0 := fun i hi ↦ (mgf_pos (h_int i hi)).ne'
  rw [← Real.log_prod hne]
  exact Real.log_le_log hpos_sum (hX.mgf_sum_le_prod hX_meas s t h_int)

end ShaoMGFCore

/-! ### Bounded, unit-interval, binary, and Binomial/Poisson-Binomial MGF comparisons -/

section BoundedAndBinaryMGF

variable {Ω ι : Type*} [MeasurableSpace Ω]

private lemma exp_mul_le_chord {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (t : ℝ) :
    Real.exp (t * x) ≤ 1 + (Real.exp t - 1) * x := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
    (sub_nonneg.mpr hx1) hx0 (sub_add_cancel 1 x)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  calc Real.exp (t * x) = Real.exp (x * t) := by rw [mul_comm]
    _ ≤ 1 - x + x * Real.exp t := hconv
    _ = 1 + (Real.exp t - 1) * x := by ring

private lemma integrable_exp_mul_sum_of_ae_mem_Icc_aux {P : Measure Ω} [IsFiniteMeasure P]
    {X : ι → Ω → ℝ} (hX_meas : ∀ i, AEMeasurable (X i) P)
    {s : Finset ι} {a b : ι → ℝ} (hbdd : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (a i) (b i))
    (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * ∑ i ∈ s, X i ω)) P := by
  classical
  have hall : ∀ᵐ ω ∂P, ∀ i : s, X i.1 ω ∈ Set.Icc (a i.1) (b i.1) :=
    ae_all_iff.mpr fun i ↦ hbdd i.1 i.2
  have hsum_bdd : ∀ᵐ ω ∂P, ∑ i ∈ s, X i ω ∈ Set.Icc (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
    filter_upwards [hall] with ω hω
    exact ⟨Finset.sum_le_sum fun i hi ↦ (hω ⟨i, hi⟩).1,
      Finset.sum_le_sum fun i hi ↦ (hω ⟨i, hi⟩).2⟩
  exact integrable_exp_mul_of_mem_Icc
    (Finset.aemeasurable_fun_sum s fun i _ ↦ hX_meas i) hsum_bdd

/-- Exponential integrability of a finite sum of `P`-a.s. interval-bounded random variables. -/
theorem integrable_exp_mul_sum_of_ae_mem_Icc {P : Measure Ω} [IsFiniteMeasure P]
    {X : ι → Ω → ℝ} (hX_meas : ∀ i, AEMeasurable (X i) P)
    {s : Finset ι} {a b : ι → ℝ} (hbdd : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (a i) (b i))
    (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * ∑ i ∈ s, X i ω)) P :=
  integrable_exp_mul_sum_of_ae_mem_Icc_aux hX_meas hbdd t

/-- Shao's exponential integral inequality for `P`-almost surely interval-bounded negatively
associated families. -/
theorem IsNegAssociated.integral_exp_mul_sum_le_prod_of_ae_mem_Icc {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hX : IsNegAssociated X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) {s : Finset ι} {a b : ι → ℝ}
    (hbdd : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (a i) (b i)) (t : ℝ) :
    ∫ ω, Real.exp (t * ∑ i ∈ s, X i ω) ∂P ≤ ∏ i ∈ s, ∫ ω, Real.exp (t * X i ω) ∂P :=
  hX.integral_exp_mul_sum_le_prod_of_integrable hX_meas s t fun i hi ↦
    integrable_exp_mul_of_mem_Icc (hX_meas i) (hbdd i hi)

/-- Shao's MGF inequality for `P`-almost surely interval-bounded negatively associated
families. -/
theorem IsNegAssociated.mgf_sum_le_prod_of_ae_mem_Icc {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hX : IsNegAssociated X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) {s : Finset ι} {a b : ι → ℝ}
    (hbdd : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (a i) (b i)) (t : ℝ) :
    mgf (fun ω ↦ ∑ i ∈ s, X i ω) P t ≤ ∏ i ∈ s, mgf (X i) P t :=
  hX.integral_exp_mul_sum_le_prod_of_ae_mem_Icc hX_meas hbdd t

/-- Shao's MGF inequality for `P`-almost surely bounded negatively associated families. -/
theorem IsNegAssociated.mgf_sum_le_prod_of_ae_abs_le {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hX : IsNegAssociated X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) {s : Finset ι} {M : ι → ℝ}
    (hbdd : ∀ i ∈ s, ∀ᵐ ω ∂P, |X i ω| ≤ M i) (t : ℝ) :
    mgf (fun ω ↦ ∑ i ∈ s, X i ω) P t ≤ ∏ i ∈ s, mgf (X i) P t :=
  hX.mgf_sum_le_prod_of_ae_mem_Icc hX_meas
    (fun i hi ↦ (hbdd i hi).mono fun _ hω ↦ abs_le.mp hω) t

/-- **Shao's MGF bound for `[0, 1]`-valued negatively associated families**: for any `t : ℝ`,
`∫ ω, Real.exp (t * ∑ i ∈ s, X i ω) ∂P ≤ ∏ i ∈ s, (1 + (Real.exp t - 1) * ∫ ω, X i ω ∂P)` . -/
theorem IsNegAssociated.integral_exp_mul_sum_le_prod_one_add_integral {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hX : IsNegAssociated X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) {s : Finset ι}
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    ∫ ω, Real.exp (t * ∑ i ∈ s, X i ω) ∂P ≤
      ∏ i ∈ s, (1 + (Real.exp t - 1) * ∫ ω, X i ω ∂P) := by
  refine (hX.integral_exp_mul_sum_le_prod_of_ae_mem_Icc hX_meas h01 t).trans ?_
  refine Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
    fun i hi ↦ ?_
  have hintX : Integrable (X i) P :=
    Integrable.of_mem_Icc 0 1 (hX_meas i) (h01 i hi)
  have hint_exp : Integrable (fun ω ↦ Real.exp (t * X i ω)) P :=
    integrable_exp_mul_of_mem_Icc (hX_meas i) (h01 i hi)
  have hint_chord : Integrable (fun ω ↦ 1 + (Real.exp t - 1) * X i ω) P :=
    (integrable_const 1).add (hintX.const_mul (Real.exp t - 1))
  calc ∫ ω, Real.exp (t * X i ω) ∂P
      ≤ ∫ ω, (1 + (Real.exp t - 1) * X i ω) ∂P := by
        refine integral_mono_ae hint_exp hint_chord ?_
        filter_upwards [h01 i hi] with ω ⟨h0, h1⟩
        exact exp_mul_le_chord h0 h1 t
    _ = 1 + (Real.exp t - 1) * ∫ ω, X i ω ∂P := by
        rw [integral_add (integrable_const 1) (hintX.const_mul _), integral_const, probReal_univ,
          one_smul, integral_const_mul]

/-- MGF form of
`ProbabilityTheory.IsNegAssociated.integral_exp_mul_sum_le_prod_one_add_integral`. -/
theorem IsNegAssociated.mgf_sum_le_prod_one_add_integral {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hX : IsNegAssociated X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) {s : Finset ι}
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    mgf (fun ω ↦ ∑ i ∈ s, X i ω) P t ≤ ∏ i ∈ s, (1 + (Real.exp t - 1) * ∫ ω, X i ω ∂P) :=
  hX.integral_exp_mul_sum_le_prod_one_add_integral hX_meas h01 t

private lemma integral_binary_eq_prob_one {P : Measure Ω}
    {Y : Ω → ℝ} (hY_meas : AEMeasurable Y P) (hY_bin : ∀ᵐ ω ∂P, Y ω = 0 ∨ Y ω = 1) :
    ∫ ω, Y ω ∂P = P.real {ω | Y ω = 1} := by
  let Z := hY_meas.mk Y
  have hYZ : Y =ᵐ[P] Z := hY_meas.ae_eq_mk
  have hZm : Measurable Z := hY_meas.measurable_mk
  have hset : ({ω | Y ω = 1} : Set Ω) =ᵐ[P] {ω | Z ω = 1} :=
    hYZ.mono fun _ hω ↦ by simp [hω]
  have hZ_ind : Z =ᵐ[P] ({ω | Z ω = 1} : Set Ω).indicator (fun _ ↦ 1) := by
    filter_upwards [hY_bin, hYZ] with ω hω heq
    rw [← heq]
    rcases hω with h0 | h1
    · have hnot : ω ∉ ({ω | Z ω = 1} : Set Ω) := fun h ↦ by
        have : (0 : ℝ) = 1 := h0.symm.trans (heq.trans h)
        norm_num at this
      rw [Set.indicator_of_notMem hnot, h0]
    · have hmem : ω ∈ ({ω | Z ω = 1} : Set Ω) := heq.symm.trans h1
      rw [Set.indicator_of_mem hmem, h1]
  rw [integral_congr_ae (hYZ.trans hZ_ind),
    integral_indicator_const (1 : ℝ) (s := {ω | Z ω = 1}) (hZm (measurableSet_singleton 1)),
    smul_eq_mul, mul_one, measureReal_congr hset]

/-- **Shao's MGF bound for `{0, 1}`-valued negatively associated families**: for any `t : ℝ`,
`∫ ω, Real.exp (t * ∑ i ∈ s, X i ω) ∂P ≤ ∏ i ∈ s, (1 + (Real.exp t - 1) * P.real {ω | X i ω = 1})`
. -/
theorem IsNegAssociated.integral_exp_mul_sum_le_prod_one_add_prob {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hX : IsNegAssociated X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) {s : Finset ι}
    (hbin : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω = 0 ∨ X i ω = 1) (t : ℝ) :
    ∫ ω, Real.exp (t * ∑ i ∈ s, X i ω) ∂P ≤
      ∏ i ∈ s, (1 + (Real.exp t - 1) * P.real {ω | X i ω = 1}) := by
  have h01 : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1 := fun i hi ↦
    (hbin i hi).mono fun _ hω ↦ by rcases hω with h | h <;> simp [h]
  refine (hX.integral_exp_mul_sum_le_prod_one_add_integral hX_meas h01 t).trans_eq ?_
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [integral_binary_eq_prob_one (hX_meas i) (hbin i hi)]

/-- MGF form of `ProbabilityTheory.IsNegAssociated.integral_exp_mul_sum_le_prod_one_add_prob` . -/
theorem IsNegAssociated.mgf_sum_le_prod_one_add_prob {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hX : IsNegAssociated X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) {s : Finset ι}
    (hbin : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω = 0 ∨ X i ω = 1) (t : ℝ) :
    mgf (fun ω ↦ ∑ i ∈ s, X i ω) P t ≤
      ∏ i ∈ s, (1 + (Real.exp t - 1) * P.real {ω | X i ω = 1}) :=
  hX.integral_exp_mul_sum_le_prod_one_add_prob hX_meas hbin t

/-- **Comparison with an independent Poisson-binomial law**: if `[Fintype ι]` and `X` is a
negatively associated `{0, 1}`-valued family with marginal success probabilities `p : ι → I`, then
for every `t : ℝ` the MGF of `∑ i, X i` is bounded above by the MGF of
`TauCeti.Probability.poissonBinomialMeasure p` . -/
theorem IsNegAssociated.mgf_sum_le_mgf_poissonBinomial [Fintype ι] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hX : IsNegAssociated X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hbin : ∀ i, ∀ᵐ ω ∂P, X i ω = 0 ∨ X i ω = 1) (p : ι → I)
    (hp : ∀ i, P.real {ω | X i ω = 1} = (p i : ℝ)) (t : ℝ) :
    mgf (fun ω ↦ ∑ i, X i ω) P t ≤
      mgf id ((TauCeti.Probability.poissonBinomialMeasure p).map (Nat.cast : ℕ → ℝ)) t := by
  rw [TauCeti.Probability.mgf_id_map_cast_poissonBinomialMeasure]
  refine (hX.mgf_sum_le_prod_one_add_prob hX_meas (fun i _ ↦ hbin i) t).trans_eq ?_
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [hp i]; ring

/-- Uniform upper-marginal binomial MGF bound under nonnegative tilts `0 ≤ t` for `[0, 1]`-valued
negatively associated families. -/
theorem IsNegAssociated.integral_exp_mul_sum_le_pow_of_nonneg {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hX : IsNegAssociated X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) {s : Finset ι}
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) {δ : ℝ}
    (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂P ≤ δ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, Real.exp (t * ∑ i ∈ s, X i ω) ∂P ≤ (1 + (Real.exp t - 1) * δ) ^ s.card := by
  refine (hX.integral_exp_mul_sum_le_prod_one_add_integral hX_meas h01 t).trans ?_
  rw [← Finset.prod_const]
  refine Finset.prod_le_prod₀ ?_ ?_
  · intro i hi
    have hint : 0 ≤ ∫ ω, X i ω ∂P :=
      integral_nonneg_of_ae ((h01 i hi).mono fun _ hω ↦ hω.1)
    have hexp : 0 ≤ Real.exp t - 1 := sub_nonneg.mpr (Real.one_le_exp ht)
    positivity
  · intro i hi
    have hexp : 0 ≤ Real.exp t - 1 := sub_nonneg.mpr (Real.one_le_exp ht)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hmean i hi) hexp)

/-- Uniform lower-marginal binomial MGF bound under nonpositive tilts `t ≤ 0` for `[0, 1]`-valued
negatively associated families. -/
theorem IsNegAssociated.integral_exp_mul_sum_le_pow_of_nonpos {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hX : IsNegAssociated X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) {s : Finset ι}
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) {δ : ℝ}
    (hmean : ∀ i ∈ s, δ ≤ ∫ ω, X i ω ∂P) {t : ℝ} (ht : t ≤ 0) :
    ∫ ω, Real.exp (t * ∑ i ∈ s, X i ω) ∂P ≤ (1 + (Real.exp t - 1) * δ) ^ s.card := by
  refine (hX.integral_exp_mul_sum_le_prod_one_add_integral hX_meas h01 t).trans ?_
  rw [← Finset.prod_const]
  refine Finset.prod_le_prod₀ ?_ ?_
  · intro i hi
    have hintX : Integrable (X i) P := Integrable.of_mem_Icc 0 1 (hX_meas i) (h01 i hi)
    have hint_le1 : ∫ ω, X i ω ∂P ≤ 1 := by
      have h1 : (∫ ω, X i ω ∂P) ≤ ∫ _ : Ω, (1 : ℝ) ∂P :=
        integral_mono_ae hintX (integrable_const 1) ((h01 i hi).mono fun _ hω ↦ hω.2)
      simpa using h1
    have hint_ge0 : 0 ≤ ∫ ω, X i ω ∂P :=
      integral_nonneg_of_ae ((h01 i hi).mono fun _ hω ↦ hω.1)
    have hexp_pos : 0 < Real.exp t := Real.exp_pos t
    nlinarith
  · intro i hi
    have hexp : Real.exp t - 1 ≤ 0 := sub_nonpos.mpr (Real.exp_le_one_iff.mpr ht)
    exact add_le_add le_rfl (mul_le_mul_of_nonpos_left (hmean i hi) hexp)

/-- Binomial MGF upper bound for all `t : ℝ` when every coordinate `i ∈ s` of a `[0, 1]`-valued
negatively associated family has exact mean `δ`. -/
theorem IsNegAssociated.integral_exp_mul_sum_le_pow_of_integral_eq {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hX : IsNegAssociated X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) {s : Finset ι}
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) {δ : ℝ}
    (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂P = δ) (t : ℝ) :
    ∫ ω, Real.exp (t * ∑ i ∈ s, X i ω) ∂P ≤ (1 + (Real.exp t - 1) * δ) ^ s.card := by
  refine (hX.integral_exp_mul_sum_le_prod_one_add_integral hX_meas h01 t).trans_eq ?_
  rw [Finset.prod_congr rfl fun i hi ↦ by rw [hmean i hi], Finset.prod_const]

/-- Binomial MGF upper bound for all `t : ℝ` when every coordinate `i ∈ s` of a `{0, 1}`-valued
negatively associated family has success probability `P.real {ω | X i ω = 1} = δ`. -/
theorem IsNegAssociated.integral_exp_mul_sum_le_pow_of_prob_eq {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hX : IsNegAssociated X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) {s : Finset ι}
    (hbin : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω = 0 ∨ X i ω = 1) {δ : ℝ}
    (hp : ∀ i ∈ s, P.real {ω | X i ω = 1} = δ) (t : ℝ) :
    ∫ ω, Real.exp (t * ∑ i ∈ s, X i ω) ∂P ≤ (1 + (Real.exp t - 1) * δ) ^ s.card := by
  refine (hX.integral_exp_mul_sum_le_prod_one_add_prob hX_meas hbin t).trans_eq ?_
  rw [Finset.prod_congr rfl fun i hi ↦ by rw [hp i hi], Finset.prod_const]

/-- Comparison with `TauCeti.Probability.mgf_id_map_cast_binomial`: for any `t : ℝ`, if a
`{0, 1}`-valued negatively associated family has constant success probability `δ : I` on `s`, then
`mgf (fun ω ↦ ∑ i ∈ s, X i ω) P t ≤ mgf id Bin(ℝ, s.card, δ) t` . -/
theorem IsNegAssociated.mgf_sum_le_mgf_binomial {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (hX : IsNegAssociated X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    {s : Finset ι} (hbin : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω = 0 ∨ X i ω = 1)
    {δ : I} (hp : ∀ i ∈ s, P.real {ω | X i ω = 1} = (δ : ℝ)) (t : ℝ) :
    mgf (fun ω ↦ ∑ i ∈ s, X i ω) P t ≤ mgf id Bin(ℝ, s.card, δ) t := by
  rw [TauCeti.Probability.mgf_id_map_cast_binomial]
  refine (hX.integral_exp_mul_sum_le_pow_of_prob_eq hX_meas hbin hp t).trans_eq ?_
  congr 1; ring

/-- Exponential Poissonian majorant for `[0, 1]`-valued negatively associated families with
uniform mean `δ`:
`∫ ω, Real.exp (t * ∑ i ∈ s, X i ω) ∂P ≤ Real.exp (s.card * δ * (Real.exp t - 1))`. -/
theorem IsNegAssociated.integral_exp_mul_sum_le_exp_of_integral_eq {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hX : IsNegAssociated X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) {s : Finset ι}
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) {δ : ℝ}
    (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂P = δ) (t : ℝ) :
    ∫ ω, Real.exp (t * ∑ i ∈ s, X i ω) ∂P ≤ Real.exp (s.card * δ * (Real.exp t - 1)) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp
  · have h_nn : 0 ≤ 1 + (Real.exp t - 1) * δ := by
      have hintX : Integrable (X i₀) P := Integrable.of_mem_Icc 0 1 (hX_meas i₀) (h01 i₀ hi₀)
      have h0 : 0 ≤ δ := hmean i₀ hi₀ ▸ integral_nonneg_of_ae ((h01 i₀ hi₀).mono fun _ h ↦ h.1)
      have h1 : δ ≤ 1 := by
        have h_le := integral_mono_ae hintX (integrable_const 1)
          ((h01 i₀ hi₀).mono fun _ h ↦ h.2)
        simpa [hmean i₀ hi₀] using h_le
      have hexp : 0 < Real.exp t := Real.exp_pos t
      nlinarith
    have h1 := hX.integral_exp_mul_sum_le_pow_of_integral_eq hX_meas h01 hmean t
    have h2 : (1 + (Real.exp t - 1) * δ) ^ s.card ≤
        (Real.exp ((Real.exp t - 1) * δ)) ^ s.card := by
      refine pow_le_pow_left₀ h_nn ?_ s.card
      linarith [Real.add_one_le_exp ((Real.exp t - 1) * δ)]
    refine h1.trans (h2.trans_eq ?_)
    rw [← Real.exp_nat_mul]
    congr 1; ring

end BoundedAndBinaryMGF

/-! ### Positive real-base power bounds and Chernoff tail bounds -/

section PowerAndChernoff

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- **Shao's real-base power comparison** (`0 < r`):
`∫ ω, r ^ (∑ i ∈ s, X i ω) ∂P ≤ ∏ i ∈ s, ∫ ω, r ^ (X i ω) ∂P` . -/
theorem IsNegAssociated.integral_rpow_sum_le_prod {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (hX : IsNegAssociated X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    (s : Finset ι) {r : ℝ} (hr : 0 < r)
    (h_int : ∀ i ∈ s, Integrable (fun ω ↦ r ^ (X i ω)) P) :
    ∫ ω, r ^ (∑ i ∈ s, X i ω) ∂P ≤ ∏ i ∈ s, ∫ ω, r ^ (X i ω) ∂P := by
  have h_eq (f : Ω → ℝ) : (fun ω ↦ r ^ (f ω)) = fun ω ↦ Real.exp (Real.log r * f ω) := by
    ext ω; rw [Real.rpow_def_of_pos hr, mul_comm]
  rw [h_eq (fun ω ↦ ∑ i ∈ s, X i ω)]
  simp_rw [h_eq (X _)]
  exact hX.integral_exp_mul_sum_le_prod_of_integrable hX_meas s (Real.log r)
    (fun i hi ↦ by simpa only [← h_eq] using h_int i hi)

/-- **Shao's negative real-base power comparison** (`0 < r`):
`∫ ω, r ^ (-(∑ i ∈ s, X i ω)) ∂P ≤ ∏ i ∈ s, ∫ ω, r ^ (-(X i ω)) ∂P` . -/
theorem IsNegAssociated.integral_rpow_neg_sum_le_prod {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (hX : IsNegAssociated X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    (s : Finset ι) {r : ℝ} (hr : 0 < r)
    (h_int : ∀ i ∈ s, Integrable (fun ω ↦ r ^ (-(X i ω))) P) :
    ∫ ω, r ^ (-(∑ i ∈ s, X i ω)) ∂P ≤ ∏ i ∈ s, ∫ ω, r ^ (-(X i ω)) ∂P := by
  have h_eq (f : Ω → ℝ) :
      (fun ω ↦ r ^ (-(f ω))) = fun ω ↦ Real.exp (Real.log r⁻¹ * f ω) := by
    ext ω; rw [Real.rpow_def_of_pos hr, Real.log_inv, mul_neg, neg_mul, mul_comm]
  rw [h_eq (fun ω ↦ ∑ i ∈ s, X i ω)]
  simp_rw [h_eq (X _)]
  exact hX.integral_exp_mul_sum_le_prod_of_integrable hX_meas s (Real.log r⁻¹)
    (fun i hi ↦ by simpa only [← h_eq] using h_int i hi)

/-- Binary `{0, 1}` real-base power comparison (`0 < r`):
`∫ ω, r ^ (∑ i ∈ s, X i ω) ∂P ≤ ∏ i ∈ s, (1 + (r - 1) * P.real {ω | X i ω = 1})` . -/
theorem IsNegAssociated.integral_rpow_sum_le_prod_one_add_prob {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hX : IsNegAssociated X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) {s : Finset ι}
    (hbin : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω = 0 ∨ X i ω = 1) {r : ℝ} (hr : 0 < r) :
    ∫ ω, r ^ (∑ i ∈ s, X i ω) ∂P ≤
      ∏ i ∈ s, (1 + (r - 1) * P.real {ω | X i ω = 1}) := by
  have h_eq :
      (fun ω ↦ r ^ (∑ i ∈ s, X i ω)) = fun ω ↦ Real.exp (Real.log r * ∑ i ∈ s, X i ω) := by
    ext ω; rw [Real.rpow_def_of_pos hr, mul_comm]
  rw [h_eq]
  have h := hX.integral_exp_mul_sum_le_prod_one_add_prob hX_meas hbin (Real.log r)
  rwa [Real.exp_log hr] at h

/-- Binary `{0, 1}` negative real-base power comparison (`0 < r`):
`∫ ω, r ^ (-(∑ i ∈ s, X i ω)) ∂P ≤ ∏ i ∈ s, (1 + (r⁻¹ - 1) * P.real {ω | X i ω = 1})` . -/
theorem IsNegAssociated.integral_rpow_neg_sum_le_prod_one_add_prob {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hX : IsNegAssociated X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) {s : Finset ι}
    (hbin : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω = 0 ∨ X i ω = 1) {r : ℝ} (hr : 0 < r) :
    ∫ ω, r ^ (-(∑ i ∈ s, X i ω)) ∂P ≤
      ∏ i ∈ s, (1 + (r⁻¹ - 1) * P.real {ω | X i ω = 1}) := by
  have h_eq : (fun ω ↦ r ^ (-(∑ i ∈ s, X i ω))) =
      fun ω ↦ Real.exp (Real.log r⁻¹ * ∑ i ∈ s, X i ω) := by
    ext ω; rw [Real.rpow_def_of_pos hr, Real.log_inv, mul_neg, neg_mul, mul_comm]
  rw [h_eq]
  have h := hX.integral_exp_mul_sum_le_prod_one_add_prob hX_meas hbin (Real.log r⁻¹)
  rwa [Real.exp_log (inv_pos.mpr hr)] at h

/-- Binary `{0, 1}` uniform-marginal inverse-power bound (`0 < r`):
`∫ ω, (r⁻¹ : ℝ) ^ (∑ i ∈ s, X i ω) ∂P ≤ (1 + δ * (r⁻¹ - 1)) ^ s.card` . -/
theorem IsNegAssociated.integral_inv_rpow_sum_le_pow_of_prob_eq {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hX : IsNegAssociated X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) {s : Finset ι}
    (hbin : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω = 0 ∨ X i ω = 1) {δ : ℝ}
    (hp : ∀ i ∈ s, P.real {ω | X i ω = 1} = δ) {r : ℝ} (hr : 0 < r) :
    ∫ ω, (r⁻¹ : ℝ) ^ (∑ i ∈ s, X i ω) ∂P ≤ (1 + δ * (r⁻¹ - 1)) ^ s.card := by
  have h_eq : (fun ω ↦ (r⁻¹ : ℝ) ^ (∑ i ∈ s, X i ω)) =
      fun ω ↦ Real.exp (Real.log r⁻¹ * ∑ i ∈ s, X i ω) := by
    ext ω; rw [Real.rpow_def_of_pos (inv_pos.mpr hr), mul_comm]
  rw [h_eq]
  have h := hX.integral_exp_mul_sum_le_pow_of_prob_eq hX_meas hbin hp (Real.log r⁻¹)
  rw [Real.exp_log (inv_pos.mpr hr)] at h
  simpa only [mul_comm] using h

/-- Binary `{0, 1}` uniform-marginal negative-power bound (`0 < r`):
`∫ ω, r ^ (-(∑ i ∈ s, X i ω)) ∂P ≤ (1 + δ * (r⁻¹ - 1)) ^ s.card` . -/
theorem IsNegAssociated.integral_rpow_neg_sum_le_pow_of_prob_eq {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hX : IsNegAssociated X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) {s : Finset ι}
    (hbin : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω = 0 ∨ X i ω = 1) {δ : ℝ}
    (hp : ∀ i ∈ s, P.real {ω | X i ω = 1} = δ) {r : ℝ} (hr : 0 < r) :
    ∫ ω, r ^ (-(∑ i ∈ s, X i ω)) ∂P ≤ (1 + δ * (r⁻¹ - 1)) ^ s.card := by
  have h_eq : (fun ω ↦ r ^ (-(∑ i ∈ s, X i ω))) =
      fun ω ↦ (r⁻¹ : ℝ) ^ (∑ i ∈ s, X i ω) := by
    ext ω; rw [Real.inv_rpow hr.le, Real.rpow_neg hr.le]
  rw [h_eq]
  exact hX.integral_inv_rpow_sum_le_pow_of_prob_eq hX_meas hbin hp hr

/-- **Upper-tail Chernoff bound for negatively associated sums** (`0 ≤ t`):
`P.real {ω | u ≤ ∑ i ∈ s, X i ω} ≤ Real.exp (-t * u) * ∏ i ∈ s, mgf (X i) P t` . -/
theorem IsNegAssociated.measureReal_sum_ge_le_exp_mul_prod_mgf {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hX : IsNegAssociated X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) (s : Finset ι) {t : ℝ} (ht : 0 ≤ t)
    (h_int : ∀ i ∈ s, Integrable (fun ω ↦ Real.exp (t * X i ω)) P) (u : ℝ) :
    P.real {ω | u ≤ ∑ i ∈ s, X i ω} ≤ Real.exp (-t * u) * ∏ i ∈ s, mgf (X i) P t := by
  have h_sum_int : Integrable (fun ω ↦ Real.exp (t * ∑ i ∈ s, X i ω)) P :=
    hX.integrable_exp_mul_sum hX_meas s t h_int
  have h_ch := measure_ge_le_exp_mul_mgf u ht h_sum_int
  exact h_ch.trans (mul_le_mul_of_nonneg_left (hX.mgf_sum_le_prod hX_meas s t h_int)
    (Real.exp_pos _).le)

/-- **Lower-tail Chernoff bound for negatively associated sums** (`t ≤ 0`):
`P.real {ω | ∑ i ∈ s, X i ω ≤ u} ≤ Real.exp (-t * u) * ∏ i ∈ s, mgf (X i) P t` . -/
theorem IsNegAssociated.measureReal_sum_le_le_exp_mul_prod_mgf {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hX : IsNegAssociated X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) (s : Finset ι) {t : ℝ} (ht : t ≤ 0)
    (h_int : ∀ i ∈ s, Integrable (fun ω ↦ Real.exp (t * X i ω)) P) (u : ℝ) :
    P.real {ω | ∑ i ∈ s, X i ω ≤ u} ≤ Real.exp (-t * u) * ∏ i ∈ s, mgf (X i) P t := by
  have h_sum_int : Integrable (fun ω ↦ Real.exp (t * ∑ i ∈ s, X i ω)) P :=
    hX.integrable_exp_mul_sum hX_meas s t h_int
  have h_ch := measure_le_le_exp_mul_mgf u ht h_sum_int
  exact h_ch.trans (mul_le_mul_of_nonneg_left (hX.mgf_sum_le_prod hX_meas s t h_int)
    (Real.exp_pos _).le)

end PowerAndChernoff

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

open TauCeti.Probability

/-- Strict-gap non-vacuity witness for Shao's MGF inequality: on `Fin 2 → ℕ` with the binary
multivariate hypergeometric probability measure `multivariateHypergeometricMeasure (fun _ ↦ 1) 1`,
the real cast coordinates `X i k = (k i : ℝ)` are negatively associated and satisfy the strict
inequality `mgf (fun k ↦ ∑ i, X i k) P 1 < ∏ i, mgf (X i) P 1` (`e < ((1 + e) / 2) ^ 2`). -/
theorem exists_isNegAssociated_mgf_strict_lt :
    ∃ (X : Fin 2 → (Fin 2 → ℕ) → ℝ) (P : Measure (Fin 2 → ℕ)),
      IsProbabilityMeasure P ∧
      IsNegAssociated X P ∧
      mgf (fun ω ↦ ∑ i, X i ω) P 1 < ∏ i, mgf (X i) P 1 := by
  let P := multivariateHypergeometricMeasure (fun _ : Fin 2 ↦ 1) 1
  have hP : IsProbabilityMeasure P :=
    isProbabilityMeasure_multivariateHypergeometricMeasure (fun _ : Fin 2 ↦ 1) (by decide)
  let X : Fin 2 → (Fin 2 → ℕ) → ℝ := fun i k ↦ (k i : ℝ)
  have hNA : IsNegAssociated X P := isNegAssociated_cast_multivariateHypergeometricMeasure _ 1
  have hsum_ae : (fun k : Fin 2 → ℕ ↦ ∑ i : Fin 2, X i k) =ᵐ[P] fun _ ↦ 1 :=
    (ae_multivariateHypergeometricMeasure (fun _ : Fin 2 ↦ 1) 1).mono fun k hk ↦ by
      dsimp [X]; exact_mod_cast hk.1
  have hLHS : mgf (fun k ↦ ∑ i, X i k) P 1 = Real.exp 1 := by
    rw [mgf_congr hsum_ae, mgf_const, mul_one]
  have hcoord_mgf (i : Fin 2) : mgf (X i) P 1 = (1 + Real.exp 1) / 2 := by
    have hmap : P.map (X i) = (hypergeometricMeasure 2 1 1).map (Nat.cast : ℕ → ℝ) := by
      change P.map (Nat.cast ∘ fun k : Fin 2 → ℕ ↦ k i) = _
      rw [← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
        map_eval_multivariateHypergeometricMeasure]
      rfl
    rw [← mgf_id_map Measurable.of_discrete.aemeasurable, hmap,
      mgf_id_map_cast_hypergeometricMeasure (by decide : 1 ≤ 2) 1]
    have hw0 : (hypergeometricWeight 2 1 1 0).toReal = 1 / 2 := by
      rw [hypergeometricWeight_of_le (by decide)]; norm_num
    have hw1 : (hypergeometricWeight 2 1 1 1).toReal = 1 / 2 := by
      rw [hypergeometricWeight_of_le (by decide)]; norm_num
    rw [Finset.sum_range_succ, Finset.sum_range_one, hw0, hw1]
    simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one, Nat.cast_one]
    ring
  have hRHS : ∏ i : Fin 2, mgf (X i) P 1 = ((1 + Real.exp 1) / 2) ^ 2 := by
    rw [Fin.prod_univ_two, hcoord_mgf 0, hcoord_mgf 1, sq]
  have hlt : Real.exp 1 < ((1 + Real.exp 1) / 2) ^ 2 := by
    have hne : Real.exp 1 ≠ 1 := (Real.one_lt_exp_iff.mpr one_pos).ne'
    have hsq : 0 < (Real.exp 1 - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    nlinarith
  exact ⟨X, P, hP, hNA, hLHS ▸ hRHS ▸ hlt⟩

/-- Sharpness witness for Shao's MGF inequality: on `(ℝ, rademacherMeasure)`, the replicated
identity family `fun (_ : Fin 2) x ↦ x` is not negatively associated and strictly violates Shao's
bound: `∏ i, mgf (X i) rademacherMeasure 1 < mgf (fun x ↦ ∑ i, X i x) rademacherMeasure 1` . -/
theorem exists_not_isNegAssociated_mgf_gt :
    ∃ (X : Fin 2 → ℝ → ℝ),
      ¬ IsNegAssociated X rademacherMeasure ∧
      ∏ i, mgf (X i) rademacherMeasure 1 < mgf (fun ω ↦ ∑ i, X i ω) rademacherMeasure 1 := by
  let X : Fin 2 → ℝ → ℝ := fun _ x ↦ x
  have hnot : ¬ IsNegAssociated X rademacherMeasure := by
    intro hNA
    have hmem : MemLp (id : ℝ → ℝ) 2 rademacherMeasure :=
      (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr (integrable_rademacherMeasure _)
    have hcov := hNA.covariance_nonpos (i := (0 : Fin 2)) (j := 1) (by decide) hmem hmem
    change cov[id, id; rademacherMeasure] ≤ 0 at hcov
    rw [covariance_self measurable_id.aemeasurable, variance_id_rademacherMeasure] at hcov
    norm_num at hcov
  have h1 : mgf (id : ℝ → ℝ) rademacherMeasure 1 = (Real.exp 1 + Real.exp (-1)) / 2 := by
    rw [mgf, integral_rademacherMeasure]
    simp only [id_eq, mul_one, mul_neg]
    ring
  have hsum : mgf (fun ω ↦ ∑ i : Fin 2, X i ω) rademacherMeasure 1 =
      (Real.exp 2 + Real.exp (-2)) / 2 := by
    rw [mgf, integral_rademacherMeasure]
    simp only [X, Fin.sum_univ_two]
    ring_nf
  have hLHS : ∏ i : Fin 2, mgf (X i) rademacherMeasure 1 =
      ((Real.exp 1 + Real.exp (-1)) / 2) ^ 2 := by
    rw [Fin.prod_univ_two]; change mgf id rademacherMeasure 1 * mgf id rademacherMeasure 1 = _
    rw [h1, sq]
  have hgt : ((Real.exp 1 + Real.exp (-1)) / 2) ^ 2 < (Real.exp 2 + Real.exp (-2)) / 2 := by
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have hm2 : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by
      rw [← Real.exp_add]; norm_num
    have hprod : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hne : Real.exp 1 ≠ Real.exp (-1) := by
      have : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
      exact this.ne'
    have hsq : 0 < (Real.exp 1 - Real.exp (-1)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    rw [h2, hm2]
    nlinarith
  exact ⟨X, hnot, hLHS ▸ hsum ▸ hgt⟩

end Witnesses

end ProbabilityTheory
