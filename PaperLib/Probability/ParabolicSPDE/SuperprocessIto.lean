module

public import PaperLib.Probability.ParabolicSPDE.DyadicMaximal

/-!
# Time-Independent Exponential Itô Identity for Superprocesses

This module proves the time-independent exponential Itô identity
`IsSuperprocessMartingaleSolution.integral_mul_exp_neg_measurePairing_sub` for any solution `X` of
`IsSuperprocessMartingaleSolution ℱ P μ g X`, nonnegative `f ∈ IsBoundedC2`, `a ≤ b`, and bounded
`ℱ_a`-measurable weight `Z`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace Laplacian TauCeti
open scoped NNReal ENNReal RealInnerProductSpace

namespace ProbabilityTheory

section TimeIndependentIto

private lemma aestronglyMeasurable_finset_sup' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Finset ℕ} (hs : s.Nonempty) {φ : ℕ → Ω → ℝ}
    (hφ : ∀ j ∈ s, AEStronglyMeasurable (φ j) P) :
    AEStronglyMeasurable (fun ω ↦ s.sup' hs (fun j ↦ φ j ω)) P := by
  induction s using Finset.cons_induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | cons x t hx ih =>
    rcases Finset.eq_empty_or_nonempty t with rfl | ht
    · simpa using hφ x (Finset.mem_cons_self x ∅)
    · have heq : (fun ω ↦ (Finset.cons x t hx).sup' hs (fun j ↦ φ j ω)) =
          fun ω ↦ max (φ x ω) (t.sup' ht (fun j ↦ φ j ω)) := by
        ext ω; exact Finset.sup'_cons ht _
      rw [heq]
      exact (hφ x (Finset.mem_cons_self x t)).sup
        (ih ht fun j hj ↦ hφ j (Finset.mem_cons.mpr (Or.inr hj)))

private lemma step_cutoff_ito_bound
    {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X) (hg : IsEnvironmentCovariance g)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsBoundedC2 f) (hf_nn : ∀ x, 0 ≤ f x)
    {M0 M2 : ℝ} (hM0 : ∀ x, |f x| ≤ M0) (hM2_nn : 0 ≤ M2) (hM2 : ∀ x, |Δ f x| ≤ M2)
    {a b : ℝ≥0} (hab_lt : a < b) {Z : Ω → ℝ} (hZ_meas : StronglyMeasurable[ℱ a] Z)
    {C_Z : ℝ} (hCZ_nn : 0 ≤ C_Z) (hCZ : ∀ ω, |Z ω| ≤ C_Z)
    {K : ℝ} (hK : 0 < K) (m : ℕ)
    (hY_path : ∀ᵐ ω ∂P, Continuous (fun r : ℝ≥0 ↦ (X r ω).real Set.univ))
    (hΔ_path : ∀ᵐ ω ∂P, Continuous (fun r : ℝ≥0 ↦ measurePairing (Δ f) (X r ω)))
    (hdrift_prod : Integrable (Function.uncurry fun r ω ↦ measurePairing (Δ f) (X r ω))
      ((nnvolume.restrict (Ioc a b)).prod P))
    (hq_prod : Integrable (Function.uncurry fun r ω ↦
      measurePairing (fun x ↦ (f x) ^ 2) (X r ω) +
        ∫ x, (∫ y, g (x, y) * f x * f y ∂(X r ω)) ∂(X r ω))
      ((nnvolume.restrict (Ioc a b)).prod P))
    (hZF_prod : Integrable (fun p : ℝ≥0 × Ω ↦
      Z p.2 * Real.exp (-measurePairing f (X p.1 p.2)) *
        (-measurePairing (Δ f) (X p.1 p.2) +
          (1 / 2 : ℝ) * (measurePairing (fun x ↦ (f x) ^ 2) (X p.1 p.2) +
            ∫ x, (∫ y, g (x, y) * f x * f y ∂(X p.1 p.2)) ∂(X p.1 p.2))))
      ((nnvolume.restrict (Ioc a b)).prod P))
    {IK : ℝ≥0 → Ω → ℝ}
    (hIK_meas : ∀ r, StronglyMeasurable[ℱ r] (IK r))
    (hIK_val : ∀ r ω, IK r ω = 0 ∨ IK r ω = 1)
    (hIK_anti : ∀ s t, s ≤ t → ∀ ω, IK t ω ≤ IK s ω)
    (hIK_Y : ∀ r ω, IK r ω = 1 →
      dyadicSup a b (fun s ω ↦ (X s ω).real Set.univ) r ω ≤ ENNReal.ofReal K)
    (hIK_N : ∀ r ω, IK r ω = 1 →
      dyadicSup a b (fun s ω ↦
        superprocessTestMartingale X f s ω - superprocessTestMartingale X f a ω) r ω ≤
        ENNReal.ofReal K)
    {maxN maxD maxA : Ω → ℝ}
    (hmaxN_L2 : MemLp maxN 2 P) (hmaxD_L2 : MemLp maxD 2 P) (hmaxA_L2 : MemLp maxA 2 P)
    (hmaxN_ge : ∀ j ∈ Finset.range (2 ^ m), ∀ ω,
      |superprocessTestMartingale X f (dyadicPt a b m (j + 1)) ω -
        superprocessTestMartingale X f (dyadicPt a b m j) ω| ≤ maxN ω)
    (hmaxD_ge : ∀ j ∈ Finset.range (2 ^ m), ∀ ω,
      |∫ r in Ioc (dyadicPt a b m j) (dyadicPt a b m (j + 1)),
        measurePairing (Δ f) (X r ω) ∂nnvolume| ≤ maxD ω)
    (hmaxA_ge : ∀ j ∈ Finset.range (2 ^ m), ∀ ω,
      |measurePairing f (X (dyadicPt a b m (j + 1)) ω) -
        measurePairing f (X (dyadicPt a b m j) ω)| ≤ maxA ω)
    (hdiff_int : Integrable (fun p : ℝ≥0 × Ω ↦
      (∑ j ∈ Finset.range (2 ^ m),
        if p.1 ∈ Ioc (dyadicPt a b m j) (dyadicPt a b m (j + 1)) then
          |Real.exp (-measurePairing f (X (dyadicPt a b m j) p.2)) -
            Real.exp (-measurePairing f (X p.1 p.2))|
        else 0) *
      |-measurePairing (Δ f) (X p.1 p.2) +
        (1 / 2 : ℝ) * (measurePairing (fun x ↦ (f x) ^ 2) (X p.1 p.2) +
          ∫ x, (∫ y, g (x, y) * f x * f y ∂(X p.1 p.2)) ∂(X p.1 p.2))|)
      ((nnvolume.restrict (Ioc a b)).prod P)) :
    let A : ℝ≥0 → Ω → ℝ := fun r ω ↦ measurePairing f (X r ω)
    let Q : ℝ≥0 → Ω → ℝ := fun r ω ↦ superprocessQuadVar g X f r ω
    let F : ℝ≥0 → Ω → ℝ := fun r ω ↦
      -measurePairing (Δ f) (X r ω) +
        (1 / 2 : ℝ) * (measurePairing (fun x ↦ (f x) ^ 2) (X r ω) +
          ∫ x, (∫ y, g (x, y) * f x * f y ∂(X r ω)) ∂(X r ω))
    let diffExp : ℝ≥0 × Ω → ℝ := fun p ↦
      (∑ j ∈ Finset.range (2 ^ m),
        if p.1 ∈ Ioc (dyadicPt a b m j) (dyadicPt a b m (j + 1)) then
          |Real.exp (-A (dyadicPt a b m j) p.2) - Real.exp (-A p.1 p.2)|
        else 0) * |F p.1 p.2|
    let LHS : ℝ := ∫ ω, Z ω * Real.exp (-A b ω) ∂P - ∫ ω, Z ω * Real.exp (-A a ω) ∂P
    let RHS : ℝ := ∫ r in Ioc a b, (∫ ω, Z ω * Real.exp (-A r ω) * F r ω ∂P) ∂nnvolume
    let δ : ℝ := ((b : ℝ) - (a : ℝ)) / ((2 ^ m : ℕ) : ℝ)
    |LHS - RHS| ≤
      3 * C_Z * ∫ ω, (1 - IK b ω) ∂P +
      C_Z * ∫ ω, (1 - IK b ω) * (∫ r in Ioc a b, |F r ω| ∂nnvolume) ∂P +
      C_Z * ∫ ω, (∫ r in Ioc a b, diffExp (r, ω) ∂nnvolume) ∂P +
      C_Z * (M2 * K * Real.sqrt ((b : ℝ) - (a : ℝ)) * Real.sqrt δ *
          Real.sqrt (∫ ω, (Q b ω - Q a ω) ∂P) +
        (1 / 2 : ℝ) * (M2 * K) ^ 2 * ((b : ℝ) - (a : ℝ)) * δ +
        (2 / 3 : ℝ) * Real.sqrt (∫ ω, (maxN ω) ^ 2 ∂P) *
          Real.sqrt (3 * K ^ 4 + 24 * K ^ 2 * ∫ ω, (Q b ω - Q a ω) ∂P) +
        (2 / 3 : ℝ) * (M2 * K) ^ 3 * ((b : ℝ) - (a : ℝ)) * δ ^ 2 +
        Real.sqrt (∫ ω, (maxN ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (maxD ω) ^ 2 ∂P) +
        (1 / 2 : ℝ) * ∫ ω, (maxD ω) ^ 2 ∂P +
        ∫ ω, (maxA ω) ^ 2 ∂P) := by
  intro A Q F diffExp LHS RHS δ
  have : IsProbabilityMeasure P := hX.1
  have hab : a ≤ b := hab_lt.le
  have hmp := hX.2.2.2.2.2.2 f hf
  have hA_ad := (hX.2.2.2.2.1 f hf.measurable ⟨M0, hM0⟩).1
  have hA_meas : ∀ r, Measurable (A r) := fun r ↦ (hA_ad r).mono (ℱ.le r) le_rfl
  have hexp_meas : ∀ r, AEStronglyMeasurable (fun ω ↦ Real.exp (-A r ω)) P := fun r ↦
    Real.continuous_exp.comp_aestronglyMeasurable (hA_meas r).aestronglyMeasurable.neg
  have hA_nn : ∀ r ω, 0 ≤ A r ω := fun r ω ↦ measurePairing_nonneg hf_nn
  have hexp_pos : ∀ r ω, 0 < Real.exp (-A r ω) := fun r ω ↦ Real.exp_pos _
  have hexp_le1 : ∀ r ω, Real.exp (-A r ω) ≤ 1 := fun r ω ↦
    Real.exp_le_one_iff.mpr (by linarith [hA_nn r ω])
  have hIK_le1 : ∀ r ω, IK r ω ≤ 1 := fun r ω ↦ by rcases hIK_val r ω with h | h <;> linarith
  have hIK_nn : ∀ r ω, 0 ≤ IK r ω := fun r ω ↦ by rcases hIK_val r ω with h | h <;> linarith
  have hIKb_int : Integrable (fun ω ↦ 1 - IK b ω) P :=
    (integrable_const 1).sub (Integrable.of_bound
      ((hIK_meas b).mono (ℱ.le b)).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hIK_nn b ω)]; exact hIK_le1 b ω))
  let drift : ℝ≥0 → Ω → ℝ := fun r ω ↦ measurePairing (Δ f) (X r ω)
  let q : ℝ≥0 → Ω → ℝ := fun r ω ↦
    measurePairing (fun x ↦ (f x) ^ 2) (X r ω) +
      ∫ x, (∫ y, g (x, y) * f x * f y ∂(X r ω)) ∂(X r ω)
  let N : ℝ≥0 → Ω → ℝ := fun r ω ↦
    superprocessTestMartingale X f r ω - superprocessTestMartingale X f a ω
  have hF_prod : Integrable (Function.uncurry F) ((nnvolume.restrict (Ioc a b)).prod P) :=
    hdrift_prod.neg.add (hq_prod.const_mul (1 / 2 : ℝ))
  have hF_abs_int : Integrable (fun ω ↦ ∫ r in Ioc a b, |F r ω| ∂nnvolume) P := by
    simpa only [Function.uncurry_def, Real.norm_eq_abs] using hF_prod.norm.integral_prod_right
  have hRHS_swap : RHS = ∫ ω, (∫ r in Ioc a b, Z ω * Real.exp (-A r ω) * F r ω ∂nnvolume) ∂P :=
    (integral_prod _ hZF_prod).symm.trans (integral_prod_symm _ hZF_prod)
  set L := 2 ^ m
  let t := dyadicPt a b m
  let I : ℕ → Ω → ℝ := fun j ω ↦ IK (t j) ω
  let dA : ℕ → Ω → ℝ := fun j ω ↦ A (t (j + 1)) ω - A (t j) ω
  let dN : ℕ → Ω → ℝ := fun j ω ↦ N (t (j + 1)) ω - N (t j) ω
  let dD : ℕ → Ω → ℝ := fun j ω ↦ ∫ r in Ioc (t j) (t (j + 1)), drift r ω ∂nnvolume
  let R3 : ℕ → Ω → ℝ := fun j ω ↦
    Real.exp (-A (t (j + 1)) ω) - Real.exp (-A (t j) ω) +
      Real.exp (-A (t j) ω) * dA j ω - (1 / 2 : ℝ) * Real.exp (-A (t j) ω) * (dA j ω) ^ 2
  let Rem : ℕ → Ω → ℝ := fun j ω ↦
    I j ω * Real.exp (-A (t j) ω) * (dN j ω * dD j ω) +
    (1 / 2 : ℝ) * I j ω * Real.exp (-A (t j) ω) * (dD j ω) ^ 2 +
    I j ω * R3 j ω
  have hZ_ae : AEStronglyMeasurable Z P := (hZ_meas.mono (ℱ.le a)).aestronglyMeasurable
  have hW_meas : ∀ j, StronglyMeasurable[ℱ (t j)]
      (fun ω ↦ Z ω * I j ω * Real.exp (-A (t j) ω)) := fun j ↦ by
    have h1 : StronglyMeasurable[ℱ (t j)] (fun ω ↦ A (t j) ω) :=
      (hA_ad (t j)).stronglyMeasurable
    have h2 : StronglyMeasurable[ℱ (t j)] (fun ω ↦ Real.exp (-A (t j) ω)) :=
      Real.continuous_exp.comp_stronglyMeasurable h1.neg
    exact ((hZ_meas.mono (ℱ.mono (le_dyadicPt a b m j))).mul (hIK_meas (t j))).mul h2
  have hW_bd : ∀ j ω, |Z ω * I j ω * Real.exp (-A (t j) ω)| ≤ C_Z := fun j ω ↦ by
    rw [abs_mul, abs_mul, abs_of_nonneg (hIK_nn (t j) ω), abs_of_pos (hexp_pos (t j) ω)]
    calc |Z ω| * I j ω * Real.exp (-A (t j) ω)
        ≤ C_Z * 1 * 1 := mul_le_mul (mul_le_mul (hCZ ω) (hIK_le1 (t j) ω)
          (hIK_nn (t j) ω) hCZ_nn) (hexp_le1 (t j) ω) (hexp_pos (t j) ω).le
          (mul_nonneg hCZ_nn zero_le_one)
      _ = C_Z := by ring
  have hterm_mart : ∀ j ∈ Finset.range L,
      ∫ ω, Z ω * I j ω * Real.exp (-A (t j) ω) * dN j ω ∂P = 0 := fun j _ ↦ by
    have h0 := hX.integral_mul_testMartingale_sub_eq_zero hf
      (dyadicPt_mono a b m (Nat.le_succ j)) (hW_meas j) (hW_bd j)
    simpa only [dN, N, sub_sub_sub_cancel_right] using h0
  have hterm_qv : ∀ j ∈ Finset.range L,
      ∫ ω, Z ω * I j ω * Real.exp (-A (t j) ω) * (dN j ω) ^ 2 ∂P =
        ∫ ω, Z ω * I j ω * Real.exp (-A (t j) ω) *
          (∫ r in Ioc (t j) (t (j + 1)), q r ω ∂nnvolume) ∂P := fun j _ ↦ by
    have h1 := hX.integral_mul_sq_testMartingale_sub_eq hf
      (dyadicPt_mono a b m (Nat.le_succ j)) (hW_meas j) (hW_bd j)
    simp only [dN, N, sub_sub_sub_cancel_right]
    rw [h1]
    refine integral_congr_ae ?_
    filter_upwards [superprocessQuadVar_sub_eq_setIntegral hX hg hf.continuous ⟨M0, hM0⟩
      (dyadicPt_mono a b m (Nat.le_succ j))] with ω hω
    rw [hω]
  let RHS_m : ℝ := ∑ j ∈ Finset.range L,
    ∫ ω, Z ω * I j ω * Real.exp (-A (t j) ω) *
      (∫ r in Ioc (t j) (t (j + 1)), F r ω ∂nnvolume) ∂P
  have hF_sub_int : ∀ j, Integrable (fun ω ↦ ∫ r in Ioc (t j) (t (j + 1)), F r ω ∂nnvolume) P :=
    fun j ↦ (hF_prod.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Ioc_subset_Ioc (le_dyadicPt a b m j) (dyadicPt_le hab m (j + 1)))
        le_rfl) le_rfl)).integral_prod_right
  have hq_sub_int : ∀ j, Integrable (fun ω ↦ ∫ r in Ioc (t j) (t (j + 1)), q r ω ∂nnvolume) P :=
    fun j ↦ (hq_prod.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Ioc_subset_Ioc (le_dyadicPt a b m j) (dyadicPt_le hab m (j + 1)))
        le_rfl) le_rfl)).integral_prod_right
  have hdD_int : ∀ j, Integrable (dD j) P := fun j ↦
    (hdrift_prod.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Ioc_subset_Ioc (le_dyadicPt a b m j) (dyadicPt_le hab m (j + 1)))
        le_rfl) le_rfl)).integral_prod_right
  have hdA_ae : ∀ j, ∀ᵐ ω ∂P, dA j ω = dN j ω + dD j ω := fun j ↦ by
    filter_upwards [hΔ_path] with ω hωΔ
    have hhint : IntegrableOn (fun r ↦ drift r ω) (Ioc (0 : ℝ≥0) b) nnvolume :=
      (hωΔ.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hle := dyadicPt_mono a b m (Nat.le_succ j)
    have hunion : Ioc (0 : ℝ≥0) (t j) ∪ Ioc (t j) (t (j + 1)) = Ioc (0 : ℝ≥0) (t (j + 1)) :=
      Ioc_union_Ioc_eq_Ioc bot_le hle
    have h1 := setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hhint.mono_set (Ioc_subset_Ioc_right (dyadicPt_le hab m j)))
      (hhint.mono_set (Ioc_subset_Ioc bot_le (dyadicPt_le hab m (j + 1))))
    rw [hunion] at h1
    simp only [dA, dN, dD, A, N, superprocessTestMartingale_def]; linarith
  have hint_j : ∀ j ∈ Finset.range L, Integrable (fun ω ↦ Z ω * I j ω *
      (Real.exp (-A (t (j + 1)) ω) - Real.exp (-A (t j) ω))) P := fun j _ ↦
    Integrable.of_bound
      ((hZ_ae.mul ((hIK_meas (t j)).mono (ℱ.le _)).aestronglyMeasurable).mul
        ((hexp_meas (t (j + 1))).sub (hexp_meas (t j))))
      (2 * C_Z) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hIK_nn (t j) ω)]
        have hex : |Real.exp (-A (t (j + 1)) ω) - Real.exp (-A (t j) ω)| ≤ 2 := by
          rw [abs_le]; constructor <;> linarith [hexp_pos (t (j + 1)) ω,
            hexp_le1 (t (j + 1)) ω, hexp_pos (t j) ω, hexp_le1 (t j) ω]
        calc |Z ω| * I j ω * |Real.exp (-A (t (j + 1)) ω) - Real.exp (-A (t j) ω)|
            ≤ C_Z * 1 * 2 := mul_le_mul (mul_le_mul (hCZ ω) (hIK_le1 (t j) ω)
              (hIK_nn (t j) ω) hCZ_nn) hex (abs_nonneg _) (mul_nonneg hCZ_nn zero_le_one)
          _ = 2 * C_Z := by ring)
  have hint_end : Integrable (fun ω ↦ Z ω *
      (IK b ω * Real.exp (-A b ω) - IK a ω * Real.exp (-A a ω))) P :=
    Integrable.of_bound (hZ_ae.mul
      ((((hIK_meas b).mono (ℱ.le b)).aestronglyMeasurable.mul (hexp_meas b)).sub
        (((hIK_meas a).mono (ℱ.le a)).aestronglyMeasurable.mul (hexp_meas a))))
      (2 * C_Z) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |IK b ω * Real.exp (-A b ω) - IK a ω * Real.exp (-A a ω)| ≤ 2 := by
          rw [abs_le]; constructor <;> nlinarith [hIK_nn b ω, hIK_le1 b ω, hIK_nn a ω,
            hIK_le1 a ω, hexp_pos b ω, hexp_le1 b ω, hexp_pos a ω, hexp_le1 a ω]
        calc |Z ω| * |IK b ω * Real.exp (-A b ω) - IK a ω * Real.exp (-A a ω)|
            ≤ C_Z * 2 := mul_le_mul (hCZ ω) h1 (abs_nonneg _) hCZ_nn
          _ = 2 * C_Z := by ring)
  have hint_jump : Integrable (fun ω ↦ Z ω * ∑ j ∈ Finset.range L,
      (I j ω - I (j + 1) ω) * Real.exp (-A (t (j + 1)) ω)) P :=
    Integrable.of_bound (hZ_ae.mul (Finset.aestronglyMeasurable_fun_sum (Finset.range L)
      fun j _ ↦ ((((hIK_meas (t j)).mono (ℱ.le _)).aestronglyMeasurable.sub
        ((hIK_meas (t (j + 1))).mono (ℱ.le _)).aestronglyMeasurable).mul
        (hexp_meas (t (j + 1))))))
      C_Z (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have hnn : 0 ≤ ∑ j ∈ Finset.range L,
            (I j ω - I (j + 1) ω) * Real.exp (-A (t (j + 1)) ω) :=
          Finset.sum_nonneg fun j _ ↦ mul_nonneg
            (sub_nonneg.mpr (hIK_anti _ _ (dyadicPt_mono a b m (Nat.le_succ j)) ω))
            (hexp_pos _ ω).le
        have hle1 : ∑ j ∈ Finset.range L,
            (I j ω - I (j + 1) ω) * Real.exp (-A (t (j + 1)) ω) ≤ 1 := by
          calc ∑ j ∈ Finset.range L, (I j ω - I (j + 1) ω) * Real.exp (-A (t (j + 1)) ω)
              ≤ ∑ j ∈ Finset.range L, (I j ω - I (j + 1) ω) * 1 :=
                Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hexp_le1 _ ω)
                  (sub_nonneg.mpr (hIK_anti _ _ (dyadicPt_mono a b m (Nat.le_succ j)) ω))
            _ = I 0 ω - I L ω := by
                simp only [mul_one]
                have := Finset.sum_range_sub (fun j ↦ -I j ω) L
                simpa [sub_eq_add_neg, add_comm] using this
            _ ≤ 1 := by linarith [hIK_le1 (t 0) ω, hIK_nn (t L) ω]
        rw [abs_of_nonneg hnn]
        exact (mul_le_mul (hCZ ω) hle1 hnn hCZ_nn).trans (by rw [mul_one]))
  have h2_int : ∀ j, Integrable (fun ω ↦ Z ω * I j ω * Real.exp (-A (t j) ω) * dN j ω) P :=
    fun j ↦ (((hmp.1.integrable (t (j + 1))).sub (hmp.1.integrable (t j))).congr
      (ae_of_all _ fun ω ↦ by simp [dN, N])).bdd_mul
      ((hW_meas j).mono (ℱ.le _)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hW_bd j ω)
  have h3_int : ∀ j, Integrable (fun ω ↦ Z ω * I j ω * Real.exp (-A (t j) ω) * dD j ω) P :=
    fun j ↦ (hdD_int j).bdd_mul ((hW_meas j).mono (ℱ.le _)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hW_bd j ω)
  have h4_int : ∀ j, Integrable (fun ω ↦ (1 / 2 : ℝ) *
      (Z ω * I j ω * Real.exp (-A (t j) ω) * (dN j ω) ^ 2)) P := fun j ↦
    ((((hmp.2.1 (t (j + 1))).1.sub (hmp.2.1 (t j)).1).integrable_sq).congr
      (ae_of_all _ fun ω ↦ by simp [dN, N])).bdd_mul
      ((hW_meas j).mono (ℱ.le _)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hW_bd j ω)
      |>.const_mul _
  have hRem_int : ∀ j ∈ Finset.range L, Integrable (fun ω ↦ Z ω * Rem j ω) P := by
    intro j hj
    have hstep_ae : ∀ᵐ ω ∂P,
        (Z ω * I j ω * (Real.exp (-A (t (j + 1)) ω) - Real.exp (-A (t j) ω)) +
          Z ω * I j ω * Real.exp (-A (t j) ω) * dN j ω +
          Z ω * I j ω * Real.exp (-A (t j) ω) * dD j ω -
          (1 / 2 : ℝ) * (Z ω * I j ω * Real.exp (-A (t j) ω) * (dN j ω) ^ 2)) =
        Z ω * Rem j ω := by
      filter_upwards [hdA_ae j] with ω hdA
      dsimp only [Rem, R3]; rw [hdA]; ring
    exact ((((hint_j j hj).add (h2_int j)).add (h3_int j)).sub (h4_int j)).congr hstep_ae
  -- Exact telescoping expectation identity
  have htele_eq :
      (∫ ω, Z ω * (IK b ω * Real.exp (-A b ω) - IK a ω * Real.exp (-A a ω)) ∂P) +
      (∫ ω, Z ω * ∑ j ∈ Finset.range L,
        (I j ω - I (j + 1) ω) * Real.exp (-A (t (j + 1)) ω) ∂P) =
      RHS_m + ∫ ω, Z ω * ∑ j ∈ Finset.range L, Rem j ω ∂P := by
    have hterm_eq : ∀ j ∈ Finset.range L,
        ∫ ω, Z ω * I j ω * (Real.exp (-A (t (j + 1)) ω) - Real.exp (-A (t j) ω)) ∂P =
        (∫ ω, Z ω * I j ω * Real.exp (-A (t j) ω) *
          (∫ r in Ioc (t j) (t (j + 1)), F r ω ∂nnvolume) ∂P) +
        ∫ ω, Z ω * Rem j ω ∂P := by
      intro j hj
      have hstep_ae : ∀ᵐ ω ∂P,
          Z ω * I j ω * (Real.exp (-A (t (j + 1)) ω) - Real.exp (-A (t j) ω)) =
          (-(Z ω * I j ω * Real.exp (-A (t j) ω) * dN j ω) +
            (1 / 2 : ℝ) * (Z ω * I j ω * Real.exp (-A (t j) ω) * (dN j ω) ^ 2) -
            Z ω * I j ω * Real.exp (-A (t j) ω) * dD j ω) + Z ω * Rem j ω := by
        filter_upwards [hdA_ae j] with ω hdA
        dsimp only [Rem, R3]; rw [hdA]; ring
      have h5 : Integrable (fun ω ↦ Z ω * I j ω * Real.exp (-A (t j) ω) *
          (∫ r in Ioc (t j) (t (j + 1)), q r ω ∂nnvolume)) P :=
        (hq_sub_int j).bdd_mul ((hW_meas j).mono (ℱ.le _)).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hW_bd j ω)
      have h2neg : Integrable (fun ω ↦ -(Z ω * I j ω * Real.exp (-A (t j) ω) * dN j ω)) P :=
        (h2_int j).neg
      have h24 : Integrable (fun ω ↦ -(Z ω * I j ω * Real.exp (-A (t j) ω) * dN j ω) +
          (1 / 2 : ℝ) * (Z ω * I j ω * Real.exp (-A (t j) ω) * (dN j ω) ^ 2)) P :=
        h2neg.add (h4_int j)
      have h243 : Integrable (fun ω ↦ -(Z ω * I j ω * Real.exp (-A (t j) ω) * dN j ω) +
          (1 / 2 : ℝ) * (Z ω * I j ω * Real.exp (-A (t j) ω) * (dN j ω) ^ 2) -
          Z ω * I j ω * Real.exp (-A (t j) ω) * dD j ω) P := h24.sub (h3_int j)
      rw [integral_congr_ae hstep_ae, integral_add h243 (hRem_int j hj),
        integral_sub h24 (h3_int j), integral_add h2neg (h4_int j), integral_neg,
        hterm_mart j hj, neg_zero, zero_add, integral_const_mul, hterm_qv j hj]
      congr 1
      rw [← integral_const_mul, ← integral_sub (h5.const_mul (1 / 2 : ℝ)) (h3_int j)]
      refine integral_congr_ae ?_
      filter_upwards
        [((integrable_prod_iff' hdrift_prod.aestronglyMeasurable).mp hdrift_prod).1,
        ((integrable_prod_iff' hq_prod.aestronglyMeasurable).mp hq_prod).1] with ω hωD hωq
      have hωD' : IntegrableOn (fun r ↦ drift r ω) (Ioc a b) nnvolume := hωD
      have hωq' : IntegrableOn (fun r ↦ q r ω) (Ioc a b) nnvolume := hωq
      have hsub : Ioc (t j) (t (j + 1)) ⊆ Ioc a b :=
        Ioc_subset_Ioc (le_dyadicPt a b m j) (dyadicPt_le hab m (j + 1))
      have hF_eq : ∫ r in Ioc (t j) (t (j + 1)), F r ω ∂nnvolume =
          -dD j ω + (1 / 2 : ℝ) * ∫ r in Ioc (t j) (t (j + 1)), q r ω ∂nnvolume := by
        have hDneg : IntegrableOn (fun r ↦ -drift r ω) (Ioc (t j) (t (j + 1))) nnvolume :=
          (hωD'.mono_set hsub).neg
        dsimp only [F, dD]
        rw [integral_add hDneg ((hωq'.mono_set hsub).const_mul _),
          integral_neg, integral_const_mul]
      rw [hF_eq]; ring
    have hsum_lhs : ∑ j ∈ Finset.range L,
        ∫ ω, Z ω * I j ω * (Real.exp (-A (t (j + 1)) ω) - Real.exp (-A (t j) ω)) ∂P =
        (∫ ω, Z ω * (IK b ω * Real.exp (-A b ω) - IK a ω * Real.exp (-A a ω)) ∂P) +
        ∫ ω, Z ω * ∑ j ∈ Finset.range L,
          (I j ω - I (j + 1) ω) * Real.exp (-A (t (j + 1)) ω) ∂P := by
      rw [← integral_finsetSum _ hint_j, ← integral_add hint_end hint_jump]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      have hstep : ∀ j, Z ω * I j ω * (Real.exp (-A (t (j + 1)) ω) - Real.exp (-A (t j) ω)) =
          Z ω * (I (j + 1) ω * Real.exp (-A (t (j + 1)) ω) -
            I j ω * Real.exp (-A (t j) ω)) +
          Z ω * ((I j ω - I (j + 1) ω) * Real.exp (-A (t (j + 1)) ω)) := fun j ↦ by ring
      dsimp only
      simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Finset.sum_range_sub (fun j ↦ I j ω * Real.exp (-A (t j) ω)) L]
      simp only [I, t, L, dyadicPt_end hab m, dyadicPt_zero]
    rw [← hsum_lhs, Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib]
    congr 1
    rw [← integral_finsetSum _ hRem_int]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only; rw [Finset.mul_sum]
  -- Estimate the 4 pieces of |LHS - RHS|
  have hpiece1 : |LHS - ∫ ω, Z ω * (IK b ω * Real.exp (-A b ω) -
      IK a ω * Real.exp (-A a ω)) ∂P| ≤ 2 * C_Z * ∫ ω, (1 - IK b ω) ∂P := by
    have hsub_int1 : Integrable (fun ω ↦ Z ω * Real.exp (-A b ω)) P :=
      Integrable.of_bound (hZ_ae.mul (hexp_meas b)) C_Z (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hexp_pos b ω)]
        exact (mul_le_mul (hCZ ω) (hexp_le1 b ω) (hexp_pos b ω).le hCZ_nn).trans (by rw [mul_one]))
    have hsub_int2 : Integrable (fun ω ↦ Z ω * Real.exp (-A a ω)) P :=
      Integrable.of_bound (hZ_ae.mul (hexp_meas a)) C_Z (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hexp_pos a ω)]
        exact (mul_le_mul (hCZ ω) (hexp_le1 a ω) (hexp_pos a ω).le hCZ_nn).trans (by rw [mul_one]))
    have hsub12 : Integrable (fun ω ↦ Z ω * Real.exp (-A b ω) - Z ω * Real.exp (-A a ω)) P :=
      hsub_int1.sub hsub_int2
    dsimp only [LHS]
    rw [← integral_sub hsub_int1 hsub_int2, ← integral_sub hsub12 hint_end]
    refine abs_integral_le_integral_abs.trans ?_
    rw [← integral_const_mul]
    refine integral_mono ((hsub12.sub hint_end).abs)
      (hIKb_int.const_mul (2 * C_Z)) fun ω ↦ ?_
    have halg : (Z ω * Real.exp (-A b ω) - Z ω * Real.exp (-A a ω)) -
        Z ω * (IK b ω * Real.exp (-A b ω) - IK a ω * Real.exp (-A a ω)) =
        Z ω * ((1 - IK b ω) * Real.exp (-A b ω) - (1 - IK a ω) * Real.exp (-A a ω)) := by ring
    change |(Z ω * Real.exp (-A b ω) - Z ω * Real.exp (-A a ω)) -
        Z ω * (IK b ω * Real.exp (-A b ω) - IK a ω * Real.exp (-A a ω))| ≤
        2 * C_Z * (1 - IK b ω)
    rw [halg, abs_mul]
    have h1 : |(1 - IK b ω) * Real.exp (-A b ω) - (1 - IK a ω) * Real.exp (-A a ω)| ≤
        2 * (1 - IK b ω) := by
      have ha_le_b : 1 - IK a ω ≤ 1 - IK b ω := by linarith [hIK_anti a b hab ω]
      have hnn_b : 0 ≤ 1 - IK b ω := by linarith [hIK_le1 b ω]
      have hnn_a : 0 ≤ 1 - IK a ω := by linarith [hIK_le1 a ω]
      have hb_le : (1 - IK b ω) * Real.exp (-A b ω) ≤ 1 - IK b ω :=
        (mul_le_mul_of_nonneg_left (hexp_le1 b ω) hnn_b).trans (by rw [mul_one])
      have ha_le : (1 - IK a ω) * Real.exp (-A a ω) ≤ 1 - IK b ω :=
        (mul_le_mul ha_le_b (hexp_le1 a ω) (hexp_pos a ω).le hnn_b).trans (by rw [mul_one])
      have hb_nn : 0 ≤ (1 - IK b ω) * Real.exp (-A b ω) := mul_nonneg hnn_b (hexp_pos b ω).le
      have ha_nn : 0 ≤ (1 - IK a ω) * Real.exp (-A a ω) := mul_nonneg hnn_a (hexp_pos a ω).le
      rw [abs_le]; constructor <;> linarith
    calc |Z ω| * |(1 - IK b ω) * Real.exp (-A b ω) - (1 - IK a ω) * Real.exp (-A a ω)|
        ≤ C_Z * (2 * (1 - IK b ω)) := mul_le_mul (hCZ ω) h1 (abs_nonneg _) hCZ_nn
      _ = 2 * C_Z * (1 - IK b ω) := by ring
  have hpiece2 : |∫ ω, Z ω * ∑ j ∈ Finset.range L,
      (I j ω - I (j + 1) ω) * Real.exp (-A (t (j + 1)) ω) ∂P| ≤
      C_Z * ∫ ω, (1 - IK b ω) ∂P := by
    refine abs_integral_le_integral_abs.trans ?_
    rw [← integral_const_mul]
    refine integral_mono hint_jump.abs (hIKb_int.const_mul C_Z) fun ω ↦ ?_
    rw [abs_mul]
    have hnn : 0 ≤ ∑ j ∈ Finset.range L,
        (I j ω - I (j + 1) ω) * Real.exp (-A (t (j + 1)) ω) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg
        (sub_nonneg.mpr (hIK_anti _ _ (dyadicPt_mono a b m (Nat.le_succ j)) ω))
        (hexp_pos _ ω).le
    have hle : ∑ j ∈ Finset.range L,
        (I j ω - I (j + 1) ω) * Real.exp (-A (t (j + 1)) ω) ≤ 1 - IK b ω := by
      calc ∑ j ∈ Finset.range L, (I j ω - I (j + 1) ω) * Real.exp (-A (t (j + 1)) ω)
          ≤ ∑ j ∈ Finset.range L, (I j ω - I (j + 1) ω) * 1 :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hexp_le1 _ ω)
              (sub_nonneg.mpr (hIK_anti _ _ (dyadicPt_mono a b m (Nat.le_succ j)) ω))
        _ = I 0 ω - I L ω := by
            simp only [mul_one]
            have := Finset.sum_range_sub (fun j ↦ -I j ω) L
            simpa [sub_eq_add_neg, add_comm] using this
        _ ≤ 1 - IK b ω := by simp only [I, t, L, dyadicPt_end hab m]; linarith [hIK_le1 (t 0) ω]
    rw [abs_of_nonneg hnn]
    exact mul_le_mul (hCZ ω) hle hnn hCZ_nn
  have hpiece3 : |RHS_m - RHS| ≤
      C_Z * ∫ ω, (1 - IK b ω) * (∫ r in Ioc a b, |F r ω| ∂nnvolume) ∂P +
      C_Z * ∫ ω, (∫ r in Ioc a b, diffExp (r, ω) ∂nnvolume) ∂P := by
    have hRHS_m_int : ∀ j ∈ Finset.range L,
        Integrable (fun ω ↦ Z ω * I j ω * Real.exp (-A (t j) ω) *
          (∫ r in Ioc (t j) (t (j + 1)), F r ω ∂nnvolume)) P := fun j _ ↦
      (hF_sub_int j).bdd_mul ((hW_meas j).mono (ℱ.le _)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hW_bd j ω)
    have hRHS_m_eq : RHS_m = ∫ ω, (∑ j ∈ Finset.range L,
        Z ω * I j ω * Real.exp (-A (t j) ω) *
          ∫ r in Ioc (t j) (t (j + 1)), F r ω ∂nnvolume) ∂P :=
      (integral_finsetSum _ hRHS_m_int).symm
    have hsum_int : Integrable (fun ω ↦ ∑ j ∈ Finset.range L,
        Z ω * I j ω * Real.exp (-A (t j) ω) *
          ∫ r in Ioc (t j) (t (j + 1)), F r ω ∂nnvolume) P :=
      integrable_finsetSum _ hRHS_m_int
    have hRHS_int : Integrable (fun ω ↦
        ∫ r in Ioc a b, Z ω * Real.exp (-A r ω) * F r ω ∂nnvolume) P :=
      hZF_prod.integral_prod_right
    rw [hRHS_m_eq, hRHS_swap, ← integral_sub hsum_int hRHS_int]
    refine abs_integral_le_integral_abs.trans ?_
    have hdom1 : Integrable (fun ω ↦
        (1 - IK b ω) * (∫ r in Ioc a b, |F r ω| ∂nnvolume)) P :=
      hF_abs_int.bdd_mul hIKb_int.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
        change ‖1 - IK b ω‖ ≤ (1 : ℝ)
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hIK_le1 b ω])]
        linarith [hIK_nn b ω])
    have hdom2 : Integrable (fun ω ↦ ∫ r in Ioc a b, diffExp (r, ω) ∂nnvolume) P :=
      hdiff_int.integral_prod_right
    have hdom_int : Integrable (fun ω ↦ C_Z * ((1 - IK b ω) *
        (∫ r in Ioc a b, |F r ω| ∂nnvolume)) +
        C_Z * ∫ r in Ioc a b, diffExp (r, ω) ∂nnvolume) P :=
      (hdom1.const_mul C_Z).add (hdom2.const_mul C_Z)
    have hle := integral_mono_ae (hsum_int.sub hRHS_int).abs hdom_int ?_
    · rw [integral_add (hdom1.const_mul C_Z) (hdom2.const_mul C_Z),
        integral_const_mul, integral_const_mul] at hle
      exact hle
    · filter_upwards [((integrable_prod_iff' hF_prod.aestronglyMeasurable).mp hF_prod).1,
        ((integrable_prod_iff' hZF_prod.aestronglyMeasurable).mp hZF_prod).1,
        ((integrable_prod_iff' hdiff_int.aestronglyMeasurable).mp hdiff_int).1]
        with ω hωF hωZF hωdiff
      have hωF' : IntegrableOn (fun r ↦ F r ω) (Ioc a b) nnvolume := hωF
      have hωFabs : IntegrableOn (fun r ↦ |F r ω|) (Ioc a b) nnvolume := hωF'.abs
      have hωZF' : IntegrableOn (fun r ↦ Z ω * Real.exp (-A r ω) * F r ω) (Ioc a b) nnvolume :=
        hωZF
      have hωdiff' : IntegrableOn (fun r ↦ diffExp (r, ω)) (Ioc a b) nnvolume := hωdiff
      have hsplit_RHS := (setIntegral_Ioc_dyadic_sum hab m hωZF').symm
      have hsplit_F := (setIntegral_Ioc_dyadic_sum hab m hωFabs).symm
      have hsplit_diff := (setIntegral_Ioc_dyadic_sum hab m hωdiff').symm
      change |(∑ j ∈ Finset.range L, Z ω * I j ω * Real.exp (-A (t j) ω) *
          ∫ r in Ioc (t j) (t (j + 1)), F r ω ∂nnvolume) -
          ∫ r in Ioc a b, Z ω * Real.exp (-A r ω) * F r ω ∂nnvolume| ≤
          C_Z * ((1 - IK b ω) * ∫ r in Ioc a b, |F r ω| ∂nnvolume) +
          C_Z * ∫ r in Ioc a b, diffExp (r, ω) ∂nnvolume
      rw [hsplit_RHS, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hstep_j : ∀ j ∈ Finset.range L,
          |Z ω * I j ω * Real.exp (-A (t j) ω) *
              (∫ r in Ioc (t j) (t (j + 1)), F r ω ∂nnvolume) -
            ∫ r in Ioc (t j) (t (j + 1)), Z ω * Real.exp (-A r ω) * F r ω ∂nnvolume| ≤
          C_Z * (1 - IK b ω) * (∫ r in Ioc (t j) (t (j + 1)), |F r ω| ∂nnvolume) +
          C_Z * ∫ r in Ioc (t j) (t (j + 1)), diffExp (r, ω) ∂nnvolume := by
        intro j hj
        have hsub : Ioc (t j) (t (j + 1)) ⊆ Ioc a b :=
          Ioc_subset_Ioc (le_dyadicPt a b m j) (dyadicPt_le hab m (j + 1))
        rw [← integral_const_mul, ← integral_sub ((hωF'.mono_set hsub).const_mul _)
          (hωZF'.mono_set hsub)]
        refine abs_integral_le_integral_abs.trans ?_
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add ((hωFabs.mono_set hsub).const_mul _)
            ((hωdiff'.mono_set hsub).const_mul _)]
        refine setIntegral_mono_on (((hωF'.mono_set hsub).const_mul _).sub
          (hωZF'.mono_set hsub)).abs
          (((hωFabs.mono_set hsub).const_mul _).add ((hωdiff'.mono_set hsub).const_mul _))
          measurableSet_Ioc fun r hr ↦ ?_
        have halg : Z ω * I j ω * Real.exp (-A (t j) ω) * F r ω -
            Z ω * Real.exp (-A r ω) * F r ω =
            Z ω * ((I j ω - 1) * Real.exp (-A (t j) ω) +
              (Real.exp (-A (t j) ω) - Real.exp (-A r ω))) * F r ω := by ring
        have hdiff_eq : diffExp (r, ω) =
            |Real.exp (-A (t j) ω) - Real.exp (-A r ω)| * |F r ω| := by
          dsimp only [diffExp, t]
          congr 1
          rw [Finset.sum_eq_single j]
          · simp only [t] at hr; simp only [hr, ite_true]
          · intro k _ hkj
            have hnot : r ∉ Ioc (dyadicPt a b m k) (dyadicPt a b m (k + 1)) := fun hrk ↦ by
              rcases lt_or_gt_of_ne hkj with hlt | hgt
              · exact not_lt.mpr
                  (hrk.2.trans (dyadicPt_mono a b m (Nat.succ_le_of_lt hlt))) hr.1
              · exact not_lt.mpr
                  (hr.2.trans (dyadicPt_mono a b m (Nat.succ_le_of_lt hgt))) hrk.1
            simp only [hnot, ite_false]
          · intro hnot; exact absurd hj hnot
        rw [halg, hdiff_eq, abs_mul, abs_mul]
        have hI_diff : |(I j ω - 1) * Real.exp (-A (t j) ω)| ≤ 1 - IK b ω := by
          rw [abs_mul, abs_of_nonpos (by linarith [hIK_le1 (t j) ω]),
            abs_of_pos (hexp_pos (t j) ω)]
          have hle_b : -(I j ω - 1) ≤ 1 - IK b ω := by
            linarith [hIK_anti (t j) b (dyadicPt_le hab m j) ω]
          calc -(I j ω - 1) * Real.exp (-A (t j) ω)
              ≤ (1 - IK b ω) * 1 := mul_le_mul hle_b (hexp_le1 (t j) ω) (hexp_pos _ ω).le
                (by linarith [hIK_le1 b ω])
            _ = 1 - IK b ω := mul_one _
        have hmid : |(I j ω - 1) * Real.exp (-A (t j) ω) +
            (Real.exp (-A (t j) ω) - Real.exp (-A r ω))| ≤
            (1 - IK b ω) + |Real.exp (-A (t j) ω) - Real.exp (-A r ω)| :=
          (abs_add_le _ _).trans (add_le_add hI_diff le_rfl)
        have htot := mul_le_mul_of_nonneg_right
          (mul_le_mul (hCZ ω) hmid (abs_nonneg _) hCZ_nn) (abs_nonneg (F r ω))
        calc |Z ω| * |(I j ω - 1) * Real.exp (-A (t j) ω) +
              (Real.exp (-A (t j) ω) - Real.exp (-A r ω))| * |F r ω|
            ≤ C_Z * (1 - IK b ω + |Real.exp (-A (t j) ω) - Real.exp (-A r ω)|) * |F r ω| := htot
          _ = C_Z * (1 - IK b ω) * |F r ω| +
              C_Z * (|Real.exp (-A (t j) ω) - Real.exp (-A r ω)| * |F r ω|) := by ring
      have hsum := Finset.sum_le_sum hstep_j
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hsplit_F,
        ← hsplit_diff] at hsum
      calc ∑ j ∈ Finset.range L, |Z ω * I j ω * Real.exp (-A (t j) ω) *
              (∫ r in Ioc (t j) (t (j + 1)), F r ω ∂nnvolume) -
            ∫ r in Ioc (t j) (t (j + 1)), Z ω * Real.exp (-A r ω) * F r ω ∂nnvolume|
          ≤ C_Z * (1 - IK b ω) * (∫ r in Ioc a b, |F r ω| ∂nnvolume) +
            C_Z * ∫ r in Ioc a b, diffExp (r, ω) ∂nnvolume := hsum
        _ = C_Z * ((1 - IK b ω) * ∫ r in Ioc a b, |F r ω| ∂nnvolume) +
            C_Z * ∫ r in Ioc a b, diffExp (r, ω) ∂nnvolume := by ring
  have hpiece4 : |∫ ω, Z ω * ∑ j ∈ Finset.range L, Rem j ω ∂P| ≤
      C_Z * (M2 * K * Real.sqrt ((b : ℝ) - (a : ℝ)) * Real.sqrt δ *
          Real.sqrt (∫ ω, (Q b ω - Q a ω) ∂P) +
        (1 / 2 : ℝ) * (M2 * K) ^ 2 * ((b : ℝ) - (a : ℝ)) * δ +
        (2 / 3 : ℝ) * Real.sqrt (∫ ω, (maxN ω) ^ 2 ∂P) *
          Real.sqrt (3 * K ^ 4 + 24 * K ^ 2 * ∫ ω, (Q b ω - Q a ω) ∂P) +
        (2 / 3 : ℝ) * (M2 * K) ^ 3 * ((b : ℝ) - (a : ℝ)) * δ ^ 2 +
        Real.sqrt (∫ ω, (maxN ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (maxD ω) ^ 2 ∂P) +
        (1 / 2 : ℝ) * ∫ ω, (maxD ω) ^ 2 ∂P +
        ∫ ω, (maxA ω) ^ 2 ∂P) :=
    abs_integral_mul_sum_rem_le hX hf hf_nn hM2_nn hM2 hab_lt hK m hCZ_nn hCZ
      hY_path hΔ_path hmaxN_L2 hmaxD_L2 hmaxA_L2 hmaxN_ge hmaxD_ge hmaxA_ge
      hIK_meas hIK_val hIK_anti hIK_Y hIK_N
      (fun j ω ↦ rfl) hRem_int
  have hdecomp_LR : LHS - RHS =
      (LHS - ∫ ω, Z ω * (IK b ω * Real.exp (-A b ω) - IK a ω * Real.exp (-A a ω)) ∂P) -
      (∫ ω, Z ω * ∑ j ∈ Finset.range L,
        (I j ω - I (j + 1) ω) * Real.exp (-A (t (j + 1)) ω) ∂P) +
      (RHS_m - RHS) +
      (∫ ω, Z ω * ∑ j ∈ Finset.range L, Rem j ω ∂P) := by linarith [htele_eq]
  rw [hdecomp_LR]
  have htri : ∀ x₁ x₂ x₃ x₄ : ℝ, |x₁ - x₂ + x₃ + x₄| ≤ |x₁| + |x₂| + |x₃| + |x₄| := by
    intro x₁ x₂ x₃ x₄
    have h1 := abs_add_le (x₁ - x₂ + x₃) x₄
    have h2 := abs_add_le (x₁ - x₂) x₃
    have h3 := abs_sub x₁ x₂
    linarith
  have htot := (htri _ _ _ _).trans (add_le_add (add_le_add (add_le_add hpiece1 hpiece2) hpiece3)
    hpiece4)
  calc |(LHS - ∫ ω, Z ω * (IK b ω * Real.exp (-A b ω) - IK a ω * Real.exp (-A a ω)) ∂P) -
        (∫ ω, Z ω * ∑ j ∈ Finset.range L,
          (I j ω - I (j + 1) ω) * Real.exp (-A (t (j + 1)) ω) ∂P) +
        (RHS_m - RHS) + (∫ ω, Z ω * ∑ j ∈ Finset.range L, Rem j ω ∂P)|
      ≤ 2 * C_Z * ∫ ω, (1 - IK b ω) ∂P + C_Z * ∫ ω, (1 - IK b ω) ∂P +
        (C_Z * ∫ ω, (1 - IK b ω) * (∫ r in Ioc a b, |F r ω| ∂nnvolume) ∂P +
          C_Z * ∫ ω, (∫ r in Ioc a b, diffExp (r, ω) ∂nnvolume) ∂P) +
        C_Z * (M2 * K * Real.sqrt ((b : ℝ) - (a : ℝ)) * Real.sqrt δ *
            Real.sqrt (∫ ω, (Q b ω - Q a ω) ∂P) +
          (1 / 2 : ℝ) * (M2 * K) ^ 2 * ((b : ℝ) - (a : ℝ)) * δ +
          (2 / 3 : ℝ) * Real.sqrt (∫ ω, (maxN ω) ^ 2 ∂P) *
            Real.sqrt (3 * K ^ 4 + 24 * K ^ 2 * ∫ ω, (Q b ω - Q a ω) ∂P) +
          (2 / 3 : ℝ) * (M2 * K) ^ 3 * ((b : ℝ) - (a : ℝ)) * δ ^ 2 +
          Real.sqrt (∫ ω, (maxN ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (maxD ω) ^ 2 ∂P) +
          (1 / 2 : ℝ) * ∫ ω, (maxD ω) ^ 2 ∂P +
          ∫ ω, (maxA ω) ^ 2 ∂P) := htot
    _ = _ := by ring

private lemma tendsto_stepExpErr_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a b : ℝ≥0} (hab : a ≤ b)
    {A F : ℝ≥0 → Ω → ℝ}
    (hA_nn : ∀ r ω, 0 ≤ A r ω)
    (hA_meas : ∀ r, Measurable (A r))
    (hA_prod : AEStronglyMeasurable (Function.uncurry A)
      ((nnvolume.restrict (Ioc a b)).prod P))
    (hA_path : ∀ᵐ ω ∂P, Continuous (fun r : ℝ≥0 ↦ A r ω))
    (hF_prod : Integrable (Function.uncurry F) ((nnvolume.restrict (Ioc a b)).prod P)) :
    let diffExp : ℕ → ℝ≥0 × Ω → ℝ := fun m p ↦
      (∑ j ∈ Finset.range (2 ^ m),
        if p.1 ∈ Ioc (dyadicPt a b m j) (dyadicPt a b m (j + 1)) then
          |Real.exp (-A (dyadicPt a b m j) p.2) - Real.exp (-A p.1 p.2)|
        else 0) * |F p.1 p.2|
    (∀ m, Integrable (diffExp m) ((nnvolume.restrict (Ioc a b)).prod P)) ∧
    Tendsto (fun m ↦ ∫ ω, (∫ r in Ioc a b, diffExp m (r, ω) ∂nnvolume) ∂P) atTop (𝓝 0) := by
  intro diffExp
  have hexp_pos : ∀ r ω, 0 < Real.exp (-A r ω) := fun r ω ↦ Real.exp_pos _
  have hexp_le1 : ∀ r ω, Real.exp (-A r ω) ≤ 1 := fun r ω ↦
    Real.exp_le_one_iff.mpr (by linarith [hA_nn r ω])
  have hdiff_meas : ∀ m, AEStronglyMeasurable (diffExp m)
      ((nnvolume.restrict (Ioc a b)).prod P) := fun m ↦ by
    have hsum_meas : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ ∑ j ∈ Finset.range (2 ^ m),
        if p.1 ∈ Ioc (dyadicPt a b m j) (dyadicPt a b m (j + 1)) then
          |Real.exp (-A (dyadicPt a b m j) p.2) - Real.exp (-A p.1 p.2)|
        else 0) ((nnvolume.restrict (Ioc a b)).prod P) := by
      refine Finset.aestronglyMeasurable_fun_sum (Finset.range (2 ^ m)) fun j _ ↦ ?_
      have hs : MeasurableSet
          ((Ioc (dyadicPt a b m j) (dyadicPt a b m (j + 1))) ×ˢ (Set.univ : Set Ω)) :=
        measurableSet_Ioc.prod MeasurableSet.univ
      have hAj : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ A (dyadicPt a b m j) p.2)
          ((nnvolume.restrict (Ioc a b)).prod P) :=
        ((hA_meas _).comp measurable_snd).aestronglyMeasurable
      have hexp1 := Real.continuous_exp.comp_aestronglyMeasurable hAj.neg
      have hexp2 := Real.continuous_exp.comp_aestronglyMeasurable hA_prod.neg
      exact ((continuous_abs.comp_aestronglyMeasurable (hexp1.sub hexp2)).indicator hs).congr
        (ae_of_all _ fun ⟨r, ω⟩ ↦ by simp [Set.indicator])
    exact hsum_meas.mul (continuous_abs.comp_aestronglyMeasurable hF_prod.aestronglyMeasurable)
  have hdiff_bd : ∀ m, ∀ᵐ p : ℝ≥0 × Ω ∂((nnvolume.restrict (Ioc a b)).prod P),
      ‖diffExp m p‖ ≤ |F p.1 p.2| := fun m ↦ by
    refine ae_of_all _ fun ⟨r, ω⟩ ↦ ?_
    have hsum_le1 : (∑ j ∈ Finset.range (2 ^ m),
        if r ∈ Ioc (dyadicPt a b m j) (dyadicPt a b m (j + 1)) then
          |Real.exp (-A (dyadicPt a b m j) ω) - Real.exp (-A r ω)|
        else 0) ≤ 1 := by
      by_cases hex : ∃ j ∈ Finset.range (2 ^ m),
          r ∈ Ioc (dyadicPt a b m j) (dyadicPt a b m (j + 1))
      · obtain ⟨j, hj, hrj⟩ := hex
        rw [Finset.sum_eq_single j]
        · simp only [hrj, ite_true]
          rw [abs_le]; constructor <;> linarith [hexp_pos (dyadicPt a b m j) ω,
            hexp_le1 (dyadicPt a b m j) ω, hexp_pos r ω, hexp_le1 r ω]
        · intro k _ hkj
          have hnot : r ∉ Ioc (dyadicPt a b m k) (dyadicPt a b m (k + 1)) := fun hrk ↦ by
            rcases lt_or_gt_of_ne hkj with hlt | hgt
            · exact not_lt.mpr (hrk.2.trans (dyadicPt_mono a b m (Nat.succ_le_of_lt hlt))) hrj.1
            · exact not_lt.mpr (hrj.2.trans (dyadicPt_mono a b m (Nat.succ_le_of_lt hgt))) hrk.1
          simp only [hnot, ite_false]
        · intro hnot; exact absurd hj hnot
      · push Not at hex
        rw [Finset.sum_eq_zero fun j hj ↦ by simp only [hex j hj, ite_false]]
        exact zero_le_one
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (2 ^ m),
        if r ∈ Ioc (dyadicPt a b m j) (dyadicPt a b m (j + 1)) then
          |Real.exp (-A (dyadicPt a b m j) ω) - Real.exp (-A r ω)|
        else 0 := Finset.sum_nonneg fun j _ ↦ by
      split_ifs
      · exact abs_nonneg _
      · exact le_rfl
    dsimp only [diffExp]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hsum_nn (abs_nonneg _))]
    exact (mul_le_mul_of_nonneg_right hsum_le1 (abs_nonneg _)).trans (by rw [one_mul])
  have hdiff_int : ∀ m, Integrable (diffExp m) ((nnvolume.restrict (Ioc a b)).prod P) := fun m ↦
    Integrable.mono' hF_prod.norm (hdiff_meas m) (hdiff_bd m)
  refine ⟨hdiff_int, ?_⟩
  have hdiff_lim : ∀ᵐ p : ℝ≥0 × Ω ∂((nnvolume.restrict (Ioc a b)).prod P),
      Tendsto (fun m ↦ diffExp m p) atTop (𝓝 0) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
      Measure.quasiMeasurePreserving_snd.ae hA_path] with ⟨r, ω⟩ hr hωA
    have hcont : Continuous (fun s : ℝ≥0 ↦ Real.exp (-A s ω)) :=
      Real.continuous_exp.comp hωA.neg
    have hlim0 : Tendsto (fun m ↦ ∑ j ∈ Finset.range (2 ^ m),
        if r ∈ Ioc (dyadicPt a b m j) (dyadicPt a b m (j + 1)) then
          |Real.exp (-A (dyadicPt a b m j) ω) - Real.exp (-A r ω)|
        else 0) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := r)) ε hε
      obtain ⟨M, hM⟩ := exists_nat_gt (((b : ℝ) - (a : ℝ)) / δ)
      refine ⟨M, fun m hm ↦ ?_⟩
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (2 ^ m),
          if r ∈ Ioc (dyadicPt a b m j) (dyadicPt a b m (j + 1)) then
            |Real.exp (-A (dyadicPt a b m j) ω) - Real.exp (-A r ω)|
          else 0 := Finset.sum_nonneg fun j _ ↦ by
        split_ifs
        · exact abs_nonneg _
        · exact le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hsum_nn]
      by_cases hex : ∃ j ∈ Finset.range (2 ^ m),
          r ∈ Ioc (dyadicPt a b m j) (dyadicPt a b m (j + 1))
      · obtain ⟨j, hj, hrj⟩ := hex
        rw [Finset.sum_eq_single j]
        · simp only [hrj, ite_true]
          have hdist : dist (dyadicPt a b m j) r < δ := by
            rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hrj.1.le))]
            have hle : (r : ℝ) - (dyadicPt a b m j : ℝ) ≤
                (dyadicPt a b m (j + 1) : ℝ) - (dyadicPt a b m j : ℝ) :=
              sub_le_sub_right (NNReal.coe_le_coe.mpr hrj.2) _
            rw [dyadicPt_coe_sub hab (Finset.mem_range.mp hj)] at hle
            have hpos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast (Nat.two_pow_pos m)
            have hlt : ((b : ℝ) - (a : ℝ)) / ((2 ^ m : ℕ) : ℝ) < δ := by
              rw [div_lt_iff₀ hpos]
              have hM_lt : (M : ℝ) < ((2 ^ m : ℕ) : ℝ) := by
                exact_mod_cast hm.trans_lt Nat.lt_two_pow_self
              have h1 : (b : ℝ) - (a : ℝ) < δ * (M : ℝ) := by
                have := (div_lt_iff₀ hδ_pos).mp hM
                rwa [mul_comm] at this
              exact h1.trans (mul_lt_mul_of_pos_left hM_lt hδ_pos)
            have hneg : -((dyadicPt a b m j : ℝ) - (r : ℝ)) =
                (r : ℝ) - (dyadicPt a b m j : ℝ) := by ring
            rw [hneg]
            exact hle.trans_lt hlt
          simpa [Real.dist_eq] using hδ hdist
        · intro k _ hkj
          have hnot : r ∉ Ioc (dyadicPt a b m k) (dyadicPt a b m (k + 1)) := fun hrk ↦ by
            rcases lt_or_gt_of_ne hkj with hlt | hgt
            · exact not_lt.mpr (hrk.2.trans (dyadicPt_mono a b m (Nat.succ_le_of_lt hlt))) hrj.1
            · exact not_lt.mpr (hrj.2.trans (dyadicPt_mono a b m (Nat.succ_le_of_lt hgt))) hrk.1
          simp only [hnot, ite_false]
        · intro hnot; exact absurd hj hnot
      · push Not at hex
        rw [Finset.sum_eq_zero fun j hj ↦ by simp only [hex j hj, ite_false]]
        exact hε
    simpa [diffExp] using hlim0.mul_const |F r ω|
  have hprod_tendsto : Tendsto
      (fun m ↦ ∫ p, diffExp m p ∂((nnvolume.restrict (Ioc a b)).prod P))
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _, (0 : ℝ) ∂((nnvolume.restrict (Ioc a b)).prod P) :=
      (integral_zero _ _).symm
    rw [h0]
    exact tendsto_integral_of_dominated_convergence (fun p ↦ |F p.1 p.2|) hdiff_meas
      hF_prod.norm hdiff_bd hdiff_lim
  refine hprod_tendsto.congr fun m ↦ ?_
  exact integral_prod_symm _ (hdiff_int m)

private lemma cutoff_ito_bound
    {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X) (hg : IsEnvironmentCovariance g)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsBoundedC2 f) (hf_nn : ∀ x, 0 ≤ f x)
    {M0 M2 : ℝ} (hM0 : ∀ x, |f x| ≤ M0) (hM2_nn : 0 ≤ M2) (hM2 : ∀ x, |Δ f x| ≤ M2)
    {a b : ℝ≥0} (hab_lt : a < b) {Z : Ω → ℝ} (hZ_meas : StronglyMeasurable[ℱ a] Z)
    {C_Z : ℝ} (hCZ_nn : 0 ≤ C_Z) (hCZ : ∀ ω, |Z ω| ≤ C_Z)
    (hY_ad : ∀ r ∈ Icc a b, StronglyMeasurable[ℱ r] (fun ω ↦ (X r ω).real Set.univ))
    (hN_ad : ∀ r ∈ Icc a b, StronglyMeasurable[ℱ r]
      (fun ω ↦ superprocessTestMartingale X f r ω - superprocessTestMartingale X f a ω))
    (hSY_fin : ∀ᵐ ω ∂P, dyadicSup a b (fun r ω ↦ (X r ω).real Set.univ) b ω ≠ ⊤)
    (hSN_fin : ∀ᵐ ω ∂P, dyadicSup a b
      (fun r ω ↦ superprocessTestMartingale X f r ω - superprocessTestMartingale X f a ω) b ω ≠ ⊤)
    (hSY_sq_int : Integrable (fun ω ↦
      ((dyadicSup a b (fun r ω ↦ (X r ω).real Set.univ) b ω).toReal) ^ 2) P)
    (hSN_sq_int : Integrable (fun ω ↦
      ((dyadicSup a b (fun r ω ↦
        superprocessTestMartingale X f r ω - superprocessTestMartingale X f a ω) b ω).toReal) ^ 2)
      P)
    (hA_path : ∀ᵐ ω ∂P, Continuous (fun r : ℝ≥0 ↦ measurePairing f (X r ω)))
    (hY_path : ∀ᵐ ω ∂P, Continuous (fun r : ℝ≥0 ↦ (X r ω).real Set.univ))
    (hΔ_path : ∀ᵐ ω ∂P, Continuous (fun r : ℝ≥0 ↦ measurePairing (Δ f) (X r ω)))
    (hN_path : ∀ᵐ ω ∂P, Continuous (fun r : ℝ≥0 ↦
      superprocessTestMartingale X f r ω - superprocessTestMartingale X f a ω))
    (hA_prod : AEStronglyMeasurable (Function.uncurry fun r ω ↦ measurePairing f (X r ω))
      ((nnvolume.restrict (Ioc a b)).prod P))
    (hdrift_prod : Integrable (Function.uncurry fun r ω ↦ measurePairing (Δ f) (X r ω))
      ((nnvolume.restrict (Ioc a b)).prod P))
    (hq_prod : Integrable (Function.uncurry fun r ω ↦
      measurePairing (fun x ↦ (f x) ^ 2) (X r ω) +
        ∫ x, (∫ y, g (x, y) * f x * f y ∂(X r ω)) ∂(X r ω))
      ((nnvolume.restrict (Ioc a b)).prod P))
    (hZF_prod : Integrable (fun p : ℝ≥0 × Ω ↦
      Z p.2 * Real.exp (-measurePairing f (X p.1 p.2)) *
        (-measurePairing (Δ f) (X p.1 p.2) +
          (1 / 2 : ℝ) * (measurePairing (fun x ↦ (f x) ^ 2) (X p.1 p.2) +
            ∫ x, (∫ y, g (x, y) * f x * f y ∂(X p.1 p.2)) ∂(X p.1 p.2))))
      ((nnvolume.restrict (Ioc a b)).prod P))
    {K : ℝ} (hK : 0 < K) :
    let A : ℝ≥0 → Ω → ℝ := fun r ω ↦ measurePairing f (X r ω)
    let F : ℝ≥0 → Ω → ℝ := fun r ω ↦
      -measurePairing (Δ f) (X r ω) +
        (1 / 2 : ℝ) * (measurePairing (fun x ↦ (f x) ^ 2) (X r ω) +
          ∫ x, (∫ y, g (x, y) * f x * f y ∂(X r ω)) ∂(X r ω))
    let IKb : Ω → ℝ := fun ω ↦
      if dyadicSup a b (fun r ω ↦ (X r ω).real Set.univ) b ω ≤ ENNReal.ofReal K ∧
        dyadicSup a b (fun r ω ↦
          superprocessTestMartingale X f r ω - superprocessTestMartingale X f a ω) b ω ≤
          ENNReal.ofReal K
      then 1 else 0
    |(∫ ω, Z ω * Real.exp (-A b ω) ∂P - ∫ ω, Z ω * Real.exp (-A a ω) ∂P) -
      ∫ r in Ioc a b, (∫ ω, Z ω * Real.exp (-A r ω) * F r ω ∂P) ∂nnvolume| ≤
      3 * C_Z * ∫ ω, (1 - IKb ω) ∂P +
      C_Z * ∫ ω, (1 - IKb ω) * (∫ r in Ioc a b, |F r ω| ∂nnvolume) ∂P := by
  intro A F IKb
  have : IsProbabilityMeasure P := hX.1
  have hab : a ≤ b := hab_lt.le
  have hba_pos : (0 : ℝ) < (b : ℝ) - (a : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hab_lt)
  have hmp := hX.2.2.2.2.2.2 f hf
  have hA_ad := (hX.2.2.2.2.1 f hf.measurable ⟨M0, hM0⟩).1
  have hA_meas : ∀ r, Measurable (A r) := fun r ↦ (hA_ad r).mono (ℱ.le r) le_rfl
  let Y : ℝ≥0 → Ω → ℝ := fun r ω ↦ (X r ω).real Set.univ
  let N : ℝ≥0 → Ω → ℝ := fun r ω ↦
    superprocessTestMartingale X f r ω - superprocessTestMartingale X f a ω
  let drift : ℝ≥0 → Ω → ℝ := fun r ω ↦ measurePairing (Δ f) (X r ω)
  let Q : ℝ≥0 → Ω → ℝ := fun r ω ↦ superprocessQuadVar g X f r ω
  let SY : Ω → ℝ := fun ω ↦ (dyadicSup a b Y b ω).toReal
  let SN : Ω → ℝ := fun ω ↦ (dyadicSup a b N b ω).toReal
  have hA_nn : ∀ r ω, 0 ≤ A r ω := fun r ω ↦ measurePairing_nonneg hf_nn
  have hexp_pos : ∀ r ω, 0 < Real.exp (-A r ω) := fun r ω ↦ Real.exp_pos _
  have hexp_le1 : ∀ r ω, Real.exp (-A r ω) ≤ 1 := fun r ω ↦
    Real.exp_le_one_iff.mpr (by linarith [hA_nn r ω])
  have hF_prod : Integrable (Function.uncurry F) ((nnvolume.restrict (Ioc a b)).prod P) :=
    hdrift_prod.neg.add (hq_prod.const_mul (1 / 2 : ℝ))
  let IK : ℝ≥0 → Ω → ℝ := fun r ω ↦
    if dyadicSup a b Y r ω ≤ ENNReal.ofReal K ∧ dyadicSup a b N r ω ≤ ENNReal.ofReal K
    then 1 else 0
  have hIK_meas : ∀ r, StronglyMeasurable[ℱ r] (IK r) := fun r ↦
    StronglyMeasurable.ite
      (((measurable_dyadicSup hY_ad hab r) measurableSet_Iic).inter
        ((measurable_dyadicSup hN_ad hab r) measurableSet_Iic))
      stronglyMeasurable_const stronglyMeasurable_const
  have hIK_val : ∀ r ω, IK r ω = 0 ∨ IK r ω = 1 := fun r ω ↦ by
    dsimp only [IK]; split_ifs <;> simp
  have hIK_anti : ∀ s t, s ≤ t → ∀ ω, IK t ω ≤ IK s ω := fun s t hst ω ↦ by
    dsimp only [IK]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exfalso; exact h2 ⟨(dyadicSup_mono hst ω).trans h1.1, (dyadicSup_mono hst ω).trans h1.2⟩
    · exact zero_le_one
    · exact le_rfl
  let maxN : ℕ → Ω → ℝ := fun m ω ↦
    (Finset.range (2 ^ m)).sup' (Finset.nonempty_range_iff.mpr (by positivity))
      (fun j ↦ |N (dyadicPt a b m (j + 1)) ω - N (dyadicPt a b m j) ω|)
  let maxD : ℕ → Ω → ℝ := fun m ω ↦
    (Finset.range (2 ^ m)).sup' (Finset.nonempty_range_iff.mpr (by positivity))
      (fun j ↦ |∫ r in Ioc (dyadicPt a b m j) (dyadicPt a b m (j + 1)), drift r ω ∂nnvolume|)
  let maxA : ℕ → Ω → ℝ := fun m ω ↦
    (Finset.range (2 ^ m)).sup' (Finset.nonempty_range_iff.mpr (by positivity))
      (fun j ↦ |A (dyadicPt a b m (j + 1)) ω - A (dyadicPt a b m j) ω|)
  let diffExp : ℕ → ℝ≥0 × Ω → ℝ := fun m p ↦
    (∑ j ∈ Finset.range (2 ^ m),
      if p.1 ∈ Ioc (dyadicPt a b m j) (dyadicPt a b m (j + 1)) then
        |Real.exp (-A (dyadicPt a b m j) p.2) - Real.exp (-A p.1 p.2)|
      else 0) * |F p.1 p.2|
  let stepExpErr : ℕ → Ω → ℝ := fun m ω ↦ ∫ r in Ioc a b, diffExp m (r, ω) ∂nnvolume
  have hM_meas : ∀ r, StronglyMeasurable (superprocessTestMartingale X f r) := fun r ↦
    (hmp.1.stronglyAdapted r).mono (ℱ.le r)
  have hmaxN_meas : ∀ m, AEStronglyMeasurable (maxN m) P := fun m ↦
    aestronglyMeasurable_finset_sup' _ fun j _ ↦ by
      have h1 : AEStronglyMeasurable (N (dyadicPt a b m (j + 1))) P :=
        ((hM_meas _).sub (hM_meas a)).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (N (dyadicPt a b m j)) P :=
        ((hM_meas _).sub (hM_meas a)).aestronglyMeasurable
      exact continuous_abs.comp_aestronglyMeasurable (h1.sub h2)
  have hmaxA_meas : ∀ m, AEStronglyMeasurable (maxA m) P := fun m ↦
    aestronglyMeasurable_finset_sup' _ fun j _ ↦
      continuous_abs.comp_aestronglyMeasurable
        ((hA_meas _).aestronglyMeasurable.sub (hA_meas _).aestronglyMeasurable)
  have hmaxD_meas : ∀ m, AEStronglyMeasurable (maxD m) P := fun m ↦
    aestronglyMeasurable_finset_sup' _ fun j _ ↦ by
      have h1 : Integrable (Function.uncurry drift)
          ((nnvolume.restrict (Ioc (dyadicPt a b m j) (dyadicPt a b m (j + 1)))).prod P) := by
        have hsub : Ioc (dyadicPt a b m j) (dyadicPt a b m (j + 1)) ⊆ Ioc a b :=
          Ioc_subset_Ioc (le_dyadicPt a b m j) (dyadicPt_le hab m (j + 1))
        exact hdrift_prod.mono_measure (Measure.prod_mono
          (Measure.restrict_mono hsub le_rfl) le_rfl)
      exact continuous_abs.comp_aestronglyMeasurable h1.integral_prod_right.aestronglyMeasurable
  have hmaxN_le : ∀ m, ∀ᵐ ω ∂P, maxN m ω ≤ 2 * SN ω := fun m ↦ by
    filter_upwards [hSN_fin] with ω hω
    refine Finset.sup'_le _ _ fun j _ ↦ ?_
    have h1 : |N (dyadicPt a b m (j + 1)) ω| ≤ SN ω :=
      (ENNReal.ofReal_le_iff_le_toReal hω).mp
        (ofReal_abs_le_dyadicSup (M := N) (dyadicPt_le hab m (j + 1)) ω)
    have h2 : |N (dyadicPt a b m j) ω| ≤ SN ω :=
      (ENNReal.ofReal_le_iff_le_toReal hω).mp
        (ofReal_abs_le_dyadicSup (M := N) (dyadicPt_le hab m j) ω)
    calc |N (dyadicPt a b m (j + 1)) ω - N (dyadicPt a b m j) ω|
        ≤ |N (dyadicPt a b m (j + 1)) ω| + |N (dyadicPt a b m j) ω| := abs_sub _ _
      _ ≤ SN ω + SN ω := add_le_add h1 h2
      _ = 2 * SN ω := by ring
  have hmaxD_le : ∀ m, ∀ᵐ ω ∂P, maxD m ω ≤
      M2 * (((b : ℝ) - (a : ℝ)) / ((2 ^ m : ℕ) : ℝ)) * SY ω := fun m ↦ by
    filter_upwards [hY_path, hΔ_path, hSY_fin] with ω hωY hωΔ hωfin
    refine Finset.sup'_le _ _ fun j hj ↦ ?_
    have hj_lt : j < 2 ^ m := Finset.mem_range.mp hj
    have hbound : ∀ r ∈ Ioc (dyadicPt a b m j) (dyadicPt a b m (j + 1)),
        ‖drift r ω‖ ≤ M2 * SY ω := fun r hr ↦ by
      have : IsFiniteMeasure (X r ω) := hX.2.2.1 r ω
      have hY_le : Y r ω ≤ SY ω := by
        have hr_mem : r ∈ Icc a b := ⟨(le_dyadicPt a b m j).trans hr.1.le,
          hr.2.trans (dyadicPt_le hab m (j + 1))⟩
        exact (le_abs_self _).trans (abs_le_of_dyadicSup_le (M := Y) hab_lt hωY ⟨hab, le_rfl⟩
          ENNReal.toReal_nonneg (by rw [ENNReal.ofReal_toReal hωfin]) hr_mem)
      rw [Real.norm_eq_abs]
      exact (measurePairing_abs_le hM2).trans (mul_le_mul_of_nonneg_left hY_le hM2_nn)
    have h1 := norm_setIntegral_le_of_norm_le_const
      (by rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top) hbound
    rw [Real.norm_eq_abs, Measure.real_def, TauCeti.nnvolume_Ioc, ENNReal.coe_toReal,
      NNReal.coe_sub (dyadicPt_mono a b m (Nat.le_succ j)), dyadicPt_coe_sub hab hj_lt] at h1
    linarith
  have hmaxA_le : ∀ m, ∀ᵐ ω ∂P, maxA m ω ≤ 2 * SN ω + M2 * ((b : ℝ) - (a : ℝ)) * SY ω := fun m ↦ by
    filter_upwards [hmaxN_le m, hmaxD_le m, hΔ_path] with ω hNω hDω hωΔ
    refine Finset.sup'_le _ _ fun j hj ↦ ?_
    have hhint : IntegrableOn (fun r ↦ drift r ω) (Ioc (0 : ℝ≥0) b) nnvolume :=
      (hωΔ.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hsplit : ∫ r in Ioc (0 : ℝ≥0) (dyadicPt a b m (j + 1)), drift r ω ∂nnvolume -
        ∫ r in Ioc (0 : ℝ≥0) (dyadicPt a b m j), drift r ω ∂nnvolume =
        ∫ r in Ioc (dyadicPt a b m j) (dyadicPt a b m (j + 1)), drift r ω ∂nnvolume := by
      have hle := dyadicPt_mono a b m (Nat.le_succ j)
      have hunion : Ioc (0 : ℝ≥0) (dyadicPt a b m j) ∪
          Ioc (dyadicPt a b m j) (dyadicPt a b m (j + 1)) =
          Ioc (0 : ℝ≥0) (dyadicPt a b m (j + 1)) := Ioc_union_Ioc_eq_Ioc bot_le hle
      have h1 := setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hhint.mono_set (Ioc_subset_Ioc_right (dyadicPt_le hab m j)))
        (hhint.mono_set (Ioc_subset_Ioc bot_le (dyadicPt_le hab m (j + 1))))
      rw [hunion] at h1; linarith
    have hdA : A (dyadicPt a b m (j + 1)) ω - A (dyadicPt a b m j) ω =
        (N (dyadicPt a b m (j + 1)) ω - N (dyadicPt a b m j) ω) +
          ∫ r in Ioc (dyadicPt a b m j) (dyadicPt a b m (j + 1)), drift r ω ∂nnvolume := by
      simp only [N, A, superprocessTestMartingale_def]; linarith
    have h1 : |N (dyadicPt a b m (j + 1)) ω - N (dyadicPt a b m j) ω| ≤ maxN m ω :=
      Finset.le_sup' (f := fun j ↦ |N (dyadicPt a b m (j + 1)) ω - N (dyadicPt a b m j) ω|) hj
    have h2 : |∫ r in Ioc (dyadicPt a b m j) (dyadicPt a b m (j + 1)), drift r ω ∂nnvolume| ≤
        maxD m ω :=
      Finset.le_sup' (f := fun j ↦
        |∫ r in Ioc (dyadicPt a b m j) (dyadicPt a b m (j + 1)), drift r ω ∂nnvolume|) hj
    have hdiv_le : ((b : ℝ) - (a : ℝ)) / ((2 ^ m : ℕ) : ℝ) ≤ (b : ℝ) - (a : ℝ) :=
      div_le_self hba_pos.le (by exact_mod_cast Nat.one_le_two_pow)
    have hD_le2 : maxD m ω ≤ M2 * ((b : ℝ) - (a : ℝ)) * SY ω :=
      hDω.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv_le hM2_nn)
        ENNReal.toReal_nonneg)
    rw [hdA]
    exact (abs_add_le _ _).trans (add_le_add (h1.trans hNω) (h2.trans hD_le2))
  have hmaxN_L2 : ∀ m, MemLp (maxN m) 2 P := fun m ↦ by
    refine (memLp_two_iff_integrable_sq (hmaxN_meas m)).mpr ?_
    refine Integrable.mono' (hSN_sq_int.const_mul 4) ((hmaxN_meas m).pow 2) ?_
    filter_upwards [hmaxN_le m] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hnn : 0 ≤ maxN m ω := (abs_nonneg _).trans (Finset.le_sup'
      (f := fun j ↦ |N (dyadicPt a b m (j + 1)) ω - N (dyadicPt a b m j) ω|)
      (Finset.mem_range.mpr (by positivity : 0 < 2 ^ m)))
    have := pow_le_pow_left₀ hnn hω 2; linarith
  have hmaxD_L2 : ∀ m, MemLp (maxD m) 2 P := fun m ↦ by
    refine (memLp_two_iff_integrable_sq (hmaxD_meas m)).mpr ?_
    refine Integrable.mono' (hSY_sq_int.const_mul ((M2 * ((b : ℝ) - (a : ℝ))) ^ 2))
      ((hmaxD_meas m).pow 2) ?_
    filter_upwards [hmaxD_le m] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hnn : 0 ≤ maxD m ω := (abs_nonneg _).trans (Finset.le_sup'
      (f := fun j ↦ |∫ r in Ioc (dyadicPt a b m j) (dyadicPt a b m (j + 1)), drift r ω ∂nnvolume|)
      (Finset.mem_range.mpr (by positivity : 0 < 2 ^ m)))
    have hdiv_le : ((b : ℝ) - (a : ℝ)) / ((2 ^ m : ℕ) : ℝ) ≤ (b : ℝ) - (a : ℝ) :=
      div_le_self hba_pos.le (by exact_mod_cast Nat.one_le_two_pow)
    have hle := hω.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv_le hM2_nn)
      ENNReal.toReal_nonneg)
    have := pow_le_pow_left₀ hnn hle 2; linarith
  have hmaxA_L2 : ∀ m, MemLp (maxA m) 2 P := fun m ↦ by
    refine (memLp_two_iff_integrable_sq (hmaxA_meas m)).mpr ?_
    refine Integrable.mono' ((hSN_sq_int.const_mul 8).add
      (hSY_sq_int.const_mul (2 * (M2 * ((b : ℝ) - (a : ℝ))) ^ 2))) ((hmaxA_meas m).pow 2) ?_
    filter_upwards [hmaxA_le m] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hnn : 0 ≤ maxA m ω := (abs_nonneg _).trans (Finset.le_sup'
      (f := fun j ↦ |A (dyadicPt a b m (j + 1)) ω - A (dyadicPt a b m j) ω|)
      (Finset.mem_range.mpr (by positivity : 0 < 2 ^ m)))
    have h1 := pow_le_pow_left₀ hnn hω 2
    change (maxA m ω) ^ 2 ≤ 8 * (SN ω) ^ 2 + 2 * (M2 * ((b : ℝ) - (a : ℝ))) ^ 2 * (SY ω) ^ 2
    nlinarith [sq_nonneg (2 * SN ω - M2 * ((b : ℝ) - (a : ℝ)) * SY ω)]
  have hmaxN_sq_tendsto : Tendsto (fun m ↦ ∫ ω, (maxN m ω) ^ 2 ∂P) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _, (0 : ℝ) ∂P := (integral_zero _ _).symm
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ 4 * (SN ω) ^ 2)
      (fun m ↦ (hmaxN_meas m).pow 2) (hSN_sq_int.const_mul 4) (fun m ↦ ?_) ?_
    · filter_upwards [hmaxN_le m] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hnn : 0 ≤ maxN m ω := (abs_nonneg _).trans (Finset.le_sup'
        (f := fun j ↦ |N (dyadicPt a b m (j + 1)) ω - N (dyadicPt a b m j) ω|)
        (Finset.mem_range.mpr (by positivity : 0 < 2 ^ m)))
      have := pow_le_pow_left₀ hnn hω 2; linarith
    · filter_upwards [hN_path] with ω hω
      simpa [maxN, N] using (tendsto_sup'_abs_sub_dyadicPt hab hω).pow 2
  have hmaxD_sq_tendsto : Tendsto (fun m ↦ ∫ ω, (maxD m ω) ^ 2 ∂P) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _, (0 : ℝ) ∂P := (integral_zero _ _).symm
    rw [h0]
    refine tendsto_integral_of_dominated_convergence
      (fun ω ↦ (M2 * ((b : ℝ) - (a : ℝ))) ^ 2 * (SY ω) ^ 2)
      (fun m ↦ (hmaxD_meas m).pow 2) (hSY_sq_int.const_mul _) (fun m ↦ ?_) ?_
    · filter_upwards [hmaxD_le m] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hnn : 0 ≤ maxD m ω := (abs_nonneg _).trans (Finset.le_sup'
        (f := fun j ↦ |∫ r in Ioc (dyadicPt a b m j) (dyadicPt a b m (j + 1)),
          drift r ω ∂nnvolume|)
        (Finset.mem_range.mpr (by positivity : 0 < 2 ^ m)))
      have hdiv_le : ((b : ℝ) - (a : ℝ)) / ((2 ^ m : ℕ) : ℝ) ≤ (b : ℝ) - (a : ℝ) :=
        div_le_self hba_pos.le (by exact_mod_cast Nat.one_le_two_pow)
      have hle := hω.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdiv_le hM2_nn) ENNReal.toReal_nonneg)
      have := pow_le_pow_left₀ hnn hle 2; linarith
    · filter_upwards [hY_path, hΔ_path, hSY_fin] with ω hωY hωΔ hωfin
      have hupper : ∀ m, (maxD m ω) ^ 2 ≤
          (M2 * ((b : ℝ) - (a : ℝ)) * SY ω / ((2 ^ m : ℕ) : ℝ)) ^ 2 := fun m ↦ by
        have hnn : 0 ≤ maxD m ω := (abs_nonneg _).trans (Finset.le_sup'
          (f := fun j ↦ |∫ r in Ioc (dyadicPt a b m j) (dyadicPt a b m (j + 1)),
            drift r ω ∂nnvolume|)
          (Finset.mem_range.mpr (by positivity : 0 < 2 ^ m)))
        have hle : maxD m ω ≤ M2 * (((b : ℝ) - (a : ℝ)) / ((2 ^ m : ℕ) : ℝ)) * SY ω := by
          refine Finset.sup'_le _ _ fun j hj ↦ ?_
          have hj_lt : j < 2 ^ m := Finset.mem_range.mp hj
          have hbound : ∀ r ∈ Ioc (dyadicPt a b m j) (dyadicPt a b m (j + 1)),
              ‖drift r ω‖ ≤ M2 * SY ω := fun r hr ↦ by
            have : IsFiniteMeasure (X r ω) := hX.2.2.1 r ω
            have hY_le : Y r ω ≤ SY ω := by
              have hr_mem : r ∈ Icc a b := ⟨(le_dyadicPt a b m j).trans hr.1.le,
                hr.2.trans (dyadicPt_le hab m (j + 1))⟩
              exact (le_abs_self _).trans (abs_le_of_dyadicSup_le (M := Y) hab_lt hωY ⟨hab, le_rfl⟩
                ENNReal.toReal_nonneg (by rw [ENNReal.ofReal_toReal hωfin]) hr_mem)
            rw [Real.norm_eq_abs]
            exact (measurePairing_abs_le hM2).trans (mul_le_mul_of_nonneg_left hY_le hM2_nn)
          have h1 := norm_setIntegral_le_of_norm_le_const
            (by rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top) hbound
          rw [Real.norm_eq_abs, Measure.real_def, TauCeti.nnvolume_Ioc, ENNReal.coe_toReal,
            NNReal.coe_sub (dyadicPt_mono a b m (Nat.le_succ j)), dyadicPt_coe_sub hab hj_lt]
            at h1
          linarith
        have : M2 * (((b : ℝ) - (a : ℝ)) / ((2 ^ m : ℕ) : ℝ)) * SY ω =
            M2 * ((b : ℝ) - (a : ℝ)) * SY ω / ((2 ^ m : ℕ) : ℝ) := by ring
        rw [this] at hle
        exact pow_le_pow_left₀ hnn hle 2
      have hlim0 : Tendsto (fun m : ℕ ↦ (M2 * ((b : ℝ) - (a : ℝ)) * SY ω / ((2 ^ m : ℕ) : ℝ)) ^ 2)
          atTop (𝓝 0) := by
        have h2 : Tendsto (fun m : ℕ ↦ ((2 ^ m : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp
            (tendsto_atTop_mono (fun m ↦ Nat.le_of_lt Nat.lt_two_pow_self) tendsto_id)
        simpa using (tendsto_const_nhds.div_atTop h2).pow 2
      exact squeeze_zero (fun m ↦ sq_nonneg _) hupper hlim0
  have hmaxA_sq_tendsto : Tendsto (fun m ↦ ∫ ω, (maxA m ω) ^ 2 ∂P) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _, (0 : ℝ) ∂P := (integral_zero _ _).symm
    rw [h0]
    refine tendsto_integral_of_dominated_convergence
      (fun ω ↦ 8 * (SN ω) ^ 2 + 2 * (M2 * ((b : ℝ) - (a : ℝ))) ^ 2 * (SY ω) ^ 2)
      (fun m ↦ (hmaxA_meas m).pow 2)
      ((hSN_sq_int.const_mul 8).add (hSY_sq_int.const_mul _)) (fun m ↦ ?_) ?_
    · filter_upwards [hmaxA_le m] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hnn : 0 ≤ maxA m ω := (abs_nonneg _).trans (Finset.le_sup'
        (f := fun j ↦ |A (dyadicPt a b m (j + 1)) ω - A (dyadicPt a b m j) ω|)
        (Finset.mem_range.mpr (by positivity : 0 < 2 ^ m)))
      have h1 := pow_le_pow_left₀ hnn hω 2
      nlinarith [sq_nonneg (2 * SN ω - M2 * ((b : ℝ) - (a : ℝ)) * SY ω)]
    · filter_upwards [hA_path] with ω hω
      simpa using (tendsto_sup'_abs_sub_dyadicPt hab hω).pow 2
  obtain ⟨hdiff_int, hstepExp_tendsto⟩ :=
    tendsto_stepExpErr_zero hab hA_nn hA_meas hA_prod hA_path hF_prod
  have hbound_m : ∀ m : ℕ,
      let δ : ℝ := ((b : ℝ) - (a : ℝ)) / ((2 ^ m : ℕ) : ℝ)
      |(∫ ω, Z ω * Real.exp (-A b ω) ∂P - ∫ ω, Z ω * Real.exp (-A a ω) ∂P) -
        ∫ r in Ioc a b, (∫ ω, Z ω * Real.exp (-A r ω) * F r ω ∂P) ∂nnvolume| ≤
        3 * C_Z * ∫ ω, (1 - IKb ω) ∂P +
        C_Z * ∫ ω, (1 - IKb ω) * (∫ r in Ioc a b, |F r ω| ∂nnvolume) ∂P +
        C_Z * ∫ ω, stepExpErr m ω ∂P +
        C_Z * (M2 * K * Real.sqrt ((b : ℝ) - (a : ℝ)) * Real.sqrt δ *
            Real.sqrt (∫ ω, (Q b ω - Q a ω) ∂P) +
          (1 / 2 : ℝ) * (M2 * K) ^ 2 * ((b : ℝ) - (a : ℝ)) * δ +
          (2 / 3 : ℝ) * Real.sqrt (∫ ω, (maxN m ω) ^ 2 ∂P) *
            Real.sqrt (3 * K ^ 4 + 24 * K ^ 2 * ∫ ω, (Q b ω - Q a ω) ∂P) +
          (2 / 3 : ℝ) * (M2 * K) ^ 3 * ((b : ℝ) - (a : ℝ)) * δ ^ 2 +
          Real.sqrt (∫ ω, (maxN m ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (maxD m ω) ^ 2 ∂P) +
          (1 / 2 : ℝ) * ∫ ω, (maxD m ω) ^ 2 ∂P +
          ∫ ω, (maxA m ω) ^ 2 ∂P) := fun m ↦
    step_cutoff_ito_bound hX hg hf hf_nn hM0 hM2_nn hM2 hab_lt hZ_meas hCZ_nn hCZ hK m
      hY_path hΔ_path hdrift_prod hq_prod hZF_prod hIK_meas hIK_val hIK_anti
      (fun r ω hr ↦ by
        dsimp only [IK] at hr; split_ifs at hr with h
        · exact h.1
        · norm_num at hr)
      (fun r ω hr ↦ by
        dsimp only [IK] at hr; split_ifs at hr with h
        · exact h.2
        · norm_num at hr)
      (hmaxN_L2 m) (hmaxD_L2 m) (hmaxA_L2 m)
      (fun j hj ω ↦ by
        have h : |superprocessTestMartingale X f (dyadicPt a b m (j + 1)) ω -
            superprocessTestMartingale X f (dyadicPt a b m j) ω| =
            |N (dyadicPt a b m (j + 1)) ω - N (dyadicPt a b m j) ω| := by
          simp only [N, sub_sub_sub_cancel_right]
        rw [h]
        exact Finset.le_sup'
          (f := fun k ↦ |N (dyadicPt a b m (k + 1)) ω - N (dyadicPt a b m k) ω|) hj)
      (fun j hj ω ↦ Finset.le_sup' (f := fun k ↦
        |∫ r in Ioc (dyadicPt a b m k) (dyadicPt a b m (k + 1)), drift r ω ∂nnvolume|) hj)
      (fun j hj ω ↦ Finset.le_sup' (f := fun k ↦
        |A (dyadicPt a b m (k + 1)) ω - A (dyadicPt a b m k) ω|) hj)
      (hdiff_int m)
  have hδ_lim : Tendsto (fun m : ℕ ↦ ((b : ℝ) - (a : ℝ)) / ((2 ^ m : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun m : ℕ ↦ ((2 ^ m : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_mono (fun m ↦ Nat.le_of_lt Nat.lt_two_pow_self) tendsto_id)
    exact tendsto_const_nhds.div_atTop h2
  have hsq_δ : Tendsto (fun m : ℕ ↦ Real.sqrt (((b : ℝ) - (a : ℝ)) / ((2 ^ m : ℕ) : ℝ)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hδ_lim)
  have hsq_N : Tendsto (fun m : ℕ ↦ Real.sqrt (∫ ω, (maxN m ω) ^ 2 ∂P)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hmaxN_sq_tendsto)
  have hsq_D : Tendsto (fun m : ℕ ↦ Real.sqrt (∫ ω, (maxD m ω) ^ 2 ∂P)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hmaxD_sq_tendsto)
  have ht1 : Tendsto (fun m : ℕ ↦ M2 * K * Real.sqrt ((b : ℝ) - (a : ℝ)) *
      Real.sqrt (((b : ℝ) - (a : ℝ)) / ((2 ^ m : ℕ) : ℝ)) *
      Real.sqrt (∫ ω, (Q b ω - Q a ω) ∂P)) atTop (𝓝 0) := by
    simpa using ((hsq_δ.const_mul _).mul_const _)
  have ht2 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) * (M2 * K) ^ 2 * ((b : ℝ) - (a : ℝ)) *
      (((b : ℝ) - (a : ℝ)) / ((2 ^ m : ℕ) : ℝ))) atTop (𝓝 0) := by
    simpa using hδ_lim.const_mul _
  have ht3 : Tendsto (fun m : ℕ ↦ (2 / 3 : ℝ) * Real.sqrt (∫ ω, (maxN m ω) ^ 2 ∂P) *
      Real.sqrt (3 * K ^ 4 + 24 * K ^ 2 * ∫ ω, (Q b ω - Q a ω) ∂P)) atTop (𝓝 0) := by
    simpa using ((hsq_N.const_mul _).mul_const _)
  have ht4 : Tendsto (fun m : ℕ ↦ (2 / 3 : ℝ) * (M2 * K) ^ 3 * ((b : ℝ) - (a : ℝ)) *
      (((b : ℝ) - (a : ℝ)) / ((2 ^ m : ℕ) : ℝ)) ^ 2) atTop (𝓝 0) := by
    simpa using (hδ_lim.pow 2).const_mul _
  have ht5 : Tendsto (fun m : ℕ ↦ Real.sqrt (∫ ω, (maxN m ω) ^ 2 ∂P) *
      Real.sqrt (∫ ω, (maxD m ω) ^ 2 ∂P)) atTop (𝓝 0) := by
    simpa using hsq_N.mul hsq_D
  have ht6 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) * ∫ ω, (maxD m ω) ^ 2 ∂P) atTop (𝓝 0) := by
    simpa using hmaxD_sq_tendsto.const_mul _
  have h7 : Tendsto (fun m : ℕ ↦
      M2 * K * Real.sqrt ((b : ℝ) - (a : ℝ)) *
        Real.sqrt (((b : ℝ) - (a : ℝ)) / ((2 ^ m : ℕ) : ℝ)) *
        Real.sqrt (∫ ω, (Q b ω - Q a ω) ∂P) +
      (1 / 2 : ℝ) * (M2 * K) ^ 2 * ((b : ℝ) - (a : ℝ)) *
        (((b : ℝ) - (a : ℝ)) / ((2 ^ m : ℕ) : ℝ)) +
      (2 / 3 : ℝ) * Real.sqrt (∫ ω, (maxN m ω) ^ 2 ∂P) *
        Real.sqrt (3 * K ^ 4 + 24 * K ^ 2 * ∫ ω, (Q b ω - Q a ω) ∂P) +
      (2 / 3 : ℝ) * (M2 * K) ^ 3 * ((b : ℝ) - (a : ℝ)) *
        (((b : ℝ) - (a : ℝ)) / ((2 ^ m : ℕ) : ℝ)) ^ 2 +
      Real.sqrt (∫ ω, (maxN m ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (maxD m ω) ^ 2 ∂P) +
      (1 / 2 : ℝ) * ∫ ω, (maxD m ω) ^ 2 ∂P +
      ∫ ω, (maxA m ω) ^ 2 ∂P) atTop (𝓝 0) := by
    simpa using (((((ht1.add ht2).add ht3).add ht4).add ht5).add ht6).add hmaxA_sq_tendsto
  have hlim_rhs : Tendsto (fun m : ℕ ↦
      3 * C_Z * ∫ ω, (1 - IKb ω) ∂P +
      C_Z * ∫ ω, (1 - IKb ω) * (∫ r in Ioc a b, |F r ω| ∂nnvolume) ∂P +
      C_Z * ∫ ω, stepExpErr m ω ∂P +
      C_Z * (M2 * K * Real.sqrt ((b : ℝ) - (a : ℝ)) *
          Real.sqrt (((b : ℝ) - (a : ℝ)) / ((2 ^ m : ℕ) : ℝ)) *
          Real.sqrt (∫ ω, (Q b ω - Q a ω) ∂P) +
        (1 / 2 : ℝ) * (M2 * K) ^ 2 * ((b : ℝ) - (a : ℝ)) *
          (((b : ℝ) - (a : ℝ)) / ((2 ^ m : ℕ) : ℝ)) +
        (2 / 3 : ℝ) * Real.sqrt (∫ ω, (maxN m ω) ^ 2 ∂P) *
          Real.sqrt (3 * K ^ 4 + 24 * K ^ 2 * ∫ ω, (Q b ω - Q a ω) ∂P) +
        (2 / 3 : ℝ) * (M2 * K) ^ 3 * ((b : ℝ) - (a : ℝ)) *
          (((b : ℝ) - (a : ℝ)) / ((2 ^ m : ℕ) : ℝ)) ^ 2 +
        Real.sqrt (∫ ω, (maxN m ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (maxD m ω) ^ 2 ∂P) +
        (1 / 2 : ℝ) * ∫ ω, (maxD m ω) ^ 2 ∂P +
        ∫ ω, (maxA m ω) ^ 2 ∂P)) atTop
      (𝓝 (3 * C_Z * ∫ ω, (1 - IKb ω) ∂P +
        C_Z * ∫ ω, (1 - IKb ω) * (∫ r in Ioc a b, |F r ω| ∂nnvolume) ∂P)) := by
    have hall := ((tendsto_const_nhds (x := 3 * C_Z * ∫ ω, (1 - IKb ω) ∂P +
        C_Z * ∫ ω, (1 - IKb ω) * (∫ r in Ioc a b, |F r ω| ∂nnvolume) ∂P)).add
      (hstepExp_tendsto.const_mul C_Z)).add (h7.const_mul C_Z)
    simpa [stepExpErr, diffExp, add_zero, mul_zero] using hall
  exact ge_of_tendsto hlim_rhs (Eventually.of_forall hbound_m)

/-- **Time-independent exponential Itô identity** for any solution `X` of
`IsSuperprocessMartingaleSolution`, nonnegative `f ∈ IsBoundedC2`, `a ≤ b`, and bounded
`ℱ_a`-measurable weight `Z`. -/
theorem IsSuperprocessMartingaleSolution.integral_mul_exp_neg_measurePairing_sub
    {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X) (hg : IsEnvironmentCovariance g)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsBoundedC2 f) (hf_nn : ∀ x, 0 ≤ f x)
    {a b : ℝ≥0} (hab : a ≤ b) {Z : Ω → ℝ} (hZ_meas : StronglyMeasurable[ℱ a] Z)
    {C_Z : ℝ} (hCZ : ∀ ω, |Z ω| ≤ C_Z) :
    ∫ ω, Z ω * Real.exp (-measurePairing f (X b ω)) ∂P -
      ∫ ω, Z ω * Real.exp (-measurePairing f (X a ω)) ∂P =
      ∫ r in Ioc a b, (∫ ω, Z ω * Real.exp (-measurePairing f (X r ω)) *
        (-measurePairing (Δ f) (X r ω) +
          (1 / 2 : ℝ) * (measurePairing (fun x ↦ (f x) ^ 2) (X r ω) +
            ∫ x, (∫ y, g (x, y) * f x * f y ∂(X r ω)) ∂(X r ω))) ∂P) ∂nnvolume := by
  have : IsProbabilityMeasure P := hX.1
  by_cases heq_ab : a = b
  · subst heq_ab; simp
  have hab_lt : a < b := lt_of_le_of_ne hab heq_ab
  have hCZ_nn : 0 ≤ C_Z := by
    by_cases hΩ : Nonempty Ω
    · exact (abs_nonneg (Z hΩ.some)).trans (hCZ hΩ.some)
    · exfalso
      have h0 : P Set.univ = 0 := by
        rw [show (Set.univ : Set Ω) = ∅ from eq_empty_of_forall_notMem fun ω _ ↦ hΩ ⟨ω⟩,
          measure_empty]
      exact one_ne_zero (measure_univ.symm.trans h0)
  obtain ⟨M₀, hM₀⟩ := hf.2.1
  obtain ⟨M₂, hM₂⟩ := hf.2.2.2
  set M0 := max M₀ 0
  set M2 := max M₂ 0
  have hM0 : ∀ x, |f x| ≤ M0 := fun x ↦ (hM₀ x).trans (le_max_left _ _)
  have hM2 : ∀ x, |Δ f x| ≤ M2 := fun x ↦ (hM₂ x).trans (le_max_left _ _)
  have hM2_nn : 0 ≤ M2 := le_max_right _ _
  have hmp := hX.2.2.2.2.2.2 f hf
  have hΔ_cont : Continuous (Δ f) := hf.1.continuous_laplacian
  let A : ℝ≥0 → Ω → ℝ := fun r ω ↦ measurePairing f (X r ω)
  let Y : ℝ≥0 → Ω → ℝ := fun r ω ↦ (X r ω).real Set.univ
  let N : ℝ≥0 → Ω → ℝ := fun r ω ↦
    superprocessTestMartingale X f r ω - superprocessTestMartingale X f a ω
  let q : ℝ≥0 → Ω → ℝ := fun r ω ↦
    measurePairing (fun x ↦ (f x) ^ 2) (X r ω) +
      ∫ x, (∫ y, g (x, y) * f x * f y ∂(X r ω)) ∂(X r ω)
  let drift : ℝ≥0 → Ω → ℝ := fun r ω ↦ measurePairing (Δ f) (X r ω)
  have hA_nn : ∀ r ω, 0 ≤ A r ω := fun r ω ↦ measurePairing_nonneg hf_nn
  have hexp_le1 : ∀ r ω, Real.exp (-A r ω) ≤ 1 := fun r ω ↦
    Real.exp_le_one_iff.mpr (by linarith [hA_nn r ω])
  have hexp_pos : ∀ r ω, 0 < Real.exp (-A r ω) := fun r ω ↦ Real.exp_pos _
  have : IsFiniteMeasure (nnvolume.restrict (Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  have hq_prod : Integrable (Function.uncurry q) ((nnvolume.restrict (Ioc a b)).prod P) :=
    integrable_quadVar_integrand_prod hX hg hf.continuous ⟨M0, hM0⟩ a b
  have hdrift_meas_prod : AEStronglyMeasurable (Function.uncurry drift)
      ((nnvolume.restrict (Ioc a b)).prod P) :=
    aestronglyMeasurable_uncurry_of_ae_continuous
      (fun r ↦ (((hX.2.2.2.2.1 (Δ f) hΔ_cont.measurable ⟨M2, hM2⟩).1 r).mono (ℱ.le r)
        le_rfl).stronglyMeasurable)
      (ae_of_all P (hX.2.2.2.2.2.1 (Δ f) hΔ_cont ⟨M2, hM2⟩))
  have hdrift_prod : Integrable (Function.uncurry drift)
      ((nnvolume.restrict (Ioc a b)).prod P) := by
    rw [integrable_prod_iff hdrift_meas_prod]
    constructor
    · refine ae_of_all _ fun r ↦
        ((hX.2.2.2.2.1 (Δ f) hΔ_cont.measurable ⟨M2, hM2⟩).2 r).integrable one_le_two
    · refine Integrable.of_bound hdrift_meas_prod.norm.integral_prod_right'
        (M2 * μ.real Set.univ) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r _
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hY_int : Integrable (Y r) P := by
        simpa [Y, measurePairing_const_one] using
          ((hX.2.2.2.2.1 (fun _ ↦ (1 : ℝ)) measurable_const
            ⟨1, fun _ ↦ by norm_num⟩).2 r).integrable one_le_two
      have hdom := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        (hY_int.const_mul M2) (ae_of_all _ fun ω ↦ by
          have : IsFiniteMeasure (X r ω) := hX.2.2.1 r ω
          dsimp only; rw [Real.norm_eq_abs]; exact measurePairing_abs_le hM2)
      rwa [integral_const_mul, hX.integral_totalMass_eq r] at hdom
  have hY_ad : ∀ r ∈ Icc a b, StronglyMeasurable[ℱ r] (Y r) := fun r _ ↦ by
    simpa [Y, measurePairing_const_one] using
      ((hX.2.2.2.2.1 (fun _ ↦ (1 : ℝ)) measurable_const ⟨1, fun _ ↦ by norm_num⟩).1
        r).stronglyMeasurable
  have hY_ce : ∀ s t, a ≤ s → s ≤ t → t ≤ b → P[Y t | ℱ s] =ᵐ[P] Y s := by
    intro s t _ hst _
    have h1mp := hX.2.2.2.2.2.2 _ (isBoundedC2_one d)
    have hYeq : ∀ r, Y r =ᵐ[P] fun ω ↦
        superprocessTestMartingale X (fun _ ↦ (1 : ℝ)) r ω + μ.real Set.univ := fun r ↦ by
      filter_upwards [hX.2.2.2.1] with ω hω
      have hM1 : superprocessTestMartingale X (fun _ ↦ (1 : ℝ)) r ω = Y r ω - Y 0 ω := by
        simp [Y, superprocessTestMartingale_def]
      dsimp only [Y] at hM1 ⊢
      rw [hω] at hM1; linarith
    filter_upwards [condExp_congr_ae (hYeq t),
      condExp_add (h1mp.1.integrable t) (integrable_const (μ.real Set.univ)) (ℱ s),
      h1mp.1.condExp_ae_eq hst,
      Filter.EventuallyEq.of_eq (condExp_const (μ := P) (ℱ.le s) (μ.real Set.univ)), hYeq s]
      with ω h1 h2 h3 h4 h5
    rw [h1]
    change P[superprocessTestMartingale X (fun _ ↦ (1 : ℝ)) t + fun _ ↦ μ.real Set.univ | ℱ s] ω =
      Y s ω
    rw [h2, Pi.add_apply, h3, h4, h5]
  have hYb_L2 : MemLp (Y b) 2 P := by
    simpa [Y, measurePairing_const_one] using
      (hX.2.2.2.2.1 (fun _ ↦ (1 : ℝ)) measurable_const ⟨1, fun _ ↦ by norm_num⟩).2 b
  have hYstar_L2 := lintegral_sq_dyadicSup_le hab hY_ad hY_ce hYb_L2
  have hN_ad : ∀ r ∈ Icc a b, StronglyMeasurable[ℱ r] (N r) := fun r hr ↦
    (hmp.1.stronglyAdapted r).sub ((hmp.1.stronglyAdapted a).mono (ℱ.mono hr.1))
  have hN_ce : ∀ s t, a ≤ s → s ≤ t → t ≤ b → P[N t | ℱ s] =ᵐ[P] N s := by
    intro s t has hst _
    have hMa : P[superprocessTestMartingale X f a | ℱ s] =ᵐ[P] superprocessTestMartingale X f a :=
      Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le s)
        ((hmp.1.stronglyAdapted a).mono (ℱ.mono has)) (hmp.1.integrable a))
    filter_upwards [condExp_sub (hmp.1.integrable t) (hmp.1.integrable a) (ℱ s),
      hmp.1.condExp_ae_eq hst, hMa] with ω h1 h2 h3
    change P[superprocessTestMartingale X f t - superprocessTestMartingale X f a | ℱ s] ω =
      superprocessTestMartingale X f s ω - superprocessTestMartingale X f a ω
    rw [h1, Pi.sub_apply, h2, h3]
  have hNb_L2 : MemLp (N b) 2 P := (hmp.2.1 b).1.sub (hmp.2.1 a).1
  have hNstar_L2 := lintegral_sq_dyadicSup_le hab hN_ad hN_ce hNb_L2
  let SY : Ω → ℝ := fun ω ↦ (dyadicSup a b Y b ω).toReal
  let SN : Ω → ℝ := fun ω ↦ (dyadicSup a b N b ω).toReal
  have hSY_fin : ∀ᵐ ω ∂P, dyadicSup a b Y b ω ≠ ⊤ := by
    have hlt : ∫⁻ ω, (dyadicSup a b Y b ω) ^ 2 ∂P < ⊤ :=
      lt_of_le_of_lt hYstar_L2 ENNReal.ofReal_lt_top
    filter_upwards [ae_lt_top ((measurable_dyadicSup hY_ad hab b).mono (ℱ.le b) le_rfl |>.pow_const
      2) hlt.ne] with ω hω htop
    rw [htop] at hω; simp at hω
  have hSN_fin : ∀ᵐ ω ∂P, dyadicSup a b N b ω ≠ ⊤ := by
    have hlt : ∫⁻ ω, (dyadicSup a b N b ω) ^ 2 ∂P < ⊤ :=
      lt_of_le_of_lt hNstar_L2 ENNReal.ofReal_lt_top
    filter_upwards [ae_lt_top ((measurable_dyadicSup hN_ad hab b).mono (ℱ.le b) le_rfl |>.pow_const
      2) hlt.ne] with ω hω htop
    rw [htop] at hω; simp at hω
  have hSY_sq_int : Integrable (fun ω ↦ (SY ω) ^ 2) P := by
    refine ⟨(((measurable_dyadicSup hY_ad hab b).mono (ℱ.le b) le_rfl).ennreal_toReal.pow_const
      2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) (lt_of_le_of_lt hYstar_L2 ENNReal.ofReal_lt_top)
    filter_upwards [hSY_fin] with ω hω
    rw [Real.eNorm_eq_ofReal (sq_nonneg _), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hω]
  have hSN_sq_int : Integrable (fun ω ↦ (SN ω) ^ 2) P := by
    refine ⟨(((measurable_dyadicSup hN_ad hab b).mono (ℱ.le b) le_rfl).ennreal_toReal.pow_const
      2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) (lt_of_le_of_lt hNstar_L2 ENNReal.ofReal_lt_top)
    filter_upwards [hSN_fin] with ω hω
    rw [Real.eNorm_eq_ofReal (sq_nonneg _), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hω]
  have hA_ad := (hX.2.2.2.2.1 f hf.measurable ⟨M0, hM0⟩).1
  have hA_path := ae_of_all P (hX.2.2.2.2.2.1 f hf.continuous ⟨M0, hM0⟩)
  have hY_path : ∀ᵐ ω ∂P, Continuous (fun r : ℝ≥0 ↦ Y r ω) := by
    simpa [Y, measurePairing_const_one] using
      ae_of_all P (hX.2.2.2.2.2.1 (fun _ ↦ (1 : ℝ)) continuous_const ⟨1, fun _ ↦ by norm_num⟩)
  have hΔ_path := ae_of_all P (hX.2.2.2.2.2.1 (Δ f) hΔ_cont ⟨M2, hM2⟩)
  have hN_path : ∀ᵐ ω ∂P, Continuous (fun r : ℝ≥0 ↦ N r ω) := by
    filter_upwards [hA_path, hΔ_path] with ω hωA hωΔ
    have hD_cont : Continuous (fun r : ℝ≥0 ↦ ∫ s in Ioc (0 : ℝ≥0) r, drift s ω ∂nnvolume) := by
      let gR : ℝ → ℝ := fun x ↦ drift (Real.toNNReal x) ω
      have hgR_cont : Continuous gR := hωΔ.comp continuous_real_toNNReal
      have heq : (fun r : ℝ≥0 ↦ ∫ s in Ioc (0 : ℝ≥0) r, drift s ω ∂nnvolume) =
          fun r : ℝ≥0 ↦ ∫ x in (0 : ℝ)..(r : ℝ), gR x := by
        ext r
        rw [← NNReal.coe_zero, ← setIntegral_Ioc_nnvolume_eq_intervalIntegral (zero_le (a := r)) gR]
        refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by simp [gR]
      rw [heq]
      exact (intervalIntegral.continuous_primitive (fun x y ↦ hgR_cont.intervalIntegrable x y)
        0).comp NNReal.continuous_coe
    have hM_cont : Continuous (fun r : ℝ≥0 ↦ superprocessTestMartingale X f r ω) := by
      simp_rw [superprocessTestMartingale_def]
      exact (hωA.sub continuous_const).sub hD_cont
    exact hM_cont.sub continuous_const
  let LHS : ℝ := ∫ ω, Z ω * Real.exp (-A b ω) ∂P - ∫ ω, Z ω * Real.exp (-A a ω) ∂P
  let F : ℝ≥0 → Ω → ℝ := fun r ω ↦ -drift r ω + (1 / 2 : ℝ) * q r ω
  let RHS : ℝ := ∫ r in Ioc a b, (∫ ω, Z ω * Real.exp (-A r ω) * F r ω ∂P) ∂nnvolume
  have hF_prod : Integrable (Function.uncurry F) ((nnvolume.restrict (Ioc a b)).prod P) :=
    hdrift_prod.neg.add (hq_prod.const_mul (1 / 2 : ℝ))
  have hA_prod : AEStronglyMeasurable (Function.uncurry A)
      ((nnvolume.restrict (Ioc a b)).prod P) :=
    aestronglyMeasurable_uncurry_of_ae_continuous
      (fun r ↦ ((hA_ad r).mono (ℱ.le r) le_rfl).stronglyMeasurable) hA_path
  have hZexp_meas : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ Z p.2 * Real.exp (-A p.1 p.2))
      ((nnvolume.restrict (Ioc a b)).prod P) :=
    ((hZ_meas.mono (ℱ.le a)).comp_measurable measurable_snd).aestronglyMeasurable.mul
      (Real.continuous_exp.comp_aestronglyMeasurable hA_prod.neg)
  have hZF_prod : Integrable (fun p : ℝ≥0 × Ω ↦ Z p.2 * Real.exp (-A p.1 p.2) * F p.1 p.2)
      ((nnvolume.restrict (Ioc a b)).prod P) :=
    hF_prod.bdd_mul hZexp_meas (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hexp_pos p.1 p.2)]
      calc |Z p.2| * Real.exp (-A p.1 p.2) ≤ C_Z * 1 :=
            mul_le_mul (hCZ p.2) (hexp_le1 p.1 p.2) (hexp_pos p.1 p.2).le hCZ_nn
        _ = C_Z := mul_one _)
  have hF_abs_int : Integrable (fun ω ↦ ∫ r in Ioc a b, |F r ω| ∂nnvolume) P := by
    simpa only [Function.uncurry_def, Real.norm_eq_abs] using hF_prod.norm.integral_prod_right
  let IK_seq : ℕ → Ω → ℝ := fun n ω ↦
    if dyadicSup a b Y b ω ≤ ENNReal.ofReal ((n : ℝ) + 1) ∧
      dyadicSup a b N b ω ≤ ENNReal.ofReal ((n : ℝ) + 1)
    then 1 else 0
  have hIK_seq_meas : ∀ n, AEStronglyMeasurable (fun ω ↦ 1 - IK_seq n ω) P := fun n ↦
    aestronglyMeasurable_const.sub (StronglyMeasurable.ite
      (((measurable_dyadicSup hY_ad hab b).mono (ℱ.le b) le_rfl measurableSet_Iic).inter
        ((measurable_dyadicSup hN_ad hab b).mono (ℱ.le b) le_rfl measurableSet_Iic))
      stronglyMeasurable_const stronglyMeasurable_const).aestronglyMeasurable
  have hIK_seq_lim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ 1 - IK_seq n ω) atTop (𝓝 0) := by
    filter_upwards [hSY_fin, hSN_fin] with ω hωY hωN
    obtain ⟨N0, hN0⟩ := exists_nat_gt (max (SY ω) (SN ω))
    refine tendsto_atTop_of_eventually_const (i₀ := N0) fun n hn ↦ ?_
    have hY_le : dyadicSup a b Y b ω ≤ ENNReal.ofReal ((n : ℝ) + 1) := by
      rw [← ENNReal.ofReal_toReal hωY]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : (N0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [le_max_left (SY ω) (SN ω)]
    have hN_le : dyadicSup a b N b ω ≤ ENNReal.ofReal ((n : ℝ) + 1) := by
      rw [← ENNReal.ofReal_toReal hωN]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : (N0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [le_max_right (SY ω) (SN ω)]
    simp [IK_seq, hY_le, hN_le]
  have hIK_seq_bd : ∀ n ω, 0 ≤ 1 - IK_seq n ω ∧ 1 - IK_seq n ω ≤ 1 := fun n ω ↦ by
    dsimp only [IK_seq]; split_ifs <;> norm_num
  have hlim1 : Tendsto (fun n : ℕ ↦ ∫ ω, (1 - IK_seq n ω) ∂P) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _, (0 : ℝ) ∂P := (integral_zero _ _).symm
    rw [h0]
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hIK_seq_meas
      (integrable_const 1) (fun n ↦ ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hIK_seq_bd n ω).1]; exact (hIK_seq_bd n ω).2)
      hIK_seq_lim
  have hlim2 : Tendsto (fun n : ℕ ↦
      ∫ ω, (1 - IK_seq n ω) * (∫ r in Ioc a b, |F r ω| ∂nnvolume) ∂P) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _, (0 : ℝ) ∂P := (integral_zero _ _).symm
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ ∫ r in Ioc a b, |F r ω| ∂nnvolume)
      (fun n ↦ (hIK_seq_meas n).mul hF_abs_int.aestronglyMeasurable) hF_abs_int (fun n ↦
        ae_of_all _ fun ω ↦ ?_) ?_
    · have hnnF : 0 ≤ ∫ r in Ioc a b, |F r ω| ∂nnvolume :=
        integral_nonneg fun _ ↦ abs_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hIK_seq_bd n ω).1 hnnF)]
      exact (mul_le_mul_of_nonneg_right (hIK_seq_bd n ω).2 hnnF).trans (by rw [one_mul])
    · filter_upwards [hIK_seq_lim] with ω hω
      simpa using hω.mul_const (∫ r in Ioc a b, |F r ω| ∂nnvolume)
  have hlim_tot : Tendsto (fun n : ℕ ↦ 3 * C_Z * ∫ ω, (1 - IK_seq n ω) ∂P +
      C_Z * ∫ ω, (1 - IK_seq n ω) * (∫ r in Ioc a b, |F r ω| ∂nnvolume) ∂P) atTop (𝓝 0) := by
    simpa using (hlim1.const_mul (3 * C_Z)).add (hlim2.const_mul C_Z)
  have hle0 : |LHS - RHS| ≤ 0 := ge_of_tendsto hlim_tot (Eventually.of_forall fun n ↦
    cutoff_ito_bound hX hg hf hf_nn hM0 hM2_nn hM2 hab_lt hZ_meas hCZ_nn hCZ hY_ad hN_ad
      hSY_fin hSN_fin hSY_sq_int hSN_sq_int hA_path hY_path hΔ_path hN_path hA_prod
      hdrift_prod hq_prod hZF_prod (by positivity : (0 : ℝ) < (n : ℝ) + 1))
  have heq : LHS - RHS = 0 := abs_nonpos_iff.mp hle0
  linarith

end TimeIndependentIto

end ProbabilityTheory
