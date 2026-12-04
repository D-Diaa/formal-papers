module

public import PaperLib.Probability.EmpiricalProcess.Bousquet
public import PaperLib.Probability.EmpiricalProcess.Generalization
public import PaperLib.Probability.EmpiricalProcess.NonIIDVC

/-!
# Pointwise-Separable Empirical Processes and Non-i.i.d. Bousquet Tails

Pointwise-separable invariance, measurability, heterogeneous Gini–VC symmetrization, and
Bousquet-type variance-adaptive exponential upper-tail inequalities for centered empirical suprema
under heterogeneous independent coordinate laws `P : κ → Measure α`:

1. **Pointwise-separable invariance and symmetrization**:
   - `ProbabilityTheory.nonIIDSupDiscrepancy_eq_of_pointwiseDense`,
     `ProbabilityTheory.nonIIDSupExcess_eq_of_pointwiseDense`: equality of centered suprema over a
     uniformly bounded measurable class and any pointwise-dense subclass.
   - `ProbabilityTheory.measurable_nonIIDSupDiscrepancy_of_pointwiseDense`,
     `ProbabilityTheory.measurable_nonIIDSupExcess_of_pointwiseDense`,
     `ProbabilityTheory.measurable_absEmpiricalRademacherComplexity_of_pointwiseDense`,
     `ProbabilityTheory.measurable_empiricalRademacherComplexity_of_pointwiseDense`: measurability
     on `κ → α` under `HasCountablePointwiseDense`.
   - `ProbabilityTheory.integral_nonIIDSupDiscrepancy_le_two_mul_of_pointwiseDense`,
     `ProbabilityTheory.integral_nonIIDSupExcess_le_two_mul_of_pointwiseDense`: heterogeneous
     Gini–VC symmetrization for uncountable pointwise-separable classes.
2. **Non-i.i.d. Bousquet concentration**:
   - `ProbabilityTheory.measureReal_nonIIDSupDiscrepancy_ge_le_bousquet`,
     `ProbabilityTheory.measureReal_nonIIDSupExcess_ge_le_bousquet`: variance-adaptive upper-tail
     inequality for centered empirical suprema.
   - `ProbabilityTheory.measureReal_nonIIDSupDiscrepancy_ge_le_of_four_mul_rademacher_le`,
     `ProbabilityTheory.measureReal_nonIIDSupExcess_ge_le_of_four_mul_rademacher_le`: simplified
     Bernstein–Bousquet exponential tails in the regime
     $4 \mathbb{E}[\widehat{\mathfrak{R}}_X^{\mathrm{abs}}(\mathcal{F})] \le \delta$.

## Main declarations

- `ProbabilityTheory.nonIIDSupDiscrepancy_eq_of_pointwiseDense`,
  `ProbabilityTheory.nonIIDSupExcess_eq_of_pointwiseDense`,
  `ProbabilityTheory.measurable_nonIIDSupDiscrepancy_of_pointwiseDense`,
  `ProbabilityTheory.measurable_nonIIDSupExcess_of_pointwiseDense`,
  `ProbabilityTheory.measurable_absEmpiricalRademacherComplexity_of_pointwiseDense`,
  `ProbabilityTheory.measurable_empiricalRademacherComplexity_of_pointwiseDense`,
  `ProbabilityTheory.integral_nonIIDSupDiscrepancy_le_two_mul_of_pointwiseDense`,
  `ProbabilityTheory.integral_nonIIDSupExcess_le_two_mul_of_pointwiseDense`.
- `ProbabilityTheory.measureReal_nonIIDSupDiscrepancy_ge_le_bousquet`,
  `ProbabilityTheory.measureReal_nonIIDSupExcess_ge_le_bousquet`,
  `ProbabilityTheory.measureReal_nonIIDSupDiscrepancy_ge_le_of_four_mul_rademacher_le`,
  `ProbabilityTheory.measureReal_nonIIDSupExcess_ge_le_of_four_mul_rademacher_le`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Module Real Set
open scoped BigOperators ENNReal NNReal Pointwise ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Pointwise-Separable Invariance for Heterogeneous Empirical Suprema -/

section PointwiseDenseNonIID

private lemma tendsto_empiricalExpectation_seq {α κ : Type*} [Fintype κ] {x : κ → α}
    {f : α → ℝ} {u : ℕ → α → ℝ}
    (hlim : ∀ z, Tendsto (fun k ↦ u k z) atTop (𝓝 (f z))) :
    Tendsto (fun k ↦ empiricalExpectation x (u k)) atTop (𝓝 (empiricalExpectation x f)) := by
  simp_rw [empiricalExpectation_def]
  exact tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun i _ ↦ hlim (x i))

private lemma tendsto_marginalMeanExpectation_of_bdd {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    (P : κ → Measure α) [∀ i, IsProbabilityMeasure (P i)] {C : ℝ} {u : ℕ → α → ℝ} {f : α → ℝ}
    (hm_u : ∀ k, Measurable (u k)) (hbdd_u : ∀ k z, |u k z| ≤ C)
    (hlim : ∀ z, Tendsto (fun k ↦ u k z) atTop (𝓝 (f z))) :
    Tendsto (fun k ↦ marginalMeanExpectation P (u k)) atTop
      (𝓝 (marginalMeanExpectation P f)) := by
  simp_rw [marginalMeanExpectation_def]
  refine tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun i _ ↦ ?_)
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ C)
    (fun k ↦ (hm_u k).aestronglyMeasurable) (integrable_const C)
    (fun k ↦ ae_of_all (P i) fun z ↦ (Real.norm_eq_abs _).trans_le (hbdd_u k z))
    (ae_of_all (P i) hlim)

private lemma sSup_image_eq_of_approx {ι : Type*} {ℱ₀ ℱ : Set ι} (hsub : ℱ₀ ⊆ ℱ)
    (q : ι → ℝ) (hbdd : BddAbove (q '' ℱ))
    (happrox : ∀ f ∈ ℱ, ∃ u : ℕ → ι, (∀ k, u k ∈ ℱ₀) ∧
      Tendsto (fun k ↦ q (u k)) atTop (𝓝 (q f))) :
    sSup (q '' ℱ) = sSup (q '' ℱ₀) := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hne; · simp [subset_empty_iff.mp hsub]
  have hne₀ : ℱ₀.Nonempty := let ⟨f, hf⟩ := hne; let ⟨u, hu, _⟩ := happrox f hf; ⟨u 0, hu 0⟩
  have hbdd₀ : BddAbove (q '' ℱ₀) := hbdd.mono (image_mono hsub)
  refine le_antisymm (csSup_le (hne.image q) ?_)
    (csSup_le_csSup hbdd (hne₀.image q) (image_mono hsub))
  rintro _ ⟨f, hf, rfl⟩; obtain ⟨u, hu, hlim⟩ := happrox f hf
  exact le_of_tendsto hlim (Eventually.of_forall fun k ↦ le_csSup hbdd₀ (mem_image_of_mem q (hu k)))

private lemma abs_emp_sub_marginalMean_le_two_mul {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    (P : κ → Measure α) [∀ i, IsProbabilityMeasure (P i)] {C : ℝ} (hC : 0 ≤ C) {g : α → ℝ}
    (hg : Measurable g) (hbdd : ∀ z, |g z| ≤ C) (x : κ → α) :
    |empiricalExpectation x g - marginalMeanExpectation P g| ≤ 2 * C := by
  have hint : ∀ i, Integrable g (P i) := fun i ↦
    Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all (P i) fun z ↦ by simpa using hbdd z)
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp [hC]
  · have hp : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
    have hpt (i : κ) : |g (x i) - ∫ a, g a ∂(P i)| ≤ 2 * C := by
      have hi : |∫ a, g a ∂(P i)| ≤ C := by
        calc |∫ a, g a ∂(P i)| ≤ ∫ a, |g a| ∂(P i) := by
              simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm g
          _ ≤ ∫ _ : α, C ∂(P i) := integral_mono (hint i).abs (integrable_const C) hbdd
          _ = C := by simp
      linarith [abs_sub (g (x i)) (∫ a, g a ∂(P i)), hbdd (x i)]
    rw [empiricalExpectation_def, marginalMeanExpectation_def, ← mul_sub, ← Finset.sum_sub_distrib,
      abs_mul, abs_of_pos (inv_pos.mpr hp)]
    calc ((Fintype.card κ : ℕ) : ℝ)⁻¹ * |∑ i : κ, (g (x i) - ∫ a, g a ∂(P i))|
        ≤ ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i : κ, |g (x i) - ∫ a, g a ∂(P i)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hp.le)
      _ ≤ ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ _i : κ, 2 * C :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt i) (inv_nonneg.mpr hp.le)
      _ = 2 * C := by simp [hp.ne']

/-- Two-sided heterogeneous empirical discrepancy agrees on any pointwise-dense subclass for
uniformly bounded measurable classes. -/
theorem nonIIDSupDiscrepancy_eq_of_pointwiseDense {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    (P : κ → Measure α) [∀ i, IsProbabilityMeasure (P i)] {ℱ ℱ₀ : Set (α → ℝ)} (hsub : ℱ₀ ⊆ ℱ)
    (hmeas : ∀ f ∈ ℱ, Measurable f) {C : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ z, |f z| ≤ C)
    (hdense : ∀ f ∈ ℱ, ∃ u : ℕ → α → ℝ, (∀ k, u k ∈ ℱ₀) ∧
      ∀ z, Tendsto (fun k ↦ u k z) atTop (𝓝 (f z))) (x : κ → α) :
    nonIIDSupDiscrepancy ℱ P x = nonIIDSupDiscrepancy ℱ₀ P x := by
  rcases ℱ.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩; · simp [subset_empty_iff.mp hsub]
  rcases isEmpty_or_nonempty κ with hκ | hκ; · simp
  obtain ⟨i₀⟩ := hκ
  have hC : 0 ≤ C := (abs_nonneg _).trans (hbdd f₀ hf₀ (x i₀))
  rw [nonIIDSupDiscrepancy_def, nonIIDSupDiscrepancy_def]
  refine sSup_image_eq_of_approx hsub _
    ⟨2 * C, fun _ ⟨g, hg, h⟩ ↦ h ▸ abs_emp_sub_marginalMean_le_two_mul P hC (hmeas g hg)
      (hbdd g hg) x⟩ fun f hf ↦ ?_
  obtain ⟨u, hu, hlim⟩ := hdense f hf
  exact ⟨u, hu, ((tendsto_empiricalExpectation_seq hlim).sub
    (tendsto_marginalMeanExpectation_of_bdd P (fun k ↦ hmeas _ (hsub (hu k)))
      (fun k ↦ hbdd _ (hsub (hu k))) hlim)).abs⟩

/-- One-sided heterogeneous empirical supremum excess agrees on any pointwise-dense subclass for
uniformly bounded measurable classes. -/
theorem nonIIDSupExcess_eq_of_pointwiseDense {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    (P : κ → Measure α) [∀ i, IsProbabilityMeasure (P i)] {ℱ ℱ₀ : Set (α → ℝ)} (hsub : ℱ₀ ⊆ ℱ)
    (hmeas : ∀ f ∈ ℱ, Measurable f) {C : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ z, |f z| ≤ C)
    (hdense : ∀ f ∈ ℱ, ∃ u : ℕ → α → ℝ, (∀ k, u k ∈ ℱ₀) ∧
      ∀ z, Tendsto (fun k ↦ u k z) atTop (𝓝 (f z))) (x : κ → α) :
    nonIIDSupExcess ℱ P x = nonIIDSupExcess ℱ₀ P x := by
  rcases ℱ.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩; · simp [subset_empty_iff.mp hsub]
  rcases isEmpty_or_nonempty κ with hκ | hκ; · simp
  obtain ⟨i₀⟩ := hκ
  have hC : 0 ≤ C := (abs_nonneg _).trans (hbdd f₀ hf₀ (x i₀))
  rw [nonIIDSupExcess_def, nonIIDSupExcess_def]
  refine sSup_image_eq_of_approx hsub _
    ⟨2 * C, fun _ ⟨g, hg, h⟩ ↦
      h ▸ (le_abs_self _).trans (abs_emp_sub_marginalMean_le_two_mul P hC (hmeas g hg)
        (hbdd g hg) x)⟩ fun f hf ↦ ?_
  obtain ⟨u, hu, hlim⟩ := hdense f hf
  exact ⟨u, hu, (tendsto_empiricalExpectation_seq hlim).sub
    (tendsto_marginalMeanExpectation_of_bdd P (fun k ↦ hmeas _ (hsub (hu k)))
      (fun k ↦ hbdd _ (hsub (hu k))) hlim)⟩

/-- Measurability of `nonIIDSupDiscrepancy` on $\alpha^\kappa$ for uniformly bounded measurable
classes admitting a countable pointwise-dense subclass. -/
theorem measurable_nonIIDSupDiscrepancy_of_pointwiseDense {α κ : Type*} [MeasurableSpace α]
    [Fintype κ] (P : κ → Measure α) [∀ i, IsProbabilityMeasure (P i)] {ℱ : Set (α → ℝ)}
    (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f) {C : ℝ}
    (hbdd : ∀ f ∈ ℱ, ∀ z, |f z| ≤ C) :
    Measurable (nonIIDSupDiscrepancy ℱ P : (κ → α) → ℝ) := by
  obtain ⟨ℱ₀, hsub, hcnt, hdense⟩ := hsep
  have heq : (nonIIDSupDiscrepancy ℱ P : (κ → α) → ℝ) = nonIIDSupDiscrepancy ℱ₀ P :=
    funext fun x ↦ nonIIDSupDiscrepancy_eq_of_pointwiseDense P hsub hmeas hbdd hdense x
  rw [heq]; exact measurable_nonIIDSupDiscrepancy P hcnt fun f hf ↦ hmeas f (hsub hf)

/-- Measurability of `nonIIDSupExcess` on $\alpha^\kappa$ for uniformly bounded measurable
classes admitting a countable pointwise-dense subclass. -/
theorem measurable_nonIIDSupExcess_of_pointwiseDense {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    (P : κ → Measure α) [∀ i, IsProbabilityMeasure (P i)] {ℱ : Set (α → ℝ)}
    (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f) {C : ℝ}
    (hbdd : ∀ f ∈ ℱ, ∀ z, |f z| ≤ C) :
    Measurable (nonIIDSupExcess ℱ P : (κ → α) → ℝ) := by
  obtain ⟨ℱ₀, hsub, hcnt, hdense⟩ := hsep
  have heq : (nonIIDSupExcess ℱ P : (κ → α) → ℝ) = nonIIDSupExcess ℱ₀ P :=
    funext fun x ↦ nonIIDSupExcess_eq_of_pointwiseDense P hsub hmeas hbdd hdense x
  rw [heq]; exact measurable_nonIIDSupExcess P hcnt fun f hf ↦ hmeas f (hsub hf)

/-- Measurability of `absEmpiricalRademacherComplexity` on $\alpha^\kappa$ for uniformly bounded
measurable classes admitting a countable pointwise-dense subclass. -/
theorem measurable_absEmpiricalRademacherComplexity_of_pointwiseDense {α κ : Type*}
    [MeasurableSpace α] [Fintype κ] {ℱ : Set (α → ℝ)} (hsep : HasCountablePointwiseDense ℱ)
    (hmeas : ∀ f ∈ ℱ, Measurable f) {C : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ z, |f z| ≤ C) :
    Measurable (absEmpiricalRademacherComplexity ℱ : (κ → α) → ℝ) := by
  obtain ⟨ℱ₀, hsub, hcnt, hdense⟩ := hsep
  have heq : (absEmpiricalRademacherComplexity ℱ : (κ → α) → ℝ) =
      absEmpiricalRademacherComplexity ℱ₀ :=
    funext fun x ↦ absEmpiricalRademacherComplexity_eq_of_pointwiseDense hsub hbdd hdense x
  rw [heq]; exact measurable_absEmpiricalRademacherComplexity hcnt fun f hf ↦ hmeas f (hsub hf)

/-- Measurability of `empiricalRademacherComplexity` on $\alpha^\kappa$ for uniformly bounded
measurable classes admitting a countable pointwise-dense subclass. -/
theorem measurable_empiricalRademacherComplexity_of_pointwiseDense {α κ : Type*}
    [MeasurableSpace α] [Fintype κ] {ℱ : Set (α → ℝ)} (hsep : HasCountablePointwiseDense ℱ)
    (hmeas : ∀ f ∈ ℱ, Measurable f) {C : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ z, |f z| ≤ C) :
    Measurable (empiricalRademacherComplexity ℱ : (κ → α) → ℝ) := by
  obtain ⟨ℱ₀, hsub, hcnt, hdense⟩ := hsep
  have heq : (empiricalRademacherComplexity ℱ : (κ → α) → ℝ) =
      empiricalRademacherComplexity ℱ₀ :=
    funext fun x ↦ empiricalRademacherComplexity_eq_of_pointwiseDense hsub hbdd hdense x
  rw [heq]; exact measurable_empiricalRademacherComplexity hcnt fun f hf ↦ hmeas f (hsub hf)

/-- **Heterogeneous Gini–VC two-sided symmetrization** for uniformly bounded measurable classes
admitting a countable pointwise-dense subclass. -/
theorem integral_nonIIDSupDiscrepancy_le_two_mul_of_pointwiseDense {α κ : Type*}
    [MeasurableSpace α] [Fintype κ] (P : κ → Measure α) [∀ i, IsProbabilityMeasure (P i)]
    {ℱ : Set (α → ℝ)} (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ f ∈ ℱ, ∀ a : α, |f a| ≤ M) :
    ∫ x : κ → α, nonIIDSupDiscrepancy ℱ P x ∂Measure.pi P ≤
      2 * ∫ x : κ → α, absEmpiricalRademacherComplexity ℱ x ∂Measure.pi P := by
  obtain ⟨ℱ₀, hsub, hcnt, hdense⟩ := hsep
  simp_rw [nonIIDSupDiscrepancy_eq_of_pointwiseDense P hsub hmeas hbdd hdense,
    absEmpiricalRademacherComplexity_eq_of_pointwiseDense hsub hbdd hdense]
  exact integral_nonIIDSupDiscrepancy_le_two_mul_of_bdd P hcnt
    (fun f hf ↦ hmeas f (hsub hf)) hM (fun f hf ↦ hbdd f (hsub hf))

/-- **Heterogeneous Gini–VC one-sided symmetrization** for uniformly bounded measurable classes
admitting a countable pointwise-dense subclass. -/
theorem integral_nonIIDSupExcess_le_two_mul_of_pointwiseDense {α κ : Type*}
    [MeasurableSpace α] [Fintype κ] (P : κ → Measure α) [∀ i, IsProbabilityMeasure (P i)]
    {ℱ : Set (α → ℝ)} (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ f ∈ ℱ, ∀ a : α, |f a| ≤ M) :
    ∫ x : κ → α, nonIIDSupExcess ℱ P x ∂Measure.pi P ≤
      2 * ∫ x : κ → α, empiricalRademacherComplexity ℱ x ∂Measure.pi P := by
  obtain ⟨ℱ₀, hsub, hcnt, hdense⟩ := hsep
  simp_rw [nonIIDSupExcess_eq_of_pointwiseDense P hsub hmeas hbdd hdense,
    empiricalRademacherComplexity_eq_of_pointwiseDense hsub hbdd hdense]
  exact integral_nonIIDSupExcess_le_two_mul_of_bdd P hcnt
    (fun f hf ↦ hmeas f (hsub hf)) hM (fun f hf ↦ hbdd f (hsub hf))

end PointwiseDenseNonIID

/-! ### 2. Non-i.i.d. Bousquet Concentration for Centered Empirical Suprema -/

section NonIIDBousquet

private lemma integral_sub_const_sq_le {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {f : α → ℝ} (hf_meas : Measurable f) {M : ℝ}
    (hbdd : ∀ a : α, |f a| ≤ M) :
    ∫ a, (f a - ∫ y, f y ∂ν) ^ 2 ∂ν ≤ ∫ a, f a ^ 2 ∂ν := by
  let c : ℝ := ∫ y, f y ∂ν
  have hf_int : Integrable f ν :=
    Integrable.of_bound hf_meas.aestronglyMeasurable M (ae_of_all _ fun a ↦ by simpa using hbdd a)
  have hf2_int : Integrable (fun a ↦ f a ^ 2) ν :=
    Integrable.of_bound (hf_meas.pow_const 2).aestronglyMeasurable (M ^ 2)
      (ae_of_all _ fun a ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hbdd a) 2)
  have h1 : Integrable (fun a ↦ f a ^ 2 - 2 * c * f a) ν := hf2_int.sub (hf_int.const_mul (2 * c))
  have hexp : ∀ a, (f a - c) ^ 2 = (f a ^ 2 - 2 * c * f a) + c ^ 2 := fun a ↦ by ring
  change ∫ a, (f a - c) ^ 2 ∂ν ≤ ∫ a, f a ^ 2 ∂ν
  simp_rw [hexp]
  rw [integral_add h1 (integrable_const (c ^ 2)), integral_sub hf2_int (hf_int.const_mul (2 * c)),
    integral_const_mul, integral_const, probReal_univ, one_smul]
  dsimp only [c]; nlinarith [sq_nonneg (∫ y, f y ∂ν)]

/-- **Non-i.i.d. Bousquet upper-tail inequality** for two-sided empirical discrepancy
`nonIIDSupDiscrepancy ℱ P` over a uniformly bounded measurable class admitting a countable
pointwise-dense subclass. -/
theorem measureReal_nonIIDSupDiscrepancy_ge_le_bousquet {α κ : Type*} [MeasurableSpace α]
    [Fintype κ] [Nonempty κ] (P : κ → Measure α) [∀ i, IsProbabilityMeasure (P i)]
    {ℱ : Set (α → ℝ)} (hne : ℱ.Nonempty) (hsep : HasCountablePointwiseDense ℱ)
    (hmeas : ∀ f ∈ ℱ, Measurable f) {M v : ℝ} (hM : 0 ≤ M) (hv : 0 ≤ v)
    (hbdd : ∀ f ∈ ℱ, ∀ a : α, |f a| ≤ M)
    (hvar : ∀ f ∈ ℱ, marginalMeanExpectation P (fun a ↦ (f a) ^ 2) ≤ v) {δ : ℝ}
    (hδ : 2 * ∫ x : κ → α, absEmpiricalRademacherComplexity ℱ x ∂Measure.pi P ≤ δ) :
    let N : ℝ := (Fintype.card κ : ℝ)
    let R_pop : ℝ := ∫ x : κ → α, absEmpiricalRademacherComplexity ℱ x ∂Measure.pi P
    (Measure.pi P).real {x : κ → α | δ ≤ nonIIDSupDiscrepancy ℱ P x} ≤
      Real.exp (-(N * (δ - 2 * R_pop) ^ 2 /
        (2 * (v + 8 * M * R_pop) + (4 / 3) * M * (δ - 2 * R_pop)))) := by
  intro N R_pop
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hR_nn : 0 ≤ R_pop := integral_nonneg fun x ↦ absEmpiricalRademacherComplexity_nonneg ℱ x
  rcases eq_or_lt_of_le (show 0 ≤ δ - 2 * R_pop by linarith) with ht0 | ht_pos
  · have hnum0 : N * (δ - 2 * R_pop) ^ 2 = 0 := by rw [← ht0]; ring
    rw [hnum0, zero_div, neg_zero, Real.exp_zero]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  rcases hM.eq_or_lt with rfl | hM_pos
  · have hzero : ∀ x : κ → α, nonIIDSupDiscrepancy ℱ P x = 0 := fun x ↦ by
      rw [nonIIDSupDiscrepancy_def]
      have himg : (fun f ↦ |empiricalExpectation x f - marginalMeanExpectation P f|) '' ℱ =
          {0} := by
        ext r; simp only [Set.mem_image, Set.mem_singleton_iff]
        refine ⟨?_, fun hr ↦ let ⟨f, hf⟩ := hne; ⟨f, hf, ?_⟩⟩
        · rintro ⟨f, hf, rfl⟩
          have hf0 : f = 0 := funext fun a ↦ abs_nonpos_iff.mp (hbdd f hf a)
          subst hf0; simp [empiricalExpectation_def, marginalMeanExpectation_def]
        · have hf0 : f = 0 := funext fun a ↦ abs_nonpos_iff.mp (hbdd f hf a)
          subst hf0; simp [empiricalExpectation_def, marginalMeanExpectation_def, hr]
      rw [himg, csSup_singleton]
    have hδ_pos : 0 < δ := by linarith
    have hempty : {x : κ → α | δ ≤ nonIIDSupDiscrepancy ℱ P x} = ∅ := by
      ext x; simp [hzero x, not_le.mpr hδ_pos]
    rw [hempty, measureReal_empty]
    exact (Real.exp_pos _).le
  let n : ℕ := Fintype.card κ
  let e : Fin n ≃ κ := (Fintype.equivFin κ).symm
  let P' : Fin n → Measure α := P ∘ e
  have : ∀ i : Fin n, IsProbabilityMeasure (P' i) := fun i ↦ ‹∀ k, IsProbabilityMeasure (P k)› (e i)
  have hmp_e : MeasurePreserving (fun (y : Fin n → α) (k : κ) ↦ y (e.symm k))
      (Measure.pi P') (Measure.pi P) := by
    refine ⟨measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (e.symm k),
      (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    rw [Measure.map_apply (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (e.symm k))
      (MeasurableSet.univ_pi hs)]
    have hpre : (fun (y : Fin n → α) (k : κ) ↦ y (e.symm k)) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun i : Fin n ↦ s (e i)) := by
      ext y; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
      exact ⟨fun h i ↦ by have hi := h (e i); rwa [Equiv.symm_apply_apply] at hi,
        fun h k ↦ by simpa [e.apply_symm_apply] using h (e.symm k)⟩
    rw [hpre, Measure.pi_pi]
    exact Equiv.prod_comp e (fun k ↦ P k (s k))
  have hdisc_comp : ∀ y : Fin n → α,
      nonIIDSupDiscrepancy ℱ P (fun k ↦ y (e.symm k)) = nonIIDSupDiscrepancy ℱ P' y := by
    intro y
    have hy : (fun k ↦ y (e.symm k)) ∘ e = y := funext fun i ↦ by simp
    conv_rhs => rw [← hy]
    rw [show P' = P ∘ e from rfl, nonIIDSupDiscrepancy_comp_equiv]
  have hrad_comp : ∀ y : Fin n → α,
      absEmpiricalRademacherComplexity ℱ (fun k ↦ y (e.symm k)) =
        absEmpiricalRademacherComplexity ℱ y := by
    intro y
    have hy : (fun k ↦ y (e.symm k)) ∘ e = y := funext fun i ↦ by simp
    conv_rhs => rw [← hy]
    exact (absEmpiricalRademacherComplexity_comp_equiv e ℱ _).symm
  have hR_pop_eq :
      R_pop = ∫ y : Fin n → α, absEmpiricalRademacherComplexity ℱ y ∂Measure.pi P' := by
    dsimp only [R_pop]
    rw [← hmp_e.map_eq, integral_map hmp_e.measurable.aemeasurable
      (measurable_absEmpiricalRademacherComplexity_of_pointwiseDense hsep hmeas
        hbdd).aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ hrad_comp)
  have hmeas_set : MeasurableSet {x : κ → α | δ ≤ nonIIDSupDiscrepancy ℱ P x} :=
    measurableSet_le measurable_const
      (measurable_nonIIDSupDiscrepancy_of_pointwiseDense P hsep hmeas hbdd)
  have hprob_eq : (Measure.pi P).real {x : κ → α | δ ≤ nonIIDSupDiscrepancy ℱ P x} =
      (Measure.pi P').real {y : Fin n → α | δ ≤ nonIIDSupDiscrepancy ℱ P' y} := by
    rw [← hmp_e.measureReal_preimage hmeas_set.nullMeasurableSet]
    congr 1; ext y; simp [hdisc_comp]
  rw [hprob_eq]
  have hsep_copy := hsep
  obtain ⟨ℱ₀, hsub, hcnt, hdense⟩ := hsep
  have hne₀ : ℱ₀.Nonempty := let ⟨f, hf⟩ := hne; let ⟨u, hu, _⟩ := hdense f hf; ⟨u 0, hu 0⟩
  obtain ⟨g, hg_eq⟩ := hcnt.exists_eq_range hne₀
  have hg_mem : ∀ j : ℕ, g j ∈ ℱ := fun j ↦ hsub (hg_eq ▸ Set.mem_range_self j)
  let S := Fin n × α
  let X : Fin n → (Fin n → α) → S := fun i y ↦ (i, y i)
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦ measurable_const.prodMk (measurable_pi_apply i)
  have hX_indep : iIndepFun X (Measure.pi P') :=
    (iIndepFun_pi fun _ ↦ aemeasurable_id).comp
      (fun i a ↦ (i, a)) (fun i ↦ measurable_const.prodMk measurable_id)
  let h : ℕ → S → ℝ := fun j p ↦ g j p.2 - ∫ z, g j z ∂(P' p.1)
  have hh_meas : ∀ j, Measurable (h j) := fun j ↦ by
    have hmean_meas : Measurable (fun i : Fin n ↦ ∫ z, g j z ∂(P' i)) := measurable_of_countable _
    exact ((hmeas (g j) (hg_mem j)).comp measurable_snd).sub (hmean_meas.comp measurable_fst)
  have hh_bound : ∀ j p, |h j p| ≤ 2 * M := fun j p ↦ by
    have hint_j : Integrable (g j) (P' p.1) :=
      Integrable.of_bound (hmeas (g j) (hg_mem j)).aestronglyMeasurable M
        (ae_of_all _ fun z ↦ (Real.norm_eq_abs _).trans_le (hbdd (g j) (hg_mem j) z))
    have hi : |∫ z, g j z ∂(P' p.1)| ≤ M := by
      calc |∫ z, g j z ∂(P' p.1)| ≤ ∫ z, |g j z| ∂(P' p.1) := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (g j)
        _ ≤ ∫ _ : α, M ∂(P' p.1) := integral_mono hint_j.abs (integrable_const M)
            (fun z ↦ hbdd (g j) (hg_mem j) z)
        _ = M := by simp
    dsimp only [h]; linarith [abs_sub (g j p.2) (∫ z, g j z ∂(P' p.1)), hbdd (g j) (hg_mem j) p.2]
  have hh_mean : ∀ j i, ∫ y, h j (X i y) ∂Measure.pi P' = 0 := fun j i ↦ by
    have hmp_i := (measurePreserving_eval P' i).map_eq
    let c : ℝ := ∫ z, g j z ∂(P' i)
    have hf_sub_meas : Measurable (fun a : α ↦ g j a - c) :=
      (hmeas (g j) (hg_mem j)).sub measurable_const
    have hcomp : ∫ y, h j (X i y) ∂Measure.pi P' = ∫ a, (g j a - c) ∂(P' i) := by
      rw [← hmp_i,
        integral_map (measurable_pi_apply i).aemeasurable hf_sub_meas.aestronglyMeasurable]
    have hint_j : Integrable (g j) (P' i) :=
      Integrable.of_bound (hmeas (g j) (hg_mem j)).aestronglyMeasurable M
        (ae_of_all _ fun z ↦ (Real.norm_eq_abs _).trans_le (hbdd (g j) (hg_mem j) z))
    rw [hcomp, integral_sub hint_j (integrable_const _), integral_const, probReal_univ, one_smul]
    dsimp only [c]; exact sub_self _
  let Z : (Fin n → α) → ℝ := fun y ↦ ⨆ j : ℕ, |∑ i : Fin n, h j (X i y)|
  let σsq : ℝ := ⨆ j : ℕ, ∑ i : Fin n, ∫ y, (h j (X i y)) ^ 2 ∂Measure.pi P'
  have hZ_eq : ∀ y : Fin n → α, Z y = N * nonIIDSupDiscrepancy ℱ P' y := fun y ↦ by
    have hN_card : N = (Fintype.card (Fin n) : ℝ) := by simp [N, n]
    rw [nonIIDSupDiscrepancy_eq_of_pointwiseDense P' hsub hmeas hbdd hdense y, hN_card,
      card_mul_nonIIDSupDiscrepancy, hg_eq, ← Set.range_comp]
    dsimp only [Z]; congr 1; ext j
    simp only [Function.comp_apply, h, X, Finset.sum_sub_distrib]
  have hσ_le : σsq ≤ N * v := by
    refine ciSup_le fun j ↦ ?_
    have hterm : ∀ i : Fin n, ∫ y, (h j (X i y)) ^ 2 ∂Measure.pi P' ≤
        ∫ a, (g j a) ^ 2 ∂(P' i) := fun i ↦ by
      have hmp_i := (measurePreserving_eval P' i).map_eq
      let c : ℝ := ∫ z, g j z ∂(P' i)
      have hf2_meas : Measurable (fun a : α ↦ (g j a - c) ^ 2) :=
        ((hmeas (g j) (hg_mem j)).sub measurable_const).pow_const 2
      have hcomp : ∫ y, (h j (X i y)) ^ 2 ∂Measure.pi P' = ∫ a, (g j a - c) ^ 2 ∂(P' i) := by
        conv_rhs => rw [← hmp_i]
        rw [integral_map (measurable_pi_apply i).aemeasurable hf2_meas.aestronglyMeasurable]
      rw [hcomp]
      exact integral_sub_const_sq_le (P' i) (hmeas (g j) (hg_mem j)) (hbdd (g j) (hg_mem j))
    calc ∑ i : Fin n, ∫ y, (h j (X i y)) ^ 2 ∂Measure.pi P'
        ≤ ∑ i : Fin n, ∫ a, (g j a) ^ 2 ∂(P' i) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = N * marginalMeanExpectation P' (fun a ↦ (g j a) ^ 2) := by
          rw [marginalMeanExpectation_def]
          have hcard_eq : (Fintype.card (Fin n) : ℝ) = N := by simp [N, n]
          rw [hcard_eq, ← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul]
      _ = N * marginalMeanExpectation P (fun a ↦ (g j a) ^ 2) := by
          rw [marginalMeanExpectation_comp_equiv]
      _ ≤ N * v := mul_le_mul_of_nonneg_left (hvar (g j) (hg_mem j)) hN_pos.le
  have hEZ_le : ∫ y, Z y ∂Measure.pi P' ≤ 2 * N * R_pop := by
    simp_rw [hZ_eq]; rw [integral_const_mul, hR_pop_eq]
    have hsym :=
      integral_nonIIDSupDiscrepancy_le_two_mul_of_pointwiseDense P' hsep_copy hmeas hM_pos.le hbdd
    nlinarith [hsym, hN_pos.le]
  have hEZ_nn : 0 ≤ ∫ y', Z y' ∂Measure.pi P' :=
    integral_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _
  have hσ_nn : 0 ≤ σsq :=
    Real.iSup_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  let t : ℝ := N * (δ - 2 * R_pop)
  have ht_nn : 0 ≤ t := by positivity
  have hbousq := measureReal_iSup_abs_sum_ge_le_bousquet hX_meas hX_indep hh_meas
    (by positivity : 0 ≤ 2 * M) hh_bound hh_mean ht_nn
  dsimp only at hbousq
  have hsub_ev : {y : Fin n → α | δ ≤ nonIIDSupDiscrepancy ℱ P' y} ⊆
      {y : Fin n → α | ∫ y', Z y' ∂Measure.pi P' + t ≤ Z y} := fun y hy ↦ by
    change ∫ y', Z y' ∂Measure.pi P' + t ≤ Z y; rw [hZ_eq y]
    have hyN : N * δ ≤ N * nonIIDSupDiscrepancy ℱ P' y := mul_le_mul_of_nonneg_left hy hN_pos.le
    dsimp only [t]; linarith
  refine (measureReal_mono hsub_ev).trans (hbousq.trans (Real.exp_le_exp.mpr (neg_le_neg ?_)))
  have ht_pos' : 0 < t := mul_pos hN_pos ht_pos
  have hden_pos : 0 < 2 * (σsq + 2 * (2 * M) * ∫ y', Z y' ∂Measure.pi P') +
      (2 / 3) * (2 * M) * t := by
    have hterm1 : 0 ≤ 2 * (σsq + 2 * (2 * M) * ∫ y', Z y' ∂Measure.pi P') :=
      mul_nonneg (by positivity) (add_nonneg hσ_nn (mul_nonneg (by positivity) hEZ_nn))
    have hterm2 : 0 < (2 / 3) * (2 * M) * t := by positivity
    linarith
  have hden_le : 2 * (σsq + 2 * (2 * M) * ∫ y', Z y' ∂Measure.pi P') + (2 / 3) * (2 * M) * t ≤
      N * (2 * (v + 8 * M * R_pop) + (4 / 3) * M * (δ - 2 * R_pop)) := by
    dsimp only [t]; nlinarith [hσ_le, hEZ_le]
  calc N * (δ - 2 * R_pop) ^ 2 /
        (2 * (v + 8 * M * R_pop) + (4 / 3) * M * (δ - 2 * R_pop))
      = t ^ 2 / (N * (2 * (v + 8 * M * R_pop) + (4 / 3) * M * (δ - 2 * R_pop))) := by
        dsimp only [t]; field_simp [hN_pos.ne']
    _ ≤ t ^ 2 / (2 * (σsq + 2 * (2 * M) * ∫ y', Z y' ∂Measure.pi P') + (2 / 3) * (2 * M) * t) :=
        div_le_div_of_nonneg_left (sq_nonneg t) hden_pos hden_le

/-- **Non-i.i.d. Bousquet upper-tail inequality** for one-sided empirical excess
`nonIIDSupExcess ℱ P` over a uniformly bounded measurable class admitting a countable
pointwise-dense subclass. -/
theorem measureReal_nonIIDSupExcess_ge_le_bousquet {α κ : Type*} [MeasurableSpace α]
    [Fintype κ] [Nonempty κ] (P : κ → Measure α) [∀ i, IsProbabilityMeasure (P i)]
    {ℱ : Set (α → ℝ)} (hne : ℱ.Nonempty) (hsep : HasCountablePointwiseDense ℱ)
    (hmeas : ∀ f ∈ ℱ, Measurable f) {M v : ℝ} (hM : 0 ≤ M) (hv : 0 ≤ v)
    (hbdd : ∀ f ∈ ℱ, ∀ a : α, |f a| ≤ M)
    (hvar : ∀ f ∈ ℱ, marginalMeanExpectation P (fun a ↦ (f a) ^ 2) ≤ v) {δ : ℝ}
    (hδ : 2 * ∫ x : κ → α, absEmpiricalRademacherComplexity ℱ x ∂Measure.pi P ≤ δ) :
    let N : ℝ := (Fintype.card κ : ℝ)
    let R_pop : ℝ := ∫ x : κ → α, absEmpiricalRademacherComplexity ℱ x ∂Measure.pi P
    (Measure.pi P).real {x : κ → α | δ ≤ nonIIDSupExcess ℱ P x} ≤
      Real.exp (-(N * (δ - 2 * R_pop) ^ 2 /
        (2 * (v + 8 * M * R_pop) + (4 / 3) * M * (δ - 2 * R_pop)))) := by
  have hsub : {x : κ → α | δ ≤ nonIIDSupExcess ℱ P x} ⊆
      {x : κ → α | δ ≤ nonIIDSupDiscrepancy ℱ P x} := fun x hx ↦
    hx.trans (nonIIDSupExcess_le_nonIIDSupDiscrepancy hne
      ⟨2 * M, fun _ ⟨g, hg, h⟩ ↦ h ▸ abs_emp_sub_marginalMean_le_two_mul P hM (hmeas g hg)
        (hbdd g hg) x⟩)
  exact (measureReal_mono hsub).trans
    (measureReal_nonIIDSupDiscrepancy_ge_le_bousquet P hne hsep hmeas hM hv hbdd hvar hδ)

/-- Simplified Bernstein–Bousquet upper-tail bound for `nonIIDSupDiscrepancy ℱ P` in the
regime $4 \mathbb{E}[\widehat{\mathfrak{R}}_X^{\mathrm{abs}}(\mathcal{F})] \le \delta$. -/
theorem measureReal_nonIIDSupDiscrepancy_ge_le_of_four_mul_rademacher_le {α κ : Type*}
    [MeasurableSpace α] [Fintype κ] [Nonempty κ] (P : κ → Measure α)
    [∀ i, IsProbabilityMeasure (P i)] {ℱ : Set (α → ℝ)} (hne : ℱ.Nonempty)
    (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f) {M v : ℝ}
    (hM : 0 ≤ M) (hv : 0 ≤ v) (hbdd : ∀ f ∈ ℱ, ∀ a : α, |f a| ≤ M)
    (hvar : ∀ f ∈ ℱ, marginalMeanExpectation P (fun a ↦ (f a) ^ 2) ≤ v) {δ : ℝ}
    (hδ_pos : 0 < δ)
    (hδ : 4 * ∫ x : κ → α, absEmpiricalRademacherComplexity ℱ x ∂Measure.pi P ≤ δ) :
    (Measure.pi P).real {x : κ → α | δ ≤ nonIIDSupDiscrepancy ℱ P x} ≤
      Real.exp (-((Fintype.card κ : ℝ) * δ ^ 2 / (8 * v + 22 * M * δ))) := by
  rcases eq_or_lt_of_le (show 0 ≤ 8 * v + 22 * M * δ by positivity) with hden0 | hden_pos_out
  · rw [← hden0, div_zero, neg_zero, Real.exp_zero]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  let N : ℝ := (Fintype.card κ : ℝ)
  let R_pop : ℝ := ∫ x : κ → α, absEmpiricalRademacherComplexity ℱ x ∂Measure.pi P
  have hR_nn : 0 ≤ R_pop := integral_nonneg fun x ↦ absEmpiricalRademacherComplexity_nonneg ℱ x
  have h2R : 2 * R_pop ≤ δ := by dsimp only [R_pop]; linarith
  have hb := measureReal_nonIIDSupDiscrepancy_ge_le_bousquet P hne hsep hmeas hM hv hbdd hvar h2R
  dsimp only at hb
  refine hb.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hhalf : δ / 2 ≤ δ - 2 * R_pop := by dsimp only [R_pop]; linarith
  have hnum : N * (δ ^ 2 / 4) ≤ N * (δ - 2 * R_pop) ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ hN_pos.le
    calc δ ^ 2 / 4 = (δ / 2) ^ 2 := by ring
      _ ≤ (δ - 2 * R_pop) ^ 2 := pow_le_pow_left₀ (by positivity) hhalf 2
  have h1 : 4 * R_pop ≤ δ := hδ
  have h2 : δ - 2 * R_pop ≤ δ := by linarith
  have h3 : 0 ≤ M * R_pop := mul_nonneg hM hR_nn
  have h4 : 0 ≤ M * δ := mul_nonneg hM hδ_pos.le
  have hden_pos : 0 < 2 * (v + 8 * M * R_pop) + (4 / 3) * M * (δ - 2 * R_pop) := by
    rcases hv.eq_or_lt with rfl | hv_pos
    · have hM_pos : 0 < M := by
        by_contra hle
        have hM0 : M = 0 := le_antisymm (not_lt.mp hle) hM
        rw [hM0] at hden_pos_out; linarith
      have hsub_pos : 0 < δ - 2 * R_pop := by linarith
      positivity
    · positivity
  have hden_le : 2 * (v + 8 * M * R_pop) + (4 / 3) * M * (δ - 2 * R_pop) ≤
      (8 * v + 22 * M * δ) / 4 := by
    have hmul : 4 * (2 * (v + 8 * M * R_pop) + (4 / 3) * M * (δ - 2 * R_pop)) ≤
        8 * v + 22 * M * δ := by
      have hMR : 4 * (M * R_pop) ≤ M * δ := by
        calc 4 * (M * R_pop) = M * (4 * R_pop) := by ring
          _ ≤ M * δ := mul_le_mul_of_nonneg_left h1 hM
      have hMsub : M * (δ - 2 * R_pop) ≤ M * δ := mul_le_mul_of_nonneg_left h2 hM
      linarith
    linarith
  calc N * δ ^ 2 / (8 * v + 22 * M * δ)
      = (N * (δ ^ 2 / 4)) / ((8 * v + 22 * M * δ) / 4) := by field_simp
    _ ≤ (N * (δ - 2 * R_pop) ^ 2) /
          (2 * (v + 8 * M * R_pop) + (4 / 3) * M * (δ - 2 * R_pop)) :=
        div_le_div₀ (by positivity) hnum hden_pos hden_le

/-- Simplified Bernstein–Bousquet upper-tail bound for `nonIIDSupExcess ℱ P` in the
regime $4 \mathbb{E}[\widehat{\mathfrak{R}}_X^{\mathrm{abs}}(\mathcal{F})] \le \delta$. -/
theorem measureReal_nonIIDSupExcess_ge_le_of_four_mul_rademacher_le {α κ : Type*}
    [MeasurableSpace α] [Fintype κ] [Nonempty κ] (P : κ → Measure α)
    [∀ i, IsProbabilityMeasure (P i)] {ℱ : Set (α → ℝ)} (hne : ℱ.Nonempty)
    (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f) {M v : ℝ}
    (hM : 0 ≤ M) (hv : 0 ≤ v) (hbdd : ∀ f ∈ ℱ, ∀ a : α, |f a| ≤ M)
    (hvar : ∀ f ∈ ℱ, marginalMeanExpectation P (fun a ↦ (f a) ^ 2) ≤ v) {δ : ℝ}
    (hδ_pos : 0 < δ)
    (hδ : 4 * ∫ x : κ → α, absEmpiricalRademacherComplexity ℱ x ∂Measure.pi P ≤ δ) :
    (Measure.pi P).real {x : κ → α | δ ≤ nonIIDSupExcess ℱ P x} ≤
      Real.exp (-((Fintype.card κ : ℝ) * δ ^ 2 / (8 * v + 22 * M * δ))) := by
  have hsub : {x : κ → α | δ ≤ nonIIDSupExcess ℱ P x} ⊆
      {x : κ → α | δ ≤ nonIIDSupDiscrepancy ℱ P x} := fun x hx ↦
    hx.trans (nonIIDSupExcess_le_nonIIDSupDiscrepancy hne
      ⟨2 * M, fun _ ⟨g, hg, h⟩ ↦ h ▸ abs_emp_sub_marginalMean_le_two_mul P hM (hmeas g hg)
        (hbdd g hg) x⟩)
  exact (measureReal_mono hsub).trans
    (measureReal_nonIIDSupDiscrepancy_ge_le_of_four_mul_rademacher_le P hne hsep hmeas hM hv
      hbdd hvar hδ_pos hδ)

end NonIIDBousquet

end ProbabilityTheory
