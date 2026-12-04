module

public import PaperLib.Probability.RandomMatrixUniversality.GoeEigenvaluePfaffian.TridiagonalLaw
public import PaperLib.Probability.RandomMatrixUniversality.SpectralMomentMap

/-!
# Exact Joint Eigenvalue Density of the Real Symmetric GOE

Pure-proof under standard Lean axioms of the exact joint eigenvalue density of the `N × N`
Gaussian Orthogonal Ensemble
(`ProbabilityTheory.unscaledGoeMatrix N` and `TauCeti.Probability.gaussianEnsemble 1 N` under
`ProbabilityTheory.gaussianMatrixMeasure N`), obtained via the Dumitriu--Edelman `β = 1`
tridiagonal reduction (`GoeEigenvaluePfaffian.TridiagonalLaw`) and the moment-map Jacobian change
of variables (`TridiagonalMomentMap` and `SpectralMomentMap`).

## Main declarations

* `ProbabilityTheory.goeRescaledWeight`, `ProbabilityTheory.goeRescaledWeight_def`,
  `ProbabilityTheory.goeRescaledSymmWeight`, `ProbabilityTheory.goeRescaledSymmWeight_def`,
  `ProbabilityTheory.goeRescaledNormConst`, `ProbabilityTheory.goeRescaledNormConst_def`,
  `ProbabilityTheory.goeRescaledOrderedDensity`, `ProbabilityTheory.goeRescaledOrderedDensity_def`:
  ordered and symmetric Hermite-rescaled GOE eigenvalue weights and normalized ordered density for
  `x_i = λ_i / √2 = √(N / 2) μ_i`.
* `ProbabilityTheory.integrableOn_goeRescaledWeight`,
  `ProbabilityTheory.setIntegral_goeRescaledWeight_pos`, and
  `ProbabilityTheory.goeRescaledNormConst_pos`: Lebesgue integrability and strict positivity of the
  ordered GOE partition function and normalization constant for `N ≥ 1`.
* `ProbabilityTheory.map_rescaled_eigenvalues₀_unscaledGoeMatrix_eq_withDensity` and
  `ProbabilityTheory.map_rescaled_eigenvalues₀_gaussianEnsemble_one_eq_withDensity`: exact ordered
  joint eigenvalue pushforward laws on the open Weyl chamber `{x : Fin N → ℝ | StrictAnti x}`.
* `ProbabilityTheory.integrable_goeRescaledSymmWeight`,
  `ProbabilityTheory.integral_goeRescaledSymmWeight_eq`, and
  `ProbabilityTheory.integral_goeRescaledSymmWeight_pos`: Lebesgue integrability of the symmetric
  weight on `ℝ^N`, its `N!`-fold relation to the Weyl-chamber integral, and strict positivity of
  the full-space partition function.
* `ProbabilityTheory.lintegral_goe_rescaled_symm_eq`,
  `ProbabilityTheory.integral_goe_rescaled_symm_eq`, and
  `ProbabilityTheory.integral_goe_rescaled_prod_eq`: Weyl-chamber symmetrization for nonnegative,
  signed bounded measurable, and multiplicative-product GOE eigenvalue observables.

## Source correspondence

Companion `β = 1` Dumitriu--Edelman joint eigenvalue density and symmetrization module to
`PaperLib.Probability.RandomMatrixUniversality.GueEigenvalueDensity`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Matrix ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Ordered and symmetric Hermite-rescaled GOE weights and normalization constant -/

/-- Unnormalized ordered Hermite-rescaled GOE eigenvalue weight
`exp (-(∑ i, x i ^ 2) / 2) * tmVdmProd x` on `{x : Fin N → ℝ | StrictAnti x}`. -/
def goeRescaledWeight {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  Real.exp (-(∑ i : Fin N, x i ^ 2) / 2) * tmVdmProd x

/-- Definitional expansion of `ProbabilityTheory.goeRescaledWeight`. -/
theorem goeRescaledWeight_def {N : ℕ} (x : Fin N → ℝ) :
    goeRescaledWeight x = Real.exp (-(∑ i : Fin N, x i ^ 2) / 2) * tmVdmProd x := by rfl

/-- `goeRescaledWeight x` is strictly positive whenever `x` is strictly decreasing. -/
theorem goeRescaledWeight_pos_of_strictAnti {N : ℕ} {x : Fin N → ℝ} (hx : StrictAnti x) :
    0 < goeRescaledWeight x := by
  rw [goeRescaledWeight_def]
  exact mul_pos (Real.exp_pos _) (vandermondeProd_pos_of_strictAnti hx)

/-- `goeRescaledWeight` is Borel measurable on `Fin N → ℝ`. -/
@[fun_prop]
theorem measurable_goeRescaledWeight (N : ℕ) :
    Measurable (goeRescaledWeight (N := N)) := by
  unfold goeRescaledWeight
  exact (Real.continuous_exp.measurable.comp
    (((Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_pi_apply i).pow_const 2).neg).div_const 2)).mul
    (continuous_tm_vdmProd N).measurable

/-- `goeRescaledWeight` on `Fin 0 → ℝ` equals `1`. -/
@[simp, grind =]
theorem goeRescaledWeight_zero_card (x : Fin 0 → ℝ) : goeRescaledWeight x = 1 := by
  simp [goeRescaledWeight]

/-- `goeRescaledWeight` on `Fin 1 → ℝ` equals the standard Gaussian factor `exp (- x 0 ^ 2 / 2)`. -/
@[simp, grind =]
theorem goeRescaledWeight_one_card (x : Fin 1 → ℝ) :
    goeRescaledWeight x = Real.exp (-x 0 ^ 2 / 2) := by
  simp [goeRescaledWeight]

/-- Unnormalized symmetric Hermite-rescaled GOE eigenvalue weight
`exp (-(∑ i, x i ^ 2) / 2) * ∏ i, ∏ j ∈ Finset.Ioi i, |x j - x i|` on `ℝ^N`. -/
def goeRescaledSymmWeight {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  Real.exp (-(∑ i : Fin N, x i ^ 2) / 2) * ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x j - x i|

/-- Definitional expansion of `ProbabilityTheory.goeRescaledSymmWeight`. -/
theorem goeRescaledSymmWeight_def {N : ℕ} (x : Fin N → ℝ) :
    goeRescaledSymmWeight x =
      Real.exp (-(∑ i : Fin N, x i ^ 2) / 2) *
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x j - x i| := by
  rfl

/-- `goeRescaledSymmWeight` on `Fin 0 → ℝ` equals `1`. -/
@[simp, grind =]
theorem goeRescaledSymmWeight_zero_card (x : Fin 0 → ℝ) : goeRescaledSymmWeight x = 1 := by
  simp [goeRescaledSymmWeight]

/-- `goeRescaledSymmWeight` on `Fin 1 → ℝ` equals `exp (- x 0 ^ 2 / 2)`. -/
@[simp, grind =]
theorem goeRescaledSymmWeight_one_card (x : Fin 1 → ℝ) :
    goeRescaledSymmWeight x = Real.exp (-x 0 ^ 2 / 2) := by
  simp [goeRescaledSymmWeight]

private lemma goeRescaledSymmWeight_eq_abs_tmVdmProd {N : ℕ} (x : Fin N → ℝ) :
    goeRescaledSymmWeight x = Real.exp (-(∑ i : Fin N, x i ^ 2) / 2) * |tmVdmProd x| := by
  rw [goeRescaledSymmWeight_def, vandermondeProd_eq_prod_Ioi, Finset.abs_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.abs_prod]
  exact Finset.prod_congr rfl fun j _ ↦ abs_sub_comm (x j) (x i)

/-- `goeRescaledSymmWeight x` is nonnegative for every `x : Fin N → ℝ`. -/
theorem goeRescaledSymmWeight_nonneg {N : ℕ} (x : Fin N → ℝ) :
    0 ≤ goeRescaledSymmWeight x := by
  rw [goeRescaledSymmWeight_eq_abs_tmVdmProd]
  exact mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)

/-- On `{x | StrictAnti x}`, `goeRescaledSymmWeight x` equals `goeRescaledWeight x`. -/
theorem goeRescaledSymmWeight_eq_weight_of_strictAnti {N : ℕ} {x : Fin N → ℝ}
    (hx : StrictAnti x) :
    goeRescaledSymmWeight x = goeRescaledWeight x := by
  rw [goeRescaledSymmWeight_eq_abs_tmVdmProd, goeRescaledWeight_def,
    abs_of_pos (vandermondeProd_pos_of_strictAnti hx)]

/-- `goeRescaledSymmWeight` is invariant under coordinate permutations `σ : Equiv.Perm (Fin N)`. -/
@[simp]
theorem goeRescaledSymmWeight_comp_perm {N : ℕ} (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) :
    goeRescaledSymmWeight (x ∘ σ) = goeRescaledSymmWeight x := by
  rw [goeRescaledSymmWeight_eq_abs_tmVdmProd, goeRescaledSymmWeight_eq_abs_tmVdmProd]
  have hsum : ∑ i : Fin N, (x ∘ σ) i ^ 2 = ∑ i : Fin N, x i ^ 2 :=
    Equiv.sum_comp σ (fun i : Fin N ↦ x i ^ 2)
  rw [hsum]
  congr 1
  have hsq : |tmVdmProd (x ∘ σ)| ^ 2 = |tmVdmProd x| ^ 2 := by
    rw [sq_abs, sq_abs, vandermondeProd_comp_perm_sq]
  have h := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq (abs_nonneg _)] at h

/-- `goeRescaledSymmWeight` is Borel measurable on `Fin N → ℝ`. -/
@[fun_prop]
theorem measurable_goeRescaledSymmWeight (N : ℕ) :
    Measurable (goeRescaledSymmWeight (N := N)) := by
  have heq : goeRescaledSymmWeight (N := N) =
      fun x ↦ Real.exp (-(∑ i : Fin N, x i ^ 2) / 2) * |tmVdmProd x| :=
    funext goeRescaledSymmWeight_eq_abs_tmVdmProd
  rw [heq]
  exact (Real.continuous_exp.measurable.comp
    (((Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_pi_apply i).pow_const 2).neg).div_const 2)).mul
    (continuous_abs.measurable.comp (continuous_tm_vdmProd N).measurable)

/-- Inverse Weyl-chamber partition function normalizing `goeRescaledWeight` on
`{x : Fin N → ℝ | StrictAnti x}`. -/
def goeRescaledNormConst (N : ℕ) : ℝ :=
  (∫ x in {x : Fin N → ℝ | StrictAnti x}, goeRescaledWeight x ∂volume)⁻¹

/-- Definitional expansion of `ProbabilityTheory.goeRescaledNormConst`. -/
theorem goeRescaledNormConst_def (N : ℕ) :
    goeRescaledNormConst N =
      (∫ x in {x : Fin N → ℝ | StrictAnti x}, goeRescaledWeight x ∂volume)⁻¹ := by rfl

/-- Normalized ordered Hermite-rescaled GOE eigenvalue density on
`{x : Fin N → ℝ | StrictAnti x}`. -/
def goeRescaledOrderedDensity (N : ℕ) (x : Fin N → ℝ) : ℝ :=
  goeRescaledNormConst N * goeRescaledWeight x

/-- Definitional expansion of `ProbabilityTheory.goeRescaledOrderedDensity`. -/
theorem goeRescaledOrderedDensity_def (N : ℕ) (x : Fin N → ℝ) :
    goeRescaledOrderedDensity N x = goeRescaledNormConst N * goeRescaledWeight x := by rfl

/-- `goeRescaledOrderedDensity 0` equals `goeRescaledNormConst 0`. -/
@[simp, grind =]
theorem goeRescaledOrderedDensity_zero_card (x : Fin 0 → ℝ) :
    goeRescaledOrderedDensity 0 x = goeRescaledNormConst 0 := by
  simp [goeRescaledOrderedDensity]

/-- `goeRescaledOrderedDensity N` is Borel measurable on `Fin N → ℝ`. -/
@[fun_prop]
theorem measurable_goeRescaledOrderedDensity (N : ℕ) :
    Measurable (goeRescaledOrderedDensity N) :=
  measurable_const.mul (measurable_goeRescaledWeight N)

/-! ### Packed Lebesgue density of `goeTridiagMeasure` -/

private lemma measurableSet_strictAnti (n : ℕ) :
    MeasurableSet {x : Fin n → ℝ | StrictAnti x} := by
  have hEq : {x : Fin n → ℝ | StrictAnti x} =
      ⋂ i : Fin n, ⋂ j : Fin n, if i < j then {x | x j < x i} else Set.univ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h i j ↦ by split_ifs with hij; exacts [h hij, Set.mem_univ _],
      fun h i j hij ↦ by simpa [hij] using h i j⟩
  rw [hEq]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
  split_ifs
  · exact measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)
  · exact MeasurableSet.univ

private lemma lintegral_fin_prod {n : ℕ} (g : Fin n → ℝ → ℝ≥0∞)
    (hg : ∀ i, Measurable (g i)) :
    ∫⁻ x : Fin n → ℝ, ∏ i : Fin n, g i (x i) ∂volume =
      ∏ i : Fin n, ∫⁻ t : ℝ, g i t ∂volume := by
  induction n with
  | zero =>
    change ∫⁻ _ : Fin 0 → ℝ, (1 : ℝ≥0∞) ∂(Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) = 1
    simp
  | succ n ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
    have hmp : MeasurePreserving e volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
    have hcomp : ∫⁻ x : Fin (n + 1) → ℝ, ∏ i : Fin (n + 1), g i (x i) ∂volume =
        ∫⁻ p : ℝ × (Fin n → ℝ), g 0 p.1 * ∏ j : Fin n, g j.succ (p.2 j) ∂volume := by
      rw [← hmp.lintegral_comp_emb e.measurableEmbedding]
      exact lintegral_congr fun p ↦ by simp [e, Fin.prod_univ_succ]
    rw [hcomp]
    have hmeas_tail : Measurable (fun y : Fin n → ℝ ↦ ∏ j : Fin n, g j.succ (y j)) :=
      Finset.measurable_prod Finset.univ fun (j : Fin n) _ ↦
        (hg j.succ).comp (measurable_pi_apply j)
    have hprod_mul := lintegral_prod_mul (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (Fin n → ℝ))) (hg 0).aemeasurable hmeas_tail.aemeasurable
    change ∫⁻ p : ℝ × (Fin n → ℝ), g 0 p.1 * ∏ j : Fin n, g j.succ (p.2 j)
        ∂(volume.prod volume) = _
    rw [hprod_mul, ih (fun j ↦ g j.succ) (fun j ↦ hg j.succ), Fin.prod_univ_succ]

private lemma pi_withDensity_eq_withDensity_prod {n : ℕ} (f : Fin n → ℝ → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i))
    (hprob : ∀ i, IsProbabilityMeasure (volume.withDensity (f i))) :
    Measure.pi (fun i ↦ volume.withDensity (f i)) =
      volume.withDensity (fun x : Fin n → ℝ ↦ ∏ i : Fin n, f i (x i)) := by
  refine Measure.pi_eq (μ := fun i ↦ volume.withDensity (f i)) fun s hs ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind : ∀ x : Fin n → ℝ,
      (Set.univ.pi s).indicator (fun y ↦ ∏ i : Fin n, f i (y i)) x =
        ∏ i : Fin n, (s i).indicator (f i) (x i) := fun x ↦ by
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
      rcases hx with ⟨i₀, hi₀⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
  simp_rw [hind]
  rw [lintegral_fin_prod (fun i ↦ (s i).indicator (f i)) fun i ↦ (hf i).indicator (hs i)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [lintegral_indicator (hs i), withDensity_apply _ (hs i)]

private def goeTriConst (m : ℕ) : ℝ :=
  ((Real.sqrt (2 * Real.pi * 2))⁻¹) ^ (m + 1) *
    ∏ j : Fin m, ((2 : ℝ) ^ (1 - ((m - j.1 : ℕ) : ℝ) / 2) /
      Real.Gamma (((m - j.1 : ℕ) : ℝ) / 2))

private lemma goeTriConst_pos (m : ℕ) : 0 < goeTriConst m := by
  unfold goeTriConst
  refine mul_pos (pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) _) ?_
  refine Finset.prod_pos fun j _ ↦ div_pos (Real.rpow_pos_of_pos two_pos _) ?_
  refine Real.Gamma_pos_of_pos ?_
  have : 0 < m - j.1 := Nat.sub_pos_of_lt j.2
  positivity

private def goeTridiagDensityReal (m : ℕ) (v : Fin (2 * m + 1) → ℝ) : ℝ :=
  let a := ((packTri m).symm v).1
  let b := ((packTri m).symm v).2
  goeTriConst m * (∏ j : Fin m, b j ^ (m - j.1 - 1)) *
    Real.exp (-((∑ i : Fin (m + 1), a i ^ 2) + 2 * ∑ j : Fin m, b j ^ 2) / 4)

private lemma prod_gaussian_chi_eq_goeTridiagDensityReal (m : ℕ) {v : Fin (2 * m + 1) → ℝ}
    (hv : v ∈ triDomain m) :
    (∏ i : Fin (m + 1), gaussianPDFReal 0 2 (((packTri m).symm v).1 i)) *
      (∏ j : Fin m, chiPDFReal ((m - j.1 : ℕ) : ℝ) 1 (((packTri m).symm v).2 j)) =
      goeTridiagDensityReal m v := by
  set a := ((packTri m).symm v).1
  set b := ((packTri m).symm v).2
  have hb : ∀ j : Fin m, 0 < b j := mem_triDomain.mp hv
  have hgauss : ∏ i : Fin (m + 1), gaussianPDFReal 0 2 (a i) =
      ((Real.sqrt (2 * Real.pi * 2))⁻¹) ^ (m + 1) *
        Real.exp (-(∑ i : Fin (m + 1), a i ^ 2) / 4) := by
    have hterm (i : Fin (m + 1)) :
        gaussianPDFReal 0 2 (a i) =
          (Real.sqrt (2 * Real.pi * 2))⁻¹ * Real.exp (-(a i ^ 2) / 4) := by
      rw [gaussianPDFReal_def]
      simp only [NNReal.coe_ofNat, sub_zero]
      congr 2; ring
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, ← Finset.sum_div, ← Finset.sum_neg_distrib]
  have hchi : ∏ j : Fin m, chiPDFReal ((m - j.1 : ℕ) : ℝ) 1 (b j) =
      (∏ j : Fin m, ((2 : ℝ) ^ (1 - ((m - j.1 : ℕ) : ℝ) / 2) /
        Real.Gamma (((m - j.1 : ℕ) : ℝ) / 2))) *
        (∏ j : Fin m, b j ^ (m - j.1 - 1)) * Real.exp (-(∑ j : Fin m, b j ^ 2) / 2) := by
    have hterm (j : Fin m) :
        chiPDFReal ((m - j.1 : ℕ) : ℝ) 1 (b j) =
          ((2 : ℝ) ^ (1 - ((m - j.1 : ℕ) : ℝ) / 2) / Real.Gamma (((m - j.1 : ℕ) : ℝ) / 2)) *
            b j ^ (m - j.1 - 1) * Real.exp (-(b j ^ 2) / 2) := by
      have hk_pos : (0 : ℝ) < ((m - j.1 : ℕ) : ℝ) := by
        have : 0 < m - j.1 := Nat.sub_pos_of_lt j.2; positivity
      rw [chiPDFReal_of_pos hk_pos zero_lt_one (hb j)]
      simp only [div_one]
      have hrpow : b j ^ (((m - j.1 : ℕ) : ℝ) - 1) = b j ^ (m - j.1 - 1) := by
        rw [← Real.rpow_natCast]
        congr 1
        have h1 : 1 ≤ m - j.1 := by omega
        rw [Nat.cast_sub h1, Nat.cast_one]
      rw [hrpow]
    simp_rw [hterm, Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.sum_div,
      ← Finset.sum_neg_distrib]
  rw [hgauss, hchi]
  unfold goeTridiagDensityReal goeTriConst
  dsimp only [a, b]
  have hexp : Real.exp (-(∑ i : Fin (m + 1), a i ^ 2) / 4) *
        Real.exp (-(∑ j : Fin m, b j ^ 2) / 2) =
      Real.exp (-((∑ i : Fin (m + 1), a i ^ 2) + 2 * ∑ j : Fin m, b j ^ 2) / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ((Real.sqrt (2 * Real.pi * 2))⁻¹) ^ (m + 1) *
        Real.exp (-(∑ i : Fin (m + 1), a i ^ 2) / 4) *
        ((∏ j : Fin m, ((2 : ℝ) ^ (1 - ((m - j.1 : ℕ) : ℝ) / 2) /
          Real.Gamma (((m - j.1 : ℕ) : ℝ) / 2))) *
          (∏ j : Fin m, b j ^ (m - j.1 - 1)) * Real.exp (-(∑ j : Fin m, b j ^ 2) / 2))
      = ((Real.sqrt (2 * Real.pi * 2))⁻¹) ^ (m + 1) *
          (∏ j : Fin m, ((2 : ℝ) ^ (1 - ((m - j.1 : ℕ) : ℝ) / 2) /
            Real.Gamma (((m - j.1 : ℕ) : ℝ) / 2))) *
          (∏ j : Fin m, b j ^ (m - j.1 - 1)) *
          (Real.exp (-(∑ i : Fin (m + 1), a i ^ 2) / 4) *
            Real.exp (-(∑ j : Fin m, b j ^ 2) / 2)) := by ring
    _ = _ := by rw [hexp]

private lemma map_packTri_goeTridiagMeasure (m : ℕ) :
    (goeTridiagMeasure (m + 1)).map (packTri m) =
      volume.withDensity (fun v ↦
        (triDomain m).indicator (fun v ↦ ENNReal.ofReal (goeTridiagDensityReal m v)) v) := by
  have htwo_ne : (2 : ℝ≥0) ≠ 0 := by norm_num
  have hG : (Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 2) =
      volume.withDensity (fun a : Fin (m + 1) → ℝ ↦ ∏ i : Fin (m + 1), gaussianPDF 0 2 (a i)) := by
    have hfun : (fun _ : Fin (m + 1) ↦ gaussianReal 0 2) =
        fun _ ↦ volume.withDensity (gaussianPDF 0 2) :=
      funext fun _ ↦ gaussianReal_of_var_ne_zero 0 htwo_ne
    rw [hfun]
    exact pi_withDensity_eq_withDensity_prod (fun _ ↦ gaussianPDF 0 2)
      (fun _ ↦ measurable_gaussianPDF 0 2)
      (fun _ ↦ by rw [← gaussianReal_of_var_ne_zero 0 htwo_ne]; infer_instance)
  have hC : (Measure.pi fun j : Fin m ↦ chiMeasure ((m - j.1 : ℕ) : ℝ) 1) =
      volume.withDensity (fun b : Fin m → ℝ ↦
        ∏ j : Fin m, chiPDF ((m - j.1 : ℕ) : ℝ) 1 (b j)) := by
    have hfun : (fun j : Fin m ↦ chiMeasure ((m - j.1 : ℕ) : ℝ) 1) =
        fun j ↦ volume.withDensity (chiPDF ((m - j.1 : ℕ) : ℝ) 1) :=
      funext fun j ↦ chiMeasure_eq_withDensity
        (by have : 0 < m - j.1 := Nat.sub_pos_of_lt j.2; positivity)
    rw [hfun]
    refine pi_withDensity_eq_withDensity_prod _
      (fun j ↦ measurable_chiPDF _ _) (fun j ↦ ?_)
    rw [← congrFun hfun j]
    exact isProbabilityMeasure_chiMeasure
      (by have : 0 < m - j.1 := Nat.sub_pos_of_lt j.2; positivity) zero_lt_one
  have hprod : goeTridiagMeasure (m + 1) =
      volume.withDensity (fun p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) ↦
        (∏ i : Fin (m + 1), gaussianPDF 0 2 (p.1 i)) *
          (∏ j : Fin m, chiPDF ((m - j.1 : ℕ) : ℝ) 1 (p.2 j))) := by
    have hdef : goeTridiagMeasure (m + 1) =
        (Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 2).prod
          (Measure.pi fun j : Fin m ↦ chiMeasure ((m - j.1 : ℕ) : ℝ) 1) := by
      simpa [Nat.add_sub_cancel] using goeTridiagMeasure_def (m + 1)
    have hmf1 : Measurable (fun a : Fin (m + 1) → ℝ ↦ ∏ i : Fin (m + 1), gaussianPDF 0 2 (a i)) :=
      Finset.measurable_prod Finset.univ fun i _ ↦
        (measurable_gaussianPDF 0 2).comp (measurable_pi_apply i)
    have hmf2 : Measurable (fun b : Fin m → ℝ ↦
        ∏ j : Fin m, chiPDF ((m - j.1 : ℕ) : ℝ) 1 (b j)) :=
      Finset.measurable_prod Finset.univ fun j _ ↦
        (measurable_chiPDF _ _).comp (measurable_pi_apply j)
    rw [hdef, hG, hC, prod_withDensity hmf1 hmf2]
    rfl
  rw [hprod]
  let φ : (Fin (m + 1) → ℝ) × (Fin m → ℝ) → ℝ≥0∞ := fun p ↦
    (∏ i : Fin (m + 1), gaussianPDF 0 2 (p.1 i)) *
      (∏ j : Fin m, chiPDF ((m - j.1 : ℕ) : ℝ) 1 (p.2 j))
  have hmp := volume_preserving_packTri m
  ext s hs
  rw [Measure.map_apply (packTri m).measurable hs,
    withDensity_apply _ ((packTri m).measurable hs),
    withDensity_apply _ hs]
  have hchange : ∫⁻ p in (packTri m) ⁻¹' s, φ p ∂volume =
      ∫⁻ v in s, φ ((packTri m).symm v) ∂volume := by
    rw [← lintegral_indicator ((packTri m).measurable hs), ← lintegral_indicator hs,
      ← hmp.lintegral_comp_emb (packTri m).measurableEmbedding]
    exact lintegral_congr fun p ↦ by by_cases hp : packTri m p ∈ s <;> simp [hp]
  rw [hchange]
  refine setLIntegral_congr_fun hs fun v _ ↦ ?_
  by_cases hv : v ∈ triDomain m
  · rw [Set.indicator_of_mem hv]
    simp only [φ, gaussianPDF_def, chiPDF_eq_ofReal]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ gaussianPDFReal_nonneg 0 2 _),
      ← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ chiPDFReal_nonneg _ _ _),
      ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ gaussianPDFReal_nonneg 0 2 _),
      prod_gaussian_chi_eq_goeTridiagDensityReal m hv]
  · rw [Set.indicator_of_notMem hv]
    simp only [mem_triDomain, not_forall, not_lt] at hv
    rcases hv with ⟨j₀, hj₀⟩
    have h0 : chiPDF ((m - j₀.1 : ℕ) : ℝ) 1 (((packTri m).symm v).2 j₀) = 0 :=
      chiPDF_of_nonpos hj₀
    simp only [φ]
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀) h0, mul_zero]

/-! ### Dumitriu--Edelman `β = 1` moment-map Jacobian change of variables -/

private lemma eigenvalues₀_realTridiagMatrix_eq_triEigenvalues (m : ℕ)
    (a : Fin (m + 1) → ℝ) (b : Fin m → ℝ) (i : Fin (m + 1)) :
    (isHermitian_realTridiagMatrix (m + 1) a b).eigenvalues₀
        (finCongr (Fintype.card_fin (m + 1)).symm i) =
      triEigenvalues m (packTri m (a, b)) i := by
  have hmat : realTridiagMatrixReal (m + 1) a b = triMat m (packTri m (a, b)) := by
    ext r c
    rw [realTridiagMatrixReal_apply, triMat_apply]
    by_cases hrc : r = c
    · subst hrc
      have hv : packTri m (a, b) ⟨2 * r.1, by omega⟩ = a r := by
        rw [← packTri_symm_fst m (packTri m (a, b)) r, MeasurableEquiv.symm_apply_apply]
      simp [hv]
    · rw [ite_eq_right hrc, ite_eq_right hrc]
      by_cases h1 : r.1 + 1 = c.1
      · rw [dite_eq_left h1, dite_eq_left h1]
        have hv : packTri m (a, b) ⟨2 * r.1 + 1, by omega⟩ = b ⟨r.1, by omega⟩ := by
          rw [← packTri_symm_snd m (packTri m (a, b)) ⟨r.1, by omega⟩,
            MeasurableEquiv.symm_apply_apply]
        exact hv.symm
      · rw [dite_eq_right h1, dite_eq_right h1]
        by_cases h2 : c.1 + 1 = r.1
        · rw [dite_eq_left h2, dite_eq_left h2]
          have hv : packTri m (a, b) ⟨2 * c.1 + 1, by omega⟩ = b ⟨c.1, by omega⟩ := by
            rw [← packTri_symm_snd m (packTri m (a, b)) ⟨c.1, by omega⟩,
              MeasurableEquiv.symm_apply_apply]
          exact hv.symm
        · rw [dite_eq_right h2, dite_eq_right h2]
  set A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := triMat m (packTri m (a, b))
  have hA : A.IsHermitian := isHermitian_triMat m (packTri m (a, b))
  have hmatℂ : realTridiagMatrix (m + 1) a b = A.map Complex.ofReal := by
    ext r c; rw [realTridiagMatrix_apply, Matrix.map_apply, hmat]
  have hAℂ : (A.map Complex.ofReal).IsHermitian :=
    hmatℂ ▸ isHermitian_realTridiagMatrix (m + 1) a b
  have hcp_eq : (A.map Complex.ofReal).charpoly = A.charpoly.map (algebraMap ℝ ℂ) := by
    simpa [Complex.coe_algebraMap] using Matrix.charpoly_map A (algebraMap ℝ ℂ)
  have hroots : (A.map Complex.ofReal).charpoly.roots =
      (Finset.univ.val.map fun k ↦ (hA.eigenvalues₀ k : ℂ)) := by
    rw [hcp_eq, hA.charpoly_eq, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, RCLike.ofReal_real_eq_id,
      id_eq, Complex.coe_algebraMap]
    rw [Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
      have heq : (Finset.univ.val.map hA.eigenvalues) = Finset.univ.val.map hA.eigenvalues₀ := by
        simpa [RCLike.ofReal_real_eq_id] using
          hA.roots_charpoly_eq_eigenvalues.symm.trans hA.roots_charpoly_eq_eigenvalues₀
      calc Finset.univ.val.map (fun k ↦ (hA.eigenvalues k : ℂ))
          = (Finset.univ.val.map hA.eigenvalues).map Complex.ofReal := by
              rw [Multiset.map_map]; rfl
        _ = (Finset.univ.val.map hA.eigenvalues₀).map Complex.ofReal := by rw [heq]
        _ = Finset.univ.val.map (fun k ↦ (hA.eigenvalues₀ k : ℂ)) := by
              rw [Multiset.map_map]; rfl
    · exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ Polynomial.X_sub_C_ne_zero _
  have hms : (Finset.univ.val.map hAℂ.eigenvalues₀) = Finset.univ.val.map hA.eigenvalues₀ := by
    have h1 := hAℂ.roots_charpoly_eq_eigenvalues₀
    rw [hroots] at h1
    have h2 : (Finset.univ.val.map hAℂ.eigenvalues₀).map Complex.ofReal =
        (Finset.univ.val.map hA.eigenvalues₀).map Complex.ofReal := by
      simpa [Multiset.map_map, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using h1.symm
    exact Multiset.map_injective Complex.ofReal_injective h2
  have hev0 : hAℂ.eigenvalues₀ = hA.eigenvalues₀ := by
    have hsort (f : Fin (Fintype.card (Fin (m + 1))) → ℝ) (hf : Antitone f) :
        (Finset.univ.val.map f).sort (· ≥ ·) = List.ofFn f := by
      rw [Fin.univ_val_map, Multiset.coe_sort]
      apply List.mergeSort_of_pairwise
      simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
      exact hf.sortedGE_ofFn
    exact List.ofFn_inj.mp ((hsort hAℂ.eigenvalues₀ hAℂ.eigenvalues₀_antitone).symm.trans
      ((congrArg (fun s : Multiset ℝ ↦ s.sort (· ≥ ·)) hms).trans
        (hsort hA.eigenvalues₀ hA.eigenvalues₀_antitone)))
  have hcongr : (isHermitian_realTridiagMatrix (m + 1) a b).eigenvalues₀ = hAℂ.eigenvalues₀ :=
    eigenvalues₀_eq_of_charpoly_eq _ _ (congrArg Matrix.charpoly hmatℂ)
  rw [hcongr, hev0, triEigenvalues_apply]

private def goeUnscaledWeight (n : ℕ) (lam : Fin n → ℝ) : ℝ :=
  Real.exp (-(∑ r : Fin n, lam r ^ 2) / 4) * tmVdmProd lam

private lemma measurable_goeUnscaledWeight (n : ℕ) : Measurable (goeUnscaledWeight n) := by
  unfold goeUnscaledWeight
  exact (Real.continuous_exp.measurable.comp
    (((Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_pi_apply i).pow_const 2).neg).div_const 4)).mul
    (continuous_tm_vdmProd n).measurable

private lemma measurable_simplexHalfWeight (m : ℕ) :
    Measurable (fun w' : Fin m → ℝ ↦
      ENNReal.ofReal ((Real.sqrt (∏ r : Fin (m + 1), fullWeights w' r))⁻¹)) := by
  refine ENNReal.measurable_ofReal.comp ((Real.continuous_sqrt.measurable.comp ?_).inv)
  refine Finset.measurable_prod Finset.univ fun r _ ↦ ?_
  refine Fin.lastCases ?_ (fun j ↦ ?_) r
  · simp only [fullWeights_last]
    exact measurable_const.sub (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j)
  · simp only [fullWeights_castSucc]; exact measurable_pi_apply j

private lemma goe_moment_tri_cancel (m : ℕ) {v : Fin (2 * m + 1) → ℝ} (hv : v ∈ triDomain m)
    {w' : Fin m → ℝ} (hw' : w' ∈ openSimplex m) (hlam : StrictAnti (triEigenvalues m v))
    (hkrylov : ∏ j : Fin m, ((packTri m).symm v).2 j ^ (2 * (m - j.1)) =
      (∏ r : Fin (m + 1), fullWeights w' r) * (tmVdmProd (triEigenvalues m v)) ^ 2)
    (htrace : ∑ i : Fin (m + 1), ((packTri m).symm v).1 i ^ 2 +
        2 * ∑ j : Fin m, ((packTri m).symm v).2 j ^ 2 =
      ∑ r : Fin (m + 1), (triEigenvalues m v r) ^ 2) :
    |(fderiv ℝ (triMomentMap m) v).det| *
      ((goeTriConst m / 2 ^ m) *
        Real.exp (-(∑ r : Fin (m + 1), (triEigenvalues m v r) ^ 2) / 4) *
        ((Real.sqrt (∏ r : Fin (m + 1), fullWeights w' r))⁻¹ ^ 3 *
          (tmVdmProd (triEigenvalues m v))⁻¹ ^ 3)) =
    goeTridiagDensityReal m v := by
  rw [abs_det_fderiv_triMomentMap m hv]
  set b := ((packTri m).symm v).2
  have hb : ∀ j : Fin m, 0 < b j := mem_triDomain.mp hv
  have hw_pos : 0 < ∏ r : Fin (m + 1), fullWeights w' r :=
    Finset.prod_pos fun r _ ↦ fullWeights_pos hw' r
  have hkrylov_sqrt :
      (∏ j : Fin m, b j ^ (m - j.1)) =
        Real.sqrt (∏ r : Fin (m + 1), fullWeights w' r) * tmVdmProd (triEigenvalues m v) := by
    have hsq : (∏ j : Fin m, b j ^ (m - j.1)) ^ 2 =
        (Real.sqrt (∏ r : Fin (m + 1), fullWeights w' r) *
          tmVdmProd (triEigenvalues m v)) ^ 2 := by
      calc (∏ j : Fin m, b j ^ (m - j.1)) ^ 2
          = ∏ j : Fin m, b j ^ (2 * (m - j.1)) := by
              rw [← Finset.prod_pow]
              exact Finset.prod_congr rfl fun j _ ↦ by rw [← pow_mul, mul_comm]
        _ = (∏ r : Fin (m + 1), fullWeights w' r) * (tmVdmProd (triEigenvalues m v)) ^ 2 :=
              hkrylov
        _ = (Real.sqrt (∏ r : Fin (m + 1), fullWeights w' r) *
              tmVdmProd (triEigenvalues m v)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hw_pos.le]
    have hlhs_nn : 0 ≤ ∏ j : Fin m, b j ^ (m - j.1) :=
      Finset.prod_nonneg fun j _ ↦ pow_nonneg (hb j).le _
    have hrhs_nn : 0 ≤ Real.sqrt (∏ r : Fin (m + 1), fullWeights w' r) *
        tmVdmProd (triEigenvalues m v) :=
      mul_nonneg (Real.sqrt_nonneg _) (vandermondeProd_pos_of_strictAnti hlam).le
    have h := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq hlhs_nn, Real.sqrt_sq hrhs_nn] at h
  have hinv3 :
      (Real.sqrt (∏ r : Fin (m + 1), fullWeights w' r))⁻¹ ^ 3 *
        (tmVdmProd (triEigenvalues m v))⁻¹ ^ 3 =
      (∏ j : Fin m, b j ^ (m - j.1))⁻¹ ^ 3 := by
    rw [← mul_pow, ← mul_inv, hkrylov_sqrt]
  rw [hinv3, ← htrace]
  unfold goeTridiagDensityReal
  have hpow_cancel :
      (∏ j : Fin m, b j ^ (4 * (m - j.1) - 1)) * (∏ j : Fin m, b j ^ (m - j.1))⁻¹ ^ 3 =
        ∏ j : Fin m, b j ^ (m - j.1 - 1) := by
    rw [inv_pow, ← Finset.prod_pow, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hbj : b j ≠ 0 := (hb j).ne'
    have hadd : 4 * (m - j.1) - 1 = (m - j.1 - 1) + (m - j.1) * 3 := by omega
    rw [hadd, pow_add, ← pow_mul, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hbj), mul_one]
  have h2ne : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
  calc (2 : ℝ) ^ m * (∏ j : Fin m, b j ^ (4 * (m - j.1) - 1)) *
        (goeTriConst m / 2 ^ m *
          Real.exp (-((∑ i : Fin (m + 1), ((packTri m).symm v).1 i ^ 2) +
            2 * ∑ j : Fin m, b j ^ 2) / 4) *
          (∏ j : Fin m, b j ^ (m - j.1))⁻¹ ^ 3)
      = (2 ^ m * (goeTriConst m / 2 ^ m)) *
          ((∏ j : Fin m, b j ^ (4 * (m - j.1) - 1)) * (∏ j : Fin m, b j ^ (m - j.1))⁻¹ ^ 3) *
          Real.exp (-((∑ i : Fin (m + 1), ((packTri m).symm v).1 i ^ 2) +
            2 * ∑ j : Fin m, b j ^ 2) / 4) := by ring
    _ = goeTriConst m * (∏ j : Fin m, b j ^ (m - j.1 - 1)) *
          Real.exp (-((∑ i : Fin (m + 1), ((packTri m).symm v).1 i ^ 2) +
            2 * ∑ j : Fin m, b j ^ 2) / 4) := by
        rw [mul_div_cancel₀ _ h2ne, hpow_cancel]

private lemma goe_moment_spec_cancel (m : ℕ) {u : Fin (2 * m + 1) → ℝ} (hu : u ∈ specDomain m) :
    let lam := ((packSpec m).symm u).1
    let w' := ((packSpec m).symm u).2
    |(fderiv ℝ (specMomentMap m) u).det| *
      ((goeTriConst m / 2 ^ m) * Real.exp (-(∑ r : Fin (m + 1), lam r ^ 2) / 4) *
        ((Real.sqrt (∏ r : Fin (m + 1), fullWeights w' r))⁻¹ ^ 3 * (tmVdmProd lam)⁻¹ ^ 3)) =
    ((goeTriConst m / 2 ^ m) * (Real.sqrt (∏ r : Fin (m + 1), fullWeights w' r))⁻¹) *
      goeUnscaledWeight (m + 1) lam := by
  intro lam w'
  rw [abs_det_fderiv_specMomentMap m hu]
  have hus := mem_specDomain.mp hu
  have hw_pos : 0 < ∏ r : Fin (m + 1), fullWeights w' r :=
    Finset.prod_pos fun r _ ↦ fullWeights_pos hus.2 r
  set S : ℝ := Real.sqrt (∏ r : Fin (m + 1), fullWeights w' r)
  set V : ℝ := tmVdmProd lam
  have hS : S ≠ 0 := (Real.sqrt_pos.mpr hw_pos).ne'
  have hV : V ≠ 0 := (vandermondeProd_pos_of_strictAnti hus.1).ne'
  have hprod_w : ∏ r : Fin (m + 1), fullWeights w' r = S ^ 2 :=
    (Real.sq_sqrt hw_pos.le).symm
  change (∏ r : Fin (m + 1), fullWeights w' r) * V ^ 4 *
      ((goeTriConst m / 2 ^ m) * Real.exp (-(∑ r : Fin (m + 1), lam r ^ 2) / 4) *
        (S⁻¹ ^ 3 * V⁻¹ ^ 3)) =
    ((goeTriConst m / 2 ^ m) * S⁻¹) * (Real.exp (-(∑ r : Fin (m + 1), lam r ^ 2) / 4) * V)
  rw [hprod_w]
  field_simp [hS, hV]

/-- Unnormalized Dumitriu--Edelman `β = 1` moment-map factorization before normalizing the
simplex weight factor. -/
private lemma lintegral_goeTridiagMeasure_eigenvalues_aux (m : ℕ)
    {F : (Fin (m + 1) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F (triEigenvalues m (packTri m p)) ∂(goeTridiagMeasure (m + 1)) =
      (ENNReal.ofReal (goeTriConst m / 2 ^ m) *
        ∫⁻ w' in openSimplex m,
          ENNReal.ofReal ((Real.sqrt (∏ r : Fin (m + 1), fullWeights w' r))⁻¹) ∂volume) *
      ∫⁻ lam in {lam : Fin (m + 1) → ℝ | StrictAnti lam},
        ENNReal.ofReal (goeUnscaledWeight (m + 1) lam) * F lam ∂volume := by
  have hmeas_eig : Measurable (triEigenvalues m) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    have hfn : (fun v ↦ triEigenvalues m v i) = fun v ↦
        (isHermitian_triMat m v).eigenvalues₀ (finCongr (Fintype.card_fin (m + 1)).symm i) :=
      funext fun v ↦ triEigenvalues_apply m v i
    rw [hfn]
    have hcont_mat : Continuous (triMat m) := by
      refine continuous_matrix fun r c ↦ ?_
      simp only [triMat_apply]; split_ifs <;> fun_prop
    exact ((continuous_apply _).comp (Matrix.continuous_eigenvalues₀.comp
      (Continuous.subtype_mk (f := triMat m) hcont_mat (isHermitian_triMat m)))).measurable
  change ∫⁻ p : (Fin (m + 1) → ℝ) × (Fin m → ℝ),
      (F ∘ triEigenvalues m) (packTri m p) ∂(goeTridiagMeasure (m + 1)) = _
  rw [← lintegral_map (hF.comp hmeas_eig) (packTri m).measurable, map_packTri_goeTridiagMeasure m,
    lintegral_withDensity_eq_lintegral_mul₀
      (Measurable.aemeasurable (Measurable.indicator
        (by unfold goeTridiagDensityReal; fun_prop) (measurableSet_triDomain m)))
      (hF.comp hmeas_eig).aemeasurable]
  have hind : (fun v ↦ (triDomain m).indicator
        (fun v ↦ ENNReal.ofReal (goeTridiagDensityReal m v)) v * F (triEigenvalues m v)) =
      (triDomain m).indicator
        (fun v ↦ ENNReal.ofReal (goeTridiagDensityReal m v) * F (triEigenvalues m v)) := by
    funext v; by_cases hv : v ∈ triDomain m <;> simp [hv]
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [hind, lintegral_indicator (measurableSet_triDomain m)]
  let G : (Fin (2 * m + 1) → ℝ) → ℝ≥0∞ := fun y ↦
    @dite _ (∃ u ∈ specDomain m, specMomentMap m u = y) (Classical.propDecidable _)
      (fun h ↦
        let u := Classical.choose h
        let lam := ((packSpec m).symm u).1
        let w' := ((packSpec m).symm u).2
        ENNReal.ofReal ((goeTriConst m / 2 ^ m) *
          Real.exp (-(∑ r : Fin (m + 1), lam r ^ 2) / 4) *
          ((Real.sqrt (∏ r : Fin (m + 1), fullWeights w' r))⁻¹ ^ 3 *
            (tmVdmProd lam)⁻¹ ^ 3)) * F lam)
      (fun _ ↦ 0)
  have hG_at_spec {u : Fin (2 * m + 1) → ℝ} (hu : u ∈ specDomain m) :
      G (specMomentMap m u) =
        ENNReal.ofReal ((goeTriConst m / 2 ^ m) *
          Real.exp (-(∑ r : Fin (m + 1), ((packSpec m).symm u).1 r ^ 2) / 4) *
          ((Real.sqrt (∏ r : Fin (m + 1), fullWeights ((packSpec m).symm u).2 r))⁻¹ ^ 3 *
            (tmVdmProd ((packSpec m).symm u).1)⁻¹ ^ 3)) *
        F ((packSpec m).symm u).1 := by
    have hex : ∃ u' ∈ specDomain m, specMomentMap m u' = specMomentMap m u := ⟨u, hu, rfl⟩
    have hch_eq : Classical.choose hex = u :=
      injOn_specMomentMap m (Classical.choose_spec hex).1 hu (Classical.choose_spec hex).2
    simp only [G, dite_eq_left hex, hch_eq]
  have htri_side :
      ∫⁻ y in triMomentMap m '' triDomain m, G y ∂volume =
        ∫⁻ v in triDomain m,
          ENNReal.ofReal (goeTridiagDensityReal m v) * F (triEigenvalues m v) ∂volume := by
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (measurableSet_triDomain m)
      (fun v _ ↦ (differentiable_triMomentMap m v).hasFDerivAt.hasFDerivWithinAt)
      (injOn_triMomentMap m) G]
    refine setLIntegral_congr_fun (measurableSet_triDomain m) fun v hv ↦ ?_
    rcases exists_specDomain_of_triDomain m hv with ⟨w', hu, hmom, hkrylov, htrace⟩
    set u := packSpec m (triEigenvalues m v, w')
    have hus := mem_specDomain.mp hu
    have hlam_anti : StrictAnti (triEigenvalues m v) := by simpa [u] using hus.1
    have hw' : w' ∈ openSimplex m := by simpa [u] using hus.2
    rw [← hmom, hG_at_spec hu]
    simp only [u, MeasurableEquiv.symm_apply_apply]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _),
      goe_moment_tri_cancel m hv hw' hlam_anti hkrylov htrace]
  have hspec_side :
      ∫⁻ y in specMomentMap m '' specDomain m, G y ∂volume =
        (ENNReal.ofReal (goeTriConst m / 2 ^ m) *
          ∫⁻ w' in openSimplex m,
            ENNReal.ofReal ((Real.sqrt (∏ r : Fin (m + 1), fullWeights w' r))⁻¹) ∂volume) *
        ∫⁻ lam in {lam : Fin (m + 1) → ℝ | StrictAnti lam},
          ENNReal.ofReal (goeUnscaledWeight (m + 1) lam) * F lam ∂volume := by
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (measurableSet_specDomain m)
      (fun u _ ↦ (differentiable_specMomentMap m u).hasFDerivAt.hasFDerivWithinAt)
      (injOn_specMomentMap m) G]
    let fW : (Fin m → ℝ) → ℝ≥0∞ := fun w' ↦
      ENNReal.ofReal (goeTriConst m / 2 ^ m) *
        ENNReal.ofReal ((Real.sqrt (∏ r : Fin (m + 1), fullWeights w' r))⁻¹)
    let fL : (Fin (m + 1) → ℝ) → ℝ≥0∞ := fun lam ↦
      ENNReal.ofReal (goeUnscaledWeight (m + 1) lam) * F lam
    have hcongr :
        ∫⁻ u in specDomain m,
          ENNReal.ofReal |(fderiv ℝ (specMomentMap m) u).det| * G (specMomentMap m u) ∂volume =
        ∫⁻ u in specDomain m,
          fW ((packSpec m).symm u).2 * fL ((packSpec m).symm u).1 ∂volume := by
      refine setLIntegral_congr_fun (measurableSet_specDomain m) fun u hu ↦ ?_
      have hnn_c : 0 ≤ goeTriConst m / 2 ^ m := div_nonneg (goeTriConst_pos m).le (by positivity)
      have hnn_sw : 0 ≤ (Real.sqrt (∏ r : Fin (m + 1), fullWeights ((packSpec m).symm u).2 r))⁻¹ :=
        inv_nonneg.mpr (Real.sqrt_nonneg _)
      rw [hG_at_spec hu, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _),
        goe_moment_spec_cancel m hu, ENNReal.ofReal_mul (mul_nonneg hnn_c hnn_sw),
        ENNReal.ofReal_mul hnn_c, mul_assoc]
    rw [hcongr]
    let S_lam : Set (Fin (m + 1) → ℝ) := {lam | StrictAnti lam}
    have hS_lam_meas : MeasurableSet S_lam := measurableSet_strictAnti (m + 1)
    have hmp := volume_preserving_packSpec m
    rw [← lintegral_indicator (measurableSet_specDomain m),
      ← hmp.lintegral_comp_emb (packSpec m).measurableEmbedding]
    have hind2 : ∀ p : (Fin (m + 1) → ℝ) × (Fin m → ℝ),
        (specDomain m).indicator (fun u ↦
          fW ((packSpec m).symm u).2 * fL ((packSpec m).symm u).1) (packSpec m p) =
        (S_lam.indicator fL p.1) * ((openSimplex m).indicator fW p.2) := by
      rintro ⟨lam, w'⟩
      by_cases hp : packSpec m (lam, w') ∈ specDomain m
      · have hp' : lam ∈ S_lam ∧ w' ∈ openSimplex m := by
          have := mem_specDomain.mp hp; simpa [S_lam] using this
        simp only [hp, hp'.1, hp'.2, Set.indicator_of_mem, MeasurableEquiv.symm_apply_apply,
          mul_comm]
      · have hp' : ¬ (lam ∈ S_lam ∧ w' ∈ openSimplex m) := fun h ↦
          hp (mem_specDomain.mpr (by simpa [S_lam] using h))
        by_cases h1 : lam ∈ S_lam
        · have h2 : w' ∉ openSimplex m := fun h ↦ hp' ⟨h1, h⟩
          simp [hp, h1, h2]
        · simp [hp, h1]
    simp_rw [hind2]
    change ∫⁻ p : (Fin (m + 1) → ℝ) × (Fin m → ℝ),
        (S_lam.indicator fL p.1) * ((openSimplex m).indicator fW p.2) ∂(volume.prod volume) = _
    have hmeasL : Measurable (S_lam.indicator fL) :=
      ((ENNReal.measurable_ofReal.comp (measurable_goeUnscaledWeight (m + 1))).mul hF).indicator
        hS_lam_meas
    have hmeasW : Measurable ((openSimplex m).indicator fW) :=
      (measurable_const.mul (measurable_simplexHalfWeight m)).indicator
        (measurableSet_openSimplex m)
    rw [lintegral_prod_mul hmeasL.aemeasurable hmeasW.aemeasurable,
      lintegral_indicator hS_lam_meas, lintegral_indicator (measurableSet_openSimplex m),
      lintegral_const_mul _ (measurable_simplexHalfWeight m), mul_comm]
  rw [← htri_side, image_triMomentMap_eq_image_specMomentMap m, hspec_side]

/-- Exact unscaled `lintegral` identity for `goeTridiagMeasure (m + 1)` via the `F = 1`
normalization trick. -/
private lemma lintegral_goeTridiagMeasure_eigenvalues (m : ℕ) :
    let Z_unscaled := ∫⁻ lam in {lam : Fin (m + 1) → ℝ | StrictAnti lam},
      ENNReal.ofReal (goeUnscaledWeight (m + 1) lam) ∂volume
    0 < Z_unscaled ∧ Z_unscaled ≠ ⊤ ∧ ∀ {F : (Fin (m + 1) → ℝ) → ℝ≥0∞}, Measurable F →
      ∫⁻ p, F (triEigenvalues m (packTri m p)) ∂(goeTridiagMeasure (m + 1)) =
        (∫⁻ lam in {lam : Fin (m + 1) → ℝ | StrictAnti lam},
          ENNReal.ofReal (goeUnscaledWeight (m + 1) lam) * F lam ∂volume) / Z_unscaled := by
  intro Z_unscaled
  set C := ENNReal.ofReal (goeTriConst m / 2 ^ m) *
    ∫⁻ w' in openSimplex m,
      ENNReal.ofReal ((Real.sqrt (∏ r : Fin (m + 1), fullWeights w' r))⁻¹) ∂volume
  have h1 := lintegral_goeTridiagMeasure_eigenvalues_aux m (F := fun _ ↦ 1) measurable_const
  simp only [lintegral_const, measure_univ, mul_one] at h1
  change 1 = C * Z_unscaled at h1
  have hZ_ne0 : Z_unscaled ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at h1; exact one_ne_zero h1
  have hC_ne0 : C ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at h1; exact one_ne_zero h1
  have hZ_netop : Z_unscaled ≠ ⊤ := fun htop ↦ by
    rw [htop, ENNReal.mul_top hC_ne0] at h1; exact ENNReal.one_ne_top h1
  have hC_eq : C = Z_unscaled⁻¹ := by
    have h := congrArg (· * Z_unscaled⁻¹) h1.symm
    rw [mul_assoc, ENNReal.mul_inv_cancel hZ_ne0 hZ_netop, mul_one, one_mul] at h
    exact h
  refine ⟨pos_iff_ne_zero.mpr hZ_ne0, hZ_netop, fun {F} hF ↦ ?_⟩
  rw [lintegral_goeTridiagMeasure_eigenvalues_aux m hF]
  change C * _ = _ / Z_unscaled
  rw [hC_eq, div_eq_mul_inv, mul_comm]

/-- Rescaling `x = (√2)⁻¹ • λ` on `{x | StrictAnti x}` transfers
`lintegral_goeTridiagMeasure_eigenvalues` to `goeRescaledWeight`. -/
private lemma lintegral_goeTridiagMeasure_rescaled_eigenvalues (m : ℕ) :
    let Z := ∫⁻ x in {x : Fin (m + 1) → ℝ | StrictAnti x},
      ENNReal.ofReal (goeRescaledWeight x) ∂volume
    0 < Z ∧ Z ≠ ⊤ ∧ ∀ {F : (Fin (m + 1) → ℝ) → ℝ≥0∞}, Measurable F →
      ∫⁻ p, F (fun i ↦ (Real.sqrt 2)⁻¹ * triEigenvalues m (packTri m p) i)
          ∂(goeTridiagMeasure (m + 1)) =
        (∫⁻ x in {x : Fin (m + 1) → ℝ | StrictAnti x},
          ENNReal.ofReal (goeRescaledWeight x) * F x ∂volume) / Z := by
  intro Z
  obtain ⟨hZu_pos, hZu_top, hlin_u⟩ := lintegral_goeTridiagMeasure_eigenvalues m
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  let f : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun x ↦ Real.sqrt 2 • x
  have hf_fderiv : ∀ x : Fin (m + 1) → ℝ,
      HasFDerivAt f (Real.sqrt 2 • ContinuousLinearMap.id ℝ (Fin (m + 1) → ℝ)) x :=
    fun x ↦ (hasFDerivAt_id x).const_smul (Real.sqrt 2)
  have hf_det :
      (Real.sqrt 2 • ContinuousLinearMap.id ℝ (Fin (m + 1) → ℝ)).det =
        (Real.sqrt 2) ^ (m + 1) := by
    change LinearMap.det (Real.sqrt 2 • LinearMap.id (R := ℝ) (M := Fin (m + 1) → ℝ)) = _
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun]
  have hf_inj : Function.Injective f := fun x y h ↦ by
    ext i
    exact mul_left_cancel₀ hs2.ne' (by simpa [f] using congrFun h i)
  have himg_chamber :
      f '' {x : Fin (m + 1) → ℝ | StrictAnti x} = {lam : Fin (m + 1) → ℝ | StrictAnti lam} := by
    ext lam; simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨x, hx, hxlam⟩ i j hij ↦ hxlam ▸ mul_lt_mul_of_pos_left (hx hij) hs2,
      fun hlam ↦ ⟨fun i ↦ (Real.sqrt 2)⁻¹ * lam i,
        fun i j hij ↦ mul_lt_mul_of_pos_left (hlam hij) (inv_pos.mpr hs2),
        by ext i; simp [f, hs2.ne']⟩⟩
  let K : ℝ := (Real.sqrt 2) ^ ((m + 1) + (m + 1).choose 2)
  have hK_pos : 0 < K := pow_pos hs2 _
  have hcov_lam : ∀ {G : (Fin (m + 1) → ℝ) → ℝ≥0∞}, Measurable G →
      ∫⁻ lam in {lam : Fin (m + 1) → ℝ | StrictAnti lam},
        ENNReal.ofReal (goeUnscaledWeight (m + 1) lam) * G lam ∂volume =
      ENNReal.ofReal K * ∫⁻ x in {x : Fin (m + 1) → ℝ | StrictAnti x},
        ENNReal.ofReal (goeRescaledWeight x) * G (f x) ∂volume := by
    intro G hG
    nth_rw 1 [← himg_chamber]
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (measurableSet_strictAnti (m + 1))
        (fun x _ ↦ (hf_fderiv x).hasFDerivWithinAt) hf_inj.injOn,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun (measurableSet_strictAnti (m + 1)) fun x _ ↦ ?_
    rw [hf_det, abs_of_pos (pow_pos hs2 (m + 1)), ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul (pow_nonneg hs2.le _), ← ENNReal.ofReal_mul hK_pos.le]
    congr 2
    unfold goeUnscaledWeight goeRescaledWeight
    have hfx : f x = fun i ↦ Real.sqrt 2 * x i := rfl
    have hsum : -(∑ r : Fin (m + 1), (f x r) ^ 2) / 4 = -(∑ r : Fin (m + 1), x r ^ 2) / 2 := by
      have hterm : ∀ r : Fin (m + 1), (f x r) ^ 2 = 2 * x r ^ 2 := fun r ↦ by
        simp [f, mul_pow, Real.sq_sqrt two_pos.le]
      simp_rw [hterm, ← Finset.mul_sum]; ring
    rw [hsum, hfx, vandermondeProd_smul]
    simp only [K, pow_add]; ring
  have hZu_eq : ∫⁻ lam in {lam : Fin (m + 1) → ℝ | StrictAnti lam},
      ENNReal.ofReal (goeUnscaledWeight (m + 1) lam) ∂volume = ENNReal.ofReal K * Z := by
    simpa only [mul_one] using hcov_lam (G := fun _ ↦ 1) measurable_const
  have hK_ne0 : ENNReal.ofReal K ≠ 0 := (ENNReal.ofReal_pos.mpr hK_pos).ne'
  have hK_top : ENNReal.ofReal K ≠ ⊤ := ENNReal.ofReal_ne_top
  have hZ_ne0 : Z ≠ 0 := fun h0 ↦ by rw [hZu_eq, h0, mul_zero] at hZu_pos; exact lt_irrefl 0 hZu_pos
  have hZ_top : Z ≠ ⊤ := fun htop ↦ hZu_top (by rw [hZu_eq, htop, ENNReal.mul_top hK_ne0])
  refine ⟨pos_iff_ne_zero.mpr hZ_ne0, hZ_top, fun {F} hF ↦ ?_⟩
  let F' : (Fin (m + 1) → ℝ) → ℝ≥0∞ := fun lam ↦ F (fun i ↦ (Real.sqrt 2)⁻¹ * lam i)
  have hF' : Measurable F' := hF.comp (by fun_prop)
  have hcomp_id : ∀ x : Fin (m + 1) → ℝ, F' (f x) = F x := fun x ↦ by
    dsimp only [F']
    congr 1; ext i; simp [f, hs2.ne']
  have h1 := hlin_u (F := F') hF'
  rw [hcov_lam hF', hZu_eq] at h1
  simp_rw [hcomp_id] at h1
  simpa only [F', ENNReal.mul_div_mul_left _ _ hK_ne0 hK_top] using h1

/-! ### Exact ordered joint eigenvalue pushforward laws -/

/-- `goeRescaledWeight` is Lebesgue integrable on `{x : Fin N → ℝ | StrictAnti x}` for `N ≥ 1`. -/
theorem integrableOn_goeRescaledWeight (N : ℕ) (hN : 1 ≤ N) :
    IntegrableOn (goeRescaledWeight (N := N)) {x : Fin N → ℝ | StrictAnti x} volume := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  obtain ⟨_, hZ_top, -⟩ := lintegral_goeTridiagMeasure_rescaled_eigenvalues m
  have hS := measurableSet_strictAnti (m + 1)
  have hnn : 0 ≤ᵐ[volume.restrict {x : Fin (m + 1) → ℝ | StrictAnti x}]
      goeRescaledWeight (N := m + 1) :=
    (ae_restrict_iff' hS).mpr (.of_forall fun _ hx ↦ (goeRescaledWeight_pos_of_strictAnti hx).le)
  exact (lintegral_ofReal_ne_top_iff_integrable
    (measurable_goeRescaledWeight (m + 1)).aestronglyMeasurable hnn).mp hZ_top

/-- The Weyl-chamber partition function `∫ x in {StrictAnti}, goeRescaledWeight x ∂volume` is
strictly positive for every `N ≥ 1`. -/
theorem setIntegral_goeRescaledWeight_pos (N : ℕ) (hN : 1 ≤ N) :
    0 < ∫ x in {x : Fin N → ℝ | StrictAnti x}, goeRescaledWeight x ∂volume := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  obtain ⟨hZ_pos, hZ_top, -⟩ := lintegral_goeTridiagMeasure_rescaled_eigenvalues m
  have hS := measurableSet_strictAnti (m + 1)
  have hnn : 0 ≤ᵐ[volume.restrict {x : Fin (m + 1) → ℝ | StrictAnti x}]
      goeRescaledWeight (N := m + 1) :=
    (ae_restrict_iff' hS).mpr (.of_forall fun _ hx ↦ (goeRescaledWeight_pos_of_strictAnti hx).le)
  rw [integral_eq_lintegral_of_nonneg_ae hnn
    (measurable_goeRescaledWeight (m + 1)).aestronglyMeasurable]
  exact ENNReal.toReal_pos hZ_pos.ne' hZ_top

/-- `goeRescaledNormConst N` is strictly positive for every `N ≥ 1`. -/
theorem goeRescaledNormConst_pos (N : ℕ) (hN : 1 ≤ N) :
    0 < goeRescaledNormConst N := by
  rw [goeRescaledNormConst_def, inv_pos]
  exact setIntegral_goeRescaledWeight_pos N hN

/-- **Exact ordered Hermite-rescaled eigenvalue distribution of `unscaledGoeMatrix N`**:
rescaling `λ ↦ (√2)⁻¹ • λ` yields `goeRescaledOrderedDensity N` on `{x | StrictAnti x}`. -/
theorem map_rescaled_eigenvalues₀_unscaledGoeMatrix_eq_withDensity (N : ℕ) (hN : 1 ≤ N) :
    (gaussianMatrixMeasure N).map (fun g i ↦
        (Real.sqrt 2)⁻¹ * (isHermitian_unscaledGoeMatrix N g).eigenvalues₀
          (finCongr (Fintype.card_fin N).symm i)) =
      volume.withDensity (fun x ↦
        {x : Fin N → ℝ | StrictAnti x}.indicator
          (fun x ↦ ENNReal.ofReal (goeRescaledOrderedDensity N x)) x) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  obtain ⟨hZ_pos, hZ_top, hlin⟩ := lintegral_goeTridiagMeasure_rescaled_eigenvalues m
  let cF : (Fin (Fintype.card (Fin (m + 1))) → ℝ) → (Fin (m + 1) → ℝ) :=
    fun v i ↦ (Real.sqrt 2)⁻¹ * v (finCongr (Fintype.card_fin (m + 1)).symm i)
  have hcF_meas : Measurable cF := by fun_prop
  have hmeas_un : Measurable (fun g ↦ (isHermitian_unscaledGoeMatrix (m + 1) g).eigenvalues₀) :=
    (Matrix.continuous_eigenvalues₀.comp
      (Continuous.subtype_mk (f := unscaledGoeMatrix (m + 1))
        (continuous_unscaledGoeMatrix (m + 1))
        (isHermitian_unscaledGoeMatrix (m + 1)))).measurable
  have hmeas_tr : Measurable (fun p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) ↦
      (isHermitian_realTridiagMatrix (m + 1) p.1 p.2).eigenvalues₀) :=
    (Matrix.continuous_eigenvalues₀.comp
      (Continuous.subtype_mk (f := fun p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) ↦
          realTridiagMatrix (m + 1) p.1 p.2)
        (continuous_realTridiagMatrix (m + 1))
        (fun p ↦ isHermitian_realTridiagMatrix (m + 1) p.1 p.2))).measurable
  let triScaled : (Fin (m + 1) → ℝ) × (Fin m → ℝ) → (Fin (m + 1) → ℝ) :=
    fun p i ↦ (Real.sqrt 2)⁻¹ * triEigenvalues m (packTri m p) i
  have htri_eq : triScaled =
      cF ∘ fun p ↦ (isHermitian_realTridiagMatrix (m + 1) p.1 p.2).eigenvalues₀ := by
    funext ⟨a, b⟩ i
    dsimp only [triScaled, cF, Function.comp_apply]
    rw [eigenvalues₀_realTridiagMatrix_eq_triEigenvalues m a b i]
  have hmeas_tri_eig : Measurable triScaled := htri_eq ▸ hcF_meas.comp hmeas_tr
  have hstep1 :
      (gaussianMatrixMeasure (m + 1)).map (fun g i ↦
          (Real.sqrt 2)⁻¹ * (isHermitian_unscaledGoeMatrix (m + 1) g).eigenvalues₀
            (finCongr (Fintype.card_fin (m + 1)).symm i)) =
        (goeTridiagMeasure (m + 1)).map triScaled := by
    change (gaussianMatrixMeasure (m + 1)).map
        (cF ∘ fun g ↦ (isHermitian_unscaledGoeMatrix (m + 1) g).eigenvalues₀) = _
    rw [← Measure.map_map hcF_meas hmeas_un,
      map_eigenvalues₀_unscaledGoeMatrix_eq_tridiag (m + 1) hN]
    change ((goeTridiagMeasure (m + 1)).map (fun p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) ↦
        (isHermitian_realTridiagMatrix (m + 1) p.1 p.2).eigenvalues₀)).map cF = _
    rw [Measure.map_map hcF_meas hmeas_tr, ← htri_eq]
  rw [hstep1]
  have hS := measurableSet_strictAnti (m + 1)
  have hZ_toReal : ENNReal.ofReal (goeRescaledNormConst (m + 1)) =
      (∫⁻ x in {x : Fin (m + 1) → ℝ | StrictAnti x},
        ENNReal.ofReal (goeRescaledWeight x) ∂volume)⁻¹ := by
    have hnn : 0 ≤ᵐ[volume.restrict {x : Fin (m + 1) → ℝ | StrictAnti x}]
        goeRescaledWeight (N := m + 1) :=
      (ae_restrict_iff' hS).mpr
        (.of_forall fun _ hx ↦ (goeRescaledWeight_pos_of_strictAnti hx).le)
    rw [goeRescaledNormConst_def,
      integral_eq_lintegral_of_nonneg_ae hnn
        (measurable_goeRescaledWeight (m + 1)).aestronglyMeasurable,
      ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hZ_pos.ne' hZ_top),
      ENNReal.ofReal_toReal hZ_top]
  ext s hs
  rw [Measure.map_apply hmeas_tri_eig hs, withDensity_apply _ hs]
  have h1 := hlin (F := s.indicator (fun _ ↦ (1 : ℝ≥0∞))) (measurable_const.indicator hs)
  have hlhs : ∫⁻ p, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (triScaled p)
        ∂(goeTridiagMeasure (m + 1)) =
      goeTridiagMeasure (m + 1) (triScaled ⁻¹' s) := by
    have hEq : (fun p ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (triScaled p)) =
        (triScaled ⁻¹' s).indicator (fun _ ↦ 1) := by
      funext p
      by_cases hp : triScaled p ∈ s
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (show p ∈ triScaled ⁻¹' s from hp)]
      · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (show p ∉ triScaled ⁻¹' s from hp)]
    change ∫⁻ p : (Fin (m + 1) → ℝ) × (Fin m → ℝ),
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (triScaled p) ∂(goeTridiagMeasure (m + 1)) = _
    rw [hEq, lintegral_indicator (hmeas_tri_eig hs), setLIntegral_one]
  change goeTridiagMeasure (m + 1) (triScaled ⁻¹' s) = _
  rw [← hlhs, h1, div_eq_mul_inv, ← hZ_toReal, mul_comm,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator hS, ← lintegral_indicator hs]
  refine lintegral_congr fun x ↦ ?_
  by_cases hxs : x ∈ s <;> by_cases hxa : StrictAnti x
  · simp only [Set.mem_ofPred_eq, hxs, hxa, Set.indicator_of_mem, mul_one,
      goeRescaledOrderedDensity_def]
    rw [ENNReal.ofReal_mul (goeRescaledNormConst_pos (m + 1) hN).le]
  · simp [hxs, hxa]
  · simp [hxs, hxa]
  · simp [hxs, hxa]

/-- **Exact ordered Hermite-rescaled eigenvalue distribution of `gaussianEnsemble 1 N`**:
rescaling `μ ↦ √(N / 2) • μ` yields `goeRescaledOrderedDensity N` on `{x | StrictAnti x}`. -/
theorem map_rescaled_eigenvalues₀_gaussianEnsemble_one_eq_withDensity (N : ℕ) (hN : 1 ≤ N) :
    (gaussianMatrixMeasure N).map (fun g i ↦
        Real.sqrt ((N : ℝ) / 2) * (isHermitian_gaussianEnsemble 1 N g).eigenvalues₀
          (finCongr (Fintype.card_fin N).symm i)) =
      volume.withDensity (fun x ↦
        {x : Fin N → ℝ | StrictAnti x}.indicator
          (fun x ↦ ENNReal.ofReal (goeRescaledOrderedDensity N x)) x) := by
  have hpos : (0 : ℝ) < (Real.sqrt N)⁻¹ := by
    have : (0 : ℝ) < N := Nat.cast_pos.mpr hN; positivity
  have hfn :
      (fun g (i : Fin N) ↦ Real.sqrt ((N : ℝ) / 2) *
          (isHermitian_gaussianEnsemble 1 N g).eigenvalues₀
            (finCongr (Fintype.card_fin N).symm i)) =
      (fun g (i : Fin N) ↦ (Real.sqrt 2)⁻¹ *
          (isHermitian_unscaledGoeMatrix N g).eigenvalues₀
            (finCongr (Fintype.card_fin N).symm i)) := by
    funext g i
    have hsmul : gaussianEnsemble 1 N g =
        (((Real.sqrt N)⁻¹ : ℝ) : ℂ) • unscaledGoeMatrix N g := by
      rw [gaussianEnsemble_one_eq_smul_unscaled N g]; ext a b; simp [Complex.real_smul]
    have hev : (isHermitian_gaussianEnsemble 1 N g).eigenvalues₀
          (finCongr (Fintype.card_fin N).symm i) =
        (Real.sqrt N)⁻¹ * (isHermitian_unscaledGoeMatrix N g).eigenvalues₀
          (finCongr (Fintype.card_fin N).symm i) := by
      have hcongr : (isHermitian_gaussianEnsemble 1 N g).eigenvalues₀ =
          ((isHermitian_unscaledGoeMatrix N g).smul
            (Complex.conj_ofReal (Real.sqrt N)⁻¹)).eigenvalues₀ :=
        eigenvalues₀_eq_of_charpoly_eq _ _ (congrArg Matrix.charpoly hsmul)
      rw [hcongr]
      exact Matrix.IsHermitian.eigenvalues₀_smul_of_pos (isHermitian_unscaledGoeMatrix N g) hpos _
    rw [hev, ← mul_assoc, Real.sqrt_div (Nat.cast_nonneg N) 2]
    have hsN : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp
  rw [hfn]
  exact map_rescaled_eigenvalues₀_unscaledGoeMatrix_eq_withDensity N hN

/-! ### Symmetrization from the Weyl chamber to `ℝ^N` -/

private lemma volume_diag_eq_zero {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    volume {x : Fin N → ℝ | x i = x j} = 0 := by
  let L : Submodule ℝ (Fin N → ℝ) :=
    { carrier := {x | x i = x j}
      add_mem' := fun hx hy ↦ by
        simp only [Set.mem_ofPred_eq, Pi.add_apply] at hx hy ⊢; linarith
      zero_mem' := by simp
      smul_mem' := fun c _ hx ↦ by
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hx ⊢; rw [hx] }
  have hproper : L ≠ ⊤ := fun htop ↦ by
    have hmem : (Pi.single i (1 : ℝ) : Fin N → ℝ) ∈ L := by rw [htop]; trivial
    simp only [L, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm] at hmem
    exact one_ne_zero hmem
  exact Measure.addHaar_submodule volume L hproper

private lemma volume_not_injective_eq_zero (N : ℕ) :
    volume {x : Fin N → ℝ | ¬ Function.Injective x} = 0 := by
  let idx : Set (Fin N × Fin N) := {p | p.1 ≠ p.2}
  have hsub : {x : Fin N → ℝ | ¬ Function.Injective x} ⊆
      ⋃ p ∈ idx, {x : Fin N → ℝ | x p.1 = x p.2} := fun x hx ↦ by
    simp only [Set.mem_ofPred_eq, Function.Injective, not_forall] at hx
    rcases hx with ⟨i, j, hxy, hij⟩
    exact Set.mem_biUnion (x := (i, j)) hij (by simpa using hxy)
  refine measure_mono_null hsub ?_
  rw [measure_biUnion_null_iff idx.to_countable]
  exact fun _ hp ↦ volume_diag_eq_zero hp

private lemma existsUnique_perm_strictAnti {N : ℕ} {x : Fin N → ℝ} (hx : Function.Injective x) :
    ∃! σ : Equiv.Perm (Fin N), StrictAnti (x ∘ σ) := by
  let σ₀ : Equiv.Perm (Fin N) := (Fin.revPerm (n := N)).trans (Tuple.sort x)
  have hanti : StrictAnti (x ∘ σ₀) := by
    have ha : Antitone (x ∘ σ₀) := fun i j hij ↦
      Tuple.monotone_sort x (Fin.rev_le_rev.mpr hij)
    exact ha.strictAnti_of_injective (hx.comp σ₀.injective)
  have hcard (τ : Equiv.Perm (Fin N)) (hτ : StrictAnti (x ∘ τ)) (i : Fin N) :
      (Finset.univ.filter fun k : Fin N ↦ x (τ i) < x k).card = i.1 := by
    have hbij : Finset.univ.filter (fun k : Fin N ↦ x (τ i) < x k) =
        (Finset.Iio i).image τ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_Iio]
      exact ⟨fun hk ↦ ⟨τ.symm k, hτ.lt_iff_gt.mp (by simpa using hk), τ.apply_symm_apply k⟩,
        fun ⟨j, hj, hjk⟩ ↦ hjk ▸ hτ hj⟩
    rw [hbij, Finset.card_image_of_injective _ τ.injective, Fin.card_Iio]
  refine ⟨σ₀, hanti, fun τ hτ ↦ ?_⟩
  ext i
  set j : Fin N := σ₀.symm (τ i)
  have hj_eq : σ₀ j = τ i := σ₀.apply_symm_apply (τ i)
  have hji : j = i := Fin.ext (by rw [← hcard σ₀ hanti j, hj_eq, hcard τ hτ i])
  rw [← hj_eq, hji]

private lemma lintegral_goeRescaledSymmWeight_mul_eq_factorial_mul (N : ℕ)
    {ψ : (Fin N → ℝ) → ℝ≥0∞}
    (hψ_symm : ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ), ψ (x ∘ σ) = ψ x) :
    ∫⁻ x : Fin N → ℝ, ENNReal.ofReal (goeRescaledSymmWeight x) * ψ x ∂volume =
      (N.factorial : ℝ≥0∞) * ∫⁻ x in {x : Fin N → ℝ | StrictAnti x},
        ENNReal.ofReal (goeRescaledWeight x) * ψ x ∂volume := by
  have hS_meas := measurableSet_strictAnti N
  let C : Equiv.Perm (Fin N) → Set (Fin N → ℝ) := fun σ ↦ {x | StrictAnti (x ∘ σ)}
  have hC_meas (σ : Equiv.Perm (Fin N)) : MeasurableSet (C σ) :=
    hS_meas.preimage (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (σ i))
  have hC_disj : Pairwise (Function.onFun Disjoint C) := by
    intro σ τ hne
    change Disjoint (C σ) (C τ)
    rw [Set.disjoint_left]
    intro x hσ hτ
    have hinj : Function.Injective x := fun a b hab ↦ by
      by_contra hne'
      have h1 : σ.symm a ≠ σ.symm b := fun h ↦ hne' (σ.symm.injective h)
      rcases lt_or_gt_of_ne h1 with hlt | hgt
      · have := hσ hlt; simp [hab] at this
      · have := hσ hgt; simp [hab] at this
    exact hne ((existsUnique_perm_strictAnti hinj).unique hσ hτ)
  have hC_union : (⋃ σ : Equiv.Perm (Fin N), C σ) = {x : Fin N → ℝ | Function.Injective x} := by
    ext x; simp only [Set.mem_iUnion, C, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨σ, hσ⟩ a b hab
      by_contra hne
      have h1 : σ.symm a ≠ σ.symm b := fun h ↦ hne (σ.symm.injective h)
      rcases lt_or_gt_of_ne h1 with hlt | hgt
      · have := hσ hlt; simp [hab] at this
      · have := hσ hgt; simp [hab] at this
    · intro hx; obtain ⟨σ, hσ, _⟩ := existsUnique_perm_strictAnti hx; exact ⟨σ, hσ⟩
  have hC_each (σ : Equiv.Perm (Fin N)) :
      ∫⁻ x in C σ, ENNReal.ofReal (goeRescaledSymmWeight x) * ψ x ∂volume =
        ∫⁻ x in {x : Fin N → ℝ | StrictAnti x},
          ENNReal.ofReal (goeRescaledWeight x) * ψ x ∂volume := by
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ ℝ) σ
    have hmp : MeasurePreserving e volume volume :=
      volume_measurePreserving_piCongrLeft (fun _ : Fin N ↦ ℝ) σ
    have he_eq (x : Fin N → ℝ) : e x = x ∘ σ.symm := by
      ext j
      change Equiv.piCongrLeft (fun _ : Fin N ↦ ℝ) σ x j = x (σ.symm j)
      simpa using Equiv.piCongrLeft_apply_apply (fun _ : Fin N ↦ ℝ) σ x (σ.symm j)
    have hcomp_eq (x : Fin N → ℝ) : (e x) ∘ σ = x := by rw [he_eq x]; ext i; simp
    rw [← lintegral_indicator (hC_meas σ), ← lintegral_indicator hS_meas,
      ← hmp.lintegral_comp_emb e.measurableEmbedding]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : StrictAnti x
    · have hex : e x ∈ C σ := by change StrictAnti ((e x) ∘ σ); rw [hcomp_eq x]; exact hx
      rw [Set.indicator_of_mem hex, Set.indicator_of_mem (show x ∈ {x | StrictAnti x} from hx),
        he_eq x, goeRescaledSymmWeight_comp_perm σ.symm x,
        goeRescaledSymmWeight_eq_weight_of_strictAnti hx, hψ_symm σ.symm x]
    · have hex : e x ∉ C σ := by change ¬ StrictAnti ((e x) ∘ σ); rw [hcomp_eq x]; exact hx
      rw [Set.indicator_of_notMem hex,
        Set.indicator_of_notMem (show x ∉ {x | StrictAnti x} from hx)]
  have hfull :
      ∫⁻ x : Fin N → ℝ, ENNReal.ofReal (goeRescaledSymmWeight x) * ψ x ∂volume =
        ∫⁻ x in ⋃ σ : Equiv.Perm (Fin N), C σ,
          ENNReal.ofReal (goeRescaledSymmWeight x) * ψ x ∂volume := by
    rw [hC_union]
    have hU_meas : MeasurableSet {x : Fin N → ℝ | Function.Injective x} := by
      rw [← hC_union]; exact MeasurableSet.iUnion hC_meas
    rw [← lintegral_indicator hU_meas]
    refine lintegral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (volume_not_injective_eq_zero N)] with x hx
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hx
    symm
    exact Set.indicator_of_mem (show x ∈ {x : Fin N → ℝ | Function.Injective x} from hx) _
  rw [hfull, lintegral_iUnion hC_meas hC_disj]
  simp_rw [hC_each, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]

/-- `goeRescaledSymmWeight` is Lebesgue integrable on `ℝ^N` for `N ≥ 1`. -/
theorem integrable_goeRescaledSymmWeight (N : ℕ) (hN : 1 ≤ N) :
    Integrable (goeRescaledSymmWeight (N := N)) volume := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  obtain ⟨_, hZ_top, -⟩ := lintegral_goeTridiagMeasure_rescaled_eigenvalues m
  have hsym := lintegral_goeRescaledSymmWeight_mul_eq_factorial_mul (m + 1)
    (ψ := fun _ ↦ 1) (fun _ _ ↦ rfl)
  simp only [mul_one] at hsym
  have hfin : ∫⁻ x : Fin (m + 1) → ℝ,
      ENNReal.ofReal (goeRescaledSymmWeight x) ∂volume ≠ ⊤ := by
    rw [hsym]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hZ_top
  exact (lintegral_ofReal_ne_top_iff_integrable
    (measurable_goeRescaledSymmWeight (m + 1)).aestronglyMeasurable
    (.of_forall goeRescaledSymmWeight_nonneg)).mp hfin

/-- The full-space integral of `goeRescaledSymmWeight` equals `N!` times the Weyl-chamber integral
of `goeRescaledWeight` for `N ≥ 1`. -/
theorem integral_goeRescaledSymmWeight_eq (N : ℕ) (hN : 1 ≤ N) :
    ∫ x : Fin N → ℝ, goeRescaledSymmWeight x ∂volume =
      (N.factorial : ℝ) * ∫ x in {x : Fin N → ℝ | StrictAnti x}, goeRescaledWeight x ∂volume := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  obtain ⟨_, hZ_top, -⟩ := lintegral_goeTridiagMeasure_rescaled_eigenvalues m
  have hS := measurableSet_strictAnti (m + 1)
  have hnn : 0 ≤ᵐ[volume.restrict {x : Fin (m + 1) → ℝ | StrictAnti x}]
      goeRescaledWeight (N := m + 1) :=
    (ae_restrict_iff' hS).mpr (.of_forall fun _ hx ↦ (goeRescaledWeight_pos_of_strictAnti hx).le)
  have hsym := lintegral_goeRescaledSymmWeight_mul_eq_factorial_mul (m + 1)
    (ψ := fun _ ↦ 1) (fun _ _ ↦ rfl)
  simp only [mul_one] at hsym
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall goeRescaledSymmWeight_nonneg)
      (measurable_goeRescaledSymmWeight (m + 1)).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hnn
      (measurable_goeRescaledWeight (m + 1)).aestronglyMeasurable,
    hsym, ENNReal.toReal_mul, ENNReal.toReal_natCast]

/-- The full-space partition function `∫ x, goeRescaledSymmWeight x ∂volume` is strictly positive
for `N ≥ 1`. -/
theorem integral_goeRescaledSymmWeight_pos (N : ℕ) (hN : 1 ≤ N) :
    0 < ∫ x : Fin N → ℝ, goeRescaledSymmWeight x ∂volume := by
  rw [integral_goeRescaledSymmWeight_eq N hN]
  exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos N)) (setIntegral_goeRescaledWeight_pos N hN)

private lemma measurable_rescaled_gaussianEnsemble_one_eigenvalues (N : ℕ) :
    Measurable (fun g (i : Fin N) ↦ Real.sqrt ((N : ℝ) / 2) *
        (isHermitian_gaussianEnsemble 1 N g).eigenvalues₀
          (finCongr (Fintype.card_fin N).symm i)) := by
  have hcont_ge : Continuous (gaussianEnsemble 1 N) := by
    have heq : gaussianEnsemble 1 N =
        fun g ↦ ((Real.sqrt N)⁻¹ : ℝ) • unscaledGoeMatrix N g :=
      funext (gaussianEnsemble_one_eq_smul_unscaled N)
    rw [heq]
    exact (continuous_const (y := ((Real.sqrt N)⁻¹ : ℝ))).smul (continuous_unscaledGoeMatrix N)
  refine measurable_pi_iff.mpr fun i ↦ ?_
  exact measurable_const.mul ((continuous_apply _).comp (Matrix.continuous_eigenvalues₀.comp
    (Continuous.subtype_mk (f := gaussianEnsemble 1 N) hcont_ge
      (isHermitian_gaussianEnsemble 1 N)))).measurable

/-- **Symmetrization identity (`ℝ≥0∞` form)**: for any permutation-invariant measurable
`F : (Fin N → ℝ) → ℝ≥0∞`, the GOE expectation of `F` on the Hermite-rescaled eigenvalues
`√(N / 2) • μ` equals `ENNReal.ofReal ((N!)⁻¹ * goeRescaledNormConst N)` times the `ℝ^N` integral
against `goeRescaledSymmWeight`. -/
theorem lintegral_goe_rescaled_symm_eq (N : ℕ) (hN : 1 ≤ N)
    {F : (Fin N → ℝ) → ℝ≥0∞} (hF_meas : Measurable F)
    (hF_symm : ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ), F (x ∘ σ) = F x) :
    ∫⁻ g, F (fun i ↦ Real.sqrt ((N : ℝ) / 2) *
        (isHermitian_gaussianEnsemble 1 N g).eigenvalues₀
          (finCongr (Fintype.card_fin N).symm i)) ∂(gaussianMatrixMeasure N) =
      ENNReal.ofReal ((N.factorial : ℝ)⁻¹ * goeRescaledNormConst N) *
        ∫⁻ x : Fin N → ℝ, ENNReal.ofReal (goeRescaledSymmWeight x) * F x ∂volume := by
  have hmeas_res := measurable_rescaled_gaussianEnsemble_one_eigenvalues N
  have hS := measurableSet_strictAnti N
  have hdens_meas : Measurable (fun x : Fin N → ℝ ↦
      {x : Fin N → ℝ | StrictAnti x}.indicator
        (fun x ↦ ENNReal.ofReal (goeRescaledOrderedDensity N x)) x) :=
    (ENNReal.measurable_ofReal.comp (measurable_goeRescaledOrderedDensity N)).indicator hS
  rw [← lintegral_map hF_meas hmeas_res,
    map_rescaled_eigenvalues₀_gaussianEnsemble_one_eq_withDensity N hN,
    lintegral_withDensity_eq_lintegral_mul₀ hdens_meas.aemeasurable hF_meas.aemeasurable]
  have hlhs_eq :
      ∫⁻ x : Fin N → ℝ,
        ({x : Fin N → ℝ | StrictAnti x}.indicator
          (fun x ↦ ENNReal.ofReal (goeRescaledOrderedDensity N x)) x * F x) ∂volume =
      ENNReal.ofReal (goeRescaledNormConst N) *
        ∫⁻ x in {x : Fin N → ℝ | StrictAnti x},
          ENNReal.ofReal (goeRescaledWeight x) * F x ∂volume := by
    have hind : (fun x : Fin N → ℝ ↦
          {x : Fin N → ℝ | StrictAnti x}.indicator
            (fun x ↦ ENNReal.ofReal (goeRescaledOrderedDensity N x)) x * F x) =
        {x : Fin N → ℝ | StrictAnti x}.indicator (fun x ↦
          ENNReal.ofReal (goeRescaledNormConst N) *
            (ENNReal.ofReal (goeRescaledWeight x) * F x)) := by
      funext x
      by_cases hx : StrictAnti x
      · simp only [Set.mem_ofPred_eq, hx, Set.indicator_of_mem, goeRescaledOrderedDensity_def,
          ← mul_assoc]
        rw [ENNReal.ofReal_mul (goeRescaledNormConst_pos N hN).le]
      · simp [hx]
    rw [hind, lintegral_indicator hS,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp only [Pi.mul_apply]
  rw [hlhs_eq, lintegral_goeRescaledSymmWeight_mul_eq_factorial_mul N hF_symm,
    ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _))]
  set I := ∫⁻ x in {x : Fin N → ℝ | StrictAnti x},
    ENNReal.ofReal (goeRescaledWeight x) * F x ∂volume
  have hfac_pos : (0 : ℝ) < N.factorial := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hfac_ne0 : (N.factorial : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hfac_top : (N.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N.factorial
  rw [ENNReal.ofReal_inv_of_pos hfac_pos, ENNReal.ofReal_natCast]
  calc ENNReal.ofReal (goeRescaledNormConst N) * I
      = ENNReal.ofReal (goeRescaledNormConst N) * (((N.factorial : ℝ≥0∞)⁻¹ * N.factorial) * I) := by
          rw [ENNReal.inv_mul_cancel hfac_ne0 hfac_top, one_mul]
    _ = ((N.factorial : ℝ≥0∞)⁻¹ * ENNReal.ofReal (goeRescaledNormConst N)) *
          ((N.factorial : ℝ≥0∞) * I) := by
          ac_rfl

/-- **Symmetrization identity (signed Bochner integral form)**: for any bounded measurable
permutation-invariant `f : (Fin N → ℝ) → ℝ`, the GOE expectation of `f` on the rescaled
eigenvalues `√(N / 2) • μ` equals `(∫ f * goeRescaledSymmWeight) / (∫ goeRescaledSymmWeight)`. -/
theorem integral_goe_rescaled_symm_eq (N : ℕ) (hN : 1 ≤ N)
    {f : (Fin N → ℝ) → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (hf_symm : ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ), f (x ∘ σ) = f x) :
    ∫ g, f (fun i ↦ Real.sqrt ((N : ℝ) / 2) *
        (isHermitian_gaussianEnsemble 1 N g).eigenvalues₀
          (finCongr (Fintype.card_fin N).symm i)) ∂(gaussianMatrixMeasure N) =
      (∫ x : Fin N → ℝ, f x * goeRescaledSymmWeight x ∂volume) /
        (∫ x : Fin N → ℝ, goeRescaledSymmWeight x ∂volume) := by
  rcases hf_bdd with ⟨B, hB⟩
  let M : ℝ := max B 0
  have hM_nn : 0 ≤ M := le_max_right B 0
  have hfB (x : Fin N → ℝ) : |f x| ≤ M := (hB x).trans (le_max_left B 0)
  let evMap : (Fin N × Fin N → ℝ) → (Fin N → ℝ) := fun g i ↦ Real.sqrt ((N : ℝ) / 2) *
    (isHermitian_gaussianEnsemble 1 N g).eigenvalues₀ (finCongr (Fintype.card_fin N).symm i)
  have hev_meas : Measurable evMap := measurable_rescaled_gaussianEnsemble_one_eigenvalues N
  have hW_int : Integrable (goeRescaledSymmWeight (N := N)) volume :=
    integrable_goeRescaledSymmWeight N hN
  have hZ_pos : 0 < ∫ x : Fin N → ℝ, goeRescaledSymmWeight x ∂volume :=
    integral_goeRescaledSymmWeight_pos N hN
  have hconst_inv : (N.factorial : ℝ)⁻¹ * goeRescaledNormConst N =
      (∫ x : Fin N → ℝ, goeRescaledSymmWeight x ∂volume)⁻¹ := by
    rw [integral_goeRescaledSymmWeight_eq N hN, mul_inv, goeRescaledNormConst_def]
  have hnonneg_case : ∀ {G : (Fin N → ℝ) → ℝ}, Measurable G → (∀ x, 0 ≤ G x) → (∀ x, G x ≤ M) →
      (∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ), G (x ∘ σ) = G x) →
      Integrable (fun g ↦ G (evMap g)) (gaussianMatrixMeasure N) ∧
      Integrable (fun x ↦ G x * goeRescaledSymmWeight x) volume ∧
      ∫ g, G (evMap g) ∂(gaussianMatrixMeasure N) =
        (∫ x : Fin N → ℝ, G x * goeRescaledSymmWeight x ∂volume) /
          (∫ x : Fin N → ℝ, goeRescaledSymmWeight x ∂volume) := by
    intro G hG_meas hG_nn hG_le hG_symm
    have hG_ev_int : Integrable (fun g ↦ G (evMap g)) (gaussianMatrixMeasure N) := by
      refine (integrable_const M).mono' (hG_meas.comp hev_meas).aestronglyMeasurable ?_
      filter_upwards with g
      rw [Real.norm_eq_abs, abs_of_nonneg (hG_nn _)]
      exact hG_le _
    have hGW_int : Integrable (fun x ↦ G x * goeRescaledSymmWeight x) volume := by
      refine (hW_int.const_mul M).mono'
        (hG_meas.mul (measurable_goeRescaledSymmWeight N)).aestronglyMeasurable ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hG_nn x) (goeRescaledSymmWeight_nonneg x))]
      exact mul_le_mul_of_nonneg_right (hG_le x) (goeRescaledSymmWeight_nonneg x)
    have hlin := lintegral_goe_rescaled_symm_eq N hN
      (F := fun x ↦ ENNReal.ofReal (G x)) (ENNReal.measurable_ofReal.comp hG_meas)
      (fun σ x ↦ by simp [hG_symm σ x])
    have hlhs_ofR :
        ENNReal.ofReal (∫ g, G (evMap g) ∂(gaussianMatrixMeasure N)) =
          ∫⁻ g, ENNReal.ofReal (G (evMap g)) ∂(gaussianMatrixMeasure N) :=
      ofReal_integral_eq_lintegral_ofReal hG_ev_int (.of_forall fun g ↦ hG_nn (evMap g))
    have hnum_ofR :
        ENNReal.ofReal (∫ x, G x * goeRescaledSymmWeight x ∂volume) =
          ∫⁻ x, ENNReal.ofReal (goeRescaledSymmWeight x) * ENNReal.ofReal (G x) ∂volume := by
      rw [ofReal_integral_eq_lintegral_ofReal hGW_int
        (.of_forall fun x ↦ mul_nonneg (hG_nn x) (goeRescaledSymmWeight_nonneg x))]
      refine lintegral_congr fun x ↦ ?_
      rw [mul_comm (G x), ENNReal.ofReal_mul (goeRescaledSymmWeight_nonneg x)]
    rw [← hlhs_ofR, ← hnum_ofR, hconst_inv, ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ_pos.le),
      inv_mul_eq_div] at hlin
    have hEq := congrArg ENNReal.toReal hlin
    rw [ENNReal.toReal_ofReal (integral_nonneg fun g ↦ hG_nn (evMap g)),
      ENNReal.toReal_ofReal (div_nonneg
        (integral_nonneg fun x ↦ mul_nonneg (hG_nn x) (goeRescaledSymmWeight_nonneg x))
        hZ_pos.le)] at hEq
    exact ⟨hG_ev_int, hGW_int, hEq⟩
  let fPos : (Fin N → ℝ) → ℝ := fun x ↦ max (f x) 0
  let fNeg : (Fin N → ℝ) → ℝ := fun x ↦ max (-f x) 0
  have hpos_res := hnonneg_case (G := fPos) (hf_meas.max measurable_const)
    (fun _ ↦ le_max_right _ _)
    (fun x ↦ max_le ((le_abs_self (f x)).trans (hfB x)) hM_nn)
    (fun σ x ↦ by simp [fPos, hf_symm σ x])
  have hneg_res := hnonneg_case (G := fNeg) (hf_meas.neg.max measurable_const)
    (fun _ ↦ le_max_right _ _)
    (fun x ↦ max_le ((neg_le_abs (f x)).trans (hfB x)) hM_nn)
    (fun σ x ↦ by simp [fNeg, hf_symm σ x])
  have hf_decomp : ∀ x, f x = fPos x - fNeg x := fun x ↦ by
    simp only [fPos, fNeg]
    rcases le_total 0 (f x) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  have hlhs_sub : (fun g ↦ f (evMap g)) = fun g ↦ fPos (evMap g) - fNeg (evMap g) :=
    funext fun g ↦ hf_decomp (evMap g)
  have hrhs_sub : (fun x ↦ f x * goeRescaledSymmWeight x) =
      fun x ↦ fPos x * goeRescaledSymmWeight x - fNeg x * goeRescaledSymmWeight x :=
    funext fun x ↦ by rw [hf_decomp x, sub_mul]
  change ∫ g, f (evMap g) ∂(gaussianMatrixMeasure N) = _
  rw [hlhs_sub, integral_sub hpos_res.1 hneg_res.1, hpos_res.2.2, hneg_res.2.2,
    ← sub_div, ← integral_sub hpos_res.2.1 hneg_res.2.1, ← hrhs_sub]

/-- **Product observable specialization**: for any bounded measurable `w : ℝ → ℝ`, the GOE
expectation of `∏ i, w (x_i)` on the Hermite-rescaled eigenvalues `x_i = √(N / 2) μ_i` equals its
normalized integral against `goeRescaledSymmWeight` on `ℝ^N`. -/
theorem integral_goe_rescaled_prod_eq (N : ℕ) (hN : 1 ≤ N)
    {w : ℝ → ℝ} (hw_meas : Measurable w) (hw_bdd : ∃ C : ℝ, ∀ t, |w t| ≤ C) :
    ∫ g, (∏ i : Fin N, w (Real.sqrt ((N : ℝ) / 2) *
        (isHermitian_gaussianEnsemble 1 N g).eigenvalues₀
          (finCongr (Fintype.card_fin N).symm i))) ∂(gaussianMatrixMeasure N) =
      (∫ x : Fin N → ℝ, (∏ i : Fin N, w (x i)) * goeRescaledSymmWeight x ∂volume) /
        (∫ x : Fin N → ℝ, goeRescaledSymmWeight x ∂volume) := by
  rcases hw_bdd with ⟨C, hC⟩
  let M : ℝ := max C 0
  refine integral_goe_rescaled_symm_eq N hN (f := fun x : Fin N → ℝ ↦ ∏ i : Fin N, w (x i))
    (Finset.measurable_prod Finset.univ fun i _ ↦ hw_meas.comp (measurable_pi_apply i))
    ⟨M ^ N, fun x ↦ ?_⟩
    (fun σ x ↦ Equiv.prod_comp σ (fun i : Fin N ↦ w (x i)))
  rw [Finset.abs_prod]
  suffices ∀ s : Finset (Fin N), ∏ i ∈ s, |w (x i)| ≤ M ^ s.card by
    simpa [Fintype.card_fin] using this Finset.univ
  intro s
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.prod_cons, Finset.card_cons, pow_succ']
    exact mul_le_mul ((hC (x a)).trans (le_max_left C 0)) ih
      (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (le_max_right C 0)

end ProbabilityTheory
