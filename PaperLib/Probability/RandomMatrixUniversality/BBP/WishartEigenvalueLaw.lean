module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.TridiagonalJacobian

import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Exact Real (LOE) and Complex (LUE) Gaussian Wishart Largest-Eigenvalue Laws

This module derives from the Dumitriu--Edelman symmetric Laguerre β-ensemble eigenvalue law
(`ProbabilityTheory.lintegral_bidiagChiMeasure_symm`) the integrability and positivity of the
Laguerre β-ensemble weights (`β ≥ 1`, `laguerreLOEWeight`, `laguerreLUEWeight`) and the exact
largest-eigenvalue CDF ratios for standard real (`β = 1`, LOE) and complex (`β = 2`, LUE)
Gaussian Wishart matrices.

## Main declarations

* `ProbabilityTheory.integrableOn_laguerreBetaWeight`,
  `ProbabilityTheory.integral_laguerreBetaWeight_pos`: integrability and strict positivity of
  `laguerreBetaWeight β d` on `posOrthant (m + 1)`.
* `ProbabilityTheory.integrableOn_laguerreLOEWeight`,
  `ProbabilityTheory.integral_laguerreLOEWeight_pos`,
  `ProbabilityTheory.stdRealMatrixMeasure_eigenvalues₀_max_le`: exact real Wishart / LOE
  (`β = 1`) largest-eigenvalue CDF ratio.
* `ProbabilityTheory.integrableOn_laguerreLUEWeight`,
  `ProbabilityTheory.integral_laguerreLUEWeight_pos`,
  `ProbabilityTheory.stdComplexMatrixMeasure_eigenvalues₀_max_le`: exact complex Wishart / LUE
  (`β = 2`) largest-eigenvalue CDF ratio.
-/

public section

noncomputable section

open Complex Filter Finset Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix NNReal

namespace ProbabilityTheory

/-! ### Laguerre weight integrability and exact Wishart largest-eigenvalue CDFs -/

section WishartJointLaws

private lemma scaleTwo_lintegral {n : ℕ} (g : (Fin n → ℝ) → ℝ≥0∞) (s : Set (Fin n → ℝ))
    (hs : MeasurableSet s) :
    ∫⁻ x in (fun y i ↦ (2 : ℝ) * y i) '' s, g x ∂volume =
      ENNReal.ofReal ((2 : ℝ) ^ n) * ∫⁻ y in s, g (fun i ↦ 2 * y i) ∂volume := by
  let f : (Fin n → ℝ) → (Fin n → ℝ) := fun y i ↦ 2 * y i
  have hf_eq : f = fun y ↦ (2 : ℝ) • y := rfl
  have hf' : ∀ y ∈ s,
      HasFDerivWithinAt f ((2 : ℝ) • ContinuousLinearMap.id ℝ (Fin n → ℝ)) s y :=
    fun y _ ↦ ((hasFDerivAt_id y).const_smul (2 : ℝ)).hasFDerivWithinAt
  have hfinj : Set.InjOn f s := fun y₁ _ y₂ _ h ↦ funext fun i ↦ by
    have := congr_fun h i; linarith
  have hdet : |((2 : ℝ) • ContinuousLinearMap.id ℝ (Fin n → ℝ)).det| = (2 : ℝ) ^ n := by
    have hlin : ((2 : ℝ) • ContinuousLinearMap.id ℝ (Fin n → ℝ)).det =
        (Matrix.diagonal (fun _ : Fin n ↦ (2 : ℝ))).det := by
      rw [← det_toLin'_toContinuousLinearMap]
      congr 1; ext y i; simp [Matrix.mulVec_diagonal]
    rw [hlin, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      abs_of_pos (by positivity)]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hf' hfinj g]
  simp_rw [hdet]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- `laguerreBetaWeight β d` is integrable on `posOrthant (m + 1)` for every `β ≥ 1`. -/
theorem integrableOn_laguerreBetaWeight {β : ℕ} (hβ : 1 ≤ β) (m d : ℕ) :
    IntegrableOn (laguerreBetaWeight β d (n := m + 1)) (posOrthant (m + 1)) volume := by
  obtain ⟨_, hZ_top, _⟩ :=
    lintegral_bidiagChiMeasure_symm hβ m d (φ := fun _ ↦ 1) measurable_const (fun _ _ ↦ rfl)
  refine ⟨(measurable_laguerreBetaWeight β d (m + 1)).aestronglyMeasurable, ?_⟩
  have heq : ∫⁻ x in posOrthant (m + 1), ‖laguerreBetaWeight β d x‖ₑ ∂volume =
      ∫⁻ x in posOrthant (m + 1), ENNReal.ofReal (laguerreBetaWeight β d x) ∂volume := by
    refine setLIntegral_congr_fun (measurableSet_posOrthant (m + 1)) fun x hx ↦ ?_
    rw [Real.eNorm_eq_ofReal (laguerreBetaWeight_nonneg hx)]
  rw [HasFiniteIntegral, heq]
  exact lt_top_iff_ne_top.mpr hZ_top

/-- The normalization integral of `laguerreBetaWeight β d` over `posOrthant (m + 1)` is strictly
positive for every `β ≥ 1`. -/
theorem integral_laguerreBetaWeight_pos {β : ℕ} (hβ : 1 ≤ β) (m d : ℕ) :
    0 < ∫ x in posOrthant (m + 1), laguerreBetaWeight β d x ∂volume := by
  obtain ⟨hZ_pos, hZ_top, _⟩ :=
    lintegral_bidiagChiMeasure_symm hβ m d (φ := fun _ ↦ 1) measurable_const (fun _ _ ↦ rfl)
  have hnonneg :
      ∀ᵐ x ∂(volume.restrict (posOrthant (m + 1))), 0 ≤ laguerreBetaWeight β d x :=
    (ae_restrict_iff' (measurableSet_posOrthant (m + 1))).mpr
      (Eventually.of_forall fun _ hx ↦ laguerreBetaWeight_nonneg hx)
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg
    (measurable_laguerreBetaWeight β d (m + 1)).aestronglyMeasurable]
  exact ENNReal.toReal_pos hZ_pos.ne' hZ_top

/-- `laguerreLOEWeight d` is integrable on `posOrthant (m + 1)`. -/
theorem integrableOn_laguerreLOEWeight (m d : ℕ) :
    IntegrableOn (laguerreLOEWeight d (n := m + 1)) (posOrthant (m + 1)) volume := by
  have heq : (laguerreLOEWeight d (n := m + 1)) = laguerreBetaWeight 1 d :=
    funext fun x ↦ (laguerreBetaWeight_one d x).symm
  rw [heq]
  exact integrableOn_laguerreBetaWeight le_rfl m d

/-- The normalization integral of `laguerreLOEWeight d` over `posOrthant (m + 1)` is strictly
positive. -/
theorem integral_laguerreLOEWeight_pos (m d : ℕ) :
    0 < ∫ x in posOrthant (m + 1), laguerreLOEWeight d x ∂volume := by
  have heq : (laguerreLOEWeight d (n := m + 1)) = laguerreBetaWeight 1 d :=
    funext fun x ↦ (laguerreBetaWeight_one d x).symm
  rw [heq]
  exact integral_laguerreBetaWeight_pos le_rfl m d

private lemma laguerreLUEWeight_nonneg {m d : ℕ} {y : Fin (m + 1) → ℝ}
    (hy : y ∈ posOrthant (m + 1)) : 0 ≤ laguerreLUEWeight d y := by
  rw [laguerreLUEWeight_def]
  exact mul_nonneg
    (Finset.prod_nonneg fun i _ ↦ mul_nonneg (pow_nonneg ((mem_posOrthant.mp hy) i).le _)
      (Real.exp_pos _).le)
    (Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j _ ↦ sq_nonneg _)

/-- `laguerreLUEWeight d` is integrable on `posOrthant (m + 1)`. -/
theorem integrableOn_laguerreLUEWeight (m d : ℕ) :
    IntegrableOn (laguerreLUEWeight d (n := m + 1)) (posOrthant (m + 1)) volume := by
  have hmeas : Measurable (laguerreLUEWeight d (n := m + 1)) := by
    have heq : (laguerreLUEWeight d (n := m + 1)) = fun x ↦
        (∏ i : Fin (m + 1), (x i) ^ d * Real.exp (-(x i))) *
          (∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i, (x j - x i) ^ 2) :=
      funext fun x ↦ laguerreLUEWeight_def d x
    rw [heq]
    refine (Finset.measurable_prod _ fun i _ ↦
      ((measurable_pi_apply i).pow_const d).mul
        (Real.measurable_exp.comp (measurable_pi_apply i).neg)).mul ?_
    exact Finset.measurable_prod _ fun i _ ↦ Finset.measurable_prod _ fun j _ ↦
      ((measurable_pi_apply j).sub (measurable_pi_apply i)).pow_const 2
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  obtain ⟨_, hZ_top, _⟩ :=
    lintegral_bidiagChiMeasure_symm (β := 2) (by omega) m d (φ := fun _ ↦ 1)
      measurable_const (fun _ _ ↦ rfl)
  have himg : (fun y : Fin (m + 1) → ℝ ↦ fun i ↦ (2 : ℝ) * y i) '' posOrthant (m + 1) =
      posOrthant (m + 1) := by
    ext x; simp only [Set.mem_image, mem_posOrthant]
    exact ⟨fun ⟨y, hy, hxy⟩ i ↦ by rw [← hxy]; linarith [hy i],
      fun hx ↦ ⟨fun i ↦ x i / 2, fun i ↦ half_pos (hx i), funext fun i ↦ by ring⟩⟩
  have hsc := scaleTwo_lintegral
    (fun x : Fin (m + 1) → ℝ ↦ ENNReal.ofReal (laguerreBetaWeight 2 d x))
    (posOrthant (m + 1)) (measurableSet_posOrthant (m + 1))
  rw [himg] at hsc
  simp_rw [laguerreBetaWeight_two_smul,
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ _)] at hsc
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hsc
  have hfin :
      ∫⁻ y in posOrthant (m + 1), ENNReal.ofReal (laguerreLUEWeight d y) ∂volume ≠ ⊤ := by
    intro htop
    have hc1 : ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hc2 : ENNReal.ofReal ((2 : ℝ) ^ ((m + 1) * d + (m + 1) * ((m + 1) - 1))) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    rw [htop, ENNReal.mul_top hc2, ENNReal.mul_top hc1] at hsc
    exact hZ_top hsc
  have heq : ∫⁻ y in posOrthant (m + 1), ‖laguerreLUEWeight d y‖ₑ ∂volume =
      ∫⁻ y in posOrthant (m + 1), ENNReal.ofReal (laguerreLUEWeight d y) ∂volume :=
    setLIntegral_congr_fun (measurableSet_posOrthant (m + 1)) fun y hy ↦
      Real.eNorm_eq_ofReal (laguerreLUEWeight_nonneg hy)
  rw [HasFiniteIntegral, heq]
  exact lt_top_iff_ne_top.mpr hfin

/-- The normalization integral of `laguerreLUEWeight d` over `posOrthant (m + 1)` is strictly
positive. -/
theorem integral_laguerreLUEWeight_pos (m d : ℕ) :
    0 < ∫ x in posOrthant (m + 1), laguerreLUEWeight d x ∂volume := by
  obtain ⟨hZ_pos, _, _⟩ :=
    lintegral_bidiagChiMeasure_symm (β := 2) (by omega) m d (φ := fun _ ↦ 1)
      measurable_const (fun _ _ ↦ rfl)
  have himg : (fun y : Fin (m + 1) → ℝ ↦ fun i ↦ (2 : ℝ) * y i) '' posOrthant (m + 1) =
      posOrthant (m + 1) := by
    ext x; simp only [Set.mem_image, mem_posOrthant]
    exact ⟨fun ⟨y, hy, hxy⟩ i ↦ by rw [← hxy]; linarith [hy i],
      fun hx ↦ ⟨fun i ↦ x i / 2, fun i ↦ half_pos (hx i), funext fun i ↦ by ring⟩⟩
  have hsc := scaleTwo_lintegral
    (fun x : Fin (m + 1) → ℝ ↦ ENNReal.ofReal (laguerreBetaWeight 2 d x))
    (posOrthant (m + 1)) (measurableSet_posOrthant (m + 1))
  rw [himg] at hsc
  simp_rw [laguerreBetaWeight_two_smul,
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ _)] at hsc
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hsc
  have hne0 :
      ∫⁻ y in posOrthant (m + 1), ENNReal.ofReal (laguerreLUEWeight d y) ∂volume ≠ 0 := by
    intro h0; rw [h0, mul_zero, mul_zero] at hsc; exact hZ_pos.ne' hsc
  have hnonneg : ∀ y ∈ posOrthant (m + 1), 0 ≤ laguerreLUEWeight d y := fun _ hy ↦
    laguerreLUEWeight_nonneg hy
  have hnetop :
      ∫⁻ y in posOrthant (m + 1), ENNReal.ofReal (laguerreLUEWeight d y) ∂volume ≠ ⊤ := by
    have hint := integrableOn_laguerreLUEWeight m d
    have heq : ∫⁻ y in posOrthant (m + 1), ENNReal.ofReal (laguerreLUEWeight d y) ∂volume =
        ∫⁻ y in posOrthant (m + 1), ‖laguerreLUEWeight d y‖ₑ ∂volume :=
      setLIntegral_congr_fun (measurableSet_posOrthant (m + 1)) fun y hy ↦
        (Real.eNorm_eq_ofReal (hnonneg y hy)).symm
    rw [heq]; exact hint.2.ne
  have hnonneg_ae :
      ∀ᵐ y ∂(volume.restrict (posOrthant (m + 1))), 0 ≤ laguerreLUEWeight d y :=
    (ae_restrict_iff' (measurableSet_posOrthant (m + 1))).mpr (Eventually.of_forall hnonneg)
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg_ae
    (integrableOn_laguerreLUEWeight m d).aestronglyMeasurable]
  exact ENNReal.toReal_pos hne0 hnetop

private lemma measure_bidiagChiMeasure_max_le {β : ℕ} (hβ : 1 ≤ β) (m d : ℕ) (t : ℝ) :
    (bidiagChiMeasure β m d)
        {p | (isHermitian_bidiagGram p.1 p.2).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact Nat.succ_pos m⟩ ≤ t} =
      (∫⁻ x in Set.univ.pi (fun _ : Fin (m + 1) ↦ Set.Ioo 0 t),
        ENNReal.ofReal (laguerreBetaWeight β d x) ∂volume) /
      (∫⁻ x in posOrthant (m + 1), ENNReal.ofReal (laguerreBetaWeight β d x) ∂volume) := by
  let S_le : Set (Fin (m + 1) → ℝ) := {x | ∀ i : Fin (m + 1), x i ≤ t}
  have hSle_meas : MeasurableSet S_le := by
    have : S_le = ⋂ i : Fin (m + 1), {x : Fin (m + 1) → ℝ | x i ≤ t} := by
      ext x; simp [S_le]
    rw [this]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le (measurable_pi_apply i) measurable_const
  let φ : (Fin (m + 1) → ℝ) → ℝ≥0∞ := S_le.indicator 1
  have hφ_meas : Measurable φ := measurable_const.indicator hSle_meas
  have hφ_symm : ∀ (σ : Equiv.Perm (Fin (m + 1))) (x : Fin (m + 1) → ℝ),
      φ (x ∘ σ) = φ x := by
    intro σ x
    have hiff : x ∘ σ ∈ S_le ↔ x ∈ S_le := by
      simp only [S_le, Set.mem_ofPred, Function.comp_apply]
      exact ⟨fun h i ↦ by simpa using h (σ.symm i), fun h i ↦ h (σ i)⟩
    dsimp only [φ]
    by_cases hx : x ∈ S_le
    · rw [Set.indicator_of_mem (hiff.mpr hx), Set.indicator_of_mem hx]; rfl
    · rw [Set.indicator_of_notMem (mt hiff.mp hx), Set.indicator_of_notMem hx]
  obtain ⟨_, _, hsymm⟩ := lintegral_bidiagChiMeasure_symm hβ m d hφ_meas hφ_symm
  have hset_eq : {p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) |
      (isHermitian_bidiagGram p.1 p.2).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; exact Nat.succ_pos m⟩ ≤ t} =
      (fun p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) ↦ fun i : Fin (m + 1) ↦
        (isHermitian_bidiagGram p.1 p.2).eigenvalues₀
          ⟨i.val, by rw [Fintype.card_fin]; exact i.isLt⟩) ⁻¹' S_le := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred, Set.mem_preimage, S_le]
    exact ⟨fun h i ↦
      ((isHermitian_bidiagGram x y).eigenvalues₀_antitone (Fin.zero_le _)).trans h,
      fun h ↦ h 0⟩
  have hmeas_eig : Measurable fun p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) ↦
      (fun i : Fin (m + 1) ↦
        (isHermitian_bidiagGram p.1 p.2).eigenvalues₀
          ⟨i.val, by rw [Fintype.card_fin]; exact i.isLt⟩) :=
    Measurable.of_eval fun i ↦ (continuous_apply _).measurable.comp
      (continuous_eigenvalues₀_of_continuous continuous_bidiagGram
        (fun p ↦ isHermitian_bidiagGram p.1 p.2)).measurable
  have hLHS : (bidiagChiMeasure β m d)
        {p | (isHermitian_bidiagGram p.1 p.2).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact Nat.succ_pos m⟩ ≤ t} =
      ∫⁻ p, φ (fun i ↦ (isHermitian_bidiagGram p.1 p.2).eigenvalues₀
          ⟨i.val, by rw [Fintype.card_fin]; exact i.isLt⟩)
        ∂(bidiagChiMeasure β m d) := by
    rw [hset_eq, ← lintegral_indicator_one (hSle_meas.preimage hmeas_eig)]
    refine lintegral_congr fun p ↦ ?_
    dsimp only [φ]
    by_cases hp : (fun i : Fin (m + 1) ↦
        (isHermitian_bidiagGram p.1 p.2).eigenvalues₀
          ⟨i.val, by rw [Fintype.card_fin]; exact i.isLt⟩) ∈ S_le
    · have hp' : p ∈ (fun p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) ↦ fun i : Fin (m + 1) ↦
          (isHermitian_bidiagGram p.1 p.2).eigenvalues₀
            ⟨i.val, by rw [Fintype.card_fin]; exact i.isLt⟩) ⁻¹' S_le := hp
      rw [Set.indicator_of_mem hp', Set.indicator_of_mem hp]; rfl
    · have hp' : p ∉ (fun p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) ↦ fun i : Fin (m + 1) ↦
          (isHermitian_bidiagGram p.1 p.2).eigenvalues₀
            ⟨i.val, by rw [Fintype.card_fin]; exact i.isLt⟩) ⁻¹' S_le := hp
      rw [Set.indicator_of_notMem hp', Set.indicator_of_notMem hp]
  have hnum : ∫⁻ x in posOrthant (m + 1),
        φ x * ENNReal.ofReal (laguerreBetaWeight β d x) ∂volume =
      ∫⁻ x in Set.univ.pi (fun _ : Fin (m + 1) ↦ Set.Ioo 0 t),
        ENNReal.ofReal (laguerreBetaWeight β d x) ∂volume := by
    let B_oc : Set (Fin (m + 1) → ℝ) := Set.univ.pi (fun _ : Fin (m + 1) ↦ Set.Ioc 0 t)
    let B_oo : Set (Fin (m + 1) → ℝ) := Set.univ.pi (fun _ : Fin (m + 1) ↦ Set.Ioo 0 t)
    have hinter : posOrthant (m + 1) ∩ S_le = B_oc := by
      ext x; simp [B_oc, S_le, Set.mem_Ioc, forall_and]
    have hB_oc_eq : ∫⁻ x in posOrthant (m + 1),
          φ x * ENNReal.ofReal (laguerreBetaWeight β d x) ∂volume =
        ∫⁻ x in B_oc, ENNReal.ofReal (laguerreBetaWeight β d x) ∂volume := by
      rw [← hinter, ← lintegral_indicator (measurableSet_posOrthant (m + 1)),
        ← lintegral_indicator ((measurableSet_posOrthant (m + 1)).inter hSle_meas)]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx1 : x ∈ posOrthant (m + 1)
      · by_cases hx2 : x ∈ S_le
        · have hx12 : x ∈ posOrthant (m + 1) ∩ S_le := ⟨hx1, hx2⟩
          rw [Set.indicator_of_mem hx1, Set.indicator_of_mem hx12]
          simp [φ, hx2]
        · have hx12 : x ∉ posOrthant (m + 1) ∩ S_le := fun h ↦ hx2 h.2
          rw [Set.indicator_of_mem hx1, Set.indicator_of_notMem hx12]
          simp [φ, hx2]
      · have hx12 : x ∉ posOrthant (m + 1) ∩ S_le := fun h ↦ hx1 h.1
        rw [Set.indicator_of_notMem hx1, Set.indicator_of_notMem hx12]
    have hae_box : (B_oc : Set (Fin (m + 1) → ℝ)) =ᵐ[volume] B_oo := by
      have hsub : B_oo ⊆ B_oc := fun x hx i _ ↦
        ⟨(hx i (Set.mem_univ i)).1, (hx i (Set.mem_univ i)).2.le⟩
      have hdiff_sub :
          B_oc \ B_oo ⊆ ⋃ i : Fin (m + 1), {x : Fin (m + 1) → ℝ | x i = t} := by
        intro x ⟨hoc, hoo⟩
        simp only [B_oo, Set.mem_univ_pi, Set.mem_Ioo, not_forall] at hoo
        obtain ⟨i, hi⟩ := hoo
        have hioc := hoc i (Set.mem_univ i)
        have hxi : x i = t := by
          by_contra hne
          exact hi ⟨hioc.1, lt_of_le_of_ne hioc.2 hne⟩
        exact Set.mem_iUnion.mpr ⟨i, hxi⟩
      have hnull : volume (⋃ i : Fin (m + 1), {x : Fin (m + 1) → ℝ | x i = t}) = 0 := by
        refine measure_iUnion_null fun i ↦ ?_
        let L : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
        have hpre : {x : Fin (m + 1) → ℝ | x i = t} =
            (fun x : Fin (m + 1) → ℝ ↦ x - fun _ ↦ t) ⁻¹'
              (LinearMap.ker L : Set (Fin (m + 1) → ℝ)) := by
          ext x; simp [L, sub_eq_zero]
        have hker_eq : (LinearMap.ker L : Set (Fin (m + 1) → ℝ)) =
            (fun x : Fin (m + 1) → ℝ ↦ x i) ⁻¹' {0} := by
          ext x; simp [L]
        have hker_meas : MeasurableSet (LinearMap.ker L : Set (Fin (m + 1) → ℝ)) := by
          rw [hker_eq]
          exact (measurableSet_singleton (0 : ℝ)).preimage (measurable_pi_apply i)
        have hmp := MeasureTheory.measurePreserving_sub_right volume (fun _ : Fin (m + 1) ↦ t)
        rw [hpre, hmp.measure_preimage hker_meas.nullMeasurableSet]
        refine MeasureTheory.Measure.addHaar_submodule volume (LinearMap.ker L) ?_
        intro htop
        have hmem : Pi.single i (1 : ℝ) ∈ LinearMap.ker L := htop.symm ▸ Submodule.mem_top
        simp [L] at hmem
      exact ae_eq_set.mpr ⟨measure_mono_null hdiff_sub hnull,
        by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]⟩
    rw [hB_oc_eq]
    exact setLIntegral_congr hae_box
  rw [hLHS, hsymm, hnum]

/-- **Exact real Wishart / LOE (`β = 1`) largest-eigenvalue CDF**: under
`stdRealMatrixMeasure (m + 1) (d + (m + 1))`, the probability that the largest eigenvalue of
`(X.map ofReal) * (X.map ofReal)ᴴ` is `≤ t` equals the ratio of Bochner integrals of
`laguerreLOEWeight d` over `(0, t)^{m + 1}` and `(0, ∞)^{m + 1}`. -/
theorem stdRealMatrixMeasure_eigenvalues₀_max_le (m d : ℕ) (t : ℝ) :
    (stdRealMatrixMeasure (m + 1) (d + (m + 1))).real
        {X | (Matrix.isHermitian_mul_conjTranspose_self (X.map Complex.ofReal)).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact Nat.succ_pos m⟩ ≤ t} =
      (∫ x in Set.univ.pi (fun _ : Fin (m + 1) ↦ Set.Ioo 0 t),
        laguerreLOEWeight d x ∂volume) /
      (∫ x in posOrthant (m + 1), laguerreLOEWeight d x ∂volume) := by
  have hS_meas : MeasurableSet
      {v : Fin (Fintype.card (Fin (m + 1))) → ℝ |
        v ⟨0, by rw [Fintype.card_fin]; exact Nat.succ_pos m⟩ ≤ t} :=
    measurableSet_le (measurable_pi_apply _) measurable_const
  have hmeas_X : Measurable fun X : Matrix (Fin (m + 1)) (Fin (d + (m + 1))) ℝ ↦
      (Matrix.isHermitian_mul_conjTranspose_self (X.map Complex.ofReal)).eigenvalues₀ := by
    have hcont_mat : Continuous fun X : Matrix (Fin (m + 1)) (Fin (d + (m + 1))) ℝ ↦
        X.map Complex.ofReal * (X.map Complex.ofReal)ᴴ := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply]
      fun_prop
    exact (continuous_eigenvalues₀_of_continuous hcont_mat
      (fun X ↦ Matrix.isHermitian_mul_conjTranspose_self (X.map Complex.ofReal))).measurable
  have hmeas_p : Measurable fun p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) ↦
      (isHermitian_bidiagGram p.1 p.2).eigenvalues₀ :=
    (continuous_eigenvalues₀_of_continuous continuous_bidiagGram
      (fun p ↦ isHermitian_bidiagGram p.1 p.2)).measurable
  have hlaw := congr_arg
    (fun μ ↦ μ {v : Fin (Fintype.card (Fin (m + 1))) → ℝ |
      v ⟨0, by rw [Fintype.card_fin]; exact Nat.succ_pos m⟩ ≤ t})
    (map_eigenvalues₀_stdRealMatrixMeasure m d)
  rw [Measure.map_apply hmeas_X hS_meas, Measure.map_apply hmeas_p hS_meas] at hlaw
  have hset_X : {X : Matrix (Fin (m + 1)) (Fin (d + (m + 1))) ℝ |
        (Matrix.isHermitian_mul_conjTranspose_self (X.map Complex.ofReal)).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact Nat.succ_pos m⟩ ≤ t} =
      (fun X : Matrix (Fin (m + 1)) (Fin (d + (m + 1))) ℝ ↦
        (Matrix.isHermitian_mul_conjTranspose_self (X.map Complex.ofReal)).eigenvalues₀) ⁻¹'
      {v : Fin (Fintype.card (Fin (m + 1))) → ℝ |
        v ⟨0, by rw [Fintype.card_fin]; exact Nat.succ_pos m⟩ ≤ t} := rfl
  have hset_p : (fun p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) ↦
        (isHermitian_bidiagGram p.1 p.2).eigenvalues₀) ⁻¹'
      {v : Fin (Fintype.card (Fin (m + 1))) → ℝ |
        v ⟨0, by rw [Fintype.card_fin]; exact Nat.succ_pos m⟩ ≤ t} =
      {p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) |
        (isHermitian_bidiagGram p.1 p.2).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact Nat.succ_pos m⟩ ≤ t} := rfl
  rw [Measure.real_def, hset_X, hlaw, hset_p,
    measure_bidiagChiMeasure_max_le le_rfl m d t, ENNReal.toReal_div]
  have heq : (laguerreBetaWeight 1 d (n := m + 1)) = laguerreLOEWeight d :=
    funext fun x ↦ laguerreBetaWeight_one d x
  simp_rw [heq]
  have hsub : Set.univ.pi (fun _ : Fin (m + 1) ↦ Set.Ioo 0 t) ⊆ posOrthant (m + 1) :=
    fun x hx ↦ mem_posOrthant.mpr fun i ↦ (hx i (Set.mem_univ i)).1
  have hmeas_box : MeasurableSet (Set.univ.pi (fun _ : Fin (m + 1) ↦ Set.Ioo 0 t)) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hnn_all :
      ∀ᵐ x ∂(volume.restrict (posOrthant (m + 1))), 0 ≤ laguerreLOEWeight d x :=
    (ae_restrict_iff' (measurableSet_posOrthant (m + 1))).mpr (Eventually.of_forall fun x hx ↦ by
      rw [← laguerreBetaWeight_one]; exact laguerreBetaWeight_nonneg hx)
  have hnn_box :
      ∀ᵐ x ∂(volume.restrict (Set.univ.pi (fun _ : Fin (m + 1) ↦ Set.Ioo 0 t))),
        0 ≤ laguerreLOEWeight d x :=
    (ae_restrict_iff' hmeas_box).mpr (Eventually.of_forall fun x hx ↦ by
      rw [← laguerreBetaWeight_one]; exact laguerreBetaWeight_nonneg (hsub hx))
  have hasm : AEStronglyMeasurable (laguerreLOEWeight d (n := m + 1)) volume :=
    (heq ▸ measurable_laguerreBetaWeight 1 d (m + 1)).aestronglyMeasurable
  rw [← integral_eq_lintegral_of_nonneg_ae hnn_box hasm.restrict,
    ← integral_eq_lintegral_of_nonneg_ae hnn_all hasm.restrict]

/-- **Exact complex Wishart / LUE (`β = 2`) largest-eigenvalue CDF**: under
`stdComplexMatrixMeasure (m + 1) (d + (m + 1))` (whose entries have `E[|z|^2] = 2`), the
probability that the largest eigenvalue of `X * Xᴴ` is `≤ 2 * t` (equivalently, the largest
eigenvalue of `((1 / √2) • X) * ((1 / √2) • X)ᴴ` with unit entry variance is `≤ t`) equals the
ratio of Bochner integrals of `laguerreLUEWeight d` over `(0, t)^{m + 1}` and `(0, ∞)^{m + 1}`. -/
theorem stdComplexMatrixMeasure_eigenvalues₀_max_le (m d : ℕ) (t : ℝ) :
    (stdComplexMatrixMeasure (m + 1) (d + (m + 1))).real
        {X | (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact Nat.succ_pos m⟩ ≤ 2 * t} =
      (∫ x in Set.univ.pi (fun _ : Fin (m + 1) ↦ Set.Ioo 0 t),
        laguerreLUEWeight d x ∂volume) /
      (∫ x in posOrthant (m + 1), laguerreLUEWeight d x ∂volume) := by
  have hS_meas : MeasurableSet
      {v : Fin (Fintype.card (Fin (m + 1))) → ℝ |
        v ⟨0, by rw [Fintype.card_fin]; exact Nat.succ_pos m⟩ ≤ 2 * t} :=
    measurableSet_le (measurable_pi_apply _) measurable_const
  have hmeas_X : Measurable fun X : Matrix (Fin (m + 1)) (Fin (d + (m + 1))) ℂ ↦
      (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀ := by
    have hcont_mat :
        Continuous fun X : Matrix (Fin (m + 1)) (Fin (d + (m + 1))) ℂ ↦ X * Xᴴ := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      fun_prop
    exact (continuous_eigenvalues₀_of_continuous hcont_mat
      (fun X ↦ Matrix.isHermitian_mul_conjTranspose_self X)).measurable
  have hmeas_p : Measurable fun p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) ↦
      (isHermitian_bidiagGram p.1 p.2).eigenvalues₀ :=
    (continuous_eigenvalues₀_of_continuous continuous_bidiagGram
      (fun p ↦ isHermitian_bidiagGram p.1 p.2)).measurable
  have hlaw := congr_arg
    (fun μ ↦ μ {v : Fin (Fintype.card (Fin (m + 1))) → ℝ |
      v ⟨0, by rw [Fintype.card_fin]; exact Nat.succ_pos m⟩ ≤ 2 * t})
    (map_eigenvalues₀_stdComplexMatrixMeasure m d)
  rw [Measure.map_apply hmeas_X hS_meas, Measure.map_apply hmeas_p hS_meas] at hlaw
  have hset_X : {X : Matrix (Fin (m + 1)) (Fin (d + (m + 1))) ℂ |
        (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact Nat.succ_pos m⟩ ≤ 2 * t} =
      (fun X : Matrix (Fin (m + 1)) (Fin (d + (m + 1))) ℂ ↦
        (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀) ⁻¹'
      {v : Fin (Fintype.card (Fin (m + 1))) → ℝ |
        v ⟨0, by rw [Fintype.card_fin]; exact Nat.succ_pos m⟩ ≤ 2 * t} := rfl
  have hset_p : (fun p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) ↦
        (isHermitian_bidiagGram p.1 p.2).eigenvalues₀) ⁻¹'
      {v : Fin (Fintype.card (Fin (m + 1))) → ℝ |
        v ⟨0, by rw [Fintype.card_fin]; exact Nat.succ_pos m⟩ ≤ 2 * t} =
      {p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) |
        (isHermitian_bidiagGram p.1 p.2).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact Nat.succ_pos m⟩ ≤ 2 * t} := rfl
  rw [Measure.real_def, hset_X, hlaw, hset_p,
    measure_bidiagChiMeasure_max_le (by omega : 1 ≤ 2) m d (2 * t)]
  have hmeas_box : MeasurableSet (Set.univ.pi (fun _ : Fin (m + 1) ↦ Set.Ioo 0 t)) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have himg_box : (fun y : Fin (m + 1) → ℝ ↦ fun i ↦ (2 : ℝ) * y i) ''
      Set.univ.pi (fun _ : Fin (m + 1) ↦ Set.Ioo 0 t) =
      Set.univ.pi (fun _ : Fin (m + 1) ↦ Set.Ioo 0 (2 * t)) := by
    ext x
    simp only [Set.mem_image, Set.mem_univ_pi, Set.mem_Ioo]
    constructor
    · rintro ⟨y, hy, rfl⟩ i
      exact ⟨by linarith [(hy i).1], by linarith [(hy i).2]⟩
    · intro hx
      refine ⟨fun i ↦ x i / 2, fun i ↦ ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩,
        funext fun i ↦ by ring⟩
  have himg_pos :
      (fun y : Fin (m + 1) → ℝ ↦ fun i ↦ (2 : ℝ) * y i) '' posOrthant (m + 1) =
        posOrthant (m + 1) := by
    ext x; simp only [Set.mem_image, mem_posOrthant]
    exact ⟨fun ⟨y, hy, hxy⟩ i ↦ by rw [← hxy]; linarith [hy i],
      fun hx ↦ ⟨fun i ↦ x i / 2, fun i ↦ half_pos (hx i), funext fun i ↦ by ring⟩⟩
  have hnum_sc := scaleTwo_lintegral
    (fun x : Fin (m + 1) → ℝ ↦ ENNReal.ofReal (laguerreBetaWeight 2 d x))
    (Set.univ.pi (fun _ : Fin (m + 1) ↦ Set.Ioo 0 t)) hmeas_box
  have hden_sc := scaleTwo_lintegral
    (fun x : Fin (m + 1) → ℝ ↦ ENNReal.ofReal (laguerreBetaWeight 2 d x))
    (posOrthant (m + 1)) (measurableSet_posOrthant (m + 1))
  rw [himg_box] at hnum_sc
  rw [himg_pos] at hden_sc
  simp_rw [laguerreBetaWeight_two_smul,
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ _)] at hnum_sc hden_sc
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hnum_sc hden_sc
  rw [hnum_sc, hden_sc, ← mul_assoc, ← mul_assoc]
  have hc_ne0 : ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) *
      ENNReal.ofReal ((2 : ℝ) ^ ((m + 1) * d + (m + 1) * ((m + 1) - 1))) ≠ 0 :=
    (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      (ENNReal.ofReal_pos.mpr (by positivity)).ne').ne'
  have hc_top : ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) *
      ENNReal.ofReal ((2 : ℝ) ^ ((m + 1) * d + (m + 1) * ((m + 1) - 1))) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  rw [ENNReal.mul_div_mul_left _ _ hc_ne0 hc_top, ENNReal.toReal_div]
  have hsub : Set.univ.pi (fun _ : Fin (m + 1) ↦ Set.Ioo 0 t) ⊆ posOrthant (m + 1) :=
    fun x hx ↦ mem_posOrthant.mpr fun i ↦ (hx i (Set.mem_univ i)).1
  have hnn_all :
      ∀ᵐ y ∂(volume.restrict (posOrthant (m + 1))), 0 ≤ laguerreLUEWeight d y :=
    (ae_restrict_iff' (measurableSet_posOrthant (m + 1))).mpr
      (Eventually.of_forall fun _ hy ↦ laguerreLUEWeight_nonneg hy)
  have hnn_box :
      ∀ᵐ y ∂(volume.restrict (Set.univ.pi (fun _ : Fin (m + 1) ↦ Set.Ioo 0 t))),
        0 ≤ laguerreLUEWeight d y :=
    (ae_restrict_iff' hmeas_box).mpr
      (Eventually.of_forall fun _ hy ↦ laguerreLUEWeight_nonneg (hsub hy))
  have hasm : AEStronglyMeasurable (laguerreLUEWeight d (n := m + 1)) volume := by
    have hmeas : Measurable (laguerreLUEWeight d (n := m + 1)) := by
      have heq : (laguerreLUEWeight d (n := m + 1)) = fun x ↦
          (∏ i : Fin (m + 1), (x i) ^ d * Real.exp (-(x i))) *
            (∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i, (x j - x i) ^ 2) :=
        funext fun x ↦ laguerreLUEWeight_def d x
      rw [heq]
      refine (Finset.measurable_prod _ fun i _ ↦
        ((measurable_pi_apply i).pow_const d).mul
          (Real.measurable_exp.comp (measurable_pi_apply i).neg)).mul ?_
      exact Finset.measurable_prod _ fun i _ ↦ Finset.measurable_prod _ fun j _ ↦
        ((measurable_pi_apply j).sub (measurable_pi_apply i)).pow_const 2
    exact hmeas.aestronglyMeasurable
  rw [← integral_eq_lintegral_of_nonneg_ae hnn_box hasm.restrict,
    ← integral_eq_lintegral_of_nonneg_ae hnn_all hasm.restrict]

end WishartJointLaws

end ProbabilityTheory
