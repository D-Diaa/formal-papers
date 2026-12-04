module

public import PaperLib.Analysis.Fourier.FourierStieltjesMeasure

import PaperLib.Analysis.Fourier.AbsFourierSeries
import PaperLib.Analysis.Fourier.InghamInequality.Upper
import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.PSeries
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

/-!
# Krein's Local and Global Fourier–Stieltjes Representation Criteria

This module establishes M. G. Krein's (1943) local Fourier–Stieltjes representation theorem on
compact symmetric intervals $[-\alpha, \alpha]$ ($\alpha > 0$) together with the global
Bochner–Schoenberg–Eberlein criterion on $\mathbb{R}$, formulated on
`MeasureTheory.ComplexMeasure ℝ` under standard Lean axioms.

1. **Local and global Krein boundedness**:
   `MeasureTheory.ComplexMeasure.IsKreinBoundedOn α C g` and
   `MeasureTheory.ComplexMeasure.IsKreinBounded C g` express the uniform trigonometric-polynomial
   duality bound $\bigl|\sum_j c_j g(t_j)\bigr| \le C \sup_{x \in \mathbb{R}}
   \bigl|\sum_j c_j e^{i t_j x}\bigr|$ for frequencies in $[-\alpha, \alpha]$ and in $\mathbb{R}$,
   respectively, with equivalent `⨆` and `BoundedContinuousFunction`-norm characterizations and
   necessity for `MeasureTheory.ComplexMeasure.fourierStieltjesIntegral μ`.
2. **Local and global representation theorems**:
   Combining periodic compact-interval Hahn–Banach extensions, sequential weak-$\ast$ compactness
   and complex Riesz–Markov representation on $C_0(\mathbb{R}, \mathbb{C})$ from
   `PaperLib.Analysis.Fourier.FourierStieltjesMeasure`, and periodization of the band-limited
   Fejér test kernel $e^{i t x}\mathrm{sinc}^2(\delta x)$ via
   `FourierSeries.hasSum_periodicFourierCoeff_mul_exp`, we prove
   `MeasureTheory.ComplexMeasure.exists_complexMeasure_fourierStieltjesIntegral_eq_on_Icc` and
   `MeasureTheory.ComplexMeasure.exists_complexMeasure_fourierStieltjesIntegral_eq` (together with
   necessary-and-sufficient `iff` characterizations and global uniqueness).
3. **Non-vacuity and continuity-sharpness witnesses**:
   Pure exponential characters satisfy `IsKreinBounded 1`, whereas the discontinuous origin
   indicator $\mathbf{1}_{\{0\}}$ satisfies `IsKreinBounded 1` by ergodic Cesàro averaging yet
   admits no `ComplexMeasure ℝ` representation on any $[-\alpha, \alpha]$ ($\alpha > 0$),
   confirming that continuity of $g$ is indispensable.

## Main declarations

* `MeasureTheory.ComplexMeasure.IsKreinBoundedOn`, `MeasureTheory.ComplexMeasure.IsKreinBounded`,
  `MeasureTheory.ComplexMeasure.isKreinBoundedOn_iff_iSup`,
  `MeasureTheory.ComplexMeasure.isKreinBoundedOn_iff_bcfNorm`,
  `MeasureTheory.ComplexMeasure.isKreinBounded_iff_iSup`,
  `MeasureTheory.ComplexMeasure.isKreinBounded_iff_bcfNorm`,
  `MeasureTheory.ComplexMeasure.isKreinBounded_iff_forall_isKreinBoundedOn`,
  `MeasureTheory.ComplexMeasure.isKreinBoundedOn_fourierStieltjesIntegral`,
  `MeasureTheory.ComplexMeasure.isKreinBounded_fourierStieltjesIntegral`
* `MeasureTheory.ComplexMeasure.exists_complexMeasure_fourierStieltjesIntegral_eq_on_Icc`,
  `MeasureTheory.ComplexMeasure.exists_complexMeasure_fourierStieltjesIntegral_eq_on_Icc_iff`,
  `MeasureTheory.ComplexMeasure.exists_complexMeasure_fourierStieltjesIntegral_eq`,
  `MeasureTheory.ComplexMeasure.existsUnique_complexMeasure_fourierStieltjesIntegral_eq`,
  `MeasureTheory.ComplexMeasure.exists_complexMeasure_fourierStieltjesIntegral_eq_iff`
* `MeasureTheory.ComplexMeasure.isKreinBounded_exp_mul`,
  `MeasureTheory.ComplexMeasure.isKreinBoundedOn_exp_mul`,
  `MeasureTheory.ComplexMeasure.originIndicator`,
  `MeasureTheory.ComplexMeasure.isKreinBounded_originIndicator`,
  `MeasureTheory.ComplexMeasure.isKreinBoundedOn_originIndicator`,
  `MeasureTheory.ComplexMeasure.not_exists_complexMeasure_originIndicator_Icc`,
  `MeasureTheory.ComplexMeasure.not_exists_complexMeasure_originIndicator`
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal FourierTransform Interval NNReal Real ZeroAtInfty

namespace MeasureTheory.ComplexMeasure

/-! ### 1. Local and Global Krein Boundedness Predicates -/

private lemma norm_exp_I_mul_real_mul_real (t x : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))‖ = 1 := by
  rw [show Complex.I * (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma bddAbove_range_trigPoly {m : ℕ} (c : Fin m → ℂ) (t : Fin m → ℝ) :
    BddAbove (Set.range fun x : ℝ ↦
      ‖∑ j : Fin m, c j * Complex.exp (Complex.I * (t j : ℂ) * (x : ℂ))‖) :=
  ⟨∑ j : Fin m, ‖c j‖, by
    rintro _ ⟨x, rfl⟩
    exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by
      rw [norm_mul, norm_exp_I_mul_real_mul_real, mul_one])⟩

private lemma trigPoly_bcf_apply {m : ℕ} (c : Fin m → ℂ) (t : Fin m → ℝ) (x : ℝ) :
    (∑ j : Fin m, c j • BoundedContinuousFunction.innerProbChar (t j)) x =
      ∑ j : Fin m, c j * Complex.exp (Complex.I * (t j : ℂ) * (x : ℂ)) := by
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    BoundedContinuousFunction.innerProbChar_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by congr 2; push_cast; ring

/-- Local Krein boundedness of `g : ℝ → ℂ` on `[-\alpha, \alpha]` with constant `C`:
`0 ≤ C` and every trigonometric polynomial with frequencies in `Set.Icc (-α) α` uniformly bounded
by `M ≥ 0` on `ℝ` satisfies `‖∑ j, c j * g (t j)‖ ≤ C * M`. -/
def IsKreinBoundedOn (α C : ℝ) (g : ℝ → ℂ) : Prop :=
  0 ≤ C ∧ ∀ (m : ℕ) (c : Fin m → ℂ) (t : Fin m → ℝ), (∀ j, t j ∈ Set.Icc (-α) α) →
    ∀ M : ℝ, 0 ≤ M →
      (∀ x : ℝ, ‖∑ j : Fin m, c j * Complex.exp (Complex.I * (t j : ℂ) * (x : ℂ))‖ ≤ M) →
      ‖∑ j : Fin m, c j * g (t j)‖ ≤ C * M

/-- Definitional unfolding of `MeasureTheory.ComplexMeasure.IsKreinBoundedOn`. -/
theorem isKreinBoundedOn_def (α C : ℝ) (g : ℝ → ℂ) :
    IsKreinBoundedOn α C g ↔
      0 ≤ C ∧ ∀ (m : ℕ) (c : Fin m → ℂ) (t : Fin m → ℝ), (∀ j, t j ∈ Set.Icc (-α) α) →
        ∀ M : ℝ, 0 ≤ M →
          (∀ x : ℝ, ‖∑ j : Fin m, c j * Complex.exp (Complex.I * (t j : ℂ) * (x : ℂ))‖ ≤ M) →
          ‖∑ j : Fin m, c j * g (t j)‖ ≤ C * M := by rfl

/-- Pointwise equivalence for `MeasureTheory.ComplexMeasure.IsKreinBoundedOn`. -/
theorem isKreinBoundedOn_iff {α C : ℝ} {g : ℝ → ℂ} :
    IsKreinBoundedOn α C g ↔
      0 ≤ C ∧ ∀ (m : ℕ) (c : Fin m → ℂ) (t : Fin m → ℝ), (∀ j, t j ∈ Set.Icc (-α) α) →
        ∀ M : ℝ, 0 ≤ M →
          (∀ x : ℝ, ‖∑ j : Fin m, c j * Complex.exp (Complex.I * (t j : ℂ) * (x : ℂ))‖ ≤ M) →
          ‖∑ j : Fin m, c j * g (t j)‖ ≤ C * M := by rfl

/-- Characterization of `IsKreinBoundedOn` via the supremum `⨆ x : ℝ` of the trigonometric
polynomial. -/
theorem isKreinBoundedOn_iff_iSup {α C : ℝ} {g : ℝ → ℂ} :
    IsKreinBoundedOn α C g ↔
      0 ≤ C ∧ ∀ (m : ℕ) (c : Fin m → ℂ) (t : Fin m → ℝ), (∀ j, t j ∈ Set.Icc (-α) α) →
        ‖∑ j : Fin m, c j * g (t j)‖ ≤
          C * ⨆ x : ℝ, ‖∑ j : Fin m, c j * Complex.exp (Complex.I * (t j : ℂ) * (x : ℂ))‖ := by
  rw [isKreinBoundedOn_iff]
  refine and_congr_right fun hC ↦ ⟨fun h m c t ht ↦ h m c t ht _
    ((norm_nonneg _).trans (le_ciSup (bddAbove_range_trigPoly c t) 0))
    (le_ciSup (bddAbove_range_trigPoly c t)), fun h m c t ht M _ hM ↦
      (h m c t ht).trans (mul_le_mul_of_nonneg_left (ciSup_le hM) hC)⟩

/-- Characterization of `IsKreinBoundedOn` via the `BoundedContinuousFunction` norm. -/
theorem isKreinBoundedOn_iff_bcfNorm {α C : ℝ} {g : ℝ → ℂ} :
    IsKreinBoundedOn α C g ↔
      0 ≤ C ∧ ∀ (m : ℕ) (c : Fin m → ℂ) (t : Fin m → ℝ), (∀ j, t j ∈ Set.Icc (-α) α) →
        ‖∑ j : Fin m, c j * g (t j)‖ ≤
          C * ‖∑ j : Fin m, c j • BoundedContinuousFunction.innerProbChar (t j)‖ := by
  rw [isKreinBoundedOn_iff]
  refine and_congr_right fun hC ↦ ⟨fun h m c t ht ↦ h m c t ht _ (norm_nonneg _) fun x ↦ by
    rw [← trigPoly_bcf_apply]; exact BoundedContinuousFunction.norm_coe_le_norm _ x,
    fun h m c t ht M hM0 hM ↦ (h m c t ht).trans (mul_le_mul_of_nonneg_left
      ((BoundedContinuousFunction.norm_le hM0).mpr fun x ↦ by
        rw [trigPoly_bcf_apply]; exact hM x) hC)⟩

/-- Nonnegativity of the Krein constant `C` from `IsKreinBoundedOn α C g`. -/
theorem IsKreinBoundedOn.nonneg {α C : ℝ} {g : ℝ → ℂ} (h : IsKreinBoundedOn α C g) : 0 ≤ C :=
  (isKreinBoundedOn_iff.mp h).1

/-- Pointwise bound `‖g t₀‖ ≤ C` for `t₀ ∈ Set.Icc (-α) α` under `IsKreinBoundedOn α C g`. -/
theorem IsKreinBoundedOn.norm_le {α C : ℝ} {g : ℝ → ℂ} (h : IsKreinBoundedOn α C g)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (-α) α) : ‖g t₀‖ ≤ C := by
  simpa using (isKreinBoundedOn_iff.mp h).2 1 (fun _ ↦ 1) (fun _ ↦ t₀) (fun _ ↦ ht₀) 1 zero_le_one
    fun x ↦ by simp [norm_exp_I_mul_real_mul_real]

/-- Monotonicity of `IsKreinBoundedOn` under shrinking the frequency interval `α ≤ β`. -/
theorem IsKreinBoundedOn.mono_radius {α β C : ℝ} {g : ℝ → ℂ} (hαβ : α ≤ β)
    (h : IsKreinBoundedOn β C g) : IsKreinBoundedOn α C g := by
  rcases isKreinBoundedOn_iff.mp h with ⟨hC, hb⟩
  exact isKreinBoundedOn_iff.mpr ⟨hC, fun m c t ht M hM0 hM ↦
    hb m c t (fun j ↦ ⟨by linarith [(ht j).1], by linarith [(ht j).2]⟩) M hM0 hM⟩

/-- Monotonicity of `IsKreinBoundedOn` in the constant `C ≤ C'`. -/
theorem IsKreinBoundedOn.mono_const {α C C' : ℝ} {g : ℝ → ℂ} (hCC' : C ≤ C')
    (h : IsKreinBoundedOn α C g) : IsKreinBoundedOn α C' g := by
  rcases isKreinBoundedOn_iff.mp h with ⟨hC, hb⟩
  exact isKreinBoundedOn_iff.mpr ⟨hC.trans hCC', fun m c t ht M hM0 hM ↦
    (hb m c t ht M hM0 hM).trans (mul_le_mul_of_nonneg_right hCC' hM0)⟩

/-- Global Krein / Bochner–Schoenberg–Eberlein boundedness of `g : ℝ → ℂ` on `ℝ` with constant `C`:
`0 ≤ C` and every finite trigonometric polynomial uniformly bounded by `M ≥ 0` on `ℝ` satisfies
`‖∑ j, c j * g (t j)‖ ≤ C * M`. -/
def IsKreinBounded (C : ℝ) (g : ℝ → ℂ) : Prop :=
  0 ≤ C ∧ ∀ (m : ℕ) (c : Fin m → ℂ) (t : Fin m → ℝ) (M : ℝ), 0 ≤ M →
    (∀ x : ℝ, ‖∑ j : Fin m, c j * Complex.exp (Complex.I * (t j : ℂ) * (x : ℂ))‖ ≤ M) →
    ‖∑ j : Fin m, c j * g (t j)‖ ≤ C * M

/-- Definitional unfolding of `MeasureTheory.ComplexMeasure.IsKreinBounded`. -/
theorem isKreinBounded_def (C : ℝ) (g : ℝ → ℂ) :
    IsKreinBounded C g ↔
      0 ≤ C ∧ ∀ (m : ℕ) (c : Fin m → ℂ) (t : Fin m → ℝ) (M : ℝ), 0 ≤ M →
        (∀ x : ℝ, ‖∑ j : Fin m, c j * Complex.exp (Complex.I * (t j : ℂ) * (x : ℂ))‖ ≤ M) →
        ‖∑ j : Fin m, c j * g (t j)‖ ≤ C * M := by rfl

/-- Pointwise equivalence for `MeasureTheory.ComplexMeasure.IsKreinBounded`. -/
theorem isKreinBounded_iff {C : ℝ} {g : ℝ → ℂ} :
    IsKreinBounded C g ↔
      0 ≤ C ∧ ∀ (m : ℕ) (c : Fin m → ℂ) (t : Fin m → ℝ) (M : ℝ), 0 ≤ M →
        (∀ x : ℝ, ‖∑ j : Fin m, c j * Complex.exp (Complex.I * (t j : ℂ) * (x : ℂ))‖ ≤ M) →
        ‖∑ j : Fin m, c j * g (t j)‖ ≤ C * M := by rfl

/-- Characterization of `IsKreinBounded` via the supremum `⨆ x : ℝ`. -/
theorem isKreinBounded_iff_iSup {C : ℝ} {g : ℝ → ℂ} :
    IsKreinBounded C g ↔
      0 ≤ C ∧ ∀ (m : ℕ) (c : Fin m → ℂ) (t : Fin m → ℝ),
        ‖∑ j : Fin m, c j * g (t j)‖ ≤
          C * ⨆ x : ℝ, ‖∑ j : Fin m, c j * Complex.exp (Complex.I * (t j : ℂ) * (x : ℂ))‖ := by
  rw [isKreinBounded_iff]
  refine and_congr_right fun hC ↦ ⟨fun h m c t ↦ h m c t _
    ((norm_nonneg _).trans (le_ciSup (bddAbove_range_trigPoly c t) 0))
    (le_ciSup (bddAbove_range_trigPoly c t)), fun h m c t M _ hM ↦
      (h m c t).trans (mul_le_mul_of_nonneg_left (ciSup_le hM) hC)⟩

/-- Characterization of `IsKreinBounded` via the `BoundedContinuousFunction` norm. -/
theorem isKreinBounded_iff_bcfNorm {C : ℝ} {g : ℝ → ℂ} :
    IsKreinBounded C g ↔
      0 ≤ C ∧ ∀ (m : ℕ) (c : Fin m → ℂ) (t : Fin m → ℝ),
        ‖∑ j : Fin m, c j * g (t j)‖ ≤
          C * ‖∑ j : Fin m, c j • BoundedContinuousFunction.innerProbChar (t j)‖ := by
  rw [isKreinBounded_iff]
  refine and_congr_right fun hC ↦ ⟨fun h m c t ↦ h m c t _ (norm_nonneg _) fun x ↦ by
    rw [← trigPoly_bcf_apply]; exact BoundedContinuousFunction.norm_coe_le_norm _ x,
    fun h m c t M hM0 hM ↦ (h m c t).trans (mul_le_mul_of_nonneg_left
      ((BoundedContinuousFunction.norm_le hM0).mpr fun x ↦ by
        rw [trigPoly_bcf_apply]; exact hM x) hC)⟩

/-- Nonnegativity of the Krein constant `C` from `IsKreinBounded C g`. -/
theorem IsKreinBounded.nonneg {C : ℝ} {g : ℝ → ℂ} (h : IsKreinBounded C g) : 0 ≤ C :=
  (isKreinBounded_iff.mp h).1

/-- Restriction of global `IsKreinBounded C g` to `IsKreinBoundedOn α C g` for any `α : ℝ`. -/
theorem IsKreinBounded.isKreinBoundedOn {C : ℝ} {g : ℝ → ℂ} (h : IsKreinBounded C g) (α : ℝ) :
    IsKreinBoundedOn α C g :=
  isKreinBoundedOn_iff.mpr ⟨h.nonneg, fun m c t _ M hM0 hM ↦
    (isKreinBounded_iff.mp h).2 m c t M hM0 hM⟩

/-- Pointwise uniform bound `‖g t₀‖ ≤ C` on `ℝ` under `IsKreinBounded C g`. -/
theorem IsKreinBounded.norm_le {C : ℝ} {g : ℝ → ℂ} (h : IsKreinBounded C g) (t₀ : ℝ) :
    ‖g t₀‖ ≤ C :=
  (h.isKreinBoundedOn |t₀|).norm_le ⟨neg_abs_le t₀, le_abs_self t₀⟩

/-- Monotonicity of `IsKreinBounded` in the constant `C ≤ C'`. -/
theorem IsKreinBounded.mono_const {C C' : ℝ} {g : ℝ → ℂ} (hCC' : C ≤ C')
    (h : IsKreinBounded C g) : IsKreinBounded C' g := by
  rcases isKreinBounded_iff.mp h with ⟨hC, hb⟩
  exact isKreinBounded_iff.mpr ⟨hC.trans hCC', fun m c t M hM0 hM ↦
    (hb m c t M hM0 hM).trans (mul_le_mul_of_nonneg_right hCC' hM0)⟩

/-- Global Krein boundedness is equivalent to local Krein boundedness with the same constant `C`
on `[-\alpha, \alpha]` for all `α > 0`. -/
theorem isKreinBounded_iff_forall_isKreinBoundedOn {C : ℝ} {g : ℝ → ℂ} :
    IsKreinBounded C g ↔ ∀ α > 0, IsKreinBoundedOn α C g := by
  refine ⟨fun h α _ ↦ h.isKreinBoundedOn α, fun h ↦ isKreinBounded_iff.mpr
    ⟨(h 1 zero_lt_one).nonneg, fun m c t M hM0 hM ↦ ?_⟩⟩
  have hα : 0 < 1 + ∑ j : Fin m, |t j| :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ ↦ abs_nonneg _)
  refine (isKreinBoundedOn_iff.mp (h _ hα)).2 m c t (fun j ↦ ?_) M hM0 hM
  have hj := Finset.single_le_sum (fun i _ ↦ abs_nonneg (t i)) (Finset.mem_univ j)
  exact ⟨by linarith [neg_abs_le (t j)], by linarith [le_abs_self (t j)]⟩

/-- Every Fourier–Stieltjes integral `fourierStieltjesIntegral μ` is globally Krein-bounded with
constant `μ.variation.real Set.univ`. -/
theorem isKreinBounded_fourierStieltjesIntegral (μ : ComplexMeasure ℝ) :
    IsKreinBounded (μ.variation.real Set.univ) (fourierStieltjesIntegral μ) :=
  isKreinBounded_iff.mpr ⟨measureReal_nonneg, fun _ c t _ _ hM ↦
    norm_sum_mul_fourierStieltjesIntegral_le_of_norm_le μ c t hM⟩

/-- Every Fourier–Stieltjes integral `fourierStieltjesIntegral μ` is locally Krein-bounded on
`[-\alpha, \alpha]` with constant `μ.variation.real Set.univ`. -/
theorem isKreinBoundedOn_fourierStieltjesIntegral (μ : ComplexMeasure ℝ) (α : ℝ) :
    IsKreinBoundedOn α (μ.variation.real Set.univ) (fourierStieltjesIntegral μ) :=
  (isKreinBounded_fourierStieltjesIntegral μ).isKreinBoundedOn α

/-! ### 2. Periodic Hahn–Banach Functionals and Band-Limited Fejér Periodization -/

private lemma exists_periodic_c0Dual {α C : ℝ} (hα : 0 < α) {g : ℝ → ℂ}
    (hg : IsKreinBoundedOn α C g) (n : ℕ) (hn : 1 ≤ n) :
    ∃ Λ : StrongDual ℂ C₀(ℝ, ℂ), ‖Λ‖ ≤ C ∧
      ∀ (f : C₀(ℝ, ℂ)) (c : ℤ → ℂ) (ε : ℝ), 0 ≤ ε →
        (∀ x ∈ Set.Icc (-(Real.pi * (n : ℝ) / α)) (Real.pi * (n : ℝ) / α),
          ‖f x - ∑ k ∈ Finset.Icc (-n : ℤ) n,
            c k * Complex.exp (Complex.I * (((k : ℝ) * α / (n : ℝ) : ℝ) : ℂ) * (x : ℂ))‖ ≤ ε) →
        ‖Λ f - ∑ k ∈ Finset.Icc (-n : ℤ) n, c k * g ((k : ℝ) * α / (n : ℝ))‖ ≤ C * ε := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  let r : ℝ := Real.pi * (n : ℝ) / α
  have hr : 0 < r := by positivity
  let K : Set ℝ := Set.Icc (-r) r
  have : Fact (IsCompact K) := ⟨isCompact_Icc⟩
  let Idx := Finset.Icc (-n : ℤ) n
  let ω (k : Idx) : ℝ := (k.1 : ℝ) * α / (n : ℝ)
  have hω_mem (k : Idx) : ω k ∈ Set.Icc (-α) α := by
    rcases Finset.mem_Icc.mp k.2 with ⟨hk1, hk2⟩
    have h1 : -(n : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast hk1
    have h2 : (k.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk2
    exact ⟨(le_div_iff₀ hn_pos).mpr (by nlinarith), (div_le_iff₀ hn_pos).mpr (by nlinarith)⟩
  let Φ_lin : (Idx → ℂ) →ₗ[ℂ] C(K, ℂ) :=
    { toFun := fun c ↦ ⟨fun x ↦ ∑ k : Idx,
        c k * Complex.exp (Complex.I * (ω k : ℂ) * ((x : ℝ) : ℂ)), by fun_prop⟩
      map_add' := fun _ _ ↦ by ext x; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext x; simp [mul_assoc, Finset.mul_sum] }
  let Ψ_lin : (Idx → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun c ↦ ∑ k : Idx, c k * g (ω k)
      map_add' := fun _ _ ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [mul_assoc, Finset.mul_sum] }
  have h_krein (c : Idx → ℂ) : ‖Ψ_lin c‖ ≤ C * ‖Φ_lin c‖ := by
    have h_per_bound (x : ℝ) :
        ‖∑ k : Idx, c k * Complex.exp (Complex.I * (ω k : ℂ) * (x : ℂ))‖ ≤ ‖Φ_lin c‖ := by
      let m : ℤ := ⌊(x + r) / (2 * r)⌋
      let y : ℝ := x - (m : ℝ) * (2 * r)
      have hm1 : (m : ℝ) * (2 * r) ≤ x + r := (le_div_iff₀ (by positivity)).mp (Int.floor_le _)
      have hm2 : x + r < ((m : ℝ) + 1) * (2 * r) :=
        (div_lt_iff₀ (by positivity)).mp (Int.lt_floor_add_one _)
      have hy : y ∈ K := ⟨by linarith, by linarith⟩
      have hexp_eq (k : Idx) : Complex.exp (Complex.I * (ω k : ℂ) * (x : ℂ)) =
          Complex.exp (Complex.I * (ω k : ℂ) * (y : ℂ)) := by
        have hreal : ω k * x = ω k * y + (k.1 : ℝ) * (m : ℝ) * (2 * Real.pi) := by
          dsimp only [ω, y, r]; have := hα.ne'; have := hn_pos.ne'; field_simp; ring
        have harg : Complex.I * (ω k : ℂ) * (x : ℂ) = Complex.I * (ω k : ℂ) * (y : ℂ) +
            ((k.1 * m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          calc Complex.I * (ω k : ℂ) * (x : ℂ)
              = Complex.I * ((ω k * y + (k.1 : ℝ) * (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
                rw [← hreal]; push_cast; ring
            _ = _ := by push_cast; ring
        rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [show (∑ k : Idx, c k * Complex.exp (Complex.I * (ω k : ℂ) * (x : ℂ))) =
          (Φ_lin c) ⟨y, hy⟩ from (Finset.sum_congr rfl fun k _ ↦ by rw [hexp_eq k])]
      exact ContinuousMap.norm_coe_le_norm (Φ_lin c) ⟨y, hy⟩
    let e := Fintype.equivFin Idx
    have hb := (isKreinBoundedOn_iff.mp hg).2 (Fintype.card Idx)
      (fun j ↦ c (e.symm j)) (fun j ↦ ω (e.symm j)) (fun j ↦ hω_mem (e.symm j))
      ‖Φ_lin c‖ (norm_nonneg _) fun x ↦ by
        rw [Equiv.sum_comp e.symm (fun k ↦ c k * Complex.exp (Complex.I * (ω k : ℂ) * (x : ℂ)))]
        exact h_per_bound x
    rwa [Equiv.sum_comp e.symm (fun k ↦ c k * g (ω k))] at hb
  have hker : LinearMap.ker Φ_lin ≤ LinearMap.ker Ψ_lin := fun c hc ↦
    LinearMap.mem_ker.mpr (norm_le_zero_iff.mp ((h_krein c).trans_eq
      (by rw [LinearMap.mem_ker.mp hc, norm_zero, mul_zero])))
  let L₀_lin : Φ_lin.range →ₗ[ℂ] ℂ :=
    ((LinearMap.ker Φ_lin).liftQ Ψ_lin hker).comp Φ_lin.quotKerEquivRange.symm.toLinearMap
  have hL₀_apply (c : Idx → ℂ) : L₀_lin ⟨Φ_lin c, ⟨c, rfl⟩⟩ = Ψ_lin c := by
    have hq : Φ_lin.quotKerEquivRange.symm ⟨Φ_lin c, ⟨c, rfl⟩⟩ = Submodule.Quotient.mk c :=
      Φ_lin.quotKerEquivRange.symm_apply_eq.mpr
        (Subtype.ext (Φ_lin.quotKerEquivRange_apply_mk c).symm)
    simp [L₀_lin, hq]
  have hL₀_bound (p : Φ_lin.range) : ‖L₀_lin p‖ ≤ C * ‖p‖ := by
    rcases p with ⟨_, ⟨c, rfl⟩⟩; rw [hL₀_apply]; exact h_krein c
  let L₀ : StrongDual ℂ Φ_lin.range := L₀_lin.mkContinuous C hL₀_bound
  rcases exists_extension_norm_eq Φ_lin.range L₀ with ⟨L_ext, hL_ext, hL_ext_norm⟩
  have hL_ext_le : ‖L_ext‖ ≤ C :=
    hL_ext_norm.trans_le (LinearMap.mkContinuous_norm_le L₀_lin hg.nonneg hL₀_bound)
  let resK_lin : C₀(ℝ, ℂ) →ₗ[ℂ] C(K, ℂ) :=
    { toFun := fun f ↦ f.toContinuousMap.restrict K
      map_add' := fun _ _ ↦ by ext x; simp
      map_smul' := fun _ _ ↦ by ext x; simp }
  have hresK_bound (f : C₀(ℝ, ℂ)) : ‖resK_lin f‖ ≤ 1 * ‖f‖ := by
    rw [one_mul]
    exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x ↦
      BoundedContinuousFunction.norm_coe_le_norm f.toBCF (x : ℝ)
  let resK : C₀(ℝ, ℂ) →L[ℂ] C(K, ℂ) := resK_lin.mkContinuous 1 hresK_bound
  have hresK_norm : ‖resK‖ ≤ 1 := LinearMap.mkContinuous_norm_le resK_lin zero_le_one hresK_bound
  refine ⟨L_ext.comp resK, (ContinuousLinearMap.opNorm_comp_le L_ext resK).trans
    ((mul_le_mul hL_ext_le hresK_norm (norm_nonneg _) hg.nonneg).trans_eq (mul_one C)),
    fun f c ε hε hf_approx ↦ ?_⟩
  let c₀ : Idx → ℂ := fun k ↦ c k.1
  have hsum_g : ∑ k ∈ Idx, c k * g ((k : ℝ) * α / (n : ℝ)) = L_ext (Φ_lin c₀) := by
    rw [hL_ext ⟨Φ_lin c₀, ⟨c₀, rfl⟩⟩]; change _ = L₀_lin ⟨Φ_lin c₀, ⟨c₀, rfl⟩⟩
    rw [hL₀_apply]; exact (Finset.sum_attach Idx (fun k ↦ c k * g ((k : ℝ) * α / (n : ℝ)))).symm
  rw [hsum_g]; change ‖L_ext (resK f) - L_ext (Φ_lin c₀)‖ ≤ C * ε; rw [← map_sub]
  have hdiff_norm : ‖resK f - Φ_lin c₀‖ ≤ ε := (ContinuousMap.norm_le _ hε).mpr fun x ↦ by
    change ‖f (x : ℝ) - ∑ k : Idx, c k.1 * Complex.exp (Complex.I * (ω k : ℂ) * ((x : ℝ) : ℂ))‖ ≤ ε
    rw [Finset.univ_eq_attach, Finset.sum_attach Idx (fun k ↦
      c k * Complex.exp (Complex.I * (((k : ℝ) * α / (n : ℝ) : ℝ) : ℂ) * ((x : ℝ) : ℂ)))]
    exact hf_approx x.1 x.2
  exact (L_ext.le_opNorm _).trans (mul_le_mul hL_ext_le hdiff_norm (norm_nonneg _) hg.nonneg)

private lemma abs_sinc_le_inv_abs {y : ℝ} (hy : y ≠ 0) : |Real.sinc y| ≤ |y|⁻¹ := by
  rw [Real.sinc_of_ne_zero hy, abs_div, inv_eq_one_div]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one y) (abs_nonneg y)

private lemma sinc_sq_le_two_inv_one_add_sq (y : ℝ) : (Real.sinc y) ^ 2 ≤ 2 * (1 + y ^ 2)⁻¹ := by
  have hpos : 0 < 1 + y ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  by_cases hy : |y| ≤ 1
  · have hs : (Real.sinc y) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [Real.abs_sinc_le_one y, abs_nonneg (Real.sinc y)]
    have hy2 : y ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg y) hy 2
    nlinarith
  · push Not at hy
    have hy0 : y ≠ 0 := fun h ↦ by subst h; norm_num at hy
    have hs : (Real.sinc y) ^ 2 ≤ (y ^ 2)⁻¹ := by
      have h := pow_le_pow_left₀ (abs_nonneg _) (abs_sinc_le_inv_abs hy0) 2
      rwa [sq_abs, inv_pow, sq_abs] at h
    have hy2 : 1 ≤ y ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ zero_le_one hy.le 2
    calc (Real.sinc y) ^ 2 * (1 + y ^ 2) ≤ (y ^ 2)⁻¹ * (2 * y ^ 2) :=
          mul_le_mul hs (by linarith) (by positivity) (by positivity)
      _ = 2 := by field_simp [pow_ne_zero 2 hy0]

private def fejerTent (δ s : ℝ) : ℝ := (2 * δ)⁻¹ * max 0 (1 - |s| / (2 * δ))

private def fejerTestFun (t δ x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * ((Real.sinc (δ * x) ^ 2 : ℝ) : ℂ)

private lemma norm_fejerTestFun (t δ x : ℝ) : ‖fejerTestFun t δ x‖ = (Real.sinc (δ * x)) ^ 2 := by
  rw [fejerTestFun, norm_mul, norm_exp_I_mul_real_mul_real, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)]

private lemma norm_fejerTestFun_le (t δ x : ℝ) :
    ‖fejerTestFun t δ x‖ ≤ 2 * (1 + (δ * x) ^ 2)⁻¹ := by
  rw [norm_fejerTestFun]; exact sinc_sq_le_two_inv_one_add_sq (δ * x)

private def fejerTestC0 (t δ : ℝ) (hδ : 0 < δ) : C₀(ℝ, ℂ) where
  toFun := fejerTestFun t δ
  continuous_toFun := by unfold fejerTestFun; fun_prop
  zero_at_infty' := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    rw [Filter.Eventually, Filter.mem_cocompact]
    let R : ℝ := (δ * Real.sqrt (ε / 2))⁻¹ + 1
    refine ⟨Set.Icc (-R) R, isCompact_Icc, fun x (hx : x ∉ Set.Icc (-R) R) ↦ ?_⟩
    have habs : R < |x| := lt_of_not_ge fun hle ↦ hx (abs_le.mp hle)
    have hR_pos : 0 < R := by positivity
    have hx_ne : δ * x ≠ 0 := mul_ne_zero hδ.ne' (fun h ↦ by subst h; norm_num at habs; linarith)
    rw [Set.mem_ofPred_eq, dist_zero_right, norm_fejerTestFun]
    have h1 : |Real.sinc (δ * x)| ≤ (δ * |x|)⁻¹ := by
      simpa [abs_mul, abs_of_pos hδ] using abs_sinc_le_inv_abs hx_ne
    have h2 : (Real.sinc (δ * x)) ^ 2 ≤ (δ * |x|)⁻¹ ^ 2 := by rw [← sq_abs]; gcongr
    have h3 : (δ * |x|)⁻¹ ^ 2 < (δ * (δ * Real.sqrt (ε / 2))⁻¹)⁻¹ ^ 2 := by
      have hlt : (δ * Real.sqrt (ε / 2))⁻¹ < |x| := by linarith
      gcongr
    refine lt_of_le_of_lt h2 (lt_of_lt_of_le h3 ?_)
    have hpos : 0 < Real.sqrt (ε / 2) := Real.sqrt_pos.mpr (half_pos hε)
    calc (δ * (δ * Real.sqrt (ε / 2))⁻¹)⁻¹ ^ 2
        = (Real.sqrt (ε / 2)) ^ 2 := by field_simp [hδ.ne', hpos.ne']
      _ = ε / 2 := Real.sq_sqrt (half_pos hε).le
      _ ≤ ε := half_le_self hε.le

private lemma integral_exp_mul_fejerTestFun {δ : ℝ} (hδ : 0 < δ) (t ξ : ℝ) :
    (2 * Real.pi : ℂ)⁻¹ *
        (∫ x : ℝ, Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) * fejerTestFun t δ x) =
      (fejerTent δ (ξ - t) : ℂ) := by
  let tentC : ℝ → ℂ := fun s : ℝ ↦ (Fourier.tentKernel s : ℂ)
  have htent_cont : Continuous tentC :=
    Complex.continuous_ofReal.comp Fourier.continuous_tentKernel
  have hF_eq : 𝓕 tentC = fun u : ℝ ↦ ((Real.sinc (Real.pi * u) ^ 2 : ℝ) : ℂ) :=
    funext Fourier.fourier_tentKernel_eq
  have hF_tent : Integrable (𝓕 tentC) := by
    rw [hF_eq]
    refine Integrable.mono'
      ((integrable_inv_one_add_sq.comp_mul_left' Real.pi_ne_zero).const_mul 2)
      (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun u ↦ ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    exact sinc_sq_le_two_inv_one_add_sq (Real.pi * u)
  have hinv_eq : 𝓕⁻ tentC = fun u : ℝ ↦ ((Real.sinc (Real.pi * u) ^ 2 : ℝ) : ℂ) := by
    ext u; rw [Real.fourierInv_eq_fourier_neg, hF_eq]; simp [mul_neg, Real.sinc_neg]
  have hinv := congrFun
    (htent_cont.fourier_fourierInv_eq Fourier.integrable_tentKernel.ofReal hF_tent)
    ((ξ - t) / (2 * δ))
  rw [hinv_eq, Real.fourier_real_eq_integral_exp_smul] at hinv
  let a : ℝ := δ / Real.pi
  have ha : 0 < a := by positivity
  have hsub := Measure.integral_comp_mul_left
    (fun u : ℝ ↦ Complex.exp (((-2 * Real.pi * u * ((ξ - t) / (2 * δ)) : ℝ) : ℂ) * Complex.I) •
      ((Real.sinc (Real.pi * u) ^ 2 : ℝ) : ℂ)) a
  rw [hinv, abs_inv, abs_of_pos ha, Complex.real_smul] at hsub
  have hfun (x : ℝ) :
      Complex.exp (((-2 * Real.pi * (a * x) * ((ξ - t) / (2 * δ)) : ℝ) : ℂ) * Complex.I) •
          ((Real.sinc (Real.pi * (a * x)) ^ 2 : ℝ) : ℂ) =
        Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) * fejerTestFun t δ x := by
    rw [smul_eq_mul]
    have h1 : Real.pi * (a * x) = δ * x := by dsimp [a]; field_simp [Real.pi_ne_zero]
    have h2 : ((-2 * Real.pi * (a * x) * ((ξ - t) / (2 * δ)) : ℝ) : ℂ) * Complex.I =
        -Complex.I * (ξ : ℂ) * (x : ℂ) + Complex.I * (t : ℂ) * (x : ℂ) := by
      have hr : -2 * Real.pi * (a * x) * ((ξ - t) / (2 * δ)) = -ξ * x + t * x := by
        dsimp [a]; field_simp [Real.pi_ne_zero, hδ.ne']; ring
      rw [hr]; push_cast; ring
    rw [h1, h2, Complex.exp_add]; dsimp [fejerTestFun]; ring
  simp_rw [hfun] at hsub
  have hut : tentC ((ξ - t) / (2 * δ)) = ((max 0 (1 - |ξ - t| / (2 * δ)) : ℝ) : ℂ) := by
    simp [tentC, Fourier.tentKernel_def, max_comm, abs_div,
      abs_of_pos (by positivity : 0 < 2 * δ)]
  rw [hsub, hut]; dsimp [fejerTent, a]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  push_cast; field_simp [hpi, hδC]

private lemma contDiff_sinc (n : WithTop ℕ∞) : ContDiff ℝ n Real.sinc := by
  rw [Real.sinc_eq_dslope]
  exact AnalyticOnNhd.contDiff fun x _ ↦ (Real.analyticAt_sin (x := x)).dslope 0

private def fejerTestDeriv (t δ x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
    (Complex.I * (t : ℂ) * ((Real.sinc (δ * x) ^ 2 : ℝ) : ℂ) +
      ((2 * δ * Real.sinc (δ * x) * deriv Real.sinc (δ * x) : ℝ) : ℂ))

private lemma continuous_fejerTestDeriv (t δ : ℝ) : Continuous (fejerTestDeriv t δ) := by
  have hd : Continuous (deriv Real.sinc) := (contDiff_sinc 1).continuous_deriv le_rfl
  unfold fejerTestDeriv; fun_prop

private lemma hasDerivAt_fejerTestFun (t δ x : ℝ) :
    HasDerivAt (fejerTestFun t δ) (fejerTestDeriv t δ x) x := by
  have hsinc : HasDerivAt Real.sinc (deriv Real.sinc (δ * x)) (δ * x) :=
    ((contDiff_sinc 1).differentiable one_ne_zero (δ * x)).hasDerivAt
  have hcomp : HasDerivAt (fun y : ℝ ↦ Real.sinc (δ * y)) (deriv Real.sinc (δ * x) * δ) x :=
    hsinc.comp x (by simpa using (hasDerivAt_id' x).const_mul δ)
  have hsq : HasDerivAt (fun y : ℝ ↦ ((Real.sinc (δ * y) ^ 2 : ℝ) : ℂ))
      (((2 * δ * Real.sinc (δ * x) * deriv Real.sinc (δ * x) : ℝ) : ℂ)) x := by
    have hpow : HasDerivAt (fun y : ℝ ↦ Real.sinc (δ * y) ^ 2)
        (2 * δ * Real.sinc (δ * x) * deriv Real.sinc (δ * x)) x := by
      convert (hcomp.mul hcomp) using 1
      · funext y; simp [sq]
      · ring
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hpow
  have hexp : HasDerivAt (fun y : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)))
      (Complex.I * (t : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))) x := by
    refine (((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul
      (Complex.I * (t : ℂ))).cexp).congr_deriv ?_
    simp; ring
  exact (hexp.mul hsq).congr_deriv (by unfold fejerTestDeriv; ring)

private lemma exists_norm_fejerTestDeriv_bound (t δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, ‖fejerTestDeriv t δ x‖ ≤ K * (1 + (δ * x) ^ 2)⁻¹ := by
  rcases isCompact_Icc.exists_bound_of_continuousOn
      ((contDiff_sinc 1).continuous_deriv le_rfl).continuousOn with ⟨B, hB⟩
  let B₀ : ℝ := max (max B 0) 2
  have hB₀_ge2 : 2 ≤ B₀ := le_max_right _ 2
  have hsinc_prod (y : ℝ) :
      |2 * Real.sinc y * deriv Real.sinc y| ≤ 4 * (B₀ + 1) * (1 + y ^ 2)⁻¹ := by
    have hpos : 0 < 1 + y ^ 2 := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    by_cases hy : |y| ≤ 1
    · have hdy : |deriv Real.sinc y| ≤ B₀ :=
        (hB y (abs_le.mp hy)).trans ((le_max_left B 0).trans (le_max_left _ 2))
      have hprod : |2 * Real.sinc y * deriv Real.sinc y| ≤ 2 * B₀ := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos]
        calc 2 * |Real.sinc y| * |deriv Real.sinc y|
            ≤ 2 * 1 * B₀ := mul_le_mul
              (mul_le_mul_of_nonneg_left (Real.abs_sinc_le_one y) zero_le_two)
              hdy (abs_nonneg _) (by positivity)
          _ = 2 * B₀ := by ring
      have hy2 : y ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg y) hy 2
      nlinarith [abs_nonneg (2 * Real.sinc y * deriv Real.sinc y)]
    · push Not at hy
      have hy0 : y ≠ 0 := fun h ↦ by subst h; norm_num at hy
      have hder_le : |deriv Real.sinc y| ≤ 2 / |y| := by
        rw [(Real.hasDerivAt_sinc_of_ne_zero hy0).deriv, abs_div, abs_pow]
        have hnum : |y * Real.cos y - Real.sin y| ≤ 2 * |y| := by
          calc |y * Real.cos y - Real.sin y| ≤ |y * Real.cos y| + |Real.sin y| := abs_sub _ _
            _ ≤ |y| * 1 + 1 := add_le_add
                (by rw [abs_mul]
                    exact mul_le_mul_of_nonneg_left (Real.abs_cos_le_one y) (abs_nonneg y))
                (Real.abs_sin_le_one y)
            _ ≤ 2 * |y| := by linarith [hy]
        calc |y * Real.cos y - Real.sin y| / |y| ^ 2 ≤ (2 * |y|) / |y| ^ 2 := by gcongr
          _ = 2 / |y| := by field_simp [abs_ne_zero.mpr hy0]
      have hprod : |2 * Real.sinc y * deriv Real.sinc y| ≤ 4 / y ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos]
        calc 2 * |Real.sinc y| * |deriv Real.sinc y|
            ≤ 2 * |y|⁻¹ * (2 / |y|) := mul_le_mul
              (mul_le_mul_of_nonneg_left (abs_sinc_le_inv_abs hy0) zero_le_two)
              hder_le (abs_nonneg _) (by positivity)
          _ = 4 / y ^ 2 := by rw [← sq_abs]; field_simp [abs_ne_zero.mpr hy0]; ring
      have hy2 : 1 ≤ y ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ zero_le_one hy.le 2
      calc |2 * Real.sinc y * deriv Real.sinc y| * (1 + y ^ 2)
          ≤ (4 / y ^ 2) * (2 * y ^ 2) := mul_le_mul hprod (by linarith) hpos.le (by positivity)
        _ = 8 := by field_simp [pow_ne_zero 2 hy0]; ring
        _ ≤ 4 * (B₀ + 1) := by linarith
  refine ⟨2 * |t| + 4 * δ * (B₀ + 1), by positivity, fun x ↦ ?_⟩
  unfold fejerTestDeriv
  rw [norm_mul, norm_exp_I_mul_real_mul_real, one_mul]
  have h1 : ‖Complex.I * (t : ℂ) * ((Real.sinc (δ * x) ^ 2 : ℝ) : ℂ)‖ ≤
      2 * |t| * (1 + (δ * x) ^ 2)⁻¹ := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (sinc_sq_le_two_inv_one_add_sq _) (abs_nonneg t)).trans_eq
      (by ring)
  have h2 : ‖((2 * δ * Real.sinc (δ * x) * deriv Real.sinc (δ * x) : ℝ) : ℂ)‖ ≤
      4 * δ * (B₀ + 1) * (1 + (δ * x) ^ 2)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      show 2 * δ * Real.sinc (δ * x) * deriv Real.sinc (δ * x) =
        δ * (2 * Real.sinc (δ * x) * deriv Real.sinc (δ * x)) by ring, abs_mul, abs_of_pos hδ]
    exact (mul_le_mul_of_nonneg_left (hsinc_prod (δ * x)) hδ.le).trans_eq (by ring)
  calc ‖Complex.I * (t : ℂ) * ((Real.sinc (δ * x) ^ 2 : ℝ) : ℂ) +
        ((2 * δ * Real.sinc (δ * x) * deriv Real.sinc (δ * x) : ℝ) : ℂ)‖
      ≤ _ := norm_add_le _ _
    _ ≤ 2 * |t| * (1 + (δ * x) ^ 2)⁻¹ + 4 * δ * (B₀ + 1) * (1 + (δ * x) ^ 2)⁻¹ :=
        add_le_add h1 h2
    _ = (2 * |t| + 4 * δ * (B₀ + 1)) * (1 + (δ * x) ^ 2)⁻¹ := by ring

private lemma exists_summable_shift_majorant {δ T R : ℝ} (hδ : 0 < δ) (hT : 0 < T) :
    ∃ u : ℤ → ℝ, Summable u ∧ (∀ m, 0 ≤ u m) ∧
      ∀ (m : ℤ) (x : ℝ), |x| ≤ R → (1 + (δ * (x + (m : ℝ) * T)) ^ 2)⁻¹ ≤ u m := by
  let m₀ : ℕ := 2 * Nat.ceil (R / T) + 1
  let S : Finset ℤ := Finset.Icc (-(m₀ : ℤ)) m₀
  let u (m : ℤ) : ℝ := (if m ∈ S then (1 : ℝ) else 0) + (δ * T / 2)⁻¹ ^ 2 * (1 / (m : ℝ) ^ 2)
  have hu_sum : Summable u :=
    (summable_of_ne_finset_zero fun m hm ↦ ite_eq_right_iff.mpr fun h ↦ (hm h).elim).add
      ((Real.summable_one_div_int_pow.mpr one_lt_two).mul_left _)
  refine ⟨u, hu_sum, fun m ↦ by dsimp [u]; split_ifs <;> positivity, fun m x hx ↦ ?_⟩
  dsimp only [u]
  split_ifs with hm
  · have hle1 : (1 + (δ * (x + (m : ℝ) * T)) ^ 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [sq_nonneg (δ * (x + (m : ℝ) * T))])
    linarith [show 0 ≤ (δ * T / 2)⁻¹ ^ 2 * (1 / (m : ℝ) ^ 2) by positivity]
  · rw [zero_add]
    have hm_gt : (m₀ : ℝ) < |(m : ℝ)| := by
      have hnot := Finset.mem_Icc.not.mp hm; push Not at hnot
      by_cases h1 : -(m₀ : ℤ) ≤ m
      · exact (by exact_mod_cast hnot h1 : (m₀ : ℝ) < (m : ℝ)).trans_le (le_abs_self _)
      · push Not at h1
        have h2 : (m : ℝ) < -(m₀ : ℝ) := by exact_mod_cast h1
        linarith [neg_le_abs (m : ℝ)]
    have hR_le : R ≤ |(m : ℝ)| * T / 2 := by
      have hRT : R ≤ (Nat.ceil (R / T) : ℝ) * T := (div_le_iff₀ hT).mp (Nat.le_ceil _)
      have hm₀_eq : (m₀ : ℝ) = 2 * (Nat.ceil (R / T) : ℝ) + 1 := by dsimp [m₀]; push_cast; ring
      nlinarith
    have hshift : |(m : ℝ)| * T / 2 ≤ |x + (m : ℝ) * T| := by
      have htri : |(m : ℝ) * T| ≤ |x + (m : ℝ) * T| + |(-x)| := by
        simpa using abs_add_le (x + (m : ℝ) * T) (-x)
      rw [abs_mul, abs_of_pos hT, abs_neg] at htri; linarith
    have hm_ne : (m : ℝ) ≠ 0 := fun h0 ↦ by
      rw [h0, abs_zero] at hm_gt; linarith [Nat.cast_nonneg (α := ℝ) m₀]
    have hsq : (δ * T / 2) ^ 2 * (m : ℝ) ^ 2 ≤ 1 + (δ * (x + (m : ℝ) * T)) ^ 2 := by
      have hprod := mul_le_mul_of_nonneg_left hshift hδ.le
      have hsq1 : (δ * (|(m : ℝ)| * T / 2)) ^ 2 ≤ (δ * |x + (m : ℝ) * T|) ^ 2 := by gcongr
      rw [show δ * (|(m : ℝ)| * T / 2) = (δ * T / 2) * |(m : ℝ)| by ring, mul_pow, sq_abs,
        mul_pow, sq_abs, ← mul_pow] at hsq1
      linarith
    calc (1 + (δ * (x + (m : ℝ) * T)) ^ 2)⁻¹
        ≤ ((δ * T / 2) ^ 2 * (m : ℝ) ^ 2)⁻¹ := inv_anti₀ (by positivity) hsq
      _ = (δ * T / 2)⁻¹ ^ 2 * (1 / (m : ℝ) ^ 2) := by field_simp [hδ.ne', hT.ne', hm_ne]

private def fejerPeriodized (t δ r x : ℝ) : ℂ :=
  ∑' m : ℤ, fejerTestFun t δ (x + (m : ℝ) * (2 * r))

private lemma periodicFourierCoeff_fejerPeriodized {α t δ : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    {n : ℕ} (hn : 1 ≤ n) (k : ℤ) :
    FourierSeries.periodicFourierCoeff (Real.pi * (n : ℝ) / α)
        (fejerPeriodized t δ (Real.pi * (n : ℝ) / α)) k =
      ((α / (n : ℝ) : ℝ) : ℂ) * (fejerTent δ ((k : ℝ) * α / (n : ℝ) - t) : ℂ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  let r : ℝ := Real.pi * (n : ℝ) / α
  have hr : 0 < r := by positivity
  let T : ℝ := 2 * r
  have hT : 0 < T := by positivity
  rcases exists_summable_shift_majorant (R := 2 * T) hδ hT with ⟨u, hu_sum, hu_nn, hu_le⟩
  let ξ : ℝ := (k : ℝ) * α / (n : ℝ)
  let h (y : ℝ) : ℂ := Complex.exp (-Complex.I * (ξ : ℂ) * (y : ℂ)) * fejerTestFun t δ y
  have hh_int : Integrable h := by
    refine Integrable.mono' ((integrable_inv_one_add_sq.comp_mul_left' hδ.ne').const_mul 2)
      (Continuous.aestronglyMeasurable (by unfold h fejerTestFun; fun_prop))
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul, show -Complex.I * (ξ : ℂ) * (y : ℂ) = Complex.I * ((-ξ : ℝ) : ℂ) * (y : ℂ) by
      push_cast; ring, norm_exp_I_mul_real_mul_real, one_mul]
    exact norm_fejerTestFun_le t δ y
  have hper_exp (y : ℝ) (m : ℤ) :
      Complex.exp (-Complex.I * (y : ℂ) * (Real.pi : ℂ) * (k : ℂ) / (r : ℂ)) =
        Complex.exp (-Complex.I * (ξ : ℂ) * ((y + (m : ℝ) * T : ℝ) : ℂ)) := by
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have h1 : ξ * (y + (m : ℝ) * T) =
        y * Real.pi * (k : ℝ) / r + (k : ℝ) * (m : ℝ) * (2 * Real.pi) := by
      dsimp [ξ, T, r]; have := hα.ne'; have := hn_pos.ne'; have := Real.pi_ne_zero; field_simp
    have harg : -Complex.I * (ξ : ℂ) * ((y + (m : ℝ) * T : ℝ) : ℂ) =
        -Complex.I * (y : ℂ) * (Real.pi : ℂ) * (k : ℂ) / (r : ℂ) +
          ((-k * m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      calc -Complex.I * (ξ : ℂ) * ((y + (m : ℝ) * T : ℝ) : ℂ)
          = -Complex.I * ((y * Real.pi * (k : ℝ) / r +
              (k : ℝ) * (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by rw [← h1]; push_cast; ring
        _ = _ := by push_cast; field_simp [hr_ne]; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  let f_cm (m : ℤ) : C(ℝ, ℂ) := ⟨fun y ↦ h (y + (m : ℝ) * T), by unfold h fejerTestFun; fun_prop⟩
  have hf_sum : Summable fun m : ℤ ↦
      ‖(f_cm m).restrict (⟨Set.uIcc 0 T, isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦
      (ContinuousMap.norm_le _ (mul_nonneg zero_le_two (hu_nn m))).mpr fun y ↦ ?_)
      (hu_sum.mul_left 2)
    have hy_mem : (y : ℝ) ∈ Set.Icc 0 T := by simpa [Set.uIcc_of_le hT.le] using y.2
    change ‖h ((y : ℝ) + (m : ℝ) * T)‖ ≤ 2 * u m
    rw [norm_mul, show -Complex.I * (ξ : ℂ) * (((y : ℝ) + (m : ℝ) * T : ℝ) : ℂ) =
      Complex.I * ((-ξ : ℝ) : ℂ) * (((y : ℝ) + (m : ℝ) * T : ℝ) : ℂ) by push_cast; ring,
      norm_exp_I_mul_real_mul_real, one_mul]
    exact (norm_fejerTestFun_le _ _ _).trans (mul_le_mul_of_nonneg_left
      (hu_le m (y : ℝ) (abs_le.mpr ⟨by linarith [hy_mem.1], by linarith [hy_mem.2]⟩)) zero_le_two)
  have hint_real : ∑' m : ℤ, ∫ y in (0 : ℝ)..T, h (y + (m : ℝ) * T) = ∫ y : ℝ, h y := by
    have hsum1 :=
      ((hh_int.comp_mul_left' hT.ne').smul T).hasSum_intervalIntegral_comp_add_int.tsum_eq
    have hterm (m : ℤ) : ∫ u in (0 : ℝ)..1, T • h (T * (u + (m : ℝ))) =
        ∫ y in (0 : ℝ)..T, h (y + (m : ℝ) * T) := by
      have hc := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
        (fun y ↦ h (y + (m : ℝ) * T)) hT.ne'
      rw [mul_zero, mul_one] at hc
      calc ∫ u in (0 : ℝ)..1, T • h (T * (u + (m : ℝ)))
          = T • ∫ u in (0 : ℝ)..1, h (T * u + (m : ℝ) * T) := by
            rw [← intervalIntegral.integral_smul]
            exact intervalIntegral.integral_congr fun u _ ↦ by congr 2; ring
        _ = T • T⁻¹ • ∫ y in (0 : ℝ)..T, h (y + (m : ℝ) * T) := by rw [hc]
        _ = _ := by rw [smul_smul, mul_inv_cancel₀ hT.ne', one_smul]
    have htot : ∫ u : ℝ, T • h (T * u) = ∫ y : ℝ, h y := by
      rw [integral_smul, Measure.integral_comp_mul_left, abs_inv, abs_of_pos hT, smul_smul,
        mul_inv_cancel₀ hT.ne', one_smul]
    simp only [Pi.smul_apply] at hsum1
    rw [tsum_congr hterm] at hsum1
    exact hsum1.trans htot
  change FourierSeries.periodicFourierCoeff r (fejerPeriodized t δ r) k = _
  rw [FourierSeries.periodicFourierCoeff_def]
  have hintegrand (y : ℝ) :
      Complex.exp (-Complex.I * (y : ℂ) * (Real.pi : ℂ) * (k : ℂ) / (r : ℂ)) *
          fejerPeriodized t δ r y = ∑' m : ℤ, (f_cm m) y := by
    unfold fejerPeriodized; rw [← tsum_mul_left]
    exact tsum_congr fun m ↦ by rw [hper_exp y m]; rfl
  simp_rw [hintegrand]
  change (2 * (r : ℂ))⁻¹ * ∫ y in (0 : ℝ)..T, ∑' m : ℤ, (f_cm m) y = _
  have htsum_eq := (intervalIntegral.hasSum_intervalIntegral_of_summable_norm hf_sum).tsum_eq
  change ∑' m : ℤ, ∫ y in (0 : ℝ)..T, h (y + (m : ℝ) * T) =
    ∫ y in (0 : ℝ)..T, ∑' m : ℤ, (f_cm m) y at htsum_eq
  rw [← htsum_eq, hint_real,
    show (2 * (r : ℂ))⁻¹ = ((α / (n : ℝ) : ℝ) : ℂ) * (2 * (Real.pi : ℂ))⁻¹ by
      dsimp [r]; have := hα.ne'; have := hn_pos.ne'; have := Real.pi_ne_zero
      push_cast; field_simp, mul_assoc, integral_exp_mul_fejerTestFun hδ t ξ]

private lemma fejerPeriodized_eq_trigSum {α t δ : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (htδ : |t| + 2 * δ ≤ α) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    fejerPeriodized t δ (Real.pi * (n : ℝ) / α) x =
      ∑ k ∈ Finset.Icc (-n : ℤ) n,
        ((α / (n : ℝ) : ℝ) : ℂ) * (fejerTent δ ((k : ℝ) * α / (n : ℝ) - t) : ℂ) *
          Complex.exp (Complex.I * (((k : ℝ) * α / (n : ℝ) : ℝ) : ℂ) * (x : ℂ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  let r : ℝ := Real.pi * (n : ℝ) / α
  have hr : 0 < r := by positivity
  let T : ℝ := 2 * r
  have hT : 0 < T := by positivity
  rcases exists_norm_fejerTestDeriv_bound t δ hδ with ⟨Kd, hKd, hderiv_bound⟩
  rcases exists_summable_shift_majorant (R := 2 * T) hδ hT with ⟨u, hu_sum, _, hu_le⟩
  have hper : Function.Periodic (fejerPeriodized t δ r) (2 * r) := fun y ↦ by
    unfold fejerPeriodized; rw [← (Equiv.addRight (-1 : ℤ)).tsum_eq]
    exact tsum_congr fun m ↦ by congr 1; simp only [Equiv.coe_addRight]; push_cast; ring
  let ψ (y : ℝ) : ℂ := ∑' m : ℤ, fejerTestDeriv t δ (y + (m : ℝ) * T)
  have hderiv_Ioo {y : ℝ} (hy : y ∈ Set.Ioo (-T) (2 * T)) :
      HasDerivAt (fejerPeriodized t δ r) (ψ y) y := by
    have hy0 : (0 : ℝ) ∈ Set.Ioo (-T) (2 * T) := ⟨by linarith, by linarith⟩
    refine hasDerivAt_tsum_of_isPreconnected (u := fun m ↦ Kd * u m) (hu_sum.mul_left Kd)
      isOpen_Ioo isPreconnected_Ioo
      (fun m z _ ↦ by
        have hsh : HasDerivAt (fun w : ℝ ↦ w + (m : ℝ) * T) 1 z :=
          (hasDerivAt_id' z).add_const ((m : ℝ) * T)
        exact ((hasDerivAt_fejerTestFun t δ (z + (m : ℝ) * T)).scomp z hsh).congr_deriv
          (one_smul ℝ _))
      (fun m z hz ↦ (hderiv_bound _).trans
        (mul_le_mul_of_nonneg_left (hu_le m z (abs_le.mpr ⟨by linarith [hz.1], hz.2.le⟩)) hKd))
      hy0 ?_ hy
    exact Summable.of_norm_bounded (hu_sum.mul_left 2) fun m ↦
      (norm_fejerTestFun_le _ _ _).trans
        (mul_le_mul_of_nonneg_left (hu_le m 0 (by simp only [abs_zero]; positivity)) zero_le_two)
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 (2 * r)) := by
    have hcont_sub : Continuous ((Set.Ioo (-T) (2 * T)).domRestrict ψ) :=
      continuous_tsum (fun m ↦ (continuous_fejerTestDeriv t δ).comp (by fun_prop))
        (hu_sum.mul_left Kd) fun m z ↦ (hderiv_bound _).trans
          (mul_le_mul_of_nonneg_left (hu_le m z.1 (abs_le.mpr ⟨by linarith [z.2.1], z.2.2.le⟩)) hKd)
    exact (continuousOn_iff_continuous_domRestrict.mpr hcont_sub).mono fun z hz ↦
      ⟨by linarith [hz.1], by dsimp [T]; linarith [hz.2]⟩
  have hhasSum := FourierSeries.hasSum_periodicFourierCoeff_mul_exp hr hper
    ((hψ_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (isCompact_Icc.image_of_continuousOn hψ_cont.norm).bddAbove
    (fun y hy ↦ (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hderiv_Ioo (by
        rw [Set.uIcc_of_le hy.1] at hs
        exact ⟨by linarith [hs.1], by dsimp [T]; linarith [hs.2, hy.2]⟩))
      (hψ_cont.mono (Set.uIcc_of_le hy.1 ▸
        Set.Icc_subset_Icc_right hy.2)).intervalIntegrable).symm)
    x
  have hvanish (k : ℤ) (hk : k ∉ Finset.Icc (-n : ℤ) n) :
      FourierSeries.periodicFourierCoeff r (fejerPeriodized t δ r) k *
        Complex.exp (Complex.I * (x : ℂ) * (Real.pi : ℂ) * (k : ℂ) / (r : ℂ)) = 0 := by
    rw [periodicFourierCoeff_fejerPeriodized hα hδ hn k]
    have hk_gt : (n : ℝ) < |(k : ℝ)| := by
      have hnot := Finset.mem_Icc.not.mp hk; push Not at hnot
      by_cases h1 : -(n : ℤ) ≤ k
      · exact (by exact_mod_cast hnot h1 : (n : ℝ) < (k : ℝ)).trans_le (le_abs_self _)
      · push Not at h1
        have h2 : (k : ℝ) < -(n : ℝ) := by exact_mod_cast h1
        linarith [neg_le_abs (k : ℝ)]
    have hfreq_gt : α < |(k : ℝ) * α / (n : ℝ)| := by
      rw [abs_div, abs_mul, abs_of_pos hα, abs_of_pos hn_pos, lt_div_iff₀ hn_pos]; nlinarith
    have hdiff_gt : 2 * δ < |(k : ℝ) * α / (n : ℝ) - t| := by
      have htri : |(k : ℝ) * α / (n : ℝ)| ≤ |(k : ℝ) * α / (n : ℝ) - t| + |t| := by
        simpa using abs_add_le ((k : ℝ) * α / (n : ℝ) - t) t
      linarith
    have htent0 : fejerTent δ ((k : ℝ) * α / (n : ℝ) - t) = 0 := by
      dsimp [fejerTent]
      rw [max_eq_left (by linarith [(one_lt_div (by positivity)).mpr hdiff_gt]), mul_zero]
    simp [htent0]
  rw [← (hasSum_sum_of_ne_finset_zero hvanish).unique hhasSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [periodicFourierCoeff_fejerPeriodized hα hδ hn k]
  congr 1; congr 1
  dsimp [r]; have := hα.ne'; have := hn_pos.ne'; have := Real.pi_ne_zero; push_cast; field_simp

private lemma norm_fejerTestFun_sub_fejerPeriodized_le {t δ r x : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (hx : x ∈ Set.Icc (-r) r) :
    ‖fejerTestFun t δ x - fejerPeriodized t δ r x‖ ≤
      (δ * r)⁻¹ ^ 2 * ∑' m : ℤ, (1 / (m : ℝ) ^ 2) := by
  have hsum_per : Summable (fun m : ℤ ↦ fejerTestFun t δ (x + (m : ℝ) * (2 * r))) := by
    rcases exists_summable_shift_majorant (R := r) hδ (by positivity : 0 < 2 * r) with
      ⟨u, hu_sum, _, hu_le⟩
    exact Summable.of_norm_bounded (hu_sum.mul_left 2) fun m ↦ (norm_fejerTestFun_le _ _ _).trans
      (mul_le_mul_of_nonneg_left (hu_le m x (abs_le.mpr hx)) zero_le_two)
  have hsplit : fejerPeriodized t δ r x - fejerTestFun t δ x =
      ∑' m : ℤ, if m = 0 then 0 else fejerTestFun t δ (x + (m : ℝ) * (2 * r)) := by
    have h0 : fejerTestFun t δ x =
        ∑' m : ℤ, if m = (0 : ℤ) then fejerTestFun t δ (x + (m : ℝ) * (2 * r)) else 0 := by
      rw [tsum_ite_eq]; simp
    unfold fejerPeriodized
    rw [h0, ← Summable.tsum_sub hsum_per (summable_of_ne_finset_zero (s := {0}) fun m hm ↦
      ite_eq_right_iff.mpr fun h ↦ (hm (Finset.mem_singleton.mpr h)).elim)]
    exact tsum_congr fun m ↦ by split_ifs <;> simp
  rw [norm_sub_rev, hsplit]
  have hterm_le (m : ℤ) :
      ‖(if m = 0 then (0 : ℂ) else fejerTestFun t δ (x + (m : ℝ) * (2 * r)))‖ ≤
        (δ * r)⁻¹ ^ 2 * (1 / (m : ℝ) ^ 2) := by
    split_ifs with hm0
    · subst hm0; simp
    · have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
      have hshift : |(m : ℝ)| * r ≤ |x + (m : ℝ) * (2 * r)| := by
        have htri : |(m : ℝ) * (2 * r)| ≤ |x + (m : ℝ) * (2 * r)| + |(-x)| := by
          simpa using abs_add_le (x + (m : ℝ) * (2 * r)) (-x)
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * r), abs_neg] at htri
        have hx_le : |x| ≤ r := abs_le.mpr hx
        nlinarith
      have hpos_m : 0 < |(m : ℝ)| := by positivity
      have hne : δ * (x + (m : ℝ) * (2 * r)) ≠ 0 :=
        mul_ne_zero hδ.ne' fun h0 ↦ by rw [h0, abs_zero] at hshift; nlinarith
      rw [norm_fejerTestFun, ← sq_abs]
      have hs : |Real.sinc (δ * (x + (m : ℝ) * (2 * r)))| ≤ (δ * (|(m : ℝ)| * r))⁻¹ := by
        refine (abs_sinc_le_inv_abs hne).trans ?_
        rw [abs_mul, abs_of_pos hδ]
        exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hshift hδ.le)
      calc |Real.sinc (δ * (x + (m : ℝ) * (2 * r)))| ^ 2
          ≤ (δ * (|(m : ℝ)| * r))⁻¹ ^ 2 := by gcongr
        _ = (δ * r)⁻¹ ^ 2 * (1 / (m : ℝ) ^ 2) := by
            have hm_ne : (m : ℝ) ≠ 0 := fun h ↦ hm0 (by exact_mod_cast h)
            rw [mul_inv_rev, mul_pow, inv_pow, mul_pow, sq_abs]
            field_simp [hδ.ne', hr.ne', hm_ne]
  have hmaj := (Real.summable_one_div_int_pow.mpr one_lt_two).mul_left ((δ * r)⁻¹ ^ 2)
  have hnorm_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hmaj
  exact (norm_tsum_le_tsum_norm hnorm_sum).trans
    ((Summable.tsum_le_tsum hterm_le hnorm_sum hmaj).trans_eq tsum_mul_left)

private lemma tendsto_riemannSum_Icc {α : ℝ} (hα : 0 < α) {F : ℝ → ℂ}
    (hF : ContinuousOn F (Set.Icc (-α) α)) (hF_end : F α = 0) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc (-(n + 1 : ℤ)) (n + 1 : ℤ),
      ((α / (n + 1 : ℝ) : ℝ) : ℂ) * F ((k : ℝ) * α / (n + 1 : ℝ)))
      atTop (𝓝 (∫ ξ in (-α)..α, F ξ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hF) (ε / (4 * α)) (by positivity) with
    ⟨η, hη, huc_eta⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (α / η)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  let m : ℕ := n + 1
  have hm_pos : (0 : ℝ) < m := by positivity
  have hstep_lt : α / (m : ℝ) < η := by
    have hm_gt : α / η < (m : ℝ) := hN₀.trans_le (by dsimp [m]; exact_mod_cast Nat.le_succ_of_le hn)
    exact (div_lt_iff₀ hm_pos).mpr (by linarith [(div_lt_iff₀ hη).mp hm_gt])
  let a (j : ℕ) : ℝ := -α + (j : ℝ) * (α / (m : ℝ))
  have ha_mem {j : ℕ} (hj : j ≤ 2 * m) : a j ∈ Set.Icc (-α) α := by
    have hj_le : (j : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hj
    have hprod : (j : ℝ) * (α / (m : ℝ)) ≤ 2 * α := by
      calc (j : ℝ) * (α / (m : ℝ)) ≤ (2 * (m : ℝ)) * (α / (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hj_le (by positivity)
        _ = 2 * α := by field_simp [hm_pos.ne']
    exact ⟨le_add_of_nonneg_right (by positivity), by dsimp [a]; linarith⟩
  have hsum_eq : ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        ((α / (m : ℝ) : ℝ) : ℂ) * F ((k : ℝ) * α / (m : ℝ)) =
      ∑ j ∈ Finset.range (2 * m), ((α / (m : ℝ) : ℝ) : ℂ) * F (a j) := by
    have hsplit_Icc : Finset.Icc (-(m : ℤ)) (m : ℤ) =
        insert (m : ℤ) (Finset.Ico (-(m : ℤ)) (m : ℤ)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit_Icc, Finset.sum_insert (by simp),
      show ((m : ℤ) : ℝ) * α / (m : ℝ) = α by push_cast; field_simp [hm_pos.ne'], hF_end,
      mul_zero, zero_add]
    refine Finset.sum_bij (fun (k : ℤ) _ ↦ (k + m).toNat)
      (fun k hk ↦ by rcases Finset.mem_Ico.mp hk with ⟨_, _⟩; rw [Finset.mem_range]; omega)
      (fun k₁ hk₁ k₂ hk₂ _ ↦ by
        rcases Finset.mem_Ico.mp hk₁ with ⟨_, _⟩
        rcases Finset.mem_Ico.mp hk₂ with ⟨_, _⟩; omega)
      (fun j hj ↦ ⟨(j : ℤ) - m, Finset.mem_Ico.mpr ⟨by omega, by
        have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
      fun k hk ↦ ?_
    rcases Finset.mem_Ico.mp hk with ⟨h1, _⟩
    have hnat : (((k + m).toNat : ℕ) : ℝ) = (k : ℝ) + (m : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ k + (m : ℤ))
    congr 2; dsimp [a]; rw [hnat]; field_simp [hm_pos.ne']; ring
  have hint_adj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := F)
    (a := a) (n := 2 * m) fun j hj ↦ (hF.mono (by
      rw [Set.uIcc_of_le (by dsimp [a]; push_cast; linarith [show (0 : ℝ) ≤ α / m by positivity])]
      exact Set.Icc_subset_Icc (ha_mem hj.le).1
        (ha_mem (Nat.succ_le_of_lt hj)).2)).intervalIntegrable
  rw [show a 0 = -α by simp [a],
    show a (2 * m) = α by dsimp [a]; push_cast; field_simp [hm_pos.ne']; ring] at hint_adj
  have hcast_lhs : (∑ k ∈ Finset.Icc (-(n + 1 : ℤ)) (n + 1 : ℤ),
      ((α / (n + 1 : ℝ) : ℝ) : ℂ) * F ((k : ℝ) * α / (n + 1 : ℝ))) =
      ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), ((α / (m : ℝ) : ℝ) : ℂ) * F ((k : ℝ) * α / (m : ℝ)) := by
    have hm_int : (m : ℤ) = (n : ℤ) + 1 := Nat.cast_succ n
    have hm_real : (m : ℝ) = (n : ℝ) + 1 := Nat.cast_succ n
    rw [hm_int, hm_real]
  rw [hcast_lhs, dist_eq_norm, hsum_eq, ← hint_adj, ← Finset.sum_sub_distrib]
  have hterm_bound {j : ℕ} (hj : j ∈ Finset.range (2 * m)) :
      ‖((α / (m : ℝ) : ℝ) : ℂ) * F (a j) - ∫ ξ in a j..a (j + 1), F ξ‖ ≤
        (α / (m : ℝ)) * (ε / (4 * α)) := by
    have hj_lt : j < 2 * m := Finset.mem_range.mp hj
    have haj_le : a j ≤ a (j + 1) := by
      dsimp [a]; push_cast; linarith [show (0 : ℝ) ≤ α / m by positivity]
    have hlen : a (j + 1) - a j = α / (m : ℝ) := by dsimp [a]; push_cast; ring
    have hconst : ((α / (m : ℝ) : ℝ) : ℂ) * F (a j) = ∫ _ in a j..a (j + 1), F (a j) := by
      rw [intervalIntegral.integral_const, hlen, Complex.real_smul]
    have hintF : IntervalIntegrable F volume (a j) (a (j + 1)) :=
      (hF.mono (by
        rw [Set.uIcc_of_le haj_le]
        exact Set.Icc_subset_Icc (ha_mem hj_lt.le).1
          (ha_mem (Nat.succ_le_of_lt hj_lt)).2)).intervalIntegrable
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const hintF]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := a j) (b := a (j + 1))
      (C := ε / (4 * α)) (f := fun ξ ↦ F (a j) - F ξ) fun ξ hξ ↦ by
        rw [Set.uIoc_of_le haj_le] at hξ
        have hξ_mem : ξ ∈ Set.Icc (-α) α :=
          ⟨(ha_mem hj_lt.le).1.trans hξ.1.le, hξ.2.trans (ha_mem (Nat.succ_le_of_lt hj_lt)).2⟩
        have hd : dist (a j) ξ < η := by
          rw [Real.dist_eq, abs_of_nonpos (by linarith [hξ.1]), neg_sub]
          exact (by linarith [hξ.2] : ξ - a j ≤ a (j + 1) - a j).trans_lt (hlen ▸ hstep_lt)
        exact (dist_eq_norm (F (a j)) (F ξ) ▸ huc_eta (a j) (ha_mem hj_lt.le) ξ hξ_mem hd).le
    rwa [hlen, abs_of_pos (by positivity), mul_comm] at hb
  have hsum_le : ‖∑ j ∈ Finset.range (2 * m),
      (((α / (m : ℝ) : ℝ) : ℂ) * F (a j) - ∫ ξ in a j..a (j + 1), F ξ)‖ ≤ ε / 2 := by
    calc ‖∑ j ∈ Finset.range (2 * m), _‖
        ≤ ∑ j ∈ Finset.range (2 * m), _ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ Finset.range (2 * m), (α / (m : ℝ)) * (ε / (4 * α)) :=
          Finset.sum_le_sum fun j hj ↦ hterm_bound hj
      _ = ε / 2 := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast; field_simp [hm_pos.ne', hα.ne']; ring
  linarith

private lemma exists_complexMeasure_fejer_eq {α C : ℝ} (hα : 0 < α) {g : ℝ → ℂ}
    (hg_cont : ContinuousOn g (Set.Icc (-α) α)) (hg : IsKreinBoundedOn α C g) :
    ∃ μ : ComplexMeasure ℝ, μ.variation.real Set.univ ≤ C ∧
      ∀ (t δ : ℝ) (hδ : 0 < δ), |t| + 2 * δ ≤ α →
        ∫ᵛ x : ℝ, fejerTestC0 t δ hδ x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] =
          ∫ ξ in (t - 2 * δ)..(t + 2 * δ), (fejerTent δ (ξ - t) : ℂ) * g ξ := by
  choose Λ_seq hΛ_norm hΛ_approx using fun n : ℕ ↦
    exists_periodic_c0Dual hα hg (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
  rcases exists_subseq_tendsto_of_c0_strongDual_norm_le Λ_seq hΛ_norm with
    ⟨μ, φ, hφ_mono, hμ_var, hφ_tend⟩
  refine ⟨μ, hμ_var, fun t δ hδ htδ ↦ ?_⟩
  let F (ξ : ℝ) : ℂ := (fejerTent δ (ξ - t) : ℂ) * g ξ
  have htent_zero {ξ : ℝ} (hξ : 2 * δ ≤ |ξ - t|) : fejerTent δ (ξ - t) = 0 := by
    dsimp [fejerTent]
    rw [max_eq_left (by linarith [(one_le_div (by positivity)).mpr hξ]), mul_zero]
  have hF_end : F α = 0 := by
    simp [F, htent_zero (le_trans (by linarith [le_abs_self t]) (le_abs_self (α - t)))]
  have hF_cont : ContinuousOn F (Set.Icc (-α) α) :=
    (Complex.continuous_ofReal.comp (by unfold fejerTent; fun_prop)).continuousOn.mul hg_cont
  let R_sum (n : ℕ) : ℂ := ∑ k ∈ Finset.Icc (-(n + 1 : ℤ)) (n + 1 : ℤ),
    ((α / (n + 1 : ℝ) : ℝ) : ℂ) * F ((k : ℝ) * α / (n + 1 : ℝ))
  have hR_tend : Tendsto (fun m ↦ R_sum (φ m)) atTop (𝓝 (∫ ξ in (-α)..α, F ξ)) :=
    (tendsto_riemannSum_Icc hα hF_cont hF_end).comp hφ_mono.tendsto_atTop
  have hdiff_tend : Tendsto (fun m ↦ Λ_seq (φ m) (fejerTestC0 t δ hδ) - R_sum (φ m))
      atTop (𝓝 0) := by
    let S2 : ℝ := ∑' k : ℤ, (1 / (k : ℝ) ^ 2)
    refine squeeze_zero_norm (a := fun m ↦ C * ((δ * (Real.pi * (φ m + 1 : ℝ) / α))⁻¹ ^ 2 * S2))
      (fun m ↦ ?_) ?_
    · let n1 : ℕ := φ m + 1
      have hn1 : 1 ≤ n1 := Nat.succ_le_succ (Nat.zero_le _)
      let r_m : ℝ := Real.pi * (n1 : ℝ) / α
      have hr_m : 0 < r_m := by positivity
      have hS2_nn : 0 ≤ S2 := tsum_nonneg fun _ ↦ by positivity
      have hap := hΛ_approx (φ m) (fejerTestC0 t δ hδ)
        (fun k ↦ ((α / (n1 : ℝ) : ℝ) : ℂ) * (fejerTent δ ((k : ℝ) * α / (n1 : ℝ) - t) : ℂ))
        ((δ * r_m)⁻¹ ^ 2 * S2) (by positivity) fun x hx ↦ by
          change ‖fejerTestFun t δ x - _‖ ≤ _
          rw [← fejerPeriodized_eq_trigSum hα hδ htδ hn1 x]
          exact norm_fejerTestFun_sub_fejerPeriodized_le hδ hr_m hx
      have hsum_eq : (∑ k ∈ Finset.Icc (-((φ m + 1 : ℕ) : ℤ)) ((φ m + 1 : ℕ) : ℤ),
          (((α / (n1 : ℝ) : ℝ) : ℂ) * (fejerTent δ ((k : ℝ) * α / (n1 : ℝ) - t) : ℂ)) *
            g ((k : ℝ) * α / ((φ m + 1 : ℕ) : ℝ))) = R_sum (φ m) := by
        have hi : ((φ m + 1 : ℕ) : ℤ) = (φ m : ℤ) + 1 := by push_cast; rfl
        have hr1 : (n1 : ℝ) = (φ m : ℝ) + 1 := by dsimp [n1]; push_cast; rfl
        dsimp only [R_sum, F]; rw [hi, hr1]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
      rwa [hsum_eq, show r_m = Real.pi * (φ m + 1 : ℝ) / α by dsimp [r_m, n1]; push_cast; rfl]
        at hap
    · have hrew : (fun m : ℕ ↦ C * ((δ * (Real.pi * (φ m + 1 : ℝ) / α))⁻¹ ^ 2 * S2)) =
          fun m : ℕ ↦ (C * S2 * (α / (δ * Real.pi)) ^ 2) / ((φ m : ℝ) + 1) ^ 2 := by
        ext m; have := hα.ne'; have := hδ.ne'; have := Real.pi_ne_zero
        have hm : ((φ m : ℝ) + 1) ≠ 0 := by positivity
        field_simp
      rw [hrew]
      exact tendsto_const_nhds.div_atTop ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds))
  have hμ_eq : ∫ᵛ x : ℝ, fejerTestC0 t δ hδ x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] =
      ∫ ξ in (-α)..α, F ξ := by
    have hsum := hdiff_tend.add hR_tend; rw [zero_add] at hsum
    rw [show (fun m ↦ Λ_seq (φ m) (fejerTestC0 t δ hδ) - R_sum (φ m) + R_sum (φ m)) =
      fun m ↦ Λ_seq (φ m) (fejerTestC0 t δ hδ) from funext fun _ ↦ sub_add_cancel _ _] at hsum
    exact tendsto_nhds_unique (hφ_tend _) hsum
  rw [hμ_eq]
  have ha1 : -α ≤ t - 2 * δ := by linarith [neg_abs_le t]
  have hb1 : t + 2 * δ ≤ α := by linarith [le_abs_self t]
  have hab : t - 2 * δ ≤ t + 2 * δ := by linarith
  have hint (p q : ℝ) (hp : -α ≤ p) (hq : q ≤ α) (hpq : p ≤ q) :
      IntervalIntegrable F volume p q :=
    (hF_cont.mono (by rw [Set.uIcc_of_le hpq]; exact Set.Icc_subset_Icc hp hq)).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint (-α) (t - 2 * δ) le_rfl (by linarith) ha1)
      (hint (t - 2 * δ) α ha1 le_rfl (by linarith)),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hint (t - 2 * δ) (t + 2 * δ) ha1 hb1 hab)
      (hint (t + 2 * δ) α (by linarith) le_rfl hb1)]
  have hleft : ∫ ξ in (-α)..(t - 2 * δ), F ξ = 0 := by
    have hzero : Set.EqOn F (fun _ ↦ (0 : ℂ)) (Set.uIcc (-α) (t - 2 * δ)) := fun ξ hξ ↦ by
      rw [Set.uIcc_of_le ha1] at hξ
      have hge : 2 * δ ≤ |ξ - t| := by rw [abs_of_nonpos (by linarith [hξ.2])]; linarith [hξ.2]
      simp [F, htent_zero hge]
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
  have hright : ∫ ξ in (t + 2 * δ)..α, F ξ = 0 := by
    have hzero : Set.EqOn F (fun _ ↦ (0 : ℂ)) (Set.uIcc (t + 2 * δ) α) := fun ξ hξ ↦ by
      rw [Set.uIcc_of_le hb1] at hξ
      have hge : 2 * δ ≤ |ξ - t| := by rw [abs_of_nonneg (by linarith [hξ.1])]; linarith [hξ.1]
      simp [F, htent_zero hge]
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
  rw [hleft, hright, zero_add, add_zero]

private lemma integral_fejerTent_eq_one {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    ∫ ξ in (t - 2 * δ)..(t + 2 * δ), (fejerTent δ (ξ - t) : ℂ) = 1 := by
  have h0 := Fourier.integral_tentKernel_mul_cexp 0
  simp only [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    Real.sinc_zero, one_pow, Complex.ofReal_one] at h0
  have hsub := intervalIntegral.integral_comp_sub_right
    (fun s : ℝ ↦ (fejerTent δ s : ℂ)) t (a := t - 2 * δ) (b := t + 2 * δ)
  rw [sub_sub_cancel_left, add_sub_cancel_left] at hsub
  rw [hsub]
  have hscale := intervalIntegral.integral_comp_mul_left (a := (-1 : ℝ)) (b := 1)
    (fun s : ℝ ↦ (fejerTent δ s : ℂ)) (by positivity : (2 * δ) ≠ 0)
  have hmul_eq : ∫ u in (-1 : ℝ)..1, (fejerTent δ (2 * δ * u) : ℂ) = (2 * δ)⁻¹ • (1 : ℂ) := by
    have hcongr (u : ℝ) :
        (fejerTent δ (2 * δ * u) : ℂ) = (2 * δ)⁻¹ • (Fourier.tentKernel u : ℂ) := by
      rw [Complex.real_smul]; dsimp [fejerTent]
      have habs : |2 * δ * u| / (2 * δ) = |u| := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * δ), mul_div_cancel_left₀ _ (by positivity)]
      rw [Fourier.tentKernel_def, max_comm, habs, Complex.ofReal_mul]
    simp_rw [hcongr]; rw [intervalIntegral.integral_smul, h0]
  rw [show (2 * δ) * (-1 : ℝ) = -(2 * δ) by ring, mul_one] at hscale
  calc ∫ x in -(2 * δ)..2 * δ, (fejerTent δ x : ℂ)
      = (2 * δ) • ((2 * δ)⁻¹ • ∫ x in -(2 * δ)..2 * δ, (fejerTent δ x : ℂ)) := by
        rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    _ = (2 * δ) • ((2 * δ)⁻¹ • (1 : ℂ)) := by rw [hscale.symm.trans hmul_eq]
    _ = 1 := by rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

private lemma fourierStieltjesIntegral_eq_of_fejer_eq (μ : ComplexMeasure ℝ)
    {g : ℝ → ℂ} {t δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hg_cont : ContinuousAt g t)
    (hg_int : ∀ δ, 0 < δ → δ ≤ δ₀ →
      IntervalIntegrable (fun ξ ↦ (fejerTent δ (ξ - t) : ℂ) * g ξ) volume
        (t - 2 * δ) (t + 2 * δ))
    (hfejer : ∀ (δ : ℝ) (hδ : 0 < δ), δ ≤ δ₀ →
      ∫ᵛ x : ℝ, fejerTestC0 t δ hδ x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] =
        ∫ ξ in (t - 2 * δ)..(t + 2 * δ), (fejerTent δ (ξ - t) : ℂ) * g ξ) :
    fourierStieltjesIntegral μ t = g t := by
  let δ_seq (m : ℕ) : ℝ := δ₀ / ((m : ℝ) + 1)
  have hδ_pos (m : ℕ) : 0 < δ_seq m := div_pos hδ₀ (by positivity)
  have hδ_le (m : ℕ) : δ_seq m ≤ δ₀ :=
    div_le_self hδ₀.le (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hδ_tend : Tendsto δ_seq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlhs : Tendsto
      (fun m : ℕ ↦ ∫ᵛ x : ℝ, fejerTestC0 t (δ_seq m) (hδ_pos m) x
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ])
      atTop (𝓝 (fourierStieltjesIntegral μ t)) := by
    rw [fourierStieltjesIntegral_def]
    refine VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun m ↦ (fejerTestC0 t (δ_seq m) (hδ_pos m)).continuous.aestronglyMeasurable)
      (integrable_const 1)
      (fun m ↦ Filter.Eventually.of_forall fun x ↦ by
        change ‖fejerTestFun t (δ_seq m) x‖ ≤ 1
        rw [norm_fejerTestFun, ← sq_abs]
        nlinarith [Real.abs_sinc_le_one (δ_seq m * x), abs_nonneg (Real.sinc (δ_seq m * x))])
      (Filter.Eventually.of_forall fun x ↦ ?_)
    change Tendsto (fun m : ℕ ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
      ((Real.sinc (δ_seq m * x) ^ 2 : ℝ) : ℂ)) atTop
      (𝓝 (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))))
    have hs : Tendsto (fun m : ℕ ↦ ((Real.sinc (δ_seq m * x) ^ 2 : ℝ) : ℂ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun m : ℕ ↦ δ_seq m * x) atTop (𝓝 0) := by
        simpa using hδ_tend.mul_const x
      simpa [Real.sinc_zero, Complex.ofReal_pow] using
        (Complex.continuous_ofReal.continuousAt.tendsto.comp
          (Real.continuous_sinc.continuousAt.tendsto.comp h1)).pow 2
    simpa using tendsto_const_nhds.mul hs
  have hrhs : Tendsto
      (fun m : ℕ ↦ ∫ ξ in (t - 2 * δ_seq m)..(t + 2 * δ_seq m),
        (fejerTent (δ_seq m) (ξ - t) : ℂ) * g ξ)
      atTop (𝓝 (g t)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases Metric.continuousAt_iff.mp hg_cont (ε / 2) (half_pos hε) with ⟨η, hη, hcont_eta⟩
    rcases Metric.tendsto_atTop.mp hδ_tend (η / 4) (by positivity) with ⟨M₀, hM₀⟩
    refine ⟨M₀, fun m hm ↦ ?_⟩
    let δ := δ_seq m
    have hδ : 0 < δ := hδ_pos m
    have hδ_eta : 2 * δ < η := by
      have hd := hM₀ m hm; rw [Real.dist_eq, sub_zero, abs_of_pos hδ] at hd; linarith
    rw [dist_eq_norm]
    have hgt_eq : g t = ∫ ξ in (t - 2 * δ)..(t + 2 * δ), (fejerTent δ (ξ - t) : ℂ) * g t := by
      rw [intervalIntegral.integral_mul_const, integral_fejerTent_eq_one hδ t, one_mul]
    have hint_tent : IntervalIntegrable (fun ξ ↦ (fejerTent δ (ξ - t) : ℂ) * g t) volume
        (t - 2 * δ) (t + 2 * δ) :=
      Continuous.intervalIntegrable
        ((Complex.continuous_ofReal.comp (by unfold fejerTent; fun_prop)).mul continuous_const) _ _
    rw [hgt_eq, ← intervalIntegral.integral_sub (hg_int δ hδ (hδ_le m)) hint_tent]
    have htent_nn (ξ : ℝ) : 0 ≤ fejerTent δ (ξ - t) := by unfold fejerTent; positivity
    have hdom : ∀ ξ ∈ Set.Icc (t - 2 * δ) (t + 2 * δ),
        ‖(fejerTent δ (ξ - t) : ℂ) * g ξ - (fejerTent δ (ξ - t) : ℂ) * g t‖ ≤
          fejerTent δ (ξ - t) * (ε / 2) := fun ξ hξ ↦ by
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (htent_nn ξ)]
      refine mul_le_mul_of_nonneg_left ?_ (htent_nn ξ)
      rw [← dist_eq_norm]; refine (hcont_eta ?_).le; rw [Real.dist_eq]
      exact (abs_le.mpr ⟨by linarith [hξ.1], by linarith [hξ.2]⟩).trans_lt hδ_eta
    have hint_norm := intervalIntegral.integral_mono_on (by linarith : t - 2 * δ ≤ t + 2 * δ)
      ((hg_int δ hδ (hδ_le m)).sub hint_tent).norm
      ((by unfold fejerTent; fun_prop : Continuous fun ξ : ℝ ↦
        fejerTent δ (ξ - t) * (ε / 2)).intervalIntegrable _ _) hdom
    have htent_real : ∫ ξ in (t - 2 * δ)..(t + 2 * δ), fejerTent δ (ξ - t) = 1 := by
      have hc := congrArg Complex.re (integral_fejerTent_eq_one hδ t)
      rwa [intervalIntegral.integral_ofReal, Complex.ofReal_re, Complex.one_re] at hc
    have hb : ‖∫ ξ in (t - 2 * δ)..(t + 2 * δ),
        ((fejerTent δ (ξ - t) : ℂ) * g ξ - (fejerTent δ (ξ - t) : ℂ) * g t)‖ ≤ ε / 2 :=
      (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans
        (hint_norm.trans (by rw [intervalIntegral.integral_mul_const, htent_real, one_mul]))
    exact lt_of_le_of_lt hb (half_lt_self hε)
  have heq_seq (m : ℕ) :
      ∫ᵛ x : ℝ, fejerTestC0 t (δ_seq m) (hδ_pos m) x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] =
        ∫ ξ in (t - 2 * δ_seq m)..(t + 2 * δ_seq m),
          (fejerTent (δ_seq m) (ξ - t) : ℂ) * g ξ := hfejer (δ_seq m) (hδ_pos m) (hδ_le m)
  exact tendsto_nhds_unique hlhs (by simpa [heq_seq] using hrhs)

/-! ### 3. Krein's Local and Global Fourier–Stieltjes Representation Theorems -/

/-- **Krein's local Fourier–Stieltjes representation theorem** (1943, Theorem 1):
Let `0 < α` and let `g : ℝ → ℂ` be continuous on `Set.Icc (-α) α` and satisfy
`IsKreinBoundedOn α C g`. Then there exists a complex Borel measure `μ : ComplexMeasure ℝ` with
total variation `μ.variation.real Set.univ ≤ C` whose Fourier–Stieltjes integral agrees with `g`
throughout `Set.Icc (-α) α`. -/
theorem exists_complexMeasure_fourierStieltjesIntegral_eq_on_Icc {α C : ℝ} (hα : 0 < α)
    {g : ℝ → ℂ} (hg_cont : ContinuousOn g (Set.Icc (-α) α)) (hg : IsKreinBoundedOn α C g) :
    ∃ μ : ComplexMeasure ℝ,
      μ.variation.real Set.univ ≤ C ∧
      ∀ t ∈ Set.Icc (-α) α, fourierStieltjesIntegral μ t = g t := by
  rcases exists_complexMeasure_fejer_eq hα hg_cont hg with ⟨μ, hμ_var, hfejer⟩
  refine ⟨μ, hμ_var, ?_⟩
  have heq_Ioo : Set.EqOn (fourierStieltjesIntegral μ) g (Set.Ioo (-α) α) := fun t ht ↦ by
    have habs_lt : |t| < α := abs_lt.mpr ht
    let δ₀ : ℝ := (α - |t|) / 4
    have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; linarith
    refine fourierStieltjesIntegral_eq_of_fejer_eq μ hδ₀
      (hg_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)) (fun δ hδ hδ_le ↦ ?_)
      (fun δ hδ hδ_le ↦ hfejer t δ hδ (by dsimp [δ₀] at hδ_le; linarith))
    have hsub : Set.uIcc (t - 2 * δ) (t + 2 * δ) ⊆ Set.Icc (-α) α := by
      rw [Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc (by dsimp [δ₀] at hδ_le; linarith [neg_abs_le t])
        (by dsimp [δ₀] at hδ_le; linarith [le_abs_self t])
    exact (((Complex.continuous_ofReal.comp (by unfold fejerTent; fun_prop)).continuousOn.mono
      (Set.subset_univ _)).mul (hg_cont.mono hsub)).intervalIntegrable
  exact heq_Ioo.of_subset_closure (continuous_fourierStieltjesIntegral μ).continuousOn hg_cont
    Set.Ioo_subset_Icc_self (closure_Ioo (by linarith : -α ≠ α)).symm.subset

/-- Necessary and sufficient local Krein criterion on `Set.Icc (-α) α` (`0 < α`). -/
theorem exists_complexMeasure_fourierStieltjesIntegral_eq_on_Icc_iff {α C : ℝ} (hα : 0 < α)
    {g : ℝ → ℂ} :
    (∃ μ : ComplexMeasure ℝ,
      μ.variation.real Set.univ ≤ C ∧
      ∀ t ∈ Set.Icc (-α) α, fourierStieltjesIntegral μ t = g t) ↔
      ContinuousOn g (Set.Icc (-α) α) ∧ IsKreinBoundedOn α C g := by
  refine ⟨?_, fun ⟨hcont, hkr⟩ ↦
    exists_complexMeasure_fourierStieltjesIntegral_eq_on_Icc hα hcont hkr⟩
  rintro ⟨μ, hvar, hμ⟩
  refine ⟨(continuous_fourierStieltjesIntegral μ).continuousOn.congr fun t ht ↦ (hμ t ht).symm, ?_⟩
  rcases isKreinBoundedOn_iff.mp
      ((isKreinBoundedOn_fourierStieltjesIntegral μ α).mono_const hvar) with ⟨hC, hb⟩
  refine isKreinBoundedOn_iff.mpr ⟨hC, fun m c t ht M hM0 hM ↦ ?_⟩
  have heq : (∑ j : Fin m, c j * g (t j)) =
      ∑ j : Fin m, c j * fourierStieltjesIntegral μ (t j) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hμ (t j) (ht j)]
  rw [heq]; exact hb m c t ht M hM0 hM

/-- **Global Krein / Bochner–Schoenberg–Eberlein representation theorem**:
Every continuous function `g : ℝ → ℂ` satisfying `IsKreinBounded C g` is the Fourier–Stieltjes
integral of a complex Borel measure `μ : ComplexMeasure ℝ` on `ℝ` with total variation
`μ.variation.real Set.univ ≤ C`. -/
theorem exists_complexMeasure_fourierStieltjesIntegral_eq {C : ℝ} {g : ℝ → ℂ}
    (hg_cont : Continuous g) (hg : IsKreinBounded C g) :
    ∃ μ : ComplexMeasure ℝ,
      μ.variation.real Set.univ ≤ C ∧ ∀ t : ℝ, fourierStieltjesIntegral μ t = g t := by
  choose μ_N hμ_N hfejer_N using fun N : ℕ ↦
    exists_complexMeasure_fejer_eq (by positivity : (0 : ℝ) < (N : ℝ) + 1)
      hg_cont.continuousOn (hg.isKreinBoundedOn ((N : ℝ) + 1))
  rcases exists_subseq_weakStar_tendsto μ_N hμ_N with ⟨μ, φ, hφ_mono, hμ_var, hφ_tend⟩
  refine ⟨μ, hμ_var, fun t ↦ fourierStieltjesIntegral_eq_of_fejer_eq μ zero_lt_one
    hg_cont.continuousAt
    (fun δ _ _ ↦ Continuous.intervalIntegrable
      ((Complex.continuous_ofReal.comp (by unfold fejerTent; fun_prop)).mul hg_cont) _ _)
    fun δ hδ _ ↦ ?_⟩
  obtain ⟨M₀, hM₀⟩ := exists_nat_ge (|t| + 2 * δ)
  have hev : ∀ᶠ m in atTop,
      (∫ᵛ x : ℝ, fejerTestC0 t δ hδ x ∂[ContinuousLinearMap.mul ℝ ℂ; μ_N (φ m)]) =
        ∫ ξ in (t - 2 * δ)..(t + 2 * δ), (fejerTent δ (ξ - t) : ℂ) * g ξ := by
    filter_upwards [Filter.Ici_mem_atTop M₀] with m hm
    exact hfejer_N (φ m) t δ hδ
      (by linarith [hM₀.trans (Nat.cast_le.mpr ((Set.mem_Ici.mp hm).trans (hφ_mono.id_le m)))])
  exact tendsto_nhds_unique (hφ_tend _) (tendsto_const_nhds.congr' (Filter.EventuallyEq.symm hev))

/-- Global existence and uniqueness of the representing `ComplexMeasure ℝ` for continuous
Krein-bounded functions on `ℝ`. -/
theorem existsUnique_complexMeasure_fourierStieltjesIntegral_eq {C : ℝ} {g : ℝ → ℂ}
    (hg_cont : Continuous g) (hg : IsKreinBounded C g) :
    ∃! μ : ComplexMeasure ℝ,
      μ.variation.real Set.univ ≤ C ∧ ∀ t : ℝ, fourierStieltjesIntegral μ t = g t := by
  rcases exists_complexMeasure_fourierStieltjesIntegral_eq hg_cont hg with ⟨μ, hμ_var, hμ_eq⟩
  exact ⟨μ, ⟨hμ_var, hμ_eq⟩, fun ν ⟨_, hν_eq⟩ ↦
    ext_of_fourierStieltjesIntegral_eq fun t ↦ (hν_eq t).trans (hμ_eq t).symm⟩

/-- Necessary and sufficient global Krein / Bochner–Schoenberg–Eberlein criterion on `ℝ`. -/
theorem exists_complexMeasure_fourierStieltjesIntegral_eq_iff {C : ℝ} {g : ℝ → ℂ} :
    (∃ μ : ComplexMeasure ℝ,
      μ.variation.real Set.univ ≤ C ∧ ∀ t : ℝ, fourierStieltjesIntegral μ t = g t) ↔
      Continuous g ∧ IsKreinBounded C g := by
  refine ⟨?_, fun ⟨hcont, hkr⟩ ↦ exists_complexMeasure_fourierStieltjesIntegral_eq hcont hkr⟩
  rintro ⟨μ, hvar, hμ⟩
  rw [show g = fourierStieltjesIntegral μ from funext fun t ↦ (hμ t).symm]
  exact ⟨continuous_fourierStieltjesIntegral μ,
    (isKreinBounded_fourierStieltjesIntegral μ).mono_const hvar⟩

/-! ### 4. Non-Vacuity and Continuity-Sharpness Witnesses -/

/-- Every pure frequency character `t ↦ exp (I * t * a)` is globally Krein-bounded with sharp
constant `1`. -/
theorem isKreinBounded_exp_mul (a : ℝ) :
    IsKreinBounded 1 (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (a : ℂ))) := by
  have h := isKreinBounded_fourierStieltjesIntegral (VectorMeasure.dirac a (1 : ℂ))
  rw [variation_dirac_real_univ, norm_one] at h
  convert h using 1; ext t; simp [fourierStieltjesIntegral_dirac]

/-- Every pure frequency character `t ↦ exp (I * t * a)` is locally Krein-bounded on
`[-\alpha, \alpha]` with sharp constant `1`. -/
theorem isKreinBoundedOn_exp_mul (α a : ℝ) :
    IsKreinBoundedOn α 1 (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (a : ℂ))) :=
  (isKreinBounded_exp_mul a).isKreinBoundedOn α

/-- The discontinuous indicator function of `{0}` on `ℝ`: `1` at `t = 0` and `0` for `t ≠ 0`. -/
def originIndicator (t : ℝ) : ℂ := if t = 0 then 1 else 0

/-- Definitional unfolding of `MeasureTheory.ComplexMeasure.originIndicator`. -/
theorem originIndicator_def (t : ℝ) : originIndicator t = if t = 0 then 1 else 0 := by rfl

/-- Evaluation of `originIndicator` at `0`. -/
@[simp, grind =]
theorem originIndicator_zero : originIndicator 0 = 1 := by simp [originIndicator]

/-- Evaluation of `originIndicator` away from `0`. -/
theorem originIndicator_of_ne_zero {t : ℝ} (ht : t ≠ 0) : originIndicator t = 0 := by
  simp [originIndicator, ht]

/-- Sharpness witness: the discontinuous indicator `originIndicator` satisfies `IsKreinBounded 1`
globally on `ℝ` (via ergodic Cesàro averaging of trigonometric polynomials). -/
theorem isKreinBounded_originIndicator : IsKreinBounded 1 originIndicator := by
  refine isKreinBounded_iff.mpr ⟨zero_le_one, fun m c t M _ hM ↦ ?_⟩
  rw [one_mul]
  have h_tendsto_mode (j : Fin m) :
      Tendsto (fun R : ℝ ↦ ((2 * R : ℂ)⁻¹ *
        ∫ x in (-R)..R, Complex.exp (Complex.I * (t j : ℂ) * (x : ℂ))))
        atTop (𝓝 (originIndicator (t j))) := by
    by_cases htj : t j = 0
    · simp only [htj, originIndicator_zero, Complex.ofReal_zero, mul_zero, zero_mul,
        Complex.exp_zero]
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [Filter.Ioi_mem_atTop (0 : ℝ)] with R (hR : 0 < R)
      have hR_ne : (2 * R : ℂ) ≠ 0 := by
        exact_mod_cast (ne_of_gt (by positivity : (0 : ℝ) < 2 * R))
      rw [intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul, Complex.real_smul, mul_one]
      push_cast; exact (inv_mul_cancel₀ hR_ne).symm
    · rw [originIndicator_of_ne_zero htj]
      have h_int (R : ℝ) :
          ∫ x in (-R)..R, Complex.exp (Complex.I * (t j : ℂ) * (x : ℂ)) =
            (Complex.exp (Complex.I * (t j : ℂ) * (R : ℂ)) -
              Complex.exp (Complex.I * (t j : ℂ) * ((-R : ℝ) : ℂ))) /
              (Complex.I * (t j : ℂ)) := by
        have hc_ne : Complex.I * (t j : ℂ) ≠ 0 :=
          mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr htj)
        have hderiv (x : ℝ) : HasDerivAt
            (fun y : ℝ ↦ Complex.exp (Complex.I * (t j : ℂ) * (y : ℂ)) / (Complex.I * (t j : ℂ)))
            (Complex.exp (Complex.I * (t j : ℂ) * (x : ℂ))) x := by
          have h1 : HasDerivAt (fun y : ℝ ↦ Complex.I * (t j : ℂ) * (y : ℂ))
              (Complex.I * (t j : ℂ)) x := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (Complex.I * (t j : ℂ))
          simpa [hc_ne] using h1.cexp.div_const (Complex.I * (t j : ℂ))
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
          (Continuous.intervalIntegrable (by fun_prop) _ _), sub_div]
      refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := |t j|⁻¹)).div_atTop tendsto_id)
      filter_upwards [Filter.Ioi_mem_atTop (0 : ℝ)] with R (hR : 0 < R)
      rw [h_int R, norm_mul, norm_div, norm_inv]
      have hnum : ‖Complex.exp (Complex.I * (t j : ℂ) * (R : ℂ)) -
          Complex.exp (Complex.I * (t j : ℂ) * ((-R : ℝ) : ℂ))‖ ≤ 2 :=
        (norm_sub_le _ _).trans_eq (by
          rw [norm_exp_I_mul_real_mul_real, norm_exp_I_mul_real_mul_real]; norm_num)
      have h2R : ‖(2 * R : ℂ)‖ = 2 * R := by
        rw [show (2 * R : ℂ) = ((2 * R : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      rw [h2R, show ‖Complex.I * (t j : ℂ)‖ = |t j| by simp]
      calc (2 * R)⁻¹ * (‖Complex.exp (Complex.I * (t j : ℂ) * (R : ℂ)) -
              Complex.exp (Complex.I * (t j : ℂ) * ((-R : ℝ) : ℂ))‖ / |t j|)
          ≤ (2 * R)⁻¹ * (2 / |t j|) := by gcongr
        _ = |t j|⁻¹ / R := by field_simp
  have h_finset (S : Finset (Fin m)) :
      Tendsto (fun R : ℝ ↦ (2 * R : ℂ)⁻¹ *
        ∫ x in (-R)..R, ∑ j ∈ S, c j * Complex.exp (Complex.I * (t j : ℂ) * (x : ℂ)))
        atTop (𝓝 (∑ j ∈ S, c j * originIndicator (t j))) := by
    induction S using Finset.cons_induction with
    | empty => simp
    | cons j S _ ih =>
      simp only [Finset.sum_cons]
      refine (((h_tendsto_mode j).const_mul (c j)).add ih).congr fun R ↦ ?_
      rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul]
      ring
  refine le_of_tendsto (h_finset Finset.univ).norm ?_
  filter_upwards [Filter.Ioi_mem_atTop (0 : ℝ)] with R (hR : 0 < R)
  have h2R_norm : ‖(2 * R : ℂ)‖ = 2 * R := by
    rw [show (2 * R : ℂ) = ((2 * R : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [norm_mul, norm_inv, h2R_norm]
  have hint_le : ‖∫ x in (-R)..R,
      ∑ j : Fin m, c j * Complex.exp (Complex.I * (t j : ℂ) * (x : ℂ))‖ ≤ M * (2 * R) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := -R) (b := R) (C := M)
      (f := fun x : ℝ ↦ ∑ j : Fin m, c j * Complex.exp (Complex.I * (t j : ℂ) * (x : ℂ)))
      fun x _ ↦ hM x
    rwa [show |R - -R| = 2 * R from
      (by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)])] at hb
  calc (2 * R)⁻¹ * ‖∫ x in (-R)..R,
          ∑ j : Fin m, c j * Complex.exp (Complex.I * (t j : ℂ) * (x : ℂ))‖
      ≤ (2 * R)⁻¹ * (M * (2 * R)) := by gcongr
    _ = M := by field_simp

/-- Local Krein boundedness of `originIndicator` with constant `1` on `[-\alpha, \alpha]`. -/
theorem isKreinBoundedOn_originIndicator (α : ℝ) : IsKreinBoundedOn α 1 originIndicator :=
  isKreinBounded_originIndicator.isKreinBoundedOn α

/-- `originIndicator` is discontinuous at `0`. -/
theorem not_continuousAt_originIndicator_zero : ¬ ContinuousAt originIndicator 0 := by
  intro hcont
  have hval := hcont.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hzero : (originIndicator ∘ fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) = fun _ ↦ (0 : ℂ) :=
    funext fun _ ↦ originIndicator_of_ne_zero (one_div_ne_zero (by positivity))
  rw [hzero, originIndicator_zero] at hval
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hval)

/-- Continuity sharpness on `[-\alpha, \alpha]` (`0 < α`): despite satisfying
`IsKreinBoundedOn α 1`, `originIndicator` admits no representation by any `ComplexMeasure ℝ` on
`Set.Icc (-α) α`. -/
theorem not_exists_complexMeasure_originIndicator_Icc {α : ℝ} (hα : 0 < α) :
    ¬ ∃ μ : ComplexMeasure ℝ, ∀ t ∈ Set.Icc (-α) α,
      fourierStieltjesIntegral μ t = originIndicator t := by
  rintro ⟨μ, hμ⟩
  exact not_continuousAt_originIndicator_zero
    (((continuous_fourierStieltjesIntegral μ).continuousAt).congr
      (Filter.eventuallyEq_of_mem (Icc_mem_nhds (by linarith) hα) hμ))

/-- Global continuity sharpness: despite satisfying `IsKreinBounded 1`, `originIndicator` admits no
representation by any `ComplexMeasure ℝ` on `ℝ`. -/
theorem not_exists_complexMeasure_originIndicator :
    ¬ ∃ μ : ComplexMeasure ℝ, ∀ t : ℝ, fourierStieltjesIntegral μ t = originIndicator t := by
  rintro ⟨μ, hμ⟩
  exact not_exists_complexMeasure_originIndicator_Icc zero_lt_one ⟨μ, fun t _ ↦ hμ t⟩

end MeasureTheory.ComplexMeasure
