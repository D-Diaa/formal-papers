module

public import PaperLib.Dynamics.Billiard.LemonBadNeighborhood
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Asymmetric Lemon Billiard Transition Differentials and Matrix Signs

Exact Fréchet differentials (`HasFDerivAt`) of same-arc shear and cross-arc transition maps on
the asymmetric lemon billiard table (`Dynamics.LemonParams`), two-step/four-step/multi-bounce
transition matrices, and entrywise negativity of the two-step cross-arc differential matrix
under standard Lean axioms.
-/

public section

namespace Dynamics

/-! ### Section 1: Coordinate charts, continuous linear action, and transition matrices -/

section ChartsAndMatrices

/-- Angular coordinate ($\varphi$ on $\Gamma_r$ or $\Phi$ on $\Gamma_R$) of a phase point. -/
@[expose] def lemonAngCoord : LemonPhase → ℝ
  | .small φ _ => φ
  | .large Φ _ => Φ

/-- Reflection-angle coordinate $\theta$ of a lemon phase point. -/
@[expose] def lemonDirCoord : LemonPhase → ℝ
  | .small _ θ => θ
  | .large _ θ => θ

/-- Local coordinate pair $(\alpha, \theta) \in \mathbb{R}^2$ of a lemon phase point. -/
@[expose] def lemonPhaseCoords (x : LemonPhase) : ℝ × ℝ := (lemonAngCoord x, lemonDirCoord x)

/-- Replace the coordinates of a lemon phase point while preserving its boundary component. -/
@[expose] def lemonWithSameArc (x : LemonPhase) (u : ℝ × ℝ) : LemonPhase :=
  match x with
  | .small _ _ => LemonPhase.small u.1 u.2
  | .large _ _ => LemonPhase.large u.1 u.2

/-- Local coordinate chart representation of a phase-space map in the chart of `x`. -/
@[expose] def lemonChartMap (f : LemonPhase → LemonPhase) (x : LemonPhase) (u : ℝ × ℝ) : ℝ × ℝ :=
  lemonPhaseCoords (f (lemonWithSameArc x u))

/-- Angular coordinate on the small arc. -/
@[simp] lemma lemonAngCoord_small (φ θ : ℝ) : lemonAngCoord (.small φ θ) = φ := rfl

/-- Angular coordinate on the large arc. -/
@[simp] lemma lemonAngCoord_large (Φ θ : ℝ) : lemonAngCoord (.large Φ θ) = Φ := rfl

/-- Reflection-angle coordinate on the small arc. -/
@[simp] lemma lemonDirCoord_small (φ θ : ℝ) : lemonDirCoord (.small φ θ) = θ := rfl

/-- Reflection-angle coordinate on the large arc. -/
@[simp] lemma lemonDirCoord_large (Φ θ : ℝ) : lemonDirCoord (.large Φ θ) = θ := rfl

/-- Definitional expansion of `Dynamics.lemonPhaseCoords`. -/
lemma lemonPhaseCoords_def (x : LemonPhase) :
    lemonPhaseCoords x = (lemonAngCoord x, lemonDirCoord x) := rfl

/-- Local coordinates of a small-arc point. -/
@[simp] lemma lemonPhaseCoords_small (φ θ : ℝ) : lemonPhaseCoords (.small φ θ) = (φ, θ) := rfl

/-- Local coordinates of a large-arc point. -/
@[simp] lemma lemonPhaseCoords_large (Φ θ : ℝ) : lemonPhaseCoords (.large Φ θ) = (Φ, θ) := rfl

/-- Updating coordinates on a small-arc point preserves the small-arc tag. -/
@[simp] lemma lemonWithSameArc_small (φ θ : ℝ) (u : ℝ × ℝ) :
    lemonWithSameArc (.small φ θ) u = .small u.1 u.2 := rfl

/-- Updating coordinates on a large-arc point preserves the large-arc tag. -/
@[simp] lemma lemonWithSameArc_large (Φ θ : ℝ) (u : ℝ × ℝ) :
    lemonWithSameArc (.large Φ θ) u = .large u.1 u.2 := rfl

/-- Left inverse identity for `Dynamics.lemonWithSameArc` and `Dynamics.lemonPhaseCoords`. -/
@[simp] lemma lemonWithSameArc_lemonPhaseCoords (x : LemonPhase) :
    lemonWithSameArc x (lemonPhaseCoords x) = x := by cases x <;> rfl

/-- Right inverse identity for `Dynamics.lemonPhaseCoords` and `Dynamics.lemonWithSameArc`. -/
@[simp] lemma lemonPhaseCoords_lemonWithSameArc (x : LemonPhase) (u : ℝ × ℝ) :
    lemonPhaseCoords (lemonWithSameArc x u) = u := by cases x <;> rfl

/-- Definitional expansion of `Dynamics.lemonChartMap`. -/
lemma lemonChartMap_def (f : LemonPhase → LemonPhase) (x : LemonPhase) (u : ℝ × ℝ) :
    lemonChartMap f x u = lemonPhaseCoords (f (lemonWithSameArc x u)) := rfl

/-- Continuous $\mathbb{R}$-linear action of a $2 \times 2$ real matrix on $\mathbb{R}^2$. -/
@[expose] noncomputable def billiardDiffActionCLM (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (ℝ × ℝ) →L[ℝ] ℝ × ℝ where
  toFun := billiardDiffAction M
  map_add' := billiardDiffAction_add M
  map_smul' c v := by simpa using billiardDiffAction_smul M c v
  cont := by
    rw [show billiardDiffAction M = fun v ↦ (M 0 0 * v.1 + M 0 1 * v.2,
      M 1 0 * v.1 + M 1 1 * v.2) from funext (billiardDiffAction_apply M)]
    fun_prop

/-- Evaluation of `Dynamics.billiardDiffActionCLM` agrees with `Dynamics.billiardDiffAction`. -/
@[simp] lemma billiardDiffActionCLM_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) :
    billiardDiffActionCLM M v = billiardDiffAction M v := rfl

/-- Composition of `Dynamics.billiardDiffActionCLM` corresponds to matrix multiplication. -/
@[simp] lemma billiardDiffActionCLM_comp (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (billiardDiffActionCLM A).comp (billiardDiffActionCLM B) = billiardDiffActionCLM (A * B) := by
  apply ContinuousLinearMap.ext; intro v; simp [billiardDiffAction_mul]

/-- Scalar multiplication of `Dynamics.billiardDiffActionCLM`. -/
@[simp] lemma billiardDiffActionCLM_smul (c : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    c • billiardDiffActionCLM M = billiardDiffActionCLM (c • M) := by
  apply ContinuousLinearMap.ext; intro v; ext <;> simp [billiardDiffAction_apply] <;> ring

/-- One-step differential matrix for a cross-arc transition $\Gamma_r \to \Gamma_R$. -/
@[expose] noncomputable def lemonMatrixStepSmallToLarge (τ0 d0 d1 : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / d1) • !![τ0 - d0, τ0; τ0 - d0 - d1, τ0 - d1]

/-- One-step differential matrix for a cross-arc transition $\Gamma_R \to \Gamma_r$. -/
@[expose] noncomputable def lemonMatrixStepLargeToSmall (τ1 d1 d2 : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / d2) • !![τ1 - d1, τ1; τ1 - d1 - d2, τ1 - d2]

/-- Scaled two-step differential matrix for $\Gamma_r \to \Gamma_R \to \Gamma_r$. -/
@[expose] def lemonMatrixDF2 (τ0 τ1 d0 d1 d2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2 * τ1 * (τ0 - d0) - d1 * (τ0 - d0 + τ1), 2 * τ1 * τ0 - d1 * (τ0 + τ1);
    2 * (τ1 - d2) * (τ0 - d0) - d1 * (τ0 - d0 + τ1 - d2),
    2 * (τ1 - d2) * τ0 - d1 * (τ0 + τ1 - d2)]

/-- Scaled four-step return differential matrix $G = S_1 \cdot \mathrm{DF}_2 \cdot S_1$. -/
@[expose] def lemonMatrixDF4 (τ0 τ1 d0 d1 d2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  billiardShearMatrix 1 * lemonMatrixDF2 τ0 τ1 d0 d1 d2 * billiardShearMatrix 1

/-- Scaled $(n_1 + 4)$-step multi-bounce return differential matrix. -/
@[expose] def lemonMultiBounceMatrix (n1 : ℕ) (τ0 τ1 d0 d1 d2 : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  billiardShearMatrix 1 * !![τ1 - d1, τ1; τ1 - d1 - d2, τ1 - d2] *
    billiardShearMatrix (n1 : ℝ) * !![τ0 - d0, τ0; τ0 - d0 - d1, τ0 - d1] *
    billiardShearMatrix 1

/-- $(0, 0)$ entry of `Dynamics.lemonMatrixDF2`. -/
@[simp, grind =] lemma lemonMatrixDF2_zero_zero (τ0 τ1 d0 d1 d2 : ℝ) :
    lemonMatrixDF2 τ0 τ1 d0 d1 d2 0 0 = 2 * τ1 * (τ0 - d0) - d1 * (τ0 - d0 + τ1) := rfl

/-- $(0, 1)$ entry of `Dynamics.lemonMatrixDF2`. -/
@[simp, grind =] lemma lemonMatrixDF2_zero_one (τ0 τ1 d0 d1 d2 : ℝ) :
    lemonMatrixDF2 τ0 τ1 d0 d1 d2 0 1 = 2 * τ1 * τ0 - d1 * (τ0 + τ1) := rfl

/-- $(1, 0)$ entry of `Dynamics.lemonMatrixDF2`. -/
@[simp, grind =] lemma lemonMatrixDF2_one_zero (τ0 τ1 d0 d1 d2 : ℝ) :
    lemonMatrixDF2 τ0 τ1 d0 d1 d2 1 0 =
      2 * (τ1 - d2) * (τ0 - d0) - d1 * (τ0 - d0 + τ1 - d2) := rfl

/-- $(1, 1)$ entry of `Dynamics.lemonMatrixDF2`. -/
@[simp, grind =] lemma lemonMatrixDF2_one_one (τ0 τ1 d0 d1 d2 : ℝ) :
    lemonMatrixDF2 τ0 τ1 d0 d1 d2 1 1 = 2 * (τ1 - d2) * τ0 - d1 * (τ0 + τ1 - d2) := rfl

/-- Product of `lemonMatrixStepLargeToSmall` and `lemonMatrixStepSmallToLarge`. -/
theorem lemonMatrixStepLargeToSmall_mul_smallToLarge {τ0 τ1 d0 d1 d2 : ℝ}
    (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0) :
    lemonMatrixStepLargeToSmall τ1 d1 d2 * lemonMatrixStepSmallToLarge τ0 d0 d1 =
      (1 / (d1 * d2)) • lemonMatrixDF2 τ0 τ1 d0 d1 d2 := by
  have hd12 : d1 * d2 ≠ 0 := mul_ne_zero hd1 hd2
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [-mul_eq_mul_left_iff, lemonMatrixStepLargeToSmall, lemonMatrixStepSmallToLarge,
      Matrix.mul_apply, Fin.sum_univ_two]; field_simp [hd1, hd2, hd12]; ring)

/-- Explicit entry formulas for `Dynamics.lemonMatrixDF4`. -/
theorem lemonMatrixDF4_entries (τ0 τ1 d0 d1 d2 : ℝ) :
    lemonMatrixDF4 τ0 τ1 d0 d1 d2 0 0 =
        6 * (τ1 - 2 / 3 * d2) * (τ0 - d0) - 3 * d1 * (τ0 + τ1 - d0 - 2 / 3 * d2) ∧
      lemonMatrixDF4 τ0 τ1 d0 d1 d2 0 1 =
        18 * (τ1 - 2 / 3 * d2) * (τ0 - 2 / 3 * d0) -
          9 * d1 * (τ0 + τ1 - 2 / 3 * d0 - 2 / 3 * d2) ∧
      lemonMatrixDF4 τ0 τ1 d0 d1 d2 1 0 =
        2 * (τ1 - d2) * (τ0 - d0) - d1 * (τ0 + τ1 - d0 - d2) ∧
      lemonMatrixDF4 τ0 τ1 d0 d1 d2 1 1 =
        6 * (τ1 - d2) * (τ0 - 2 / 3 * d0) - 3 * d1 * (τ0 + τ1 - 2 / 3 * d0 - d2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp [-mul_eq_mul_left_iff, lemonMatrixDF4, Matrix.mul_apply, Fin.sum_univ_two]; ring)

/-- Specialization $n_1 = 0$ identifies `lemonMultiBounceMatrix` with `lemonMatrixDF4`. -/
theorem lemonMultiBounceMatrix_zero (τ0 τ1 d0 d1 d2 : ℝ) :
    lemonMultiBounceMatrix 0 τ0 τ1 d0 d1 d2 = lemonMatrixDF4 τ0 τ1 d0 d1 d2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [-mul_eq_mul_left_iff, lemonMultiBounceMatrix, lemonMatrixDF4, Matrix.mul_apply,
      Fin.sum_univ_two]; ring)

/-- Unscaled matrix identity relating `lemonMultiBounceMatrix` to the five-factor transition
product. -/
theorem lemonMultiBounceMatrix_eq_smul (n1 : ℕ) {τ0 τ1 d0 d1 d2 : ℝ}
    (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0) :
    billiardShearMatrix 1 * lemonMatrixStepLargeToSmall τ1 d1 d2 *
        billiardShearMatrix (n1 : ℝ) * lemonMatrixStepSmallToLarge τ0 d0 d1 *
        billiardShearMatrix 1 =
      (1 / (d1 * d2)) • lemonMultiBounceMatrix n1 τ0 τ1 d0 d1 d2 := by
  have hd12 : d1 * d2 ≠ 0 := mul_ne_zero hd1 hd2
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [-mul_eq_mul_left_iff, lemonMultiBounceMatrix, lemonMatrixStepLargeToSmall,
      lemonMatrixStepSmallToLarge, Matrix.mul_apply, Fin.sum_univ_two]; field_simp [hd1, hd2, hd12])

/-- Exact closed form $(2 n_1 + 2) x y - d_1 (x + y)$ for every entry of
`lemonMultiBounceMatrix`. -/
theorem lemonMultiBounceMatrix_entries (n1 : ℕ) (τ0 τ1 d0 d1 d2 : ℝ) :
    let x0 := d0 + d1 - τ0
    let x1 := 2 / 3 * d0 + d1 - τ0
    let y0 := 2 / 3 * d2 + d1 - τ1
    let y1 := d2 + d1 - τ1
    let f (x y : ℝ) := (2 * (n1 : ℝ) + 2) * x * y - d1 * (x + y)
    lemonMultiBounceMatrix n1 τ0 τ1 d0 d1 d2 0 0 = 3 * f x0 y0 ∧
      lemonMultiBounceMatrix n1 τ0 τ1 d0 d1 d2 0 1 = 9 * f x1 y0 ∧
      lemonMultiBounceMatrix n1 τ0 τ1 d0 d1 d2 1 0 = f x0 y1 ∧
      lemonMultiBounceMatrix n1 τ0 τ1 d0 d1 d2 1 1 = 3 * f x1 y1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp [-mul_eq_mul_left_iff, lemonMultiBounceMatrix, Matrix.mul_apply, Fin.sum_univ_two]; ring)

end ChartsAndMatrices

/-! ### Section 2: Fréchet differentials of same-arc and cross-arc transitions -/

section TransitionDifferentials

private lemma nhds_mem_Ioo {f : ℝ × ℝ → ℝ} {u : ℝ × ℝ} {a b : ℝ}
    (hf : ContinuousAt f u) (hfa : a < f u) (hfb : f u < b) :
    ∀ᶠ v in nhds u, f v ∈ Set.Ioo a b :=
  hf.preimage_mem_nhds (isOpen_Ioo.mem_nhds ⟨hfa, hfb⟩)

private lemma differentiableAt_billiardVel (u : ℝ × ℝ) :
    DifferentiableAt ℝ (fun v : ℝ × ℝ ↦ (billiardVel v.1 v.2).1) u ∧
      DifferentiableAt ℝ (fun v : ℝ × ℝ ↦ (billiardVel v.1 v.2).2) u := by
  simp only [billiardVel_apply]; exact ⟨by fun_prop, by fun_prop⟩

private lemma differentiableAt_fun_div {c d : ℝ × ℝ → ℝ} {u : ℝ × ℝ}
    (hc : DifferentiableAt ℝ c u) (hd : DifferentiableAt ℝ d u) (h : d u ≠ 0) :
    DifferentiableAt ℝ (fun x ↦ c x / d x) u :=
  (hc.fun_mul (hd.fun_inv h)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)

private lemma differentiableAt_exitTimeCircle {cy rad : ℝ} {q1 q2 v1 v2 : ℝ × ℝ → ℝ}
    {u : ℝ × ℝ} (hq1 : DifferentiableAt ℝ q1 u) (hq2 : DifferentiableAt ℝ q2 u)
    (hv1 : DifferentiableAt ℝ v1 u) (hv2 : DifferentiableAt ℝ v2 u)
    (hdisc : 0 < planarDot (q1 u, q2 u - cy) (v1 u, v2 u) ^ 2 + rad ^ 2 -
      planarNormSq (q1 u, q2 u - cy)) :
    DifferentiableAt ℝ (fun x ↦ billiardExitTimeCircle (0, cy) rad (q1 x, q2 x) (v1 x, v2 x))
      u := by
  have hq2' := hq2.hasFDerivAt.sub_const cy
  have hdot := (hq1.hasFDerivAt.fun_mul hv1.hasFDerivAt).fun_add (hq2'.fun_mul hv2.hasFDerivAt)
  have hnorm := ((hasDerivAt_pow 2 (q1 u)).comp_hasFDerivAt u hq1.hasFDerivAt).fun_add
    ((hasDerivAt_pow 2 (q2 u - cy)).comp_hasFDerivAt u hq2')
  have hrad := (((hasDerivAt_pow 2 _).comp_hasFDerivAt u hdot).add_const (rad ^ 2)).fun_sub hnorm
  have hne : (q1 u * v1 u + (q2 u - cy) * v2 u) ^ 2 + rad ^ 2 -
      (q1 u ^ 2 + (q2 u - cy) ^ 2) ≠ 0 := by
    simpa only [planarDot_apply, planarNormSq_apply] using hdisc.ne'
  exact ((hdot.neg.fun_add ((Real.hasDerivAt_sqrt hne).comp_hasFDerivAt u
    hrad)).differentiableAt).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
      simp only [Function.comp_def, Pi.neg_apply, billiardExitTimeCircle_def, planarDot_apply,
        planarNormSq_apply, sub_zero])

private lemma differentiableAt_billiardCircleAngleLarge {cy : ℝ} {q1 q2 : ℝ × ℝ → ℝ} {u : ℝ × ℝ}
    (hq1 : DifferentiableAt ℝ q1 u) (hq2 : DifferentiableAt ℝ q2 u) (hden : cy - q2 u ≠ 0) :
    DifferentiableAt ℝ (fun x ↦ billiardCircleAngleLarge cy (q1 x, q2 x)) u := by
  simpa only [billiardCircleAngleLarge_def] using
    (differentiableAt_fun_div hq1 (hq2.const_sub cy) hden).arctan

private lemma LemonParams.exists_small_of_mem (p : LemonParams) {x : LemonPhase}
    (hx : x ∈ p.smallComponentInt) : ∃ φ θ, x = .small φ θ :=
  match x, hx with
  | .small φ θ, _ => ⟨φ, θ, rfl⟩
  | .large _ _, hx => False.elim ((p.mem_smallComponentInt_large _ _).mp hx)

private lemma LemonParams.exists_large_of_mem (p : LemonParams) {x : LemonPhase}
    (hx : x ∈ p.largeComponentInt) : ∃ Φ θ, x = .large Φ θ :=
  match x, hx with
  | .large Φ θ, _ => ⟨Φ, θ, rfl⟩
  | .small _ _, hx => False.elim ((p.mem_largeComponentInt_small _ _).mp hx)

private lemma LemonParams.small_pre_large (p : LemonParams) {φ θ : ℝ}
    (hx : LemonPhase.small φ θ ∈ p.smallComponentInt)
    (hn : p.billiardMap (.small φ θ) ∈ p.largeComponentInt) :
    φ ∈ Set.Ioo p.ζ (2 * Real.pi - p.ζ) ∧ θ ∈ Set.Ioo 0 Real.pi ∧
      φ + 2 * θ ∈ Set.Ioo (2 * Real.pi - p.ζ) (2 * Real.pi + p.ζ) := by
  obtain ⟨_, _, h, h1, h2, h3⟩ := (p.mem_small_inter_billiardMap_preimage_large_iff _).mp ⟨hx, hn⟩
  injection h with a b; subst a b; exact ⟨h1, h2, h3⟩

private lemma LemonParams.large_pre_small (p : LemonParams) {Φ θ : ℝ}
    (hx : LemonPhase.large Φ θ ∈ p.largeComponentInt)
    (hn : p.billiardMap (.large Φ θ) ∈ p.smallComponentInt) :
    Φ ∈ Set.Ioo (-p.ς) p.ς ∧ θ ∈ Set.Ioo 0 Real.pi ∧
      Φ + 2 * θ ∈ Set.Ioo p.ς (2 * Real.pi - p.ς) := by
  obtain ⟨_, _, h, h1, h2, h3⟩ := (p.mem_large_inter_billiardMap_preimage_small_iff _).mp ⟨hx, hn⟩
  injection h with a b; subst a b; exact ⟨h1, h2, h3⟩

private lemma LemonParams.large_im_small (p : LemonParams) {Φ θ : ℝ} {x0 : LemonPhase}
    (hx : LemonPhase.large Φ θ ∈ p.largeComponentInt) (hx0 : x0 ∈ p.smallComponentInt)
    (hmap : p.billiardMap x0 = .large Φ θ) :
    Φ + 2 * (Real.pi - θ) ∈ Set.Ioo p.ς (2 * Real.pi - p.ς) := by
  obtain ⟨_, _, h, _, _, h3⟩ :=
    (p.mem_large_inter_billiardMap_image_small_iff _).mp ⟨hx, ⟨x0, hx0, hmap⟩⟩
  injection h with a b; subst a b; exact h3

private lemma LemonParams.small_next_cases (p : LemonParams) {φ θ : ℝ}
    (hx : LemonPhase.small φ θ ∈ p.smallComponentInt)
    (hnext : p.billiardMap (.small φ θ) ∈ p.smallComponentInt) :
    φ + 2 * θ ∈ Set.Ioo p.ζ (2 * Real.pi - p.ζ) ∨
      φ + 2 * θ - 2 * Real.pi ∈ Set.Ioo p.ζ (2 * Real.pi - p.ζ) := by
  rw [p.mem_smallComponentInt_small] at hx; have hθc : θ ∈ Set.Icc 0 Real.pi :=
    ⟨hx.2.1.le, hx.2.2.le⟩
  rcases lt_or_ge (φ + 2 * θ) (2 * Real.pi - p.ζ) with h1 | h1
  · exact Or.inl ⟨by linarith [hx.1.1, hx.2.1], h1⟩
  · rcases lt_or_ge (2 * Real.pi + p.ζ) (φ + 2 * θ) with h2 | h2
    · exact Or.inr ⟨by linarith, by linarith [hx.1.2, hx.2.2]⟩
    · exfalso; rcases eq_or_lt_of_le h1 with heq1 | hgt1
      · rw [p.billiardMap_small_of_le hθc (by linarith [p.hζ_pos, hx.1.1, hx.2.1])
          (by linarith [p.hζ_pos, heq1]) (p.exitTimeSmall_le_exitTimeLarge_of_mem_Icc hθc
            ⟨by linarith [hx.1.1, hx.2.1], heq1.ge⟩), ← heq1, p.mem_smallComponentInt_small]
          at hnext; exact lt_irrefl _ hnext.1.2
      · rcases eq_or_lt_of_le h2 with heq2 | hlt2
        · rw [p.billiardMap_small_sub_two_pi_of_le (φ := φ) (θ := θ) hθc
            (by linarith [p.hζ_pos, heq2]) (by linarith [p.hζ_lt, Real.pi_pos, heq2])
            (p.exitTimeSmall_le_exitTimeLarge_of_sub_two_pi_mem_Icc (φ := φ) (θ := θ) hθc
              ⟨by linarith [p.hζ_pos, heq2], by linarith [p.hζ_lt, Real.pi_pos, heq2]⟩),
            show φ + 2 * θ - 2 * Real.pi = p.ζ by linarith, p.mem_smallComponentInt_small]
            at hnext; exact lt_irrefl _ hnext.1.1
        · obtain ⟨_, _, hmap, _⟩ := p.billiardMap_small_eq_large hx.1 hx.2 ⟨hgt1, hlt2⟩
          rw [hmap, p.mem_smallComponentInt_large] at hnext; exact hnext

private lemma LemonParams.large_next_cases (p : LemonParams) {Φ θ : ℝ}
    (hx : LemonPhase.large Φ θ ∈ p.largeComponentInt)
    (hnext : p.billiardMap (.large Φ θ) ∈ p.largeComponentInt) :
    Φ + 2 * θ ∈ Set.Ioo (-p.ς) p.ς ∨
      Φ + 2 * θ - 2 * Real.pi ∈ Set.Ioo (-p.ς) p.ς := by
  rw [p.mem_largeComponentInt_large] at hx; have hθc : θ ∈ Set.Icc 0 Real.pi :=
    ⟨hx.2.1.le, hx.2.2.le⟩
  rcases lt_or_ge (Φ + 2 * θ) p.ς with h1 | h1
  · exact Or.inl ⟨by linarith [hx.1.1, hx.2.1], h1⟩
  · rcases lt_or_ge (2 * Real.pi - p.ς) (Φ + 2 * θ) with h2 | h2
    · exact Or.inr ⟨by linarith, by linarith [hx.1.2, hx.2.2]⟩
    · exfalso
      have hqr : planarNormSq ((p.gammaLarge Φ).1 - 0, (p.gammaLarge Φ).2 - 0) < p.r ^ 2 := by
        simpa using p.planarNormSq_gammaLarge_lt_r_sq hx.1
      have ht0 : 0 ≤ 2 * p.R * Real.sin θ :=
        mul_nonneg (mul_pos two_pos p.R_pos).le (Real.sin_nonneg_of_mem_Icc hθc)
      have hle : p.exitTimeSmall (p.gammaLarge Φ) (billiardVel Φ θ) ≤
          p.exitTimeLarge (p.gammaLarge Φ) (billiardVel Φ θ) := by
        rcases eq_or_lt_of_le h1 with heq1 | hgt1
        · rw [p.exitTimeLarge_gammaLarge Φ hθc, LemonParams.exitTimeSmall_def,
            billiardExitTimeCircle_eq_of_normSq_eq (planarNormSq_billiardVel Φ θ) hqr ht0
              (by simp only [sub_zero]; rw [p.gammaLarge_add_flight Φ θ, ← heq1]
                  exact p.planarNormSq_gammaLarge_eq_r_sq_of_ς)]
        · rcases eq_or_lt_of_le h2 with heq2 | hlt2
          · rw [p.exitTimeLarge_gammaLarge Φ hθc, LemonParams.exitTimeSmall_def,
              billiardExitTimeCircle_eq_of_normSq_eq (planarNormSq_billiardVel Φ θ) hqr ht0
                (by simp only [sub_zero]; rw [p.gammaLarge_add_flight Φ θ, heq2,
                      ← p.gammaLarge_sub_two_pi (2 * Real.pi - p.ς),
                      show (2 * Real.pi - p.ς) - 2 * Real.pi = -p.ς by ring]
                    exact p.planarNormSq_gammaLarge_eq_r_sq_of_neg_ς)]
          · exact ((p.exitTimeSmall_lt_exitTimeLarge_large_iff hx.1 hθc).mpr ⟨hgt1, hlt2⟩).le
      rw [LemonParams.billiardMap_def] at hnext; dsimp only at hnext
      rw [LemonParams.pos_large, LemonParams.vel_large, ite_eq_left_iff.mpr fun h ↦ absurd hle h]
        at hnext; exact (p.mem_largeComponentInt_small _ _).mp hnext

private lemma shear_nhds_from_eq {f : LemonPhase → LemonPhase} {S : Set LemonPhase}
    {mk : ℝ × ℝ → LemonPhase} (hmk : ∀ a b, lemonPhaseCoords (mk (a, b)) = (a, b))
    {u₀ : ℝ × ℝ} {c : ℝ}
    (hev : ∀ᶠ u in nhds u₀, f (mk u) = mk (u.1 + 2 * u.2 - c, u.2) ∧ f (mk u) ∈ S) :
    (∀ᶠ u in nhds u₀, f (mk u) ∈ S) ∧
      HasFDerivAt (fun u ↦ lemonPhaseCoords (f (mk u)))
        (billiardDiffActionCLM (billiardShearMatrix 1)) u₀ := by
  have hclm := ((billiardDiffActionCLM (billiardShearMatrix 1)).hasFDerivAt
    (x := u₀)).sub_const (c, 0)
  refine ⟨hev.mono fun _ h ↦ h.2, hclm.congr_of_eventuallyEq (hev.mono fun u hu ↦ ?_)⟩
  dsimp only; rw [hu.1, hmk]; ext <;> simp [billiardDiffAction_apply]

private lemma shear_nhds_cases {f : LemonPhase → LemonPhase} {S : Set LemonPhase}
    {mk : ℝ × ℝ → LemonPhase} (hmk : ∀ a b, lemonPhaseCoords (mk (a, b)) = (a, b))
    {α θ : ℝ} {Iα Iθ : Set ℝ} (hIα : IsOpen Iα) (hIθ : IsOpen Iθ)
    (hS : ∀ a b, mk (a, b) ∈ S ↔ a ∈ Iα ∧ b ∈ Iθ) (hθ : θ ∈ Iθ)
    (hcases : α + 2 * θ ∈ Iα ∨ α + 2 * θ - 2 * Real.pi ∈ Iα)
    (hm1 : ∀ a b, b ∈ Iθ → a + 2 * b ∈ Iα → f (mk (a, b)) = mk (a + 2 * b, b))
    (hm2 : ∀ a b, b ∈ Iθ → a + 2 * b - 2 * Real.pi ∈ Iα →
      f (mk (a, b)) = mk (a + 2 * b - 2 * Real.pi, b)) :
    (∀ᶠ u in nhds (α, θ), f (mk u) ∈ S) ∧
      HasFDerivAt (fun u ↦ lemonPhaseCoords (f (mk u)))
        (billiardDiffActionCLM (billiardShearMatrix 1)) (α, θ) := by
  have hθn : ∀ᶠ u : ℝ × ℝ in nhds (α, θ), u.2 ∈ Iθ :=
    continuousAt_snd.preimage_mem_nhds (hIθ.mem_nhds hθ)
  rcases hcases with h1 | h2
  · refine shear_nhds_from_eq (c := 0) hmk ?_
    filter_upwards [hθn, (continuous_fst.add (continuous_const.mul
      continuous_snd)).continuousAt.preimage_mem_nhds (hIα.mem_nhds h1)] with u huθ huψ
    have hm := hm1 u.1 u.2 huθ huψ
    exact ⟨by simpa only [sub_zero] using hm, by rw [hm, hS]; exact ⟨huψ, huθ⟩⟩
  · refine shear_nhds_from_eq (c := 2 * Real.pi) hmk ?_
    filter_upwards [hθn, ((continuous_fst.add (continuous_const.mul
      continuous_snd)).sub continuous_const).continuousAt.preimage_mem_nhds
      (hIα.mem_nhds h2)] with u huθ huψ
    have hm := hm2 u.1 u.2 huθ huψ
    exact ⟨hm, by rw [hm, hS]; exact ⟨huψ, huθ⟩⟩

private lemma LemonParams.hasFDerivAt_billiardMap_small_shear_nhds (p : LemonParams) {φ θ : ℝ}
    (hx : LemonPhase.small φ θ ∈ p.smallComponentInt)
    (hnext : p.billiardMap (.small φ θ) ∈ p.smallComponentInt) :
    (∀ᶠ u in nhds (φ, θ), p.billiardMap (.small u.1 u.2) ∈ p.smallComponentInt) ∧
      HasFDerivAt (fun u ↦ lemonPhaseCoords (p.billiardMap (.small u.1 u.2)))
        (billiardDiffActionCLM (billiardShearMatrix 1)) (φ, θ) :=
  shear_nhds_cases (fun _ _ ↦ rfl) isOpen_Ioo isOpen_Ioo p.mem_smallComponentInt_small
    ((p.mem_smallComponentInt_small _ _).mp hx).2 (p.small_next_cases hx hnext)
    (fun _ _ hθ hψ ↦ (p.billiardMap_small_shear ⟨hθ.1.le, hθ.2.le⟩ ⟨hψ.1.le, hψ.2.le⟩).1)
    (fun a b hθ hψ ↦
      (p.billiardMap_small_shear_wrap (φ := a) (θ := b) ⟨hθ.1.le, hθ.2.le⟩ ⟨hψ.1.le, hψ.2.le⟩).1)

private lemma LemonParams.hasFDerivAt_billiardMap_large_shear_nhds (p : LemonParams) {Φ θ : ℝ}
    (hx : LemonPhase.large Φ θ ∈ p.largeComponentInt)
    (hnext : p.billiardMap (.large Φ θ) ∈ p.largeComponentInt) :
    (∀ᶠ u in nhds (Φ, θ), p.billiardMap (.large u.1 u.2) ∈ p.largeComponentInt) ∧
      HasFDerivAt (fun u ↦ lemonPhaseCoords (p.billiardMap (.large u.1 u.2)))
        (billiardDiffActionCLM (billiardShearMatrix 1)) (Φ, θ) :=
  shear_nhds_cases (fun _ _ ↦ rfl) isOpen_Ioo isOpen_Ioo p.mem_largeComponentInt_large
    ((p.mem_largeComponentInt_large _ _).mp hx).2 (p.large_next_cases hx hnext)
    (fun _ _ hθ hψ ↦ (p.billiardMap_large_shear ⟨hθ.1.le, hθ.2.le⟩ hψ).1)
    (fun a b hθ hψ ↦
      (p.billiardMap_large_shear_wrap (Φ := a) (θ := b) ⟨hθ.1.le, hθ.2.le⟩ hψ).1)

/-- One-step small-arc shear differential: if $x = (\varphi, \theta) \in \mathrm{int}\,M_r$ maps
into $\mathrm{int}\,M_r$, the local chart map has Fréchet derivative `billiardShearMatrix 1`. -/
theorem LemonParams.hasFDerivAt_billiardMap_small_shear (p : LemonParams) {φ θ : ℝ}
    (hx : LemonPhase.small φ θ ∈ p.smallComponentInt)
    (hnext : p.billiardMap (.small φ θ) ∈ p.smallComponentInt) :
    HasFDerivAt (lemonChartMap p.billiardMap (.small φ θ))
      (billiardDiffActionCLM (billiardShearMatrix 1)) (φ, θ) :=
  (p.hasFDerivAt_billiardMap_small_shear_nhds hx hnext).2

/-- One-step large-arc shear differential: if $x = (\Phi, \theta) \in \mathrm{int}\,M_R$ maps
into $\mathrm{int}\,M_R$, the local chart map has Fréchet derivative `billiardShearMatrix 1`. -/
theorem LemonParams.hasFDerivAt_billiardMap_large_shear (p : LemonParams) {Φ θ : ℝ}
    (hx : LemonPhase.large Φ θ ∈ p.largeComponentInt)
    (hnext : p.billiardMap (.large Φ θ) ∈ p.largeComponentInt) :
    HasFDerivAt (lemonChartMap p.billiardMap (.large Φ θ))
      (billiardDiffActionCLM (billiardShearMatrix 1)) (Φ, θ) :=
  (p.hasFDerivAt_billiardMap_large_shear_nhds hx hnext).2

private lemma hasFDerivAt_iterate_shear_nhds {f : LemonPhase → LemonPhase} {S : Set LemonPhase}
    {mk : ℝ × ℝ → LemonPhase} (hmk : ∀ x ∈ S, mk (lemonPhaseCoords x) = x)
    (hid : ∀ u, lemonPhaseCoords (mk u) = u)
    (hopen : ∀ x ∈ S, ∀ᶠ u in nhds (lemonPhaseCoords x), mk u ∈ S)
    (hstep : ∀ x ∈ S, f x ∈ S →
      (∀ᶠ u in nhds (lemonPhaseCoords x), f (mk u) ∈ S) ∧
        HasFDerivAt (fun u ↦ lemonPhaseCoords (f (mk u)))
          (billiardDiffActionCLM (billiardShearMatrix 1)) (lemonPhaseCoords x)) :
    ∀ (k : ℕ) {x : LemonPhase}, (∀ i ≤ k, f^[i] x ∈ S) →
      (∀ᶠ u in nhds (lemonPhaseCoords x), f^[k] (mk u) ∈ S) ∧
        HasFDerivAt (fun u ↦ lemonPhaseCoords (f^[k] (mk u)))
          (billiardDiffActionCLM (billiardShearMatrix (k : ℝ))) (lemonPhaseCoords x)
  | 0, x, hk => by
    refine ⟨hopen x (hk 0 le_rfl), ?_⟩
    have h := hasFDerivAt_id (𝕜 := ℝ) (lemonPhaseCoords x)
    rw [show ContinuousLinearMap.id ℝ (ℝ × ℝ) =
      billiardDiffActionCLM (billiardShearMatrix ((0 : ℕ) : ℝ)) from by
      apply ContinuousLinearMap.ext; intro v; simp [billiardShearMatrix_zero,
        billiardDiffAction_apply]]
      at h; exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by simp [hid u])
  | k + 1, x, hk => by
    obtain ⟨hmem_k, hf_k⟩ :=
      hasFDerivAt_iterate_shear_nhds hmk hid hopen hstep k fun i hi ↦ hk i (Nat.le_succ_of_le hi)
    have hnext_k : f (f^[k] x) ∈ S := by
      rw [← Function.iterate_succ_apply' f]; exact hk (k + 1) le_rfl
    obtain ⟨hstep_mem, hf_step⟩ := hstep (f^[k] x) (hk k (Nat.le_succ k)) hnext_k
    have hfk_at : (fun u ↦ lemonPhaseCoords (f^[k] (mk u))) (lemonPhaseCoords x) =
        lemonPhaseCoords (f^[k] x) := by simp [hmk x (hk 0 (Nat.zero_le _))]
    have hcomp := (hfk_at ▸ hf_step).comp (lemonPhaseCoords x) hf_k
    have hpre : ∀ᶠ u in nhds (lemonPhaseCoords x), f (mk (lemonPhaseCoords (f^[k] (mk u)))) ∈ S :=
      hf_k.continuousAt.eventually (hfk_at ▸ hstep_mem)
    have heq : ∀ᶠ u in nhds (lemonPhaseCoords x),
        f^[k + 1] (mk u) = f (mk (lemonPhaseCoords (f^[k] (mk u)))) := by
      filter_upwards [hmem_k] with u hu; rw [Function.iterate_succ_apply', hmk _ hu]
    refine ⟨by filter_upwards [heq, hpre] with u h1 h2; rwa [h1], ?_⟩
    rw [show (billiardDiffActionCLM (billiardShearMatrix 1)).comp
      (billiardDiffActionCLM (billiardShearMatrix (k : ℝ))) =
      billiardDiffActionCLM (billiardShearMatrix ((k + 1 : ℕ) : ℝ)) by
      rw [billiardDiffActionCLM_comp, billiardShearMatrix_mul]; push_cast; ring_nf] at hcomp
    exact hcomp.congr_of_eventuallyEq (heq.mono fun u hu ↦ by simp only [Function.comp_def, hu])

private lemma nhds_mem_prod_Ioo {a b α₀ α₁ θ₀ θ₁ : ℝ}
    (ha : a ∈ Set.Ioo α₀ α₁) (hb : b ∈ Set.Ioo θ₀ θ₁) :
    ∀ᶠ u : ℝ × ℝ in nhds (a, b), u.1 ∈ Set.Ioo α₀ α₁ ∧ u.2 ∈ Set.Ioo θ₀ θ₁ := by
  filter_upwards [nhds_mem_Ioo (u := (a, b)) continuousAt_fst ha.1 ha.2,
    nhds_mem_Ioo (u := (a, b)) continuousAt_snd hb.1 hb.2] with u h1 h2; exact ⟨h1, h2⟩

private lemma LemonParams.hasFDerivAt_billiardMap_iterate_small_nhds (p : LemonParams) (k : ℕ)
    {φ θ : ℝ} (hk : ∀ i ≤ k, p.billiardMap^[i] (.small φ θ) ∈ p.smallComponentInt) :
    (∀ᶠ u in nhds (φ, θ), p.billiardMap^[k] (.small u.1 u.2) ∈ p.smallComponentInt) ∧
      HasFDerivAt (fun u ↦ lemonPhaseCoords (p.billiardMap^[k] (.small u.1 u.2)))
        (billiardDiffActionCLM (billiardShearMatrix (k : ℝ))) (φ, θ) :=
  hasFDerivAt_iterate_shear_nhds (f := p.billiardMap) (S := p.smallComponentInt)
    (mk := fun u ↦ .small u.1 u.2)
    (fun x hx ↦ by obtain ⟨_, _, rfl⟩ := p.exists_small_of_mem hx; rfl) (fun _ ↦ rfl)
    (fun x hx ↦ by
      obtain ⟨_, _, rfl⟩ := p.exists_small_of_mem hx; rw [p.mem_smallComponentInt_small] at hx
      exact (nhds_mem_prod_Ioo hx.1 hx.2).mono fun _ h ↦ (p.mem_smallComponentInt_small _ _).mpr h)
    (fun x hx hfx ↦ by
      obtain ⟨_, _, rfl⟩ := p.exists_small_of_mem hx
      exact p.hasFDerivAt_billiardMap_small_shear_nhds hx hfx) k hk

private lemma LemonParams.hasFDerivAt_billiardMap_iterate_large_nhds (p : LemonParams) (k : ℕ)
    {Φ θ : ℝ} (hk : ∀ i ≤ k, p.billiardMap^[i] (.large Φ θ) ∈ p.largeComponentInt) :
    (∀ᶠ u in nhds (Φ, θ), p.billiardMap^[k] (.large u.1 u.2) ∈ p.largeComponentInt) ∧
      HasFDerivAt (fun u ↦ lemonPhaseCoords (p.billiardMap^[k] (.large u.1 u.2)))
        (billiardDiffActionCLM (billiardShearMatrix (k : ℝ))) (Φ, θ) :=
  hasFDerivAt_iterate_shear_nhds (f := p.billiardMap) (S := p.largeComponentInt)
    (mk := fun u ↦ .large u.1 u.2)
    (fun x hx ↦ by obtain ⟨_, _, rfl⟩ := p.exists_large_of_mem hx; rfl) (fun _ ↦ rfl)
    (fun x hx ↦ by
      obtain ⟨_, _, rfl⟩ := p.exists_large_of_mem hx; rw [p.mem_largeComponentInt_large] at hx
      exact (nhds_mem_prod_Ioo hx.1 hx.2).mono fun _ h ↦ (p.mem_largeComponentInt_large _ _).mpr h)
    (fun x hx hfx ↦ by
      obtain ⟨_, _, rfl⟩ := p.exists_large_of_mem hx
      exact p.hasFDerivAt_billiardMap_large_shear_nhds hx hfx) k hk

/-- Multi-step small-arc shear differential: `k` consecutive steps in $\mathrm{int}\,M_r$ have
Fréchet derivative `billiardShearMatrix k`. -/
theorem LemonParams.hasFDerivAt_billiardMap_iterate_small (p : LemonParams) (k : ℕ) {φ θ : ℝ}
    (hk : ∀ i ≤ k, p.billiardMap^[i] (.small φ θ) ∈ p.smallComponentInt) :
    HasFDerivAt (lemonChartMap (p.billiardMap^[k]) (.small φ θ))
      (billiardDiffActionCLM (billiardShearMatrix (k : ℝ))) (φ, θ) :=
  (p.hasFDerivAt_billiardMap_iterate_small_nhds k hk).2

/-- Multi-step large-arc shear differential: `k` consecutive steps in $\mathrm{int}\,M_R$ have
Fréchet derivative `billiardShearMatrix k`. -/
theorem LemonParams.hasFDerivAt_billiardMap_iterate_large (p : LemonParams) (k : ℕ) {Φ θ : ℝ}
    (hk : ∀ i ≤ k, p.billiardMap^[i] (.large Φ θ) ∈ p.largeComponentInt) :
    HasFDerivAt (lemonChartMap (p.billiardMap^[k]) (.large Φ θ))
      (billiardDiffActionCLM (billiardShearMatrix (k : ℝ))) (Φ, θ) :=
  (p.hasFDerivAt_billiardMap_iterate_large_nhds k hk).2

private lemma crossArc_step_hasFDerivAt {r₀ r₁ c₀ c₁ const τ₀ d₀ d₁ : ℝ}
    {α₁ τ : ℝ × ℝ → ℝ} {u₀ : ℝ × ℝ} (hd₁ : d₁ ≠ 0) (hτ₀ : τ u₀ = τ₀)
    (hτ : DifferentiableAt ℝ τ u₀) (hα : DifferentiableAt ℝ α₁ u₀)
    (heq : ∀ᶠ u in nhds u₀, (r₁ * Real.sin (α₁ u), c₁ - r₁ * Real.cos (α₁ u)) =
        (r₀ * Real.sin u.1 + τ u * Real.cos (u.1 + u.2),
          c₀ - r₀ * Real.cos u.1 + τ u * Real.sin (u.1 + u.2)))
    (hd1_eq : r₁ * Real.sin (α₁ u₀ - (u₀.1 + u₀.2)) = d₁) (hd0_eq : r₀ * Real.sin u₀.2 = d₀) :
    HasFDerivAt (fun u ↦ (α₁ u, α₁ u - (u.1 + u.2) + const))
      (billiardDiffActionCLM ((1 / d₁) • !![τ₀ - d₀, τ₀; τ₀ - d₀ - d₁, τ₀ - d₁])) u₀ := by
  let dx1 := ContinuousLinearMap.fst ℝ ℝ ℝ; let dx2 := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hfst : HasFDerivAt (fun u : ℝ × ℝ ↦ u.1) dx1 u₀ := dx1.hasFDerivAt (x := u₀)
  have hsum : HasFDerivAt (fun u : ℝ × ℝ ↦ u.1 + u.2) (dx1 + dx2) u₀ :=
    hfst.fun_add (dx2.hasFDerivAt (x := u₀))
  have hL1 : HasFDerivAt (fun u ↦ r₁ * Real.sin (α₁ u))
      ((r₁ * Real.cos (α₁ u₀)) • fderiv ℝ α₁ u₀) u₀ := by
    simpa [Function.comp_def, smul_smul] using
      ((Real.hasDerivAt_sin (α₁ u₀)).comp_hasFDerivAt u₀ hα.hasFDerivAt).const_mul r₁
  have hL2 : HasFDerivAt (fun u ↦ c₁ - r₁ * Real.cos (α₁ u))
      ((r₁ * Real.sin (α₁ u₀)) • fderiv ℝ α₁ u₀) u₀ := by
    simpa [Function.comp_def, smul_smul] using
      (((Real.hasDerivAt_cos (α₁ u₀)).comp_hasFDerivAt u₀ hα.hasFDerivAt).const_mul r₁).const_sub c₁
  have hR1 : HasFDerivAt (fun u ↦ r₀ * Real.sin u.1 + τ u * Real.cos (u.1 + u.2))
      ((r₀ * Real.cos u₀.1) • dx1 + (τ u₀ • ((-Real.sin (u₀.1 + u₀.2)) • (dx1 + dx2)) +
        Real.cos (u₀.1 + u₀.2) • fderiv ℝ τ u₀)) u₀ := by
    simpa [Function.comp_def, smul_smul] using
      (((Real.hasDerivAt_sin u₀.1).comp_hasFDerivAt u₀ hfst).const_mul r₀).fun_add
        (hτ.hasFDerivAt.fun_mul ((Real.hasDerivAt_cos (u₀.1 + u₀.2)).comp_hasFDerivAt u₀ hsum))
  have hR2 : HasFDerivAt (fun u ↦ c₀ - r₀ * Real.cos u.1 + τ u * Real.sin (u.1 + u.2))
      ((r₀ * Real.sin u₀.1) • dx1 + (τ u₀ • (Real.cos (u₀.1 + u₀.2) • (dx1 + dx2)) +
        Real.sin (u₀.1 + u₀.2) • fderiv ℝ τ u₀)) u₀ := by
    simpa [Function.comp_def, smul_smul] using
      ((((Real.hasDerivAt_cos u₀.1).comp_hasFDerivAt u₀ hfst).const_mul r₀).const_sub c₀).fun_add
        (hτ.hasFDerivAt.fun_mul ((Real.hasDerivAt_sin (u₀.1 + u₀.2)).comp_hasFDerivAt u₀ hsum))
  have heq1 := hL1.unique (hR1.congr_of_eventuallyEq (heq.mono fun _ h ↦ congrArg Prod.fst h))
  have heq2 := hL2.unique (hR2.congr_of_eventuallyEq (heq.mono fun _ h ↦ congrArg Prod.snd h))
  have hα_grad : fderiv ℝ α₁ u₀ = ((τ₀ - d₀) / d₁) • dx1 + (τ₀ / d₁) • dx2 := by
    apply ContinuousLinearMap.ext; intro h
    have e1 := DFunLike.congr_fun heq1 h; have e2 := DFunLike.congr_fun heq2 h; rw [hτ₀] at e1 e2
    simp only [add_apply, smul_apply, dx1, dx2, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul] at e1 e2 ⊢
    have htrig1 : Real.cos (u₀.1 + u₀.2) * (r₁ * Real.sin (α₁ u₀)) -
        Real.sin (u₀.1 + u₀.2) * (r₁ * Real.cos (α₁ u₀)) = d₁ := by
      linear_combination hd1_eq - r₁ * Real.sin_sub (α₁ u₀) (u₀.1 + u₀.2)
    have htrig2 : Real.cos (u₀.1 + u₀.2) * (r₀ * Real.sin u₀.1) -
        Real.sin (u₀.1 + u₀.2) * (r₀ * Real.cos u₀.1) = -d₀ := by
      have hs := Real.sin_sub u₀.1 (u₀.1 + u₀.2)
      rw [show u₀.1 - (u₀.1 + u₀.2) = -u₀.2 by ring, Real.sin_neg] at hs
      linear_combination -hd0_eq - r₀ * hs
    have hlin : d₁ * fderiv ℝ α₁ u₀ h = (τ₀ - d₀) * h.1 + τ₀ * h.2 := by
      linear_combination -Real.sin (u₀.1 + u₀.2) * e1 + Real.cos (u₀.1 + u₀.2) * e2 -
        fderiv ℝ α₁ u₀ h * htrig1 + h.1 * htrig2 +
        τ₀ * (h.1 + h.2) * Real.sin_sq_add_cos_sq (u₀.1 + u₀.2)
    calc fderiv ℝ α₁ u₀ h = (d₁ * fderiv ℝ α₁ u₀ h) / d₁ := by field_simp [hd₁]
      _ = (τ₀ - d₀) / d₁ * h.1 + τ₀ / d₁ * h.2 := by rw [hlin]; ring
  have hα_has : HasFDerivAt α₁ (((τ₀ - d₀) / d₁) • dx1 + (τ₀ / d₁) • dx2) u₀ :=
    hα_grad ▸ hα.hasFDerivAt
  have hθ_has : HasFDerivAt (fun u ↦ α₁ u - (u.1 + u.2) + const)
      (((τ₀ - d₀ - d₁) / d₁) • dx1 + ((τ₀ - d₁) / d₁) • dx2) u₀ := by
    refine ((hα_has.fun_sub hsum).add_const const).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro h; simp [dx1, dx2, smul_eq_mul]; field_simp [hd₁]; ring
  refine (hα_has.prodMk hθ_has).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro h; ext <;> simp [dx1, dx2, billiardDiffAction_apply] <;> ring

private lemma LemonParams.hasFDerivAt_billiardMap_small_to_large_nhds (p : LemonParams)
    {φ θ : ℝ} (hφ : φ ∈ Set.Ioo p.ζ (2 * Real.pi - p.ζ)) (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (hψ : φ + 2 * θ ∈ Set.Ioo (2 * Real.pi - p.ζ) (2 * Real.pi + p.ζ)) :
    (∀ᶠ u in nhds (φ, θ), p.billiardMap (.small u.1 u.2) ∈ p.largeComponentInt) ∧
      HasFDerivAt (fun u ↦ lemonPhaseCoords (p.billiardMap (.small u.1 u.2)))
        (billiardDiffActionCLM (lemonMatrixStepSmallToLarge (p.flightTime (.small φ θ))
          (p.r * Real.sin θ) (p.R * Real.sin (lemonDirCoord (p.billiardMap (.small φ θ))))))
        (φ, θ) := by
  let τ : ℝ × ℝ → ℝ := fun u ↦ p.exitTimeLarge (p.gammaSmall u.1) (billiardVel u.1 u.2)
  let q' : ℝ × ℝ → ℝ × ℝ := fun u ↦ ((p.gammaSmall u.1).1 + τ u * (billiardVel u.1 u.2).1,
    (p.gammaSmall u.1).2 + τ u * (billiardVel u.1 u.2).2)
  let Φf : ℝ × ℝ → ℝ := fun u ↦ billiardCircleAngleLarge p.centerDist (q' u)
  have hev : ∀ᶠ u : ℝ × ℝ in nhds (φ, θ),
      p.billiardMap (.small u.1 u.2) = .large (Φf u) (Φf u - (u.1 + u.2) + 2 * Real.pi) ∧
        p.billiardMap (.small u.1 u.2) ∈ p.largeComponentInt ∧ p.gammaLarge (Φf u) = q' u := by
    filter_upwards [nhds_mem_prod_Ioo hφ hθ,
      nhds_mem_Ioo (f := fun u : ℝ × ℝ ↦ u.1 + 2 * u.2) (by fun_prop) hψ.1 hψ.2]
      with u huφθ huψ
    obtain ⟨hΦu, hθu, hmap, _, hγu, _, _⟩ := p.billiardMap_small_eq_large huφθ.1 huφθ.2 huψ
    exact ⟨hmap, by rw [hmap, p.mem_largeComponentInt_large]; exact ⟨hΦu, hθu⟩, hγu⟩
  obtain ⟨hΦ0, hθ1_0, hmap0, hft0, hγ0, _, hsqrt0⟩ := p.billiardMap_small_eq_large hφ hθ hψ
  have hd1_pos : 0 < p.R * Real.sin (lemonDirCoord (p.billiardMap (.small φ θ))) := by
    rw [hmap0, lemonDirCoord_large]
    exact mul_pos p.R_pos (Real.sin_pos_of_pos_of_lt_pi hθ1_0.1 hθ1_0.2)
  have hdisc_pos : 0 < planarDot ((p.gammaSmall φ).1, (p.gammaSmall φ).2 - p.centerDist)
      (billiardVel φ θ) ^ 2 + p.R ^ 2 -
      planarNormSq ((p.gammaSmall φ).1, (p.gammaSmall φ).2 - p.centerDist) :=
    Real.sqrt_pos.mp (hsqrt0 ▸ by simpa only [hmap0, lemonDirCoord_large] using hd1_pos)
  obtain ⟨hv1_d, hv2_d⟩ := differentiableAt_billiardVel (φ, θ)
  have hτ_d : DifferentiableAt ℝ τ (φ, θ) := by
    rw [show τ = fun u ↦ billiardExitTimeCircle (0, p.centerDist) p.R
      (p.r * Real.sin u.1, -p.r * Real.cos u.1) (billiardVel u.1 u.2) from funext fun u ↦ by
      simp only [τ, LemonParams.exitTimeLarge_def, LemonParams.gammaSmall_def, neg_mul]]
    exact differentiableAt_exitTimeCircle (cy := p.centerDist) (rad := p.R) (by fun_prop)
      (by fun_prop) hv1_d hv2_d
      (by simpa only [LemonParams.gammaSmall_def, billiardVel_apply, neg_mul] using hdisc_pos)
  have hq'0 : q' (φ, θ) = p.gammaLarge (Φf (φ, θ)) := by dsimp only [q', τ, Φf]; exact hγ0.symm
  have hden_ne : p.centerDist - (q' (φ, θ)).2 ≠ 0 := by
    rw [hq'0, LemonParams.gammaLarge_def, sub_sub_cancel]
    exact (mul_pos p.R_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [hΦ0.1, p.ς_lt_pi_div_two],
      by linarith [hΦ0.2, p.ς_lt_pi_div_two]⟩)).ne'
  have hg1 : DifferentiableAt ℝ (fun u : ℝ × ℝ ↦ (p.gammaSmall u.1).1) (φ, θ) := by
    simp only [LemonParams.gammaSmall_def]; fun_prop
  have hg2 : DifferentiableAt ℝ (fun u : ℝ × ℝ ↦ (p.gammaSmall u.1).2) (φ, θ) := by
    simp only [LemonParams.gammaSmall_def, neg_mul]; fun_prop
  have hstep := crossArc_step_hasFDerivAt (r₀ := p.r) (r₁ := p.R) (c₀ := 0) (c₁ := p.centerDist)
    (const := 2 * Real.pi) (τ₀ := p.flightTime (.small φ θ)) (d₀ := p.r * Real.sin θ)
    (d₁ := p.R * Real.sin (lemonDirCoord (p.billiardMap (.small φ θ)))) (α₁ := Φf) (τ := τ)
    (u₀ := (φ, θ)) hd1_pos.ne' (by dsimp only [τ]; exact hft0.symm) hτ_d
    (differentiableAt_billiardCircleAngleLarge (hg1.fun_add (hτ_d.fun_mul hv1_d))
      (hg2.fun_add (hτ_d.fun_mul hv2_d)) hden_ne)
    (hev.mono fun u hu ↦ by
      have h := hu.2.2; rw [LemonParams.gammaLarge_def] at h
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
      dsimp only [q'] at h1 h2; simp only [LemonParams.gammaSmall_def, billiardVel_apply,
        neg_mul] at h1 h2; exact Prod.ext h1 (by linarith))
    (by dsimp only [Φf, q', τ]; rw [← Real.sin_add_two_pi (_ - (φ +
      θ)), hmap0, lemonDirCoord_large])
    rfl
  refine ⟨hev.mono fun _ h ↦ h.2.1, hstep.congr_of_eventuallyEq (hev.mono fun u hu ↦ ?_)⟩
  dsimp only; rw [hu.1, lemonPhaseCoords_large]

private lemma billiardCircleAngleSmall_eq_pi_add (x y α r0 : ℝ) (hr0 : 0 < r0)
    (hlo : -Real.pi < α) (hhi : α ≤ Real.pi)
    (hre : y = r0 * Real.cos α) (him : -x = r0 * Real.sin α) :
    billiardCircleAngleSmall (x, y) = Real.pi + α := by
  rw [billiardCircleAngleSmall_def]
  have hz : (⟨y, -x⟩ : ℂ) = (r0 : ℂ) * Complex.exp ((α : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.ext_iff]
    exact ⟨by simpa [Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re] using hre,
      by simpa [Complex.mul_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re] using him⟩
  rw [hz, Complex.arg_real_mul _ hr0, Complex.arg_exp_mul_I,
    (toIocMod_eq_self Real.two_pi_pos).2 ⟨hlo, by linarith⟩]

private lemma billiardCircleAngleSmall_of_x_pos {x y : ℝ} (hx : 0 < x) :
    billiardCircleAngleSmall (x, y) = Real.pi / 2 + Real.arctan (y / x) := by
  have hsq : 0 < Real.sqrt (1 + (y / x) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  linarith [billiardCircleAngleSmall_eq_pi_add x y (Real.arctan (y / x) - Real.pi / 2)
    (x * Real.sqrt (1 + (y / x) ^ 2)) (mul_pos hx hsq)
    (by linarith [Real.neg_pi_div_two_lt_arctan (y / x)])
    (by linarith [Real.arctan_lt_pi_div_two (y / x), Real.pi_pos])
    (by rw [Real.cos_sub_pi_div_two, Real.sin_arctan, mul_assoc, mul_div_cancel₀ _ hsq.ne',
      mul_div_cancel₀ _ hx.ne'])
    (by rw [Real.sin_sub_pi_div_two, Real.cos_arctan, mul_neg, mul_assoc, mul_div_cancel₀ _ hsq.ne',
      mul_one])]

private lemma billiardCircleAngleSmall_of_y_pos {x y : ℝ} (hy : 0 < y) :
    billiardCircleAngleSmall (x, y) = Real.pi + Real.arctan (-x / y) := by
  have hsq : 0 < Real.sqrt (1 + (-x / y) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  exact billiardCircleAngleSmall_eq_pi_add x y (Real.arctan (-x / y))
    (y * Real.sqrt (1 + (-x / y) ^ 2)) (mul_pos hy hsq)
    (by linarith [Real.neg_pi_div_two_lt_arctan (-x / y), Real.pi_pos])
    (by linarith [Real.arctan_lt_pi_div_two (-x / y), Real.pi_pos])
    (by rw [Real.cos_arctan, mul_assoc, mul_div_cancel₀ _ hsq.ne', mul_one])
    (by rw [Real.sin_arctan, mul_assoc, mul_div_cancel₀ _ hsq.ne', mul_div_cancel₀ _ hy.ne'])

private lemma billiardCircleAngleSmall_of_x_neg {x y : ℝ} (hx : x < 0) :
    billiardCircleAngleSmall (x, y) = 3 * Real.pi / 2 + Real.arctan (y / x) := by
  have hsq : 0 < Real.sqrt (1 + (y / x) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  linarith [billiardCircleAngleSmall_eq_pi_add x y (Real.arctan (y / x) + Real.pi / 2)
    (-x * Real.sqrt (1 + (y / x) ^ 2)) (mul_pos (neg_pos.mpr hx) hsq)
    (by linarith [Real.neg_pi_div_two_lt_arctan (y / x), Real.pi_pos])
    (by linarith [Real.arctan_lt_pi_div_two (y / x), Real.pi_pos])
    (by rw [Real.cos_add_pi_div_two, Real.sin_arctan, mul_neg, mul_assoc,
      mul_div_cancel₀ _ hsq.ne']; field_simp [hx.ne])
    (by rw [Real.sin_add_pi_div_two, Real.cos_arctan, mul_assoc, mul_div_cancel₀ _ hsq.ne',
      mul_one])]

private lemma differentiableAt_billiardCircleAngleSmall {q1 q2 : ℝ × ℝ → ℝ} {u : ℝ × ℝ}
    (hq1 : DifferentiableAt ℝ q1 u) (hq2 : DifferentiableAt ℝ q2 u)
    (hopen : 0 < q1 u ∨ 0 < q2 u ∨ q1 u < 0) :
    DifferentiableAt ℝ (fun x ↦ billiardCircleAngleSmall (q1 x, q2 x)) u := by
  rcases hopen with h | h | h
  · exact ((differentiableAt_fun_div hq2 hq1 h.ne').arctan.const_add _).congr_of_eventuallyEq
      ((hq1.continuousAt.eventually (isOpen_Ioi.mem_nhds h)).mono fun _ ↦
        billiardCircleAngleSmall_of_x_pos)
  · exact ((differentiableAt_fun_div hq1.neg hq2 h.ne').arctan.const_add _).congr_of_eventuallyEq
      ((hq2.continuousAt.eventually (isOpen_Ioi.mem_nhds h)).mono fun _ ↦
        billiardCircleAngleSmall_of_y_pos)
  · exact ((differentiableAt_fun_div hq2 hq1 h.ne).arctan.const_add _).congr_of_eventuallyEq
      ((hq1.continuousAt.eventually (isOpen_Iio.mem_nhds h)).mono fun _ ↦
        billiardCircleAngleSmall_of_x_neg)

private lemma LemonParams.hasFDerivAt_billiardMap_large_to_small_nhds (p : LemonParams)
    {Φ θ : ℝ} (hΦ : Φ ∈ Set.Ioo (-p.ς) p.ς) (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (hψ : Φ + 2 * θ ∈ Set.Ioo p.ς (2 * Real.pi - p.ς)) :
    (∀ᶠ u in nhds (Φ, θ), p.billiardMap (.large u.1 u.2) ∈ p.smallComponentInt) ∧
      HasFDerivAt (fun u ↦ lemonPhaseCoords (p.billiardMap (.large u.1 u.2)))
        (billiardDiffActionCLM (lemonMatrixStepLargeToSmall (p.flightTime (.large Φ θ))
          (p.R * Real.sin θ) (p.r * Real.sin (lemonDirCoord (p.billiardMap (.large Φ θ))))))
        (Φ, θ) := by
  let τ : ℝ × ℝ → ℝ := fun u ↦ p.exitTimeSmall (p.gammaLarge u.1) (billiardVel u.1 u.2)
  let q' : ℝ × ℝ → ℝ × ℝ := fun u ↦ ((p.gammaLarge u.1).1 + τ u * (billiardVel u.1 u.2).1,
    (p.gammaLarge u.1).2 + τ u * (billiardVel u.1 u.2).2)
  let φf : ℝ × ℝ → ℝ := fun u ↦ billiardCircleAngleSmall (q' u)
  have hev : ∀ᶠ u : ℝ × ℝ in nhds (Φ, θ),
      p.billiardMap (.large u.1 u.2) = .small (φf u) (φf u - (u.1 + u.2)) ∧
        p.billiardMap (.large u.1 u.2) ∈ p.smallComponentInt ∧ p.gammaSmall (φf u) = q' u := by
    filter_upwards [nhds_mem_prod_Ioo hΦ hθ,
      nhds_mem_Ioo (f := fun u : ℝ × ℝ ↦ u.1 + 2 * u.2) (by fun_prop) hψ.1 hψ.2]
      with u huΦθ huψ
    obtain ⟨hφu, hθu, hmap, _, hγu, _, _⟩ := p.billiardMap_large_eq_small huΦθ.1 huΦθ.2 huψ
    exact ⟨hmap, by rw [hmap, p.mem_smallComponentInt_small]; exact ⟨hφu, hθu⟩, hγu⟩
  obtain ⟨hφ2_0, hθ2_0, hmap0, hft0, hγ0, _, hsqrt0⟩ := p.billiardMap_large_eq_small hΦ hθ hψ
  have hd2_pos : 0 < p.r * Real.sin (lemonDirCoord (p.billiardMap (.large Φ θ))) := by
    rw [hmap0, lemonDirCoord_small]
    exact mul_pos p.hr (Real.sin_pos_of_pos_of_lt_pi hθ2_0.1 hθ2_0.2)
  have hdisc_pos : 0 < planarDot (p.gammaLarge Φ) (billiardVel Φ θ) ^ 2 + p.r ^ 2 -
      planarNormSq (p.gammaLarge Φ) :=
    Real.sqrt_pos.mp (hsqrt0 ▸ by simpa only [hmap0, lemonDirCoord_small] using hd2_pos)
  obtain ⟨hv1_d, hv2_d⟩ := differentiableAt_billiardVel (Φ, θ)
  have hτ_d : DifferentiableAt ℝ τ (Φ, θ) := by
    rw [show τ = fun u ↦ billiardExitTimeCircle (0, 0) p.r
      (p.R * Real.sin u.1, p.centerDist - p.R * Real.cos u.1) (billiardVel u.1 u.2) from
      funext fun u ↦ by simp only [τ, LemonParams.exitTimeSmall_def, LemonParams.gammaLarge_def]]
    exact differentiableAt_exitTimeCircle (cy := 0) (rad := p.r) (by fun_prop) (by fun_prop)
      hv1_d hv2_d (by simpa only [LemonParams.gammaLarge_def, billiardVel_apply, sub_zero] using
        hdisc_pos)
  have hq'0 : q' (Φ, θ) = p.gammaSmall (φf (Φ, θ)) := by dsimp only [q', τ, φf]; exact hγ0.symm
  have hopen : 0 < (q' (Φ, θ)).1 ∨ 0 < (q' (Φ, θ)).2 ∨ (q' (Φ, θ)).1 < 0 := by
    rcases lt_trichotomy (q' (Φ, θ)).1 0 with hlt | heq | hgt
    · exact Or.inr (Or.inr hlt)
    · right; left; rw [hq'0, LemonParams.gammaSmall_def] at heq ⊢
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp (show Real.sin (φf (Φ, θ)) = 0 by nlinarith [p.hr])
      have hφ2_mem : φf (Φ, θ) ∈ Set.Ioo p.ζ (2 * Real.pi - p.ζ) := hφ2_0
      have hk_pos_pi : (0 : ℝ) < (k : ℝ) * Real.pi := by linarith [p.hζ_pos, hφ2_mem.1, hk]
      have hk_lt_2pi : (k : ℝ) * Real.pi < 2 * Real.pi := by linarith [p.hζ_pos, hφ2_mem.2, hk]
      have hk_lo : (0 : ℝ) < k := (mul_pos_iff_of_pos_right Real.pi_pos).mp hk_pos_pi
      have hk_hi : (k : ℝ) < 2 := lt_of_mul_lt_mul_right hk_lt_2pi Real.pi_pos.le
      have hkz : 0 < k ∧ k < 2 := ⟨Int.cast_pos.mp hk_lo, by exact_mod_cast hk_hi⟩
      have hk1 : (k : ℝ) = 1 := by exact_mod_cast (by omega : k = 1)
      rw [show φf (Φ, θ) = Real.pi by rw [← hk, hk1, one_mul], Real.cos_pi]; linarith [p.hr]
    · exact Or.inl hgt
  have hg1 : DifferentiableAt ℝ (fun u : ℝ × ℝ ↦ (p.gammaLarge u.1).1) (Φ, θ) := by
    simp only [LemonParams.gammaLarge_def]; fun_prop
  have hg2 : DifferentiableAt ℝ (fun u : ℝ × ℝ ↦ (p.gammaLarge u.1).2) (Φ, θ) := by
    simp only [LemonParams.gammaLarge_def]; fun_prop
  have hstep := crossArc_step_hasFDerivAt (r₀ := p.R) (r₁ := p.r) (c₀ := p.centerDist) (c₁ := 0)
    (const := 0) (τ₀ := p.flightTime (.large Φ θ)) (d₀ := p.R * Real.sin θ)
    (d₁ := p.r * Real.sin (lemonDirCoord (p.billiardMap (.large Φ θ)))) (α₁ := φf) (τ := τ)
    (u₀ := (Φ, θ)) hd2_pos.ne' (by dsimp only [τ]; exact hft0.symm) hτ_d
    (differentiableAt_billiardCircleAngleSmall (hg1.fun_add (hτ_d.fun_mul hv1_d))
      (hg2.fun_add (hτ_d.fun_mul hv2_d)) hopen)
    (hev.mono fun u hu ↦ by
      have h := hu.2.2; rw [LemonParams.gammaSmall_def] at h
      have h1 := congrArg Prod.fst h
      have h2 : -p.r * Real.cos (φf u) = (q' u).2 := by
        simpa only [neg_mul] using congrArg Prod.snd h
      dsimp only [q'] at h1 h2; simp only [LemonParams.gammaLarge_def, billiardVel_apply] at h1 h2
      exact Prod.ext h1 (by linarith))
    (by dsimp only [φf, q', τ]; rw [hmap0, lemonDirCoord_small]) rfl
  refine ⟨hev.mono fun _ h ↦ h.2.1, hstep.congr_of_eventuallyEq (hev.mono fun u hu ↦ ?_)⟩
  dsimp only; rw [hu.1, lemonPhaseCoords_small]; simp only [add_zero]

/-- Cross-arc differential for $\mathrm{int}\,M_r \to \mathrm{int}\,M_R$. -/
theorem LemonParams.hasFDerivAt_billiardMap_small_to_large (p : LemonParams) {φ θ : ℝ}
    (hφ : φ ∈ Set.Ioo p.ζ (2 * Real.pi - p.ζ)) (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (hψ : φ + 2 * θ ∈ Set.Ioo (2 * Real.pi - p.ζ) (2 * Real.pi + p.ζ)) :
    let τ0 := p.flightTime (.small φ θ)
    let Φ1 := billiardCircleAngleLarge p.centerDist
      ((p.gammaSmall φ).1 + τ0 * (billiardVel φ θ).1,
        (p.gammaSmall φ).2 + τ0 * (billiardVel φ θ).2)
    let θ1 := Φ1 - (φ + θ) + 2 * Real.pi
    let d0 := p.r * Real.sin θ
    let d1 := p.R * Real.sin θ1
    HasFDerivAt (lemonChartMap p.billiardMap (.small φ θ))
      (billiardDiffActionCLM (lemonMatrixStepSmallToLarge τ0 d0 d1)) (φ, θ) := by
  have h := (p.hasFDerivAt_billiardMap_small_to_large_nhds hφ hθ hψ).2
  obtain ⟨_, _, hmap, hft, _⟩ := p.billiardMap_small_eq_large hφ hθ hψ
  rwa [hmap, lemonDirCoord_large, ← hft] at h

/-- Cross-arc differential for $\mathrm{int}\,M_R \to \mathrm{int}\,M_r$. -/
theorem LemonParams.hasFDerivAt_billiardMap_large_to_small (p : LemonParams) {Φ θ : ℝ}
    (hΦ : Φ ∈ Set.Ioo (-p.ς) p.ς) (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (hψ : Φ + 2 * θ ∈ Set.Ioo p.ς (2 * Real.pi - p.ς)) :
    let τ1 := p.flightTime (.large Φ θ)
    let φ2 := billiardCircleAngleSmall
      ((p.gammaLarge Φ).1 + τ1 * (billiardVel Φ θ).1,
        (p.gammaLarge Φ).2 + τ1 * (billiardVel Φ θ).2)
    let θ2 := φ2 - (Φ + θ)
    let d1 := p.R * Real.sin θ
    let d2 := p.r * Real.sin θ2
    HasFDerivAt (lemonChartMap p.billiardMap (.large Φ θ))
      (billiardDiffActionCLM (lemonMatrixStepLargeToSmall τ1 d1 d2)) (Φ, θ) := by
  have h := (p.hasFDerivAt_billiardMap_large_to_small_nhds hΦ hθ hψ).2
  obtain ⟨_, _, hmap, hft, _⟩ := p.billiardMap_large_eq_small hΦ hθ hψ
  rwa [hmap, lemonDirCoord_small, ← hft] at h

private lemma hasFDerivAt_lemonChartMap_comp {f g : LemonPhase → LemonPhase}
    {x : LemonPhase} {Df Dg : (ℝ × ℝ) →L[ℝ] ℝ × ℝ}
    (hf_mem : ∀ᶠ u in nhds (lemonPhaseCoords x),
      lemonWithSameArc (f x) (lemonChartMap f x u) = f (lemonWithSameArc x u))
    (hf : HasFDerivAt (lemonChartMap f x) Df (lemonPhaseCoords x))
    (hg : HasFDerivAt (lemonChartMap g (f x)) Dg (lemonPhaseCoords (f x))) :
    HasFDerivAt (lemonChartMap (fun y ↦ g (f y)) x) (Dg.comp Df) (lemonPhaseCoords x) := by
  have hfx : lemonChartMap f x (lemonPhaseCoords x) = lemonPhaseCoords (f x) := by
    simp [lemonChartMap]
  refine ((hfx ▸ hg).comp (lemonPhaseCoords x) hf).congr_of_eventuallyEq ?_
  filter_upwards [hf_mem] with u hu
  change lemonPhaseCoords (g (f (lemonWithSameArc x u))) =
    lemonPhaseCoords (g (lemonWithSameArc (f x) (lemonChartMap f x u)))
  rw [hu]

private lemma eventually_withSameArc_mem {f : LemonPhase → LemonPhase} {S : Set LemonPhase}
    {x y : LemonPhase} (hS : ∀ a ∈ S, ∀ b ∈ S, lemonWithSameArc a (lemonPhaseCoords b) = b)
    (hy : y ∈ S) (hf : ∀ᶠ u in nhds (lemonPhaseCoords x), f (lemonWithSameArc x u) ∈ S) :
    ∀ᶠ u in nhds (lemonPhaseCoords x),
      lemonWithSameArc y (lemonChartMap f x u) = f (lemonWithSameArc x u) :=
  hf.mono fun _ hu ↦ hS y hy _ hu

private lemma LemonParams.withSameArc_small_eq (p : LemonParams) {a b : LemonPhase}
    (ha : a ∈ p.smallComponentInt) (hb : b ∈ p.smallComponentInt) :
    lemonWithSameArc a (lemonPhaseCoords b) = b := by
  obtain ⟨_, _, rfl⟩ := p.exists_small_of_mem ha; obtain ⟨_, _, rfl⟩ :=
    p.exists_small_of_mem hb; rfl

private lemma LemonParams.withSameArc_large_eq (p : LemonParams) {a b : LemonPhase}
    (ha : a ∈ p.largeComponentInt) (hb : b ∈ p.largeComponentInt) :
    lemonWithSameArc a (lemonPhaseCoords b) = b := by
  obtain ⟨_, _, rfl⟩ := p.exists_large_of_mem ha; obtain ⟨_, _, rfl⟩ :=
    p.exists_large_of_mem hb; rfl

private lemma LemonParams.dirCoord_iterate_large (p : LemonParams) (n : ℕ) {x : LemonPhase}
    (hx : ∀ k ≤ n, p.billiardMap^[k] x ∈ p.largeComponentInt) :
    ∀ k ≤ n, lemonDirCoord (p.billiardMap^[k] x) = lemonDirCoord x := by
  intro k; induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk; have hkm := hx k (Nat.le_of_succ_le hk)
    obtain ⟨Φk, θk, hkeq⟩ := p.exists_large_of_mem hkm
    have hθk : θk ∈ Set.Icc 0 Real.pi := by
      have hm := hkeq ▸ hkm; rw [p.mem_largeComponentInt_large] at hm; exact ⟨hm.2.1.le, hm.2.2.le⟩
    obtain ⟨Φ', hstep⟩ : ∃ Φ', p.billiardMap (.large Φk θk) = .large Φ' θk := by
      rcases p.large_next_cases (hkeq ▸ hkm)
        (by rw [← hkeq, ← Function.iterate_succ_apply' p.billiardMap]; exact hx (k + 1) hk) with
        h1 | h2
      · exact ⟨_, (p.billiardMap_large_shear hθk h1).1⟩
      · exact ⟨_, (p.billiardMap_large_shear_wrap hθk h2).1⟩
    rw [Function.iterate_succ_apply', hkeq, hstep, lemonDirCoord_large]
    simpa [hkeq] using ih (Nat.le_of_succ_le hk)

/-- Two-step cross-arc differential $D_{x_0} \mathcal{F}^2$ ($n_1 = 0$). -/
theorem LemonParams.hasFDerivAt_billiardMap_twoStep (p : LemonParams) {φ0 θ0 : ℝ}
    (hx0 : LemonPhase.small φ0 θ0 ∈ p.smallComponentInt)
    (hx1 : p.billiardMap (.small φ0 θ0) ∈ p.largeComponentInt)
    (hx2 : p.billiardMap (p.billiardMap (.small φ0 θ0)) ∈ p.smallComponentInt) :
    let x0 := LemonPhase.small φ0 θ0; let x1 := p.billiardMap x0; let x2 := p.billiardMap x1
    let τ0 := p.flightTime x0; let τ1 := p.flightTime x1
    let d0 := p.r * Real.sin (lemonDirCoord x0); let d1 := p.R * Real.sin (lemonDirCoord x1)
    let d2 := p.r * Real.sin (lemonDirCoord x2)
    HasFDerivAt (lemonChartMap (p.billiardMap^[2]) x0)
      (billiardDiffActionCLM ((1 / (d1 * d2)) • lemonMatrixDF2 τ0 τ1 d0 d1 d2)) (φ0, θ0) := by
  intro x0 x1 x2 τ0 τ1 d0 d1 d2
  obtain ⟨hφ0, hθ0, hψ0⟩ := p.small_pre_large hx0 hx1
  obtain ⟨Φ1, θ1, hx1_is⟩ := p.exists_large_of_mem hx1
  obtain ⟨hΦ1, hθ1', hψ1⟩ := p.large_pre_small (hx1_is ▸ hx1) (hx1_is ▸ hx2)
  obtain ⟨_, hθ2, hmap2, _, _⟩ := p.billiardMap_large_eq_small hΦ1 hθ1' hψ1
  have hf0 := p.hasFDerivAt_billiardMap_small_to_large_nhds hφ0 hθ0 hψ0
  have hf1 := p.hasFDerivAt_billiardMap_large_to_small_nhds hΦ1 hθ1' hψ1
  have hcomp := hasFDerivAt_lemonChartMap_comp
    (eventually_withSameArc_mem (fun _ ha _ hb ↦ p.withSameArc_large_eq ha hb) hx1
      (by simpa only [lemonPhaseCoords_small, lemonWithSameArc_small] using hf0.1)) hf0.2
    (by change HasFDerivAt (lemonChartMap p.billiardMap x1) _ (lemonPhaseCoords x1)
        dsimp only [x1, x0]; rw [hx1_is, lemonPhaseCoords_large]; exact hf1.2)
  have hd1_pos : 0 < d1 := by
    dsimp only [d1, x1, x0]; rw [hx1_is, lemonDirCoord_large]
    exact mul_pos p.R_pos (Real.sin_pos_of_pos_of_lt_pi hθ1'.1 hθ1'.2)
  have hd2_pos : 0 < d2 := by
    dsimp only [d2]; rw [show x2 = p.billiardMap (.large Φ1 θ1) from by rw [← hx1_is], hmap2,
      lemonDirCoord_small]; exact mul_pos p.hr (Real.sin_pos_of_pos_of_lt_pi hθ2.1 hθ2.2)
  rw [← hx1_is, show p.r * Real.sin θ0 = d0 from rfl,
    show p.R * Real.sin θ1 = d1 by dsimp only [d1, x1, x0]; rw [hx1_is, lemonDirCoord_large],
    billiardDiffActionCLM_comp,
    lemonMatrixStepLargeToSmall_mul_smallToLarge hd1_pos.ne' hd2_pos.ne'] at hcomp
  exact hcomp

/-- $(n_1 + 4)$-step multi-bounce return differential $D_{x_{-1}} \mathcal{F}^{n_1 + 4}$
($n_1 \ge 0$). -/
theorem LemonParams.hasFDerivAt_billiardMap_multiBounce (p : LemonParams) (n1 : ℕ) {φm1 θm1 : ℝ}
    (hxm1 : LemonPhase.small φm1 θm1 ∈ p.smallComponentInt)
    (hx0 : p.billiardMap (.small φm1 θm1) ∈ p.smallComponentInt)
    (hx1 : p.billiardMap (p.billiardMap (.small φm1 θm1)) ∈ p.largeComponentInt)
    (hstay : ∀ k ≤ n1,
      p.billiardMap^[k] (p.billiardMap (p.billiardMap (.small φm1 θm1))) ∈ p.largeComponentInt)
    (hx2 : p.billiardMap (p.billiardMap^[n1]
      (p.billiardMap (p.billiardMap (.small φm1 θm1)))) ∈ p.smallComponentInt)
    (hx3 : p.billiardMap (p.billiardMap (p.billiardMap^[n1]
      (p.billiardMap (p.billiardMap (.small φm1 θm1))))) ∈ p.smallComponentInt) :
    let xm1 := LemonPhase.small φm1 θm1; let x0 := p.billiardMap xm1; let x1 := p.billiardMap x0
    let x2 := p.billiardMap (p.billiardMap^[n1] x1)
    let τ0 := p.flightTime x0; let τ1 := p.flightTime (p.billiardMap^[n1] x1)
    let d0 := p.r * Real.sin (lemonDirCoord x0); let d1 := p.R * Real.sin (lemonDirCoord x1)
    let d2 := p.r * Real.sin (lemonDirCoord x2)
    HasFDerivAt (lemonChartMap (p.billiardMap^[n1 + 4]) xm1)
      (billiardDiffActionCLM ((1 / (d1 * d2)) • lemonMultiBounceMatrix n1 τ0 τ1 d0 d1 d2))
      (φm1, θm1) := by
  intro xm1 x0 x1 x2 τ0 τ1 d0 d1 d2
  obtain ⟨hf_m1_mem, hf_m1⟩ := p.hasFDerivAt_billiardMap_small_shear_nhds hxm1 hx0
  obtain ⟨φ0, θ0, hx0_eq⟩ := p.exists_small_of_mem hx0
  obtain ⟨hφ0, hθ0, hψ0⟩ := p.small_pre_large (hx0_eq ▸ hx0) (hx0_eq ▸ hx1)
  obtain ⟨Φ1, θ1, hx1_eq⟩ := p.exists_large_of_mem hx1
  obtain ⟨hf_stay_mem, hf_stay⟩ := p.hasFDerivAt_billiardMap_iterate_large_nhds n1 (hx1_eq ▸ hstay)
  obtain ⟨Φy, θy, hxy_eq⟩ := p.exists_large_of_mem (hstay n1 le_rfl)
  have hθy_eq : θy = lemonDirCoord x1 := by
    have hdir := p.dirCoord_iterate_large n1 hstay n1 le_rfl; rwa [hxy_eq,
      lemonDirCoord_large] at hdir
  obtain ⟨hΦy, hθy, hψy⟩ := p.large_pre_small (hxy_eq ▸ hstay n1 le_rfl) (hxy_eq ▸ hx2)
  obtain ⟨φ2, θ2, hx2_eq⟩ := p.exists_small_of_mem hx2
  have hf_01 := p.hasFDerivAt_billiardMap_small_to_large_nhds hφ0 hθ0 hψ0
  have hf_l2s := p.hasFDerivAt_billiardMap_large_to_small_nhds hΦy hθy hψy
  have c_x2x3 := hasFDerivAt_lemonChartMap_comp
    (eventually_withSameArc_mem (fun _ ha _ hb ↦ p.withSameArc_small_eq ha hb) hx2
      (by rw [hxy_eq, lemonPhaseCoords_large]; simpa [lemonWithSameArc] using hf_l2s.1))
    (by rw [hxy_eq, lemonPhaseCoords_large]; exact hf_l2s.2)
    (by change HasFDerivAt (lemonChartMap p.billiardMap x2) _ (lemonPhaseCoords x2)
        dsimp only [x2, x1, x0, xm1]; rw [hx2_eq, lemonPhaseCoords_small]
        exact p.hasFDerivAt_billiardMap_small_shear (hx2_eq ▸ hx2) (hx2_eq ▸ hx3))
  have c_x1x3 := hasFDerivAt_lemonChartMap_comp
    (eventually_withSameArc_mem (fun _ ha _ hb ↦ p.withSameArc_large_eq ha hb) (hstay n1 le_rfl)
      (by rw [hx1_eq, lemonPhaseCoords_large]; simpa [lemonWithSameArc] using hf_stay_mem))
    (by rw [hx1_eq, lemonPhaseCoords_large]; exact hf_stay) c_x2x3
  have c_x0x3 := hasFDerivAt_lemonChartMap_comp
    (eventually_withSameArc_mem (fun _ ha _ hb ↦ p.withSameArc_small_eq ha hb) hx0
      (by simpa only [xm1, lemonPhaseCoords_small, lemonWithSameArc_small] using hf_m1_mem))
    hf_m1 (by change HasFDerivAt (lemonChartMap _ x0) _ (lemonPhaseCoords x0)
              dsimp only [x0, xm1]; rw [hx0_eq, lemonPhaseCoords_small]
              exact hasFDerivAt_lemonChartMap_comp
                (eventually_withSameArc_mem (fun _ ha _ hb ↦ p.withSameArc_large_eq ha hb)
                  (hx0_eq ▸ hx1) (by simpa only [lemonPhaseCoords_small, lemonWithSameArc_small]
                    using hf_01.1)) hf_01.2 (by rw [← hx0_eq]; exact c_x1x3))
  have hd1_pos : 0 < d1 := by
    obtain ⟨_, hθ1, hmap1, _⟩ := p.billiardMap_small_eq_large hφ0 hθ0 hψ0
    dsimp only [d1]; rw [show x1 = p.billiardMap (.small φ0 θ0) from by rw [← hx0_eq], hmap1,
      lemonDirCoord_large]; exact mul_pos p.R_pos (Real.sin_pos_of_pos_of_lt_pi hθ1.1 hθ1.2)
  have hd2_pos : 0 < d2 := by
    obtain ⟨_, hθ2, hmap2, _⟩ := p.billiardMap_large_eq_small hΦy hθy hψy
    dsimp only [d2]; rw [show x2 = p.billiardMap (.large Φy θy) from by rw [← hxy_eq], hmap2,
      lemonDirCoord_small]; exact mul_pos p.hr (Real.sin_pos_of_pos_of_lt_pi hθ2.1 hθ2.2)
  rw [show lemonChartMap (p.billiardMap^[n1 + 4]) xm1 = lemonChartMap (fun y ↦ p.billiardMap
      (p.billiardMap (p.billiardMap^[n1] (p.billiardMap (p.billiardMap y))))) xm1 from by
    funext u; simp only [lemonChartMap_def]
    rw [show n1 + 4 = 2 + (n1 + 2) by ring, Function.iterate_add_apply, Function.iterate_add_apply]
    rfl]
  rw [← hx0_eq, ← hxy_eq,
    show p.r * Real.sin θ0 = d0 by dsimp only [d0, x0, xm1]; rw [hx0_eq, lemonDirCoord_small],
    show p.R * Real.sin θy = d1 by dsimp only [d1]; rw [hθy_eq],
    billiardDiffActionCLM_comp, billiardDiffActionCLM_comp, billiardDiffActionCLM_comp,
    billiardDiffActionCLM_comp,
    lemonMultiBounceMatrix_eq_smul n1 (τ0 := τ0) (τ1 := τ1) (d0 := d0) hd1_pos.ne' hd2_pos.ne']
    at c_x0x3; exact c_x0x3

/-- Four-step small-arc return differential $D_{x_{-1}} \mathcal{F}^4$ ($n_1 = 0$). -/
theorem LemonParams.hasFDerivAt_billiardMap_fourStep (p : LemonParams) {φm1 θm1 : ℝ}
    (hxm1 : LemonPhase.small φm1 θm1 ∈ p.smallComponentInt)
    (hx0 : p.billiardMap (.small φm1 θm1) ∈ p.smallComponentInt)
    (hx1 : p.billiardMap (p.billiardMap (.small φm1 θm1)) ∈ p.largeComponentInt)
    (hx2 : p.billiardMap (p.billiardMap (p.billiardMap (.small φm1 θm1))) ∈ p.smallComponentInt)
    (hx3 : p.billiardMap (p.billiardMap (p.billiardMap (p.billiardMap (.small φm1 θm1)))) ∈
      p.smallComponentInt) :
    let xm1 := LemonPhase.small φm1 θm1; let x0 := p.billiardMap xm1; let x1 := p.billiardMap x0
    let x2 := p.billiardMap x1; let τ0 := p.flightTime x0; let τ1 := p.flightTime x1
    let d0 := p.r * Real.sin (lemonDirCoord x0); let d1 := p.R * Real.sin (lemonDirCoord x1)
    let d2 := p.r * Real.sin (lemonDirCoord x2)
    HasFDerivAt (lemonChartMap (p.billiardMap^[4]) xm1)
      (billiardDiffActionCLM ((1 / (d1 * d2)) • lemonMatrixDF4 τ0 τ1 d0 d1 d2)) (φm1, θm1) := by
  have hC := p.hasFDerivAt_billiardMap_multiBounce 0 hxm1 hx0 hx1 (fun k hk ↦ by
    rw [Nat.le_zero.mp hk]; simpa using hx1) (by simpa using hx2) (by simpa using hx3)
  simpa [lemonMultiBounceMatrix_zero] using hC

end TransitionDifferentials

/-! ### Section 3: Entrywise negativity of the two-step differential matrix -/

section MatrixSignsAndBounds

private lemma two_mul_sub_d1_mul_sum_neg {A B d1 : ℝ}
    (hsum_pos : 0 < A + B) (hsum_lt : A + B < 2 * d1) : 2 * A * B - d1 * (A + B) < 0 := by
  have h1 : 2 * (2 * A * B - d1 * (A + B)) = (A + B) * (A + B - 2 * d1) - (A - B) ^ 2 := by ring
  nlinarith [sq_nonneg (A - B)]

/-- Entrywise negativity of the two-step cross-arc differential matrix `lemonMatrixDF2`. -/
theorem isNegMatrix2_lemonMatrixDF2 {τ0 τ1 d0 d1 d2 r : ℝ}
    (hd0 : 0 < d0) (hd0_r : d0 ≤ r) (_hd2 : 0 < d2) (hd2_r : d2 ≤ r) (hd1 : 2 * r ≤ d1)
    (_hτ0_pos : 0 < τ0) (hτ0_lt : τ0 < 2 * d0) (_hτ1_pos : 0 < τ1) (hτ1_lt : τ1 < 2 * d2)
    (hsum0 : 2 * d0 < τ0 + τ1) (hsum2 : 2 * d2 < τ0 + τ1) :
    isNegMatrix2 (lemonMatrixDF2 τ0 τ1 d0 d1 d2) := by
  rw [isNegMatrix2_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := two_mul_sub_d1_mul_sum_neg (A := τ0 - d0) (B := τ1) (d1 := d1)
      (by linarith) (by linarith); rw [lemonMatrixDF2_zero_zero]; linarith
  · have := two_mul_sub_d1_mul_sum_neg (A := τ0) (B := τ1) (d1 := d1)
      (by linarith) (by linarith); rw [lemonMatrixDF2_zero_one]; linarith
  · have := two_mul_sub_d1_mul_sum_neg (A := τ0 - d0) (B := τ1 - d2) (d1 := d1)
      (by linarith) (by linarith); rw [lemonMatrixDF2_one_zero]; linarith
  · have := two_mul_sub_d1_mul_sum_neg (A := τ0) (B := τ1 - d2) (d1 := d1)
      (by linarith) (by linarith); rw [lemonMatrixDF2_one_one]; linarith

/-- For a two-step cross-arc transition ($n_1 = 0$), $2 r \le d_1$ implies entrywise negativity of
`lemonMatrixDF2`. -/
theorem LemonParams.isNegMatrix2_lemonMatrixDF2_of_twoStep (p : LemonParams) {φ0 θ0 : ℝ}
    (hx0 : LemonPhase.small φ0 θ0 ∈ p.smallComponentInt)
    (hx1 : p.billiardMap (.small φ0 θ0) ∈ p.largeComponentInt)
    (hx2 : p.billiardMap (p.billiardMap (.small φ0 θ0)) ∈ p.smallComponentInt)
    (hd1_ge : 2 * p.r ≤ p.R * Real.sin (lemonDirCoord (p.billiardMap (.small φ0 θ0)))) :
    let x0 := LemonPhase.small φ0 θ0; let x1 := p.billiardMap x0; let x2 := p.billiardMap x1
    let τ0 := p.flightTime x0; let τ1 := p.flightTime x1
    let d0 := p.r * Real.sin (lemonDirCoord x0); let d1 := p.R * Real.sin (lemonDirCoord x1)
    let d2 := p.r * Real.sin (lemonDirCoord x2)
    isNegMatrix2 (lemonMatrixDF2 τ0 τ1 d0 d1 d2) := by
  intro x0 x1 x2 τ0 τ1 d0 d1 d2
  obtain ⟨hφ0, hθ0, hψ0⟩ := p.small_pre_large hx0 hx1
  obtain ⟨_, _, hmap1, hft0, _⟩ := p.billiardMap_small_eq_large hφ0 hθ0 hψ0
  obtain ⟨Φ1, θ1, hx1_is⟩ := p.exists_large_of_mem hx1
  obtain ⟨hΦ1, hθ1, hψ1⟩ := p.large_pre_small (hx1_is ▸ hx1) (hx1_is ▸ hx2)
  have h12 : LemonPhase.large _ _ = .large Φ1 θ1 := hmap1.symm.trans hx1_is
  injection h12 with hΦeq hθeq
  obtain ⟨_, hθ2, hmap2, hft1, _⟩ := p.billiardMap_large_eq_small hΦ1 hθ1 hψ1
  have hb0 := p.flightTime_small_to_large_bounds hφ0 hθ0 hψ0
  have hb1 := p.flightTime_large_to_small_bounds hΦ1 hθ1 hψ1
  have hb2 := p.flightTime_two_step_n1_zero hφ0 hθ0 hψ0 (by
    convert hψ1 using 2
    · simp only [hft0, hΦeq]
    · rw [hft0, hθeq])
  have hτ1_eq : p.flightTime (.large Φ1 θ1) = τ1 := by rw [← hx1_is]
  have hd2_eq1 : p.r * Real.sin (billiardCircleAngleSmall ((p.gammaLarge Φ1).1 +
      p.flightTime (.large Φ1 θ1) * (billiardVel Φ1 θ1).1, (p.gammaLarge Φ1).2 +
      p.flightTime (.large Φ1 θ1) * (billiardVel Φ1 θ1).2) - (Φ1 + θ1)) = d2 := by
    dsimp only [d2]; rw [show x2 = p.billiardMap (.large Φ1 θ1) from by rw [← hx1_is], hmap2,
      hft1, lemonDirCoord_small]
  have hd2_pos : 0 < d2 := by
    dsimp only [d2]; rw [show x2 = p.billiardMap (.large Φ1 θ1) from by rw [← hx1_is], hmap2,
      lemonDirCoord_small]; exact mul_pos p.hr (Real.sin_pos_of_pos_of_lt_pi hθ2.1 hθ2.2)
  exact isNegMatrix2_lemonMatrixDF2 (mul_pos p.hr (Real.sin_pos_of_pos_of_lt_pi hθ0.1 hθ0.2))
    (mul_le_of_le_one_right p.hr.le (Real.sin_le_one _)) hd2_pos
    (mul_le_of_le_one_right p.hr.le (Real.sin_le_one _)) hd1_ge hb0.1 hb0.2.1
    (by rw [← hτ1_eq]; exact hb1.1) (by rw [← hτ1_eq, ← hd2_eq1]; exact hb1.2.2.1)
    (by rw [← hτ1_eq, ← hΦeq, ← hθeq, ← hft0]; exact hb2.2.2.1)
    (by rw [← hd2_eq1, ← hτ1_eq, ← hΦeq, ← hθeq, ← hft0]; exact hb2.2.2.2.1)

end MatrixSignsAndBounds

end Dynamics
