/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.OptimalTransport.LinearDerivative.Basic
public import PaperLib.Probability.Control.MeanFieldControl.LionsCalculus

import Mathlib.Analysis.Convex.Deriv
import PaperLib.MeasureTheory.OptimalTransport.LinearDerivative.LionsForward

/-!
# Displacement Convexity, Displacement Monotonicity, and Lasry–Lions Monotonicity

This module develops displacement convexity `PaperLib.MeasureTheory.IsDisplacementConvex`,
displacement monotonicity `PaperLib.MeasureTheory.IsDisplacementMonotone`, and Lasry–Lions
monotonicity `PaperLib.MeasureTheory.IsLasryLionsMonotoneOnP2` on `TauCeti.WassersteinSpace 2 E`
($\mathcal{P}_2(E)$), proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.MeasureTheory.IsDisplacementConvex`: convexity of the $L^2$ lift
  `PaperLib.ProbabilityTheory.wassersteinLift P F` on `MeasureTheory.Lp E 2 P`.
- `PaperLib.MeasureTheory.IsDisplacementMonotone`: $L^2$ displacement monotonicity of a
  Wasserstein vector field `df : TauCeti.WassersteinSpace 2 E → E → E`.
- `PaperLib.MeasureTheory.IsLasryLionsMonotoneOnP2`: Lasry–Lions monotonicity of a scalar
  coupling `f : TauCeti.WassersteinSpace 2 E → E → ℝ` on $\mathcal{P}_2(E)$.
- `PaperLib.MeasureTheory.wassersteinHalfMeanSq`, `PaperLib.MeasureTheory.wassersteinHalfVar`:
  squared-mean and half-variance functionals on $\mathcal{P}_2(\mathbb{R})$.

## Main results

- `PaperLib.MeasureTheory.isDisplacementConvex_iff_isDisplacementMonotone`: equivalence between
  displacement convexity of $F$ and displacement monotonicity of its Lions gradient.
- `PaperLib.MeasureTheory.IsLasryLionsMonotoneOnP2.convex_mixture` and
  `PaperLib.MeasureTheory.isLasryLionsMonotoneOnP2_iff_convex_mixture`: equivalence between
  Lasry–Lions monotonicity of a linear derivative $f$ and convexity of $F$ along convex mixtures
  $(1 - t)\mu + t\nu$.
- `PaperLib.MeasureTheory.isLasryLionsMonotoneOnP2_wassersteinHalfMeanSq`,
  `PaperLib.MeasureTheory.isDisplacementConvex_wassersteinHalfMeanSq`,
  `PaperLib.MeasureTheory.isDisplacementConvex_wassersteinHalfVar`,
  `PaperLib.MeasureTheory.not_isLasryLionsMonotoneOnP2_wassersteinHalfVar`, and
  `PaperLib.MeasureTheory.not_isDisplacementConvex_neg_wassersteinHalfMeanSq`:
  positive, separating, and negative examples on $\mathcal{P}_2(\mathbb{R})$ showing that
  displacement convexity does not imply Lasry–Lions monotonicity of a linear derivative.

## References

- R. A. Carmona and F. Delarue, *Probabilistic Theory of Mean Field Games with Applications I*,
  Springer, Cham, 2018, `doi:10.1007/978-3-319-58920-6`.
- R. A. Carmona and F. Delarue, *Probabilistic Theory of Mean Field Games with Applications II*,
  Springer, Cham, 2018, `doi:10.1007/978-3-319-56436-4`.
- J.-M. Lasry and P.-L. Lions, *Mean field games*, Jpn. J. Math. **2** (2007), no. 1, 229–260,
  `doi:10.1007/s11537-007-0657-8`.
- R. J. McCann, *A convexity principle for interacting gases*, Adv. Math. **128** (1997), no. 1,
  153–179, `doi:10.1006/aima.1997.1634`.
- L. Ambrosio, N. Gigli, and G. Savaré, *Gradient Flows in Metric Spaces and in the Space of
  Probability Measures*, Birkhäuser, Basel, 2005, `doi:10.1007/978-3-7643-8722-8`.

## Tags

displacement convexity, displacement monotonicity, Lasry-Lions monotonicity, Wasserstein space,
Lions derivative, linear functional derivative
-/

public section

noncomputable section

open _root_.MeasureTheory PaperLib.ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace PaperLib.MeasureTheory

section MonotonicityAndConvexity

section Displacement

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Displacement convexity** on $\mathcal{P}_2(E)$ relative to a probability space $(\Omega, P)$:
the Lions $L^2$ lift $\theta \mapsto F(\mathrm{Law}(\theta))$ is convex on `Lp E 2 P`. -/
@[expose] def IsDisplacementConvex (P : Measure Ω) [IsProbabilityMeasure P]
    (F : TauCeti.WassersteinSpace 2 E → ℝ) : Prop :=
  ConvexOn ℝ Set.univ (wassersteinLift P F)

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsDisplacementConvex`. -/
theorem isDisplacementConvex_def (P : Measure Ω) [IsProbabilityMeasure P]
    (F : TauCeti.WassersteinSpace 2 E → ℝ) :
    IsDisplacementConvex P F = ConvexOn ℝ Set.univ (wassersteinLift P F) := rfl

/-- Characterization of `PaperLib.MeasureTheory.IsDisplacementConvex` as convexity of the $L^2$
lift `wassersteinLift P F`. -/
theorem isDisplacementConvex_iff (P : Measure Ω) [IsProbabilityMeasure P]
    (F : TauCeti.WassersteinSpace 2 E → ℝ) :
    IsDisplacementConvex P F ↔ ConvexOn ℝ Set.univ (wassersteinLift P F) :=
  Iff.rfl

/-- Unwrap `IsDisplacementConvex P F` as `ConvexOn ℝ Set.univ (wassersteinLift P F)`. -/
theorem IsDisplacementConvex.convexOn {P : Measure Ω} [IsProbabilityMeasure P]
    {F : TauCeti.WassersteinSpace 2 E → ℝ} (hF : IsDisplacementConvex P F) :
    ConvexOn ℝ Set.univ (wassersteinLift P F) :=
  hF

/-- Convex-combination inequality along `Lp E 2 P` for a displacement convex functional. -/
theorem IsDisplacementConvex.lift_le {P : Measure Ω} [IsProbabilityMeasure P]
    {F : TauCeti.WassersteinSpace 2 E → ℝ} (hF : IsDisplacementConvex P F)
    {X Y : Lp E 2 P} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    wassersteinLift P F (a • X + b • Y) ≤
      a * wassersteinLift P F X + b * wassersteinLift P F Y :=
  hF.2 trivial trivial ha hb hab

/-- Constant functionals on $\mathcal{P}_2(E)$ are displacement convex. -/
@[simp]
theorem isDisplacementConvex_const (P : Measure Ω) [IsProbabilityMeasure P] (c : ℝ) :
    IsDisplacementConvex P (fun _ : TauCeti.WassersteinSpace 2 E ↦ c) :=
  (convexOn_const c convex_univ : ConvexOn ℝ Set.univ (fun _ : Lp E 2 P ↦ c))

/-- The sum of two displacement convex functionals is displacement convex. -/
theorem IsDisplacementConvex.add {P : Measure Ω} [IsProbabilityMeasure P]
    {F G : TauCeti.WassersteinSpace 2 E → ℝ} (hF : IsDisplacementConvex P F)
    (hG : IsDisplacementConvex P G) :
    IsDisplacementConvex P (fun μ ↦ F μ + G μ) :=
  hF.convexOn.add hG.convexOn

/-- A nonnegative scalar multiple of a displacement convex functional is displacement convex. -/
theorem IsDisplacementConvex.const_mul {P : Measure Ω} [IsProbabilityMeasure P]
    {F : TauCeti.WassersteinSpace 2 E → ℝ} (hF : IsDisplacementConvex P F)
    {c : ℝ} (hc : 0 ≤ c) :
    IsDisplacementConvex P (fun μ ↦ c * F μ) :=
  hF.convexOn.smul hc

/-- **Displacement monotonicity** of a Lions/Wasserstein vector field
`df : TauCeti.WassersteinSpace 2 E → E → E` on $(\Omega, P)$: for all square-integrable random
variables $X, Y \in L^2(\Omega, P; E)$, the evaluations `df (law X) (X ·)` and `df (law Y) (Y ·)`
belong to $L^2(\Omega, P; E)$ (guarding against totalized Bochner integrals) and satisfy
$\mathbb{E}[\langle df(\mathcal{L}(X), X) - df(\mathcal{L}(Y), Y), X - Y\rangle] \ge 0$. -/
@[expose] def IsDisplacementMonotone (P : Measure Ω) [IsProbabilityMeasure P]
    (df : TauCeti.WassersteinSpace 2 E → E → E) : Prop :=
  ∀ X Y : Lp E 2 P,
    MemLp (fun ω ↦ df (wassersteinLawOfLp P X) (X ω)) 2 P ∧
    MemLp (fun ω ↦ df (wassersteinLawOfLp P Y) (Y ω)) 2 P ∧
    0 ≤ ∫ ω, ⟪df (wassersteinLawOfLp P X) (X ω) -
      df (wassersteinLawOfLp P Y) (Y ω), X ω - Y ω⟫ ∂P

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsDisplacementMonotone`. -/
theorem isDisplacementMonotone_def (P : Measure Ω) [IsProbabilityMeasure P]
    (df : TauCeti.WassersteinSpace 2 E → E → E) :
    IsDisplacementMonotone P df = ∀ X Y : Lp E 2 P,
      MemLp (fun ω ↦ df (wassersteinLawOfLp P X) (X ω)) 2 P ∧
      MemLp (fun ω ↦ df (wassersteinLawOfLp P Y) (Y ω)) 2 P ∧
      0 ≤ ∫ ω, ⟪df (wassersteinLawOfLp P X) (X ω) -
        df (wassersteinLawOfLp P Y) (Y ω), X ω - Y ω⟫ ∂P := rfl

/-- Characterization of `PaperLib.MeasureTheory.IsDisplacementMonotone`. -/
theorem isDisplacementMonotone_iff (P : Measure Ω) [IsProbabilityMeasure P]
    (df : TauCeti.WassersteinSpace 2 E → E → E) :
    IsDisplacementMonotone P df ↔ ∀ X Y : Lp E 2 P,
      MemLp (fun ω ↦ df (wassersteinLawOfLp P X) (X ω)) 2 P ∧
      MemLp (fun ω ↦ df (wassersteinLawOfLp P Y) (Y ω)) 2 P ∧
      0 ≤ ∫ ω, ⟪df (wassersteinLawOfLp P X) (X ω) -
        df (wassersteinLawOfLp P Y) (Y ω), X ω - Y ω⟫ ∂P := Iff.rfl

/-- Square-integrability of `ω ↦ df (wassersteinLawOfLp P X) (X ω)` under displacement
monotonicity. -/
theorem IsDisplacementMonotone.memLp {P : Measure Ω} [IsProbabilityMeasure P]
    {df : TauCeti.WassersteinSpace 2 E → E → E} (hdf : IsDisplacementMonotone P df)
    (X : Lp E 2 P) :
    MemLp (fun ω ↦ df (wassersteinLawOfLp P X) (X ω)) 2 P :=
  (hdf X X).1

/-- Pairwise monotonicity inner-product inequality for a displacement monotone vector field. -/
theorem IsDisplacementMonotone.integral_inner_nonneg {P : Measure Ω} [IsProbabilityMeasure P]
    {df : TauCeti.WassersteinSpace 2 E → E → E} (hdf : IsDisplacementMonotone P df)
    (X Y : Lp E 2 P) :
    0 ≤ ∫ ω, ⟪df (wassersteinLawOfLp P X) (X ω) -
      df (wassersteinLawOfLp P Y) (Y ω), X ω - Y ω⟫ ∂P :=
  (hdf X Y).2.2

/-- The zero vector field is displacement monotone. -/
@[simp]
theorem isDisplacementMonotone_zero (P : Measure Ω) [IsProbabilityMeasure P] :
    IsDisplacementMonotone P (fun _ _ ↦ (0 : E)) := fun _ _ ↦ by
  refine ⟨MemLp.zero, MemLp.zero, ?_⟩
  simp

omit [MeasurableSpace E] [BorelSpace E] in
private lemma integrable_inner_of_memLp {P : Measure Ω} {f g : Ω → E}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫) P :=
  (L2.integrable_inner (hf.toLp f) (hg.toLp g)).congr
    ((hf.coeFn_toLp.and hg.coeFn_toLp).mono fun _ ⟨h1, h2⟩ ↦ by dsimp only; rw [h1, h2])

/-- The pointwise sum of two displacement monotone vector fields is displacement monotone. -/
theorem IsDisplacementMonotone.add {P : Measure Ω} [IsProbabilityMeasure P]
    {df₁ df₂ : TauCeti.WassersteinSpace 2 E → E → E} (h₁ : IsDisplacementMonotone P df₁)
    (h₂ : IsDisplacementMonotone P df₂) :
    IsDisplacementMonotone P (fun μ x ↦ df₁ μ x + df₂ μ x) := fun X Y ↦ by
  have hX₁ := h₁.memLp X
  have hX₂ := h₂.memLp X
  have hY₁ := h₁.memLp Y
  have hY₂ := h₂.memLp Y
  refine ⟨hX₁.add hX₂, hY₁.add hY₂, ?_⟩
  have hXY : MemLp (fun ω ↦ X ω - Y ω) 2 P := (Lp.memLp (X - Y)).ae_eq (Lp.coeFn_sub X Y)
  have hint₁ : Integrable (fun ω ↦
      ⟪df₁ (wassersteinLawOfLp P X) (X ω) - df₁ (wassersteinLawOfLp P Y) (Y ω),
        X ω - Y ω⟫) P :=
    integrable_inner_of_memLp (hX₁.sub hY₁) hXY
  have hint₂ : Integrable (fun ω ↦
      ⟪df₂ (wassersteinLawOfLp P X) (X ω) - df₂ (wassersteinLawOfLp P Y) (Y ω),
        X ω - Y ω⟫) P :=
    integrable_inner_of_memLp (hX₂.sub hY₂) hXY
  have heq : (fun ω ↦ ⟪df₁ (wassersteinLawOfLp P X) (X ω) + df₂ (wassersteinLawOfLp P X) (X ω) -
      (df₁ (wassersteinLawOfLp P Y) (Y ω) + df₂ (wassersteinLawOfLp P Y) (Y ω)),
      X ω - Y ω⟫) =
      fun ω ↦ ⟪df₁ (wassersteinLawOfLp P X) (X ω) - df₁ (wassersteinLawOfLp P Y) (Y ω),
        X ω - Y ω⟫ +
      ⟪df₂ (wassersteinLawOfLp P X) (X ω) - df₂ (wassersteinLawOfLp P Y) (Y ω),
        X ω - Y ω⟫ := funext fun ω ↦ by
    rw [add_sub_add_comm, inner_add_left]
  rw [heq, integral_add hint₁ hint₂]
  exact add_nonneg (h₁.integral_inner_nonneg X Y) (h₂.integral_inner_nonneg X Y)

/-- A nonnegative scalar multiple of a displacement monotone vector field is displacement
monotone. -/
theorem IsDisplacementMonotone.smul {P : Measure Ω} [IsProbabilityMeasure P]
    {df : TauCeti.WassersteinSpace 2 E → E → E} (hdf : IsDisplacementMonotone P df)
    {c : ℝ} (hc : 0 ≤ c) :
    IsDisplacementMonotone P (fun μ x ↦ c • df μ x) := fun X Y ↦ by
  refine ⟨(hdf.memLp X).const_smul c, (hdf.memLp Y).const_smul c, ?_⟩
  have heq : (fun ω ↦ ⟪c • df (wassersteinLawOfLp P X) (X ω) -
      c • df (wassersteinLawOfLp P Y) (Y ω), X ω - Y ω⟫) =
      fun ω ↦ c * ⟪df (wassersteinLawOfLp P X) (X ω) - df (wassersteinLawOfLp P Y) (Y ω),
        X ω - Y ω⟫ := funext fun ω ↦ by
    rw [← smul_sub, real_inner_smul_left]
  rw [heq, integral_const_mul]
  exact mul_nonneg hc (hdf.integral_inner_nonneg X Y)

private lemma hasDerivAt_wassersteinLift_line {P : Measure Ω} [IsProbabilityMeasure P]
    {F : TauCeti.WassersteinSpace 2 E → ℝ} {df : TauCeti.WassersteinSpace 2 E → E → E}
    (hF : HasLionsDerivOnSpace P F df) (A B : Lp E 2 P) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ wassersteinLift P F (A + r • (B - A)))
      (∫ ω, ⟪df (wassersteinLawOfLp P (A + t • (B - A)))
        ((A + t • (B - A)) ω), B ω - A ω⟫ ∂P) t := by
  have hd := hF.hasDerivAt_add_smul A (B - A) t
  have hae : (fun ω ↦ ⟪df (wassersteinLawOfLp P (A + t • (B - A)))
      ((A + t • (B - A)) ω), (B - A) ω⟫) =ᵐ[P]
      (fun ω ↦ ⟪df (wassersteinLawOfLp P (A + t • (B - A)))
        ((A + t • (B - A)) ω), B ω - A ω⟫) :=
    (Lp.coeFn_sub B A).mono fun ω hω ↦ by dsimp only; rw [hω, Pi.sub_apply]
  rwa [integral_congr_ae hae] at hd

private lemma integrable_inner_lionsDeriv {P : Measure Ω} [IsProbabilityMeasure P]
    {F : TauCeti.WassersteinSpace 2 E → ℝ} {df : TauCeti.WassersteinSpace 2 E → E → E}
    (hF : HasLionsDerivOnSpace P F df) (Z A B : Lp E 2 P) :
    Integrable (fun ω ↦ ⟪df (wassersteinLawOfLp P Z) (Z ω), B ω - A ω⟫) P := by
  have hL2 : Integrable (fun ω ↦ ⟪((hF Z).choose.toLp _ : Lp E 2 P) ω, (B - A) ω⟫) P :=
    L2.integrable_inner ((hF Z).choose.toLp _) (B - A)
  exact hL2.congr (((hF Z).choose.coeFn_toLp.and (Lp.coeFn_sub B A)).mono fun ω ⟨h1, h2⟩ ↦ by
    dsimp only [Pi.sub_apply] at h2 ⊢; rw [h1, h2])

/-- **Equivalence between displacement convexity and displacement monotonicity**: if
`F : TauCeti.WassersteinSpace 2 E → ℝ` has Lions derivative `df` on $(\Omega, P)$, then `F` is
displacement convex on $(\Omega, P)$ if and only if `df` is displacement monotone on $(\Omega, P)$.
-/
theorem isDisplacementConvex_iff_isDisplacementMonotone {P : Measure Ω} [IsProbabilityMeasure P]
    {F : TauCeti.WassersteinSpace 2 E → ℝ} {df : TauCeti.WassersteinSpace 2 E → E → E}
    (hF : HasLionsDerivOnSpace P F df) :
    IsDisplacementConvex P F ↔ IsDisplacementMonotone P df := by
  constructor
  · -- Step 1: Convexity of `wassersteinLift P F` implies monotonicity of line derivatives.
    intro hconv X Y
    refine ⟨(hF X).choose, (hF Y).choose, ?_⟩
    let φ : ℝ → ℝ := fun r ↦ wassersteinLift P F (Y + r • (X - Y))
    have hφ_conv : ConvexOn ℝ Set.univ φ := by
      refine ⟨convex_univ, fun r _ s _ a b ha hb hab ↦ ?_⟩
      have haff : Y + (a * r + b * s) • (X - Y) =
          a • (Y + r • (X - Y)) + b • (Y + s • (X - Y)) := by
        calc Y + (a * r + b * s) • (X - Y)
            = (a + b) • Y + (a • (r • (X - Y)) + b • (s • (X - Y))) := by
                rw [hab, one_smul, add_smul, mul_smul, mul_smul]
          _ = a • (Y + r • (X - Y)) + b • (Y + s • (X - Y)) := by
                rw [add_smul, smul_add, smul_add]; abel
      dsimp only [φ, smul_eq_mul]; rw [haff]
      exact hconv.2 trivial trivial ha hb hab
    have hmono := hφ_conv.monotoneOn_deriv
      (fun r _ ↦ (hasDerivAt_wassersteinLift_line hF Y X r).differentiableAt)
      trivial trivial zero_le_one
    rw [(hasDerivAt_wassersteinLift_line hF Y X 0).deriv,
      (hasDerivAt_wassersteinLift_line hF Y X 1).deriv] at hmono
    simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at hmono
    have hsub := sub_nonneg.2 hmono
    rw [← integral_sub (integrable_inner_lionsDeriv hF X Y X)
      (integrable_inner_lionsDeriv hF Y Y X)] at hsub
    exact hsub.trans_eq (integral_congr_ae (.of_forall fun ω ↦ (inner_sub_left _ _ _).symm))
  · -- Step 2: Displacement monotonicity implies monotone line derivatives, hence convexity.
    intro hmono
    refine ⟨convex_univ, fun X _ Y _ a b ha hb hab ↦ ?_⟩
    let ψ : ℝ → ℝ := fun t ↦ wassersteinLift P F (X + t • (Y - X))
    have hψ_diff : Differentiable ℝ ψ :=
      fun t ↦ (hasDerivAt_wassersteinLift_line hF X Y t).differentiableAt
    have hψ_mono : Monotone (deriv ψ) := fun t₁ t₂ hle ↦ by
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · rw [(hasDerivAt_wassersteinLift_line hF X Y t₁).deriv,
          (hasDerivAt_wassersteinLift_line hF X Y t₂).deriv]
        let Z₁ := X + t₁ • (Y - X)
        let Z₂ := X + t₂ • (Y - X)
        have hpos : 0 < t₂ - t₁ := sub_pos.2 hlt
        have hZ_sub : Z₂ - Z₁ = (t₂ - t₁) • (Y - X) := by
          dsimp only [Z₁, Z₂]; rw [sub_smul]; abel
        have hae_Z : ∀ᵐ ω ∂P, Z₂ ω - Z₁ ω = (t₂ - t₁) • (Y ω - X ω) := by
          filter_upwards [Lp.coeFn_sub Z₂ Z₁, Lp.coeFn_smul (t₂ - t₁) (Y - X),
            Lp.coeFn_sub Y X] with ω h1 h2 h3
          dsimp only [Pi.sub_apply, Pi.smul_apply] at h1 h2 h3 ⊢
          have h4 : (Z₂ - Z₁) ω = ((t₂ - t₁) • (Y - X)) ω := by rw [hZ_sub]
          rw [← h1, h4, h2, h3]
        have hm := (hmono Z₂ Z₁).2.2
        have heq_int : ∫ ω, ⟪df (wassersteinLawOfLp P Z₂) (Z₂ ω) -
            df (wassersteinLawOfLp P Z₁) (Z₁ ω), Z₂ ω - Z₁ ω⟫ ∂P =
            (t₂ - t₁) * (∫ ω, ⟪df (wassersteinLawOfLp P Z₂) (Z₂ ω), Y ω - X ω⟫ ∂P -
              ∫ ω, ⟪df (wassersteinLawOfLp P Z₁) (Z₁ ω), Y ω - X ω⟫ ∂P) := by
          rw [← integral_sub (integrable_inner_lionsDeriv hF Z₂ X Y)
              (integrable_inner_lionsDeriv hF Z₁ X Y),
            ← integral_const_mul]
          refine integral_congr_ae (hae_Z.mono fun ω hω ↦ ?_)
          dsimp only; rw [hω, real_inner_smul_right, inner_sub_left]
        rw [heq_int] at hm
        linarith [nonneg_of_mul_nonneg_right hm hpos]
    have hψ_conv : ConvexOn ℝ Set.univ ψ := hψ_mono.convexOn_univ_of_deriv hψ_diff
    have hpt := hψ_conv.2 (x := 0) trivial (y := 1) trivial ha hb hab
    have haff : X + b • (Y - X) = a • X + b • Y := by
      calc X + b • (Y - X) = (a + b) • X + b • (Y - X) := by rw [hab, one_smul]
        _ = a • X + b • Y := by rw [add_smul, smul_sub]; abel
    simpa [ψ, haff] using hpt

end Displacement

section LasryLionsP2

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- **Lasry–Lions monotonicity on $\mathcal{P}_2(E)$**: a coupling
`f : TauCeti.WassersteinSpace 2 E → E → ℝ` is Lasry–Lions monotone if for all `μ, ν`, the
difference `x ↦ f μ x - f ν x` is integrable against both `μ` and `ν` (guarding against the
totalized default `∫ = 0`) and $\int (f(\mu) - f(\nu))\,d(\mu - \nu) \ge 0$. -/
@[expose] def IsLasryLionsMonotoneOnP2 (f : TauCeti.WassersteinSpace 2 E → E → ℝ) : Prop :=
  ∀ μ ν : TauCeti.WassersteinSpace 2 E,
    Integrable (fun x ↦ f μ x - f ν x) ((μ : ProbabilityMeasure E) : Measure E) ∧
    Integrable (fun x ↦ f μ x - f ν x) ((ν : ProbabilityMeasure E) : Measure E) ∧
    0 ≤ ∫ x, (f μ x - f ν x) ∂((μ : ProbabilityMeasure E) : Measure E) -
        ∫ x, (f μ x - f ν x) ∂((ν : ProbabilityMeasure E) : Measure E)

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsLasryLionsMonotoneOnP2`. -/
theorem isLasryLionsMonotoneOnP2_def (f : TauCeti.WassersteinSpace 2 E → E → ℝ) :
    IsLasryLionsMonotoneOnP2 f = ∀ μ ν : TauCeti.WassersteinSpace 2 E,
      Integrable (fun x ↦ f μ x - f ν x) ((μ : ProbabilityMeasure E) : Measure E) ∧
      Integrable (fun x ↦ f μ x - f ν x) ((ν : ProbabilityMeasure E) : Measure E) ∧
      0 ≤ ∫ x, (f μ x - f ν x) ∂((μ : ProbabilityMeasure E) : Measure E) -
          ∫ x, (f μ x - f ν x) ∂((ν : ProbabilityMeasure E) : Measure E) := rfl

/-- Characterization of `PaperLib.MeasureTheory.IsLasryLionsMonotoneOnP2`. -/
theorem isLasryLionsMonotoneOnP2_iff (f : TauCeti.WassersteinSpace 2 E → E → ℝ) :
    IsLasryLionsMonotoneOnP2 f ↔ ∀ μ ν : TauCeti.WassersteinSpace 2 E,
      Integrable (fun x ↦ f μ x - f ν x) ((μ : ProbabilityMeasure E) : Measure E) ∧
      Integrable (fun x ↦ f μ x - f ν x) ((ν : ProbabilityMeasure E) : Measure E) ∧
      0 ≤ ∫ x, (f μ x - f ν x) ∂((μ : ProbabilityMeasure E) : Measure E) -
          ∫ x, (f μ x - f ν x) ∂((ν : ProbabilityMeasure E) : Measure E) := Iff.rfl

/-- Integrability of `x ↦ f μ x - f ν x` against `μ` under Lasry–Lions monotonicity. -/
theorem IsLasryLionsMonotoneOnP2.integrable_sub_left
    {f : TauCeti.WassersteinSpace 2 E → E → ℝ} (hf : IsLasryLionsMonotoneOnP2 f)
    (μ ν : TauCeti.WassersteinSpace 2 E) :
    Integrable (fun x ↦ f μ x - f ν x) ((μ : ProbabilityMeasure E) : Measure E) :=
  (hf μ ν).1

/-- Integrability of `x ↦ f μ x - f ν x` against `ν` under Lasry–Lions monotonicity. -/
theorem IsLasryLionsMonotoneOnP2.integrable_sub_right
    {f : TauCeti.WassersteinSpace 2 E → E → ℝ} (hf : IsLasryLionsMonotoneOnP2 f)
    (μ ν : TauCeti.WassersteinSpace 2 E) :
    Integrable (fun x ↦ f μ x - f ν x) ((ν : ProbabilityMeasure E) : Measure E) :=
  (hf μ ν).2.1

/-- Nonnegativity of $\int (f(\mu) - f(\nu))\,d(\mu - \nu)$ under Lasry–Lions monotonicity. -/
theorem IsLasryLionsMonotoneOnP2.integral_sub_nonneg
    {f : TauCeti.WassersteinSpace 2 E → E → ℝ} (hf : IsLasryLionsMonotoneOnP2 f)
    (μ ν : TauCeti.WassersteinSpace 2 E) :
    0 ≤ ∫ x, (f μ x - f ν x) ∂((μ : ProbabilityMeasure E) : Measure E) -
        ∫ x, (f μ x - f ν x) ∂((ν : ProbabilityMeasure E) : Measure E) :=
  (hf μ ν).2.2

/-- Any spatially constant coupling `μ ↦ fun _ ↦ c μ` is Lasry–Lions monotone on
$\mathcal{P}_2(E)$. -/
@[simp]
theorem isLasryLionsMonotoneOnP2_const (c : TauCeti.WassersteinSpace 2 E → ℝ) :
    IsLasryLionsMonotoneOnP2 (fun μ (_ : E) ↦ c μ) := fun μ ν ↦ by
  refine ⟨integrable_const _, integrable_const _, ?_⟩
  simp [measureReal_def]

/-- The pointwise sum of two Lasry–Lions monotone couplings is Lasry–Lions monotone on
$\mathcal{P}_2(E)$. -/
theorem IsLasryLionsMonotoneOnP2.add
    {f₁ f₂ : TauCeti.WassersteinSpace 2 E → E → ℝ}
    (h₁ : IsLasryLionsMonotoneOnP2 f₁) (h₂ : IsLasryLionsMonotoneOnP2 f₂) :
    IsLasryLionsMonotoneOnP2 (fun μ x ↦ f₁ μ x + f₂ μ x) := fun μ ν ↦ by
  have hiμ₁ := h₁.integrable_sub_left μ ν
  have hiμ₂ := h₂.integrable_sub_left μ ν
  have hiν₁ := h₁.integrable_sub_right μ ν
  have hiν₂ := h₂.integrable_sub_right μ ν
  have heq : (fun x ↦ f₁ μ x + f₂ μ x - (f₁ ν x + f₂ ν x)) =
      fun x ↦ (f₁ μ x - f₁ ν x) + (f₂ μ x - f₂ ν x) := funext fun _ ↦ by ring
  refine ⟨by rw [heq]; exact hiμ₁.add hiμ₂, by rw [heq]; exact hiν₁.add hiν₂, ?_⟩
  rw [heq, integral_add hiμ₁ hiμ₂, integral_add hiν₁ hiν₂]
  linarith [h₁.integral_sub_nonneg μ ν, h₂.integral_sub_nonneg μ ν]

/-- A nonnegative scalar multiple of a Lasry–Lions monotone coupling is Lasry–Lions monotone on
$\mathcal{P}_2(E)$. -/
theorem IsLasryLionsMonotoneOnP2.const_mul
    {f : TauCeti.WassersteinSpace 2 E → E → ℝ} (hf : IsLasryLionsMonotoneOnP2 f)
    {c : ℝ} (hc : 0 ≤ c) :
    IsLasryLionsMonotoneOnP2 (fun μ x ↦ c * f μ x) := fun μ ν ↦ by
  have hiμ := hf.integrable_sub_left μ ν
  have hiν := hf.integrable_sub_right μ ν
  have heq : (fun x ↦ c * f μ x - c * f ν x) = fun x ↦ c * (f μ x - f ν x) :=
    funext fun _ ↦ by ring
  refine ⟨by rw [heq]; exact hiμ.const_mul c, by rw [heq]; exact hiν.const_mul c, ?_⟩
  rw [heq, integral_const_mul, integral_const_mul, ← mul_sub]
  exact mul_nonneg hc (hf.integral_sub_nonneg μ ν)

variable [BorelSpace E]

/-- **Lasry–Lions monotonicity implies mixture convexity**: if `HasWassersteinLinearDeriv F f` and
`f` is Lasry–Lions monotone on $\mathcal{P}_2(E)$, then `F` is convex along convex mixtures on
`[0, 1]`: for all `μ, ν` and `t ∈ [0, 1]`,
`F (wassersteinConvexComb t μ ν) ≤ (1 - t) * F μ + t * F ν`. -/
theorem IsLasryLionsMonotoneOnP2.convex_mixture {F : TauCeti.WassersteinSpace 2 E → ℝ}
    {f : TauCeti.WassersteinSpace 2 E → E → ℝ} (hF : HasWassersteinLinearDeriv F f)
    (hmono : IsLasryLionsMonotoneOnP2 f) (μ ν : TauCeti.WassersteinSpace 2 E)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    F (wassersteinConvexComb t μ ν) ≤ (1 - t) * F μ + t * F ν := by
  let Mμ := ((μ : ProbabilityMeasure E) : Measure E)
  let Mν := ((ν : ProbabilityMeasure E) : Measure E)
  let μ_t := wassersteinConvexComb t μ ν
  -- Step 1: Express `F μ_t - F μ` and `F ν - F μ_t` as rescaled integrals on `[0, 1]`.
  have h1 := hF.sub_eq_intervalIntegral μ ν ⟨le_rfl, zero_le_one⟩ ht
  have h2 := hF.sub_eq_intervalIntegral μ ν ht ⟨zero_le_one, le_rfl⟩
  rw [wassersteinConvexComb_zero] at h1
  rw [wassersteinConvexComb_one] at h2
  have h1' : F μ_t - F μ = t * ∫ s in (0 : ℝ)..1,
      (∫ x, f (wassersteinConvexComb (t * s) μ ν) x ∂Mν -
        ∫ x, f (wassersteinConvexComb (t * s) μ ν) x ∂Mμ) := by
    by_cases ht0 : t = 0
    · subst ht0; simp [μ_t]
    · have hcomp := intervalIntegral.integral_comp_mul_right
        (fun u ↦ ∫ x, f (wassersteinConvexComb u μ ν) x ∂Mν -
          ∫ x, f (wassersteinConvexComb u μ ν) x ∂Mμ) ht0 (a := 0) (b := 1)
      rw [zero_mul, one_mul, smul_eq_mul] at hcomp
      have hmul := congrArg (t * ·) hcomp
      rw [← mul_assoc, mul_inv_cancel₀ ht0, one_mul] at hmul
      rw [h1, ← hmul]
      exact congrArg (t * ·) (intervalIntegral.integral_congr fun s _ ↦ by rw [mul_comm s t])
  have h2' : F ν - F μ_t = (1 - t) * ∫ s in (0 : ℝ)..1,
      (∫ x, f (wassersteinConvexComb ((1 - t) * s + t) μ ν) x ∂Mν -
        ∫ x, f (wassersteinConvexComb ((1 - t) * s + t) μ ν) x ∂Mμ) := by
    by_cases ht1 : t = 1
    · subst ht1; simp [μ_t]
    · have hne : 1 - t ≠ 0 := sub_ne_zero.2 (Ne.symm ht1)
      have hcomp := intervalIntegral.integral_comp_mul_add
        (fun u ↦ ∫ x, f (wassersteinConvexComb u μ ν) x ∂Mν -
          ∫ x, f (wassersteinConvexComb u μ ν) x ∂Mμ) hne t (a := 0) (b := 1)
      rw [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at hcomp
      have hmul := congrArg ((1 - t) * ·) hcomp
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul] at hmul
      exact h2.trans hmul.symm
  -- Step 2: Combine both integrals into `t * (1 - t)` times the increment integral.
  have hkey : t * (F ν - F μ_t) - (1 - t) * (F μ_t - F μ) =
      t * (1 - t) * ∫ s in (0 : ℝ)..1,
        ((∫ x, f (wassersteinConvexComb ((1 - t) * s + t) μ ν) x ∂Mν -
            ∫ x, f (wassersteinConvexComb ((1 - t) * s + t) μ ν) x ∂Mμ) -
          (∫ x, f (wassersteinConvexComb (t * s) μ ν) x ∂Mν -
            ∫ x, f (wassersteinConvexComb (t * s) μ ν) x ∂Mμ)) := by
    have hII1 : IntervalIntegrable (fun s ↦
        ∫ x, f (wassersteinConvexComb ((1 - t) * s + t) μ ν) x ∂Mν -
          ∫ x, f (wassersteinConvexComb ((1 - t) * s + t) μ ν) x ∂Mμ) volume 0 1 := by
      by_cases ht1 : t = 1
      · subst ht1; simp
      · have hsub1 : IntervalIntegrable (fun s ↦
            ∫ x, f (wassersteinConvexComb s μ ν) x ∂Mν -
              ∫ x, f (wassersteinConvexComb s μ ν) x ∂Mμ) volume t 1 :=
          (hF μ ν).2.1.mono_set (by
            rw [Set.uIcc_of_le ht.2, Set.uIcc_of_le zero_le_one]
            exact Set.Icc_subset_Icc ht.1 le_rfl)
        have hcomp := (hsub1.comp_add_right t).comp_mul_left (c := 1 - t)
        rwa [sub_self, zero_div, div_self (sub_ne_zero.2 (Ne.symm ht1))] at hcomp
    have hII2 : IntervalIntegrable (fun s ↦
        ∫ x, f (wassersteinConvexComb (t * s) μ ν) x ∂Mν -
          ∫ x, f (wassersteinConvexComb (t * s) μ ν) x ∂Mμ) volume 0 1 := by
      by_cases ht0 : t = 0
      · subst ht0; simp
      · have hsub2 : IntervalIntegrable (fun s ↦
            ∫ x, f (wassersteinConvexComb s μ ν) x ∂Mν -
              ∫ x, f (wassersteinConvexComb s μ ν) x ∂Mμ) volume 0 t :=
          (hF μ ν).2.1.mono_set (by
            rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le zero_le_one]
            exact Set.Icc_subset_Icc le_rfl ht.2)
        have hcomp := hsub2.comp_mul_left (c := t)
        rwa [zero_div, div_self ht0] at hcomp
    rw [h1', h2', intervalIntegral.integral_sub hII1 hII2]; ring
  -- Step 3: Apply Lasry–Lions monotonicity to `(μ_{(1-t)s+t}, μ_{ts})` pointwise on `[0, 1]`.
  have hnonneg : 0 ≤ t * (F ν - F μ_t) - (1 - t) * (F μ_t - F μ) := by
    rw [hkey]
    refine mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2))
      (intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ ?_)
    have hs1 : t * s ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg ht.1 hs.1, by nlinarith [hs.1, hs.2, ht.1, ht.2]⟩
    have hs2 : (1 - t) * s + t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨add_nonneg (mul_nonneg (sub_nonneg.2 ht.2) hs.1) ht.1,
        by nlinarith [hs.1, hs.2, ht.1, ht.2]⟩
    have hle_s : t * s ≤ (1 - t) * s + t := by
      have : (1 - t) * s + t - t * s = s * (1 - t) + (1 - s) * t := by ring
      linarith [mul_nonneg hs.1 (sub_nonneg.2 ht.2), mul_nonneg (sub_nonneg.2 hs.2) ht.1]
    by_cases heq_s : t * s = (1 - t) * s + t
    · rw [← heq_s, sub_self]
    · have hpos_d : 0 < ((1 - t) * s + t) - t * s := sub_pos.2 (lt_of_le_of_ne hle_s heq_s)
      let α := wassersteinConvexComb (t * s) μ ν
      let β := wassersteinConvexComb ((1 - t) * s + t) μ ν
      obtain ⟨hαμ, hαν⟩ := (hF μ ν).1 (t * s) hs1
      obtain ⟨hβμ, hβν⟩ := (hF μ ν).1 ((1 - t) * s + t) hs2
      have hll := hmono.integral_sub_nonneg β α
      dsimp only [α, β] at hll
      rw [integral_wassersteinConvexComb hs2
          (φ := fun x ↦ f (wassersteinConvexComb ((1 - t) * s + t) μ ν) x -
            f (wassersteinConvexComb (t * s) μ ν) x)
          (hβμ.sub hαμ) (hβν.sub hαν),
        integral_wassersteinConvexComb hs1
          (φ := fun x ↦ f (wassersteinConvexComb ((1 - t) * s + t) μ ν) x -
            f (wassersteinConvexComb (t * s) μ ν) x)
          (hβμ.sub hαμ) (hβν.sub hαν),
        integral_sub hβμ hαμ, integral_sub hβν hαν] at hll
      have hfactor : ((1 - ((1 - t) * s + t)) *
            (∫ x, f (wassersteinConvexComb ((1 - t) * s + t) μ ν) x ∂Mμ -
              ∫ x, f (wassersteinConvexComb (t * s) μ ν) x ∂Mμ) +
          ((1 - t) * s + t) *
            (∫ x, f (wassersteinConvexComb ((1 - t) * s + t) μ ν) x ∂Mν -
              ∫ x, f (wassersteinConvexComb (t * s) μ ν) x ∂Mν)) -
          ((1 - t * s) *
            (∫ x, f (wassersteinConvexComb ((1 - t) * s + t) μ ν) x ∂Mμ -
              ∫ x, f (wassersteinConvexComb (t * s) μ ν) x ∂Mμ) +
            (t * s) *
            (∫ x, f (wassersteinConvexComb ((1 - t) * s + t) μ ν) x ∂Mν -
              ∫ x, f (wassersteinConvexComb (t * s) μ ν) x ∂Mν)) =
          (((1 - t) * s + t) - t * s) *
            ((∫ x, f (wassersteinConvexComb ((1 - t) * s + t) μ ν) x ∂Mν -
                ∫ x, f (wassersteinConvexComb ((1 - t) * s + t) μ ν) x ∂Mμ) -
              (∫ x, f (wassersteinConvexComb (t * s) μ ν) x ∂Mν -
                ∫ x, f (wassersteinConvexComb (t * s) μ ν) x ∂Mμ)) := by ring
      rw [hfactor] at hll
      exact nonneg_of_mul_nonneg_right hll hpos_d
  linarith

/-- **Equivalence between Lasry–Lions monotonicity and mixture convexity**: if
`HasWassersteinLinearDeriv F f` and the directional linear-derivative variation along convex
mixtures is continuous on `[0, 1]`, then `f` is Lasry–Lions monotone on $\mathcal{P}_2(E)$ if and
only if `F` is convex along every convex mixture `t ↦ wassersteinConvexComb t μ ν` on `[0, 1]`. -/
theorem isLasryLionsMonotoneOnP2_iff_convex_mixture {F : TauCeti.WassersteinSpace 2 E → ℝ}
    {f : TauCeti.WassersteinSpace 2 E → E → ℝ} (hF : HasWassersteinLinearDeriv F f)
    (hcont : ∀ μ ν : TauCeti.WassersteinSpace 2 E,
      ContinuousOn (fun s ↦
        ∫ x, f (wassersteinConvexComb s μ ν) x ∂((ν : ProbabilityMeasure E) : Measure E) -
          ∫ x, f (wassersteinConvexComb s μ ν) x ∂((μ : ProbabilityMeasure E) : Measure E))
        (Set.Icc (0 : ℝ) 1)) :
    IsLasryLionsMonotoneOnP2 f ↔
      ∀ μ ν : TauCeti.WassersteinSpace 2 E, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        F (wassersteinConvexComb t μ ν) ≤ (1 - t) * F μ + t * F ν := by
  refine ⟨fun hmono μ ν t ht ↦ hmono.convex_mixture hF μ ν ht, fun hconv μ ν ↦ ?_⟩
  let Mμ := ((μ : ProbabilityMeasure E) : Measure E)
  let Mν := ((ν : ProbabilityMeasure E) : Measure E)
  have hi0 := (hF μ ν).1 0 ⟨le_rfl, zero_le_one⟩
  have hi1 := (hF μ ν).1 1 ⟨zero_le_one, le_rfl⟩
  rw [wassersteinConvexComb_zero] at hi0; rw [wassersteinConvexComb_one] at hi1
  refine ⟨hi0.1.sub hi1.1, hi0.2.sub hi1.2, ?_⟩
  -- Step 1: Compute one-sided directional derivatives of `φ(t) = F (μ_t)` at `0` and `1`.
  let φ : ℝ → ℝ := fun t ↦ F (wassersteinConvexComb t μ ν)
  have hd0 := hF.hasDerivWithinAt_convexComb μ ν ⟨le_rfl, zero_le_one⟩
    ((hcont μ ν) 0 ⟨le_rfl, zero_le_one⟩)
  have hd1 := hF.hasDerivWithinAt_convexComb μ ν ⟨zero_le_one, le_rfl⟩
    ((hcont μ ν) 1 ⟨zero_le_one, le_rfl⟩)
  have hd0_lim := (hasDerivWithinAt_iff_tendsto_slope' (s := Set.Icc (0 : ℝ) 1 \ {0})
      (fun h ↦ h.2 rfl)).1 (hd0.mono Set.sdiff_subset)
  have hd1_lim := (hasDerivWithinAt_iff_tendsto_slope' (s := Set.Icc (0 : ℝ) 1 \ {1})
      (fun h ↦ h.2 rfl)).1 (hd1.mono Set.sdiff_subset)
  -- Step 2: Pass to the limit along `tₙ = 1 / (n + 2)` in the mixture-convexity secant bounds.
  let tn : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have htn_pos : ∀ n, 0 < tn n := fun n ↦ by dsimp [tn]; positivity
  have htn_lt1 : ∀ n, tn n < 1 := fun n ↦ by
    dsimp [tn]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have htn_lim : Tendsto tn atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      |>.congr fun n ↦ by dsimp [tn]; push_cast; ring
  have h0_seq : Tendsto (slope φ 0 ∘ tn) atTop (𝓝 (∫ x, f μ x ∂Mν - ∫ x, f μ x ∂Mμ)) := by
    have h := hd0_lim.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within tn htn_lim
      (.of_forall fun n ↦ ⟨⟨(htn_pos n).le, (htn_lt1 n).le⟩, (htn_pos n).ne'⟩))
    rwa [wassersteinConvexComb_zero] at h
  have h1_seq : Tendsto (slope φ 1 ∘ fun n ↦ 1 - tn n) atTop
      (𝓝 (∫ x, f ν x ∂Mν - ∫ x, f ν x ∂Mμ)) := by
    have h1tn_lim : Tendsto (fun n ↦ 1 - tn n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub htn_lim
    have h := hd1_lim.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun n ↦ 1 - tn n) h1tn_lim
        (.of_forall fun n ↦ ⟨⟨sub_nonneg.2 (htn_lt1 n).le, sub_le_self 1 (htn_pos n).le⟩,
          fun h1 ↦ (htn_pos n).ne' (by linarith [Set.mem_singleton_iff.mp h1])⟩))
    rwa [wassersteinConvexComb_one] at h
  have h0_le : ∫ x, f μ x ∂Mν - ∫ x, f μ x ∂Mμ ≤ F ν - F μ :=
    le_of_tendsto_of_tendsto' h0_seq tendsto_const_nhds fun n ↦ by
      have hc := hconv μ ν (tn n) ⟨(htn_pos n).le, (htn_lt1 n).le⟩
      dsimp only [Function.comp_apply, φ]
      rw [slope_def_field, wassersteinConvexComb_zero, sub_zero, div_le_iff₀ (htn_pos n)]
      linarith
  have h1_ge : F ν - F μ ≤ ∫ x, f ν x ∂Mν - ∫ x, f ν x ∂Mμ :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds h1_seq fun n ↦ by
      have hc := hconv μ ν (1 - tn n) ⟨sub_nonneg.2 (htn_lt1 n).le, sub_le_self 1 (htn_pos n).le⟩
      dsimp only [Function.comp_apply, φ]
      have hneg : 1 - tn n - 1 = -tn n := by ring
      rw [slope_def_field, wassersteinConvexComb_one, hneg,
        le_div_iff_of_neg (neg_neg_of_pos (htn_pos n))]; linarith
  -- Step 3: Rearrange `φ'₊(0) ≤ φ'₋(1)` into Lasry–Lions monotonicity.
  have hsum : ∫ x, (f μ x - f ν x) ∂Mμ - ∫ x, (f μ x - f ν x) ∂Mν =
      (∫ x, f ν x ∂Mν - ∫ x, f ν x ∂Mμ) - (∫ x, f μ x ∂Mν - ∫ x, f μ x ∂Mμ) := by
    rw [integral_sub hi0.1 hi1.1, integral_sub hi0.2 hi1.2]; ring
  rw [hsum]; linarith

end LasryLionsP2

end MonotonicityAndConvexity

/-! ### Examples and Separation Counterexamples on $\mathcal{P}_2(\mathbb{R})$ -/

section Examples

/-- Half the squared mean $F_{\mathrm{mean}}(\mu) := \frac{1}{2}(\int_{\mathbb{R}} x\,d\mu)^2$
on $\mathcal{P}_2(\mathbb{R})$. -/
@[expose] def wassersteinHalfMeanSq (μ : TauCeti.WassersteinSpace 2 ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∫ x : ℝ, x ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ)) ^ 2

/-- Half the variance
$F_{\mathrm{var}}(\mu) := \frac{1}{2}\int_{\mathbb{R}} x^2\,d\mu -
  \frac{1}{2}(\int_{\mathbb{R}} x\,d\mu)^2$ on $\mathcal{P}_2(\mathbb{R})$. -/
@[expose] def wassersteinHalfVar (μ : TauCeti.WassersteinSpace 2 ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∫ x : ℝ, x ^ 2 ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ)) -
    wassersteinHalfMeanSq μ

/-- Nonnegativity of `PaperLib.MeasureTheory.wassersteinHalfMeanSq`. -/
theorem wassersteinHalfMeanSq_nonneg (μ : TauCeti.WassersteinSpace 2 ℝ) :
    0 ≤ wassersteinHalfMeanSq μ :=
  mul_nonneg (by positivity) (sq_nonneg _)

/-- Evaluation of `PaperLib.MeasureTheory.wassersteinHalfMeanSq` on a Dirac measure. -/
@[simp]
theorem wassersteinHalfMeanSq_wassersteinDirac (x : ℝ) :
    wassersteinHalfMeanSq (wassersteinDirac x) = (1 / 2 : ℝ) * x ^ 2 := by
  simp [wassersteinHalfMeanSq]

/-- Evaluation of `PaperLib.MeasureTheory.wassersteinHalfVar` on a Dirac measure. -/
@[simp]
theorem wassersteinHalfVar_wassersteinDirac (x : ℝ) :
    wassersteinHalfVar (wassersteinDirac x) = 0 := by
  simp [wassersteinHalfVar]

private lemma integrable_id_wassersteinReal (μ : TauCeti.WassersteinSpace 2 ℝ) :
    Integrable (fun x : ℝ ↦ x) ((μ : ProbabilityMeasure ℝ) : Measure ℝ) :=
  (((memLp_norm_of_wassersteinSpace μ).mono_exponent one_le_two).integrable
    le_rfl).mono' measurable_id.aestronglyMeasurable (.of_forall fun _ ↦ le_rfl)

private lemma integrable_sq_wassersteinReal (μ : TauCeti.WassersteinSpace 2 ℝ) :
    Integrable (fun x : ℝ ↦ x ^ 2) ((μ : ProbabilityMeasure ℝ) : Measure ℝ) := by
  simpa using (memLp_norm_of_wassersteinSpace μ).integrable_sq

private lemma continuous_mean_wassersteinReal :
    Continuous (fun μ : TauCeti.WassersteinSpace 2 ℝ ↦
      ∫ x : ℝ, x ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ)) :=
  (lipschitzWith_wassersteinIntegral LipschitzWith.id).continuous

private lemma abs_integral_id_le_of_sq_integral_le {R : ℝ}
    {m : TauCeti.WassersteinSpace 2 ℝ}
    (hm : ∫ y : ℝ, ‖y‖ ^ 2 ∂((m : ProbabilityMeasure ℝ) : Measure ℝ) ≤ R) :
    |∫ y : ℝ, y ∂((m : ProbabilityMeasure ℝ) : Measure ℝ)| ≤ R + 1 := by
  have hi1 := integrable_id_wassersteinReal m
  have hi2 := integrable_sq_wassersteinReal m
  calc |∫ y : ℝ, y ∂((m : ProbabilityMeasure ℝ) : Measure ℝ)|
      ≤ ∫ y : ℝ, |y| ∂((m : ProbabilityMeasure ℝ) : Measure ℝ) := abs_integral_le_integral_abs
    _ ≤ ∫ y : ℝ, (y ^ 2 + 1) ∂((m : ProbabilityMeasure ℝ) : Measure ℝ) :=
        integral_mono hi1.abs (hi2.add (integrable_const 1))
          (fun y ↦ by nlinarith [sq_abs y, sq_nonneg (|y| - 1)])
    _ = (∫ y : ℝ, ‖y‖ ^ 2 ∂((m : ProbabilityMeasure ℝ) : Measure ℝ)) + 1 := by
        rw [integral_add hi2 (integrable_const 1)]; simp [Real.norm_eq_abs, sq_abs]
    _ ≤ R + 1 := by linarith

private lemma integral_mean_wassersteinLawOfLp {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : Lp ℝ 2 P) :
    ∫ y : ℝ, y ∂((wassersteinLawOfLp P Z : ProbabilityMeasure ℝ) : Measure ℝ) =
      ∫ ω, Z ω ∂P := by
  rw [wassersteinLawOfLp_toMeasure]
  exact integral_map (Lp.aestronglyMeasurable Z).aemeasurable
    (f := fun y : ℝ ↦ y) measurable_id.aestronglyMeasurable

/-- **Positive example 1**: $F_{\mathrm{mean}}(\mu) = \frac{1}{2}(\int x\,d\mu)^2$ has linear
derivative $f(\mu, x) = (\int y\,d\mu)\,x$ on $\mathcal{P}_2(\mathbb{R})$. -/
theorem hasWassersteinLinearDeriv_wassersteinHalfMeanSq :
    HasWassersteinLinearDeriv wassersteinHalfMeanSq
      (fun μ x ↦ (∫ y : ℝ, y ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ)) * x) := by
  intro μ ν
  let Mμ := ((μ : ProbabilityMeasure ℝ) : Measure ℝ)
  let Mν := ((ν : ProbabilityMeasure ℝ) : Measure ℝ)
  let mμ := ∫ x : ℝ, x ∂Mμ; let mν := ∫ x : ℝ, x ∂Mν
  have hiμ := integrable_id_wassersteinReal μ; have hiν := integrable_id_wassersteinReal ν
  have hval_s : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∫ x : ℝ, (∫ y : ℝ, y
          ∂((wassersteinConvexComb s μ ν : ProbabilityMeasure ℝ) : Measure ℝ)) * x ∂Mν -
        ∫ x : ℝ, (∫ y : ℝ, y
          ∂((wassersteinConvexComb s μ ν : ProbabilityMeasure ℝ) : Measure ℝ)) * x ∂Mμ =
        ((1 - s) * mμ + s * mν) * (mν - mμ) := fun s hs ↦ by
    rw [integral_const_mul, integral_const_mul, integral_wassersteinConvexComb hs hiμ hiν]; ring
  have hcont_rhs : Continuous (fun s : ℝ ↦ ((1 - s) * mμ + s * mν) * (mν - mμ)) := by fun_prop
  have hII : IntervalIntegrable (fun s ↦
      ∫ x : ℝ, (∫ y : ℝ, y
          ∂((wassersteinConvexComb s μ ν : ProbabilityMeasure ℝ) : Measure ℝ)) * x ∂Mν -
        ∫ x : ℝ, (∫ y : ℝ, y
          ∂((wassersteinConvexComb s μ ν : ProbabilityMeasure ℝ) : Measure ℝ)) * x ∂Mμ)
      volume 0 1 :=
    (hcont_rhs.intervalIntegrable 0 1).congr fun s hs ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hs
      exact (hval_s s (Set.Ioc_subset_Icc_self hs)).symm
  refine ⟨fun s _ ↦ ⟨hiμ.const_mul _, hiν.const_mul _⟩, hII, ?_⟩
  have hcongr : ∫ s in (0 : ℝ)..1,
      (∫ x : ℝ, (∫ y : ℝ, y
          ∂((wassersteinConvexComb s μ ν : ProbabilityMeasure ℝ) : Measure ℝ)) * x ∂Mν -
        ∫ x : ℝ, (∫ y : ℝ, y
          ∂((wassersteinConvexComb s μ ν : ProbabilityMeasure ℝ) : Measure ℝ)) * x ∂Mμ) =
      ∫ s in (0 : ℝ)..1, ((1 - s) * mμ + s * mν) * (mν - mμ) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hs; exact hval_s s hs
  change wassersteinHalfMeanSq ν - wassersteinHalfMeanSq μ = _
  rw [hcongr]
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * ((1 - r) * mμ + r * mν) ^ 2)
        (((1 - s) * mμ + s * mν) * (mν - mμ)) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ (1 - r) * mμ + r * mν) (-mμ + mν) s := by
      have ha : HasDerivAt (fun r : ℝ ↦ (1 - r) * mμ) ((0 - 1) * mμ) s :=
        ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const mμ
      have hb : HasDerivAt (fun r : ℝ ↦ r * mν) (1 * mν) s := (hasDerivAt_id s).mul_const mν
      exact (ha.add hb).congr_deriv (by ring)
    exact (((h1.mul h1).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
      (.of_forall fun r ↦ by dsimp; ring)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont_rhs.intervalIntegrable 0 1)]
  dsimp [wassersteinHalfMeanSq, mμ, mν]; ring

/-- **Positive example 2**: the linear derivative of $F_{\mathrm{mean}}$ is Lasry–Lions monotone on
$\mathcal{P}_2(\mathbb{R})$. -/
theorem isLasryLionsMonotoneOnP2_wassersteinHalfMeanSq :
    IsLasryLionsMonotoneOnP2
      (fun μ (x : ℝ) ↦ (∫ y : ℝ, y ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ)) * x) := by
  intro μ ν
  have hiμ := integrable_id_wassersteinReal μ; have hiν := integrable_id_wassersteinReal ν
  let mμ := ∫ y : ℝ, y ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ)
  let mν := ∫ y : ℝ, y ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ)
  rw [show (fun x : ℝ ↦ mμ * x - mν * x) = fun x ↦ (mμ - mν) * x from funext fun _ ↦ by ring]
  refine ⟨hiμ.const_mul _, hiν.const_mul _, ?_⟩
  rw [integral_const_mul, integral_const_mul]
  change 0 ≤ (mμ - mν) * mμ - (mμ - mν) * mν
  linarith [sq_nonneg (mμ - mν)]

/-- **Positive example 3**: $F_{\mathrm{mean}}$ is both Lions differentiable with Lions gradient
$(\mu, x) \mapsto \int y\,d\mu(y)$ and displacement convex on every probability space
$(\Omega, P)$. -/
theorem isDisplacementConvex_wassersteinHalfMeanSq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    HasLionsDerivOnSpace P wassersteinHalfMeanSq
      (fun μ _ ↦ ∫ y : ℝ, y ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ)) ∧
    IsDisplacementConvex P wassersteinHalfMeanSq := by
  have hLions_all := hasLionsDerivOnSpace_of_hasWassersteinLinearDeriv P
    (Dxf := fun μ (_ : ℝ) ↦ ∫ y : ℝ, y ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ))
    hasWassersteinLinearDeriv_wassersteinHalfMeanSq
    ((continuous_mean_wassersteinReal.comp continuous_fst).mul continuous_snd)
    (fun m x ↦ by
      have hd := ((hasDerivAt_id x).const_mul
        (∫ y : ℝ, y ∂((m : ProbabilityMeasure ℝ) : Measure ℝ))).hasFDerivAt
      refine hd.congr_fderiv ?_
      ext; simp [innerSL_apply_apply, RCLike.inner_apply, mul_comm])
    (continuous_mean_wassersteinReal.comp continuous_fst)
    (fun R ↦ ⟨max 0 R + 1, fun m x hm ↦ by
      have habs := abs_integral_id_le_of_sq_integral_le hm
      rw [Real.norm_eq_abs]
      exact (habs.trans (by linarith [le_max_right 0 R])).trans
        (le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg x]))⟩)
  refine ⟨hLions_all.1,
    (isDisplacementConvex_iff_isDisplacementMonotone hLions_all.1).2 fun X Y ↦ ?_⟩
  refine ⟨(hLions_all.1 X).choose, (hLions_all.1 Y).choose, ?_⟩
  have hint_Z : ∀ Z : Lp ℝ 2 P, Integrable Z P :=
    fun Z ↦ ((Lp.memLp Z).mono_exponent one_le_two).integrable le_rfl
  simp only [integral_mean_wassersteinLawOfLp, RCLike.inner_apply, conj_trivial]
  have heq : (fun ω ↦ (X ω - Y ω) * (∫ ω', X ω' ∂P - ∫ ω', Y ω' ∂P)) =
      fun ω ↦ (∫ ω', X ω' ∂P - ∫ ω', Y ω' ∂P) * (X ω - Y ω) := funext fun _ ↦ mul_comm _ _
  rw [integral_congr_ae (.of_forall fun ω ↦ congrFun heq ω),
    integral_const_mul, integral_sub (hint_Z X) (hint_Z Y)]
  exact mul_self_nonneg _

/-- **Separating example 1**: $F_{\mathrm{var}}(\mu) = \frac{1}{2}\int x^2\,d\mu -
\frac{1}{2}(\int x\,d\mu)^2$ has linear derivative
$f_{\mathrm{var}}(\mu, x) = \frac{1}{2}x^2 - (\int y\,d\mu)\,x$ on $\mathcal{P}_2(\mathbb{R})$. -/
theorem hasWassersteinLinearDeriv_wassersteinHalfVar :
    HasWassersteinLinearDeriv wassersteinHalfVar
      (fun μ x ↦ (1 / 2 : ℝ) * x ^ 2 -
        (∫ y : ℝ, y ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ)) * x) := by
  have hsq : HasWassersteinLinearDeriv
      (fun μ : TauCeti.WassersteinSpace 2 ℝ ↦
        (1 / 2 : ℝ) * ∫ x : ℝ, x ^ 2 ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ))
      (fun _ x ↦ (1 / 2 : ℝ) * x ^ 2) := fun μ ν ↦
    ⟨fun _ _ ↦ ⟨(integrable_sq_wassersteinReal μ).const_mul _,
      (integrable_sq_wassersteinReal ν).const_mul _⟩, intervalIntegrable_const,
      by rw [intervalIntegral.integral_const, sub_zero, one_smul, integral_const_mul,
          integral_const_mul, ← mul_sub]⟩
  exact hsq.sub hasWassersteinLinearDeriv_wassersteinHalfMeanSq

/-- **Separating example 2**: $F_{\mathrm{var}}$ is Lions differentiable with Lions gradient
$(\mu, x) \mapsto x - \int y\,d\mu(y)$ and is displacement convex on every probability space
$(\Omega, P)$. -/
theorem isDisplacementConvex_wassersteinHalfVar {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    HasLionsDerivOnSpace P wassersteinHalfVar
      (fun μ x ↦ x - ∫ y : ℝ, y ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ)) ∧
    IsDisplacementConvex P wassersteinHalfVar := by
  have hLions_all := hasLionsDerivOnSpace_of_hasWassersteinLinearDeriv P
    (Dxf := fun μ (x : ℝ) ↦ x - ∫ y : ℝ, y ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ))
    hasWassersteinLinearDeriv_wassersteinHalfVar
    ((continuous_const.mul (continuous_snd.pow 2)).sub
      ((continuous_mean_wassersteinReal.comp continuous_fst).mul continuous_snd))
    (fun m x ↦ by
      have hd1 : HasFDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2)
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) x) x := by
        have h := (((hasDerivAt_id x).mul (hasDerivAt_id x)).const_mul
          (1 / 2 : ℝ)).congr_of_eventuallyEq (f₁ := fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2)
          (.of_forall fun y ↦ by dsimp; ring)
        exact (h.congr_deriv (by dsimp; ring)).hasFDerivAt
      have hd2 := ((hasDerivAt_id x).const_mul
        (∫ y : ℝ, y ∂((m : ProbabilityMeasure ℝ) : Measure ℝ))).hasFDerivAt
      refine (hd1.sub hd2).congr_fderiv ?_
      ext; simp [innerSL_apply_apply, RCLike.inner_apply])
    (continuous_snd.sub (continuous_mean_wassersteinReal.comp continuous_fst))
    (fun R ↦ ⟨max 0 R + 2, fun m x hm ↦ by
      have habs := abs_integral_id_le_of_sq_integral_le hm
      have htri : ‖x - ∫ y : ℝ, y ∂((m : ProbabilityMeasure ℝ) : Measure ℝ)‖ ≤ ‖x‖ + (R + 1) :=
        (norm_sub_le _ _).trans (add_le_add_right (by rwa [Real.norm_eq_abs]) _)
      nlinarith [le_max_left 0 R, le_max_right 0 R, norm_nonneg x]⟩)
  refine ⟨hLions_all.1,
    (isDisplacementConvex_iff_isDisplacementMonotone hLions_all.1).2 fun X Y ↦ ?_⟩
  refine ⟨(hLions_all.1 X).choose, (hLions_all.1 Y).choose, ?_⟩
  let W : Lp ℝ 2 P := X - Y
  have hW_int : Integrable W P := ((Lp.memLp W).mono_exponent one_le_two).integrable le_rfl
  have hW_sq : Integrable (fun ω ↦ (W ω) ^ 2) P := by simpa using (Lp.memLp W).integrable_sq
  let mW : ℝ := ∫ ω, W ω ∂P
  have hae : (fun ω ↦ ⟪(X ω - ∫ y : ℝ, y
        ∂((wassersteinLawOfLp P X : ProbabilityMeasure ℝ) : Measure ℝ)) -
      (Y ω - ∫ y : ℝ, y
        ∂((wassersteinLawOfLp P Y : ProbabilityMeasure ℝ) : Measure ℝ)),
      X ω - Y ω⟫) =ᵐ[P]
      (fun ω ↦ ((W ω - mW) ^ 2 + mW * W ω) - mW ^ 2) := by
    have hm_sub : ∫ ω, X ω ∂P - ∫ ω, Y ω ∂P = mW := by
      dsimp [mW, W]
      rw [← integral_sub (((Lp.memLp X).mono_exponent one_le_two).integrable le_rfl)
        (((Lp.memLp Y).mono_exponent one_le_two).integrable le_rfl)]
      exact integral_congr_ae (Lp.coeFn_sub X Y).symm
    filter_upwards [Lp.coeFn_sub X Y] with ω hω
    simp only [integral_mean_wassersteinLawOfLp, RCLike.inner_apply, conj_trivial]
    have hXsubY : X ω - Y ω = W ω := hω.symm
    have hlin : (X ω - ∫ ω', X ω' ∂P) - (Y ω - ∫ ω', Y ω' ∂P) = W ω - mW := by
      rw [← hm_sub, ← hXsubY]; ring
    rw [hlin, hXsubY]; ring
  have hsub_sq : Integrable (fun ω ↦ (W ω - mW) ^ 2) P := by
    rw [show (fun ω ↦ (W ω - mW) ^ 2) = fun ω ↦ (W ω) ^ 2 - 2 * mW * W ω + mW ^ 2 from
      funext fun _ ↦ by ring]
    exact (hW_sq.sub (hW_int.const_mul _)).add (integrable_const _)
  have hint_tot := integral_sub (f := fun ω ↦ (W ω - mW) ^ 2 + mW * W ω)
    (g := fun _ ↦ mW ^ 2) (hsub_sq.add (hW_int.const_mul mW)) (integrable_const _)
  have hint_add := integral_add (f := fun ω ↦ (W ω - mW) ^ 2) (g := fun ω ↦ mW * W ω)
    hsub_sq (hW_int.const_mul mW)
  rw [integral_congr_ae hae, hint_tot, hint_add, integral_const_mul, integral_const, smul_eq_mul,
    measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
  have h0 : 0 ≤ ∫ ω, (W ω - mW) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  dsimp [mW] at *; nlinarith

/-- **Separating counterexample 3**: the linear derivative $f_{\mathrm{var}}$ of
$F_{\mathrm{var}}$ is **not** Lasry–Lions monotone on $\mathcal{P}_2(\mathbb{R})$. -/
theorem not_isLasryLionsMonotoneOnP2_wassersteinHalfVar :
    ¬ IsLasryLionsMonotoneOnP2
      (fun μ (x : ℝ) ↦ (1 / 2 : ℝ) * x ^ 2 -
        (∫ y : ℝ, y ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ)) * x) := by
  intro hmono
  let δ0 := wassersteinDirac (0 : ℝ)
  let δ2 := wassersteinDirac (2 : ℝ)
  have h := hmono.integral_sub_nonneg δ0 δ2
  dsimp only [δ0, δ2] at h
  rw [wassersteinDirac_toMeasure, wassersteinDirac_toMeasure,
    integral_dirac, integral_dirac, integral_dirac, integral_dirac] at h
  norm_num at h

/-- **Negative counterexample 4**: $-F_{\mathrm{mean}}$ is **not** displacement convex on any
probability space $(\Omega, P)$. -/
theorem not_isDisplacementConvex_neg_wassersteinHalfMeanSq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    ¬ IsDisplacementConvex P (fun μ ↦ -wassersteinHalfMeanSq μ) := by
  intro hconv
  have hLions_neg := (isDisplacementConvex_wassersteinHalfMeanSq P).1.neg
  have hmono := (isDisplacementConvex_iff_isDisplacementMonotone hLions_neg).1 hconv
  let X : Lp ℝ 2 P := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  have h := hmono.integral_inner_nonneg X 0
  have hX_law : wassersteinLawOfLp P X = wassersteinDirac (1 : ℝ) := by
    rw [wassersteinLawOfLp_toLp, wassersteinLaw_dirac]
  have h0_law : wassersteinLawOfLp P (0 : Lp ℝ 2 P) = wassersteinDirac (0 : ℝ) := by
    have h0_eq : (0 : Lp ℝ 2 P) = (memLp_const (0 : ℝ)).toLp (fun _ ↦ 0) := by
      rw [Lp.ext_iff]
      filter_upwards [Lp.coeFn_zero ℝ 2 P, (memLp_const (0 : ℝ)).coeFn_toLp] with ω h1 h2
      rw [h1, h2, Pi.zero_apply]
    rw [h0_eq, wassersteinLawOfLp_toLp, wassersteinLaw_dirac]
  have hae : (fun ω ↦ ⟪-(∫ y : ℝ, y ∂((wassersteinLawOfLp P X :
        ProbabilityMeasure ℝ) : Measure ℝ)) -
      -(∫ y : ℝ, y ∂((wassersteinLawOfLp P (0 : Lp ℝ 2 P) :
        ProbabilityMeasure ℝ) : Measure ℝ)), X ω - (0 : Lp ℝ 2 P) ω⟫) =ᵐ[P]
      (fun _ ↦ (-1 : ℝ)) := by
    filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp, Lp.coeFn_zero ℝ 2 P] with ω hXω h0ω
    rw [hX_law, h0_law, wassersteinDirac_toMeasure,
      wassersteinDirac_toMeasure, integral_dirac, integral_dirac,
      hXω, h0ω, Pi.zero_apply]
    simp [RCLike.inner_apply]
  rw [integral_congr_ae hae, integral_const, smul_eq_mul, measureReal_def, measure_univ,
    ENNReal.toReal_one, one_mul] at h
  linarith

end Examples

end PaperLib.MeasureTheory
