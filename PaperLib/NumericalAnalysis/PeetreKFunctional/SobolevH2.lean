module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Restriction
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The `(L^2, H^2)` Peetre `K`-Functional

Frobenius/Hilbert–Schmidt `H^2` seminorm and squared `(L^2, H^2)` Peetre `K`-functional on open
subsets of `ℝ^d`, together with `1`-Lipschitz continuity, constant-shift invariance, subdomain
monotonicity, and homothety/dilation scaling under standard Lean axioms.

## Main declarations

- `MeasureTheory.sobolevH2SeminormSq`, `MeasureTheory.sobolevH2Seminorm`,
  `MeasureTheory.norm_iteratedGradient_le_sobolevH2Seminorm`,
  `MeasureTheory.sobolevH2Seminorm_le_sqrt_mul_norm_iteratedGradient`,
  `MeasureTheory.sobolevH2Seminorm_const_eq_zero`,
  `MeasureTheory.exists_wkp_value_eq_const_of_isBounded`.
- `MeasureTheory.sobolevH2KFunctionalSq`, `MeasureTheory.sobolevH2KFunctional`,
  `MeasureTheory.sobolevH2KFunctionalSq_le`, `MeasureTheory.le_sobolevH2KFunctionalSq_iff`,
  `MeasureTheory.abs_sobolevH2KFunctional_sub_le`,
  `MeasureTheory.sobolevH2KFunctionalSq_sub_const`,
  `MeasureTheory.sobolevH2KFunctionalSq_restrict_le`,
  `MeasureTheory.sobolevH2KFunctionalSq_dilate`.

## Source correspondence (`SobolevH2.tex`)

- `\label{def:peetre-sobolev-h2-seminorm}`, `\label{prop:peetre-sobolev-h2-seminorm-props}`,
  `\label{def:peetre-sobolev-h2-kfunctional}`,
  `\label{prop:peetre-sobolev-h2-kfunctional-props}`.
- Classical references: J. Peetre (1968); J. Bergh and J. Löfström, *Interpolation Spaces*
  (Springer, 1976); F. A. Bornemann and H. Yserentant, *Numer. Math.* 64 (1993), 455–476.
-/

public section

open Filter Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Pointwise Topology

namespace MeasureTheory

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

section SeminormAndKFunctional

/-- Squared Frobenius/Hilbert–Schmidt `H^2` seminorm on an open set `Ω ⊆ ℝ^d`. -/
noncomputable def sobolevH2SeminormSq {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (g : TauCeti.Wkp volume Ω 2 2) : ℝ :=
  ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
    ∑ i : Fin d, ∑ j : Fin d,
      ⟪TauCeti.Wkp.iteratedGradient 1 g x (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ ^ 2

theorem sobolevH2SeminormSq_def {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (g : TauCeti.Wkp volume Ω 2 2) :
    sobolevH2SeminormSq Ω g =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ∑ i : Fin d, ∑ j : Fin d,
          ⟪TauCeti.Wkp.iteratedGradient 1 g x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ ^ 2 := by rfl

/-- Frobenius/Hilbert–Schmidt `H^2` seminorm `|g|_{H^2(Ω)}`. -/
noncomputable def sobolevH2Seminorm {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (g : TauCeti.Wkp volume Ω 2 2) : ℝ :=
  Real.sqrt (sobolevH2SeminormSq Ω g)

theorem sobolevH2Seminorm_def {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (g : TauCeti.Wkp volume Ω 2 2) :
    sobolevH2Seminorm Ω g = Real.sqrt (sobolevH2SeminormSq Ω g) := by rfl

private noncomputable def hessianEntryCLM (d : ℕ) :
    TauCeti.IteratedGradient (Euc d) 1 →L[ℝ] EuclideanSpace ℝ (Fin d × Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ WithLp.toLp 2 fun p : Fin d × Fin d ↦
        ⟪A (EuclideanSpace.single p.1 1), EuclideanSpace.single p.2 1⟫_ℝ
      map_add' := fun A B ↦ by ext p; simp [inner_add_left]
      map_smul' := fun c A ↦ by ext p; simp [inner_smul_left] }

private lemma norm_hessianEntryCLM_sq {d : ℕ} (A : TauCeti.IteratedGradient (Euc d) 1) :
    ‖hessianEntryCLM d A‖ ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d,
        ⟪A (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  change ‖⟪A (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ‖ ^ 2 = _
  rw [Real.norm_eq_abs, sq_abs]

private lemma sobolevH2SeminormSq_eq_norm_sq {d : ℕ}
    (Ω : Opens (Euc d)) (g : TauCeti.Wkp volume Ω 2 2) :
    sobolevH2SeminormSq Ω g =
      ‖(hessianEntryCLM d).compLpL 2 (volume.restrict (Ω : Set (Euc d)))
        (TauCeti.Wkp.iteratedGradient 1 g)‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq, sobolevH2SeminormSq_def]
  refine integral_congr_ae ?_
  filter_upwards [(hessianEntryCLM d).coeFn_compLpL (p := 2)
    (μ := volume.restrict (Ω : Set (Euc d))) (TauCeti.Wkp.iteratedGradient 1 g)] with x hx
  rw [hx, norm_hessianEntryCLM_sq]

private lemma sobolevH2Seminorm_eq_norm {d : ℕ}
    (Ω : Opens (Euc d)) (g : TauCeti.Wkp volume Ω 2 2) :
    sobolevH2Seminorm Ω g =
      ‖(hessianEntryCLM d).compLpL 2 (volume.restrict (Ω : Set (Euc d)))
        (TauCeti.Wkp.iteratedGradient 1 g)‖ := by
  rw [sobolevH2Seminorm_def, sobolevH2SeminormSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Nonnegativity of the squared `H^2` seminorm. -/
theorem sobolevH2SeminormSq_nonneg {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (g : TauCeti.Wkp volume Ω 2 2) :
    0 ≤ sobolevH2SeminormSq Ω g := by
  rw [sobolevH2SeminormSq_eq_norm_sq]; positivity

/-- Nonnegativity of the `H^2` seminorm. -/
theorem sobolevH2Seminorm_nonneg {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (g : TauCeti.Wkp volume Ω 2 2) :
    0 ≤ sobolevH2Seminorm Ω g := Real.sqrt_nonneg _

@[simp, grind =]
theorem sobolevH2Seminorm_sq {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (g : TauCeti.Wkp volume Ω 2 2) :
    sobolevH2Seminorm Ω g ^ 2 = sobolevH2SeminormSq Ω g :=
  Real.sq_sqrt (sobolevH2SeminormSq_nonneg Ω g)

@[simp, grind =]
theorem sobolevH2SeminormSq_zero {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    sobolevH2SeminormSq Ω 0 = 0 := by
  rw [sobolevH2SeminormSq_eq_norm_sq, ← TauCeti.Wkp.iteratedGradientL_apply, map_zero, map_zero,
    norm_zero, sq, mul_zero]

@[simp, grind =]
theorem sobolevH2Seminorm_zero {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    sobolevH2Seminorm Ω 0 = 0 := by simp [sobolevH2Seminorm_def]

@[grind =]
theorem sobolevH2SeminormSq_smul {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (c : ℝ) (g : TauCeti.Wkp volume Ω 2 2) :
    sobolevH2SeminormSq Ω (c • g) = c ^ 2 * sobolevH2SeminormSq Ω g := by
  rw [sobolevH2SeminormSq_eq_norm_sq, sobolevH2SeminormSq_eq_norm_sq,
    ← TauCeti.Wkp.iteratedGradientL_apply, map_smul, map_smul, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, TauCeti.Wkp.iteratedGradientL_apply]

@[grind =]
theorem sobolevH2Seminorm_smul {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (c : ℝ) (g : TauCeti.Wkp volume Ω 2 2) :
    sobolevH2Seminorm Ω (c • g) = |c| * sobolevH2Seminorm Ω g := by
  rw [sobolevH2Seminorm_eq_norm, sobolevH2Seminorm_eq_norm,
    ← TauCeti.Wkp.iteratedGradientL_apply, map_smul, map_smul, norm_smul, Real.norm_eq_abs,
    TauCeti.Wkp.iteratedGradientL_apply]

/-- Triangle inequality for the Frobenius `H^2` seminorm. -/
theorem sobolevH2Seminorm_add_le {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (g₁ g₂ : TauCeti.Wkp volume Ω 2 2) :
    sobolevH2Seminorm Ω (g₁ + g₂) ≤ sobolevH2Seminorm Ω g₁ + sobolevH2Seminorm Ω g₂ := by
  rw [sobolevH2Seminorm_eq_norm, sobolevH2Seminorm_eq_norm, sobolevH2Seminorm_eq_norm,
    ← TauCeti.Wkp.iteratedGradientL_apply, map_add, map_add,
    TauCeti.Wkp.iteratedGradientL_apply, TauCeti.Wkp.iteratedGradientL_apply]
  exact norm_add_le _ _

/-- Any `W^{2,2}(Ω)` function that is almost everywhere constant has zero `H^2` seminorm. -/
theorem sobolevH2Seminorm_const_eq_zero {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {g : TauCeti.Wkp volume Ω 2 2} (c : ℝ)
    (hg : (TauCeti.Wkp.value 2 g : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω]
      fun _ ↦ c) :
    sobolevH2Seminorm Ω g = 0 := by
  have hchain : TauCeti.iteratedGradientChain (fun _ : Euc d ↦ c) 1 = 0 := by
    ext x v; simp [TauCeti.iteratedGradientChain_succ, TauCeti.iteratedGradientChain_zero]
  have hD := TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 g contDiffOn_const hg
  rw [hchain] at hD
  have hzero : TauCeti.Wkp.iteratedGradient 1 g = 0 :=
    Lp.ext (hD.trans (Lp.coeFn_zero _ _ _).symm)
  rw [sobolevH2Seminorm_eq_norm, hzero, map_zero, norm_zero]

private noncomputable def wkpConst {d : ℕ} (Ω : Opens (Euc d))
    [IsFiniteMeasure (volume.restrict (Ω : Set (Euc d)))] (c : ℝ) :
    TauCeti.Wkp volume Ω 2 2 :=
  let u₁ : TauCeti.Wkp volume Ω 2 1 := (TauCeti.W1p.const c : TauCeti.W1p volume Ω 2)
  TauCeti.Wkp.mk 0 u₁ 0 <| by
    have h0 : TauCeti.HasWeakFDerivOn volume Ω (0 : Euc d → Euc d) 0 :=
      TauCeti.hasWeakFDerivOn_zero
    have hgrad : TauCeti.Wkp.iteratedGradient 0 u₁ = 0 :=
      (TauCeti.Wkp.iteratedGradient_zero u₁).trans (TauCeti.W1p.gradient_const c)
    have hu : (TauCeti.Wkp.iteratedGradient 0 u₁ : Euc d → Euc d) =ᵐ[volume.restrict Ω] 0 := by
      rw [hgrad]; exact Lp.coeFn_zero _ _ _
    exact (h0.congr_ae hu.symm).congr_ae_deriv (Lp.coeFn_zero _ _ _).symm

private lemma value_wkpConst {d : ℕ} (Ω : Opens (Euc d))
    [IsFiniteMeasure (volume.restrict (Ω : Set (Euc d)))] (c : ℝ) :
    TauCeti.Wkp.value 2 (wkpConst Ω c) =
      Lp.const 2 (volume.restrict (Ω : Set (Euc d))) c :=
  (TauCeti.Wkp.value_mk 0 _ _ _).trans <|
    (TauCeti.Wkp.value_one _).trans (TauCeti.W1p.value_const c)

private lemma iteratedGradient_wkpConst {d : ℕ} (Ω : Opens (Euc d))
    [IsFiniteMeasure (volume.restrict (Ω : Set (Euc d)))] (c : ℝ) :
    TauCeti.Wkp.iteratedGradient 1 (wkpConst Ω c) = 0 :=
  TauCeti.Wkp.iteratedGradient_mk 0 _ _ _

/-- On a bounded open set `Ω ⊆ ℝ^d`, every constant `c` lifts to `W^{2,2}(Ω)` with zero
`H^2` seminorm. -/
theorem exists_wkp_value_eq_const_of_isBounded {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (c : ℝ) :
    ∃ g : TauCeti.Wkp volume Ω 2 2,
      (TauCeti.Wkp.value 2 g : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω]
        (fun _ ↦ c) ∧
      TauCeti.Wkp.iteratedGradient 1 g = 0 ∧
      sobolevH2Seminorm Ω g = 0 := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Euc d))) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  refine ⟨wkpConst Ω c, ?_, iteratedGradient_wkpConst Ω c, ?_⟩
  · rw [value_wkpConst]; exact Lp.coeFn_const 2 (volume.restrict (Ω : Set (Euc d))) c
  · rw [sobolevH2Seminorm_eq_norm, iteratedGradient_wkpConst, map_zero, norm_zero]

private lemma opNorm_le_norm_hessianEntryCLM {d : ℕ} (A : TauCeti.IteratedGradient (Euc d) 1) :
    ‖A‖ ≤ ‖hessianEntryCLM d A‖ := by
  let A' : Euc d →L[ℝ] Euc d := A
  change ‖A'‖ ≤ ‖hessianEntryCLM d A‖
  refine ContinuousLinearMap.opNorm_le_bound A' (norm_nonneg _) fun v ↦ ?_
  let hb := EuclideanSpace.basisFun (Fin d) ℝ
  have hv_expand : A' v = ∑ i : Fin d, ⟪hb i, v⟫_ℝ • A' (hb i) := by
    conv_lhs => rw [← hb.sum_repr' v]
    simp [map_sum, map_smul]
  have hnorm : ‖A' v‖ ^ 2 ≤ ‖hessianEntryCLM d A‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [← hb.sum_sq_inner_right (A' v), ← hb.sum_sq_inner_right v]
    have hstep (j : Fin d) :
        ⟪hb j, A' v⟫_ℝ ^ 2 ≤
          (∑ i : Fin d, ⟪hb i, v⟫_ℝ ^ 2) * ∑ i : Fin d, ⟪A' (hb i), hb j⟫_ℝ ^ 2 := by
      have hlin : ⟪hb j, A' v⟫_ℝ = ∑ i : Fin d, ⟪hb i, v⟫_ℝ * ⟪A' (hb i), hb j⟫_ℝ := by
        rw [real_inner_comm, hv_expand, sum_inner]
        exact Finset.sum_congr rfl fun i _ ↦ real_inner_smul_left _ _ _
      rw [hlin]; exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    calc
      ∑ j : Fin d, ⟪hb j, A' v⟫_ℝ ^ 2
        ≤ ∑ j : Fin d, (∑ i : Fin d, ⟪hb i, v⟫_ℝ ^ 2) *
            ∑ i : Fin d, ⟪A' (hb i), hb j⟫_ℝ ^ 2 := Finset.sum_le_sum fun j _ ↦ hstep j
      _ = (∑ i : Fin d, ∑ j : Fin d, ⟪A' (hb i), hb j⟫_ℝ ^ 2) *
            ∑ i : Fin d, ⟪hb i, v⟫_ℝ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm, mul_comm]
      _ = ‖hessianEntryCLM d A‖ ^ 2 * ∑ i : Fin d, ⟪hb i, v⟫_ℝ ^ 2 := by
          rw [norm_hessianEntryCLM_sq]; congr 1
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp [hb, A', EuclideanSpace.basisFun_apply]
  nlinarith [norm_nonneg (A' v), mul_nonneg (norm_nonneg (hessianEntryCLM d A)) (norm_nonneg v),
    mul_pow ‖hessianEntryCLM d A‖ ‖v‖ 2]

private lemma norm_hessianEntryCLM_le_sqrt_mul_opNorm {d : ℕ}
    (A : TauCeti.IteratedGradient (Euc d) 1) :
    ‖hessianEntryCLM d A‖ ≤ Real.sqrt d * ‖A‖ := by
  let A' : Euc d →L[ℝ] Euc d := A
  let hb := EuclideanSpace.basisFun (Fin d) ℝ
  have hsq : ‖hessianEntryCLM d A‖ ^ 2 ≤ (Real.sqrt d * ‖A'‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), norm_hessianEntryCLM_sq]
    have hcol (i : Fin d) :
        ∑ j : Fin d, ⟪A' (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ ^ 2 ≤
          ‖A'‖ ^ 2 := by
      have h1 : ∑ j : Fin d, ⟪A' (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ ^ 2 =
          ‖A' (hb i)‖ ^ 2 := by
        rw [← hb.sum_sq_inner_right (A' (hb i))]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [real_inner_comm]; simp [hb, EuclideanSpace.basisFun_apply]
      rw [h1]
      have h2 : ‖A' (hb i)‖ ≤ ‖A'‖ := by simpa [hb.orthonormal.1 i] using A'.le_opNorm (hb i)
      nlinarith [norm_nonneg (A' (hb i)), norm_nonneg A']
    calc
      ∑ i : Fin d, ∑ j : Fin d,
          ⟪A (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ ^ 2
        ≤ ∑ _i : Fin d, ‖A'‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hcol i
      _ = (d : ℝ) * ‖A'‖ ^ 2 := by simp
  have hnn : 0 ≤ Real.sqrt d * ‖A'‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  change ‖hessianEntryCLM d A‖ ≤ Real.sqrt d * ‖A'‖
  nlinarith [norm_nonneg (hessianEntryCLM d A)]

/-- The `L^2` operator-norm of the weak Hessian is bounded above by `sobolevH2Seminorm`. -/
theorem norm_iteratedGradient_le_sobolevH2Seminorm {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (g : TauCeti.Wkp volume Ω 2 2) :
    ‖TauCeti.Wkp.iteratedGradient 1 g‖ ≤ sobolevH2Seminorm Ω g := by
  rw [sobolevH2Seminorm_eq_norm, Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
    (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
  filter_upwards [(hessianEntryCLM d).coeFn_compLpL (p := 2)
    (μ := volume.restrict (Ω : Set (Euc d))) (TauCeti.Wkp.iteratedGradient 1 g)] with x hx
  rw [hx]; exact opNorm_le_norm_hessianEntryCLM _

/-- The Frobenius `H^2` seminorm is at most `√d` times `‖TauCeti.Wkp.iteratedGradient 1 g‖`. -/
theorem sobolevH2Seminorm_le_sqrt_mul_norm_iteratedGradient {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (g : TauCeti.Wkp volume Ω 2 2) :
    sobolevH2Seminorm Ω g ≤ Real.sqrt d * ‖TauCeti.Wkp.iteratedGradient 1 g‖ := by
  have hnorm_smul : Real.sqrt d * ‖TauCeti.Wkp.iteratedGradient 1 g‖ =
      ‖(Real.sqrt d : ℝ) • TauCeti.Wkp.iteratedGradient 1 g‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg d)]
  rw [hnorm_smul, sobolevH2Seminorm_eq_norm, Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
    (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
  filter_upwards [(hessianEntryCLM d).coeFn_compLpL (p := 2)
    (μ := volume.restrict (Ω : Set (Euc d))) (TauCeti.Wkp.iteratedGradient 1 g),
    Lp.coeFn_smul (Real.sqrt d) (TauCeti.Wkp.iteratedGradient 1 g)] with x hx hsm
  rw [hx, hsm, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg d)]
  exact norm_hessianEntryCLM_le_sqrt_mul_opNorm _

/-- Squared `(L^2(Ω), H^2(Ω))` Peetre `K`-functional. -/
noncomputable def sobolevH2KFunctionalSq {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) : ℝ :=
  sInf ((fun g : TauCeti.Wkp volume Ω 2 2 ↦
    ‖w - TauCeti.Wkp.value 2 g‖ ^ 2 + t ^ 2 * sobolevH2SeminormSq Ω g) '' Set.univ)

theorem sobolevH2KFunctionalSq_def {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    sobolevH2KFunctionalSq Ω t w =
      sInf ((fun g : TauCeti.Wkp volume Ω 2 2 ↦
        ‖w - TauCeti.Wkp.value 2 g‖ ^ 2 + t ^ 2 * sobolevH2SeminormSq Ω g) '' Set.univ) := by rfl

/-- Unsquared `(L^2(Ω), H^2(Ω))` Peetre `K`-functional `K(t, w; Ω)`. -/
noncomputable def sobolevH2KFunctional {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) : ℝ :=
  Real.sqrt (sobolevH2KFunctionalSq Ω t w)

theorem sobolevH2KFunctional_def {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    sobolevH2KFunctional Ω t w = Real.sqrt (sobolevH2KFunctionalSq Ω t w) := by rfl

private lemma bddBelow_sobolevH2KFunctionalSq_set {d : ℕ}
    (Ω : Opens (Euc d)) (t : ℝ) (w : Lp ℝ 2 (volume.restrict (Ω : Set (Euc d)))) :
    BddBelow ((fun g : TauCeti.Wkp volume Ω 2 2 ↦
      ‖w - TauCeti.Wkp.value 2 g‖ ^ 2 + t ^ 2 * sobolevH2SeminormSq Ω g) '' Set.univ) := by
  refine ⟨0, ?_⟩; rintro _ ⟨g, -, rfl⟩
  exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sobolevH2SeminormSq_nonneg Ω g))

/-- Upper bound on `sobolevH2KFunctionalSq` from any trial function `g ∈ W^{2,2}(Ω)`. -/
theorem sobolevH2KFunctionalSq_le {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g : TauCeti.Wkp volume Ω 2 2) :
    sobolevH2KFunctionalSq Ω t w ≤
      ‖w - TauCeti.Wkp.value 2 g‖ ^ 2 + t ^ 2 * sobolevH2SeminormSq Ω g :=
  csInf_le (bddBelow_sobolevH2KFunctionalSq_set Ω t w) ⟨g, trivial, rfl⟩

/-- Universal lower-bound characterization of `sobolevH2KFunctionalSq`. -/
theorem le_sobolevH2KFunctionalSq_iff {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {t B : ℝ}
    {w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))} :
    B ≤ sobolevH2KFunctionalSq Ω t w ↔
      ∀ g : TauCeti.Wkp volume Ω 2 2,
        B ≤ ‖w - TauCeti.Wkp.value 2 g‖ ^ 2 + t ^ 2 * sobolevH2SeminormSq Ω g := by
  rw [sobolevH2KFunctionalSq_def,
    le_csInf_iff (bddBelow_sobolevH2KFunctionalSq_set Ω t w) (Set.univ_nonempty.image _)]
  constructor
  · exact fun h g ↦ h _ ⟨g, trivial, rfl⟩
  · rintro h _ ⟨g, -, rfl⟩; exact h g

/-- Nonnegativity of the squared Peetre `K`-functional. -/
theorem sobolevH2KFunctionalSq_nonneg {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    0 ≤ sobolevH2KFunctionalSq Ω t w :=
  le_sobolevH2KFunctionalSq_iff.mpr fun g ↦
    add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sobolevH2SeminormSq_nonneg Ω g))

/-- Nonnegativity of the Peetre `K`-functional. -/
theorem sobolevH2KFunctional_nonneg {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    0 ≤ sobolevH2KFunctional Ω t w := Real.sqrt_nonneg _

@[simp, grind =]
theorem sobolevH2KFunctional_sq {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    sobolevH2KFunctional Ω t w ^ 2 = sobolevH2KFunctionalSq Ω t w :=
  Real.sq_sqrt (sobolevH2KFunctionalSq_nonneg Ω t w)

/-- Choosing `g = 0` bounds `K(t, w; Ω)^2` by `‖w‖_{L^2(Ω)}^2`. -/
theorem sobolevH2KFunctionalSq_le_norm_sq {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    sobolevH2KFunctionalSq Ω t w ≤ ‖w‖ ^ 2 := by
  have h := sobolevH2KFunctionalSq_le Ω t w 0
  rwa [← TauCeti.Wkp.valueL_apply, map_zero, sub_zero, sobolevH2SeminormSq_zero, mul_zero,
    add_zero] at h

/-- Choosing `g = 0` bounds `K(t, w; Ω)` by `‖w‖_{L^2(Ω)}`. -/
theorem sobolevH2KFunctional_le_norm {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    sobolevH2KFunctional Ω t w ≤ ‖w‖ := by
  rw [sobolevH2KFunctional_def, ← Real.sqrt_sq (norm_nonneg w)]
  exact Real.sqrt_le_sqrt (sobolevH2KFunctionalSq_le_norm_sq Ω t w)

@[simp, grind =]
theorem sobolevH2KFunctionalSq_zero {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    sobolevH2KFunctionalSq Ω t 0 = 0 :=
  le_antisymm (by simpa using sobolevH2KFunctionalSq_le_norm_sq Ω t 0)
    (sobolevH2KFunctionalSq_nonneg Ω t 0)

@[simp, grind =]
theorem sobolevH2KFunctional_zero {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    sobolevH2KFunctional Ω t 0 = 0 := by simp [sobolevH2KFunctional_def]

/-- Monotonicity of `K(t, w; Ω)^2` in the scale parameter `0 ≤ s ≤ t`. -/
theorem sobolevH2KFunctionalSq_mono_t {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    sobolevH2KFunctionalSq Ω s w ≤ sobolevH2KFunctionalSq Ω t w := by
  refine le_sobolevH2KFunctionalSq_iff.mpr fun g ↦ ?_
  have hle := sobolevH2KFunctionalSq_le Ω s w g
  have hsq : s ^ 2 ≤ t ^ 2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right hsq (sobolevH2SeminormSq_nonneg Ω g)]

/-- Monotonicity of `K(t, w; Ω)` in the scale parameter `0 ≤ s ≤ t`. -/
theorem sobolevH2KFunctional_mono_t {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    sobolevH2KFunctional Ω s w ≤ sobolevH2KFunctional Ω t w :=
  Real.sqrt_le_sqrt (sobolevH2KFunctionalSq_mono_t Ω hs hst w)

private lemma sobolevH2KFunctional_le_add_norm_sub {d : ℕ}
    (Ω : Opens (Euc d)) (t : ℝ) (w₁ w₂ : Lp ℝ 2 (volume.restrict (Ω : Set (Euc d)))) :
    sobolevH2KFunctional Ω t w₁ ≤ sobolevH2KFunctional Ω t w₂ + ‖w₁ - w₂‖ := by
  by_cases hle : sobolevH2KFunctional Ω t w₁ - ‖w₁ - w₂‖ ≤ 0
  · linarith [sobolevH2KFunctional_nonneg Ω t w₂]
  · push Not at hle
    have hsq : (sobolevH2KFunctional Ω t w₁ - ‖w₁ - w₂‖) ^ 2 ≤
        sobolevH2KFunctionalSq Ω t w₂ := by
      refine le_sobolevH2KFunctionalSq_iff.mpr fun g ↦ ?_
      let A := ‖w₂ - TauCeti.Wkp.value 2 g‖
      let B := sobolevH2SeminormSq Ω g
      have hA0 : 0 ≤ A := norm_nonneg _
      have hB : 0 ≤ t ^ 2 * B := mul_nonneg (sq_nonneg t) (sobolevH2SeminormSq_nonneg Ω g)
      have htri : ‖w₁ - TauCeti.Wkp.value 2 g‖ ≤ ‖w₁ - w₂‖ + A := by
        simpa [sub_add_sub_cancel] using norm_add_le (w₁ - w₂) (w₂ - TauCeti.Wkp.value 2 g)
      have hK1 : sobolevH2KFunctional Ω t w₁ ≤ Real.sqrt ((‖w₁ - w₂‖ + A) ^ 2 + t ^ 2 * B) := by
        rw [sobolevH2KFunctional_def]
        refine Real.sqrt_le_sqrt ((sobolevH2KFunctionalSq_le Ω t w₁ g).trans ?_)
        nlinarith [norm_nonneg (w₁ - TauCeti.Wkp.value 2 g)]
      have hA_le : A ≤ Real.sqrt (A ^ 2 + t ^ 2 * B) :=
        (Real.sqrt_sq hA0).symm.trans_le (Real.sqrt_le_sqrt (le_add_of_nonneg_right hB))
      have hsqrt_tri : Real.sqrt ((‖w₁ - w₂‖ + A) ^ 2 + t ^ 2 * B) ≤
          ‖w₁ - w₂‖ + Real.sqrt (A ^ 2 + t ^ 2 * B) := by
        have hrhs : 0 ≤ ‖w₁ - w₂‖ + Real.sqrt (A ^ 2 + t ^ 2 * B) := by positivity
        rw [← Real.sqrt_sq hrhs]
        refine Real.sqrt_le_sqrt ?_
        have hsq_rhs : Real.sqrt (A ^ 2 + t ^ 2 * B) ^ 2 = A ^ 2 + t ^ 2 * B :=
          Real.sq_sqrt (by positivity)
        nlinarith [norm_nonneg (w₁ - w₂)]
      have hsub : sobolevH2KFunctional Ω t w₁ - ‖w₁ - w₂‖ ≤
          Real.sqrt (A ^ 2 + t ^ 2 * B) := by linarith
      calc
        (sobolevH2KFunctional Ω t w₁ - ‖w₁ - w₂‖) ^ 2
          ≤ Real.sqrt (A ^ 2 + t ^ 2 * B) ^ 2 := by nlinarith
        _ = A ^ 2 + t ^ 2 * B := Real.sq_sqrt (by positivity)
    have hrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq hle.le, ← sobolevH2KFunctional_def] at hrt
    linarith

/-- `1`-Lipschitz continuity of `w ↦ K(t, w; Ω)` on `L^2(Ω)`. -/
theorem abs_sobolevH2KFunctional_sub_le {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (w₁ w₂ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    |sobolevH2KFunctional Ω t w₁ - sobolevH2KFunctional Ω t w₂| ≤ ‖w₁ - w₂‖ := by
  rw [abs_sub_le_iff]
  refine ⟨by linarith [sobolevH2KFunctional_le_add_norm_sub Ω t w₁ w₂], ?_⟩
  have h := sobolevH2KFunctional_le_add_norm_sub Ω t w₂ w₁
  rw [norm_sub_rev] at h; linarith

/-- On a finite-measure open set `Ω ⊆ ℝ^d`, subtracting a constant leaves `K(t, w; Ω)^2`
unchanged. -/
@[simp, grind =]
theorem sobolevH2KFunctionalSq_sub_const {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    (t : ℝ) (w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (c : ℝ) :
    sobolevH2KFunctionalSq Ω t
      (w - Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) c) =
      sobolevH2KFunctionalSq Ω t w := by
  have hle (u : Lp ℝ 2 (volume.restrict (Ω : Set (Euc d)))) (a : ℝ) :
      sobolevH2KFunctionalSq Ω t
        (u - Lp.const 2 (volume.restrict (Ω : Set (Euc d))) a) ≤
        sobolevH2KFunctionalSq Ω t u := by
    refine le_sobolevH2KFunctionalSq_iff.mpr fun g ↦ ?_
    have hval : TauCeti.Wkp.value 2 (g - wkpConst Ω a) =
        TauCeti.Wkp.value 2 g - Lp.const 2 (volume.restrict (Ω : Set (Euc d))) a := by
      rw [← TauCeti.Wkp.valueL_apply, map_sub, TauCeti.Wkp.valueL_apply,
        TauCeti.Wkp.valueL_apply, value_wkpConst]
    have hD : sobolevH2SeminormSq Ω (g - wkpConst Ω a) = sobolevH2SeminormSq Ω g := by
      rw [sobolevH2SeminormSq_eq_norm_sq, sobolevH2SeminormSq_eq_norm_sq,
        ← TauCeti.Wkp.iteratedGradientL_apply, map_sub, TauCeti.Wkp.iteratedGradientL_apply,
        TauCeti.Wkp.iteratedGradientL_apply, iteratedGradient_wkpConst, sub_zero]
    have hsub : u - Lp.const 2 (volume.restrict (Ω : Set (Euc d))) a -
        TauCeti.Wkp.value 2 (g - wkpConst Ω a) = u - TauCeti.Wkp.value 2 g := by
      rw [hval, sub_sub_sub_cancel_right]
    simpa [hsub, hD] using sobolevH2KFunctionalSq_le Ω t
      (u - Lp.const 2 (volume.restrict (Ω : Set (Euc d))) a) (g - wkpConst Ω a)
  refine le_antisymm (hle w c) ?_
  have hrev := hle (w - Lp.const 2 (volume.restrict (Ω : Set (Euc d))) c) (-c)
  have hconst : Lp.const 2 (volume.restrict (Ω : Set (Euc d))) (-c) =
      -Lp.const 2 (volume.restrict (Ω : Set (Euc d))) c := map_neg _ c
  simpa [hconst, sub_neg_eq_add, sub_add_cancel] using hrev

@[simp, grind =]
theorem sobolevH2KFunctional_sub_const {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    (t : ℝ) (w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (c : ℝ) :
    sobolevH2KFunctional Ω t
      (w - Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) c) =
      sobolevH2KFunctional Ω t w := by simp [sobolevH2KFunctional_def]

/-- Restriction monotonicity: if `U ≤ V` and `wU = wV` a.e. on `U`, then
`K(t, wU; U)^2 ≤ K(t, wV; V)^2`. -/
theorem sobolevH2KFunctionalSq_restrict_le {d : ℕ}
    {U V : Opens (EuclideanSpace ℝ (Fin d))} (hUV : U ≤ V) (t : ℝ)
    {wU : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))}
    {wV : Lp ℝ 2 (volume.restrict (V : Set (EuclideanSpace ℝ (Fin d))))}
    (hw : (wU : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict U] wV) :
    sobolevH2KFunctionalSq U t wU ≤ sobolevH2KFunctionalSq V t wV := by
  refine le_sobolevH2KFunctionalSq_iff.mpr fun g ↦ ?_
  set gU := TauCeti.Wkp.restrictL hUV 2 g
  have hsub := SetLike.coe_subset_coe.mpr hUV
  have hmono := ae_mono (Measure.restrict_mono_set volume hsub)
  have hval : ‖wU - TauCeti.Wkp.value 2 gU‖ ^ 2 ≤ ‖wV - TauCeti.Wkp.value 2 g‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    have hae : (fun x ↦ ‖(wU - TauCeti.Wkp.value 2 gU) x‖ ^ 2) =ᵐ[volume.restrict U]
        fun x ↦ ‖(wV - TauCeti.Wkp.value 2 g) x‖ ^ 2 := by
      filter_upwards [Lp.coeFn_sub wU (TauCeti.Wkp.value 2 gU), hw,
        TauCeti.Wkp.value_restrictL_ae hUV 2 g,
        (Lp.coeFn_sub wV (TauCeti.Wkp.value 2 g)).filter_mono hmono] with x h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, ← Pi.sub_apply, ← h4]
    rw [integral_congr_ae hae]
    exact Lp.setIntegral_norm_sq_le_norm_sq (wV - TauCeti.Wkp.value 2 g) hsub
  have hsem : sobolevH2SeminormSq U gU ≤ sobolevH2SeminormSq V g := by
    rw [sobolevH2SeminormSq_eq_norm_sq, sobolevH2SeminormSq_eq_norm_sq,
      ← Lp.integral_norm_sq_eq_norm_sq]
    set F_V := (hessianEntryCLM d).compLpL 2 (volume.restrict (V : Set (Euc d)))
      (TauCeti.Wkp.iteratedGradient 1 g)
    have hae : (fun x ↦ ‖(hessianEntryCLM d).compLpL 2 (volume.restrict (U : Set (Euc d)))
        (TauCeti.Wkp.iteratedGradient 1 gU) x‖ ^ 2) =ᵐ[volume.restrict U]
        fun x ↦ ‖F_V x‖ ^ 2 := by
      filter_upwards [(hessianEntryCLM d).coeFn_compLpL (p := 2)
        (μ := volume.restrict (U : Set (Euc d))) (TauCeti.Wkp.iteratedGradient 1 gU),
        TauCeti.Wkp.iteratedGradient_restrictL_ae hUV 1 g,
        ((hessianEntryCLM d).coeFn_compLpL (p := 2) (μ := volume.restrict (V : Set (Euc d)))
          (TauCeti.Wkp.iteratedGradient 1 g)).filter_mono hmono] with x h1 h2 h3
      rw [h1, h2, ← h3]
    rw [integral_congr_ae hae]
    exact Lp.setIntegral_norm_sq_le_norm_sq F_V hsub
  exact (sobolevH2KFunctionalSq_le U t wU gU).trans
    (add_le_add hval (mul_le_mul_of_nonneg_left hsem (sq_nonneg t)))

private lemma sobolevH2KFunctionalSq_dilate_le {d : ℕ}
    {U V : Opens (Euc d)} {h : ℝ} (hh : 0 < h)
    (hUV : (U : Set (Euc d)) = (fun x ↦ h • x) ⁻¹' (V : Set (Euc d))) (t : ℝ)
    {wU : Lp ℝ 2 (volume.restrict (U : Set (Euc d)))}
    {wV : Lp ℝ 2 (volume.restrict (V : Set (Euc d)))}
    (hw : (wU : Euc d → ℝ) =ᵐ[volume.restrict U] fun x ↦ wV (h • x)) :
    sobolevH2KFunctionalSq U t wU ≤
      (h ^ d)⁻¹ * sobolevH2KFunctionalSq V (h ^ 2 * t) wV := by
  have hpos : 0 < (h ^ d)⁻¹ := inv_pos.mpr (pow_pos hh d)
  rw [← div_le_iff₀' hpos, div_inv_eq_mul]
  refine le_sobolevH2KFunctionalSq_iff.mpr fun gV ↦ ?_
  let e : Euc d ≃L[ℝ] Euc d := ContinuousLinearEquiv.smulLeft (Units.mk0 h hh.ne')
  have he_apply (x : Euc d) : e x = h • x := rfl
  obtain ⟨gU, hgU_val, hgU_grad, -⟩ :=
    TauCeti.Wkp.exists_value_ae_eq_comp_continuousLinearEquiv ENNReal.ofNat_ne_top e hUV gV
  have hsmul_set : h • (U : Set (Euc d)) = (V : Set (Euc d)) := by
    rw [hUV]; ext y; simp only [Set.mem_smul_set, Set.mem_preimage]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx,
      fun hy ↦ ⟨h⁻¹ • y, by simpa [smul_smul, hh.ne'] using hy, smul_inv_smul₀ hh.ne' y⟩⟩
  have hval_eq : ‖wU - TauCeti.Wkp.value 2 gU‖ ^ 2 =
      (h ^ d)⁻¹ * ‖wV - TauCeti.Wkp.value 2 gV‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
    have hae : (fun x ↦ ‖(wU - TauCeti.Wkp.value 2 gU) x‖ ^ 2) =ᵐ[volume.restrict U]
        fun x ↦ (wV (h • x) - TauCeti.Wkp.value 2 gV (h • x)) ^ 2 := by
      filter_upwards [Lp.coeFn_sub wU (TauCeti.Wkp.value 2 gU), hw, hgU_val] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, he_apply, Real.norm_eq_abs, sq_abs]
    have haeV : (fun y ↦ ‖(wV - TauCeti.Wkp.value 2 gV) y‖ ^ 2) =ᵐ[volume.restrict V]
        fun y ↦ (wV y - TauCeti.Wkp.value 2 gV y) ^ 2 := by
      filter_upwards [Lp.coeFn_sub wV (TauCeti.Wkp.value 2 gV)] with y hy
      rw [hy, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [integral_congr_ae hae, Measure.setIntegral_comp_smul_of_pos volume
        (fun y : Euc d ↦ (wV y - TauCeti.Wkp.value 2 gV y) ^ 2) (U : Set _) hh,
      finrank_euclideanSpace_fin, hsmul_set, smul_eq_mul, integral_congr_ae haeV]
  have hadj : (e : Euc d →L[ℝ] Euc d).adjoint = h • ContinuousLinearMap.id ℝ (Euc d) := by
    apply ContinuousLinearMap.ext; intro v
    apply ext_inner_left ℝ; intro w
    rw [ContinuousLinearMap.adjoint_inner_right]
    change ⟪e w, v⟫_ℝ = ⟪w, h • v⟫_ℝ
    rw [he_apply, real_inner_smul_left, real_inner_smul_right]
  have hsem_eq : sobolevH2SeminormSq U gU =
      (h ^ d)⁻¹ * (h ^ 4 * sobolevH2SeminormSq V gV) := by
    rw [sobolevH2SeminormSq_def, sobolevH2SeminormSq_def]
    have hae : (fun x ↦ ∑ i : Fin d, ∑ j : Fin d,
        ⟪TauCeti.Wkp.iteratedGradient 1 gU x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ ^ 2) =ᵐ[volume.restrict U]
        fun x ↦ h ^ 4 * ∑ i : Fin d, ∑ j : Fin d,
          ⟪TauCeti.Wkp.iteratedGradient 1 gV (h • x) (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ ^ 2 := by
      filter_upwards [hgU_grad] with x hx
      rw [hx, hadj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have happ : (((h • ContinuousLinearMap.id ℝ (Euc d)) ∘L
          TauCeti.Wkp.iteratedGradient 1 gV (e x) ∘L (e : Euc d →L[ℝ] Euc d))
          (EuclideanSpace.single i 1)) =
          (h ^ 2) • (TauCeti.Wkp.iteratedGradient 1 gV (h • x) (EuclideanSpace.single i 1)) := by
        change h • TauCeti.Wkp.iteratedGradient 1 gV (h • x) (h • EuclideanSpace.single i 1) = _
        rw [map_smul, smul_smul, sq]
      rw [happ, real_inner_smul_left]; ring
    rw [integral_congr_ae hae, Measure.setIntegral_comp_smul_of_pos volume
        (fun y : Euc d ↦ h ^ 4 * ∑ i : Fin d, ∑ j : Fin d,
          ⟪TauCeti.Wkp.iteratedGradient 1 gV y (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ ^ 2) (U : Set _) hh,
      finrank_euclideanSpace_fin, hsmul_set, smul_eq_mul, integral_const_mul]
  have hle := mul_le_mul_of_nonneg_right (sobolevH2KFunctionalSq_le U t wU gU) (pow_pos hh d).le
  rw [hval_eq, hsem_eq] at hle
  have hhd_ne : h ^ d ≠ 0 := (pow_pos hh d).ne'
  calc
    sobolevH2KFunctionalSq U t wU * h ^ d
      ≤ ((h ^ d)⁻¹ * ‖wV - TauCeti.Wkp.value 2 gV‖ ^ 2 +
          t ^ 2 * ((h ^ d)⁻¹ * (h ^ 4 * sobolevH2SeminormSq V gV))) * h ^ d := hle
    _ = ‖wV - TauCeti.Wkp.value 2 gV‖ ^ 2 +
          (h ^ 2 * t) ^ 2 * sobolevH2SeminormSq V gV := by field_simp [hhd_ne]

/-- Exact homothety/dilation scaling of the squared Peetre `K`-functional. -/
theorem sobolevH2KFunctionalSq_dilate {d : ℕ}
    {U V : Opens (EuclideanSpace ℝ (Fin d))} {h : ℝ} (hh : 0 < h)
    (hUV : (U : Set (EuclideanSpace ℝ (Fin d))) =
      (fun x ↦ h • x) ⁻¹' (V : Set (EuclideanSpace ℝ (Fin d))))
    (t : ℝ)
    {wU : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))}
    {wV : Lp ℝ 2 (volume.restrict (V : Set (EuclideanSpace ℝ (Fin d))))}
    (hw : (wU : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict U] fun x ↦ wV (h • x)) :
    sobolevH2KFunctionalSq U t wU =
      (h ^ d)⁻¹ * sobolevH2KFunctionalSq V (h ^ 2 * t) wV := by
  refine le_antisymm (sobolevH2KFunctionalSq_dilate_le hh hUV t hw) ?_
  have hh_inv : 0 < h⁻¹ := inv_pos.mpr hh
  have hVU : (V : Set (Euc d)) = (fun y ↦ h⁻¹ • y) ⁻¹' (U : Set (Euc d)) := by
    rw [hUV]; ext y; simp [smul_inv_smul₀ hh.ne']
  let e_inv : Euc d ≃L[ℝ] Euc d :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 h⁻¹ hh_inv.ne')
  have hcov : TauCeti.Wkp.IsChangeOfVariables 0 V U e_inv
      ‖(e_inv : Euc d →L[ℝ] Euc d)‖ |(e_inv : Euc d →L[ℝ] Euc d).det| :=
    TauCeti.Wkp.IsChangeOfVariables.continuousLinearEquiv e_inv fun y hy ↦ by
      change y ∈ (fun z ↦ h⁻¹ • z) ⁻¹' (U : Set _); rwa [← hVU]
  have hw' : (wV : Euc d → ℝ) =ᵐ[volume.restrict V] fun y ↦ wU (h⁻¹ • y) := by
    filter_upwards [hcov.ae_comp (mu := volume) hw] with y hy
    change wV y = wU (e_inv y); rw [hy]; exact (congrArg wV (smul_inv_smul₀ hh.ne' y)).symm
  have hrev := sobolevH2KFunctionalSq_dilate_le hh_inv hVU (h ^ 2 * t) hw'
  have ht_eq : (h⁻¹) ^ 2 * (h ^ 2 * t) = t := by field_simp [hh.ne']
  rw [ht_eq, inv_pow, inv_inv] at hrev
  have hmul := mul_le_mul_of_nonneg_left hrev (inv_pos.mpr (pow_pos hh d)).le
  rwa [inv_mul_cancel_left₀ (pow_pos hh d).ne'] at hmul

end SeminormAndKFunctional

end MeasureTheory
