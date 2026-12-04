module

public import PaperLib.Analysis.Approximation.OperatorApproximation.BranchTrunk
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.ContinuousMap.Polynomial

/-!
# Infinite-Dimensional Nonlinear Operator Witnesses and Hypothesis Sharpness

Constructs a concrete infinite-dimensional Banach Volterra integral operator on
`C(Set.Icc (0 : ℝ) 1, ℝ)` and proves activation- and compactness-sharpness obstructions for
Branch–Trunk (DeepONet) and Chen–Chen operator approximation under standard Lean axioms:

1. Infinite-dimensional Banach Volterra integral operator on `C(Set.Icc (0 : ℝ) 1, ℝ)`
   (`PaperLib.Real.not_finiteDimensional_continuousMap_Icc_zero_one`,
   `PaperLib.Real.volterraOperator`, `PaperLib.Real.lipschitzWith_volterraOperator`,
   `PaperLib.Real.volterraOperator_nonadditive`), proving `2`-Lipschitz continuity and explicit
   non-additivity ($0 \neq 2/3$).
2. Sharpness of the Tauber–Wiener condition on `g`:
   * Constant activations `t ↦ c₀` (`PaperLib.Real.not_exists_const_operator_approx`,
     `PaperLib.Real.const_operator_approx_lower_bound_half`);
   * Polynomial activations `t ↦ P.eval t`
     (`PaperLib.Polynomial.exists_pos_lower_bound_operator_approx`), incurring uniform error
     `≥ ε₀ > 0` against both $G_1(u)(x) = x_0^{m+1}$ and $G_2(u)(x) = (u(0))^{m+1}$.
3. Sharpness of compactness of `V ⊆ C(K₁, ℝ)`:
   * Closed bounded noncompact unit ball `V = Metric.closedBall (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) 1`
     with $G(u)(0) = \int_0^1 u(t)\,dt$
     (`PaperLib.Real.not_isCompact_closedBall_continuousMap_Icc_zero_one`,
     `PaperLib.Real.exists_mem_closedBall_integral_sub_sensor_ge_half`,
     `PaperLib.Real.not_exists_branch_trunk_approx_closedBall`,
     `PaperLib.Real.not_exists_operator_approx_closedBall`), defeating every finite-sensor map
     within `1 / 2`;
   * Unbounded closed noncompact `V = Set.univ : Set C({(0 : ℝ)}, ℝ)` with $G(u)(0) = u(0)$
     (`PaperLib.Real.not_isCompact_univ_continuousMap_singleton_zero`,
     `PaperLib.Real.not_exists_operator_approx_univ_of_bounded`), defeating every bounded activation
     `g` for every `ε > 0`.

## Main definitions

* `PaperLib.Real.volterraInputRay`, `PaperLib.Real.volterraInputSet`,
  `PaperLib.Real.unitIntervalFin1`, `PaperLib.Real.volterraFunctional`,
  `PaperLib.Real.volterraCompactSet`, `PaperLib.Real.volterraSample`,
  `PaperLib.Real.volterraOperator`: infinite-dimensional nonlinear Volterra integral operator
  construction on `C(Set.Icc (0 : ℝ) 1, ℝ)`.
* `PaperLib.Real.unitBallIntegralOp`: continuous linear integral operator on the closed unit ball
  of `C(Set.Icc (0 : ℝ) 1, ℝ)`.
* `PaperLib.Real.singletonEvalOp`: continuous evaluation operator on the unbounded space
  `C({(0 : ℝ)}, ℝ)`.

## Main results

* `PaperLib.Real.not_finiteDimensional_continuousMap_Icc_zero_one`,
  `PaperLib.Real.lipschitzWith_volterraOperator`, `PaperLib.Real.volterraOperator_nonadditive`:
  infinite-dimensionality, `2`-Lipschitz continuity, and strict nonlinearity of the Volterra
  operator.
* `PaperLib.Real.not_exists_const_operator_approx`,
  `PaperLib.Real.const_operator_approx_lower_bound_half`,
  `PaperLib.Polynomial.exists_pos_lower_bound_operator_approx`: constant and polynomial activation
  sharpness obstructions.
* `PaperLib.Real.not_isCompact_closedBall_continuousMap_Icc_zero_one`,
  `PaperLib.Real.lipschitzWith_unitBallIntegralOp`,
  `PaperLib.Real.exists_mem_closedBall_integral_sub_sensor_ge_half`,
  `PaperLib.Real.not_exists_branch_trunk_approx_closedBall`,
  `PaperLib.Real.not_exists_operator_approx_closedBall`,
  `PaperLib.Real.not_isCompact_univ_continuousMap_singleton_zero`,
  `PaperLib.Real.not_exists_operator_approx_univ_of_bounded`: compactness sharpness obstructions on
  the noncompact unit ball and unbounded function spaces.

## References

* T. Chen and H. Chen, *Universal approximation to nonlinear operators by neural networks with
  arbitrary activation functions and its application to dynamical systems*, IEEE Transactions on
  Neural Networks **6** (1995), no. 4, 911–917. DOI: `10.1109/72.392253`.
* L. Lu, P. Jin, G. Pang, Z. Zhang, and G. E. Karniadakis, *Learning nonlinear operators via
  DeepONet based on the universal approximation theorem of operators*, Nature Machine Intelligence
  **3** (2021), 218–229. DOI: `10.1038/s42256-021-00302-5`.
* S. Lanthaler, S. Mishra, and G. E. Karniadakis, *Error estimates for DeepONets: a deep learning
  framework in infinite dimensions*, Transactions of Mathematics and Its Applications **6** (2022),
  no. 1, tnac001. DOI: `10.1093/imatrm/tnac001`.
* K. Yosida, *Functional Analysis*, Grundlehren der mathematischen Wissenschaften, Springer,
  Berlin, 1965. DOI: `10.1007/978-3-642-52814-9`.
-/

public section

noncomputable section

open scoped InnerProductSpace NNReal Polynomial

namespace PaperLib.Real

/-! ### 1. Infinite-Dimensional Banach Volterra Integral Operator Witness -/

/-- The Banach space `C(Set.Icc (0 : ℝ) 1, ℝ)` is infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_continuousMap_Icc_zero_one :
    ¬ FiniteDimensional ℝ C(Set.Icc (0 : ℝ) 1, ℝ) := by
  intro hfd
  have hli : LinearIndependent ℝ
      (fun n : ℕ ↦ (Polynomial.X ^ n : ℝ[X]).toContinuousMapOn (Set.Icc (0 : ℝ) 1)) := by
    rw [linearIndependent_iff']
    intro s coeff hsum j hj
    let P : ℝ[X] := ∑ n ∈ s, Polynomial.C (coeff n) * Polynomial.X ^ n
    have hinf : Set.Infinite {x : ℝ | P.eval x = (0 : ℝ[X]).eval x} := by
      refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) ?_ fun k ↦ ?_
      · intro a b hab; exact_mod_cast add_right_cancel (inv_inj.mp hab)
      · have hk_mem : ((k : ℝ) + 1)⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by positivity, inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩
        simpa [P, Polynomial.eval_finsetSum, ContinuousMap.coe_sum] using
          DFunLike.congr_fun hsum ⟨((k : ℝ) + 1)⁻¹, hk_mem⟩
    have hP0 : P = 0 := Polynomial.eq_of_infinite_eval_eq P 0 hinf
    have hcoeff : P.coeff j = 0 := by rw [hP0, Polynomial.coeff_zero]
    simpa [P, hj] using hcoeff
  have : Finite ℕ := LinearIndependent.finite hli
  exact not_finite ℕ

/-- Linear ray `f_s(t) = s * t` in the Banach space `C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
def volterraInputRay (s : ℝ) : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ s * (t : ℝ), by fun_prop⟩

/-- Definitional unfolding of `PaperLib.Real.volterraInputRay`. -/
theorem volterraInputRay_def (s : ℝ) :
    volterraInputRay s = ⟨fun t ↦ s * (t : ℝ), by fun_prop⟩ := by rfl

/-- Pointwise evaluation of `PaperLib.Real.volterraInputRay`. -/
@[simp, grind =] theorem volterraInputRay_apply (s : ℝ) (t : Set.Icc (0 : ℝ) 1) :
    volterraInputRay s t = s * (t : ℝ) := by rfl

private lemma continuous_volterraInputRay : Continuous volterraInputRay := by
  have heq : volterraInputRay =
      fun s : ℝ ↦ s • ⟨fun t : Set.Icc (0 : ℝ) 1 ↦ (t : ℝ), continuous_subtype_val⟩ := by
    ext s t; simp
  rw [heq]; exact continuous_id.smul continuous_const

/-- Compact input set $K_1 = \{f_s : s \in [0, 1]\} \subseteq C([0, 1], \mathbb{R})$. -/
def volterraInputSet : Set C(Set.Icc (0 : ℝ) 1, ℝ) := volterraInputRay '' Set.Icc (0 : ℝ) 1

/-- Definitional unfolding of `PaperLib.Real.volterraInputSet`. -/
theorem volterraInputSet_def : volterraInputSet = volterraInputRay '' Set.Icc (0 : ℝ) 1 := by rfl

/-- Membership of `volterraInputRay s` in `PaperLib.Real.volterraInputSet` for `s ∈ [0, 1]`. -/
theorem volterraInputRay_mem_volterraInputSet {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    volterraInputRay s ∈ volterraInputSet := by
  rw [volterraInputSet_def]; exact ⟨s, hs, rfl⟩

/-- `PaperLib.Real.volterraInputSet` is nonempty (`f_0 ∈ K₁`). -/
theorem nonempty_volterraInputSet : volterraInputSet.Nonempty := by
  exact ⟨volterraInputRay 0, 0, by norm_num, rfl⟩

/-- `PaperLib.Real.volterraInputSet` is compact in `C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
theorem isCompact_volterraInputSet : IsCompact volterraInputSet := by
  exact isCompact_Icc.image continuous_volterraInputRay

/-- Unit interval $[0, 1] \subseteq \mathbb{R}^1$ embedded in `EuclideanSpace ℝ (Fin 1)`. -/
def unitIntervalFin1 : Set (EuclideanSpace ℝ (Fin 1)) := {x | x.ofLp 0 ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional unfolding of `PaperLib.Real.unitIntervalFin1`. -/
theorem unitIntervalFin1_def : unitIntervalFin1 = {x | x.ofLp 0 ∈ Set.Icc (0 : ℝ) 1} := by rfl

/-- Membership characterization for `PaperLib.Real.unitIntervalFin1`. -/
@[simp, grind =] theorem mem_unitIntervalFin1_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ unitIntervalFin1 ↔ x.ofLp 0 ∈ Set.Icc (0 : ℝ) 1 := by rfl

/-- `PaperLib.Real.unitIntervalFin1` is nonempty. -/
theorem nonempty_unitIntervalFin1 : unitIntervalFin1.Nonempty := by exact ⟨0, by simp [zero_le_one]⟩

/-- `PaperLib.Real.unitIntervalFin1` is compact in `EuclideanSpace ℝ (Fin 1)`. -/
theorem isCompact_unitIntervalFin1 : IsCompact unitIntervalFin1 := by
  let emb : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
  have hemb : Continuous emb :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id)
  have heq : unitIntervalFin1 = emb '' Set.Icc (0 : ℝ) 1 := by
    ext x; simp only [mem_unitIntervalFin1_iff, Set.mem_image]
    exact ⟨fun hx ↦ ⟨x.ofLp 0, hx, by ext i; fin_cases i; rfl⟩, by rintro ⟨t, ht, rfl⟩; exact ht⟩
  exact heq ▸ isCompact_Icc.image hemb

/-- Scaled endpoint-evaluation functional $\Phi(\alpha)(f) = \alpha\,f(1)$ in
`C(volterraInputSet, ℝ)`. -/
def volterraFunctional (α : ℝ) : C(volterraInputSet, ℝ) where
  toFun f := α * (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1)
  continuous_toFun :=
    continuous_const.mul
      ((continuous_eval_const (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1)).comp continuous_subtype_val)

/-- Definitional unfolding of `PaperLib.Real.volterraFunctional`. -/
theorem volterraFunctional_def (α : ℝ) :
    (volterraFunctional α : volterraInputSet → ℝ) = fun f : volterraInputSet ↦
      α * (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1) := by rfl

/-- Pointwise evaluation of `PaperLib.Real.volterraFunctional`. -/
@[simp, grind =] theorem volterraFunctional_apply (α : ℝ) (f : volterraInputSet) :
    volterraFunctional α f =
      α * (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1) := by rfl

private lemma continuous_volterraFunctional : Continuous volterraFunctional := by
  have : CompactSpace volterraInputSet := isCompact_iff_compactSpace.mp isCompact_volterraInputSet
  have heq : volterraFunctional = fun α : ℝ ↦ α • volterraFunctional 1 := by ext α f; simp
  rw [heq]; exact continuous_id.smul continuous_const

/-- Compact functional set $V = \{\Phi(\alpha) : \alpha \in [-1, 1]\} \subseteq
C(K_1, \mathbb{R})$. -/
def volterraCompactSet : Set C(volterraInputSet, ℝ) := volterraFunctional '' Set.Icc (-1 : ℝ) 1

/-- Definitional unfolding of `PaperLib.Real.volterraCompactSet`. -/
theorem volterraCompactSet_def :
    volterraCompactSet = volterraFunctional '' Set.Icc (-1 : ℝ) 1 := by rfl

/-- Membership of `volterraFunctional α` in `PaperLib.Real.volterraCompactSet` for
`α ∈ [-1, 1]`. -/
theorem volterraFunctional_mem_volterraCompactSet {α : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1) :
    volterraFunctional α ∈ volterraCompactSet := by
  rw [volterraCompactSet_def]; exact ⟨α, hα, rfl⟩

/-- `PaperLib.Real.volterraCompactSet` is nonempty. -/
theorem nonempty_volterraCompactSet : volterraCompactSet.Nonempty := by
  exact ⟨volterraFunctional 0, 0, by norm_num, rfl⟩

/-- `PaperLib.Real.volterraCompactSet` is compact in `C(volterraInputSet, ℝ)`. -/
theorem isCompact_volterraCompactSet : IsCompact volterraCompactSet := by
  exact isCompact_Icc.image continuous_volterraFunctional

/-- Every `u ∈ PaperLib.Real.volterraCompactSet` has uniform norm at most `1` on
`PaperLib.Real.volterraInputSet`. -/
theorem norm_le_one_of_mem_volterraCompactSet :
    have : CompactSpace volterraInputSet := isCompact_iff_compactSpace.mp isCompact_volterraInputSet
    ∀ u ∈ volterraCompactSet, ‖u‖ ≤ 1 := by
  intro _ u hu
  rcases hu with ⟨α, hα, rfl⟩
  refine (ContinuousMap.norm_le _ zero_le_one).mpr fun f ↦ ?_
  rcases f.2 with ⟨s, hs, hf_eq⟩
  rw [Real.norm_eq_abs, volterraFunctional_apply, ← hf_eq, volterraInputRay_apply]
  simp only [mul_one, abs_mul]
  have hα_abs : |α| ≤ 1 := abs_le.mpr hα
  have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
  nlinarith [abs_nonneg α, abs_nonneg s]

/-- Clamped ray evaluation `s ↦ u(f_{\mathrm{clamp}_{[0,1]}(s)})` extending `s ∈ [0, 1] ↦ u(f_s)`
continuously to all of `ℝ` for interval integration. -/
def volterraSample (u : C(volterraInputSet, ℝ)) (s : ℝ) : ℝ :=
  u ⟨volterraInputRay (max 0 (min 1 s)),
    ⟨max 0 (min 1 s), ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 s)⟩, rfl⟩⟩

/-- Definitional unfolding of `PaperLib.Real.volterraSample`. -/
theorem volterraSample_def (u : C(volterraInputSet, ℝ)) (s : ℝ) :
    volterraSample u s =
      u ⟨volterraInputRay (max 0 (min 1 s)),
        volterraInputRay_mem_volterraInputSet
          ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 s)⟩⟩ := by
  rfl

/-- On `s ∈ Set.Icc (0 : ℝ) 1`, `PaperLib.Real.volterraSample u s` evaluates `u` at
`volterraInputRay s`. -/
theorem volterraSample_of_mem_Icc (u : C(volterraInputSet, ℝ)) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    volterraSample u s = u ⟨volterraInputRay s, volterraInputRay_mem_volterraInputSet hs⟩ := by
  rw [volterraSample_def]; congr 1; ext t; simp [min_eq_right hs.2, max_eq_right hs.1]

/-- Continuity of `PaperLib.Real.volterraSample u`. -/
@[fun_prop] theorem continuous_volterraSample (u : C(volterraInputSet, ℝ)) :
    Continuous (volterraSample u) := by
  rw [funext (volterraSample_def u)]
  exact u.continuous.comp <| Continuous.subtype_mk
    (continuous_volterraInputRay.comp (continuous_const.max (continuous_const.min continuous_id))) _

/-- **Nonlinear Volterra integral operator** $G \colon V \to C(K_2, \mathbb{R})$ defined by
$G(u)(x) = \int_0^{x_0} (u(f_s))^2\,ds$ for $u \in V$ and $x \in K_2$. -/
def volterraOperator (u : volterraCompactSet) : C(unitIntervalFin1, ℝ) where
  toFun x := ∫ s in (0 : ℝ)..(x : EuclideanSpace ℝ (Fin 1)).ofLp 0,
    (volterraSample (u : C(volterraInputSet, ℝ)) s) ^ 2
  continuous_toFun := by
    have hcont_int : Continuous fun a : ℝ ↦
        ∫ s in (0 : ℝ)..a, (volterraSample (u : C(volterraInputSet, ℝ)) s) ^ 2 :=
      intervalIntegral.continuous_primitive
        (fun a b ↦ ((continuous_volterraSample _).pow 2).intervalIntegrable a b) 0
    exact hcont_int.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp continuous_subtype_val)

/-- Definitional unfolding of `PaperLib.Real.volterraOperator`. -/
theorem volterraOperator_def (u : volterraCompactSet) :
    (volterraOperator u : unitIntervalFin1 → ℝ) = fun x : unitIntervalFin1 ↦
      ∫ s in (0 : ℝ)..(x : EuclideanSpace ℝ (Fin 1)).ofLp 0,
        (volterraSample (u : C(volterraInputSet, ℝ)) s) ^ 2 := by rfl

/-- Pointwise evaluation of `PaperLib.Real.volterraOperator`. -/
@[simp, grind =] theorem volterraOperator_apply (u : volterraCompactSet) (x : unitIntervalFin1) :
    volterraOperator u x =
      ∫ s in (0 : ℝ)..(x : EuclideanSpace ℝ (Fin 1)).ofLp 0,
        (volterraSample (u : C(volterraInputSet, ℝ)) s) ^ 2 := by rfl

/-- Closed-form evaluation of `PaperLib.Real.volterraOperator` on `volterraFunctional α`
($\alpha \in [-1, 1]$): $\int_0^{x_0} (\alpha s)^2\,ds = \alpha^2 x_0^3 / 3$. -/
theorem volterraOperator_volterraFunctional_apply {α : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1)
    (x : unitIntervalFin1) :
    volterraOperator ⟨volterraFunctional α, volterraFunctional_mem_volterraCompactSet hα⟩ x =
      α ^ 2 * ((x : EuclideanSpace ℝ (Fin 1)).ofLp 0) ^ 3 / 3 := by
  rw [volterraOperator_apply]
  have hx := x.2
  have hcongr : Set.EqOn
      (fun s : ℝ ↦ (volterraSample (volterraFunctional α) s) ^ 2)
      (fun s : ℝ ↦ α ^ 2 * s ^ 2)
      (Set.uIcc 0 ((x : EuclideanSpace ℝ (Fin 1)).ofLp 0)) := fun s hs ↦ by
    dsimp only
    rw [Set.uIcc_of_le hx.1] at hs
    rw [volterraSample_of_mem_Icc _ ⟨hs.1, hs.2.trans hx.2⟩, volterraFunctional_apply,
      volterraInputRay_apply]
    ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, integral_pow]
  norm_num; ring

/-- `PaperLib.Real.volterraOperator` is `2`-Lipschitz with respect to the uniform norms on `V` and
`C(unitIntervalFin1, ℝ)`. -/
theorem lipschitzWith_volterraOperator :
    have : CompactSpace volterraInputSet := isCompact_iff_compactSpace.mp isCompact_volterraInputSet
    have : CompactSpace unitIntervalFin1 := isCompact_iff_compactSpace.mp isCompact_unitIntervalFin1
    LipschitzWith 2 volterraOperator := by
  intro _ _
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [NNReal.coe_ofNat, dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
  rw [ContinuousMap.sub_apply, volterraOperator_apply, volterraOperator_apply]
  have hsub_int : (∫ s in (0 : ℝ)..(x : EuclideanSpace ℝ (Fin 1)).ofLp 0,
        (volterraSample u.1 s) ^ 2) -
      (∫ s in (0 : ℝ)..(x : EuclideanSpace ℝ (Fin 1)).ofLp 0,
        (volterraSample v.1 s) ^ 2) =
      ∫ s in (0 : ℝ)..(x : EuclideanSpace ℝ (Fin 1)).ofLp 0,
        ((volterraSample u.1 s) ^ 2 - (volterraSample v.1 s) ^ 2) :=
    (intervalIntegral.integral_sub (μ := MeasureTheory.volume)
      (((continuous_volterraSample u.1).pow 2).intervalIntegrable _ _)
      (((continuous_volterraSample v.1).pow 2).intervalIntegrable _ _)).symm
  rw [hsub_int]
  have hu_norm : ‖(u : C(volterraInputSet, ℝ))‖ ≤ 1 := norm_le_one_of_mem_volterraCompactSet u.1 u.2
  have hv_norm : ‖(v : C(volterraInputSet, ℝ))‖ ≤ 1 := norm_le_one_of_mem_volterraCompactSet v.1 v.2
  have hbd : ∀ s ∈ Set.uIoc 0 ((x : EuclideanSpace ℝ (Fin 1)).ofLp 0),
      ‖(volterraSample (u : C(volterraInputSet, ℝ)) s) ^ 2 -
        (volterraSample (v : C(volterraInputSet, ℝ)) s) ^ 2‖ ≤
        2 * ‖(u : C(volterraInputSet, ℝ)) - (v : C(volterraInputSet, ℝ))‖ := fun s _ ↦ by
    let pt : volterraInputSet := ⟨volterraInputRay (max 0 (min 1 s)),
      ⟨max 0 (min 1 s), ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 s)⟩, rfl⟩⟩
    have hus : |volterraSample (u : C(volterraInputSet, ℝ)) s| ≤ 1 := by
      have h1 : |volterraSample (u : C(volterraInputSet, ℝ)) s| ≤
          ‖(u : C(volterraInputSet, ℝ))‖ := by
        simpa [Real.norm_eq_abs, volterraSample_def] using
          ContinuousMap.norm_coe_le_norm (u : C(volterraInputSet, ℝ)) pt
      exact h1.trans hu_norm
    have hvs : |volterraSample (v : C(volterraInputSet, ℝ)) s| ≤ 1 := by
      have h1 : |volterraSample (v : C(volterraInputSet, ℝ)) s| ≤
          ‖(v : C(volterraInputSet, ℝ))‖ := by
        simpa [Real.norm_eq_abs, volterraSample_def] using
          ContinuousMap.norm_coe_le_norm (v : C(volterraInputSet, ℝ)) pt
      exact h1.trans hv_norm
    have hdiff_s : |volterraSample (u : C(volterraInputSet, ℝ)) s -
        volterraSample (v : C(volterraInputSet, ℝ)) s| ≤
        ‖(u : C(volterraInputSet, ℝ)) - (v : C(volterraInputSet, ℝ))‖ := by
      simpa [Real.norm_eq_abs, volterraSample_def] using
        ContinuousMap.norm_coe_le_norm (u.1 - v.1) pt
    rw [Real.norm_eq_abs,
      show (volterraSample u.1 s) ^ 2 - (volterraSample v.1 s) ^ 2 =
        (volterraSample u.1 s + volterraSample v.1 s) *
          (volterraSample u.1 s - volterraSample v.1 s) by ring, abs_mul]
    exact mul_le_mul ((abs_add_le _ _).trans (by linarith)) hdiff_s (abs_nonneg _) zero_le_two
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [sub_zero, abs_of_nonneg x.2.1] at hint
  exact hint.trans (mul_le_of_le_one_right (by positivity) x.2.2)

/-- Continuity of `PaperLib.Real.volterraOperator : volterraCompactSet → C(unitIntervalFin1, ℝ)`. -/
theorem continuous_volterraOperator : Continuous volterraOperator := by
  have : CompactSpace volterraInputSet := isCompact_iff_compactSpace.mp isCompact_volterraInputSet
  have : CompactSpace unitIntervalFin1 := isCompact_iff_compactSpace.mp isCompact_unitIntervalFin1
  exact lipschitzWith_volterraOperator.continuous

/-- **Explicit non-additivity of `PaperLib.Real.volterraOperator`**: for
`u₁ = volterraFunctional 1 ∈ V`, `-u₁ = volterraFunctional (-1) ∈ V`, and `u₁ + (-u₁) = 0 ∈ V`,
evaluating at `x₁ = !₂[1]` gives `G(u₁ + (-u₁))(1) = 0` while `G(u₁)(1) + G(-u₁)(1) = 2 / 3`. -/
theorem volterraOperator_nonadditive :
    let u₁ : C(volterraInputSet, ℝ) := volterraFunctional 1
    ∃ (hu₁ : u₁ ∈ volterraCompactSet) (hneg : -u₁ ∈ volterraCompactSet)
      (hsum : u₁ + (-u₁) ∈ volterraCompactSet) (x₁ : unitIntervalFin1),
      volterraOperator ⟨u₁ + (-u₁), hsum⟩ x₁ = 0 ∧
        volterraOperator ⟨u₁, hu₁⟩ x₁ + volterraOperator ⟨-u₁, hneg⟩ x₁ = 2 / 3 ∧
        volterraOperator ⟨u₁ + (-u₁), hsum⟩ ≠
          volterraOperator ⟨u₁, hu₁⟩ + volterraOperator ⟨-u₁, hneg⟩ := by
  intro u₁
  have hu₁ : u₁ ∈ volterraCompactSet := ⟨1, by norm_num, rfl⟩
  have hneg_eq : -u₁ = volterraFunctional (-1) := by ext f; simp [u₁]
  have hneg : -u₁ ∈ volterraCompactSet := hneg_eq ▸ ⟨-1, by norm_num, rfl⟩
  have hsum_eq : u₁ + (-u₁) = volterraFunctional 0 := by ext f; simp [u₁]
  have hsum : u₁ + (-u₁) ∈ volterraCompactSet := hsum_eq ▸ ⟨0, by norm_num, rfl⟩
  let x₁ : unitIntervalFin1 := ⟨WithLp.toLp 2 ![1], by simp [unitIntervalFin1]⟩
  have hval_sum : volterraOperator ⟨u₁ + (-u₁), hsum⟩ x₁ = 0 := by
    have hsub : (⟨u₁ + (-u₁), hsum⟩ : volterraCompactSet) =
        ⟨volterraFunctional 0, ⟨0, by norm_num, rfl⟩⟩ := Subtype.ext hsum_eq
    rw [hsub, volterraOperator_volterraFunctional_apply (by norm_num) x₁]; norm_num
  have hval_pos : volterraOperator ⟨u₁, hu₁⟩ x₁ = 1 / 3 := by
    simpa [x₁] using volterraOperator_volterraFunctional_apply (α := 1) (by norm_num) x₁
  have hval_neg : volterraOperator ⟨-u₁, hneg⟩ x₁ = 1 / 3 := by
    have hsub : (⟨-u₁, hneg⟩ : volterraCompactSet) =
        ⟨volterraFunctional (-1), ⟨-1, by norm_num, rfl⟩⟩ := Subtype.ext hneg_eq
    rw [hsub]; simpa [x₁] using volterraOperator_volterraFunctional_apply (α := -1) (by norm_num) x₁
  refine ⟨hu₁, hneg, hsum, x₁, hval_sum, by linarith, fun heq ↦ ?_⟩
  have hcongr := DFunLike.congr_fun heq x₁
  rw [ContinuousMap.add_apply, hval_sum, hval_pos, hval_neg] at hcongr; norm_num at hcongr

/-- **Master Volterra nonlinear operator witness** on the infinite-dimensional Banach space
`C(Set.Icc (0 : ℝ) 1, ℝ)`: verifies infinite dimensionality, compactness and nonemptiness of
`K₁`, `K₂`, `V`, `2`-Lipschitz continuity, strict nonlinearity (`0 ≠ 2 / 3`), and simultaneous
DeepONet and Chen–Chen universal approximation for `Real.exp`, `Real.tanh`, `Real.relu`, and
discontinuous `PaperLib.Real.heavisideStep`. -/
private theorem volterraOperator_witness {ε : ℝ} (hε : 0 < ε) :
    have : CompactSpace volterraInputSet := isCompact_iff_compactSpace.mp isCompact_volterraInputSet
    have : CompactSpace unitIntervalFin1 := isCompact_iff_compactSpace.mp isCompact_unitIntervalFin1
    ¬ FiniteDimensional ℝ C(Set.Icc (0 : ℝ) 1, ℝ) ∧
      volterraInputSet.Nonempty ∧ IsCompact volterraInputSet ∧
      unitIntervalFin1.Nonempty ∧ IsCompact unitIntervalFin1 ∧
      volterraCompactSet.Nonempty ∧ IsCompact volterraCompactSet ∧
      LipschitzWith 2 volterraOperator ∧
      (∃ (u₁ u₂ : C(volterraInputSet, ℝ)) (hu₁ : u₁ ∈ volterraCompactSet)
        (hu₂ : u₂ ∈ volterraCompactSet) (hu₁₂ : u₁ + u₂ ∈ volterraCompactSet),
        volterraOperator ⟨u₁ + u₂, hu₁₂⟩ ≠
          volterraOperator ⟨u₁, hu₁⟩ + volterraOperator ⟨u₂, hu₂⟩) ∧
      (∃ (N K : ℕ) (_ : 0 < N) (_ : 0 < K) (y : Fin N → volterraInputSet)
        (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
        (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin K)),
        Continuous g ∧ Continuous f ∧
          ∀ (u : volterraCompactSet) (x : unitIntervalFin1),
            |volterraOperator u x -
              ⟪g (WithLp.toLp 2 fun j ↦ (u : C(volterraInputSet, ℝ)) (y j)),
                f (x : EuclideanSpace ℝ (Fin 1))⟫_ℝ| < ε) ∧
      (∀ g ∈ ({Real.exp, Real.tanh, Real.relu, heavisideStep} : Set (ℝ → ℝ)),
        ∃ (M N K : ℕ) (_ : 0 < M) (_ : 0 < N) (_ : 0 < K)
          (c : Fin K → Fin M → ℝ) (ζ : Fin K → ℝ) (θ : Fin K → Fin M → ℝ)
          (εCoeff : Fin K → Fin M → Fin N → ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin 1))
          (y : Fin N → volterraInputSet),
          ∀ (u : volterraCompactSet) (x : unitIntervalFin1),
            |volterraOperator u x - ∑ k : Fin K, ∑ i : Fin M,
              c k i * g (∑ j : Fin N, εCoeff k i j * (u : C(volterraInputSet, ℝ)) (y j) + θ k i) *
                g (⟪ω k, (x : EuclideanSpace ℝ (Fin 1))⟫_ℝ + ζ k)| < ε) := by
  intro _ _
  obtain ⟨hu₁, hneg, hsum, -, -, -, hne⟩ := volterraOperator_nonadditive
  refine ⟨not_finiteDimensional_continuousMap_Icc_zero_one,
    nonempty_volterraInputSet, isCompact_volterraInputSet,
    nonempty_unitIntervalFin1, isCompact_unitIntervalFin1,
    nonempty_volterraCompactSet, isCompact_volterraCompactSet,
    lipschitzWith_volterraOperator,
    ⟨volterraFunctional 1, -volterraFunctional 1, hu₁, hneg, hsum, hne⟩,
    ContinuousMap.exists_pos_branch_trunk_approx nonempty_volterraInputSet
      isCompact_unitIntervalFin1 isCompact_volterraCompactSet continuous_volterraOperator hε, ?_⟩
  have htw : ∀ {g : ℝ → ℝ}, IsTauberWiener g →
      ∃ (M N K : ℕ) (_ : 0 < M) (_ : 0 < N) (_ : 0 < K)
        (c : Fin K → Fin M → ℝ) (ζ : Fin K → ℝ) (θ : Fin K → Fin M → ℝ)
        (εCoeff : Fin K → Fin M → Fin N → ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin 1))
        (y : Fin N → volterraInputSet),
        ∀ (u : volterraCompactSet) (x : unitIntervalFin1),
          |volterraOperator u x - ∑ k : Fin K, ∑ i : Fin M,
            c k i * g (∑ j : Fin N, εCoeff k i j * (u : C(volterraInputSet, ℝ)) (y j) + θ k i) *
              g (⟪ω k, (x : EuclideanSpace ℝ (Fin 1))⟫_ℝ + ζ k)| < ε := fun hg ↦ by
    obtain ⟨M, N, K, hM, hN, hK, c, ζ, θ, εCoeff, ω, y, hpt, -, -⟩ :=
      hg.exists_pos_operator_approx nonempty_volterraInputSet isCompact_unitIntervalFin1
        isCompact_volterraCompactSet continuous_volterraOperator hε
    exact ⟨M, N, K, hM, hN, hK, c, ζ, θ, εCoeff, ω, y, hpt⟩
  rintro g (rfl | rfl | rfl | rfl)
  · exact htw isTauberWiener_exp
  · exact htw isTauberWiener_tanh
  · exact htw isTauberWiener_relu
  · exact htw isTauberWiener_heavisideStep

/-! ### 2. Sharpness of the Tauber–Wiener Condition on `g` -/

/-- **Constant-activation non-approximation sharpness**: for any constant activation `fun _ ↦ c₀`,
every Chen–Chen operator network is independent of the spatial evaluation point `x : K₂`; hence if
`|G u₀ x₁ - G u₀ x₂| ≥ 2 * ε` for some `u₀ : V` and `x₁, x₂ : K₂`, no parameter choice achieves
uniform error `< ε`. -/
theorem not_exists_const_operator_approx {X : Type*} [TopologicalSpace X] {K₁ : Set X} {d : ℕ}
    {K₂ : Set (EuclideanSpace ℝ (Fin d))} {V : Set C(K₁, ℝ)} (G : V → C(K₂, ℝ))
    (c₀ : ℝ) {ε : ℝ} (u₀ : V) (x₁ x₂ : K₂) (hsep : 2 * ε ≤ |G u₀ x₁ - G u₀ x₂|) :
    ¬ ∃ (M N K : ℕ) (c : Fin K → Fin M → ℝ) (ζ : Fin K → ℝ) (θ : Fin K → Fin M → ℝ)
        (εCoeff : Fin K → Fin M → Fin N → ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin d))
        (y : Fin N → K₁),
      ∀ (u : V) (x : K₂),
        |G u x - ∑ k : Fin K, ∑ i : Fin M,
          c k i * (fun _ : ℝ ↦ c₀)
            (∑ j : Fin N, εCoeff k i j * (u : C(K₁, ℝ)) (y j) + θ k i) *
            (fun _ : ℝ ↦ c₀) (⟪ω k, (x : EuclideanSpace ℝ (Fin d))⟫_ℝ + ζ k)| < ε := by
  rintro ⟨M, N, K, c, ζ, θ, εCoeff, ω, _, h⟩
  let S : ℝ := ∑ k : Fin K, ∑ i : Fin M, c k i * c₀ * c₀
  have h₁ : |G u₀ x₁ - S| < ε := h u₀ x₁; have h₂ : |G u₀ x₂ - S| < ε := h u₀ x₂
  have htri : |G u₀ x₁ - G u₀ x₂| ≤ |G u₀ x₁ - S| + |G u₀ x₂ - S| := by
    calc |G u₀ x₁ - G u₀ x₂| = |(G u₀ x₁ - S) - (G u₀ x₂ - S)| := by ring_nf
      _ ≤ |G u₀ x₁ - S| + |G u₀ x₂ - S| := abs_sub _ _
  linarith

/-- **Explicit `1 / 2` uniform error lower bound for constant activations** on `K₁ = {(0 : ℝ)}`,
`K₂ = unitIntervalFin1`, and `V = {u_α | α ∈ [0, 1]}` against $G(u)(x) = x_0$. -/
theorem const_operator_approx_lower_bound_half (c₀ : ℝ) :
    let K₁ : Set ℝ := {0}
    let V : Set C(K₁, ℝ) := (fun α : ℝ ↦ ContinuousMap.const K₁ α) '' Set.Icc (0 : ℝ) 1
    let G : V → C(unitIntervalFin1, ℝ) := fun _ ↦
      ⟨fun x ↦ (x : EuclideanSpace ℝ (Fin 1)).ofLp 0,
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp continuous_subtype_val⟩
    ∀ {M N K : ℕ} (c : Fin K → Fin M → ℝ) (ζ : Fin K → ℝ) (θ : Fin K → Fin M → ℝ)
      (εCoeff : Fin K → Fin M → Fin N → ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin 1))
      (y : Fin N → K₁),
      BddAbove (Set.range fun ux : V × unitIntervalFin1 ↦
        |G ux.1 ux.2 - ∑ k : Fin K, ∑ i : Fin M,
          c k i * (fun _ : ℝ ↦ c₀)
            (∑ j : Fin N, εCoeff k i j * (ux.1 : C(K₁, ℝ)) (y j) + θ k i) *
            (fun _ : ℝ ↦ c₀) (⟪ω k, (ux.2 : EuclideanSpace ℝ (Fin 1))⟫_ℝ + ζ k)|) ∧
      (1 / 2 : ℝ) ≤ sSup (Set.range fun ux : V × unitIntervalFin1 ↦
        |G ux.1 ux.2 - ∑ k : Fin K, ∑ i : Fin M,
          c k i * (fun _ : ℝ ↦ c₀)
            (∑ j : Fin N, εCoeff k i j * (ux.1 : C(K₁, ℝ)) (y j) + θ k i) *
            (fun _ : ℝ ↦ c₀) (⟪ω k, (ux.2 : EuclideanSpace ℝ (Fin 1))⟫_ℝ + ζ k)|) := by
  intro K₁ V G M N K c ζ θ εCoeff ω y
  let S : ℝ := ∑ k : Fin K, ∑ i : Fin M, c k i * c₀ * c₀
  let err : V × unitIntervalFin1 → ℝ := fun ux ↦ |(ux.2 : EuclideanSpace ℝ (Fin 1)).ofLp 0 - S|
  change BddAbove (Set.range err) ∧ (1 / 2 : ℝ) ≤ sSup (Set.range err)
  have hbdd : BddAbove (Set.range err) := ⟨1 + |S|, by
    rintro _ ⟨ux, rfl⟩
    have htri := abs_sub ((ux.2 : EuclideanSpace ℝ (Fin 1)).ofLp 0) S
    rw [abs_of_nonneg ux.2.2.1] at htri
    linarith [ux.2.2.2]⟩
  refine ⟨hbdd, ?_⟩
  let u₀ : V := ⟨ContinuousMap.const K₁ 0, 0, by norm_num, rfl⟩
  let x₀ : unitIntervalFin1 := ⟨0, by simp [zero_le_one]⟩
  let x₁ : unitIntervalFin1 := ⟨WithLp.toLp 2 ![1], by simp [unitIntervalFin1]⟩
  have hle₀ : |0 - S| ≤ sSup (Set.range err) := le_csSup hbdd ⟨(u₀, x₀), rfl⟩
  have hle₁ : |1 - S| ≤ sSup (Set.range err) := le_csSup hbdd ⟨(u₀, x₁), rfl⟩
  have hsum : (1 : ℝ) ≤ |0 - S| + |1 - S| := by
    calc (1 : ℝ) = |(1 - S) - (0 - S)| := by norm_num
      _ ≤ |1 - S| + |0 - S| := abs_sub _ _
      _ = |0 - S| + |1 - S| := add_comm _ _
  linarith

/-- **Banach nonlinear operator witness** on `X = C(Set.Icc (0 : ℝ) 1, ℝ)` with explicit
non-additivity in the conclusion alongside `Real.tanh` and discontinuous
`PaperLib.Real.heavisideStep` approximation and constant-activation failure within `1 / 6`. -/
private theorem banach_nonlinear_operator_witness :
    let X := C(Set.Icc (0 : ℝ) 1, ℝ)
    ¬ FiniteDimensional ℝ X ∧
      ∃ (K₁ : Set X) (V : Set C(K₁, ℝ)) (G : V → C(unitIntervalFin1, ℝ)),
        IsCompact K₁ ∧ K₁.Nonempty ∧ IsCompact V ∧ Continuous G ∧
        (∃ (u₁ u₂ : C(K₁, ℝ)) (hu₁ : u₁ ∈ V) (hu₂ : u₂ ∈ V) (hu₁₂ : u₁ + u₂ ∈ V),
          G ⟨u₁ + u₂, hu₁₂⟩ ≠ G ⟨u₁, hu₁⟩ + G ⟨u₂, hu₂⟩) ∧
        (∃ (M N K : ℕ) (_ : 0 < M) (_ : 0 < N) (_ : 0 < K)
          (c : Fin K → Fin M → ℝ) (ζ : Fin K → ℝ) (θ : Fin K → Fin M → ℝ)
          (εCoeff : Fin K → Fin M → Fin N → ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin 1))
          (y : Fin N → K₁),
          ∀ (u : V) (x : unitIntervalFin1),
            |G u x - ∑ k : Fin K, ∑ i : Fin M,
              c k i * Real.tanh (∑ j : Fin N, εCoeff k i j * (u : C(K₁, ℝ)) (y j) + θ k i) *
                Real.tanh (⟪ω k, (x : EuclideanSpace ℝ (Fin 1))⟫_ℝ + ζ k)| < 1 / 10) ∧
        (∃ (M N K : ℕ) (_ : 0 < M) (_ : 0 < N) (_ : 0 < K)
          (c : Fin K → Fin M → ℝ) (ζ : Fin K → ℝ) (θ : Fin K → Fin M → ℝ)
          (εCoeff : Fin K → Fin M → Fin N → ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin 1))
          (y : Fin N → K₁),
          ∀ (u : V) (x : unitIntervalFin1),
            |G u x - ∑ k : Fin K, ∑ i : Fin M,
              c k i * heavisideStep (∑ j : Fin N, εCoeff k i j * (u : C(K₁, ℝ)) (y j) + θ k i) *
                heavisideStep (⟪ω k, (x : EuclideanSpace ℝ (Fin 1))⟫_ℝ + ζ k)| < 1 / 10) ∧
        (∀ c₀ : ℝ, ¬ ∃ (M N K : ℕ) (c : Fin K → Fin M → ℝ) (ζ : Fin K → ℝ)
          (θ : Fin K → Fin M → ℝ) (εCoeff : Fin K → Fin M → Fin N → ℝ)
          (ω : Fin K → EuclideanSpace ℝ (Fin 1)) (y : Fin N → K₁),
          ∀ (u : V) (x : unitIntervalFin1),
            |G u x - ∑ k : Fin K, ∑ i : Fin M,
              c k i * (fun _ : ℝ ↦ c₀)
                (∑ j : Fin N, εCoeff k i j * (u : C(K₁, ℝ)) (y j) + θ k i) *
                (fun _ : ℝ ↦ c₀)
                  (⟪ω k, (x : EuclideanSpace ℝ (Fin 1))⟫_ℝ + ζ k)| < 1 / 6) := by
  intro X
  obtain ⟨hinf, hK₁_ne, hK₁_c, -, -, -, hV_c, -, hnonlin, -, htw⟩ :=
    volterraOperator_witness (by norm_num : (0 : ℝ) < 1 / 10)
  refine ⟨hinf, volterraInputSet, volterraCompactSet, volterraOperator,
    hK₁_c, hK₁_ne, hV_c, continuous_volterraOperator, hnonlin,
    htw Real.tanh (by simp), htw heavisideStep (by simp), fun c₀ ↦ ?_⟩
  let u₁ : volterraCompactSet := ⟨volterraFunctional 1, ⟨1, by norm_num, rfl⟩⟩
  let x₀ : unitIntervalFin1 := ⟨0, by simp [zero_le_one]⟩
  let x₁ : unitIntervalFin1 := ⟨WithLp.toLp 2 ![1], by simp [unitIntervalFin1]⟩
  have hsep : 2 * (1 / 6 : ℝ) ≤ |volterraOperator u₁ x₀ - volterraOperator u₁ x₁| := by
    rw [volterraOperator_volterraFunctional_apply (by norm_num) x₀,
      volterraOperator_volterraFunctional_apply (by norm_num) x₁]
    simp [x₀, x₁]; norm_num
  exact not_exists_const_operator_approx volterraOperator c₀ u₁ x₀ x₁ hsep

end PaperLib.Real

namespace PaperLib.Polynomial

/-- **Polynomial-activation operator non-approximation sharpness**: for every polynomial `P : ℝ[X]`
of natural degree `m = P.natDegree`, there exists `ε₀ > 0` such that on `K₁ = {(0 : ℝ)}`,
`K₂ = PaperLib.Real.unitIntervalFin1`, and `V = {u_α | α ∈ [0, 1]} ⊆ C(K₁, ℝ)`, every Chen–Chen
operator network with activation `t ↦ P.eval t` incurs uniform `sSup` error at least `ε₀` against
BOTH $G_1(u)(x) = x_0^{m+1}$ and $G_2(u)(x) = (u(0))^{m+1}$. -/
theorem exists_pos_lower_bound_operator_approx (P : ℝ[X]) :
    let K₁ : Set ℝ := {0}
    let V : Set C(K₁, ℝ) := (fun α : ℝ ↦ ContinuousMap.const K₁ α) '' Set.Icc (0 : ℝ) 1
    let G₁ : V → C(Real.unitIntervalFin1, ℝ) := fun _ ↦
      ⟨fun x ↦ ((x : EuclideanSpace ℝ (Fin 1)).ofLp 0) ^ (P.natDegree + 1),
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp
          continuous_subtype_val).pow (P.natDegree + 1)⟩
    let G₂ : V → C(Real.unitIntervalFin1, ℝ) := fun u ↦
      ContinuousMap.const Real.unitIntervalFin1
        (((u : C(K₁, ℝ)) ⟨0, rfl⟩) ^ (P.natDegree + 1))
    ∃ ε₀ > 0, ∀ {M N K : ℕ} (c : Fin K → Fin M → ℝ) (ζ : Fin K → ℝ) (θ : Fin K → Fin M → ℝ)
      (εCoeff : Fin K → Fin M → Fin N → ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin 1))
      (y : Fin N → K₁),
      (BddAbove (Set.range fun ux : V × Real.unitIntervalFin1 ↦
        |G₁ ux.1 ux.2 - ∑ k : Fin K, ∑ i : Fin M,
          c k i * P.eval (∑ j : Fin N, εCoeff k i j * (ux.1 : C(K₁, ℝ)) (y j) + θ k i) *
            P.eval (⟪ω k, (ux.2 : EuclideanSpace ℝ (Fin 1))⟫_ℝ + ζ k)|) ∧
      ε₀ ≤ sSup (Set.range fun ux : V × Real.unitIntervalFin1 ↦
        |G₁ ux.1 ux.2 - ∑ k : Fin K, ∑ i : Fin M,
          c k i * P.eval (∑ j : Fin N, εCoeff k i j * (ux.1 : C(K₁, ℝ)) (y j) + θ k i) *
            P.eval (⟪ω k, (ux.2 : EuclideanSpace ℝ (Fin 1))⟫_ℝ + ζ k)|)) ∧
      (BddAbove (Set.range fun ux : V × Real.unitIntervalFin1 ↦
        |G₂ ux.1 ux.2 - ∑ k : Fin K, ∑ i : Fin M,
          c k i * P.eval (∑ j : Fin N, εCoeff k i j * (ux.1 : C(K₁, ℝ)) (y j) + θ k i) *
            P.eval (⟪ω k, (ux.2 : EuclideanSpace ℝ (Fin 1))⟫_ℝ + ζ k)|) ∧
      ε₀ ≤ sSup (Set.range fun ux : V × Real.unitIntervalFin1 ↦
        |G₂ ux.1 ux.2 - ∑ k : Fin K, ∑ i : Fin M,
          c k i * P.eval (∑ j : Fin N, εCoeff k i j * (ux.1 : C(K₁, ℝ)) (y j) + θ k i) *
            P.eval (⟪ω k, (ux.2 : EuclideanSpace ℝ (Fin 1))⟫_ℝ + ζ k)|)) := by
  intro K₁ V G₁ G₂
  obtain ⟨ε₀, hε₀, hlb⟩ := exists_pos_lower_bound_ridgeSubmodule P
  have : CompactSpace K₁ := isCompact_iff_compactSpace.mp isCompact_singleton
  have hconst_cont : Continuous (fun α : ℝ ↦ ContinuousMap.const K₁ α) := by
    have heq : (fun α : ℝ ↦ ContinuousMap.const K₁ α) = fun α : ℝ ↦ α • (1 : C(K₁, ℝ)) := by
      ext α z; simp
    rw [heq]; exact continuous_id.smul continuous_const
  have hV_comp : IsCompact V := isCompact_Icc.image hconst_cont
  have : CompactSpace V := isCompact_iff_compactSpace.mp hV_comp
  have : CompactSpace Real.unitIntervalFin1 :=
    isCompact_iff_compactSpace.mp Real.isCompact_unitIntervalFin1
  refine ⟨ε₀, hε₀, fun {M N K} c ζ θ εCoeff ω y ↦ ?_⟩
  let net : V × Real.unitIntervalFin1 → ℝ := fun ux ↦
    ∑ k : Fin K, ∑ i : Fin M,
      c k i * P.eval (∑ j : Fin N, εCoeff k i j * (ux.1 : C(K₁, ℝ)) (y j) + θ k i) *
        P.eval (⟪ω k, (ux.2 : EuclideanSpace ℝ (Fin 1))⟫_ℝ + ζ k)
  have hnet_cont : Continuous net := by
    dsimp only [net]
    fun_prop
  have hbdd_of_cont : ∀ {F : V × Real.unitIntervalFin1 → ℝ}, Continuous F →
      BddAbove (Set.range fun ux ↦ |F ux - net ux|) := fun {F} hF ↦ by
    let errC : C(V × Real.unitIntervalFin1, ℝ) := ⟨fun ux ↦ |F ux - net ux|, (hF.sub hnet_cont).abs⟩
    exact ⟨‖errC‖, by
      rintro _ ⟨ux, rfl⟩
      exact (le_abs_self (errC ux)).trans
        (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm errC ux)⟩
  have hbdd₁ := hbdd_of_cont
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp
      (continuous_subtype_val.comp continuous_snd)).pow (P.natDegree + 1))
  have hbdd₂ := hbdd_of_cont
    (((continuous_eval_const (⟨0, rfl⟩ : K₁)).comp
      (continuous_subtype_val.comp continuous_fst)).pow (P.natDegree + 1))
  refine ⟨⟨hbdd₁, ?_⟩, ⟨hbdd₂, ?_⟩⟩
  · let u₀ : V := ⟨ContinuousMap.const K₁ 0, 0, by norm_num, rfl⟩
    let h₁ : ℝ → ℝ := Real.ridgeComb (fun s ↦ P.eval s)
      (fun k : Fin K ↦ ∑ i : Fin M,
        c k i * P.eval (∑ j : Fin N, εCoeff k i j * (u₀ : C(K₁, ℝ)) (y j) + θ k i))
      (fun k : Fin K ↦ (ω k).ofLp 0) ζ
    have hge₁ := (hlb h₁ (Real.ridgeComb_mem_ridgeSubmodule _ _ _ _)).2
    refine hge₁.trans (csSup_le (Set.range_nonempty _) ?_)
    rintro _ ⟨t, rfl⟩
    let xt : Real.unitIntervalFin1 := ⟨WithLp.toLp 2 ![(t : ℝ)], t.2⟩
    have hnet_eq : net (u₀, xt) = h₁ (t : ℝ) := by
      simp only [net, h₁, Real.ridgeComb_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      congr 2; rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [xt, dotProduct, mul_comm]
    have hG₁_eq : G₁ u₀ xt = (t : ℝ) ^ (P.natDegree + 1) := rfl
    have hle₁ : |(t : ℝ) ^ (P.natDegree + 1) - h₁ (t : ℝ)| ≤
        sSup (Set.range fun ux : V × Real.unitIntervalFin1 ↦ |G₁ ux.1 ux.2 - net ux|) := by
      rw [← hG₁_eq, ← hnet_eq]
      exact le_csSup hbdd₁ ⟨(u₀, xt), rfl⟩
    exact hle₁
  · let x₀ : Real.unitIntervalFin1 := ⟨0, by simp [zero_le_one]⟩
    let h₂ : ℝ → ℝ := fun α ↦ ∑ k : Fin K, ∑ i : Fin M,
      (c k i * P.eval (ζ k)) * P.eval ((∑ j : Fin N, εCoeff k i j) * α + θ k i)
    have hh₂ : h₂ ∈ Real.ridgeSubmodule (fun s ↦ P.eval s) := by
      have heq : h₂ = ∑ k : Fin K, ∑ i : Fin M,
          (c k i * P.eval (ζ k)) •
            (fun α : ℝ ↦ P.eval ((∑ j : Fin N, εCoeff k i j) * α + θ k i)) := by
        ext α; simp [h₂, Finset.sum_apply]
      rw [heq, Real.ridgeSubmodule_def]
      exact Submodule.sum_mem _ fun k _ ↦ Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨(∑ j, εCoeff k i j, θ k i), rfl⟩)
    refine (hlb h₂ hh₂).2.trans (csSup_le (Set.range_nonempty _) ?_)
    rintro _ ⟨α, rfl⟩
    let uα : V := ⟨ContinuousMap.const K₁ (α : ℝ), (α : ℝ), α.2, rfl⟩
    have hnet_eq : net (uα, x₀) = h₂ (α : ℝ) := by
      simp only [net, h₂, x₀, inner_zero_right, zero_add]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hsum_α : (∑ j : Fin N, εCoeff k i j * (uα : C(K₁, ℝ)) (y j)) =
          (∑ j : Fin N, εCoeff k i j) * (α : ℝ) := (Finset.sum_mul _ _ _).symm
      rw [hsum_α]; ring
    have hG₂_eq : G₂ uα x₀ = (α : ℝ) ^ (P.natDegree + 1) := rfl
    have hle₂ : |(α : ℝ) ^ (P.natDegree + 1) - h₂ (α : ℝ)| ≤
        sSup (Set.range fun ux : V × Real.unitIntervalFin1 ↦ |G₂ ux.1 ux.2 - net ux|) := by
      rw [← hG₂_eq, ← hnet_eq]
      exact le_csSup hbdd₂ ⟨(uα, x₀), rfl⟩
    exact hle₂

end PaperLib.Polynomial

namespace PaperLib.Real

/-! ### 3. Sharpness of Compactness of `V ⊆ C(K₁, ℝ)` -/

/-- The closed unit ball `Metric.closedBall (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) 1` is NOT compact in
`C(Set.Icc (0 : ℝ) 1, ℝ)` (by Riesz's theorem and infinite-dimensionality). -/
theorem not_isCompact_closedBall_continuousMap_Icc_zero_one :
    ¬ IsCompact (Metric.closedBall (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) 1) := fun hcomp ↦
  not_finiteDimensional_continuousMap_Icc_zero_one
    (FiniteDimensional.of_isCompact_closedBall₀ ℝ zero_lt_one hcomp)

/-- Continuous linear integral operator $G(u)(0) = \int_0^1 u(t)\,dt$ on the closed unit ball of
`C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
def unitBallIntegralOp
    (u : Metric.closedBall (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) 1) :
    C(({(0 : EuclideanSpace ℝ (Fin 1))} : Set (EuclideanSpace ℝ (Fin 1))), ℝ) :=
  ContinuousMap.const ({(0 : EuclideanSpace ℝ (Fin 1))} : Set (EuclideanSpace ℝ (Fin 1)))
    (∫ t in (0 : ℝ)..1, (u : C(Set.Icc (0 : ℝ) 1, ℝ))
      ⟨max 0 (min 1 t), le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩)

/-- Definitional unfolding of `PaperLib.Real.unitBallIntegralOp`. -/
theorem unitBallIntegralOp_def
    (u : Metric.closedBall (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) 1) :
    unitBallIntegralOp u =
      ContinuousMap.const ({(0 : EuclideanSpace ℝ (Fin 1))} : Set (EuclideanSpace ℝ (Fin 1)))
        (∫ t in (0 : ℝ)..1, (u : C(Set.Icc (0 : ℝ) 1, ℝ))
          ⟨max 0 (min 1 t), le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩) := by rfl

/-- Pointwise evaluation of `PaperLib.Real.unitBallIntegralOp`. -/
@[simp, grind =] theorem unitBallIntegralOp_apply
    (u : Metric.closedBall (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) 1)
    (x : ({(0 : EuclideanSpace ℝ (Fin 1))} : Set (EuclideanSpace ℝ (Fin 1)))) :
    unitBallIntegralOp u x =
      ∫ t in (0 : ℝ)..1, (u : C(Set.Icc (0 : ℝ) 1, ℝ))
        ⟨max 0 (min 1 t), le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩ := by rfl

/-- `PaperLib.Real.unitBallIntegralOp` is `1`-Lipschitz, hence continuous. -/
theorem lipschitzWith_unitBallIntegralOp :
    have : CompactSpace ({(0 : EuclideanSpace ℝ (Fin 1))} : Set (EuclideanSpace ℝ (Fin 1))) :=
      isCompact_iff_compactSpace.mp isCompact_singleton
    LipschitzWith 1 unitBallIntegralOp := by
  intro _
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x ↦ ?_
  rw [ContinuousMap.sub_apply, unitBallIntegralOp_apply, unitBallIntegralOp_apply]
  let cl : ℝ → Set.Icc (0 : ℝ) 1 := fun t ↦
    ⟨max 0 (min 1 t), le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩
  have hcl : Continuous cl := by dsimp only [cl]; fun_prop
  have hsub_int : (∫ t in (0 : ℝ)..1, (u : C(Set.Icc (0 : ℝ) 1, ℝ)) (cl t)) -
        (∫ t in (0 : ℝ)..1, (v : C(Set.Icc (0 : ℝ) 1, ℝ)) (cl t)) =
      ∫ t in (0 : ℝ)..1, ((u : C(Set.Icc (0 : ℝ) 1, ℝ)) (cl t) -
        (v : C(Set.Icc (0 : ℝ) 1, ℝ)) (cl t)) :=
    (intervalIntegral.integral_sub (μ := MeasureTheory.volume)
      ((u.1.continuous.comp hcl).intervalIntegrable 0 1)
      ((v.1.continuous.comp hcl).intervalIntegrable 0 1)).symm
  rw [hsub_int]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := ‖(u : C(Set.Icc (0 : ℝ) 1, ℝ)) - (v : C(Set.Icc (0 : ℝ) 1, ℝ))‖)
    fun t _ ↦ ContinuousMap.norm_coe_le_norm (u.1 - v.1) (cl t)

/-- Continuity of `PaperLib.Real.unitBallIntegralOp`. -/
theorem continuous_unitBallIntegralOp : Continuous unitBallIntegralOp := by
  have : CompactSpace ({(0 : EuclideanSpace ℝ (Fin 1))} : Set (EuclideanSpace ℝ (Fin 1))) :=
    isCompact_iff_compactSpace.mp isCompact_singleton
  exact lipschitzWith_unitBallIntegralOp.continuous

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
      rw [Finset.sum_insert his, Finset.prod_insert his]
      have hih := ih (fun j hj ↦ ha0 j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ ha1 j (Finset.mem_insert_of_mem hj))
      have hmul : (1 - a i) * (1 - ∑ j ∈ s, a j) ≤ (1 - a i) * ∏ j ∈ s, (1 - a j) :=
        mul_le_mul_of_nonneg_left hih (sub_nonneg.mpr (ha1 i (Finset.mem_insert_self i s)))
      nlinarith [ha0 i (Finset.mem_insert_self i s),
        Finset.sum_nonneg fun j hj ↦ ha0 j (Finset.mem_insert_of_mem hj)]

/-- **Finite-sensor lower bound on the noncompact closed unit ball**: for every sensor count
`N : ℕ`, sensor tuple `y : Fin N → Set.Icc (0 : ℝ) 1`, and arbitrary map `H : (Fin N → ℝ) → ℝ`,
there exists `u` in the closed unit ball `Metric.closedBall (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) 1` such
that `|G(u)(0) - H(u ∘ y)| ≥ 1 / 2`. -/
theorem exists_mem_closedBall_integral_sub_sensor_ge_half {N : ℕ}
    (y : Fin N → Set.Icc (0 : ℝ) 1) (H : (Fin N → ℝ) → ℝ) :
    ∃ (u : C(Set.Icc (0 : ℝ) 1, ℝ))
      (hu : u ∈ Metric.closedBall (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) 1),
      (1 / 2 : ℝ) ≤ |unitBallIntegralOp ⟨u, hu⟩ ⟨0, rfl⟩ - H (fun j ↦ u (y j))| := by
  let L : ℝ := 4 * ((N : ℝ) + 1); have hL_pos : 0 < L := by positivity
  let φ : Fin N → ℝ → ℝ := fun j t ↦ min 1 (L * |t - (y j : ℝ)|)
  let a : Fin N → ℝ → ℝ := fun j t ↦ 1 - φ j t
  have hφ_cont : ∀ j : Fin N, Continuous (φ j) := fun j ↦ by dsimp only [φ]; fun_prop
  have ha_cont : ∀ j : Fin N, Continuous (a j) := fun j ↦ continuous_const.sub (hφ_cont j)
  have hφ_nonneg : ∀ (j : Fin N) (t : ℝ), 0 ≤ φ j t := fun j t ↦
    le_min zero_le_one (mul_nonneg hL_pos.le (abs_nonneg _))
  have hφ_le_one : ∀ (j : Fin N) (t : ℝ), φ j t ≤ 1 := fun _ _ ↦ min_le_left 1 _
  have ha_nonneg : ∀ (j : Fin N) (t : ℝ), 0 ≤ a j t := fun j t ↦ sub_nonneg.mpr (hφ_le_one j t)
  have ha_le_one : ∀ (j : Fin N) (t : ℝ), a j t ≤ 1 := fun j t ↦ by
    dsimp only [a]; linarith [hφ_nonneg j t]
  let uPlus : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ ∏ j : Fin N, φ j (t : ℝ), by fun_prop⟩
  have huPlus_norm : ‖uPlus‖ ≤ 1 := by
    refine (ContinuousMap.norm_le uPlus zero_le_one).mpr fun t ↦ ?_
    change |∏ j : Fin N, φ j (t : ℝ)| ≤ 1
    have hp0 : 0 ≤ ∏ j : Fin N, φ j (t : ℝ) := Finset.prod_nonneg fun j _ ↦ hφ_nonneg j (t : ℝ)
    have hp1 : ∏ j : Fin N, φ j (t : ℝ) ≤ 1 := by
      refine Finset.induction_on (Finset.univ : Finset (Fin N)) (by simp) fun j s hjs ih ↦ ?_
      rw [Finset.prod_insert hjs]
      exact (mul_le_mul (hφ_le_one j (t : ℝ)) ih (Finset.prod_nonneg fun i _ ↦ hφ_nonneg i (t : ℝ))
        zero_le_one).trans_eq (mul_one 1)
    rwa [abs_of_nonneg hp0]
  have huPlus_mem : uPlus ∈ Metric.closedBall (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) 1 := by
    rwa [Metric.mem_closedBall, dist_zero_right]
  have huMinus_mem : -uPlus ∈ Metric.closedBall (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) 1 := by
    rwa [Metric.mem_closedBall, dist_zero_right, norm_neg]
  have huPlus_y : (fun j : Fin N ↦ uPlus (y j)) = 0 := by
    ext j; exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [φ])
  have huMinus_y : (fun j : Fin N ↦ (-uPlus) (y j)) = 0 := by
    ext j; change -(uPlus (y j)) = 0; simp [congrFun huPlus_y j]
  have hint_a : ∀ j : Fin N, ∫ t in (0 : ℝ)..1, a j t ≤ 1 / (2 * ((N : ℝ) + 1)) := fun j ↦ by
    let r : ℝ := L⁻¹; have hr_pos : 0 < r := inv_pos.mpr hL_pos
    let lo : ℝ := (y j : ℝ) - r; let hi : ℝ := (y j : ℝ) + r
    let A : ℝ := min 0 lo; let B : ℝ := max 1 hi
    have hint_int : ∀ p q : ℝ, IntervalIntegrable (a j) MeasureTheory.volume p q :=
      fun p q ↦ (ha_cont j).intervalIntegrable p q
    have hA0 : A ≤ 0 := min_le_left 0 lo; have h1B : 1 ≤ B := le_max_left 1 hi
    have hAlo : A ≤ lo := min_le_right 0 lo; have hhiB : hi ≤ B := le_max_right 1 hi
    have hlohi : lo ≤ hi := by dsimp only [lo, hi]; linarith
    have hnonneg_int : ∀ {p q : ℝ}, p ≤ q → 0 ≤ ∫ t in p..q, a j t := fun {p q} hpq ↦
      intervalIntegral.integral_nonneg hpq fun t _ ↦ ha_nonneg j t
    have hsplit₁ : (∫ t in A..0, a j t) + (∫ t in (0 : ℝ)..1, a j t) + ∫ t in (1 : ℝ)..B, a j t =
        ∫ t in A..B, a j t := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hint_int A 0) (hint_int 0 1),
        intervalIntegral.integral_add_adjacent_intervals (hint_int A 1) (hint_int 1 B)]
    have hle_AB : ∫ t in (0 : ℝ)..1, a j t ≤ ∫ t in A..B, a j t := by
      linarith [hnonneg_int hA0, hnonneg_int h1B]
    have hsplit₂ : (∫ t in A..lo, a j t) + (∫ t in lo..hi, a j t) + ∫ t in hi..B, a j t =
        ∫ t in A..B, a j t := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hint_int A lo) (hint_int lo hi),
        intervalIntegral.integral_add_adjacent_intervals (hint_int A hi) (hint_int hi B)]
    have hvan_left : ∫ t in A..lo, a j t = 0 := by
      have hcongr : Set.EqOn (a j) (fun _ ↦ (0 : ℝ)) (Set.uIcc A lo) := fun t ht ↦ by
        rw [Set.uIcc_of_le hAlo] at ht
        have hge : r ≤ |t - (y j : ℝ)| := by
          have hle_neg : t - (y j : ℝ) ≤ -r := by dsimp only [lo] at ht; linarith [ht.2]
          have := le_abs_self (-(t - (y j : ℝ))); rw [abs_neg] at this; linarith
        have hmul : 1 ≤ L * |t - (y j : ℝ)| :=
          (mul_inv_cancel₀ hL_pos.ne').symm.trans_le (mul_le_mul_of_nonneg_left hge hL_pos.le)
        simp [a, φ, min_eq_left hmul]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    have hvan_right : ∫ t in hi..B, a j t = 0 := by
      have hcongr : Set.EqOn (a j) (fun _ ↦ (0 : ℝ)) (Set.uIcc hi B) := fun t ht ↦ by
        rw [Set.uIcc_of_le hhiB] at ht
        have hge : r ≤ |t - (y j : ℝ)| :=
          (by dsimp only [hi] at ht; linarith [ht.1] : r ≤ t - (y j : ℝ)).trans (le_abs_self _)
        have hmul : 1 ≤ L * |t - (y j : ℝ)| :=
          (mul_inv_cancel₀ hL_pos.ne').symm.trans_le (mul_le_mul_of_nonneg_left hge hL_pos.le)
        simp [a, φ, min_eq_left hmul]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    have hmid : ∫ t in lo..hi, a j t ≤ hi - lo := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := lo) (b := hi) (C := 1)
        fun t _ ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (ha_nonneg j t)]; exact ha_le_one j t
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlohi), one_mul] at h1
      exact (le_abs_self _).trans h1
    have hwidth : hi - lo = 1 / (2 * ((N : ℝ) + 1)) := by
      dsimp only [hi, lo, r, L]; field_simp; ring
    linarith
  have hI_plus : (1 / 2 : ℝ) ≤ unitBallIntegralOp ⟨uPlus, huPlus_mem⟩ ⟨0, rfl⟩ := by
    rw [unitBallIntegralOp_apply]
    have hcongr : Set.EqOn
        (fun t : ℝ ↦ (uPlus : C(Set.Icc (0 : ℝ) 1, ℝ))
          ⟨max 0 (min 1 t), le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩)
        (fun t : ℝ ↦ ∏ j : Fin N, (1 - a j t)) (Set.uIcc 0 1) := fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hmax : max 0 (min 1 t) = t := by rw [min_eq_right ht.2, max_eq_right ht.1]
      change (∏ j : Fin N, φ j (max 0 (min 1 t))) = ∏ j : Fin N, (1 - a j t)
      rw [hmax]; exact Finset.prod_congr rfl fun j _ ↦ by dsimp only [a]; ring
    rw [intervalIntegral.integral_congr hcongr]
    have hprod_cont : Continuous (fun t : ℝ ↦ ∏ j : Fin N, (1 - a j t)) := by fun_prop
    have hsum_cont : Continuous (fun t : ℝ ↦ ∑ j : Fin N, a j t) := by fun_prop
    have hmono : ∫ t in (0 : ℝ)..1, (1 - ∑ j : Fin N, a j t) ≤
        ∫ t in (0 : ℝ)..1, ∏ j : Fin N, (1 - a j t) :=
      intervalIntegral.integral_mono_on zero_le_one
        ((continuous_const.sub hsum_cont).intervalIntegrable 0 1)
        (hprod_cont.intervalIntegrable 0 1) fun t _ ↦
          one_sub_sum_le_prod_one_sub Finset.univ (fun j _ ↦ ha_nonneg j t)
            (fun j _ ↦ ha_le_one j t)
    have hlin_int : ∫ t in (0 : ℝ)..1, (1 - ∑ j : Fin N, a j t) =
        1 - ∑ j : Fin N, ∫ t in (0 : ℝ)..1, a j t := by
      have hsum_int : ∫ t in (0 : ℝ)..1, ∑ j : Fin N, a j t =
          ∑ j : Fin N, ∫ t in (0 : ℝ)..1, a j t := by
        refine Finset.induction_on (Finset.univ : Finset (Fin N)) (by simp) fun j s hjs ih ↦ ?_
        simp_rw [Finset.sum_insert hjs]
        have ih_cont : Continuous (fun t ↦ ∑ i ∈ s, a i t) := by fun_prop
        rw [intervalIntegral.integral_add ((ha_cont j).intervalIntegrable 0 1)
          (ih_cont.intervalIntegrable 0 1), ih]
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        (hsum_cont.intervalIntegrable 0 1), intervalIntegral.integral_const, hsum_int]; simp
    have hsum_le : (∑ j : Fin N, ∫ t in (0 : ℝ)..1, a j t) ≤ 1 / 2 := by
      calc (∑ j : Fin N, ∫ t in (0 : ℝ)..1, a j t)
          ≤ ∑ _j : Fin N, (1 / (2 * ((N : ℝ) + 1))) := Finset.sum_le_sum fun j _ ↦ hint_a j
        _ = (N : ℝ) / (2 * ((N : ℝ) + 1)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
        _ ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith [Nat.cast_nonneg (α := ℝ) N]
    linarith
  have hI_minus : unitBallIntegralOp ⟨-uPlus, huMinus_mem⟩ ⟨0, rfl⟩ =
      -unitBallIntegralOp ⟨uPlus, huPlus_mem⟩ ⟨0, rfl⟩ := by
    rw [unitBallIntegralOp_apply, unitBallIntegralOp_apply, ← intervalIntegral.integral_neg]; rfl
  rcases le_or_gt (H 0) 0 with hH | hH
  · refine ⟨uPlus, huPlus_mem, ?_⟩; rw [huPlus_y]
    exact (by linarith : 1 / 2 ≤ unitBallIntegralOp ⟨uPlus, huPlus_mem⟩ ⟨0, rfl⟩ - H 0).trans
      (le_abs_self _)
  · refine ⟨-uPlus, huMinus_mem, ?_⟩; rw [huMinus_y, hI_minus]
    exact (by linarith : 1 / 2 ≤ -(-unitBallIntegralOp ⟨uPlus, huPlus_mem⟩ ⟨0, rfl⟩ - H 0)).trans
      (neg_le_abs _)

/-- **Failure of Branch–Trunk (DeepONet) approximation on the noncompact closed unit ball**: for
every `ε ≤ 1 / 2`, no finite-sensor branch–trunk network approximates
`PaperLib.Real.unitBallIntegralOp` within `ε` on
`Metric.closedBall (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) 1`. -/
theorem not_exists_branch_trunk_approx_closedBall {ε : ℝ} (hε_le : ε ≤ 1 / 2) :
    let K₁ : Set ℝ := Set.Icc 0 1; let K₂ : Set (EuclideanSpace ℝ (Fin 1)) := {0}
    let V : Set C(K₁, ℝ) := Metric.closedBall 0 1
    ¬ ∃ (N K : ℕ) (y : Fin N → K₁)
        (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
        (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin K)),
      ∀ (u : V) (x : K₂),
        |unitBallIntegralOp u x -
          ⟪g (WithLp.toLp 2 fun j ↦ (u : C(K₁, ℝ)) (y j)),
            f (x : EuclideanSpace ℝ (Fin 1))⟫_ℝ| < ε := by
  intro K₁ K₂ V ⟨N, K, y, g, f, h⟩
  let H : (Fin N → ℝ) → ℝ := fun v ↦ ⟪g (WithLp.toLp 2 v), f 0⟫_ℝ
  obtain ⟨u, hu, hge⟩ := exists_mem_closedBall_integral_sub_sensor_ge_half y H
  have hlt := h ⟨u, hu⟩ ⟨0, rfl⟩; dsimp only [H] at hge; linarith

/-- **Failure of Chen–Chen operator approximation on the noncompact closed unit ball**: for every
activation `g : ℝ → ℝ` and every `ε ≤ 1 / 2`, no Chen–Chen operator network approximates
`PaperLib.Real.unitBallIntegralOp` within `ε` on
`Metric.closedBall (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) 1`. -/
theorem not_exists_operator_approx_closedBall (g : ℝ → ℝ) {ε : ℝ} (hε_le : ε ≤ 1 / 2) :
    let K₁ : Set ℝ := Set.Icc 0 1; let K₂ : Set (EuclideanSpace ℝ (Fin 1)) := {0}
    let V : Set C(K₁, ℝ) := Metric.closedBall 0 1
    ¬ ∃ (M N K : ℕ) (c : Fin K → Fin M → ℝ) (ζ : Fin K → ℝ) (θ : Fin K → Fin M → ℝ)
        (εCoeff : Fin K → Fin M → Fin N → ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin 1))
        (y : Fin N → K₁),
      ∀ (u : V) (x : K₂),
        |unitBallIntegralOp u x - ∑ k : Fin K, ∑ i : Fin M,
          c k i * g (∑ j : Fin N, εCoeff k i j * (u : C(K₁, ℝ)) (y j) + θ k i) *
            g (⟪ω k, (x : EuclideanSpace ℝ (Fin 1))⟫_ℝ + ζ k)| < ε := by
  intro K₁ K₂ V ⟨M, N, K, c, ζ, θ, εCoeff, ω, y, h⟩
  let H : (Fin N → ℝ) → ℝ := fun v ↦ ∑ k : Fin K, ∑ i : Fin M,
    c k i * g (∑ j : Fin N, εCoeff k i j * v j + θ k i) *
      g (⟪ω k, (0 : EuclideanSpace ℝ (Fin 1))⟫_ℝ + ζ k)
  obtain ⟨u, hu, hge⟩ := exists_mem_closedBall_integral_sub_sensor_ge_half y H
  have hlt := h ⟨u, hu⟩ ⟨0, rfl⟩; dsimp only [H] at hge; linarith

/-- The unbounded space `Set.univ : Set C({(0 : ℝ)}, ℝ)` is NOT compact. -/
theorem not_isCompact_univ_continuousMap_singleton_zero :
    ¬ IsCompact (Set.univ : Set C(({(0 : ℝ)} : Set ℝ), ℝ)) := by
  have : CompactSpace ({(0 : ℝ)} : Set ℝ) := isCompact_iff_compactSpace.mp isCompact_singleton
  intro hcomp
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : C(({(0 : ℝ)} : Set ℝ), ℝ))
  let B : ℝ := max 0 R + 1; have hB_pos : 0 < B := by positivity
  let u : C(({(0 : ℝ)} : Set ℝ), ℝ) := ContinuousMap.const ({(0 : ℝ)} : Set ℝ) B
  have hu_le : ‖u‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR (Set.mem_univ u)
  have hu_ge : B ≤ ‖u‖ := by
    simpa [u, Real.norm_eq_abs, abs_of_pos hB_pos] using ContinuousMap.norm_coe_le_norm u ⟨0, rfl⟩
  have : max 0 R < B := by dsimp only [B]; linarith
  linarith [le_max_right 0 R]

/-- Continuous evaluation operator $G(u)(0) = u(0)$ on the unbounded space
`Set.univ : Set C({(0 : ℝ)}, ℝ)`. -/
def singletonEvalOp (u : (Set.univ : Set C(({(0 : ℝ)} : Set ℝ), ℝ))) :
    C(({(0 : EuclideanSpace ℝ (Fin 1))} : Set (EuclideanSpace ℝ (Fin 1))), ℝ) :=
  ContinuousMap.const ({(0 : EuclideanSpace ℝ (Fin 1))} : Set (EuclideanSpace ℝ (Fin 1)))
    ((u : C(({(0 : ℝ)} : Set ℝ), ℝ)) ⟨0, rfl⟩)

/-- Definitional unfolding of `PaperLib.Real.singletonEvalOp`. -/
theorem singletonEvalOp_def (u : (Set.univ : Set C(({(0 : ℝ)} : Set ℝ), ℝ))) :
    singletonEvalOp u =
      ContinuousMap.const ({(0 : EuclideanSpace ℝ (Fin 1))} : Set (EuclideanSpace ℝ (Fin 1)))
        ((u : C(({(0 : ℝ)} : Set ℝ), ℝ)) ⟨0, rfl⟩) := by rfl

/-- Pointwise evaluation of `PaperLib.Real.singletonEvalOp`. -/
@[simp, grind =] theorem singletonEvalOp_apply (u : (Set.univ : Set C(({(0 : ℝ)} : Set ℝ), ℝ)))
    (x : ({(0 : EuclideanSpace ℝ (Fin 1))} : Set (EuclideanSpace ℝ (Fin 1)))) :
    singletonEvalOp u x = (u : C(({(0 : ℝ)} : Set ℝ), ℝ)) ⟨0, rfl⟩ := by rfl

/-- Continuity of `PaperLib.Real.singletonEvalOp`. -/
theorem continuous_singletonEvalOp : Continuous singletonEvalOp := by
  have : CompactSpace ({(0 : ℝ)} : Set ℝ) := isCompact_iff_compactSpace.mp isCompact_singleton
  have : CompactSpace ({(0 : EuclideanSpace ℝ (Fin 1))} : Set (EuclideanSpace ℝ (Fin 1))) :=
    isCompact_iff_compactSpace.mp isCompact_singleton
  let pt0 : ({(0 : ℝ)} : Set ℝ) := ⟨0, rfl⟩
  let f1 : C(({(0 : EuclideanSpace ℝ (Fin 1))} : Set (EuclideanSpace ℝ (Fin 1))), ℝ) := 1
  have heq : singletonEvalOp = fun u : (Set.univ : Set C(({(0 : ℝ)} : Set ℝ), ℝ)) ↦
      ((u : C(({(0 : ℝ)} : Set ℝ), ℝ)) pt0) • f1 := by ext u x; simp [pt0, f1]
  have hsc : Continuous (fun u : (Set.univ : Set C(({(0 : ℝ)} : Set ℝ), ℝ)) ↦
      (u : C(({(0 : ℝ)} : Set ℝ), ℝ)) pt0) :=
    (continuous_eval_const pt0).comp continuous_subtype_val
  rw [heq]; exact hsc.smul continuous_const

/-- **Failure of Chen–Chen operator approximation on unbounded `V = Set.univ`** for every bounded
activation `g : ℝ → ℝ` and every `ε > 0`. -/
theorem not_exists_operator_approx_univ_of_bounded {g : ℝ → ℝ}
    (hbdd : ∃ B : ℝ, ∀ t : ℝ, |g t| ≤ B) {ε : ℝ} (hε : 0 < ε) :
    let K₁ : Set ℝ := {0}; let K₂ : Set (EuclideanSpace ℝ (Fin 1)) := {0}
    let V : Set C(K₁, ℝ) := Set.univ
    ¬ ∃ (M N K : ℕ) (c : Fin K → Fin M → ℝ) (ζ : Fin K → ℝ) (θ : Fin K → Fin M → ℝ)
        (εCoeff : Fin K → Fin M → Fin N → ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin 1))
        (y : Fin N → K₁),
      ∀ (u : V) (x : K₂),
        |singletonEvalOp u x - ∑ k : Fin K, ∑ i : Fin M,
          c k i * g (∑ j : Fin N, εCoeff k i j * (u : C(K₁, ℝ)) (y j) + θ k i) *
            g (⟪ω k, (x : EuclideanSpace ℝ (Fin 1))⟫_ℝ + ζ k)| < ε := by
  intro K₁ K₂ V ⟨M, N, K, c, ζ, θ, εCoeff, ω, y, h⟩
  obtain ⟨B₀, hB₀⟩ := hbdd; let B : ℝ := max 0 B₀
  have hg_le : ∀ t : ℝ, |g t| ≤ B := fun t ↦ (hB₀ t).trans (le_max_right 0 B₀)
  let L : ℝ := ∑ k : Fin K, ∑ i : Fin M, |c k i| * B * B
  let uStar : V := ⟨ContinuousMap.const K₁ (L + ε), Set.mem_univ _⟩; let x₀ : K₂ := ⟨0, rfl⟩
  let S : ℝ := ∑ k : Fin K, ∑ i : Fin M,
    c k i * g (∑ j : Fin N, εCoeff k i j * (uStar : C(K₁, ℝ)) (y j) + θ k i) *
      g (⟪ω k, (x₀ : EuclideanSpace ℝ (Fin 1))⟫_ℝ + ζ k)
  have hnet_le : |S| ≤ L := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hg_le _) (abs_nonneg _)) (hg_le _)
      (abs_nonneg _) (by positivity)
  have hlt : |L + ε - S| < ε := by
    have h0 := h uStar x₀
    have hval : singletonEvalOp uStar x₀ = L + ε := rfl
    have hS : (∑ k : Fin K, ∑ i : Fin M,
        c k i * g (∑ j : Fin N, εCoeff k i j * (uStar : C(K₁, ℝ)) (y j) + θ k i) *
          g (⟪ω k, (x₀ : EuclideanSpace ℝ (Fin 1))⟫_ℝ + ζ k)) = S := rfl
    rwa [hval, hS] at h0
  rw [abs_of_pos (by linarith [(abs_le.mp hnet_le).2])] at hlt
  linarith [(abs_le.mp hnet_le).2]

end PaperLib.Real
