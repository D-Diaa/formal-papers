module

public import PaperLib.Dynamics.Circle.HomeomorphLift

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Piecewise Smooth Circle Homeomorphisms, Jump Ratios, and Break Equivalence

One-sided derivatives (`Dynamics.leftDeriv`, `Dynamics.rightDeriv`), jump ratios
(`Dynamics.circleJumpRatio`, `Dynamics.circleMapJumpRatio`), break-point sets
(`Dynamics.circleBreakPoints`), unconditional and zero-mean-nonlinearity jump-ratio product
identities, break equivalence (`Dynamics.IsBreakEquiv`), piecewise-$C^r$ circle classes, and
concrete `[Nontrivial]` witnesses and sharpness counterexamples.

## Main declarations

- `Dynamics.leftDeriv`, `Dynamics.rightDeriv`, `Dynamics.circleJumpRatio`,
  `Dynamics.circleMapJumpRatio`, `Dynamics.circleBreakPoints`: one-sided derivatives on `ℝ`, jump
  ratios $\sigma_F(x) = DF_-(x) / DF_+(x)$, quotient descent to `UnitAddCircle`, and break sets.
- `Dynamics.branchLogSlopeDiffSum`, `Dynamics.prod_circleJumpRatio_eq_prod_branchRatio`,
  `Dynamics.prod_circleJumpRatio_eq_exp_branchLogSlopeDiffSum`,
  `Dynamics.prod_circleJumpRatio_eq_one_of_branchLogSlopeDiffSum_eq_zero`,
  `Dynamics.IsPiecewiseContDiffLift`, `Dynamics.prod_circleJumpRatio_plCircleLift_eq_one`:
  exact telescoping identity $\prod_i \sigma_F(u_i) = \exp(\mathcal{N}(F))$ for degree-$1$ lifts,
  the zero-mean-nonlinearity / piecewise-affine specialization $\prod_i \sigma_F(u_i) = 1$, and
  slope/jump-ratio formulas for `Dynamics.plCircleLift`.
- `Dynamics.IsBreakEquiv`, `Dynamics.HasExactBreakCount`, `Dynamics.HasDisjointBreakOrbits`,
  `Dynamics.IsPiecewiseSmoothCircleClass`: break equivalence and the class $P^r_d(\mathbb{T})$.
- Concrete `[Nontrivial]` witnesses and sharpness counterexamples (`Dynamics.pwWitnessHomeo`,
  `Dynamics.pwWitnessHomeo_breakPoints_and_prod`, `Dynamics.not_isBreakEquiv_pwWitnessHomeo_refl`,
  `Dynamics.pwCounterCircle`, `Dynamics.prod_circleMapJumpRatio_pwCounterCircle`).
-/

@[expose] public section

namespace Dynamics

open Function Set

section OneSidedDerivAndJumpRatio

/-- Left-hand derivative $DF_-(x) = \lim_{y \uparrow x} \frac{F(y) - F(x)}{y - x}$. -/
noncomputable def leftDeriv (F : ℝ → ℝ) (x : ℝ) : ℝ := derivWithin F (Iio x) x

/-- Definitional equality for `Dynamics.leftDeriv`. -/
lemma leftDeriv_def (F : ℝ → ℝ) (x : ℝ) : leftDeriv F x = derivWithin F (Iio x) x := rfl

/-- Right-hand derivative $DF_+(x) = \lim_{y \downarrow x} \frac{F(y) - F(x)}{y - x}$. -/
noncomputable def rightDeriv (F : ℝ → ℝ) (x : ℝ) : ℝ := derivWithin F (Ioi x) x

/-- Definitional equality for `Dynamics.rightDeriv`. -/
lemma rightDeriv_def (F : ℝ → ℝ) (x : ℝ) : rightDeriv F x = derivWithin F (Ioi x) x := rfl

/-- `leftDeriv F x` agrees with `derivWithin F (Set.Iic x) x`. -/
lemma leftDeriv_eq_derivWithin_Iic (F : ℝ → ℝ) (x : ℝ) :
    leftDeriv F x = derivWithin F (Iic x) x := by
  rw [leftDeriv_def]; by_cases h : DifferentiableWithinAt ℝ F (Iio x) x
  · exact (h.hasDerivWithinAt.Iic_of_Iio.derivWithin (uniqueDiffWithinAt_Iic x)).symm
  · have hIic : ¬ DifferentiableWithinAt ℝ F (Iic x) x := fun hd ↦
      h (hasDerivWithinAt_Iio_iff_Iic.mpr hd.hasDerivWithinAt).differentiableWithinAt
    rw [derivWithin_zero_of_not_differentiableWithinAt h,
      derivWithin_zero_of_not_differentiableWithinAt hIic]

/-- `rightDeriv F x` agrees with `derivWithin F (Set.Ici x) x`. -/
lemma rightDeriv_eq_derivWithin_Ici (F : ℝ → ℝ) (x : ℝ) :
    rightDeriv F x = derivWithin F (Ici x) x := derivWithin_Ioi_eq_Ici F x

/-- At a point of two-sided differentiability, `leftDeriv F x = deriv F x`. -/
lemma leftDeriv_eq_deriv_of_differentiableAt {F : ℝ → ℝ} {x : ℝ}
    (hF : DifferentiableAt ℝ F x) : leftDeriv F x = deriv F x :=
  hF.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio x)

/-- At a point of two-sided differentiability, `rightDeriv F x = deriv F x`. -/
lemma rightDeriv_eq_deriv_of_differentiableAt {F : ℝ → ℝ} {x : ℝ}
    (hF : DifferentiableAt ℝ F x) : rightDeriv F x = deriv F x :=
  hF.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi x)

/-- For $a < b$, `rightDeriv F a` coincides with `derivWithin F (Set.Icc a b) a`. -/
lemma rightDeriv_eq_derivWithin_Icc_of_lt {F : ℝ → ℝ} {a b : ℝ} (hab : a < b) :
    rightDeriv F a = derivWithin F (Icc a b) a := by
  rw [rightDeriv_eq_derivWithin_Ici]; exact (derivWithin_inter (Iic_mem_nhds hab)).symm

/-- For $a < b$, `leftDeriv F b` coincides with `derivWithin F (Set.Icc a b) b`. -/
lemma leftDeriv_eq_derivWithin_Icc_of_lt {F : ℝ → ℝ} {a b : ℝ} (hab : a < b) :
    leftDeriv F b = derivWithin F (Icc a b) b := by
  rw [leftDeriv_eq_derivWithin_Iic,
    show Icc a b = Iic b ∩ Ici a from Set.inter_comm (Ici a) (Iic b)]
  exact (derivWithin_inter (Ici_mem_nhds hab)).symm

/-- If $F(t + c) = F(t) + d$ for all $t$, then `leftDeriv F (x + c) = leftDeriv F x`. -/
lemma leftDeriv_add_const_of_forall_add {F : ℝ → ℝ} {c d : ℝ}
    (hF : ∀ t : ℝ, F (t + c) = F t + d) (x : ℝ) : leftDeriv F (x + c) = leftDeriv F x := by
  rw [leftDeriv_def, leftDeriv_def]
  have hsh : derivWithin (fun t ↦ F (t + c)) (Iio x) x = derivWithin F (Iio (x + c)) (x + c) := by
    rw [derivWithin_comp_add_const]; congr 1; ext y
    simp [Set.mem_vadd_set_iff_neg_vadd_mem, add_comm]
  rw [← hsh, show (fun t ↦ F (t + c)) = fun t ↦ F t + d from funext hF, derivWithin_add_const]

/-- If $F(t + c) = F(t) + d$ for all $t$, then `rightDeriv F (x + c) = rightDeriv F x`. -/
lemma rightDeriv_add_const_of_forall_add {F : ℝ → ℝ} {c d : ℝ}
    (hF : ∀ t : ℝ, F (t + c) = F t + d) (x : ℝ) : rightDeriv F (x + c) = rightDeriv F x := by
  rw [rightDeriv_def, rightDeriv_def]
  have hsh : derivWithin (fun t ↦ F (t + c)) (Ioi x) x = derivWithin F (Ioi (x + c)) (x + c) := by
    rw [derivWithin_comp_add_const]; congr 1; ext y
    simp [Set.mem_vadd_set_iff_neg_vadd_mem, add_comm]
  rw [← hsh, show (fun t ↦ F (t + c)) = fun t ↦ F t + d from funext hF, derivWithin_add_const]

/-- Adding a constant in the codomain leaves `leftDeriv` unchanged. -/
lemma leftDeriv_add_const (F : ℝ → ℝ) (c x : ℝ) :
    leftDeriv (fun t ↦ F t + c) x = leftDeriv F x :=
  derivWithin_add_const (f := F) (s := Iio x) (x := x) c

/-- Adding a constant in the codomain leaves `rightDeriv` unchanged. -/
lemma rightDeriv_add_const (F : ℝ → ℝ) (c x : ℝ) :
    rightDeriv (fun t ↦ F t + c) x = rightDeriv F x :=
  derivWithin_add_const (f := F) (s := Ioi x) (x := x) c

/-- Jump ratio $\sigma_F(x) = DF_-(x) / DF_+(x)$ of $F : \mathbb{R} \to \mathbb{R}$ at $x$. -/
noncomputable def circleJumpRatio (F : ℝ → ℝ) (x : ℝ) : ℝ := leftDeriv F x / rightDeriv F x

/-- Definitional equality for `Dynamics.circleJumpRatio`. -/
lemma circleJumpRatio_def (F : ℝ → ℝ) (x : ℝ) :
    circleJumpRatio F x = leftDeriv F x / rightDeriv F x := rfl

/-- Expression of `circleJumpRatio F x` via closed one-sided intervals `Iic x` and `Ici x`. -/
lemma circleJumpRatio_eq_div_Iic_Ici (F : ℝ → ℝ) (x : ℝ) :
    circleJumpRatio F x = derivWithin F (Iic x) x / derivWithin F (Ici x) x := by
  rw [circleJumpRatio_def, leftDeriv_eq_derivWithin_Iic, rightDeriv_eq_derivWithin_Ici]

/-- Positivity of `circleJumpRatio F x` when both one-sided derivatives are strictly positive. -/
lemma circleJumpRatio_pos {F : ℝ → ℝ} {x : ℝ} (hL : 0 < leftDeriv F x)
    (hR : 0 < rightDeriv F x) : 0 < circleJumpRatio F x := div_pos hL hR

/-- If `F` is differentiable at `x` with nonzero derivative, then `circleJumpRatio F x = 1`. -/
lemma circleJumpRatio_eq_one_of_differentiableAt {F : ℝ → ℝ} {x : ℝ}
    (hF : DifferentiableAt ℝ F x) (hne : deriv F x ≠ 0) : circleJumpRatio F x = 1 := by
  rw [circleJumpRatio_def, leftDeriv_eq_deriv_of_differentiableAt hF,
    rightDeriv_eq_deriv_of_differentiableAt hF, div_self hne]

/-- For a continuous lift `F` of a circle map, `circleJumpRatio F` is $\mathbb{Z}$-periodic. -/
lemma circleJumpRatio_add_int_of_isCircleMapLift {F : ℝ → ℝ}
    {f : UnitAddCircle → UnitAddCircle} (hF : IsCircleMapLift F f) (x : ℝ) (k : ℤ) :
    circleJumpRatio F (x + k) = circleJumpRatio F x := by
  have hshift : ∀ t : ℝ, F (t + (k : ℝ)) = F t + (k : ℝ) * (circleLiftDegree F : ℝ) :=
    fun t ↦ hF.map_add_int_eq_add_mul_degree t k
  rw [circleJumpRatio_def, leftDeriv_add_const_of_forall_add hshift x,
    rightDeriv_add_const_of_forall_add hshift x, ← circleJumpRatio_def]

/-- Any two continuous lifts of the same circle map have identical jump ratios at every point. -/
lemma circleJumpRatio_eq_of_isCircleMapLift {F₁ F₂ : ℝ → ℝ}
    {f : UnitAddCircle → UnitAddCircle} (h₁ : IsCircleMapLift F₁ f) (h₂ : IsCircleMapLift F₂ f)
    (x : ℝ) : circleJumpRatio F₁ x = circleJumpRatio F₂ x := by
  obtain ⟨k, hk⟩ := h₁.exists_int_sub_eq_of_isCircleMapLift h₂
  rw [circleJumpRatio_def, show F₁ = fun t ↦ F₂ t + (k : ℝ) from funext hk,
    leftDeriv_add_const, rightDeriv_add_const, ← circleJumpRatio_def]

/-- Jump ratio $\sigma_f(z)$ on `UnitAddCircle`, evaluated on `circleMapLift f` at $[0, 1)$. -/
noncomputable def circleMapJumpRatio (f : UnitAddCircle → UnitAddCircle) (z : UnitAddCircle) : ℝ :=
  circleJumpRatio (circleMapLift f) (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)

/-- Definitional equality for `Dynamics.circleMapJumpRatio`. -/
lemma circleMapJumpRatio_def (f : UnitAddCircle → UnitAddCircle) (z : UnitAddCircle) :
    circleMapJumpRatio f z =
      circleJumpRatio (circleMapLift f) (AddCircle.equivIco (1 : ℝ) 0 z : ℝ) := rfl

/-- For any continuous lift `F` of `f` and $x \in \mathbb{R}$,
`circleMapJumpRatio f (x : UnitAddCircle) = circleJumpRatio F x`. -/
lemma circleMapJumpRatio_coe_eq_of_isCircleMapLift {F : ℝ → ℝ}
    {f : UnitAddCircle → UnitAddCircle} (hF : IsCircleMapLift F f) (x : ℝ) :
    circleMapJumpRatio f (x : UnitAddCircle) = circleJumpRatio F x := by
  have hlift := isCircleMapLift_circleMapLift hF.continuous_circleMap
  set r : ℝ := (AddCircle.equivIco (1 : ℝ) 0 (x : UnitAddCircle) : ℝ)
  obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub x r).mp
    (AddCircle.coe_equivIco (y := (x : UnitAddCircle))).symm
  rw [circleMapJumpRatio_def, circleJumpRatio_eq_of_isCircleMapLift hlift hF r,
    show x = r + k by linarith, circleJumpRatio_add_int_of_isCircleMapLift hF r k]

/-- Set of break points $BP(f) = \{z \in \mathbb{S} \mid \sigma_f(z) \neq 1\}$ of $f$. -/
def circleBreakPoints (f : UnitAddCircle → UnitAddCircle) : Set UnitAddCircle :=
  {z : UnitAddCircle | circleMapJumpRatio f z ≠ 1}

/-- Definitional equality for `Dynamics.circleBreakPoints`. -/
lemma circleBreakPoints_def (f : UnitAddCircle → UnitAddCircle) :
    circleBreakPoints f = {z : UnitAddCircle | circleMapJumpRatio f z ≠ 1} := rfl

/-- Membership characterization for `Dynamics.circleBreakPoints`. -/
@[simp, grind =] lemma mem_circleBreakPoints_iff {f : UnitAddCircle → UnitAddCircle}
    {z : UnitAddCircle} : z ∈ circleBreakPoints f ↔ circleMapJumpRatio f z ≠ 1 := Iff.rfl

/-- Lift membership characterization for `Dynamics.circleBreakPoints`. -/
lemma coe_mem_circleBreakPoints_iff_of_isCircleMapLift {F : ℝ → ℝ}
    {f : UnitAddCircle → UnitAddCircle} (hF : IsCircleMapLift F f) (x : ℝ) :
    (x : UnitAddCircle) ∈ circleBreakPoints f ↔ circleJumpRatio F x ≠ 1 := by
  rw [mem_circleBreakPoints_iff, circleMapJumpRatio_coe_eq_of_isCircleMapLift hF]

/-- Every rigid rotation has empty break-point set. -/
theorem circleBreakPoints_circleRotation_eq_empty (α : ℝ) :
    circleBreakPoints (circleRotation α) = ∅ := by
  ext z; induction z using QuotientAddGroup.induction_on with | H x =>
  rw [coe_mem_circleBreakPoints_iff_of_isCircleMapLift
    (isCircleDeg1MapLift_circleRotation α).toIsCircleMapLift,
    circleJumpRatio_eq_one_of_differentiableAt (by fun_prop) (by simp)]; simp

end OneSidedDerivAndJumpRatio

section JumpRatioProduct

variable {d : ℕ} [NeZero d]

/-- Branchwise logarithmic derivative variation $\sum_{k=0}^{d-1} \bigl(\log DF_-(\hat{x}_{k+1}) -
\log DF_+(\hat{x}_k)\bigr)$ across `extCircleNodes x`. -/
noncomputable def branchLogSlopeDiffSum (F : ℝ → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ k : Fin d, (Real.log (leftDeriv F (extCircleNodes x k.succ)) -
    Real.log (rightDeriv F (extCircleNodes x k.castSucc)))

/-- Definitional equality for `Dynamics.branchLogSlopeDiffSum`. -/
lemma branchLogSlopeDiffSum_def (F : ℝ → ℝ) (x : Fin d → ℝ) :
    branchLogSlopeDiffSum F x = ∑ k : Fin d, (Real.log (leftDeriv F (extCircleNodes x k.succ)) -
      Real.log (rightDeriv F (extCircleNodes x k.castSucc))) := rfl

private lemma prod_leftDeriv_extCircleNodes_eq (F : ℝ → ℝ) (x : Fin d → ℝ)
    (hper : ∀ t : ℝ, F (t + 1) = F t + 1) :
    ∏ k : Fin d, leftDeriv F (extCircleNodes x k.castSucc) =
      ∏ k : Fin d, leftDeriv F (extCircleNodes x k.succ) := by
  let g : Fin (d + 1) → ℝ := fun m ↦ leftDeriv F (extCircleNodes x m)
  have hgl : g 0 = g (Fin.last d) := by
    dsimp only [g]
    rw [extCircleNodes_zero, extCircleNodes_last, leftDeriv_add_const_of_forall_add hper]
  by_cases hg0 : g 0 = 0
  · have hL : ∏ k : Fin d, g k.castSucc = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ⟨0, NeZero.pos d⟩) (by simpa using hg0)
    have hR : ∏ k : Fin d, g k.succ = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩) <| by
        rw [show (⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩ : Fin d).succ = Fin.last d from
          Fin.ext (Nat.sub_add_cancel (NeZero.pos d)), ← hgl, hg0]
    exact hL.trans hR.symm
  · have h1 := Fin.prod_univ_succ g; have h2 := Fin.prod_univ_castSucc g
    rw [← hgl] at h2; exact (mul_left_cancel₀ hg0 (by rw [← h1, h2, mul_comm])).symm

/-- **Telescoping jump-ratio product identity.** For any degree-$1$ map $F$, the product of jump
ratios at `extCircleNodes x` equals the product of endpoint branch ratios
$DF_-(\hat{x}_{k+1}) / DF_+(\hat{x}_k)$. -/
theorem prod_circleJumpRatio_eq_prod_branchRatio {F : ℝ → ℝ} {x : Fin d → ℝ}
    (hper : ∀ t : ℝ, F (t + 1) = F t + 1) :
    ∏ k : Fin d, circleJumpRatio F (extCircleNodes x k.castSucc) =
      ∏ k : Fin d, (leftDeriv F (extCircleNodes x k.succ) /
        rightDeriv F (extCircleNodes x k.castSucc)) := by
  simp only [circleJumpRatio_def, Finset.prod_div_distrib]
  rw [prod_leftDeriv_extCircleNodes_eq F x hper]

/-- **Exponential mean-nonlinearity formula for jump-ratio products.** For any degree-$1$ lift
$F$ with positive one-sided endpoint derivatives,
$\prod_{k=0}^{d-1} \sigma_F(x_k) = \exp(\mathrm{branchLogSlopeDiffSum}(F, x))$. -/
theorem prod_circleJumpRatio_eq_exp_branchLogSlopeDiffSum {F : ℝ → ℝ} {x : Fin d → ℝ}
    (hper : ∀ t : ℝ, F (t + 1) = F t + 1)
    (hL : ∀ k : Fin d, 0 < leftDeriv F (extCircleNodes x k.succ))
    (hR : ∀ k : Fin d, 0 < rightDeriv F (extCircleNodes x k.castSucc)) :
    ∏ k : Fin d, circleJumpRatio F (extCircleNodes x k.castSucc) =
      Real.exp (branchLogSlopeDiffSum F x) := by
  rw [prod_circleJumpRatio_eq_prod_branchRatio hper, branchLogSlopeDiffSum_def, Real.exp_sum]
  exact Finset.prod_congr rfl fun k _ ↦ by
    rw [Real.exp_sub, Real.exp_log (hL k), Real.exp_log (hR k)]

/-- When `branchLogSlopeDiffSum F x = 0`, the product of jump ratios around the circle is `1`. -/
theorem prod_circleJumpRatio_eq_one_of_branchLogSlopeDiffSum_eq_zero {F : ℝ → ℝ} {x : Fin d → ℝ}
    (hper : ∀ t : ℝ, F (t + 1) = F t + 1)
    (hL : ∀ k : Fin d, 0 < leftDeriv F (extCircleNodes x k.succ))
    (hR : ∀ k : Fin d, 0 < rightDeriv F (extCircleNodes x k.castSucc))
    (hzero : branchLogSlopeDiffSum F x = 0) :
    ∏ k : Fin d, circleJumpRatio F (extCircleNodes x k.castSucc) = 1 := by
  rw [prod_circleJumpRatio_eq_exp_branchLogSlopeDiffSum hper hL hR, hzero, Real.exp_zero]

/-- Whenever each branch has $DF_-(\hat{x}_{k+1}) = DF_+(\hat{x}_k)$, the jump-ratio product
equals $1$. -/
theorem prod_circleJumpRatio_eq_one_of_branch_deriv_eq {F : ℝ → ℝ} {x : Fin d → ℝ}
    (hper : ∀ t : ℝ, F (t + 1) = F t + 1)
    (hR : ∀ k : Fin d, 0 < rightDeriv F (extCircleNodes x k.castSucc))
    (heq : ∀ k : Fin d, leftDeriv F (extCircleNodes x k.succ) =
      rightDeriv F (extCircleNodes x k.castSucc)) :
    ∏ k : Fin d, circleJumpRatio F (extCircleNodes x k.castSucc) = 1 := by
  rw [prod_circleJumpRatio_eq_prod_branchRatio hper]
  exact Finset.prod_eq_one fun k _ ↦ by rw [heq k, div_self (hR k).ne']

/-- A degree-$1$ map $F : \mathbb{R} \to \mathbb{R}$ is a piecewise-$C^r$ lift with respect to
ordered cyclic nodes $x : \mathrm{Fin}\, d \to \mathbb{R}$ ($d \ge 1$) if $F(t + 1) = F(t) + 1$
and on every closed branch $[\hat{x}_k, \hat{x}_{k+1}]$, $F$ is $C^r$ with positive
within-derivative. -/
def IsPiecewiseContDiffLift (r : ℕ∞) (F : ℝ → ℝ) (x : Fin d → ℝ) : Prop :=
  StrictMono x ∧ x ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩ < x ⟨0, NeZero.pos d⟩ + 1 ∧
    (∀ t : ℝ, F (t + 1) = F t + 1) ∧ ∀ k : Fin d,
      ContDiffOn ℝ r F (Icc (extCircleNodes x k.castSucc) (extCircleNodes x k.succ)) ∧
      ∀ t ∈ Icc (extCircleNodes x k.castSucc) (extCircleNodes x k.succ),
        0 < derivWithin F (Icc (extCircleNodes x k.castSucc) (extCircleNodes x k.succ)) t

/-- Definitional equality for `Dynamics.IsPiecewiseContDiffLift`. -/
lemma isPiecewiseContDiffLift_def (r : ℕ∞) (F : ℝ → ℝ) (x : Fin d → ℝ) :
    IsPiecewiseContDiffLift r F x = (StrictMono x ∧
      x ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩ < x ⟨0, NeZero.pos d⟩ + 1 ∧
      (∀ t : ℝ, F (t + 1) = F t + 1) ∧ ∀ k : Fin d,
        ContDiffOn ℝ r F (Icc (extCircleNodes x k.castSucc) (extCircleNodes x k.succ)) ∧
        ∀ t ∈ Icc (extCircleNodes x k.castSucc) (extCircleNodes x k.succ),
          0 < derivWithin F (Icc (extCircleNodes x k.castSucc) (extCircleNodes x k.succ)) t) := rfl

/-- Characterization of `Dynamics.IsPiecewiseContDiffLift`. -/
@[simp, grind =] lemma isPiecewiseContDiffLift_iff (r : ℕ∞) (F : ℝ → ℝ) (x : Fin d → ℝ) :
    IsPiecewiseContDiffLift r F x ↔ StrictMono x ∧
      x ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩ < x ⟨0, NeZero.pos d⟩ + 1 ∧
      (∀ t : ℝ, F (t + 1) = F t + 1) ∧ ∀ k : Fin d,
        ContDiffOn ℝ r F (Icc (extCircleNodes x k.castSucc) (extCircleNodes x k.succ)) ∧
        ∀ t ∈ Icc (extCircleNodes x k.castSucc) (extCircleNodes x k.succ),
          0 < derivWithin F (Icc (extCircleNodes x k.castSucc) (extCircleNodes x k.succ)) t :=
  Iff.rfl

/-- For a piecewise-$C^r$ lift ($1 \le r$), all break points lie among the projected nodes
$e(x_k)$. -/
theorem circleBreakPoints_subset_range_of_isPiecewiseContDiffLift {r : ℕ∞} (hr : 1 ≤ r)
    {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle} {x : Fin d → ℝ}
    (hF : IsCircleMapLift F f) (hpw : IsPiecewiseContDiffLift r F x) :
    circleBreakPoints f ⊆ Set.range (fun k : Fin d ↦ (x k : UnitAddCircle)) := by
  rcases hpw with ⟨hx, hx_span, hper, hbr⟩
  intro z hz; induction z using QuotientAddGroup.induction_on with | H u =>
  rw [coe_mem_circleBreakPoints_iff_of_isCircleMapLift hF] at hz
  set v : ℝ := x ⟨0, NeZero.pos d⟩ + Int.fract (u - x ⟨0, NeZero.pos d⟩)
  have hv_mem : v ∈ Ico (x ⟨0, NeZero.pos d⟩) (x ⟨0, NeZero.pos d⟩ + 1) :=
    ⟨by linarith [Int.fract_nonneg (u - x ⟨0, NeZero.pos d⟩)],
      by linarith [Int.fract_lt_one (u - x ⟨0, NeZero.pos d⟩)]⟩
  have huv : (u : UnitAddCircle) = (v : UnitAddCircle) :=
    (UnitAddCircle.coe_eq_coe_iff_exists_int_sub u v).mpr
      ⟨⌊u - x ⟨0, NeZero.pos d⟩⌋, by dsimp only [v]; rw [Int.fract]; ring⟩
  have hv_jr : circleJumpRatio F v ≠ 1 := by
    rwa [← circleMapJumpRatio_coe_eq_of_isCircleMapLift hF v, ← huv,
      circleMapJumpRatio_coe_eq_of_isCircleMapLift hF u]
  obtain ⟨k, hk⟩ := exists_subinterval_of_mem_Icc ⟨hv_mem.1, hv_mem.2.le⟩
  by_cases hv_left : v = extCircleNodes x k.castSucc
  · exact ⟨k, by rw [huv, hv_left, extCircleNodes_castSucc]⟩
  · by_cases hv_right : v = extCircleNodes x k.succ
    · refine ⟨⟨(k.1 + 1) % d, Nat.mod_lt _ (NeZero.pos d)⟩, ?_⟩; rw [huv, hv_right]
      rcases Fin.eq_castSucc_or_eq_last k.succ with ⟨j, hj⟩ | hlast
      · have hjv : j.1 = (k.1 + 1) % d := by
          have := congrArg Fin.val hj; rw [Fin.val_succ, Fin.val_castSucc] at this
          rw [← this, Nat.mod_eq_of_lt (by omega)]
        rw [hj, extCircleNodes_castSucc]; congr 1; exact Fin.ext hjv.symm
      · have hk1 : (k.1 + 1) % d = 0 := by
          have := congrArg Fin.val hlast; rw [Fin.val_succ, Fin.val_last] at this
          rw [this, Nat.mod_self]
        rw [hlast, extCircleNodes_last, AddCircle.coe_add_period]
        congr 1; exact Fin.ext (by simp [hk1])
    · exfalso
      have hv_Ioo : v ∈ Ioo (extCircleNodes x k.castSucc) (extCircleNodes x k.succ) :=
        ⟨lt_of_le_of_ne hk.1 (Ne.symm hv_left), lt_of_le_of_ne hk.2 hv_right⟩
      have hr0 : (r : WithTop ℕ∞) ≠ 0 :=
        WithTop.coe_ne_zero.mpr fun hzero ↦ absurd (hzero ▸ hr) (by decide)
      have hdiffAt : DifferentiableAt ℝ F v :=
        ((hbr k).1.differentiableOn hr0 v hk).differentiableAt (Icc_mem_nhds hv_Ioo.1 hv_Ioo.2)
      have hpos := (hbr k).2 v hk
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hv_Ioo.1 hv_Ioo.2)] at hpos
      exact hv_jr (circleJumpRatio_eq_one_of_differentiableAt hdiffAt hpos.ne')

/-- For a piecewise-$C^r$ lift ($1 \le r$) of $f$ on `extCircleNodes x`, the product of circle
jump ratios over any finite set `s` containing `circleBreakPoints f` equals
`Real.exp (branchLogSlopeDiffSum F x)`. -/
theorem prod_circleMapJumpRatio_eq_exp_of_subset {r : ℕ∞} (hr : 1 ≤ r)
    {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle} {x : Fin d → ℝ}
    (hF : IsCircleMapLift F f) (hpw : IsPiecewiseContDiffLift r F x)
    {s : Finset UnitAddCircle} (hs : circleBreakPoints f ⊆ (s : Set UnitAddCircle)) :
    ∏ z ∈ s, circleMapJumpRatio f z = Real.exp (branchLogSlopeDiffSum F x) := by
  classical
  rcases hpw with ⟨hx, hx_span, hper, hbr⟩
  have hsm := strictMono_extCircleNodes hx hx_span
  have hL : ∀ k : Fin d, 0 < leftDeriv F (extCircleNodes x k.succ) := fun k ↦ by
    have hstep := hsm (Fin.castSucc_lt_succ (i := k))
    rw [leftDeriv_eq_derivWithin_Icc_of_lt hstep]; exact (hbr k).2 _ ⟨hstep.le, le_rfl⟩
  have hR : ∀ k : Fin d, 0 < rightDeriv F (extCircleNodes x k.castSucc) := fun k ↦ by
    have hstep := hsm (Fin.castSucc_lt_succ (i := k))
    rw [rightDeriv_eq_derivWithin_Icc_of_lt hstep]; exact (hbr k).2 _ ⟨le_rfl, hstep.le⟩
  let uFin : Finset UnitAddCircle := Finset.univ.image (fun k : Fin d ↦ (x k : UnitAddCircle))
  have hinj : Injective (fun k : Fin d ↦ (x k : UnitAddCircle)) := fun i j hij ↦ by
    have hmem : ∀ l : Fin d, x l ∈ Ico (x ⟨0, NeZero.pos d⟩) (x ⟨0, NeZero.pos d⟩ + 1) :=
      fun l ↦ ⟨hx.monotone (Fin.zero_le l),
        (hx.monotone (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt l.2))).trans_lt hx_span⟩
    exact hx.injective (UnitAddCircle.injOn_coe_Ico (x ⟨0, NeZero.pos d⟩) (hmem i) (hmem j) hij)
  have hprod_uFin : ∏ z ∈ uFin, circleMapJumpRatio f z = Real.exp (branchLogSlopeDiffSum F x) := by
    rw [Finset.prod_image (fun i _ j _ hij ↦ hinj hij)]
    simpa only [circleMapJumpRatio_coe_eq_of_isCircleMapLift hF, extCircleNodes_castSucc] using
      prod_circleJumpRatio_eq_exp_branchLogSlopeDiffSum hper hL hR
  have hbp_sub : circleBreakPoints f ⊆ (uFin : Set UnitAddCircle) := fun z hz ↦ by
    obtain ⟨k, rfl⟩ :=
      circleBreakPoints_subset_range_of_isPiecewiseContDiffLift hr hF ⟨hx, hx_span, hper, hbr⟩ hz
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
  have hprod_eq : ∀ t : Finset UnitAddCircle, s ∩ uFin ⊆ t →
      ∏ z ∈ t, circleMapJumpRatio f z = ∏ z ∈ (s ∩ uFin), circleMapJumpRatio f z :=
    fun t hsub ↦ (Finset.prod_subset hsub fun z _ hnz ↦ by
      have hnot : z ∉ circleBreakPoints f := fun hbp ↦
        hnz (Finset.mem_inter.mpr ⟨hs hbp, hbp_sub hbp⟩)
      simpa only [mem_circleBreakPoints_iff, not_not] using hnot).symm
  rw [hprod_eq s Finset.inter_subset_left, ← hprod_eq uFin Finset.inter_subset_right, hprod_uFin]

section PiecewiseLinearSlopes

variable {x y : Fin d → ℝ} (hx : StrictMono x)
variable (hx_span : x ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩ < x ⟨0, NeZero.pos d⟩ + 1)
variable (hy : StrictMono y)
variable (hy_span : y ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩ < y ⟨0, NeZero.pos d⟩ + 1)

include hx hx_span in
private lemma plCircleLift_eq_affine_on_Icc (k : Fin d) :
    EqOn (plCircleLift x y) (fun w ↦ extCircleNodes y k.castSucc +
        ((extCircleNodes y k.succ - extCircleNodes y k.castSucc) /
          (extCircleNodes x k.succ - extCircleNodes x k.castSucc)) *
        (w - extCircleNodes x k.castSucc))
      (Icc (extCircleNodes x k.castSucc) (extCircleNodes x k.succ)) := fun w hw ↦ by
  have hsmX := strictMono_extCircleNodes hx hx_span
  have hw0 : x ⟨0, NeZero.pos d⟩ ≤ w := by
    rw [← extCircleNodes_zero x]; exact (hsmX.monotone (Fin.zero_le _)).trans hw.1
  have hwl : w ≤ x ⟨0, NeZero.pos d⟩ + 1 := by
    rw [← extCircleNodes_last x]; exact hw.2.trans (hsmX.monotone (Fin.le_last _))
  rw [plCircleLift_eq_plCircleBase_of_mem_Icc y hx hx_span ⟨hw0, hwl⟩,
    plCircleBase_eq_affine_of_mem_Icc y hx hx_span k hw]; ring

include hx hx_span in
private lemma hasDerivWithinAt_plCircleLift_Icc (k : Fin d) {w : ℝ}
    (hw : w ∈ Icc (extCircleNodes x k.castSucc) (extCircleNodes x k.succ)) :
    HasDerivWithinAt (plCircleLift x y)
      ((extCircleNodes y k.succ - extCircleNodes y k.castSucc) /
        (extCircleNodes x k.succ - extCircleNodes x k.castSucc))
      (Icc (extCircleNodes x k.castSucc) (extCircleNodes x k.succ)) w := by
  let s := (extCircleNodes y k.succ - extCircleNodes y k.castSucc) /
    (extCircleNodes x k.succ - extCircleNodes x k.castSucc)
  have haff : HasDerivAt
      (fun t ↦ extCircleNodes y k.castSucc + s * (t - extCircleNodes x k.castSucc)) s w := by
    simpa using (((hasDerivAt_id w).sub_const _).const_mul s).const_add
      (extCircleNodes y k.castSucc)
  exact haff.hasDerivWithinAt.congr (plCircleLift_eq_affine_on_Icc hx hx_span k)
    (plCircleLift_eq_affine_on_Icc hx hx_span k hw)

include hx hx_span in
/-- Right derivative of `plCircleLift x y` at node $\hat{x}_k$ ($k : \mathrm{Fin}\, d$). -/
theorem rightDeriv_plCircleLift (k : Fin d) :
    rightDeriv (plCircleLift x y) (extCircleNodes x k.castSucc) =
      (extCircleNodes y k.succ - extCircleNodes y k.castSucc) /
        (extCircleNodes x k.succ - extCircleNodes x k.castSucc) := by
  have hstep := sub_pos.mp (extCircleNodes_step_pos hx hx_span k)
  rw [rightDeriv_eq_derivWithin_Icc_of_lt hstep]
  exact (hasDerivWithinAt_plCircleLift_Icc hx hx_span k ⟨le_rfl, hstep.le⟩).derivWithin
    (uniqueDiffOn_Icc hstep _ ⟨le_rfl, hstep.le⟩)

include hx hx_span in
/-- Left derivative of `plCircleLift x y` at node $\hat{x}_{k+1}$ ($k : \mathrm{Fin}\, d$). -/
theorem leftDeriv_plCircleLift (k : Fin d) :
    leftDeriv (plCircleLift x y) (extCircleNodes x k.succ) =
      (extCircleNodes y k.succ - extCircleNodes y k.castSucc) /
        (extCircleNodes x k.succ - extCircleNodes x k.castSucc) := by
  have hstep := sub_pos.mp (extCircleNodes_step_pos hx hx_span k)
  rw [leftDeriv_eq_derivWithin_Icc_of_lt hstep]
  exact (hasDerivWithinAt_plCircleLift_Icc hx hx_span k ⟨hstep.le, le_rfl⟩).derivWithin
    (uniqueDiffOn_Icc hstep _ ⟨hstep.le, le_rfl⟩)

include hx hx_span hy hy_span in
/-- `plCircleLift x y` is a piecewise-$C^\infty$ degree-$1$ lift on `extCircleNodes x`. -/
theorem isPiecewiseContDiffLift_plCircleLift : IsPiecewiseContDiffLift ⊤ (plCircleLift x y) x := by
  refine ⟨hx, hx_span, plCircleLift_add_one x y, fun k ↦ ⟨?_, fun t ht ↦ ?_⟩⟩
  · exact (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const)))
      |>.contDiffOn.congr (plCircleLift_eq_affine_on_Icc hx hx_span k)
  · have hstep := extCircleNodes_step_pos hx hx_span k
    rw [(hasDerivWithinAt_plCircleLift_Icc hx hx_span k ht).derivWithin
      (uniqueDiffOn_Icc (sub_pos.mp hstep) _ ht)]
    exact div_pos (extCircleNodes_step_pos hy hy_span k) hstep

include hx hx_span hy hy_span in
/-- Explicit jump ratio of `plCircleLift x y` at node $x_k$ ($k : \mathrm{Fin}\, d$). -/
theorem circleJumpRatio_plCircleLift (k : Fin d) :
    circleJumpRatio (plCircleLift x y) (x k) =
      ((extCircleNodes y (k - 1).succ - extCircleNodes y (k - 1).castSucc) /
        (extCircleNodes x (k - 1).succ - extCircleNodes x (k - 1).castSucc)) /
      ((extCircleNodes y k.succ - extCircleNodes y k.castSucc) /
        (extCircleNodes x k.succ - extCircleNodes x k.castSucc)) := by
  rw [circleJumpRatio_def, ← extCircleNodes_castSucc x k, rightDeriv_plCircleLift hx hx_span k]
  congr 1; by_cases hk0 : k = 0
  · subst hk0
    have hpred : ((0 : Fin d) - 1).succ = Fin.last d := Fin.ext <| by
      rw [Fin.val_succ, Fin.val_last]
      rcases eq_or_ne d 1 with rfl | hd1
      · simp
      · have h1 : ((1 : Fin d) : ℕ) = 1 := by
          rw [show ((1 : Fin d) : ℕ) = 1 % d from rfl,
            Nat.mod_eq_of_lt (Nat.lt_of_le_of_ne (Nat.succ_le_of_lt (NeZero.pos d)) hd1.symm)]
        have hdpos := NeZero.pos d
        rw [Fin.sub_def, Fin.val_zero, h1, add_zero, Fin.val_mk,
          Nat.mod_eq_of_lt (Nat.sub_lt hdpos zero_lt_one)]; omega
    rw [extCircleNodes_castSucc x 0,
      ← leftDeriv_add_const_of_forall_add (plCircleLift_add_one x y),
      show x (0 : Fin d) + 1 = x ⟨0, NeZero.pos d⟩ + 1 from rfl,
      ← extCircleNodes_last x, ← hpred, leftDeriv_plCircleLift hx hx_span]
  · have hk_pos : 0 < k.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hk0)
    have hk_lt := k.isLt
    have h1 : ((1 : Fin d) : ℕ) = 1 := by
      rw [show ((1 : Fin d) : ℕ) = 1 % d from rfl,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hk_pos hk_lt)]
    have hmod : (d - 1 + k.1) % d = k.1 - 1 := by
      rw [show d - 1 + k.1 = (k.1 - 1) + d by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have hpred : (k - 1).succ = k.castSucc := Fin.ext <| by
      rw [Fin.val_succ, Fin.val_castSucc, Fin.sub_def, h1, Fin.val_mk, hmod]; omega
    rw [← hpred, leftDeriv_plCircleLift hx hx_span]

include hx hx_span hy hy_span in
/-- Product of jump ratios of `plCircleLift x y` over the nodes $x_k$ equals $1$. -/
theorem prod_circleJumpRatio_plCircleLift_eq_one :
    ∏ k : Fin d, circleJumpRatio (plCircleLift x y) (x k) = 1 := by
  simp_rw [← extCircleNodes_castSucc x]
  refine prod_circleJumpRatio_eq_one_of_branch_deriv_eq (plCircleLift_add_one x y) ?_ ?_
  · intro k; rw [rightDeriv_plCircleLift hx hx_span k]
    exact div_pos (extCircleNodes_step_pos hy hy_span k) (extCircleNodes_step_pos hx hx_span k)
  · intro k; rw [leftDeriv_plCircleLift hx hx_span k, rightDeriv_plCircleLift hx hx_span k]

include hx hx_span hy hy_span in
/-- Product of jump ratios of `piecewiseLinearCircleHomeomorph x y` over any finite set `s`
containing its break points equals $1$. -/
theorem prod_circleMapJumpRatio_piecewiseLinear_eq_one {s : Finset UnitAddCircle}
    (hs : circleBreakPoints (piecewiseLinearCircleHomeomorph x y hx hx_span hy hy_span) ⊆
      (s : Set UnitAddCircle)) :
    ∏ z ∈ s,
      circleMapJumpRatio (piecewiseLinearCircleHomeomorph x y hx hx_span hy hy_span) z = 1 := by
  rw [prod_circleMapJumpRatio_eq_exp_of_subset le_top
    (isCircleMapLift_plCircleLift hx hx_span hy hy_span)
    (isPiecewiseContDiffLift_plCircleLift hx hx_span hy hy_span) hs, branchLogSlopeDiffSum_def]
  simp_rw [leftDeriv_plCircleLift hx hx_span, rightDeriv_plCircleLift hx hx_span, sub_self,
    Finset.sum_const_zero, Real.exp_zero]

end PiecewiseLinearSlopes

end JumpRatioProduct

section BreakEquivAndClasses

/-- Two circle maps $f, g : \mathbb{S} \to \mathbb{S}$ are *break-equivalent* if they are
topologically conjugated by a homeomorphism $h : \mathbb{S} \simeq_t \mathbb{S}$ sending $BP(f)$
onto $BP(g)$ and preserving jump ratios $\sigma_f(z) = \sigma_g(h(z))$ for $z \in BP(f)$. -/
def IsBreakEquiv (f g : UnitAddCircle → UnitAddCircle) : Prop :=
  ∃ h : UnitAddCircle ≃ₜ UnitAddCircle, Semiconj h f g ∧
    h '' circleBreakPoints f = circleBreakPoints g ∧
    ∀ z ∈ circleBreakPoints f, circleMapJumpRatio f z = circleMapJumpRatio g (h z)

/-- Definitional equality for `Dynamics.IsBreakEquiv`. -/
lemma isBreakEquiv_def (f g : UnitAddCircle → UnitAddCircle) :
    IsBreakEquiv f g = (∃ h : UnitAddCircle ≃ₜ UnitAddCircle, Semiconj h f g ∧
      h '' circleBreakPoints f = circleBreakPoints g ∧
      ∀ z ∈ circleBreakPoints f, circleMapJumpRatio f z = circleMapJumpRatio g (h z)) := rfl

/-- Characterization of `Dynamics.IsBreakEquiv`. -/
@[simp, grind =] lemma isBreakEquiv_iff (f g : UnitAddCircle → UnitAddCircle) :
    IsBreakEquiv f g ↔ ∃ h : UnitAddCircle ≃ₜ UnitAddCircle, Semiconj h f g ∧
      h '' circleBreakPoints f = circleBreakPoints g ∧
      ∀ z ∈ circleBreakPoints f, circleMapJumpRatio f z = circleMapJumpRatio g (h z) := Iff.rfl

/-- `IsBreakEquiv` is equivalent to requiring $\sigma_f(z) = \sigma_g(h(z))$ everywhere. -/
theorem isBreakEquiv_iff_forall_jumpRatio (f g : UnitAddCircle → UnitAddCircle) :
    IsBreakEquiv f g ↔ ∃ h : UnitAddCircle ≃ₜ UnitAddCircle, Semiconj h f g ∧
      ∀ z : UnitAddCircle, circleMapJumpRatio f z = circleMapJumpRatio g (h z) := by
  constructor
  · rintro ⟨h, hsc, himg, hjr⟩; refine ⟨h, hsc, fun z ↦ ?_⟩
    by_cases hz : z ∈ circleBreakPoints f
    · exact hjr z hz
    · have hnot : h z ∉ circleBreakPoints g := by
        rw [← himg]; rintro ⟨w, hw, hweq⟩; exact hz (h.injective hweq ▸ hw)
      simp only [mem_circleBreakPoints_iff, not_not] at hz hnot; rw [hz, hnot]
  · rintro ⟨h, hsc, hjr⟩; refine ⟨h, hsc, ?_, fun z _ ↦ hjr z⟩
    ext w; refine ⟨?_, fun hw ↦ ⟨h.symm w,
      by rw [mem_circleBreakPoints_iff, hjr, h.apply_symm_apply]; exact hw, h.apply_symm_apply w⟩⟩
    rintro ⟨z, hz, rfl⟩; rw [mem_circleBreakPoints_iff, ← hjr z]; exact hz

/-- Reflexivity of `Dynamics.IsBreakEquiv`. -/
theorem isBreakEquiv_refl (f : UnitAddCircle → UnitAddCircle) : IsBreakEquiv f f :=
  ⟨Homeomorph.refl UnitAddCircle, fun _ ↦ rfl, image_id _, fun _ _ ↦ rfl⟩

/-- Symmetry of `Dynamics.IsBreakEquiv`. -/
theorem IsBreakEquiv.symm {f g : UnitAddCircle → UnitAddCircle} (hfg : IsBreakEquiv f g) :
    IsBreakEquiv g f := by
  rcases (isBreakEquiv_iff_forall_jumpRatio f g).mp hfg with ⟨h, hsc, hjr⟩
  refine (isBreakEquiv_iff_forall_jumpRatio g f).mpr ⟨h.symm, fun z ↦ ?_, fun z ↦ ?_⟩
  · exact h.injective (by rw [h.apply_symm_apply, hsc (h.symm z), h.apply_symm_apply])
  · conv_lhs => rw [← h.apply_symm_apply z]
    exact (hjr (h.symm z)).symm

/-- Transitivity of `Dynamics.IsBreakEquiv`. -/
theorem IsBreakEquiv.trans {f g k : UnitAddCircle → UnitAddCircle}
    (hfg : IsBreakEquiv f g) (hgk : IsBreakEquiv g k) : IsBreakEquiv f k := by
  rcases (isBreakEquiv_iff_forall_jumpRatio f g).mp hfg with ⟨h₁, hsc₁, hjr₁⟩
  rcases (isBreakEquiv_iff_forall_jumpRatio g k).mp hgk with ⟨h₂, hsc₂, hjr₂⟩
  exact (isBreakEquiv_iff_forall_jumpRatio f k).mpr
    ⟨h₁.trans h₂, hsc₂.comp_left hsc₁, fun z ↦ (hjr₁ z).trans (hjr₂ (h₁ z))⟩

/-- `Dynamics.IsBreakEquiv` is an equivalence relation on `UnitAddCircle → UnitAddCircle`. -/
theorem equivalence_isBreakEquiv : Equivalence IsBreakEquiv :=
  ⟨isBreakEquiv_refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- `HasExactBreakCount f d` asserts that `circleBreakPoints f` is a finite set of cardinality
`d`. -/
def HasExactBreakCount (f : UnitAddCircle → UnitAddCircle) (d : ℕ) : Prop :=
  ∃ s : Finset UnitAddCircle, (s : Set UnitAddCircle) = circleBreakPoints f ∧ s.card = d

/-- Definitional equality for `Dynamics.HasExactBreakCount`. -/
lemma hasExactBreakCount_def (f : UnitAddCircle → UnitAddCircle) (d : ℕ) :
    HasExactBreakCount f d =
      (∃ s : Finset UnitAddCircle, (s : Set UnitAddCircle) = circleBreakPoints f ∧ s.card = d) :=
  rfl

/-- Characterization of `Dynamics.HasExactBreakCount`. -/
@[simp, grind =] lemma hasExactBreakCount_iff (f : UnitAddCircle → UnitAddCircle) (d : ℕ) :
    HasExactBreakCount f d ↔
      ∃ s : Finset UnitAddCircle, (s : Set UnitAddCircle) = circleBreakPoints f ∧ s.card = d :=
  Iff.rfl

/-- Break-equivalent maps have identical break counts. -/
theorem IsBreakEquiv.hasExactBreakCount_iff {f g : UnitAddCircle → UnitAddCircle}
    (hfg : IsBreakEquiv f g) (d : ℕ) : HasExactBreakCount f d ↔ HasExactBreakCount g d := by
  rcases hfg with ⟨h, _, himg, _⟩
  constructor <;> rintro ⟨s, hs, hcard⟩
  · exact ⟨s.image h, by rw [Finset.coe_image, hs, himg],
      by rw [Finset.card_image_of_injective _ h.injective, hcard]⟩
  · exact ⟨s.image h.symm,
      by rw [Finset.coe_image, hs, ← himg, ← Set.image_comp]; ext z; simp,
      by rw [Finset.card_image_of_injective _ h.symm.injective, hcard]⟩

/-- `HasDisjointBreakOrbits f` asserts that distinct break points have disjoint forward orbits. -/
def HasDisjointBreakOrbits (f : UnitAddCircle → UnitAddCircle) : Prop :=
  ∀ x ∈ circleBreakPoints f, ∀ y ∈ circleBreakPoints f, x ≠ y → ∀ m n : ℕ, f^[m] x ≠ f^[n] y

/-- Definitional equality for `Dynamics.HasDisjointBreakOrbits`. -/
lemma hasDisjointBreakOrbits_def (f : UnitAddCircle → UnitAddCircle) :
    HasDisjointBreakOrbits f = (∀ x ∈ circleBreakPoints f, ∀ y ∈ circleBreakPoints f, x ≠ y →
      ∀ m n : ℕ, f^[m] x ≠ f^[n] y) := rfl

/-- Characterization of `Dynamics.HasDisjointBreakOrbits`. -/
@[simp, grind =] lemma hasDisjointBreakOrbits_iff (f : UnitAddCircle → UnitAddCircle) :
    HasDisjointBreakOrbits f ↔ ∀ x ∈ circleBreakPoints f, ∀ y ∈ circleBreakPoints f, x ≠ y →
      ∀ m n : ℕ, f^[m] x ≠ f^[n] y := Iff.rfl

/-- Break-equivalent maps preserve `HasDisjointBreakOrbits`. -/
theorem IsBreakEquiv.hasDisjointBreakOrbits_iff {f g : UnitAddCircle → UnitAddCircle}
    (hfg : IsBreakEquiv f g) : HasDisjointBreakOrbits f ↔ HasDisjointBreakOrbits g := by
  have hforw : ∀ {f₁ f₂ : UnitAddCircle → UnitAddCircle},
      IsBreakEquiv f₁ f₂ → HasDisjointBreakOrbits f₁ → HasDisjointBreakOrbits f₂ := by
    rintro f₁ f₂ ⟨h, hsc, himg, _⟩ hdis x hx y hy hxy m n heq
    rw [← himg] at hx hy; rcases hx with ⟨x₀, hx₀, rfl⟩; rcases hy with ⟨y₀, hy₀, rfl⟩
    exact hdis x₀ hx₀ y₀ hy₀ (fun h0 ↦ hxy (h0 ▸ rfl)) m n
      (h.injective (by rw [hsc.iterate_right m, hsc.iterate_right n, heq]))
  exact ⟨hforw hfg, hforw hfg.symm⟩

/-- Piecewise-$C^r$ circle homeomorphism class $P^r_d(\mathbb{T})$: orientation-preserving circle
homeomorphisms admitting a piecewise-$C^r$ lift, having a break at $0$, having exactly $d$ break
points, and having pairwise disjoint break-point orbits. -/
def IsPiecewiseSmoothCircleClass (r : ℕ∞) (d : ℕ) (f : UnitAddCircle → UnitAddCircle) : Prop :=
  IsOrientationPreservingCircleHomeo f ∧ (0 : UnitAddCircle) ∈ circleBreakPoints f ∧
    HasExactBreakCount f d ∧ HasDisjointBreakOrbits f ∧
    ∃ (m : ℕ) (_ : NeZero m) (x : Fin m → ℝ) (F : ℝ → ℝ),
      IsCircleMapLift F f ∧ IsPiecewiseContDiffLift r F x

/-- Definitional equality for `Dynamics.IsPiecewiseSmoothCircleClass`. -/
lemma isPiecewiseSmoothCircleClass_def (r : ℕ∞) (d : ℕ) (f : UnitAddCircle → UnitAddCircle) :
    IsPiecewiseSmoothCircleClass r d f = (IsOrientationPreservingCircleHomeo f ∧
      (0 : UnitAddCircle) ∈ circleBreakPoints f ∧ HasExactBreakCount f d ∧
      HasDisjointBreakOrbits f ∧ ∃ (m : ℕ) (_ : NeZero m) (x : Fin m → ℝ) (F : ℝ → ℝ),
        IsCircleMapLift F f ∧ IsPiecewiseContDiffLift r F x) := rfl

/-- Characterization of `Dynamics.IsPiecewiseSmoothCircleClass`. -/
@[simp, grind =] lemma isPiecewiseSmoothCircleClass_iff (r : ℕ∞) (d : ℕ)
    (f : UnitAddCircle → UnitAddCircle) :
    IsPiecewiseSmoothCircleClass r d f ↔ IsOrientationPreservingCircleHomeo f ∧
      (0 : UnitAddCircle) ∈ circleBreakPoints f ∧ HasExactBreakCount f d ∧
      HasDisjointBreakOrbits f ∧ ∃ (m : ℕ) (_ : NeZero m) (x : Fin m → ℝ) (F : ℝ → ℝ),
        IsCircleMapLift F f ∧ IsPiecewiseContDiffLift r F x := Iff.rfl

end BreakEquivAndClasses

section PiecewiseSmoothWitnesses

/-- Concrete $3$-node partition $x = (0, 1/3, 2/3)$ for the `d = 3, k = 0` witness. -/
noncomputable def pwWitnessX : Fin 3 → ℝ := ![0, 1 / 3, 2 / 3]

/-- Concrete $3$-node image tuple $y = (1/4, 3/4, 1)$ having jump ratios $(1/2, 2, 1)$. -/
noncomputable def pwWitnessY : Fin 3 → ℝ := ![1 / 4, 3 / 4, 1]

lemma strictMono_pwWitnessX : StrictMono pwWitnessX := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp_all [pwWitnessX]; norm_num

lemma span_pwWitnessX : pwWitnessX ⟨2, by omega⟩ < pwWitnessX ⟨0, by omega⟩ + 1 := by
  simp [pwWitnessX]; norm_num

lemma strictMono_pwWitnessY : StrictMono pwWitnessY := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp_all [pwWitnessY] <;> norm_num

lemma span_pwWitnessY : pwWitnessY ⟨2, by omega⟩ < pwWitnessY ⟨0, by omega⟩ + 1 := by
  simp [pwWitnessY]

/-- Concrete orientation-preserving piecewise-linear circle homeomorphism on `UnitAddCircle` with
$2$ break points $\{e(0), e(1/3)\}$ and jump ratios $1/2, 2$. -/
noncomputable def pwWitnessHomeo : UnitAddCircle ≃ₜ UnitAddCircle :=
  piecewiseLinearCircleHomeomorph pwWitnessX pwWitnessY
    strictMono_pwWitnessX span_pwWitnessX strictMono_pwWitnessY span_pwWitnessY

private lemma unitAddCircle_zero_ne_rat {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (0 : UnitAddCircle) ≠ (a : UnitAddCircle) := fun h ↦ by
  obtain ⟨m, hm⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub 0 a).mp h
  have h1 : (-1 : ℤ) < m := by exact_mod_cast (by linarith : (-1 : ℝ) < (m : ℝ))
  have h2 : m < (0 : ℤ) := by exact_mod_cast (by linarith : (m : ℝ) < (0 : ℝ))
  omega

/-- Exact break points and jump ratios of `Dynamics.pwWitnessHomeo`, witnessing
$\prod_{z \in BP} \sigma(z) = (1/2) \cdot 2 = 1$. -/
theorem pwWitnessHomeo_breakPoints_and_prod :
    circleBreakPoints pwWitnessHomeo = {(0 : UnitAddCircle), ((1 / 3 : ℝ) : UnitAddCircle)} ∧
    circleMapJumpRatio pwWitnessHomeo 0 = 1 / 2 ∧
    circleMapJumpRatio pwWitnessHomeo ((1 / 3 : ℝ) : UnitAddCircle) = 2 ∧
    circleMapJumpRatio pwWitnessHomeo ((2 / 3 : ℝ) : UnitAddCircle) = 1 ∧
    ∏ z ∈ ({(0 : UnitAddCircle), ((1 / 3 : ℝ) : UnitAddCircle)} : Finset UnitAddCircle),
      circleMapJumpRatio pwWitnessHomeo z = 1 := by
  have hL := isCircleMapLift_plCircleLift strictMono_pwWitnessX span_pwWitnessX
    strictMono_pwWitnessY span_pwWitnessY
  have hpw := isPiecewiseContDiffLift_plCircleLift strictMono_pwWitnessX span_pwWitnessX
    strictMono_pwWitnessY span_pwWitnessY
  have hj_eval : ∀ k : Fin 3, circleMapJumpRatio pwWitnessHomeo (pwWitnessX k : UnitAddCircle) =
      ((extCircleNodes pwWitnessY (k - 1).succ - extCircleNodes pwWitnessY (k - 1).castSucc) /
        (extCircleNodes pwWitnessX (k - 1).succ - extCircleNodes pwWitnessX (k - 1).castSucc)) /
      ((extCircleNodes pwWitnessY k.succ - extCircleNodes pwWitnessY k.castSucc) /
        (extCircleNodes pwWitnessX k.succ - extCircleNodes pwWitnessX k.castSucc)) := fun k ↦
    (circleMapJumpRatio_coe_eq_of_isCircleMapLift hL (pwWitnessX k)).trans
      (circleJumpRatio_plCircleLift strictMono_pwWitnessX span_pwWitnessX
        strictMono_pwWitnessY span_pwWitnessY k)
  have hs0 : (0 : Fin 3).succ = (1 : Fin 3).castSucc := rfl
  have hs1 : (1 : Fin 3).succ = (2 : Fin 3).castSucc := rfl
  have hs2 : (2 : Fin 3).succ = Fin.last 3 := rfl
  have h0f : (⟨0, Nat.zero_lt_succ 2⟩ : Fin 3) = 0 := rfl
  have h0 : circleMapJumpRatio pwWitnessHomeo 0 = 1 / 2 := by
    have h := hj_eval 0
    rw [show (pwWitnessX 0 : ℝ) = 0 from rfl, AddCircle.coe_zero,
      show ((0 : Fin 3) - 1) = 2 from rfl] at h
    simp only [hs0, hs2, extCircleNodes_last, extCircleNodes_castSucc, h0f, pwWitnessX, pwWitnessY]
      at h; exact h.trans (by norm_num)
  have h1 : circleMapJumpRatio pwWitnessHomeo ((1 / 3 : ℝ) : UnitAddCircle) = 2 := by
    have h := hj_eval 1
    rw [show (pwWitnessX 1 : ℝ) = 1 / 3 from rfl, show ((1 : Fin 3) - 1) = 0 from rfl] at h
    simp only [hs0, hs1, extCircleNodes_castSucc, pwWitnessX, pwWitnessY] at h
    exact h.trans (by norm_num)
  have h2 : circleMapJumpRatio pwWitnessHomeo ((2 / 3 : ℝ) : UnitAddCircle) = 1 := by
    have h := hj_eval 2
    rw [show (pwWitnessX 2 : ℝ) = 2 / 3 from rfl, show ((2 : Fin 3) - 1) = 1 from rfl] at h
    simp only [hs1, hs2, extCircleNodes_last, extCircleNodes_castSucc, h0f, pwWitnessX, pwWitnessY]
      at h; exact h.trans (by norm_num)
  have hbp : circleBreakPoints pwWitnessHomeo =
      {(0 : UnitAddCircle), ((1 / 3 : ℝ) : UnitAddCircle)} := by
    refine Subset.antisymm ?_ ?_
    · intro z hz; obtain ⟨k, rfl⟩ :=
        circleBreakPoints_subset_range_of_isPiecewiseContDiffLift le_top hL hpw hz
      fin_cases k
      · simp [pwWitnessX]
      · simp [pwWitnessX]
      · exfalso; have h2' : ((2 / 3 : ℝ) : UnitAddCircle) ∈ circleBreakPoints pwWitnessHomeo := by
          simpa [pwWitnessX] using hz
        rw [mem_circleBreakPoints_iff, h2] at h2'; exact h2' rfl
    · rintro z (rfl | rfl)
      · rw [mem_circleBreakPoints_iff, h0]; norm_num
      · rw [mem_circleBreakPoints_iff, h1]; norm_num
  refine ⟨hbp, h0, h1, h2, ?_⟩
  rw [Finset.prod_pair (unitAddCircle_zero_ne_rat (by norm_num) (by norm_num)), h0, h1]; norm_num

/-- Negative witness for `IsBreakEquiv`: `pwWitnessHomeo` is not break-equivalent to
`Homeomorph.refl UnitAddCircle`. -/
theorem not_isBreakEquiv_pwWitnessHomeo_refl :
    ¬ IsBreakEquiv pwWitnessHomeo (Homeomorph.refl UnitAddCircle) := by
  intro heq
  obtain ⟨s, hs, hcard⟩ := (heq.hasExactBreakCount_iff 0).mpr
    ⟨∅, by simpa [circleRotation_def] using (circleBreakPoints_circleRotation_eq_empty 0).symm, rfl⟩
  rw [Finset.card_eq_zero.mp hcard, Finset.coe_empty, pwWitnessHomeo_breakPoints_and_prod.1] at hs
  have hmem : (0 : UnitAddCircle) ∈
      ({(0 : UnitAddCircle), ((1 / 3 : ℝ) : UnitAddCircle)} : Set UnitAddCircle) := Or.inl rfl
  rw [← hs] at hmem; exact hmem

/-- Base map on $[0, 1]$ for the counterexample refuting the unguarded jump-ratio product claim:
$t$ on $[0, 1/2]$ and $1/2 + (t - 1/2)/2 + (t - 1/2)^2$ on $[1/2, 1]$. -/
noncomputable def pwCounterBase (t : ℝ) : ℝ :=
  min t (1 / 2) + max 0 (t - 1 / 2) / 2 + (max 0 (t - 1 / 2)) ^ 2

/-- Periodic degree-$1$ lift of the counterexample circle map. -/
noncomputable def pwCounterLift (u : ℝ) : ℝ := pwCounterBase (Int.fract u) + ⌊u⌋

private lemma pwCounterLift_add_one (u : ℝ) : pwCounterLift (u + 1) = pwCounterLift u + 1 := by
  rw [pwCounterLift, pwCounterLift, Int.fract_add_one, Int.floor_add_one]; push_cast; ring

private lemma pwCounterLift_eqOn_left : EqOn pwCounterLift id (Icc 0 (1 / 2)) := fun t ht ↦ by
  rw [pwCounterLift, Int.fract_eq_self.mpr ⟨ht.1, by linarith [ht.2]⟩,
    Int.floor_eq_zero_iff.mpr ⟨ht.1, by linarith [ht.2]⟩, Int.cast_zero, add_zero, pwCounterBase,
    min_eq_left ht.2, max_eq_left (sub_nonpos.mpr ht.2), id_eq]; ring

private lemma pwCounterLift_eqOn_right :
    EqOn pwCounterLift (fun t ↦ 1 / 2 + (t - 1 / 2) / 2 + (t - 1 / 2) ^ 2) (Icc (1 / 2) 1) := by
  intro t ht; rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [show (1 : ℝ) = 0 + 1 by ring, pwCounterLift_add_one,
      pwCounterLift_eqOn_left ⟨le_rfl, by norm_num⟩, id_eq]; norm_num
  · rw [pwCounterLift, Int.fract_eq_self.mpr ⟨by linarith [ht.1], hlt⟩,
      Int.floor_eq_zero_iff.mpr ⟨by linarith [ht.1], hlt⟩, Int.cast_zero, add_zero, pwCounterBase,
      min_eq_right ht.1, max_eq_right (sub_nonneg.mpr ht.1)]

private lemma continuous_pwCounterLift : Continuous pwCounterLift := by
  let g₀ : ℝ → ℝ := fun t ↦ pwCounterBase t - t
  have hper : Continuous (periodicFractExt g₀) :=
    (contDiff_periodicFractExt_of_contDiffOn_Icc 0 (contDiffOn_zero.mpr (by
      dsimp only [g₀, pwCounterBase]; fun_prop)) fun m hm ↦ by
        obtain rfl : m = 0 := Nat.le_zero.mp hm; simp [g₀, pwCounterBase]; norm_num).continuous
  rw [show pwCounterLift = fun u ↦ periodicFractExt g₀ u + u from funext fun u ↦ by
    have := Int.fract_add_floor u
    change pwCounterBase (Int.fract u) + ⌊u⌋ = (pwCounterBase (Int.fract u) - Int.fract u) + u
    linarith]
  exact hper.add continuous_id

/-- Circle map induced by `pwCounterLift`. -/
noncomputable def pwCounterCircle (z : UnitAddCircle) : UnitAddCircle :=
  (show Periodic (fun u : ℝ ↦ (pwCounterLift u : UnitAddCircle)) 1 from fun u ↦ by
    dsimp only; rw [pwCounterLift_add_one, AddCircle.coe_add_period]).lift z

private lemma hasDerivAt_pwCounterRight (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 1 / 2 + (s - 1 / 2) / 2 + (s - 1 / 2) ^ 2)
      (1 / 2 + 2 * (t - 1 / 2)) t := by
  have h1 := ((hasDerivAt_id t).sub_const (1 / 2)).div_const 2
  have h2 := ((hasDerivAt_id t).sub_const (1 / 2)).pow 2
  exact ((((hasDerivAt_const t (1 / 2)).add h1).add h2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by
      simp only [Pi.add_apply, Pi.pow_apply, id_eq])).congr_deriv (by simp [id_eq])

/-- **Erratum sharpness counterexample**: `pwCounterCircle` has a continuous degree-$1$
piecewise-$C^\infty$ lift with $2$ break points $\{e(0), e(1/2)\}$, jump ratios $3/2$ and $2$,
and jump-ratio product $3 \neq 1$. -/
theorem prod_circleMapJumpRatio_pwCounterCircle :
    IsCircleDeg1MapLift pwCounterLift pwCounterCircle ∧
    IsPiecewiseContDiffLift ⊤ pwCounterLift ![0, 1 / 2] ∧
    circleBreakPoints pwCounterCircle = {(0 : UnitAddCircle), ((1 / 2 : ℝ) : UnitAddCircle)} ∧
    circleMapJumpRatio pwCounterCircle 0 = 3 / 2 ∧
    circleMapJumpRatio pwCounterCircle ((1 / 2 : ℝ) : UnitAddCircle) = 2 ∧
    ∏ z ∈ ({(0 : UnitAddCircle), ((1 / 2 : ℝ) : UnitAddCircle)} : Finset UnitAddCircle),
      circleMapJumpRatio pwCounterCircle z = 3 := by
  have hL : IsCircleMapLift pwCounterLift pwCounterCircle := ⟨continuous_pwCounterLift, fun _ ↦ rfl⟩
  let x₂ : Fin 2 → ℝ := ![0, 1 / 2]
  have hIcc0 : Icc (extCircleNodes x₂ (0 : Fin 2).castSucc) (extCircleNodes x₂ (0 : Fin 2).succ) =
      Icc 0 (1 / 2) := by
    rw [extCircleNodes_castSucc, show (0 : Fin 2).succ = (1 : Fin 2).castSucc from rfl,
      extCircleNodes_castSucc]; simp [x₂]
  have hIcc1 : Icc (extCircleNodes x₂ (1 : Fin 2).castSucc) (extCircleNodes x₂ (1 : Fin 2).succ) =
      Icc (1 / 2) 1 := by
    rw [extCircleNodes_castSucc, show (1 : Fin 2).succ = Fin.last 2 from rfl, extCircleNodes_last]
    simp [x₂]
  have hpw : IsPiecewiseContDiffLift ⊤ pwCounterLift x₂ := by
    refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [x₂],
      by norm_num [x₂], pwCounterLift_add_one, fun k ↦ ?_⟩
    fin_cases k
    · have hk0 : (⟨0, Nat.zero_lt_succ 1⟩ : Fin 2) = 0 := rfl
      dsimp only; rw [hk0, hIcc0]
      refine ⟨contDiff_id.contDiffOn.congr pwCounterLift_eqOn_left, fun t ht ↦ ?_⟩
      rw [((hasDerivAt_id t).hasDerivWithinAt.congr pwCounterLift_eqOn_left
        (pwCounterLift_eqOn_left ht)).derivWithin (uniqueDiffOn_Icc (by norm_num) _ ht)]
      norm_num
    · have hk1 : (⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ : Fin 2) = 1 := rfl
      dsimp only; rw [hk1, hIcc1]
      refine ⟨ContDiffOn.congr (f := fun t : ℝ ↦ 1 / 2 + (t - 1 / 2) / 2 + (t - 1 / 2) ^ 2)
        (by fun_prop) pwCounterLift_eqOn_right, fun t ht ↦ ?_⟩
      rw [((hasDerivAt_pwCounterRight t).hasDerivWithinAt.congr pwCounterLift_eqOn_right
        (pwCounterLift_eqOn_right ht)).derivWithin (uniqueDiffOn_Icc (by norm_num) _ ht)]
      linarith [ht.1]
  have hR0 : rightDeriv pwCounterLift 0 = 1 := by
    rw [rightDeriv_eq_derivWithin_Icc_of_lt (by norm_num : (0 : ℝ) < 1 / 2)]
    exact ((hasDerivAt_id 0).hasDerivWithinAt.congr pwCounterLift_eqOn_left
      (pwCounterLift_eqOn_left ⟨le_rfl, by norm_num⟩)).derivWithin
      (uniqueDiffOn_Icc (by norm_num) _ ⟨le_rfl, by norm_num⟩)
  have hL12 : leftDeriv pwCounterLift (1 / 2) = 1 := by
    rw [leftDeriv_eq_derivWithin_Icc_of_lt (by norm_num : (0 : ℝ) < 1 / 2)]
    exact ((hasDerivAt_id (1 / 2)).hasDerivWithinAt.congr pwCounterLift_eqOn_left
      (pwCounterLift_eqOn_left ⟨by norm_num, le_rfl⟩)).derivWithin
      (uniqueDiffOn_Icc (by norm_num) _ ⟨by norm_num, le_rfl⟩)
  have hR12 : rightDeriv pwCounterLift (1 / 2) = 1 / 2 := by
    rw [rightDeriv_eq_derivWithin_Icc_of_lt (by norm_num : (1 / 2 : ℝ) < 1)]
    simpa using ((hasDerivAt_pwCounterRight (1 / 2)).hasDerivWithinAt.congr
      pwCounterLift_eqOn_right (pwCounterLift_eqOn_right ⟨le_rfl, by norm_num⟩)).derivWithin
      (uniqueDiffOn_Icc (by norm_num) _ ⟨le_rfl, by norm_num⟩)
  have hL1 : leftDeriv pwCounterLift 1 = 3 / 2 := by
    rw [leftDeriv_eq_derivWithin_Icc_of_lt (by norm_num : (1 / 2 : ℝ) < 1)]
    have h := ((hasDerivAt_pwCounterRight 1).hasDerivWithinAt.congr pwCounterLift_eqOn_right
      (pwCounterLift_eqOn_right ⟨by norm_num, le_rfl⟩)).derivWithin
      (uniqueDiffOn_Icc (by norm_num) _ ⟨by norm_num, le_rfl⟩)
    linarith
  have hL0 : leftDeriv pwCounterLift 0 = 3 / 2 := by
    have := leftDeriv_add_const_of_forall_add pwCounterLift_add_one 0
    rw [zero_add] at this; exact this.symm.trans hL1
  have hj0 : circleMapJumpRatio pwCounterCircle 0 = 3 / 2 := by
    rw [← AddCircle.coe_zero (1 : ℝ), circleMapJumpRatio_coe_eq_of_isCircleMapLift hL,
      circleJumpRatio_def, hL0, hR0]; norm_num
  have hj12 : circleMapJumpRatio pwCounterCircle ((1 / 2 : ℝ) : UnitAddCircle) = 2 := by
    rw [circleMapJumpRatio_coe_eq_of_isCircleMapLift hL, circleJumpRatio_def, hL12, hR12]; norm_num
  have hbp : circleBreakPoints pwCounterCircle =
      {(0 : UnitAddCircle), ((1 / 2 : ℝ) : UnitAddCircle)} := by
    refine Subset.antisymm ?_ ?_
    · intro z hz; obtain ⟨k, rfl⟩ :=
        circleBreakPoints_subset_range_of_isPiecewiseContDiffLift le_top hL hpw hz
      fin_cases k <;> simp [x₂]
    · rintro z (rfl | rfl)
      · rw [mem_circleBreakPoints_iff, hj0]; norm_num
      · rw [mem_circleBreakPoints_iff, hj12]; norm_num
  refine ⟨⟨hL, pwCounterLift_add_one⟩, hpw, hbp, hj0, hj12, ?_⟩
  rw [Finset.prod_pair (unitAddCircle_zero_ne_rat (by norm_num) (by norm_num)), hj0, hj12]; norm_num

end PiecewiseSmoothWitnesses

end Dynamics
