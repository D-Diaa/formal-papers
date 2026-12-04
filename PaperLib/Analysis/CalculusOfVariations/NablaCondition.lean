module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Data.EReal.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Marino--Saccon $(\nabla)$-Condition in Hilbert Spaces

This module formalizes the $(\nabla)$-condition introduced by Marino and Saccon (1997) for
variational problems of mixed type on real Hilbert spaces. Given a functional
$I \colon H \to \mathbb{R}$, a closed linear subspace $X \le H$ admitting an orthogonal
projection $P_X \colon H \to X$, and energy bounds $a, b \in [-\infty, +\infty]$, the condition
$(\nabla)(I, X, a, b)$ requires a uniform positive lower bound on $\|P_X(\nabla I(w))\|$ across all
points $w \in H$ with $a \le I(w) \le b$ lying within some uniform tubular neighborhood
$\|w - P_X w\| \le \gamma$ of $X$.

## Main declarations

- `CriticalPoint.hilbertGradient`: the Riesz gradient $\nabla I(w) \in H$ representing the
  Fréchet derivative $DI(w) \in H^*$.
- `CriticalPoint.NablaCondition`: the Marino--Saccon $(\nabla)(I, X, a, b)$ condition on a real
  Hilbert space $H$.
- `CriticalPoint.nablaCondition_def`, `CriticalPoint.nablaCondition_iff`: definitional and
  characterization lemmas for `CriticalPoint.NablaCondition`.
- `CriticalPoint.NablaCondition.mono_bounds`: monotonicity of $(\nabla)(I, X, a, b)$ under
  shrinking the energy interval $[a, b]$.
- `CriticalPoint.NablaCondition.not_constrained_critical`: absence of constrained critical points
  of $I|_X$ in the energy window $[a, b]$ under $(\nabla)(I, X, a, b)$.
- `CriticalPoint.nablaCondition_linear_add_norm_sq_witness`,
  `CriticalPoint.not_nablaCondition_norm_sq`: positive and negative witnesses on
  `EuclideanSpace ℝ (Fin 2)` demonstrating non-vacuity and sharpness.
-/

public section

open scoped InnerProductSpace

noncomputable section

namespace CriticalPoint

section HilbertGradient

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The Hilbert gradient $\nabla I(w) \in H$ of a functional $I \colon H \to \mathbb{R}$, defined
via the Riesz representation isomorphism as the unique vector satisfying
$\langle \nabla I(w), v \rangle = DI(w)[v]$ for all $v \in H$. -/
@[expose] def hilbertGradient (I : H → ℝ) (w : H) : H :=
  (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ I w)

/-- Unfolding lemma for `CriticalPoint.hilbertGradient`. -/
theorem hilbertGradient_def (I : H → ℝ) (w : H) :
    hilbertGradient I w = (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ I w) :=
  rfl

/-- Inner product characterization of `CriticalPoint.hilbertGradient`. -/
@[simp]
theorem inner_hilbertGradient (I : H → ℝ) (w v : H) :
    ⟪hilbertGradient I w, v⟫_ℝ = fderiv ℝ I w v := by
  rw [hilbertGradient_def, InnerProductSpace.toDual_symm_apply]

/-- The norm of `CriticalPoint.hilbertGradient` equals the operator norm of `fderiv ℝ I w`. -/
@[simp]
theorem norm_hilbertGradient (I : H → ℝ) (w : H) :
    ‖hilbertGradient I w‖ = ‖fderiv ℝ I w‖ := by
  rw [hilbertGradient_def, LinearIsometryEquiv.norm_map]

/-- The Hilbert gradient of the zero functional vanishes identically. -/
@[simp]
theorem hilbertGradient_zero (w : H) :
    hilbertGradient (fun _ : H ↦ (0 : ℝ)) w = 0 := by
  simp [hilbertGradient_def]

end HilbertGradient

section NablaCondition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The Marino--Saccon $(\nabla)(I, X, a, b)$ condition for $I \colon H \to \mathbb{R}$,
a subspace $X \le H$ with orthogonal projection $P_X = \mathrm{starProjection}$, and extended real
energy bounds $a, b \in [-\infty, +\infty]$. There exist $\gamma > 0$ and $\delta > 0$ such that
$\|P_X(\nabla I(w))\| \ge \delta$ whenever $a \le I(w) \le b$ and $\|w - P_X w\| \le \gamma$. -/
@[expose] def NablaCondition (I : H → ℝ) (X : Submodule ℝ H) [X.HasOrthogonalProjection]
    (a b : EReal) : Prop :=
  ∃ γ > 0, ∃ δ > 0, ∀ w : H,
    a ≤ (I w : EReal) → (I w : EReal) ≤ b → ‖w - X.starProjection w‖ ≤ γ →
      δ ≤ ‖X.starProjection (hilbertGradient I w)‖

/-- Definitional unfolding of `CriticalPoint.NablaCondition`. -/
theorem nablaCondition_def (I : H → ℝ) (X : Submodule ℝ H) [X.HasOrthogonalProjection]
    (a b : EReal) :
    NablaCondition I X a b =
      (∃ γ > 0, ∃ δ > 0, ∀ w : H,
        a ≤ (I w : EReal) → (I w : EReal) ≤ b → ‖w - X.starProjection w‖ ≤ γ →
          δ ≤ ‖X.starProjection (hilbertGradient I w)‖) :=
  rfl

/-- Characterization of `CriticalPoint.NablaCondition` in terms of tubular neighborhoods and
uniform lower bounds on the projected gradient. -/
@[simp]
theorem nablaCondition_iff {I : H → ℝ} {X : Submodule ℝ H} [X.HasOrthogonalProjection]
    {a b : EReal} :
    NablaCondition I X a b ↔
      ∃ γ > 0, ∃ δ > 0, ∀ w : H,
        a ≤ (I w : EReal) → (I w : EReal) ≤ b → ‖w - X.starProjection w‖ ≤ γ →
          δ ≤ ‖X.starProjection (hilbertGradient I w)‖ :=
  Iff.rfl

/-- Shrinking the energy window $[a', b'] \subseteq [a, b]$ preserves
`CriticalPoint.NablaCondition`. -/
theorem NablaCondition.mono_bounds {I : H → ℝ} {X : Submodule ℝ H} [X.HasOrthogonalProjection]
    {a b a' b' : EReal} (h : NablaCondition I X a b) (ha : a ≤ a') (hb : b' ≤ b) :
    NablaCondition I X a' b' := by
  obtain ⟨γ, hγ, δ, hδ, hbound⟩ := h
  exact ⟨γ, hγ, δ, hδ, fun w hwa hwb hwγ ↦
    hbound w (ha.trans hwa) (hwb.trans hb) hwγ⟩

/-- If `NablaCondition I X a b` holds, then no point $w \in X$ with $a \le I(w) \le b$ can satisfy
$P_X(\nabla I(w)) = 0$ (in particular, $I|_X$ has no critical points with energy in $[a, b]$). -/
theorem NablaCondition.not_constrained_critical {I : H → ℝ} {X : Submodule ℝ H}
    [X.HasOrthogonalProjection] {a b : EReal} (h : NablaCondition I X a b)
    {w : H} (hwX : w ∈ X) (hwa : a ≤ (I w : EReal)) (hwb : (I w : EReal) ≤ b) :
    X.starProjection (hilbertGradient I w) ≠ 0 := by
  obtain ⟨γ, hγ, δ, hδ, hbound⟩ := h
  have hproj : X.starProjection w = w := Submodule.starProjection_eq_self_iff.mpr hwX
  have hdist : ‖w - X.starProjection w‖ ≤ γ := by
    rw [hproj, sub_self, norm_zero]
    exact hγ.le
  have hlow : δ ≤ ‖X.starProjection (hilbertGradient I w)‖ := hbound w hwa hwb hdist
  intro hzero
  rw [hzero, norm_zero] at hlow
  linarith

end NablaCondition

section Witnesses

private lemma hasFDerivAt_witnessLinearQuad (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 + ‖y‖ ^ 2)
      (innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        (2 : ℕ) • innerSL ℝ x ∘L ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hcoord : (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) = fun y ↦ innerSL ℝ e₀ y := by
    ext y
    simp [e₀, PiLp.inner_apply]
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) (innerSL ℝ e₀) x := by
    rw [hcoord]
    exact (innerSL ℝ e₀).hasFDerivAt
  exact h0.add (hasFDerivAt_id x).norm_sq

/-- Non-vacuity witness on $\mathbb{R}^2$: for $I(x) = x_0 + \|x\|^2$ and $X = \mathbb{R} e_0$,
the condition $(\nabla)(I, X, 0, 1)$ holds because $x_0 + \|x\|^2 \ge 0$ and $|x_1| \le 1/4$
imply $(x_0 + 1/2)^2 \ge 3/16 > 1/16$, so $|1 + 2 x_0| \ge 1/2$. -/
theorem nablaCondition_linear_add_norm_sq_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let X : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₀}
    NablaCondition (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 + ‖x‖ ^ 2)
      X (0 : EReal) (1 : EReal) := by
  intro e₀ X
  refine ⟨1 / 4, by norm_num, 1 / 2, by norm_num, fun w hwa _ hwγ ↦ ?_⟩
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hproj_apply : ∀ v : EuclideanSpace ℝ (Fin 2), X.starProjection v = v 0 • e₀ := by
    intro v
    have h1 : X.starProjection v = (⟪e₀, v⟫_ℝ / ‖e₀‖ ^ 2) • e₀ :=
      Submodule.starProjection_singleton (𝕜 := ℝ) (v := e₀) v
    have h2 : ⟪e₀, v⟫_ℝ = v 0 := by simp [e₀, PiLp.inner_apply]
    rw [h1, h2, he₀_norm]
    simp
  have hgrad0 :
      (hilbertGradient (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 + ‖x‖ ^ 2) w) 0 =
        1 + 2 * w 0 := by
    have hinner :
        ⟪hilbertGradient (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 + ‖x‖ ^ 2) w, e₀⟫_ℝ =
          fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 + ‖x‖ ^ 2) w e₀ :=
      inner_hilbertGradient _ w e₀
    have hleft :
        ⟪hilbertGradient (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 + ‖x‖ ^ 2) w, e₀⟫_ℝ =
          (hilbertGradient (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 + ‖x‖ ^ 2) w) 0 := by
      simp [e₀, PiLp.inner_apply]
    rw [hleft, (hasFDerivAt_witnessLinearQuad w).fderiv] at hinner
    simp only [add_apply, innerSL_apply_apply] at hinner
    have he0e0 : ⟪e₀, e₀⟫_ℝ = 1 := by simp [e₀]
    have hwe : ⟪w, e₀⟫_ℝ = w 0 := by simp [e₀, PiLp.inner_apply]
    have hcomp : ((2 : ℕ) • innerSL ℝ w ∘L ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) e₀ =
        2 * w 0 := by
      simp [e₀, PiLp.inner_apply, two_mul]
    linarith
  have hw_nonneg : 0 ≤ w 0 + ‖w‖ ^ 2 := EReal.coe_le_coe_iff.mp hwa
  have hnorm_sq : ‖w‖ ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hdiff : w - X.starProjection w = w 1 • EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i
    · simp [hproj_apply, e₀]
    · simp [hproj_apply, e₀]
  have hw1_abs : |w 1| ≤ 1 / 4 := by
    have he₁_norm : ‖(EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      simp
    have h1 : ‖w - X.starProjection w‖ = |w 1| := by
      rw [hdiff, norm_smul, he₁_norm, mul_one, Real.norm_eq_abs]
    linarith
  have hw1_sq : (w 1) ^ 2 ≤ 1 / 16 := by
    nlinarith [abs_nonneg (w 1), sq_abs (w 1)]
  have hquad : (1 / 16 : ℝ) ≤ (w 0 + 1 / 2) ^ 2 := by
    nlinarith
  have habs : (1 / 2 : ℝ) ≤ |1 + 2 * w 0| := by
    rcases le_or_gt 0 (w 0 + 1 / 2) with hpos | hneg
    · have h1 : (1 / 4 : ℝ) ≤ w 0 + 1 / 2 := by nlinarith
      have h2 : (1 / 2 : ℝ) ≤ 1 + 2 * w 0 := by linarith
      exact h2.trans (le_abs_self _)
    · have h1 : w 0 + 1 / 2 ≤ -(1 / 4 : ℝ) := by nlinarith
      have h2 : 1 + 2 * w 0 ≤ -(1 / 2 : ℝ) := by linarith
      rw [abs_of_neg (by linarith)]
      linarith
  rw [hproj_apply, norm_smul, he₀_norm, mul_one, hgrad0, Real.norm_eq_abs]
  exact habs

/-- Sharpness counterexample on $\mathbb{R}^2$: for $I(x) = \|x\|^2$ and $X = \mathbb{R} e_0$,
$0 \in X$ is a critical point with $I(0) = 0 \in [-1, 1]$, so $(\nabla)(I, X, -1, 1)$ fails. -/
theorem not_nablaCondition_norm_sq :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let X : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₀}
    ¬ NablaCondition (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) X (-1 : EReal) (1 : EReal) := by
  intro e₀ X hnabla
  have hcrit := hnabla.not_constrained_critical (w := 0) (Submodule.zero_mem X)
    (by norm_num) (by norm_num)
  apply hcrit
  have hf0 : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) 0 = 0 := by
    simp
  simp [hilbertGradient_def, hf0]

end Witnesses

end CriticalPoint

end
