module

public import PaperLib.Analysis.ConservationLaw.NonlocalScalar

import PaperLib.Analysis.ConservationLaw.NonlocalRegularity
import PaperLib.Analysis.ConservationLaw.NonlocalUniqueness
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Global Well-Posedness for Nonlocal Conservation Laws with Non-Locality in Density and Velocity

This module proves (under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`) the
global well-posedness and maximum principle theorem for the one-dimensional nonlocal scalar
conservation law
$$\partial_t u_\varepsilon(t, x) +
\partial_x\bigl(V_1\bigl((V_2(u_\varepsilon) * \eta_\varepsilon)(t, x)\bigr)\,
u_\varepsilon(t, x)\bigr) = 0, \qquad u_\varepsilon(0, x) = u^0(x)$$
due to Friedrich, Göttlich, Keimer, and Pflug (2022), along with its single-kernel existence
corollary and base-case and hypothesis-sharpness theorems.

## Main declarations

* `ConservationLaw.friedrich_nonlocal_wellPosedness`: global well-posedness and maximum principle
  (Theorem 2.3 of Friedrich, Göttlich, Keimer, and Pflug, HYP 2022, Springer, pp. 347–357),
  providing for any $u^0 \in W^{2,\infty}(\mathbb{R})$ with $u^0 \ge 0$, any
  $V_1, V_2 \in W^{3,\infty}_{\mathrm{loc}}(\mathbb{R})$ satisfying $V_1' \ge 0$ and
  $V_2' \le 0$ on $[\lambda_{\min}, \lambda_{\max}]$, any $T > 0$, any $\varepsilon > 0$, and any
  anisotropic kernel $\eta$ bounded by $M_\eta$:
  1. a unique classical $W^{2,\infty}([0, T] \times \mathbb{R})$ solution $u_\varepsilon$,
  2. uniform $W^{2,\infty}([0, T] \times \mathbb{R})$ bounds $(M_0, M_1, M_2)$ independent of
     $\eta'$ and depending on $\eta$ only via $M_\eta \ge \|\eta\|_\infty$, and
  3. the maximum principle $\inf u^0 \le u_\varepsilon(t, x) \le \sup u^0$.
* `ConservationLaw.friedrich_nonlocal_existence_single`: single-kernel projection yielding
  existence, uniqueness, and the maximum principle for a fixed anisotropic kernel $\eta$.
* `ConservationLaw.nonlocal_const_wellPosedness`: explicit global existence, uniqueness, and
  maximum principle for constant initial data $u^0 \equiv c$.
* `ConservationLaw.not_exists_nonlocal_solution_mem_Icc_of_wrong_sign_velocity`: sharpness
  counterexample showing that dropping the sign assumption $V_1' \ge 0$ (even while keeping
  $u^0 \in W^{2,\infty}(\mathbb{R})$, $u^0 \ge 0$,
  $V_1, V_2 \in W^{3,\infty}_{\mathrm{loc}}(\mathbb{R})$, $V_2' \le 0$, and
  `IsAnisotropicKernel expKernel`) makes it impossible for any classical solution on
  $[0, 1] \times \mathbb{R}$ to stay within $[\inf u^0, \sup u^0]$.
-/

public section

noncomputable section

namespace ConservationLaw

open MeasureTheory Set Filter Topology

/-! ### Global Well-Posedness Theorem (Friedrich–Göttlich–Keimer–Pflug 2022, Theorem 2.3) -/

/-- **Global well-posedness and maximum principle for nonlocal conservation laws with
non-locality in density and velocity** (Friedrich, Göttlich, Keimer, and Pflug,
*Conservation laws with nonlocality in density and velocity and their applicability in traffic flow
modelling*, XVI International Conference on Hyperbolic Problems: Theory, Numerics, Applications
(HYP 2022), Springer, pp. 347–357, 2022, Theorem 2.3, adapted from right-supported non-increasing
kernels $\mathrm{supp}(\eta) \subset \mathbb{R}_+$ to left-supported non-decreasing kernels
$\mathrm{supp}(\eta) \subset \mathbb{R}_-$ by spatial reflection $x \mapsto -x$):

Suppose $u^0 \in W^{2,\infty}(\mathbb{R})$ with $u^0 \ge 0$,
$V_1, V_2 \in W^{3,\infty}_{\mathrm{loc}}(\mathbb{R})$, and $V_1'(\xi) \ge 0$,
$V_2'(\xi) \le 0$ for all $\xi \in [\lambda_{\min}, \lambda_{\max}]$ (where
$\lambda_{\min} = \min(\inf u^0, \inf_{[\inf u^0, \sup u^0]} V_2)$ and
$\lambda_{\max} = \max(\sup u^0, \sup_{[\inf u^0, \sup u^0]} V_2)$). Then for every $T > 0$,
every $\varepsilon > 0$, and every $M_\eta \ge 0$, there exist uniform $W^{2,\infty}$ bounds
$(M_0, M_1, M_2)$ depending only on $u^0, V_1, V_2, T, \varepsilon, M_\eta$ such that for every
anisotropic kernel $\eta$ satisfying $|\eta(x)| \le M_\eta$, there exists a classical solution
$u_\varepsilon$ on $[0, T] \times \mathbb{R}$ satisfying:
1. $u_\varepsilon$ is a classical $W^{2,\infty}$ solution on $[0, T] \times \mathbb{R}$ with
   `HasW2InftyBounds T uε M₀ M₁ M₂`,
2. $\inf u^0 \le u_\varepsilon(t, x) \le \sup u^0$ for all $(t, x) \in [0, T] \times \mathbb{R}$,
   and
3. $u_\varepsilon$ is unique among all classical $W^{2,\infty}([0, T] \times \mathbb{R})$
   solutions. -/
theorem friedrich_nonlocal_wellPosedness
    {V₁ V₂ u₀ : ℝ → ℝ}
    (hu₀ : MemW2InftyReal u₀) (hu₀_nn : ∀ x : ℝ, 0 ≤ u₀ x)
    (hV₁ : MemW3InftyLocReal V₁) (hV₂ : MemW3InftyLocReal V₂)
    (hV₁_nonneg : ∀ ξ ∈ Icc (nonlocalSignLower V₂ u₀) (nonlocalSignUpper V₂ u₀),
      0 ≤ deriv V₁ ξ)
    (hV₂_nonpos : ∀ ξ ∈ Icc (nonlocalSignLower V₂ u₀) (nonlocalSignUpper V₂ u₀),
      deriv V₂ ξ ≤ 0)
    {T ε M_η : ℝ} (hT : 0 < T) (hε : 0 < ε) (hM_η : 0 ≤ M_η) :
    ∃ M₀ M₁ M₂ : ℝ,
      ∀ η : ℝ → ℝ, IsAnisotropicKernel η → (∀ x : ℝ, |η x| ≤ M_η) →
        ∃ uε : ℝ × ℝ → ℝ,
          (IsNonlocalConservationSolution V₁ V₂ η ε u₀ T uε ∧
            HasW2InftyBounds T uε M₀ M₁ M₂) ∧
          (∀ t ∈ Icc 0 T, ∀ x : ℝ, uε (t, x) ∈ Icc (initialDataInf u₀) (initialDataSup u₀)) ∧
          (∀ v : ℝ × ℝ → ℝ, IsNonlocalConservationSolution V₁ V₂ η ε u₀ T v →
            ∀ t ∈ Icc 0 T, ∀ x : ℝ, v (t, x) = uε (t, x)) := by
  obtain ⟨M₀, M₁, M₂, hunif⟩ :=
    exists_nonlocal_w2Infty_solution_uniform hu₀ hu₀_nn hV₁ hV₂ hV₁_nonneg hV₂_nonpos hT hε hM_η
  refine ⟨M₀, M₁, M₂, fun η hη hMη ↦ ?_⟩
  obtain ⟨uε, hsol, hbnd, hmem⟩ := hunif η hη hMη
  exact ⟨uε, ⟨hsol, hbnd⟩, hmem, fun v hv ↦ hv.eqOn hV₁ hV₂ hη hT hε hsol⟩

/-- Single-kernel projection of `friedrich_nonlocal_wellPosedness`: for a fixed anisotropic kernel
$\eta$, produces a unique classical $W^{2,\infty}([0, T] \times \mathbb{R})$ solution
$u_\varepsilon$ satisfying the $[\inf u^0, \sup u^0]$ maximum principle. -/
theorem friedrich_nonlocal_existence_single
    {V₁ V₂ η u₀ : ℝ → ℝ}
    (hu₀ : MemW2InftyReal u₀) (hu₀_nn : ∀ x : ℝ, 0 ≤ u₀ x)
    (hV₁ : MemW3InftyLocReal V₁) (hV₂ : MemW3InftyLocReal V₂)
    (hV₁_nonneg : ∀ ξ ∈ Icc (nonlocalSignLower V₂ u₀) (nonlocalSignUpper V₂ u₀),
      0 ≤ deriv V₁ ξ)
    (hV₂_nonpos : ∀ ξ ∈ Icc (nonlocalSignLower V₂ u₀) (nonlocalSignUpper V₂ u₀),
      deriv V₂ ξ ≤ 0)
    (hη : IsAnisotropicKernel η)
    {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) :
    ∃ uε : ℝ × ℝ → ℝ,
      IsNonlocalConservationSolution V₁ V₂ η ε u₀ T uε ∧
      (∀ t ∈ Icc 0 T, ∀ x : ℝ, uε (t, x) ∈ Icc (initialDataInf u₀) (initialDataSup u₀)) ∧
      (∀ v : ℝ × ℝ → ℝ, IsNonlocalConservationSolution V₁ V₂ η ε u₀ T v →
        ∀ t ∈ Icc 0 T, ∀ x : ℝ, v (t, x) = uε (t, x)) := by
  obtain ⟨M_η, hM_η⟩ := hη.bounded
  have hM_η_nn : 0 ≤ M_η := (abs_nonneg (η 0)).trans (hM_η 0)
  obtain ⟨_, _, _, hall⟩ :=
    friedrich_nonlocal_wellPosedness hu₀ hu₀_nn hV₁ hV₂ hV₁_nonneg hV₂_nonpos hT hε hM_η_nn
  obtain ⟨uε, ⟨hsol, _⟩, hrange, huniq⟩ := hall η hη hM_η
  exact ⟨uε, hsol, hrange, huniq⟩

/-! ### Base case and sharpness theorems -/

/-- **Unconditional base case (constant initial data)**: when $u^0 \equiv c$, the constant
function $u_\varepsilon(t, x) \equiv c$ is unconditionally a global classical $W^{2,\infty}$
solution of the nonlocal conservation law for any $V_1, V_2$, any anisotropic kernel $\eta$,
any $\varepsilon > 0$, and any $T \ge 0$, satisfies the maximum principle
$u_\varepsilon(t, x) \in [\inf u^0, \sup u^0] = \{c\}$, and is the unique classical solution with
values in $[\inf u^0, \sup u^0]$. -/
theorem nonlocal_const_wellPosedness (V₁ V₂ : ℝ → ℝ) {η : ℝ → ℝ}
    (hη : IsAnisotropicKernel η) {ε : ℝ} (hε : 0 < ε) (c T : ℝ) :
    ∃ uε : ℝ × ℝ → ℝ,
      IsNonlocalConservationSolution V₁ V₂ η ε (fun _ ↦ c) T uε ∧
      (∀ t ∈ Icc 0 T, ∀ x : ℝ,
        uε (t, x) ∈ Icc (initialDataInf (fun _ ↦ c)) (initialDataSup (fun _ ↦ c))) ∧
      (∀ v : ℝ × ℝ → ℝ, IsNonlocalConservationSolution V₁ V₂ η ε (fun _ ↦ c) T v →
        (∀ t ∈ Icc 0 T, ∀ x : ℝ,
          v (t, x) ∈ Icc (initialDataInf (fun _ ↦ c)) (initialDataSup (fun _ ↦ c))) →
        ∀ t ∈ Icc 0 T, ∀ x : ℝ, v (t, x) = uε (t, x)) := by
  refine ⟨fun _ ↦ c, isNonlocalConservationSolution_const V₁ V₂ hη hε c T, ?_, ?_⟩
  · intro t _ x
    simp [initialDataInf_const, initialDataSup_const]
  · intro v _ hv_range t ht x
    have hmem := hv_range t ht x
    simp only [initialDataInf_const, initialDataSup_const, mem_Icc] at hmem
    linarith [hmem.1, hmem.2]

private theorem bumpTestData_hasDerivAt (x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ (1 + z ^ 2)⁻¹) (-2 * x / (1 + x ^ 2) ^ 2) x := by
  have hden : (1 + x ^ 2) ≠ 0 := by positivity
  have hd : HasDerivAt (fun z : ℝ ↦ 1 + z ^ 2) (0 + 2 * x) x :=
    (hasDerivAt_const x 1).add (by simpa using hasDerivAt_pow 2 x)
  have hinv := hd.inv hden
  refine hinv.congr_deriv ?_
  ring

private theorem bumpTestData_memW2InftyReal :
    MemW2InftyReal (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) := by
  have hcd : ContDiff ℝ 3 (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) := by
    refine ContDiff.inv (contDiff_const.add (contDiff_id.pow 2)) fun x ↦ ?_
    positivity
  refine ⟨hcd.differentiable (by norm_num), ?_⟩
  have hderiv_eq : deriv (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) = fun x : ℝ ↦ -2 * x / (1 + x ^ 2) ^ 2 := by
    ext x; exact (bumpTestData_hasDerivAt x).deriv
  have hd2_cont : ContDiff ℝ 2 (deriv (fun x : ℝ ↦ (1 + x ^ 2)⁻¹)) := by
    rw [hderiv_eq]
    refine (contDiff_const.mul contDiff_id).div
      ((contDiff_const.add (contDiff_id.pow 2)).pow 2) fun x ↦ ?_
    positivity
  have hd2_diff : Differentiable ℝ (deriv (fun x : ℝ ↦ (1 + x ^ 2)⁻¹)) :=
    hd2_cont.differentiable (by norm_num)
  have hM2_bound : ∀ x : ℝ, |deriv (deriv (fun x : ℝ ↦ (1 + x ^ 2)⁻¹)) x| ≤ 6 := by
    intro x
    have hd2 : HasDerivAt (fun z : ℝ ↦ -2 * z / (1 + z ^ 2) ^ 2)
        ((6 * x ^ 2 - 2) / (1 + x ^ 2) ^ 3) x := by
      have hnum : HasDerivAt (fun z : ℝ ↦ -2 * z) (-2) x := by
        simpa using (hasDerivAt_id x).const_mul (-2)
      have hden_at : HasDerivAt (fun z : ℝ ↦ (1 + z ^ 2) ^ 2)
          (2 * (1 + x ^ 2) ^ 1 * (2 * x)) x := by
        have h1 : HasDerivAt (fun z : ℝ ↦ 1 + z ^ 2) (2 * x) x := by
          convert (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_pow 2 x) using 1
          ring
        exact (hasDerivAt_pow 2 (1 + x ^ 2)).comp x h1
      have hq := hnum.div hden_at (by positivity : (1 + x ^ 2) ^ 2 ≠ 0)
      refine hq.congr_deriv ?_
      have hne : 1 + x ^ 2 ≠ 0 := by positivity
      field_simp [hne]
      ring
    rw [hderiv_eq, hd2.deriv, abs_div, abs_of_pos (by positivity : 0 < (1 + x ^ 2) ^ 3)]
    rw [div_le_iff₀ (by positivity : 0 < (1 + x ^ 2) ^ 3)]
    have hnum_le : |6 * x ^ 2 - 2| ≤ 6 * (1 + x ^ 2) := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg x]
    have h1x : 1 ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
    calc |6 * x ^ 2 - 2| ≤ 6 * (1 + x ^ 2) := hnum_le
      _ ≤ 6 * (1 + x ^ 2) ^ 3 := by nlinarith [sq_nonneg (1 + x ^ 2), h1x]
  refine ⟨1, 1, 6, zero_le_one, zero_le_one, by norm_num, ?_, ?_, ?_⟩
  · intro x
    rw [abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])
  · intro x
    rw [hderiv_eq, abs_div, abs_of_pos (by positivity : 0 < (1 + x ^ 2) ^ 2)]
    rw [div_le_iff₀ (by positivity : 0 < (1 + x ^ 2) ^ 2), one_mul]
    have h2x : |-2 * x| ≤ 1 + x ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (x - 1), sq_nonneg (x + 1)]
    have h1x : 1 ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
    exact h2x.trans (by nlinarith)
  · intro x y
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := deriv (fun x : ℝ ↦ (1 + x ^ 2)⁻¹))
      (f' := deriv (deriv (fun x : ℝ ↦ (1 + x ^ 2)⁻¹)))
      (fun z _ ↦ hd2_diff.differentiableAt.hasDerivAt.hasDerivWithinAt)
      (fun z _ ↦ by rw [Real.norm_eq_abs]; exact hM2_bound z)
      convex_univ (mem_univ x) (mem_univ y)

private theorem initialDataSup_bumpTestData :
    initialDataSup (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) = 1 := by
  refine le_antisymm ?_ ?_
  · rw [initialDataSup_def]
    refine csSup_le ⟨(1 + (0 : ℝ) ^ 2)⁻¹, ⟨0, rfl⟩⟩ ?_
    rintro _ ⟨x, rfl⟩
    exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])
  · have hle : (1 + (0 : ℝ) ^ 2)⁻¹ ≤ initialDataSup (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) :=
      le_initialDataSup bumpTestData_memW2InftyReal 0
    simpa using hle

/-- **Sharpness of the velocity sign assumption $V_1' \ge 0$**:
for the smooth $W^{2,\infty}(\mathbb{R})$ nonnegative initial datum $u^0(x) = (1 + x^2)^{-1}$,
the exponential anisotropic kernel $\eta_{\exp}$, and the $W^{3,\infty}_{\mathrm{loc}}(\mathbb{R})$
velocities $V_1(\xi) = -\xi$ and $V_2(\xi) = -\xi$ (so all hypotheses of
`friedrich_nonlocal_wellPosedness` hold except $V_1' \ge 0$, as $V_2' = -1 \le 0$ while
$V_1' = -1 < 0$), NO classical $W^{2,\infty}([0, 1] \times \mathbb{R})$ solution $u_\varepsilon$
at $\varepsilon = 1$ can remain in the invariant interval $[\inf u^0, \sup u^0]$. -/
theorem not_exists_nonlocal_solution_mem_Icc_of_wrong_sign_velocity :
    MemW2InftyReal (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) ∧
    (∀ x : ℝ, 0 ≤ (1 + x ^ 2)⁻¹) ∧
    MemW3InftyLocReal (fun ξ : ℝ ↦ -ξ) ∧
    (∀ ξ : ℝ, deriv (fun ζ : ℝ ↦ -ζ) ξ ≤ 0) ∧
    IsAnisotropicKernel expKernel ∧
    ¬ ∃ uε : ℝ × ℝ → ℝ,
        IsNonlocalConservationSolution (fun ξ ↦ -ξ) (fun ξ ↦ -ξ) expKernel 1
          (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) 1 uε ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℝ,
          uε (t, x) ∈ Icc (initialDataInf (fun x : ℝ ↦ (1 + x ^ 2)⁻¹))
            (initialDataSup (fun x : ℝ ↦ (1 + x ^ 2)⁻¹)) := by
  let u₀ : ℝ → ℝ := fun x ↦ (1 + x ^ 2)⁻¹
  have hu₀_nn : ∀ x : ℝ, 0 ≤ u₀ x := fun x ↦ by dsimp [u₀]; positivity
  have hV_mem : MemW3InftyLocReal (fun ξ : ℝ ↦ -ξ) :=
    memW3InftyLocReal_of_contDiff_three contDiff_id.neg
  have hV_deriv : ∀ ξ : ℝ, deriv (fun ζ : ℝ ↦ -ζ) ξ ≤ 0 := fun ξ ↦ by
    have hd : HasDerivAt (fun ζ : ℝ ↦ -ζ) (-1) ξ := (hasDerivAt_id ξ).neg
    rw [hd.deriv]; norm_num
  refine ⟨bumpTestData_memW2InftyReal, hu₀_nn, hV_mem, hV_deriv,
    isAnisotropicKernel_expKernel, ?_⟩
  rintro ⟨uε, huε_sol, huε_range⟩
  obtain ⟨huε_w2, huε_init, huε_pde⟩ :=
    (isNonlocalConservationSolution_iff _ _ _ _ _ _ _).mp huε_sol
  let g : ℝ → ℝ := fun y ↦ ∫ w, u₀ (y - w) * expKernel w
  let g' : ℝ → ℝ := fun y ↦ ∫ w, (-2 * (y - w) / (1 + (y - w) ^ 2) ^ 2) * expKernel w
  have hg_eq : ∀ y : ℝ,
      (-spatialConv (fun q ↦ -(uε q)) (rescaledKernel expKernel 1) 0 y) = g y := by
    intro y
    rw [spatialConv_apply]
    have hsub1 : ∫ z, (-uε (0, z)) * rescaledKernel expKernel 1 (y - z) =
        - ∫ z, u₀ z * expKernel (y - z) := by
      rw [← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp only
      rw [huε_init z, rescaledKernel_apply, inv_one, div_one, one_mul]
      dsimp [u₀]
      ring
    rw [hsub1, neg_neg]
    have hshift := (integral_sub_left_eq_self
      (fun z ↦ u₀ z * expKernel (y - z)) volume y).symm
    simpa [g, sub_sub_cancel] using hshift
  have hker_int : Integrable expKernel volume := isAnisotropicKernel_expKernel.integrable
  have hb_cont : Continuous u₀ := bumpTestData_memW2InftyReal.continuous
  have hb'_cont : Continuous (fun z : ℝ ↦ -2 * z / (1 + z ^ 2) ^ 2) :=
    (continuous_const.mul continuous_id).div
      ((continuous_const.add (continuous_pow 2)).pow 2) fun z ↦ by positivity
  have hb_bdd : ∀ z : ℝ, |u₀ z| ≤ 1 := fun z ↦ by
    dsimp [u₀]
    rw [abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg z])
  have hb'_bdd : ∀ z : ℝ, |-2 * z / (1 + z ^ 2) ^ 2| ≤ 1 := fun z ↦ by
    rw [abs_div, abs_of_pos (by positivity : 0 < (1 + z ^ 2) ^ 2),
      div_le_iff₀ (by positivity : 0 < (1 + z ^ 2) ^ 2), one_mul]
    have h2z : |-2 * z| ≤ 1 + z ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (z - 1), sq_nonneg (z + 1)]
    have h1z : 1 ≤ 1 + z ^ 2 := by nlinarith [sq_nonneg z]
    exact h2z.trans (by nlinarith)
  have hg_deriv : HasDerivAt g (g' 0) 0 := by
    have hF : ∀ y w, HasDerivAt (fun z ↦ u₀ (z - w) * expKernel w)
        ((-2 * (y - w) / (1 + (y - w) ^ 2) ^ 2) * expKernel w) y := by
      intro y w
      have h1 : HasDerivAt (fun z : ℝ ↦ z - w) 1 y := (hasDerivAt_id y).sub_const w
      simpa using ((bumpTestData_hasDerivAt (y - w)).comp y h1).mul_const (expKernel w)
    have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (E := ℝ)
      (F := fun y w ↦ u₀ (y - w) * expKernel w)
      (F' := fun y w ↦ (-2 * (y - w) / (1 + (y - w) ^ 2) ^ 2) * expKernel w)
      (bound := fun w ↦ |expKernel w|) (x₀ := 0) (s := univ)
      univ_mem
      (Filter.Eventually.of_forall fun y ↦
        (hker_int.bdd_mul (c := 1)
          (hb_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun w ↦ hb_bdd _)).aestronglyMeasurable)
      (hker_int.bdd_mul (c := 1)
        (hb_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun w ↦ hb_bdd _))
      (hker_int.bdd_mul (c := 1)
        (hb'_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun w ↦ hb'_bdd _)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w y _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        simpa [one_mul] using mul_le_mul_of_nonneg_right (hb'_bdd (y - w)) (abs_nonneg _))
      hker_int.abs
      (Filter.Eventually.of_forall fun w y _ ↦ hF y w)
    exact hmain.2
  have hg'_neg : g' 0 < 0 := by
    let c : ℝ := 2 * Real.exp (-2) / 25
    have hc_pos : 0 < c := by positivity
    let step : ℝ → ℝ := (Icc (-2 : ℝ) (-1)).indicator (fun _ ↦ -c)
    have hstep_int : Integrable step volume :=
      (integrableOn_const (hs := by simp)).integrable_indicator measurableSet_Icc
    have hg'_int : Integrable (fun w ↦ (-2 * (0 - w) / (1 + (0 - w) ^ 2) ^ 2) * expKernel w)
        volume :=
      hker_int.bdd_mul (c := 1)
        (hb'_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun w ↦ hb'_bdd _)
    have hmono : g' 0 ≤ ∫ w, step w := by
      refine integral_mono hg'_int hstep_int fun w ↦ ?_
      by_cases hw_pos : 0 < w
      · have hnot : w ∉ Icc (-2 : ℝ) (-1) := fun h ↦ by linarith [h.2]
        rw [expKernel_def]
        simp [indicator_of_notMem (notMem_Iic.mpr hw_pos), step, indicator_of_notMem hnot]
      · have hw_le : w ≤ 0 := not_lt.mp hw_pos
        have hexp_eq : expKernel w = Real.exp w := by
          rw [expKernel_def]
          exact indicator_of_mem (mem_Iic.mpr hw_le) _
        have hle_zero : (-2 * (0 - w) / (1 + (0 - w) ^ 2) ^ 2) * expKernel w ≤ 0 := by
          rw [hexp_eq]
          have hnum : -2 * (0 - w) ≤ 0 := by linarith
          exact mul_nonpos_of_nonpos_of_nonneg
            (div_nonpos_of_nonpos_of_nonneg hnum (by positivity)) (Real.exp_pos w).le
        by_cases hw_mem : w ∈ Icc (-2 : ℝ) (-1)
        · dsimp only [step]
          rw [indicator_of_mem hw_mem, hexp_eq]
          have hnum : -2 * (0 - w) ≤ -2 := by linarith [hw_mem.2]
          have hden : (1 + (0 - w) ^ 2) ^ 2 ≤ 25 := by
            have h1 : 1 + (0 - w) ^ 2 ≤ 5 := by nlinarith [hw_mem.1, hw_mem.2]
            nlinarith
          have hfrac : (-2 * (0 - w)) / (1 + (0 - w) ^ 2) ^ 2 ≤ -2 / 25 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
          have hexp_ge : Real.exp (-2) ≤ Real.exp w := Real.exp_le_exp.mpr hw_mem.1
          calc (-2 * (0 - w) / (1 + (0 - w) ^ 2) ^ 2) * Real.exp w
              ≤ (-2 / 25) * Real.exp w :=
                mul_le_mul_of_nonneg_right hfrac (Real.exp_pos w).le
            _ ≤ (-2 / 25) * Real.exp (-2) := by nlinarith
            _ = -c := by dsimp [c]; ring
        · dsimp only [step]
          rw [indicator_of_notMem hw_mem]
          exact hle_zero
    have hstep_val : ∫ w, step w = -c := by
      dsimp only [step]
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le (by norm_num : (-2 : ℝ) ≤ -1)]
      norm_num
    linarith
  have hpde0 := (huε_pde 0 ⟨le_rfl, zero_le_one⟩ 0).2
  have hflux_eq : (fun y ↦ -spatialConv (fun q ↦ -(uε q)) (rescaledKernel expKernel 1) 0 y *
      uε (0, y)) = fun y ↦ g y * u₀ y := by
    ext y
    rw [hg_eq y, huε_init y]
  have hprod_deriv : HasDerivAt (fun y ↦ g y * u₀ y)
      (g' 0 * u₀ 0 + g 0 * (-2 * 0 / (1 + 0 ^ 2) ^ 2)) 0 :=
    hg_deriv.mul (bumpTestData_hasDerivAt 0)
  rw [hflux_eq, hprod_deriv.deriv] at hpde0
  have hb0 : u₀ 0 = 1 := by simp [u₀]
  have hdt_pos : 0 < deriv (fun s ↦ uε (s, 0)) 0 := by
    simp only [hb0, mul_one, mul_zero, zero_div, add_zero] at hpde0
    linarith
  have ht_deriv : HasDerivAt (fun s ↦ uε (s, 0)) (deriv (fun s ↦ uε (s, 0)) 0) 0 :=
    (huε_w2.differentiableAt_time 0 ⟨le_rfl, zero_le_one⟩ 0).hasDerivAt
  have hev := (tendsto_order.mp ht_deriv.tendsto_slope_zero_right).1 0 hdt_pos
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hev
  let t : ℝ := min (1 / 2) (r / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hr_pos)
  have ht_Icc : t ∈ Icc (0 : ℝ) 1 :=
    ⟨ht_pos.le, (min_le_left _ _).trans (by norm_num)⟩
  have ht_r : dist t 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_pos)
  have hslope_pos : 0 < t⁻¹ • (uε (0 + t, 0) - uε (0, 0)) := hr ht_r (mem_Ioi.mpr ht_pos)
  rw [smul_eq_mul, zero_add, huε_init 0] at hslope_pos
  norm_num at hslope_pos
  have huε_gt : 1 < uε (t, 0) := by
    have hmul := mul_pos ht_pos hslope_pos
    rw [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at hmul
    linarith
  have hmem := (huε_range t ht_Icc 0).2
  rw [initialDataSup_bumpTestData] at hmem
  linarith

end ConservationLaw

end
