/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Dynamics.Flow.LotkaVolterra.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Volterra–Goh Lyapunov Functions and Goh's Global Attractivity Theorem

Global positive-orthant well-posedness, Lyapunov stability, and global convergence for
generalized Lotka–Volterra systems $\dot{\mathbf{x}} = \mathrm{diag}(\mathbf{x})(\mathbf{r}
+ C\mathbf{x})$ satisfying Goh's diagonal dissipation condition $C D + D C^{\top} \prec 0$
($D = \mathrm{diag}(\mathbf{d}) \succ 0$):

1. **Volterra–Goh Lyapunov function and compact positive sublevel boxes**:
   `PaperLib.Dynamics.gohPhi` ($\phi(u) = u - 1 - \ln u$), `PaperLib.Dynamics.gohLyapunov`
   ($V_{\mathbf{w}, \mathbf{x}^*}(\mathbf{x}) = \sum_i w_i (x_i - x_i^* - x_i^* \ln(x_i / x_i^*))$),
   and `PaperLib.Dynamics.gohSublevelSet`, with nonnegativity, exact zero set, explicit positive
   compact enclosing boxes $B_M = \prod_i [a_i, b_i]$, and unconditional sublevel compactness.
2. **Goh dissipation, forward positivity, and global attractivity**: diagonal congruence
   `PaperLib.Dynamics.posDef_neg_diagonal_mul_add_transpose_iff`, quadratic dissipation bound
   `PaperLib.Dynamics.exists_kappa_goh_dissipation`, trajectory derivative
   `PaperLib.Dynamics.hasDerivWithinAt_gohLyapunov_comp`, positive invariance of
   $\mathbb{R}^\iota_{>0}$ on $[0, T]$ and $[0, \infty)$
   (`PaperLib.Dynamics.pos_of_hasDerivWithinAt_lotkaVolterra_Icc`,
   `PaperLib.Dynamics.pos_of_hasDerivWithinAt_lotkaVolterra_Ici`,
   `PaperLib.Dynamics.isPositivelyInvariant_posOrthant_lotkaVolterraField`), and Goh's global
   attractivity theorem (`PaperLib.Dynamics.goh_globalAttractivity`,
   `PaperLib.Dynamics.isGloballyAsymptoticallyStableIn_of_goh_posDef`,
   `PaperLib.Dynamics.tendsto_of_goh_posDef`,
   `PaperLib.Dynamics.goh_hurwitzStable_and_lyapunovStable`, and the negative-definite
   specialization `PaperLib.Dynamics.tendsto_of_neg_posDef`) stated on canonical
   `ODE.IsLyapunovStable`, `ODE.IsPositivelyInvariant`, and `ODE.IsGloballyAsymptoticallyStableIn`.
3. **Ecological, blowup, and sharpness witnesses**: two-species weak competition/mutualism,
   strong competition bistability, strong mutualism finite-time blowup, asymmetric weighted Goh
   dissipation where $-(C + C^{\top})$ fails positive definiteness, finite backward-time blowup,
   unfeasible symmetric complex spectrum, and skew-symmetric conserved center dynamics.

## Main declarations

* `PaperLib.Dynamics.gohPhi` (`_def`, `_one`, `_nonneg`, `_eq_zero_iff`, `hasDerivAt_gohPhi`,
  `_bounds`), `PaperLib.Dynamics.gohLyapunov` (`_def`, `_self`, `_eq_sum_gohPhi`, `_nonneg`,
  `_eq_zero_iff`, `continuousOn_gohLyapunov`), `PaperLib.Dynamics.gohSublevelSet` (`_def`,
  `mem_gohSublevelSet_iff`, `_subset_box`, `isCompact_gohSublevelSet`).
* `PaperLib.Dynamics.posDef_neg_diagonal_mul_add_transpose_iff`,
  `PaperLib.Dynamics.exists_kappa_goh_dissipation`, `PaperLib.Dynamics.isUnit_of_goh_posDef`,
  `PaperLib.Dynamics.hasDerivWithinAt_gohLyapunov_comp`,
  `PaperLib.Dynamics.pos_of_hasDerivWithinAt_lotkaVolterra_Icc`,
  `PaperLib.Dynamics.pos_of_hasDerivWithinAt_lotkaVolterra_Ici`,
  `PaperLib.Dynamics.isPositivelyInvariant_posOrthant_lotkaVolterraField`,
  `PaperLib.Dynamics.goh_hurwitzStable_and_lyapunovStable`,
  `PaperLib.Dynamics.tendsto_of_goh_posDef`,
  `PaperLib.Dynamics.isGloballyAsymptoticallyStableIn_of_goh_posDef`,
  `PaperLib.Dynamics.goh_globalAttractivity`, `PaperLib.Dynamics.tendsto_of_neg_posDef`.

## References

* B.-S. Goh, *Global Stability in Many-Species Systems*, The American Naturalist 111 (1977),
  135–143, DOI: `10.1086/283144`.
* Y. Takeuchi, *Global Dynamical Properties of Lotka–Volterra Systems*, World Scientific (1996),
  DOI: `10.1142/9789812830548`.
-/

public section

open Filter Matrix Polynomial Set
open scoped Topology

namespace PaperLib.Dynamics

/-! ### 1. Volterra–Goh Lyapunov Function and Compact Positive Sublevel Sets -/

section GohLyapunovFunc

/-- The scalar **Volterra–Goh integrand** $\phi(u) = u - 1 - \ln u$ on `(0, ∞)`. -/
noncomputable def gohPhi (u : ℝ) : ℝ := u - 1 - Real.log u

/-- Definitional unfolding of `PaperLib.Dynamics.gohPhi`. -/
theorem gohPhi_def (u : ℝ) : gohPhi u = u - 1 - Real.log u := by rfl

/-- Value of `PaperLib.Dynamics.gohPhi` at `1`. -/
@[simp, grind =]
theorem gohPhi_one : gohPhi 1 = 0 := by simp [gohPhi_def]

/-- **Nonnegativity of `PaperLib.Dynamics.gohPhi`**: $\phi(u) \ge 0$ for all `u > 0`. -/
theorem gohPhi_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ gohPhi u := by
  rw [gohPhi_def]; linarith [Real.log_le_sub_one_of_pos hu]

/-- **Zero characterization of `PaperLib.Dynamics.gohPhi`**: for `u > 0`, $\phi(u) = 0$ iff
`u = 1`. -/
theorem gohPhi_eq_zero_iff {u : ℝ} (hu : 0 < u) : gohPhi u = 0 ↔ u = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, gohPhi_one]⟩
  rw [gohPhi_def] at h
  have hlog : Real.log u = 0 := by
    by_contra hne
    have hexp := Real.add_one_lt_exp hne
    rw [Real.exp_log hu] at hexp
    linarith
  simpa [hlog] using (Real.exp_log hu).symm

/-- **Derivative of `PaperLib.Dynamics.gohPhi`**: at any `u > 0`, `gohPhi` has derivative
`1 - u⁻¹`. -/
theorem hasDerivAt_gohPhi {u : ℝ} (hu : 0 < u) : HasDerivAt gohPhi (1 - u⁻¹) u := by
  change HasDerivAt (fun x : ℝ ↦ x - 1 - Real.log x) (1 - u⁻¹) u
  exact ((hasDerivAt_id u).sub_const 1).sub (Real.hasDerivAt_log hu.ne')

/-- Continuity of `PaperLib.Dynamics.gohPhi` on `(0, ∞)`. -/
theorem continuousOn_gohPhi : ContinuousOn gohPhi (Ioi 0) :=
  fun u (hu : 0 < u) ↦ (hasDerivAt_gohPhi hu).continuousAt.continuousWithinAt

/-- **Explicit sublevel bounds for `PaperLib.Dynamics.gohPhi`**: for `u > 0`, `gohPhi u ≤ C`
implies `Real.exp (-(C + 1)) < u` and `u ≤ 2 * (C + Real.log 2)`. -/
theorem gohPhi_bounds {u C : ℝ} (hu : 0 < u) (hphi : gohPhi u ≤ C) :
    Real.exp (-(C + 1)) < u ∧ u ≤ 2 * (C + Real.log 2) := by
  rw [gohPhi_def] at hphi
  refine ⟨?_, ?_⟩
  · have hlt : -(C + 1) < Real.log u := by linarith
    simpa [Real.exp_log hu] using Real.exp_lt_exp.mpr hlt
  · have hhalf : Real.log (u / 2) ≤ u / 2 - 1 := Real.log_le_sub_one_of_pos (half_pos hu)
    rw [Real.log_div hu.ne' two_ne_zero] at hhalf
    linarith

/-- For `C ≥ 0`, the sublevel box endpoints satisfy `0 < exp (-(C + 1)) < 1 < 2 * (C + log 2)`. -/
theorem gohPhi_box_endpoints {C : ℝ} (hC : 0 ≤ C) :
    0 < Real.exp (-(C + 1)) ∧ Real.exp (-(C + 1)) < 1 ∧ 1 < 2 * (C + Real.log 2) :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith), by linarith [Real.log_two_gt_d9]⟩

/-- The **Volterra–Goh Lyapunov function**
$V_{\mathbf{w}, \mathbf{x}^*}(\mathbf{x}) = \sum_i w_i (x_i - x_i^* - x_i^* \ln(x_i / x_i^*))$. -/
noncomputable def gohLyapunov {ι : Type*} [Fintype ι] (w xStar x : ι → ℝ) : ℝ :=
  ∑ i : ι, w i * (x i - xStar i - xStar i * Real.log (x i / xStar i))

/-- Definitional unfolding of `PaperLib.Dynamics.gohLyapunov`. -/
theorem gohLyapunov_def {ι : Type*} [Fintype ι] (w xStar x : ι → ℝ) :
    gohLyapunov w xStar x =
      ∑ i : ι, w i * (x i - xStar i - xStar i * Real.log (x i / xStar i)) := by rfl

/-- Value of `PaperLib.Dynamics.gohLyapunov` at `xStar` whenever `∀ i, 0 < xStar i`. -/
@[simp, grind =]
theorem gohLyapunov_self {ι : Type*} [Fintype ι] (w : ι → ℝ) {xStar : ι → ℝ}
    (hxStar : ∀ i, 0 < xStar i) : gohLyapunov w xStar xStar = 0 := by
  rw [gohLyapunov_def]
  exact Finset.sum_eq_zero fun i _ ↦ by simp [(hxStar i).ne']

/-- Rewriting `PaperLib.Dynamics.gohLyapunov` in terms of `PaperLib.Dynamics.gohPhi` when
`∀ i, 0 < xStar i`. -/
theorem gohLyapunov_eq_sum_gohPhi {ι : Type*} [Fintype ι] (w : ι → ℝ) {xStar : ι → ℝ}
    (hxStar : ∀ i, 0 < xStar i) (x : ι → ℝ) :
    gohLyapunov w xStar x = ∑ i : ι, w i * xStar i * gohPhi (x i / xStar i) := by
  rw [gohLyapunov_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gohPhi_def]
  calc w i * (x i - xStar i - xStar i * Real.log (x i / xStar i))
      = w i * (xStar i * (x i / xStar i) - xStar i - xStar i * Real.log (x i / xStar i)) := by
          rw [mul_div_cancel₀ _ (hxStar i).ne']
    _ = w i * xStar i * (x i / xStar i - 1 - Real.log (x i / xStar i)) := by ring

/-- **Nonnegativity of `PaperLib.Dynamics.gohLyapunov`** on `ℝ^ι_{>0}` for positive weights and
anchor. -/
theorem gohLyapunov_nonneg {ι : Type*} [Fintype ι] {w xStar x : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hxStar : ∀ i, 0 < xStar i) (hx : ∀ i, 0 < x i) :
    0 ≤ gohLyapunov w xStar x := by
  rw [gohLyapunov_eq_sum_gohPhi w hxStar x]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_pos (hw i) (hxStar i)).le (gohPhi_nonneg (div_pos (hx i) (hxStar i)))

/-- **Zero characterization of `PaperLib.Dynamics.gohLyapunov`**: on `ℝ^ι_{>0}`,
`gohLyapunov w xStar x = 0 ↔ x = xStar`. -/
theorem gohLyapunov_eq_zero_iff {ι : Type*} [Fintype ι] {w xStar x : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hxStar : ∀ i, 0 < xStar i) (hx : ∀ i, 0 < x i) :
    gohLyapunov w xStar x = 0 ↔ x = xStar := by
  rw [gohLyapunov_eq_sum_gohPhi w hxStar x, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦
    mul_nonneg (mul_pos (hw i) (hxStar i)).le (gohPhi_nonneg (div_pos (hx i) (hxStar i))))]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ ?_⟩
  · have hterm := h i (Finset.mem_univ i)
    have hcoeff : w i * xStar i ≠ 0 := (mul_pos (hw i) (hxStar i)).ne'
    have hphi : gohPhi (x i / xStar i) = 0 := (mul_eq_zero.mp hterm).resolve_left hcoeff
    have hdiv := (gohPhi_eq_zero_iff (div_pos (hx i) (hxStar i))).mp hphi
    exact (div_eq_one_iff_eq (hxStar i).ne').mp hdiv
  · intro i _; subst h; simp [(hxStar i).ne']

/-- Continuity of `PaperLib.Dynamics.gohLyapunov w xStar` on the positive orthant
`{x | ∀ i, 0 < x i}`. -/
theorem continuousOn_gohLyapunov {ι : Type*} [Fintype ι] (w : ι → ℝ) {xStar : ι → ℝ}
    (hxStar : ∀ i, 0 < xStar i) :
    ContinuousOn (gohLyapunov w xStar) {x : ι → ℝ | ∀ i, 0 < x i} := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  change Tendsto (fun y : ι → ℝ ↦
    ∑ i : ι, w i * (y i - xStar i - xStar i * Real.log (y i / xStar i)))
    (𝓝 x) (𝓝 (∑ i : ι, w i * (x i - xStar i - xStar i * Real.log (x i / xStar i))))
  refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
  have hdiv : ContinuousAt (fun y : ι → ℝ ↦ y i / xStar i) x :=
    ((continuous_apply i).continuousAt (x := x)).div_const (xStar i)
  have hlog : ContinuousAt (fun y : ι → ℝ ↦ Real.log (y i / xStar i)) x :=
    (Real.continuousAt_log (div_pos (hx i) (hxStar i)).ne').comp
      (f := fun y : ι → ℝ ↦ y i / xStar i) hdiv
  exact continuousAt_const.mul
    (((continuous_apply i).continuousAt.sub continuousAt_const).sub
      (continuousAt_const.mul hlog))

/-- The **positive `M`-sublevel set** of `PaperLib.Dynamics.gohLyapunov w xStar` inside
`ℝ^ι_{>0}`. -/
noncomputable def gohSublevelSet {ι : Type*} [Fintype ι] (w xStar : ι → ℝ) (M : ℝ) :
    Set (ι → ℝ) :=
  {x : ι → ℝ | (∀ i, 0 < x i) ∧ gohLyapunov w xStar x ≤ M}

/-- Definitional unfolding of `PaperLib.Dynamics.gohSublevelSet`. -/
theorem gohSublevelSet_def {ι : Type*} [Fintype ι] (w xStar : ι → ℝ) (M : ℝ) :
    gohSublevelSet w xStar M = {x : ι → ℝ | (∀ i, 0 < x i) ∧ gohLyapunov w xStar x ≤ M} := by rfl

/-- Membership characterization of `PaperLib.Dynamics.gohSublevelSet`. -/
@[grind =]
theorem mem_gohSublevelSet_iff {ι : Type*} [Fintype ι] {w xStar : ι → ℝ} {M : ℝ} {x : ι → ℝ} :
    x ∈ gohSublevelSet w xStar M ↔ (∀ i, 0 < x i) ∧ gohLyapunov w xStar x ≤ M := Iff.rfl

/-- **Explicit positive compact box enclosing `PaperLib.Dynamics.gohSublevelSet`**: for `M ≥ 0`,
`gohSublevelSet w xStar M` is contained in `∏ i, [a i, b i] ⊂ ℝ^ι_{>0}` with
`0 < a i < xStar i < b i`. -/
theorem gohSublevelSet_subset_box {ι : Type*} [Fintype ι] {w xStar : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hxStar : ∀ i, 0 < xStar i) {M : ℝ} (hM : 0 ≤ M) :
    let C : ι → ℝ := fun i ↦ M / (w i * xStar i)
    let a : ι → ℝ := fun i ↦ xStar i * Real.exp (-(C i + 1))
    let b : ι → ℝ := fun i ↦ 2 * xStar i * (C i + Real.log 2)
    (∀ i, 0 < a i ∧ a i < xStar i ∧ xStar i < b i) ∧
      gohSublevelSet w xStar M ⊆ Set.pi Set.univ (fun i ↦ Set.Icc (a i) (b i)) ∧
      Set.pi Set.univ (fun i ↦ Set.Icc (a i) (b i)) ⊆ {x : ι → ℝ | ∀ i, 0 < x i} ∧
      IsCompact (Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)) := by
  intro C a b
  have ha_pos : ∀ i, 0 < a i := fun i ↦ mul_pos (hxStar i) (Real.exp_pos _)
  have hbox_ord : ∀ i, 0 < a i ∧ a i < xStar i ∧ xStar i < b i := fun i ↦ by
    have hCi : 0 ≤ C i := div_nonneg hM (mul_pos (hw i) (hxStar i)).le
    obtain ⟨_, hexp_lt, hlog_gt⟩ := gohPhi_box_endpoints hCi
    refine ⟨ha_pos i, ?_, ?_⟩
    · dsimp only [a]; nlinarith [hxStar i]
    · dsimp only [b]; nlinarith [hxStar i]
  refine ⟨hbox_ord, fun x hx i _ ↦ ?_, fun x hx i ↦ ?_, isCompact_univ_pi fun _ ↦ isCompact_Icc⟩
  · have hsum_le : w i * xStar i * gohPhi (x i / xStar i) ≤ M := by
      have hV := hx.2
      rw [gohLyapunov_eq_sum_gohPhi w hxStar x] at hV
      exact (Finset.single_le_sum (fun j _ ↦ mul_nonneg (mul_pos (hw j) (hxStar j)).le
        (gohPhi_nonneg (div_pos (hx.1 j) (hxStar j)))) (Finset.mem_univ i)).trans hV
    have hphi_le : gohPhi (x i / xStar i) ≤ C i := by
      rw [le_div_iff₀' (mul_pos (hw i) (hxStar i))]
      exact hsum_le
    obtain ⟨hlow, hup⟩ := gohPhi_bounds (div_pos (hx.1 i) (hxStar i)) hphi_le
    have hx_gt : a i < x i := by
      have hmul := mul_lt_mul_of_pos_left hlow (hxStar i)
      rwa [mul_div_cancel₀ _ (hxStar i).ne'] at hmul
    have hx_le : x i ≤ b i := by
      have hmul := mul_le_mul_of_nonneg_left hup (hxStar i).le
      rw [mul_div_cancel₀ _ (hxStar i).ne'] at hmul
      refine hmul.trans_eq ?_
      dsimp only [b]; ring
    exact ⟨hx_gt.le, hx_le⟩
  · exact (ha_pos i).trans_le (hx i (Set.mem_univ i)).1

/-- **Compactness of every Volterra–Goh sublevel set**: `PaperLib.Dynamics.gohSublevelSet w xStar M`
is compact in `ι → ℝ` for every `M : ℝ` (`= ∅` when `M < 0`, closed inside `B_M` when `M ≥ 0`).
-/
theorem isCompact_gohSublevelSet {ι : Type*} [Fintype ι] {w xStar : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hxStar : ∀ i, 0 < xStar i) (M : ℝ) :
    IsCompact (gohSublevelSet w xStar M) := by
  by_cases hM : 0 ≤ M
  · obtain ⟨_, hsub, hpos, hB_comp⟩ := gohSublevelSet_subset_box hw hxStar hM
    let B : Set (ι → ℝ) :=
      Set.pi Set.univ fun i ↦
        Set.Icc (xStar i * Real.exp (-(M / (w i * xStar i) + 1)))
          (2 * xStar i * (M / (w i * xStar i) + Real.log 2))
    have heq : gohSublevelSet w xStar M = {x ∈ B | gohLyapunov w xStar x ≤ M} := by
      ext x; exact ⟨fun hx ↦ ⟨hsub hx, hx.2⟩, fun hx ↦ ⟨hpos hx.1, hx.2⟩⟩
    have hcl : IsClosed {x ∈ B | gohLyapunov w xStar x ≤ M} :=
      ((continuousOn_gohLyapunov w hxStar).mono hpos).preimage_isClosed_of_isClosed
        hB_comp.isClosed isClosed_Iic
    rw [heq]
    exact hB_comp.of_isClosed_subset hcl fun _ hx ↦ hx.1
  · have hemp : gohSublevelSet w xStar M = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦
      by linarith [gohLyapunov_nonneg hw hxStar hx.1, hx.2]
    rw [hemp]
    exact isCompact_empty

end GohLyapunovFunc

/-! ### 2. Goh Dissipation, Forward Positivity, and Global Attractivity -/

section GohAttractivity

/-- **Diagonal congruence equivalence for Goh dissipation**: for `d > 0` and `w i = (d i)⁻¹`,
`-(diag(w) C + Cᵀ diag(w))` is positive definite iff `-(C diag(d) + diag(d) Cᵀ)` is positive
definite. -/
theorem posDef_neg_diagonal_mul_add_transpose_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} {d w : ι → ℝ} (hd : ∀ i, 0 < d i) (hw : ∀ i, w i = (d i)⁻¹) :
    (-(Matrix.diagonal w * C + Cᵀ * Matrix.diagonal w)).PosDef ↔
      (-(C * Matrix.diagonal d + Matrix.diagonal d * Cᵀ)).PosDef := by
  let W := Matrix.diagonal w
  let D := Matrix.diagonal d
  have hWD : W * D = 1 := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [W, D, hw i, inv_mul_cancel₀ (hd i).ne']
    · simp [W, D, hij]
  have hDW : D * W = 1 := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [W, D, hw i, mul_inv_cancel₀ (hd i).ne']
    · simp [W, D, hij]
  have hcong : -(W * C + Cᵀ * W) = W * (-(C * D + D * Cᵀ)) * W := by
    calc -(W * C + Cᵀ * W)
        = -(W * C * (D * W) + (W * D) * Cᵀ * W) := by rw [hDW, hWD, Matrix.mul_one, Matrix.one_mul]
      _ = W * (-(C * D + D * Cᵀ)) * W := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul,
            Matrix.mul_assoc]
  have hquad (u : ι → ℝ) :
      u ⬝ᵥ (-(W * C + Cᵀ * W)) *ᵥ u = (W *ᵥ u) ⬝ᵥ (-(C * D + D * Cᵀ)) *ᵥ (W *ᵥ u) := by
    rw [hcong]
    calc u ⬝ᵥ (W * (-(C * D + D * Cᵀ)) * W) *ᵥ u
        = u ⬝ᵥ (W *ᵥ ((-(C * D + D * Cᵀ)) *ᵥ (W *ᵥ u))) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = (u ᵥ* W) ⬝ᵥ (-(C * D + D * Cᵀ)) *ᵥ (W *ᵥ u) := Matrix.dotProduct_mulVec _ _ _
      _ = (Wᵀ *ᵥ u) ⬝ᵥ (-(C * D + D * Cᵀ)) *ᵥ (W *ᵥ u) := by rw [Matrix.mulVec_transpose]
      _ = (W *ᵥ u) ⬝ᵥ (-(C * D + D * Cᵀ)) *ᵥ (W *ᵥ u) := by
            dsimp only [W]; rw [Matrix.diagonal_transpose]
  have hsymm_left : (-(W * C + Cᵀ * W)).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
    simp [W, Matrix.transpose_add, Matrix.transpose_mul, Matrix.diagonal_transpose, add_comm]
  have hsymm_right : (-(C * D + D * Cᵀ)).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
    simp [D, Matrix.transpose_add, Matrix.transpose_mul, Matrix.diagonal_transpose, add_comm]
  refine ⟨fun hL ↦ Matrix.PosDef.of_dotProduct_mulVec_pos hsymm_right fun v hv ↦ ?_,
    fun hR ↦ Matrix.PosDef.of_dotProduct_mulVec_pos hsymm_left fun u hu ↦ ?_⟩
  · let u : ι → ℝ := D *ᵥ v
    have hWu : W *ᵥ u = v := by dsimp only [u]; rw [Matrix.mulVec_mulVec, hWD, Matrix.one_mulVec]
    have hu_ne : u ≠ 0 := fun hu0 ↦ hv (by rw [← hWu, hu0, Matrix.mulVec_zero])
    have hpos := hL.dotProduct_mulVec_pos hu_ne
    rwa [star_trivial, hquad u, hWu] at hpos
  · have hWu_ne : W *ᵥ u ≠ 0 := fun h0 ↦ hu <| by
      calc u = (D * W) *ᵥ u := by rw [hDW, Matrix.one_mulVec]
        _ = D *ᵥ (W *ᵥ u) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have hpos := hR.dotProduct_mulVec_pos hWu_ne
    rwa [star_trivial, ← hquad u] at hpos

/-- **Goh quadratic dissipation bound**: if `-(diag(w) C + Cᵀ diag(w))` is positive definite,
there exists `κ > 0` such that `u ⬝ᵥ (diag(w) * C) *ᵥ u ≤ -κ * ∑ i, u i ^ 2` for all `u`. -/
theorem exists_kappa_goh_dissipation {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} {w : ι → ℝ}
    (hQ : (-(Matrix.diagonal w * C + Cᵀ * Matrix.diagonal w)).PosDef) :
    ∃ κ > (0 : ℝ), ∀ u : ι → ℝ, u ⬝ᵥ (Matrix.diagonal w * C) *ᵥ u ≤ -κ * ∑ i : ι, u i ^ 2 := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · exact ⟨1, zero_lt_one, fun u ↦ by simp [dotProduct]⟩
  let W := Matrix.diagonal w
  let Q := -(W * C + Cᵀ * W)
  have hquad (u : ι → ℝ) : u ⬝ᵥ (W * C) *ᵥ u = -(1 / 2 : ℝ) * (u ⬝ᵥ Q *ᵥ u) := by
    have hsymm_wc : u ⬝ᵥ (Cᵀ * W) *ᵥ u = u ⬝ᵥ (W * C) *ᵥ u := calc
      u ⬝ᵥ (Cᵀ * W) *ᵥ u = u ⬝ᵥ (W * C)ᵀ *ᵥ u := by
          rw [Matrix.transpose_mul]; dsimp only [W]; rw [Matrix.diagonal_transpose]
      _ = ((W * C)ᵀ *ᵥ u) ⬝ᵥ u := dotProduct_comm _ _
      _ = (u ᵥ* (W * C)) ⬝ᵥ u := by rw [Matrix.mulVec_transpose]
      _ = u ⬝ᵥ (W * C) *ᵥ u := (Matrix.dotProduct_mulVec _ _ _).symm
    simp only [Q, Matrix.neg_mulVec, Matrix.add_mulVec, dotProduct_neg, dotProduct_add, hsymm_wc]
    ring
  let S : Set (EuclideanSpace ℝ ι) := Metric.sphere 0 1
  have hS_comp : IsCompact S := isCompact_sphere 0 1
  let e₀ : EuclideanSpace ℝ ι := WithLp.toLp 2 (Pi.single i₀ (1 : ℝ))
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i₀]
      · simp [e₀]
      · intro b _ hb; simp [e₀, hb]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    nlinarith [norm_nonneg e₀]
  have he₀_mem : e₀ ∈ S := by simp [S, he₀_norm]
  let q : EuclideanSpace ℝ ι → ℝ := fun v ↦ (⇑v) ⬝ᵥ Q *ᵥ (⇑v)
  have hcoe : Continuous (fun v : EuclideanSpace ℝ ι ↦ (⇑v : ι → ℝ)) :=
    (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toContinuousLinearEquiv.continuous
  have hq_cont : Continuous q := by
    refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    exact ((continuous_apply i).comp hcoe).mul
      (continuous_finsetSum Finset.univ fun j _ ↦
        continuous_const.mul ((continuous_apply j).comp hcoe))
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := hS_comp.exists_isMinOn ⟨e₀, he₀_mem⟩ hq_cont.continuousOn
  have hv₀_norm : ‖v₀‖ = 1 := by simpa [S, Metric.mem_sphere, dist_zero_right] using hv₀_mem
  have hv₀_ne : (⇑v₀ : ι → ℝ) ≠ 0 := by
    intro h0; have : v₀ = 0 := (WithLp.ofLp_eq_zero 2).mp h0
    rw [this, norm_zero] at hv₀_norm; norm_num at hv₀_norm
  have hq_pos : 0 < q v₀ := by
    have hpos := hQ.dotProduct_mulVec_pos hv₀_ne
    rwa [star_trivial] at hpos
  refine ⟨q v₀ / 2, half_pos hq_pos, fun u ↦ ?_⟩
  let uE : EuclideanSpace ℝ ι := WithLp.toLp 2 u
  by_cases hu0 : uE = 0
  · have hu : u = 0 := (WithLp.toLp_eq_zero 2).mp hu0
    subst hu; simp [dotProduct]
  · have hr_pos : 0 < ‖uE‖ := norm_pos_iff.mpr hu0
    let v : EuclideanSpace ℝ ι := (‖uE‖⁻¹) • uE
    have hv_mem : v ∈ S := by
      simp [S, v, norm_smul, inv_mul_cancel₀ hr_pos.ne']
    have hv_le : q v₀ ≤ q v := hv₀_min hv_mem
    have hqv_eq : q v = ‖uE‖⁻¹ * (‖uE‖⁻¹ * (u ⬝ᵥ Q *ᵥ u)) := by
      have hcoe_v : (⇑v : ι → ℝ) = ‖uE‖⁻¹ • u := rfl
      simp only [q, hcoe_v, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    have hsum_sq : ∑ i : ι, u i ^ 2 = ‖uE‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [uE, Real.norm_eq_abs]
    have hlower : q v₀ * ‖uE‖ ^ 2 ≤ u ⬝ᵥ Q *ᵥ u := by
      have hmul := mul_le_mul_of_nonneg_right hv_le (sq_nonneg ‖uE‖)
      rw [hqv_eq] at hmul
      have hcancel : ‖uE‖⁻¹ * (‖uE‖⁻¹ * (u ⬝ᵥ Q *ᵥ u)) * ‖uE‖ ^ 2 = u ⬝ᵥ Q *ᵥ u := by
        field_simp [hr_pos.ne']
      linarith
    rw [hquad u, hsum_sq]
    linarith

/-- **Time derivative of the Volterra–Goh Lyapunov function** along any differentiable positive
trajectory of $\dot{\mathbf{x}} = f_{\mathbf{r}, C}(\mathbf{x})$ when $C\mathbf{x}^* = -\mathbf{r}$.
-/
theorem hasDerivWithinAt_gohLyapunov_comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ι → ℝ} {C : Matrix ι ι ℝ} {w xStar : ι → ℝ}
    (hCx : C *ᵥ xStar = -r) (hxStar : ∀ i, 0 < xStar i)
    {x : ℝ → ι → ℝ} {I : Set ℝ} {t : ℝ} (hxt : ∀ i, 0 < x t i)
    (hx_deriv : HasDerivWithinAt x (lotkaVolterraField r C (x t)) I t) :
    HasDerivWithinAt (fun τ ↦ gohLyapunov w xStar (x τ))
      ((x t - xStar) ⬝ᵥ (Matrix.diagonal w * C) *ᵥ (x t - xStar)) I t := by
  have hx_i (i : ι) : HasDerivWithinAt (fun τ ↦ x τ i) (lotkaVolterraField r C (x t) i) I t :=
    (hasDerivWithinAt_pi.mp hx_deriv) i
  let g : ι → ℝ := fun i ↦
    w i * (lotkaVolterraField r C (x t) i -
      xStar i * ((x t i / xStar i)⁻¹ * (lotkaVolterraField r C (x t) i / xStar i)))
  have hterm (i : ι) : HasDerivWithinAt
      (fun τ ↦ w i * (x τ i - xStar i - xStar i * Real.log (x τ i / xStar i))) (g i) I t := by
    have hdiv : HasDerivWithinAt (fun τ ↦ x τ i / xStar i)
        (lotkaVolterraField r C (x t) i / xStar i) I t := (hx_i i).div_const (xStar i)
    have hlog : HasDerivWithinAt (fun τ ↦ Real.log (x τ i / xStar i))
        ((x t i / xStar i)⁻¹ * (lotkaVolterraField r C (x t) i / xStar i)) I t := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_log (div_pos (hxt i) (hxStar i)).ne').comp_hasDerivWithinAt t hdiv
    exact (((hx_i i).sub_const (xStar i)).sub (hlog.const_mul (xStar i))).const_mul (w i)
  refine (HasDerivWithinAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i).congr_deriv ?_
  have hr : r = -(C *ᵥ xStar) := by rw [hCx, neg_neg]
  have hsub_row (i : ι) : r i + (C *ᵥ x t) i = (C *ᵥ (x t - xStar)) i := by
    rw [hr, Matrix.mulVec_sub, Pi.neg_apply, Pi.sub_apply]; ring
  simp only [g, lotkaVolterraField_apply, dotProduct, Pi.sub_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hsub_row i, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  have hne_x : x t i ≠ 0 := (hxt i).ne'
  have hne_xs : xStar i ≠ 0 := (hxStar i).ne'
  field_simp [hne_x, hne_xs]

/-- **Invertibility of `C` under Goh's diagonal dissipation condition**: if `d > 0` and
`-(C * diag(d) + diag(d) * Cᵀ)` is positive definite, then `IsUnit C`. -/
theorem isUnit_of_goh_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (hD : (-(C * Matrix.diagonal d + Matrix.diagonal d * Cᵀ)).PosDef) :
    IsUnit C := by
  let w : ι → ℝ := fun i ↦ (d i)⁻¹
  have hQ : (-(Matrix.diagonal w * C + Cᵀ * Matrix.diagonal w)).PosDef :=
    (posDef_neg_diagonal_mul_add_transpose_iff hd (fun _ ↦ rfl)).mpr hD
  obtain ⟨κ, hκ, hdiss⟩ := exists_kappa_goh_dissipation hQ
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨u, hu_ne, hCu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hle := hdiss u
  rw [← Matrix.mulVec_mulVec, hCu, Matrix.mulVec_zero, dotProduct_zero] at hle
  have hsum_zero : ∑ i : ι, u i ^ 2 = 0 := by
    nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (u i)]
  have hu0 : u = 0 := funext fun i ↦ sq_eq_zero_iff.mp <|
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (u j)).mp hsum_zero) i
      (Finset.mem_univ i)
  exact hu_ne hu0

/-- **Forward positivity invariance of `ℝ^ι_{>0}` on `[0, T]`**: any Lotka–Volterra solution on
`[0, T]` starting with all coordinates strictly positive remains strictly positive on `[0, T]`. -/
theorem pos_of_hasDerivWithinAt_lotkaVolterra_Icc {ι : Type*} [Fintype ι] {r : ι → ℝ}
    {C : Matrix ι ι ℝ} {T : ℝ} {y : ℝ → ι → ℝ} (hy0 : ∀ i, 0 < y 0 i)
    (hy_deriv : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt y (lotkaVolterraField r C (y t)) (Set.Icc 0 T) t) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i, 0 < y t i := by
  intro t ht i
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  let u : ℝ → ℝ := fun s ↦ y s i
  let a : ℝ → ℝ := fun s ↦ r i + (C *ᵥ y s) i
  have hy_cont : ContinuousOn y (Set.Icc 0 T) :=
    fun s hs ↦ (hy_deriv s hs).continuousWithinAt
  have ha_cont : ContinuousOn a (Set.Icc 0 T) :=
    (continuous_const.add (continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul (continuous_apply j))).comp_continuousOn hy_cont
  have hu_deriv : ∀ s ∈ Set.Icc (0 : ℝ) T, HasDerivWithinAt u (a s • u s) (Set.Icc 0 T) s :=
    fun s hs ↦ by
      simpa only [u, a, lotkaVolterraField_apply, smul_eq_mul, mul_comm] using
        (hasDerivWithinAt_pi.mp (hy_deriv s hs)) i
  have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul Set.ordConnected_Icc
    ha_cont hu_deriv h0 ht
  have hu_eq : y t i = Real.exp (∫ s in (0 : ℝ)..t, a s) * y 0 i := by
    simpa only [u, smul_eq_mul] using hsol
  rw [hu_eq]
  exact mul_pos (Real.exp_pos _) (hy0 i)

/-- **Forward positivity invariance of `ℝ^ι_{>0}`**: any Lotka–Volterra solution on `[0, ∞)`
starting with all coordinates strictly positive remains strictly positive for all `t ≥ 0`. -/
theorem pos_of_hasDerivWithinAt_lotkaVolterra_Ici {ι : Type*} [Fintype ι] {r : ι → ℝ}
    {C : Matrix ι ι ℝ} {y : ℝ → ι → ℝ} (hy0 : ∀ i, 0 < y 0 i)
    (hy_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt y (lotkaVolterraField r C (y t)) (Set.Ici 0) t) :
    ∀ t ≥ (0 : ℝ), ∀ i, 0 < y t i := by
  intro t ht i
  let u : ℝ → ℝ := fun s ↦ y s i
  let a : ℝ → ℝ := fun s ↦ r i + (C *ᵥ y s) i
  have hy_cont : ContinuousOn y (Set.Ici 0) :=
    fun s hs ↦ (hy_deriv s hs).continuousWithinAt
  have ha_cont : ContinuousOn a (Set.Ici 0) :=
    (continuous_const.add (continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul (continuous_apply j))).comp_continuousOn hy_cont
  have hu_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt u (a s • u s) (Set.Ici 0) s :=
    fun s hs ↦ by
      simpa only [u, a, lotkaVolterraField_apply, smul_eq_mul, mul_comm] using
        (hasDerivWithinAt_pi.mp (hy_deriv s hs)) i
  have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul Set.ordConnected_Ici
    ha_cont hu_deriv (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht
  have hu_eq : y t i = Real.exp (∫ s in (0 : ℝ)..t, a s) * y 0 i := by
    simpa only [u, smul_eq_mul] using hsol
  rw [hu_eq]
  exact mul_pos (Real.exp_pos _) (hy0 i)

/-- **Positive invariance of the open positive orthant `{x | ∀ i, 0 < x i}`** for any
generalized Lotka–Volterra vector field (`ODE.IsPositivelyInvariant`). -/
theorem isPositivelyInvariant_posOrthant_lotkaVolterraField {ι : Type*} [Fintype ι]
    (r : ι → ℝ) (C : Matrix ι ι ℝ) :
    ODE.IsPositivelyInvariant (lotkaVolterraField r C) {x : ι → ℝ | ∀ i, 0 < x i} :=
  ODE.isPositivelyInvariant_iff.mpr fun _ hx hx0 t ht ↦
    pos_of_hasDerivWithinAt_lotkaVolterra_Ici hx0 hx.2.2 t ht

/-- **Hurwitz stability, Lyapunov stability, local asymptotic stability, and local exponential
attractivity** of a positive Lotka–Volterra equilibrium satisfying Goh's diagonal dissipation
condition. -/
theorem goh_hurwitzStable_and_lyapunovStable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ι → ℝ} {C : Matrix ι ι ℝ} {xStar d : ι → ℝ}
    (hxStar : ∀ i, 0 < xStar i) (hCx : C *ᵥ xStar = -r) (hd : ∀ i, 0 < d i)
    (hD : (-(C * Matrix.diagonal d + Matrix.diagonal d * Cᵀ)).PosDef) :
    IsLotkaVolterraEquilibrium r C xStar ∧
      (lotkaVolterraJacobian r C xStar).IsHurwitzStable ∧
      ODE.IsLyapunovStable (lotkaVolterraField r C) xStar ∧
      ODE.IsLocallyAsymptoticallyStable (lotkaVolterraField r C) xStar ∧
      ∀ ρ > (0 : ℝ), ∃ δ ∈ Set.Ioo (0 : ℝ) ρ, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
        ∀ y : ℝ → ι → ℝ, ContinuousOn y (Set.Ici 0) →
          (∀ t ∈ Set.Ici (0 : ℝ),
            HasDerivWithinAt y (lotkaVolterraField r C (y t)) (Set.Ici 0) t) →
          ‖y 0 - xStar‖ < δ →
          ∀ t ≥ (0 : ℝ), ‖y t - xStar‖ < ρ ∧
            ‖y t - xStar‖ ≤ K * Real.exp (-α * t) * ‖y 0 - xStar‖ := by
  let w : ι → ℝ := fun i ↦ (d i)⁻¹
  have hw_pos : ∀ i, 0 < w i := fun i ↦ inv_pos.mpr (hd i)
  have hQ : (-(Matrix.diagonal w * C + Cᵀ * Matrix.diagonal w)).PosDef :=
    (posDef_neg_diagonal_mul_add_transpose_iff hd (fun _ ↦ rfl)).mpr hD
  have hrcx : r + C *ᵥ xStar = 0 := by rw [hCx, add_neg_cancel]
  have hx0 : lotkaVolterraField r C xStar = 0 :=
    (lotkaVolterraField_eq_zero_iff r C xStar).mpr fun i ↦ Or.inr (congrFun hrcx i)
  have hJ_eq : lotkaVolterraJacobian r C xStar = Matrix.diagonal xStar * C := by
    rw [lotkaVolterraJacobian_def, hrcx]; simp
  have hJ : (lotkaVolterraJacobian r C xStar).IsHurwitzStable := by
    rw [hJ_eq]; exact isHurwitzStable_diagonal_mul_of_posDef hxStar hw_pos hQ
  refine ⟨isLotkaVolterraEquilibrium_iff.mpr hx0, hJ,
    isLyapunovStable_lotkaVolterraField_of_isHurwitzStable hx0 hJ,
    isLocallyAsymptoticallyStable_lotkaVolterraField_of_isHurwitzStable hx0 hJ,
    fun _ hρ ↦ exists_ball_localExpDecay_lotkaVolterra_of_isHurwitzStable hρ hx0 hJ⟩

/-- **Global convergence along any forward solution starting in `ℝ^ι_{>0}`** under Goh's
diagonal dissipation condition (using Barbalat's lemma and compact sublevel trapping). -/
theorem tendsto_of_goh_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ι → ℝ} {C : Matrix ι ι ℝ} {xStar d : ι → ℝ}
    (hxStar : ∀ i, 0 < xStar i) (hCx : C *ᵥ xStar = -r) (hd : ∀ i, 0 < d i)
    (hD : (-(C * Matrix.diagonal d + Matrix.diagonal d * Cᵀ)).PosDef)
    {x : ℝ → ι → ℝ} (hx0 : ∀ i, 0 < x 0 i)
    (hx_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt x (lotkaVolterraField r C (x t)) (Set.Ici 0) t) :
    Tendsto x atTop (𝓝 xStar) := by
  let w : ι → ℝ := fun i ↦ (d i)⁻¹
  have hw_pos : ∀ i, 0 < w i := fun i ↦ inv_pos.mpr (hd i)
  have hQ : (-(Matrix.diagonal w * C + Cᵀ * Matrix.diagonal w)).PosDef :=
    (posDef_neg_diagonal_mul_add_transpose_iff hd (fun _ ↦ rfl)).mpr hD
  obtain ⟨κ, hκ, hdiss⟩ := exists_kappa_goh_dissipation hQ
  have hx_pos : ∀ t ≥ (0 : ℝ), ∀ i, 0 < x t i :=
    pos_of_hasDerivWithinAt_lotkaVolterra_Ici hx0 hx_deriv
  let G : ℝ → ℝ := fun t ↦ gohLyapunov w xStar (x t)
  let q : (ι → ℝ) → ℝ := fun z ↦ (z - xStar) ⬝ᵥ (Matrix.diagonal w * C) *ᵥ (z - xStar)
  let G' : ℝ → ℝ := fun t ↦ q (x t)
  have hG_deriv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt G (G' t) (Set.Ici 0) t := fun t ht ↦
    hasDerivWithinAt_gohLyapunov_comp hCx hxStar (hx_pos t ht) (hx_deriv t ht)
  have hG_cont : ContinuousOn G (Set.Ici 0) := fun t ht ↦ (hG_deriv t ht).continuousWithinAt
  have hG'_nonpos : ∀ t ≥ (0 : ℝ), G' t ≤ 0 := fun t _ ↦ by
    have hle := hdiss (x t - xStar)
    have hsum_nonneg : 0 ≤ ∑ i : ι, (x t i - xStar i) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hneg : -κ * ∑ i : ι, (x t i - xStar i) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ.le) hsum_nonneg
    exact hle.trans hneg
  have hanti : AntitoneOn G (Set.Ici 0) := fun s hs t _ hst ↦ by
    simpa using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0)
      (hG_cont.mono fun _ hr ↦ hs.trans hr)
      (fun r hr ↦ (hG_deriv r (hs.trans hr)).mono (Set.Ici_subset_Ici.mpr (hs.trans hr)))
      (fun r hr ↦ by simpa using hG'_nonpos r (hs.trans hr)) hst
  have hG_bdd : BddBelow (G '' Set.Ici 0) :=
    ⟨0, fun _ ⟨t, ht, hyt⟩ ↦ hyt ▸ gohLyapunov_nonneg hw_pos hxStar (hx_pos t ht)⟩
  let L : ℝ := sInf (G '' Set.Ici 0)
  have hG_lim : Tendsto G atTop (𝓝 L) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    have hne : (G '' Set.Ici (0 : ℝ)).Nonempty := Set.Nonempty.image G ⟨0, le_rfl⟩
    obtain ⟨_, ⟨T, hT0, rfl⟩, hTL⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right L hε)
    refine ⟨max T 0, fun s hs ↦ ?_⟩
    have hs0 : 0 ≤ s := (le_max_right T 0).trans hs
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hG_bdd ⟨s, hs0, rfl⟩))]
    linarith [hanti hT0 hs0 ((le_max_left T 0).trans hs)]
  let K : Set (ι → ℝ) := gohSublevelSet w xStar (G 0)
  have hK_comp : IsCompact K := isCompact_gohSublevelSet hw_pos hxStar (G 0)
  have hxK : ∀ t ≥ (0 : ℝ), x t ∈ K := fun t ht ↦ ⟨hx_pos t ht, hanti le_rfl ht ht⟩
  obtain ⟨M, hMK⟩ := (hK_comp.image (continuous_lotkaVolterraField r C)).isBounded.exists_norm_le
  have hM_lip : ∀ s ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖x t - x s‖ ≤ M * ‖t - s‖ := fun s hs t ht ↦
    (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr ↦ hx_deriv r hr) (fun r hr ↦ hMK _ ⟨x r, hxK r hr, rfl⟩) hs ht
  have hx_uc : UniformContinuousOn x (Set.Ici 0) := by
    rw [Metric.uniformContinuousOn_iff]; intro ε hε
    refine ⟨ε / (max M 1 + 1), div_pos hε (by positivity), fun s hs t ht hst ↦ ?_⟩
    rw [dist_eq_norm] at hst ⊢
    calc ‖x s - x t‖ ≤ M * ‖s - t‖ := hM_lip t ht s hs
      _ ≤ (max M 1 + 1) * ‖s - t‖ :=
          mul_le_mul_of_nonneg_right ((le_max_left M 1).trans (le_add_of_nonneg_right zero_le_one))
            (norm_nonneg _)
      _ < (max M 1 + 1) * (ε / (max M 1 + 1)) := mul_lt_mul_of_pos_left hst (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hq_cont : Continuous q := by
    refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    exact ((continuous_apply i).sub continuous_const).mul
      (continuous_finsetSum Finset.univ fun j _ ↦
        continuous_const.mul ((continuous_apply j).sub continuous_const))
  have hG'_uc : UniformContinuousOn G' (Set.Ici 0) :=
    (hK_comp.uniformContinuousOn_of_continuous hq_cont.continuousOn).comp hx_uc
      fun t ht ↦ hxK t ht
  have hG'_lim : Tendsto G' atTop (𝓝 0) :=
    ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivWithinAt hG_cont hG_lim
      (fun t ht ↦ (hG_deriv t ht).mono (Set.Ici_subset_Ici.mpr ht)) hG'_uc
  have hsum_lim : Tendsto (fun t ↦ ∑ i : ι, (x t i - xStar i) ^ 2) atTop (𝓝 0) := by
    have hupper : Tendsto (fun t ↦ -G' t / κ) atTop (𝓝 0) := by
      simpa using (hG'_lim.neg.div_const κ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Eventually.of_forall fun t ↦ ?_)
    have hq_le : G' t ≤ -κ * ∑ i : ι, (x t i - xStar i) ^ 2 := hdiss (x t - xStar)
    rw [le_div_iff₀ hκ]; linarith [hq_le]
  rw [tendsto_pi_nhds]; intro i
  have hsq_i : Tendsto (fun t ↦ (x t i - xStar i) ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun t ↦
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (x t j - xStar j)) (Finset.mem_univ i))
  have hdist_i : Tendsto (fun t ↦ dist (x t i) (xStar i)) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun t ↦ Real.sqrt ((x t i - xStar i) ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hsq_i
    simpa [Real.dist_eq, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hsqrt
  exact tendsto_iff_dist_tendsto_zero.mpr hdist_i

/-- **Positive-orthant global asymptotic stability under Goh's diagonal dissipation condition**
(`ODE.IsGloballyAsymptoticallyStableIn`), together with invertibility of `C`, the inverse formula
`xStar = -(C⁻¹ *ᵥ r)`, and uniqueness of the interior equilibrium. -/
theorem isGloballyAsymptoticallyStableIn_of_goh_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ι → ℝ} {C : Matrix ι ι ℝ} {xStar d : ι → ℝ}
    (hxStar : ∀ i, 0 < xStar i) (hCx : C *ᵥ xStar = -r) (hd : ∀ i, 0 < d i)
    (hD : (-(C * Matrix.diagonal d + Matrix.diagonal d * Cᵀ)).PosDef) :
    IsUnit C ∧ xStar = -(C⁻¹ *ᵥ r) ∧
      (∀ y : ι → ℝ, (∀ i, 0 < y i) → IsLotkaVolterraEquilibrium r C y → y = xStar) ∧
      ODE.IsGloballyAsymptoticallyStableIn (lotkaVolterraField r C)
        {z : ι → ℝ | ∀ i, 0 < z i} xStar := by
  have hCu : IsUnit C := isUnit_of_goh_posDef hd hD
  have hinv : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul C ((Matrix.isUnit_iff_isUnit_det C).mp hCu)
  have hx_eq : xStar = -(C⁻¹ *ᵥ r) := calc
    xStar = (C⁻¹ * C) *ᵥ xStar := by rw [hinv, Matrix.one_mulVec]
    _ = C⁻¹ *ᵥ (C *ᵥ xStar) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = -(C⁻¹ *ᵥ r) := by rw [hCx, Matrix.mulVec_neg]
  have huniq : ∀ y : ι → ℝ, (∀ i, 0 < y i) → IsLotkaVolterraEquilibrium r C y → y = xStar :=
    fun y hy_pos hy_eq ↦ by
      have hy_rc : r + C *ᵥ y = 0 := funext fun i ↦
        ((lotkaVolterraField_eq_zero_iff r C y).mp
          (isLotkaVolterraEquilibrium_iff.mp hy_eq) i).resolve_left (hy_pos i).ne'
      have hCy : C *ᵥ y = -r := eq_neg_of_add_eq_zero_right hy_rc
      calc y = (C⁻¹ * C) *ᵥ y := by rw [hinv, Matrix.one_mulVec]
        _ = C⁻¹ *ᵥ (C *ᵥ y) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = -(C⁻¹ *ᵥ r) := by rw [hCy, Matrix.mulVec_neg]
        _ = xStar := hx_eq.symm
  obtain ⟨_, _, hstab, _, _⟩ := goh_hurwitzStable_and_lyapunovStable hxStar hCx hd hD
  exact ⟨hCu, hx_eq, huniq, ODE.isGloballyAsymptoticallyStableIn_iff.mpr
    ⟨hxStar, hstab, fun _ hx hx0 ↦ tendsto_of_goh_posDef hxStar hCx hd hD hx0 hx.2.2⟩⟩

/-- **Goh's Global Attractivity Theorem**: under `C *ᵥ xStar = -r` (`xStar > 0`) and
`-(C * diag(d) + diag(d) * Cᵀ) > 0` (`d > 0`), with `w i = (d i)⁻¹`:
1. `gohLyapunov w xStar` dissipates quadratically along every positive trajectory;
2. every `x₀ > 0` generates a unique global forward solution on `[0, ∞)` trapped in the compact
   sublevel set `gohSublevelSet w xStar (gohLyapunov w xStar x₀)`;
3. `xStar` is the unique interior equilibrium (`xStar = -(C⁻¹ *ᵥ r)`), Hurwitz stable, Lyapunov
   stable, locally exponentially attracting, and globally asymptotically stable in `ℝ^ι_{>0}`. -/
theorem goh_globalAttractivity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (C : Matrix ι ι ℝ) (xStar d : ι → ℝ)
    (hxStar : ∀ i, 0 < xStar i) (hCx : C *ᵥ xStar = -r) (hd : ∀ i, 0 < d i)
    (hD : (-(C * Matrix.diagonal d + Matrix.diagonal d * Cᵀ)).PosDef) :
    let w : ι → ℝ := fun i ↦ (d i)⁻¹
    (∃ κ > (0 : ℝ), ∀ (I : Set ℝ) (x : ℝ → ι → ℝ),
      (∀ t ∈ I, ∀ i, 0 < x t i) →
      (∀ t ∈ I, HasDerivWithinAt x (lotkaVolterraField r C (x t)) I t) →
      ∀ t ∈ I,
        HasDerivWithinAt (fun τ ↦ gohLyapunov w xStar (x τ))
          ((x t - xStar) ⬝ᵥ (Matrix.diagonal w * C) *ᵥ (x t - xStar)) I t ∧
        (x t - xStar) ⬝ᵥ (Matrix.diagonal w * C) *ᵥ (x t - xStar) ≤
          -κ * ∑ i : ι, (x t i - xStar i) ^ 2) ∧
    (∀ x₀ : ι → ℝ, (∀ i, 0 < x₀ i) →
      ∃ x : ℝ → ι → ℝ,
        ODE.IsGlobalForwardODESol (lotkaVolterraField r C) {z | ∀ i, 0 < z i} x₀ x ∧
        (∀ t ∈ Set.Ici 0, x t ∈ gohSublevelSet w xStar (gohLyapunov w xStar x₀)) ∧
        ∀ y : ℝ → ι → ℝ,
          ODE.IsGlobalForwardODESol (lotkaVolterraField r C) Set.univ x₀ y →
          Set.EqOn y x (Set.Ici 0)) ∧
    (IsLotkaVolterraEquilibrium r C xStar ∧
      (lotkaVolterraJacobian r C xStar).IsHurwitzStable ∧
      ODE.IsLyapunovStable (lotkaVolterraField r C) xStar ∧
      ODE.IsLocallyAsymptoticallyStable (lotkaVolterraField r C) xStar ∧
      ODE.IsGloballyAsymptoticallyStableIn (lotkaVolterraField r C)
        {z | ∀ i, 0 < z i} xStar ∧
      (∀ ρ > (0 : ℝ), ∃ δ ∈ Set.Ioo (0 : ℝ) ρ, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
        ∀ y : ℝ → ι → ℝ, ContinuousOn y (Set.Ici 0) →
          (∀ t ∈ Set.Ici (0 : ℝ),
            HasDerivWithinAt y (lotkaVolterraField r C (y t)) (Set.Ici 0) t) →
          ‖y 0 - xStar‖ < δ →
          ∀ t ≥ (0 : ℝ), ‖y t - xStar‖ < ρ ∧
            ‖y t - xStar‖ ≤ K * Real.exp (-α * t) * ‖y 0 - xStar‖) ∧
      ∀ x : ℝ → ι → ℝ, (∀ i, 0 < x 0 i) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x (lotkaVolterraField r C (x t)) (Set.Ici 0) t) →
        Tendsto x atTop (𝓝 xStar)) := by
  intro w
  have hw_pos : ∀ i, 0 < w i := fun i ↦ inv_pos.mpr (hd i)
  have hQ : (-(Matrix.diagonal w * C + Cᵀ * Matrix.diagonal w)).PosDef :=
    (posDef_neg_diagonal_mul_add_transpose_iff hd (fun _ ↦ rfl)).mpr hD
  obtain ⟨κ, hκ, hdiss⟩ := exists_kappa_goh_dissipation hQ
  have hpart1 :
      ∃ κ > (0 : ℝ), ∀ (I : Set ℝ) (x : ℝ → ι → ℝ),
        (∀ t ∈ I, ∀ i, 0 < x t i) →
        (∀ t ∈ I, HasDerivWithinAt x (lotkaVolterraField r C (x t)) I t) →
        ∀ t ∈ I,
          HasDerivWithinAt (fun τ ↦ gohLyapunov w xStar (x τ))
            ((x t - xStar) ⬝ᵥ (Matrix.diagonal w * C) *ᵥ (x t - xStar)) I t ∧
          (x t - xStar) ⬝ᵥ (Matrix.diagonal w * C) *ᵥ (x t - xStar) ≤
            -κ * ∑ i : ι, (x t i - xStar i) ^ 2 :=
    ⟨κ, hκ, fun _ x hx_pos hx_deriv t ht ↦
      ⟨hasDerivWithinAt_gohLyapunov_comp hCx hxStar (hx_pos t ht) (hx_deriv t ht),
        hdiss (x t - xStar)⟩⟩
  have hΩ_open : IsOpen {z : ι → ℝ | ∀ i, 0 < z i} := by
    have heq : {z : ι → ℝ | ∀ i, 0 < z i} = ⋂ i : ι, (fun z : ι → ℝ ↦ z i) ⁻¹' Set.Ioi 0 := by
      ext z; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (continuous_apply i)
  have hlip_univ : LocallyLipschitzOn Set.univ (lotkaVolterraField r C) :=
    (contDiff_lotkaVolterraField r C (n := 1)).locallyLipschitz.locallyLipschitzOn
  have hlip_Ω : LocallyLipschitzOn {z : ι → ℝ | ∀ i, 0 < z i} (lotkaVolterraField r C) :=
    hlip_univ.mono (Set.subset_univ _)
  have hpart2 :
      ∀ x₀ : ι → ℝ, (∀ i, 0 < x₀ i) →
        ∃ x : ℝ → ι → ℝ,
          ODE.IsGlobalForwardODESol (lotkaVolterraField r C) {z | ∀ i, 0 < z i} x₀ x ∧
          (∀ t ∈ Set.Ici 0, x t ∈ gohSublevelSet w xStar (gohLyapunov w xStar x₀)) ∧
          ∀ y : ℝ → ι → ℝ,
            ODE.IsGlobalForwardODESol (lotkaVolterraField r C) Set.univ x₀ y →
            Set.EqOn y x (Set.Ici 0) := by
    intro x₀ hx₀
    let K := gohSublevelSet w xStar (gohLyapunov w xStar x₀)
    have hK_comp : IsCompact K := isCompact_gohSublevelSet hw_pos hxStar _
    have hVd : ∀ T ≥ (0 : ℝ), ∀ x : ℝ → ι → ℝ,
        ODE.IsLocalForwardODESol (lotkaVolterraField r C) {z | ∀ i, 0 < z i} x₀ T x →
        ∀ t ∈ Set.Ico 0 T,
          ∃ dval : ℝ, HasDerivWithinAt (gohLyapunov w xStar ∘ x) dval (Set.Ici t) t ∧ dval ≤ 0 := by
      intro _ _ x hx t ht
      refine ⟨(x t - xStar) ⬝ᵥ (Matrix.diagonal w * C) *ᵥ (x t - xStar),
        hasDerivWithinAt_gohLyapunov_comp hCx hxStar
          (hx.mem_domain (Set.Ico_subset_Icc_self ht)) (hx.hasDerivWithinAt_Ici ht), ?_⟩
      exact (hdiss (x t - xStar)).trans
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ.le)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    obtain ⟨x, hx, hxK, _, _⟩ := ODE.exists_globalForwardODESol_of_lyapunov_deriv_nonpos hΩ_open
      hlip_Ω hK_comp (fun _ hz ↦ hz.1) hx₀ (continuousOn_gohLyapunov w hxStar) (fun _ hz ↦ hz) hVd
    exact ⟨x, hx, hxK, fun y hy ↦
      ODE.eqOn_Ici_of_locallyLipschitzOn hlip_univ hy (hx.mono_domain (Set.subset_univ _))⟩
  obtain ⟨heq, hJ, hstab, hloc, hexp⟩ := goh_hurwitzStable_and_lyapunovStable hxStar hCx hd hD
  obtain ⟨_, _, _, hgas⟩ := isGloballyAsymptoticallyStableIn_of_goh_posDef hxStar hCx hd hD
  refine ⟨hpart1, hpart2, heq, hJ, hstab, hloc, hgas, hexp, fun x hx0 hx_deriv ↦
    tendsto_of_goh_posDef hxStar hCx hd hD hx0 hx_deriv⟩

/-- **Negative-definite specialization of Goh's theorem**: when `(-C).PosDef` (which entails
`C.IsSymm`), every forward solution starting in `ℝ^ι_{>0}` converges to the positive equilibrium
`xStar`. -/
theorem tendsto_of_neg_posDef {ι : Type*} [Fintype ι] {r : ι → ℝ} {C : Matrix ι ι ℝ}
    {xStar : ι → ℝ} (hC : (-C).PosDef)
    (hxStar : ∀ i, 0 < xStar i) (hCx : C *ᵥ xStar = -r)
    {x : ℝ → ι → ℝ} (hx0 : ∀ i, 0 < x 0 i)
    (hx_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt x (lotkaVolterraField r C (x t)) (Set.Ici 0) t) :
    Tendsto x atTop (𝓝 xStar) := by
  classical
  have hCs : C.IsSymm := by
    have h := Matrix.isHermitian_iff_isSymm.mp hC.isHermitian
    rw [Matrix.IsSymm, Matrix.transpose_neg, neg_inj] at h
    exact h
  let d : ι → ℝ := fun _ ↦ 1
  have hdiag : Matrix.diagonal d = (1 : Matrix ι ι ℝ) := by
    ext i j; by_cases hij : i = j <;> simp [d, Matrix.one_apply, hij]
  have hD : (-(C * Matrix.diagonal d + Matrix.diagonal d * Cᵀ)).PosDef := by
    have htwo : -(C * 1 + 1 * Cᵀ) = (2 : ℝ) • (-C) := by
      rw [Matrix.mul_one, Matrix.one_mul, hCs.eq, smul_neg, two_smul, neg_add]
    rw [hdiag, htwo]
    exact hC.smul zero_lt_two
  exact tendsto_of_goh_posDef hxStar hCx (fun _ ↦ zero_lt_one) hD hx0 hx_deriv

end GohAttractivity

/-! ### 3. Concrete Ecological, Blowup, and Sharpness Witnesses -/

section Witnesses

private lemma neg_twoByTwo_symm_posDef {α : ℝ} (hα : |α| < 1) :
    (-(Matrix.of ![![(-1 : ℝ), α], ![α, -1]])).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun u hu ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · have hq : star u ⬝ᵥ (-(Matrix.of ![![(-1 : ℝ), α], ![α, -1]])) *ᵥ u =
        (u 0 - α * u 1) ^ 2 + (1 - α ^ 2) * u 1 ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    have hα2 : 0 < 1 - α ^ 2 := by nlinarith [abs_lt.mp hα]
    by_contra hle; rw [hq] at hle
    have h1 : u 1 = 0 := sq_eq_zero_iff.mp
      (by nlinarith [sq_nonneg (u 0 - α * u 1), sq_nonneg (u 1)])
    have h0 : u 0 = 0 := by
      have : (u 0 - α * u 1) ^ 2 = 0 := by
        nlinarith [sq_nonneg (u 0 - α * u 1), sq_nonneg (u 1)]
      have hsub := sq_eq_zero_iff.mp this
      rw [h1, mul_zero, sub_zero] at hsub; exact hsub
    exact hu (by ext i; fin_cases i <;> simp [h0, h1])

private lemma neg_twoByTwo_weak_witness_for {α : ℝ} (hα : |α| < 1) :
    let r : Fin 2 → ℝ := ![1, 1]
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, α], ![α, -1]]
    let xStar : Fin 2 → ℝ := fun _ ↦ (1 - α)⁻¹
    C.IsSymm ∧ (-C).PosDef ∧ IsLotkaVolterraEquilibrium r C xStar ∧
      (∀ i, 0 < xStar i) ∧ (lotkaVolterraJacobian r C xStar).IsHurwitzStable ∧
      ODE.IsLyapunovStable (lotkaVolterraField r C) xStar ∧
      (∀ x₀ : Fin 2 → ℝ, (∀ i, 0 < x₀ i) →
        ∃ x : ℝ → Fin 2 → ℝ,
          ODE.IsGlobalForwardODESol (lotkaVolterraField r C) {z | ∀ i, 0 < z i} x₀ x ∧
          (∀ y : ℝ → Fin 2 → ℝ,
            ODE.IsGlobalForwardODESol (lotkaVolterraField r C) Set.univ x₀ y →
            Set.EqOn y x (Set.Ici 0)) ∧
          Tendsto x atTop (𝓝 xStar)) ∧
      ∀ x : ℝ → Fin 2 → ℝ, (∀ i, 0 < x 0 i) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x (lotkaVolterraField r C (x t)) (Set.Ici 0) t) →
        Tendsto x atTop (𝓝 xStar) := by
  intro r C xStar
  have h1α : 0 < 1 - α := by linarith [(abs_lt.mp hα).2]
  have hxStar_pos : ∀ i, 0 < xStar i := fun _ ↦ inv_pos.mpr h1α
  have hCs : C.IsSymm := by
    rw [Matrix.IsSymm]; ext i j; fin_cases i <;> fin_cases j <;> simp [C]
  have hCpd : (-C).PosDef := neg_twoByTwo_symm_posDef hα
  have hCx : C *ᵥ xStar = -r := by
    ext i; fin_cases i <;>
      simp [C, r, xStar, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      field_simp [h1α.ne'] <;> ring
  let d : Fin 2 → ℝ := fun _ ↦ 1
  have hdiag : Matrix.diagonal d = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [d]
  have hD : (-(C * Matrix.diagonal d + Matrix.diagonal d * Cᵀ)).PosDef := by
    have htwo : -(C * 1 + 1 * Cᵀ) = (2 : ℝ) • (-C) := by
      rw [Matrix.mul_one, Matrix.one_mul, hCs.eq, smul_neg, two_smul, neg_add]
    rw [hdiag, htwo]; exact hCpd.smul zero_lt_two
  obtain ⟨_, hpart2, heq, hJ, hstab, _, _, _, hconv⟩ :=
    goh_globalAttractivity r C xStar d hxStar_pos hCx (fun _ ↦ zero_lt_one) hD
  refine ⟨hCs, hCpd, heq, hxStar_pos, hJ, hstab, fun x₀ hx₀ ↦ ?_, hconv⟩
  obtain ⟨x, hx, _, huniq⟩ := hpart2 x₀ hx₀
  exact ⟨x, hx, huniq, hconv x (hx.apply_zero ▸ hx₀) hx.2.2⟩

/-- **Two-species weak competition (`α = -1/2`) and weak mutualism (`α = 1/2`) witness**:
the symmetric system `r = ![1, 1]`, `C = Matrix.of ![![-1, α], ![α, -1]]` satisfies `-C > 0`
and admits a unique globally attracting interior equilibrium on `ℝ²_{>0}`. -/
private theorem lotkaVolterra_twoSpecies_weak_global_witness :
    (let r : Fin 2 → ℝ := ![1, 1]
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, -1 / 2], ![-1 / 2, -1]]
    let xStar : Fin 2 → ℝ := ![2 / 3, 2 / 3]
    C.IsSymm ∧ (-C).PosDef ∧ IsLotkaVolterraEquilibrium r C xStar ∧
      (lotkaVolterraJacobian r C xStar).IsHurwitzStable ∧
      ODE.IsLyapunovStable (lotkaVolterraField r C) xStar ∧
      (∀ x₀ : Fin 2 → ℝ, (∀ i, 0 < x₀ i) →
        ∃ x : ℝ → Fin 2 → ℝ,
          ODE.IsGlobalForwardODESol (lotkaVolterraField r C) {z | ∀ i, 0 < z i} x₀ x ∧
          (∀ y : ℝ → Fin 2 → ℝ,
            ODE.IsGlobalForwardODESol (lotkaVolterraField r C) Set.univ x₀ y →
            Set.EqOn y x (Set.Ici 0)) ∧
          Tendsto x atTop (𝓝 xStar)) ∧
      ∀ x : ℝ → Fin 2 → ℝ, (∀ i, 0 < x 0 i) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x (lotkaVolterraField r C (x t)) (Set.Ici 0) t) →
        Tendsto x atTop (𝓝 xStar)) ∧
    (let r : Fin 2 → ℝ := ![1, 1]
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 1 / 2], ![1 / 2, -1]]
    let xStar : Fin 2 → ℝ := ![2, 2]
    C.IsSymm ∧ (-C).PosDef ∧ IsLotkaVolterraEquilibrium r C xStar ∧
      (lotkaVolterraJacobian r C xStar).IsHurwitzStable ∧
      ODE.IsLyapunovStable (lotkaVolterraField r C) xStar ∧
      (∀ x₀ : Fin 2 → ℝ, (∀ i, 0 < x₀ i) →
        ∃ x : ℝ → Fin 2 → ℝ,
          ODE.IsGlobalForwardODESol (lotkaVolterraField r C) {z | ∀ i, 0 < z i} x₀ x ∧
          (∀ y : ℝ → Fin 2 → ℝ,
            ODE.IsGlobalForwardODESol (lotkaVolterraField r C) Set.univ x₀ y →
            Set.EqOn y x (Set.Ici 0)) ∧
          Tendsto x atTop (𝓝 xStar)) ∧
      ∀ x : ℝ → Fin 2 → ℝ, (∀ i, 0 < x 0 i) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x (lotkaVolterraField r C (x t)) (Set.Ici 0) t) →
        Tendsto x atTop (𝓝 xStar)) := by
  have hx1 : (fun _ : Fin 2 ↦ (1 - (-1 / 2 : ℝ))⁻¹) = ![(2 / 3 : ℝ), 2 / 3] := by
    ext i; fin_cases i <;> norm_num
  have hx2 : (fun _ : Fin 2 ↦ (1 - (1 / 2 : ℝ))⁻¹) = ![(2 : ℝ), 2] := by
    ext i; fin_cases i <;> norm_num
  obtain ⟨h1, h2, h3, _, h5, h6, h7, h8⟩ :=
    neg_twoByTwo_weak_witness_for (by norm_num : |(-1 / 2 : ℝ)| < 1)
  obtain ⟨k1, k2, k3, _, k5, k6, k7, k8⟩ :=
    neg_twoByTwo_weak_witness_for (by norm_num : |(1 / 2 : ℝ)| < 1)
  rw [hx1] at h3 h5 h6 h7 h8
  rw [hx2] at k3 k5 k6 k7 k8
  exact ⟨⟨h1, h2, h3, h5, h6, h7, h8⟩, ⟨k1, k2, k3, k5, k6, k7, k8⟩⟩

private lemma posDef_neg_oneByOne_submatrix {C : Matrix (Fin 2) (Fin 2) ℝ}
    (J : Finset (Fin 2)) (i₀ : Fin 2) (hi₀ : i₀ ∉ J)
    (hcard : ∀ i : {k : Fin 2 // k ∉ J}, i.1 = i₀) (hCi₀ : C i₀ i₀ = -1) :
    (-(C.submatrix (Subtype.val : {k : Fin 2 // k ∉ J} → Fin 2) Subtype.val)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun u hu ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
    ext a b; simp [hcard a, hcard b]
  · have hq : star u ⬝ᵥ
        (-(C.submatrix (Subtype.val : {k : Fin 2 // k ∉ J} → Fin 2) Subtype.val)) *ᵥ u =
        (u ⟨i₀, hi₀⟩) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.neg_apply, Matrix.submatrix_apply, star_trivial]
      rw [Finset.sum_eq_single ⟨i₀, hi₀⟩]
      · rw [Finset.sum_eq_single ⟨i₀, hi₀⟩]
        · simp [hCi₀]; ring
        · intro b _ hb; exact (hb (Subtype.ext (hcard b))).elim
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      · intro a _ ha; exact (ha (Subtype.ext (hcard a))).elim
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    rw [hq]
    refine sq_pos_of_ne_zero fun h0 ↦ hu ?_
    ext a
    rw [show a = ⟨i₀, hi₀⟩ from Subtype.ext (hcard a)]
    exact h0

/-- **Two-species strong competition witness (`α = -2`)**: for `r = ![1, 1]` and
`C = Matrix.of ![![-1, -2], ![-2, -1]]`, the interior equilibrium `![1/3, 1/3]` is Hurwitz and
Lyapunov unstable, whereas both boundary equilibria `![1, 0]` and `![0, 1]` are Hurwitz stable,
Lyapunov stable, and locally exponentially attracting. -/
private theorem lotkaVolterra_twoSpecies_strong_comp_witness :
    let r : Fin 2 → ℝ := ![1, 1]
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, -2], ![-2, -1]]
    let xInt : Fin 2 → ℝ := ![1 / 3, 1 / 3]
    let x1 : Fin 2 → ℝ := ![1, 0]
    let x2 : Fin 2 → ℝ := ![0, 1]
    IsLotkaVolterraEquilibrium r C xInt ∧
      ¬ (lotkaVolterraJacobian r C xInt).IsHurwitzStable ∧
      ¬ ODE.IsLyapunovStable (lotkaVolterraField r C) xInt ∧
      IsLotkaVolterraEquilibrium r C x1 ∧
      (lotkaVolterraJacobian r C x1).IsHurwitzStable ∧
      ODE.IsLyapunovStable (lotkaVolterraField r C) x1 ∧
      (∀ ρ > (0 : ℝ), ∃ δ ∈ Set.Ioo (0 : ℝ) ρ, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
        ∀ y : ℝ → Fin 2 → ℝ, ContinuousOn y (Set.Ici 0) →
          (∀ t ∈ Set.Ici (0 : ℝ),
            HasDerivWithinAt y (lotkaVolterraField r C (y t)) (Set.Ici 0) t) →
          ‖y 0 - x1‖ < δ →
          ∀ t ≥ (0 : ℝ), ‖y t - x1‖ < ρ ∧
            ‖y t - x1‖ ≤ K * Real.exp (-α * t) * ‖y 0 - x1‖) ∧
      IsLotkaVolterraEquilibrium r C x2 ∧
      (lotkaVolterraJacobian r C x2).IsHurwitzStable ∧
      ODE.IsLyapunovStable (lotkaVolterraField r C) x2 ∧
      ∀ ρ > (0 : ℝ), ∃ δ ∈ Set.Ioo (0 : ℝ) ρ, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
        ∀ y : ℝ → Fin 2 → ℝ, ContinuousOn y (Set.Ici 0) →
          (∀ t ∈ Set.Ici (0 : ℝ),
            HasDerivWithinAt y (lotkaVolterraField r C (y t)) (Set.Ici 0) t) →
          ‖y 0 - x2‖ < δ →
          ∀ t ≥ (0 : ℝ), ‖y t - x2‖ < ρ ∧
            ‖y t - x2‖ ≤ K * Real.exp (-α * t) * ‖y 0 - x2‖ := by
  intro r C xInt x1 x2
  have hCs : C.IsSymm := by
    rw [Matrix.IsSymm]; ext i j; fin_cases i <;> fin_cases j <;> simp [C]
  have hxInt_eq : IsLotkaVolterraEquilibrium r C xInt :=
    isLotkaVolterraEquilibrium_iff.mpr <|
      (lotkaVolterraField_eq_zero_iff r C xInt).mpr fun i ↦ Or.inr (by
        fin_cases i <;> norm_num [r, C, xInt, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  have hxInt_pos : ∀ i, 0 < xInt i := fun i ↦ by fin_cases i <;> norm_num [xInt]
  have hu : ∃ u : Fin 2 → ℝ, 0 < u ⬝ᵥ C *ᵥ u := ⟨![1, -1], by
    norm_num [C, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
  obtain ⟨hInt_hurw, hInt_unstab⟩ :=
    not_isHurwitzStable_and_not_lyapunovStable_of_not_posSemidef_neg
      (isLotkaVolterraEquilibrium_iff.mp hxInt_eq) hCs hxInt_pos hu
  let J1 : Finset (Fin 2) := {1}
  have hx1J : ∀ i ∈ J1, x1 i = 0 := fun i hi ↦ by
    rcases Finset.mem_singleton.mp hi with rfl; norm_num [x1]
  have hx1S : ∀ i ∉ J1, 0 < x1 i := fun i hi ↦ by
    fin_cases i <;> [norm_num [x1]; exact (hi (by dsimp [J1]; decide)).elim]
  have hg1S : ∀ i ∉ J1, r i + (C *ᵥ x1) i = 0 := fun i hi ↦ by
    fin_cases i <;>
      [norm_num [r, C, x1, Matrix.mulVec, dotProduct, Fin.sum_univ_two];
       exact (hi (by dsimp [J1]; decide)).elim]
  have hg1J : ∀ i ∈ J1, r i + (C *ᵥ x1) i < 0 := fun i hi ↦ by
    rcases Finset.mem_singleton.mp hi with rfl
    norm_num [r, C, x1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hx1_eq : IsLotkaVolterraEquilibrium r C x1 :=
    isLotkaVolterraEquilibrium_iff.mpr <|
      (lotkaVolterraField_eq_zero_iff r C x1).mpr fun i ↦
        if hi : i ∈ J1 then Or.inl (hx1J i hi) else Or.inr (hg1S i hi)
  have hneg1 : (-(C.submatrix (Subtype.val : {k : Fin 2 // k ∉ J1} → Fin 2) Subtype.val)).PosDef :=
    posDef_neg_oneByOne_submatrix J1 0 (by dsimp [J1]; decide)
      (fun ⟨i, hi⟩ ↦ by fin_cases i <;> [rfl; exact (hi (by dsimp [J1]; decide)).elim])
      (by simp [C])
  let J2 : Finset (Fin 2) := {0}
  have hx2J : ∀ i ∈ J2, x2 i = 0 := fun i hi ↦ by
    rcases Finset.mem_singleton.mp hi with rfl; norm_num [x2]
  have hx2S : ∀ i ∉ J2, 0 < x2 i := fun i hi ↦ by
    fin_cases i <;> [exact (hi (by dsimp [J2]; decide)).elim; norm_num [x2]]
  have hg2S : ∀ i ∉ J2, r i + (C *ᵥ x2) i = 0 := fun i hi ↦ by
    fin_cases i <;>
      [exact (hi (by dsimp [J2]; decide)).elim;
       norm_num [r, C, x2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]]
  have hg2J : ∀ i ∈ J2, r i + (C *ᵥ x2) i < 0 := fun i hi ↦ by
    rcases Finset.mem_singleton.mp hi with rfl
    norm_num [r, C, x2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hx2_eq : IsLotkaVolterraEquilibrium r C x2 :=
    isLotkaVolterraEquilibrium_iff.mpr <|
      (lotkaVolterraField_eq_zero_iff r C x2).mpr fun i ↦
        if hi : i ∈ J2 then Or.inl (hx2J i hi) else Or.inr (hg2S i hi)
  have hneg2 : (-(C.submatrix (Subtype.val : {k : Fin 2 // k ∉ J2} → Fin 2) Subtype.val)).PosDef :=
    posDef_neg_oneByOne_submatrix J2 1 (by dsimp [J2]; decide)
      (fun ⟨i, hi⟩ ↦ by fin_cases i <;> [exact (hi (by dsimp [J2]; decide)).elim; rfl])
      (by simp [C])
  exact ⟨hxInt_eq, hInt_hurw, hInt_unstab, hx1_eq,
    isHurwitzStable_lotkaVolterraJacobian_of_neg_posDef J1 hx1J hx1S hg1S hg1J hneg1,
    isLyapunovStable_lotkaVolterraField_of_neg_posDef J1 hx1J hx1S hg1S hg1J hneg1,
    fun _ hρ ↦ exists_ball_localExpDecay_lotkaVolterra_of_neg_posDef J1 hρ hx1J hx1S hg1S hg1J
      hneg1,
    hx2_eq,
    isHurwitzStable_lotkaVolterraJacobian_of_neg_posDef J2 hx2J hx2S hg2S hg2J hneg2,
    isLyapunovStable_lotkaVolterraField_of_neg_posDef J2 hx2J hx2S hg2S hg2J hneg2,
    fun _ hρ ↦ exists_ball_localExpDecay_lotkaVolterra_of_neg_posDef J2 hρ hx2J hx2S hg2S hg2J
      hneg2⟩

/-- **Two-species strong mutualism finite-time blowup witness (`α = 2`)**: for `r = ![1, 1]`,
`C = Matrix.of ![![-1, 2], ![2, -1]]`, and any `x₀ > 0`, the symmetric trajectory
`x t = ![((exp (-t)) * (1 + x₀⁻¹) - 1)⁻¹, ...]` solves the system on `[0, t_* )` where
`t_* = log (1 + x₀⁻¹) > 0`, blows up as `t → t_*⁻`, and precludes any global forward solution from
`(x₀, x₀)`. -/
private theorem lotkaVolterra_twoSpecies_strong_mutualism_blowup_witness {x₀ : ℝ} (hx₀ : 0 < x₀) :
    let r : Fin 2 → ℝ := ![1, 1]
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 2], ![2, -1]]
    let tStar : ℝ := Real.log (1 + x₀⁻¹)
    let x : ℝ → Fin 2 → ℝ := fun t _ ↦ (Real.exp (-t) * (1 + x₀⁻¹) - 1)⁻¹
    0 < tStar ∧
      ODE.IsForwardODESolIco (lotkaVolterraField r C) {z | ∀ i, 0 < z i} (fun _ ↦ x₀) tStar x ∧
      (∀ i, Tendsto (fun t ↦ x t i) (𝓝[<] tStar) atTop) ∧
      ¬ ∃ y : ℝ → Fin 2 → ℝ,
        ODE.IsGlobalForwardODESol (lotkaVolterraField r C) Set.univ (fun _ ↦ x₀) y := by
  intro r C tStar x
  have htStar_pos : 0 < tStar := Real.log_pos (by linarith [inv_pos.mpr hx₀])
  let D : ℝ → ℝ := fun t ↦ Real.exp (-t) * (1 + x₀⁻¹) - 1
  have hD_pos : ∀ {t : ℝ}, t < tStar → 0 < D t := fun {t} ht ↦ by
    have hexp : Real.exp t < 1 + x₀⁻¹ := by
      calc Real.exp t < Real.exp tStar := Real.exp_lt_exp.mpr ht
        _ = 1 + x₀⁻¹ := Real.exp_log (by positivity)
    have hmul := mul_lt_mul_of_pos_left hexp (Real.exp_pos (-t))
    have hinv : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    dsimp only [D]; linarith
  have hx0_eq : x 0 = fun _ ↦ x₀ := by ext i; simp [x]
  have hx_sol : ODE.IsForwardODESolIco (lotkaVolterraField r C)
      {z | ∀ i, 0 < z i} (fun _ ↦ x₀) tStar x := by
    refine ⟨htStar_pos, hx0_eq, fun t ht i ↦ inv_pos.mpr (hD_pos ht.2), fun t ht ↦ ?_⟩
    rw [hasDerivWithinAt_pi]; intro i
    have hDt : D t ≠ 0 := (hD_pos ht.2).ne'
    have hD_deriv : HasDerivAt D (-Real.exp (-t) * (1 + x₀⁻¹)) t := by
      simpa [D] using ((((hasDerivAt_id t).neg.exp).mul_const (1 + x₀⁻¹)).sub_const 1)
    have hinv_deriv := hD_deriv.inv hDt
    refine hinv_deriv.hasDerivWithinAt.congr_deriv ?_
    have hfield : lotkaVolterraField r C (x t) i = (D t)⁻¹ * (1 + (D t)⁻¹) := by
      rw [lotkaVolterraField_apply]
      have hx_val : ∀ k : Fin 2, x t k = (D t)⁻¹ := fun _ ↦ rfl
      fin_cases i
      · change (D t)⁻¹ * (r 0 + (C *ᵥ x t) 0) = (D t)⁻¹ * (1 + (D t)⁻¹)
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hx_val 0]
        have hr0 : r 0 = 1 := rfl
        have hC00 : C 0 0 = -1 := rfl
        have hC01 : C 0 1 = 2 := rfl
        rw [hr0, hC00, hC01]; ring
      · change (D t)⁻¹ * (r 1 + (C *ᵥ x t) 1) = (D t)⁻¹ * (1 + (D t)⁻¹)
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hx_val 0]
        have hr1 : r 1 = 1 := rfl
        have hC10 : C 1 0 = 2 := rfl
        have hC11 : C 1 1 = -1 := rfl
        rw [hr1, hC10, hC11]; ring
    rw [hfield]
    have hneg : -(-Real.exp (-t) * (1 + x₀⁻¹)) = D t + 1 := by dsimp only [D]; ring
    calc -(-Real.exp (-t) * (1 + x₀⁻¹)) / D t ^ 2
        = (D t + 1) / D t ^ 2 := by rw [hneg]
      _ = (D t)⁻¹ * (1 + (D t)⁻¹) := by field_simp [hDt]
  have hD_tendsto : Tendsto D (𝓝[<] tStar) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Tendsto D (𝓝 tStar) (𝓝 (D tStar)) :=
        (((Real.continuous_exp.comp continuous_neg).mul continuous_const).sub
          continuous_const).continuousAt.tendsto
      have hD0 : D tStar = 0 := by
        have h1 : Real.exp (-tStar) = (1 + x₀⁻¹)⁻¹ := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]
        dsimp only [D]; rw [h1, inv_mul_cancel₀ (by positivity), sub_self]
      rw [hD0] at hcont
      exact hcont.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact hD_pos ht
  have hblow : ∀ i, Tendsto (fun t ↦ x t i) (𝓝[<] tStar) atTop :=
    fun _ ↦ tendsto_inv_nhdsGT_zero.comp hD_tendsto
  refine ⟨htStar_pos, hx_sol, hblow, fun ⟨y, hy⟩ ↦ ?_⟩
  have hv_lip : LocallyLipschitzOn Set.univ (lotkaVolterraField r C) :=
    (contDiff_lotkaVolterraField r C (n := 1)).locallyLipschitz.locallyLipschitzOn
  have heq : Set.EqOn y x (Set.Ico 0 tStar) :=
    ODE.eqOn_Ico_of_locallyLipschitzOn hv_lip (hy.restrict_Ico htStar_pos)
      (hx_sol.mono_domain (Set.subset_univ _))
  have hlim_y : Tendsto (fun t ↦ y t 0) (𝓝[Ioo 0 tStar] tStar) (𝓝 (y tStar 0)) :=
    ((continuous_apply 0).continuousAt.tendsto.comp
      ((hy.continuousOn tStar htStar_pos.le).mono_left
        (nhdsWithin_mono tStar fun _ hs ↦ hs.1.le)))
  have hblow_0 : Tendsto (fun t ↦ y t 0) (𝓝[Ioo 0 tStar] tStar) atTop := by
    have hlim_x : Tendsto (fun t ↦ x t 0) (𝓝[Ioo 0 tStar] tStar) atTop :=
      (hblow 0).mono_left (nhdsWithin_mono tStar fun _ hs ↦ hs.2)
    refine hlim_x.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact congrFun (heq (Set.Ioo_subset_Ico_self ht)).symm 0
  have : (𝓝[Ioo (0 : ℝ) tStar] tStar).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsLT htStar_pos]; infer_instance
  exact not_tendsto_atTop_of_tendsto_nhds hlim_y hblow_0

/-- **Asymmetric weighted Goh dissipation witness**: for `r = ![-3, 1]` and
`C = Matrix.of ![![-1, 4], ![0, -1]]`, `-(C + Cᵀ)` is NOT positive definite (nor positive
semidefinite), yet `d = ![1, 1 / 16]` yields `-(C * diag(d) + diag(d) * Cᵀ) > 0`, making
`![1, 1]` Hurwitz stable, Lyapunov stable, and globally attracting on `ℝ²_{>0}`. -/
private theorem lotkaVolterra_asymmetric_weighted_goh_witness :
    let r : Fin 2 → ℝ := ![-3, 1]
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 4], ![0, -1]]
    let xStar : Fin 2 → ℝ := ![1, 1]
    let d : Fin 2 → ℝ := ![1, 1 / 16]
    ¬ (-(C + Cᵀ)).PosDef ∧
      ¬ (-(C + Cᵀ)).PosSemidef ∧
      ¬ (C + Cᵀ).PosSemidef ∧
      (∀ i, 0 < d i) ∧
      (-(C * Matrix.diagonal d + Matrix.diagonal d * Cᵀ)).PosDef ∧
      IsLotkaVolterraEquilibrium r C xStar ∧
      (lotkaVolterraJacobian r C xStar).IsHurwitzStable ∧
      ODE.IsLyapunovStable (lotkaVolterraField r C) xStar ∧
      ∀ x : ℝ → Fin 2 → ℝ, (∀ i, 0 < x 0 i) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x (lotkaVolterraField r C (x t)) (Set.Ici 0) t) →
        Tendsto x atTop (𝓝 xStar) := by
  intro r C xStar d
  have hnot_psd_neg : ¬ (-(C + Cᵀ)).PosSemidef := by
    intro hpsd
    have hnonneg := hpsd.dotProduct_mulVec_nonneg (![1, 1] : Fin 2 → ℝ)
    have hval : star (![1, 1] : Fin 2 → ℝ) ⬝ᵥ (-(C + Cᵀ)) *ᵥ ![1, 1] = -4 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.neg_apply, Matrix.add_apply,
        Matrix.transpose_apply, Fin.sum_univ_two]
      norm_num [C]
    linarith
  have hnot_pd : ¬ (-(C + Cᵀ)).PosDef := fun hpd ↦ hnot_psd_neg hpd.posSemidef
  have hnot_psd_pos : ¬ (C + Cᵀ).PosSemidef := by
    intro hpsd
    have hnonneg := hpsd.dotProduct_mulVec_nonneg (![1, -1] : Fin 2 → ℝ)
    have hval : star (![1, -1] : Fin 2 → ℝ) ⬝ᵥ (C + Cᵀ) *ᵥ ![1, -1] = -12 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.add_apply,
        Matrix.transpose_apply, Fin.sum_univ_two]
      norm_num [C]
    linarith
  have hd_pos : ∀ i, 0 < d i := fun i ↦ by fin_cases i <;> norm_num [d]
  have hD : (-(C * Matrix.diagonal d + Matrix.diagonal d * Cᵀ)).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun u hu ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.mul_apply,
          Matrix.diagonal_apply, Fin.sum_univ_two, Fin.isValue, C, d] <;>
        norm_num
    · have hq : star u ⬝ᵥ (-(C * Matrix.diagonal d + Matrix.diagonal d * Cᵀ)) *ᵥ u =
          2 * (u 0 - 1 / 8 * u 1) ^ 2 + 3 / 32 * u 1 ^ 2 := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.neg_apply, Matrix.add_apply,
          Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
          Fin.isValue, C, d]
        norm_num; ring
      by_contra hle; rw [hq] at hle
      have h1 : u 1 = 0 := sq_eq_zero_iff.mp
        (by nlinarith [sq_nonneg (u 0 - 1 / 8 * u 1), sq_nonneg (u 1)])
      have h0 : u 0 = 0 := by
        have : (u 0 - 1 / 8 * u 1) ^ 2 = 0 := by
          nlinarith [sq_nonneg (u 0 - 1 / 8 * u 1), sq_nonneg (u 1)]
        have hsub := sq_eq_zero_iff.mp this
        rw [h1, mul_zero, sub_zero] at hsub; exact hsub
      exact hu (by ext i; fin_cases i <;> simp [h0, h1])
  have hxStar_pos : ∀ i, 0 < xStar i := fun i ↦ by fin_cases i <;> norm_num [xStar]
  have hCx : C *ᵥ xStar = -r := by
    ext i; fin_cases i <;> norm_num [C, xStar, r, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  obtain ⟨_, _, heq, hJ, hstab, _, _, _, hconv⟩ :=
    goh_globalAttractivity r C xStar d hxStar_pos hCx hd_pos hD
  exact ⟨hnot_pd, hnot_psd_neg, hnot_psd_pos, hd_pos, hD, heq, hJ, hstab, hconv⟩

/-- **Finite backward-time blowup witness**: for `r = ![1]` and `C = Matrix.of ![![-1]]` on
`Fin 1`, `x t = ![2 / (2 - exp (-t))]` solves the Lotka–Volterra ODE on `(-log 2, ∞)` with
`x 0 = ![2]`, converges forward to `![1]`, and blows up as `t → (-log 2)⁺`. -/
private theorem lotkaVolterra_backward_blowup_witness :
    let r : Fin 1 → ℝ := ![1]
    let C : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![-1]]
    let x : ℝ → Fin 1 → ℝ := fun t _ ↦ 2 / (2 - Real.exp (-t))
    x 0 = ![2] ∧
      (∀ t ∈ Set.Ioi (-Real.log 2), HasDerivAt x (lotkaVolterraField r C (x t)) t) ∧
      ODE.IsGlobalForwardODESol (lotkaVolterraField r C) {z | ∀ i, 0 < z i} ![2] x ∧
      Tendsto x atTop (𝓝 ![1]) ∧
      Tendsto (fun t ↦ x t 0) (𝓝[>] (-Real.log 2)) atTop := by
  intro r C x
  have hx0 : x 0 = ![2] := by ext i; fin_cases i; norm_num [x]
  have hden_pos : ∀ {t : ℝ}, -Real.log 2 < t → 0 < 2 - Real.exp (-t) := fun {t} ht ↦ by
    have hexp : Real.exp (-t) < 2 := by
      calc Real.exp (-t) < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr (by linarith)
        _ = 2 := Real.exp_log zero_lt_two
    linarith
  have hderiv : ∀ t ∈ Set.Ioi (-Real.log 2), HasDerivAt x (lotkaVolterraField r C (x t)) t := by
    intro t (ht : -Real.log 2 < t)
    rw [hasDerivAt_pi]; intro i
    have hdt : 2 - Real.exp (-t) ≠ 0 := (hden_pos ht).ne'
    have hden_deriv : HasDerivAt (fun τ : ℝ ↦ 2 - Real.exp (-τ)) (Real.exp (-t)) t := by
      simpa using ((hasDerivAt_id t).neg.exp).const_sub (2 : ℝ)
    have hdiv_deriv := (hasDerivAt_const t (2 : ℝ)).fun_div hden_deriv hdt
    refine hdiv_deriv.congr_deriv ?_
    fin_cases i
    simp only [lotkaVolterraField_apply, r, C, x, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
    norm_num; field_simp [hdt]; ring
  have hglob : ODE.IsGlobalForwardODESol (lotkaVolterraField r C) {z | ∀ i, 0 < z i} ![2] x := by
    refine ⟨hx0, fun t (ht : 0 ≤ t) _ ↦ div_pos zero_lt_two (hden_pos ?_), fun t (ht : 0 ≤ t) ↦ ?_⟩
    · linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    · exact (hderiv t (show -Real.log 2 < t by
        linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])).hasDerivWithinAt
  have hfwd : Tendsto x atTop (𝓝 ![1]) := by
    rw [tendsto_pi_nhds]; intro i
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have hquot : Tendsto (fun t : ℝ ↦ 2 / (2 - Real.exp (-t))) atTop (𝓝 (2 / (2 - 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.sub hexp) (by norm_num)
    fin_cases i; simpa [x] using hquot
  have hback : Tendsto (fun t ↦ x t 0) (𝓝[>] (-Real.log 2)) atTop := by
    have hden_tends : Tendsto (fun t : ℝ ↦ 2 - Real.exp (-t)) (𝓝[>] (-Real.log 2)) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hcont : Tendsto (fun t : ℝ ↦ 2 - Real.exp (-t)) (𝓝 (-Real.log 2))
            (𝓝 (2 - Real.exp (-(-Real.log 2)))) :=
          (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).continuousAt.tendsto
        rw [neg_neg, Real.exp_log zero_lt_two, sub_self] at hcont
        exact hcont.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact hden_pos ht
    have hinv : Tendsto (fun t : ℝ ↦ 2 * (2 - Real.exp (-t))⁻¹) (𝓝[>] (-Real.log 2)) atTop :=
      Filter.Tendsto.const_mul_atTop zero_lt_two (tendsto_inv_nhdsGT_zero.comp hden_tends)
    simpa [x, div_eq_mul_inv] using hinv
  exact ⟨hx0, hderiv, hglob, hfwd, hback⟩

/-- **Unfeasible symmetric complex-spectrum witness**: for symmetric
`C = Matrix.of ![![-2, 2], ![2, 0]]` and `r = ![4, -2]`, the equilibrium `![1, -1]` is
unfeasible (`xStar 1 < 0`) and its Jacobian has the nonreal complex eigenvalue
`-1 + i √3` (`im ≠ 0`), showing necessity of feasibility in MacArthur's real-spectrum theorem. -/
private theorem lotkaVolterra_unfeasible_symm_complex_eig_witness :
    let r : Fin 2 → ℝ := ![4, -2]
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-2, 2], ![2, 0]]
    let xStar : Fin 2 → ℝ := ![1, -1]
    let z : ℂ := ⟨-1, Real.sqrt 3⟩
    C.IsSymm ∧ IsLotkaVolterraEquilibrium r C xStar ∧ xStar 1 < 0 ∧
      aeval z (lotkaVolterraJacobian r C xStar).charpoly = 0 ∧ z.im ≠ 0 := by
  intro r C xStar z
  have hCs : C.IsSymm := by
    rw [Matrix.IsSymm]; ext i j; fin_cases i <;> fin_cases j <;> simp [C]
  have hx0 : IsLotkaVolterraEquilibrium r C xStar :=
    isLotkaVolterraEquilibrium_iff.mpr <|
      (lotkaVolterraField_eq_zero_iff r C xStar).mpr fun i ↦ Or.inr (by
        fin_cases i <;> norm_num [r, C, xStar, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  have hx1 : xStar 1 < 0 := by norm_num [xStar]
  have hJ_eq : lotkaVolterraJacobian r C xStar = Matrix.of ![![-2, 2], ![-2, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [lotkaVolterraJacobian_apply, r, C, xStar, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
  have hroot : aeval z (lotkaVolterraJacobian r C xStar).charpoly = 0 := by
    have haeval : aeval z (lotkaVolterraJacobian r C xStar).charpoly =
        ((lotkaVolterraJacobian r C xStar).map (algebraMap ℝ ℂ)).charpoly.eval z := by
      rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
    rw [haeval, Matrix.eval_charpoly, hJ_eq, Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.map_apply,
      Complex.coe_algebraMap, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue]
    norm_num
    have hpoly : (z + 2) * z + 4 = z ^ 2 + 2 * z + 4 := by ring
    rw [hpoly, sq]
    apply Complex.ext
    · simp [z]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    · simp [z]; ring
  exact ⟨hCs, hx0, hx1, hroot, by simp [z]⟩

/-- **Skew-symmetric center witness**: for `C = Matrix.of ![![0, -1], ![1, 0]]` (`Cᵀ = -C`) and
`r = ![1, -1]`, the feasible equilibrium `![1, 1]` has nonreal eigenvalue `Complex.I` and
`gohLyapunov ![1, 1] ![1, 1] (x τ)` has derivative identically `0` along every positive solution,
demonstrating sharpness of symmetry in MacArthur's theorem and strictness of `C D + D Cᵀ < 0`
in Goh's theorem. -/
private theorem lotkaVolterra_skewSymm_center_witness :
    let r : Fin 2 → ℝ := ![1, -1]
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, 0]]
    let xStar : Fin 2 → ℝ := ![1, 1]
    let w : Fin 2 → ℝ := ![1, 1]
    Cᵀ = -C ∧ IsLotkaVolterraEquilibrium r C xStar ∧ (∀ i, 0 < xStar i) ∧
      aeval Complex.I (lotkaVolterraJacobian r C xStar).charpoly = 0 ∧
      (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
        ((lotkaVolterraJacobian r C xStar).map (algebraMap ℝ ℂ)) *ᵥ v = Complex.I • v) ∧
      ∀ (I : Set ℝ) (x : ℝ → Fin 2 → ℝ),
        (∀ t ∈ I, ∀ i, 0 < x t i) →
        (∀ t ∈ I, HasDerivWithinAt x (lotkaVolterraField r C (x t)) I t) →
        ∀ t ∈ I, HasDerivWithinAt (fun τ ↦ gohLyapunov w xStar (x τ)) 0 I t := by
  intro r C xStar w
  have hskew : Cᵀ = -C := by ext i j; fin_cases i <;> fin_cases j <;> simp [C]
  have hxStar_pos : ∀ i, 0 < xStar i := fun i ↦ by fin_cases i <;> norm_num [xStar]
  have hCx : C *ᵥ xStar = -r := by
    ext i; fin_cases i <;> norm_num [C, xStar, r, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hx0 : IsLotkaVolterraEquilibrium r C xStar :=
    isLotkaVolterraEquilibrium_iff.mpr <|
      (lotkaVolterraField_eq_zero_iff r C xStar).mpr fun i ↦ Or.inr (by
        have h := congrFun hCx i; simp only [Pi.neg_apply] at h; rw [h]; ring)
  have hJ_eq : lotkaVolterraJacobian r C xStar = C := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [lotkaVolterraJacobian_apply, r, C, xStar, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
  have hv_ne : (![1, -Complex.I] : Fin 2 → ℂ) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; simp at h0
  have hmv : ((lotkaVolterraJacobian r C xStar).map (algebraMap ℝ ℂ)) *ᵥ ![1, -Complex.I] =
      Complex.I • ![1, -Complex.I] := by
    rw [hJ_eq]; ext i; fin_cases i <;>
      simp [C, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.coe_algebraMap]
  have hroot : aeval Complex.I (lotkaVolterraJacobian r C xStar).charpoly = 0 := by
    have haeval : aeval Complex.I (lotkaVolterraJacobian r C xStar).charpoly =
        ((lotkaVolterraJacobian r C xStar).map (algebraMap ℝ ℂ)).charpoly.eval Complex.I := by
      rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
    rw [haeval, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨![1, -Complex.I], hv_ne, ?_⟩
    simp only [Complex.coe_algebraMap] at hmv
    simp [Matrix.sub_mulVec, Matrix.scalar_apply, hmv]
  refine ⟨hskew, hx0, hxStar_pos, hroot, ⟨![1, -Complex.I], hv_ne, hmv⟩,
    fun I x hx_pos hx_deriv t ht ↦ ?_⟩
  have hd := hasDerivWithinAt_gohLyapunov_comp (w := w) hCx hxStar_pos (hx_pos t ht)
    (hx_deriv t ht)
  have hzero : (x t - xStar) ⬝ᵥ (Matrix.diagonal w * C) *ᵥ (x t - xStar) = 0 := by
    simp [w, C, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  rwa [hzero] at hd

end Witnesses

end PaperLib.Dynamics
