module

public import PaperLib.Analysis.ODE.LieBracketAveraging.Interaction
public import Mathlib.Analysis.Calculus.VectorField

import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Vector-Field Lie Brackets, Averaged Dynamics, and Skew-Symmetry Identities

Mathematical infrastructure for Lie-bracket averaged vector fields on real normed spaces, covering:

1. **Lie-bracket averaged vector fields**:
   `PaperLib.ODE.lieBracketAvgField`
   ($F_{\mathrm{avg}}(t, z) = \sum_i \bar{u}_i(t) b_i(z) + T^{-1} \sum_{i < j} \nu_{i,j}(t)
   [b_i, b_j](z)$) and its driftless autonomous specialization
   `PaperLib.ODE.homLieBracketAvgField` ($F_{\mathrm{LB}}(z)$), built directly atop Mathlib's
   `VectorField.lieBracket`.
2. **Skew-symmetric directional-derivative summation**:
   `PaperLib.ODE.skew_directional_sum_eq_lieBracket_sum` and
   `PaperLib.ODE.lieBracketAvgField_eq_sum_sub_directional`, converting full quadratic directional
   sums $-T^{-1} \sum_{i,j} \nu_{i,j} Db_i(z)[b_j(z)]$ into strictly upper-triangular Lie-bracket
   sums.
3. **$C^1$ regularity, second-order derivative bounds, and compact-tube estimates**:
   Fréchet derivatives and operator-norm bounds for `fun w ↦ fderiv ℝ V w (W w)` and
   `PaperLib.ODE.lieBracketAvgField`, together with `PaperLib.ODE.exists_tube_bounds_of_contDiff`
   on compact trajectory tubes in arbitrary real normed spaces.

## Main declarations

- `PaperLib.ODE.lieBracketAvgField`, `PaperLib.ODE.homLieBracketAvgField`,
  `PaperLib.ODE.lieBracketAvgField_driftless_eq_homLieBracketAvgField`.
- `PaperLib.ODE.skew_directional_sum_eq_lieBracket_sum`,
  `PaperLib.ODE.lieBracketAvgField_eq_sum_sub_directional`,
  `PaperLib.ODE.homLieBracketAvgField_eq_neg_directional`.
- `PaperLib.ODE.hasFDerivAt_fderiv_apply_of_contDiff`, `PaperLib.ODE.norm_fderiv_fderiv_apply_le`,
  `PaperLib.ODE.contDiff_lieBracketAvgField`, `PaperLib.ODE.contDiff_homLieBracketAvgField`,
  `PaperLib.ODE.norm_fderiv_lieBracketAvgField_le`, `PaperLib.ODE.exists_tube_bounds_of_contDiff`.

## References

- J. A. Sanders, F. Verhulst, and J. Murdock, *Averaging Methods in Nonlinear Dynamical Systems*,
  Springer, 2007, `doi:10.1007/978-0-387-48918-6`.
- J.-M. Coron, *Control and Nonlinearity*, American Mathematical Society, 2009,
  `doi:10.1090/surv/136`.
- H.-B. Dürr, M. S. Stanković, C. Ebenbauer, and K. H. Johansson, *Lie bracket approximation of
  extremum seeking systems*, Automatica **49** (2013), no. 6, 1538–1552,
  `doi:10.1016/j.automatica.2013.02.016`.
- V. Grushkovskaya, A. Zuyev, and C. Ebenbauer, *On a class of generating vector fields for the
  extremum seeking problem: Lie bracket approximation and stability properties*, Automatica **94**
  (2018), 151–160, `doi:10.1016/j.automatica.2018.04.024`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace PaperLib.ODE

section AveragedFields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Lie-bracket averaged vector field
$F_{\mathrm{avg}}(t, z) = \sum_{i=0}^{m-1} \bar{u}_i(t) b_i(z) +
\frac{1}{T} \sum_{0 \le i < j < m} \nu_{i,j}(t) [b_i, b_j](z)$. -/
@[expose]
noncomputable def lieBracketAvgField {m : ℕ} (b : Fin m → E → E) (uBar : Fin m → ℝ → ℝ)
    (uTilde : Fin m → ℝ → ℝ → ℝ) (T t : ℝ) (z : E) : E :=
  ∑ i : Fin m, uBar i t • b i z +
    T⁻¹ • ∑ i : Fin m, ∑ j ∈ Finset.Ioi i,
      iteratedInteraction T (uTilde i t) (uTilde j t) • VectorField.lieBracket ℝ (b i) (b j) z

/-- Pointwise evaluation of `PaperLib.ODE.lieBracketAvgField`. -/
@[grind =]
theorem lieBracketAvgField_apply {m : ℕ} (b : Fin m → E → E) (uBar : Fin m → ℝ → ℝ)
    (uTilde : Fin m → ℝ → ℝ → ℝ) (T t : ℝ) (z : E) :
    lieBracketAvgField b uBar uTilde T t z =
      ∑ i : Fin m, uBar i t • b i z +
        T⁻¹ • ∑ i : Fin m, ∑ j ∈ Finset.Ioi i,
          iteratedInteraction T (uTilde i t) (uTilde j t) •
            VectorField.lieBracket ℝ (b i) (b j) z :=
  rfl

/-- Driftless autonomous-dither specialization
$F_{\mathrm{LB}}(z) = \frac{1}{T} \sum_{0 \le i < j < m} \nu(\tilde{u}_i, \tilde{u}_j; T)
[b_i, b_j](z)$. -/
@[expose]
noncomputable def homLieBracketAvgField {m : ℕ} (b : Fin m → E → E) (uTilde : Fin m → ℝ → ℝ)
    (T : ℝ) (z : E) : E :=
  T⁻¹ • ∑ i : Fin m, ∑ j ∈ Finset.Ioi i,
    iteratedInteraction T (uTilde i) (uTilde j) • VectorField.lieBracket ℝ (b i) (b j) z

/-- Pointwise evaluation of `PaperLib.ODE.homLieBracketAvgField`. -/
@[grind =]
theorem homLieBracketAvgField_apply {m : ℕ} (b : Fin m → E → E) (uTilde : Fin m → ℝ → ℝ)
    (T : ℝ) (z : E) :
    homLieBracketAvgField b uTilde T z =
      T⁻¹ • ∑ i : Fin m, ∑ j ∈ Finset.Ioi i,
        iteratedInteraction T (uTilde i) (uTilde j) • VectorField.lieBracket ℝ (b i) (b j) z :=
  rfl

/-- When slow controls vanish and fast profiles are independent of slow time,
`PaperLib.ODE.lieBracketAvgField` coincides with `PaperLib.ODE.homLieBracketAvgField`. -/
theorem lieBracketAvgField_driftless_eq_homLieBracketAvgField {m : ℕ} (b : Fin m → E → E)
    (uTilde : Fin m → ℝ → ℝ) (T t : ℝ) (z : E) :
    lieBracketAvgField b (fun _ _ ↦ 0) (fun i _ θ ↦ uTilde i θ) T t z =
      homLieBracketAvgField b uTilde T z := by
  simp only [lieBracketAvgField_apply, zero_smul, Finset.sum_const_zero, zero_add,
    homLieBracketAvgField_apply]

/-- Skew-symmetric directional-derivative summation identity: whenever each $u_i$ is continuous
with zero mean on $[0, T]$, converting the full double sum of directional derivatives
$-T^{-1} \sum_{i,j} \nu(u_i, u_j; T) Db_i(z)[b_j(z)]$ yields the strictly upper-triangular
Lie-bracket sum $T^{-1} \sum_{0 \le i < j < m} \nu(u_i, u_j; T) [b_i, b_j](z)$. -/
theorem skew_directional_sum_eq_lieBracket_sum {m : ℕ} {T : ℝ} (b : Fin m → E → E)
    {u : Fin m → ℝ → ℝ} (hu_cont : ∀ i, Continuous (u i))
    (hu_mean : ∀ i, ∫ τ in (0 : ℝ)..T, u i τ = 0) (z : E) :
    -(T⁻¹ • ∑ i : Fin m, ∑ j : Fin m,
        iteratedInteraction T (u i) (u j) • fderiv ℝ (b i) z (b j z)) =
      T⁻¹ • ∑ i : Fin m, ∑ j ∈ Finset.Ioi i,
        iteratedInteraction T (u i) (u j) • VectorField.lieBracket ℝ (b i) (b j) z := by
  let g : Fin m → Fin m → E := fun i j ↦
    iteratedInteraction T (u i) (u j) • fderiv ℝ (b i) z (b j z)
  have hdiag : ∀ i : Fin m, g i i = 0 := fun i ↦ by
    simp only [g, iteratedInteraction_self (hu_cont i) (hu_mean i), zero_smul]
  have hswap : ∀ i j : Fin m, g j i =
      -(iteratedInteraction T (u i) (u j) • fderiv ℝ (b j) z (b i z)) := fun i j ↦ by
    simp only [g, iteratedInteraction_swap (hu_cont i) (hu_cont j) (hu_mean i) (hu_mean j),
      neg_smul]
  have hsplit : (∑ i : Fin m, ∑ j : Fin m, g i j) =
      (∑ i : Fin m, ∑ j : Fin m, if i < j then g i j else 0) +
        (∑ i : Fin m, ∑ j : Fin m, if j < i then g i j else 0) := by
    have hpt : ∀ i j : Fin m, g i j =
        (if i < j then g i j else 0) + (if j < i then g i j else 0) +
          (if i = j then g i i else 0) := fun i j ↦ by
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · simp [hlt, hlt.not_gt, hlt.ne]
      · simp
      · simp [hgt, hgt.not_gt, hgt.ne']
    have hsum : (∑ i : Fin m, ∑ j : Fin m, g i j) =
        ∑ i : Fin m, ∑ j : Fin m,
          ((if i < j then g i j else 0) + (if j < i then g i j else 0) +
            (if i = j then g i i else 0)) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hpt i j
    simp only [Finset.sum_add_distrib] at hsum
    have hdiag0 : (∑ x : Fin m, ∑ x_1 : Fin m, if x = x_1 then g x x else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs <;> simp [hdiag]
    rw [hsum, hdiag0, add_zero]
  have hlower : (∑ i : Fin m, ∑ j : Fin m, if j < i then g i j else 0) =
      ∑ i : Fin m, ∑ j : Fin m,
        if i < j then -(iteratedInteraction T (u i) (u j) • fderiv ℝ (b j) z (b i z)) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hij
    · exact hswap i j
    · rfl
  have hcombine : -(∑ i : Fin m, ∑ j : Fin m, g i j) =
      ∑ i : Fin m, ∑ j ∈ Finset.Ioi i,
        iteratedInteraction T (u i) (u j) • VectorField.lieBracket ℝ (b i) (b j) z := by
    rw [hsplit, hlower, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    have hrew : (∑ j : Fin m,
        -((if i < j then g i j else 0) +
          if i < j then -(iteratedInteraction T (u i) (u j) • fderiv ℝ (b j) z (b i z))
          else 0)) =
        ∑ j : Fin m, if i < j then
          iteratedInteraction T (u i) (u j) • VectorField.lieBracket ℝ (b i) (b j) z
        else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hij
      · dsimp [g]
        rw [VectorField.lieBracket_eq, smul_sub]
        abel
      · simp
    rw [hrew, Finset.sum_ite]
    simp only [Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j
    simp
  rw [← smul_neg, hcombine]

/-- Directional-derivative representation of `PaperLib.ODE.lieBracketAvgField` when each slice
$\tilde{u}_i(t, \cdot)$ is continuous with zero mean on $[0, T]$. -/
theorem lieBracketAvgField_eq_sum_sub_directional {m : ℕ} {T t : ℝ} (b : Fin m → E → E)
    (uBar : Fin m → ℝ → ℝ) {uTilde : Fin m → ℝ → ℝ → ℝ}
    (hu_cont : ∀ i, Continuous (uTilde i t))
    (hu_mean : ∀ i, ∫ τ in (0 : ℝ)..T, uTilde i t τ = 0) (z : E) :
    lieBracketAvgField b uBar uTilde T t z =
      ∑ i : Fin m, uBar i t • b i z -
        T⁻¹ • ∑ i : Fin m, ∑ j : Fin m,
          iteratedInteraction T (uTilde i t) (uTilde j t) • fderiv ℝ (b i) z (b j z) := by
  rw [lieBracketAvgField_apply,
    ← skew_directional_sum_eq_lieBracket_sum b hu_cont hu_mean z, sub_eq_add_neg]

/-- Directional-derivative representation of `PaperLib.ODE.homLieBracketAvgField` when each
$\tilde{u}_i$ is continuous with zero mean on $[0, T]$. -/
theorem homLieBracketAvgField_eq_neg_directional {m : ℕ} {T : ℝ} (b : Fin m → E → E)
    {uTilde : Fin m → ℝ → ℝ} (hu_cont : ∀ i, Continuous (uTilde i))
    (hu_mean : ∀ i, ∫ τ in (0 : ℝ)..T, uTilde i τ = 0) (z : E) :
    homLieBracketAvgField b uTilde T z =
      -(T⁻¹ • ∑ i : Fin m, ∑ j : Fin m,
          iteratedInteraction T (uTilde i) (uTilde j) • fderiv ℝ (b i) z (b j z)) :=
  (skew_directional_sum_eq_lieBracket_sum b hu_cont hu_mean z).symm

end AveragedFields

section RegularityAndTubeBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Product-rule Fréchet derivative of the directional-derivative field
$w \mapsto DV(w)[W(w)]$ when $V$ is $C^2$ and $W$ is $C^1$. -/
theorem hasFDerivAt_fderiv_apply_of_contDiff {V W : E → E}
    (hV : ContDiff ℝ 2 V) (hW : ContDiff ℝ 1 W) (w : E) :
    HasFDerivAt (fun y ↦ fderiv ℝ V y (W y))
      ((fderiv ℝ V w).comp (fderiv ℝ W w) +
        (fderiv ℝ (fderiv ℝ V) w).flip (W w)) w := by
  have hDV : DifferentiableAt ℝ (fderiv ℝ V) w :=
    ((hV.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero) w
  have hW_diff : DifferentiableAt ℝ W w := (hW.differentiable one_ne_zero) w
  exact (hDV.hasFDerivAt.clm_apply hW_diff.hasFDerivAt).congr_fderiv rfl

/-- Operator-norm bound for the Fréchet derivative of $w \mapsto DV(w)[W(w)]$ when $V$ is $C^2$
and $W$ is $C^1$. -/
theorem norm_fderiv_fderiv_apply_le {V W : E → E}
    (hV : ContDiff ℝ 2 V) (hW : ContDiff ℝ 1 W) (w : E) :
    ‖fderiv ℝ (fun y ↦ fderiv ℝ V y (W y)) w‖ ≤
      ‖fderiv ℝ V w‖ * ‖fderiv ℝ W w‖ + ‖fderiv ℝ (fderiv ℝ V) w‖ * ‖W w‖ := by
  rw [(hasFDerivAt_fderiv_apply_of_contDiff hV hW w).fderiv]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact ContinuousLinearMap.opNorm_comp_le _ _
  · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [ContinuousLinearMap.opNorm_flip]

/-- Spatial $C^1$ regularity of `PaperLib.ODE.lieBracketAvgField` whenever all vector fields
$b_i$ are $C^2$. -/
theorem contDiff_lieBracketAvgField {m : ℕ} {b : Fin m → E → E}
    (hb : ∀ i, ContDiff ℝ 2 (b i)) (uBar : Fin m → ℝ → ℝ) (uTilde : Fin m → ℝ → ℝ → ℝ)
    (T t : ℝ) :
    ContDiff ℝ 1 (lieBracketAvgField b uBar uTilde T t) := by
  have h1 : ContDiff ℝ 1 (fun z ↦ ∑ i : Fin m, uBar i t • b i z) :=
    ContDiff.sum fun i _ ↦ contDiff_const.smul ((hb i).of_le one_le_two)
  have h2 : ContDiff ℝ 1 (fun z ↦ T⁻¹ • ∑ i : Fin m, ∑ j ∈ Finset.Ioi i,
      iteratedInteraction T (uTilde i t) (uTilde j t) • VectorField.lieBracket ℝ (b i) (b j) z) :=
    contDiff_const.smul <| ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
      contDiff_const.smul ((hb i).lieBracket_vectorField (hb j) le_rfl)
  have heq : lieBracketAvgField b uBar uTilde T t = fun z ↦
      ∑ i : Fin m, uBar i t • b i z +
        T⁻¹ • ∑ i : Fin m, ∑ j ∈ Finset.Ioi i,
          iteratedInteraction T (uTilde i t) (uTilde j t) •
            VectorField.lieBracket ℝ (b i) (b j) z :=
    rfl
  rw [heq]
  exact h1.add h2

/-- Spatial $C^1$ regularity of `PaperLib.ODE.homLieBracketAvgField` whenever all vector fields
$b_i$ are $C^2$. -/
theorem contDiff_homLieBracketAvgField {m : ℕ} {b : Fin m → E → E}
    (hb : ∀ i, ContDiff ℝ 2 (b i)) (uTilde : Fin m → ℝ → ℝ) (T : ℝ) :
    ContDiff ℝ 1 (homLieBracketAvgField b uTilde T) := by
  have h := contDiff_lieBracketAvgField hb (fun _ _ ↦ 0) (fun i _ θ ↦ uTilde i θ) T 0
  have heq : homLieBracketAvgField b uTilde T =
      lieBracketAvgField b (fun _ _ ↦ 0) (fun i _ θ ↦ uTilde i θ) T 0 := by
    ext z
    exact (lieBracketAvgField_driftless_eq_homLieBracketAvgField b uTilde T 0 z).symm
  rwa [heq]

/-- Operator-norm bound on the spatial Fréchet derivative of `PaperLib.ODE.lieBracketAvgField` at
a point `w : E`, expressed directly in terms of uniform bounds on $|\bar{u}_i(t)|$,
$|\nu_{i,j}(t)| / T$, $\|b_i(w)\|$, $\|Db_i(w)\|$, and $\|D(Db_i)(w)\|$. -/
theorem norm_fderiv_lieBracketAvgField_le {m : ℕ} {b : Fin m → E → E}
    (hb : ∀ i, ContDiff ℝ 2 (b i)) {uBar : Fin m → ℝ → ℝ} {uTilde : Fin m → ℝ → ℝ → ℝ}
    {T t : ℝ} (w : E) {Mbar Mnu B₀ B₁ B₂ : ℝ} (hT : 0 < T)
    (hMbar_nn : 0 ≤ Mbar) (hMnu_nn : 0 ≤ Mnu)
    (hB₀_nn : 0 ≤ B₀) (hB₁_nn : 0 ≤ B₁) (hB₂_nn : 0 ≤ B₂)
    (huBar : ∀ i, |uBar i t| ≤ Mbar)
    (hnu : ∀ i j, |iteratedInteraction T (uTilde i t) (uTilde j t)| ≤ T * Mnu)
    (hw₀ : ∀ i, ‖b i w‖ ≤ B₀)
    (hw₁ : ∀ i, ‖fderiv ℝ (b i) w‖ ≤ B₁)
    (hw₂ : ∀ i, ‖fderiv ℝ (fderiv ℝ (b i)) w‖ ≤ B₂) :
    ‖fderiv ℝ (lieBracketAvgField b uBar uTilde T t) w‖ ≤
      (m : ℝ) * Mbar * B₁ + (m : ℝ) ^ 2 * Mnu * (B₂ * B₀ + B₁ ^ 2) := by
  have h1_diff : ∀ i : Fin m, DifferentiableAt ℝ (fun z ↦ uBar i t • b i z) w := fun i ↦
    (((hb i).of_le one_le_two).differentiable one_ne_zero w).const_smul (uBar i t)
  have hlb_diff : ∀ i j : Fin m,
      DifferentiableAt ℝ (fun z ↦ VectorField.lieBracket ℝ (b i) (b j) z) w := fun i j ↦
    ((hb i).lieBracket_vectorField (hb j) le_rfl).differentiable one_ne_zero w
  have h2_diff : ∀ i : Fin m,
      DifferentiableAt ℝ (fun z ↦ ∑ j ∈ Finset.Ioi i,
        iteratedInteraction T (uTilde i t) (uTilde j t) •
          VectorField.lieBracket ℝ (b i) (b j) z) w := fun i ↦
    DifferentiableAt.fun_sum fun j _ ↦ (hlb_diff i j).const_smul _
  have hs1 : DifferentiableAt ℝ (fun z ↦ ∑ i : Fin m, uBar i t • b i z) w :=
    DifferentiableAt.fun_sum fun i _ ↦ h1_diff i
  have hs2 : DifferentiableAt ℝ (fun z ↦ T⁻¹ • ∑ i : Fin m, ∑ j ∈ Finset.Ioi i,
      iteratedInteraction T (uTilde i t) (uTilde j t) •
        VectorField.lieBracket ℝ (b i) (b j) z) w :=
    (DifferentiableAt.fun_sum fun i _ ↦ h2_diff i).const_smul T⁻¹
  have heq : lieBracketAvgField b uBar uTilde T t = fun z ↦
      (∑ i : Fin m, uBar i t • b i z) +
        T⁻¹ • ∑ i : Fin m, ∑ j ∈ Finset.Ioi i,
          iteratedInteraction T (uTilde i t) (uTilde j t) •
            VectorField.lieBracket ℝ (b i) (b j) z :=
    rfl
  rw [heq, fderiv_fun_add hs1 hs2]
  refine (norm_add_le _ _).trans ?_
  have hBnd1 : ‖fderiv ℝ (fun z ↦ ∑ i : Fin m, uBar i t • b i z) w‖ ≤ (m : ℝ) * Mbar * B₁ := by
    rw [fderiv_fun_sum fun i _ ↦ h1_diff i]
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ i : Fin m, ‖fderiv ℝ (fun z ↦ uBar i t • b i z) w‖
          = ∑ i : Fin m, |uBar i t| * ‖fderiv ℝ (b i) w‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [fderiv_fun_const_smul (((hb i).of_le one_le_two).differentiable one_ne_zero w),
          norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ _i : Fin m, Mbar * B₁ :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul (huBar i) (hw₁ i) (norm_nonneg _) hMbar_nn
      _ = (m : ℝ) * Mbar * B₁ := by simp [mul_assoc]
  have hBnd_lb : ∀ i j : Fin m,
      ‖fderiv ℝ (fun z ↦ VectorField.lieBracket ℝ (b i) (b j) z) w‖ ≤ 2 * (B₂ * B₀ + B₁ ^ 2) := by
    intro i j
    have hdi := (hasFDerivAt_fderiv_apply_of_contDiff (hb i) ((hb j).of_le one_le_two) w)
    have hdj := (hasFDerivAt_fderiv_apply_of_contDiff (hb j) ((hb i).of_le one_le_two) w)
    have hsub : (fun z ↦ VectorField.lieBracket ℝ (b i) (b j) z) =
        fun z ↦ fderiv ℝ (b j) z (b i z) - fderiv ℝ (b i) z (b j z) :=
      funext fun z ↦ congr_fun VectorField.lieBracket_eq z
    rw [hsub, fderiv_fun_sub hdj.differentiableAt hdi.differentiableAt]
    have hnj : ‖fderiv ℝ (fun y ↦ fderiv ℝ (b j) y (b i y)) w‖ ≤ B₂ * B₀ + B₁ ^ 2 := by
      refine (norm_fderiv_fderiv_apply_le (hb j) ((hb i).of_le one_le_two) w).trans ?_
      have h1 : ‖fderiv ℝ (b j) w‖ * ‖fderiv ℝ (b i) w‖ ≤ B₁ ^ 2 := by
        rw [sq]
        exact mul_le_mul (hw₁ j) (hw₁ i) (norm_nonneg _) hB₁_nn
      have h2 : ‖fderiv ℝ (fderiv ℝ (b j)) w‖ * ‖b i w‖ ≤ B₂ * B₀ :=
        mul_le_mul (hw₂ j) (hw₀ i) (norm_nonneg _) hB₂_nn
      linarith
    have hni : ‖fderiv ℝ (fun y ↦ fderiv ℝ (b i) y (b j y)) w‖ ≤ B₂ * B₀ + B₁ ^ 2 := by
      refine (norm_fderiv_fderiv_apply_le (hb i) ((hb j).of_le one_le_two) w).trans ?_
      have h1 : ‖fderiv ℝ (b i) w‖ * ‖fderiv ℝ (b j) w‖ ≤ B₁ ^ 2 := by
        rw [sq]
        exact mul_le_mul (hw₁ i) (hw₁ j) (norm_nonneg _) hB₁_nn
      have h2 : ‖fderiv ℝ (fderiv ℝ (b i)) w‖ * ‖b j w‖ ≤ B₂ * B₀ :=
        mul_le_mul (hw₂ i) (hw₀ j) (norm_nonneg _) hB₂_nn
      linarith
    linarith [norm_sub_le (fderiv ℝ (fun y ↦ fderiv ℝ (b j) y (b i y)) w)
      (fderiv ℝ (fun y ↦ fderiv ℝ (b i) y (b j y)) w)]
  have hBnd2 :
      ‖fderiv ℝ (fun z ↦ T⁻¹ • ∑ i : Fin m, ∑ j ∈ Finset.Ioi i,
        iteratedInteraction T (uTilde i t) (uTilde j t) •
          VectorField.lieBracket ℝ (b i) (b j) z) w‖ ≤
        (m : ℝ) ^ 2 * Mnu * (B₂ * B₀ + B₁ ^ 2) := by
    rw [fderiv_fun_const_smul (DifferentiableAt.fun_sum fun i _ ↦ h2_diff i),
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hT),
      fderiv_fun_sum fun i _ ↦ h2_diff i]
    have hsum_le :
        ‖∑ i : Fin m, fderiv ℝ (fun z ↦ ∑ j ∈ Finset.Ioi i,
          iteratedInteraction T (uTilde i t) (uTilde j t) •
            VectorField.lieBracket ℝ (b i) (b j) z) w‖ ≤
          ∑ i : Fin m, ∑ j ∈ Finset.Ioi i,
            (T * Mnu) * (2 * (B₂ * B₀ + B₁ ^ 2)) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      have hfd_i :
          fderiv ℝ (fun z ↦ ∑ j ∈ Finset.Ioi i,
            iteratedInteraction T (uTilde i t) (uTilde j t) •
              VectorField.lieBracket ℝ (b i) (b j) z) w =
            ∑ j ∈ Finset.Ioi i,
              fderiv ℝ (fun z ↦ iteratedInteraction T (uTilde i t) (uTilde j t) •
                VectorField.lieBracket ℝ (b i) (b j) z) w :=
        fderiv_fun_sum fun j _ ↦
          (hlb_diff i j).const_smul (iteratedInteraction T (uTilde i t) (uTilde j t))
      rw [hfd_i]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [fderiv_fun_const_smul (hlb_diff i j), norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hnu i j) (hBnd_lb i j) (norm_nonneg _) (mul_nonneg hT.le hMnu_nn)
    have hcard : 2 * (∑ i : Fin m, (Finset.Ioi i).card : ℝ) ≤ (m : ℝ) ^ 2 := by
      have hcard_nat : 2 * ∑ i : Fin m, (Finset.Ioi i).card ≤ m * m := by
        have htot : (∑ i : Fin m, (Finset.Ioi i).card) +
            (∑ i : Fin m, (Finset.Iio i).card) + m = m * m := by
          have hs : ∑ i : Fin m, ((Finset.Ioi i).card + (Finset.Iio i).card + 1) =
              ∑ _i : Fin m, m := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hpart : (Finset.univ : Finset (Fin m)).card =
                (Finset.Ioi i).card + (Finset.Iio i).card + 1 := by
              have hdisj1 : Disjoint (Finset.Ioi i) (Finset.Iio i) :=
                Finset.disjoint_left.2 fun x hx1 hx2 ↦
                  lt_asymm (Finset.mem_Ioi.mp hx1) (Finset.mem_Iio.mp hx2)
              have hdisj2 : Disjoint (Finset.Ioi i ∪ Finset.Iio i) {i} :=
                Finset.disjoint_singleton_right.2 fun hx ↦ by
                  rcases Finset.mem_union.mp hx with h | h
                  · exact (Finset.mem_Ioi.mp h).ne' rfl
                  · exact (Finset.mem_Iio.mp h).ne rfl
              have huniv :
                  (Finset.univ : Finset (Fin m)) = (Finset.Ioi i ∪ Finset.Iio i) ∪ {i} := by
                ext j
                simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio,
                  Finset.mem_singleton, true_iff]
                rcases lt_trichotomy i j with h | h | h
                · exact Or.inl (Or.inl h)
                · exact Or.inr h.symm
                · exact Or.inl (Or.inr h)
              rw [huniv, Finset.card_union_of_disjoint hdisj2,
                Finset.card_union_of_disjoint hdisj1, Finset.card_singleton]
            simpa only [Finset.card_fin] using hpart.symm
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
            mul_one] at hs
          linarith
        have heq_sym : ∑ i : Fin m, (Finset.Ioi i).card = ∑ i : Fin m, (Finset.Iio i).card := by
          have h1 : (∑ i : Fin m, (Finset.Ioi i).card) =
              ∑ i : Fin m, ∑ j : Fin m, if i < j then 1 else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
              mul_one]
            congr 1; ext j; simp
          have h2 : (∑ i : Fin m, (Finset.Iio i).card) =
              ∑ i : Fin m, ∑ j : Fin m, if j < i then 1 else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
              mul_one]
            congr 1; ext j; simp
          rw [h1, h2, Finset.sum_comm]
        omega
      have hcast : 2 * (∑ i : Fin m, ((Finset.Ioi i).card : ℝ)) ≤ (m : ℝ) * (m : ℝ) := by
        exact_mod_cast hcard_nat
      simpa only [sq] using hcast
    have hconst : ∑ i : Fin m, ∑ _j ∈ Finset.Ioi i, (T * Mnu) * (2 * (B₂ * B₀ + B₁ ^ 2)) =
        (∑ i : Fin m, ((Finset.Ioi i).card : ℝ)) * ((T * Mnu) * (2 * (B₂ * B₀ + B₁ ^ 2))) := by
      trans ∑ i : Fin m, ((Finset.Ioi i).card : ℝ) * ((T * Mnu) * (2 * (B₂ * B₀ + B₁ ^ 2)))
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_const, nsmul_eq_mul]
      · rw [← Finset.sum_mul]
    have hnn_term : 0 ≤ Mnu * (B₂ * B₀ + B₁ ^ 2) :=
      mul_nonneg hMnu_nn (add_nonneg (mul_nonneg hB₂_nn hB₀_nn) (sq_nonneg B₁))
    calc
      T⁻¹ * ‖∑ i : Fin m, fderiv ℝ (fun z ↦ ∑ j ∈ Finset.Ioi i,
          iteratedInteraction T (uTilde i t) (uTilde j t) •
            VectorField.lieBracket ℝ (b i) (b j) z) w‖
          ≤ T⁻¹ * ((∑ i : Fin m, ((Finset.Ioi i).card : ℝ)) *
              ((T * Mnu) * (2 * (B₂ * B₀ + B₁ ^ 2)))) := by
        rw [← hconst]
        exact mul_le_mul_of_nonneg_left hsum_le (inv_pos.mpr hT).le
      _ = (T⁻¹ * T) * ((2 * ∑ i : Fin m, ((Finset.Ioi i).card : ℝ)) *
            (Mnu * (B₂ * B₀ + B₁ ^ 2))) := by ring
      _ = (2 * ∑ i : Fin m, ((Finset.Ioi i).card : ℝ)) * (Mnu * (B₂ * B₀ + B₁ ^ 2)) := by
        rw [inv_mul_cancel₀ hT.ne', one_mul]
      _ ≤ (m : ℝ) ^ 2 * (Mnu * (B₂ * B₀ + B₁ ^ 2)) :=
        mul_le_mul_of_nonneg_right hcard hnn_term
      _ = (m : ℝ) ^ 2 * Mnu * (B₂ * B₀ + B₁ ^ 2) := by ring
  exact add_le_add hBnd1 hBnd2

/-- Compact-tube derivative bounds for a finite collection of $C^2$ vector fields along a
continuous curve $z$ on $[0, t_f]$ ($t_f \ge 0$) in any real normed space $E$. -/
theorem exists_tube_bounds_of_contDiff {m : ℕ} (b : Fin m → E → E)
    (hb : ∀ i, ContDiff ℝ 2 (b i)) {z : ℝ → E} {tf : ℝ} (htf : 0 ≤ tf)
    (hz : ContinuousOn z (Set.Icc 0 tf)) :
    ∃ δ > 0, ∃ B₀ B₁ B₂ : ℝ, 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ 0 ≤ B₂ ∧
      ∀ s ∈ Set.Icc 0 tf, ∀ w ∈ Metric.closedBall (z s) δ, ∀ i : Fin m,
        ‖b i w‖ ≤ B₀ ∧ ‖fderiv ℝ (b i) w‖ ≤ B₁ ∧ ‖fderiv ℝ (fderiv ℝ (b i)) w‖ ≤ B₂ := by
  let K : Set E := z '' Set.Icc 0 tf
  have hK_compact : IsCompact K := isCompact_Icc.image_of_continuousOn hz
  have hK_ne : K.Nonempty := ⟨z 0, 0, Set.left_mem_Icc.mpr htf, rfl⟩
  have hcont₀ : ∀ i : Fin m, Continuous (b i) := fun i ↦ (hb i).continuous
  have hcont₁ : ∀ i : Fin m, Continuous (fderiv ℝ (b i)) := fun i ↦
    ((hb i).fderiv_right (m := 1) le_rfl).continuous
  have hloc : ∀ p : E, ∃ r > 0, ∀ w ∈ Metric.ball p (2 * r), ∀ i : Fin m,
      ‖b i w‖ ≤ ‖b i p‖ + 1 ∧ ‖fderiv ℝ (b i) w‖ ≤ ‖fderiv ℝ (b i) p‖ + 1 ∧
        ‖fderiv ℝ (fderiv ℝ (b i)) w‖ ≤ ‖fderiv ℝ (fderiv ℝ (b i)) p‖ + 1 := by
    intro p
    let φ : E → ℝ := fun w ↦
      ∑ i : Fin m, ‖b i w - b i p‖ +
        ∑ i : Fin m, ‖fderiv ℝ (b i) w - fderiv ℝ (b i) p‖ +
        ∑ i : Fin m, ‖fderiv ℝ (fderiv ℝ (b i)) w - fderiv ℝ (fderiv ℝ (b i)) p‖
    have hφ_cont : Continuous φ := by
      dsimp [φ]
      fun_prop
    have hφ_p : φ p = 0 := by simp [φ]
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp hφ_cont.continuousAt 1 zero_lt_one
    refine ⟨ρ / 2, half_pos hρ_pos, fun w hw i ↦ ?_⟩
    have hdist : dist w p < ρ := by
      rw [Metric.mem_ball, show 2 * (ρ / 2) = ρ by ring] at hw
      exact hw
    have hφ_lt : φ w < 1 := by
      have := hρ hdist
      rwa [hφ_p, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    have hs0 : ‖b i w - b i p‖ ≤ φ w := by
      have h1 : ‖b i w - b i p‖ ≤ ∑ j : Fin m, ‖b j w - b j p‖ :=
        Finset.single_le_sum (f := fun j : Fin m ↦ ‖b j w - b j p‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
      have h2 : 0 ≤ ∑ j : Fin m, ‖fderiv ℝ (b j) w - fderiv ℝ (b j) p‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      have h3 : 0 ≤ ∑ j : Fin m, ‖fderiv ℝ (fderiv ℝ (b j)) w - fderiv ℝ (fderiv ℝ (b j)) p‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      dsimp [φ]; linarith
    have hs1 : ‖fderiv ℝ (b i) w - fderiv ℝ (b i) p‖ ≤ φ w := by
      have h1 : 0 ≤ ∑ j : Fin m, ‖b j w - b j p‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      have h2 : ‖fderiv ℝ (b i) w - fderiv ℝ (b i) p‖ ≤
          ∑ j : Fin m, ‖fderiv ℝ (b j) w - fderiv ℝ (b j) p‖ :=
        Finset.single_le_sum (f := fun j : Fin m ↦ ‖fderiv ℝ (b j) w - fderiv ℝ (b j) p‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
      have h3 : 0 ≤ ∑ j : Fin m, ‖fderiv ℝ (fderiv ℝ (b j)) w - fderiv ℝ (fderiv ℝ (b j)) p‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      dsimp [φ]; linarith
    have hs2 : ‖fderiv ℝ (fderiv ℝ (b i)) w - fderiv ℝ (fderiv ℝ (b i)) p‖ ≤ φ w := by
      have h1 : 0 ≤ ∑ j : Fin m, ‖b j w - b j p‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      have h2 : 0 ≤ ∑ j : Fin m, ‖fderiv ℝ (b j) w - fderiv ℝ (b j) p‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      have h3 : ‖fderiv ℝ (fderiv ℝ (b i)) w - fderiv ℝ (fderiv ℝ (b i)) p‖ ≤
          ∑ j : Fin m, ‖fderiv ℝ (fderiv ℝ (b j)) w - fderiv ℝ (fderiv ℝ (b j)) p‖ :=
        Finset.single_le_sum
          (f := fun j : Fin m ↦ ‖fderiv ℝ (fderiv ℝ (b j)) w - fderiv ℝ (fderiv ℝ (b j)) p‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
      dsimp [φ]; linarith
    refine ⟨?_, ?_, ?_⟩
    · exact (norm_le_norm_sub_add (b i w) (b i p)).trans (by linarith)
    · exact (norm_le_norm_sub_add (fderiv ℝ (b i) w) (fderiv ℝ (b i) p)).trans (by linarith)
    · exact (norm_le_norm_sub_add (fderiv ℝ (fderiv ℝ (b i)) w)
        (fderiv ℝ (fderiv ℝ (b i)) p)).trans (by linarith)
  choose r hr_pos hr_bnd using hloc
  obtain ⟨t, ht_sub⟩ := hK_compact.elim_finite_subcover (fun p ↦ Metric.ball p (r p))
    (fun _ ↦ Metric.isOpen_ball) (fun p _ ↦ Set.mem_iUnion.mpr ⟨p, Metric.mem_ball_self (hr_pos p)⟩)
  have ht_ne : t.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨p₀, hp₀⟩ := hK_ne
    have hp₀' := ht_sub hp₀
    simp [hemp] at hp₀'
  let δ : ℝ := t.inf' ht_ne r
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff ht_ne).mpr fun p _ ↦ hr_pos p
  let f₀ : E → ℝ := fun p ↦ ∑ i : Fin m, (‖b i p‖ + 1)
  let f₁ : E → ℝ := fun p ↦ ∑ i : Fin m, (‖fderiv ℝ (b i) p‖ + 1)
  let f₂ : E → ℝ := fun p ↦ ∑ i : Fin m, (‖fderiv ℝ (fderiv ℝ (b i)) p‖ + 1)
  let B₀ : ℝ := t.sup' ht_ne f₀
  let B₁ : ℝ := t.sup' ht_ne f₁
  let B₂ : ℝ := t.sup' ht_ne f₂
  have hB₀_nn : 0 ≤ B₀ := by
    obtain ⟨p₀, hp₀⟩ := ht_ne
    exact le_trans (Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.le_sup' f₀ hp₀)
  have hB₁_nn : 0 ≤ B₁ := by
    obtain ⟨p₀, hp₀⟩ := ht_ne
    exact le_trans (Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.le_sup' f₁ hp₀)
  have hB₂_nn : 0 ≤ B₂ := by
    obtain ⟨p₀, hp₀⟩ := ht_ne
    exact le_trans (Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.le_sup' f₂ hp₀)
  refine ⟨δ, hδ_pos, B₀, B₁, B₂, hB₀_nn, hB₁_nn, hB₂_nn, fun s hs w hw i ↦ ?_⟩
  have hzs_K : z s ∈ K := ⟨s, hs, rfl⟩
  have hzs_cov := ht_sub hzs_K
  simp only [Set.mem_iUnion, exists_prop] at hzs_cov
  obtain ⟨p, hpt, hp_ball⟩ := hzs_cov
  have hδ_le : δ ≤ r p := Finset.inf'_le r hpt
  have hw_ball : w ∈ Metric.ball p (2 * r p) := by
    rw [Metric.mem_ball]
    calc
      dist w p ≤ dist w (z s) + dist (z s) p := dist_triangle w (z s) p
      _ < δ + r p :=
        add_lt_add_of_le_of_lt (Metric.mem_closedBall.mp hw) (Metric.mem_ball.mp hp_ball)
      _ ≤ 2 * r p := by linarith
  obtain ⟨h0, h1, h2⟩ := hr_bnd p w hw_ball i
  refine ⟨h0.trans ?_, h1.trans ?_, h2.trans ?_⟩
  · exact (Finset.single_le_sum (f := fun j : Fin m ↦ ‖b j p‖ + 1) (fun _ _ ↦ by positivity)
      (Finset.mem_univ i)).trans (Finset.le_sup' f₀ hpt)
  · exact (Finset.single_le_sum (f := fun j : Fin m ↦ ‖fderiv ℝ (b j) p‖ + 1)
      (fun _ _ ↦ by positivity) (Finset.mem_univ i)).trans (Finset.le_sup' f₁ hpt)
  · exact (Finset.single_le_sum (f := fun j : Fin m ↦ ‖fderiv ℝ (fderiv ℝ (b j)) p‖ + 1)
      (fun _ _ ↦ by positivity) (Finset.mem_univ i)).trans (Finset.le_sup' f₂ hpt)

end RegularityAndTubeBounds

end PaperLib.ODE
