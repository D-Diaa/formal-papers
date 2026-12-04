module

public import PaperLib.Analysis.Calculus.VectorCalculus.CrossProduct
public import PaperLib.Geometry.DifferentialGeometry.FrenetSerret
public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix
public import PaperLib.Geometry.DifferentialGeometry.RectifyingCurve
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Right Cylinders, Unit-Speed Base Projections, Angle Lifting, and Rectifying Curves

Euclidean and differential geometry of right cylinders over planar unit-speed base curves in
oriented Euclidean $3$-space `EuclideanSpace ℝ (Fin 3)` ($\mathbb{R}^3$):

1. **Right cylinders**: `InnerProductGeometry.cylinderParam`,
   `InnerProductGeometry.cylinderNormal`, `InnerProductGeometry.IsCylinderBaseOn`, planarity on
   preconnected sets (`InnerProductGeometry.IsCylinderBaseOn.planar_of_isPreconnected`), cylinder
   frames (`InnerProductGeometry.isRightHandedFrame3_cylinder`), and normal alignment
   (`InnerProductGeometry.cylinderNormal_eq_principalNormal`,
   `InnerProductGeometry.principalNormal_eq_cylinderNormal_or_neg`).
2. **Unit-speed base projection**: `InnerProductGeometry.exists_unitSpeed_base_projection`.
3. **Smooth angle lifting**: `InnerProductGeometry.exists_angle_of_sq_add_sq_eq_one`.
4. **Chen's (2003) rectifying-curve characterization**:
   `InnerProductGeometry.isRectifyingCurveOn_Ioo_iff_torsion_div_curvature_linear`.
5. **Planar curves of prescribed positive curvature**:
   `InnerProductGeometry.exists_planar_unit_curve_of_pos_curvature`.
-/

public section

open Set WithLp MeasureTheory intervalIntegral
open scoped ContDiff RealInnerProductSpace

namespace InnerProductGeometry

section RightCylinder

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Private calculus and translation helpers -/

private lemma contDiffOn_succ_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f g : ℝ → E} {U : Set ℝ} (hU : IsOpen U)
    (hfg : ∀ s ∈ U, HasDerivAt f (g s) s) (hg : ContDiffOn ℝ n g U) :
    ContDiffOn ℝ (n + 1) f U := fun s hs ↦
  (contDiffAt_succ_iff_hasFDerivAt.mpr
    ⟨fun t ↦ ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (g t),
      ⟨U, hU.mem_nhds hs, fun t ht ↦ (hfg t ht).hasFDerivAt⟩,
      ((ContinuousLinearMap.smulRightL ℝ ℝ E
        (ContinuousLinearMap.id ℝ ℝ)).contDiff.contDiffAt).comp s
        (hg.contDiffAt (hU.mem_nhds hs))⟩).contDiffWithinAt

private lemma contDiffAt_norm_of_ne_zero {n : ℕ∞ω} {f : ℝ → ℝ³} {t : ℝ}
    (hf : ContDiffAt ℝ n f t) (h0 : f t ≠ 0) : ContDiffAt ℝ n (fun s ↦ ‖f s‖) t := by
  have hpos : ⟪f t, f t⟫ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr h0)
  exact ((hf.inner ℝ hf).sqrt hpos).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
    dsimp only; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)])

private lemma integral_hasDerivAt_Ioo {a b s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ioo a b)) :
    ∀ s ∈ Ioo a b, HasDerivAt (fun x ↦ ∫ r in s₀..x, g r) (g s) s := fun s hs ↦
  integral_hasDerivAt_right
    (hg.mono fun _ hx ↦ by
      simp only [mem_uIcc] at hx
      rcases hx with h | h <;> exact ⟨by linarith [hs₀.1, hs.1], by linarith [hs₀.2,
        hs.2]⟩).intervalIntegrable
    (hg.stronglyMeasurableAtFilter isOpen_Ioo s hs) (hg.continuousAt (isOpen_Ioo.mem_nhds hs))

private lemma eq_of_hasDerivAt_zero_Ioo {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a b : ℝ} {f : ℝ → G} (hf : ∀ s ∈ Ioo a b, HasDerivAt f 0 s) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b) : f t₁ = f t₂ := by
  refine (convex_Ioo a b).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hf s hs).differentiableAt.differentiableWithinAt) (fun s hs ↦ ?_) ht₁ ht₂
  rw [fderivWithin_of_isOpen isOpen_Ioo hs]; ext; simp [(hf s hs).deriv]

private lemma norm_linComb_orthonormal {E₁ E₂ : ℝ³} (h1 : ‖E₁‖ = 1) (h2 : ‖E₂‖ = 1)
    (h12 : ⟪E₁, E₂⟫ = 0) {x y : ℝ} (hxy : x ^ 2 + y ^ 2 = 1) :
    ‖x • E₁ + y • E₂‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [← real_inner_self_eq_norm_sq, one_pow]
  have h11 : ⟪E₁, E₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h1, one_pow]
  have h22 : ⟪E₂, E₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h2, one_pow]
  have h21 : ⟪E₂, E₁⟫ = 0 := by rw [real_inner_comm, h12]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    h11, h12, h21, h22]
  linarith

private lemma deriv_sub_const_fn (α : ℝ → ℝ³) (p₀ : ℝ³) :
    deriv (fun s ↦ α s - p₀) = deriv α := by funext s; simp [sub_eq_add_neg]

private lemma frenet_sub_const (α : ℝ → ℝ³) (p₀ : ℝ³) (s : ℝ) :
    curveTangent (fun r ↦ α r - p₀) s = curveTangent α s ∧
      principalNormal (fun r ↦ α r - p₀) s = principalNormal α s ∧
      curveBinormal (fun r ↦ α r - p₀) s = curveBinormal α s ∧
      frenetCurvature (fun r ↦ α r - p₀) s = frenetCurvature α s ∧
      frenetTorsion (fun r ↦ α r - p₀) s = frenetTorsion α s := by
  have hd := deriv_sub_const_fn α p₀
  have hA : curveNormalAccel (fun r ↦ α r - p₀) = curveNormalAccel α := by
    funext r; simp only [curveNormalAccel_def, hd]
  have hN : principalNormal (fun r ↦ α r - p₀) = principalNormal α := by
    funext r; simp only [principalNormal_def, hA]
  have hB : curveBinormal (fun r ↦ α r - p₀) = curveBinormal α := by
    funext r; simp only [curveBinormal_def, curveTangent_def, hd, hN]
  refine ⟨by simp only [curveTangent_def, hd], congrFun hN s, congrFun hB s,
    by simp only [frenetCurvature_def, hd, hA], by simp only [frenetTorsion_def, hd, hN, hB]⟩

/-! ### 1. Right cylinder parametrization, normal field, and planar base curves -/

/-- Parametrization $X(t, z) = \beta(t) + z V$ of the right cylinder over $\beta$ along $V$. -/
def cylinderParam (β : ℝ → ℝ³) (V : ℝ³) (t z : ℝ) : ℝ³ := β t + z • V

/-- Definitional unfolding of `InnerProductGeometry.cylinderParam`. -/
theorem cylinderParam_def (β : ℝ → ℝ³) (V : ℝ³) :
    cylinderParam β V = fun t z ↦ β t + z • V := by rfl

/-- Pointwise evaluation of `InnerProductGeometry.cylinderParam`. -/
@[simp, grind =]
theorem cylinderParam_apply (β : ℝ → ℝ³) (V : ℝ³) (t z : ℝ) :
    cylinderParam β V t z = β t + z • V := by rfl

/-- Normal vector field $N_{\mathrm{cyl}}(t) = V \times \beta'(t)$ along the right cylinder. -/
noncomputable def cylinderNormal (β : ℝ → ℝ³) (V : ℝ³) (t : ℝ) : ℝ³ := cross3 V (deriv β t)

/-- Definitional unfolding of `InnerProductGeometry.cylinderNormal`. -/
theorem cylinderNormal_def (β : ℝ → ℝ³) (V : ℝ³) :
    cylinderNormal β V = fun t ↦ cross3 V (deriv β t) := by rfl

/-- Pointwise evaluation of `InnerProductGeometry.cylinderNormal`. -/
@[simp, grind =]
theorem cylinderNormal_apply (β : ℝ → ℝ³) (V : ℝ³) (t : ℝ) :
    cylinderNormal β V t = cross3 V (deriv β t) := by rfl

/-- At any unit-speed parameter $t$, the cylinder normal equals $V \times T_\beta(t)$. -/
theorem cylinderNormal_eq_cross3_curveTangent {β : ℝ → ℝ³} {V : ℝ³} {t : ℝ}
    (hunit : ‖deriv β t‖ = 1) :
    cylinderNormal β V t = cross3 V (curveTangent β t) := by
  rw [cylinderNormal_apply, curveTangent_def, hunit, inv_one, one_smul]

/-- A curve $\beta : \mathbb{R} \to \mathbb{R}^3$ and vector $V \in \mathbb{R}^3$ form a
unit-speed orthogonal cylinder base on $J \subseteq \mathbb{R}$ if $\|V\| = 1$, $\|\beta'(t)\| = 1$,
and $\langle \beta'(t), V \rangle = 0$ for all $t \in J$. -/
def IsCylinderBaseOn (β : ℝ → ℝ³) (V : ℝ³) (J : Set ℝ) : Prop :=
  ‖V‖ = 1 ∧ (∀ t ∈ J, ‖deriv β t‖ = 1) ∧ ∀ t ∈ J, ⟪deriv β t, V⟫ = 0

/-- Definitional unfolding of `InnerProductGeometry.IsCylinderBaseOn`. -/
theorem isCylinderBaseOn_def (β : ℝ → ℝ³) (V : ℝ³) (J : Set ℝ) :
    IsCylinderBaseOn β V J =
      (‖V‖ = 1 ∧ (∀ t ∈ J, ‖deriv β t‖ = 1) ∧ ∀ t ∈ J, ⟪deriv β t, V⟫ = 0) := by rfl

/-- Logical characterization of `InnerProductGeometry.IsCylinderBaseOn`. -/
theorem isCylinderBaseOn_iff {β : ℝ → ℝ³} {V : ℝ³} {J : Set ℝ} :
    IsCylinderBaseOn β V J ↔
      ‖V‖ = 1 ∧ (∀ t ∈ J, ‖deriv β t‖ = 1) ∧ ∀ t ∈ J, ⟪deriv β t, V⟫ = 0 := by rfl

namespace IsCylinderBaseOn

variable {β : ℝ → ℝ³} {V : ℝ³} {J : Set ℝ}

/-- Restriction of a cylinder base to a subset remains a cylinder base. -/
theorem mono {J₁ J₂ : Set ℝ} (hbase : IsCylinderBaseOn β V J₂) (hsub : J₁ ⊆ J₂) :
    IsCylinderBaseOn β V J₁ :=
  ⟨hbase.1, fun t ht ↦ hbase.2.1 t (hsub ht), fun t ht ↦ hbase.2.2 t (hsub ht)⟩

/-- The ruling vector $V$ of a cylinder base has unit norm. -/
theorem norm_axis (hbase : IsCylinderBaseOn β V J) : ‖V‖ = 1 := hbase.1

/-- The base curve $\beta$ has unit speed at every $t \in J$. -/
theorem norm_deriv (hbase : IsCylinderBaseOn β V J) {t : ℝ} (ht : t ∈ J) : ‖deriv β t‖ = 1 :=
  hbase.2.1 t ht

/-- The base curve $\beta$ is regular ($\beta'(t) \neq 0$) at every $t \in J$. -/
theorem deriv_ne_zero (hbase : IsCylinderBaseOn β V J) {t : ℝ} (ht : t ∈ J) : deriv β t ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [hbase.norm_deriv ht]; exact one_ne_zero)

/-- The base curve $\beta$ is differentiable at every $t \in J$. -/
theorem differentiableAt (hbase : IsCylinderBaseOn β V J) {t : ℝ} (ht : t ∈ J) :
    DifferentiableAt ℝ β t := by
  by_contra hnd; exact hbase.deriv_ne_zero ht (deriv_zero_of_not_differentiableAt hnd)

/-- The velocity $\beta'(t)$ is orthogonal to $V$ at every $t \in J$. -/
theorem inner_deriv_axis (hbase : IsCylinderBaseOn β V J) {t : ℝ} (ht : t ∈ J) :
    ⟪deriv β t, V⟫ = 0 := hbase.2.2 t ht

/-- Along a cylinder base, $T_\beta(t) = \beta'(t)$ at every $t \in J$. -/
theorem curveTangent_eq (hbase : IsCylinderBaseOn β V J) {t : ℝ} (ht : t ∈ J) :
    curveTangent β t = deriv β t := by
  rw [curveTangent_def, hbase.norm_deriv ht, inv_one, one_smul]

/-- If $(\beta, V)$ is a cylinder base on a preconnected set $J \subseteq \mathbb{R}$, then
$\beta(J)$ lies in a single affine plane orthogonal to $V$: $\exists c \in \mathbb{R}$ with
$\langle \beta(t), V \rangle = c$ for all $t \in J$. -/
theorem planar_of_isPreconnected (hbase : IsCylinderBaseOn β V J) (hJ : IsPreconnected J) :
    ∃ c : ℝ, ∀ t ∈ J, ⟪β t, V⟫ = c := by
  rcases J.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · exact ⟨0, fun _ h ↦ False.elim h⟩
  refine ⟨⟪β t₀, V⟫, fun t ht ↦ ?_⟩
  let g : ℝ → ℝ := fun s ↦ ⟪β s, V⟫
  have hg : ∀ s ∈ J, HasDerivAt g 0 s := fun s hs ↦ by
    simpa [g, hbase.inner_deriv_axis hs] using
      (hbase.differentiableAt hs).hasDerivAt.inner ℝ (hasDerivAt_const s V)
  have hIcc : ∀ {x y : ℝ}, x ∈ J → y ∈ J → x < y → g y = g x := fun {x y} hx hy hxy ↦ by
    have hsub : Icc x y ⊆ J := hJ.convex.ordConnected.out hx hy
    obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hxy
      (fun s hs ↦ (hg s (hsub hs)).continuousAt.continuousWithinAt)
      fun s hs ↦ hg s (hsub (Ioo_subset_Icc_self hs))
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hxy.ne'))
  rcases lt_trichotomy t t₀ with hlt | rfl | hgt
  · exact (hIcc ht ht₀ hlt).symm
  · rfl
  · exact hIcc ht₀ ht hgt

end IsCylinderBaseOn

/-- Along a cylinder base $(\beta, V)$ on $J$, $(V, T_\beta(t), N_{\mathrm{cyl}}(t))$ is a
right-handed orthonormal frame in $\mathbb{R}^3$ for every $t \in J$. -/
theorem isRightHandedFrame3_cylinder {β : ℝ → ℝ³} {V : ℝ³} {J : Set ℝ}
    (hbase : IsCylinderBaseOn β V J) {t : ℝ} (ht : t ∈ J) :
    IsRightHandedFrame3 V (curveTangent β t) (cylinderNormal β V t) := by
  rw [isRightHandedFrame3_def]
  refine ⟨hbase.norm_axis, norm_curveTangent (hbase.deriv_ne_zero ht), ?_, ?_⟩
  · rw [hbase.curveTangent_eq ht, real_inner_comm, hbase.inner_deriv_axis ht]
  · rw [cylinderNormal_apply, hbase.curveTangent_eq ht]

/-- Along a cylinder base $(\beta, V)$ on $J$, $(T_\beta(t), N_{\mathrm{cyl}}(t), V)$ is a
right-handed orthonormal frame in $\mathbb{R}^3$ for every $t \in J$. -/
theorem isRightHandedFrame3_cylinder_tangent {β : ℝ → ℝ³} {V : ℝ³} {J : Set ℝ}
    (hbase : IsCylinderBaseOn β V J) {t : ℝ} (ht : t ∈ J) :
    IsRightHandedFrame3 (curveTangent β t) (cylinderNormal β V t) V := by
  have hf := isRightHandedFrame3_cylinder hbase ht
  rw [isRightHandedFrame3_def]
  exact ⟨hf.norm_n, hf.norm_b, hf.inner_n_b, hf.cross3_n_b.symm⟩

/-- When $B_\beta(t) = V$ along a unit-speed curve $\beta$ with $\kappa_\beta(t) > 0$, the cylinder
normal $N_{\mathrm{cyl}}(t) = V \times \beta'(t)$ equals the principal normal $N_\beta(t)$. -/
theorem cylinderNormal_eq_principalNormal {β : ℝ → ℝ³} {V : ℝ³} {t : ℝ}
    (hunit : ‖deriv β t‖ = 1) (hκ : 0 < frenetCurvature β t)
    (hB : curveBinormal β t = V) :
    cylinderNormal β V t = principalNormal β t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  rw [cylinderNormal_apply, ← hB, show deriv β t = curveTangent β t by
    rw [curveTangent_def, hunit, inv_one, one_smul],
    (isRightHandedFrame3_frenetFrame hreg hacc).cross3_b_t]

/-- Along any $C^2$ cylinder base $(\beta, V)$ on a neighborhood $J$ of $t$ with
$\kappa_\beta(t) > 0$, $N_\beta(t) = N_{\mathrm{cyl}}(t)$ or $N_\beta(t) = -N_{\mathrm{cyl}}(t)$. -/
theorem principalNormal_eq_cylinderNormal_or_neg {β : ℝ → ℝ³} {V : ℝ³} {J : Set ℝ}
    (hbase : IsCylinderBaseOn β V J) {t : ℝ} (hJ : J ∈ nhds t)
    (hβ : ContDiffAt ℝ 2 β t) (hκ : 0 < frenetCurvature β t) :
    principalNormal β t = cylinderNormal β V t ∨
      principalNormal β t = -cylinderNormal β V t := by
  have ht : t ∈ J := mem_of_mem_nhds hJ
  obtain ⟨_, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hdd_eq : deriv (deriv β) t = frenetCurvature β t • principalNormal β t := by
    rw [← curveNormalAccel_of_unitSpeed hβ
        (Filter.eventually_of_mem hJ fun s hs ↦ hbase.norm_deriv hs),
      frenetCurvature_def, principalNormal_def, hbase.norm_deriv ht, one_pow, inv_one, one_mul,
      smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hacc), one_smul]
  have hdd_orth : ⟪deriv (deriv β) t, V⟫ = 0 := by
    have hin : HasDerivAt (fun s ↦ ⟪deriv β s, V⟫) ⟪deriv (deriv β) t, V⟫ t := by
      simpa using ((hβ.derivWithin (m := 1) (by norm_num)).differentiableAt
        one_ne_zero).hasDerivAt.inner ℝ (hasDerivAt_const t V)
    exact hin.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem hJ fun s hs ↦ hbase.inner_deriv_axis hs))
  have hNV : ⟪V, principalNormal β t⟫ = 0 := by
    rw [hdd_eq, real_inner_smul_left] at hdd_orth; rw [real_inner_comm]
    exact (mul_eq_zero.mp hdd_orth).resolve_left hκ.ne'
  have hrf := isRightHandedFrame3_cylinder hbase ht
  have hexp := hrf.eq_inner_smul_add (principalNormal β t)
  rw [hNV, zero_smul, zero_add, inner_curveTangent_principalNormal, zero_smul, zero_add] at hexp
  have hc_sq : ⟪cylinderNormal β V t, principalNormal β t⟫ ^ 2 = 1 := by
    have h1 : ‖principalNormal β t‖ ^ 2 = 1 := by rw [norm_principalNormal hacc, one_pow]
    rwa [hexp, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hrf.norm_b, one_pow, mul_one] at h1
  rcases sq_eq_one_iff.mp hc_sq with hc1 | hc1
  · left; rw [hexp, hc1, one_smul]
  · right; rw [hexp, hc1, neg_one_smul]

/-- Along any $C^2$ cylinder base $(\beta, V)$ on a neighborhood $J$ of $t$ with
$\kappa_\beta(t) > 0$, $B_\beta(t) = V$ or $B_\beta(t) = -V$. -/
theorem curveBinormal_eq_axis_or_neg {β : ℝ → ℝ³} {V : ℝ³} {J : Set ℝ}
    (hbase : IsCylinderBaseOn β V J) {t : ℝ} (hJ : J ∈ nhds t)
    (hβ : ContDiffAt ℝ 2 β t) (hκ : 0 < frenetCurvature β t) :
    curveBinormal β t = V ∨ curveBinormal β t = -V := by
  have hrf := isRightHandedFrame3_cylinder_tangent hbase (mem_of_mem_nhds hJ)
  rcases principalNormal_eq_cylinderNormal_or_neg hbase hJ hβ hκ with hN | hN
  · left; rw [curveBinormal_def, ← cross3_def, hN, hrf.cross3_t_n]
  · right; rw [curveBinormal_def, ← cross3_def, hN, cross3_neg_right, hrf.cross3_t_n]

/-! ### 2. Unit-speed base projection on open intervals -/

/-- Orthogonal projection and arc-length reparametrization onto $V^\perp$ for a unit-speed $C^n$
($n \ge 1$) curve $\alpha$ on $(a, b)$ ($a < b$) with $|\langle T_\alpha(s), V \rangle| < 1$. -/
theorem exists_unitSpeed_base_projection {α : ℝ → ℝ³} {V : ℝ³} {a b : ℝ} {n : ℕ}
    (hab : a < b) (hn : 1 ≤ n) (hα : ContDiffOn ℝ n α (Ioo a b))
    (hV1 : ‖V‖ = 1) (hunit : ∀ s ∈ Ioo a b, ‖deriv α s‖ = 1)
    (hlt : ∀ s ∈ Ioo a b, |⟪curveTangent α s, V⟫| < 1) :
    ∃ (β : ℝ → ℝ³) (J : Set ℝ) (t z : ℝ → ℝ),
      IsOpen J ∧ IsConnected J ∧ ContDiffOn ℝ n β J ∧ IsCylinderBaseOn β V J ∧
      ContDiffOn ℝ n t (Ioo a b) ∧ ContDiffOn ℝ n z (Ioo a b) ∧
      StrictMonoOn t (Ioo a b) ∧ t '' Ioo a b = J ∧
      (∀ s ∈ Ioo a b, α s = cylinderParam β V (t s) (z s)) ∧
      (∀ s ∈ Ioo a b, deriv t s = √(1 - ⟪curveTangent α s, V⟫ ^ 2)) ∧
      (∀ s ∈ Ioo a b, deriv z s = ⟪curveTangent α s, V⟫) := by
  have hopen : IsOpen (Ioo a b) := isOpen_Ioo
  let s₀ : ℝ := (a + b) / 2
  have hs₀ : s₀ ∈ Ioo a b := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
  have hT_eq : ∀ s ∈ Ioo a b, curveTangent α s = deriv α s := fun s hs ↦ by
    rw [curveTangent_def, hunit s hs, inv_one, one_smul]
  let z : ℝ → ℝ := fun s ↦ ⟪α s, V⟫
  let γ : ℝ → ℝ³ := fun s ↦ α s - z s • V
  let dγ : ℝ → ℝ³ := fun s ↦ deriv α s - ⟪deriv α s, V⟫ • V
  let μ : ℝ → ℝ := fun s ↦ ‖dγ s‖
  have hμ_sq : ∀ s ∈ Ioo a b, μ s ^ 2 = 1 - ⟪curveTangent α s, V⟫ ^ 2 := fun s hs ↦ by
    have hVsq : ⟪V, V⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hV1, one_pow]
    have hαsq : ⟪deriv α s, deriv α s⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, hunit s hs, one_pow]
    dsimp [μ, dγ]; rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm V (deriv α s), hVsq, hαsq, hT_eq s hs]
    ring
  have hsq_lt : ∀ s ∈ Ioo a b, ⟪curveTangent α s, V⟫ ^ 2 < 1 := fun s hs ↦ by
    rcases abs_lt.mp (hlt s hs) with ⟨h1, h2⟩; nlinarith
  have hμ_eq : ∀ s ∈ Ioo a b, μ s = √(1 - ⟪curveTangent α s, V⟫ ^ 2) := fun s hs ↦
    (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      (by rw [hμ_sq s hs, Real.sq_sqrt (sub_nonneg.mpr (hsq_lt s hs).le)])
  have hμ_pos : ∀ s ∈ Ioo a b, 0 < μ s := fun s hs ↦ by
    rw [hμ_eq s hs, Real.sqrt_pos, sub_pos]; exact hsq_lt s hs
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  have hα_at : ∀ s ∈ Ioo a b, ContDiffAt ℝ (k + 1) α s := fun s hs ↦
    hα.contDiffAt (hopen.mem_nhds hs)
  have hα_diff : ∀ s ∈ Ioo a b, DifferentiableAt ℝ α s := fun s hs ↦
    (hα_at s hs).differentiableAt (by exact_mod_cast Nat.succ_ne_zero k)
  have hdα_cd : ContDiffOn ℝ k (deriv α) (Ioo a b) := fun s hs ↦
    ((hα_at s hs).derivWithin (m := k) (by norm_cast)).contDiffWithinAt
  have hμ_cd : ContDiffOn ℝ k μ (Ioo a b) := fun s hs ↦
    (contDiffAt_norm_of_ne_zero
      ((hdα_cd.contDiffAt (hopen.mem_nhds hs)).sub
        (((hdα_cd.contDiffAt (hopen.mem_nhds hs)).inner ℝ (contDiffAt_const (c := V))).smul
          (contDiffAt_const (c := V))))
      (norm_pos_iff.mp (hμ_pos s hs))).contDiffWithinAt
  have hz_cd : ContDiffOn ℝ (k + 1) z (Ioo a b) := fun s hs ↦
    ((hα_at s hs).inner ℝ (contDiffAt_const (c := V))).contDiffWithinAt
  have hz_has : ∀ s ∈ Ioo a b, HasDerivAt z ⟪curveTangent α s, V⟫ s := fun s hs ↦ by
    simpa [z, hT_eq s hs] using (hα_diff s hs).hasDerivAt.inner ℝ (hasDerivAt_const s V)
  have hγ_cd : ContDiffOn ℝ (k + 1) γ (Ioo a b) := fun s hs ↦
    ((hα_at s hs).sub
      ((hz_cd.contDiffAt (hopen.mem_nhds hs)).smul (contDiffAt_const (c := V)))).contDiffWithinAt
  have hγ_has : ∀ s ∈ Ioo a b, HasDerivAt γ (dγ s) s := fun s hs ↦
    (hα_diff s hs).hasDerivAt.sub (((hz_has s hs).congr_deriv (by rw [hT_eq s hs])).smul_const V)
  let t : ℝ → ℝ := fun s ↦ ∫ r in s₀..s, μ r
  have ht_has : ∀ s ∈ Ioo a b, HasDerivAt t (μ s) s :=
    integral_hasDerivAt_Ioo hs₀ hμ_cd.continuousOn
  have ht_cd : ContDiffOn ℝ (k + 1) t (Ioo a b) :=
    contDiffOn_succ_of_hasDerivAt hopen ht_has hμ_cd
  have ht_cont : ContinuousOn t (Ioo a b) := fun s hs ↦
    (ht_has s hs).differentiableAt.continuousAt.continuousWithinAt
  have ht_mono : StrictMonoOn t (Ioo a b) :=
    strictMonoOn_of_deriv_pos (convex_Ioo a b) ht_cont fun s hs ↦ by
      rw [interior_Ioo] at hs; rw [(ht_has s hs).deriv]; exact hμ_pos s hs
  let J : Set ℝ := t '' Ioo a b
  have hJ_conn : IsConnected J := ⟨⟨t s₀, s₀, hs₀, rfl⟩, isPreconnected_Ioo.image t ht_cont⟩
  have hJ_open : IsOpen J := by
    rw [isOpen_iff_mem_nhds]; rintro y ⟨s, hs, rfl⟩
    have hs₁ : (a + s) / 2 ∈ Ioo a b := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hs₂ : (s + b) / 2 ∈ Ioo a b := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hsub : Icc ((a + s) / 2) ((s + b) / 2) ⊆ Ioo a b := fun _ hx ↦
      ⟨lt_of_lt_of_le hs₁.1 hx.1, lt_of_le_of_lt hx.2 hs₂.2⟩
    refine Filter.mem_of_superset (Ioo_mem_nhds (ht_mono hs₁ hs (by linarith [hs.1]))
      (ht_mono hs hs₂ (by linarith [hs.2]))) fun w ⟨hw₁, hw₂⟩ ↦ ?_
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc (by linarith [hs.1, hs.2])
      (ht_cont.mono hsub) ⟨hw₁.le, hw₂.le⟩
    exact ⟨x, hsub hx, rfl⟩
  let tInv : ℝ → ℝ := Function.invFunOn t (Ioo a b)
  have htInv_left : ∀ s ∈ Ioo a b, tInv (t s) = s := fun s hs ↦
    ht_mono.injOn.leftInvOn_invFunOn hs
  have htInv_mem : ∀ y ∈ J, tInv y ∈ Ioo a b := by
    rintro y ⟨s, hs, rfl⟩; rw [htInv_left s hs]; exact hs
  have htInv_cont : ContinuousOn tInv J := by
    rw [continuousOn_iff_continuous_domRestrict, Metric.continuous_iff]
    rintro ⟨y, s, hs, rfl⟩ ε hε
    obtain ⟨δ, _, hs_sub⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hs)
    set η₀ := min (δ / 2) (ε / 2)
    have hη₀ : 0 < η₀ := lt_min (by linarith) (by linarith)
    have hη_le : η₀ < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hs₁ : s - η₀ ∈ Ioo a b := hs_sub (by simp [abs_of_pos hη₀, hη_le])
    have hs₂ : s + η₀ ∈ Ioo a b := hs_sub (by simp [abs_of_pos hη₀, hη_le])
    obtain ⟨η, hη, hη_sub⟩ := Metric.mem_nhds_iff.mp
      (isOpen_Ioo.mem_nhds ⟨ht_mono hs₁ hs (by linarith), ht_mono hs hs₂ (by linarith)⟩)
    refine ⟨η, hη, ?_⟩
    rintro ⟨w, r, hr, rfl⟩ hdist
    have hw := hη_sub hdist
    simp only [Set.domRestrict_apply, Real.dist_eq, htInv_left s hs, htInv_left r hr, abs_lt]
    exact ⟨by linarith [(ht_mono.lt_iff_lt hs₁ hr).mp hw.1, min_le_right (δ / 2) (ε / 2)],
      by linarith [(ht_mono.lt_iff_lt hr hs₂).mp hw.2, min_le_right (δ / 2) (ε / 2)]⟩
  have htInv_has : ∀ y ∈ J, HasDerivAt tInv (μ (tInv y))⁻¹ y := by
    rintro y ⟨s, hs, rfl⟩
    exact (by rw [htInv_left s hs]; exact ht_has s hs :
        HasDerivAt t (μ (tInv (t s))) (tInv (t s))).of_local_left_inverse
      (htInv_cont.continuousAt (hJ_open.mem_nhds ⟨s, hs, rfl⟩))
      (by rw [htInv_left s hs]; exact (hμ_pos s hs).ne')
      (Filter.eventually_of_mem (hJ_open.mem_nhds ⟨s, hs, rfl⟩)
        fun w ⟨r, hr, hwr⟩ ↦ by rw [← hwr, htInv_left r hr])
  have htInv_le : ∀ m : ℕ, m ≤ k + 1 → ContDiffOn ℝ m tInv J := by
    intro m; induction m with
    | zero => intro _; exact contDiffOn_zero.mpr htInv_cont
    | succ m ih =>
      intro hm; have hm_le : m ≤ k := Nat.succ_le_succ_iff.mp hm
      exact contDiffOn_succ_of_hasDerivAt hJ_open htInv_has fun y hy ↦
        ((((hμ_cd.of_le (by exact_mod_cast hm_le)).contDiffAt
          (hopen.mem_nhds (htInv_mem y hy))).comp y
          ((ih (Nat.le_trans hm_le (Nat.le_succ k))).contDiffAt (hJ_open.mem_nhds hy))).inv
          (hμ_pos _ (htInv_mem y hy)).ne').contDiffWithinAt
  let β : ℝ → ℝ³ := fun τ ↦ γ (tInv τ)
  have hβ_cd : ContDiffOn ℝ (k + 1) β J := fun τ hτ ↦
    ((hγ_cd.contDiffAt (hopen.mem_nhds (htInv_mem τ hτ))).comp τ
      ((htInv_le (k + 1) le_rfl).contDiffAt (hJ_open.mem_nhds hτ))).contDiffWithinAt
  have hβ_has : ∀ τ ∈ J, HasDerivAt β ((μ (tInv τ))⁻¹ • dγ (tInv τ)) τ := fun τ hτ ↦
    (hγ_has (tInv τ) (htInv_mem τ hτ)).scomp τ (htInv_has τ hτ)
  have hbase : IsCylinderBaseOn β V J := by
    rw [isCylinderBaseOn_iff]
    refine ⟨hV1, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
    · rw [(hβ_has τ hτ).deriv, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos (hμ_pos _ (htInv_mem τ hτ))]
      exact inv_mul_cancel₀ (hμ_pos _ (htInv_mem τ hτ)).ne'
    · rw [(hβ_has τ hτ).deriv, real_inner_smul_left]; dsimp [dγ]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hV1, one_pow,
        mul_one, sub_self, mul_zero]
  refine ⟨β, J, t, z, hJ_open, hJ_conn, hβ_cd, hbase, ht_cd, hz_cd, ht_mono, rfl,
    fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ (hz_has s hs).deriv⟩
  · rw [cylinderParam_apply]; dsimp [β, γ]; rw [htInv_left s hs, sub_add_cancel]
  · rw [(ht_has s hs).deriv, hμ_eq s hs]

/-! ### 3. Smooth angle lifting on open intervals -/

/-- Smooth angle lifting: if $f, g : \mathbb{R} \to \mathbb{R}$ are $C^n$ ($n \ge 1$) on $(a, b)$
with $f(s)^2 + g(s)^2 = 1$, there exists $C^n$ $\theta$ on $(a, b)$ with $f = \cos\theta$,
$g = \sin\theta$, and $\theta' = f g' - g f'$. -/
theorem exists_angle_of_sq_add_sq_eq_one {a b : ℝ} {n : ℕ} (hn : 1 ≤ n)
    {f g : ℝ → ℝ} (hf : ContDiffOn ℝ n f (Ioo a b)) (hg : ContDiffOn ℝ n g (Ioo a b))
    (hunit : ∀ s ∈ Ioo a b, f s ^ 2 + g s ^ 2 = 1) :
    ∃ θ : ℝ → ℝ, ContDiffOn ℝ n θ (Ioo a b) ∧ DifferentiableOn ℝ θ (Ioo a b) ∧
      (∀ s ∈ Ioo a b, f s = Real.cos (θ s)) ∧
      (∀ s ∈ Ioo a b, g s = Real.sin (θ s)) ∧
      (∀ s ∈ Ioo a b, HasDerivAt θ (f s * deriv g s - g s * deriv f s) s) := by
  by_cases hab : a < b
  · have hopen : IsOpen (Ioo a b) := isOpen_Ioo
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
    have hf_at : ∀ s ∈ Ioo a b, ContDiffAt ℝ (k + 1) f s :=
      fun s hs ↦ hf.contDiffAt (hopen.mem_nhds hs)
    have hg_at : ∀ s ∈ Ioo a b, ContDiffAt ℝ (k + 1) g s :=
      fun s hs ↦ hg.contDiffAt (hopen.mem_nhds hs)
    have hf_diff : ∀ s ∈ Ioo a b, DifferentiableAt ℝ f s :=
      fun s hs ↦ (hf_at s hs).differentiableAt (by exact_mod_cast Nat.succ_ne_zero k)
    have hg_diff : ∀ s ∈ Ioo a b, DifferentiableAt ℝ g s :=
      fun s hs ↦ (hg_at s hs).differentiableAt (by exact_mod_cast Nat.succ_ne_zero k)
    have hdf_cd : ContDiffOn ℝ k (deriv f) (Ioo a b) := fun s hs ↦
      ((hf_at s hs).derivWithin (m := k) (by norm_cast)).contDiffWithinAt
    have hdg_cd : ContDiffOn ℝ k (deriv g) (Ioo a b) := fun s hs ↦
      ((hg_at s hs).derivWithin (m := k) (by norm_cast)).contDiffWithinAt
    let s₀ : ℝ := (a + b) / 2
    have hs₀ : s₀ ∈ Ioo a b := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
    have h0_unit : f s₀ ^ 2 + g s₀ ^ 2 = 1 := hunit s₀ hs₀
    have hf0_bounds : -1 ≤ f s₀ ∧ f s₀ ≤ 1 :=
      ⟨by nlinarith [sq_nonneg (g s₀), h0_unit], by nlinarith [sq_nonneg (g s₀), h0_unit]⟩
    let θ₀ : ℝ := if 0 ≤ g s₀ then Real.arccos (f s₀) else -Real.arccos (f s₀)
    have hcos0 : Real.cos θ₀ = f s₀ := by
      dsimp [θ₀]; split_ifs <;> simp [Real.cos_arccos hf0_bounds.1 hf0_bounds.2]
    have hsin0 : Real.sin θ₀ = g s₀ := by
      have hg_sq : 1 - f s₀ ^ 2 = g s₀ ^ 2 := by linarith
      dsimp [θ₀]; split_ifs with hg0
      · simp [Real.sin_arccos, hg_sq, Real.sqrt_sq hg0]
      · push Not at hg0
        rw [Real.sin_neg, Real.sin_arccos, hg_sq, Real.sqrt_sq_eq_abs (g s₀), abs_of_neg hg0,
          neg_neg]
    let dθ : ℝ → ℝ := fun r ↦ f r * deriv g r - g r * deriv f r
    have hdθ_cd : ContDiffOn ℝ k dθ (Ioo a b) := fun s hs ↦
      (((hf_at s hs).of_le (by exact_mod_cast Nat.le_succ k)).mul
          (hdg_cd.contDiffAt (hopen.mem_nhds hs))).sub
        (((hg_at s hs).of_le (by exact_mod_cast Nat.le_succ k)).mul
          (hdf_cd.contDiffAt (hopen.mem_nhds hs))) |>.contDiffWithinAt
    let θ : ℝ → ℝ := fun s ↦ θ₀ + ∫ r in s₀..s, dθ r
    have hθ_deriv : ∀ s ∈ Ioo a b, HasDerivAt θ (dθ s) s := fun s hs ↦ by
      simpa [θ] using (integral_hasDerivAt_Ioo hs₀ hdθ_cd.continuousOn s hs).const_add θ₀
    have hθ_cd : ContDiffOn ℝ (k + 1) θ (Ioo a b) :=
      contDiffOn_succ_of_hasDerivAt hopen hθ_deriv hdθ_cd
    have hθ_diff : DifferentiableOn ℝ θ (Ioo a b) :=
      fun s hs ↦ (hθ_deriv s hs).differentiableAt.differentiableWithinAt
    have hfg_orth : ∀ s ∈ Ioo a b, f s * deriv f s + g s * deriv g s = 0 := fun s hs ↦ by
      have hf_s := (hf_diff s hs).hasDerivAt; have hg_s := (hg_diff s hs).hasDerivAt
      have heq : ((f * f + g * g : ℝ → ℝ)) =ᶠ[nhds s] fun _ ↦ (1 : ℝ) :=
        Filter.eventually_of_mem (hopen.mem_nhds hs) fun r hr ↦ by simpa [sq] using hunit r hr
      linarith [((hf_s.mul hf_s).add (hg_s.mul hg_s)).unique
        ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq heq)]
    let err : ℝ → ℝ := fun s ↦
      (f s - Real.cos (θ s)) * (f s - Real.cos (θ s)) +
        (g s - Real.sin (θ s)) * (g s - Real.sin (θ s))
    have herr_deriv : ∀ s ∈ Ioo a b, HasDerivAt err 0 s := fun s hs ↦ by
      have hf_s := (hf_diff s hs).hasDerivAt; have hg_s := (hg_diff s hs).hasDerivAt
      have hcos_s := (Real.hasDerivAt_cos (θ s)).comp s (hθ_deriv s hs)
      have hsin_s := (Real.hasDerivAt_sin (θ s)).comp s (hθ_deriv s hs)
      refine ((((hf_s.sub hcos_s).mul (hf_s.sub hcos_s)).add
        ((hg_s.sub hsin_s).mul (hg_s.sub hsin_s))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r ↦ by simp [err])).congr_deriv ?_
      have hu1 := hunit s hs; have ho1 := hfg_orth s hs
      dsimp only [dθ, Pi.sub_apply, Function.comp_apply]
      linear_combination 2 * (1 - Real.cos (θ s) * f s - Real.sin (θ s) * g s) * ho1 +
        2 * (Real.cos (θ s) * deriv f s + Real.sin (θ s) * deriv g s) * hu1
    have herr_zero : ∀ s ∈ Ioo a b, err s = 0 := fun s hs ↦ by
      rw [eq_of_hasDerivAt_zero_Ioo herr_deriv hs hs₀]
      dsimp [err, θ]; rw [integral_same, add_zero, hcos0, hsin0]; ring
    refine ⟨θ, hθ_cd, hθ_diff, fun s hs ↦ ?_, fun s hs ↦ ?_, hθ_deriv⟩
    · have h0 := herr_zero s hs; dsimp [err] at h0
      linarith [sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (g s - Real.sin (θ s))] :
        (f s - Real.cos (θ s)) ^ 2 = 0)]
    · have h0 := herr_zero s hs; dsimp [err] at h0
      linarith [sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (f s - Real.cos (θ s))] :
        (g s - Real.sin (θ s)) ^ 2 = 0)]
  · rw [Ioo_eq_empty hab]
    exact ⟨fun _ ↦ 0, contDiffOn_const, differentiableOn_const (0 : ℝ),
      fun _ h ↦ False.elim h, fun _ h ↦ False.elim h, fun _ h ↦ False.elim h⟩

/-! ### 4. Chen's torsion-to-curvature characterization of rectifying curves -/

/-- Forward implication of Chen's (2003) characterization: if $\alpha$ is a $C^3$ unit-speed
Frenet rectifying curve on $(a, b)$, then $\tau_\alpha(s) / \kappa_\alpha(s) = c_1 s + c_2$
with $c_1 \neq 0$ on $(a, b)$. -/
theorem torsion_div_curvature_linear_of_isRectifyingCurveOn_Ioo
    {α : ℝ → ℝ³} {a b : ℝ} (hα : ContDiffOn ℝ 3 α (Ioo a b))
    (hfrenet : IsFrenetCurveOn α (Ioo a b))
    (hrect : IsRectifyingCurveOn α (Ioo a b)) :
    ∃ c₁ c₂ : ℝ, c₁ ≠ 0 ∧
      ∀ s ∈ Ioo a b, frenetTorsion α s / frenetCurvature α s = c₁ * s + c₂ := by
  by_cases hab : a < b
  · have hopen : IsOpen (Ioo a b) := isOpen_Ioo
    let s₀ : ℝ := (a + b) / 2
    have hs₀ : s₀ ∈ Ioo a b := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
    have hnorm : ∀ s ∈ Ioo a b, ⟪α s, principalNormal α s⟫ = 0 :=
      (isRectifyingCurveOn_iff_inner_principalNormal_eq_zero
        (fun s hs ↦ hfrenet.deriv_ne_zero hs)
        (fun s hs ↦ hfrenet.curveNormalAccel_ne_zero hs)).mp hrect
    have hα_cd : ∀ s ∈ Ioo a b, ContDiffAt ℝ 3 α s := fun s hs ↦ hα.contDiffAt (hopen.mem_nhds hs)
    have hα_at : ∀ s ∈ Ioo a b, HasDerivAt α (curveTangent α s) s := fun s hs ↦ by
      have h1 := ((hα_cd s hs).differentiableAt (by norm_num)).hasDerivAt
      rwa [show deriv α s = curveTangent α s by
        rw [curveTangent_def, hfrenet.norm_deriv hs, inv_one, one_smul]] at h1
    let lam : ℝ → ℝ := fun s ↦ ⟪α s, curveTangent α s⟫ - s
    have hlam_const : ∀ s ∈ Ioo a b, lam s = lam s₀ := fun s hs ↦
      eq_of_hasDerivAt_zero_Ioo (fun r hr ↦ by
        refine (((hα_at r hr).inner ℝ (hasDerivAt_curveTangent
          ((hα_cd r hr).of_le (by norm_num)) (hfrenet.deriv_ne_zero hr))).sub
          (hasDerivAt_id' r)).congr_deriv ?_
        rw [hfrenet.norm_deriv hr, one_mul, real_inner_smul_right, hnorm r hr, mul_zero,
          real_inner_self_eq_norm_sq, norm_curveTangent (hfrenet.deriv_ne_zero hr), one_pow,
          zero_add, sub_self]) hs hs₀
    let mu : ℝ → ℝ := fun s ↦ ⟪α s, curveBinormal α s⟫
    have hmu_const : ∀ s ∈ Ioo a b, mu s = mu s₀ := fun s hs ↦
      eq_of_hasDerivAt_zero_Ioo (fun r hr ↦ by
        refine ((hα_at r hr).inner ℝ (hasDerivAt_curveBinormal (hα_cd r hr)
          (hfrenet.deriv_ne_zero hr) (hfrenet.curveNormalAccel_ne_zero hr))).congr_deriv ?_
        rw [real_inner_smul_right, hnorm r hr, mul_zero, inner_curveTangent_curveBinormal,
          add_zero]) hs hs₀
    have hrel : ∀ s ∈ Ioo a b,
        -frenetCurvature α s * (s + lam s₀) + frenetTorsion α s * mu s₀ = 0 := fun s hs ↦ by
      have hin : HasDerivAt (fun r ↦ ⟪α r, principalNormal α r⟫)
          (-frenetCurvature α s * ⟪α s, curveTangent α s⟫ +
            frenetTorsion α s * ⟪α s, curveBinormal α s⟫) s := by
        refine ((hα_at s hs).inner ℝ (hasDerivAt_principalNormal (hα_cd s hs)
          (hfrenet.deriv_ne_zero hs) (hfrenet.curveNormalAccel_ne_zero hs))).congr_deriv ?_
        rw [hfrenet.norm_deriv hs, one_mul, one_mul, inner_add_right, real_inner_smul_right,
          real_inner_smul_right, inner_curveTangent_principalNormal]; ring
      have h0 := hin.unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hopen.mem_nhds hs) hnorm))
      rwa [show ⟪α s, curveTangent α s⟫ = s + lam s₀ by
          have := hlam_const s hs; dsimp [lam] at *; linarith,
        show ⟪α s, curveBinormal α s⟫ = mu s₀ from hmu_const s hs] at h0
    have hmu0_ne : mu s₀ ≠ 0 := fun h0 ↦ by
      let s₁ : ℝ := (a + 2 * b) / 3
      have hs₁ : s₁ ∈ Ioo a b := ⟨by dsimp [s₁]; linarith, by dsimp [s₁]; linarith⟩
      have hr0 := hrel s₀ hs₀; have hr1 := hrel s₁ hs₁
      rw [h0, mul_zero, add_zero, neg_mul, neg_eq_zero] at hr0 hr1
      have h1 := (mul_eq_zero.mp hr0).resolve_left (hfrenet.frenetCurvature_pos hs₀).ne'
      have h2 := (mul_eq_zero.mp hr1).resolve_left (hfrenet.frenetCurvature_pos hs₁).ne'
      dsimp [s₀, s₁] at h1 h2; linarith
    refine ⟨(mu s₀)⁻¹, lam s₀ * (mu s₀)⁻¹, inv_ne_zero hmu0_ne, fun s hs ↦ ?_⟩
    have hκ_ne := (hfrenet.frenetCurvature_pos hs).ne'
    have hτ : frenetTorsion α s = frenetCurvature α s * (s + lam s₀) / mu s₀ :=
      eq_div_of_mul_eq hmu0_ne (by linarith [hrel s hs])
    rw [hτ]; field_simp [hκ_ne, hmu0_ne]
  · rw [Ioo_eq_empty hab]; exact ⟨1, 0, one_ne_zero, fun _ h ↦ False.elim h⟩

private lemma isRectifyingCurveOn_sub_of_torsion_div_curvature_linear
    {α : ℝ → ℝ³} {a b c₁ c₂ : ℝ} (hab : a < b) (hα : ContDiffOn ℝ 3 α (Ioo a b))
    (hfrenet : IsFrenetCurveOn α (Ioo a b)) (hc₁ : c₁ ≠ 0)
    (hratio : ∀ s ∈ Ioo a b, frenetTorsion α s / frenetCurvature α s = c₁ * s + c₂) :
    ∃ p₀ : ℝ³, IsRectifyingCurveOn (fun s ↦ α s - p₀) (Ioo a b) := by
  have hopen : IsOpen (Ioo a b) := isOpen_Ioo
  let s₀ : ℝ := (a + b) / 2
  let p₀ : ℝ³ := α s₀ - (s₀ + c₂ / c₁) • curveTangent α s₀ - c₁⁻¹ • curveBinormal α s₀
  refine ⟨p₀, ?_⟩
  have hs₀ : s₀ ∈ Ioo a b := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
  let q : ℝ → ℝ³ := fun s ↦ α s - (s + c₂ / c₁) • curveTangent α s - c₁⁻¹ • curveBinormal α s
  have hq_has : ∀ s ∈ Ioo a b, HasDerivAt q 0 s := fun s hs ↦ by
    have hα_cd := hα.contDiffAt (hopen.mem_nhds hs)
    refine (((hα_cd.differentiableAt (by norm_num)).hasDerivAt.sub
      (((hasDerivAt_id' s).add_const (c₂ / c₁)).smul (hasDerivAt_curveTangent
        (hα_cd.of_le (by norm_num)) (hfrenet.deriv_ne_zero hs)))).sub
      ((hasDerivAt_curveBinormal hα_cd (hfrenet.deriv_ne_zero hs)
        (hfrenet.curveNormalAccel_ne_zero hs)).const_smul c₁⁻¹)).congr_deriv ?_
    have hnorm1 : ‖deriv α s‖ = 1 := hfrenet.norm_deriv hs
    rw [hnorm1, one_mul, one_mul, show deriv α s = curveTangent α s by
      rw [curveTangent_def, hnorm1, inv_one, one_smul], one_smul,
      (div_eq_iff (hfrenet.frenetCurvature_pos hs).ne').mp (hratio s hs)]
    have hcoeff : -((s + c₂ / c₁) * frenetCurvature α s) +
        c₁⁻¹ * ((c₁ * s + c₂) * frenetCurvature α s) = 0 := by field_simp [hc₁]; ring
    rw [show curveTangent α s -
        ((s + c₂ / c₁) • (frenetCurvature α s • principalNormal α s) + curveTangent α s) -
        c₁⁻¹ • (-((c₁ * s + c₂) * frenetCurvature α s) • principalNormal α s) =
      (-((s + c₂ / c₁) * frenetCurvature α s) +
        c₁⁻¹ * ((c₁ * s + c₂) * frenetCurvature α s)) • principalNormal α s by module,
      hcoeff, zero_smul]
  rw [isRectifyingCurveOn_iff]; intro s hs
  refine ⟨s + c₂ / c₁, c₁⁻¹, ?_⟩
  rw [(frenet_sub_const α p₀ s).1, (frenet_sub_const α p₀ s).2.2.1]
  have hqs : q s = p₀ := eq_of_hasDerivAt_zero_Ioo hq_has hs hs₀
  dsimp only [q] at hqs; rw [← hqs]; module

/-- **Chen's (2003) characterization of rectifying curves**: a $C^3$ unit-speed Frenet curve
$\alpha : \mathbb{R} \to \mathbb{R}^3$ on $(a, b)$ is rectifying up to ambient translation if
and only if $\tau_\alpha(s) / \kappa_\alpha(s) = c_1 s + c_2$ with $c_1 \neq 0$ on $(a, b)$. -/
theorem isRectifyingCurveOn_Ioo_iff_torsion_div_curvature_linear
    {α : ℝ → ℝ³} {a b : ℝ} (hα : ContDiffOn ℝ 3 α (Ioo a b))
    (hfrenet : IsFrenetCurveOn α (Ioo a b)) :
    (∃ p₀ : ℝ³, IsRectifyingCurveOn (fun s ↦ α s - p₀) (Ioo a b)) ↔
      ∃ c₁ c₂ : ℝ, c₁ ≠ 0 ∧
        ∀ s ∈ Ioo a b, frenetTorsion α s / frenetCurvature α s = c₁ * s + c₂ := by
  refine ⟨fun ⟨p₀, hrect⟩ ↦ ?_, fun ⟨c₁, c₂, hc₁, hratio⟩ ↦ ?_⟩
  · have hα' : ContDiffOn ℝ 3 (fun s ↦ α s - p₀) (Ioo a b) :=
      hα.sub (contDiffOn_const (c := p₀))
    have hfrenet' : IsFrenetCurveOn (fun s ↦ α s - p₀) (Ioo a b) := by
      rw [isFrenetCurveOn_iff]; intro s hs
      have hA : curveNormalAccel (fun r ↦ α r - p₀) s = curveNormalAccel α s := by
        simp only [curveNormalAccel_def, deriv_sub_const_fn]
      rw [deriv_sub_const_fn, hA]; exact hfrenet s hs
    obtain ⟨c₁, c₂, hc₁, hratio⟩ :=
      torsion_div_curvature_linear_of_isRectifyingCurveOn_Ioo hα' hfrenet' hrect
    exact ⟨c₁, c₂, hc₁, fun s hs ↦ by
      simpa only [(frenet_sub_const α p₀ s).2.2.2.1,
        (frenet_sub_const α p₀ s).2.2.2.2] using hratio s hs⟩
  · by_cases hab : a < b
    · exact isRectifyingCurveOn_sub_of_torsion_div_curvature_linear hab hα hfrenet hc₁ hratio
    · rw [Ioo_eq_empty hab]; exact ⟨0, fun _ h ↦ False.elim h⟩

/-! ### 5. Planar unit-speed curves of prescribed positive curvature -/

/-- Every unit vector $V \in \mathbb{R}^3$ extends to a right-handed orthonormal frame
$(E_1, E_2, V)$. -/
theorem exists_rightHandedFrame3_of_norm_eq_one {V : ℝ³} (hV : ‖V‖ = 1) :
    ∃ E₁ E₂ : ℝ³, IsRightHandedFrame3 E₁ E₂ V := by
  have hex : ∃ i : Fin 3, cross3 V (EuclideanSpace.basisFun (Fin 3) ℝ i) ≠ 0 := by
    by_contra! h
    have h0 : V.ofLp 2 = 0 := by
      simpa [cross3_apply_one, EuclideanSpace.basisFun_apply, PiLp.single_apply] using
        congrArg (fun x ↦ x.ofLp 1) (h 0)
    have h1 : V.ofLp 1 = 0 := by
      simpa [cross3_apply_two, EuclideanSpace.basisFun_apply, PiLp.single_apply] using
        congrArg (fun x ↦ x.ofLp 2) (h 0)
    have h2 : V.ofLp 0 = 0 := by
      simpa [cross3_apply_two, EuclideanSpace.basisFun_apply, PiLp.single_apply] using
        congrArg (fun x ↦ x.ofLp 2) (h 1)
    have hV0 : V = 0 := by ext j; fin_cases j <;> assumption
    rw [hV0, norm_zero] at hV; norm_num at hV
  obtain ⟨i, hi⟩ := hex
  let u : ℝ³ := cross3 V (EuclideanSpace.basisFun (Fin 3) ℝ i)
  let E₁ : ℝ³ := ‖u‖⁻¹ • u
  let E₂ : ℝ³ := cross3 V E₁
  have hE₁ : ‖E₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hi)
  have hE₁V : ⟪E₁, V⟫ = 0 := by
    rw [real_inner_comm, real_inner_smul_right, inner_self_cross3, mul_zero]
  have hE₂ : ‖E₂‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    (by rw [norm_cross3_sq, hV, hE₁, real_inner_comm, hE₁V]; ring)
  have hcross : cross3 E₁ E₂ = V := by
    rw [cross3_cross3_right, real_inner_self_eq_norm_sq, hE₁, one_pow, one_smul, hE₁V,
      zero_smul, sub_zero]
  refine ⟨E₁, E₂, ?_⟩; rw [isRightHandedFrame3_def]
  exact ⟨hE₁, hE₂, inner_cross3_self V E₁, hcross.symm⟩

private lemma planarUnitCurve_frenet {E₁ E₂ V : ℝ³} (hf : IsRightHandedFrame3 E₁ E₂ V)
    {Φ : ℝ → ℝ} {κ : ℝ → ℝ} (hΦ_has : ∀ u, HasDerivAt Φ (κ u) u) (hκ_pos : ∀ t, 0 < κ t)
    {β : ℝ → ℝ³} (hβ2 : ContDiff ℝ 2 β)
    (hdβ : deriv β = fun u ↦ Real.cos (Φ u) • E₁ + Real.sin (Φ u) • E₂) :
    (∀ t, frenetCurvature β t = κ t) ∧
      (∀ t, principalNormal β t = cylinderNormal β V t) := by
  have hvel_norm : ∀ t, ‖Real.cos (Φ t) • E₁ + Real.sin (Φ t) • E₂‖ = 1 := fun t ↦
    norm_linComb_orthonormal hf.norm_t hf.norm_n hf.inner_t_n (Real.cos_sq_add_sin_sq (Φ t))
  have hunit_ev : ∀ t, ∀ᶠ r in nhds t, ‖deriv β r‖ = 1 := fun _ ↦
    Filter.Eventually.of_forall fun r ↦ by rw [hdβ, hvel_norm r]
  have hddβ : ∀ t, deriv (deriv β) t =
      κ t • (-Real.sin (Φ t) • E₁ + Real.cos (Φ t) • E₂) := fun t ↦ by
    rw [hdβ]
    have hcos := ((Real.hasDerivAt_cos (Φ t)).comp t (hΦ_has t)).smul_const E₁
    have hsin := ((Real.hasDerivAt_sin (Φ t)).comp t (hΦ_has t)).smul_const E₂
    exact ((hcos.add hsin).congr_deriv (by module)).deriv
  have hN0_norm : ∀ t, ‖-Real.sin (Φ t) • E₁ + Real.cos (Φ t) • E₂‖ = 1 := fun t ↦
    norm_linComb_orthonormal hf.norm_t hf.norm_n hf.inner_t_n
      (by linear_combination Real.sin_sq_add_cos_sq (Φ t))
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [frenetCurvature_of_unitSpeed hβ2.contDiffAt (hunit_ev t), hddβ t, norm_smul,
      Real.norm_of_nonneg (hκ_pos t).le, hN0_norm t, mul_one]
  · have hacc_eq : curveNormalAccel β t =
        κ t • (-Real.sin (Φ t) • E₁ + Real.cos (Φ t) • E₂) := by
      rw [curveNormalAccel_of_unitSpeed hβ2.contDiffAt (hunit_ev t), hddβ t]
    have hN_eq : principalNormal β t = -Real.sin (Φ t) • E₁ + Real.cos (Φ t) • E₂ := by
      rw [principalNormal_def, hacc_eq, norm_smul, Real.norm_of_nonneg (hκ_pos t).le,
        hN0_norm t, mul_one, smul_smul, inv_mul_cancel₀ (hκ_pos t).ne', one_smul]
    have hNcyl_eq : cylinderNormal β V t = -Real.sin (Φ t) • E₁ + Real.cos (Φ t) • E₂ := by
      rw [cylinderNormal_apply, hdβ]
      rw [cross3_add_right, cross3_smul_right, cross3_smul_right, hf.cross3_b_t, hf.cross3_b_n]
      module
    rw [hN_eq, hNcyl_eq]

/-- Given a unit vector $V \in \mathbb{R}^3$ and a $C^n$ function
$\kappa : \mathbb{R} \to \mathbb{R}$ with $\kappa(t) > 0$, constructs a $C^{n+2}$ unit-speed
planar curve $\beta$ with `IsCylinderBaseOn β V univ`, $\langle \beta(t), V \rangle = 0$,
$\kappa_\beta(t) = \kappa(t)$, and $N_\beta(t) = N_{\mathrm{cyl}}(t)$. -/
theorem exists_planar_unit_curve_of_pos_curvature {V : ℝ³} (hV : ‖V‖ = 1)
    {κ : ℝ → ℝ} {n : ℕ} (hκ_cd : ContDiff ℝ n κ) (hκ_pos : ∀ t, 0 < κ t) :
    ∃ β : ℝ → ℝ³, ContDiff ℝ (n + 2) β ∧ IsCylinderBaseOn β V univ ∧
      (∀ t, ⟪β t, V⟫ = 0) ∧ (∀ t, frenetCurvature β t = κ t) ∧
      (∀ t, principalNormal β t = cylinderNormal β V t) := by
  obtain ⟨E₁, E₂, hf⟩ := exists_rightHandedFrame3_of_norm_eq_one hV
  let Φ : ℝ → ℝ := fun u ↦ ∫ v in (0 : ℝ)..u, κ v
  have hΦ_has : ∀ u, HasDerivAt Φ (κ u) u := fun u ↦
    integral_hasDerivAt_right (hκ_cd.continuous.intervalIntegrable 0 u)
      (hκ_cd.continuous.stronglyMeasurableAtFilter volume (nhds u)) hκ_cd.continuous.continuousAt
  have hΦ_cd : ContDiff ℝ (n + 1) Φ := contDiffOn_univ.mp
    (contDiffOn_succ_of_hasDerivAt isOpen_univ (fun u _ ↦ hΦ_has u) hκ_cd.contDiffOn)
  let vel : ℝ → ℝ³ := fun u ↦ Real.cos (Φ u) • E₁ + Real.sin (Φ u) • E₂
  have hvel_cd : ContDiff ℝ (n + 1) vel :=
    ((Real.contDiff_cos.comp hΦ_cd).smul (contDiff_const (c := E₁))).add
      ((Real.contDiff_sin.comp hΦ_cd).smul (contDiff_const (c := E₂)))
  let β : ℝ → ℝ³ := fun t ↦ ∫ u in (0 : ℝ)..t, vel u
  have hβ_has : ∀ t, HasDerivAt β (vel t) t := fun t ↦
    integral_hasDerivAt_right (hvel_cd.continuous.intervalIntegrable 0 t)
      (hvel_cd.continuous.stronglyMeasurableAtFilter volume (nhds t))
      hvel_cd.continuous.continuousAt
  have hβ_cd : ContDiff ℝ (n + 2) β := contDiffOn_univ.mp
    (contDiffOn_succ_of_hasDerivAt isOpen_univ (fun t _ ↦ hβ_has t) hvel_cd.contDiffOn)
  have hdβ : deriv β = vel := funext fun t ↦ (hβ_has t).deriv
  have hvel_orth : ∀ t, ⟪vel t, V⟫ = 0 := fun t ↦ by
    dsimp [vel]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      hf.inner_t_b, hf.inner_n_b, mul_zero, mul_zero, add_zero]
  have hvel_norm : ∀ t, ‖vel t‖ = 1 := fun t ↦
    norm_linComb_orthonormal hf.norm_t hf.norm_n hf.inner_t_n (Real.cos_sq_add_sin_sq (Φ t))
  have hbase : IsCylinderBaseOn β V univ := by
    rw [isCylinderBaseOn_iff]
    exact ⟨hV, fun t _ ↦ by rw [hdβ, hvel_norm t], fun t _ ↦ by rw [hdβ, hvel_orth t]⟩
  have hβ_orth : ∀ t, ⟪β t, V⟫ = 0 := fun t ↦ by
    have heq := eq_of_hasDerivAt_zero_Ioo (a := min t 0 - 1) (b := max t 0 + 1)
      (t₁ := t) (t₂ := 0)
      (fun r _ ↦ by
        have hr := (hβ_has r).inner ℝ (hasDerivAt_const r V)
        rwa [inner_zero_right, zero_add, hvel_orth r] at hr)
      ⟨by linarith [min_le_left t 0], by linarith [le_max_left t 0]⟩
      ⟨by linarith [min_le_right t 0], by linarith [le_max_right t 0]⟩
    have h0 : ⟪β 0, V⟫ = 0 := by simp only [β, integral_same, inner_zero_left]
    exact heq.trans h0
  obtain ⟨hκ_eq, hN_eq⟩ := planarUnitCurve_frenet hf hΦ_has hκ_pos
    (hβ_cd.of_le (by exact_mod_cast Nat.le_add_left 2 n)) hdβ
  exact ⟨β, hβ_cd, hbase, hβ_orth, hκ_eq, hN_eq⟩

/-- There exist a smooth curve $\beta : \mathbb{R} \to \mathbb{R}^3$ and a unit vector
$V \in \mathbb{R}^3$ forming a cylinder base on $\mathbb{R}$ with
$\langle \beta(t), V \rangle = 0$, $\kappa_\beta(t) = 1$, and
$N_\beta(t) = N_{\mathrm{cyl}}(t)$ everywhere. -/
theorem exists_isCylinderBaseOn :
    ∃ (β : ℝ → ℝ³) (V : ℝ³), IsCylinderBaseOn β V univ ∧
      (∀ t, ⟪β t, V⟫ = 0) ∧ (∀ t, frenetCurvature β t = 1) ∧
      (∀ t, principalNormal β t = cylinderNormal β V t) := by
  let V : ℝ³ := EuclideanSpace.basisFun (Fin 3) ℝ 2
  have hV : ‖V‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 2
  obtain ⟨β, _, hbase, horth, hκ, hN⟩ :=
    exists_planar_unit_curve_of_pos_curvature hV (n := 0) contDiff_const fun _ ↦ zero_lt_one
  exact ⟨β, V, hbase, horth, hκ, hN⟩

end RightCylinder

end InnerProductGeometry
