module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Geometry of the Unit Ball: Norming States, Vertices, Smooth Points, and Extreme Points

Reusable unit-ball geometry on normed spaces over `RCLike` scalar fields: norming states
$D(X, x) = \{x^* \in S_{X^*} : x^*(x) = \|x\|\}$, vertices, smooth points, extreme points of the
closed unit ball, linear isometric invariance, and boundary sharpness at $x = 0$ and on
subsingleton spaces.

## Main declarations

- `PaperLib.BishopPhelpsBollobas.normingStates`: the set
  $D(X, x) = \{x^* \in S_{X^*} : x^*(x) = \|x\|\}$ of norming states (support functionals) of
  $x \in X$, with `@[simp]` characterization `mem_normingStates_iff`, convexity
  `convex_normingStates`, and Hahn–Banach nonemptiness `normingStates_nonempty_of_norm_ne_zero`
  and `normingStates_nonempty`.
- `PaperLib.BishopPhelpsBollobas.normingStates_zero_eq_sphere`,
  `PaperLib.BishopPhelpsBollobas.not_convex_normingStates_zero`,
  `PaperLib.BishopPhelpsBollobas.normingStates_empty_of_subsingleton`: sharpness counterexamples
  showing that $D(X, x)$ fails to be convex at $x = 0$ in any nontrivial normed space and is empty
  in any subsingleton space.
- `PaperLib.BishopPhelpsBollobas.IsVertex`, `PaperLib.BishopPhelpsBollobas.IsSmoothPoint`,
  `PaperLib.BishopPhelpsBollobas.IsExtremeUnitBall`: vertices, smooth points, and extreme points of
  the closed unit ball $B_X$, with unfolding/characterization lemmas (`isVertex_iff`,
  `isVertex_iff_eq_of_forall_normingStates`, `isSmoothPoint_iff`,
  `isSmoothPoint_iff_subsingleton`, `isExtremeUnitBall_iff`) and the implication
  `IsVertex.isExtremeUnitBall`.
- `PaperLib.BishopPhelpsBollobas.comp_mem_normingStates_iff`,
  `PaperLib.BishopPhelpsBollobas.isVertex_map_iff`,
  `PaperLib.BishopPhelpsBollobas.isSmoothPoint_map_iff`,
  `PaperLib.BishopPhelpsBollobas.isExtremeUnitBall_map_iff`: invariance under linear isometric
  equivalences.
- `PaperLib.BishopPhelpsBollobas.isVertex_one_real`,
  `PaperLib.BishopPhelpsBollobas.isSmoothPoint_one_real`,
  `PaperLib.BishopPhelpsBollobas.isExtremeUnitBall_one_real`,
  `PaperLib.BishopPhelpsBollobas.not_isExtremeUnitBall_one_zero_prod`,
  `PaperLib.BishopPhelpsBollobas.not_isVertex_one_zero_prod`,
  `PaperLib.BishopPhelpsBollobas.isVertex_one_one_prod`,
  `PaperLib.BishopPhelpsBollobas.not_isSmoothPoint_one_one_prod`: nontrivial positive and negative
  witnesses on $\mathbb{R}$ and on $\mathbb{R} \times \mathbb{R}$ with the supremum norm.
-/

public section

namespace PaperLib.BishopPhelpsBollobas

section NormingStates

variable (𝕜 X : Type*) [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The set $D(X, x) = \{x^* \in S_{X^*} : x^*(x) = \|x\|\}$ of norming states (support
functionals) of a vector $x \in X$ in `StrongDual 𝕜 X`. -/
@[expose] def normingStates (x : X) : Set (StrongDual 𝕜 X) :=
  {f : StrongDual 𝕜 X | f ∈ Metric.sphere (0 : StrongDual 𝕜 X) 1 ∧ f x = (‖x‖ : 𝕜)}

variable {𝕜 X}

@[simp]
lemma mem_normingStates_iff {x : X} {f : StrongDual 𝕜 X} :
    f ∈ normingStates 𝕜 X x ↔ ‖f‖ = 1 ∧ f x = (‖x‖ : 𝕜) := by
  simp [normingStates]

/-- At `0 : X`, the set of norming states `normingStates 𝕜 X 0` equals the entire unit sphere of
`StrongDual 𝕜 X`. -/
@[simp]
lemma normingStates_zero_eq_sphere :
    normingStates 𝕜 X (0 : X) = Metric.sphere (0 : StrongDual 𝕜 X) 1 := by
  ext f
  simp [normingStates]

/-- For any vector `x : X` with `‖x‖ ≠ 0`, the set `normingStates 𝕜 X x` is convex over `ℝ`.
The hypothesis `‖x‖ ≠ 0` is sharp, as shown by `not_convex_normingStates_zero`. -/
theorem convex_normingStates {x : X} (hx : ‖x‖ ≠ 0) :
    Convex ℝ (normingStates 𝕜 X x) := by
  intro f₁ hf₁ f₂ hf₂ u v hu hv huv
  rw [mem_normingStates_iff] at hf₁ hf₂ ⊢
  have hval : (u • f₁ + v • f₂) x = (‖x‖ : 𝕜) := by
    calc
      (u • f₁ + v • f₂) x = u • f₁ x + v • f₂ x := rfl
      _ = u • (‖x‖ : 𝕜) + v • (‖x‖ : 𝕜) := by rw [hf₁.2, hf₂.2]
      _ = (u + v) • (‖x‖ : 𝕜) := (add_smul u v _).symm
      _ = (‖x‖ : 𝕜) := by rw [huv, one_smul]
  refine ⟨le_antisymm ?_ ?_, hval⟩
  · calc
      ‖u • f₁ + v • f₂‖ ≤ ‖u • f₁‖ + ‖v • f₂‖ := norm_add_le _ _
      _ = u * ‖f₁‖ + v * ‖f₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]
      _ = 1 := by rw [hf₁.1, hf₂.1, mul_one, mul_one, huv]
  · have hle := (u • f₁ + v • f₂).le_opNorm x
    rw [hval, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg x)] at hle
    exact one_le_of_le_mul_right₀ (lt_of_le_of_ne (norm_nonneg x) hx.symm) hle

/-- For any vector `x : X` with `‖x‖ ≠ 0`, the set `normingStates 𝕜 X x` is nonempty by the
Hahn–Banach theorem. -/
theorem normingStates_nonempty_of_norm_ne_zero {x : X} (hx : ‖x‖ ≠ 0) :
    (normingStates 𝕜 X x).Nonempty := by
  obtain ⟨f, hf₁, hf₂⟩ := exists_dual_vector 𝕜 x hx
  exact ⟨f, mem_normingStates_iff.mpr ⟨hf₁, hf₂⟩⟩

/-- In a subsingleton seminormed space, `normingStates 𝕜 X x` is empty for every `x : X`. This
shows that nontriviality cannot be dropped from `normingStates_nonempty`. -/
theorem normingStates_empty_of_subsingleton [Subsingleton X] (x : X) :
    normingStates 𝕜 X x = ∅ := by
  ext f
  simp only [Set.mem_empty_iff_false, iff_false, mem_normingStates_iff, not_and]
  intro hf _
  have hf0 : f = 0 := by
    ext z
    rw [Subsingleton.elim z 0, map_zero, zero_apply]
  rw [hf0, norm_zero] at hf
  exact zero_ne_one hf

end NormingStates

section NormedNormingStates

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- In a nontrivial normed space, `normingStates 𝕜 X x` is nonempty for every `x : X`. -/
theorem normingStates_nonempty [Nontrivial X] (x : X) :
    (normingStates 𝕜 X x).Nonempty := by
  obtain ⟨f, hf₁, hf₂⟩ := exists_dual_vector' 𝕜 x
  exact ⟨f, mem_normingStates_iff.mpr ⟨hf₁, hf₂⟩⟩

/-- In any nontrivial normed space, `normingStates 𝕜 X 0` is not convex over `ℝ`. This shows
that the hypothesis `‖x‖ ≠ 0` in `convex_normingStates` is sharp. -/
theorem not_convex_normingStates_zero [Nontrivial X] :
    ¬ Convex ℝ (normingStates 𝕜 X (0 : X)) := by
  intro hconv
  obtain ⟨f, hf⟩ := normingStates_nonempty (𝕜 := 𝕜) (0 : X)
  have hneg : -f ∈ normingStates 𝕜 X (0 : X) := by
    rw [mem_normingStates_iff] at hf ⊢
    exact ⟨by rw [norm_neg, hf.1], by simp⟩
  have hmid := hconv hf hneg (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by positivity) (by positivity) (by ring)
  have hzero : (1 / 2 : ℝ) • f + (1 / 2 : ℝ) • (-f) = 0 := by
    rw [smul_neg, add_neg_cancel]
  rw [hzero, mem_normingStates_iff, norm_zero] at hmid
  exact zero_ne_one hmid.1

end NormedNormingStates

section UnitBallPredicates

variable (𝕜 X : Type*) [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A unit vector $x \in S_X$ is a *vertex* of the closed unit ball $B_X$ if its set of norming
states $D(X, x)$ separates the points of $X$. -/
@[expose] def IsVertex (x : X) : Prop :=
  x ∈ Metric.sphere (0 : X) 1 ∧ ∀ y : X, (∀ f ∈ normingStates 𝕜 X x, f y = 0) → y = 0

/-- A unit vector $x \in S_X$ is a *smooth point* of the closed unit ball $B_X$ if its set of
norming states $D(X, x)$ is a singleton. -/
@[expose] def IsSmoothPoint (x : X) : Prop :=
  x ∈ Metric.sphere (0 : X) 1 ∧ ∃! f : StrongDual 𝕜 X, f ∈ normingStates 𝕜 X x

variable {𝕜 X}

lemma isVertex_iff {x : X} :
    IsVertex 𝕜 X x ↔
      x ∈ Metric.sphere (0 : X) 1 ∧ ∀ y : X, (∀ f ∈ normingStates 𝕜 X x, f y = 0) → y = 0 :=
  Iff.rfl

lemma isVertex_iff_eq_of_forall_normingStates {x : X} :
    IsVertex 𝕜 X x ↔
      x ∈ Metric.sphere (0 : X) 1 ∧
        ∀ y₁ y₂ : X, (∀ f ∈ normingStates 𝕜 X x, f y₁ = f y₂) → y₁ = y₂ := by
  refine and_congr_right fun _ ↦ ⟨fun h y₁ y₂ hfg ↦ sub_eq_zero.mp (h (y₁ - y₂) fun f hf ↦ ?_),
    fun h y hy ↦ h y 0 fun f hf ↦ by rw [hy f hf, map_zero]⟩
  rw [map_sub, hfg f hf, sub_self]

lemma isSmoothPoint_iff {x : X} :
    IsSmoothPoint 𝕜 X x ↔
      x ∈ Metric.sphere (0 : X) 1 ∧ ∃! f : StrongDual 𝕜 X, f ∈ normingStates 𝕜 X x :=
  Iff.rfl

lemma isSmoothPoint_iff_subsingleton {x : X} :
    IsSmoothPoint 𝕜 X x ↔
      x ∈ Metric.sphere (0 : X) 1 ∧ (normingStates 𝕜 X x).Subsingleton := by
  refine and_congr_right fun hx ↦ ?_
  have hne : ‖x‖ ≠ 0 := by
    rw [mem_sphere_zero_iff_norm.mp hx]
    exact one_ne_zero
  obtain ⟨f₀, hf₀⟩ := normingStates_nonempty_of_norm_ne_zero (𝕜 := 𝕜) hne
  exact ⟨fun ⟨f, _, huniq⟩ g₁ hg₁ g₂ hg₂ ↦ (huniq g₁ hg₁).trans (huniq g₂ hg₂).symm,
    fun hsub ↦ ⟨f₀, hf₀, fun g hg ↦ hsub hg hf₀⟩⟩

end UnitBallPredicates

section ExtremeUnitBall

variable (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- A vector $x \in X$ is an extreme point of the closed unit ball $B_X$ if it belongs to
`(Metric.closedBall (0 : X) 1).extremePoints ℝ`. -/
@[expose] def IsExtremeUnitBall (x : X) : Prop :=
  x ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ

variable {X}

@[simp]
lemma isExtremeUnitBall_iff {x : X} :
    IsExtremeUnitBall X x ↔ x ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ :=
  Iff.rfl

/-- Every vertex of the closed unit ball $B_X$ is an extreme point of $B_X$. -/
theorem IsVertex.isExtremeUnitBall {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 X]
    [IsScalarTower ℝ 𝕜 X] {x : X} (hx : IsVertex 𝕜 X x) : IsExtremeUnitBall X x := by
  rcases hx with ⟨hx_sph, hsep⟩
  have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx_sph
  refine ⟨by simp [hx_norm], fun x₁ hx₁ x₂ hx₂ hseg ↦ ?_⟩
  rcases hseg with ⟨u, v, hu, hv, huv, hcomb⟩
  have hx₁_norm : ‖x₁‖ ≤ 1 := by simpa using hx₁
  have hx₂_norm : ‖x₂‖ ≤ 1 := by simpa using hx₂
  apply sub_eq_zero.mp (hsep (x₁ - x) fun f hf ↦ ?_)
  rw [mem_normingStates_iff] at hf
  have hfx : f x = 1 := by simpa [hx_norm] using hf.2
  have hnorm₁ : ‖f x₁‖ ≤ 1 := by
    calc
      ‖f x₁‖ ≤ ‖f‖ * ‖x₁‖ := f.le_opNorm x₁
      _ ≤ 1 * 1 := by gcongr; exact hf.1.le
      _ = 1 := one_mul 1
  have hnorm₂ : ‖f x₂‖ ≤ 1 := by
    calc
      ‖f x₂‖ ≤ ‖f‖ * ‖x₂‖ := f.le_opNorm x₂
      _ ≤ 1 * 1 := by gcongr; exact hf.1.le
      _ = 1 := one_mul 1
  have hre₁ : RCLike.re (f x₁) ≤ 1 := (RCLike.re_le_norm _).trans hnorm₁
  have hre₂ : RCLike.re (f x₂) ≤ 1 := (RCLike.re_le_norm _).trans hnorm₂
  have hcomb_re : u * RCLike.re (f x₁) + v * RCLike.re (f x₂) = 1 := by
    have h1 := congrArg (fun z ↦ RCLike.re (f z)) hcomb
    simpa [map_add, LinearMap.map_smul_of_tower, RCLike.smul_re, hfx] using h1
  have hre₁_eq : RCLike.re (f x₁) = 1 := by nlinarith
  have hfx₁ : f x₁ = 1 := by
    have hself := RCLike.re_eq_self_of_le (hre₁_eq ▸ hnorm₁)
    rw [hre₁_eq, RCLike.ofReal_one] at hself
    exact hself.symm
  rw [map_sub, hfx₁, hfx, sub_self]

end ExtremeUnitBall

section LinearIsometryInvariance

variable {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Precomposing with a linear isometric equivalence `e : X ≃ₗᵢ[𝕜] Y` identifies
`normingStates 𝕜 Y (e x)` with `normingStates 𝕜 X x`. -/
lemma comp_mem_normingStates_iff (e : X ≃ₗᵢ[𝕜] Y) {x : X} {g : StrongDual 𝕜 Y} :
    g.comp (e : X →L[𝕜] Y) ∈ normingStates 𝕜 X x ↔ g ∈ normingStates 𝕜 Y (e x) := by
  simp only [mem_normingStates_iff, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv,
    ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe'', e.norm_map]

/-- Invariance of `IsVertex` under linear isometric equivalences. -/
lemma isVertex_map_iff (e : X ≃ₗᵢ[𝕜] Y) {x : X} :
    IsVertex 𝕜 Y (e x) ↔ IsVertex 𝕜 X x := by
  simp only [isVertex_iff, mem_sphere_zero_iff_norm, e.norm_map]
  refine and_congr_right fun _ ↦ ⟨fun h y hy ↦ e.injective ?_, fun h y hy ↦ ?_⟩
  · rw [map_zero]
    exact h (e y) fun g hg ↦ hy (g.comp (e : X →L[𝕜] Y))
      ((comp_mem_normingStates_iff e).mpr hg)
  · have h0 := h (e.symm y) fun f hf ↦ by
      have hf' : f.comp (e.symm : Y →L[𝕜] X) ∈ normingStates 𝕜 Y (e x) :=
        (comp_mem_normingStates_iff e.symm (x := e x) (g := f)).mpr (by simpa using hf)
      simpa using hy (f.comp (e.symm : Y →L[𝕜] X)) hf'
    simpa using congrArg e h0

/-- Invariance of `IsSmoothPoint` under linear isometric equivalences. -/
lemma isSmoothPoint_map_iff (e : X ≃ₗᵢ[𝕜] Y) {x : X} :
    IsSmoothPoint 𝕜 Y (e x) ↔ IsSmoothPoint 𝕜 X x := by
  simp only [isSmoothPoint_iff_subsingleton, mem_sphere_zero_iff_norm, e.norm_map]
  refine and_congr_right fun _ ↦ ⟨fun h f₁ hf₁ f₂ hf₂ ↦ ?_, fun h g₁ hg₁ g₂ hg₂ ↦ ?_⟩
  · have h1 := h
      ((comp_mem_normingStates_iff e.symm (x := e x) (g := f₁)).mpr (by simpa using hf₁))
      ((comp_mem_normingStates_iff e.symm (x := e x) (g := f₂)).mpr (by simpa using hf₂))
    ext z
    have hz := ContinuousLinearMap.ext_iff.mp h1 (e z)
    simpa using hz
  · have h1 := h ((comp_mem_normingStates_iff e).mpr hg₁)
      ((comp_mem_normingStates_iff e).mpr hg₂)
    ext y
    have hy := ContinuousLinearMap.ext_iff.mp h1 (e.symm y)
    simpa using hy

end LinearIsometryInvariance

section LinearIsometryInvarianceReal

variable {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Invariance of `IsExtremeUnitBall` under real linear isometric equivalences. -/
lemma isExtremeUnitBall_map_iff (e : X ≃ₗᵢ[ℝ] Y) {x : X} :
    IsExtremeUnitBall Y (e x) ↔ IsExtremeUnitBall X x := by
  rw [isExtremeUnitBall_iff, isExtremeUnitBall_iff, mem_extremePoints_iff_left,
    mem_extremePoints_iff_left]
  simp only [Metric.mem_closedBall, dist_zero_right, e.norm_map]
  refine and_congr_right fun _ ↦ ⟨fun h x₁ hx₁ x₂ hx₂ hseg ↦ e.injective ?_,
    fun h y₁ hy₁ y₂ hy₂ hseg ↦ ?_⟩
  · refine h (e x₁) (by simpa) (e x₂) (by simpa) ?_
    rcases hseg with ⟨u, v, hu, hv, huv, rfl⟩
    exact ⟨u, v, hu, hv, huv, by simp⟩
  · have h0 := h (e.symm y₁) (by simpa) (e.symm y₂) (by simpa) ?_
    · simpa using congrArg e h0
    · rcases hseg with ⟨u, v, hu, hv, huv, hcomb⟩
      refine ⟨u, v, hu, hv, huv, ?_⟩
      simpa using congrArg e.symm hcomb

end LinearIsometryInvarianceReal

section Witnesses

private lemma id_mem_normingStates_one_real :
    ContinuousLinearMap.id ℝ ℝ ∈ normingStates ℝ ℝ (1 : ℝ) := by
  rw [mem_normingStates_iff]
  exact ⟨ContinuousLinearMap.norm_id, by simp⟩

private lemma fst_mem_normingStates_one_one_prod :
    ContinuousLinearMap.fst ℝ ℝ ℝ ∈ normingStates ℝ (ℝ × ℝ) ((1, 1) : ℝ × ℝ) := by
  rw [mem_normingStates_iff]
  exact ⟨ContinuousLinearMap.norm_fst ℝ ℝ ℝ, by simp [Prod.norm_def]⟩

private lemma snd_mem_normingStates_one_one_prod :
    ContinuousLinearMap.snd ℝ ℝ ℝ ∈ normingStates ℝ (ℝ × ℝ) ((1, 1) : ℝ × ℝ) := by
  rw [mem_normingStates_iff]
  exact ⟨ContinuousLinearMap.norm_snd ℝ ℝ ℝ, by simp [Prod.norm_def]⟩

/-- The unit vector `1 : ℝ` is a vertex of the closed unit ball of `ℝ`. -/
theorem isVertex_one_real : IsVertex ℝ ℝ (1 : ℝ) := by
  refine ⟨by simp, fun y hy ↦ ?_⟩
  simpa using hy (ContinuousLinearMap.id ℝ ℝ) id_mem_normingStates_one_real

/-- The unit vector `1 : ℝ` is a smooth point of the closed unit ball of `ℝ`. -/
theorem isSmoothPoint_one_real : IsSmoothPoint ℝ ℝ (1 : ℝ) := by
  refine ⟨by simp, ContinuousLinearMap.id ℝ ℝ, id_mem_normingStates_one_real, fun f hf ↦ ?_⟩
  simp only [mem_normingStates_iff] at hf
  ext
  simpa using hf.2

/-- The unit vector `1 : ℝ` is an extreme point of the closed unit ball of `ℝ`. -/
theorem isExtremeUnitBall_one_real : IsExtremeUnitBall ℝ (1 : ℝ) :=
  isVertex_one_real.isExtremeUnitBall

/-- In `ℝ × ℝ` with the supremum norm, `(1, 0)` is not an extreme point of the closed unit ball. -/
theorem not_isExtremeUnitBall_one_zero_prod :
    ¬ IsExtremeUnitBall (ℝ × ℝ) ((1, 0) : ℝ × ℝ) := by
  intro hex
  rw [isExtremeUnitBall_iff, mem_extremePoints_iff_left] at hex
  have h1 : ((1, 1) : ℝ × ℝ) ∈ Metric.closedBall (0 : ℝ × ℝ) 1 := by
    simp [Prod.norm_def]
  have h2 : ((1, -1) : ℝ × ℝ) ∈ Metric.closedBall (0 : ℝ × ℝ) 1 := by
    simp [Prod.norm_def]
  have hseg : ((1, 0) : ℝ × ℝ) ∈ openSegment ℝ ((1, 1) : ℝ × ℝ) ((1, -1) : ℝ × ℝ) := by
    refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by positivity, by positivity, by ring, ?_⟩
    ext <;> norm_num
  have heq := hex.2 (1, 1) h1 (1, -1) h2 hseg
  have h0 : (1 : ℝ) = 0 := congrArg Prod.snd heq
  exact one_ne_zero h0

/-- In `ℝ × ℝ` with the supremum norm, `(1, 0)` is not a vertex of the closed unit ball. -/
theorem not_isVertex_one_zero_prod : ¬ IsVertex ℝ (ℝ × ℝ) ((1, 0) : ℝ × ℝ) :=
  fun hv ↦ not_isExtremeUnitBall_one_zero_prod hv.isExtremeUnitBall

/-- In `ℝ × ℝ` with the supremum norm, `(1, 1)` is a vertex of the closed unit ball. -/
theorem isVertex_one_one_prod : IsVertex ℝ (ℝ × ℝ) ((1, 1) : ℝ × ℝ) := by
  refine ⟨by simp [Prod.norm_def], fun y hy ↦ ?_⟩
  have h1 : y.1 = 0 := by
    simpa using hy (ContinuousLinearMap.fst ℝ ℝ ℝ) fst_mem_normingStates_one_one_prod
  have h2 : y.2 = 0 := by
    simpa using hy (ContinuousLinearMap.snd ℝ ℝ ℝ) snd_mem_normingStates_one_one_prod
  exact Prod.ext h1 h2

/-- In `ℝ × ℝ` with the supremum norm, `(1, 1)` is not a smooth point of the closed unit ball. -/
theorem not_isSmoothPoint_one_one_prod : ¬ IsSmoothPoint ℝ (ℝ × ℝ) ((1, 1) : ℝ × ℝ) := by
  intro hs
  rw [isSmoothPoint_iff_subsingleton] at hs
  have heq : ContinuousLinearMap.fst ℝ ℝ ℝ = ContinuousLinearMap.snd ℝ ℝ ℝ :=
    hs.2 fst_mem_normingStates_one_one_prod snd_mem_normingStates_one_one_prod
  have hval := ContinuousLinearMap.ext_iff.mp heq ((1, 0) : ℝ × ℝ)
  simp at hval

end Witnesses

end PaperLib.BishopPhelpsBollobas
