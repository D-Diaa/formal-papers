module

public import PaperLib.Topology.MetricSpace.QuasiMetric.Plasticity
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-!
# Linearly-Expansively-Contractive Plasticity in Normed and Hilbert Spaces

This module develops linearly-expansively-contractive (LEC) plasticity for subsets of normed
modules (`NormedSpace.IsLECPlastic`), its relation to metric plasticity
(`Metric.IsPlastic.isLECPlastic`), invariance under surjective linear isometries
(`LinearIsometryEquiv.isLECPlastic_iff`), plasticity and LEC-plasticity of closed balls in
finite-dimensional normed spaces over `RCLike` fields (`Metric.isPlastic_closedBall`,
`Metric.isPlastic_closedBall_zero_one`, `NormedSpace.isLECPlastic_closedBall`,
`NormedSpace.isLECPlastic_closedBall_zero_one`), absorbing-set linearity and radial-frontier
bijectivity (`LinearMap.bijective_of_bijOn_absorbing`,
`LinearMap.bijOn_radialFrontier_of_bijOn_absorbing`), global norm and isometry bootstrap from balls
(`LinearMap.norm_le_of_nonexpansiveOn_ball`, `LinearMap.isometry_of_nonexpansiveOn_ball`,
`LinearMap.isometry_of_isLECPlastic`), and concrete positive and negative witnesses on
`EuclideanSpace ℝ (Fin 2)` (`NormedSpace.isLECPlastic_closedUnitBall_euclideanFinTwo`) and an
ellipsoid in `lp (fun _ : ℤ ↦ ℝ) 2` (`NormedSpace.not_isLECPlastic_bilateralEllipsoid`).

## Main declarations

- `NormedSpace.IsLECPlastic`, `NormedSpace.isLECPlastic_def`, `NormedSpace.isLECPlastic_iff`:
  linearly-expansively-contractive plasticity of a subset `M : Set X` with respect to `𝕜`-linear
  self-maps.
- `Metric.IsPlastic.isLECPlastic`, `LinearIsometryEquiv.isLECPlastic_iff`: metric-to-LEC
  plasticity implication and invariance under `LinearIsometryEquiv`.
- `Metric.isPlastic_closedBall`, `Metric.isPlastic_closedBall_zero_one`,
  `NormedSpace.isLECPlastic_closedBall`, `NormedSpace.isLECPlastic_closedBall_zero_one`: metric
  plasticity and LEC-plasticity of closed balls in finite-dimensional normed spaces over `RCLike 𝕜`.
- `LinearMap.bijective_of_bijOn_absorbing`, `LinearMap.bijOn_radialFrontier_of_bijOn_absorbing`:
  global linear bijectivity and radial-frontier invariance for `𝕜`-linear maps mapping an
  absorbing set bijectively onto itself.
- `LinearMap.norm_le_of_nonexpansiveOn_ball`, `LinearMap.isometry_of_nonexpansiveOn_ball`,
  `LinearMap.isometry_of_isLECPlastic`: global norm nonexpansiveness and global isometry bootstrap
  for linear maps nonexpansive or isometric on a set containing a centered ball of positive radius.
- `NormedSpace.isLECPlastic_closedUnitBall_euclideanFinTwo`, `NormedSpace.bilateralEllipsoidWeight`,
  `NormedSpace.bilateralEllipsoidWeight_def`, `NormedSpace.bilateralEllipsoidWeight_of_nonpos`,
  `NormedSpace.bilateralEllipsoidWeight_of_pos`, `NormedSpace.bilateralEllipsoid`,
  `NormedSpace.bilateralEllipsoid_def`, `NormedSpace.mem_bilateralEllipsoid_iff`,
  `NormedSpace.bilateralEllipsoidShift`, `NormedSpace.bilateralEllipsoidShift_def`,
  `NormedSpace.bilateralEllipsoidShift_apply`, `NormedSpace.closedBall_subset_bilateralEllipsoid`,
  `NormedSpace.bilateralEllipsoid_subset_closedBall`,
  `NormedSpace.not_isLECPlastic_bilateralEllipsoid`: positive Euclidean ball witness and
  infinite-dimensional Hilbert ellipsoid counterexample.
-/

@[expose] public section

open Filter Function Set
open scoped BigOperators ENNReal NNReal

/-! ### Linearly-Expansively-Contractive Plasticity and Basic Properties -/

namespace NormedSpace

section DefinitionsAndBasic

/-- A subset $M \subseteq X$ of a normed $\mathbb{K}$-module is
*linearly-expansively-contractive (LEC) plastic* if every $\mathbb{K}$-linear self-map
$T : X \to_{\mathbb{K}} X$ mapping $M$ bijectively onto $M$ that is nonexpansive on $M$ preserves
all pairwise distances on $M$. -/
def IsLECPlastic (𝕜 : Type*) {X : Type*} [Semiring 𝕜] [NormedAddCommGroup X] [Module 𝕜 X]
    (M : Set X) : Prop :=
  ∀ T : X →ₗ[𝕜] X, Set.BijOn T M M → (∀ x ∈ M, ∀ y ∈ M, dist (T x) (T y) ≤ dist x y) →
    ∀ x ∈ M, ∀ y ∈ M, dist (T x) (T y) = dist x y

/-- Definitional unfolding of `NormedSpace.IsLECPlastic`. -/
lemma isLECPlastic_def (𝕜 : Type*) {X : Type*} [Semiring 𝕜] [NormedAddCommGroup X] [Module 𝕜 X]
    (M : Set X) :
    IsLECPlastic 𝕜 M =
      (∀ T : X →ₗ[𝕜] X, Set.BijOn T M M → (∀ x ∈ M, ∀ y ∈ M, dist (T x) (T y) ≤ dist x y) →
        ∀ x ∈ M, ∀ y ∈ M, dist (T x) (T y) = dist x y) :=
  rfl

/-- Characterization of `NormedSpace.IsLECPlastic`. -/
@[simp, grind =]
lemma isLECPlastic_iff {𝕜 X : Type*} [Semiring 𝕜] [NormedAddCommGroup X] [Module 𝕜 X]
    {M : Set X} :
    IsLECPlastic 𝕜 M ↔
      ∀ T : X →ₗ[𝕜] X, Set.BijOn T M M → (∀ x ∈ M, ∀ y ∈ M, dist (T x) (T y) ≤ dist x y) →
        ∀ x ∈ M, ∀ y ∈ M, dist (T x) (T y) = dist x y :=
  Iff.rfl

end DefinitionsAndBasic

end NormedSpace

/-- Every metric-plastic subset $M \subseteq X$ is LEC-plastic over $\mathbb{K}$. -/
theorem Metric.IsPlastic.isLECPlastic {𝕜 X : Type*} [Semiring 𝕜]
    [NormedAddCommGroup X] [Module 𝕜 X] {M : Set X} (hM : PaperLib.Metric.IsPlastic ↥M) :
    NormedSpace.IsLECPlastic 𝕜 M := by
  intro T hbij hne x hx y hy
  let F : ↥M → ↥M := fun u ↦ ⟨T u.1, hbij.mapsTo u.2⟩
  have hF_bij : Function.Bijective F := by
    refine ⟨fun u v huv ↦ Subtype.ext (hbij.injOn u.2 v.2 (congrArg Subtype.val huv)), fun v ↦ ?_⟩
    obtain ⟨u, hu, huv⟩ := hbij.surjOn v.2
    exact ⟨⟨u, hu⟩, Subtype.ext huv⟩
  have hF_ne : ∀ u v : ↥M, dist (F u) (F v) ≤ dist u v := fun u v ↦ by
    simpa only [F, Subtype.dist_eq] using hne u.1 u.2 v.1 v.2
  have heq := hM F hF_bij hF_ne ⟨x, hx⟩ ⟨y, hy⟩
  simpa only [F, Subtype.dist_eq] using heq

namespace NormedSpace

private lemma isLECPlastic_of_linearIsometryEquiv {𝕜 A B : Type*} [Semiring 𝕜]
    [NormedAddCommGroup A] [NormedAddCommGroup B] [Module 𝕜 A] [Module 𝕜 B]
    (φ : A ≃ₗᵢ[𝕜] B) {N : Set A} (hN : IsLECPlastic 𝕜 N) :
    IsLECPlastic 𝕜 (φ '' N) := by
  intro T hbij hne u hu v hv
  let S : A →ₗ[𝕜] A :=
    (φ.symm.toLinearEquiv : B →ₗ[𝕜] A).comp (T.comp (φ.toLinearEquiv : A →ₗ[𝕜] B))
  have hS_bij : Set.BijOn S N N := by
    refine ⟨fun x hx ↦ ?_, fun x₁ hx₁ x₂ hx₂ hxeq ↦ ?_, fun y hy ↦ ?_⟩
    · obtain ⟨w, hw, hTw⟩ := hbij.mapsTo (Set.mem_image_of_mem φ hx)
      have hS_eq : S x = φ.symm (T (φ x)) := rfl
      rw [hS_eq, ← hTw, φ.symm_apply_apply]
      exact hw
    · have hS1 : S x₁ = φ.symm (T (φ x₁)) := rfl
      have hS2 : S x₂ = φ.symm (T (φ x₂)) := rfl
      rw [hS1, hS2] at hxeq
      have hT_eq : T (φ x₁) = T (φ x₂) := by
        simpa only [φ.apply_symm_apply] using congrArg φ hxeq
      exact φ.injective (hbij.injOn (Set.mem_image_of_mem φ hx₁)
        (Set.mem_image_of_mem φ hx₂) hT_eq)
    · obtain ⟨w, ⟨x, hx, rfl⟩, hTx⟩ := hbij.surjOn (Set.mem_image_of_mem φ hy)
      refine ⟨x, hx, ?_⟩
      have hS_eq : S x = φ.symm (T (φ x)) := rfl
      rw [hS_eq, hTx, φ.symm_apply_apply]
  have hS_ne : ∀ x ∈ N, ∀ y ∈ N, dist (S x) (S y) ≤ dist x y := by
    intro x hx y hy
    have hS1 : S x = φ.symm (T (φ x)) := rfl
    have hS2 : S y = φ.symm (T (φ y)) := rfl
    rw [hS1, hS2, φ.symm.dist_map]
    calc dist (T (φ x)) (T (φ y))
        ≤ dist (φ x) (φ y) := hne (φ x) (Set.mem_image_of_mem φ hx) (φ y)
          (Set.mem_image_of_mem φ hy)
      _ = dist x y := φ.dist_map x y
  obtain ⟨x, hx, rfl⟩ := hu
  obtain ⟨y, hy, rfl⟩ := hv
  have heq := hN S hS_bij hS_ne x hx y hy
  have hS1 : S x = φ.symm (T (φ x)) := rfl
  have hS2 : S y = φ.symm (T (φ y)) := rfl
  rw [hS1, hS2, φ.symm.dist_map, ← φ.dist_map x y] at heq
  exact heq

end NormedSpace

/-- LEC-plasticity is invariant under surjective linear isometries `LinearIsometryEquiv`. -/
theorem LinearIsometryEquiv.isLECPlastic_iff {𝕜 X Y : Type*} [Semiring 𝕜]
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [Module 𝕜 X] [Module 𝕜 Y]
    (e : X ≃ₗᵢ[𝕜] Y) (M : Set X) :
    NormedSpace.IsLECPlastic 𝕜 M ↔ NormedSpace.IsLECPlastic 𝕜 (e '' M) := by
  refine ⟨NormedSpace.isLECPlastic_of_linearIsometryEquiv e, fun h ↦ ?_⟩
  have himg : e.symm '' (e '' M) = M := by
    ext x
    simp only [Set.mem_image, exists_exists_and_eq_and, e.symm_apply_apply, exists_eq_right]
  simpa only [himg] using NormedSpace.isLECPlastic_of_linearIsometryEquiv e.symm h

/-! ### Finite-Dimensional Closed Ball Plasticity -/

section FiniteDimensionalBalls

/-- Every closed ball `Metric.closedBall c r` in a finite-dimensional normed space over `RCLike 𝕜`
is metric-plastic. -/
theorem Metric.isPlastic_closedBall (𝕜 : Type*) {X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X] (c : X) (r : ℝ) :
    PaperLib.Metric.IsPlastic (Metric.closedBall c r) := by
  have hprop : ProperSpace X := FiniteDimensional.proper 𝕜 X
  have hcomp : CompactSpace (Metric.closedBall c r) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall c r)
  exact PaperLib.Metric.IsPlastic.of_compactSpace (Metric.closedBall c r)

/-- The closed unit ball `Metric.closedBall (0 : X) 1` in a finite-dimensional normed space over
`RCLike 𝕜` is metric-plastic. -/
theorem Metric.isPlastic_closedBall_zero_one (𝕜 : Type*) {X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X] :
    PaperLib.Metric.IsPlastic (Metric.closedBall (0 : X) 1) :=
  Metric.isPlastic_closedBall 𝕜 0 1

/-- Every closed ball `Metric.closedBall c r` in a finite-dimensional normed space over `RCLike 𝕜`
is LEC-plastic. -/
theorem NormedSpace.isLECPlastic_closedBall {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X] (c : X) (r : ℝ) :
    NormedSpace.IsLECPlastic 𝕜 (Metric.closedBall c r) :=
  Metric.IsPlastic.isLECPlastic (Metric.isPlastic_closedBall 𝕜 c r)

/-- The closed unit ball `Metric.closedBall (0 : X) 1` in a finite-dimensional normed space over
`RCLike 𝕜` is LEC-plastic. -/
theorem NormedSpace.isLECPlastic_closedBall_zero_one {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X] :
    NormedSpace.IsLECPlastic 𝕜 (Metric.closedBall (0 : X) 1) :=
  NormedSpace.isLECPlastic_closedBall 0 1

end FiniteDimensionalBalls

/-! ### Absorbing-Set Linearity, Radial Frontier Invariance, and Norm Bootstrap -/

namespace LinearMap

section AbsorbingAndBootstrap

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma coe_pos_real_ne_zero {t : ℝ} (ht : 0 < t) : (t : 𝕜) ≠ 0 := by
  intro h
  have h0 : (t : 𝕜) = ((0 : ℝ) : 𝕜) := by simpa only [RCLike.ofReal_zero] using h
  exact ht.ne' ((algebraMap ℝ 𝕜).injective h0)

private lemma zero_mem_of_absorbing {M : Set X}
    (hM : ∀ x : X, ∃ t : ℝ, 0 < t ∧ (t : 𝕜) • x ∈ M) : (0 : X) ∈ M := by
  obtain ⟨t, _, ht⟩ := hM 0
  simpa only [smul_zero] using ht

/-- Every `𝕜`-linear self-map `T : X →ₗ[𝕜] X` mapping an absorbing set `M : Set X` bijectively
onto `M` is a linear bijection of `X`. -/
theorem bijective_of_bijOn_absorbing {M : Set X}
    (hM : ∀ x : X, ∃ t : ℝ, 0 < t ∧ (t : 𝕜) • x ∈ M) {T : X →ₗ[𝕜] X}
    (hT : Set.BijOn T M M) : Function.Bijective T := by
  have h0M : (0 : X) ∈ M := zero_mem_of_absorbing hM
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · have hsub : T (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    obtain ⟨t, ht_pos, htM⟩ := hM (x - y)
    have hTeq : T ((t : 𝕜) • (x - y)) = T 0 := by
      rw [map_smul, hsub, smul_zero, map_zero]
    have hsmul0 : (t : 𝕜) • (x - y) = 0 := hT.injOn htM h0M hTeq
    rcases smul_eq_zero.mp hsmul0 with ht0 | hdiff0
    · exact absurd ht0 (coe_pos_real_ne_zero ht_pos)
    · exact sub_eq_zero.mp hdiff0
  · obtain ⟨t, ht_pos, htM⟩ := hM y
    obtain ⟨x, _, hTx⟩ := hT.surjOn htM
    refine ⟨(t : 𝕜)⁻¹ • x, ?_⟩
    rw [map_smul, hTx, inv_smul_smul₀ (coe_pos_real_ne_zero ht_pos)]

/-- Every `𝕜`-linear self-map `T : X →ₗ[𝕜] X` mapping an absorbing set `M : Set X` bijectively
onto `M` restricts to a bijection of the radial frontier
`M \ ⋃ t ∈ Set.Ioo (0 : ℝ) 1, ((fun x : X ↦ (t : 𝕜) • x) '' M)` onto itself. -/
theorem bijOn_radialFrontier_of_bijOn_absorbing {M : Set X}
    (hM : ∀ x : X, ∃ t : ℝ, 0 < t ∧ (t : 𝕜) • x ∈ M) {T : X →ₗ[𝕜] X}
    (hT : Set.BijOn T M M) :
    Set.BijOn T
      (M \ ⋃ t ∈ Set.Ioo (0 : ℝ) 1, ((fun x : X ↦ (t : 𝕜) • x) '' M))
      (M \ ⋃ t ∈ Set.Ioo (0 : ℝ) 1, ((fun x : X ↦ (t : 𝕜) • x) '' M)) := by
  have hinj : Function.Injective T := (bijective_of_bijOn_absorbing hM hT).injective
  let U : Set X := ⋃ t ∈ Set.Ioo (0 : ℝ) 1, ((fun x : X ↦ (t : 𝕜) • x) '' M)
  have hmemU : ∀ z : X, T z ∈ U ↔ z ∈ U := by
    intro z
    simp only [U, Set.mem_iUnion, Set.mem_image, exists_prop]
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht, y, hyM, hTy⟩
      obtain ⟨x, hxM, rfl⟩ := hT.surjOn hyM
      refine ⟨t, ht, x, hxM, hinj ?_⟩
      rw [map_smul]
      exact hTy
    · rintro ⟨t, ht, x, hxM, rfl⟩
      refine ⟨t, ht, T x, hT.mapsTo hxM, ?_⟩
      rw [map_smul]
  refine ⟨fun z ⟨hzM, hzU⟩ ↦ ⟨hT.mapsTo hzM, fun hTzU ↦ hzU ((hmemU z).mp hTzU)⟩,
    fun z₁ hz₁ z₂ hz₂ hTz ↦ hinj hTz, fun w ⟨hwM, hwU⟩ ↦ ?_⟩
  obtain ⟨z, hzM, rfl⟩ := hT.surjOn hwM
  exact ⟨z, ⟨hzM, fun hzU ↦ hwU ((hmemU z).mpr hzU)⟩, rfl⟩

private lemma radial_scaling_dist_eq {M : Set X} {r : ℝ}
    (hsub : Metric.closedBall (0 : X) r ⊆ M) (hr : 0 < r) (T : X →ₗ[𝕜] X)
    {x : X} (hx : x ≠ 0) :
    ∃ u ∈ M, dist u 0 = r ∧ dist (T u) (T 0) = (r / ‖x‖) * ‖T x‖ := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set t : ℝ := r / ‖x‖
  have ht_pos : 0 < t := div_pos hr hx_pos
  set u : X := (t : 𝕜) • x
  have hu_norm : ‖u‖ = r := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos ht_pos, div_mul_cancel₀ r hx_pos.ne']
  have huM : u ∈ M := hsub (by rw [Metric.mem_closedBall, dist_zero_right]; exact hu_norm.le)
  refine ⟨u, huM, by rw [dist_zero_right, hu_norm], ?_⟩
  rw [map_zero, dist_zero_right, map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos ht_pos]

/-- If `M : Set X` contains a centered closed ball `Metric.closedBall (0 : X) r` of positive
radius `0 < r` and `T : X →ₗ[𝕜] X` is nonexpansive on `M`, then `‖T x‖ ≤ ‖x‖` for all `x : X`. -/
theorem norm_le_of_nonexpansiveOn_ball {M : Set X} {r : ℝ}
    (hsub : Metric.closedBall (0 : X) r ⊆ M) (hr : 0 < r) {T : X →ₗ[𝕜] X}
    (hne : ∀ x ∈ M, ∀ y ∈ M, dist (T x) (T y) ≤ dist x y) :
    ∀ x : X, ‖T x‖ ≤ ‖x‖ := by
  intro x
  have h0M : (0 : X) ∈ M := hsub (Metric.mem_closedBall_self hr.le)
  by_cases hx : x = 0
  · subst hx
    simp
  · obtain ⟨u, huM, hu0, hTu0⟩ := radial_scaling_dist_eq hsub hr T hx
    have hmul : (r / ‖x‖) * ‖T x‖ ≤ r := by
      rw [← hTu0, ← hu0]
      exact hne u huM 0 h0M
    rw [div_mul_eq_mul_div, div_le_iff₀ (norm_pos_iff.mpr hx)] at hmul
    exact le_of_mul_le_mul_left hmul hr

/-- If `M : Set X` contains a centered closed ball `Metric.closedBall (0 : X) r` of positive
radius `0 < r` and `T : X →ₗ[𝕜] X` preserves all pairwise distances on `M`, then `T` is a global
isometry on `X`. -/
theorem isometry_of_nonexpansiveOn_ball {M : Set X} {r : ℝ}
    (hsub : Metric.closedBall (0 : X) r ⊆ M) (hr : 0 < r) {T : X →ₗ[𝕜] X}
    (hisom : ∀ x ∈ M, ∀ y ∈ M, dist (T x) (T y) = dist x y) :
    Isometry T := by
  refine AddMonoidHomClass.isometry_of_norm T fun x ↦ ?_
  have h0M : (0 : X) ∈ M := hsub (Metric.mem_closedBall_self hr.le)
  by_cases hx : x = 0
  · subst hx
    simp
  · obtain ⟨u, huM, hu0, hTu0⟩ := radial_scaling_dist_eq hsub hr T hx
    have hmul : (r / ‖x‖) * ‖T x‖ = r := by
      rw [← hTu0, ← hu0]
      exact hisom u huM 0 h0M
    rw [div_mul_eq_mul_div, div_eq_iff (norm_pos_iff.mpr hx).ne'] at hmul
    exact mul_left_cancel₀ hr.ne' hmul

/-- If `M : Set X` is LEC-plastic and contains a centered closed ball `Metric.closedBall (0 : X) r`
of positive radius `0 < r`, then every `𝕜`-linear map `T : X →ₗ[𝕜] X` mapping `M` bijectively onto
`M` and nonexpansive on `M` is a global isometry of `X`. -/
theorem isometry_of_isLECPlastic {M : Set X} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall (0 : X) r ⊆ M) (hM : NormedSpace.IsLECPlastic 𝕜 M)
    {T : X →ₗ[𝕜] X} (hbij : Set.BijOn T M M)
    (hne : ∀ x ∈ M, ∀ y ∈ M, dist (T x) (T y) ≤ dist x y) :
    Isometry T :=
  isometry_of_nonexpansiveOn_ball hsub hr (hM T hbij hne)

end AbsorbingAndBootstrap

end LinearMap

/-! ### Concrete Euclidean Positive Witness and Hilbert Ellipsoid Counterexample -/

namespace NormedSpace

section Witnesses

/-- **Positive finite-dimensional witness**: the closed unit ball in `EuclideanSpace ℝ (Fin 2)`
is LEC-plastic over `ℝ`. -/
theorem isLECPlastic_closedUnitBall_euclideanFinTwo :
    IsLECPlastic ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  isLECPlastic_closedBall_zero_one

/-- Strictly increasing positive weight sequence `w : ℤ → ℝ` bounded in `(1 / 2, 2)`,
defined by `w k = 1 / 2 + 1 / (2 - k)` for `k ≤ 0` and `w k = 2 - 1 / (k + 1)` for `k ≥ 1`. -/
noncomputable def bilateralEllipsoidWeight (k : ℤ) : ℝ :=
  if k ≤ 0 then 1 / 2 + 1 / (2 - k : ℝ) else 2 - 1 / (k + 1 : ℝ)

/-- Definitional unfolding of `NormedSpace.bilateralEllipsoidWeight`. -/
theorem bilateralEllipsoidWeight_def (k : ℤ) :
    bilateralEllipsoidWeight k =
      if k ≤ 0 then 1 / 2 + 1 / (2 - k : ℝ) else 2 - 1 / (k + 1 : ℝ) :=
  rfl

/-- Evaluation of `bilateralEllipsoidWeight` for nonpositive integers `k ≤ 0`. -/
@[simp]
theorem bilateralEllipsoidWeight_of_nonpos {k : ℤ} (hk : k ≤ 0) :
    bilateralEllipsoidWeight k = 1 / 2 + 1 / (2 - k : ℝ) := by
  dsimp [bilateralEllipsoidWeight]
  split_ifs
  rfl

/-- Evaluation of `bilateralEllipsoidWeight` for positive integers `0 < k`. -/
@[simp]
theorem bilateralEllipsoidWeight_of_pos {k : ℤ} (hk : 0 < k) :
    bilateralEllipsoidWeight k = 2 - 1 / (k + 1 : ℝ) := by
  dsimp [bilateralEllipsoidWeight]
  split_ifs with h
  · exact absurd h (not_le.mpr hk)
  · rfl

private lemma half_lt_bilateralEllipsoidWeight (k : ℤ) :
    1 / 2 < bilateralEllipsoidWeight k := by
  rcases le_or_gt k 0 with hk | hk
  · rw [bilateralEllipsoidWeight_of_nonpos hk]
    have hpos : (0 : ℝ) < 2 - (k : ℝ) := by
      exact_mod_cast (by omega : (0 : ℤ) < 2 - k)
    linarith [one_div_pos.mpr hpos]
  · rw [bilateralEllipsoidWeight_of_pos hk]
    have hge : (2 : ℝ) ≤ (k : ℝ) + 1 := by
      exact_mod_cast (by omega : (2 : ℤ) ≤ k + 1)
    have hle : 1 / ((k : ℝ) + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hge
    linarith

private lemma bilateralEllipsoidWeight_pos (k : ℤ) : 0 < bilateralEllipsoidWeight k := by
  linarith [half_lt_bilateralEllipsoidWeight k]

private lemma bilateralEllipsoidWeight_lt_two (k : ℤ) :
    bilateralEllipsoidWeight k < 2 := by
  rcases le_or_gt k 0 with hk | hk
  · rw [bilateralEllipsoidWeight_of_nonpos hk]
    have hge : (2 : ℝ) ≤ 2 - (k : ℝ) := by
      exact_mod_cast (by omega : (2 : ℤ) ≤ 2 - k)
    have hle : 1 / (2 - (k : ℝ)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hge
    linarith
  · rw [bilateralEllipsoidWeight_of_pos hk]
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by
      exact_mod_cast (by omega : (0 : ℤ) < k + 1)
    linarith [one_div_pos.mpr hpos]

private lemma bilateralEllipsoidWeight_lt_succ (k : ℤ) :
    bilateralEllipsoidWeight k < bilateralEllipsoidWeight (k + 1) := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [bilateralEllipsoidWeight_of_nonpos hk.le,
      bilateralEllipsoidWeight_of_nonpos (by omega : k + 1 ≤ 0)]
    have h1 : (0 : ℝ) < 2 - ((k + 1 : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (0 : ℤ) < 2 - (k + 1))
    have h2 : 2 - ((k + 1 : ℤ) : ℝ) < 2 - (k : ℝ) := by
      exact_mod_cast (by omega : 2 - (k + 1) < 2 - k)
    push_cast at h1 h2 ⊢
    linarith [one_div_lt_one_div_of_lt h1 h2]
  · simp only [le_refl, bilateralEllipsoidWeight_of_nonpos, Int.cast_zero, sub_zero,
      zero_add, zero_lt_one, bilateralEllipsoidWeight_of_pos, Int.cast_one]
    norm_num
  · rw [bilateralEllipsoidWeight_of_pos hk,
      bilateralEllipsoidWeight_of_pos (by omega : 0 < k + 1)]
    have h1 : (0 : ℝ) < (k : ℝ) + 1 := by
      exact_mod_cast (by omega : (0 : ℤ) < k + 1)
    have h2 : (k : ℝ) + 1 < ((k + 1 : ℤ) : ℝ) + 1 := by
      exact_mod_cast (by omega : k + 1 < (k + 1) + 1)
    push_cast at h1 h2 ⊢
    linarith [one_div_lt_one_div_of_lt h1 h2]

private lemma lpInt_sq_summable (x : lp (fun _ : ℤ ↦ ℝ) 2) :
    Summable fun k : ℤ ↦ (x k) ^ 2 := by
  have hs := (lp.memℓp x).summable (by simp : 0 < (2 : ℝ≥0∞).toReal)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hs

private lemma lpInt_norm_sq_eq_tsum (x : lp (fun _ : ℤ ↦ ℝ) 2) :
    ‖x‖ ^ 2 = ∑' k : ℤ, (x k) ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by simp : 0 < (2 : ℝ≥0∞).toReal) x
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using h

private lemma summable_weighted_sq (x : lp (fun _ : ℤ ↦ ℝ) 2) :
    Summable fun k : ℤ ↦ bilateralEllipsoidWeight k * (x k) ^ 2 := by
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (bilateralEllipsoidWeight_pos k).le (sq_nonneg (x k)))
    (fun k ↦ mul_le_mul_of_nonneg_right (bilateralEllipsoidWeight_lt_two k).le (sq_nonneg (x k)))
    ((lpInt_sq_summable x).mul_left 2)

/-- Weighted Hilbert ellipsoid `{x | ∑' k : ℤ, bilateralEllipsoidWeight k * (x k) ^ 2 ≤ 1}` in
`lp (fun _ : ℤ ↦ ℝ) 2`. -/
def bilateralEllipsoid : Set (lp (fun _ : ℤ ↦ ℝ) 2) :=
  {x | ∑' k : ℤ, bilateralEllipsoidWeight k * (x k) ^ 2 ≤ 1}

/-- Definitional unfolding of `NormedSpace.bilateralEllipsoid`. -/
theorem bilateralEllipsoid_def :
    bilateralEllipsoid =
      {x : lp (fun _ : ℤ ↦ ℝ) 2 | ∑' k : ℤ, bilateralEllipsoidWeight k * (x k) ^ 2 ≤ 1} :=
  rfl

/-- Membership characterization of `NormedSpace.bilateralEllipsoid`. -/
@[simp, grind =]
theorem mem_bilateralEllipsoid_iff {x : lp (fun _ : ℤ ↦ ℝ) 2} :
    x ∈ bilateralEllipsoid ↔ ∑' k : ℤ, bilateralEllipsoidWeight k * (x k) ^ 2 ≤ 1 :=
  Iff.rfl

/-- The weighted Hilbert ellipsoid `bilateralEllipsoid` contains the centered closed ball of radius
`1 / √2`. -/
theorem closedBall_subset_bilateralEllipsoid :
    Metric.closedBall (0 : lp (fun _ : ℤ ↦ ℝ) 2) (1 / Real.sqrt 2) ⊆ bilateralEllipsoid := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  rw [mem_bilateralEllipsoid_iff]
  have hle1 : ∑' k : ℤ, bilateralEllipsoidWeight k * (x k) ^ 2 ≤
      ∑' k : ℤ, 2 * (x k) ^ 2 :=
    (summable_weighted_sq x).tsum_le_tsum
      (fun k ↦ mul_le_mul_of_nonneg_right (bilateralEllipsoidWeight_lt_two k).le (sq_nonneg _))
      ((lpInt_sq_summable x).mul_left 2)
  have hle2 : ∑' k : ℤ, 2 * (x k) ^ 2 = 2 * ‖x‖ ^ 2 := by
    rw [tsum_mul_left, lpInt_norm_sq_eq_tsum]
  have hnorm_sq : ‖x‖ ^ 2 ≤ 1 / 2 := by
    calc ‖x‖ ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg x, (by positivity : 0 ≤ 1 / Real.sqrt 2)]) hx
      _ = 1 / 2 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  linarith

/-- The weighted Hilbert ellipsoid `bilateralEllipsoid` is contained in the centered closed ball of
radius `√2`. -/
theorem bilateralEllipsoid_subset_closedBall :
    bilateralEllipsoid ⊆ Metric.closedBall (0 : lp (fun _ : ℤ ↦ ℝ) 2) (Real.sqrt 2) := by
  intro x hx
  rw [mem_bilateralEllipsoid_iff] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hle1 : ∑' k : ℤ, (1 / 2 : ℝ) * (x k) ^ 2 ≤
      ∑' k : ℤ, bilateralEllipsoidWeight k * (x k) ^ 2 :=
    ((lpInt_sq_summable x).mul_left (1 / 2)).tsum_le_tsum
      (fun k ↦ mul_le_mul_of_nonneg_right
        (half_lt_bilateralEllipsoidWeight k).le (sq_nonneg _))
      (summable_weighted_sq x)
  have hle2 : ∑' k : ℤ, (1 / 2 : ℝ) * (x k) ^ 2 = (1 / 2) * ‖x‖ ^ 2 := by
    rw [tsum_mul_left, lpInt_norm_sq_eq_tsum]
  have hnorm_sq : ‖x‖ ^ 2 ≤ 2 := by linarith
  calc ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
    _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hnorm_sq

/-- Weighted bilateral right-shift on `lp (fun _ : ℤ ↦ ℝ) 2` preserving the quadratic form of
`bilateralEllipsoid` while strictly contracting `‖·‖`. -/
noncomputable def bilateralEllipsoidShift :
    lp (fun _ : ℤ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℤ ↦ ℝ) 2 where
  toFun x := ⟨fun m : ℤ ↦
    Real.sqrt (bilateralEllipsoidWeight (m - 1) / bilateralEllipsoidWeight m) * x (m - 1), by
    have hg : Memℓp (fun m : ℤ ↦ x (m - 1)) 2 := by
      rw [memℓp_gen_iff (by simp)]
      exact (Equiv.subRight (1 : ℤ)).summable_iff.mpr
        ((lp.memℓp x).summable (by simp : 0 < (2 : ℝ≥0∞).toReal))
    refine hg.mono' fun m ↦ ?_
    have hratio_lt : bilateralEllipsoidWeight (m - 1) / bilateralEllipsoidWeight m < 1 :=
      (div_lt_one (bilateralEllipsoidWeight_pos m)).mpr
        ((bilateralEllipsoidWeight_lt_succ (m - 1)).trans_eq (by ring_nf))
    have hsqrt_le :
        Real.sqrt (bilateralEllipsoidWeight (m - 1) / bilateralEllipsoidWeight m) ≤ 1 :=
      Real.sqrt_le_one.mpr hratio_lt.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ← Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hsqrt_le⟩
  map_add' x y := by
    ext m
    simp only [lp.coeFn_add, Pi.add_apply, mul_add]
  map_smul' c x := by
    ext m
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Definitional unfolding of `NormedSpace.bilateralEllipsoidShift`. -/
theorem bilateralEllipsoidShift_def (x : lp (fun _ : ℤ ↦ ℝ) 2) :
    (bilateralEllipsoidShift x : ℤ → ℝ) = fun m : ℤ ↦
      Real.sqrt (bilateralEllipsoidWeight (m - 1) / bilateralEllipsoidWeight m) * x (m - 1) :=
  rfl

/-- Coordinate evaluation of `NormedSpace.bilateralEllipsoidShift`. -/
@[simp, grind =]
theorem bilateralEllipsoidShift_apply (x : lp (fun _ : ℤ ↦ ℝ) 2) (m : ℤ) :
    bilateralEllipsoidShift x m =
      Real.sqrt (bilateralEllipsoidWeight (m - 1) / bilateralEllipsoidWeight m) *
        x (m - 1) :=
  rfl

private lemma shiftBackward_memℓp (y : lp (fun _ : ℤ ↦ ℝ) 2) :
    Memℓp (fun k : ℤ ↦
      Real.sqrt (bilateralEllipsoidWeight (k + 1) / bilateralEllipsoidWeight k) *
        y (k + 1)) 2 := by
  have hg : Memℓp (fun k : ℤ ↦ (2 : ℝ) * y (k + 1)) 2 := by
    rw [memℓp_gen_iff (by simp)]
    have hs : Summable fun k : ℤ ↦ ‖y (k + 1)‖ ^ (2 : ℝ≥0∞).toReal :=
      (Equiv.addRight (1 : ℤ)).summable_iff.mpr
        ((lp.memℓp y).summable (by simp : 0 < (2 : ℝ≥0∞).toReal))
    have hs' : Summable fun k : ℤ ↦ (4 : ℝ) * ‖y (k + 1)‖ ^ (2 : ℝ≥0∞).toReal := hs.mul_left 4
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hs'
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Real.norm_ofNat]
    linarith [sq_nonneg ‖y (k + 1)‖]
  refine hg.mono' fun k ↦ ?_
  have hnum : bilateralEllipsoidWeight (k + 1) < 2 := bilateralEllipsoidWeight_lt_two (k + 1)
  have hden : 1 / 2 < bilateralEllipsoidWeight k := half_lt_bilateralEllipsoidWeight k
  have hratio_le : bilateralEllipsoidWeight (k + 1) / bilateralEllipsoidWeight k ≤ 4 := by
    rw [div_le_iff₀ (bilateralEllipsoidWeight_pos k)]
    linarith
  have hsqrt_le :
      Real.sqrt (bilateralEllipsoidWeight (k + 1) / bilateralEllipsoidWeight k) ≤ 2 := by
    calc Real.sqrt (bilateralEllipsoidWeight (k + 1) / bilateralEllipsoidWeight k)
        ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hratio_le
      _ = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), norm_mul, Real.norm_ofNat]
  exact mul_le_mul_of_nonneg_right hsqrt_le (abs_nonneg (y (k + 1)))

private noncomputable def bilateralEllipsoidShiftInv (y : lp (fun _ : ℤ ↦ ℝ) 2) :
    lp (fun _ : ℤ ↦ ℝ) 2 :=
  ⟨fun k : ℤ ↦
    Real.sqrt (bilateralEllipsoidWeight (k + 1) / bilateralEllipsoidWeight k) * y (k + 1),
    shiftBackward_memℓp y⟩

private lemma bilateralEllipsoidShiftInv_apply (y : lp (fun _ : ℤ ↦ ℝ) 2) (k : ℤ) :
    bilateralEllipsoidShiftInv y k =
      Real.sqrt (bilateralEllipsoidWeight (k + 1) / bilateralEllipsoidWeight k) *
        y (k + 1) :=
  rfl

private lemma bilateralEllipsoidShiftInv_left (x : lp (fun _ : ℤ ↦ ℝ) 2) :
    bilateralEllipsoidShiftInv (bilateralEllipsoidShift x) = x := by
  ext k
  rw [bilateralEllipsoidShiftInv_apply, bilateralEllipsoidShift_apply, add_sub_cancel_right]
  have hp1 : 0 < bilateralEllipsoidWeight (k + 1) := bilateralEllipsoidWeight_pos (k + 1)
  have hp2 : 0 < bilateralEllipsoidWeight k := bilateralEllipsoidWeight_pos k
  rw [← mul_assoc, ← Real.sqrt_mul (div_nonneg hp1.le hp2.le)]
  have hmul : (bilateralEllipsoidWeight (k + 1) / bilateralEllipsoidWeight k) *
      (bilateralEllipsoidWeight k / bilateralEllipsoidWeight (k + 1)) = 1 := by
    field_simp [hp1.ne', hp2.ne']
  rw [hmul, Real.sqrt_one, one_mul]

private lemma bilateralEllipsoidShiftInv_right (y : lp (fun _ : ℤ ↦ ℝ) 2) :
    bilateralEllipsoidShift (bilateralEllipsoidShiftInv y) = y := by
  ext m
  rw [bilateralEllipsoidShift_apply, bilateralEllipsoidShiftInv_apply, sub_add_cancel]
  have hp1 : 0 < bilateralEllipsoidWeight (m - 1) := bilateralEllipsoidWeight_pos (m - 1)
  have hp2 : 0 < bilateralEllipsoidWeight m := bilateralEllipsoidWeight_pos m
  rw [← mul_assoc, ← Real.sqrt_mul (div_nonneg hp1.le hp2.le)]
  have hmul : (bilateralEllipsoidWeight (m - 1) / bilateralEllipsoidWeight m) *
      (bilateralEllipsoidWeight m / bilateralEllipsoidWeight (m - 1)) = 1 := by
    field_simp [hp1.ne', hp2.ne']
  rw [hmul, Real.sqrt_one, one_mul]

private lemma bilateralEllipsoidShift_quad_eq (x : lp (fun _ : ℤ ↦ ℝ) 2) :
    ∑' m : ℤ, bilateralEllipsoidWeight m * (bilateralEllipsoidShift x m) ^ 2 =
      ∑' k : ℤ, bilateralEllipsoidWeight k * (x k) ^ 2 := by
  have hterm : ∀ m : ℤ,
      bilateralEllipsoidWeight m * (bilateralEllipsoidShift x m) ^ 2 =
        bilateralEllipsoidWeight (m - 1) * (x (m - 1)) ^ 2 := by
    intro m
    rw [bilateralEllipsoidShift_apply, mul_pow,
      Real.sq_sqrt (div_nonneg (bilateralEllipsoidWeight_pos (m - 1)).le
        (bilateralEllipsoidWeight_pos m).le),
      ← mul_assoc, mul_div_cancel₀ _ (bilateralEllipsoidWeight_pos m).ne']
  simp_rw [hterm]
  exact (Equiv.subRight (1 : ℤ)).tsum_eq
    (fun k : ℤ ↦ bilateralEllipsoidWeight k * (x k) ^ 2)

/-- **Negative infinite-dimensional witness**: the weighted Hilbert ellipsoid `bilateralEllipsoid`
in `lp (fun _ : ℤ ↦ ℝ) 2` is not LEC-plastic over `ℝ`, even though it is a bounded, convex,
absorbing neighborhood of the origin. -/
theorem not_isLECPlastic_bilateralEllipsoid :
    ¬ IsLECPlastic ℝ bilateralEllipsoid := by
  intro hplastic
  have hbij : Set.BijOn bilateralEllipsoidShift bilateralEllipsoid bilateralEllipsoid := by
    refine ⟨fun x hx ↦ ?_, fun x₁ _ x₂ _ h ↦ ?_, fun y hy ↦ ?_⟩
    · rw [mem_bilateralEllipsoid_iff, bilateralEllipsoidShift_quad_eq]
      exact mem_bilateralEllipsoid_iff.mp hx
    · have h1 := congrArg bilateralEllipsoidShiftInv h
      simpa only [bilateralEllipsoidShiftInv_left] using h1
    · refine ⟨bilateralEllipsoidShiftInv y, ?_, bilateralEllipsoidShiftInv_right y⟩
      rw [mem_bilateralEllipsoid_iff, ← bilateralEllipsoidShift_quad_eq,
        bilateralEllipsoidShiftInv_right]
      exact mem_bilateralEllipsoid_iff.mp hy
  have hne : ∀ x ∈ bilateralEllipsoid, ∀ y ∈ bilateralEllipsoid,
      dist (bilateralEllipsoidShift x) (bilateralEllipsoidShift y) ≤ dist x y := by
    intro x _ y _
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    set z : lp (fun _ : ℤ ↦ ℝ) 2 := x - y
    have hsq_le : ∀ m : ℤ, (bilateralEllipsoidShift z m) ^ 2 ≤ (z (m - 1)) ^ 2 := by
      intro m
      rw [bilateralEllipsoidShift_apply, mul_pow,
        Real.sq_sqrt (div_nonneg (bilateralEllipsoidWeight_pos (m - 1)).le
          (bilateralEllipsoidWeight_pos m).le)]
      have hratio : bilateralEllipsoidWeight (m - 1) / bilateralEllipsoidWeight m ≤ 1 :=
        (div_le_one (bilateralEllipsoidWeight_pos m)).mpr
          ((bilateralEllipsoidWeight_lt_succ (m - 1)).trans_eq (by ring_nf)).le
      exact mul_le_of_le_one_left (sq_nonneg (z (m - 1))) hratio
    have hsum_shift : Summable fun m : ℤ ↦ (z (m - 1)) ^ 2 :=
      (Equiv.subRight (1 : ℤ)).summable_iff.mpr (lpInt_sq_summable z)
    have hnorm_sq : ‖bilateralEllipsoidShift z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [lpInt_norm_sq_eq_tsum, lpInt_norm_sq_eq_tsum]
      calc ∑' m : ℤ, (bilateralEllipsoidShift z m) ^ 2
          ≤ ∑' m : ℤ, (z (m - 1)) ^ 2 :=
            (lpInt_sq_summable (bilateralEllipsoidShift z)).tsum_le_tsum hsq_le hsum_shift
        _ = ∑' k : ℤ, (z k) ^ 2 :=
            (Equiv.subRight (1 : ℤ)).tsum_eq (fun k : ℤ ↦ (z k) ^ 2)
    exact le_of_sq_le_sq hnorm_sq (norm_nonneg z)
  let x₀ : lp (fun _ : ℤ ↦ ℝ) 2 := lp.single 2 (0 : ℤ) (1 : ℝ)
  have hx₀_mem : x₀ ∈ bilateralEllipsoid := by
    rw [mem_bilateralEllipsoid_iff]
    have hterm : ∀ k : ℤ,
        bilateralEllipsoidWeight k * (x₀ k) ^ 2 =
          if k = 0 then bilateralEllipsoidWeight 0 else 0 := by
      intro k
      simp only [x₀, lp.single_apply, Pi.single_apply]
      split_ifs with hk
      · subst hk; simp
      · simp
    simp_rw [hterm, tsum_ite_eq]
    simp only [le_refl, bilateralEllipsoidWeight_of_nonpos, Int.cast_zero, sub_zero]
    norm_num
  have h0_mem : (0 : lp (fun _ : ℤ ↦ ℝ) 2) ∈ bilateralEllipsoid := by
    rw [mem_bilateralEllipsoid_iff]
    simp
  have heq := hplastic bilateralEllipsoidShift hbij hne x₀ hx₀_mem 0 h0_mem
  have hdist0 : dist x₀ (0 : lp (fun _ : ℤ ↦ ℝ) 2) = 1 := by
    rw [dist_zero_right]
    simpa only [x₀, norm_one] using
      lp.norm_single (E := fun _ : ℤ ↦ ℝ) (by norm_num : (0 : ℝ≥0∞) < 2) (0 : ℤ) (1 : ℝ)
  have hshift_sq : ‖bilateralEllipsoidShift x₀‖ ^ 2 = 2 / 3 := by
    rw [lpInt_norm_sq_eq_tsum]
    have hterm : ∀ m : ℤ,
        (bilateralEllipsoidShift x₀ m) ^ 2 = if m = 1 then 2 / 3 else 0 := by
      intro m
      rw [bilateralEllipsoidShift_apply, mul_pow,
        Real.sq_sqrt (div_nonneg (bilateralEllipsoidWeight_pos (m - 1)).le
          (bilateralEllipsoidWeight_pos m).le)]
      simp only [x₀, lp.single_apply, Pi.single_apply]
      split_ifs with hm1 hm2
      · subst hm2
        norm_num
      · omega
      · omega
      · simp
    simp_rw [hterm, tsum_ite_eq]
  rw [map_zero, dist_zero_right, hdist0] at heq
  have hsq1 : ‖bilateralEllipsoidShift x₀‖ ^ 2 = 1 := by
    rw [heq, one_pow]
  linarith

end Witnesses

end NormedSpace
