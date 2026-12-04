module

public import PaperLib.Analysis.MvPolynomial.SphericalZonal

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Polar-Slice Disintegration on the Unit Sphere

For $n \ge 1$ we construct an explicit Borel-measurable Householder orthonormal frame on
$\mathbb{S}^{n-1} \subset \mathbb{R}^n$ (`Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1`) and
the associated geodesic-sphere parameterization `MvPolynomial.geodesicPoint`. For $n \ge 2$ we
prove frame-independence (`MvPolynomial.map_geodesicPoint_eq_of_isometry`) and the exact
polar-slice disintegration formula (`MvPolynomial.lintegral_toSphere_eq_polarSlice`) for the polar
surface measure `volume.toSphere` (`σₛ n`) about any center $x \in \mathbb{S}^{n-1}$:
$$
\int_{\mathbb{S}^{n-1}} F(y)\,d\sigma_n(y) =
  \omega_{n-2} \int_0^\pi \sin^{n-2}\theta
    \left(\int_{\mathbb{S}^{n-2}} F(\cos\theta\,x + \sin\theta\,U_x(\xi))
      \,d\bar{\sigma}_{n-1}(\xi)\right)
  d\theta.
$$

## Main declarations

* `MvPolynomial.northPoleS`, `MvPolynomial.tailEmbed`, `MvPolynomial.householderEquiv`,
  `MvPolynomial.geodesicPoint`.
* `MvPolynomial.inner_geodesicPoint`, `MvPolynomial.map_geodesicPoint_eq_of_isometry`.
* `MvPolynomial.lintegral_toSphere_eq_polarSlice`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set TauCeti TauCeti.Probability
open scoped ENNReal Nat RealInnerProductSpace Topology

namespace MvPolynomial

local macro "𝔼 " n:term:arg : term => `(EuclideanSpace ℝ (Fin $n))
local macro "𝕊 " n:term:arg : term => `(sphere (0 : EuclideanSpace ℝ (Fin $n)) 1)
local macro "σₛ " n:term:arg : term =>
  `(MeasureTheory.Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin $n))))

/-! ### Explicit Borel-measurable orthonormal frame and geodesic sphere coordinates -/

/-- Helper witness that `EuclideanSpace ℝ (Fin m)` is nontrivial whenever `1 ≤ m`. -/
lemma nontrivial_euclideanSpace_of_one_le {m : ℕ} (hm : 1 ≤ m) : Nontrivial (𝔼 m) :=
  ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0, fun h ↦ by
    have := congrArg (fun v : 𝔼 m ↦ v ⟨0, by omega⟩) h; simp at this⟩⟩

/-- Inner product of two points on `𝕊 n` lies in `[-1, 1]`. -/
lemma inner_mem_Icc_of_mem_sphere {n : ℕ} (x y : 𝕊 n) :
    ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ ∈ Icc (-1 : ℝ) 1 := by
  have h := abs_real_inner_le_norm (x : 𝔼 n) (y : 𝔼 n)
  rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, mul_one] at h
  exact abs_le.mp h

/-- North pole `e_0` on $\mathbb{S}^{n-1}$ (`1 ≤ n`). -/
def northPoleS {n : ℕ} (hn : 1 ≤ n) : 𝕊 n :=
  ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩

/-- Definitional unfolding of `MvPolynomial.northPoleS`. -/
theorem northPoleS_def {n : ℕ} (hn : 1 ≤ n) :
    (northPoleS hn : 𝔼 n) = EuclideanSpace.single ⟨0, by omega⟩ 1 := rfl

/-- Canonical orthogonal embedding `𝔼 (n - 1) →ₗᵢ[ℝ] 𝔼 n` onto the last `n - 1` coordinates
(orthogonal to `e_0`). -/
def tailEmbed {n : ℕ} (hn : 1 ≤ n) : 𝔼 (n - 1) →ₗᵢ[ℝ] 𝔼 n where
  toLinearMap :=
    { toFun := fun v ↦ WithLp.toLp 2 fun i : Fin n ↦
        if h : i.val = 0 then 0 else v ⟨i.val - 1, by omega⟩
      map_add' := fun u v ↦ by
        ext i; simp only [PiLp.add_apply]; split_ifs <;> simp
      map_smul' := fun c v ↦ by
        ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }
  norm_map' := fun v ↦ by
    change ‖WithLp.toLp 2 (fun i : Fin n ↦
      if h : i.val = 0 then (0 : ℝ) else v ⟨i.val - 1, by omega⟩)‖ = ‖v‖
    have hsq : ‖WithLp.toLp 2 (fun i : Fin n ↦
        if h : i.val = 0 then (0 : ℝ) else v ⟨i.val - 1, by omega⟩)‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      let e : Fin n ≃ Fin ((n - 1) + 1) := finCongr (by omega)
      rw [← Equiv.sum_comp e.symm, Fin.sum_univ_succ]
      simp [e]
    nlinarith [norm_nonneg v,
      norm_nonneg (WithLp.toLp 2 (fun i : Fin n ↦
        if h : i.val = 0 then (0 : ℝ) else v ⟨i.val - 1, by omega⟩))]

/-- First coordinate of `tailEmbed hn v` vanishes. -/
@[simp, grind =] theorem tailEmbed_apply_zero {n : ℕ} (hn : 1 ≤ n) (v : 𝔼 (n - 1)) :
    (tailEmbed hn v) ⟨0, by omega⟩ = 0 := by
  simp [tailEmbed]

/-- `tailEmbed hn v` is orthogonal to `northPoleS hn`. -/
@[simp, grind =] theorem inner_northPoleS_tailEmbed {n : ℕ} (hn : 1 ≤ n) (v : 𝔼 (n - 1)) :
    ⟪(northPoleS hn : 𝔼 n), tailEmbed hn v⟫ = 0 := by
  simp [northPoleS, EuclideanSpace.inner_single_left, tailEmbed_apply_zero]

/-- Explicit Borel-measurable Householder orthogonal map sending `e_0` to `x`:
if `x = e_0` it is the identity, otherwise the reflection across `(e_0 - x)ᗮ`. -/
def householderEquiv {n : ℕ} (hn : 1 ≤ n) (x : 𝕊 n) : (𝔼 n) ≃ₗᵢ[ℝ] (𝔼 n) :=
  (ℝ ∙ ((northPoleS hn : 𝔼 n) - (x : 𝔼 n)))ᗮ.reflection

/-- `householderEquiv hn x` maps `northPoleS hn` to `x`. -/
@[simp, grind =] theorem householderEquiv_northPole {n : ℕ} (hn : 1 ≤ n) (x : 𝕊 n) :
    householderEquiv hn x (northPoleS hn : 𝔼 n) = (x : 𝔼 n) :=
  Submodule.reflection_sub
    ((norm_eq_of_mem_sphere (northPoleS hn)).trans (norm_eq_of_mem_sphere x).symm)

/-- Explicit closed-form formula for `householderEquiv`. -/
theorem householderEquiv_apply {n : ℕ} (hn : 1 ≤ n) (x : 𝕊 n) (v : 𝔼 n) :
    householderEquiv hn x v =
      if (x : 𝔼 n) = (northPoleS hn : 𝔼 n) then v
      else v - (2 * ⟪(northPoleS hn : 𝔼 n) - (x : 𝔼 n), v⟫ /
          ‖(northPoleS hn : 𝔼 n) - (x : 𝔼 n)‖ ^ 2) • ((northPoleS hn : 𝔼 n) - (x : 𝔼 n)) := by
  set u : 𝔼 n := (northPoleS hn : 𝔼 n) - (x : 𝔼 n)
  by_cases hx : (x : 𝔼 n) = (northPoleS hn : 𝔼 n)
  · simp only [hx, ↓reduceIte, householderEquiv, sub_self]
    exact Submodule.reflection_mem_subspace_eq_self (by simp)
  · simp only [hx, ↓reduceIte, householderEquiv]
    have hrefl : (ℝ ∙ u)ᗮ.reflection v = 2 • (ℝ ∙ u)ᗮ.starProjection v - v := by
      simp [Submodule.reflection_apply]
    have hproj : (ℝ ∙ u)ᗮ.starProjection v = v - (ℝ ∙ u).starProjection v :=
      eq_sub_of_add_eq' (Submodule.starProjection_add_starProjection_orthogonal (K := ℝ ∙ u) v)
    have hspan : (ℝ ∙ u).starProjection v = (⟪u, v⟫ / ‖u‖ ^ 2) • u := by
      rw [Submodule.starProjection_singleton]; rfl
    rw [hrefl, hproj, hspan]; module

/-- Helper: `cos θ • x + sin θ • v` has unit norm when `x, v` are orthonormal unit vectors. -/
theorem norm_cos_smul_add_sin_smul {n : ℕ} (θ : ℝ) (x v : 𝔼 n) (hx : ‖x‖ = 1) (hv : ‖v‖ = 1)
    (horth : ⟪x, v⟫ = 0) : ‖Real.cos θ • x + Real.sin θ • v‖ = 1 := by
  have hsq : ‖Real.cos θ • x + Real.sin θ • v‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero, mul_zero,
      add_zero, norm_smul, norm_smul, hx, hv, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (Real.cos θ • x + Real.sin θ • v)]

/-- Explicit point on the geodesic sphere `{y ∈ 𝕊 n : ⟪x, y⟫ = cos θ}` parameterized by
`ξ : 𝕊 (n - 1)` using `householderEquiv`. -/
def geodesicPoint {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) (x : 𝕊 n) (ξ : 𝕊 (n - 1)) : 𝕊 n :=
  ⟨Real.cos θ • (x : 𝔼 n) + Real.sin θ • householderEquiv hn x (tailEmbed hn (ξ : 𝔼 (n - 1))),
    mem_sphere_zero_iff_norm.mpr <| norm_cos_smul_add_sin_smul θ (x : 𝔼 n) _
      (norm_eq_of_mem_sphere x)
      (by rw [LinearIsometryEquiv.norm_map, (tailEmbed hn).norm_map, norm_eq_of_mem_sphere ξ])
      (by rw [← householderEquiv_northPole hn x, LinearIsometryEquiv.inner_map_map,
            inner_northPoleS_tailEmbed])⟩

/-- Definitional unfolding of `MvPolynomial.geodesicPoint` in ambient `𝔼 n`. -/
theorem geodesicPoint_val {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) (x : 𝕊 n) (ξ : 𝕊 (n - 1)) :
    (geodesicPoint hn θ x ξ : 𝔼 n) =
      Real.cos θ • (x : 𝔼 n) +
        Real.sin θ • householderEquiv hn x (tailEmbed hn (ξ : 𝔼 (n - 1))) :=
  rfl

/-- Every `geodesicPoint hn θ x ξ` satisfies `⟪x, y⟫ = cos θ`. -/
@[simp, grind =] theorem inner_geodesicPoint {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) (x : 𝕊 n)
    (ξ : 𝕊 (n - 1)) : ⟪(x : 𝔼 n), (geodesicPoint hn θ x ξ : 𝔼 n)⟫ = Real.cos θ := by
  have horth : ⟪(x : 𝔼 n), householderEquiv hn x (tailEmbed hn (ξ : 𝔼 (n - 1)))⟫ = 0 := by
    rw [← householderEquiv_northPole hn x, LinearIsometryEquiv.inner_map_map,
      inner_northPoleS_tailEmbed]
  simp only [geodesicPoint, inner_add_right, inner_smul_right, horth, mul_zero, add_zero,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow, mul_one]

/-- Continuity of `ξ ↦ geodesicPoint hn θ x ξ` for fixed `(θ, x)`. -/
theorem continuous_geodesicPoint_right {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) (x : 𝕊 n) :
    Continuous (geodesicPoint hn θ x) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_const.add (continuous_smul.comp (continuous_const.prodMk
    ((householderEquiv hn x).continuous.comp
      ((tailEmbed hn).continuous.comp continuous_subtype_val))))

/-- Joint continuity of `(θ, ξ) ↦ geodesicPoint hn θ x ξ` for fixed `x`. -/
theorem continuous_geodesicPoint_fixed_x {n : ℕ} (hn : 1 ≤ n) (x : 𝕊 n) :
    Continuous fun q : ℝ × (𝕊 (n - 1)) ↦ geodesicPoint hn q.1 x q.2 := by
  refine Continuous.subtype_mk ?_ _
  exact (continuous_smul.comp ((Real.continuous_cos.comp continuous_fst).prodMk
    continuous_const)).add (continuous_smul.comp ((Real.continuous_sin.comp continuous_fst).prodMk
      ((householderEquiv hn x).continuous.comp
        ((tailEmbed hn).continuous.comp (continuous_subtype_val.comp continuous_snd)))))

/-- Joint measurability of `(x, ξ) ↦ geodesicPoint hn θ x ξ` for fixed `θ`. -/
theorem measurable_geodesicPoint_fixed_theta {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    Measurable fun p : (𝕊 n) × (𝕊 (n - 1)) ↦ geodesicPoint hn θ p.1 p.2 := by
  have hfn : (fun p : (𝕊 n) × (𝕊 (n - 1)) ↦ (geodesicPoint hn θ p.1 p.2 : 𝔼 n)) =
      fun p ↦ if (p.1 : 𝔼 n) = (northPoleS hn : 𝔼 n) then
        Real.cos θ • (p.1 : 𝔼 n) + Real.sin θ • tailEmbed hn (p.2 : 𝔼 (n - 1))
      else
        Real.cos θ • (p.1 : 𝔼 n) + Real.sin θ • (tailEmbed hn (p.2 : 𝔼 (n - 1)) -
          (2 * ⟪(northPoleS hn : 𝔼 n) - (p.1 : 𝔼 n), tailEmbed hn (p.2 : 𝔼 (n - 1))⟫ /
            ‖(northPoleS hn : 𝔼 n) - (p.1 : 𝔼 n)‖ ^ 2) •
            ((northPoleS hn : 𝔼 n) - (p.1 : 𝔼 n))) := by
    ext p; simp only [geodesicPoint_val, householderEquiv_apply]; split_ifs <;> rfl
  refine Measurable.subtype_mk ?_
  change Measurable fun p : (𝕊 n) × (𝕊 (n - 1)) ↦ (geodesicPoint hn θ p.1 p.2 : 𝔼 n)
  rw [hfn]
  have hset : MeasurableSet {p : (𝕊 n) × (𝕊 (n - 1)) | (p.1 : 𝔼 n) = (northPoleS hn : 𝔼 n)} :=
    (isClosed_eq (continuous_subtype_val.comp continuous_fst) continuous_const).measurableSet
  exact Measurable.ite hset (by fun_prop) (by fun_prop)

/-- Joint measurability of `((θ, x), ξ) ↦ geodesicPoint hn θ x ξ`. -/
theorem measurable_geodesicPoint_uncurry {n : ℕ} (hn : 1 ≤ n) :
    Measurable fun q : (ℝ × (𝕊 n)) × (𝕊 (n - 1)) ↦ geodesicPoint hn q.1.1 q.1.2 q.2 := by
  have hfn : (fun q : (ℝ × (𝕊 n)) × (𝕊 (n - 1)) ↦ (geodesicPoint hn q.1.1 q.1.2 q.2 : 𝔼 n)) =
      fun q ↦ if (q.1.2 : 𝔼 n) = (northPoleS hn : 𝔼 n) then
        Real.cos q.1.1 • (q.1.2 : 𝔼 n) + Real.sin q.1.1 • tailEmbed hn (q.2 : 𝔼 (n - 1))
      else
        Real.cos q.1.1 • (q.1.2 : 𝔼 n) + Real.sin q.1.1 • (tailEmbed hn (q.2 : 𝔼 (n - 1)) -
          (2 * ⟪(northPoleS hn : 𝔼 n) - (q.1.2 : 𝔼 n), tailEmbed hn (q.2 : 𝔼 (n - 1))⟫ /
            ‖(northPoleS hn : 𝔼 n) - (q.1.2 : 𝔼 n)‖ ^ 2) •
            ((northPoleS hn : 𝔼 n) - (q.1.2 : 𝔼 n))) := by
    ext q; simp only [geodesicPoint_val, householderEquiv_apply]; split_ifs <;> rfl
  refine Measurable.subtype_mk ?_
  change Measurable fun q : (ℝ × (𝕊 n)) × (𝕊 (n - 1)) ↦ (geodesicPoint hn q.1.1 q.1.2 q.2 : 𝔼 n)
  rw [hfn]
  have hset : MeasurableSet {q : (ℝ × (𝕊 n)) × (𝕊 (n - 1)) |
      (q.1.2 : 𝔼 n) = (northPoleS hn : 𝔼 n)} :=
    (isClosed_eq (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
      continuous_const).measurableSet
  exact Measurable.ite hset (by fun_prop) (by fun_prop)

/-- Any orthogonal frame `U : 𝔼 n ≃ₗᵢ[ℝ] 𝔼 n` with `U e_0 = x` gives the same pushforward of
`uniformSphereMeasure (𝔼 (n - 1))` on the geodesic sphere `{y : ⟪x, y⟫ = cos θ}`. -/
theorem map_geodesicPoint_eq_of_isometry {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) (x : 𝕊 n)
    (U : (𝔼 n) ≃ₗᵢ[ℝ] (𝔼 n)) (hU : U (northPoleS hn : 𝔼 n) = (x : 𝔼 n)) :
    (uniformSphereMeasure (𝔼 (n - 1))).map (geodesicPoint hn θ x) =
      (uniformSphereMeasure (𝔼 (n - 1))).map (fun ξ : 𝕊 (n - 1) ↦
        (⟨Real.cos θ • (x : 𝔼 n) + Real.sin θ • U (tailEmbed hn (ξ : 𝔼 (n - 1))),
          mem_sphere_zero_iff_norm.mpr <| norm_cos_smul_add_sin_smul θ (x : 𝔼 n) _
            (norm_eq_of_mem_sphere x)
            (by rw [U.norm_map, (tailEmbed hn).norm_map, norm_eq_of_mem_sphere ξ])
            (by rw [← hU, U.inner_map_map, inner_northPoleS_tailEmbed])⟩ : 𝕊 n)) := by
  let V : (𝔼 n) ≃ₗᵢ[ℝ] (𝔼 n) := (householderEquiv hn x).trans U.symm
  have hV0 : V (northPoleS hn : 𝔼 n) = (northPoleS hn : 𝔼 n) := by
    simp [V, householderEquiv_northPole, ← hU]
  have hV_coord0 (v : 𝔼 (n - 1)) : (V (tailEmbed hn v)) ⟨0, by omega⟩ = 0 := by
    have : ⟪(northPoleS hn : 𝔼 n), V (tailEmbed hn v)⟫ = 0 := by
      rw [← hV0, V.inner_map_map, inner_northPoleS_tailEmbed]
    simpa [northPoleS, EuclideanSpace.inner_single_left] using this
  let Wfun (v : 𝔼 (n - 1)) : 𝔼 (n - 1) :=
    WithLp.toLp 2 fun j : Fin (n - 1) ↦ (V (tailEmbed hn v)) ⟨j.val + 1, by omega⟩
  have htail_W (v : 𝔼 (n - 1)) : tailEmbed hn (Wfun v) = V (tailEmbed hn v) := by
    ext i
    change (if h : i.val = 0 then (0 : ℝ) else Wfun v ⟨i.val - 1, by omega⟩) =
      (V (tailEmbed hn v)) i
    split_ifs with h0
    · rw [show i = ⟨0, by omega⟩ from Fin.ext h0, hV_coord0]
    · simp only [Wfun]
      have hidx : (⟨i.val - 1 + 1, by omega⟩ : Fin n) = i :=
        Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0))
      change (V (tailEmbed hn v)) ⟨i.val - 1 + 1, by omega⟩ = (V (tailEmbed hn v)) i
      rw [hidx]
  have hW_norm (v : 𝔼 (n - 1)) : ‖Wfun v‖ = ‖v‖ := by
    rw [← (tailEmbed hn).norm_map (Wfun v), htail_W, V.norm_map, (tailEmbed hn).norm_map]
  let Wlin : 𝔼 (n - 1) →ₗᵢ[ℝ] 𝔼 (n - 1) :=
    { toFun := Wfun
      map_add' := fun u v ↦ by ext j; simp [Wfun, map_add]
      map_smul' := fun c v ↦ by ext j; simp [Wfun, map_smul]
      norm_map' := hW_norm }
  let W : 𝔼 (n - 1) ≃ₗᵢ[ℝ] 𝔼 (n - 1) :=
    { LinearEquiv.ofBijective Wlin.toLinearMap
        ⟨Wlin.injective, LinearMap.injective_iff_surjective.mp Wlin.injective⟩ with
      norm_map' := hW_norm }
  have hUW (ξ : 𝕊 (n - 1)) :
      U (tailEmbed hn (W (ξ : 𝔼 (n - 1)))) =
        householderEquiv hn x (tailEmbed hn (ξ : 𝔼 (n - 1))) := by
    change U (tailEmbed hn (Wfun (ξ : 𝔼 (n - 1)))) = _
    rw [htail_W]; simp [V]
  let φU : 𝕊 (n - 1) → 𝕊 n := fun ξ ↦
    ⟨Real.cos θ • (x : 𝔼 n) + Real.sin θ • U (tailEmbed hn (ξ : 𝔼 (n - 1))),
      mem_sphere_zero_iff_norm.mpr <| norm_cos_smul_add_sin_smul θ (x : 𝔼 n) _
        (norm_eq_of_mem_sphere x)
        (by rw [U.norm_map, (tailEmbed hn).norm_map, norm_eq_of_mem_sphere ξ])
        (by rw [← hU, U.inner_map_map, inner_northPoleS_tailEmbed])⟩
  have hφU_cont : Continuous φU := by
    refine Continuous.subtype_mk ?_ _
    have hlin : Continuous fun ξ : 𝕊 (n - 1) ↦ U (tailEmbed hn (ξ : 𝔼 (n - 1))) :=
      U.continuous.comp ((tailEmbed hn).continuous.comp continuous_subtype_val)
    exact continuous_const.add (continuous_smul.comp (continuous_const.prodMk hlin))
  have hcomp : geodesicPoint hn θ x = φU ∘ Subtype.map W (fun ξ hξ ↦ by simpa using hξ) := by
    ext ξ; simp only [Function.comp_apply, geodesicPoint, φU, Subtype.map_coe, hUW]
  rw [hcomp, ← Measure.map_map hφU_cont.measurable (W.continuous.measurable.subtype_map _),
    W.map_uniformSphereMeasure]

/-! ### Polar-slice disintegration of `σₛ n` -/

section PolarSlice

/-- Linear isometry splitting `𝔼 n` into `WithLp 2 (ℝ × 𝔼 (n - 1))` (`1 ≤ n`). -/
private def splitFirstCoordEquiv {n : ℕ} (hn : 1 ≤ n) :
    𝔼 n ≃ₗᵢ[ℝ] WithLp 2 (ℝ × 𝔼 (n - 1)) :=
  { toFun := fun v ↦ WithLp.toLp 2
      (v ⟨0, by omega⟩, WithLp.toLp 2 fun j : Fin (n - 1) ↦ v ⟨j.val + 1, by omega⟩)
    invFun := fun p ↦ (WithLp.ofLp p).1 • (northPoleS hn : 𝔼 n) + tailEmbed hn (WithLp.ofLp p).2
    left_inv := fun v ↦ by
      ext i
      change v ⟨0, by omega⟩ * (EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)) i +
        (if h : i.val = 0 then (0 : ℝ) else v ⟨i.val - 1 + 1, by omega⟩) = v i
      by_cases h0 : i.val = 0
      · rw [show i = ⟨0, by omega⟩ from Fin.ext h0]; simp
      · have hne : i ≠ ⟨0, by omega⟩ := fun h ↦ h0 (congrArg Fin.val h)
        have hidx : (⟨i.val - 1 + 1, by omega⟩ : Fin n) = i :=
          Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0))
        rw [PiLp.single_apply, ite_eq_right hne, dite_eq_right h0, mul_zero, zero_add, hidx]
    right_inv := fun p ↦ by
      rcases p with ⟨⟨z, w⟩⟩
      apply WithLp.ofLp_injective 2
      ext
      · simp [northPoleS, tailEmbed_apply_zero]
      · rename_i j
        change z * (EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)) ⟨j.val + 1, by omega⟩ +
          (if h : j.val + 1 = 0 then (0 : ℝ) else w ⟨j.val + 1 - 1, by omega⟩) = w j
        have hne : (⟨j.val + 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp only at hv; omega
        have hidx : (⟨j.val + 1 - 1, by omega⟩ : Fin (n - 1)) = j :=
          Fin.ext (Nat.add_sub_cancel _ 1)
        rw [PiLp.single_apply, ite_eq_right hne, mul_zero, zero_add,
          dite_eq_right (by omega), hidx]
    map_add' := fun u v ↦ by apply WithLp.ofLp_injective 2; ext <;> simp
    map_smul' := fun c v ↦ by apply WithLp.ofLp_injective 2; ext <;> simp
    norm_map' := fun v ↦ by
      change ‖WithLp.toLp 2 (v ⟨0, by omega⟩,
        WithLp.toLp 2 fun j : Fin (n - 1) ↦ v ⟨j.val + 1, by omega⟩)‖ = ‖v‖
      have hsq : ‖WithLp.toLp 2 (v ⟨0, by omega⟩,
          WithLp.toLp 2 fun j : Fin (n - 1) ↦ v ⟨j.val + 1, by omega⟩)‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        let e : Fin n ≃ Fin ((n - 1) + 1) := finCongr (by omega)
        rw [← Equiv.sum_comp e.symm, Fin.sum_univ_succ]
        simp only [Real.norm_eq_abs, sq_abs]
        congr 1
      nlinarith [norm_nonneg v, norm_nonneg (WithLp.toLp 2 (v ⟨0, by omega⟩,
        WithLp.toLp 2 fun j : Fin (n - 1) ↦ v ⟨j.val + 1, by omega⟩))] }

private lemma lintegral_gaussian_radial_ne_zero_ne_top (n : ℕ) :
    (∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (n - 1)) * ENNReal.ofReal (Real.exp (-r ^ 2))) ≠ 0 ∧
    (∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (n - 1)) * ENNReal.ofReal (Real.exp (-r ^ 2))) ≠ ∞ := by
  constructor
  · have hlt : 0 < ∫⁻ r in Ioo (1 : ℝ) 2, ENNReal.ofReal (Real.exp (-4)) := by
      rw [setLIntegral_const, Real.volume_Ioo]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
        (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    have hle : ∫⁻ r in Ioo (1 : ℝ) 2, ENNReal.ofReal (Real.exp (-4)) ≤
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) * ENNReal.ofReal (Real.exp (-r ^ 2)) := by
      refine (setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_).trans
        (lintegral_mono_set fun r hr ↦ lt_trans zero_lt_one hr.1)
      have h1 : (1 : ℝ) ≤ r ^ (n - 1) := one_le_pow₀ hr.1.le
      have h2 : Real.exp (-4) ≤ Real.exp (-r ^ 2) := Real.exp_le_exp.mpr (by nlinarith [hr.1, hr.2])
      rw [← ENNReal.ofReal_mul (pow_nonneg (by linarith [hr.1]) _)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [Real.exp_pos (-4)])
    exact ne_of_gt (hlt.trans_le hle)
  · have hle : (∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (n - 1)) * ENNReal.ofReal (Real.exp (-r ^ 2))) ≤
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp 1 * ((n - 1)! : ℝ) * Real.exp (-r / 2)) := by
      refine setLIntegral_mono' measurableSet_Ioi fun r hr ↦ ?_
      have hr0 : 0 ≤ r := le_of_lt hr
      have hexp1 : r ^ (n - 1) / ((n - 1)! : ℝ) ≤ Real.exp r :=
        Real.pow_div_factorial_le_exp r hr0 (n - 1)
      have hexp2 : Real.exp (-r ^ 2) ≤ Real.exp (1 - 2 * r) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (r - 1)])
      have hfac : (0 : ℝ) < ((n - 1)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hprod : r ^ (n - 1) * Real.exp (-r ^ 2) ≤
          Real.exp 1 * ((n - 1)! : ℝ) * Real.exp (-r / 2) := by
        have h1 : r ^ (n - 1) ≤ ((n - 1)! : ℝ) * Real.exp r := by
          have := (div_le_iff₀ hfac).mp hexp1; linarith
        calc r ^ (n - 1) * Real.exp (-r ^ 2)
            ≤ (((n - 1)! : ℝ) * Real.exp r) * Real.exp (1 - 2 * r) :=
              mul_le_mul h1 hexp2 (Real.exp_pos _).le (by positivity)
          _ = Real.exp 1 * ((n - 1)! : ℝ) * Real.exp (-r) := by
              rw [mul_assoc, ← Real.exp_add, mul_comm (Real.exp 1), mul_assoc, ← Real.exp_add]
              congr 2; ring
          _ ≤ Real.exp 1 * ((n - 1)! : ℝ) * Real.exp (-r / 2) := by gcongr; linarith
      rw [← ENNReal.ofReal_mul (pow_nonneg hr0 _)]
      exact ENNReal.ofReal_le_ofReal hprod
    refine ne_top_of_le_ne_top ?_ hle
    have h0 : IntegrableOn (fun r : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * r)) (Ioi 0) volume :=
      integrableOn_exp_mul_Ioi (by norm_num) 0
    have hint : IntegrableOn (fun r : ℝ ↦ Real.exp 1 * ((n - 1)! : ℝ) * Real.exp (-r / 2))
        (Ioi 0) volume :=
      (h0.const_mul (Real.exp 1 * ((n - 1)! : ℝ))).congr
        (ae_of_all _ fun r ↦ by dsimp only; congr 2; ring)
    have hfin := hint.hasFiniteIntegral
    rw [HasFiniteIntegral] at hfin
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun r ↦ ?_) hfin)
    rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]

/-- 2D polar coordinate factorization of the half-plane integral appearing in `polarSlice`. -/
private lemma lintegral_halfPlane_polar {n : ℕ} (hn : 2 ≤ n) {K : ℝ → ℝ≥0∞} (hK : Measurable K) :
    (∫⁻ p : ℝ × ℝ,
      if 0 < p.2 then
        ENNReal.ofReal (p.2 ^ (n - 2)) * ENNReal.ofReal (Real.exp (-(p.1 ^ 2 + p.2 ^ 2))) *
          K (Real.arccos (p.1 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2)))
      else 0) =
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) * ENNReal.ofReal (Real.exp (-r ^ 2))) *
        ∫⁻ θ in Ioo (0 : ℝ) Real.pi, ENNReal.ofReal ((Real.sin θ) ^ (n - 2)) * K θ := by
  let H : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    if 0 < p.2 then
      ENNReal.ofReal (p.2 ^ (n - 2)) * ENNReal.ofReal (Real.exp (-(p.1 ^ 2 + p.2 ^ 2))) *
        K (Real.arccos (p.1 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2)))
    else 0
  have hH_meas : Measurable H := by
    refine Measurable.ite (isOpen_lt continuous_const continuous_snd).measurableSet
      ?_ measurable_const
    exact ((ENNReal.measurable_ofReal.comp (measurable_snd.pow_const _)).mul
      (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)).neg)))).mul
      (hK.comp (Real.continuous_arccos.measurable.comp
        (measurable_fst.div (Real.continuous_sqrt.measurable.comp
          ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))))))
  have hpol_meas : Measurable (polarCoord.symm : ℝ × ℝ → ℝ × ℝ) := by
    have : (polarCoord.symm : ℝ × ℝ → ℝ × ℝ) = fun p ↦ (p.1 * Real.cos p.2, p.1 * Real.sin p.2) :=
      funext fun p ↦ polarCoord_symm_apply p
    rw [this]
    exact (measurable_fst.mul (Real.continuous_cos.measurable.comp measurable_snd)).prodMk
      (measurable_fst.mul (Real.continuous_sin.measurable.comp measurable_snd))
  change ∫⁻ p : ℝ × ℝ, H p ∂volume = _
  rw [← lintegral_comp_polarCoord_symm H, polarCoord_target, Measure.volume_eq_prod,
    ← Measure.prod_restrict]
  simp_rw [smul_eq_mul]
  have hmeas_pol : Measurable fun q : ℝ × ℝ ↦ ENNReal.ofReal q.1 * H (polarCoord.symm q) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul (hH_meas.comp hpol_meas)
  rw [lintegral_prod _ hmeas_pol.aemeasurable]
  have hinner : ∀ r ∈ Ioi (0 : ℝ),
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r * H (polarCoord.symm (r, θ)) =
        ENNReal.ofReal (r ^ (n - 1)) * ENNReal.ofReal (Real.exp (-r ^ 2)) *
          ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
            ENNReal.ofReal ((Real.sin θ) ^ (n - 2)) * K θ := fun r hr ↦ by
    have hrpos : 0 < r := mem_Ioi.mp hr
    have hsub : Ioo (0 : ℝ) Real.pi ⊆ Ioo (-Real.pi) Real.pi :=
      fun θ hθ ↦ ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hcut : ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r * H (polarCoord.symm (r, θ)) =
        ∫⁻ θ in Ioo (0 : ℝ) Real.pi, ENNReal.ofReal r * H (polarCoord.symm (r, θ)) := by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun θ ↦ ?_
      by_cases hθ : θ ∈ Ioo (0 : ℝ) Real.pi
      · simp [Set.indicator, hθ, hsub hθ]
      · by_cases hθ2 : θ ∈ Ioo (-Real.pi) Real.pi
        · have hθle : θ ≤ 0 := by
            by_contra hlt; push Not at hlt; exact hθ ⟨hlt, hθ2.2⟩
          have hsin_le : Real.sin θ ≤ 0 := by
            have := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hθle) (by linarith [hθ2.1])
            rw [Real.sin_neg] at this; linarith
          have hnotpos : ¬(0 < r * Real.sin θ) :=
            not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hrpos.le hsin_le)
          simp [Set.indicator, hθ, hθ2, H, polarCoord_symm_apply, hnotpos]
        · simp [Set.indicator, hθ, hθ2]
    rw [hcut]
    have hfac : ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal r * H (polarCoord.symm (r, θ)) =
          (ENNReal.ofReal (r ^ (n - 1)) * ENNReal.ofReal (Real.exp (-r ^ 2))) *
            (ENNReal.ofReal ((Real.sin θ) ^ (n - 2)) * K θ) := fun θ hθ ↦ by
      have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
      have hρpos : 0 < r * Real.sin θ := mul_pos hrpos hsin
      have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
        linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
      have harc : Real.arccos ((r * Real.cos θ) / Real.sqrt (r ^ 2)) = θ := by
        rw [Real.sqrt_sq hrpos.le, mul_div_cancel_left₀ _ hrpos.ne',
          Real.arccos_cos hθ.1.le hθ.2.le]
      have hpow : ENNReal.ofReal r * ENNReal.ofReal ((r * Real.sin θ) ^ (n - 2)) =
          ENNReal.ofReal (r ^ (n - 1)) * ENNReal.ofReal ((Real.sin θ) ^ (n - 2)) := by
        rw [mul_pow, ← ENNReal.ofReal_mul hrpos.le, ← ENNReal.ofReal_mul (pow_nonneg hrpos.le _),
          ← mul_assoc, ← pow_succ', show n - 2 + 1 = n - 1 by omega]
      simp only [H, polarCoord_symm_apply, hρpos, ↓reduceIte, hsq, harc]
      calc ENNReal.ofReal r * (ENNReal.ofReal ((r * Real.sin θ) ^ (n - 2)) *
            ENNReal.ofReal (Real.exp (-r ^ 2)) * K θ)
          = (ENNReal.ofReal r * ENNReal.ofReal ((r * Real.sin θ) ^ (n - 2))) *
            ENNReal.ofReal (Real.exp (-r ^ 2)) * K θ := by ring
        _ = _ := by rw [hpow]; ring
    have hKsin_meas : Measurable fun θ : ℝ ↦ ENNReal.ofReal ((Real.sin θ) ^ (n - 2)) * K θ :=
      (ENNReal.measurable_ofReal.comp ((Real.continuous_sin.pow _).measurable)).mul hK
    rw [setLIntegral_congr_fun measurableSet_Ioo hfac, lintegral_const_mul _ hKsin_meas]
  have hrad_meas : Measurable fun r : ℝ ↦
      ENNReal.ofReal (r ^ (n - 1)) * ENNReal.ofReal (Real.exp (-r ^ 2)) :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
      (ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp ((continuous_id.pow 2).neg.measurable)))
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner, lintegral_mul_const _ hrad_meas]

private lemma sphereDirection_combine_eq_geodesicPoint {n : ℕ} (hn : 1 ≤ n)
    (z ρ : ℝ) (hρ : 0 < ρ) (ξ : 𝕊 (n - 1)) :
    TauCeti.sphereDirection (northPoleS hn)
        (z • (northPoleS hn : 𝔼 n) + ρ • tailEmbed hn (ξ : 𝔼 (n - 1))) =
      geodesicPoint hn (Real.arccos (z / Real.sqrt (z ^ 2 + ρ ^ 2))) (northPoleS hn) ξ := by
  set r : ℝ := Real.sqrt (z ^ 2 + ρ ^ 2)
  have hrpos : 0 < r := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg z])
  have hz_le : |z / r| ≤ 1 := by
    rw [abs_div, abs_of_pos hrpos, div_le_one hrpos, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hcos : Real.cos (Real.arccos (z / r)) = z / r :=
    Real.cos_arccos (abs_le.mp hz_le).1 (abs_le.mp hz_le).2
  have hsin : Real.sin (Real.arccos (z / r)) = ρ / r := by
    rw [Real.sin_arccos]
    have hsub : 1 - (z / r) ^ 2 = (ρ / r) ^ 2 := by
      have hr2 : r ^ 2 = z ^ 2 + ρ ^ 2 := Real.sq_sqrt (by positivity)
      field_simp [hrpos.ne']; linarith
    rw [hsub, Real.sqrt_sq (by positivity)]
  have hvec : z • (northPoleS hn : 𝔼 n) + ρ • tailEmbed hn (ξ : 𝔼 (n - 1)) =
      r • (geodesicPoint hn (Real.arccos (z / r)) (northPoleS hn) ξ : 𝔼 n) := by
    simp only [geodesicPoint, householderEquiv_apply, ↓reduceIte, smul_add, smul_smul, hcos, hsin,
      mul_div_cancel₀ _ hrpos.ne']
  rw [hvec]; exact TauCeti.sphereDirection_smul_of_pos _ hrpos _

private lemma combine_measurePreserving_and_emb {n : ℕ} (hn : 1 ≤ n) :
    let combine : ℝ × 𝔼 (n - 1) → 𝔼 n :=
      fun p ↦ p.1 • (northPoleS hn : 𝔼 n) + tailEmbed hn p.2
    MeasurePreserving combine volume volume ∧ MeasurableEmbedding combine := by
  have hmp : MeasurePreserving
      (fun p : ℝ × 𝔼 (n - 1) ↦ p.1 • (northPoleS hn : 𝔼 n) + tailEmbed hn p.2) volume volume :=
    (splitFirstCoordEquiv hn).symm.measurePreserving.comp
      (WithLp.volume_preserving_toLp ℝ (𝔼 (n - 1)))
  have hemb : MeasurableEmbedding
      (fun p : ℝ × 𝔼 (n - 1) ↦ p.1 • (northPoleS hn : 𝔼 n) + tailEmbed hn p.2) := by
    let e1 : ℝ × 𝔼 (n - 1) ≃ₜ WithLp 2 (ℝ × 𝔼 (n - 1)) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (𝔼 (n - 1))).symm.toHomeomorph
    let e2 : WithLp 2 (ℝ × 𝔼 (n - 1)) ≃ₜ 𝔼 n := (splitFirstCoordEquiv hn).symm.toHomeomorph
    exact (e1.trans e2).toMeasurableEquiv.measurableEmbedding
  exact ⟨hmp, hemb⟩

private lemma lintegral_gaussian_combine_eq_halfPlane {n : ℕ} (hn : 2 ≤ n)
    {F : (𝕊 n) → ℝ≥0∞} (hF : Measurable F) :
    let hn1 : 1 ≤ n := by omega
    let G : 𝔼 n → ℝ≥0∞ :=
      fun v ↦ ENNReal.ofReal (Real.exp (-‖v‖ ^ 2)) * F (TauCeti.sphereDirection (northPoleS hn1) v)
    let K : ℝ → ℝ≥0∞ := fun θ ↦
      ENNReal.ofReal (sphereSurfaceArea (n - 1)) *
        ∫⁻ ξ : 𝕊 (n - 1), F (geodesicPoint hn1 θ (northPoleS hn1) ξ)
          ∂uniformSphereMeasure (𝔼 (n - 1))
    ∫⁻ v : 𝔼 n, G v ∂volume =
      ∫⁻ p : ℝ × ℝ,
        if 0 < p.2 then
          ENNReal.ofReal (p.2 ^ (n - 2)) * ENNReal.ofReal (Real.exp (-(p.1 ^ 2 + p.2 ^ 2))) *
            K (Real.arccos (p.1 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2)))
        else 0 := by
  intro hn1 G K
  have := nontrivial_euclideanSpace_of_one_le (by omega : 1 ≤ n - 1)
  have hG_meas : Measurable G :=
    (ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp ((continuous_norm.pow 2).neg.measurable))).mul
      (hF.comp (TauCeti.measurable_sphereDirection (northPoleS hn1)))
  have hK_meas : Measurable K :=
    measurable_const.mul
      ((hF.comp (continuous_geodesicPoint_fixed_x hn1
        (northPoleS hn1)).measurable).lintegral_prod_right'
        (ν := uniformSphereMeasure (𝔼 (n - 1))))
  let combine : ℝ × 𝔼 (n - 1) → 𝔼 n := fun p ↦ p.1 • (northPoleS hn1 : 𝔼 n) + tailEmbed hn1 p.2
  obtain ⟨hcomb_mp, hcomb_emb⟩ := combine_measurePreserving_and_emb hn1
  rw [← hcomb_mp.lintegral_comp_emb hcomb_emb G, Measure.volume_eq_prod, Measure.volume_eq_prod,
    lintegral_prod (fun p : ℝ × 𝔼 (n - 1) ↦ G (combine p))
      (hG_meas.comp hcomb_mp.measurable).aemeasurable]
  have hHp_meas : Measurable fun p : ℝ × ℝ ↦
      if 0 < p.2 then
        ENNReal.ofReal (p.2 ^ (n - 2)) * ENNReal.ofReal (Real.exp (-(p.1 ^ 2 + p.2 ^ 2))) *
          K (Real.arccos (p.1 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2)))
      else 0 := by
    refine Measurable.ite (isOpen_lt continuous_const continuous_snd).measurableSet
      ?_ measurable_const
    exact ((ENNReal.measurable_ofReal.comp (measurable_snd.pow_const _)).mul
      (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)).neg)))).mul
      (hK_meas.comp (Real.continuous_arccos.measurable.comp
        (measurable_fst.div (Real.continuous_sqrt.measurable.comp
          ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))))))
  rw [lintegral_prod _ hHp_meas.aemeasurable]
  refine lintegral_congr fun z ↦ ?_
  have hGz : Measurable fun w : 𝔼 (n - 1) ↦ G (combine (z, w)) :=
    hG_meas.comp (hcomb_mp.measurable.comp measurable_prodMk_left)
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hGz,
    finrank_euclideanSpace_fin, show n - 1 - 1 = n - 2 by omega]
  have hsmul_meas : Measurable fun p : (𝕊 (n - 1)) × ℝ ↦ p.2 • (p.1 : 𝔼 (n - 1)) :=
    (continuous_smul.comp
      (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))).measurable
  have hmeas2 : Measurable fun p : (𝕊 (n - 1)) × ℝ ↦
      ENNReal.ofReal (p.2 ^ (n - 2)) * G (combine (z, p.2 • (p.1 : 𝔼 (n - 1)))) :=
    (ENNReal.measurable_ofReal.comp (measurable_snd.pow_const _)).mul (hGz.comp hsmul_meas)
  rw [lintegral_lintegral_swap hmeas2.aemeasurable, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun ρ ↦ ?_
  by_cases hρ : 0 < ρ
  · simp only [Set.indicator_of_mem (show ρ ∈ Ioi 0 from hρ), hρ, ↓reduceIte]
    have hFξ : Measurable fun ξ : 𝕊 (n - 1) ↦
        F (geodesicPoint hn1 (Real.arccos (z / Real.sqrt (z ^ 2 + ρ ^ 2))) (northPoleS hn1) ξ) :=
      hF.comp (continuous_geodesicPoint_right hn1 _ _).measurable
    have hcongr : ∀ ξ : 𝕊 (n - 1),
        ENNReal.ofReal (ρ ^ (n - 2)) * G (combine (z, ρ • (ξ : 𝔼 (n - 1)))) =
          (ENNReal.ofReal (ρ ^ (n - 2)) * ENNReal.ofReal (Real.exp (-(z ^ 2 + ρ ^ 2)))) *
            F (geodesicPoint hn1 (Real.arccos (z / Real.sqrt (z ^ 2 + ρ ^ 2)))
              (northPoleS hn1) ξ) := fun ξ ↦ by
      have hnorm : ‖combine (z, ρ • (ξ : 𝔼 (n - 1)))‖ ^ 2 = z ^ 2 + ρ ^ 2 := by
        dsimp only [combine]
        rw [norm_add_sq_real, inner_smul_left, inner_northPoleS_tailEmbed, mul_zero, mul_zero,
          add_zero, norm_smul, norm_eq_of_mem_sphere (northPoleS hn1), mul_one, Real.norm_eq_abs,
          sq_abs, (tailEmbed hn1).norm_map, norm_smul, norm_eq_of_mem_sphere ξ, mul_one,
          Real.norm_of_nonneg hρ.le]
      simp only [G, hnorm, mul_assoc]
      simp only [combine, map_smul, sphereDirection_combine_eq_geodesicPoint hn1 z ρ hρ ξ]
    simp_rw [hcongr]
    rw [lintegral_const_mul _ hFξ, toSphere_eq_smul_uniformSphereMeasure (by omega : 1 ≤ n - 1),
      lintegral_smul_measure, smul_eq_mul]
  · simp [Set.indicator, hρ]

private lemma lintegral_toSphere_eq_polarSlice_northPole {n : ℕ} (hn : 2 ≤ n)
    {F : (𝕊 n) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y : 𝕊 n, F y ∂(σₛ n) =
      ENNReal.ofReal (sphereSurfaceArea (n - 1)) *
        ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal ((Real.sin θ) ^ (n - 2)) *
            ∫⁻ ξ : 𝕊 (n - 1), F (geodesicPoint (by omega) θ (northPoleS (by omega)) ξ)
              ∂uniformSphereMeasure (𝔼 (n - 1)) := by
  have hn1 : 1 ≤ n := by omega
  have := nontrivial_euclideanSpace_of_one_le hn1
  let G : 𝔼 n → ℝ≥0∞ :=
    fun v ↦ ENNReal.ofReal (Real.exp (-‖v‖ ^ 2)) * F (TauCeti.sphereDirection (northPoleS hn1) v)
  have hG_meas : Measurable G :=
    (ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp ((continuous_norm.pow 2).neg.measurable))).mul
      (hF.comp (TauCeti.measurable_sphereDirection (northPoleS hn1)))
  set In : ℝ≥0∞ := ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) *
      ENNReal.ofReal (Real.exp (-r ^ 2))
  have hLHS : ∫⁻ v : 𝔼 n, G v ∂volume = In * ∫⁻ y : 𝕊 n, F y ∂(σₛ n) := by
    rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hG_meas,
      finrank_euclideanSpace_fin, ← lintegral_const_mul _ hF]
    refine lintegral_congr fun y ↦ ?_
    have hrad_meas : Measurable fun r : ℝ ↦
        ENNReal.ofReal (r ^ (n - 1)) * ENNReal.ofReal (Real.exp (-r ^ 2)) :=
      (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
        (ENNReal.measurable_ofReal.comp
          (Real.continuous_exp.measurable.comp ((continuous_id.pow 2).neg.measurable)))
    rw [← lintegral_mul_const _ hrad_meas]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hrpos : 0 < r := mem_Ioi.mp hr
    have hnorm : ‖r • (y : 𝔼 n)‖ = r := by
      rw [norm_smul, norm_eq_of_mem_sphere y, mul_one, Real.norm_of_nonneg hrpos.le]
    simp only [G, hnorm, TauCeti.sphereDirection_smul_of_pos _ hrpos y, mul_assoc]
  let K : ℝ → ℝ≥0∞ := fun θ ↦
    ENNReal.ofReal (sphereSurfaceArea (n - 1)) *
      ∫⁻ ξ : 𝕊 (n - 1), F (geodesicPoint hn1 θ (northPoleS hn1) ξ)
        ∂uniformSphereMeasure (𝔼 (n - 1))
  have hK_meas : Measurable K :=
    measurable_const.mul
      ((hF.comp (continuous_geodesicPoint_fixed_x hn1
        (northPoleS hn1)).measurable).lintegral_prod_right'
        (ν := uniformSphereMeasure (𝔼 (n - 1))))
  have hRHS1 := lintegral_gaussian_combine_eq_halfPlane hn hF
  have hpol := lintegral_halfPlane_polar hn hK_meas
  rw [hRHS1, hpol] at hLHS
  have hK_pull :
      ∫⁻ θ in Ioo (0 : ℝ) Real.pi, ENNReal.ofReal ((Real.sin θ) ^ (n - 2)) * K θ =
        ENNReal.ofReal (sphereSurfaceArea (n - 1)) *
          ∫⁻ θ in Ioo (0 : ℝ) Real.pi, ENNReal.ofReal ((Real.sin θ) ^ (n - 2)) *
            ∫⁻ ξ : 𝕊 (n - 1), F (geodesicPoint hn1 θ (northPoleS hn1) ξ)
              ∂uniformSphereMeasure (𝔼 (n - 1)) := by
    have h3 : Measurable fun θ : ℝ ↦
        ENNReal.ofReal ((Real.sin θ) ^ (n - 2)) *
          ∫⁻ ξ : 𝕊 (n - 1), F (geodesicPoint hn1 θ (northPoleS hn1) ξ)
            ∂uniformSphereMeasure (𝔼 (n - 1)) :=
      (ENNReal.measurable_ofReal.comp ((Real.continuous_sin.pow _).measurable)).mul
        ((hF.comp (continuous_geodesicPoint_fixed_x hn1
          (northPoleS hn1)).measurable).lintegral_prod_right'
          (ν := uniformSphereMeasure (𝔼 (n - 1))))
    rw [← lintegral_const_mul _ h3]
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    dsimp only [K]; ring
  rw [hK_pull] at hLHS
  obtain ⟨hIn_pos, hIn_ne_top⟩ := lintegral_gaussian_radial_ne_zero_ne_top n
  exact (ENNReal.mul_right_inj hIn_pos hIn_ne_top).mp hLHS.symm

/-- Exact polar-slice disintegration of `σₛ n` (`2 ≤ n`) about any center `x : 𝕊 n`. -/
theorem lintegral_toSphere_eq_polarSlice {n : ℕ} (hn : 2 ≤ n) (x : 𝕊 n)
    {F : (𝕊 n) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y : 𝕊 n, F y ∂(σₛ n) =
      ENNReal.ofReal (sphereSurfaceArea (n - 1)) *
        ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal ((Real.sin θ) ^ (n - 2)) *
            ∫⁻ ξ : 𝕊 (n - 1), F (geodesicPoint (by omega) θ x ξ)
              ∂uniformSphereMeasure (𝔼 (n - 1)) := by
  have hn1 : 1 ≤ n := by omega
  let U : (𝔼 n) ≃ₗᵢ[ℝ] (𝔼 n) := householderEquiv hn1 x
  let Us : 𝕊 n → 𝕊 n := Subtype.map U fun y hy ↦ by simpa using hy
  have hUs_meas : Measurable Us := U.continuous.measurable.subtype_map _
  have hmap_toSphere : (σₛ n).map Us = σₛ n := by
    rw [U.map_toSphere, U.measurePreserving.map_eq]
  rw [← hmap_toSphere, lintegral_map hF hUs_meas]
  have hps := lintegral_toSphere_eq_polarSlice_northPole hn (hF.comp hUs_meas)
  change ∫⁻ y : 𝕊 n, (F ∘ Us) y ∂(σₛ n) = _
  rw [hps]
  congr 1; refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
  congr 1
  have hU_geo (ξ : 𝕊 (n - 1)) :
      Us (geodesicPoint hn1 θ (northPoleS hn1) ξ) = geodesicPoint hn1 θ x ξ := by
    apply Subtype.ext
    change U (Real.cos θ • (northPoleS hn1 : 𝔼 n) +
      Real.sin θ • householderEquiv hn1 (northPoleS hn1) (tailEmbed hn1 (ξ : 𝔼 (n - 1)))) =
      Real.cos θ • (x : 𝔼 n) + Real.sin θ • U (tailEmbed hn1 (ξ : 𝔼 (n - 1)))
    rw [map_add, map_smul, map_smul, householderEquiv_northPole,
      show householderEquiv hn1 (northPoleS hn1) (tailEmbed hn1 (ξ : 𝔼 (n - 1))) =
        tailEmbed hn1 (ξ : 𝔼 (n - 1)) by simp [householderEquiv_apply]]
  simp_rw [Function.comp_apply, hU_geo]

end PolarSlice

end MvPolynomial
