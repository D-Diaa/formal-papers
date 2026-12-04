module

public import PaperLib.Analysis.PDE.KlainermanWave.VectorFields

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Null Frames, Spherical Tangential Derivatives, and Orthogonal Splittings

This module constructs outgoing and ingoing null directions, spherical tangent frames, null-frame
metric decompositions, orthogonal gradient splittings, and Klainerman vector field decompositions
on flat `(1 + n)`-dimensional Minkowski space `Spacetime n` away from the spatial axis `x = 0`,
under standard Lean axioms:

* Outgoing and ingoing null vector fields `outgoingNull` (`L = ∂_t + ∂_r`) and `ingoingNull`
  (`L̄ = ∂_t - ∂_r`) built from the unit radial direction `radialDir`, with smoothness away from
  the spatial axis and vanishing directional derivatives along `∂_t`, `∂_r`, `L`, and `L̄`.
* Orthonormal spherical tangent frames `IsSphereTangentFrame` on `(ℝ ∙ x)ᗮ`, global pointwise
  existence `exists_isSphereTangentFrame`, explicit smooth degree-`0` homogeneous local chart
  frames `sphereFrameXY` and `sphereFrameYZ` covering `ℝ³ \ {0}` with vanishing null directional
  derivatives (`exists_smooth_sphereTangentFrame_3d`), and finite index types `TangFrameIdx` and
  `NullFrameIdx`.
* Minkowski metric pairings of the null frame, spatial and spacetime completeness expansions
  `euclidean_eq_radial_add_sum_sphereTangent` and `spacetime_eq_nullFrame_decomp`, and the
  asymmetric null-frame 2-tensor contraction identity `sum_minkowski_contraction_eq_nullFrame`
  isolating the `(L, L)` metric component against the `(L̄, L̄)` wave component.
* Radial and angular covariant derivatives `radialCovDeriv` and `angCovDeriv`, tangential gradient
  norm `tangGradNorm`, frame-independence `sum_tangFrameIdx_tensorNormSq_eq_tangGradNormSq`,
  orthogonal spatial and outgoing-null gradient splittings `sum_ang_norm_sq_add_radial_sq` and
  `outgoing_add_sum_ang_norm_sq`, and algebraic decompositions of `angVec`, `outgoingNull`,
  `ingoingNull`, and `basisVec` in terms of `genVecField`.

## Main declarations

* `KlainermanWave.radialDir`, `KlainermanWave.outgoingNull`, `KlainermanWave.ingoingNull`,
  `KlainermanWave.fderiv_outgoingNull_self`, `KlainermanWave.fderiv_outgoingNull_ingoingNull`,
  `KlainermanWave.fderiv_ingoingNull_outgoingNull`, `KlainermanWave.fderiv_ingoingNull_self`
* `KlainermanWave.IsSphereTangentFrame`, `KlainermanWave.sphereTangentVec`,
  `KlainermanWave.exists_isSphereTangentFrame`, `KlainermanWave.sphereFrameXY`,
  `KlainermanWave.sphereFrameYZ`, `KlainermanWave.exists_smooth_sphereTangentFrame_3d`,
  `KlainermanWave.TangFrameIdx`, `KlainermanWave.NullFrameIdx`,
  `KlainermanWave.tangFrameVec`, `KlainermanWave.nullFrameVec`
* `KlainermanWave.minkowskiBilinCLM_outgoingNull_ingoingNull`,
  `KlainermanWave.euclidean_eq_radial_add_sum_sphereTangent`,
  `KlainermanWave.spacetime_eq_nullFrame_decomp`,
  `KlainermanWave.sum_minkowski_contraction_eq_nullFrame`
* `KlainermanWave.radialCovDeriv`, `KlainermanWave.angVec`, `KlainermanWave.angCovDeriv`,
  `KlainermanWave.tangGradNormSq`, `KlainermanWave.tangGradNorm`,
  `KlainermanWave.sum_tangFrameIdx_tensorNormSq_eq_tangGradNormSq`,
  `KlainermanWave.sum_ang_norm_sq_add_radial_sq`, `KlainermanWave.outgoing_add_sum_ang_norm_sq`,
  `KlainermanWave.angVec_eq_sum_lorentz_spatial`, `KlainermanWave.angVec_eq_lorentz_boost`,
  `KlainermanWave.add_spatialRadius_smul_outgoingNull`,
  `KlainermanWave.sub_spatialRadius_smul_ingoingNull`,
  `KlainermanWave.sub_sq_smul_basisVec_zero`, `KlainermanWave.sub_sq_smul_basisVec_succ`
-/

public section

noncomputable section

open Filter Finset Module Set Submodule Topology
open scoped ContDiff InnerProductSpace

namespace KlainermanWave

/-! ### 1. Null Directions, Spherical Tangent Frames, and Smooth Local 3D Frames -/

/-- Unit outward spatial radial vector field `∂_r = (0, |x|⁻¹ x)` on `Spacetime n` (extended by
`(0, 0)` along the spatial origin `x = 0`). -/
def radialDir (n : ℕ) (p : Spacetime n) : Spacetime n := (0, ‖p.2‖⁻¹ • p.2)

theorem radialDir_def (n : ℕ) : radialDir n = fun p ↦ (0, ‖p.2‖⁻¹ • p.2) := by rfl

@[simp]
theorem radialDir_apply {n : ℕ} (p : Spacetime n) : radialDir n p = (0, ‖p.2‖⁻¹ • p.2) := by rfl

/-- Outgoing null vector field `L = ∂_t + ∂_r` on `Spacetime n`. -/
def outgoingNull (n : ℕ) (p : Spacetime n) : Spacetime n := basisVec n 0 + radialDir n p

theorem outgoingNull_def (n : ℕ) :
    outgoingNull n = fun p ↦ basisVec n 0 + radialDir n p := by rfl

@[simp]
theorem outgoingNull_apply {n : ℕ} (p : Spacetime n) :
    outgoingNull n p = basisVec n 0 + radialDir n p := by rfl

/-- Ingoing null vector field `L̄ = ∂_t - ∂_r` on `Spacetime n`. -/
def ingoingNull (n : ℕ) (p : Spacetime n) : Spacetime n := basisVec n 0 - radialDir n p

theorem ingoingNull_def (n : ℕ) :
    ingoingNull n = fun p ↦ basisVec n 0 - radialDir n p := by rfl

@[simp]
theorem ingoingNull_apply {n : ℕ} (p : Spacetime n) :
    ingoingNull n p = basisVec n 0 - radialDir n p := by rfl

/-- Recovery of the unit time vector `e_0` as `(1 / 2) (L + L̄)`. -/
theorem basisVec_zero_eq_outgoingNull_add_ingoingNull {n : ℕ} (p : Spacetime n) :
    basisVec n 0 = (1 / 2 : ℝ) • (outgoingNull n p + ingoingNull n p) :=
  Prod.ext (by simp; ring) (by ext; simp)

/-- Recovery of the radial direction `∂_r` as `(1 / 2) (L - L̄)`. -/
theorem radialDir_eq_outgoingNull_sub_ingoingNull {n : ℕ} (p : Spacetime n) :
    radialDir n p = (1 / 2 : ℝ) • (outgoingNull n p - ingoingNull n p) :=
  Prod.ext (by simp) (by ext; simp; ring)

private lemma norm_unitRadial {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private lemma inner_unitRadial_self {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ⟪‖x‖⁻¹ • x, ‖x‖⁻¹ • x⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_unitRadial hx, one_pow]

/-- Smoothness of `radialDir` of arbitrary order away from the spatial axis `p.2 ≠ 0`. -/
theorem contDiffAt_radialDir {n : ℕ} {m : WithTop ℕ∞} {p : Spacetime n} (hp : p.2 ≠ 0) :
    ContDiffAt ℝ m (radialDir n) p := by
  rw [radialDir_def]
  exact contDiffAt_const.prodMk
    (((contDiffAt_snd.norm ℝ hp).inv (norm_ne_zero_iff.mpr hp)).smul contDiffAt_snd)

/-- Smoothness of `outgoingNull` of arbitrary order away from the spatial axis `p.2 ≠ 0`. -/
theorem contDiffAt_outgoingNull {n : ℕ} {m : WithTop ℕ∞} {p : Spacetime n} (hp : p.2 ≠ 0) :
    ContDiffAt ℝ m (outgoingNull n) p :=
  contDiffAt_const.add (contDiffAt_radialDir hp)

/-- Smoothness of `ingoingNull` of arbitrary order away from the spatial axis `p.2 ≠ 0`. -/
theorem contDiffAt_ingoingNull {n : ℕ} {m : WithTop ℕ∞} {p : Spacetime n} (hp : p.2 ≠ 0) :
    ContDiffAt ℝ m (ingoingNull n) p :=
  contDiffAt_const.sub (contDiffAt_radialDir hp)

private lemma fderiv_comp_snd_basisVec_zero {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : EuclideanSpace ℝ (Fin n) → E} (p : Spacetime n)
    (hg : DifferentiableAt ℝ g p.2) :
    fderiv ℝ (fun q : Spacetime n ↦ g q.2) p (basisVec n 0) = 0 := by
  change (fderiv ℝ (g ∘ Prod.snd) p) (basisVec n 0) = 0
  rw [(hg.hasFDerivAt.comp p hasFDerivAt_snd).fderiv]
  simp [basisVec_zero]

private lemma fderiv_comp_snd_radialDir_of_pos_homog {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : EuclideanSpace ℝ (Fin n) → E} (p : Spacetime n)
    (hg : DifferentiableAt ℝ g p.2) (hhom : ∀ s : ℝ, 0 < s → g (s • p.2) = g p.2) :
    fderiv ℝ (fun q : Spacetime n ↦ g q.2) p (radialDir n p) = 0 := by
  change (fderiv ℝ (g ∘ Prod.snd) p) (radialDir n p) = 0
  rw [(hg.hasFDerivAt.comp p hasFDerivAt_snd).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', radialDir_apply,
    map_smul]
  have hγ : HasDerivAt (fun s : ℝ ↦ s • p.2) p.2 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const p.2
  have hg1 : HasFDerivAt g (fderiv ℝ g p.2) ((1 : ℝ) • p.2) := by
    simpa only [one_smul] using hg.hasFDerivAt
  have h1 : HasDerivAt (g ∘ fun s : ℝ ↦ s • p.2) (fderiv ℝ g p.2 p.2) 1 :=
    hg1.comp_hasDerivAt 1 hγ
  have hev : (g ∘ fun s : ℝ ↦ s • p.2) =ᶠ[𝓝 1] fun _ ↦ g p.2 := by
    filter_upwards [Ioi_mem_nhds one_pos] with s hs using hhom s (mem_Ioi.mp hs)
  have h0 : fderiv ℝ g p.2 p.2 = 0 :=
    h1.unique ((hasDerivAt_const (1 : ℝ) (g p.2)).congr_of_eventuallyEq hev)
  rw [h0, smul_zero]

private lemma radialDir_pos_homog {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s) :
    ((0 : ℝ), ‖s • x‖⁻¹ • (s • x)) = ((0 : ℝ), ‖x‖⁻¹ • x) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_inv, smul_smul]
  have hcancel : (s⁻¹ * ‖x‖⁻¹) * s = ‖x‖⁻¹ := by field_simp [hs.ne']
  rw [hcancel]

/-- Time-translation invariance of `radialDir`: `D(∂_r)_p(e_0) = 0` for `p.2 ≠ 0`. -/
theorem fderiv_radialDir_basisVec_zero {n : ℕ} {p : Spacetime n} (hp : p.2 ≠ 0) :
    fderiv ℝ (radialDir n) p (basisVec n 0) = 0 := by
  rw [radialDir_def]
  exact fderiv_comp_snd_basisVec_zero (g := fun x ↦ ((0 : ℝ), ‖x‖⁻¹ • x)) p <|
    (differentiableAt_const _).prodMk <|
      ((differentiableAt_id.norm ℝ hp).inv (norm_ne_zero_iff.mpr hp)).smul differentiableAt_id

/-- Radial homogeneity of `radialDir`: `D(∂_r)_p(∂_r(p)) = 0` for `p.2 ≠ 0`. -/
theorem fderiv_radialDir_self {n : ℕ} {p : Spacetime n} (hp : p.2 ≠ 0) :
    fderiv ℝ (radialDir n) p (radialDir n p) = 0 := by
  conv_lhs => rw [radialDir_def]
  exact fderiv_comp_snd_radialDir_of_pos_homog (g := fun x ↦ ((0 : ℝ), ‖x‖⁻¹ • x)) p
    ((differentiableAt_const _).prodMk <|
      ((differentiableAt_id.norm ℝ hp).inv (norm_ne_zero_iff.mpr hp)).smul differentiableAt_id)
    fun _ hs ↦ radialDir_pos_homog p.2 hs

private lemma fderiv_outgoingNull_eq {n : ℕ} {p : Spacetime n} (hp : p.2 ≠ 0) :
    fderiv ℝ (outgoingNull n) p = fderiv ℝ (radialDir n) p := by
  have hrd : DifferentiableAt ℝ (radialDir n) p :=
    (contDiffAt_radialDir (m := 1) hp).differentiableAt one_ne_zero
  change fderiv ℝ ((fun _ ↦ basisVec n 0) + radialDir n) p = fderiv ℝ (radialDir n) p
  rw [((hasFDerivAt_const (basisVec n 0) p).add hrd.hasFDerivAt).fderiv, zero_add]

private lemma fderiv_ingoingNull_eq {n : ℕ} {p : Spacetime n} (hp : p.2 ≠ 0) :
    fderiv ℝ (ingoingNull n) p = -fderiv ℝ (radialDir n) p := by
  have hrd : DifferentiableAt ℝ (radialDir n) p :=
    (contDiffAt_radialDir (m := 1) hp).differentiableAt one_ne_zero
  change fderiv ℝ ((fun _ ↦ basisVec n 0) - radialDir n) p = -fderiv ℝ (radialDir n) p
  rw [((hasFDerivAt_const (basisVec n 0) p).sub hrd.hasFDerivAt).fderiv, zero_sub]

/-- Geodesic auto-parallelism of `outgoingNull`: `DL_p(L(p)) = 0` for `p.2 ≠ 0`. -/
theorem fderiv_outgoingNull_self {n : ℕ} {p : Spacetime n} (hp : p.2 ≠ 0) :
    fderiv ℝ (outgoingNull n) p (outgoingNull n p) = 0 := by
  rw [fderiv_outgoingNull_eq hp, outgoingNull_apply, map_add,
    fderiv_radialDir_basisVec_zero hp, fderiv_radialDir_self hp, add_zero]

/-- Vanishing directional derivative of `outgoingNull` along `ingoingNull` for `p.2 ≠ 0`. -/
theorem fderiv_outgoingNull_ingoingNull {n : ℕ} {p : Spacetime n} (hp : p.2 ≠ 0) :
    fderiv ℝ (outgoingNull n) p (ingoingNull n p) = 0 := by
  rw [fderiv_outgoingNull_eq hp, ingoingNull_apply, map_sub,
    fderiv_radialDir_basisVec_zero hp, fderiv_radialDir_self hp, sub_zero]

/-- Vanishing directional derivative of `ingoingNull` along `outgoingNull` for `p.2 ≠ 0`. -/
theorem fderiv_ingoingNull_outgoingNull {n : ℕ} {p : Spacetime n} (hp : p.2 ≠ 0) :
    fderiv ℝ (ingoingNull n) p (outgoingNull n p) = 0 := by
  rw [fderiv_ingoingNull_eq hp, neg_apply, outgoingNull_apply, map_add,
    fderiv_radialDir_basisVec_zero hp, fderiv_radialDir_self hp, add_zero, neg_zero]

/-- Geodesic auto-parallelism of `ingoingNull`: `DL̄_p(L̄(p)) = 0` for `p.2 ≠ 0`. -/
theorem fderiv_ingoingNull_self {n : ℕ} {p : Spacetime n} (hp : p.2 ≠ 0) :
    fderiv ℝ (ingoingNull n) p (ingoingNull n p) = 0 := by
  rw [fderiv_ingoingNull_eq hp, neg_apply, ingoingNull_apply, map_sub,
    fderiv_radialDir_basisVec_zero hp, fderiv_radialDir_self hp, sub_zero, neg_zero]

/-- An orthonormal `(n - 1)`-frame on `ℝⁿ` tangent to the Euclidean sphere through `x` (that is,
pairwise orthonormal and orthogonal to `x`). -/
structure IsSphereTangentFrame (n : ℕ) (x : EuclideanSpace ℝ (Fin n))
    (e : Fin (n - 1) → EuclideanSpace ℝ (Fin n)) : Prop where
  /-- Pairwise Euclidean orthonormality of `{e_A}`. -/
  orthonormal : Orthonormal ℝ e
  /-- Orthogonality of every frame vector `e_A` to the radial position vector `x`. -/
  orth_radial : ∀ A, @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (e A) x = 0

/-- Spatial embedding `e_A ↦ (0, e_A)` of a spherical tangent frame into `Spacetime n`. -/
def sphereTangentVec (n : ℕ) (e : Fin (n - 1) → EuclideanSpace ℝ (Fin n))
    (A : Fin (n - 1)) : Spacetime n := (0, e A)

theorem sphereTangentVec_def (n : ℕ) (e : Fin (n - 1) → EuclideanSpace ℝ (Fin n)) :
    sphereTangentVec n e = fun A ↦ (0, e A) := by rfl

@[simp]
theorem sphereTangentVec_apply {n : ℕ} (e : Fin (n - 1) → EuclideanSpace ℝ (Fin n))
    (A : Fin (n - 1)) : sphereTangentVec n e A = (0, e A) := by rfl

private lemma one_le_of_euclidean_ne_zero {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    1 ≤ n := by
  by_contra! hn; interval_cases n; exact hx (Subsingleton.elim x 0)

/-- Every nonzero point `x ∈ ℝⁿ \ {0}` admits an orthonormal spherical tangent `(n - 1)`-frame. -/
theorem exists_isSphereTangentFrame {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ∃ e : Fin (n - 1) → EuclideanSpace ℝ (Fin n), IsSphereTangentFrame n x e := by
  have hsum := (ℝ ∙ x).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hx, finrank_euclideanSpace_fin] at hsum
  have hdim : finrank ℝ ↥(ℝ ∙ x)ᗮ = n - 1 := by omega
  let b : OrthonormalBasis (Fin (n - 1)) ℝ ↥(ℝ ∙ x)ᗮ :=
    (stdOrthonormalBasis ℝ ↥(ℝ ∙ x)ᗮ).reindex (finCongr hdim)
  refine ⟨fun A ↦ (b A : EuclideanSpace ℝ (Fin n)), ?_, fun A ↦ ?_⟩
  · rw [orthonormal_iff_ite]
    intro A B
    change ⟪(ℝ ∙ x)ᗮ.subtypeₗᵢ (b A), (ℝ ∙ x)ᗮ.subtypeₗᵢ (b B)⟫_ℝ = _
    rw [(ℝ ∙ x)ᗮ.subtypeₗᵢ.inner_map_map, orthonormal_iff_ite.mp b.orthonormal A B]
  · rw [real_inner_comm]
    exact (b A).2 x (Submodule.mem_span_singleton_self x)

private def mkVec3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i : Fin 3 ↦ match i with | 0 => a | 1 => b | 2 => c

private lemma inner_mkVec3 (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    ⟪mkVec3 a₁ b₁ c₁, mkVec3 a₂ b₂ c₂⟫_ℝ = a₁ * a₂ + b₁ * b₂ + c₁ * c₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  dsimp [mkVec3]; simp [mul_comm]

private lemma inner_mkVec3_left (a b c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ⟪mkVec3 a b c, x⟫_ℝ = a * x 0 + b * x 1 + c * x 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  dsimp [mkVec3]; simp [mul_comm]

private lemma contDiffAt_mkVec3 {m : WithTop ℕ∞} {f₁ f₂ f₃ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (h1 : ContDiffAt ℝ m f₁ x) (h2 : ContDiffAt ℝ m f₂ x)
    (h3 : ContDiffAt ℝ m f₃ x) :
    ContDiffAt ℝ m (fun y ↦ mkVec3 (f₁ y) (f₂ y) (f₃ y)) x := by
  rw [contDiffAt_euclidean]
  intro i; fin_cases i
  · exact h1
  · exact h2
  · exact h3

/-- Smooth degree-`0` homogeneous spherical tangent frame on `ℝ³` away from the `x_2`-axis
(`x_0² + x_1² ≠ 0`), consisting of the azimuthal and polar unit vectors. -/
def sphereFrameXY (x : EuclideanSpace ℝ (Fin 3)) : Fin 2 → EuclideanSpace ℝ (Fin 3)
  | 0 => mkVec3 (-x 1 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2))
      (x 0 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) 0
  | 1 =>
      let ρ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
      mkVec3 ((x 0 * x 2) / (‖x‖ * ρ)) ((x 1 * x 2) / (‖x‖ * ρ)) (-ρ / ‖x‖)

private def permuteYZ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate 3).symm

/-- Smooth degree-`0` homogeneous spherical tangent frame on `ℝ³` away from the `x_0`-axis
(`x_1² + x_2² ≠ 0`), obtained by cyclic orthogonal rotation of `sphereFrameXY`. -/
def sphereFrameYZ (x : EuclideanSpace ℝ (Fin 3)) : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
  fun A ↦ permuteYZ.symm (sphereFrameXY (permuteYZ x) A)

/-- Two-chart axis cover of `ℝ³ \ {0}`: `x ≠ 0` iff `x_0² + x_1² ≠ 0` or `x_1² + x_2² ≠ 0`. -/
theorem ne_zero_iff_chart_cover_3d {x : EuclideanSpace ℝ (Fin 3)} :
    x ≠ 0 ↔ x 0 ^ 2 + x 1 ^ 2 ≠ 0 ∨ x 1 ^ 2 + x 2 ^ 2 ≠ 0 := by
  constructor
  · intro hx
    by_contra! h
    apply hx
    have hx0 : x 0 = 0 := by nlinarith [h.1, sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [h.1, sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx2 : x 2 = 0 := by nlinarith [h.2, sq_nonneg (x 1), sq_nonneg (x 2)]
    ext i; fin_cases i
    · exact hx0
    · exact hx1
    · exact hx2
  · rintro (h01 | h12) rfl
    · simp at h01
    · simp at h12

private lemma permuteYZ_sq_add_sq (x : EuclideanSpace ℝ (Fin 3)) :
    (permuteYZ x) 0 ^ 2 + (permuteYZ x) 1 ^ 2 = x 1 ^ 2 + x 2 ^ 2 := by
  have h0 : (permuteYZ x) 0 = x 1 := by
    simp [permuteYZ, LinearIsometryEquiv.piLpCongrLeft_apply]
  have h1 : (permuteYZ x) 1 = x 2 := by
    simp [permuteYZ, LinearIsometryEquiv.piLpCongrLeft_apply]
  rw [h0, h1]

/-- `sphereFrameXY x` is an orthonormal spherical tangent frame whenever `x_0² + x_1² ≠ 0`. -/
theorem isSphereTangentFrame_sphereFrameXY {x : EuclideanSpace ℝ (Fin 3)}
    (hxy : x 0 ^ 2 + x 1 ^ 2 ≠ 0) :
    IsSphereTangentFrame 3 x (sphereFrameXY x) := by
  have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 :=
    lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) hxy.symm
  have hρ_ne : Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hρ_sq : Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt hpos.le
  have hr_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr (ne_zero_iff_chart_cover_3d.mpr (Or.inl hxy))
  have hr_sq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  refine ⟨?_, ?_⟩
  · rw [orthonormal_iff_ite]
    intro A B
    fin_cases A <;> fin_cases B <;>
      simp only [Fin.zero_eta, Fin.mk_one, sphereFrameXY, inner_mkVec3, ↓reduceIte,
        Fin.isValue, one_ne_zero, zero_ne_one]
    · field_simp [hρ_ne]; linarith [hρ_sq]
    · ring
    · ring
    · field_simp [hρ_ne, hr_ne]; nlinarith [hρ_sq, hr_sq]
  · intro A
    fin_cases A
    · simp only [sphereFrameXY, inner_mkVec3_left]; ring
    · simp only [sphereFrameXY, inner_mkVec3_left]
      field_simp [hρ_ne, hr_ne]; rw [hρ_sq]; ring

/-- `sphereFrameYZ x` is an orthonormal spherical tangent frame whenever `x_1² + x_2² ≠ 0`. -/
theorem isSphereTangentFrame_sphereFrameYZ {x : EuclideanSpace ℝ (Fin 3)}
    (hyz : x 1 ^ 2 + x 2 ^ 2 ≠ 0) :
    IsSphereTangentFrame 3 x (sphereFrameYZ x) := by
  have hF := isSphereTangentFrame_sphereFrameXY (x := permuteYZ x) (by rwa [permuteYZ_sq_add_sq])
  refine ⟨?_, fun A ↦ ?_⟩
  · rw [orthonormal_iff_ite]; intro A B
    simp only [sphereFrameYZ, LinearIsometryEquiv.inner_map_map,
      orthonormal_iff_ite.mp hF.orthonormal A B]
  · simp only [sphereFrameYZ]
    rw [← permuteYZ.inner_map_map, permuteYZ.apply_symm_apply]
    exact hF.orth_radial A

private lemma contDiffAt_sphereFrameXY {m : WithTop ℕ∞} {x : EuclideanSpace ℝ (Fin 3)}
    (hxy : x 0 ^ 2 + x 1 ^ 2 ≠ 0) (A : Fin 2) :
    ContDiffAt ℝ m (fun y ↦ sphereFrameXY y A) x := by
  have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 :=
    lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) hxy.symm
  have hρ_ne : Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hx_ne : x ≠ 0 := ne_zero_iff_chart_cover_3d.mpr (Or.inl hxy)
  have hr_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx_ne
  have hc (i : Fin 3) : ContDiffAt ℝ m (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i) x :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contDiffAt
  have hρ : ContDiffAt ℝ m (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) x :=
    (((hc 0).pow 2).add ((hc 1).pow 2)).sqrt hxy
  have hr : ContDiffAt ℝ m (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) x :=
    contDiffAt_id.norm ℝ hx_ne
  fin_cases A
  · exact contDiffAt_mkVec3 ((hc 1).neg.div hρ hρ_ne) ((hc 0).div hρ hρ_ne) contDiffAt_const
  · exact contDiffAt_mkVec3
      (((hc 0).mul (hc 2)).div (hr.mul hρ) (mul_ne_zero hr_ne hρ_ne))
      (((hc 1).mul (hc 2)).div (hr.mul hρ) (mul_ne_zero hr_ne hρ_ne))
      (hρ.neg.div hr hr_ne)

private lemma sphereFrameXY_pos_homog (x : EuclideanSpace ℝ (Fin 3)) {s : ℝ} (hs : 0 < s)
    (A : Fin 2) : sphereFrameXY (s • x) A = sphereFrameXY x A := by
  have hρ : Real.sqrt ((s • x) 0 ^ 2 + (s • x) 1 ^ 2) = s * Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by
    have hsq : (s • x) 0 ^ 2 + (s • x) 1 ^ 2 = s ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by
      simp only [PiLp.smul_apply, smul_eq_mul]; ring
    rw [hsq, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  have hr : ‖s • x‖ = s * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  fin_cases A
  · change sphereFrameXY (s • x) 0 = sphereFrameXY x 0
    dsimp only [sphereFrameXY]
    rw [hρ]
    simp only [PiLp.smul_apply, smul_eq_mul]
    congr 1 <;> field_simp [hs.ne']
  · change sphereFrameXY (s • x) 1 = sphereFrameXY x 1
    dsimp only [sphereFrameXY]
    rw [hρ, hr]
    simp only [PiLp.smul_apply, smul_eq_mul]
    congr 1 <;> field_simp [hs.ne']

/-- At every `p ∈ ℝ^{1+3}` with `p.2 ≠ 0`, there exists a smooth local spherical tangent `2`-frame
around `p.2` that is orthonormal on a neighborhood of `p` and whose `outgoingNull` and
`ingoingNull` directional derivatives vanish at `p`. -/
theorem exists_smooth_sphereTangentFrame_3d {p : Spacetime 3} (hp : p.2 ≠ 0) :
    ∃ frame : EuclideanSpace ℝ (Fin 3) → Fin 2 → EuclideanSpace ℝ (Fin 3),
      IsSphereTangentFrame 3 p.2 (frame p.2) ∧
      (∀ᶠ q : Spacetime 3 in 𝓝 p, IsSphereTangentFrame 3 q.2 (frame q.2)) ∧
      (∀ (m : WithTop ℕ∞) (A : Fin 2),
        ContDiffAt ℝ m (fun q : Spacetime 3 ↦ sphereTangentVec 3 (frame q.2) A) p) ∧
      (∀ A : Fin 2,
        fderiv ℝ (fun q : Spacetime 3 ↦ sphereTangentVec 3 (frame q.2) A) p
          (outgoingNull 3 p) = 0) ∧
      (∀ A : Fin 2,
        fderiv ℝ (fun q : Spacetime 3 ↦ sphereTangentVec 3 (frame q.2) A) p
          (ingoingNull 3 p) = 0) := by
  have haux (frame : EuclideanSpace ℝ (Fin 3) → Fin 2 → EuclideanSpace ℝ (Fin 3))
      (hev : ∀ᶠ q : Spacetime 3 in 𝓝 p, IsSphereTangentFrame 3 q.2 (frame q.2))
      (hsm : ∀ (m : WithTop ℕ∞) (A : Fin 2), ContDiffAt ℝ m (fun y ↦ frame y A) p.2)
      (hhom : ∀ (s : ℝ), 0 < s → ∀ A : Fin 2, frame (s • p.2) A = frame p.2 A) :
      IsSphereTangentFrame 3 p.2 (frame p.2) ∧
      (∀ᶠ q : Spacetime 3 in 𝓝 p, IsSphereTangentFrame 3 q.2 (frame q.2)) ∧
      (∀ (m : WithTop ℕ∞) (A : Fin 2),
        ContDiffAt ℝ m (fun q : Spacetime 3 ↦ sphereTangentVec 3 (frame q.2) A) p) ∧
      (∀ A : Fin 2,
        fderiv ℝ (fun q : Spacetime 3 ↦ sphereTangentVec 3 (frame q.2) A) p
          (outgoingNull 3 p) = 0) ∧
      (∀ A : Fin 2,
        fderiv ℝ (fun q : Spacetime 3 ↦ sphereTangentVec 3 (frame q.2) A) p
          (ingoingNull 3 p) = 0) := by
    refine ⟨hev.self_of_nhds, hev,
      fun m A ↦ contDiffAt_const.prodMk ((hsm m A).comp p contDiffAt_snd), fun A ↦ ?_, fun A ↦ ?_⟩
    · have hg : DifferentiableAt ℝ (fun y ↦ sphereTangentVec 3 (frame y) A) p.2 :=
        (differentiableAt_const _).prodMk ((hsm 1 A).differentiableAt one_ne_zero)
      rw [outgoingNull_apply, map_add, fderiv_comp_snd_basisVec_zero p hg,
        fderiv_comp_snd_radialDir_of_pos_homog p hg
          (fun s hs ↦ by simp [sphereTangentVec_apply, hhom s hs A]), add_zero]
    · have hg : DifferentiableAt ℝ (fun y ↦ sphereTangentVec 3 (frame y) A) p.2 :=
        (differentiableAt_const _).prodMk ((hsm 1 A).differentiableAt one_ne_zero)
      rw [ingoingNull_apply, map_sub, fderiv_comp_snd_basisVec_zero p hg,
        fderiv_comp_snd_radialDir_of_pos_homog p hg
          (fun s hs ↦ by simp [sphereTangentVec_apply, hhom s hs A]), sub_zero]
  rcases ne_zero_iff_chart_cover_3d.mp hp with h01 | h12
  · have hcont : Continuous (fun q : Spacetime 3 ↦ q.2 0 ^ 2 + q.2 1 ^ 2) :=
      (((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_snd).pow 2).add
        (((EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_snd).pow 2)
    refine ⟨sphereFrameXY, haux sphereFrameXY ?_
      (fun _ A ↦ contDiffAt_sphereFrameXY h01 A) (fun _ hs A ↦ sphereFrameXY_pos_homog p.2 hs A)⟩
    filter_upwards [hcont.continuousAt.eventually_ne h01] with q hq
      using isSphereTangentFrame_sphereFrameXY hq
  · have hcont : Continuous (fun q : Spacetime 3 ↦ q.2 1 ^ 2 + q.2 2 ^ 2) :=
      (((EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_snd).pow 2).add
        (((EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_snd).pow 2)
    refine ⟨sphereFrameYZ, haux sphereFrameYZ ?_ (fun _ A ↦ ?_) (fun _ hs A ↦ ?_)⟩
    · filter_upwards [hcont.continuousAt.eventually_ne h12] with q hq
        using isSphereTangentFrame_sphereFrameYZ hq
    · exact permuteYZ.symm.contDiff.contDiffAt.comp p.2
        ((contDiffAt_sphereFrameXY (by rwa [permuteYZ_sq_add_sq]) A).comp p.2
          permuteYZ.contDiff.contDiffAt)
    · simp only [sphereFrameYZ, map_smul, sphereFrameXY_pos_homog (permuteYZ p.2) hs A]

/-- Index type for the `n` good light-cone tangential frame directions `{L, e_1, …, e_{n-1}}`. -/
inductive TangFrameIdx (n : ℕ) : Type
  /-- Outgoing null direction `L = ∂_t + ∂_r`. -/
  | L
  /-- Spherical tangent frame direction `e_A` (`A : Fin (n - 1)`). -/
  | sph (A : Fin (n - 1))
  deriving DecidableEq

/-- Finite enumeration of `TangFrameIdx n`. -/
instance instFintypeTangFrameIdx (n : ℕ) : Fintype (TangFrameIdx n) :=
  Fintype.ofEquiv (Unit ⊕ Fin (n - 1))
    { toFun | Sum.inl () => .L | Sum.inr A => .sph A
      invFun | .L => Sum.inl () | .sph A => Sum.inr A
      left_inv := fun x ↦ by rcases x with ⟨⟩ | A <;> rfl
      right_inv := fun V ↦ by cases V <;> rfl }

/-- Summation over `TangFrameIdx n` splits into `L` plus the `(n - 1)` spherical indices. -/
theorem sum_tangFrameIdx {M : Type*} [AddCommMonoid M] {n : ℕ} (f : TangFrameIdx n → M) :
    ∑ V : TangFrameIdx n, f V = f .L + ∑ A : Fin (n - 1), f (.sph A) := by
  let eqv : Unit ⊕ Fin (n - 1) ≃ TangFrameIdx n :=
    { toFun | Sum.inl () => .L | Sum.inr A => .sph A
      invFun | .L => Sum.inl () | .sph A => Sum.inr A
      left_inv := fun x ↦ by rcases x with ⟨⟩ | A <;> rfl
      right_inv := fun V ↦ by cases V <;> rfl }
  rw [← eqv.sum_comp]; simp [eqv]

/-- Index type for the full `(1 + n)` null frame `{L̄, L, e_1, …, e_{n-1}}`. -/
inductive NullFrameIdx (n : ℕ) : Type
  /-- Ingoing null direction `L̄ = ∂_t - ∂_r`. -/
  | Lb
  /-- Light-cone tangential direction in `TangFrameIdx n`. -/
  | tang (idx : TangFrameIdx n)
  deriving DecidableEq

/-- Finite enumeration of `NullFrameIdx n`. -/
instance instFintypeNullFrameIdx (n : ℕ) : Fintype (NullFrameIdx n) :=
  Fintype.ofEquiv (Unit ⊕ TangFrameIdx n)
    { toFun | Sum.inl () => .Lb | Sum.inr idx => .tang idx
      invFun | .Lb => Sum.inl () | .tang idx => Sum.inr idx
      left_inv := fun x ↦ by rcases x with ⟨⟩ | idx <;> rfl
      right_inv := fun V ↦ by cases V <;> rfl }

/-- Summation over `NullFrameIdx n` splits into `L̄` plus the tangential indices. -/
theorem sum_nullFrameIdx {M : Type*} [AddCommMonoid M] {n : ℕ} (f : NullFrameIdx n → M) :
    ∑ V : NullFrameIdx n, f V = f .Lb + ∑ W : TangFrameIdx n, f (.tang W) := by
  let eqv : Unit ⊕ TangFrameIdx n ≃ NullFrameIdx n :=
    { toFun | Sum.inl () => .Lb | Sum.inr idx => .tang idx
      invFun | .Lb => Sum.inl () | .tang idx => Sum.inr idx
      left_inv := fun x ↦ by rcases x with ⟨⟩ | idx <;> rfl
      right_inv := fun V ↦ by cases V <;> rfl }
  rw [← eqv.sum_comp]; simp [eqv]

/-- Evaluation of a tangential frame index in `{L, e_1, …, e_{n-1}}` at spacetime point `p`. -/
def tangFrameVec (n : ℕ) (p : Spacetime n)
    (e : Fin (n - 1) → EuclideanSpace ℝ (Fin n)) : TangFrameIdx n → Spacetime n
  | .L => outgoingNull n p
  | .sph A => sphereTangentVec n e A

theorem tangFrameVec_def (n : ℕ) (p : Spacetime n)
    (e : Fin (n - 1) → EuclideanSpace ℝ (Fin n)) :
    tangFrameVec n p e = fun | .L => outgoingNull n p | .sph A => sphereTangentVec n e A := by rfl

@[simp]
theorem tangFrameVec_L {n : ℕ} (p : Spacetime n) (e : Fin (n - 1) → EuclideanSpace ℝ (Fin n)) :
    tangFrameVec n p e .L = outgoingNull n p := by rfl

@[simp]
theorem tangFrameVec_sph {n : ℕ} (p : Spacetime n) (e : Fin (n - 1) → EuclideanSpace ℝ (Fin n))
    (A : Fin (n - 1)) : tangFrameVec n p e (.sph A) = sphereTangentVec n e A := by rfl

/-- Evaluation of a full null-frame index in `{L̄, L, e_1, …, e_{n-1}}` at spacetime point `p`. -/
def nullFrameVec (n : ℕ) (p : Spacetime n)
    (e : Fin (n - 1) → EuclideanSpace ℝ (Fin n)) : NullFrameIdx n → Spacetime n
  | .Lb => ingoingNull n p
  | .tang idx => tangFrameVec n p e idx

theorem nullFrameVec_def (n : ℕ) (p : Spacetime n)
    (e : Fin (n - 1) → EuclideanSpace ℝ (Fin n)) :
    nullFrameVec n p e = fun | .Lb => ingoingNull n p | .tang idx => tangFrameVec n p e idx := by
  rfl

@[simp]
theorem nullFrameVec_Lb {n : ℕ} (p : Spacetime n) (e : Fin (n - 1) → EuclideanSpace ℝ (Fin n)) :
    nullFrameVec n p e .Lb = ingoingNull n p := by rfl

@[simp]
theorem nullFrameVec_tang {n : ℕ} (p : Spacetime n) (e : Fin (n - 1) → EuclideanSpace ℝ (Fin n))
    (idx : TangFrameIdx n) : nullFrameVec n p e (.tang idx) = tangFrameVec n p e idx := by rfl

/-! ### 2. Null-Frame Metric Pairings, Orthonormal Completeness, and 2-Tensor Contraction -/

/-- Null normalization `m(L, L̄) = -2` away from the spatial axis `p.2 ≠ 0`. -/
theorem minkowskiBilinCLM_outgoingNull_ingoingNull {n : ℕ} {p : Spacetime n} (hp : p.2 ≠ 0) :
    minkowskiBilinCLM n (outgoingNull n p) (ingoingNull n p) = -2 := by
  simp only [outgoingNull_apply, ingoingNull_apply, radialDir_apply, basisVec_zero,
    Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub, zero_add, zero_sub, add_zero,
    sub_zero, minkowskiBilinCLM_apply, inner_neg_right, inner_unitRadial_self hp]
  norm_num

/-- Symmetric null normalization `m(L̄, L) = -2` away from the spatial axis `p.2 ≠ 0`. -/
theorem minkowskiBilinCLM_ingoingNull_outgoingNull {n : ℕ} {p : Spacetime n} (hp : p.2 ≠ 0) :
    minkowskiBilinCLM n (ingoingNull n p) (outgoingNull n p) = -2 := by
  rw [minkowskiBilinCLM_comm, minkowskiBilinCLM_outgoingNull_ingoingNull hp]

/-- Outgoing nullity `m(L, L) = 0` away from the spatial axis `p.2 ≠ 0`. -/
theorem minkowskiBilinCLM_outgoingNull_self {n : ℕ} {p : Spacetime n} (hp : p.2 ≠ 0) :
    minkowskiBilinCLM n (outgoingNull n p) (outgoingNull n p) = 0 := by
  simp only [outgoingNull_apply, radialDir_apply, basisVec_zero, Prod.fst_add, Prod.snd_add,
    zero_add, add_zero, minkowskiBilinCLM_apply, inner_unitRadial_self hp]
  norm_num

/-- Ingoing nullity `m(L̄, L̄) = 0` away from the spatial axis `p.2 ≠ 0`. -/
theorem minkowskiBilinCLM_ingoingNull_self {n : ℕ} {p : Spacetime n} (hp : p.2 ≠ 0) :
    minkowskiBilinCLM n (ingoingNull n p) (ingoingNull n p) = 0 := by
  simp only [ingoingNull_apply, radialDir_apply, basisVec_zero, Prod.fst_sub, Prod.snd_sub,
    zero_sub, sub_zero, minkowskiBilinCLM_apply, inner_neg_left, inner_neg_right, neg_neg,
    inner_unitRadial_self hp]
  norm_num

/-- Orthogonality `m(L, e_A) = 0` between `outgoingNull` and any spherical tangent vector. -/
theorem minkowskiBilinCLM_outgoingNull_sphereTangentVec {n : ℕ} {p : Spacetime n}
    {e : Fin (n - 1) → EuclideanSpace ℝ (Fin n)} (he : IsSphereTangentFrame n p.2 e)
    (A : Fin (n - 1)) :
    minkowskiBilinCLM n (outgoingNull n p) (sphereTangentVec n e A) = 0 := by
  simp [outgoingNull_apply, radialDir_apply, sphereTangentVec_apply, basisVec_zero,
    minkowskiBilinCLM_apply, real_inner_smul_left, real_inner_comm (e A) p.2, he.orth_radial A]

/-- Orthogonality `m(L̄, e_A) = 0` between `ingoingNull` and any spherical tangent vector. -/
theorem minkowskiBilinCLM_ingoingNull_sphereTangentVec {n : ℕ} {p : Spacetime n}
    {e : Fin (n - 1) → EuclideanSpace ℝ (Fin n)} (he : IsSphereTangentFrame n p.2 e)
    (A : Fin (n - 1)) :
    minkowskiBilinCLM n (ingoingNull n p) (sphereTangentVec n e A) = 0 := by
  simp [ingoingNull_apply, radialDir_apply, sphereTangentVec_apply, basisVec_zero,
    minkowskiBilinCLM_apply, real_inner_smul_left, real_inner_comm (e A) p.2, he.orth_radial A]

/-- Euclidean orthonormality `m(e_A, e_B) = δ_{AB}` of embedded spherical tangent vectors. -/
theorem minkowskiBilinCLM_sphereTangentVec {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    {e : Fin (n - 1) → EuclideanSpace ℝ (Fin n)} (he : IsSphereTangentFrame n x e)
    (A B : Fin (n - 1)) :
    minkowskiBilinCLM n (sphereTangentVec n e A) (sphereTangentVec n e B) =
      if A = B then 1 else 0 := by
  simp [minkowskiBilinCLM_apply, sphereTangentVec_apply,
    orthonormal_iff_ite.mp he.orthonormal A B]

private def radialSphereOrthonormalBasis {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    {e : Fin (n - 1) → EuclideanSpace ℝ (Fin n)} (he : IsSphereTangentFrame n x e) :
    OrthonormalBasis (Fin ((n - 1) + 1)) ℝ (EuclideanSpace ℝ (Fin n)) := by
  have hn : 1 ≤ n := one_le_of_euclidean_ne_zero hx
  let v : Fin ((n - 1) + 1) → EuclideanSpace ℝ (Fin n) := Matrix.vecCons (‖x‖⁻¹ • x) e
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_vecCons_iff]
    refine ⟨norm_unitRadial hx, fun A ↦ ?_, he.orthonormal⟩
    rw [real_inner_smul_left, real_inner_comm (e A) x, he.orth_radial A, mul_zero]
  have hcard : Fintype.card (Fin ((n - 1) + 1)) = finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [Fintype.card_fin, finrank_euclideanSpace_fin, Nat.sub_add_cancel hn]
  exact (basisOfLinearIndependentOfCardEqFinrank hv.linearIndependent hcard).toOrthonormalBasis
    (by simpa using hv)

/-- Orthogonal completeness of `{|x|⁻¹ x, e_1, …, e_{n-1}}` on `ℝⁿ` for `x ≠ 0`. -/
theorem euclidean_eq_radial_add_sum_sphereTangent {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) {e : Fin (n - 1) → EuclideanSpace ℝ (Fin n)} (he : IsSphereTangentFrame n x e)
    (w : EuclideanSpace ℝ (Fin n)) :
    w = (@inner ℝ (EuclideanSpace ℝ (Fin n)) _ (‖x‖⁻¹ • x) w) • (‖x‖⁻¹ • x) +
      ∑ A : Fin (n - 1), (@inner ℝ (EuclideanSpace ℝ (Fin n)) _ (e A) w) • e A := by
  let B := radialSphereOrthonormalBasis hx he
  have hB : ⇑B = Matrix.vecCons (‖x‖⁻¹ • x) e := by simp [B, radialSphereOrthonormalBasis]
  have hsum := (B.sum_repr' w).symm
  rwa [hB, Fin.sum_univ_succ, Matrix.cons_val_zero] at hsum

/-- Parseval identity for the radial-spherical orthonormal basis `{|x|⁻¹ x, e_1, …, e_{n-1}}`. -/
theorem euclidean_norm_sq_eq_radial_add_sum_sphereTangent {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) {e : Fin (n - 1) → EuclideanSpace ℝ (Fin n)} (he : IsSphereTangentFrame n x e)
    (w : EuclideanSpace ℝ (Fin n)) :
    ‖w‖ ^ 2 = (@inner ℝ (EuclideanSpace ℝ (Fin n)) _ (‖x‖⁻¹ • x) w) ^ 2 +
      ∑ A : Fin (n - 1), (@inner ℝ (EuclideanSpace ℝ (Fin n)) _ (e A) w) ^ 2 := by
  let B := radialSphereOrthonormalBasis hx he
  have hB : ⇑B = Matrix.vecCons (‖x‖⁻¹ • x) e := by simp [B, radialSphereOrthonormalBasis]
  have hsum := (B.sum_sq_inner_right w).symm
  rwa [hB, Fin.sum_univ_succ, Matrix.cons_val_zero] at hsum

/-- Decomposition of any spacetime vector `v ∈ ℝ^{1+n}` in the null frame
`{L̄, L, e_1, …, e_{n-1}}` at `p` (`p.2 ≠ 0`). -/
theorem spacetime_eq_nullFrame_decomp {n : ℕ} {p : Spacetime n} (hp : p.2 ≠ 0)
    {e : Fin (n - 1) → EuclideanSpace ℝ (Fin n)} (he : IsSphereTangentFrame n p.2 e)
    (v : Spacetime n) :
    v = (-1 / 2 * minkowskiBilinCLM n (outgoingNull n p) v) • ingoingNull n p +
      (-1 / 2 * minkowskiBilinCLM n (ingoingNull n p) v) • outgoingNull n p +
      ∑ A : Fin (n - 1),
        (minkowskiBilinCLM n (sphereTangentVec n e A) v) • sphereTangentVec n e A := by
  have hL : minkowskiBilinCLM n (outgoingNull n p) v = -v.1 + ⟪‖p.2‖⁻¹ • p.2, v.2⟫_ℝ := by
    simp [outgoingNull_apply, radialDir_apply, basisVec_zero, minkowskiBilinCLM_apply]
  have hLb : minkowskiBilinCLM n (ingoingNull n p) v = -v.1 - ⟪‖p.2‖⁻¹ • p.2, v.2⟫_ℝ := by
    simp [ingoingNull_apply, radialDir_apply, basisVec_zero, minkowskiBilinCLM_apply,
      sub_eq_add_neg]
  have heA (A : Fin (n - 1)) : minkowskiBilinCLM n (sphereTangentVec n e A) v = ⟪e A, v.2⟫_ℝ := by
    simp [sphereTangentVec_apply, minkowskiBilinCLM_apply]
  rw [hL, hLb]; simp only [heA]
  refine Prod.ext ?_ ?_
  · simp [outgoingNull_apply, ingoingNull_apply, radialDir_apply, basisVec_zero,
      sphereTangentVec_apply, Prod.fst_sum]; ring
  · simp only [outgoingNull_apply, ingoingNull_apply, radialDir_apply, basisVec_zero,
      sphereTangentVec_apply, Prod.snd_add, Prod.snd_sub, Prod.smul_snd, zero_add, zero_sub,
      Prod.snd_sum, smul_neg]
    have hrad : -((-1 / 2 * (-v.1 + ⟪‖p.2‖⁻¹ • p.2, v.2⟫_ℝ)) • (‖p.2‖⁻¹ • p.2)) +
        (-1 / 2 * (-v.1 - ⟪‖p.2‖⁻¹ • p.2, v.2⟫_ℝ)) • (‖p.2‖⁻¹ • p.2) =
        ⟪‖p.2‖⁻¹ • p.2, v.2⟫_ℝ • (‖p.2‖⁻¹ • p.2) := by
      rw [← neg_smul, ← add_smul]; congr 1; ring
    rw [hrad, ← euclidean_eq_radial_add_sum_sphereTangent hp he v.2]

private lemma sum_minkowskiSign_linear_eq_nullFrame {n : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {p : Spacetime n} (hp : p.2 ≠ 0)
    {e : Fin (n - 1) → EuclideanSpace ℝ (Fin n)} (he : IsSphereTangentFrame n p.2 e)
    (α : Spacetime n →ₗ[ℝ] ℝ) (Φ : Spacetime n →ₗ[ℝ] G) :
    ∑ ν : Fin (n + 1), (minkowskiSign n ν * α (basisVec n ν)) • Φ (basisVec n ν) =
      (-1 / 2 * α (outgoingNull n p)) • Φ (ingoingNull n p) +
      (-1 / 2 * α (ingoingNull n p)) • Φ (outgoingNull n p) +
      ∑ A : Fin (n - 1), α (sphereTangentVec n e A) • Φ (sphereTangentVec n e A) := by
  let u : Spacetime n := ∑ ν : Fin (n + 1), (minkowskiSign n ν * α (basisVec n ν)) • basisVec n ν
  have hu_pair (w : Spacetime n) : minkowskiBilinCLM n w u = α w := by
    simp only [u, map_sum, map_smul, smul_eq_mul]
    calc
      ∑ ν : Fin (n + 1),
          minkowskiSign n ν * α (basisVec n ν) * minkowskiBilinCLM n w (basisVec n ν)
        = ∑ ν : Fin (n + 1), coord n ν w * α (basisVec n ν) := by
          refine Finset.sum_congr rfl fun ν _ ↦ ?_
          rw [minkowskiBilinCLM_comm, minkowskiBilinCLM_eq_sum]
          simp only [coord_basisVec, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          calc
            minkowskiSign n ν * α (basisVec n ν) * (minkowskiSign n ν * coord n ν w)
              = (minkowskiSign n ν * minkowskiSign n ν) * coord n ν w * α (basisVec n ν) := by
                ring
            _ = coord n ν w * α (basisVec n ν) := by rw [minkowskiSign_sq, one_mul]
      _ = α (∑ ν : Fin (n + 1), coord n ν w • basisVec n ν) := by simp [map_sum, map_smul]
      _ = α w := by rw [spacetime_eq_sum_coord_basisVec]
  calc
    ∑ ν : Fin (n + 1), (minkowskiSign n ν * α (basisVec n ν)) • Φ (basisVec n ν)
      = Φ u := by simp [u, map_sum, map_smul]
    _ = (-1 / 2 * minkowskiBilinCLM n (outgoingNull n p) u) • Φ (ingoingNull n p) +
        (-1 / 2 * minkowskiBilinCLM n (ingoingNull n p) u) • Φ (outgoingNull n p) +
        ∑ A : Fin (n - 1),
          (minkowskiBilinCLM n (sphereTangentVec n e A) u) • Φ (sphereTangentVec n e A) := by
          conv_lhs => rw [spacetime_eq_nullFrame_decomp hp he u]
          simp only [map_add, map_smul, map_sum]
    _ = (-1 / 2 * α (outgoingNull n p)) • Φ (ingoingNull n p) +
        (-1 / 2 * α (ingoingNull n p)) • Φ (outgoingNull n p) +
        ∑ A : Fin (n - 1), α (sphereTangentVec n e A) • Φ (sphereTangentVec n e A) := by
          simp only [hu_pair]

private def evalSlot0 {n : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (M : TensorVal n 2 G) (v : Spacetime n) : Spacetime n →ₗ[ℝ] G where
  toFun u := M ![u, v]
  map_add' u₁ u₂ := by
    have h := M.map_update_add ![u₁, v] 0 u₁ u₂
    have hup (w : Spacetime n) : Function.update ![u₁, v] 0 w = ![w, v] := by
      ext i : 1; fin_cases i <;> rfl
    simpa only [hup] using h
  map_smul' c u := by
    have h := M.map_update_smul ![u, v] 0 c u
    have hup (w : Spacetime n) : Function.update ![u, v] 0 w = ![w, v] := by
      ext i : 1; fin_cases i <;> rfl
    simpa only [hup, RingHom.id_apply] using h

private def evalSlot1 {n : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (M : TensorVal n 2 G) (u : Spacetime n) : Spacetime n →ₗ[ℝ] G where
  toFun v := M ![u, v]
  map_add' v₁ v₂ := by
    have h := M.map_update_add ![u, v₁] 1 v₁ v₂
    have hup (w : Spacetime n) : Function.update ![u, v₁] 1 w = ![u, w] := by
      ext i : 1; fin_cases i <;> rfl
    simpa only [hup] using h
  map_smul' c v := by
    have h := M.map_update_smul ![u, v] 1 c v
    have hup (w : Spacetime n) : Function.update ![u, v] 1 w = ![u, w] := by
      ext i : 1; fin_cases i <;> rfl
    simpa only [hup, RingHom.id_apply] using h

/-- Asymmetric null-frame decomposition of the double Minkowski contraction
`∑_{ν, μ} η_ν η_μ H_{ν μ} W_{ν μ}`, isolating the `(1 / 4) H_{L L} W_{L̄ L̄}` term as the unique
contribution lacking any good tangential slot in `W`. -/
theorem sum_minkowski_contraction_eq_nullFrame {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {p : Spacetime n} (hp : p.2 ≠ 0)
    {e : Fin (n - 1) → EuclideanSpace ℝ (Fin n)} (he : IsSphereTangentFrame n p.2 e)
    (Hcov : TensorVal n 2 ℝ) (W : TensorVal n 2 F) :
    ∑ ν : Fin (n + 1), ∑ μ : Fin (n + 1),
        (minkowskiSign n ν * minkowskiSign n μ * Hcov ![basisVec n ν, basisVec n μ]) •
          W ![basisVec n ν, basisVec n μ] =
      (1 / 4 : ℝ) • (Hcov ![outgoingNull n p, outgoingNull n p] •
        W ![ingoingNull n p, ingoingNull n p]) +
      (1 / 4 : ℝ) • (Hcov ![outgoingNull n p, ingoingNull n p] •
        W ![ingoingNull n p, outgoingNull n p]) -
      (1 / 2 : ℝ) • ∑ A : Fin (n - 1),
        Hcov ![outgoingNull n p, sphereTangentVec n e A] •
          W ![ingoingNull n p, sphereTangentVec n e A] -
      (1 / 2 : ℝ) • ∑ μ : Fin (n + 1),
        (minkowskiSign n μ * Hcov ![ingoingNull n p, basisVec n μ]) •
          W ![outgoingNull n p, basisVec n μ] +
      ∑ A : Fin (n - 1), ∑ μ : Fin (n + 1),
        (minkowskiSign n μ * Hcov ![sphereTangentVec n e A, basisVec n μ]) •
          W ![sphereTangentVec n e A, basisVec n μ] := by
  rw [Finset.sum_comm]
  have hstep1 (μ : Fin (n + 1)) :
      ∑ ν : Fin (n + 1),
          (minkowskiSign n ν * minkowskiSign n μ * Hcov ![basisVec n ν, basisVec n μ]) •
            W ![basisVec n ν, basisVec n μ] =
        (-(1 / 2 : ℝ)) • ((minkowskiSign n μ * Hcov ![outgoingNull n p, basisVec n μ]) •
          W ![ingoingNull n p, basisVec n μ]) -
        (1 / 2 : ℝ) • ((minkowskiSign n μ * Hcov ![ingoingNull n p, basisVec n μ]) •
          W ![outgoingNull n p, basisVec n μ]) +
        ∑ A : Fin (n - 1),
          (minkowskiSign n μ * Hcov ![sphereTangentVec n e A, basisVec n μ]) •
            W ![sphereTangentVec n e A, basisVec n μ] := by
    have h0 := sum_minkowskiSign_linear_eq_nullFrame hp he
      (evalSlot0 Hcov (basisVec n μ)) (minkowskiSign n μ • evalSlot0 W (basisVec n μ))
    simp only [evalSlot0, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk] at h0
    calc
      ∑ ν : Fin (n + 1),
          (minkowskiSign n ν * minkowskiSign n μ * Hcov ![basisVec n ν, basisVec n μ]) •
            W ![basisVec n ν, basisVec n μ]
        = ∑ ν : Fin (n + 1),
            (minkowskiSign n ν * Hcov ![basisVec n ν, basisVec n μ]) •
              (minkowskiSign n μ • W ![basisVec n ν, basisVec n μ]) := by
            refine Finset.sum_congr rfl fun ν _ ↦ ?_
            rw [smul_smul]; congr 1; ring
      _ = _ := by
        rw [h0]; simp only [smul_smul]
        congr 1
        · module
        · refine Finset.sum_congr rfl fun A _ ↦ ?_
          congr 1; ring
  simp_rw [hstep1]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun μ A ↦ (minkowskiSign n μ * Hcov ![sphereTangentVec n e A, basisVec n μ]) •
      W ![sphereTangentVec n e A, basisVec n μ])]
  have hstep2 :
      (-(1 / 2 : ℝ)) • ∑ μ : Fin (n + 1),
          (minkowskiSign n μ * Hcov ![outgoingNull n p, basisVec n μ]) •
            W ![ingoingNull n p, basisVec n μ] =
        (1 / 4 : ℝ) • (Hcov ![outgoingNull n p, outgoingNull n p] •
          W ![ingoingNull n p, ingoingNull n p]) +
        (1 / 4 : ℝ) • (Hcov ![outgoingNull n p, ingoingNull n p] •
          W ![ingoingNull n p, outgoingNull n p]) -
        (1 / 2 : ℝ) • ∑ A : Fin (n - 1),
          Hcov ![outgoingNull n p, sphereTangentVec n e A] •
            W ![ingoingNull n p, sphereTangentVec n e A] := by
    have h1 := sum_minkowskiSign_linear_eq_nullFrame hp he
      (evalSlot1 Hcov (outgoingNull n p)) (evalSlot1 W (ingoingNull n p))
    simp only [evalSlot1, LinearMap.coe_mk, AddHom.coe_mk] at h1
    rw [h1]
    module
  rw [hstep2]

/-! ### 3. Tangential Derivatives, Orthogonal Gradient Splitting, and Klainerman Decompositions -/

section TangDeriv

variable {n k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Radial directional covariant derivative `∇_{∂_r} T` of a `k`-covariant tensor field `T`. -/
def radialCovDeriv (T : TensorField n k F) : TensorField n k F :=
  fun p ↦ covDerivDir (radialDir n p) T p

theorem radialCovDeriv_def (T : TensorField n k F) :
    radialCovDeriv T = fun p ↦ covDerivDir (radialDir n p) T p := by rfl

@[simp]
theorem radialCovDeriv_apply (T : TensorField n k F) (p : Spacetime n) :
    radialCovDeriv T p = covDerivDir (radialDir n p) T p := by rfl

/-- Coordinate spherical angular tangent vector `∂̸_i = e_{i+1} - (x^i / |x|) ∂_r` projecting the
`i`-th spatial basis vector orthogonally onto `(ℝ ∙ x)ᗮ`. -/
def angVec (n : ℕ) (i : Fin n) (p : Spacetime n) : Spacetime n :=
  basisVec n (Fin.succ i) - (p.2 i / ‖p.2‖) • radialDir n p

theorem angVec_def (n : ℕ) (i : Fin n) :
    angVec n i = fun p ↦ basisVec n (Fin.succ i) - (p.2 i / ‖p.2‖) • radialDir n p := by rfl

@[simp]
theorem angVec_apply {n : ℕ} (i : Fin n) (p : Spacetime n) :
    angVec n i p = basisVec n (Fin.succ i) - (p.2 i / ‖p.2‖) • radialDir n p := by rfl

/-- Orthogonal decomposition `e_{i+1} = ∂̸_i + (x^i / |x|) ∂_r` of every spatial basis vector. -/
theorem basisVec_succ_eq_angVec_add_radialDir {n : ℕ} (i : Fin n) (p : Spacetime n) :
    basisVec n (Fin.succ i) = angVec n i p + (p.2 i / ‖p.2‖) • radialDir n p := by
  simp [angVec_apply]

/-- Angular covariant derivative `∇̸_i T = ∇_{∂̸_i} T` of a `k`-covariant tensor field `T`. -/
def angCovDeriv (i : Fin n) (T : TensorField n k F) : TensorField n k F :=
  fun p ↦ covDerivDir (angVec n i p) T p

theorem angCovDeriv_def (i : Fin n) (T : TensorField n k F) :
    angCovDeriv i T = fun p ↦ covDerivDir (angVec n i p) T p := by rfl

@[simp]
theorem angCovDeriv_apply (i : Fin n) (T : TensorField n k F) (p : Spacetime n) :
    angCovDeriv i T p = covDerivDir (angVec n i p) T p := by rfl

/-- Squared light-cone tangential gradient norm `|∇_L T|_p² + ∑_{i=1}^n |∇̸_i T|_p²` at `p`. -/
def tangGradNormSq (T : TensorField n k F) (p : Spacetime n) : ℝ :=
  tensorNormSq (fun q ↦ covDerivDir (outgoingNull n q) T q) p +
    ∑ i : Fin n, tensorNormSq (angCovDeriv i T) p

theorem tangGradNormSq_def (T : TensorField n k F) (p : Spacetime n) :
    tangGradNormSq T p =
      tensorNormSq (fun q ↦ covDerivDir (outgoingNull n q) T q) p +
        ∑ i : Fin n, tensorNormSq (angCovDeriv i T) p := by rfl

/-- Nonnegativity of `tangGradNormSq`. -/
theorem tangGradNormSq_nonneg (T : TensorField n k F) (p : Spacetime n) :
    0 ≤ tangGradNormSq T p :=
  add_nonneg (tensorNormSq_nonneg _ p) (Finset.sum_nonneg fun _ _ ↦ tensorNormSq_nonneg _ p)

/-- Light-cone tangential gradient norm `|∂̄ T|_p = √(tangGradNormSq T p)` at `p`. -/
def tangGradNorm (T : TensorField n k F) (p : Spacetime n) : ℝ :=
  Real.sqrt (tangGradNormSq T p)

theorem tangGradNorm_def (T : TensorField n k F) (p : Spacetime n) :
    tangGradNorm T p = Real.sqrt (tangGradNormSq T p) := by rfl

/-- Nonnegativity of `tangGradNorm`. -/
theorem tangGradNorm_nonneg (T : TensorField n k F) (p : Spacetime n) :
    0 ≤ tangGradNorm T p := Real.sqrt_nonneg _

/-- Squaring `tangGradNorm` recovers `tangGradNormSq`. -/
theorem tangGradNorm_sq_eq (T : TensorField n k F) (p : Spacetime n) :
    tangGradNorm T p ^ 2 = tangGradNormSq T p :=
  Real.sq_sqrt (tangGradNormSq_nonneg T p)

end TangDeriv

/-- Expansion of `angVec n i p` in any orthonormal spherical tangent frame `{e_A}` at `p.2`. -/
theorem angVec_eq_sum_sphereTangentVec {n : ℕ} {p : Spacetime n} (hp : p.2 ≠ 0)
    {e : Fin (n - 1) → EuclideanSpace ℝ (Fin n)} (he : IsSphereTangentFrame n p.2 e)
    (i : Fin n) :
    angVec n i p = ∑ A : Fin (n - 1), (e A i) • sphereTangentVec n e A := by
  have hexp := euclidean_eq_radial_add_sum_sphereTangent hp he (EuclideanSpace.single i 1)
  have hin_rad : ⟪‖p.2‖⁻¹ • p.2, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = p.2 i / ‖p.2‖ := by
    rw [EuclideanSpace.inner_single_right]; simp [div_eq_inv_mul]
  have hin_sph (A : Fin (n - 1)) : ⟪e A, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = e A i := by
    rw [EuclideanSpace.inner_single_right]; simp
  rw [hin_rad] at hexp; simp only [hin_sph] at hexp
  refine Prod.ext ?_ ?_
  · simp [angVec_apply, basisVec_succ, radialDir_apply, sphereTangentVec_apply, Prod.fst_sum]
  · simp only [angVec_apply, basisVec_succ, radialDir_apply, sphereTangentVec_apply,
      Prod.snd_sub, Prod.smul_snd, Prod.snd_sum]
    exact sub_eq_of_eq_add' hexp

section OrthSplitting

variable {n k : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Spatial orthogonal gradient splitting: for any `F`-valued components `u_1, …, u_n` in a real
inner product space and `p.2 ≠ 0`, the squared angular projection sum plus the squared radial
projection equals `∑_{i=1}^n ‖u_i‖²`. -/
theorem sum_ang_norm_sq_add_radial_sq {p : Spacetime n} (hp : p.2 ≠ 0) (u : Fin (n + 1) → F) :
    (∑ i : Fin n,
        ‖u (Fin.succ i) -
          (p.2 i / ‖p.2‖) • (∑ j : Fin n, (p.2 j / ‖p.2‖) • u (Fin.succ j))‖ ^ 2) +
      ‖∑ j : Fin n, (p.2 j / ‖p.2‖) • u (Fin.succ j)‖ ^ 2 =
      ∑ i : Fin n, ‖u (Fin.succ i)‖ ^ 2 := by
  let ur : F := ∑ j : Fin n, (p.2 j / ‖p.2‖) • u (Fin.succ j)
  change (∑ i : Fin n, ‖u (Fin.succ i) - (p.2 i / ‖p.2‖) • ur‖ ^ 2) + ‖ur‖ ^ 2 =
    ∑ i : Fin n, ‖u (Fin.succ i)‖ ^ 2
  have hω_sq : ∑ i : Fin n, (p.2 i / ‖p.2‖) ^ 2 = 1 := by
    have hne : ‖p.2‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hp)
    simp_rw [div_pow, ← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq, div_self hne]
  have hexp (i : Fin n) :
      ‖u (Fin.succ i) - (p.2 i / ‖p.2‖) • ur‖ ^ 2 =
        ‖u (Fin.succ i)‖ ^ 2 - 2 * ⟪(p.2 i / ‖p.2‖) • u (Fin.succ i), ur⟫_ℝ +
          (p.2 i / ‖p.2‖) ^ 2 * ‖ur‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_smul_left, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sum_inner,
    ← Finset.sum_mul, hω_sq, one_mul]
  have hur : ⟪ur, ur⟫_ℝ = ‖ur‖ ^ 2 := real_inner_self_eq_norm_sq ur
  change (∑ i : Fin n, ‖u (Fin.succ i)‖ ^ 2 - 2 * ⟪ur, ur⟫_ℝ + ‖ur‖ ^ 2) + ‖ur‖ ^ 2 = _
  linarith [hur]

/-- Outgoing-null and angular gradient identity:
`‖u_0 + u_r‖² + ∑_{i=1}^n ‖u_i - (x^i / |x|) u_r‖² = ∑_{μ=0}^n ‖u_μ‖² + 2 ⟪u_0, u_r⟫`. -/
theorem outgoing_add_sum_ang_norm_sq {p : Spacetime n} (hp : p.2 ≠ 0) (u : Fin (n + 1) → F) :
    ‖u 0 + ∑ j : Fin n, (p.2 j / ‖p.2‖) • u (Fin.succ j)‖ ^ 2 +
      ∑ i : Fin n,
        ‖u (Fin.succ i) -
          (p.2 i / ‖p.2‖) • (∑ j : Fin n, (p.2 j / ‖p.2‖) • u (Fin.succ j))‖ ^ 2 =
      (∑ μ : Fin (n + 1), ‖u μ‖ ^ 2) +
        2 * @inner ℝ F _ (u 0) (∑ j : Fin n, (p.2 j / ‖p.2‖) • u (Fin.succ j)) := by
  have hsp := sum_ang_norm_sq_add_radial_sq hp u
  rw [norm_add_sq_real, Fin.sum_univ_succ]
  linarith

/-- Frame-invariance of the tangential gradient norm: for any spherical tangent frame `{e_A}` at
`p.2 ≠ 0` and any `F`-valued tensor field `T` with `[InnerProductSpace ℝ F]`, summing
`|∇_V T|_p²` over `V ∈ {L, e_1, …, e_{n-1}}` recovers `tangGradNormSq T p`. -/
theorem sum_tangFrameIdx_tensorNormSq_eq_tangGradNormSq {p : Spacetime n} (hp : p.2 ≠ 0)
    {e : Fin (n - 1) → EuclideanSpace ℝ (Fin n)} (he : IsSphereTangentFrame n p.2 e)
    (T : TensorField n k F) :
    ∑ V : TangFrameIdx n, tensorNormSq (fun q ↦ covDerivDir (tangFrameVec n q e V) T q) p =
      tangGradNormSq T p := by
  rw [sum_tangFrameIdx, tangGradNormSq_def]
  have hL : tensorNormSq (fun q ↦ covDerivDir (tangFrameVec n q e .L) T q) p =
      tensorNormSq (fun q ↦ covDerivDir (outgoingNull n q) T q) p := by
    simp only [tensorNormSq_def, covDerivDir_apply, tangFrameVec_L]
  rw [hL]; congr 1
  simp only [tensorNormSq_def, covDerivDir_apply, tangFrameVec_sph, angCovDeriv_apply]
  rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  let w : Fin (n - 1) → F := fun A ↦
    (fderiv ℝ T p (sphereTangentVec n e A)) (fun r ↦ basisVec n (α r))
  have hang (i : Fin n) :
      (fderiv ℝ T p (angVec n i p)) (fun r ↦ basisVec n (α r)) =
        ∑ A : Fin (n - 1), (e A i) • w A := by
    rw [angVec_eq_sum_sphereTangentVec hp he i, map_sum, sum_apply]
    exact Finset.sum_congr rfl fun A _ ↦ by simp only [map_smul, smul_apply, w]
  symm
  calc
    ∑ i : Fin n, ‖(fderiv ℝ T p (angVec n i p)) (fun r ↦ basisVec n (α r))‖ ^ 2
      = ∑ i : Fin n, ⟪∑ A : Fin (n - 1), (e A i) • w A, ∑ B : Fin (n - 1), (e B i) • w B⟫_ℝ :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hang i, real_inner_self_eq_norm_sq]
    _ = ∑ A : Fin (n - 1), ∑ B : Fin (n - 1),
          (∑ i : Fin n, e A i * e B i) * ⟪w A, w B⟫_ℝ := by
        simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun A _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun B _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ A : Fin (n - 1), ∑ B : Fin (n - 1),
          (if A = B then (1 : ℝ) else 0) * ⟪w A, w B⟫_ℝ := by
        refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ ?_
        have hin : ∑ i : Fin n, e A i * e B i = ⟪e A, e B⟫_ℝ := by
          simp [PiLp.inner_apply, mul_comm]
        rw [hin, orthonormal_iff_ite.mp he.orthonormal A B]
    _ = ∑ A : Fin (n - 1), ‖w A‖ ^ 2 := by simp

end OrthSplitting

/-! #### Klainerman Vector Decomposition Identities -/

private lemma scaling_eq_time_add_radial {n : ℕ} {p : Spacetime n} (hp : p.2 ≠ 0) :
    genVecField n .scaling p = p.1 • basisVec n 0 + ‖p.2‖ • radialDir n p := by
  have hne : ‖p.2‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  refine Prod.ext (by simp) ?_
  ext k
  simp only [genVecField_scaling, basisVec_zero, radialDir_apply, Prod.snd_add, Prod.smul_snd,
    PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, mul_zero, zero_add]
  field_simp [hne]

private lemma sum_div_norm_lorentz_boost {n : ℕ} {p : Spacetime n} (hp : p.2 ≠ 0) :
    ∑ j : Fin n, (p.2 j / ‖p.2‖) • genVecField n (.lorentz 0 (Fin.succ j)) p =
      ‖p.2‖ • basisVec n 0 + p.1 • radialDir n p := by
  have hne : ‖p.2‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  have hsq : ∑ j : Fin n, p.2 j ^ 2 = ‖p.2‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq p.2).symm
  refine Prod.ext ?_ ?_
  · simp only [genVecField_lorentz_zero_succ, basisVec_zero, basisVec_succ, radialDir_apply,
      Prod.fst_sum, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one, mul_zero, add_zero]
    simp_rw [div_mul_eq_mul_div, ← sq, ← Finset.sum_div, hsq]
    field_simp [hne]
  · ext k
    simp only [genVecField_lorentz_zero_succ, basisVec_zero, basisVec_succ, radialDir_apply,
      Prod.snd_sum, Prod.snd_add, Prod.smul_snd, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, PiLp.single_apply, smul_eq_mul,
      mul_zero, zero_add, mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    field_simp [hne]

/-- Expression of the angular vector `∂̸_i` in terms of spatial Lorentz rotations `Ω_{i+1, j+1}`
for `p.2 ≠ 0`. -/
theorem angVec_eq_sum_lorentz_spatial {n : ℕ} {p : Spacetime n} (hp : p.2 ≠ 0) (i : Fin n) :
    angVec n i p =
      ∑ j : Fin n, (p.2 j / ‖p.2‖ ^ 2) •
        genVecField n (.lorentz (Fin.succ i) (Fin.succ j)) p := by
  have hne : ‖p.2‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  have hsq : ∑ j : Fin n, p.2 j ^ 2 = ‖p.2‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq p.2).symm
  refine Prod.ext (by simp [angVec_apply, basisVec_succ, radialDir_apply, Prod.fst_sum]) ?_
  ext k
  simp only [angVec_apply, basisVec_succ, radialDir_apply, genVecField_lorentz_succ_succ,
    Prod.snd_sub, Prod.smul_snd, Prod.snd_sum, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  have h1 : (∑ j : Fin n, if k = i then p.2 j / ‖p.2‖ ^ 2 * p.2 j else 0) =
      if k = i then 1 else 0 := by
    split_ifs
    · simp_rw [div_mul_eq_mul_div, ← sq, ← Finset.sum_div, hsq, div_self (pow_ne_zero 2 hne)]
    · exact Finset.sum_const_zero
  rw [h1]
  field_simp [hne]

/-- Expression of the angular vector `∂̸_i` in terms of hyperbolic Lorentz boosts `Ω_{0, j+1}` for
`p.2 ≠ 0` and `p.1 ≠ 0`. -/
theorem angVec_eq_lorentz_boost {n : ℕ} {p : Spacetime n} (hp : p.2 ≠ 0) (ht : p.1 ≠ 0)
    (i : Fin n) :
    angVec n i p = (p.1)⁻¹ •
      (genVecField n (.lorentz 0 (Fin.succ i)) p -
        (p.2 i / ‖p.2‖) •
          ∑ j : Fin n, (p.2 j / ‖p.2‖) • genVecField n (.lorentz 0 (Fin.succ j)) p) := by
  have hne : ‖p.2‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  rw [sum_div_norm_lorentz_boost hp, genVecField_lorentz_zero_succ, angVec_apply]
  refine Prod.ext ?_ ?_
  · simp only [basisVec_zero, basisVec_succ, radialDir_apply, Prod.fst_sub, Prod.fst_add,
      Prod.smul_fst, smul_eq_mul, mul_one, mul_zero, add_zero]
    field_simp [hne, ht]; ring
  · ext k
    simp only [basisVec_zero, basisVec_succ, radialDir_apply, Prod.snd_sub, Prod.snd_add,
      Prod.smul_snd, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
      PiLp.single_apply, smul_eq_mul, mul_zero, zero_add]
    field_simp [hne, ht]

/-- Klainerman scaling-boost decomposition `(t + |x|) L = S + ∑_{j=1}^n (x^j / |x|) Ω_{0, j}` for
`p.2 ≠ 0`. -/
theorem add_spatialRadius_smul_outgoingNull {n : ℕ} {p : Spacetime n} (hp : p.2 ≠ 0) :
    (p.1 + ‖p.2‖) • outgoingNull n p =
      genVecField n .scaling p +
        ∑ j : Fin n, (p.2 j / ‖p.2‖) • genVecField n (.lorentz 0 (Fin.succ j)) p := by
  rw [scaling_eq_time_add_radial hp, sum_div_norm_lorentz_boost hp, outgoingNull_apply]
  module

/-- Klainerman scaling-boost decomposition `(t - |x|) L̄ = S - ∑_{j=1}^n (x^j / |x|) Ω_{0, j}` for
`p.2 ≠ 0`. -/
theorem sub_spatialRadius_smul_ingoingNull {n : ℕ} {p : Spacetime n} (hp : p.2 ≠ 0) :
    (p.1 - ‖p.2‖) • ingoingNull n p =
      genVecField n .scaling p -
        ∑ j : Fin n, (p.2 j / ‖p.2‖) • genVecField n (.lorentz 0 (Fin.succ j)) p := by
  rw [scaling_eq_time_add_radial hp, sum_div_norm_lorentz_boost hp, ingoingNull_apply]
  module

/-- Polynomial Klainerman identity `(|x|² - t²) e_0 = ∑_{j=1}^n x^j Ω_{0, j} - t S` valid at all
spacetime points `p ∈ ℝ^{1+n}`. -/
theorem sub_sq_smul_basisVec_zero {n : ℕ} (p : Spacetime n) :
    (‖p.2‖ ^ 2 - p.1 ^ 2) • basisVec n 0 =
      (∑ j : Fin n, p.2 j • genVecField n (.lorentz 0 (Fin.succ j)) p) -
        p.1 • genVecField n .scaling p := by
  have hsq : ∑ j : Fin n, p.2 j ^ 2 = ‖p.2‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq p.2).symm
  refine Prod.ext ?_ ?_
  · simp only [basisVec_zero, basisVec_succ, genVecField_lorentz_zero_succ, genVecField_scaling,
      Prod.fst_sub, Prod.fst_add, Prod.smul_fst, Prod.fst_sum, smul_eq_mul, mul_one, mul_zero,
      add_zero, ← sq, hsq]
  · ext k
    simp only [basisVec_zero, basisVec_succ, genVecField_lorentz_zero_succ, genVecField_scaling,
      Prod.snd_sub, Prod.snd_add, Prod.smul_snd, Prod.snd_sum, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, PiLp.single_apply,
      smul_eq_mul, mul_zero, zero_add, mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    ring

/-- Polynomial Klainerman identity
`(|x|² - t²) e_{i+1} = x^i S - t Ω_{0, i+1} + ∑_{j=1}^n x^j Ω_{i+1, j+1}` valid at all spacetime
points `p ∈ ℝ^{1+n}`. -/
theorem sub_sq_smul_basisVec_succ {n : ℕ} (i : Fin n) (p : Spacetime n) :
    (‖p.2‖ ^ 2 - p.1 ^ 2) • basisVec n (Fin.succ i) =
      p.2 i • genVecField n .scaling p -
        p.1 • genVecField n (.lorentz 0 (Fin.succ i)) p +
        ∑ j : Fin n, p.2 j • genVecField n (.lorentz (Fin.succ i) (Fin.succ j)) p := by
  have hsq : ∑ j : Fin n, p.2 j ^ 2 = ‖p.2‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq p.2).symm
  refine Prod.ext ?_ ?_
  · simp only [basisVec_zero, basisVec_succ, genVecField_scaling, genVecField_lorentz_zero_succ,
      genVecField_lorentz_succ_succ, Prod.fst_add, Prod.fst_sub, Prod.smul_fst, Prod.fst_sum,
      smul_eq_mul, mul_zero, mul_one, add_zero, sub_zero, Finset.sum_const_zero]
    ring
  · ext k
    simp only [basisVec_zero, basisVec_succ, genVecField_scaling, genVecField_lorentz_zero_succ,
      genVecField_lorentz_succ_succ, Prod.snd_add, Prod.snd_sub, Prod.smul_snd, Prod.snd_sum,
      WithLp.ofLp_sum, Finset.sum_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      PiLp.zero_apply, PiLp.single_apply, smul_eq_mul, mul_zero, zero_add, mul_sub,
      Finset.sum_sub_distrib, mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have h1 : (∑ j : Fin n, if k = i then p.2 j * p.2 j else 0) =
        if k = i then ‖p.2‖ ^ 2 else 0 := by
      split_ifs
      · simp_rw [← sq, hsq]
      · exact Finset.sum_const_zero
    rw [h1]
    split_ifs <;> ring

end KlainermanWave
