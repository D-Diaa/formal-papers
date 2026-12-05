module

public import PaperLib.Geometry.Convex.Polar
public import PaperLib.Geometry.Convex.StarBody
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Spherical Subsets, $C^{1,1}$ Radial Bumps, and Unconditional Convexity of Perturbations

Reusable spherical-geometry and radial-perturbation theory on `EuclideanSpace ℝ (Fin n)`,
bridging directly to `PaperLib.Geometry.Convex.StarBody` and `PaperLib.Geometry.Convex.Polar`:
spherical subsets (great/parallel subspheres, geodesic distance, chord identity, cap disks, layers,
dyadic layers using real subtraction `((k : ℝ) - 1) / (2 : ℝ) ^ n`), piecewise cubic Hermite
$C^{1,1}$ bump profile and spherical/equatorial bumps, radial perturbations, Wulff shapes,
dimension-sharp witnesses, and unconditional convexity of small radial perturbations.

## Main declarations

- `Convex.greatSubsphere`, `Convex.parallelSubsphere`, `Convex.sphericalDist`,
  `Convex.norm_sub_sq_eq_two_mul_one_sub_inner`, `Convex.sphericalCapDisk`,
  `Convex.sphericalLayer`, `Convex.dyadicSphericalLayer`,
  `Convex.disjoint_dyadicSphericalLayer_two_mul`.
- `Convex.bumpProfile`, `Convex.bumpProfileDeriv`, `Convex.bumpProfile_sub_le_quad`,
  `Convex.hasDerivAt_bumpProfile`, `Convex.sphericalBump`,
  `Convex.mul_sphericalBump_le_of_cap_inclusion`, `Convex.equatorialBeltBump`,
  `Convex.one_div_thousand_le_equatorialBeltBump`.
- `Convex.radialPerturbationSet`, `Convex.isStarBody_radialPerturbationSet`,
  `Convex.wulffShapeSphere`, `Convex.wulffShapeSphereBody`,
  `Convex.oneSidedPolar_starSetOfSphereFun`, `Convex.IsSphericalQuadBounded`,
  `Convex.isSphericalQuadBounded_sphericalBump`, `Convex.isSphericalQuadBounded_equatorialBeltBump`,
  `Convex.isSphericalQuadBounded_of_fin_one`, `Convex.exists_not_isSphericalQuadBounded`,
  `Convex.exists_pos_forall_convexBody_radialPerturbationSet`.
-/

public section

open Metric Set Filter
open scoped RealInnerProductSpace Topology Pointwise

namespace Convex

private lemma one_sub_cos_pos_of_mem_Ioc {δ : ℝ} (h0 : 0 < δ) (hpi : δ ≤ Real.pi) :
    0 < 1 - Real.cos δ := by
  have h := Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le) ⟨h0.le, hpi⟩ h0
  rw [Real.cos_zero] at h; linarith

private lemma two_mul_one_sub_cos_half_le {δ : ℝ} (h0 : 0 ≤ δ) (hpi : δ ≤ Real.pi) :
    2 * (1 - Real.cos (δ / 2)) ≤ 1 - Real.cos δ := by
  have hnn : 0 ≤ Real.cos (δ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hle := Real.cos_le_one (δ / 2)
  have hd : Real.cos δ = 2 * Real.cos (δ / 2) ^ 2 - 1 := by
    have := Real.cos_two_mul (δ / 2); rwa [show 2 * (δ / 2) = δ by ring] at this
  rw [hd]; nlinarith

private lemma unit_smul_norm {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private lemma norm_smul_unit {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ‖x‖ • (‖x‖⁻¹ • x) = x := by
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

private lemma isCompact_of_isClosed_sub_sphere {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin n))}
    (hc : IsClosed s) (hs : ∀ u ∈ s, ‖u‖ = 1) : IsCompact s :=
  (isCompact_sphere 0 1).of_isClosed_subset hc fun u hu ↦ mem_sphere_zero_iff_norm.mpr (hs u hu)

/-! ### Spherical geometry subsets on `EuclideanSpace ℝ (Fin n)` -/

section SphericalGeometry
variable {n : ℕ}

section Subspheres
variable (ξ : EuclideanSpace ℝ (Fin n))
/-- Great subsphere orthogonal to $\xi$: $\{ u \in S^{n-1} \mid \langle u, \xi \rangle = 0 \}$. -/
def greatSubsphere : Set (EuclideanSpace ℝ (Fin n)) := {u | ‖u‖ = 1 ∧ ⟪u, ξ⟫ = 0}

theorem greatSubsphere_def : greatSubsphere ξ = {u | ‖u‖ = 1 ∧ ⟪u, ξ⟫ = 0} := (rfl)

/-- Parallel subsphere at height $t$: $\{ u \in S^{n-1} \mid \langle u, \xi \rangle = t \}$. -/
def parallelSubsphere (t : ℝ) : Set (EuclideanSpace ℝ (Fin n)) := {u | ‖u‖ = 1 ∧ ⟪u, ξ⟫ = t}

theorem parallelSubsphere_def (t : ℝ) :
    parallelSubsphere ξ t = {u | ‖u‖ = 1 ∧ ⟪u, ξ⟫ = t} := (rfl)

@[simp, grind =] theorem parallelSubsphere_zero_eq_greatSubsphere :
    parallelSubsphere ξ 0 = greatSubsphere ξ := (rfl)

/-- Every parallel subsphere is closed. -/
theorem isClosed_parallelSubsphere (t : ℝ) : IsClosed (parallelSubsphere ξ t) := by
  rw [show parallelSubsphere ξ t = sphere 0 1 ∩ {u | ⟪u, ξ⟫ = t} by
    ext; simp [parallelSubsphere_def]]
  exact isClosed_sphere.inter (isClosed_eq (continuous_id.inner continuous_const) continuous_const)

/-- Every parallel subsphere is compact. -/
theorem isCompact_parallelSubsphere (t : ℝ) : IsCompact (parallelSubsphere ξ t) :=
  isCompact_of_isClosed_sub_sphere (isClosed_parallelSubsphere ξ t) fun _ hu ↦ hu.1

/-- Every great subsphere is closed. -/
theorem isClosed_greatSubsphere : IsClosed (greatSubsphere ξ) := isClosed_parallelSubsphere ξ 0

/-- Every great subsphere is compact. -/
theorem isCompact_greatSubsphere : IsCompact (greatSubsphere ξ) := isCompact_parallelSubsphere ξ 0
end Subspheres

@[simp, grind =] theorem mem_greatSubsphere {ξ u : EuclideanSpace ℝ (Fin n)} :
    u ∈ greatSubsphere ξ ↔ ‖u‖ = 1 ∧ ⟪u, ξ⟫ = 0 := Iff.rfl

@[simp, grind =] theorem mem_parallelSubsphere {ξ u : EuclideanSpace ℝ (Fin n)} {t : ℝ} :
    u ∈ parallelSubsphere ξ t ↔ ‖u‖ = 1 ∧ ⟪u, ξ⟫ = t := Iff.rfl

/-- If $\|\xi\| \le 1$ and $|t| > 1$, `parallelSubsphere ξ t` is empty. -/
theorem parallelSubsphere_eq_empty_of_one_lt_abs {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ‖ξ‖ ≤ 1) {t : ℝ} (ht : 1 < |t|) : parallelSubsphere ξ t = ∅ := by
  ext u; simp only [mem_parallelSubsphere, mem_empty_iff_false, iff_false, not_and]
  rintro hu rfl
  linarith [(abs_real_inner_le_norm u ξ).trans (show ‖u‖ * ‖ξ‖ ≤ 1 by rwa [hu, one_mul])]

section SphericalDistAPI
variable (u v : EuclideanSpace ℝ (Fin n))
/-- Geodesic angular distance $\arccos \langle u, v \rangle$ on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def sphericalDist : ℝ := Real.arccos ⟪u, v⟫

theorem sphericalDist_def : sphericalDist u v = Real.arccos ⟪u, v⟫ := (rfl)

theorem sphericalDist_comm : sphericalDist u v = sphericalDist v u := by
  rw [sphericalDist_def, sphericalDist_def, real_inner_comm]

theorem sphericalDist_nonneg : 0 ≤ sphericalDist u v := Real.arccos_nonneg _

theorem sphericalDist_le_pi : sphericalDist u v ≤ Real.pi := Real.arccos_le_pi _
end SphericalDistAPI

@[simp, grind =] theorem sphericalDist_linearIsometryEquiv
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (u v : EuclideanSpace ℝ (Fin n)) : sphericalDist (U u) (U v) = sphericalDist u v := by
  rw [sphericalDist_def, sphericalDist_def, U.inner_map_map]

section UnitVec
variable {u v : EuclideanSpace ℝ (Fin n)}
@[simp, grind =] theorem sphericalDist_self (hu : ‖u‖ = 1) : sphericalDist u u = 0 := by
  rw [sphericalDist_def, real_inner_self_eq_norm_sq, hu, one_pow, Real.arccos_one]

/-- For unit vectors $u, v$, $\cos(\mathrm{sphericalDist}(u, v)) = \langle u, v \rangle$. -/
theorem cos_sphericalDist (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : Real.cos (sphericalDist u v) = ⟪u, v⟫ :=
  let hm := abs_le.mp ((abs_real_inner_le_norm u v).trans_eq (by rw [hu, hv, mul_one]))
  Real.cos_arccos hm.1 hm.2

/-- Chord-length identity for unit vectors: $\|u - v\|^2 = 2 (1 - \langle u, v \rangle)$. -/
theorem norm_sub_sq_eq_two_mul_one_sub_inner (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖u - v‖ ^ 2 = 2 * (1 - ⟪u, v⟫) := by rw [norm_sub_sq_real, hu, hv]; ring

/-- For unit vectors $u, v$, `sphericalDist u v = 0 ↔ u = v`. -/
theorem sphericalDist_eq_zero_iff (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    sphericalDist u v = 0 ↔ u = v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ sphericalDist_self hu⟩
  have hcos : ⟪u, v⟫ = 1 := by rw [← cos_sphericalDist hu hv, h, Real.cos_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (by rw [norm_sub_sq_eq_two_mul_one_sub_inner hu hv, hcos]; ring)))

/-- For unit vectors and $\delta \in [0, \pi]$, `sphericalDist u v ≤ δ ↔ Real.cos δ ≤ ⟪u, v⟫`. -/
theorem sphericalDist_le_iff_cos_le_inner (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδpi : δ ≤ Real.pi) : sphericalDist u v ≤ δ ↔ Real.cos δ ≤ ⟪u, v⟫ :=
  cos_sphericalDist hu hv ▸ (Real.strictAntiOn_cos.le_iff_ge ⟨hδ0, hδpi⟩
    ⟨sphericalDist_nonneg u v, sphericalDist_le_pi u v⟩).symm

/-- For unit vectors and $\delta \in [0, \pi]$, `sphericalDist u v < δ ↔ Real.cos δ < ⟪u, v⟫`. -/
theorem sphericalDist_lt_iff_cos_lt_inner (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδpi : δ ≤ Real.pi) : sphericalDist u v < δ ↔ Real.cos δ < ⟪u, v⟫ :=
  cos_sphericalDist hu hv ▸ (Real.strictAntiOn_cos.lt_iff_gt ⟨hδ0, hδpi⟩
    ⟨sphericalDist_nonneg u v, sphericalDist_le_pi u v⟩).symm
end UnitVec

section CapsAndLayers
variable (ξ : EuclideanSpace ℝ (Fin n))
/-- Closed spherical cap disk centered at $\xi$ of geodesic radius $\delta$. -/
def sphericalCapDisk (δ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {u | ‖u‖ = 1 ∧ sphericalDist u ξ ≤ δ}

theorem sphericalCapDisk_def (δ : ℝ) :
    sphericalCapDisk ξ δ = {u | ‖u‖ = 1 ∧ sphericalDist u ξ ≤ δ} := (rfl)

/-- Every spherical cap disk is closed. -/
theorem isClosed_sphericalCapDisk (δ : ℝ) : IsClosed (sphericalCapDisk ξ δ) := by
  rw [show sphericalCapDisk ξ δ = sphere 0 1 ∩ {u | Real.arccos ⟪u, ξ⟫ ≤ δ} by
    ext; simp [sphericalCapDisk_def, sphericalDist_def]]
  exact isClosed_sphere.inter (isClosed_le
    (Real.continuous_arccos.comp (continuous_id.inner continuous_const)) continuous_const)

/-- Every spherical cap disk is compact. -/
theorem isCompact_sphericalCapDisk (δ : ℝ) : IsCompact (sphericalCapDisk ξ δ) :=
  isCompact_of_isClosed_sub_sphere (isClosed_sphericalCapDisk ξ δ) fun _ hu ↦ hu.1

/-- Monotonicity of spherical cap disks in the radius $\delta$. -/
theorem sphericalCapDisk_mono {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) :
    sphericalCapDisk ξ δ₁ ⊆ sphericalCapDisk ξ δ₂ := fun _ hu ↦ ⟨hu.1, hu.2.trans h⟩

/-- Closed spherical layer between heights $t_1$ and $t_2$ relative to $\xi$. -/
def sphericalLayer (t₁ t₂ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {u | ‖u‖ = 1 ∧ t₁ ≤ ⟪u, ξ⟫ ∧ ⟪u, ξ⟫ ≤ t₂}

theorem sphericalLayer_def (t₁ t₂ : ℝ) :
    sphericalLayer ξ t₁ t₂ = {u | ‖u‖ = 1 ∧ t₁ ≤ ⟪u, ξ⟫ ∧ ⟪u, ξ⟫ ≤ t₂} := (rfl)

/-- Every spherical layer is closed. -/
theorem isClosed_sphericalLayer (t₁ t₂ : ℝ) : IsClosed (sphericalLayer ξ t₁ t₂) := by
  rw [show sphericalLayer ξ t₁ t₂ = sphere 0 1 ∩ ({u | t₁ ≤ ⟪u, ξ⟫} ∩ {u | ⟪u, ξ⟫ ≤ t₂}) by
    ext; simp [sphericalLayer_def]]
  exact isClosed_sphere.inter ((isClosed_le continuous_const
    (continuous_id.inner continuous_const)).inter
    (isClosed_le (continuous_id.inner continuous_const) continuous_const))

/-- Every spherical layer is compact. -/
theorem isCompact_sphericalLayer (t₁ t₂ : ℝ) : IsCompact (sphericalLayer ξ t₁ t₂) :=
  isCompact_of_isClosed_sub_sphere (isClosed_sphericalLayer ξ t₁ t₂) fun _ hu ↦ hu.1
end CapsAndLayers

@[simp, grind =] theorem mem_sphericalCapDisk {ξ u : EuclideanSpace ℝ (Fin n)} {δ : ℝ} :
    u ∈ sphericalCapDisk ξ δ ↔ ‖u‖ = 1 ∧ sphericalDist u ξ ≤ δ := Iff.rfl

/-- Cosine characterization of `sphericalCapDisk ξ δ` for $\delta \in [0, \pi]$. -/
theorem mem_sphericalCapDisk_iff_cos_le_inner {ξ u : EuclideanSpace ℝ (Fin n)}
    (hξ : ‖ξ‖ = 1) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδpi : δ ≤ Real.pi) :
    u ∈ sphericalCapDisk ξ δ ↔ ‖u‖ = 1 ∧ Real.cos δ ≤ ⟪u, ξ⟫ :=
  and_congr_right fun hu ↦ sphericalDist_le_iff_cos_le_inner hu hξ hδ0 hδpi

@[simp, grind =] theorem mem_sphericalLayer {ξ u : EuclideanSpace ℝ (Fin n)} {t₁ t₂ : ℝ} :
    u ∈ sphericalLayer ξ t₁ t₂ ↔ ‖u‖ = 1 ∧ t₁ ≤ ⟪u, ξ⟫ ∧ ⟪u, ξ⟫ ≤ t₂ := Iff.rfl

/-- The $k$-th dyadic spherical layer $L_k(\xi)$ between heights $((k : \mathbb{R}) - 1) / 2^n$
and $(k : \mathbb{R}) / 2^n$ (real subtraction avoids $\mathbb{N}$ truncation at $k = 0$). -/
noncomputable def dyadicSphericalLayer (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  sphericalLayer ξ (((k : ℝ) - 1) / (2 : ℝ) ^ n) ((k : ℝ) / (2 : ℝ) ^ n)

theorem dyadicSphericalLayer_def (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    dyadicSphericalLayer n ξ k =
      sphericalLayer ξ (((k : ℝ) - 1) / (2 : ℝ) ^ n) ((k : ℝ) / (2 : ℝ) ^ n) := (rfl)

@[simp, grind =] theorem mem_dyadicSphericalLayer {ξ u : EuclideanSpace ℝ (Fin n)} {k : ℕ} :
    u ∈ dyadicSphericalLayer n ξ k ↔
      ‖u‖ = 1 ∧ ((k : ℝ) - 1) / (2 : ℝ) ^ n ≤ ⟪u, ξ⟫ ∧ ⟪u, ξ⟫ ≤ (k : ℝ) / (2 : ℝ) ^ n := Iff.rfl

/-- Distinct even dyadic spherical layers $L_{2 k_1}(\xi)$ and $L_{2 k_2}(\xi)$ ($k_1 \ne k_2$)
are disjoint because they are separated by an odd layer of width $2^{-n}$. -/
theorem disjoint_dyadicSphericalLayer_two_mul (ξ : EuclideanSpace ℝ (Fin n))
    {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    Disjoint (dyadicSphericalLayer n ξ (2 * k₁)) (dyadicSphericalLayer n ξ (2 * k₂)) := by
  have hlt : ∀ {a b : ℕ}, a < b →
      Disjoint (dyadicSphericalLayer n ξ (2 * a)) (dyadicSphericalLayer n ξ (2 * b)) :=
    fun {a b} hab ↦ Set.disjoint_left.mpr fun _ ha hb ↦ by
      have hle : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
      linarith [ha.2.2, hb.2.1, div_lt_div_of_pos_right (c := (2 : ℝ) ^ n)
        (show ((2 * a : ℕ) : ℝ) < ((2 * b : ℕ) : ℝ) - 1 by push_cast; linarith) (by positivity)]
  exact (lt_or_gt_of_ne hne).elim hlt fun h ↦ (hlt h).symm
end SphericalGeometry

/-! ### $C^{1,1}$ bump profile and spherical bumps -/

section BumpProfile

/-- Piecewise cubic Hermite $C^{1,1}$ cutoff profile: $1$ on $(-\infty, 0]$,
$1 - 3 s^2 + 2 s^3$ on $[0, 1]$, and $0$ on $[1, \infty)$. -/
noncomputable def bumpProfile (s : ℝ) : ℝ :=
  if s ≤ 0 then 1 else if 1 ≤ s then 0 else 1 - 3 * s ^ 2 + 2 * s ^ 3

theorem bumpProfile_def (s : ℝ) : bumpProfile s =
    if s ≤ 0 then 1 else if 1 ≤ s then 0 else 1 - 3 * s ^ 2 + 2 * s ^ 3 := (rfl)

/-- Continuous derivative of `Convex.bumpProfile`: $-6 s (1 - s)$ on $(0, 1)$, $0$ outside. -/
noncomputable def bumpProfileDeriv (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if 1 ≤ s then 0 else -6 * s * (1 - s)

theorem bumpProfileDeriv_def (s : ℝ) :
    bumpProfileDeriv s = if s ≤ 0 then 0 else if 1 ≤ s then 0 else -6 * s * (1 - s) := (rfl)

theorem bumpProfile_of_nonpos {s : ℝ} (hs : s ≤ 0) : bumpProfile s = 1 := by
  rw [bumpProfile_def]; simp [hs]

theorem bumpProfile_of_one_le {s : ℝ} (hs : 1 ≤ s) : bumpProfile s = 0 := by
  rw [bumpProfile_def]; simp [show ¬s ≤ 0 by linarith, hs]

theorem bumpProfile_of_mem_Icc {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    bumpProfile s = 1 - 3 * s ^ 2 + 2 * s ^ 3 := by
  rw [bumpProfile_def]; split_ifs with h0 h1
  exacts [by rw [le_antisymm h0 hs0]; ring, by rw [le_antisymm hs1 h1]; ring, rfl]

@[simp, grind =] theorem bumpProfile_zero : bumpProfile 0 = 1 := bumpProfile_of_nonpos le_rfl

@[simp, grind =] theorem bumpProfile_one : bumpProfile 1 = 0 := bumpProfile_of_one_le le_rfl

/-- Antisymmetry about $s = 1 / 2$: `bumpProfile (1 - s) = 1 - bumpProfile s`. -/
theorem bumpProfile_one_sub (s : ℝ) : bumpProfile (1 - s) = 1 - bumpProfile s := by
  rcases le_or_gt s 0 with h0 | h0
  · rw [bumpProfile_of_nonpos h0, bumpProfile_of_one_le (by linarith)]; ring
  · rcases le_or_gt 1 s with h1 | h1
    · rw [bumpProfile_of_one_le h1, bumpProfile_of_nonpos (by linarith)]; ring
    · rw [bumpProfile_of_mem_Icc (by linarith) (by linarith), bumpProfile_of_mem_Icc h0.le h1.le]
      ring

private lemma bumpProfileDeriv_one_sub (s : ℝ) :
    bumpProfileDeriv (1 - s) = bumpProfileDeriv s := by
  rw [bumpProfileDeriv_def, bumpProfileDeriv_def]; split_ifs <;> nlinarith

theorem abs_bumpProfileDeriv_le (s : ℝ) : |bumpProfileDeriv s| ≤ 3 / 2 := by
  rw [bumpProfileDeriv_def]; split_ifs
  exacts [by norm_num, by norm_num, abs_le.mpr ⟨by nlinarith [sq_nonneg (s - 1 / 2)],
    by nlinarith [sq_nonneg (s - 1 / 2)]⟩]

theorem bumpProfile_nonneg (s : ℝ) : 0 ≤ bumpProfile s := by
  rw [bumpProfile_def]; split_ifs; exacts [zero_le_one, le_rfl, by nlinarith [sq_nonneg (1 - s)]]

theorem bumpProfile_le_one (s : ℝ) : bumpProfile s ≤ 1 := by
  linarith [bumpProfile_nonneg (1 - s), bumpProfile_one_sub s]

/-- `bumpProfile` is strictly decreasing on $[0, 1]$. -/
theorem strictAntiOn_bumpProfile : StrictAntiOn bumpProfile (Icc (0 : ℝ) 1) :=
  fun s hs t ht hst ↦ by
    rw [bumpProfile_of_mem_Icc hs.1 hs.2, bumpProfile_of_mem_Icc ht.1 ht.2]
    have hpos : 0 < t * (3 - 2 * t - s) + s * (3 - 2 * s - t) := by
      nlinarith [hs.1, hs.2, ht.2, lt_of_le_of_lt hs.1 hst]
    nlinarith [mul_pos (sub_pos.mpr hst) hpos]

/-- `bumpProfile` is antitone on $\mathbb{R}$. -/
theorem antitone_bumpProfile : Antitone bumpProfile := fun s t hst ↦ by
  rcases le_or_gt s 0 with hs0 | hs0
  · rw [bumpProfile_of_nonpos hs0]; exact bumpProfile_le_one t
  · rcases le_or_gt 1 t with ht1 | ht1
    · rw [bumpProfile_of_one_le ht1]; exact bumpProfile_nonneg s
    · exact (eq_or_lt_of_le hst).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
        (strictAntiOn_bumpProfile ⟨hs0.le, (hlt.trans_le ht1.le).le⟩
          ⟨(hs0.trans hlt).le, ht1.le⟩ hlt).le

@[simp, grind =] theorem bumpProfile_pos_iff {s : ℝ} : 0 < bumpProfile s ↔ s < 1 := by
  refine ⟨fun hp ↦ by by_contra h; rw [bumpProfile_of_one_le (not_lt.mp h)] at hp; exact hp.false,
    fun hs ↦ ?_⟩
  rcases le_or_gt s 0 with h0 | h0
  · rw [bumpProfile_of_nonpos h0]; exact zero_lt_one
  · rw [bumpProfile_of_mem_Icc h0.le hs.le,
      show 1 - 3 * s ^ 2 + 2 * s ^ 3 = (1 - s) ^ 2 * (1 + 2 * s) by ring]
    exact mul_pos (sq_pos_of_pos (sub_pos.mpr hs)) (by linarith)

@[simp, grind =] theorem bumpProfile_eq_zero_iff {s : ℝ} : bumpProfile s = 0 ↔ 1 ≤ s :=
  ⟨fun h ↦ by by_contra hlt; exact (bumpProfile_pos_iff.mpr (not_le.mp hlt)).ne' h,
    bumpProfile_of_one_le⟩

@[simp, grind =] theorem bumpProfile_lt_one_iff {s : ℝ} : bumpProfile s < 1 ↔ 0 < s := by
  have h := bumpProfile_pos_iff (s := 1 - s); rw [bumpProfile_one_sub] at h
  exact ⟨fun _ ↦ by linarith [h.mp (by linarith)], fun _ ↦ by linarith [h.mpr (by linarith)]⟩

@[simp, grind =] theorem bumpProfile_eq_one_iff {s : ℝ} : bumpProfile s = 1 ↔ s ≤ 0 := by
  have h := bumpProfile_eq_zero_iff (s := 1 - s); rw [bumpProfile_one_sub] at h
  exact ⟨fun _ ↦ by linarith [h.mp (by linarith)], fun _ ↦ by linarith [h.mpr (by linarith)]⟩

theorem half_le_bumpProfile {s : ℝ} (hs : s ≤ 1 / 2) : (1 / 2 : ℝ) ≤ bumpProfile s :=
  (by rw [bumpProfile_of_mem_Icc (by norm_num) (by norm_num)]; norm_num :
    (1 / 2 : ℝ) = bumpProfile (1 / 2)).trans_le (antitone_bumpProfile hs)

/-- Explicit lower bound `1 / 1000 ≤ bumpProfile s` for $s \le 1 / 2$. -/
theorem one_div_thousand_le_bumpProfile {s : ℝ} (hs : s ≤ 1 / 2) : (1 / 1000 : ℝ) ≤ bumpProfile s :=
  (by norm_num : (1 / 1000 : ℝ) ≤ 1 / 2).trans (half_le_bumpProfile hs)

private lemma bumpProfile_quad_symm {s t : ℝ} (h : |bumpProfile (1 - t) - bumpProfile (1 - s) -
    bumpProfileDeriv (1 - s) * ((1 - t) - (1 - s))| ≤ 3 * ((1 - t) - (1 - s)) ^ 2) :
    |bumpProfile t - bumpProfile s - bumpProfileDeriv s * (t - s)| ≤ 3 * (t - s) ^ 2 := by
  rw [bumpProfile_one_sub, bumpProfile_one_sub, bumpProfileDeriv_one_sub] at h
  rwa [show (1 - bumpProfile t) - (1 - bumpProfile s) - bumpProfileDeriv s * ((1 - t) - (1 - s))
      = -(bumpProfile t - bumpProfile s - bumpProfileDeriv s * (t - s)) by ring,
    abs_neg, show ((1 - t) - (1 - s)) ^ 2 = (t - s) ^ 2 by ring] at h

private lemma bumpProfile_quad_nonpos {s t : ℝ} (hs : s ≤ 0) :
    |bumpProfile t - bumpProfile s - bumpProfileDeriv s * (t - s)| ≤ 3 * (t - s) ^ 2 := by
  rw [bumpProfile_of_nonpos hs, show bumpProfileDeriv s = 0 by rw [bumpProfileDeriv_def]; simp [hs],
    zero_mul, sub_zero]
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [bumpProfile_of_nonpos ht0, sub_self, abs_zero]; positivity
  · rcases le_or_gt 1 t with ht1 | ht1
    · rw [bumpProfile_of_one_le ht1, zero_sub, abs_neg, abs_one]; nlinarith
    · rw [bumpProfile_of_mem_Icc ht0.le ht1.le,
        show 1 - 3 * t ^ 2 + 2 * t ^ 3 - 1 = -(t ^ 2 * (3 - 2 * t)) by ring,
        abs_neg, abs_of_nonneg (by nlinarith)]; nlinarith

private lemma bumpProfile_quad_Ioo_nonpos {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht0 : t ≤ 0) :
    |bumpProfile t - bumpProfile s - bumpProfileDeriv s * (t - s)| ≤ 3 * (t - s) ^ 2 := by
  rw [bumpProfile_of_nonpos ht0, bumpProfile_of_mem_Icc hs0.le hs1.le, show bumpProfileDeriv s =
    -6 * s * (1 - s) by rw [bumpProfileDeriv_def]; simp [not_le.mpr hs0, not_le.mpr hs1], abs_le]
  constructor <;> nlinarith [sq_nonneg t, sq_nonneg s]

/-- **Global quadratic Taylor bound** for `Convex.bumpProfile`: for all $s, t \in \mathbb{R}$,
`|(bumpProfile t - bumpProfile s) - bumpProfileDeriv s * (t - s)| ≤ 3 * (t - s) ^ 2`. -/
theorem bumpProfile_sub_le_quad (s t : ℝ) :
    |bumpProfile t - bumpProfile s - bumpProfileDeriv s * (t - s)| ≤ 3 * (t - s) ^ 2 := by
  rcases le_or_gt s 0 with hs0 | hs0
  · exact bumpProfile_quad_nonpos hs0
  · rcases le_or_gt 1 s with hs1 | hs1
    · exact bumpProfile_quad_symm (bumpProfile_quad_nonpos (by linarith))
    · rcases le_or_gt t 0 with ht0 | ht0
      · exact bumpProfile_quad_Ioo_nonpos hs0 hs1 ht0
      · rcases le_or_gt 1 t with ht1 | ht1
        · exact bumpProfile_quad_symm
            (bumpProfile_quad_Ioo_nonpos (by linarith) (by linarith) (by linarith))
        · rw [bumpProfile_of_mem_Icc hs0.le hs1.le, bumpProfile_of_mem_Icc ht0.le ht1.le,
            show bumpProfileDeriv s = -6 * s * (1 - s) by
              rw [bumpProfileDeriv_def]; simp [not_le.mpr hs0, not_le.mpr hs1],
            show (1 - 3 * t ^ 2 + 2 * t ^ 3) - (1 - 3 * s ^ 2 + 2 * s ^ 3) -
              -6 * s * (1 - s) * (t - s) = (t - s) ^ 2 * (2 * t + 4 * s - 3) by ring,
            abs_mul, abs_of_nonneg (sq_nonneg (t - s))]
          have : |2 * t + 4 * s - 3| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
          nlinarith [sq_nonneg (t - s)]

/-- `bumpProfile` is everywhere differentiable with derivative `bumpProfileDeriv`. -/
theorem hasDerivAt_bumpProfile (s : ℝ) : HasDerivAt bumpProfile (bumpProfileDeriv s) s := by
  rw [hasDerivAt_iff_isLittleO]
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ Metric.eventually_nhds_iff.mpr
    ⟨c / 3, div_pos hc (by norm_num), fun t ht ↦ ?_⟩
  rw [Real.dist_eq] at ht
  simp only [Real.norm_eq_abs, smul_eq_mul, mul_comm (t - s) (bumpProfileDeriv s)]
  exact (bumpProfile_sub_le_quad s t).trans <| by
    rw [show 3 * (t - s) ^ 2 = 3 * |t - s| * |t - s| by rw [← sq_abs (t - s)]; ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

/-- `bumpProfile` is continuous on $\mathbb{R}$. -/
theorem continuous_bumpProfile : Continuous bumpProfile :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_bumpProfile s).continuousAt

end BumpProfile

section SphericalBumps
variable {n : ℕ}

/-- Smooth ($C^{1,1}$) rotationally invariant spherical cap bump $\varphi_{\xi, \delta}$:
$0$ when $\delta \le 0$, $1$ when $\delta > \pi$, and
`bumpProfile ((1 - ⟪u, ξ⟫) / (1 - Real.cos δ))` for $0 < \delta \le \pi$. -/
noncomputable def sphericalBump (ξ : EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if δ ≤ 0 then 0 else if Real.pi < δ then 1 else bumpProfile ((1 - ⟪u, ξ⟫) / (1 - Real.cos δ))

section SphericalBumpAPI
variable (ξ : EuclideanSpace ℝ (Fin n)) (δ : ℝ) (u : EuclideanSpace ℝ (Fin n))
theorem sphericalBump_def : sphericalBump ξ δ u = if δ ≤ 0 then 0 else if Real.pi < δ then 1
    else bumpProfile ((1 - ⟪u, ξ⟫) / (1 - Real.cos δ)) := (rfl)

theorem sphericalBump_nonneg : 0 ≤ sphericalBump ξ δ u := by
  rw [sphericalBump_def]; split_ifs; exacts [le_rfl, zero_le_one, bumpProfile_nonneg _]

theorem sphericalBump_le_one : sphericalBump ξ δ u ≤ 1 := by
  rw [sphericalBump_def]; split_ifs; exacts [zero_le_one, le_rfl, bumpProfile_le_one _]

/-- Continuity of `sphericalBump ξ δ`. -/
theorem continuous_sphericalBump : Continuous (sphericalBump ξ δ) := by
  change Continuous fun v ↦ if δ ≤ 0 then (0 : ℝ) else if Real.pi < δ then 1
    else bumpProfile ((1 - ⟪v, ξ⟫) / (1 - Real.cos δ))
  split_ifs
  exacts [continuous_const, continuous_const, continuous_bumpProfile.comp
    ((continuous_const.sub (continuous_id.inner continuous_const)).div_const _)]
end SphericalBumpAPI

@[simp, grind =] theorem sphericalBump_linearIsometryEquiv
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin n)) (δ : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    sphericalBump (U ξ) δ (U u) = sphericalBump ξ δ u := by
  rw [sphericalBump_def, sphericalBump_def, U.inner_map_map]

section SphericalBumpUnit
variable {ξ u : EuclideanSpace ℝ (Fin n)}
theorem sphericalBump_self (hξ : ‖ξ‖ = 1) {δ : ℝ} (hδ : 0 < δ) : sphericalBump ξ δ ξ = 1 := by
  rw [sphericalBump_def]; split_ifs
  exacts [by linarith, rfl, by
    rw [real_inner_self_eq_norm_sq, hξ, one_pow, sub_self, zero_div, bumpProfile_zero]]

/-- For unit vectors $\xi, u$ and any $\delta \in \mathbb{R}$,
`0 < sphericalBump ξ δ u ↔ sphericalDist u ξ < δ`. -/
theorem sphericalBump_pos_iff (hξ : ‖ξ‖ = 1) (hu : ‖u‖ = 1) (δ : ℝ) :
    0 < sphericalBump ξ δ u ↔ sphericalDist u ξ < δ := by
  rw [sphericalBump_def]; split_ifs with h0 hpi
  · exact ⟨fun h ↦ h.false.elim, fun h ↦ by linarith [sphericalDist_nonneg u ξ]⟩
  · exact ⟨fun _ ↦ (sphericalDist_le_pi u ξ).trans_lt hpi, fun _ ↦ zero_lt_one⟩
  · push Not at h0 hpi; rw [bumpProfile_pos_iff, div_lt_one (one_sub_cos_pos_of_mem_Ioc h0 hpi),
      sub_lt_sub_iff_left, ← sphericalDist_lt_iff_cos_lt_inner hu hξ h0.le hpi]

/-- For unit vectors $\xi, u$, `sphericalBump ξ δ u` vanishes outside `sphericalCapDisk ξ δ`. -/
theorem sphericalBump_eq_zero_of_not_mem_sphericalCapDisk (hξ : ‖ξ‖ = 1) (hu : ‖u‖ = 1) {δ : ℝ}
    (hnot : u ∉ sphericalCapDisk ξ δ) : sphericalBump ξ δ u = 0 := by
  by_contra hne; exact hnot ⟨hu, ((sphericalBump_pos_iff hξ hu δ).mp
    (lt_of_le_of_ne (sphericalBump_nonneg ξ δ u) (Ne.symm hne))).le⟩

/-- On the half-radius cap `sphericalDist u ξ ≤ δ / 2` ($\delta > 0$), `1 / 2 ≤ sphericalBump`. -/
theorem half_le_sphericalBump_of_dist_le_half (hξ : ‖ξ‖ = 1) (hu : ‖u‖ = 1) {δ : ℝ} (hδ : 0 < δ)
    (hdist : sphericalDist u ξ ≤ δ / 2) : (1 / 2 : ℝ) ≤ sphericalBump ξ δ u := by
  rw [sphericalBump_def]; split_ifs with h0 hpi
  exacts [by linarith, by norm_num, by
    push Not at h0 hpi
    have := (sphericalDist_le_iff_cos_le_inner hu hξ (by linarith) (by linarith)).mp hdist
    exact half_le_bumpProfile (by
      rw [div_le_div_iff₀ (one_sub_cos_pos_of_mem_Ioc hδ hpi) (by norm_num : (0 : ℝ) < 2)]
      linarith [two_mul_one_sub_cos_half_le hδ.le hpi])]
end SphericalBumpUnit

/-- Cap-inclusion domination: whenever $c \le 1 / 2$, $\delta_2 > 0$, and
$u \in D_{\xi_1}(\delta_1)$ implies $\mathrm{sphericalDist}(u, \xi_2) \le \delta_2 / 2$, we have
$c \, \varphi_{\xi_1, \delta_1}(u) \le \varphi_{\xi_2, \delta_2}(u)$. -/
theorem mul_sphericalBump_le_of_cap_inclusion {ξ₁ ξ₂ u : EuclideanSpace ℝ (Fin n)}
    {c δ₁ δ₂ : ℝ} (hc : c ≤ 1 / 2) (hξ₁ : ‖ξ₁‖ = 1) (hξ₂ : ‖ξ₂‖ = 1) (hu : ‖u‖ = 1)
    (hδ₂ : 0 < δ₂) (hinc : u ∈ sphericalCapDisk ξ₁ δ₁ → sphericalDist u ξ₂ ≤ δ₂ / 2) :
    c * sphericalBump ξ₁ δ₁ u ≤ sphericalBump ξ₂ δ₂ u := by
  by_cases hc0 : c ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hc0 (sphericalBump_nonneg _ _ _)).trans
      (sphericalBump_nonneg _ _ _)
  · by_cases hmem : u ∈ sphericalCapDisk ξ₁ δ₁
    · exact ((mul_le_mul_of_nonneg_left (sphericalBump_le_one _ _ _) (not_le.mp hc0).le).trans
        (by linarith)).trans (half_le_sphericalBump_of_dist_le_half hξ₂ hu hδ₂ (hinc hmem))
    · rw [sphericalBump_eq_zero_of_not_mem_sphericalCapDisk hξ₁ hu hmem, mul_zero]
      exact sphericalBump_nonneg _ _ _

/-- Smooth ($C^{1,1}$) equatorial belt bump $\psi_{\xi, \delta}$ around $S^{n-2}(\xi)$,
supported on `sphericalLayer ξ (-δ) δ`: $0$ for $\delta \le 0$ and
`bumpProfile (⟪u, ξ⟫ ^ 2 / δ ^ 2)` for $\delta > 0$. -/
noncomputable def equatorialBeltBump (ξ : EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if δ ≤ 0 then 0 else bumpProfile (⟪u, ξ⟫ ^ 2 / δ ^ 2)

section EquatorialBeltAPI
variable (ξ : EuclideanSpace ℝ (Fin n)) (δ : ℝ) (u : EuclideanSpace ℝ (Fin n))
theorem equatorialBeltBump_def : equatorialBeltBump ξ δ u =
    if δ ≤ 0 then 0 else bumpProfile (⟪u, ξ⟫ ^ 2 / δ ^ 2) := (rfl)

theorem equatorialBeltBump_nonneg : 0 ≤ equatorialBeltBump ξ δ u := by
  rw [equatorialBeltBump_def]; split_ifs; exacts [le_rfl, bumpProfile_nonneg _]

theorem equatorialBeltBump_le_one : equatorialBeltBump ξ δ u ≤ 1 := by
  rw [equatorialBeltBump_def]; split_ifs; exacts [zero_le_one, bumpProfile_le_one _]

/-- Continuity of `equatorialBeltBump ξ δ`. -/
theorem continuous_equatorialBeltBump : Continuous (equatorialBeltBump ξ δ) := by
  change Continuous fun v ↦ if δ ≤ 0 then (0 : ℝ) else bumpProfile (⟪v, ξ⟫ ^ 2 / δ ^ 2)
  split_ifs; exacts [continuous_const,
    continuous_bumpProfile.comp (((continuous_id.inner continuous_const).pow 2).div_const _)]

theorem equatorialBeltBump_pos_iff : 0 < equatorialBeltBump ξ δ u ↔ |⟪u, ξ⟫| < δ := by
  rw [equatorialBeltBump_def]; split_ifs with h0
  · exact ⟨fun h ↦ h.false.elim, fun h ↦ by linarith [abs_nonneg ⟪u, ξ⟫]⟩
  · push Not at h0; rw [bumpProfile_pos_iff, div_lt_one (sq_pos_of_pos h0), ← sq_abs ⟪u, ξ⟫,
      sq_lt_sq₀ (abs_nonneg _) h0.le]

theorem equatorialBeltBump_eq_zero_iff : equatorialBeltBump ξ δ u = 0 ↔ δ ≤ |⟪u, ξ⟫| :=
  ⟨fun h ↦ by by_contra hlt; exact ((equatorialBeltBump_pos_iff ξ δ u).mpr (not_le.mp hlt)).ne' h,
   fun h ↦ by by_contra hne; exact h.not_gt ((equatorialBeltBump_pos_iff ξ δ u).mp
     (lt_of_le_of_ne (equatorialBeltBump_nonneg ξ δ u) (Ne.symm hne)))⟩
end EquatorialBeltAPI

@[simp, grind =] theorem equatorialBeltBump_linearIsometryEquiv
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin n)) (δ : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    equatorialBeltBump (U ξ) δ (U u) = equatorialBeltBump ξ δ u := by
  rw [equatorialBeltBump_def, equatorialBeltBump_def, U.inner_map_map]

/-- On the great subsphere $S^{n-2}(\xi)$, `equatorialBeltBump ξ δ u = 1` for $\delta > 0$. -/
theorem equatorialBeltBump_eq_one_of_mem_greatSubsphere {ξ u : EuclideanSpace ℝ (Fin n)}
    {δ : ℝ} (hδ : 0 < δ) (hu : u ∈ greatSubsphere ξ) : equatorialBeltBump ξ δ u = 1 := by
  rw [equatorialBeltBump_def]; split_ifs
  exacts [by linarith, by rw [hu.2, zero_pow two_ne_zero, zero_div, bumpProfile_zero]]

/-- On the belt $|⟪u, ξ⟫| \le \delta / 2$ ($\delta > 0$), `1 / 1000 ≤ equatorialBeltBump ξ δ u`. -/
theorem one_div_thousand_le_equatorialBeltBump {ξ u : EuclideanSpace ℝ (Fin n)} {δ : ℝ}
    (hδ : 0 < δ) (h : |⟪u, ξ⟫| ≤ δ / 2) : (1 / 1000 : ℝ) ≤ equatorialBeltBump ξ δ u := by
  rw [equatorialBeltBump_def]; split_ifs
  exacts [by linarith, one_div_thousand_le_bumpProfile (by
    rw [div_le_div_iff₀ (sq_pos_of_pos hδ) (by norm_num : (0 : ℝ) < 2)]
    have : ⟪u, ξ⟫ ^ 2 ≤ (δ / 2) ^ 2 := by
      rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) (by linarith)).mpr h
    nlinarith)]
end SphericalBumps

/-! ### Radial perturbations, Wulff shapes, and unconditional convexity -/

section RadialPerturbation
variable {n : ℕ}

section RadialSet
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
/-- Radial perturbation of the closed unit ball with radial function $1 + f(u)$ on $S^{n-1}$,
bridged directly to `Convex.starSetOfSphereFun`. -/
noncomputable def radialPerturbationSet (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  starSetOfSphereFun (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ 1 + f u.1)

theorem radialPerturbationSet_def (f : EuclideanSpace ℝ (Fin n) → ℝ) : radialPerturbationSet f =
    starSetOfSphereFun (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ 1 + f u.1) := (rfl)

@[simp, grind =] theorem mem_radialPerturbationSet {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ radialPerturbationSet f ↔
      ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, x = ‖x‖ • u.1 → ‖x‖ ≤ 1 + f u.1 := Iff.rfl

/-- Radial function of `radialPerturbationSet f` on unit vectors is $1 + f(u)$ when $-1 \le f$. -/
theorem radialFun_radialPerturbationSet (hf : ∀ u, ‖u‖ = 1 → -1 ≤ f u)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    radialFun (radialPerturbationSet f) u = 1 + f u :=
  radialFun_starSetOfSphereFun (fun v ↦ by linarith [hf v.1 (mem_sphere_zero_iff_norm.mp v.2)])
    ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩

@[simp, grind =] theorem radialPerturbationSet_zero :
    radialPerturbationSet (0 : EuclideanSpace ℝ (Fin n) → ℝ) = closedBall 0 1 := by
  ext x; rw [mem_radialPerturbationSet, mem_closedBall_zero_iff]
  refine ⟨fun hx ↦ ?_, fun hx _ _ ↦ by simpa using hx⟩
  by_cases hx0 : x = 0
  · simp [hx0]
  · simpa using hx ⟨_, mem_sphere_zero_iff_norm.mpr (unit_smul_norm hx0)⟩ (norm_smul_unit hx0).symm

/-- If $f$ is continuous on the unit sphere and $-1 < f(u)$ on $S^{n-1}$, then
`radialPerturbationSet f` is a star body (`Convex.IsStarBody`). -/
theorem isStarBody_radialPerturbationSet (hcont : ContinuousOn f (sphere 0 1))
    (hpos : ∀ u, ‖u‖ = 1 → -1 < f u) : IsStarBody (radialPerturbationSet f) :=
  isStarBody_starSetOfSphereFun
    (continuous_const.add (continuousOn_iff_continuous_domRestrict.mp hcont))
    fun u ↦ by linarith [hpos u.1 (mem_sphere_zero_iff_norm.mp u.2)]
end RadialSet

section WulffShape
variable {h : EuclideanSpace ℝ (Fin n) → ℝ}
/-- Spherical Wulff shape (Aleksandrov body) associated to a sphere function $h$:
$W(h) = \{ x \in \mathbb{R}^n \mid \forall u \in S^{n-1},\; \langle x, u \rangle \le h(u) \}$. -/
def wulffShapeSphere (h : EuclideanSpace ℝ (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ u, ‖u‖ = 1 → ⟪x, u⟫ ≤ h u}

theorem wulffShapeSphere_def (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    wulffShapeSphere h = {x | ∀ u, ‖u‖ = 1 → ⟪x, u⟫ ≤ h u} := (rfl)

@[simp, grind =] theorem mem_wulffShapeSphere {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ wulffShapeSphere h ↔ ∀ u, ‖u‖ = 1 → ⟪x, u⟫ ≤ h u := Iff.rfl

/-- Every spherical Wulff shape is convex. -/
theorem convex_wulffShapeSphere (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    Convex ℝ (wulffShapeSphere h) := fun x hx y hy a b ha hb hab u hu ↦ by
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hx u hu) ha)
    (mul_le_mul_of_nonneg_left (hy u hu) hb)).trans_eq (by rw [← add_mul, hab, one_mul])

/-- Every spherical Wulff shape is closed. -/
theorem isClosed_wulffShapeSphere (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsClosed (wulffShapeSphere h) := by
  rw [show wulffShapeSphere h = ⋂ u ∈ sphere 0 1, {x | ⟪x, u⟫ ≤ h u} by ext; simp]
  exact isClosed_biInter fun _ _ ↦
    isClosed_le (continuous_id.inner continuous_const) continuous_const

/-- If $h$ is continuous on the unit sphere, `wulffShapeSphere h` is compact. -/
theorem isCompact_wulffShapeSphere (hcont : ContinuousOn h (sphere 0 1)) :
    IsCompact (wulffShapeSphere h) := by
  have hsub : ∀ {M : ℝ}, 0 ≤ M → (∀ u, ‖u‖ = 1 → h u ≤ M) →
      wulffShapeSphere h ⊆ closedBall 0 M := fun hM hh x hx ↦ by
    rw [mem_closedBall_zero_iff]; by_cases hx0 : x = 0
    · simpa [hx0] using hM
    · have hxu : ⟪x, ‖x‖⁻¹ • x⟫ = ‖x‖ := by
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [(norm_pos_iff.mpr hx0).ne']
      exact (hxu ▸ hx _ (unit_smul_norm hx0)).trans (hh _ (unit_smul_norm hx0))
  by_cases hne : (sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty
  · obtain ⟨u₀, -, hu₀⟩ := (isCompact_sphere 0 1).exists_isMaxOn hne hcont
    exact (isCompact_closedBall 0 (max 0 (h u₀))).of_isClosed_subset (isClosed_wulffShapeSphere h)
      (hsub (le_max_left _ _) fun u hu ↦
        (hu₀ (mem_sphere_zero_iff_norm.mpr hu)).trans (le_max_right _ _))
  · exact (isCompact_closedBall 0 0).of_isClosed_subset (isClosed_wulffShapeSphere h)
      (hsub le_rfl fun u hu ↦ (hne ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩).elim)

/-- If $h$ is continuous and strictly positive on the unit sphere, then $0$ lies in the interior
of `wulffShapeSphere h`. -/
theorem zero_mem_interior_wulffShapeSphere (hcont : ContinuousOn h (sphere 0 1))
    (hpos : ∀ u, ‖u‖ = 1 → 0 < h u) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (wulffShapeSphere h) := by
  by_cases hne : (sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty
  · obtain ⟨u₀, hu₀_mem, hu₀⟩ := (isCompact_sphere 0 1).exists_isMinOn hne hcont
    have hsub : closedBall 0 (h u₀) ⊆ wulffShapeSphere h := fun x hx u hu ↦
      (real_inner_le_norm x u).trans (by
        rw [hu, mul_one]
        exact (mem_closedBall_zero_iff.mp hx).trans (hu₀ (mem_sphere_zero_iff_norm.mpr hu)))
    exact interior_mono hsub (mem_interior_iff_mem_nhds.mpr
      (closedBall_mem_nhds 0 (hpos u₀ (mem_sphere_zero_iff_norm.mp hu₀_mem))))
  · rw [show wulffShapeSphere h = univ by
      ext; simp only [mem_wulffShapeSphere, mem_univ, iff_true]
      exact fun u hu ↦ (hne ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩).elim, interior_univ]; trivial

/-- Spherical Wulff shape bundled as a `ConvexBody (EuclideanSpace ℝ (Fin n))`. -/
def wulffShapeSphereBody (hcont : ContinuousOn h (sphere 0 1)) (hpos : ∀ u, ‖u‖ = 1 → 0 < h u) :
    ConvexBody (EuclideanSpace ℝ (Fin n)) where
  carrier := wulffShapeSphere h
  convex' := convex_wulffShapeSphere h
  isCompact' := isCompact_wulffShapeSphere hcont
  nonempty' := ⟨0, fun u hu ↦ by simpa using (hpos u hu).le⟩

@[simp, grind =] theorem coe_wulffShapeSphereBody (hcont : ContinuousOn h (sphere 0 1))
    (hpos : ∀ u, ‖u‖ = 1 → 0 < h u) :
    (wulffShapeSphereBody hcont hpos : Set (EuclideanSpace ℝ (Fin n))) = wulffShapeSphere h := (rfl)
end WulffShape

/-- Polarity identity: for any positive sphere function $r$, the one-sided polar of
`starSetOfSphereFun r` equals `wulffShapeSphere r⁻¹`. -/
theorem oneSidedPolar_starSetOfSphereFun {r : EuclideanSpace ℝ (Fin n) → ℝ}
    (hr : ∀ u, ‖u‖ = 1 → 0 < r u) :
    InnerProductSpace.oneSidedPolar
        (starSetOfSphereFun (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ r u.1)) =
      wulffShapeSphere (fun u ↦ (r u)⁻¹) := by
  ext y; rw [InnerProductSpace.mem_oneSidedPolar, mem_wulffShapeSphere]
  refine ⟨fun hy u hu ↦ ?_, fun hy x hx ↦ ?_⟩
  · have hru := hr u hu
    have hle := hy (r u • u) fun v hv ↦ by
      have hnorm : ‖r u • u‖ = r u := by rw [norm_smul, Real.norm_of_nonneg hru.le, hu, mul_one]
      rw [hnorm] at hv ⊢; exact (smul_right_injective _ hru.ne' hv ▸ le_rfl)
    rw [real_inner_smul_left, real_inner_comm] at hle
    rwa [inv_eq_one_div, le_div_iff₀ hru, mul_comm]
  · by_cases hx0 : x = 0
    · simp [hx0]
    · have hu := unit_smul_norm hx0; have hxu := (norm_smul_unit hx0).symm
      have hxle := (mem_starSetOfSphereFun.mp hx) ⟨_, mem_sphere_zero_iff_norm.mpr hu⟩ hxu
      rw [hxu, real_inner_smul_left, real_inner_comm]
      by_cases hneg : ⟪y, ‖x‖⁻¹ • x⟫ ≤ 0
      · exact (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg x) hneg).trans zero_le_one
      · exact (mul_le_mul hxle (hy _ hu) (not_le.mp hneg).le (hr _ hu).le).trans_eq
          (mul_inv_cancel₀ (hr _ hu).ne')

/-- A function $f \colon \mathbb{R}^n \to \mathbb{R}$ is *spherically quadratically bounded*
($C^{1,1}$ on $S^{n-1}$) if there exists $C \ge 0$ such that at every $u \in S^{n-1}$ there is a
vector $g \in \mathbb{R}^n$ with $\|g\| \le C$ and
$|f(v) - f(u) - \langle g, v - u \rangle| \le C \|v - u\|^2$ for all $v \in S^{n-1}$. -/
def IsSphericalQuadBounded (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ u, ‖u‖ = 1 →
    ∃ g, ‖g‖ ≤ C ∧ ∀ v, ‖v‖ = 1 → |f v - f u - ⟪g, v - u⟫| ≤ C * ‖v - u‖ ^ 2

theorem isSphericalQuadBounded_def (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsSphericalQuadBounded f = (∃ C : ℝ, 0 ≤ C ∧ ∀ u, ‖u‖ = 1 →
      ∃ g, ‖g‖ ≤ C ∧ ∀ v, ‖v‖ = 1 → |f v - f u - ⟪g, v - u⟫| ≤ C * ‖v - u‖ ^ 2) := (rfl)

@[simp, grind =] theorem isSphericalQuadBounded_iff {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsSphericalQuadBounded f ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ u, ‖u‖ = 1 →
      ∃ g, ‖g‖ ≤ C ∧ ∀ v, ‖v‖ = 1 → |f v - f u - ⟪g, v - u⟫| ≤ C * ‖v - u‖ ^ 2 := Iff.rfl

private lemma abs_sub_le_of_quad_bound {C : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {u v g : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hg : ‖g‖ ≤ C) (hquad : |f v - f u - ⟪g, v - u⟫| ≤ C * ‖v - u‖ ^ 2) :
    |f v - f u| ≤ 3 * C * ‖v - u‖ := by
  have hnorm2 : ‖v - u‖ ≤ 2 := (norm_sub_le v u).trans (by rw [hv, hu]; norm_num)
  have htri : |f v - f u| ≤ |f v - f u - ⟪g, v - u⟫| + |⟪g, v - u⟫| := by
    simpa only [sub_add_cancel] using abs_add_le (f v - f u - ⟪g, v - u⟫) ⟪g, v - u⟫
  have hlin := (abs_real_inner_le_norm g (v - u)).trans
    (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
  nlinarith [mul_le_mul_of_nonneg_left hnorm2
    (mul_nonneg ((norm_nonneg g).trans hg) (norm_nonneg (v - u)))]

section QuadBoundedAPI
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
/-- Every spherically quadratically bounded function is bounded on the unit sphere. -/
theorem IsSphericalQuadBounded.exists_bound (hf : IsSphericalQuadBounded f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u, ‖u‖ = 1 → |f u| ≤ M := by
  obtain ⟨C, hC, h⟩ := hf
  by_cases hne : (sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty
  · obtain ⟨u₀, hu₀⟩ := hne; have hu₀1 := mem_sphere_zero_iff_norm.mp hu₀
    obtain ⟨g₀, hg₀, hq₀⟩ := h u₀ hu₀1
    refine ⟨|f u₀| + 6 * C, by positivity, fun v hv ↦ ?_⟩
    have htri : |f v| ≤ |f v - f u₀| + |f u₀| := by
      simpa only [sub_add_cancel] using abs_add_le (f v - f u₀) (f u₀)
    have hnorm2 : ‖v - u₀‖ ≤ 2 := (norm_sub_le v u₀).trans (by rw [hv, hu₀1]; norm_num)
    nlinarith [abs_sub_le_of_quad_bound hu₀1 hv hg₀ (hq₀ v hv)]
  · exact ⟨0, le_rfl, fun u hu ↦ (hne ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩).elim⟩

/-- Every spherically quadratically bounded function is continuous on the unit sphere. -/
theorem IsSphericalQuadBounded.continuousOn_sphere (hf : IsSphericalQuadBounded f) :
    ContinuousOn f (sphere 0 1) := by
  obtain ⟨C, hC, h⟩ := hf; rw [Metric.continuousOn_iff]; intro u hu ε hε
  have hu1 := mem_sphere_zero_iff_norm.mp hu; obtain ⟨g, hg, hq⟩ := h u hu1
  refine ⟨ε / (3 * C + 1), div_pos hε (by linarith), fun v hv hdist ↦ ?_⟩
  have hv1 := mem_sphere_zero_iff_norm.mp hv; rw [Real.dist_eq]; rw [dist_eq_norm] at hdist
  have hlt := mul_lt_mul_of_pos_left hdist (by linarith : 0 < 3 * C + 1)
  rw [mul_div_cancel₀ _ (by linarith)] at hlt
  exact (abs_sub_le_of_quad_bound hu1 hv1 hg (hq v hv1)).trans_lt
    ((by nlinarith [norm_nonneg (v - u)] : 3 * C * ‖v - u‖ ≤ (3 * C + 1) * ‖v - u‖).trans_lt hlt)

theorem isSphericalQuadBounded_const (c : ℝ) :
    IsSphericalQuadBounded (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) :=
  ⟨0, le_rfl, fun _ _ ↦ ⟨0, by simp, fun _ _ ↦ by simp⟩⟩

theorem isSphericalQuadBounded_zero :
    IsSphericalQuadBounded (0 : EuclideanSpace ℝ (Fin n) → ℝ) := isSphericalQuadBounded_const 0

theorem isSphericalQuadBounded_one :
    IsSphericalQuadBounded (1 : EuclideanSpace ℝ (Fin n) → ℝ) := isSphericalQuadBounded_const 1

/-- Scaling by a constant preserves `IsSphericalQuadBounded`. -/
theorem isSphericalQuadBounded_const_mul (c : ℝ) (hf : IsSphericalQuadBounded f) :
    IsSphericalQuadBounded (fun u ↦ c * f u) := by
  obtain ⟨C, hC, h⟩ := hf; refine ⟨|c| * C, mul_nonneg (abs_nonneg c) hC, fun u hu ↦ ?_⟩
  obtain ⟨g, hg, hq⟩ := h u hu; refine ⟨c • g, ?_, fun v hv ↦ ?_⟩
  · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hg (abs_nonneg _)
  · rw [real_inner_smul_left, show c * f v - c * f u - c * ⟪g, v - u⟫ =
      c * (f v - f u - ⟪g, v - u⟫) by ring, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hq v hv) (abs_nonneg c)

/-- Pointwise addition preserves `IsSphericalQuadBounded`. -/
theorem isSphericalQuadBounded_add {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h₁ : IsSphericalQuadBounded f₁) (h₂ : IsSphericalQuadBounded f₂) :
    IsSphericalQuadBounded (fun u ↦ f₁ u + f₂ u) := by
  obtain ⟨C₁, hC₁, hf₁⟩ := h₁; obtain ⟨C₂, hC₂, hf₂⟩ := h₂
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun u hu ↦ ?_⟩
  obtain ⟨g₁, hg₁, hq₁⟩ := hf₁ u hu; obtain ⟨g₂, hg₂, hq₂⟩ := hf₂ u hu
  refine ⟨g₁ + g₂, (norm_add_le g₁ g₂).trans (add_le_add hg₁ hg₂), fun v hv ↦ ?_⟩
  rw [inner_add_left, show f₁ v + f₂ v - (f₁ u + f₂ u) - (⟪g₁, v - u⟫ + ⟪g₂, v - u⟫) =
    (f₁ v - f₁ u - ⟪g₁, v - u⟫) + (f₂ v - f₂ u - ⟪g₂, v - u⟫) by ring]
  exact (abs_add_le _ _).trans ((add_le_add (hq₁ v hv) (hq₂ v hv)).trans_eq (by ring))

/-- Finite sums preserve `IsSphericalQuadBounded`. -/
theorem isSphericalQuadBounded_finset_sum {ι : Type*} (s : Finset ι)
    (F : ι → EuclideanSpace ℝ (Fin n) → ℝ) (hF : ∀ i ∈ s, IsSphericalQuadBounded (F i)) :
    IsSphericalQuadBounded (fun u ↦ ∑ i ∈ s, F i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSphericalQuadBounded_const (n := n) 0
  | @insert a s ha ih =>
    simpa [Finset.sum_insert ha] using isSphericalQuadBounded_add
      (hF a (Finset.mem_insert_self a s)) (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- Composition with `Convex.bumpProfile` preserves `IsSphericalQuadBounded`. -/
theorem isSphericalQuadBounded_comp_bumpProfile {s : EuclideanSpace ℝ (Fin n) → ℝ}
    (hs : IsSphericalQuadBounded s) : IsSphericalQuadBounded (fun u ↦ bumpProfile (s u)) := by
  obtain ⟨C, hC, h⟩ := hs; refine ⟨27 * C ^ 2 + (3 / 2 : ℝ) * C, by positivity, fun u hu ↦ ?_⟩
  obtain ⟨g, hg, hq⟩ := h u hu; refine ⟨bumpProfileDeriv (s u) • g, ?_, fun v hv ↦ ?_⟩
  · rw [norm_smul, Real.norm_eq_abs]
    nlinarith [mul_le_mul (abs_bumpProfileDeriv_le (s u)) hg (norm_nonneg g) (by norm_num),
      sq_nonneg C]
  · rw [real_inner_smul_left, show bumpProfile (s v) - bumpProfile (s u) -
      bumpProfileDeriv (s u) * ⟪g, v - u⟫ = (bumpProfile (s v) - bumpProfile (s u) -
        bumpProfileDeriv (s u) * (s v - s u)) +
        bumpProfileDeriv (s u) * (s v - s u - ⟪g, v - u⟫) by ring]
    have hsq : (s v - s u) ^ 2 ≤ (3 * C * ‖v - u‖) ^ 2 := by
      rw [← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr
        (abs_sub_le_of_quad_bound hu hv hg (hq v hv))
    have h2 : |bumpProfileDeriv (s u) * (s v - s u - ⟪g, v - u⟫)| ≤
        (3 / 2 : ℝ) * (C * ‖v - u‖ ^ 2) := by
      rw [abs_mul]
      exact mul_le_mul (abs_bumpProfileDeriv_le (s u)) (hq v hv) (abs_nonneg _) (by norm_num)
    nlinarith [abs_add_le
      (bumpProfile (s v) - bumpProfile (s u) - bumpProfileDeriv (s u) * (s v - s u))
      (bumpProfileDeriv (s u) * (s v - s u - ⟪g, v - u⟫)), bumpProfile_sub_le_quad (s u) (s v)]
end QuadBoundedAPI

private lemma isSphericalQuadBounded_inner (ξ : EuclideanSpace ℝ (Fin n)) :
    IsSphericalQuadBounded (fun u ↦ ⟪u, ξ⟫) :=
  ⟨‖ξ‖, norm_nonneg ξ, fun _ _ ↦ ⟨ξ, le_rfl, fun _ _ ↦ by
    rw [real_inner_comm _ ξ, inner_sub_left, sub_self, abs_zero]; positivity⟩⟩

private lemma isSphericalQuadBounded_inner_sq (ξ : EuclideanSpace ℝ (Fin n)) :
    IsSphericalQuadBounded (fun u ↦ ⟪u, ξ⟫ ^ 2) := by
  refine ⟨2 * ‖ξ‖ ^ 2, by positivity, fun u hu ↦ ⟨(2 * ⟪u, ξ⟫) • ξ, ?_, fun v _ ↦ ?_⟩⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hcs : |⟪u, ξ⟫| ≤ ‖ξ‖ := by simpa [hu] using abs_real_inner_le_norm u ξ
    nlinarith [norm_nonneg ξ]
  · rw [show ⟪v, ξ⟫ ^ 2 - ⟪u, ξ⟫ ^ 2 - ⟪(2 * ⟪u, ξ⟫) • ξ, v - u⟫ = ⟪v - u, ξ⟫ ^ 2 by
      rw [real_inner_smul_left, real_inner_comm (v - u) ξ, inner_sub_left]; ring,
      abs_of_nonneg (sq_nonneg _), ← sq_abs]
    nlinarith [(sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (abs_real_inner_le_norm (v - u) ξ),
      sq_nonneg (‖v - u‖ * ‖ξ‖)]

/-- Every spherical cap bump `sphericalBump ξ δ` is spherically quadratically bounded. -/
theorem isSphericalQuadBounded_sphericalBump (ξ : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    IsSphericalQuadBounded (sphericalBump ξ δ) := by
  have heq : sphericalBump ξ δ = if δ ≤ 0 then (fun _ ↦ (0 : ℝ)) else if Real.pi < δ then
      (fun _ ↦ (1 : ℝ)) else
      fun u ↦ bumpProfile ((1 - Real.cos δ)⁻¹ * (1 + (-1 : ℝ) * ⟪u, ξ⟫)) := by
    ext u; rw [sphericalBump_def]; split_ifs; exacts [rfl, rfl, by congr 1; ring]
  rw [heq]; split_ifs
  exacts [isSphericalQuadBounded_const 0, isSphericalQuadBounded_const 1,
    isSphericalQuadBounded_comp_bumpProfile (isSphericalQuadBounded_const_mul _
      (isSphericalQuadBounded_add (isSphericalQuadBounded_const 1)
        (isSphericalQuadBounded_const_mul (-1) (isSphericalQuadBounded_inner ξ))))]

/-- Every equatorial belt bump `equatorialBeltBump ξ δ` is spherically quadratically bounded. -/
theorem isSphericalQuadBounded_equatorialBeltBump (ξ : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    IsSphericalQuadBounded (equatorialBeltBump ξ δ) := by
  have heq : equatorialBeltBump ξ δ = if δ ≤ 0 then (fun _ ↦ (0 : ℝ))
      else fun u ↦ bumpProfile ((δ ^ 2)⁻¹ * ⟪u, ξ⟫ ^ 2) := by
    ext u; rw [equatorialBeltBump_def]; split_ifs; exacts [rfl, by congr 1; ring]
  rw [heq]; split_ifs
  exacts [isSphericalQuadBounded_const 0, isSphericalQuadBounded_comp_bumpProfile
    (isSphericalQuadBounded_const_mul _ (isSphericalQuadBounded_inner_sq ξ))]

/-! ### Dimension-sharp positive and negative witnesses -/

/-- Positive witness: constant functions satisfy `IsSphericalQuadBounded` for all `n`. -/
theorem exists_isSphericalQuadBounded :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ, IsSphericalQuadBounded f := ⟨1, isSphericalQuadBounded_one⟩

/-- Sharpness at $n = 1$: since $S^0 = \{-1, +1\}$ is discrete of size $2$, every function
on `EuclideanSpace ℝ (Fin 1)` is spherically quadratically bounded. -/
theorem isSphericalQuadBounded_of_fin_one (f : EuclideanSpace ℝ (Fin 1) → ℝ) :
    IsSphericalQuadBounded f := by
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) 1
  refine ⟨|f e - f (-e)| + |f (-e) - f e|, by positivity,
    fun u hu ↦ ⟨0, by rw [norm_zero]; positivity, fun v hv ↦ ?_⟩⟩
  have h1 : ∀ w : EuclideanSpace ℝ (Fin 1), ‖w‖ = 1 → w = e ∨ w = -e := fun w hw ↦ by
    have hsq := EuclideanSpace.norm_sq_eq w
    rw [hw, one_pow, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] at hsq
    exact (sq_eq_one_iff.mp hsq.symm).imp
      (fun h0 ↦ by ext i; rw [Subsingleton.elim i 0]; simp [e, h0])
      (fun h0 ↦ by ext i; rw [Subsingleton.elim i 0]; simp [e, h0])
  have he4 : ‖e - (-e)‖ ^ 2 = 4 := by
    rw [sub_neg_eq_add, ← two_smul ℝ e, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      show ‖e‖ = 1 by simp [e]]; norm_num
  have he4' : ‖(-e) - e‖ ^ 2 = 4 := by rw [← norm_neg, neg_sub]; exact he4
  rcases h1 u hu with rfl | rfl <;> rcases h1 v hv with rfl | rfl <;>
    simp only [inner_zero_left, sub_zero, sub_self, abs_zero, norm_zero, zero_pow two_ne_zero,
      mul_zero, le_rfl, he4, he4']
  all_goals linarith [abs_nonneg (f e - f (-e)), abs_nonneg (f (-e) - f e)]

private lemma not_isSphericalQuadBounded_indicator {e₀ e₁ : EuclideanSpace ℝ (Fin n)}
    (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1) (horth : ⟪e₀, e₁⟫ = 0) :
    ¬ IsSphericalQuadBounded (Set.indicator {e₀} (fun _ ↦ (1 : ℝ))) := by
  rintro ⟨C, hC, h⟩; obtain ⟨g, hg, hq⟩ := h e₀ he₀
  let t : ℝ := 1 / (6 * C + 7); have ht_pos : 0 < t := by positivity
  have hden : (0 : ℝ) < 1 + t ^ 2 := by positivity
  let c₀ : ℝ := (1 - t ^ 2) / (1 + t ^ 2); let c₁ : ℝ := 2 * t / (1 + t ^ 2)
  let v : EuclideanSpace ℝ (Fin n) := c₀ • e₀ + c₁ • e₁
  have hv_sq : ‖v‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, horth, norm_smul, norm_smul,
      he₀, he₁, Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [mul_one, mul_zero, add_zero, sq_abs, c₀, c₁]; field_simp [hden.ne']; ring
  have hv : ‖v‖ = 1 := (sq_eq_one_iff.mp hv_sq).resolve_right fun _ ↦ by linarith [norm_nonneg v]
  have hv_ne : v ≠ e₀ := fun heq ↦ by
    have h1 : ⟪v, e₁⟫ = c₁ := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, horth,
        real_inner_self_eq_norm_sq, he₁]; ring
    rw [heq, horth] at h1; linarith [show 0 < c₁ by positivity]
  have hinner0 : ⟪v, e₀⟫ = c₀ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm e₀ e₁, horth,
      real_inner_self_eq_norm_sq, he₀]; ring
  have hdiff_le : ‖v - e₀‖ ≤ 2 * t := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| by
    rw [norm_sub_sq_eq_two_mul_one_sub_inner hv he₀, hinner0,
      show 2 * (1 - c₀) = 4 * t ^ 2 / (1 + t ^ 2) by dsimp [c₀]; field_simp [hden.ne']; ring]
    exact (div_le_self (by positivity) (by linarith [sq_nonneg t])).trans_eq (by ring)
  have hbound := abs_sub_le_of_quad_bound he₀ hv hg (hq v hv)
  rw [Set.indicator_of_notMem (by simpa using hv_ne),
    Set.indicator_of_mem (mem_singleton e₀), zero_sub, abs_neg, abs_one] at hbound
  have hlt : 3 * C * (2 * t) < 1 := by
    rw [show 3 * C * (2 * t) = 6 * C / (6 * C + 7) by dsimp [t]; ring, div_lt_one (by linarith)]
    linarith
  exact lt_irrefl 1 (hbound.trans_lt
    ((mul_le_mul_of_nonneg_left hdiff_le (by linarith)).trans_lt hlt))

/-- Negative witness for every $n \ge 2$ (`[NeZero n]`): the indicator function of a single
coordinate unit vector on `EuclideanSpace ℝ (Fin n)` fails `IsSphericalQuadBounded`. -/
theorem exists_not_isSphericalQuadBounded [NeZero n] (hn : 2 ≤ n) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ, ¬ IsSphericalQuadBounded f := by
  have hb := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal
  exact ⟨_, not_isSphericalQuadBounded_indicator
    (hb.1 ⟨0, by omega⟩) (hb.1 ⟨1, by omega⟩) (hb.2 (by simp [Fin.ext_iff]))⟩

/-! ### Unconditional convexity of small radial perturbations -/

private lemma half_le_one_add_mul {ε M y : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ 1 / 2)
    (hy : |y| ≤ M) : (1 / 2 : ℝ) ≤ 1 + ε * y := by
  have h1 : |ε * y| ≤ ε * M := by
    rw [abs_mul, abs_of_nonneg hε0]; exact mul_le_mul_of_nonneg_left hy hε0
  linarith [(abs_le.mp h1).1]

private lemma exists_supporting_vector_mem_wulffShape {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {C M ε : ℝ} (hC : 0 ≤ C) (hε0 : 0 ≤ ε) (hεM : ε * M ≤ 1 / 2) (hεC : ε * C ≤ 1 / 12)
    (hM_bd : ∀ v, ‖v‖ = 1 → |f v| ≤ M) (hquad : ∀ u, ‖u‖ = 1 → ∃ g, ‖g‖ ≤ C ∧
      ∀ v, ‖v‖ = 1 → |f v - f u - ⟪g, v - u⟫| ≤ C * ‖v - u‖ ^ 2)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    ∃ a ∈ wulffShapeSphere (fun v ↦ (1 + ε * f v)⁻¹), ⟪a, u⟫ = (1 + ε * f u)⁻¹ := by
  obtain ⟨g, hg, hq⟩ := hquad u hu
  let r : EuclideanSpace ℝ (Fin n) → ℝ := fun v ↦ 1 + ε * f v
  have hr_ge : ∀ v, ‖v‖ = 1 → (1 / 2 : ℝ) ≤ r v := fun v hv ↦
    half_le_one_add_mul hε0 hεM (hM_bd v hv)
  have hru_pos : 0 < r u := by linarith [hr_ge u hu]
  let gP : EuclideanSpace ℝ (Fin n) := g - ⟪g, u⟫ • u
  have hgP_orth : ⟪gP, u⟫ = 0 := by simp [gP, inner_sub_left, real_inner_smul_left, hu]
  have hgP_norm : ‖gP‖ ≤ C := by
    have hpyth : ‖gP‖ ^ 2 + ⟪g, u⟫ ^ 2 = ‖g‖ ^ 2 := by
      conv_rhs => rw [show g = gP + ⟪g, u⟫ • u by simp [gP]]
      rw [norm_add_sq_real, real_inner_smul_right, hgP_orth, mul_zero, norm_smul, hu,
        Real.norm_eq_abs, mul_one, sq_abs]; ring
    nlinarith [norm_nonneg gP, norm_nonneg g, sq_nonneg ⟪g, u⟫]
  let a : EuclideanSpace ℝ (Fin n) := (r u)⁻¹ • u - (ε / r u ^ 2) • gP
  refine ⟨a, fun v hv ↦ ?_, by simp [a, r, inner_sub_left, real_inner_smul_left, hu, hgP_orth]⟩
  have hrv_pos : 0 < r v := by linarith [hr_ge v hv]
  have hgv_eq : ⟪gP, v⟫ = ⟪gP, v - u⟫ := by rw [inner_sub_right, hgP_orth, sub_zero]
  have hquad_perp : |f v - f u - ⟪gP, v - u⟫| ≤ (3 / 2 : ℝ) * C * ‖v - u‖ ^ 2 := by
    have hproj : ⟪g, v - u⟫ - ⟪gP, v - u⟫ = -(1 / 2 : ℝ) * ⟪g, u⟫ * ‖v - u‖ ^ 2 := by
      rw [← inner_sub_left, show g - gP = ⟪g, u⟫ • u by simp [gP], real_inner_smul_left,
        inner_sub_right, real_inner_self_eq_norm_sq, hu,
        norm_sub_sq_eq_two_mul_one_sub_inner hv hu, real_inner_comm v u]; ring
    rw [show f v - f u - ⟪gP, v - u⟫ =
        (f v - f u - ⟪g, v - u⟫) + -(1 / 2 : ℝ) * ⟪g, u⟫ * ‖v - u‖ ^ 2 by linarith]
    have hgu : |⟪g, u⟫| ≤ C := (abs_real_inner_le_norm g u).trans (by rw [hu, mul_one]; exact hg)
    have hrem : |-(1 / 2 : ℝ) * ⟪g, u⟫ * ‖v - u‖ ^ 2| ≤ (1 / 2 : ℝ) * C * ‖v - u‖ ^ 2 := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        abs_of_nonneg (sq_nonneg ‖v - u‖)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgu (by norm_num)) (sq_nonneg _)
    exact (abs_add_le _ _).trans ((add_le_add (hq v hv) hrem).trans_eq (by ring))
  have hterm1 : -((3 / 2 : ℝ) * (ε * C) * ‖v - u‖ ^ 2) ≤ ε * (f u - f v + ⟪gP, v - u⟫) := by
    nlinarith [(abs_le.mp hquad_perp).2]
  have hterm2 : -(6 * (ε * C) ^ 2 * ‖v - u‖ ^ 2) ≤ ε ^ 2 * (f v - f u) * ⟪gP, v - u⟫ / r u := by
    have hgv := (abs_real_inner_le_norm gP (v - u)).trans
      (mul_le_mul_of_nonneg_right hgP_norm (norm_nonneg _))
    have habs : |ε ^ 2 * (f v - f u) * ⟪gP, v - u⟫| ≤ 3 * (ε * C) ^ 2 * ‖v - u‖ ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ε)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (abs_sub_le_of_quad_bound hu hv hg (hq v hv))
        (sq_nonneg ε)) hgv (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hdiv : |ε ^ 2 * (f v - f u) * ⟪gP, v - u⟫| / r u ≤ 6 * (ε * C) ^ 2 * ‖v - u‖ ^ 2 := by
      rw [div_le_iff₀ hru_pos]; have hnn : 0 ≤ (ε * C) ^ 2 * ‖v - u‖ ^ 2 := by positivity
      nlinarith [hr_ge u hu]
    have hlow := div_le_div_of_nonneg_right
      (neg_abs_le (ε ^ 2 * (f v - f u) * ⟪gP, v - u⟫)) hru_pos.le
    rw [neg_div] at hlow; linarith
  have hident : r u - r u * r v * ⟪a, v⟫ = ε * (f u - f v + ⟪gP, v - u⟫) +
      ε ^ 2 * (f v - f u) * ⟪gP, v - u⟫ / r u + r v / 2 * ‖v - u‖ ^ 2 := by
    have ha : ⟪a, v⟫ = (r u)⁻¹ * ⟪u, v⟫ - (ε / r u ^ 2) * ⟪gP, v - u⟫ := by
      simp only [a, inner_sub_left, real_inner_smul_left, hgv_eq]
    have huv : ⟪u, v⟫ = 1 - ‖v - u‖ ^ 2 / 2 := by
      have hsq := norm_sub_sq_eq_two_mul_one_sub_inner hv hu; rw [real_inner_comm] at hsq; linarith
    rw [ha, huv]; field_simp [hru_pos.ne']; dsimp [r]; ring
  have hmain : r u * r v * ⟪a, v⟫ ≤ r u := by
    have hcoeff : 0 ≤ ((1 / 4 : ℝ) - 3 / 2 * (ε * C) - 6 * (ε * C) ^ 2) * ‖v - u‖ ^ 2 :=
      mul_nonneg (by nlinarith [mul_nonneg hε0 hC]) (sq_nonneg _)
    nlinarith [hr_ge v hv, sq_nonneg ‖v - u‖]
  dsimp only; rw [inv_eq_one_div, le_div_iff₀ hrv_pos]; nlinarith [hru_pos, hmain]

/-- **Unconditional convexity of small radial perturbations**: if $f$ satisfies
`IsSphericalQuadBounded f`, there exists $\varepsilon_0 > 0$ such that for every
$\varepsilon \in [0, \varepsilon_0]$, `radialPerturbationSet (ε • f)` is the carrier of a
`ConvexBody (EuclideanSpace ℝ (Fin n))` containing $0$ in its interior, realized as the polar
body of `wulffShapeSphereBody (fun v ↦ (1 + ε * f v)⁻¹)`. -/
theorem exists_pos_forall_convexBody_radialPerturbationSet
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsSphericalQuadBounded f) :
    ∃ ε₀ > 0, ∀ ε ∈ Icc (0 : ℝ) ε₀, ∃ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
      (K : Set (EuclideanSpace ℝ (Fin n))) = radialPerturbationSet (ε • f) ∧
      (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨M, hM, hM_bd⟩ := hf.exists_bound; have hcont_f := hf.continuousOn_sphere
  obtain ⟨C, hC, hquad⟩ := hf
  refine ⟨min (1 / (2 * (M + 1))) (1 / (12 * (C + 1))), lt_min (by positivity) (by positivity),
    fun ε hε ↦ ?_⟩
  have hεM : ε * M ≤ 1 / 2 := by
    have := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (M + 1))).mp (hε.2.trans (min_le_left _ _))
    nlinarith [hε.1]
  have hεC : ε * C ≤ 1 / 12 := by
    have := (le_div_iff₀ (by linarith : (0 : ℝ) < 12 * (C + 1))).mp (hε.2.trans (min_le_right _ _))
    nlinarith [hε.1]
  let r : EuclideanSpace ℝ (Fin n) → ℝ := fun v ↦ 1 + ε * f v
  have hr_pos : ∀ v, ‖v‖ = 1 → 0 < r v := fun v hv ↦ by
    linarith [half_le_one_add_mul hε.1 hεM (hM_bd v hv)]
  have hinv_pos : ∀ v, ‖v‖ = 1 → 0 < (r v)⁻¹ := fun v hv ↦ inv_pos.mpr (hr_pos v hv)
  have hinv_cont : ContinuousOn (fun v ↦ (r v)⁻¹) (sphere 0 1) :=
    (continuousOn_const.add (continuousOn_const.mul hcont_f)).inv₀ fun v hv ↦
      (hr_pos v (mem_sphere_zero_iff_norm.mp hv)).ne'
  let W := wulffShapeSphereBody hinv_cont hinv_pos
  have hW_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (W : Set (EuclideanSpace ℝ (Fin n))) :=
    zero_mem_interior_wulffShapeSphere hinv_cont hinv_pos
  refine ⟨W.polarBody hW_int, ?_, W.zero_mem_interior_polarBody hW_int⟩
  ext x
  rw [ConvexBody.coe_polarBody, coe_wulffShapeSphereBody, InnerProductSpace.mem_oneSidedPolar]
  refine ⟨fun hx u hu_eq ↦ ?_, fun hx y hy ↦ ?_⟩
  · have hu1 := mem_sphere_zero_iff_norm.mp u.2
    obtain ⟨a, ha_mem, ha_u⟩ :=
      exists_supporting_vector_mem_wulffShape hC hε.1 hεM hεC hM_bd hquad hu1
    have hax : ⟪a, x⟫ ≤ 1 := hx a ha_mem
    rw [hu_eq, real_inner_smul_right, ha_u] at hax
    have hle : ‖x‖ ≤ 1 + ε * f u.1 := by
      rwa [mul_comm, inv_mul_le_iff₀ (hr_pos u.1 hu1), mul_one] at hax
    simpa [Pi.smul_apply, smul_eq_mul] using hle
  · rw [← oneSidedPolar_starSetOfSphereFun hr_pos, InnerProductSpace.mem_oneSidedPolar] at hy
    rw [real_inner_comm]
    exact hy x fun u hu ↦ by simpa [r, Pi.smul_apply, smul_eq_mul] using hx u hu

/-- Active non-vacuity witness: small radial perturbations of the unit ball by
`sphericalBump ξ δ` are convex bodies containing $0$ in their interior in every dimension
`n : ℕ`. -/
theorem exists_pos_forall_convexBody_sphericalBump
    (ξ : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    ∃ ε₀ > 0, ∀ ε ∈ Icc (0 : ℝ) ε₀, ∃ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
      (K : Set (EuclideanSpace ℝ (Fin n))) = radialPerturbationSet (ε • sphericalBump ξ δ) ∧
      (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))) :=
  exists_pos_forall_convexBody_radialPerturbationSet (isSphericalQuadBounded_sphericalBump ξ δ)

end RadialPerturbation

end Convex
