module

public import PaperLib.LinearAlgebra.BilinearForm.LorentzianSpectrum
public import TauCeti.LinearAlgebra.BilinearForm.Isometry

import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.LinearAlgebra.BilinearForm.Complexification

/-!
# Classification of Orthochronous Lorentzian Isometries

For a symmetric bilinear form $B$ on a real vector space $V$ satisfying
`LinearMap.BilinForm.HasHodgeIndexAt` at a timelike vector $h$, building on
`PaperLib.LinearAlgebra.BilinearForm.LorentzianSpectrum`, this module establishes:

1. Future positive cone `posConeAt`, orthochronous isometries `IsOrthochronousAt`, cone invariance,
   and `orthochronousSubgroup`.
2. Elliptic, parabolic, and loxodromic predicates, mutual exclusivity, conjugation, unique
   parabolic isotropic eigenray, and `HasHodgeIndexAt.trichotomy_of_isOrthochronousAt`.
3. Unit-circle spectra, complex semisimplicity dichotomy, infinite order and integral isotropic
   eigenrays of parabolic isometries, and the Eichler projection `eichlerProj`.

## Main declarations

* `posConeAt`, `IsOrthochronousAt`, `orthochronousSubgroup`, `IsEllipticLorentz`,
  `IsLoxodromicLorentz`, `IsParabolicLorentz`, `HasHodgeIndexAt.trichotomy_of_isOrthochronousAt`,
  `HasHodgeIndexAt.exists_unique_ray_of_isParabolicLorentz`,
  `HasHodgeIndexAt.isParabolicLorentz_iff_unique_isotropic_ray`.
* `HasHodgeIndexAt.iSup_eigenspace_baseChange_eq_top_of_isEllipticLorentz`,
  `HasHodgeIndexAt.iSup_eigenspace_baseChange_eq_top_of_isLoxodromicLorentz`,
  `HasHodgeIndexAt.iSup_eigenspace_baseChange_ne_top_of_isParabolicLorentz`,
  `HasHodgeIndexAt.pow_ne_id_of_isParabolicLorentz`, `isOfFinOrder_of_isEllipticLorentz_int`,
  `exists_fixed_isotropic_int_of_isParabolicLorentz`, `eichlerProj`.
-/

public section

open scoped TensorProduct
open LinearMap (BilinForm)

namespace LinearMap.BilinForm

/-! ### Future positive cone and orthochronous isometries -/

section OrthochronousCone
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The **future positive cone** `{v | 0 < B v v ∧ 0 < B h v}` of `B` at `h`. -/
def posConeAt (B : BilinForm ℝ V) (h : V) : Set V := {v | 0 < B v v ∧ 0 < B h v}

/-- Definitional unfolding of `LinearMap.BilinForm.posConeAt`. -/
theorem posConeAt_def (B : BilinForm ℝ V) (h : V) :
    B.posConeAt h = {v | 0 < B v v ∧ 0 < B h v} := by rfl

@[simp, grind =] theorem mem_posConeAt_iff {B : BilinForm ℝ V} {h v : V} :
    v ∈ B.posConeAt h ↔ 0 < B v v ∧ 0 < B h v := Iff.rfl

/-- Identification of `posConeAt` with `posCone` over `ℝ`. -/
theorem posConeAt_eq_posCone (B : BilinForm ℝ V) (h : V) : B.posConeAt h = B.posCone h := by
  ext v; simp [posConeAt_def, posCone_def]

/-- Any timelike vector `h` (`0 < B h h`) belongs to `B.posConeAt h`. -/
theorem self_mem_posConeAt {B : BilinForm ℝ V} {h : V} (hh : 0 < B h h) : h ∈ B.posConeAt h :=
  ⟨hh, hh⟩

/-- The future positive cone `B.posConeAt h` is closed under positive scalar multiplication. -/
theorem smul_mem_posConeAt {B : BilinForm ℝ V} {h v : V} {c : ℝ}
    (hc : 0 < c) (hv : v ∈ B.posConeAt h) : c • v ∈ B.posConeAt h := by
  rw [posConeAt_eq_posCone] at hv ⊢; exact B.smul_mem_posCone hc hv

/-- Under `B.HasHodgeIndexAt h` and symmetry of `B`, `B.posConeAt h` is closed under addition. -/
theorem add_mem_posConeAt {B : BilinForm ℝ V} {h u v : V} (hH : B.HasHodgeIndexAt h)
    (hB : B.IsSymm) (hu : u ∈ B.posConeAt h) (hv : v ∈ B.posConeAt h) :
    u + v ∈ B.posConeAt h := by
  rw [posConeAt_eq_posCone] at hu hv ⊢; exact B.add_mem_posCone hH hB hu hv

/-- Every vector in `B.posConeAt h` pairs strictly positively with every future isotropic vector. -/
theorem pairing_pos_of_mem_posConeAt_of_isotropic {B : BilinForm ℝ V} {h v x : V}
    (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm)
    (hv : v ∈ B.posConeAt h) (hxx : B x x = 0) (hhx : 0 < B h x) : 0 < B v x :=
  hH.pairing_pos_of_pos_of_isotropic hB hv.1 hv.2 hxx hhx

/-- An endomorphism `f` is **orthochronous** for `B` at `h` if it preserves `B` and
`0 < B h (f h)`. -/
def IsOrthochronousAt (B : BilinForm ℝ V) (h : V) (f : V →ₗ[ℝ] V) : Prop :=
  (∀ x y, B (f x) (f y) = B x y) ∧ 0 < B h (f h)

/-- Definitional unfolding of `LinearMap.BilinForm.IsOrthochronousAt`. -/
theorem isOrthochronousAt_def (B : BilinForm ℝ V) (h : V) (f : V →ₗ[ℝ] V) :
    B.IsOrthochronousAt h f = ((∀ x y, B (f x) (f y) = B x y) ∧ 0 < B h (f h)) := by rfl

@[simp, grind =] theorem isOrthochronousAt_iff {B : BilinForm ℝ V} {h : V} {f : V →ₗ[ℝ] V} :
    B.IsOrthochronousAt h f ↔ (∀ x y, B (f x) (f y) = B x y) ∧ 0 < B h (f h) := Iff.rfl

/-- An orthochronous endomorphism preserves the bilinear form `B`. -/
theorem IsOrthochronousAt.isIsometry {B : BilinForm ℝ V} {h : V} {f : V →ₗ[ℝ] V}
    (hf : B.IsOrthochronousAt h f) (x y : V) : B (f x) (f y) = B x y := hf.1 x y

/-- An orthochronous endomorphism at `h` satisfies `0 < B h (f h)`. -/
theorem IsOrthochronousAt.pos {B : BilinForm ℝ V} {h : V} {f : V →ₗ[ℝ] V}
    (hf : B.IsOrthochronousAt h f) : 0 < B h (f h) := hf.2

/-- The identity map is orthochronous at every timelike vector `h` (`0 < B h h`). -/
theorem isOrthochronousAt_id {B : BilinForm ℝ V} {h : V} (hh : 0 < B h h) :
    B.IsOrthochronousAt h LinearMap.id := ⟨fun _ _ ↦ rfl, hh⟩

/-- Every orthochronous Lorentzian isometry preserves the future positive cone `B.posConeAt h`. -/
theorem IsOrthochronousAt.mapsTo_posConeAt {B : BilinForm ℝ V} {h : V} {f : V →ₗ[ℝ] V}
    (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm) (hf : B.IsOrthochronousAt h f) :
    Set.MapsTo f (B.posConeAt h) (B.posConeAt h) := fun _ hv ↦
  ⟨by rw [hf.1]; exact hv.1, (hH.of_self_pos hB (by rw [hf.1]; exact hH.self_pos))
    |>.pairing_pos_of_pos_cone hB hH.self_pos (by rw [hf.1]; exact hv.1)
      (by rw [hB.eq]; exact hf.2) (by rw [hf.1]; exact hv.2)⟩

/-- Orthochronous Lorentzian isometries map future isotropic vectors into the future half-space. -/
theorem IsOrthochronousAt.apply_isotropic_pos {B : BilinForm ℝ V} {h : V} {f : V →ₗ[ℝ] V}
    (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm) (hf : B.IsOrthochronousAt h f)
    {x : V} (hxx : B x x = 0) (hhx : 0 < B h x) : 0 < B h (f x) := by
  have hfh := hf.mapsTo_posConeAt hH hB (self_mem_posConeAt hH.self_pos)
  by_contra! hle; rcases eq_or_lt_of_le hle with heq | hlt
  · have h0 := hH.eq_zero_of_mem_of_norm_eq_zero (mem_primitiveSubmodule_iff.mpr heq)
      (by rw [hf.1, hxx])
    linarith [show B h x = 0 by rw [← hf.1 h x, h0, map_zero]]
  · linarith [pairing_pos_of_mem_posConeAt_of_isotropic hH hB hfh
      (show B (-f x) (-f x) = 0 by simp [hf.1, hxx]) (by simpa using hlt),
      show B (f h) (-f x) = -B h x by rw [map_neg, hf.1]]

/-- Composition of orthochronous Lorentzian isometries is orthochronous. -/
theorem IsOrthochronousAt.comp {B : BilinForm ℝ V} {h : V} {f g : V →ₗ[ℝ] V}
    (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm)
    (hf : B.IsOrthochronousAt h f) (hg : B.IsOrthochronousAt h g) :
    B.IsOrthochronousAt h (f.comp g) :=
  ⟨fun x y ↦ by simp [hf.1, hg.1],
    (hf.mapsTo_posConeAt hH hB (hg.mapsTo_posConeAt hH hB (self_mem_posConeAt hH.self_pos))).2⟩

/-- Every natural power of an orthochronous Lorentzian isometry is orthochronous. -/
theorem IsOrthochronousAt.pow {B : BilinForm ℝ V} {h : V} {f : V →ₗ[ℝ] V}
    (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm) (hf : B.IsOrthochronousAt h f) :
    ∀ m : ℕ, B.IsOrthochronousAt h (f ^ m)
  | 0 => by simpa using isOrthochronousAt_id hH.self_pos
  | k + 1 => by rw [pow_succ, Module.End.mul_eq_comp]; exact (hf.pow hH hB k).comp hH hB hf

/-- The inverse of an orthochronous linear equivalence is orthochronous. -/
theorem IsOrthochronousAt.symm_linearEquiv {B : BilinForm ℝ V} {h : V} (hB : B.IsSymm)
    {g : V ≃ₗ[ℝ] V} (hg : B.IsOrthochronousAt h g.toLinearMap) :
    B.IsOrthochronousAt h g.symm.toLinearMap :=
  ⟨fun x y ↦ by simpa using (hg.1 (g.symm x) (g.symm y)).symm, by
    have h1 : B (g h) (g (g.symm h)) = B h (g.symm h) := hg.1 h (g.symm h)
    rw [g.apply_symm_apply, hB.eq (g h) h] at h1; exact h1 ▸ hg.2⟩

/-- The **orthochronous isometry subgroup** `O^+(V, B)` at `h`. -/
def orthochronousSubgroup (B : BilinForm ℝ V) {h : V} (hH : B.HasHodgeIndexAt h)
    (hB : B.IsSymm) : Subgroup B.isometryGroup where
  carrier := {g | B.IsOrthochronousAt h (g : V ≃ₗ[ℝ] V).toLinearMap}
  one_mem' := isOrthochronousAt_id hH.self_pos
  mul_mem' ha hb := ha.comp hH hB hb
  inv_mem' ha := ha.symm_linearEquiv hB

@[simp, grind =] theorem mem_orthochronousSubgroup_iff {B : BilinForm ℝ V} {h : V}
    (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm) {g : B.isometryGroup} :
    g ∈ B.orthochronousSubgroup hH hB ↔
      B.IsOrthochronousAt h (g : V ≃ₗ[ℝ] V).toLinearMap := Iff.rfl

end OrthochronousCone

/-! ### Elliptic, parabolic, and loxodromic predicates and Eichler trichotomy -/

section TrichotomyDefs
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- `f` is **elliptic** at `h` if orthochronous, `f ≠ id`, and fixing a timelike vector. -/
def IsEllipticLorentz (B : BilinForm ℝ V) (h : V) (f : V →ₗ[ℝ] V) : Prop :=
  B.IsOrthochronousAt h f ∧ f ≠ LinearMap.id ∧ ∃ k : V, 0 < B k k ∧ f k = k

/-- Definitional unfolding of `LinearMap.BilinForm.IsEllipticLorentz`. -/
theorem isEllipticLorentz_def (B : BilinForm ℝ V) (h : V) (f : V →ₗ[ℝ] V) :
    B.IsEllipticLorentz h f =
      (B.IsOrthochronousAt h f ∧ f ≠ LinearMap.id ∧ ∃ k : V, 0 < B k k ∧ f k = k) := by
  rfl

@[simp, grind =] theorem isEllipticLorentz_iff {B : BilinForm ℝ V} {h : V} {f : V →ₗ[ℝ] V} :
    B.IsEllipticLorentz h f ↔
      B.IsOrthochronousAt h f ∧ f ≠ LinearMap.id ∧ ∃ k : V, 0 < B k k ∧ f k = k := Iff.rfl

/-- Characterization of elliptic Lorentzian isometries via fixed vectors in `B.posConeAt h`. -/
theorem isEllipticLorentz_iff_exists_mem_posConeAt {B : BilinForm ℝ V} {h : V}
    (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm) {f : V →ₗ[ℝ] V} :
    B.IsEllipticLorentz h f ↔
      B.IsOrthochronousAt h f ∧ f ≠ LinearMap.id ∧ ∃ k ∈ B.posConeAt h, f k = k := by
  refine ⟨fun ⟨hf, hne, k, hk_pos, hfk⟩ ↦ ⟨hf, hne, ?_⟩,
    fun ⟨hf, hne, k, hk_mem, hfk⟩ ↦ ⟨hf, hne, k, hk_mem.1, hfk⟩⟩
  rcases lt_or_gt_of_ne (hH.ne_zero_of_pos_norm hB hk_pos) with hlt | hgt
  · exact ⟨-k, ⟨by simpa using hk_pos, by simpa using hlt⟩, by simp [hfk]⟩
  · exact ⟨k, ⟨hk_pos, hgt⟩, hfk⟩

/-- Characterization of elliptic Lorentzian isometries via timelike eigenvectors. -/
theorem isEllipticLorentz_iff_exists_timelike_eigenvector {B : BilinForm ℝ V} {h : V}
    (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm) {f : V →ₗ[ℝ] V} :
    B.IsEllipticLorentz h f ↔ B.IsOrthochronousAt h f ∧ f ≠ LinearMap.id ∧
      ∃ (c : ℝ) (k : V), 0 < B k k ∧ f k = c • k := by
  refine ⟨fun ⟨hf, hne, k, hk, hfk⟩ ↦ ⟨hf, hne, 1, k, hk, by simp [hfk]⟩, ?_⟩
  rintro ⟨hf, hne, c, k, hk_pos, hfk⟩
  have hc_sq : c ^ 2 = 1 := by
    have h1 := hf.1 k k; rw [hfk] at h1
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h1; nlinarith [hk_pos]
  rcases sq_eq_one_iff.mp hc_sq with rfl | rfl
  · exact ⟨hf, hne, k, hk_pos, by simpa using hfk⟩
  · exfalso; rcases lt_or_gt_of_ne (hH.ne_zero_of_pos_norm hB hk_pos) with hlt | hgt
    · have hk' : -k ∈ B.posConeAt h := ⟨by simpa using hk_pos, by simpa using hlt⟩
      have := (hf.mapsTo_posConeAt hH hB hk').2
      simp only [map_neg, hfk, neg_smul, one_smul, neg_neg] at this; linarith
    · have := (hf.mapsTo_posConeAt hH hB ⟨hk_pos, hgt⟩).2
      simp only [hfk, neg_smul, one_smul, map_neg] at this; linarith

/-- `f` is **loxodromic** at `h` if orthochronous with paired isotropic eigenvalues `r > 1, r⁻¹`. -/
def IsLoxodromicLorentz (B : BilinForm ℝ V) (h : V) (f : V →ₗ[ℝ] V) : Prop :=
  B.IsOrthochronousAt h f ∧ ∃ (r : ℝ) (u v : V), 1 < r ∧ u ≠ 0 ∧ v ≠ 0 ∧
    B u u = 0 ∧ B v v = 0 ∧ B u v ≠ 0 ∧ f u = r • u ∧ f v = r⁻¹ • v

/-- Definitional unfolding of `LinearMap.BilinForm.IsLoxodromicLorentz`. -/
theorem isLoxodromicLorentz_def (B : BilinForm ℝ V) (h : V) (f : V →ₗ[ℝ] V) :
    B.IsLoxodromicLorentz h f = (B.IsOrthochronousAt h f ∧ ∃ (r : ℝ) (u v : V),
      1 < r ∧ u ≠ 0 ∧ v ≠ 0 ∧ B u u = 0 ∧ B v v = 0 ∧ B u v ≠ 0 ∧
        f u = r • u ∧ f v = r⁻¹ • v) := by rfl

@[simp, grind =] theorem isLoxodromicLorentz_iff {B : BilinForm ℝ V} {h : V} {f : V →ₗ[ℝ] V} :
    B.IsLoxodromicLorentz h f ↔ B.IsOrthochronousAt h f ∧ ∃ (r : ℝ) (u v : V),
      1 < r ∧ u ≠ 0 ∧ v ≠ 0 ∧ B u u = 0 ∧ B v v = 0 ∧ B u v ≠ 0 ∧
        f u = r • u ∧ f v = r⁻¹ • v := Iff.rfl

/-- `f` is **parabolic** at `h` if orthochronous, `f ≠ id`, fixing an isotropic and no timelike
vector. -/
def IsParabolicLorentz (B : BilinForm ℝ V) (h : V) (f : V →ₗ[ℝ] V) : Prop :=
  B.IsOrthochronousAt h f ∧ f ≠ LinearMap.id ∧ (¬ ∃ k : V, 0 < B k k ∧ f k = k) ∧
    ∃ x : V, x ≠ 0 ∧ B x x = 0 ∧ f x = x

/-- Definitional unfolding of `LinearMap.BilinForm.IsParabolicLorentz`. -/
theorem isParabolicLorentz_def (B : BilinForm ℝ V) (h : V) (f : V →ₗ[ℝ] V) :
    B.IsParabolicLorentz h f = (B.IsOrthochronousAt h f ∧ f ≠ LinearMap.id ∧
      (¬ ∃ k : V, 0 < B k k ∧ f k = k) ∧ ∃ x : V, x ≠ 0 ∧ B x x = 0 ∧ f x = x) := by
  rfl

@[simp, grind =]
theorem isParabolicLorentz_iff {B : BilinForm ℝ V} {h : V} {f : V →ₗ[ℝ] V} :
    B.IsParabolicLorentz h f ↔ B.IsOrthochronousAt h f ∧ f ≠ LinearMap.id ∧
      (¬ ∃ k : V, 0 < B k k ∧ f k = k) ∧ ∃ x : V, x ≠ 0 ∧ B x x = 0 ∧ f x = x :=
  Iff.rfl

private lemma complex_ofReal_re {z : ℂ} (h : z.im = 0) : (z.re : ℂ) = z :=
  Complex.ext rfl (by simp [h])

private lemma bilin_eq_zero_of_eigenvectors {B : BilinForm ℝ V} {f : V →ₗ[ℝ] V}
    (hf : ∀ x y, B (f x) (f y) = B x y) {a b : ℝ} (hab : a * b ≠ 1) {x y : V}
    (hx : f x = a • x) (hy : f y = b • y) : B x y = 0 := by
  have h := hf x y; rw [hx, hy] at h; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  exact (mul_eq_zero.mp (by linear_combination h : (a * b - 1) * B x y = 0)).resolve_left
    (sub_ne_zero.mpr hab)

/-- Loxodromicity in finite dimension iff `f.charpoly` has a root outside the unit circle. -/
theorem isLoxodromicLorentz_iff_exists_charpoly_one_lt_norm [FiniteDimensional ℝ V]
    {B : BilinForm ℝ V} {h : V} (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm) {f : V →ₗ[ℝ] V} :
    B.IsLoxodromicLorentz h f ↔
      B.IsOrthochronousAt h f ∧ ∃ z : ℂ, Polynomial.aeval z f.charpoly = 0 ∧ 1 < ‖z‖ := by
  constructor
  · rintro ⟨hf, r, u, -, hr, hu_ne, -, -, -, -, hfu, -⟩
    have hr_root := ((Module.End.hasEigenvalue_iff_isRoot_charpoly f r).mp
      (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hfu,
        hu_ne⟩)).map (algebraMap ℝ ℂ)
    refine ⟨hf, (r : ℂ), ?_, ?_⟩
    · simpa [Polynomial.IsRoot.def, Polynomial.aeval_def, Polynomial.eval_map] using hr_root
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; exact hr
  · rintro ⟨hf, z, hz, hzn⟩
    obtain ⟨hzim, u, hu_ne, huu, hfu⟩ :=
      hH.exists_isotropic_eigenvector_of_norm_ne_one hB hf.1 hz hzn.ne'
    have hr : 1 < z.re := hH.one_lt_re_of_orthochronous hB hf.1 hf.2 hz hzn
    have hz_inv := aeval_inv_charpoly_eq_zero (hH.separatingLeft hB) hf.1 hz
    obtain ⟨-, v, hv_ne, hvv, hfv⟩ :=
      hH.exists_isotropic_eigenvector_of_norm_ne_one hB hf.1 hz_inv
        (by rw [norm_inv]; exact ne_of_lt (inv_lt_one_of_one_lt₀ hzn))
    have hre_inv : z⁻¹.re = z.re⁻¹ := by
      nth_rw 1 [← complex_ofReal_re hzim]; rw [← Complex.ofReal_inv, Complex.ofReal_re]
    rw [hre_inv] at hfv
    refine ⟨hf, z.re, u, v, hr, hu_ne, hv_ne, huu, hvv, fun huv0 ↦ ?_, hfu, hfv⟩
    obtain ⟨c, rfl⟩ := hH.exists_smul_eq_of_isotropic hB huu hvv huv0 hu_ne
    have h2 : (z.re⁻¹ - z.re) • (c • u) = 0 := by
      rw [sub_smul, ← hfv, map_smul, hfu, smul_comm, sub_self]
    linarith [sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hv_ne), inv_lt_one_of_one_lt₀ hr]

/-- Elliptic and parabolic isometries are mutually exclusive. -/
theorem not_isParabolicLorentz_of_isEllipticLorentz {B : BilinForm ℝ V} {h : V}
    {f : V →ₗ[ℝ] V} (hell : B.IsEllipticLorentz h f) : ¬ B.IsParabolicLorentz h f :=
  fun hpar ↦ hpar.2.2.1 hell.2.2

/-- Elliptic and loxodromic isometries are mutually exclusive. -/
theorem not_isLoxodromicLorentz_of_isEllipticLorentz {B : BilinForm ℝ V} {h : V}
    (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm) {f : V →ₗ[ℝ] V}
    (hell : B.IsEllipticLorentz h f) : ¬ B.IsLoxodromicLorentz h f := by
  rintro ⟨hf, r, u, -, hr, hu_ne, -, huu, -, -, hfu, -⟩; obtain ⟨k, hk_pos, hfk⟩ := hell.2.2
  exact hu_ne ((hH.of_self_pos hB hk_pos).eq_zero_of_mem_of_norm_eq_zero
    (mem_primitiveSubmodule_iff.mpr (bilin_eq_zero_of_eigenvectors hf.1 (a := 1) (b := r)
      (by linarith) (by simpa using hfk) hfu)) huu)

/-- Parabolic and loxodromic isometries are mutually exclusive. -/
theorem not_isLoxodromicLorentz_of_isParabolicLorentz {B : BilinForm ℝ V} {h : V}
    (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm) {f : V →ₗ[ℝ] V}
    (hpar : B.IsParabolicLorentz h f) : ¬ B.IsLoxodromicLorentz h f := by
  rintro ⟨hf, r, u, -, hr, hu_ne, -, huu, -, -, hfu, -⟩
  obtain ⟨x, hx_ne, hxx, hfx⟩ := hpar.2.2.2
  obtain ⟨c, rfl⟩ := hH.exists_smul_eq_of_isotropic hB hxx huu
    (bilin_eq_zero_of_eigenvectors hf.1 (a := 1) (b := r) (by linarith) (by simpa using hfx) hfu)
    hx_ne
  have h1 : (r - 1) • (c • x) = 0 := by
    rw [sub_smul, ← hfu, map_smul, hfx, one_smul, sub_self]
  linarith [sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hu_ne)]

/-- Any parabolic Lorentzian isometry fixes a unique future isotropic eigenray. -/
theorem HasHodgeIndexAt.exists_unique_ray_of_isParabolicLorentz {B : BilinForm ℝ V} {h : V}
    (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm) {f : V →ₗ[ℝ] V}
    (hpar : B.IsParabolicLorentz h f) :
    ∃ x : V, x ≠ 0 ∧ B x x = 0 ∧ 0 < B h x ∧ f x = x ∧
      ∀ (c : ℝ) (z : V), B z z = 0 → f z = c • z →
        z ∈ Submodule.span ℝ {x} ∧ (z ≠ 0 → c = 1) := by
  obtain ⟨hf, -, hno_timelike, x₀, hx₀_ne, hx₀x₀, hfx₀⟩ := hpar
  obtain ⟨x, hx_ne, hxx, hhx, hfx⟩ :
      ∃ x : V, x ≠ 0 ∧ B x x = 0 ∧ 0 < B h x ∧ f x = x :=
    (lt_or_gt_of_ne (hH.ne_zero_of_isotropic_ne_zero hx₀x₀ hx₀_ne)).elim
      (fun hlt ↦ ⟨-x₀, neg_ne_zero.mpr hx₀_ne, by simpa using hx₀x₀, by simpa using hlt,
        by simp [hfx₀]⟩) (fun hgt ↦ ⟨x₀, hx₀_ne, hx₀x₀, hgt, hfx₀⟩)
  refine ⟨x, hx_ne, hxx, hhx, hfx, fun c z hzz hfz ↦ ?_⟩
  by_cases hz0 : z = 0; · subst hz0; exact ⟨Submodule.zero_mem _, fun h ↦ (h rfl).elim⟩
  have hc1 : c = 1 := by
    by_contra hc_ne
    obtain ⟨a, rfl⟩ := hH.exists_smul_eq_of_isotropic hB hxx hzz
      (bilin_eq_zero_of_eigenvectors hf.1 (a := 1) (b := c) (by simpa using hc_ne)
        (by simpa using hfx) hfz) hx_ne
    have h1 : (c - 1) • (a • x) = 0 := by
      rw [sub_smul, ← hfz, map_smul, hfx, one_smul, sub_self]
    exact hc_ne (sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hz0))
  rw [hc1, one_smul] at hfz
  have hxz : B x z = 0 := by
    by_contra hxz_ne; rcases lt_or_gt_of_ne hxz_ne with hlt | hgt
    · exact hno_timelike ⟨x - z, by linarith [(show B (x - z) (x - z) = -2 * B x z by
        simp only [map_sub, LinearMap.sub_apply, hB.eq z x, hxx, hzz]; ring)], by simp [hfx, hfz]⟩
    · exact hno_timelike ⟨x + z, by linarith [(show B (x + z) (x + z) = 2 * B x z by
        simp only [map_add, LinearMap.add_apply, hB.eq z x, hxx, hzz]; ring)], by simp [hfx, hfz]⟩
  obtain ⟨a, rfl⟩ := hH.exists_smul_eq_of_isotropic hB hxx hzz hxz hx_ne
  exact ⟨Submodule.mem_span_singleton.mpr ⟨a, rfl⟩, fun _ ↦ hc1⟩

/-- Orthochronous conjugation preserves parabolicity and maps the fixed future isotropic ray. -/
theorem IsParabolicLorentz.conj {B : BilinForm ℝ V} {h : V}
    (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm) {f : V →ₗ[ℝ] V} {g : V ≃ₗ[ℝ] V}
    (hg : B.IsOrthochronousAt h g.toLinearMap) (hpar : B.IsParabolicLorentz h f) :
    B.IsParabolicLorentz h (g.toLinearMap ∘ₗ f ∘ₗ g.symm.toLinearMap) ∧
      ∀ x : V, x ≠ 0 → B x x = 0 → 0 < B h x → f x = x →
        g x ≠ 0 ∧ B (g x) (g x) = 0 ∧ 0 < B h (g x) ∧
          (g.toLinearMap ∘ₗ f ∘ₗ g.symm.toLinearMap) (g x) = g x := by
  have horth := hg.comp hH hB (hpar.1.comp hH hB (hg.symm_linearEquiv hB))
  have hne : g.toLinearMap ∘ₗ f ∘ₗ g.symm.toLinearMap ≠ LinearMap.id := fun heq ↦
    hpar.2.1 <| LinearMap.ext fun v ↦ g.injective <| by simpa using LinearMap.congr_fun heq (g v)
  have hno_timelike :
      ¬ ∃ k, 0 < B k k ∧ (g.toLinearMap ∘ₗ f ∘ₗ g.symm.toLinearMap) k = k :=
    fun ⟨k, hk_pos, hk_fix⟩ ↦ hpar.2.2.1 ⟨g.symm k, by
      change 0 < B (g.symm.toLinearMap k) (g.symm.toLinearMap k)
      rwa [(hg.symm_linearEquiv hB).1], by simpa using congr_arg g.symm hk_fix⟩
  obtain ⟨x₀, hx₀_ne, hx₀x₀, hfx₀⟩ := hpar.2.2.2
  exact ⟨⟨horth, hne, hno_timelike, g x₀, by simp [hx₀_ne],
    (hg.1 x₀ x₀).trans hx₀x₀, by simp [hfx₀]⟩,
    fun x hx_ne hxx hhx hfx ↦ ⟨by simp [hx_ne], (hg.1 x x).trans hxx,
      hg.apply_isotropic_pos hH hB hxx hhx, by simp [hfx]⟩⟩

end TrichotomyDefs

/-! ### standard Lean axioms Brouwer-free exhaustiveness of the Lorentzian trichotomy -/

section TrichotomyExhaustive
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private lemma hasEigenvalue_of_baseChange_hasEigenvalue_real {f : V →ₗ[ℝ] V} {r : ℝ}
    (hr : Module.End.HasEigenvalue (f.baseChange ℂ) (r : ℂ)) :
    Module.End.HasEigenvalue f r := by
  obtain ⟨u, hu_mem, hu_ne⟩ := hr.exists_hasEigenvector
  obtain ⟨a, b, rfl⟩ := TauCeti.exists_one_tmul_add_I_tmul u
  have heq := Module.End.mem_eigenspace_iff.mp hu_mem
  have hre := congr_arg (TauCeti.realPart V) heq
  have him := congr_arg (TauCeti.imaginaryPart V) heq
  simp only [map_add, LinearMap.baseChange_tmul, TauCeti.realPart_tmul, TauCeti.imaginaryPart_tmul,
    TauCeti.realPart_smul, TauCeti.imaginaryPart_smul, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, one_smul, zero_smul, add_zero,
    zero_add, sub_zero] at hre him
  have hab : a ≠ 0 ∨ b ≠ 0 := by by_contra h0; push Not at h0; exact hu_ne (by simp [h0.1, h0.2])
  rcases hab with ha | hb
  · exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hre, ha⟩
  · exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr him, hb⟩

private lemma submodule_baseChange_hasEigenvalue {P : Submodule ℝ V} {f : V →ₗ[ℝ] V}
    (hP : ∀ x ∈ P, f x ∈ P) {z : ℂ}
    (hz : Module.End.HasEigenvalue ((f.restrict hP).baseChange ℂ) z) :
    Module.End.HasEigenvalue (f.baseChange ℂ) z := by
  obtain ⟨u, hu_mem, hu_ne⟩ := hz.exists_hasEigenvector; let ι := P.subtype.baseChange ℂ
  have hcomm : (f.baseChange ℂ).comp ι = ι.comp ((f.restrict hP).baseChange ℂ) :=
    LinearMap.restrictScalars_injective ℝ <| TensorProduct.ext' fun _ _ ↦ rfl
  have heig : (f.baseChange ℂ) (ι u) = z • ι u := by
    rw [← LinearMap.comp_apply, hcomm, LinearMap.comp_apply,
      Module.End.mem_eigenspace_iff.mp hu_mem, map_smul]
  refine Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr heig,
    fun h0 ↦ ?_⟩
  obtain ⟨a, b, rfl⟩ := TauCeti.exists_one_tmul_add_I_tmul u
  have hre := congr_arg (TauCeti.realPart V) h0; have him := congr_arg (TauCeti.imaginaryPart V) h0
  simp only [ι, map_add, LinearMap.baseChange_tmul, Submodule.coe_subtype, TauCeti.realPart_tmul,
    TauCeti.imaginaryPart_tmul, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
    one_smul, zero_smul, add_zero, zero_add, map_zero] at hre him
  have ha0 : a = 0 := Subtype.ext hre; have hb0 : b = 0 := Subtype.ext him
  exact hu_ne (by simp [ha0, hb0])

private lemma hasHodgeIndexAt_restrict {B : BilinForm ℝ V} {w : V}
    (hW : B.HasHodgeIndexAt w) (hB : B.IsSymm) {Q : Submodule ℝ V} (wQ : Q)
    (hwQ : 0 < B wQ.1 wQ.1) : (B.restrict Q).HasHodgeIndexAt wQ := by
  have hW_wQ := hW.of_self_pos hB hwQ
  refine hasHodgeIndexAt_iff.mpr ⟨hwQ, fun v hv ↦ ?_⟩
  have hv' : v.1 ∈ B.primitiveSubmodule wQ.1 := by simpa [mem_primitiveSubmodule_iff] using hv
  exact ⟨hW_wQ.nonpos_of_mem hv',
    fun hv0 ↦ Subtype.ext (hW_wQ.eq_zero_of_mem_of_norm_eq_zero hv' hv0)⟩

private lemma isCompl_orthogonal_of_negDef [FiniteDimensional ℝ V] {B : BilinForm ℝ V}
    {P : Submodule ℝ V} (hP : ∀ p ∈ P, p ≠ 0 → B p p < 0) : IsCompl P (B.orthogonal P) := by
  have hdisj : Disjoint P (B.orthogonal P) := Submodule.disjoint_def.mpr fun x hxP hxQ ↦ by
    by_contra hx0; exact (hP x hxP hx0).ne (mem_orthogonal_iff.mp hxQ x hxP)
  let bP := Module.finBasis ℝ P
  let φ : V →ₗ[ℝ] (Fin (Module.finrank ℝ P) → ℝ) := LinearMap.pi fun i ↦ B (bP i).1
  have hker : LinearMap.ker φ = B.orthogonal P := by
    ext w; simp only [φ, LinearMap.mem_ker, LinearMap.pi_apply, funext_iff, Pi.zero_apply,
      mem_orthogonal_iff]
    refine ⟨fun hw p hp ↦ ?_, fun hw i ↦ hw (bP i).1 (bP i).2⟩
    have hp_eq := congr_arg P.subtype (bP.sum_repr ⟨p, hp⟩).symm
    simp only [map_sum, map_smul, Submodule.coe_subtype] at hp_eq
    rw [hp_eq]; simp [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, hw]
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  have h2 : Module.finrank ℝ (LinearMap.range φ) ≤ Module.finrank ℝ P := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range φ)
  rw [hker] at h1
  exact ⟨hdisj, codisjoint_iff.mpr (Submodule.eq_top_of_disjoint P _ (by omega) hdisj)⟩

private lemma exists_eigenvalue_one_of_norm_eq_one :
    ∀ (d : ℕ) {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
      {B : BilinForm ℝ W} {w : W}, B.HasHodgeIndexAt w → B.IsSymm →
      ∀ {g : W →ₗ[ℝ] W}, B.IsOrthochronousAt w g →
      (∀ z : ℂ, Module.End.HasEigenvalue (g.baseChange ℂ) z → ‖z‖ = 1) →
      Module.finrank ℝ W = d → Module.End.HasEigenvalue g 1 := by
  intro d; induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro W _ _ _ B w hW hB g hg hunit hd
    have hw_ne : w ≠ 0 := fun h0 ↦ by have := hW.self_pos; simp [h0] at this
    have : Nontrivial (ℂ ⊗[ℝ] W) := ⟨⟨(1 : ℂ) ⊗ₜ[ℝ] w, 0,
      fun h0 ↦ hw_ne (by simpa using congr_arg (TauCeti.realPart W) h0)⟩⟩
    have hstep : ∀ (P : Submodule ℝ W), (∀ p ∈ P, p ≠ 0 → B p p < 0) →
        (∀ p ∈ P, g p ∈ P) → Nontrivial P → Module.End.HasEigenvalue g 1 :=
      fun P hP_neg hP_inv _ ↦ by
      let Q := B.orthogonal P; have hcompl : IsCompl P Q := isCompl_orthogonal_of_negDef hP_neg
      have hP_nonpos : ∀ p ∈ P, B p p ≤ 0 := fun p hp ↦ by
        by_cases hp0 : p = 0 <;> [simp [hp0]; exact (hP_neg p hp hp0).le]
      have hQ_inv : ∀ q ∈ Q, g q ∈ Q := fun q hq ↦ mem_orthogonal_iff.mpr fun p hp ↦ by
        have hinj : Function.Injective (g.restrict hP_inv) := fun x y hxy ↦ Subtype.ext
          (TauCeti.BilinForm.IsIsometry.injective (hW.separatingLeft hB)
            (TauCeti.BilinForm.isIsometry_iff.mpr hg.1) (congr_arg Subtype.val hxy))
        obtain ⟨r, hr⟩ := LinearMap.injective_iff_surjective.mp hinj ⟨p, hp⟩
        rw [show p = g r.1 from (congr_arg Subtype.val hr).symm, hg.1]
        exact mem_orthogonal_iff.mp hq r.1 r.2
      have hPQ : ∀ p ∈ P, ∀ q ∈ Q, B p q = 0 :=
        fun p hp q hq ↦ hB.eq q p ▸ mem_orthogonal_iff.mp hq p hp
      obtain ⟨wP, hwP, wQ, hwQ, hw_eq⟩ :=
        Submodule.mem_sup.mp (by rw [hcompl.sup_eq_top]; trivial : w ∈ P ⊔ Q)
      have hww_exp : B w w = B wP wP + B wQ wQ := by
        simp only [← hw_eq, map_add, LinearMap.add_apply, hB.eq wQ wP, hPQ wP hwP wQ hwQ]; ring
      have hwQ_pos : 0 < B wQ wQ := by linarith [hW.self_pos, hP_nonpos wP hwP]
      have hgQ : (B.restrict Q).IsOrthochronousAt ⟨wQ, hwQ⟩ (g.restrict hQ_inv) :=
        ⟨fun x y ↦ hg.1 x.1 y.1, by
          change 0 < B wQ (g wQ); by_contra! hQ_le
          have hP_bd : B wP (g wP) ≤ -B wP wP := by
            linarith [hP_nonpos (wP + g wP) (P.add_mem hwP (hP_inv wP hwP)),
              (show B (wP + g wP) (wP + g wP) = 2 * B wP wP + 2 * B wP (g wP) by
                simp only [map_add, LinearMap.add_apply, hB.eq (g wP) wP, hg.1 wP wP]; ring)]
          have hsplit : B w (g w) = B wP (g wP) + B wQ (g wQ) := by
            simp only [← hw_eq, map_add, LinearMap.add_apply, hPQ wP hwP (g wQ) (hQ_inv wQ hwQ),
              hB.eq wQ (g wP), hPQ (g wP) (hP_inv wP hwP) wQ hwQ]; ring
          have hsq := (hW.of_self_pos hB hwQ_pos).mul_le_sq hB (g wQ)
          rw [hg.1 wQ wQ, ← sq] at hsq
          linarith [hg.2, hW.self_pos, show B wQ (g wQ) ≤ -B wQ wQ by nlinarith [hwQ_pos]]⟩
      have hQ_lt : Module.finrank ℝ Q < d := by
        have := Module.finrank_pos (R := ℝ) (M := P)
        have := Submodule.finrank_add_eq_of_isCompl hcompl; omega
      obtain ⟨v, hv_mem, hv_ne⟩ :=
        (ih _ hQ_lt (hasHodgeIndexAt_restrict hW hB ⟨wQ, hwQ⟩ hwQ_pos) (hB.restrict Q) hgQ
          (fun μ hμ ↦ hunit μ (submodule_baseChange_hasEigenvalue hQ_inv hμ))
          rfl).exists_hasEigenvector
      exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr
        (by simpa using congr_arg Subtype.val (Module.End.mem_eigenspace_iff.mp hv_mem)),
        fun h0 ↦ hv_ne (Subtype.ext h0)⟩
    obtain ⟨z, hz_eig⟩ := Module.End.exists_eigenvalue (g.baseChange ℂ)
    have hznorm := hunit z hz_eig
    by_cases hzim : z.im = 0
    · have hz_sq : z.re ^ 2 = 1 := by
        rw [← complex_ofReal_re hzim, Complex.norm_real, Real.norm_eq_abs] at hznorm
        nlinarith [sq_abs z.re]
      rcases sq_eq_one_iff.mp hz_sq with hre1 | hre_neg1
      · have hz1 : z = ((1 : ℝ) : ℂ) := (complex_ofReal_re hzim).symm.trans (by simp [hre1])
        exact hasEigenvalue_of_baseChange_hasEigenvalue_real (hz1 ▸ hz_eig)
      · have hz1 : z = ((-1 : ℝ) : ℂ) := (complex_ofReal_re hzim).symm.trans (by simp [hre_neg1])
        obtain ⟨u, hu_mem, hu_ne⟩ :=
          (hasEigenvalue_of_baseChange_hasEigenvalue_real (hz1 ▸ hz_eig)).exists_hasEigenvector
        have hgu : g u = -u := by simpa using Module.End.mem_eigenspace_iff.mp hu_mem
        have huu_neg : B u u < 0 := by
          by_contra! huu_nn
          have hw_ne0 : B w u ≠ 0 := (eq_or_lt_of_le huu_nn).elim
            (fun hu0 ↦ hW.ne_zero_of_isotropic_ne_zero hu0.symm hu_ne)
            (hW.ne_zero_of_pos_norm hB)
          obtain ⟨u', hu'_pos, hgu', huu'_nn⟩ :
              ∃ u' : W, 0 < B w u' ∧ g u' = -u' ∧ 0 ≤ B u' u' :=
            (lt_or_gt_of_ne hw_ne0).elim
              (fun hlt ↦ ⟨-u, by simpa using hlt, by simp [hgu], by simpa using huu_nn⟩)
              (fun hgt ↦ ⟨u, hgt, hgu, huu_nn⟩)
          linarith [hW.pairing_pos_of_pos_of_nonneg hB (by rw [hg.1]; exact hW.self_pos)
            hg.2 huu'_nn hu'_pos, show B (g w) u' = -B w u' by
              calc B (g w) u' = B (g w) (-g u') := by rw [hgu', neg_neg]
                _ = -B w u' := by rw [map_neg, hg.1]]
        refine hstep (Submodule.span ℝ {u}) (fun p hp hp0 ↦ ?_) (fun p hp ↦ ?_)
          ⟨⟨⟨u, Submodule.mem_span_singleton_self u⟩, 0, by simp [hu_ne]⟩⟩
        · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hp
          rw [show B (c • u) (c • u) = c ^ 2 * B u u by
            simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring]
          exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero fun hc0 ↦ hp0 (by simp [hc0])) huu_neg
        · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hp
          exact Submodule.mem_span_singleton.mpr ⟨-c, by simp [hgu]⟩
    · obtain ⟨v, hv_mem, hv_ne⟩ := hz_eig.exists_hasEigenvector
      obtain ⟨a, b, rfl⟩ := TauCeti.exists_one_tmul_add_I_tmul v
      have heig := Module.End.mem_eigenspace_iff.mp hv_mem
      have hre := congr_arg (TauCeti.realPart W) heig
      have him := congr_arg (TauCeti.imaginaryPart W) heig
      simp only [map_add, LinearMap.baseChange_tmul, TauCeti.realPart_tmul,
        TauCeti.imaginaryPart_tmul, TauCeti.realPart_smul, TauCeti.imaginaryPart_smul,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
        one_smul, zero_smul, add_zero, zero_add] at hre him
      have hcs : z.re ^ 2 + z.im ^ 2 = 1 := by
        have h1 := Complex.normSq_eq_norm_sq z
        rw [hznorm, one_pow, Complex.normSq_apply] at h1; linear_combination h1
      have eq1 : B a a = z.re ^ 2 * B a a - 2 * z.re * z.im * B a b + z.im ^ 2 * B b b := by
        have h := (hg.1 a a).symm; rw [hre] at h
        simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          hB.eq b a] at h; linear_combination h
      have eq2 : B a b = z.re * z.im * (B a a - B b b) + (z.re ^ 2 - z.im ^ 2) * B a b := by
        have h := (hg.1 a b).symm; rw [hre, him] at h
        simp only [map_sub, map_add, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
          smul_eq_mul, hB.eq b a] at h; linear_combination h
      have hab : B a b = 0 := (mul_eq_zero.mp (by
        linear_combination z.re * eq1 + z.im * eq2 + (z.re * B a a - z.im * B a b) * hcs :
          (2 * z.im) * B a b = 0)).resolve_left (mul_ne_zero two_ne_zero hzim)
      have ha_eq_hb : B a a = B b b := sub_eq_zero.mp ((mul_eq_zero.mp (by
        linear_combination eq1 + B a a * hcs - 2 * z.re * z.im * hab :
          z.im ^ 2 * (B a a - B b b) = 0)).resolve_left (pow_ne_zero 2 hzim))
      have ha_ne : a ≠ 0 := fun ha0 ↦ hv_ne <| by
        have hb0 : b = 0 := (smul_eq_zero.mp (by simpa [ha0] using hre.symm)).resolve_left hzim
        simp [ha0, hb0]
      have haa_neg : B a a < 0 := by
        by_contra! haa_nn; rcases eq_or_lt_of_le haa_nn with ha0 | ha_pos
        · obtain ⟨t, rfl⟩ := hW.exists_smul_eq_of_isotropic hB ha0.symm (by linarith) hab ha_ne
          have ht : (-z.im * (t ^ 2 + 1)) • a = 0 := by
            have h1 : t • g a = g (t • a) := (map_smul g t a).symm
            rw [hre, him] at h1; simp only [smul_sub, smul_smul] at h1
            have hmod : (-z.im * (t ^ 2 + 1)) • a =
                ((t * z.re) • a - (t * (z.im * t)) • a) - ((z.re * t) • a + z.im • a) := by
              module
            exact hmod.trans (sub_eq_zero.mpr h1)
          exact (mul_ne_zero (neg_ne_zero.mpr hzim) (by positivity))
            ((smul_eq_zero.mp ht).resolve_right ha_ne)
        · have hb_pos : 0 < B b b := by linarith
          simp [(hW.of_self_pos hB ha_pos).eq_zero_of_nonneg_of_ortho hb_pos.le hab] at hb_pos
      have hbb_neg : B b b < 0 := by linarith
      let P : Submodule ℝ W := Submodule.span ℝ {a, b}
      have ha_memP : a ∈ P := Submodule.subset_span (Set.mem_insert a {b})
      have hb_memP : b ∈ P := Submodule.subset_span (Set.mem_insert_of_mem a rfl)
      refine hstep P (fun p hp hp0 ↦ ?_) ?_ ⟨⟨⟨a, ha_memP⟩, 0, by simp [ha_ne]⟩⟩
      · obtain ⟨c₁, c₂, rfl⟩ := Submodule.mem_span_pair.mp hp
        have hq : B (c₁ • a + c₂ • b) (c₁ • a + c₂ • b) = c₁ ^ 2 * B a a + c₂ ^ 2 * B b b := by
          simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
            hB.eq b a, hab]; ring
        rw [hq]
        rcases (by by_contra hc; push Not at hc; exact hp0 (by simp [hc.1, hc.2]) :
            c₁ ≠ 0 ∨ c₂ ≠ 0) with hc₁ | hc₂
        · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hc₁) haa_neg)
            (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c₂) hbb_neg.le)
        · exact add_neg_of_nonpos_of_neg
            (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c₁) haa_neg.le)
            (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hc₂) hbb_neg)
      · intro p hp; induction hp using Submodule.span_induction with
        | mem x hx =>
          rcases hx with rfl | rfl
          · rw [hre]; exact P.sub_mem (P.smul_mem z.re ha_memP) (P.smul_mem z.im hb_memP)
          · rw [him]; exact P.add_mem (P.smul_mem z.re hb_memP) (P.smul_mem z.im ha_memP)
        | zero => simp
        | add _ _ _ _ hx hy => rw [map_add]; exact P.add_mem hx hy
        | smul c _ _ hx => rw [map_smul]; exact P.smul_mem c hx

private lemma fitting_orth {B : BilinForm ℝ V} {f : V →ₗ[ℝ] V}
    (hf : ∀ x y, B (f x) (f y) = B x y) (d : ℕ) :
    ∀ u ∈ Module.End.genEigenspace (f : Module.End ℝ V) 1 d,
      ∀ v ∈ Module.End.genEigenrange (f : Module.End ℝ V) 1 d, B u v = 0 := by
  have hstep : ∀ (k : ℕ) (x y : V), B x (((f - 1 : Module.End ℝ V) ^ k) y) =
      (-1 : ℝ) ^ k * B (((f - 1 : Module.End ℝ V) ^ k) x) ((f ^ k) y) := fun k ↦ by
    induction k with
    | zero => simp
    | succ n ih =>
      intro x y
      have h1 : B x ((f - 1 : Module.End ℝ V) (((f - 1 : Module.End ℝ V) ^ n) y)) =
          -B ((f - 1 : Module.End ℝ V) x) (f (((f - 1 : Module.End ℝ V) ^ n) y)) := by
        simp only [LinearMap.sub_apply, one_apply_eq_self, map_sub, hf x _]; ring
      have hcomm : f (((f - 1 : Module.End ℝ V) ^ n) y) =
          ((f - 1 : Module.End ℝ V) ^ n) (f y) :=
        LinearMap.congr_fun (((Commute.refl f).sub_right (Commute.one_right f)).pow_right n) y
      rw [pow_succ', mul_apply_eq_comp, h1, hcomm, ih, ← mul_apply_eq_comp, ← pow_succ,
        ← mul_apply_eq_comp, ← pow_succ, pow_succ']; ring
  intro u hu v hv; rw [Module.End.mem_genEigenspace_nat, one_smul] at hu
  obtain ⟨w, rfl⟩ := (by rwa [Module.End.genEigenrange_nat, one_smul] at hv)
  change B u (((f - 1 : Module.End ℝ V) ^ d) w) = 0
  rw [hstep d u w, hu, map_zero, LinearMap.zero_apply, mul_zero]

private lemma exists_timelike_mem_genEigenspace_one [FiniteDimensional ℝ V]
    {B : BilinForm ℝ V} {h : V} (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm)
    {f : V →ₗ[ℝ] V} (hf : B.IsOrthochronousAt h f)
    (hspec : ∀ z : ℂ, Polynomial.aeval z f.charpoly = 0 → ‖z‖ = 1) :
    ∃ hU ∈ Module.End.genEigenspace (f : Module.End ℝ V) 1 (Module.finrank ℝ V),
      0 < B hU hU := by
  let d := Module.finrank ℝ V
  let U : Submodule ℝ V := Module.End.genEigenspace (f : Module.End ℝ V) 1 d
  let U' : Submodule ℝ V := Module.End.genEigenrange (f : Module.End ℝ V) 1 d
  have hdisj : Disjoint U' U := Module.End.generalized_eigenvec_disjoint_range_ker f 1
  have hdim : d ≤ Module.finrank ℝ U' + Module.finrank ℝ U := by
    change d ≤ Module.finrank ℝ (Module.End.genEigenrange (f : Module.End ℝ V) 1 d) +
      Module.finrank ℝ (Module.End.genEigenspace (f : Module.End ℝ V) 1 d)
    rw [Module.End.genEigenspace_nat, Module.End.genEigenrange_nat,
      LinearMap.finrank_range_add_finrank_ker]
  have hcompl : IsCompl U U' := ⟨hdisj.symm,
    codisjoint_iff.mpr (sup_comm U U' ▸ Submodule.eq_top_of_disjoint U' U hdim hdisj)⟩
  obtain ⟨hU, hhU, hU', hhU', hh_eq⟩ :=
    Submodule.mem_sup.mp (by rw [hcompl.sup_eq_top]; trivial : h ∈ U ⊔ U')
  have horth := fitting_orth hf.1 d hU hhU hU' hhU'
  refine ⟨hU, hhU, ?_⟩; by_contra! hhU_le
  have hhU'_pos : 0 < B hU' hU' := by
    linarith [hH.self_pos, (show B h h = B hU hU + B hU' hU' by
      simp only [← hh_eq, map_add, LinearMap.add_apply, hB.eq hU' hU, horth]; ring)]
  have hhhU'_pos : 0 < B h hU' := by
    rw [← hh_eq, map_add, LinearMap.add_apply, horth, zero_add]; exact hhU'_pos
  have hU'_inv : ∀ v ∈ U', f v ∈ U' := fun v hv ↦
    Module.End.map_genEigenrange_le (Submodule.mem_map_of_mem hv)
  have hfhU' := hf.mapsTo_posConeAt hH hB ⟨hhU'_pos, hhhU'_pos⟩
  have hfU'_orth : (B.restrict U').IsOrthochronousAt ⟨hU', hhU'⟩ (f.restrict hU'_inv) :=
    ⟨fun x y ↦ hf.1 x.1 y.1, hH.pairing_pos_of_pos_cone hB hhU'_pos hfhU'.1 hhhU'_pos hfhU'.2⟩
  have hunitU' : ∀ z : ℂ,
      Module.End.HasEigenvalue ((f.restrict hU'_inv).baseChange ℂ) z → ‖z‖ = 1 :=
    fun z hz ↦ by
      have hr := (Module.End.hasEigenvalue_iff_isRoot_charpoly (f.baseChange ℂ) z).mp
        (submodule_baseChange_hasEigenvalue hU'_inv hz)
      rw [Polynomial.IsRoot.def, LinearMap.charpoly_baseChange, Polynomial.eval_map,
        ← Polynomial.aeval_def] at hr
      exact hspec z hr
  obtain ⟨y, hy_mem, hy_ne⟩ := (exists_eigenvalue_one_of_norm_eq_one (Module.finrank ℝ U')
    (hasHodgeIndexAt_restrict hH hB ⟨hU', hhU'⟩ hhU'_pos) (hB.restrict U') hfU'_orth hunitU'
    rfl).exists_hasEigenvector
  have hfin_pos : 0 < d :=
    let _ : Nontrivial V := ⟨⟨h, 0, fun h0 ↦ by have := hH.self_pos; simp [h0] at this⟩⟩
    Module.finrank_pos
  have hyU : y.1 ∈ U := Module.End.eigenspace_le_genEigenspace hfin_pos
    (Module.End.mem_eigenspace_iff.mpr
      (by simpa using congr_arg Subtype.val (Module.End.mem_eigenspace_iff.mp hy_mem)))
  exact hy_ne (Subtype.ext (hcompl.disjoint.le_bot ⟨hyU, y.2⟩))

private lemma exists_ne_zero_mul_eq_zero_of_pow_eq_zero {R M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] (N : Module.End R M) :
    ∀ (d : ℕ) (y : M), (N ^ d) y = 0 → N y ≠ 0 → ∃ y₁ : M, N y₁ ≠ 0 ∧ N (N y₁) = 0
  | 0, y, h0, hy => (hy (by rw [show y = 0 from h0, map_zero])).elim
  | d + 1, y, h0, hy => by
    rw [pow_succ, mul_apply_eq_comp] at h0
    by_cases h2 : N (N y) = 0
    · exact ⟨y, hy, h2⟩
    · exact exists_ne_zero_mul_eq_zero_of_pow_eq_zero N d (N y) h0 h2

private lemma exists_fixed_isotropic_of_unit_spectrum [FiniteDimensional ℝ V]
    {B : BilinForm ℝ V} {h : V} (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm) {f : V →ₗ[ℝ] V}
    (hf : B.IsOrthochronousAt h f) (hno : ¬ ∃ k : V, 0 < B k k ∧ f k = k)
    (hspec : ∀ z : ℂ, Polynomial.aeval z f.charpoly = 0 → ‖z‖ = 1) :
    ∃ y : V, f y - y ≠ 0 ∧ B (f y - y) (f y - y) = 0 ∧ f (f y - y) = f y - y := by
  obtain ⟨hU, hhU, hhU_pos⟩ := exists_timelike_mem_genEigenspace_one hH hB hf hspec
  rw [Module.End.mem_genEigenspace_nat, one_smul] at hhU
  obtain ⟨y, hx_ne, hx0⟩ := exists_ne_zero_mul_eq_zero_of_pow_eq_zero (f - 1 : Module.End ℝ V)
    (Module.finrank ℝ V) hU hhU (fun h0 ↦ hno ⟨hU, hhU_pos, sub_eq_zero.mp h0⟩)
  have hfx : f (f y - y) = f y - y := sub_eq_zero.mp hx0
  refine ⟨y, hx_ne, ?_, hfx⟩
  have h1 : B (y + (f y - y)) (f (f y - y)) = B y (f y - y) := by
    rw [← show f y = y + (f y - y) by abel, hf.1]
  rw [hfx, map_add, LinearMap.add_apply] at h1; linarith

/-- **Eichler trichotomy**: every non-identity orthochronous Lorentzian isometry in finite
dimension is elliptic, parabolic, or loxodromic. -/
theorem HasHodgeIndexAt.trichotomy_of_isOrthochronousAt [FiniteDimensional ℝ V]
    {B : BilinForm ℝ V} {h : V} (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm)
    {f : V →ₗ[ℝ] V} (hf : B.IsOrthochronousAt h f) (hne : f ≠ LinearMap.id) :
    B.IsEllipticLorentz h f ∨ B.IsParabolicLorentz h f ∨ B.IsLoxodromicLorentz h f := by
  by_cases hspec : ∃ z : ℂ, Polynomial.aeval z f.charpoly = 0 ∧ ‖z‖ ≠ 1
  · obtain ⟨z, hz, hzn⟩ := hspec; rcases lt_or_gt_of_ne hzn with hlt | hgt
    · have hz_ne := ne_zero_of_aeval_charpoly_eq_zero (hH.separatingLeft hB) hf.1 hz
      exact Or.inr (Or.inr ((isLoxodromicLorentz_iff_exists_charpoly_one_lt_norm hH hB).mpr
        ⟨hf, z⁻¹, aeval_inv_charpoly_eq_zero (hH.separatingLeft hB) hf.1 hz,
          by rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr hz_ne)).mpr hlt⟩))
    · exact Or.inr (Or.inr ((isLoxodromicLorentz_iff_exists_charpoly_one_lt_norm hH hB).mpr
        ⟨hf, z, hz, hgt⟩))
  · push Not at hspec
    by_cases hell : ∃ k : V, 0 < B k k ∧ f k = k
    · exact Or.inl ⟨hf, hne, hell⟩
    · obtain ⟨y, hx_ne, hxx, hfx⟩ := exists_fixed_isotropic_of_unit_spectrum hH hB hf hell hspec
      exact Or.inr (Or.inl ⟨hf, hne, hell, f y - y, hx_ne, hxx, hfx⟩)

/-- Parabolicity in finite dimension iff `f ≠ id` has a unique isotropic eigenray. -/
theorem HasHodgeIndexAt.isParabolicLorentz_iff_unique_isotropic_ray [FiniteDimensional ℝ V]
    {B : BilinForm ℝ V} {h : V} (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm) {f : V →ₗ[ℝ] V} :
    B.IsParabolicLorentz h f ↔ B.IsOrthochronousAt h f ∧ f ≠ LinearMap.id ∧
      ∃ x : V, x ≠ 0 ∧ B x x = 0 ∧ (∃ a : ℝ, f x = a • x) ∧
        ∀ (c : ℝ) (z : V), B z z = 0 → f z = c • z → z ∈ Submodule.span ℝ {x} := by
  refine ⟨fun hpar ↦ ?_, ?_⟩
  · obtain ⟨x, hx_ne, hxx, -, hfx, hray⟩ := hH.exists_unique_ray_of_isParabolicLorentz hB hpar
    exact ⟨hpar.1, hpar.2.1, x, hx_ne, hxx, ⟨1, by simp [hfx]⟩,
      fun c z hzz hfz ↦ (hray c z hzz hfz).1⟩
  · rintro ⟨hf, hne, x, hx_ne, hxx, ⟨a, hfx⟩, huniq⟩
    rcases hH.trichotomy_of_isOrthochronousAt hB hf hne with hell | hpar | hlox
    · exfalso; obtain ⟨k, hk_pos, hfk⟩ := hell.2.2
      have hkx_ne : B k x ≠ 0 := (hH.of_self_pos hB hk_pos).ne_zero_of_isotropic_ne_zero hxx hx_ne
      have ha1 : a = 1 := by
        have h1 := hf.1 k x; rw [hfk, hfx, map_smul, smul_eq_mul] at h1
        exact mul_right_cancel₀ hkx_ne (by linarith)
      rw [ha1, one_smul] at hfx; let y : V := (2 * B k x) • k - B k k • x
      have hyy : B y y = 0 := by
        simp only [y, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          hB.eq x k, hxx]; ring
      obtain ⟨c, hcy⟩ := Submodule.mem_span_singleton.mp (huniq 1 y hyy (by simp [y, hfk, hfx]))
      have hxy : B x y = 2 * B k x ^ 2 := by
        simp only [y, map_sub, map_smul, smul_eq_mul, hB.eq x k, hxx]; ring
      rw [← hcy, map_smul, hxx, smul_zero] at hxy; exact hkx_ne (sq_eq_zero_iff.mp (by linarith))
    · exact hpar
    · exfalso; obtain ⟨-, r, u, v, -, -, -, huu, hvv, huv, hfu, hfv⟩ := hlox
      obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp (huniq r u huu hfu)
      obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp (huniq r⁻¹ v hvv hfv)
      exact huv (by simp [hxx])

end TrichotomyExhaustive

/-! ### Spectral, Jordan, parabolic attraction, and integral stabilizer theorems -/

section ParabolicDynamicsStabilizer

section SpectralAndOrder
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Every complex characteristic root of an elliptic Lorentzian isometry lies on the unit circle. -/
theorem HasHodgeIndexAt.norm_eq_one_of_isEllipticLorentz [FiniteDimensional ℝ V]
    {B : BilinForm ℝ V} {h : V} (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm) {f : V →ₗ[ℝ] V}
    (hell : B.IsEllipticLorentz h f) {z : ℂ} (hz : Polynomial.aeval z f.charpoly = 0) :
    ‖z‖ = 1 := hH.norm_eq_one_of_fixed_timelike hB hell.1.1 hell.2.2 hz

/-- Every complex characteristic root of a parabolic Lorentzian isometry lies on the unit circle. -/
theorem HasHodgeIndexAt.norm_eq_one_of_isParabolicLorentz [FiniteDimensional ℝ V]
    {B : BilinForm ℝ V} {h : V} (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm) {f : V →ₗ[ℝ] V}
    (hpar : B.IsParabolicLorentz h f) {z : ℂ} (hz : Polynomial.aeval z f.charpoly = 0) :
    ‖z‖ = 1 := hH.norm_eq_one_of_fixed_isotropic hB hpar.1.1 hpar.2.2.2 hz

/-- Every elliptic Lorentzian isometry in finite dimension is diagonalizable over `ℂ`. -/
theorem HasHodgeIndexAt.iSup_eigenspace_baseChange_eq_top_of_isEllipticLorentz
    [FiniteDimensional ℝ V] {B : BilinForm ℝ V} {h : V} (hH : B.HasHodgeIndexAt h)
    (hB : B.IsSymm) {f : V →ₗ[ℝ] V} (hell : B.IsEllipticLorentz h f) :
    (⨆ z : ℂ, Module.End.eigenspace (f.baseChange ℂ) z) = ⊤ :=
  hH.iSup_eigenspace_baseChange_eq_top_of_fixed_timelike hB hell.1.1 hell.2.2

/-- Every parabolic Lorentzian isometry is non-diagonalizable over `ℂ`. -/
theorem HasHodgeIndexAt.iSup_eigenspace_baseChange_ne_top_of_isParabolicLorentz
    [FiniteDimensional ℝ V] {B : BilinForm ℝ V} {h : V} (hH : B.HasHodgeIndexAt h)
    (hB : B.IsSymm) {f : V →ₗ[ℝ] V} (hpar : B.IsParabolicLorentz h f) :
    (⨆ z : ℂ, Module.End.eigenspace (f.baseChange ℂ) z) ≠ ⊤ := by
  intro htop
  obtain ⟨y, hx_ne, -, hfx⟩ := exists_fixed_isotropic_of_unit_spectrum hH hB hpar.1 hpar.2.2.1
    fun z hz ↦ hH.norm_eq_one_of_isParabolicLorentz hB hpar hz
  let T : Module.End ℂ (ℂ ⊗[ℝ] V) := f.baseChange ℂ
  let S : Submodule ℂ (ℂ ⊗[ℝ] V) := ⨆ (z : ℂ) (_ : z ≠ 1), T.eigenspace z
  have hle : (⨆ z : ℂ, T.eigenspace z) ≤ S.comap (T - 1) := iSup_le fun z v hv ↦ by
    by_cases hz : z = 1
    · simp [Submodule.mem_comap, hz, Module.End.mem_eigenspace_iff.mp hv]
    · rw [Submodule.mem_comap, LinearMap.sub_apply, Module.End.mem_eigenspace_iff.mp hv,
        one_apply_eq_self, show z • v - v = (z - 1) • v by rw [sub_smul, one_smul]]
      exact le_iSup₂ (f := fun z (_ : z ≠ 1) ↦ T.eigenspace z) z hz
        ((T.eigenspace z).smul_mem (z - 1) hv)
  have hmemS : (1 : ℂ) ⊗ₜ[ℝ] (f y - y) ∈ S := by
    have hy : (1 : ℂ) ⊗ₜ[ℝ] y ∈ S.comap (T - 1) := hle (htop ▸ Submodule.mem_top)
    simpa [Submodule.mem_comap, T, TensorProduct.tmul_sub] using hy
  have hmem1 : (1 : ℂ) ⊗ₜ[ℝ] (f y - y) ∈ T.eigenspace 1 :=
    Module.End.mem_eigenspace_iff.mpr (by simp [T, hfx])
  have h0 : (1 : ℂ) ⊗ₜ[ℝ] (f y - y) = 0 :=
    (iSupIndep_def.mp T.eigenspaces_iSupIndep 1).le_bot ⟨hmem1, hmemS⟩
  exact hx_ne (by simpa using congr_arg (TauCeti.realPart V) h0)

/-- Every positive natural power of a parabolic Lorentzian isometry is not the identity. -/
theorem HasHodgeIndexAt.pow_ne_id_of_isParabolicLorentz {B : BilinForm ℝ V} {h : V}
    (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm) {f : V →ₗ[ℝ] V}
    (hpar : B.IsParabolicLorentz h f) {m : ℕ} (hm : 0 < m) : f ^ m ≠ LinearMap.id := by
  intro hpow; let k : V := ∑ i ∈ Finset.range m, (f ^ i) h
  have hsum_cone : ∀ n : ℕ, 0 < n →
      (∑ i ∈ Finset.range n, (f ^ i) h) ∈ B.posConeAt h := by
    intro n hn; induction n with
    | zero => exact (Nat.not_lt_zero 0 hn).elim
    | succ r ih =>
      rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr
      · simpa using self_mem_posConeAt hH.self_pos
      · rw [Finset.sum_range_succ]; exact add_mem_posConeAt hH hB (ih hr)
          ((hpar.1.pow hH hB r).mapsTo_posConeAt hH hB (self_mem_posConeAt hH.self_pos))
  have hstep : f k = ∑ i ∈ Finset.range m, (f ^ (i + 1)) h := by
    simp only [k, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ', mul_apply_eq_comp]
  have htele := (Finset.sum_range_succ' (fun i ↦ (f ^ i) h) m).symm.trans
    (Finset.sum_range_succ (fun i ↦ (f ^ i) h) m)
  rw [pow_zero, one_apply_eq_self, show (f ^ m) h = h by rw [hpow]; rfl] at htele
  exact hpar.2.2.1 ⟨k, (hsum_cone m hm).1, hstep.trans (add_right_cancel htele)⟩

/-- No parabolic Lorentzian isometry has finite order. -/
theorem HasHodgeIndexAt.not_isOfFinOrder_of_isParabolicLorentz {B : BilinForm ℝ V} {h : V}
    (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm) {f : V →ₗ[ℝ] V}
    (hpar : B.IsParabolicLorentz h f) : ¬ IsOfFinOrder f := by
  rw [isOfFinOrder_iff_pow_eq_one]
  exact fun ⟨m, hm, hpow⟩ ↦ hH.pow_ne_id_of_isParabolicLorentz hB hpar hm hpow

/-- Every integral Lorentzian isometry whose real extension is elliptic has finite order. -/
theorem isOfFinOrder_of_isEllipticLorentz_int {M : Type*} [AddCommGroup M] [Module ℤ M]
    [Module.Free ℤ M] [Module.Finite ℤ M] {B : BilinForm ℤ M} (hB : B.IsSymm)
    {h : ℝ ⊗[ℤ] M} (hH : (B.baseChange ℝ).HasHodgeIndexAt h) {f : M →ₗ[ℤ] M}
    (hf : ∀ x y, B (f x) (f y) = B x y)
    (hell : (B.baseChange ℝ).IsEllipticLorentz h (f.baseChange ℝ)) : IsOfFinOrder f :=
  isOfFinOrder_of_fixed_timelike_int hB hH hf hell.2.2

/-- If the real base change of an integral symmetric bilinear form `B` satisfies
`HasHodgeIndexAt`, then `B` is left-separating. -/
theorem separatingLeft_int_of_hasHodgeIndexAt {M : Type*} [AddCommGroup M] [Module ℤ M]
    [Module.Free ℤ M] [Module.Finite ℤ M] {B : BilinForm ℤ M} (hB : B.IsSymm)
    {h : ℝ ⊗[ℤ] M} (hH : (B.baseChange ℝ).HasHodgeIndexAt h) : B.SeparatingLeft :=
  (B.nondegenerate_of_nondegenerate_baseChange ℝ (Module.Free.chooseBasis ℤ M)
    (hH.nondegenerate (isSymm_iff.mpr (IsSymm.baseChange ℝ (isSymm_iff.mp hB))))).1

/-- For a left-separating integral bilinear form, `m ↦ (1 : ℝ) ⊗ₜ[ℤ] m` is injective. -/
theorem tmul_one_int_injective {M : Type*} [AddCommGroup M] [Module ℤ M]
    {B : BilinForm ℤ M} (hsep : B.SeparatingLeft) {m n : M}
    (hmn : (1 : ℝ) ⊗ₜ[ℤ] m = (1 : ℝ) ⊗ₜ[ℤ] n) : m = n :=
  sub_eq_zero.mp <| hsep (m - n) fun z ↦ by
    have h1 : (B m z : ℝ) = B n z := by
      simpa [baseChange_tmul, Algebra.smul_def] using
        congr_arg (fun v ↦ B.baseChange ℝ v ((1 : ℝ) ⊗ₜ[ℤ] z)) hmn
    simp [map_sub, LinearMap.sub_apply, Int.cast_injective h1]

private lemma aeval_eq_eval₂_of_charpoly {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] (f : Module.End R M)
    (φ : R →+* Module.End R M) (hφ : φ = algebraMap R (Module.End R M)) :
    Polynomial.eval₂ φ f f.charpoly = 0 := by
  subst hφ
  simpa [Polynomial.aeval_def] using LinearMap.aeval_self_charpoly f

/-- Integral Lorentzian isometries with parabolic real extension fix a future integral isotropic
vector. -/
theorem exists_fixed_isotropic_int_of_isParabolicLorentz {M : Type*} [AddCommGroup M] [Module ℤ M]
    [Module.Free ℤ M] [Module.Finite ℤ M] {B : BilinForm ℤ M} (hB : B.IsSymm)
    {h : ℝ ⊗[ℤ] M} (hH : (B.baseChange ℝ).HasHodgeIndexAt h) {f : M →ₗ[ℤ] M}
    (hpar : (B.baseChange ℝ).IsParabolicLorentz h (f.baseChange ℝ)) :
    ∃ x : M, x ≠ 0 ∧ B x x = 0 ∧ f x = x ∧
      0 < B.baseChange ℝ h ((1 : ℝ) ⊗ₜ[ℤ] x) := by
  have hsep := separatingLeft_int_of_hasHodgeIndexAt hB hH
  have hBR : (B.baseChange ℝ).IsSymm := isSymm_iff.mpr (IsSymm.baseChange ℝ (isSymm_iff.mp hB))
  let fE : Module.End ℤ M := f; let k := fE.charpoly.rootMultiplicity 1
  obtain ⟨q, hpq, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    fE.charpoly fE.charpoly_monic.ne_zero 1
  have hc₀ : q.eval 1 ≠ 0 := mt Polynomial.dvd_iff_isRoot.mpr hndvd
  let N : Module.End ℤ M := fE - 1
  let ev : Polynomial ℤ →ₐ[ℤ] Module.End ℤ M := Polynomial.aeval fE
  have hev_X : ev Polynomial.X = fE := Polynomial.aeval_X fE
  have hev_C : ∀ c : ℤ, ev (Polynomial.C c) = c • 1 := fun c ↦ by
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
  let Q : Module.End ℤ M := ev q
  have hNQ_pow : N ^ k * Q = 0 := by
    have hCH : ev fE.charpoly = 0 := by
      rw [show ev fE.charpoly = Polynomial.eval₂ (algebraMap ℤ (Module.End ℤ M)) fE fE.charpoly
        from Polynomial.aeval_def fE fE.charpoly]
      exact aeval_eq_eval₂_of_charpoly fE _ (RingHom.ext_int _ _)
    rwa [hpq, map_mul, map_pow, map_sub, hev_X, hev_C 1, one_smul] at hCH
  have hNQ_ne : ∃ m : M, N (Q m) ≠ 0 := by
    by_contra! hzero
    let S : Module.End ℤ M := ev (q /ₘ (Polynomial.X - Polynomial.C 1))
    have hQ : Q = q.eval 1 • 1 + S * N := by
      dsimp only [Q, S, N]
      conv_lhs => rw [show q = Polynomial.C (q.eval 1) +
        (q /ₘ (Polynomial.X - Polynomial.C 1)) * (Polynomial.X - Polynomial.C 1) by
          rw [mul_comm, ← Polynomial.modByMonic_X_sub_C_eq_C_eval, Polynomial.modByMonic_add_div]]
      rw [map_add, map_mul, map_sub, hev_C, hev_X, hev_C 1, one_smul]
    have hQN0 : Q * N = 0 := by
      have hc : Commute (ev q) (ev (Polynomial.X - 1)) := (Commute.all q _).map ev
      have hcomm : Q * N = N * Q := by
        simpa [Q, N, map_sub, hev_X, map_one] using hc.eq
      exact hcomm.trans (LinearMap.ext hzero)
    let φ : Module.End ℤ M →+* Module.End ℝ (ℝ ⊗[ℤ] M) :=
      { toFun := LinearMap.baseChange ℝ
        map_one' := LinearMap.baseChange_one _ _
        map_mul' := fun _ _ ↦ LinearMap.baseChange_mul _ _
        map_zero' := LinearMap.baseChange_zero
        map_add' := LinearMap.baseChange_add }
    have hNR_eq : φ N = f.baseChange ℝ - 1 := by
      rw [map_sub, map_one]; rfl
    obtain ⟨w, hw_ne, -, hfw⟩ := exists_fixed_isotropic_of_unit_spectrum hH hBR hpar.1 hpar.2.2.1
      fun z hz ↦ hH.norm_eq_one_of_isParabolicLorentz hBR hpar hz
    have hNw_ne : (φ N) w ≠ 0 := by rw [hNR_eq]; exact hw_ne
    have hNw0 : (φ N) ((φ N) w) = 0 := by
      rw [hNR_eq]; exact sub_eq_zero.mpr hfw
    have h1 : (φ Q) ((φ N) w) = 0 := by
      rw [← mul_apply_eq_comp, ← map_mul, hQN0, map_zero, LinearMap.zero_apply]
    have h2 : (φ Q) ((φ N) w) = ((q.eval 1 : ℤ) : ℝ) • ((φ N) w) := by
      have hφQ := congr_arg φ hQ; rw [map_add, map_zsmul, map_one, map_mul] at hφQ
      simpa [mul_apply_eq_comp, hNw0, Int.cast_smul_eq_zsmul] using
        LinearMap.congr_fun hφQ (φ N w)
    exact hNw_ne ((smul_eq_zero.mp (h2.symm.trans h1)).resolve_left (Int.cast_ne_zero.mpr hc₀))
  obtain ⟨m, hm⟩ := hNQ_ne
  obtain ⟨y₁, hx₀_ne, hx₀_zero⟩ := exists_ne_zero_mul_eq_zero_of_pow_eq_zero N k (Q m)
    (by simpa [mul_apply_eq_comp] using LinearMap.congr_fun hNQ_pow m) hm
  let x₀ : M := N y₁; have hfx₀ : f x₀ = x₀ := sub_eq_zero.mp hx₀_zero
  have hy₁ : f y₁ = y₁ + x₀ := by change f y₁ = y₁ + (f y₁ - y₁); abel
  have hf_isom : ∀ u v : M, B (f u) (f v) = B u v := fun u v ↦ Int.cast_injective <| by
    have h1 := hpar.1.1 ((1 : ℝ) ⊗ₜ[ℤ] u) ((1 : ℝ) ⊗ₜ[ℤ] v)
    simpa only [LinearMap.baseChange_tmul, baseChange_tmul, one_mul, mul_one,
      Algebra.smul_def, eq_intCast] using h1
  have hx₀x₀ : B x₀ x₀ = 0 := by
    have h1 := (hf_isom y₁ x₀).symm
    rw [hy₁, hfx₀, map_add, LinearMap.add_apply] at h1; omega
  have hx₀R_ne : (1 : ℝ) ⊗ₜ[ℤ] x₀ ≠ 0 := fun h0 ↦
    hx₀_ne (tmul_one_int_injective hsep (by simpa using h0))
  have hx₀R_iso : B.baseChange ℝ ((1 : ℝ) ⊗ₜ[ℤ] x₀) ((1 : ℝ) ⊗ₜ[ℤ] x₀) = 0 := by
    simp [baseChange_tmul, hx₀x₀]
  rcases lt_or_gt_of_ne (hH.ne_zero_of_isotropic_ne_zero hx₀R_iso hx₀R_ne) with hlt | hgt
  · exact ⟨-x₀, neg_ne_zero.mpr hx₀_ne, by simp [hx₀x₀], by simp [hfx₀],
      by simpa [TensorProduct.tmul_neg] using neg_pos.mpr hlt⟩
  · exact ⟨x₀, hx₀_ne, hx₀x₀, hfx₀, hgt⟩

end SpectralAndOrder

section EichlerDecomposition
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Every nonzero isotropic vector `x` for a Lorentzian form has an isotropic partner `w` with
`B x w = 1`. -/
theorem exists_isotropic_partner {B : BilinForm ℝ V} {h : V} (hH : B.HasHodgeIndexAt h)
    (hB : B.IsSymm) {x : V} (hx_ne : x ≠ 0) (hxx : B x x = 0) :
    ∃ w : V, B w w = 0 ∧ B x w = 1 := by
  obtain ⟨u, hxu⟩ : ∃ u : V, B x u ≠ 0 := by
    by_contra! hzero; exact hx_ne (hH.separatingLeft hB x hzero)
  let u₁ : V := (B x u)⁻¹ • u
  have hxu₁ : B x u₁ = 1 := by simp [u₁, inv_mul_cancel₀ hxu]
  refine ⟨u₁ - (B u₁ u₁ / 2) • x, ?_, by simp [hxu₁, hxx]⟩
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    hB.eq u₁ x, hxu₁, hxx]; ring

/-- On the orthogonal complement of a hyperbolic isotropic pair `{x, w}` (`B x w = 1`), the
Lorentzian form `B` is strictly negative definite. -/
theorem neg_restrict_orthogonal_pair_pos {B : BilinForm ℝ V} {h : V}
    (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm) {x w : V} (hxx : B x x = 0) (hww : B w w = 0)
    (hxw : B x w = 1) :
    ∀ e ∈ B.orthogonal (Submodule.span ℝ {x, w}), e ≠ 0 → B e e < 0 := by
  have hHxw := hH.of_self_pos hB (k := x + w) (by
    rw [show B (x + w) (x + w) = 2 by
      simp only [map_add, LinearMap.add_apply, hB.eq w x, hxx, hww, hxw]; ring]; norm_num)
  intro e he he_ne; rw [mem_orthogonal_iff] at he
  have he_prim : e ∈ B.primitiveSubmodule (x + w) := by
    rw [mem_primitiveSubmodule_iff, map_add, LinearMap.add_apply,
      he x (Submodule.subset_span (Set.mem_insert x {w})),
      he w (Submodule.subset_span (Set.mem_insert_of_mem x rfl)), add_zero]
  exact lt_of_le_of_ne (hHxw.nonpos_of_mem he_prim)
    (fun h0 ↦ he_ne (hHxw.eq_zero_of_mem_of_norm_eq_zero he_prim h0))

/-- Orthogonal projection onto `B.orthogonal (Submodule.span ℝ {x, w})` along a hyperbolic
isotropic pair `x, w` (`B x x = 0`, `B w w = 0`, `B x w = 1`). -/
def eichlerProj {B : BilinForm ℝ V} (hB : B.IsSymm) {x w : V} (hxx : B x x = 0)
    (hww : B w w = 0) (hxw : B x w = 1) :
    V →ₗ[ℝ] B.orthogonal (Submodule.span ℝ {x, w}) where
  toFun y := ⟨y - B w y • x - B x y • w, mem_orthogonal_iff.mpr fun z hz ↦ by
    obtain ⟨c₁, c₂, rfl⟩ := Submodule.mem_span_pair.mp hz
    have h1 : B x (y - B w y • x - B x y • w) = 0 := by
      simp only [map_sub, map_smul, smul_eq_mul, hxx, hxw]; ring
    have h2 : B w (y - B w y • x - B x y • w) = 0 := by
      simp only [map_sub, map_smul, smul_eq_mul, hB.eq w x, hxw, hww]; ring
    simp [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, h1, h2]⟩
  map_add' _ _ := Subtype.ext (by simp [map_add, add_smul]; abel)
  map_smul' _ _ := Subtype.ext (by simp [map_smul]; module)

/-- Definitional evaluation of `LinearMap.BilinForm.eichlerProj` in `V`. -/
theorem coe_eichlerProj_apply_def {B : BilinForm ℝ V} (hB : B.IsSymm) {x w : V}
    (hxx : B x x = 0) (hww : B w w = 0) (hxw : B x w = 1) (y : V) :
    (eichlerProj hB hxx hww hxw y).1 = y - B w y • x - B x y • w := by rfl

@[simp, grind =] theorem coe_eichlerProj_apply {B : BilinForm ℝ V} (hB : B.IsSymm) {x w : V}
    (hxx : B x x = 0) (hww : B w w = 0) (hxw : B x w = 1) (y : V) :
    (eichlerProj hB hxx hww hxw y).1 = y - B w y • x - B x y • w := by rfl

/-- Any element of `B.orthogonal (Submodule.span ℝ {x, w})` pairs to zero with both `x` and `w`. -/
theorem orth_pair_apply_zero {B : BilinForm ℝ V} {x w : V}
    (e : B.orthogonal (Submodule.span ℝ {x, w})) : B x e.1 = 0 ∧ B w e.1 = 0 :=
  ⟨mem_orthogonal_iff.mp e.2 x (Submodule.subset_span (Set.mem_insert x {w})),
    mem_orthogonal_iff.mp e.2 w (Submodule.subset_span (Set.mem_insert_of_mem x rfl))⟩

/-- `eichlerProj` annihilates the first isotropic vector `x`. -/
@[simp] theorem eichlerProj_left {B : BilinForm ℝ V} (hB : B.IsSymm) {x w : V}
    (hxx : B x x = 0) (hww : B w w = 0) (hxw : B x w = 1) : eichlerProj hB hxx hww hxw x = 0 :=
  Subtype.ext (by simp [hxx, hB.eq w x, hxw])

/-- `eichlerProj` annihilates the second isotropic vector `w`. -/
@[simp] theorem eichlerProj_right {B : BilinForm ℝ V} (hB : B.IsSymm) {x w : V}
    (hxx : B x x = 0) (hww : B w w = 0) (hxw : B x w = 1) : eichlerProj hB hxx hww hxw w = 0 :=
  Subtype.ext (by simp [hww, hxw])

/-- `eichlerProj` restricts to the identity on `B.orthogonal (Submodule.span ℝ {x, w})`. -/
@[simp] theorem eichlerProj_coe {B : BilinForm ℝ V} (hB : B.IsSymm) {x w : V}
    (hxx : B x x = 0) (hww : B w w = 0) (hxw : B x w = 1)
    (e : B.orthogonal (Submodule.span ℝ {x, w})) : eichlerProj hB hxx hww hxw e.1 = e :=
  Subtype.ext (by simp [(orth_pair_apply_zero e).1, (orth_pair_apply_zero e).2])

/-- Decomposition of any vector `y` along `{x, w}` and `B.orthogonal (Submodule.span ℝ {x, w})`. -/
theorem eq_add_eichlerProj {B : BilinForm ℝ V} (hB : B.IsSymm) {x w : V}
    (hxx : B x x = 0) (hww : B w w = 0) (hxw : B x w = 1) (y : V) :
    y = B w y • x + B x y • w + (eichlerProj hB hxx hww hxw y).1 := by
  rw [coe_eichlerProj_apply]; abel

/-- For an isometry `f` scaling `x` by `c ≠ 0`, `eichlerProj ∘ f` preserves `B` on the orthogonal
complement of `{x, w}`. -/
theorem eichlerProj_isometry {B : BilinForm ℝ V} (hB : B.IsSymm) {x w : V}
    (hxx : B x x = 0) (hww : B w w = 0) (hxw : B x w = 1) {f : V →ₗ[ℝ] V}
    (hf : ∀ u v, B (f u) (f v) = B u v) {c : ℝ} (hc : c ≠ 0) (hfx : f x = c • x) :
    (∀ e : B.orthogonal (Submodule.span ℝ {x, w}), B x (f e.1) = 0 ∧
      (eichlerProj hB hxx hww hxw (f e.1)).1 = f e.1 - B w (f e.1) • x) ∧
    ∀ e₁ e₂ : B.orthogonal (Submodule.span ℝ {x, w}),
      B (eichlerProj hB hxx hww hxw (f e₁.1)).1 (eichlerProj hB hxx hww hxw (f e₂.1)).1 =
        B e₁.1 e₂.1 := by
  have h1 : ∀ e : B.orthogonal (Submodule.span ℝ {x, w}), B x (f e.1) = 0 := fun e ↦ by
    have h := hf x e.1
    rw [hfx, map_smul, LinearMap.smul_apply, smul_eq_mul, (orth_pair_apply_zero e).1] at h
    exact (mul_eq_zero.mp h).resolve_left hc
  have h2 : ∀ e : B.orthogonal (Submodule.span ℝ {x, w}),
      (eichlerProj hB hxx hww hxw (f e.1)).1 = f e.1 - B w (f e.1) • x := fun e ↦ by
    rw [coe_eichlerProj_apply, h1 e, zero_smul, sub_zero]
  refine ⟨fun e ↦ ⟨h1 e, h2 e⟩, fun e₁ e₂ ↦ ?_⟩
  rw [h2 e₁, h2 e₂]
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    h1 e₂, hB.eq (f e₁.1) x, h1 e₁, hxx, mul_zero, sub_zero, hf]

/-- Every loxodromic Lorentzian isometry in finite dimension is diagonalizable over `ℂ`. -/
theorem HasHodgeIndexAt.iSup_eigenspace_baseChange_eq_top_of_isLoxodromicLorentz
    [FiniteDimensional ℝ V] {B : BilinForm ℝ V} {h : V} (hH : B.HasHodgeIndexAt h)
    (hB : B.IsSymm) {f : V →ₗ[ℝ] V} (hlox : B.IsLoxodromicLorentz h f) :
    (⨆ z : ℂ, Module.End.eigenspace (f.baseChange ℂ) z) = ⊤ := by
  obtain ⟨hf, r, u, v, hr, -, -, huu, hvv, huv, hfu, hfv⟩ := hlox
  let w : V := (B u v)⁻¹ • v; have hww : B w w = 0 := by simp [w, hvv]
  have huw : B u w = 1 := by simp [w, inv_mul_cancel₀ huv]
  have hfw : f w = r⁻¹ • w := by rw [map_smul, hfv, smul_comm]
  let E := B.orthogonal (Submodule.span ℝ {u, w}); let πE := eichlerProj hB huu hww huw
  have hr0 : r ≠ 0 := by linarith
  have hE : ∀ e ∈ E, f e ∈ E := fun e he ↦ mem_orthogonal_iff.mpr fun z hz ↦ by
    obtain ⟨c₁, c₂, rfl⟩ := Submodule.mem_span_pair.mp hz
    have h1 := ((eichlerProj_isometry hB huu hww huw hf.1 hr0 hfu).1 ⟨e, he⟩).1
    have h2 : B w (f e) = 0 := by
      rw [show w = r • f w by rw [hfw, smul_inv_smul₀ hr0], map_smul, LinearMap.smul_apply,
        hf.1, (orth_pair_apply_zero ⟨e, he⟩).2, smul_zero]
    simp [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, h1, h2]
  let fE := f.restrict hE; let P : BilinForm ℝ E := -B.restrict E
  have hP_pos : P.toQuadraticMap.PosDef := fun e he ↦ by
    simpa [P] using neg_restrict_orthogonal_pair_pos hH hB huu hww huw e.1 e.2
      (fun h0 ↦ he (Subtype.ext h0))
  have hE_top : (⨆ z : ℂ, Module.End.eigenspace (fE.baseChange ℂ) z) = ⊤ :=
    posDef_iSup_eigenspace_baseChange_eq_top (P := P) ⟨fun a b ↦ by simp [P, hB.eq a.1 b.1]⟩
      hP_pos fun a b ↦ by change -B (f a.1) (f b.1) = -B a.1 b.1; rw [hf.1]
  let ι := E.subtype.baseChange ℂ
  have hcomm : (f.baseChange ℂ).comp ι = ι.comp (fE.baseChange ℂ) :=
    LinearMap.restrictScalars_injective ℝ <| TensorProduct.ext' fun _ _ ↦ rfl
  have hι_le : (⨆ z : ℂ, Module.End.eigenspace (fE.baseChange ℂ) z) ≤
      (⨆ z : ℂ, Module.End.eigenspace (f.baseChange ℂ) z).comap ι :=
    iSup_le fun z q hq ↦ Submodule.mem_iSup_of_mem z <| Module.End.mem_eigenspace_iff.mpr <| by
      rw [← LinearMap.comp_apply, hcomm, LinearMap.comp_apply,
        Module.End.mem_eigenspace_iff.mp hq, map_smul]
  have hmem : ∀ t : ℂ ⊗[ℝ] V, t ∈ ⨆ z : ℂ, Module.End.eigenspace (f.baseChange ℂ) z := by
    intro t; induction t using TensorProduct.inductionOn with
    | add _ _ hx hy => exact Submodule.add_mem _ hx hy
    | tmul c y =>
      have htmul : c ⊗ₜ[ℝ] y =
          (B w y • c) ⊗ₜ[ℝ] u + (B u y • c) ⊗ₜ[ℝ] w + ι (c ⊗ₜ[ℝ] πE y) := by
        conv_lhs => rw [eq_add_eichlerProj hB huu hww huw y]
        simp only [ι, TensorProduct.tmul_add, LinearMap.baseChange_tmul, Submodule.coe_subtype,
          ← TensorProduct.smul_tmul]; rfl
      rw [htmul]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_)
        (hι_le (by rw [hE_top]; trivial : c ⊗ₜ[ℝ] πE y ∈ _))
      · exact Submodule.mem_iSup_of_mem (r : ℂ) <| Module.End.mem_eigenspace_iff.mpr <| by
          rw [LinearMap.baseChange_tmul, hfu, ← TensorProduct.smul_tmul, Complex.real_smul,
            ← smul_eq_mul, ← TensorProduct.smul_tmul']
      · refine Submodule.mem_iSup_of_mem ((r⁻¹ : ℝ) : ℂ) ?_
        exact Module.End.mem_eigenspace_iff.mpr <| by
          rw [LinearMap.baseChange_tmul, hfw, ← TensorProduct.smul_tmul, Complex.real_smul,
            ← smul_eq_mul, ← TensorProduct.smul_tmul']
  exact eq_top_iff.mpr fun t _ ↦ hmem t

end EichlerDecomposition

end ParabolicDynamicsStabilizer

end LinearMap.BilinForm
