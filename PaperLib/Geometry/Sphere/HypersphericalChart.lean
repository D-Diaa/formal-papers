module

public import PaperLib.Analysis.Sobolev.SpherePoincare
public import PaperLib.Geometry.Riemannian.SphereLaplacian
public import PaperLib.Geometry.Sphere.ColatitudeChart
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Hyperspherical Coordinates, Orthonormal Frame, and Laplacian on Spheres

This module develops hyperspherical coordinates `(r, θ) ∈ ℝ × (Fin d → ℝ)` on `ℝ^{d+1}` and
the unit `d`-sphere `S^d ⊂ ℝ^{d+1}` (`EuclideanSpace ℝ (Fin (d + 1))`) for arbitrary `d : ℕ`.

We define the angular scale products `η_i(θ) = ∏_{k > i} sin θ_k`, scale factors `h_{i+1} = r η_i`,
volume density `r^d ∏_{k : Fin d} sin^k θ_k`, and the globally smooth recursive unit radial field
`hypersphericalUnitDir` and angular frame vectors `hypersphericalThetaVec` without dividing by `r`
or `η_i`. We build the orthonormal frame `hypersphericalFrame`, diagonal metric tensor and Jacobian
determinant, gradient and tangential-gradient expansions, mixed radial-angular Hessian identity,
and metric/spherical Laplacians bridged to `TauCeti.Manifold.laplaceBeltrami`, Euclidean `Δ`,
`Geometry.Sphere.ColatitudeChart` (`d = 2`), and the `S³` harmonic witness.

## Main declarations

* `Geometry.Sphere.hypersphericalEta`, `Geometry.Sphere.hypersphericalScale`,
  `Geometry.Sphere.hypersphericalVolumeDensity`,
  `Geometry.Sphere.hypersphericalVolumeDensity_eq_mul_prod_eta`: scale factors and volume density.
* `Geometry.Sphere.hypersphericalUnitDir`, `Geometry.Sphere.hypersphericalMap`,
  `Geometry.Sphere.hypersphericalThetaVec`, `Geometry.Sphere.hypersphericalFrame`: smooth recursive
  coordinate chart and everywhere-orthonormal basis of `EuclideanSpace ℝ (Fin (d + 1))`.
* `Geometry.Sphere.hypersphericalCoordBasis`, `Geometry.Sphere.hypersphericalMetricTensor`,
  `Geometry.Sphere.hypersphericalInvMetricTensor`,
  `Geometry.Sphere.abs_det_fderiv_hypersphericalMap`: coordinate derivatives, metric, and Jacobian.
* `Geometry.Sphere.gradient_eq_hyperspherical`,
  `Geometry.Sphere.tangentialGrad_hypersphericalUnitDir`,
  `Geometry.Sphere.sum_inv_eta_sq_mul_deriv_eq_inner_tangentialGrad`,
  `Geometry.Sphere.inv_r_sum_inv_eta_sq_mul_deriv_deriv_radius`: gradient, tangential gradient,
  and mixed radial-angular Hessian identities.
* `Geometry.Sphere.hypersphericalSphereLaplacian`, `Geometry.Sphere.hypersphericalMetricLaplacian`,
  `Geometry.Sphere.hypersphericalMetricLaplacian_eq_radial_add_sphere`,
  `Geometry.Sphere.hypersphericalSphereLaplacian_comp_unitDir_eq_laplaceBeltrami`,
  `Geometry.Sphere.hypersphericalMetricLaplacian_comp_eq_laplacian`: Laplacians and bridges.
* `Geometry.Sphere.hypersphericalUnitDir_two_eq_colatUnitRadial`,
  `Geometry.Sphere.hypersphericalSphereLaplacian_two_eq_colatLaplacian`,
  `Geometry.Sphere.hypersphericalSphereLaplacian_three_harmonic`: `d = 2` bridge and `S³` witness.
-/

@[expose] public section

open scoped EuclideanSpace Gradient InnerProductSpace Laplacian Manifold Matrix

namespace Geometry.Sphere

/-! ### 1. Scale Factors and Volume Element -/

/-- Angular scale product `η_i(θ) = ∏_{k > i} sin (θ k)` for `i : Fin d`. -/
noncomputable def hypersphericalEta (d : ℕ) (θ : Fin d → ℝ) (i : Fin d) : ℝ :=
  ∏ k ∈ Finset.Ioi i, Real.sin (θ k)

theorem hypersphericalEta_def (d : ℕ) (θ : Fin d → ℝ) (i : Fin d) :
    hypersphericalEta d θ i = ∏ k ∈ Finset.Ioi i, Real.sin (θ k) := rfl

@[simp, grind =]
theorem hypersphericalEta_last (d : ℕ) (θ : Fin (d + 1) → ℝ) :
    hypersphericalEta (d + 1) θ (Fin.last d) = 1 := by
  have hempty : Finset.Ioi (Fin.last d) = ∅ := by ext k; simp [Fin.le_last k]
  rw [hypersphericalEta_def, hempty, Finset.prod_empty]

theorem hypersphericalEta_castSucc (d : ℕ) (θ : Fin (d + 1) → ℝ) (i : Fin d) :
    hypersphericalEta (d + 1) θ i.castSucc =
      Real.sin (θ (Fin.last d)) * hypersphericalEta d (θ ∘ Fin.castSucc) i := by
  rw [hypersphericalEta_def, hypersphericalEta_def]
  rw [← Finset.mul_prod_erase _ _ (by simp [Fin.castSucc_lt_last] : Fin.last d ∈ _)]
  congr 1; symm
  refine Finset.prod_bij (fun m _ ↦ m.castSucc)
    (fun m hm ↦ Finset.mem_erase.mpr ⟨(Fin.castSucc_lt_last m).ne,
      Finset.mem_Ioi.mpr (Fin.castSucc_lt_castSucc_iff.mpr (Finset.mem_Ioi.mp hm))⟩)
    (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)
    (fun k hk ↦ by
      rcases Finset.mem_erase.mp hk with ⟨hne, hgt⟩
      obtain ⟨m, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
      exact ⟨m, Finset.mem_Ioi.mpr (Fin.castSucc_lt_castSucc_iff.mp (Finset.mem_Ioi.mp hgt)), rfl⟩)
    (fun _ _ ↦ rfl)

@[simp, grind =]
theorem hypersphericalEta_update_self (d : ℕ) (θ : Fin d → ℝ) (i : Fin d) (t : ℝ) :
    hypersphericalEta d (Function.update θ i t) i = hypersphericalEta d θ i := by
  rw [hypersphericalEta_def, hypersphericalEta_def]
  exact Finset.prod_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.mem_Ioi.mp hk).ne']

theorem hypersphericalEta_ne_zero {d : ℕ} {θ : Fin d → ℝ}
    (hsin : ∀ k : Fin d, 0 < (k : ℕ) → Real.sin (θ k) ≠ 0) (i : Fin d) :
    hypersphericalEta d θ i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun k hk ↦
    hsin k (lt_of_le_of_lt (Nat.zero_le (i : ℕ)) (Fin.lt_def.mp (Finset.mem_Ioi.mp hk)))

theorem hypersphericalEta_ne_zero_iff {d : ℕ} {θ : Fin (d + 1) → ℝ} :
    (∀ i : Fin (d + 1), hypersphericalEta (d + 1) θ i ≠ 0) ↔
      ∀ k : Fin (d + 1), 0 < (k : ℕ) → Real.sin (θ k) ≠ 0 :=
  ⟨fun hη k hk ↦ Finset.prod_ne_zero_iff.mp (hη 0) k (Finset.mem_Ioi.mpr (Fin.mk_lt_mk.mpr hk)),
    fun hsin i ↦ hypersphericalEta_ne_zero hsin i⟩

theorem hypersphericalEta_pos_of_sin_pos {d : ℕ} {θ : Fin d → ℝ}
    (hsin : ∀ k : Fin d, 0 < (k : ℕ) → 0 < Real.sin (θ k)) (i : Fin d) :
    0 < hypersphericalEta d θ i :=
  Finset.prod_pos fun k hk ↦
    hsin k (lt_of_le_of_lt (Nat.zero_le (i : ℕ)) (Fin.lt_def.mp (Finset.mem_Ioi.mp hk)))

theorem hypersphericalEta_pos {d : ℕ} {θ : Fin d → ℝ}
    (hθ : ∀ k : Fin d, 0 < (k : ℕ) → θ k ∈ Set.Ioo 0 Real.pi) (i : Fin d) :
    0 < hypersphericalEta d θ i :=
  hypersphericalEta_pos_of_sin_pos
    (fun k hk ↦ Real.sin_pos_of_pos_of_lt_pi (hθ k hk).1 (hθ k hk).2) i

theorem contDiff_hypersphericalEta (d : ℕ) (i : Fin d) :
    ContDiff ℝ ⊤ (fun θ : Fin d → ℝ ↦ hypersphericalEta d θ i) :=
  contDiff_prod fun k _ ↦ Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ ↦ ℝ) k)

/-- Metric scale factor `h_{i+1}(r, θ) = r * η_i(θ)` for `i : Fin d`. -/
noncomputable def hypersphericalScale (d : ℕ) (r : ℝ) (θ : Fin d → ℝ) (i : Fin d) : ℝ :=
  r * hypersphericalEta d θ i

theorem hypersphericalScale_def (d : ℕ) (r : ℝ) (θ : Fin d → ℝ) (i : Fin d) :
    hypersphericalScale d r θ i = r * hypersphericalEta d θ i := rfl

@[simp, grind =]
theorem hypersphericalScale_last (d : ℕ) (r : ℝ) (θ : Fin (d + 1) → ℝ) :
    hypersphericalScale (d + 1) r θ (Fin.last d) = r := by
  rw [hypersphericalScale_def, hypersphericalEta_last, mul_one]

theorem hypersphericalScale_castSucc (d : ℕ) (r : ℝ) (θ : Fin (d + 1) → ℝ) (i : Fin d) :
    hypersphericalScale (d + 1) r θ i.castSucc =
      Real.sin (θ (Fin.last d)) * hypersphericalScale d r (θ ∘ Fin.castSucc) i := by
  rw [hypersphericalScale_def, hypersphericalEta_castSucc, hypersphericalScale_def]; ring

@[simp, grind =]
theorem hypersphericalScale_update_self (d : ℕ) (r : ℝ) (θ : Fin d → ℝ) (i : Fin d) (t : ℝ) :
    hypersphericalScale d r (Function.update θ i t) i = hypersphericalScale d r θ i := by
  rw [hypersphericalScale_def, hypersphericalEta_update_self, hypersphericalScale_def]

theorem hypersphericalScale_ne_zero {d : ℕ} {r : ℝ} {θ : Fin d → ℝ} (hr : r ≠ 0)
    (hsin : ∀ k : Fin d, 0 < (k : ℕ) → Real.sin (θ k) ≠ 0) (i : Fin d) :
    hypersphericalScale d r θ i ≠ 0 :=
  mul_ne_zero hr (hypersphericalEta_ne_zero hsin i)

theorem hypersphericalScale_pos {d : ℕ} {r : ℝ} {θ : Fin d → ℝ} (hr : 0 < r)
    (hθ : ∀ k : Fin d, 0 < (k : ℕ) → θ k ∈ Set.Ioo 0 Real.pi) (i : Fin d) :
    0 < hypersphericalScale d r θ i :=
  mul_pos hr (hypersphericalEta_pos hθ i)

theorem contDiff_hypersphericalScale (d : ℕ) (i : Fin d) :
    ContDiff ℝ ⊤ (fun p : ℝ × (Fin d → ℝ) ↦ hypersphericalScale d p.1 p.2 i) :=
  contDiff_fst.mul ((contDiff_hypersphericalEta d i).comp contDiff_snd)

/-- Hyperspherical Jacobian / volume density `r^d ∏_{k : Fin d} sin^k (θ k)`. -/
noncomputable def hypersphericalVolumeDensity (d : ℕ) (r : ℝ) (θ : Fin d → ℝ) : ℝ :=
  r ^ d * ∏ k : Fin d, Real.sin (θ k) ^ (k : ℕ)

theorem hypersphericalVolumeDensity_def (d : ℕ) (r : ℝ) (θ : Fin d → ℝ) :
    hypersphericalVolumeDensity d r θ = r ^ d * ∏ k : Fin d, Real.sin (θ k) ^ (k : ℕ) := rfl

@[simp, grind =]
theorem hypersphericalVolumeDensity_zero (r : ℝ) (θ : Fin 0 → ℝ) :
    hypersphericalVolumeDensity 0 r θ = 1 := by simp [hypersphericalVolumeDensity_def]

theorem hypersphericalVolumeDensity_succ (d : ℕ) (r : ℝ) (θ : Fin (d + 1) → ℝ) :
    hypersphericalVolumeDensity (d + 1) r θ =
      r * Real.sin (θ (Fin.last d)) ^ d * hypersphericalVolumeDensity d r (θ ∘ Fin.castSucc) := by
  simp only [hypersphericalVolumeDensity_def, Fin.prod_univ_castSucc, Fin.val_castSucc,
    Fin.val_last, pow_succ, Function.comp_apply]; ring

/-- Volume density expressed via scale products: `r^d ∏_{k} sin^k θ_k = r^d ∏_i η_i`. -/
theorem hypersphericalVolumeDensity_eq_mul_prod_eta :
    ∀ (d : ℕ) (r : ℝ) (θ : Fin d → ℝ),
      hypersphericalVolumeDensity d r θ = r ^ d * ∏ i : Fin d, hypersphericalEta d θ i
  | 0, r, θ => by simp
  | d + 1, r, θ => by
      rw [hypersphericalVolumeDensity_succ, hypersphericalVolumeDensity_eq_mul_prod_eta d,
        Fin.prod_univ_castSucc, hypersphericalEta_last, mul_one]
      simp_rw [hypersphericalEta_castSucc, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      rw [pow_succ]; ring

/-- Volume density equals the product of all angular scale factors `∏ i, h_{i+1}`. -/
theorem hypersphericalVolumeDensity_eq_prod_scale (d : ℕ) (r : ℝ) (θ : Fin d → ℝ) :
    hypersphericalVolumeDensity d r θ = ∏ i : Fin d, hypersphericalScale d r θ i := by
  rw [hypersphericalVolumeDensity_eq_mul_prod_eta]
  simp only [hypersphericalScale_def, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

theorem hypersphericalVolumeDensity_ne_zero {d : ℕ} {r : ℝ} {θ : Fin d → ℝ} (hr : r ≠ 0)
    (hsin : ∀ k : Fin d, 0 < (k : ℕ) → Real.sin (θ k) ≠ 0) :
    hypersphericalVolumeDensity d r θ ≠ 0 := by
  rw [hypersphericalVolumeDensity_eq_prod_scale, Finset.prod_ne_zero_iff]
  exact fun i _ ↦ hypersphericalScale_ne_zero hr hsin i

theorem hypersphericalVolumeDensity_pos {d : ℕ} {r : ℝ} {θ : Fin d → ℝ} (hr : 0 < r)
    (hθ : ∀ k : Fin d, 0 < (k : ℕ) → θ k ∈ Set.Ioo 0 Real.pi) :
    0 < hypersphericalVolumeDensity d r θ := by
  rw [hypersphericalVolumeDensity_eq_prod_scale]
  exact Finset.prod_pos fun i _ ↦ hypersphericalScale_pos hr hθ i

/-! ### 2. Recursive Smooth Orthonormal Frame and Coordinate Chart -/

/-- Recursive outward radial unit vector `e_r(θ) ∈ S^d ⊂ EuclideanSpace ℝ (Fin (d + 1))`. -/
noncomputable def hypersphericalUnitDir :
    (d : ℕ) → (Fin d → ℝ) → EuclideanSpace ℝ (Fin (d + 1))
  | 0, _ => EuclideanSpace.single 0 1
  | 1, θ => WithLp.toLp 2 ![Real.cos (θ 0), Real.sin (θ 0)]
  | d + 2, θ =>
      WithLp.toLp 2 (Fin.snoc
        (Real.sin (θ (Fin.last (d + 1))) •
          (hypersphericalUnitDir (d + 1) (θ ∘ Fin.castSucc)).ofLp)
        (Real.cos (θ (Fin.last (d + 1)))))

@[simp, grind =]
theorem hypersphericalUnitDir_zero (θ : Fin 0 → ℝ) :
    hypersphericalUnitDir 0 θ = EuclideanSpace.single 0 1 := rfl

@[simp, grind =]
theorem hypersphericalUnitDir_one (θ : Fin 1 → ℝ) :
    hypersphericalUnitDir 1 θ = WithLp.toLp 2 ![Real.cos (θ 0), Real.sin (θ 0)] := rfl

theorem hypersphericalUnitDir_add_two (d : ℕ) (θ : Fin (d + 2) → ℝ) :
    hypersphericalUnitDir (d + 2) θ =
      WithLp.toLp 2 (Fin.snoc
        (Real.sin (θ (Fin.last (d + 1))) •
          (hypersphericalUnitDir (d + 1) (θ ∘ Fin.castSucc)).ofLp)
        (Real.cos (θ (Fin.last (d + 1))))) := rfl

/-- Hyperspherical coordinate map `Φ(r, θ) = r • e_r(θ) ∈ EuclideanSpace ℝ (Fin (d + 1))`. -/
noncomputable def hypersphericalMap (d : ℕ) (r : ℝ) (θ : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  r • hypersphericalUnitDir d θ

theorem hypersphericalMap_def (d : ℕ) (r : ℝ) (θ : Fin d → ℝ) :
    hypersphericalMap d r θ = r • hypersphericalUnitDir d θ := rfl

@[simp, grind =]
theorem hypersphericalMap_one (d : ℕ) (θ : Fin d → ℝ) :
    hypersphericalMap d 1 θ = hypersphericalUnitDir d θ := by rw [hypersphericalMap_def, one_smul]

/-- Recursive angular unit tangent vectors `e_{θ_i}(θ) ∈ EuclideanSpace ℝ (Fin (d + 1))`. -/
noncomputable def hypersphericalThetaVec :
    (d : ℕ) → (Fin d → ℝ) → Fin d → EuclideanSpace ℝ (Fin (d + 1))
  | 0, _, i => i.elim0
  | 1, θ, _ => WithLp.toLp 2 ![-(Real.sin (θ 0)), Real.cos (θ 0)]
  | d + 2, θ, i =>
      i.lastCases
        (WithLp.toLp 2 (Fin.snoc
          (Real.cos (θ (Fin.last (d + 1))) •
            (hypersphericalUnitDir (d + 1) (θ ∘ Fin.castSucc)).ofLp)
          (-(Real.sin (θ (Fin.last (d + 1)))))))
        (fun j ↦ WithLp.toLp 2
          (Fin.snoc (hypersphericalThetaVec (d + 1) (θ ∘ Fin.castSucc) j).ofLp 0))

@[simp, grind =]
theorem hypersphericalThetaVec_one (θ : Fin 1 → ℝ) (i : Fin 1) :
    hypersphericalThetaVec 1 θ i = WithLp.toLp 2 ![-(Real.sin (θ 0)), Real.cos (θ 0)] := rfl

@[simp, grind =]
theorem hypersphericalThetaVec_add_two_last (d : ℕ) (θ : Fin (d + 2) → ℝ) :
    hypersphericalThetaVec (d + 2) θ (Fin.last (d + 1)) =
      WithLp.toLp 2 (Fin.snoc
        (Real.cos (θ (Fin.last (d + 1))) •
          (hypersphericalUnitDir (d + 1) (θ ∘ Fin.castSucc)).ofLp)
        (-(Real.sin (θ (Fin.last (d + 1)))))) := by simp [hypersphericalThetaVec]

@[simp, grind =]
theorem hypersphericalThetaVec_add_two_castSucc (d : ℕ) (θ : Fin (d + 2) → ℝ)
    (j : Fin (d + 1)) :
    hypersphericalThetaVec (d + 2) θ j.castSucc =
      WithLp.toLp 2 (Fin.snoc (hypersphericalThetaVec (d + 1) (θ ∘ Fin.castSucc) j).ofLp 0) := by
  simp [hypersphericalThetaVec]

/-- Component `0` of `hypersphericalUnitDir (d + 1) θ` equals `cos (θ 0) * η_0(θ)`. -/
theorem hypersphericalUnitDir_zero_apply :
    ∀ (d : ℕ) (θ : Fin (d + 1) → ℝ),
      hypersphericalUnitDir (d + 1) θ 0 = Real.cos (θ 0) * hypersphericalEta (d + 1) θ 0
  | 0, θ => by
      rw [hypersphericalUnitDir_one, show (0 : Fin 1) = Fin.last 0 from rfl, hypersphericalEta_last]
      simp
  | d + 1, θ => by
      have ih := hypersphericalUnitDir_zero_apply d (θ ∘ Fin.castSucc)
      rw [hypersphericalUnitDir_add_two,
        show (0 : Fin (d + 3)) = (0 : Fin (d + 2)).castSucc from rfl,
        PiLp.toLp_apply, Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul]
      change Real.sin (θ (Fin.last (d + 1))) *
        hypersphericalUnitDir (d + 1) (θ ∘ Fin.castSucc) 0 = _
      rw [ih, show (0 : Fin (d + 2)) = (0 : Fin (d + 1)).castSucc from rfl,
        hypersphericalEta_castSucc]; simp only [Function.comp_apply, Fin.castSucc_zero]; ring

/-- Component `1` of `hypersphericalUnitDir (d + 1) θ` equals `sin (θ 0) * η_0(θ)`. -/
theorem hypersphericalUnitDir_one_apply :
    ∀ (d : ℕ) (θ : Fin (d + 1) → ℝ),
      hypersphericalUnitDir (d + 1) θ 1 = Real.sin (θ 0) * hypersphericalEta (d + 1) θ 0
  | 0, θ => by
      rw [hypersphericalUnitDir_one, show (0 : Fin 1) = Fin.last 0 from rfl, hypersphericalEta_last]
      simp
  | d + 1, θ => by
      have ih := hypersphericalUnitDir_one_apply d (θ ∘ Fin.castSucc)
      rw [hypersphericalUnitDir_add_two,
        show (1 : Fin (d + 3)) = (1 : Fin (d + 2)).castSucc from rfl,
        PiLp.toLp_apply, Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul]
      change Real.sin (θ (Fin.last (d + 1))) *
        hypersphericalUnitDir (d + 1) (θ ∘ Fin.castSucc) 1 = _
      rw [ih, show (0 : Fin (d + 2)) = (0 : Fin (d + 1)).castSucc from rfl,
        hypersphericalEta_castSucc]; simp only [Function.comp_apply, Fin.castSucc_zero]; ring

/-- Component `k + 1` (`1 ≤ k < d + 1`) of `hypersphericalUnitDir (d + 1) θ` equals
`cos (θ k) * η_k(θ)`. -/
theorem hypersphericalUnitDir_succ_apply :
    ∀ (d : ℕ) (θ : Fin (d + 1) → ℝ) {k : Fin (d + 1)}, 0 < (k : ℕ) →
      hypersphericalUnitDir (d + 1) θ k.succ = Real.cos (θ k) * hypersphericalEta (d + 1) θ k
  | 0, _, k, hk => by omega
  | d + 1, θ, k, hk => Fin.lastCases
      (fun _ ↦ by
        rw [Fin.succ_last, hypersphericalUnitDir_add_two, hypersphericalEta_last, mul_one,
          PiLp.toLp_apply, Fin.snoc_last])
      (fun j hj ↦ by
        have ih := hypersphericalUnitDir_succ_apply d (θ ∘ Fin.castSucc) (k := j) hj
        rw [hypersphericalUnitDir_add_two, show (j.castSucc).succ = j.succ.castSucc from rfl,
          PiLp.toLp_apply, Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul]
        change Real.sin (θ (Fin.last (d + 1))) *
          hypersphericalUnitDir (d + 1) (θ ∘ Fin.castSucc) j.succ = _
        rw [ih, hypersphericalEta_castSucc]; simp only [Function.comp_apply]; ring)
      k hk

theorem hypersphericalUnitDir_add_one_apply {d k : ℕ} (θ : Fin d → ℝ) (hk₁ : 1 ≤ k)
    (hkd : k < d) :
    hypersphericalUnitDir d θ ⟨k + 1, by omega⟩ =
      Real.cos (θ ⟨k, hkd⟩) * hypersphericalEta d θ ⟨k, hkd⟩ := by
  cases d with
  | zero => omega
  | succ m => exact hypersphericalUnitDir_succ_apply m θ (k := ⟨k, hkd⟩) hk₁

private lemma contDiff_toLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {f : E → Fin n → ℝ} (h : ∀ j, ContDiff ℝ ⊤ (fun x ↦ f x j)) :
    ContDiff ℝ ⊤ (fun x ↦ (WithLp.toLp 2 (f x) : EuclideanSpace ℝ (Fin n))) := by
  have he : ⇑(EuclideanSpace.equiv (Fin n) ℝ).symm = WithLp.toLp 2 := rfl
  exact ((EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff).comp (contDiff_pi.mpr h)

private lemma contDiff_ofLp_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {g : E → EuclideanSpace ℝ (Fin n)} (hg : ContDiff ℝ ⊤ g) (j : Fin n) :
    ContDiff ℝ ⊤ (fun x ↦ (g x).ofLp j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hg

private lemma hasDerivAt_toLp {n : ℕ} {f : ℝ → Fin n → ℝ} {f' : Fin n → ℝ} {t : ℝ}
    (h : ∀ j, HasDerivAt (fun s ↦ f s j) (f' j) t) :
    HasDerivAt (F := EuclideanSpace ℝ (Fin n))
      (fun s ↦ WithLp.toLp 2 (f s)) (WithLp.toLp 2 f') t :=
  (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) (E := fun _ : Fin n ↦ ℝ) 2 (f t)).comp_hasDerivAt t
    (hasDerivAt_pi.mpr h)

private lemma contDiff_comp_castSucc {d : ℕ} :
    ContDiff ℝ ⊤ (fun θ : Fin (d + 1) → ℝ ↦ θ ∘ Fin.castSucc) :=
  contDiff_pi.mpr fun k ↦ contDiff_apply ℝ (fun _ : Fin (d + 1) ↦ ℝ) k.castSucc

theorem contDiff_hypersphericalUnitDir :
    ∀ d : ℕ, ContDiff ℝ ⊤ (hypersphericalUnitDir d)
  | 0 => contDiff_const
  | 1 => contDiff_toLp fun j ↦ by
      fin_cases j
      · exact Real.contDiff_cos.comp (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0)
      · exact Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0)
  | d + 2 => by
      have hsub :=
        (contDiff_hypersphericalUnitDir (d + 1)).comp (contDiff_comp_castSucc (d := d + 1))
      refine contDiff_toLp fun j ↦ Fin.lastCases ?_ (fun k ↦ ?_) j
      · simp only [Fin.snoc_last]
        exact Real.contDiff_cos.comp (contDiff_apply ℝ (fun _ : Fin (d + 2) ↦ ℝ) (Fin.last (d + 1)))
      · simp only [Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul]
        exact (Real.contDiff_sin.comp
          (contDiff_apply ℝ (fun _ : Fin (d + 2) ↦ ℝ) (Fin.last (d + 1)))).mul
          (contDiff_ofLp_apply hsub k)

theorem contDiff_hypersphericalThetaVec :
    ∀ (d : ℕ) (i : Fin d), ContDiff ℝ ⊤ (fun θ : Fin d → ℝ ↦ hypersphericalThetaVec d θ i)
  | 0, i => i.elim0
  | 1, _ => contDiff_toLp fun j ↦ by
      fin_cases j
      · exact (Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0)).neg
      · exact Real.contDiff_cos.comp (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0)
  | d + 2, i => Fin.lastCases
      (by
        simp only [hypersphericalThetaVec_add_two_last]
        have hsub := (contDiff_hypersphericalUnitDir (d + 1)).comp
          (contDiff_comp_castSucc (d := d + 1))
        refine contDiff_toLp fun j ↦ Fin.lastCases ?_ (fun k ↦ ?_) j
        · simp only [Fin.snoc_last]
          exact (Real.contDiff_sin.comp
            (contDiff_apply ℝ (fun _ : Fin (d + 2) ↦ ℝ) (Fin.last (d + 1)))).neg
        · simp only [Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul]
          exact (Real.contDiff_cos.comp
            (contDiff_apply ℝ (fun _ : Fin (d + 2) ↦ ℝ) (Fin.last (d + 1)))).mul
            (contDiff_ofLp_apply hsub k))
      (fun m ↦ by
        simp only [hypersphericalThetaVec_add_two_castSucc]
        have hsub := (contDiff_hypersphericalThetaVec (d + 1) m).comp
          (contDiff_comp_castSucc (d := d + 1))
        refine contDiff_toLp fun j ↦ Fin.lastCases
          (by simp only [Fin.snoc_last]; exact contDiff_const)
          (fun k ↦ by
            simp only [Fin.snoc_castSucc]
            exact contDiff_ofLp_apply hsub k) j)
      i

theorem contDiff_hypersphericalMap (d : ℕ) :
    ContDiff ℝ ⊤ (fun p : ℝ × (Fin d → ℝ) ↦ hypersphericalMap d p.1 p.2) :=
  contDiff_fst.smul ((contDiff_hypersphericalUnitDir d).comp contDiff_snd)

private lemma inner_toLp_snoc {n : ℕ} (a c : Fin n → ℝ) (b e : ℝ) :
    ⟪(WithLp.toLp 2 (Fin.snoc a b) : EuclideanSpace ℝ (Fin (n + 1))),
        (WithLp.toLp 2 (Fin.snoc c e) : EuclideanSpace ℝ (Fin (n + 1)))⟫_ℝ =
      ⟪(WithLp.toLp 2 a : EuclideanSpace ℝ (Fin n)),
        (WithLp.toLp 2 c : EuclideanSpace ℝ (Fin n))⟫_ℝ + b * e := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]; ring_nf

private lemma toLp_smul_ofLp {n : ℕ} (c : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    WithLp.toLp 2 (c • u.ofLp) = c • u := rfl

@[grind =]
theorem inner_hypersphericalUnitDir_self :
    ∀ (d : ℕ) (θ : Fin d → ℝ),
      ⟪hypersphericalUnitDir d θ, hypersphericalUnitDir d θ⟫_ℝ = 1
  | 0, _ => by simp [hypersphericalUnitDir_zero]
  | 1, θ => by
      rw [hypersphericalUnitDir_one, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
      linear_combination Real.cos_sq_add_sin_sq (θ 0)
  | d + 2, θ => by
      rw [hypersphericalUnitDir_add_two, inner_toLp_snoc, toLp_smul_ofLp, real_inner_smul_left,
        real_inner_smul_right, inner_hypersphericalUnitDir_self (d + 1)]
      linear_combination Real.sin_sq_add_cos_sq (θ (Fin.last (d + 1)))

@[simp, grind =]
theorem norm_hypersphericalUnitDir (d : ℕ) (θ : Fin d → ℝ) :
    ‖hypersphericalUnitDir d θ‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq,
    inner_hypersphericalUnitDir_self, one_pow]

theorem hypersphericalUnitDir_mem_sphere (d : ℕ) (θ : Fin d → ℝ) :
    hypersphericalUnitDir d θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, norm_hypersphericalUnitDir]

@[simp, grind =]
theorem norm_hypersphericalMap (d : ℕ) (r : ℝ) (θ : Fin d → ℝ) :
    ‖hypersphericalMap d r θ‖ = |r| := by
  rw [hypersphericalMap_def, norm_smul, Real.norm_eq_abs, norm_hypersphericalUnitDir, mul_one]

@[simp, grind =]
theorem inner_hypersphericalUnitDir_thetaVec :
    ∀ (d : ℕ) (θ : Fin d → ℝ) (i : Fin d),
      ⟪hypersphericalUnitDir d θ, hypersphericalThetaVec d θ i⟫_ℝ = 0
  | 0, _, i => i.elim0
  | 1, θ, _ => by
      rw [hypersphericalUnitDir_one, hypersphericalThetaVec_one, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]; ring
  | d + 2, θ, i => Fin.lastCases
      (by
        rw [hypersphericalUnitDir_add_two, hypersphericalThetaVec_add_two_last, inner_toLp_snoc,
          toLp_smul_ofLp, toLp_smul_ofLp, real_inner_smul_left, real_inner_smul_right,
          inner_hypersphericalUnitDir_self]; ring)
      (fun j ↦ by
        rw [hypersphericalUnitDir_add_two, hypersphericalThetaVec_add_two_castSucc, inner_toLp_snoc,
          toLp_smul_ofLp, WithLp.toLp_ofLp, real_inner_smul_left,
          inner_hypersphericalUnitDir_thetaVec (d + 1)]; ring)
      i

@[simp, grind =]
theorem inner_hypersphericalThetaVec_unitDir (d : ℕ) (θ : Fin d → ℝ) (i : Fin d) :
    ⟪hypersphericalThetaVec d θ i, hypersphericalUnitDir d θ⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_hypersphericalUnitDir_thetaVec]

theorem inner_hypersphericalThetaVec_eq_ite :
    ∀ (d : ℕ) (θ : Fin d → ℝ) (i j : Fin d),
      ⟪hypersphericalThetaVec d θ i, hypersphericalThetaVec d θ j⟫_ℝ = if i = j then 1 else 0
  | 0, _, i, _ => i.elim0
  | 1, θ, i, j => by
      rw [Fin.eq_zero i, Fin.eq_zero j, hypersphericalThetaVec_one, PiLp.inner_apply,
        Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial,
        ↓reduceIte]
      linear_combination Real.sin_sq_add_cos_sq (θ 0)
  | d + 2, θ, i, j => by
      refine Fin.lastCases ?_ (fun m ↦ ?_) i <;> refine Fin.lastCases ?_ (fun k ↦ ?_) j
      · rw [hypersphericalThetaVec_add_two_last, inner_toLp_snoc, toLp_smul_ofLp,
          real_inner_smul_left, real_inner_smul_right, inner_hypersphericalUnitDir_self]
        simp only [↓reduceIte, mul_one]
        linear_combination Real.cos_sq_add_sin_sq (θ (Fin.last (d + 1)))
      · rw [hypersphericalThetaVec_add_two_last, hypersphericalThetaVec_add_two_castSucc,
          inner_toLp_snoc, toLp_smul_ofLp, WithLp.toLp_ofLp, real_inner_smul_left,
          inner_hypersphericalUnitDir_thetaVec]
        simp [(Fin.castSucc_lt_last k).ne']
      · rw [hypersphericalThetaVec_add_two_castSucc, hypersphericalThetaVec_add_two_last,
          inner_toLp_snoc, WithLp.toLp_ofLp, toLp_smul_ofLp, real_inner_smul_right,
          inner_hypersphericalThetaVec_unitDir]
        simp [(Fin.castSucc_lt_last m).ne]
      · rw [hypersphericalThetaVec_add_two_castSucc, hypersphericalThetaVec_add_two_castSucc,
          inner_toLp_snoc, WithLp.toLp_ofLp, WithLp.toLp_ofLp,
          inner_hypersphericalThetaVec_eq_ite (d + 1)]
        simp [Fin.castSucc_inj]

@[grind =]
theorem inner_hypersphericalThetaVec_self (d : ℕ) (θ : Fin d → ℝ) (i : Fin d) :
    ⟪hypersphericalThetaVec d θ i, hypersphericalThetaVec d θ i⟫_ℝ = 1 := by
  rw [inner_hypersphericalThetaVec_eq_ite]; simp

@[simp, grind =]
theorem norm_hypersphericalThetaVec (d : ℕ) (θ : Fin d → ℝ) (i : Fin d) :
    ‖hypersphericalThetaVec d θ i‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq,
    inner_hypersphericalThetaVec_self, one_pow]

theorem inner_hypersphericalThetaVec_eq_zero {d : ℕ} (θ : Fin d → ℝ) {i j : Fin d}
    (hij : i ≠ j) : ⟪hypersphericalThetaVec d θ i, hypersphericalThetaVec d θ j⟫_ℝ = 0 := by
  rw [inner_hypersphericalThetaVec_eq_ite]; simp [hij]

theorem orthonormal_hypersphericalFrame (d : ℕ) (θ : Fin d → ℝ) :
    Orthonormal ℝ (fun o : Option (Fin d) ↦
      Option.elim o (hypersphericalUnitDir d θ) (hypersphericalThetaVec d θ)) := by
  rw [orthonormal_iff_ite]
  intro o₁ o₂; cases o₁ <;> cases o₂ <;> simp [inner_hypersphericalThetaVec_eq_ite]

/-- Orthonormal basis of `EuclideanSpace ℝ (Fin (d + 1))` sending `none ↦ e_r` and
`some i ↦ e_{θ_i}`. -/
noncomputable def hypersphericalFrame (d : ℕ) (θ : Fin d → ℝ) :
    OrthonormalBasis (Option (Fin d)) ℝ (EuclideanSpace ℝ (Fin (d + 1))) :=
  (basisOfOrthonormalOfCardEqFinrank (orthonormal_hypersphericalFrame d θ)
    (by simp)).toOrthonormalBasis (by
      rw [coe_basisOfOrthonormalOfCardEqFinrank]
      exact orthonormal_hypersphericalFrame d θ)

@[simp, grind =]
theorem hypersphericalFrame_none (d : ℕ) (θ : Fin d → ℝ) :
    hypersphericalFrame d θ none = hypersphericalUnitDir d θ := by simp [hypersphericalFrame]

@[simp, grind =]
theorem hypersphericalFrame_some (d : ℕ) (θ : Fin d → ℝ) (i : Fin d) :
    hypersphericalFrame d θ (some i) = hypersphericalThetaVec d θ i := by simp [hypersphericalFrame]

/-! ### 3. Partial Derivatives, Metric Tensor, and Jacobian Determinant -/

/-- Radial partial derivative `∂_r Φ(r, θ) = e_r(θ)`. -/
theorem hasDerivAt_hypersphericalMap_radius (d : ℕ) (r : ℝ) (θ : Fin d → ℝ) :
    HasDerivAt (fun t ↦ hypersphericalMap d t θ) (hypersphericalUnitDir d θ) r := by
  simpa [hypersphericalMap_def] using (hasDerivAt_id r).smul_const (hypersphericalUnitDir d θ)

private lemma update_comp_castSucc {d : ℕ} (θ : Fin (d + 1) → ℝ) (m : Fin d) (t : ℝ) :
    Function.update θ m.castSucc t ∘ Fin.castSucc = Function.update (θ ∘ Fin.castSucc) m t := by
  ext k; simp [Function.update_apply, Fin.castSucc_inj]

private lemma update_last_comp_castSucc {d : ℕ} (θ : Fin (d + 1) → ℝ) (t : ℝ) :
    Function.update θ (Fin.last d) t ∘ Fin.castSucc = θ ∘ Fin.castSucc := by
  ext k; simp [(Fin.castSucc_lt_last k).ne]

/-- Angular partial derivative `∂_{θ_i} e_r(θ) = η_i(θ) • e_{θ_i}(θ)`. -/
theorem hasDerivAt_hypersphericalUnitDir_angle :
    ∀ (d : ℕ) (θ : Fin d → ℝ) (i : Fin d),
      HasDerivAt (fun t ↦ hypersphericalUnitDir d (Function.update θ i t))
        (hypersphericalEta d θ i • hypersphericalThetaVec d θ i) (θ i)
  | 0, _, i => i.elim0
  | 1, θ, i => by
      rw [Fin.eq_zero i, show (0 : Fin 1) = Fin.last 0 from rfl, hypersphericalEta_last,
        one_smul, hypersphericalThetaVec_one]
      refine hasDerivAt_toLp fun j ↦ ?_
      fin_cases j <;> simp [Real.hasDerivAt_cos, Real.hasDerivAt_sin]
  | d + 2, θ, i => Fin.lastCases
      (by
        rw [hypersphericalEta_last, one_smul, hypersphericalThetaVec_add_two_last]
        refine hasDerivAt_toLp fun j ↦ Fin.lastCases ?_ (fun k ↦ ?_) j
        · simp only [Fin.snoc_last, Function.update_self]; exact Real.hasDerivAt_cos _
        · simp only [Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul, update_last_comp_castSucc,
            Function.update_self]
          simpa using (Real.hasDerivAt_sin (θ (Fin.last (d + 1)))).mul_const _)
      (fun m ↦ by
        have ih := hasDerivAt_hypersphericalUnitDir_angle (d + 1) (θ ∘ Fin.castSucc) m
        simp_rw [hypersphericalUnitDir_add_two, update_comp_castSucc]
        rw [hypersphericalEta_castSucc, hypersphericalThetaVec_add_two_castSucc]
        refine hasDerivAt_toLp fun j ↦ Fin.lastCases ?_ (fun k ↦ ?_) j
        · simp only [Fin.snoc_last, Function.update_of_ne (Fin.castSucc_lt_last m).ne']
          simpa using hasDerivAt_const (θ m.castSucc) (Real.cos (θ (Fin.last (d + 1))))
        · simp only [Fin.snoc_castSucc, Function.update_of_ne (Fin.castSucc_lt_last m).ne',
            Pi.smul_apply, smul_eq_mul]
          simpa [mul_assoc] using ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt
            (θ m.castSucc) ih).const_mul (Real.sin (θ (Fin.last (d + 1)))))
      i

/-- Angular partial derivative `∂_{θ_i} Φ(r, θ) = (r * η_i(θ)) • e_{θ_i}(θ)`. -/
theorem hasDerivAt_hypersphericalMap_angle (d : ℕ) (r : ℝ) (θ : Fin d → ℝ) (i : Fin d) :
    HasDerivAt (fun t ↦ hypersphericalMap d r (Function.update θ i t))
      (hypersphericalScale d r θ i • hypersphericalThetaVec d θ i) (θ i) := by
  have h := (hasDerivAt_hypersphericalUnitDir_angle d θ i).const_smul r
  simpa [Pi.smul_def, hypersphericalMap_def, hypersphericalScale_def, smul_smul] using h

/-- Coordinate basis vector `∂_μ Φ(r, θ)` indexed by `Option (Fin d)`. -/
noncomputable def hypersphericalCoordBasis (d : ℕ) (r : ℝ) (θ : Fin d → ℝ) :
    Option (Fin d) → EuclideanSpace ℝ (Fin (d + 1))
  | none => hypersphericalUnitDir d θ
  | some i => hypersphericalScale d r θ i • hypersphericalThetaVec d θ i

theorem hypersphericalCoordBasis_none (d : ℕ) (r : ℝ) (θ : Fin d → ℝ) :
    hypersphericalCoordBasis d r θ none = hypersphericalUnitDir d θ := rfl

theorem hypersphericalCoordBasis_some (d : ℕ) (r : ℝ) (θ : Fin d → ℝ) (i : Fin d) :
    hypersphericalCoordBasis d r θ (some i) =
      hypersphericalScale d r θ i • hypersphericalThetaVec d θ i := rfl

/-- Diagonal hyperspherical metric tensor `g = diag(1, h_1², ..., h_d²)`. -/
noncomputable def hypersphericalMetricTensor (d : ℕ) (r : ℝ) (θ : Fin d → ℝ) :
    Matrix (Option (Fin d)) (Option (Fin d)) ℝ :=
  Matrix.diagonal fun o ↦ Option.elim o 1 (fun i ↦ hypersphericalScale d r θ i ^ 2)

theorem hypersphericalMetricTensor_def (d : ℕ) (r : ℝ) (θ : Fin d → ℝ) :
    hypersphericalMetricTensor d r θ =
      Matrix.diagonal fun o ↦ Option.elim o 1 (fun i ↦ hypersphericalScale d r θ i ^ 2) := rfl

/-- Inverse hyperspherical metric tensor `g⁻¹ = diag(1, h_1⁻², ..., h_d⁻²)`. -/
noncomputable def hypersphericalInvMetricTensor (d : ℕ) (r : ℝ) (θ : Fin d → ℝ) :
    Matrix (Option (Fin d)) (Option (Fin d)) ℝ :=
  Matrix.diagonal fun o ↦ Option.elim o 1 (fun i ↦ (hypersphericalScale d r θ i ^ 2)⁻¹)

theorem hypersphericalInvMetricTensor_def (d : ℕ) (r : ℝ) (θ : Fin d → ℝ) :
    hypersphericalInvMetricTensor d r θ =
      Matrix.diagonal fun o ↦ Option.elim o 1 (fun i ↦ (hypersphericalScale d r θ i ^ 2)⁻¹) := rfl

/-- Orthogonality of coordinate vectors: `⟪∂_μ Φ, ∂_ν Φ⟫ = g_{μν}`. -/
theorem inner_hypersphericalCoordBasis_eq_metricTensor (d : ℕ) (r : ℝ) (θ : Fin d → ℝ)
    (o₁ o₂ : Option (Fin d)) :
    ⟪hypersphericalCoordBasis d r θ o₁, hypersphericalCoordBasis d r θ o₂⟫_ℝ =
      hypersphericalMetricTensor d r θ o₁ o₂ := by
  cases o₁ <;> cases o₂ <;> simp [hypersphericalCoordBasis_none, hypersphericalCoordBasis_some,
    hypersphericalMetricTensor_def, real_inner_smul_left, real_inner_smul_right,
    inner_hypersphericalThetaVec_eq_ite]
  split_ifs with hij <;> simp [hij, sq]

theorem hypersphericalMetricTensor_mul_inv {d : ℕ} {r : ℝ} {θ : Fin d → ℝ} (hr : r ≠ 0)
    (hsin : ∀ k : Fin d, 0 < (k : ℕ) → Real.sin (θ k) ≠ 0) :
    hypersphericalMetricTensor d r θ * hypersphericalInvMetricTensor d r θ = 1 := by
  rw [hypersphericalMetricTensor_def, hypersphericalInvMetricTensor_def,
    Matrix.diagonal_mul_diagonal]
  ext o₁ o₂; rw [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · subst h; cases o₁ with
    | none => simp
    | some i => exact mul_inv_cancel₀ (pow_ne_zero 2 (hypersphericalScale_ne_zero hr hsin i))
  · rfl

@[simp, grind =]
theorem det_hypersphericalMetricTensor (d : ℕ) (r : ℝ) (θ : Fin d → ℝ) :
    (hypersphericalMetricTensor d r θ).det = hypersphericalVolumeDensity d r θ ^ 2 := by
  rw [hypersphericalMetricTensor_def, Matrix.det_diagonal, Fintype.prod_option,
    hypersphericalVolumeDensity_eq_prod_scale]
  simp [Finset.prod_pow]

private lemma fderiv_hypersphericalCoordMap_single (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1)))
    (o : Option (Fin d)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦
        hypersphericalMap d (y 0) (fun i ↦ y i.succ)) x
      (EuclideanSpace.single ((finSuccEquiv d).symm o) 1) =
      hypersphericalCoordBasis d (x 0) (fun i ↦ x i.succ) o := by
  let Φc : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)) := fun y ↦
    hypersphericalMap d (y 0) (fun i ↦ y i.succ)
  let p0 : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  have hΦc : ContDiff ℝ ⊤ Φc :=
    (contDiff_hypersphericalMap d).comp (p0.contDiff.prodMk
      (contDiff_pi.mpr fun i ↦
        (EuclideanSpace.proj (𝕜 := ℝ) i.succ : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ).contDiff))
  have hdiff : DifferentiableAt ℝ Φc x := (hΦc.differentiable (by simp)) x
  cases o with
  | none =>
      let e0 : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)
      have hline : HasDerivAt (fun t : ℝ ↦ x + (t - x 0) • e0) e0 (x 0) := by
        simpa [one_smul] using (((hasDerivAt_id (x 0)).sub_const (x 0)).smul_const e0).const_add x
      have heq : (fun t ↦ Φc (x + (t - x 0) • e0)) =
          fun t ↦ hypersphericalMap d t (fun i ↦ x i.succ) := by
        ext t j
        have h0 : (x + (t - x 0) • e0) 0 = t := by simp [e0]
        have hs : (fun i : Fin d ↦ (x + (t - x 0) • e0) i.succ) = fun i ↦ x i.succ :=
          funext fun i ↦ by simp [e0]
        dsimp only [Φc]; rw [h0, hs]
      have hdiff0 : DifferentiableAt ℝ Φc (x + (x 0 - x 0) • e0) := by simpa using hdiff
      have hcomp := hdiff0.hasFDerivAt.comp_hasDerivAt (x 0) hline
      change HasDerivAt (fun t ↦ Φc (x + (t - x 0) • e0)) _ (x 0) at hcomp
      rw [heq] at hcomp; rw [finSuccEquiv_symm_none]
      simpa [Φc, e0, hypersphericalCoordBasis_none] using
        hcomp.unique (hasDerivAt_hypersphericalMap_radius d (x 0) (fun i ↦ x i.succ))
  | some i =>
      let ei : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single i.succ (1 : ℝ)
      have hline : HasDerivAt (fun t : ℝ ↦ x + (t - x i.succ) • ei) ei (x i.succ) := by
        simpa [one_smul] using
          (((hasDerivAt_id (x i.succ)).sub_const (x i.succ)).smul_const ei).const_add x
      have heq : (fun t ↦ Φc (x + (t - x i.succ) • ei)) =
          fun t ↦ hypersphericalMap d (x 0) (Function.update (fun k ↦ x k.succ) i t) := by
        ext t j
        have h0 : (x + (t - x i.succ) • ei) 0 = x 0 := by simp [ei]
        have hs : (fun k : Fin d ↦ (x + (t - x i.succ) • ei) k.succ) =
            Function.update (fun k ↦ x k.succ) i t := by
          ext k; by_cases hki : k = i
          · subst hki; simp [ei]
          · simp [ei, hki]
        dsimp only [Φc]; rw [h0, hs]
      have hdiffi : DifferentiableAt ℝ Φc (x + (x i.succ - x i.succ) • ei) := by
        simpa using hdiff
      have hcomp := hdiffi.hasFDerivAt.comp_hasDerivAt (x i.succ) hline
      change HasDerivAt (fun t ↦ Φc (x + (t - x i.succ) • ei)) _ (x i.succ) at hcomp
      rw [heq] at hcomp; rw [finSuccEquiv_symm_some]
      simpa [Φc, ei, hypersphericalCoordBasis_some] using
        hcomp.unique (hasDerivAt_hypersphericalMap_angle d (x 0) (fun k ↦ x k.succ) i)

/-- Exact Jacobian determinant of the hyperspherical coordinate map on
`EuclideanSpace ℝ (Fin (d + 1))`. -/
theorem abs_det_fderiv_hypersphericalMap_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    |(fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦
        hypersphericalMap d (y 0) (fun i ↦ y i.succ)) x).det| =
      |hypersphericalVolumeDensity d (x 0) (fun i ↦ x i.succ)| := by
  let L := fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦
    hypersphericalMap d (y 0) (fun i ↦ y i.succ)) x
  let θ : Fin d → ℝ := fun i ↦ x i.succ
  let bu := (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).reindex (finSuccEquiv d)
  let bv := hypersphericalFrame d θ
  rw [← LinearMap.normDet_eq_abs_det, LinearMap.normDet_eq_norm_det_toMatrix _ bu bv]
  have hmat : (L : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1))).toMatrix
      bu.toBasis bv.toBasis =
      Matrix.diagonal fun o : Option (Fin d) ↦
        Option.elim o 1 (fun i ↦ hypersphericalScale d (x 0) θ i) := by
    ext o₁ o₂
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.reindex_apply, EuclideanSpace.basisFun_apply]
    change ⟪bv o₁, L (EuclideanSpace.single ((finSuccEquiv d).symm o₂) 1)⟫_ℝ = _
    rw [fderiv_hypersphericalCoordMap_single]
    cases o₂ with
    | none =>
        rw [hypersphericalCoordBasis_none, ← hypersphericalFrame_none d θ]
        change ⟪bv o₁, bv none⟫_ℝ = _
        rw [bv.inner_eq_ite]; cases o₁ <;> simp
    | some i =>
        rw [hypersphericalCoordBasis_some, ← hypersphericalFrame_some d θ i, real_inner_smul_right]
        change hypersphericalScale d (x 0) θ i * ⟪bv o₁, bv (some i)⟫_ℝ = _
        rw [bv.inner_eq_ite, Matrix.diagonal_apply]
        cases o₁ with
        | none => simp
        | some j => by_cases hji : j = i <;> simp [hji]
  rw [hmat, Matrix.det_diagonal, Fintype.prod_option, Real.norm_eq_abs]
  simp [θ, hypersphericalVolumeDensity_eq_prod_scale]

/-- Exact Jacobian determinant of `hypersphericalMap` at `(r, θ)` represented as
`WithLp.toLp 2 (Fin.cons r θ)`. -/
theorem abs_det_fderiv_hypersphericalMap (d : ℕ) (r : ℝ) (θ : Fin d → ℝ) :
    |(fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦
        hypersphericalMap d (y 0) (fun i ↦ y i.succ))
      (WithLp.toLp 2 (Fin.cons r θ))).det| = |hypersphericalVolumeDensity d r θ| := by
  have h0 : (WithLp.toLp 2 (Fin.cons r θ) : EuclideanSpace ℝ (Fin (d + 1))) 0 = r := rfl
  have hs : (fun i : Fin d ↦
      (WithLp.toLp 2 (Fin.cons r θ) : EuclideanSpace ℝ (Fin (d + 1))) i.succ) = θ :=
    funext fun _ ↦ rfl
  simpa [h0, hs] using abs_det_fderiv_hypersphericalMap_apply d (WithLp.toLp 2 (Fin.cons r θ))

/-! ### 4. Gradient, Tangential Gradient, and Mixed Radial-Angular Hessian -/

private lemma deriv_hypersphericalMap_radius {d : ℕ} {v : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {r : ℝ} {θ : Fin d → ℝ} (hv : DifferentiableAt ℝ v (hypersphericalMap d r θ)) :
    deriv (fun t ↦ v (hypersphericalMap d t θ)) r =
      ⟪gradient v (hypersphericalMap d r θ), hypersphericalUnitDir d θ⟫_ℝ := by
  have h := hv.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_hypersphericalMap_radius d r θ)
  change HasDerivAt (fun t ↦ v (hypersphericalMap d t θ)) _ r at h
  rw [h.deriv, ← inner_gradient_left]

private lemma deriv_hypersphericalMap_angle {d : ℕ} {v : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {r : ℝ} {θ : Fin d → ℝ} (hv : DifferentiableAt ℝ v (hypersphericalMap d r θ)) (i : Fin d) :
    deriv (fun t ↦ v (hypersphericalMap d r (Function.update θ i t))) (θ i) =
      r * hypersphericalEta d θ i *
        ⟪gradient v (hypersphericalMap d r θ), hypersphericalThetaVec d θ i⟫_ℝ := by
  have hv' : DifferentiableAt ℝ v (hypersphericalMap d r (Function.update θ i (θ i))) := by
    simpa [Function.update_eq_self] using hv
  have h := hv'.hasFDerivAt.comp_hasDerivAt (θ i) (hasDerivAt_hypersphericalMap_angle d r θ i)
  change HasDerivAt (fun t ↦ v (hypersphericalMap d r (Function.update θ i t))) _ (θ i) at h
  rw [h.deriv, Function.update_eq_self, ← inner_gradient_left, hypersphericalScale_def,
    real_inner_smul_right]

/-- Hyperspherical gradient expansion away from the origin and poles. -/
theorem gradient_eq_hyperspherical {d : ℕ} {v : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {r : ℝ} {θ : Fin d → ℝ} (hv : DifferentiableAt ℝ v (hypersphericalMap d r θ))
    (hr : r ≠ 0) (hη : ∀ i : Fin d, hypersphericalEta d θ i ≠ 0) :
    gradient v (hypersphericalMap d r θ) =
      deriv (fun t ↦ v (hypersphericalMap d t θ)) r • hypersphericalUnitDir d θ +
        r⁻¹ • ∑ i : Fin d,
          ((hypersphericalEta d θ i)⁻¹ *
            deriv (fun t ↦ v (hypersphericalMap d r (Function.update θ i t))) (θ i)) •
            hypersphericalThetaVec d θ i := by
  have hrep := (hypersphericalFrame d θ).sum_repr' (gradient v (hypersphericalMap d r θ))
  rw [Fintype.sum_option, hypersphericalFrame_none] at hrep
  conv_lhs => rw [← hrep]
  congr 1
  · rw [deriv_hypersphericalMap_radius hv, real_inner_comm]
  · rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hypersphericalFrame_some, deriv_hypersphericalMap_angle hv i, smul_smul,
      real_inner_comm (hypersphericalThetaVec d θ i)]
    congr 1; field_simp [hr, hη i]

/-- Hyperspherical expansion of `TauCeti.tangentialGrad v` on the unit sphere `r = 1`. -/
theorem tangentialGrad_hypersphericalUnitDir {d : ℕ} {v : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {θ : Fin d → ℝ} (hv : DifferentiableAt ℝ v (hypersphericalUnitDir d θ))
    (hη : ∀ i : Fin d, hypersphericalEta d θ i ≠ 0) :
    TauCeti.tangentialGrad v (hypersphericalUnitDir d θ) =
      ∑ i : Fin d,
        ((hypersphericalEta d θ i)⁻¹ *
          deriv (fun t ↦ v (hypersphericalMap d 1 (Function.update θ i t))) (θ i)) •
          hypersphericalThetaVec d θ i := by
  rw [TauCeti.tangentialGrad_of_norm_eq_one v (norm_hypersphericalUnitDir d θ)]
  have hg := gradient_eq_hyperspherical (r := 1) (θ := θ) (v := v)
    (by simpa [hypersphericalMap_one] using hv) one_ne_zero hη
  rw [hypersphericalMap_one, inv_one, one_smul] at hg
  rw [hg, inner_add_left, real_inner_smul_left, inner_hypersphericalUnitDir_self, mul_one]
  have horth : ⟪∑ i : Fin d, ((hypersphericalEta d θ i)⁻¹ *
      deriv (fun t ↦ v (hypersphericalMap d 1 (Function.update θ i t))) (θ i)) •
      hypersphericalThetaVec d θ i, hypersphericalUnitDir d θ⟫_ℝ = 0 := by
    rw [sum_inner]; exact Finset.sum_eq_zero fun i _ ↦ by
      rw [real_inner_smul_left, inner_hypersphericalThetaVec_unitDir, mul_zero]
  rw [horth, add_zero, add_sub_cancel_left]

/-- Weighted angular derivative inner product equals
`⟪tangentialGrad ρ rHat, tangentialGrad f rHat⟫`. -/
theorem sum_inv_eta_sq_mul_deriv_eq_inner_tangentialGrad {d : ℕ}
    {ρ f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {θ : Fin d → ℝ}
    (hρ : DifferentiableAt ℝ ρ (hypersphericalUnitDir d θ))
    (hf : DifferentiableAt ℝ f (hypersphericalUnitDir d θ))
    (hη : ∀ i : Fin d, hypersphericalEta d θ i ≠ 0) :
    ∑ i : Fin d,
        (deriv (fun t ↦ ρ (hypersphericalMap d 1 (Function.update θ i t))) (θ i) *
          deriv (fun t ↦ f (hypersphericalMap d 1 (Function.update θ i t))) (θ i)) /
          hypersphericalEta d θ i ^ 2 =
      ⟪TauCeti.tangentialGrad ρ (hypersphericalUnitDir d θ),
        TauCeti.tangentialGrad f (hypersphericalUnitDir d θ)⟫_ℝ := by
  rw [tangentialGrad_hypersphericalUnitDir hρ hη, tangentialGrad_hypersphericalUnitDir hf hη,
    sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · simp only [real_inner_smul_left, real_inner_smul_right, inner_hypersphericalThetaVec_self,
      mul_one]; ring
  · intro j _ hji; simp only [real_inner_smul_left, real_inner_smul_right,
      inner_hypersphericalThetaVec_eq_zero θ hji.symm, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Mixed radial-angular Hessian identity linking `∂_{θ_i}(∂_r(u ∘ Φ))` to
`D²u(Φ(r, θ))(tangentialGrad ρ rHat, rHat) + r⁻¹ ⟪∇u(Φ(r, θ)), tangentialGrad ρ rHat⟫`. -/
theorem inv_r_sum_inv_eta_sq_mul_deriv_deriv_radius {d : ℕ}
    {u ρ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {r : ℝ} {θ : Fin d → ℝ}
    (hu : ContDiffAt ℝ 2 u (hypersphericalMap d r θ))
    (hρ : DifferentiableAt ℝ ρ (hypersphericalUnitDir d θ))
    (hr : r ≠ 0) (hη : ∀ i : Fin d, hypersphericalEta d θ i ≠ 0) :
    r⁻¹ * ∑ i : Fin d,
        (deriv (fun t ↦ ρ (hypersphericalMap d 1 (Function.update θ i t))) (θ i) /
          hypersphericalEta d θ i ^ 2) *
          deriv (fun t ↦ deriv (fun s ↦ u (hypersphericalMap d s (Function.update θ i t))) r)
            (θ i) =
      fderiv ℝ (fderiv ℝ u) (hypersphericalMap d r θ)
          (TauCeti.tangentialGrad ρ (hypersphericalUnitDir d θ)) (hypersphericalUnitDir d θ) +
        r⁻¹ * ⟪gradient u (hypersphericalMap d r θ),
          TauCeti.tangentialGrad ρ (hypersphericalUnitDir d θ)⟫_ℝ := by
  have hDF : DifferentiableAt ℝ (fderiv ℝ u) (hypersphericalMap d r θ) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hu_ev : ∀ᶠ y in nhds (hypersphericalMap d r θ), DifferentiableAt ℝ u y :=
    (hu.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hmix : ∀ i : Fin d,
      deriv (fun t ↦ deriv (fun s ↦ u (hypersphericalMap d s (Function.update θ i t))) r) (θ i) =
        r * hypersphericalEta d θ i *
          fderiv ℝ (fderiv ℝ u) (hypersphericalMap d r θ)
            (hypersphericalThetaVec d θ i) (hypersphericalUnitDir d θ) +
          hypersphericalEta d θ i *
            ⟪gradient u (hypersphericalMap d r θ), hypersphericalThetaVec d θ i⟫_ℝ := by
    intro i
    have hupd : Filter.Tendsto (Function.update θ i) (nhds (θ i)) (nhds θ) := by
      have ht := (hasDerivAt_update θ i (θ i)).continuousAt.tendsto
      rwa [Function.update_eq_self] at ht
    have hcont : Filter.Tendsto (fun t ↦ hypersphericalMap d r (Function.update θ i t))
        (nhds (θ i)) (nhds (hypersphericalMap d r θ)) := by
      have hp : Filter.Tendsto (fun t ↦ (r, Function.update θ i t))
          (nhds (θ i)) (nhds (r, θ)) := by
        rw [nhds_prod_eq]
        exact tendsto_const_nhds.prodMk hupd
      exact ((contDiff_hypersphericalMap d).continuous.continuousAt (x := (r, θ))).tendsto.comp hp
    have hev : (fun t ↦ deriv (fun s ↦ u (hypersphericalMap d s (Function.update θ i t))) r) =ᶠ[
        nhds (θ i)]
        fun t ↦ fderiv ℝ u (hypersphericalMap d r (Function.update θ i t))
          (hypersphericalUnitDir d (Function.update θ i t)) := by
      filter_upwards [hcont.eventually hu_ev] with t ht
      exact (ht.hasFDerivAt.comp_hasDerivAt r
        (hasDerivAt_hypersphericalMap_radius d r (Function.update θ i t))).deriv
    have hDF' : DifferentiableAt ℝ (fderiv ℝ u)
        (hypersphericalMap d r (Function.update θ i (θ i))) := by
      simpa [Function.update_eq_self] using hDF
    have hd1 := hDF'.hasFDerivAt.comp_hasDerivAt (θ i)
      (hasDerivAt_hypersphericalMap_angle d r θ i)
    have hclm := hd1.clm_apply (hasDerivAt_hypersphericalUnitDir_angle d θ i)
    change HasDerivAt (fun t ↦ fderiv ℝ u (hypersphericalMap d r (Function.update θ i t))
      (hypersphericalUnitDir d (Function.update θ i t))) _ (θ i) at hclm
    rw [hev.deriv_eq, hclm.deriv]
    simp only [Function.comp_apply, Function.update_eq_self, map_smul, smul_apply, smul_eq_mul,
      hypersphericalScale_def, ← inner_gradient_left]
  simp_rw [hmix]
  rw [tangentialGrad_hypersphericalUnitDir hρ hη, map_sum, sum_apply,
    inner_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [map_smul, smul_apply, real_inner_smul_right, smul_eq_mul]
  field_simp [hr, hη i]

/-! ### 5. Coordinate, Spherical, and Ambient Euclidean Laplacians -/

/-- Spherical coordinate Laplace–Beltrami operator
`Δ_{S^d}^{coord} f = ∑ i, η_i⁻² (sin θ_i)⁻ⁱ ∂_i (sinⁱ θ_i ∂_i f)`. -/
noncomputable def hypersphericalSphereLaplacian (d : ℕ) (f : (Fin d → ℝ) → ℝ)
    (θ : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (hypersphericalEta d θ i ^ 2)⁻¹ * (Real.sin (θ i) ^ (i : ℕ))⁻¹ *
    deriv (fun t ↦ Real.sin t ^ (i : ℕ) * deriv (fun s ↦ f (Function.update θ i s)) t) (θ i)

theorem hypersphericalSphereLaplacian_def (d : ℕ) (f : (Fin d → ℝ) → ℝ) (θ : Fin d → ℝ) :
    hypersphericalSphereLaplacian d f θ =
      ∑ i : Fin d, (hypersphericalEta d θ i ^ 2)⁻¹ * (Real.sin (θ i) ^ (i : ℕ))⁻¹ *
        deriv (fun t ↦ Real.sin t ^ (i : ℕ) * deriv (fun s ↦ f (Function.update θ i s)) t)
          (θ i) := rfl

/-- Metric-divergence hyperspherical Laplacian
`Δ_{metric} u = (√g)⁻¹ (∂_r(√g ∂_r u) + ∑ i, ∂_{θ_i}(√g h_{i+1}⁻² ∂_{θ_i} u))`. -/
noncomputable def hypersphericalMetricLaplacian (d : ℕ) (u : ℝ → (Fin d → ℝ) → ℝ)
    (r : ℝ) (θ : Fin d → ℝ) : ℝ :=
  (hypersphericalVolumeDensity d r θ)⁻¹ *
    (deriv (fun r' ↦ hypersphericalVolumeDensity d r' θ * deriv (fun s ↦ u s θ) r') r +
      ∑ i : Fin d, deriv (fun t ↦
        hypersphericalVolumeDensity d r (Function.update θ i t) *
          (hypersphericalScale d r (Function.update θ i t) i ^ 2)⁻¹ *
          deriv (fun s ↦ u r (Function.update θ i s)) t) (θ i))

theorem hypersphericalMetricLaplacian_def (d : ℕ) (u : ℝ → (Fin d → ℝ) → ℝ)
    (r : ℝ) (θ : Fin d → ℝ) :
    hypersphericalMetricLaplacian d u r θ =
      (hypersphericalVolumeDensity d r θ)⁻¹ *
        (deriv (fun r' ↦ hypersphericalVolumeDensity d r' θ * deriv (fun s ↦ u s θ) r') r +
          ∑ i : Fin d, deriv (fun t ↦
            hypersphericalVolumeDensity d r (Function.update θ i t) *
              (hypersphericalScale d r (Function.update θ i t) i ^ 2)⁻¹ *
              deriv (fun s ↦ u r (Function.update θ i s)) t) (θ i)) := rfl

private lemma sin_pow_val_ne_zero {d : ℕ} {θ : Fin d → ℝ}
    (hsin : ∀ k : Fin d, 0 < (k : ℕ) → Real.sin (θ k) ≠ 0) (k : Fin d) :
    Real.sin (θ k) ^ (k : ℕ) ≠ 0 := by
  rcases Nat.eq_zero_or_pos (k : ℕ) with hk0 | hkpos
  · simp [hk0]
  · exact pow_ne_zero _ (hsin k hkpos)

/-- Splitting of `hypersphericalMetricLaplacian` into radial divergence and spherical Laplacian. -/
theorem hypersphericalMetricLaplacian_eq_radial_add_sphere {d : ℕ} {u : ℝ → (Fin d → ℝ) → ℝ}
    {r : ℝ} {θ : Fin d → ℝ} (hr : r ≠ 0)
    (hsin : ∀ k : Fin d, 0 < (k : ℕ) → Real.sin (θ k) ≠ 0) :
    hypersphericalMetricLaplacian d u r θ =
      (r ^ d)⁻¹ * deriv (fun r' ↦ r' ^ d * deriv (fun s ↦ u s θ) r') r +
        (r ^ 2)⁻¹ * hypersphericalSphereLaplacian d (u r) θ := by
  let P : (Fin d → ℝ) → ℝ := fun θ' ↦ ∏ k : Fin d, Real.sin (θ' k) ^ (k : ℕ)
  have hP : P θ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ sin_pow_val_ne_zero hsin k
  have hrad :
      deriv (fun r' ↦ hypersphericalVolumeDensity d r' θ * deriv (fun s ↦ u s θ) r') r =
        P θ * deriv (fun r' ↦ r' ^ d * deriv (fun s ↦ u s θ) r') r := by
    have heq : (fun r' ↦ hypersphericalVolumeDensity d r' θ * deriv (fun s ↦ u s θ) r') =
        fun r' ↦ P θ * (r' ^ d * deriv (fun s ↦ u s θ) r') := by
      ext r'; dsimp [hypersphericalVolumeDensity, P]; ring
    rw [heq, deriv_const_mul_field]
  have hang : ∀ i : Fin d,
      deriv (fun t ↦ hypersphericalVolumeDensity d r (Function.update θ i t) *
          (hypersphericalScale d r (Function.update θ i t) i ^ 2)⁻¹ *
          deriv (fun s ↦ u r (Function.update θ i s)) t) (θ i) =
        (r ^ d * (∏ k ∈ Finset.univ.erase i, Real.sin (θ k) ^ (k : ℕ)) *
          ((r * hypersphericalEta d θ i) ^ 2)⁻¹) *
          deriv (fun t ↦ Real.sin t ^ (i : ℕ) * deriv (fun s ↦ u r (Function.update θ i s)) t)
            (θ i) := fun i ↦ by
    have hPu : ∀ t, P (Function.update θ i t) =
        (∏ k ∈ Finset.univ.erase i, Real.sin (θ k) ^ (k : ℕ)) * Real.sin t ^ (i : ℕ) := fun t ↦ by
      change ∏ k : Fin d, Real.sin (Function.update θ i t k) ^ (k : ℕ) = _
      rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ Real.sin (Function.update θ i t k) ^ (k : ℕ))
        (Finset.mem_univ i), Function.update_self, mul_comm]
      exact congrArg (· * Real.sin t ^ (i : ℕ)) (Finset.prod_congr rfl fun k hk ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.mp hk).1])
    have heq : (fun t ↦ hypersphericalVolumeDensity d r (Function.update θ i t) *
        (hypersphericalScale d r (Function.update θ i t) i ^ 2)⁻¹ *
        deriv (fun s ↦ u r (Function.update θ i s)) t) =
        fun t ↦ (r ^ d * (∏ k ∈ Finset.univ.erase i, Real.sin (θ k) ^ (k : ℕ)) *
          ((r * hypersphericalEta d θ i) ^ 2)⁻¹) *
          (Real.sin t ^ (i : ℕ) * deriv (fun s ↦ u r (Function.update θ i s)) t) := by
      ext t
      dsimp only [hypersphericalVolumeDensity]
      rw [show ∏ k, Real.sin (Function.update θ i t k) ^ (k : ℕ) = P (Function.update θ i t)
        from rfl, hPu t, hypersphericalScale_update_self, hypersphericalScale_def]; ring
    rw [heq, deriv_const_mul_field]
  rw [hypersphericalMetricLaplacian_def, hrad]
  simp_rw [hang]
  change (r ^ d * P θ)⁻¹ * _ = _
  rw [hypersphericalSphereLaplacian_def, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · field_simp [hr, hP]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hPQ : P θ = (∏ k ∈ Finset.univ.erase i, Real.sin (θ k) ^ (k : ℕ)) *
        Real.sin (θ i) ^ (i : ℕ) := by
      dsimp only [P]; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_comm]
    have hQ : (∏ k ∈ Finset.univ.erase i, Real.sin (θ k) ^ (k : ℕ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ sin_pow_val_ne_zero hsin k
    rw [hPQ]; field_simp [hr, hQ, hypersphericalEta_ne_zero hsin i, sin_pow_val_ne_zero hsin i]

private lemma differentiableAt_deriv_of_contDiffAt {g : ℝ → ℝ} {x : ℝ}
    (hg : ContDiffAt ℝ 2 g x) : DifferentiableAt ℝ (deriv g) x := by
  have hfderiv := (hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  change DifferentiableAt ℝ (fun t ↦ fderiv ℝ g t 1) x
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp x hfderiv

/-- Expanded second-derivative formula for `hypersphericalSphereLaplacian` at a `C²` function. -/
theorem hypersphericalSphereLaplacian_eq {d : ℕ} {f : (Fin d → ℝ) → ℝ} {θ : Fin d → ℝ}
    (hsin : ∀ k : Fin d, 0 < (k : ℕ) → Real.sin (θ k) ≠ 0) (hf : ContDiffAt ℝ 2 f θ) :
    hypersphericalSphereLaplacian d f θ =
      ∑ i : Fin d, (hypersphericalEta d θ i ^ 2)⁻¹ *
        (deriv (fun t ↦ deriv (fun s ↦ f (Function.update θ i s)) t) (θ i) +
          (i : ℝ) * (Real.cos (θ i) / Real.sin (θ i)) *
            deriv (fun s ↦ f (Function.update θ i s)) (θ i)) := by
  rw [hypersphericalSphereLaplacian_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hg : ContDiffAt ℝ 2 (fun s ↦ f (Function.update θ i s)) (θ i) := by
    have hupd : Function.update θ i (θ i) = θ := Function.update_eq_self i θ
    exact (hupd ▸ hf).comp (θ i) ((contDiff_update (𝕜 := ℝ) ⊤ θ i).of_le le_top).contDiffAt
  have hprod :
      HasDerivAt (fun t ↦ Real.sin t ^ (i : ℕ) * deriv (fun s ↦ f (Function.update θ i s)) t)
        (((i : ℝ) * Real.sin (θ i) ^ ((i : ℕ) - 1) * Real.cos (θ i)) *
            deriv (fun s ↦ f (Function.update θ i s)) (θ i) +
          Real.sin (θ i) ^ (i : ℕ) *
            deriv (fun t ↦ deriv (fun s ↦ f (Function.update θ i s)) t) (θ i)) (θ i) := by
    simpa [Pi.mul_def] using ((Real.hasDerivAt_sin (θ i)).pow (i : ℕ)).mul
      (differentiableAt_deriv_of_contDiffAt hg).hasDerivAt
  rw [hprod.deriv]
  rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
  · simp [hi0]
  · have hsi : Real.sin (θ i) ≠ 0 := hsin i hipos
    have hpow : Real.sin (θ i) ^ (i : ℕ) = Real.sin (θ i) ^ ((i : ℕ) - 1) * Real.sin (θ i) := by
      rw [← pow_succ, Nat.sub_add_cancel hipos]
    have hspow : Real.sin (θ i) ^ ((i : ℕ) - 1) * Real.sin (θ i) ≠ 0 := hpow ▸ pow_ne_zero _ hsi
    rw [hpow]; field_simp [hsi, hspow]; ring

/-- Expanded second-derivative formula for `hypersphericalMetricLaplacian` at a `C²` function. -/
theorem hypersphericalMetricLaplacian_eq {d : ℕ} {u : ℝ → (Fin d → ℝ) → ℝ} {r : ℝ}
    {θ : Fin d → ℝ} (hr : r ≠ 0) (hsin : ∀ k : Fin d, 0 < (k : ℕ) → Real.sin (θ k) ≠ 0)
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (r, θ)) :
    hypersphericalMetricLaplacian d u r θ =
      deriv (fun r' ↦ deriv (fun s ↦ u s θ) r') r +
        ((d : ℝ) / r) * deriv (fun s ↦ u s θ) r +
        (r ^ 2)⁻¹ * hypersphericalSphereLaplacian d (u r) θ := by
  rw [hypersphericalMetricLaplacian_eq_radial_add_sphere hr hsin]; congr 1
  have hur : ContDiffAt ℝ 2 (fun s ↦ u s θ) r := hu.comp r (contDiffAt_id.prodMk contDiffAt_const)
  have hprod : HasDerivAt (fun r' ↦ r' ^ d * deriv (fun s ↦ u s θ) r')
      (((d : ℝ) * r ^ (d - 1)) * deriv (fun s ↦ u s θ) r +
        r ^ d * deriv (fun r' ↦ deriv (fun s ↦ u s θ) r') r) r :=
    (hasDerivAt_pow d r).mul (differentiableAt_deriv_of_contDiffAt hur).hasDerivAt
  rw [hprod.deriv]
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · simp
  · have hpow : r ^ d = r ^ (d - 1) * r := by rw [← pow_succ, Nat.sub_add_cancel hdpos]
    have hrpow : r ^ (d - 1) * r ≠ 0 := hpow ▸ pow_ne_zero _ hr
    rw [hpow]; field_simp [hr, hrpow]; ring

private noncomputable def snocZeroL (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun k : Fin (n + 1) ↦
      Fin.lastCases (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (fun m ↦ EuclideanSpace.proj m) k)

private lemma snocZeroL_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    snocZeroL n v = WithLp.toLp 2 (Fin.snoc v.ofLp 0) := by
  ext k; refine Fin.lastCases ?_ (fun m ↦ ?_) k <;> simp [snocZeroL]

private lemma snocZeroL_eq_sin_smul_add_cos_smul (d : ℕ) (θ : Fin (d + 2) → ℝ) :
    snocZeroL (d + 2) (hypersphericalUnitDir (d + 1) (θ ∘ Fin.castSucc)) =
      Real.sin (θ (Fin.last (d + 1))) • hypersphericalUnitDir (d + 2) θ +
        Real.cos (θ (Fin.last (d + 1))) •
          hypersphericalThetaVec (d + 2) θ (Fin.last (d + 1)) := by
  rw [snocZeroL_apply]; ext j; refine Fin.lastCases ?_ (fun k ↦ ?_) j
  · simp only [hypersphericalUnitDir_add_two, hypersphericalThetaVec_add_two_last,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.snoc_last]; ring
  · simp only [hypersphericalUnitDir_add_two, hypersphericalThetaVec_add_two_last,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.snoc_castSucc, Pi.smul_apply]
    linear_combination (hypersphericalUnitDir (d + 1) (θ ∘ Fin.castSucc) k) *
      (Real.sin_sq_add_cos_sq (θ (Fin.last (d + 1)))).symm

private lemma deriv_thetaVec_castSucc (d : ℕ) (θ : Fin (d + 2) → ℝ) (j : Fin (d + 1)) :
    deriv (fun t ↦ hypersphericalThetaVec (d + 2) (Function.update θ j.castSucc t) j.castSucc)
        (θ j.castSucc) =
      snocZeroL (d + 2) (deriv (fun t ↦
        hypersphericalThetaVec (d + 1) (Function.update (θ ∘ Fin.castSucc) j t) j)
        (θ j.castSucc)) := by
  have hfun : (fun t ↦ hypersphericalThetaVec (d + 2) (Function.update θ j.castSucc t) j.castSucc) =
      fun t ↦ snocZeroL (d + 2)
        (hypersphericalThetaVec (d + 1) (Function.update (θ ∘ Fin.castSucc) j t) j) := by
    ext t k; rw [hypersphericalThetaVec_add_two_castSucc, update_comp_castSucc, snocZeroL_apply]
  have hdiff : DifferentiableAt ℝ
      (fun t ↦ hypersphericalThetaVec (d + 1) (Function.update (θ ∘ Fin.castSucc) j t) j)
      (θ j.castSucc) :=
    ((contDiff_hypersphericalThetaVec (d + 1) j).differentiable (by simp) _).comp _
      (hasDerivAt_update (θ ∘ Fin.castSucc) j (θ j.castSucc)).differentiableAt
  rw [hfun]
  exact ((snocZeroL (d + 2)).hasFDerivAt.comp_hasDerivAt (θ j.castSucc) hdiff.hasDerivAt).deriv

private lemma deriv_thetaVec_last (d : ℕ) (θ : Fin (d + 2) → ℝ) :
    deriv (fun t ↦ hypersphericalThetaVec (d + 2)
        (Function.update θ (Fin.last (d + 1)) t) (Fin.last (d + 1))) (θ (Fin.last (d + 1))) =
      -hypersphericalUnitDir (d + 2) θ := by
  simp_rw [hypersphericalThetaVec_add_two_last, Function.update_self, update_last_comp_castSucc]
  rw [hypersphericalUnitDir_add_two]
  refine ((hasDerivAt_toLp (f' := fun j ↦ Fin.lastCases (-(Real.cos (θ (Fin.last (d + 1)))))
    (fun k ↦ -(Real.sin (θ (Fin.last (d + 1)))) *
      (hypersphericalUnitDir (d + 1) (θ ∘ Fin.castSucc)).ofLp k) j)
    fun j ↦ Fin.lastCases (by simpa using (Real.hasDerivAt_sin (θ (Fin.last (d + 1)))).fun_neg)
      (fun k ↦ by simpa using (Real.hasDerivAt_cos (θ (Fin.last (d + 1)))).mul_const _) j)
    |>.congr_deriv (by ext j; refine Fin.lastCases ?_ (fun k ↦ ?_) j <;>
      simp [Fin.snoc_last, Fin.snoc_castSucc])).deriv

private lemma sum_hyperspherical_thetaVec_deriv :
    ∀ (d : ℕ) (θ : Fin d → ℝ),
      (∀ k : Fin d, 0 < (k : ℕ) → Real.sin (θ k) ≠ 0) →
      ∑ i : Fin d,
          (((hypersphericalEta d θ i)⁻¹ * ((i : ℝ) * (Real.cos (θ i) / Real.sin (θ i)))) •
              hypersphericalThetaVec d θ i +
            (hypersphericalEta d θ i)⁻¹ •
              deriv (fun t ↦ hypersphericalThetaVec d (Function.update θ i t) i) (θ i)) =
        -((d : ℝ)) • hypersphericalUnitDir d θ
  | 0, _, _ => by simp
  | 1, θ, _ => by
      rw [Fin.sum_univ_one]
      have hd : deriv (fun t ↦ hypersphericalThetaVec 1 (Function.update θ 0 t) 0) (θ 0) =
          -hypersphericalUnitDir 1 θ := by
        simp_rw [hypersphericalThetaVec_one, Function.update_self]; rw [hypersphericalUnitDir_one]
        refine ((hasDerivAt_toLp (f' := ![-(Real.cos (θ 0)), -(Real.sin (θ 0))]) fun j ↦ by
          fin_cases j
          · simpa using (Real.hasDerivAt_sin (θ 0)).fun_neg
          · simpa using Real.hasDerivAt_cos (θ 0)).congr_deriv
          (by ext j; fin_cases j <;> simp)).deriv
      rw [show (0 : Fin 1) = Fin.last 0 from rfl, hypersphericalEta_last, inv_one, one_mul,
        one_smul, Fin.val_last, Nat.cast_zero, zero_mul, zero_smul, zero_add]
      rw [← Fin.last_zero] at hd; rw [hd]; simp [neg_smul]
  | d + 2, θ, hsin => by
      have ih := sum_hyperspherical_thetaVec_deriv (d + 1) (θ ∘ Fin.castSucc)
        fun k hk ↦ hsin k.castSucc hk
      have hsin_last : Real.sin (θ (Fin.last (d + 1))) ≠ 0 := hsin (Fin.last (d + 1)) (by simp)
      rw [Fin.sum_univ_castSucc]
      have hsub : ∑ j : Fin (d + 1),
          (((hypersphericalEta (d + 2) θ j.castSucc)⁻¹ *
              ((j.castSucc : ℝ) * (Real.cos (θ j.castSucc) / Real.sin (θ j.castSucc)))) •
              hypersphericalThetaVec (d + 2) θ j.castSucc +
            (hypersphericalEta (d + 2) θ j.castSucc)⁻¹ •
              deriv (fun t ↦ hypersphericalThetaVec (d + 2)
                (Function.update θ j.castSucc t) j.castSucc) (θ j.castSucc)) =
          (Real.sin (θ (Fin.last (d + 1))))⁻¹ • snocZeroL (d + 2)
            (-((d + 1 : ℕ) : ℝ) • hypersphericalUnitDir (d + 1) (θ ∘ Fin.castSucc)) := by
        rw [← ih, map_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hypersphericalEta_castSucc, mul_inv, hypersphericalThetaVec_add_two_castSucc,
          ← snocZeroL_apply, deriv_thetaVec_castSucc, map_add, map_smul, map_smul, smul_add,
          smul_smul, smul_smul]
        simp only [Fin.val_castSucc, Function.comp_apply, mul_assoc]
      have hlast :
          (((hypersphericalEta (d + 2) θ (Fin.last (d + 1)))⁻¹ *
              (((Fin.last (d + 1) : ℕ) : ℝ) *
                (Real.cos (θ (Fin.last (d + 1))) / Real.sin (θ (Fin.last (d + 1)))))) •
              hypersphericalThetaVec (d + 2) θ (Fin.last (d + 1)) +
            (hypersphericalEta (d + 2) θ (Fin.last (d + 1)))⁻¹ •
              deriv (fun t ↦ hypersphericalThetaVec (d + 2)
                (Function.update θ (Fin.last (d + 1)) t) (Fin.last (d + 1)))
                (θ (Fin.last (d + 1)))) =
            (((d + 1 : ℕ) : ℝ) *
              (Real.cos (θ (Fin.last (d + 1))) / Real.sin (θ (Fin.last (d + 1))))) •
              hypersphericalThetaVec (d + 2) θ (Fin.last (d + 1)) -
              hypersphericalUnitDir (d + 2) θ := by
        rw [hypersphericalEta_last, inv_one, one_mul, one_smul, Fin.val_last,
          deriv_thetaVec_last, ← sub_eq_add_neg]
      rw [hsub, hlast, map_smul, snocZeroL_eq_sin_smul_add_cos_smul, smul_add, smul_add]
      simp only [smul_smul]
      have hc1 : (Real.sin (θ (Fin.last (d + 1))))⁻¹ *
          (-((d + 1 : ℕ) : ℝ) * Real.sin (θ (Fin.last (d + 1)))) = -((d + 1 : ℕ) : ℝ) := by
        field_simp [hsin_last]
      have hc2 : (Real.sin (θ (Fin.last (d + 1))))⁻¹ *
          (-((d + 1 : ℕ) : ℝ) * Real.cos (θ (Fin.last (d + 1)))) =
          -(((d + 1 : ℕ) : ℝ) *
            (Real.cos (θ (Fin.last (d + 1))) / Real.sin (θ (Fin.last (d + 1))))) := by
        field_simp [hsin_last]
      rw [hc1, hc2, show -(((d + 2 : ℕ) : ℝ)) = -((d + 1 : ℕ) : ℝ) - 1 from by push_cast; ring]
      module

private lemma deriv_comp_unitDir_angle {d : ℕ} {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {θ : Fin d → ℝ} (hf : ContDiffAt ℝ 2 f (hypersphericalUnitDir d θ)) (i : Fin d) :
    deriv (fun s ↦ f (hypersphericalUnitDir d (Function.update θ i s))) (θ i) =
      hypersphericalEta d θ i *
        fderiv ℝ f (hypersphericalUnitDir d θ) (hypersphericalThetaVec d θ i) := by
  have hf' : DifferentiableAt ℝ f (hypersphericalUnitDir d (Function.update θ i (θ i))) := by
    simpa [Function.update_eq_self] using hf.differentiableAt two_ne_zero
  have h := hf'.hasFDerivAt.comp_hasDerivAt (θ i) (hasDerivAt_hypersphericalUnitDir_angle d θ i)
  change HasDerivAt (fun s ↦ f (hypersphericalUnitDir d (Function.update θ i s))) _ (θ i) at h
  rw [h.deriv, map_smul, smul_eq_mul, Function.update_eq_self]

private lemma deriv_deriv_comp_unitDir_angle {d : ℕ} {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {θ : Fin d → ℝ} (hf : ContDiffAt ℝ 2 f (hypersphericalUnitDir d θ)) (i : Fin d) :
    deriv (fun t ↦ deriv (fun s ↦ f (hypersphericalUnitDir d (Function.update θ i s))) t) (θ i) =
      hypersphericalEta d θ i ^ 2 *
        fderiv ℝ (fderiv ℝ f) (hypersphericalUnitDir d θ)
          (hypersphericalThetaVec d θ i) (hypersphericalThetaVec d θ i) +
        hypersphericalEta d θ i *
          fderiv ℝ f (hypersphericalUnitDir d θ)
            (deriv (fun t ↦ hypersphericalThetaVec d (Function.update θ i t) i) (θ i)) := by
  have hf_ev : ∀ᶠ y in nhds (hypersphericalUnitDir d θ), DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hDF : DifferentiableAt ℝ (fderiv ℝ f) (hypersphericalUnitDir d θ) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hupd : Filter.Tendsto (Function.update θ i) (nhds (θ i)) (nhds θ) := by
    have ht := (hasDerivAt_update θ i (θ i)).continuousAt.tendsto
    rwa [Function.update_eq_self] at ht
  have hcont : Filter.Tendsto (fun t ↦ hypersphericalUnitDir d (Function.update θ i t))
      (nhds (θ i)) (nhds (hypersphericalUnitDir d θ)) :=
    ((contDiff_hypersphericalUnitDir d).continuous.continuousAt (x := θ)).tendsto.comp hupd
  have hev : (fun t ↦ deriv (fun s ↦ f (hypersphericalUnitDir d (Function.update θ i s))) t) =ᶠ[
      nhds (θ i)]
      fun t ↦ hypersphericalEta d θ i *
        fderiv ℝ f (hypersphericalUnitDir d (Function.update θ i t))
          (hypersphericalThetaVec d (Function.update θ i t) i) := by
    filter_upwards [hcont.eventually hf_ev] with t ht
    have hupd :
        (fun s ↦ hypersphericalUnitDir d (Function.update (Function.update θ i t) i s)) =
          fun s ↦ hypersphericalUnitDir d (Function.update θ i s) :=
      funext fun s ↦ by rw [Function.update_idem]
    have hdu := hasDerivAt_hypersphericalUnitDir_angle d (Function.update θ i t) i
    rw [hupd, Function.update_self, hypersphericalEta_update_self] at hdu
    have hd := ht.hasFDerivAt.comp_hasDerivAt t hdu
    change HasDerivAt (fun s ↦ f (hypersphericalUnitDir d (Function.update θ i s))) _ t at hd
    rw [hd.deriv, map_smul, smul_eq_mul]
  have hDF' : DifferentiableAt ℝ (fderiv ℝ f)
      (hypersphericalUnitDir d (Function.update θ i (θ i))) := by
    simpa [Function.update_eq_self] using hDF
  have hD := hDF'.hasFDerivAt.comp_hasDerivAt (θ i) (hasDerivAt_hypersphericalUnitDir_angle d θ i)
  have hθ :
      DifferentiableAt ℝ (fun t ↦ hypersphericalThetaVec d (Function.update θ i t) i) (θ i) :=
    ((contDiff_hypersphericalThetaVec d i).differentiable (by simp) _).comp _
      (hasDerivAt_update θ i (θ i)).differentiableAt
  have hclm := hD.clm_apply hθ.hasDerivAt
  change HasDerivAt (fun t ↦ fderiv ℝ f (hypersphericalUnitDir d (Function.update θ i t))
    (hypersphericalThetaVec d (Function.update θ i t) i)) _ (θ i) at hclm
  rw [hev.deriv_eq, deriv_const_mul_field, hclm.deriv]
  simp only [Function.comp_apply, Function.update_eq_self, map_smul, smul_apply, smul_eq_mul]; ring

/-- Bridge from coordinate spherical Laplacian `hypersphericalSphereLaplacian` to the intrinsic
Riemannian Laplace–Beltrami operator `TauCeti.Manifold.laplaceBeltrami` on `S^d`. -/
theorem hypersphericalSphereLaplacian_comp_unitDir_eq_laplaceBeltrami {d : ℕ}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {θ : Fin d → ℝ}
    (hsin : ∀ k : Fin d, 0 < (k : ℕ) → Real.sin (θ k) ≠ 0)
    (hf : ContDiffAt ℝ 2 f (hypersphericalUnitDir d θ)) :
    hypersphericalSphereLaplacian d (f ∘ hypersphericalUnitDir d) θ =
      TauCeti.Manifold.laplaceBeltrami (𝓡 d) (f ∘ ((↑) :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → EuclideanSpace ℝ (Fin (d + 1))))
        ⟨hypersphericalUnitDir d θ, hypersphericalUnitDir_mem_sphere d θ⟩ := by
  have hf_comp : ContDiffAt ℝ 2 (f ∘ hypersphericalUnitDir d) θ :=
    hf.comp θ ((contDiff_hypersphericalUnitDir d).of_le le_top).contDiffAt
  have hDF : DifferentiableAt ℝ (fderiv ℝ f) (hypersphericalUnitDir d θ) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hη : ∀ i : Fin d, hypersphericalEta d θ i ≠ 0 := hypersphericalEta_ne_zero hsin
  rw [hypersphericalSphereLaplacian_eq hsin hf_comp]
  simp_rw [Function.comp_apply, deriv_comp_unitDir_angle hf, deriv_deriv_comp_unitDir_angle hf]
  have hsum_eq :
      ∑ i : Fin d, (hypersphericalEta d θ i ^ 2)⁻¹ *
          ((hypersphericalEta d θ i ^ 2 *
              fderiv ℝ (fderiv ℝ f) (hypersphericalUnitDir d θ)
                (hypersphericalThetaVec d θ i) (hypersphericalThetaVec d θ i) +
            hypersphericalEta d θ i *
              fderiv ℝ f (hypersphericalUnitDir d θ)
                (deriv (fun t ↦ hypersphericalThetaVec d (Function.update θ i t) i) (θ i))) +
          (i : ℝ) * (Real.cos (θ i) / Real.sin (θ i)) *
            (hypersphericalEta d θ i *
              fderiv ℝ f (hypersphericalUnitDir d θ) (hypersphericalThetaVec d θ i))) =
        (∑ i : Fin d, fderiv ℝ (fderiv ℝ f) (hypersphericalUnitDir d θ)
            (hypersphericalThetaVec d θ i) (hypersphericalThetaVec d θ i)) +
          fderiv ℝ f (hypersphericalUnitDir d θ)
            (∑ i : Fin d,
              (((hypersphericalEta d θ i)⁻¹ * ((i : ℝ) * (Real.cos (θ i) / Real.sin (θ i)))) •
                  hypersphericalThetaVec d θ i +
                (hypersphericalEta d θ i)⁻¹ •
                  deriv (fun t ↦ hypersphericalThetaVec d (Function.update θ i t) i) (θ i))) := by
    rw [map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [map_add, map_smul, smul_eq_mul]; field_simp [hη i]; ring
  rw [hsum_eq, sum_hyperspherical_thetaVec_deriv d θ hsin, map_smul, smul_eq_mul]
  have hΔ : Δ f (hypersphericalUnitDir d θ) =
      fderiv ℝ (fderiv ℝ f) (hypersphericalUnitDir d θ)
          (hypersphericalUnitDir d θ) (hypersphericalUnitDir d θ) +
        ∑ i : Fin d, fderiv ℝ (fderiv ℝ f) (hypersphericalUnitDir d θ)
          (hypersphericalThetaVec d θ i) (hypersphericalThetaVec d θ i) := by
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (hypersphericalFrame d θ) hDF,
      Fintype.sum_option, hypersphericalFrame_none]
    congr 1
    · rw [fderiv_clm_apply hDF (differentiableAt_const _)]; simp
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hypersphericalFrame_some, fderiv_clm_apply hDF (differentiableAt_const _)]; simp
  rw [TauCeti.laplaceBeltrami_comp_coe_sphere (n := d) hf, hΔ]; ring

/-- Bridge from `hypersphericalMetricLaplacian` to the ambient Euclidean Laplacian `Δ` on
`EuclideanSpace ℝ (Fin (d + 1))`. -/
theorem hypersphericalMetricLaplacian_comp_eq_laplacian {d : ℕ}
    {v : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {r : ℝ} {θ : Fin d → ℝ}
    (hr : 0 < r) (hsin : ∀ k : Fin d, 0 < (k : ℕ) → Real.sin (θ k) ≠ 0)
    (hv : ContDiffAt ℝ 2 v (hypersphericalMap d r θ)) :
    hypersphericalMetricLaplacian d (fun r' θ' ↦ v (hypersphericalMap d r' θ')) r θ =
      Δ v (hypersphericalMap d r θ) := by
  let p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
    ⟨hypersphericalUnitDir d θ, hypersphericalUnitDir_mem_sphere d θ⟩
  have hrp : r • (p : EuclideanSpace ℝ (Fin (d + 1))) = hypersphericalMap d r θ := rfl
  have hpolar := TauCeti.laplacian_polar_decomp (n := d) (p := p) hr (hrp.symm ▸ hv)
  have hfr : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ v (r • y))
      (hypersphericalUnitDir d θ) :=
    (hrp ▸ hv).comp (hypersphericalUnitDir d θ)
      (((contDiff_const (c := r)).smul
        (contDiff_id : ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ y))).of_le
          le_top).contDiffAt
  have hsph := hypersphericalSphereLaplacian_comp_unitDir_eq_laplaceBeltrami hsin hfr
  have hcomp_v : ContDiffAt ℝ 2 (Function.uncurry fun r' θ' ↦ v (hypersphericalMap d r' θ'))
      (r, θ) := hv.comp (r, θ) ((contDiff_hypersphericalMap d).of_le le_top).contDiffAt
  rw [hypersphericalMetricLaplacian_eq hr.ne' hsin hcomp_v]
  change _ = _ at hpolar
  rw [hrp, show (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
      v (r • (q : EuclideanSpace ℝ (Fin (d + 1))))) =
      (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ v (r • y)) ∘ (↑) from rfl, ← hsph] at hpolar
  change Δ v (hypersphericalMap d r θ) =
      deriv (fun r' ↦ deriv (fun s ↦ v (hypersphericalMap d s θ)) r') r +
        (d : ℝ) / r * deriv (fun s ↦ v (hypersphericalMap d s θ)) r +
        1 / r ^ 2 * hypersphericalSphereLaplacian d (fun θ' ↦ v (hypersphericalMap d r θ')) θ
    at hpolar
  rw [hpolar]; ring

/-! ### 6. Low-Dimensional Bridges and Spherical Harmonic Witnesses -/

theorem hypersphericalUnitDir_two_eq_colatUnitRadial (θ φ : ℝ) :
    hypersphericalUnitDir 2 ![φ, θ] = WithLp.toLp 2 (colatUnitRadial θ φ) := by
  ext j; rw [colatUnitRadial_def, hypersphericalUnitDir_add_two]
  fin_cases j <;> simp [hypersphericalUnitDir_one]

theorem hypersphericalThetaVec_two_one_eq_colatUnitTheta (θ φ : ℝ) :
    hypersphericalThetaVec 2 ![φ, θ] 1 = WithLp.toLp 2 (colatUnitTheta θ φ) := by
  ext j; rw [colatUnitTheta_def, show (1 : Fin 2) = Fin.last 1 from rfl,
    hypersphericalThetaVec_add_two_last]
  fin_cases j <;> simp [hypersphericalUnitDir_one]

theorem hypersphericalThetaVec_two_zero_eq_colatUnitPhi (θ φ : ℝ) :
    hypersphericalThetaVec 2 ![φ, θ] 0 = WithLp.toLp 2 (colatUnitPhi φ) := by
  ext j; rw [colatUnitPhi_def, show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl,
    hypersphericalThetaVec_add_two_castSucc]
  fin_cases j <;> simp [hypersphericalThetaVec_one]

@[simp, grind =]
theorem hypersphericalEta_two_zero (θ φ : ℝ) :
    hypersphericalEta 2 ![φ, θ] 0 = Real.sin θ := by
  rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, hypersphericalEta_castSucc,
    show (0 : Fin 1) = Fin.last 0 from rfl, hypersphericalEta_last]; simp

@[simp, grind =]
theorem hypersphericalEta_two_one (θ φ : ℝ) :
    hypersphericalEta 2 ![φ, θ] 1 = 1 := hypersphericalEta_last 1 ![φ, θ]

@[simp, grind =]
theorem hypersphericalVolumeDensity_two (r θ φ : ℝ) :
    hypersphericalVolumeDensity 2 r ![φ, θ] = r ^ 2 * Real.sin θ := by
  simp [hypersphericalVolumeDensity_def, Fin.prod_univ_two]

private lemma update_pair_zero (φ θ s : ℝ) : Function.update ![φ, θ] 0 s = ![s, θ] := by
  ext i; fin_cases i <;> simp

private lemma update_pair_one (φ θ s : ℝ) : Function.update ![φ, θ] 1 s = ![φ, s] := by
  ext i; fin_cases i <;> simp

theorem hypersphericalGrad_two_eq_colatGrad (f : ℝ → ℝ → ℝ) (θ φ : ℝ) :
    ∑ i : Fin 2,
        ((hypersphericalEta 2 ![φ, θ] i)⁻¹ *
          deriv (fun s ↦ f (Function.update ![φ, θ] i s 1) (Function.update ![φ, θ] i s 0))
            (![φ, θ] i)) •
          hypersphericalThetaVec 2 ![φ, θ] i =
      WithLp.toLp 2 (colatGrad f θ φ) := by
  rw [Fin.sum_univ_two, hypersphericalEta_two_zero, hypersphericalEta_two_one, inv_one, one_mul,
    hypersphericalThetaVec_two_zero_eq_colatUnitPhi,
    hypersphericalThetaVec_two_one_eq_colatUnitTheta, colatGrad_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, update_pair_zero, update_pair_one,
    add_comm]; rfl

theorem hypersphericalSphereLaplacian_two_eq_colatLaplacian (f : ℝ → ℝ → ℝ) (θ φ : ℝ) :
    hypersphericalSphereLaplacian 2 (fun α ↦ f (α 1) (α 0)) ![φ, θ] = colatLaplacian f θ φ := by
  rw [hypersphericalSphereLaplacian_def, Fin.sum_univ_two, hypersphericalEta_two_zero,
    hypersphericalEta_two_one, colatLaplacian_def]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, inv_one, one_pow, one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, update_pair_zero, update_pair_one, add_comm]; ring

/-- Concrete `d = 3` spherical harmonic witness on `S³`: `cos θ_0 sin θ_1 sin θ_2` has
`Δ_{S³} = -3 * ·`. -/
theorem hypersphericalSphereLaplacian_three_harmonic {θ : Fin 3 → ℝ}
    (hsin : ∀ k : Fin 3, 0 < (k : ℕ) → Real.sin (θ k) ≠ 0) :
    hypersphericalSphereLaplacian 3
        (fun α ↦ Real.cos (α 0) * Real.sin (α 1) * Real.sin (α 2)) θ =
      -3 * (Real.cos (θ 0) * Real.sin (θ 1) * Real.sin (θ 2)) := by
  let p0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let coord₀ : EuclideanSpace ℝ (Fin 4) → ℝ := fun x ↦ x 0
  have hcoord : (fun α : Fin 3 → ℝ ↦ Real.cos (α 0) * Real.sin (α 1) * Real.sin (α 2)) =
      coord₀ ∘ hypersphericalUnitDir 3 := by
    ext α; change Real.cos (α 0) * Real.sin (α 1) * Real.sin (α 2) = hypersphericalUnitDir 3 α 0
    rw [hypersphericalUnitDir_zero_apply, hypersphericalEta_def,
      show Finset.Ioi (0 : Fin 3) = {1, 2} from by decide, Finset.prod_pair (by decide)]; ring
  have hcd : ContDiffAt ℝ 2 coord₀ (hypersphericalUnitDir 3 θ) := p0.contDiff.contDiffAt
  have hbridge := hypersphericalSphereLaplacian_comp_unitDir_eq_laplaceBeltrami (d := 3)
    (f := coord₀) hsin hcd
  rw [← hcoord] at hbridge; rw [hbridge, TauCeti.laplaceBeltrami_comp_coe_sphere (n := 3) hcd]
  have hF1 : fderiv ℝ coord₀ (hypersphericalUnitDir 3 θ) = p0 := p0.hasFDerivAt.fderiv
  have hF2 : fderiv ℝ (fderiv ℝ coord₀) (hypersphericalUnitDir 3 θ) = 0 := by
    have hc : fderiv ℝ coord₀ = fun _ ↦ p0 := by
      ext y v; exact congrArg (· v) (p0.hasFDerivAt.fderiv)
    rw [hc, fderiv_const_apply]
  rw [TauCeti.laplacian_eq_traceL, hF2, map_zero, hF1]
  simp only [zero_apply, sub_zero, zero_sub, p0, EuclideanSpace.coe_proj]
  change -((3 : ℝ) * hypersphericalUnitDir 3 θ 0) = _
  rw [show hypersphericalUnitDir 3 θ 0 = Real.cos (θ 0) * Real.sin (θ 1) * Real.sin (θ 2) from
    (congrFun hcoord θ).symm]; ring

/-- Radial harmonic witness in arbitrary dimension `d`: `Δ_{metric}(r²) = 2 (d + 1)`. -/
theorem hypersphericalMetricLaplacian_sq_radius {d : ℕ} {r : ℝ} {θ : Fin d → ℝ}
    (hr : 0 < r) (hsin : ∀ k : Fin d, 0 < (k : ℕ) → Real.sin (θ k) ≠ 0) :
    hypersphericalMetricLaplacian d (fun r' _ ↦ r' ^ 2) r θ = 2 * ((d : ℝ) + 1) := by
  have heq : (fun r' θ' ↦ r' ^ 2) = fun r' θ' ↦ ‖hypersphericalMap d r' θ'‖ ^ 2 := by
    ext r' θ'; rw [norm_hypersphericalMap, sq_abs]
  have hcd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ ‖y‖ ^ 2)
      (hypersphericalMap d r θ) := (contDiff_norm_sq ℝ).contDiffAt
  rw [heq, hypersphericalMetricLaplacian_comp_eq_laplacian hr hsin hcd, TauCeti.laplacian_norm_sq,
    finrank_euclideanSpace_fin]; push_cast; ring

/-- Concrete `d = 2` evaluation at `(r, φ, θ) = (1, 0, π / 2)`. -/
theorem hypersphericalFrame_two_pi_div_two_zero :
    hypersphericalUnitDir 2 ![0, Real.pi / 2] = WithLp.toLp 2 ![1, 0, 0] ∧
      hypersphericalThetaVec 2 ![0, Real.pi / 2] 1 = WithLp.toLp 2 ![0, 0, -1] ∧
      hypersphericalThetaVec 2 ![0, Real.pi / 2] 0 = WithLp.toLp 2 ![0, 1, 0] ∧
      hypersphericalVolumeDensity 2 1 ![0, Real.pi / 2] = 1 := by
  rw [hypersphericalUnitDir_two_eq_colatUnitRadial,
    hypersphericalThetaVec_two_one_eq_colatUnitTheta,
    hypersphericalThetaVec_two_zero_eq_colatUnitPhi,
    colatUnitRadial_pi_div_two_zero, colatUnitTheta_pi_div_two_zero, colatUnitPhi_zero,
    hypersphericalVolumeDensity_two]; simp

/-- Pole degeneracy witness: at `θ_1 = 0`, `hypersphericalEta 2 ![φ, 0] 0 = 0`. -/
theorem hypersphericalEta_pole_eq_zero (φ : ℝ) :
    hypersphericalEta 2 ![φ, 0] 0 = 0 := by
  simp [hypersphericalEta_two_zero]

end Geometry.Sphere
