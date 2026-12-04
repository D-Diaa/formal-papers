module

public import PaperLib.NumericalAnalysis.SphericalDesign.AreaRegularPartition
public import PaperLib.NumericalAnalysis.SphericalDesign.GivensRotation
public import PaperLib.NumericalAnalysis.SphericalDesign.SphericalGradient
public import PaperLib.NumericalAnalysis.SphericalDesign.TorusOscillation

/-!
# Marcinkiewicz–Zygmund $L^1$ Inequalities on the Unit Sphere

This module establishes the spherical $L^1$ Marcinkiewicz–Zygmund inequalities for area-regular
partitions of $S^d$ ($d \ge 1$) under standard Lean axioms:

1. **Isometry invariance of area-regular partitions**:
   `PaperLib.Quadrature.sphereIsometryEquiv`, geodesic-diameter invariance
   (`PaperLib.Quadrature.cellGeodesicDiam_map_linearIsometryEquiv`),
   `PaperLib.Quadrature.IsAreaRegularPartition.map_linearIsometryEquiv`, and mesh-norm invariance
   (`PaperLib.Quadrature.partitionNorm_map_linearIsometryEquiv`).
2. **$L^1$ Marcinkiewicz–Zygmund inequality for polynomials**: explicit radius
   `PaperLib.Quadrature.mzRadius` with `PaperLib.Quadrature.mzRadius_pos`,
   `PaperLib.Quadrature.marcinkiewiczZygmund_sphere_l1`, and existential form
   `PaperLib.Quadrature.exists_marcinkiewiczZygmund_sphere_l1`.
3. **$L^1$ Marcinkiewicz–Zygmund inequality for spherical gradients**: using the same radius
   `PaperLib.Quadrature.mzRadius`, `PaperLib.Quadrature.marcinkiewiczZygmund_sphericalGrad`,
   `PaperLib.Quadrature.exists_marcinkiewiczZygmund_sphericalGrad`, and the combined theorem
   `PaperLib.Quadrature.exists_marcinkiewiczZygmund_sphere_l1_and_sphericalGrad`.
4. **Degree-zero exactness and mesh sharpness**:
   `PaperLib.Quadrature.marcinkiewiczZygmund_sphere_l1_deg_zero`,
   `PaperLib.Quadrature.marcinkiewiczZygmund_sphericalGrad_deg_zero`,
   `PaperLib.Quadrature.not_marcinkiewiczZygmund_sphere_l1_without_mesh`, and
   `PaperLib.Quadrature.not_marcinkiewiczZygmund_sphericalGrad_without_mesh`.

## Main definitions

* `PaperLib.Quadrature.sphereIsometryEquiv`: restriction of a linear isometry equivalence of
  `ℝ^(d+1)` to `UnitSphere d`.
* `PaperLib.Quadrature.mzRadius`: explicit radius constant `r_d > 0` governing the mesh-norm
  threshold in the spherical $L^1$ Marcinkiewicz–Zygmund inequalities.

## Main results

* `PaperLib.Quadrature.sphereIsometryEquiv_apply`, `PaperLib.Quadrature.sphereIsometryEquiv_symm`,
  `PaperLib.Quadrature.sphericalDist_sphereIsometryEquiv`,
  `PaperLib.Quadrature.cellGeodesicDiam_map_linearIsometryEquiv`,
  `PaperLib.Quadrature.IsAreaRegularPartition.map_linearIsometryEquiv`,
  `PaperLib.Quadrature.partitionNorm_map_linearIsometryEquiv`: orthogonal invariance of spherical
  distances, cell diameters, area-regular partitions, and mesh norms.
* `PaperLib.Quadrature.mzRadius_pos`, `PaperLib.Quadrature.marcinkiewiczZygmund_sphere_l1`,
  `PaperLib.Quadrature.exists_marcinkiewiczZygmund_sphere_l1`: spherical $L^1$ Marcinkiewicz–Zygmund
  inequality for polynomials on area-regular partitions.
* `PaperLib.Quadrature.marcinkiewiczZygmund_sphericalGrad`,
  `PaperLib.Quadrature.exists_marcinkiewiczZygmund_sphericalGrad`,
  `PaperLib.Quadrature.exists_marcinkiewiczZygmund_sphere_l1_and_sphericalGrad`: spherical gradient
  $L^1$ Marcinkiewicz–Zygmund inequality and combined theorem.
* `PaperLib.Quadrature.marcinkiewiczZygmund_sphere_l1_deg_zero`,
  `PaperLib.Quadrature.marcinkiewiczZygmund_sphericalGrad_deg_zero`,
  `PaperLib.Quadrature.not_marcinkiewiczZygmund_sphere_l1_without_mesh`,
  `PaperLib.Quadrature.not_marcinkiewiczZygmund_sphericalGrad_without_mesh`: degree-zero exactness
  and mesh-condition sharpness witnesses.

## References

* F. Dai and Y. Xu, *Approximation Theory and Harmonic Analysis on Spheres and Balls*,
  Springer Monographs in Mathematics, Springer (2013), doi:10.1007/978-1-4614-6660-4.
* K. E. Atkinson and W. Han, *Spherical Harmonics and Approximations on the Unit Sphere: An
  Introduction*, Lecture Notes in Mathematics, Springer (2012), doi:10.1007/978-3-642-25983-8.
* H. N. Mhaskar, F. J. Narcowich, and J. D. Ward, *Spherical Marcinkiewicz-Zygmund inequalities
  and positive quadrature*, Math. Comp. **70** (2000), 1113–1130,
  doi:10.1090/s0025-5718-00-01240-0.

## Tags

Marcinkiewicz-Zygmund inequality, spherical design, area-regular partition, spherical gradient
-/

public section

noncomputable section

open Finset MeasureTheory Metric MvPolynomial Quadrature Set TauCeti TauCeti.Probability
open scoped RealInnerProductSpace

namespace PaperLib.Quadrature

/-! ### 1. Isometry Invariance of Area-Regular Partitions and Mesh Norm -/

/-- Restriction of a linear isometry equivalence of $\mathbb{R}^{d+1}$ to an isometric
equivalence of the unit sphere $S^d$. -/
def sphereIsometryEquiv {d : ℕ}
    (T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    UnitSphere d ≃ᵢ UnitSphere d where
  toFun x := ⟨T x.1, mem_sphere_zero_iff_norm.mpr (by
    rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.mp x.2)⟩
  invFun x := ⟨T.symm x.1, mem_sphere_zero_iff_norm.mpr (by
    rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.mp x.2)⟩
  left_inv x := Subtype.ext (T.left_inv x.1)
  right_inv x := Subtype.ext (T.right_inv x.1)
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ T.dist_map x.1 y.1

/-- Ambient Euclidean evaluation of `PaperLib.Quadrature.sphereIsometryEquiv`. -/
@[simp, grind =]
theorem sphereIsometryEquiv_apply {d : ℕ}
    (T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (x : UnitSphere d) :
    (sphereIsometryEquiv T x : EuclideanSpace ℝ (Fin (d + 1))) = T x.1 := by
  rfl

/-- Inverse formula for `PaperLib.Quadrature.sphereIsometryEquiv`. -/
@[simp, grind =]
theorem sphereIsometryEquiv_symm {d : ℕ}
    (T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    (sphereIsometryEquiv T).symm = sphereIsometryEquiv T.symm := by
  rfl

/-- Geodesic distance invariance under `PaperLib.Quadrature.sphereIsometryEquiv`. -/
@[simp, grind =]
theorem sphericalDist_sphereIsometryEquiv {d : ℕ}
    (T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (x y : UnitSphere d) :
    sphericalDist (sphereIsometryEquiv T x) (sphereIsometryEquiv T y) = sphericalDist x y := by
  simp only [sphericalDist_def, sphereIsometryEquiv_apply, LinearIsometryEquiv.inner_map_map]

private lemma map_sphereProbMeasure_sphereIsometryEquiv {d : ℕ}
    (T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    (sphereProbMeasure d).map (sphereIsometryEquiv T) = sphereProbMeasure d := by
  rw [sphereProbMeasure_def]
  exact T.map_uniformSphereMeasure

private lemma integral_sphereIsometryEquiv {d : ℕ}
    (T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    {f : UnitSphere d → ℝ} (hf : Continuous f) :
    ∫ x, f (sphereIsometryEquiv T x) ∂(sphereProbMeasure d) =
      ∫ x, f x ∂(sphereProbMeasure d) := by
  have hmap := integral_map (μ := sphereProbMeasure d)
    (sphereIsometryEquiv T).continuous.aemeasurable hf.aestronglyMeasurable
  rw [map_sphereProbMeasure_sphereIsometryEquiv] at hmap
  exact hmap.symm

/-- Geodesic diameter invariance under a linear isometry equivalence of $\mathbb{R}^{d+1}$. -/
theorem cellGeodesicDiam_map_linearIsometryEquiv {d : ℕ}
    (T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (S : Set (UnitSphere d)) :
    cellGeodesicDiam (sphereIsometryEquiv T '' S) = cellGeodesicDiam S := by
  rw [cellGeodesicDiam_def, cellGeodesicDiam_def]
  congr 1
  ext r
  constructor
  · rintro ⟨x', ⟨x, hx, rfl⟩, y', ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x, hx, y, hy, sphericalDist_sphereIsometryEquiv T x y⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨sphereIsometryEquiv T x, ⟨x, hx, rfl⟩, sphereIsometryEquiv T y, ⟨y, hy, rfl⟩,
      (sphericalDist_sphereIsometryEquiv T x y).symm⟩

/-- Invariance of `Quadrature.IsAreaRegularPartition` under any linear isometry equivalence of
$\mathbb{R}^{d+1}$. -/
theorem IsAreaRegularPartition.map_linearIsometryEquiv {d N : ℕ}
    {R : Fin N → Set (UnitSphere d)} (hR : IsAreaRegularPartition d N R)
    (T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    IsAreaRegularPartition d N (fun i ↦ sphereIsometryEquiv T '' R i) := by
  let e := sphereIsometryEquiv T
  have he_inj : Function.Injective e := e.injective
  have he_meas : ∀ S : Set (UnitSphere d), MeasurableSet S →
      sphereProbMeasure d (e '' S) = sphereProbMeasure d S := by
    intro S hS
    have hS' : MeasurableSet (e '' S) :=
      e.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr hS
    have hmap := Measure.map_apply (μ := sphereProbMeasure d) e.continuous.measurable hS'
    rw [map_sphereProbMeasure_sphereIsometryEquiv, he_inj.preimage_image] at hmap
    exact hmap
  rw [isAreaRegularPartition_iff]
  refine ⟨hR.one_le, fun i ↦ e.toHomeomorph.isClosed_image.mpr (hR.isClosed_cell i), ?_, ?_, ?_⟩
  · rw [← Set.image_iUnion, hR.iUnion_eq_univ, Set.image_univ, e.surjective.range_eq]
  · intro i j hij
    rw [← Set.image_inter he_inj,
      he_meas _ ((hR.isClosed_cell i).measurableSet.inter (hR.isClosed_cell j).measurableSet)]
    exact hR.inter_measure_zero hij
  · intro i
    rw [measureReal_def, he_meas _ (hR.isClosed_cell i).measurableSet, ← measureReal_def]
    exact hR.measureReal_eq i

/-- Invariance of `Quadrature.partitionNorm` under any linear isometry equivalence of
$\mathbb{R}^{d+1}$. -/
theorem partitionNorm_map_linearIsometryEquiv {d N : ℕ}
    (R : Fin N → Set (UnitSphere d))
    (T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    partitionNorm (fun i ↦ sphereIsometryEquiv T '' R i) = partitionNorm R := by
  by_cases hN : 1 ≤ N
  · simp only [partitionNorm_def, hN, ↓reduceDIte]
    congr 1
    ext i
    exact cellGeodesicDiam_map_linearIsometryEquiv T (R i)
  · simp only [partitionNorm_def, hN, ↓reduceDIte]

/-! ### 2. $L^1$ Marcinkiewicz–Zygmund Inequality for Spherical Polynomials -/

/-- Explicit radius constant $r_d > 0$ governing the partition mesh condition in the $L^1$
Marcinkiewicz–Zygmund inequalities for polynomials and spherical gradients on $S^d$. -/
def mzRadius (d : ℕ) : ℝ :=
  min (4 * (d : ℝ) * ((d : ℝ) + 1))⁻¹
    (1 / (6 * Real.pi * ((d : ℝ) + 1) *
      ((givensCount d : ℝ) * (3 : ℝ) ^ (givensCount d - 1) * 220)))

/-- Defining formula for `PaperLib.Quadrature.mzRadius`. -/
theorem mzRadius_def (d : ℕ) :
    mzRadius d =
      min (4 * (d : ℝ) * ((d : ℝ) + 1))⁻¹
        (1 / (6 * Real.pi * ((d : ℝ) + 1) *
          ((givensCount d : ℝ) * (3 : ℝ) ^ (givensCount d - 1) * 220))) := by
  rfl

/-- Strict positivity of `PaperLib.Quadrature.mzRadius d` for every $d \ge 1$. -/
theorem mzRadius_pos {d : ℕ} (hd : 1 ≤ d) : 0 < mzRadius d := by
  have : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hs_pos : (0 : ℝ) < givensCount d := Nat.cast_pos.mpr (one_le_givensCount hd)
  rw [mzRadius_def]
  exact lt_min (by positivity) (by positivity)

private lemma mzRadius_le_align_bound {d : ℕ} :
    mzRadius d ≤ (4 * (d : ℝ) * ((d : ℝ) + 1))⁻¹ := by
  rw [mzRadius_def]
  exact min_le_left _ _

private lemma mzRadius_le_osc_bound {d : ℕ} :
    mzRadius d ≤
      1 / (6 * Real.pi * ((d : ℝ) + 1) *
        ((givensCount d : ℝ) * (3 : ℝ) ^ (givensCount d - 1) * 220)) := by
  rw [mzRadius_def]
  exact min_le_right _ _

private lemma continuous_finset_prod_fun {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a u ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a u)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Spherical $L^1$ Marcinkiewicz–Zygmund Inequality (Polynomial Form)**: for $d \ge 1$,
$m \ge 1$, any area-regular $N$-partition $\mathcal{R}$ of $S^d$ with mesh norm
$\|\mathcal{R}\| < r_d / m$, any sample points $x_i \in R_i$, and any polynomial $P$ of total
degree at most $m$,
$$\frac{1}{2}\int_{S^d} |P|\,d\mu_d \le \frac{1}{N}\sum_{i=1}^N |P(x_i)| \le
\frac{3}{2}\int_{S^d} |P|\,d\mu_d.$$ -/
theorem marcinkiewiczZygmund_sphere_l1 {d m N : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    {R : Fin N → Set (UnitSphere d)} (hR : IsAreaRegularPartition d N R)
    (hmesh : partitionNorm R < mzRadius d / (m : ℝ))
    {x : Fin N → UnitSphere d} (hx : ∀ i : Fin N, x i ∈ R i)
    (P : MvPolynomial (Fin (d + 1)) ℝ) (hP : P.totalDegree ≤ m) :
    (1 / 2 : ℝ) * ∫ u, |sphereEval P u| ∂(sphereProbMeasure d) ≤
        (N : ℝ)⁻¹ * ∑ i : Fin N, |sphereEval P (x i)| ∧
      (N : ℝ)⁻¹ * ∑ i : Fin N, |sphereEval P (x i)| ≤
        (3 / 2 : ℝ) * ∫ u, |sphereEval P u| ∂(sphereProbMeasure d) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hrho_nn : 0 ≤ partitionNorm R := partitionNorm_nonneg R
  have hrho_le_mz : partitionNorm R < mzRadius d := by
    have hdiv : mzRadius d / (m : ℝ) ≤ mzRadius d :=
      div_le_self (mzRadius_pos hd).le hm_ge1
    exact hmesh.trans_le hdiv
  have hrho_align : partitionNorm R ≤ (4 * (d : ℝ) * ((d : ℝ) + 1))⁻¹ :=
    (hrho_le_mz.le).trans mzRadius_le_align_bound
  let s : ℕ := givensCount d
  let η : ℝ := 3 * Real.pi * ((d : ℝ) + 1) * partitionNorm R
  have hη_nn : 0 ≤ η := by dsimp only [η]; positivity
  let C_d : ℝ := (s : ℝ) * (3 : ℝ) ^ (s - 1) * 220
  have hs_ge1 : 1 ≤ s := one_le_givensCount hd
  have hC_ge_220 : 220 ≤ C_d := by
    have h1 : (1 : ℝ) ≤ s := by exact_mod_cast hs_ge1
    have h2 : (1 : ℝ) ≤ (3 : ℝ) ^ (s - 1) := one_le_pow₀ (by norm_num)
    dsimp only [C_d]
    nlinarith
  have : 0 < C_d := by linarith
  have hC_eta : C_d * ((m : ℝ) * η) ≤ 1 / 2 := by
    have h1 : partitionNorm R ≤
        (6 * Real.pi * ((d : ℝ) + 1) * C_d * (m : ℝ))⁻¹ := by
      have hmz := mzRadius_le_osc_bound (d := d)
      have hle : partitionNorm R ≤ mzRadius d / (m : ℝ) := hmesh.le
      calc partitionNorm R ≤ mzRadius d / (m : ℝ) := hle
        _ ≤ (1 / (6 * Real.pi * ((d : ℝ) + 1) * C_d)) / (m : ℝ) :=
            div_le_div_of_nonneg_right hmz hm_pos.le
        _ = (6 * Real.pi * ((d : ℝ) + 1) * C_d * (m : ℝ))⁻¹ := by
            rw [one_div, div_eq_mul_inv, ← mul_inv]
    have : 0 < 6 * Real.pi * ((d : ℝ) + 1) * C_d * (m : ℝ) := by positivity
    calc C_d * ((m : ℝ) * η)
        = (3 * Real.pi * ((d : ℝ) + 1) * C_d * (m : ℝ)) * partitionNorm R := by
          dsimp only [η]; ring
      _ ≤ (3 * Real.pi * ((d : ℝ) + 1) * C_d * (m : ℝ)) *
            (6 * Real.pi * ((d : ℝ) + 1) * C_d * (m : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / 2 := by field_simp; ring
  have hη_le_inv : η ≤ (m : ℝ)⁻¹ := by
    have hm_eta : (m : ℝ) * η ≤ (2 * C_d)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by positivity)]
      linarith
    have hinv_le : (2 * C_d)⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (by linarith)
    have hmul1 : (m : ℝ) * η ≤ 1 := hm_eta.trans hinv_le
    calc η = (m : ℝ)⁻¹ * ((m : ℝ) * η) := by field_simp
      _ ≤ (m : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hmul1 (by positivity)
      _ = (m : ℝ)⁻¹ := mul_one _
  let H : UnitSphere d × (Fin s → ℝ) → ℝ := fun p ↦
    |sphereEval P (sphereIsometryEquiv (givensProd d p.2) p.1)| * prodDvpOsc s m η p.2
  have hH_map_cont : Continuous (fun p : UnitSphere d × (Fin s → ℝ) ↦
      sphereIsometryEquiv (givensProd d p.2) p.1) := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_givensProd d).comp
      (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
  have hH_cont : Continuous H :=
    ((sphereEval P).continuous.abs.comp hH_map_cont).mul
      ((continuous_prodDvpOsc s m η).comp continuous_snd)
  have havg_cont : Continuous (fun u : UnitSphere d ↦ torusAvg s (fun φ ↦ H (u, φ))) :=
    continuous_torusAvg_uncurry s (H := fun u φ ↦ H (u, φ)) hH_cont
  have hpt_bound : ∀ (i : Fin N) (u : UnitSphere d), u ∈ R i →
      |sphereEval P (x i) - sphereEval P u| ≤ torusAvg s (fun φ ↦ H (u, φ)) := by
    intro i u hu
    have hdist : sphericalDist (x i) u ≤ (4 * (d : ℝ) * ((d : ℝ) + 1))⁻¹ :=
      (sphericalDist_le_partitionNorm R (hx i) hu).trans hrho_align
    obtain ⟨θ, hθ_bd, hθ_eq⟩ := givensProd_eq_of_sphericalDist_le hd (x i) u hdist
    have hθ_Icc : ∀ r : Fin s, θ r ∈ Set.Icc (-η) η := fun r ↦ abs_le.mp <|
      (hθ_bd r).trans (mul_le_mul_of_nonneg_left
        (sphericalDist_le_partitionNorm R (hx i) hu) (by positivity))
    let g : (Fin s → ℝ) → ℝ := fun φ ↦
      sphereEval P (sphereIsometryEquiv (givensProd d φ) u)
    have hg_cont : Continuous g := by
      refine (sphereEval P).continuous.comp (Continuous.subtype_mk ?_ _)
      exact (continuous_givensProd d).comp (continuous_id.prodMk continuous_const)
    have hg_trig : ∀ (r : Fin s) (φ : Fin s → ℝ),
        Complex.IsTrigPolyDegLE m (fun t ↦ (g (Function.update φ r t) : ℂ)) :=
      fun r φ ↦ isTrigPolyDegLE_sphereEval_givensProd_update hP φ r u
    have hg_zero : g 0 = sphereEval P u := by
      dsimp only [g]
      congr 1
      ext j
      change givensProd d 0 u.1 j = u.1 j
      rw [givensProd_zero]
      rfl
    have hg_theta : g θ = sphereEval P (x i) := by
      dsimp only [g]
      congr 1
      exact Subtype.ext hθ_eq
    have hrep_theta := torusAvg_reproducing hm hg_cont hg_trig θ
    have hrep_zero : torusAvg s (fun φ ↦ g φ * ∏ r : Fin s, deLaValleePoussinKernel m (-φ r)) =
        g 0 := by
      simpa only [Pi.zero_apply, zero_sub] using torusAvg_reproducing hm hg_cont hg_trig 0
    have hkern_cont : Continuous (fun φ : Fin s → ℝ ↦
        g φ * ∏ r : Fin s, deLaValleePoussinKernel m (θ r - φ r)) :=
      hg_cont.mul <| continuous_finset_prod_fun Finset.univ fun r _ ↦
        (continuous_deLaValleePoussinKernel m).comp (continuous_const.sub (continuous_apply r))
    have hkern_cont_neg : Continuous (fun φ : Fin s → ℝ ↦
        g φ * ∏ r : Fin s, deLaValleePoussinKernel m (-φ r)) :=
      hg_cont.mul <| continuous_finset_prod_fun Finset.univ fun r _ ↦
        (continuous_deLaValleePoussinKernel m).comp (continuous_apply r).neg
    have hdiff_eq : sphereEval P (x i) - sphereEval P u =
        torusAvg s (fun φ ↦ g φ *
          ((∏ r : Fin s, deLaValleePoussinKernel m (θ r - φ r)) -
            ∏ r : Fin s, deLaValleePoussinKernel m (-φ r))) := by
      rw [← hg_theta, ← hg_zero, ← hrep_theta, ← hrep_zero,
        ← torusAvg_sub s hkern_cont hkern_cont_neg]
      congr 1; ext φ; ring
    have hdiff_cont : Continuous (fun φ : Fin s → ℝ ↦
        g φ * ((∏ r : Fin s, deLaValleePoussinKernel m (θ r - φ r)) -
          ∏ r : Fin s, deLaValleePoussinKernel m (-φ r))) := by
      refine hg_cont.mul ((continuous_finset_prod_fun Finset.univ fun r _ ↦ ?_).sub
        (continuous_finset_prod_fun Finset.univ fun r _ ↦ ?_))
      · exact (continuous_deLaValleePoussinKernel m).comp
          (continuous_const.sub (continuous_apply r))
      · exact (continuous_deLaValleePoussinKernel m).comp (continuous_apply r).neg
    have hH_u_cont : Continuous (fun φ : Fin s → ℝ ↦ H (u, φ)) :=
      hH_cont.comp (continuous_const.prodMk continuous_id)
    rw [hdiff_eq]
    refine (abs_torusAvg_le s hdiff_cont).trans ?_
    refine torusAvg_mono s hdiff_cont.abs hH_u_cont fun φ ↦ ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_prod_dvp_sub_le hη_nn hθ_Icc) (abs_nonneg _)
  let I_P : ℝ := ∫ u, |sphereEval P u| ∂(sphereProbMeasure d)
  have hI_nn : 0 ≤ I_P := integral_nonneg fun _ ↦ abs_nonneg _
  have hP_int : Integrable (fun u : UnitSphere d ↦ |sphereEval P u|) (sphereProbMeasure d) :=
    (sphereEval P).continuous.abs.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have havg_int : Integrable (fun u : UnitSphere d ↦ torusAvg s (fun φ ↦ H (u, φ)))
      (sphereProbMeasure d) :=
    havg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdiff_sum : (N : ℝ)⁻¹ * ∑ i : Fin N, |sphereEval P (x i)| - I_P =
      ∑ i : Fin N, ∫ u in R i,
        (|sphereEval P (x i)| - |sphereEval P u|) ∂(sphereProbMeasure d) := by
    have hleft : (N : ℝ)⁻¹ * ∑ i : Fin N, |sphereEval P (x i)| =
        ∑ i : Fin N, ∫ _ in R i, |sphereEval P (x i)| ∂(sphereProbMeasure d) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [setIntegral_const, hR.measureReal_eq i, smul_eq_mul]
    have hright : I_P = ∑ i : Fin N, ∫ u in R i, |sphereEval P u| ∂(sphereProbMeasure d) :=
      (hR.sum_setIntegral_eq (sphereEval P).continuous.abs).symm
    rw [hleft, hright, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (integral_sub (integrable_const _) hP_int.integrableOn).symm
  have hcell_bound : ∀ i : Fin N,
      |∫ u in R i, (|sphereEval P (x i)| - |sphereEval P u|) ∂(sphereProbMeasure d)| ≤
        ∫ u in R i, torusAvg s (fun φ ↦ H (u, φ)) ∂(sphereProbMeasure d) := by
    intro i
    refine (abs_integral_le_integral_abs).trans ?_
    refine setIntegral_mono_on ?_ havg_int.integrableOn (hR.isClosed_cell i).measurableSet ?_
    · exact ((integrable_const _).sub hP_int.integrableOn).abs
    · intro u hu
      exact (abs_abs_sub_abs_le_abs_sub _ _).trans (hpt_bound i u hu)
  have hint_avg_eq :
      (∫ u, torusAvg s (fun φ ↦ H (u, φ)) ∂(sphereProbMeasure d)) =
        I_P * torusAvg s (prodDvpOsc s m η) := by
    rw [integral_torusAvg_comm hH_cont]
    have hinner : ∀ φ : Fin s → ℝ,
        (∫ u, H (u, φ) ∂(sphereProbMeasure d)) = I_P * prodDvpOsc s m η φ := by
      intro φ
      dsimp only [H]
      rw [integral_mul_const]
      congr 1
      exact integral_sphereIsometryEquiv (givensProd d φ) (sphereEval P).continuous.abs
    simp_rw [hinner]
    exact torusAvg_const_mul s I_P
  have hosc_le : torusAvg s (prodDvpOsc s m η) ≤ 1 / 2 :=
    (torusAvg_prodDvpOsc_le hm hη_nn hη_le_inv).trans (by
      calc (s : ℝ) * (3 : ℝ) ^ (s - 1) * (220 * (m : ℝ) * η)
          = C_d * ((m : ℝ) * η) := by dsimp only [C_d]; ring
        _ ≤ 1 / 2 := hC_eta)
  have herr_le : |(N : ℝ)⁻¹ * ∑ i : Fin N, |sphereEval P (x i)| - I_P| ≤ (1 / 2 : ℝ) * I_P := by
    calc |(N : ℝ)⁻¹ * ∑ i : Fin N, |sphereEval P (x i)| - I_P|
        = |∑ i : Fin N, ∫ u in R i, (|sphereEval P (x i)| - |sphereEval P u|)
            ∂(sphereProbMeasure d)| := by rw [hdiff_sum]
      _ ≤ ∑ i : Fin N, |∫ u in R i, (|sphereEval P (x i)| - |sphereEval P u|)
            ∂(sphereProbMeasure d)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin N, ∫ u in R i, torusAvg s (fun φ ↦ H (u, φ)) ∂(sphereProbMeasure d) :=
          Finset.sum_le_sum fun i _ ↦ hcell_bound i
      _ = ∫ u, torusAvg s (fun φ ↦ H (u, φ)) ∂(sphereProbMeasure d) :=
          hR.sum_setIntegral_eq havg_cont
      _ = I_P * torusAvg s (prodDvpOsc s m η) := hint_avg_eq
      _ ≤ I_P * (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hosc_le hI_nn
      _ = (1 / 2 : ℝ) * I_P := mul_comm _ _
  obtain ⟨hl, hr⟩ := abs_sub_le_iff.mp herr_le
  exact ⟨by linarith, by linarith⟩

/-- Existential form of the spherical $L^1$ Marcinkiewicz–Zygmund inequality
`PaperLib.Quadrature.marcinkiewiczZygmund_sphere_l1`. -/
theorem exists_marcinkiewiczZygmund_sphere_l1 {d : ℕ} (hd : 1 ≤ d) :
    ∃ r_d > 0, ∀ {m N : ℕ}, 1 ≤ m →
      ∀ {R : Fin N → Set (UnitSphere d)}, IsAreaRegularPartition d N R →
        partitionNorm R < r_d / (m : ℝ) →
        ∀ {x : Fin N → UnitSphere d}, (∀ i : Fin N, x i ∈ R i) →
          ∀ P : MvPolynomial (Fin (d + 1)) ℝ, P.totalDegree ≤ m →
            (1 / 2 : ℝ) * ∫ u, |sphereEval P u| ∂(sphereProbMeasure d) ≤
                (N : ℝ)⁻¹ * ∑ i : Fin N, |sphereEval P (x i)| ∧
              (N : ℝ)⁻¹ * ∑ i : Fin N, |sphereEval P (x i)| ≤
                (3 / 2 : ℝ) * ∫ u, |sphereEval P u| ∂(sphereProbMeasure d) :=
  ⟨mzRadius d, mzRadius_pos hd, fun hm _ hR hmesh _ hx P hP ↦
    marcinkiewiczZygmund_sphere_l1 hd hm hR hmesh hx P hP⟩

/-! ### 3. $L^1$ Marcinkiewicz–Zygmund Inequality for Spherical Gradients -/

private lemma sum_sq_le_sq_sum {ι : Type*} (S : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ S, 0 ≤ f i) :
    ∑ i ∈ S, f i ^ 2 ≤ (∑ i ∈ S, f i) ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a u)
    have hu0 : 0 ≤ ∑ i ∈ u, f i :=
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hmul : 0 ≤ 2 * f a * ∑ i ∈ u, f i := by positivity
    linarith [ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma norm_euclidean_le_sum_abs {d : ℕ} (v : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖v‖ ≤ ∑ k : Fin (d + 1), |v k| := by
  rw [← sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
    EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [Real.norm_eq_abs]
  exact sum_sq_le_sq_sum Finset.univ fun _ _ ↦ abs_nonneg _

private lemma sum_abs_le_sqrt_mul_norm_euclidean {d : ℕ} (v : EuclideanSpace ℝ (Fin (d + 1))) :
    ∑ k : Fin (d + 1), |v k| ≤ Real.sqrt ((d : ℝ) + 1) * ‖v‖ := by
  rw [← sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity),
    mul_pow, Real.sq_sqrt (by positivity), EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [Real.norm_eq_abs, sq_abs]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin (d + 1) ↦ (1 : ℝ)) (fun k ↦ |v k|)
  simpa using hcs

private lemma integrable_finset_sum_fun {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a u)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∑ i ∈ s, ∫ x, f i x ∂μ) = ∫ x, (∑ i ∈ s, f i x) ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi),
      integral_add (hf a (Finset.mem_insert_self a u))
        (integrable_finset_sum_fun u fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- **Spherical Gradient $L^1$ Marcinkiewicz–Zygmund Inequality**: for $d \ge 1$ and
$m \in \mathbb{N}$, any area-regular $N$-partition $\mathcal{R}$ of $S^d$ with mesh norm
$\|\mathcal{R}\| < r_d / (m + 1)$ (for the same constant $r_d = \mathrm{mzRadius}\;d$), any sample
points $x_i \in R_i$, and any $P \in \mathrm{Pol}_m(S^d)$,
$$\frac{1}{3\sqrt{d}}\int_{S^d} \|\nabla P\|\,d\mu_d \le
\frac{1}{N}\sum_{i=1}^N \|\nabla P(x_i)\| \le
3\sqrt{d}\int_{S^d} \|\nabla P\|\,d\mu_d.$$ -/
theorem marcinkiewiczZygmund_sphericalGrad {d m N : ℕ} (hd : 1 ≤ d)
    {R : Fin N → Set (UnitSphere d)} (hR : IsAreaRegularPartition d N R)
    (hmesh : partitionNorm R < mzRadius d / ((m : ℝ) + 1))
    {x : Fin N → UnitSphere d} (hx : ∀ i : Fin N, x i ∈ R i)
    {P : C(UnitSphere d, ℝ)} (hP : P ∈ unitSpherePolySubmodule d m) :
    (3 * Real.sqrt d)⁻¹ * ∫ u, ‖sphericalGrad P u‖ ∂(sphereProbMeasure d) ≤
        (N : ℝ)⁻¹ * ∑ i : Fin N, ‖sphericalGrad P (x i)‖ ∧
      (N : ℝ)⁻¹ * ∑ i : Fin N, ‖sphericalGrad P (x i)‖ ≤
        (3 * Real.sqrt d) * ∫ u, ‖sphericalGrad P u‖ ∂(sphereProbMeasure d) := by
  have hmesh' : partitionNorm R < mzRadius d / ((m + 1 : ℕ) : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using hmesh
  have hcoord_mz : ∀ k : Fin (d + 1),
      (1 / 2 : ℝ) * ∫ u, |sphericalGrad P u k| ∂(sphereProbMeasure d) ≤
          (N : ℝ)⁻¹ * ∑ i : Fin N, |sphericalGrad P (x i) k| ∧
        (N : ℝ)⁻¹ * ∑ i : Fin N, |sphericalGrad P (x i) k| ≤
          (3 / 2 : ℝ) * ∫ u, |sphericalGrad P u k| ∂(sphereProbMeasure d) := by
    intro k
    obtain ⟨Q, hQ_deg, hQ_eq⟩ := exists_mvPolynomial_sphericalGrad_coord hP k
    have hmz := marcinkiewiczZygmund_sphere_l1 hd (Nat.le_add_left 1 m) hR hmesh' hx Q hQ_deg
    simpa only [hQ_eq] using hmz
  have hgrad_cont : Continuous (sphericalGrad P) := continuous_sphericalGrad_of_mem hP
  have hcoord_int : ∀ k : Fin (d + 1),
      Integrable (fun u : UnitSphere d ↦ |sphericalGrad P u k|) (sphereProbMeasure d) := fun k ↦
    (((PiLp.continuous_apply 2 (fun _ : Fin (d + 1) ↦ ℝ) k).comp hgrad_cont).abs
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum_int :
      (∑ k : Fin (d + 1), ∫ u, |sphericalGrad P u k| ∂(sphereProbMeasure d)) =
        ∫ u, (∑ k : Fin (d + 1), |sphericalGrad P u k|) ∂(sphereProbMeasure d) :=
    integral_finset_sum_fun Finset.univ fun k _ ↦ hcoord_int k
  let J : ℝ := ∫ u, ‖sphericalGrad P u‖ ∂(sphereProbMeasure d)
  let S : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, ‖sphericalGrad P (x i)‖
  let J_sum : ℝ := ∫ u, (∑ k : Fin (d + 1), |sphericalGrad P u k|) ∂(sphereProbMeasure d)
  let S_sum : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ k : Fin (d + 1), |sphericalGrad P (x i) k|
  have hS_sum_eq :
      (∑ k : Fin (d + 1), (N : ℝ)⁻¹ * ∑ i : Fin N, |sphericalGrad P (x i) k|) = S_sum := by
    rw [← Finset.mul_sum, Finset.sum_comm]
  have h_sum_mz : (1 / 2 : ℝ) * J_sum ≤ S_sum ∧ S_sum ≤ (3 / 2 : ℝ) * J_sum := by
    have hl := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ (hcoord_mz k).1
    have hr := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ (hcoord_mz k).2
    rw [← Finset.mul_sum, hsum_int, hS_sum_eq] at hl
    rw [hS_sum_eq, ← Finset.mul_sum, hsum_int] at hr
    exact ⟨hl, hr⟩
  have hnorm_int :
      Integrable (fun u : UnitSphere d ↦ ‖sphericalGrad P u‖) (sphereProbMeasure d) :=
    hgrad_cont.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum_abs_int :
      Integrable (fun u : UnitSphere d ↦ ∑ k : Fin (d + 1), |sphericalGrad P u k|)
        (sphereProbMeasure d) :=
    integrable_finset_sum_fun Finset.univ fun k _ ↦ hcoord_int k
  have hJ_le_Jsum : J ≤ J_sum :=
    integral_mono hnorm_int hsum_abs_int fun u ↦ norm_euclidean_le_sum_abs (sphericalGrad P u)
  have hJsum_le_J : J_sum ≤ Real.sqrt ((d : ℝ) + 1) * J := by
    calc J_sum ≤ ∫ u, (Real.sqrt ((d : ℝ) + 1) * ‖sphericalGrad P u‖) ∂(sphereProbMeasure d) :=
          integral_mono hsum_abs_int (hnorm_int.const_mul _) fun u ↦
            sum_abs_le_sqrt_mul_norm_euclidean (sphericalGrad P u)
      _ = Real.sqrt ((d : ℝ) + 1) * J := integral_const_mul _ _
  have hS_le_Ssum : S ≤ S_sum :=
    mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ ↦ norm_euclidean_le_sum_abs (sphericalGrad P (x i)))
      (by positivity)
  have hSsum_le_S : S_sum ≤ Real.sqrt ((d : ℝ) + 1) * S := by
    calc S_sum ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, Real.sqrt ((d : ℝ) + 1) * ‖sphericalGrad P (x i)‖ :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦
              sum_abs_le_sqrt_mul_norm_euclidean (sphericalGrad P (x i)))
            (by positivity)
      _ = Real.sqrt ((d : ℝ) + 1) * S := by rw [← Finset.mul_sum]; ring
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h2_sqrt : 2 * Real.sqrt ((d : ℝ) + 1) ≤ 3 * Real.sqrt d := by
    rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, mul_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt hd_pos.le]
    nlinarith
  have h32_sqrt : (3 / 2 : ℝ) * Real.sqrt ((d : ℝ) + 1) ≤ 3 * Real.sqrt d := by
    linarith [Real.sqrt_nonneg ((d : ℝ) + 1)]
  have hS_nn : 0 ≤ S := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hJ_nn : 0 ≤ J := integral_nonneg fun _ ↦ norm_nonneg _
  have hlower : (3 * Real.sqrt d)⁻¹ * J ≤ S := by
    have hmul : J ≤ (3 * Real.sqrt d) * S := calc
      J ≤ J_sum := hJ_le_Jsum
      _ ≤ 2 * S_sum := by linarith [h_sum_mz.1]
      _ ≤ 2 * (Real.sqrt ((d : ℝ) + 1) * S) := by linarith
      _ = (2 * Real.sqrt ((d : ℝ) + 1)) * S := by ring
      _ ≤ (3 * Real.sqrt d) * S := mul_le_mul_of_nonneg_right h2_sqrt hS_nn
    have hpos : 0 < 3 * Real.sqrt d := by positivity
    calc (3 * Real.sqrt d)⁻¹ * J ≤ (3 * Real.sqrt d)⁻¹ * ((3 * Real.sqrt d) * S) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = S := by field_simp [hpos.ne']
  have hupper : S ≤ (3 * Real.sqrt d) * J := calc
    S ≤ S_sum := hS_le_Ssum
    _ ≤ (3 / 2 : ℝ) * J_sum := h_sum_mz.2
    _ ≤ (3 / 2 : ℝ) * (Real.sqrt ((d : ℝ) + 1) * J) := by linarith
    _ = ((3 / 2 : ℝ) * Real.sqrt ((d : ℝ) + 1)) * J := by ring
    _ ≤ (3 * Real.sqrt d) * J := mul_le_mul_of_nonneg_right h32_sqrt hJ_nn
  exact ⟨hlower, hupper⟩

/-- Existential form of `PaperLib.Quadrature.marcinkiewiczZygmund_sphericalGrad`. -/
theorem exists_marcinkiewiczZygmund_sphericalGrad {d : ℕ} (hd : 1 ≤ d) :
    ∃ r_d > 0, ∀ {m N : ℕ} {R : Fin N → Set (UnitSphere d)},
      IsAreaRegularPartition d N R → partitionNorm R < r_d / ((m : ℝ) + 1) →
      ∀ {x : Fin N → UnitSphere d}, (∀ i : Fin N, x i ∈ R i) →
        ∀ {P : C(UnitSphere d, ℝ)}, P ∈ unitSpherePolySubmodule d m →
          (3 * Real.sqrt d)⁻¹ * ∫ u, ‖sphericalGrad P u‖ ∂(sphereProbMeasure d) ≤
              (N : ℝ)⁻¹ * ∑ i : Fin N, ‖sphericalGrad P (x i)‖ ∧
            (N : ℝ)⁻¹ * ∑ i : Fin N, ‖sphericalGrad P (x i)‖ ≤
              (3 * Real.sqrt d) * ∫ u, ‖sphericalGrad P u‖ ∂(sphereProbMeasure d) :=
  ⟨mzRadius d, mzRadius_pos hd, fun {_ _ _} hR hmesh {_} hx {_} hP ↦
    marcinkiewiczZygmund_sphericalGrad hd hR hmesh hx hP⟩

/-- Combined polynomial and spherical-gradient $L^1$ Marcinkiewicz–Zygmund theorem sharing a
single dimension-dependent mesh constant $r_d > 0$. -/
theorem exists_marcinkiewiczZygmund_sphere_l1_and_sphericalGrad {d : ℕ} (hd : 1 ≤ d) :
    ∃ r_d > 0,
      (∀ {m N : ℕ}, 1 ≤ m → ∀ {R : Fin N → Set (UnitSphere d)},
        IsAreaRegularPartition d N R → partitionNorm R < r_d / (m : ℝ) →
        ∀ {x : Fin N → UnitSphere d}, (∀ i : Fin N, x i ∈ R i) →
          ∀ P : MvPolynomial (Fin (d + 1)) ℝ, P.totalDegree ≤ m →
            (1 / 2 : ℝ) * ∫ u, |sphereEval P u| ∂(sphereProbMeasure d) ≤
                (N : ℝ)⁻¹ * ∑ i : Fin N, |sphereEval P (x i)| ∧
              (N : ℝ)⁻¹ * ∑ i : Fin N, |sphereEval P (x i)| ≤
                (3 / 2 : ℝ) * ∫ u, |sphereEval P u| ∂(sphereProbMeasure d)) ∧
      (∀ {m N : ℕ} {R : Fin N → Set (UnitSphere d)},
        IsAreaRegularPartition d N R → partitionNorm R < r_d / ((m : ℝ) + 1) →
        ∀ {x : Fin N → UnitSphere d}, (∀ i : Fin N, x i ∈ R i) →
          ∀ {P : C(UnitSphere d, ℝ)}, P ∈ unitSpherePolySubmodule d m →
            (3 * Real.sqrt d)⁻¹ * ∫ u, ‖sphericalGrad P u‖ ∂(sphereProbMeasure d) ≤
                (N : ℝ)⁻¹ * ∑ i : Fin N, ‖sphericalGrad P (x i)‖ ∧
              (N : ℝ)⁻¹ * ∑ i : Fin N, ‖sphericalGrad P (x i)‖ ≤
                (3 * Real.sqrt d) * ∫ u, ‖sphericalGrad P u‖ ∂(sphereProbMeasure d)) :=
  ⟨mzRadius d, mzRadius_pos hd,
    fun {_ _} hm {_} hR hmesh {_} hx P hP ↦
      marcinkiewiczZygmund_sphere_l1 hd hm hR hmesh hx P hP,
    fun {_ _ _} hR hmesh {_} hx {_} hP ↦
      marcinkiewiczZygmund_sphericalGrad hd hR hmesh hx hP⟩

/-! ### 4. Base-Degree Exactness and Mesh-Condition Sharpness -/

/-- Exact $m = 0$ identity for `PaperLib.Quadrature.marcinkiewiczZygmund_sphere_l1`: constant
polynomials have equal $L^1(\mu_d)$ integral and unweighted empirical average for every nonempty
sample. -/
theorem marcinkiewiczZygmund_sphere_l1_deg_zero {d N : ℕ} (hN : 1 ≤ N)
    (x : Fin N → UnitSphere d) (c : ℝ) :
    (N : ℝ)⁻¹ * ∑ i : Fin N, |sphereEval (C c) (x i)| =
      ∫ u, |sphereEval (C c) u| ∂(sphereProbMeasure d) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hleft : ∀ i : Fin N, |sphereEval (C c) (x i)| = |c| := fun i ↦ by
    simp
  have hint : (fun u : UnitSphere d ↦ |sphereEval (C c) u|) = fun _ ↦ |c| := by
    ext u; simp
  simp_rw [hleft, hint, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    integral_const, smul_eq_mul]
  have huniv : (sphereProbMeasure d).real Set.univ = 1 := by simp
  rw [huniv, one_mul]
  exact inv_mul_cancel_left₀ hN_ne _

/-- Exact $m = 0$ vanishing of the spherical gradient in
`PaperLib.Quadrature.marcinkiewiczZygmund_sphericalGrad`: for every $P \in \mathrm{Pol}_0(S^d)$,
both the spherical gradient integral and any empirical average equal $0$. -/
theorem marcinkiewiczZygmund_sphericalGrad_deg_zero {d N : ℕ}
    (x : Fin N → UnitSphere d) {P : C(UnitSphere d, ℝ)}
    (hP : P ∈ unitSpherePolySubmodule d 0) :
    (N : ℝ)⁻¹ * ∑ i : Fin N, ‖sphericalGrad P (x i)‖ = 0 ∧
      ∫ u, ‖sphericalGrad P u‖ ∂(sphereProbMeasure d) = 0 := by
  obtain ⟨P₀, hP₀_deg, rfl⟩ := mem_unitSpherePolySubmodule_iff.mp hP
  have hC : P₀ = C (constantCoeff P₀) :=
    totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hP₀_deg)
  have hzero : ∀ u : UnitSphere d, sphericalGrad (sphereEval P₀) u = 0 := by
    intro u
    rw [sphericalGrad_sphereEval, hC]
    have hgrad0 : (C (constantCoeff P₀)).euclideanGrad u.1 = 0 := by
      ext j
      change eval (fun i ↦ u.1 i) (pderiv j (C (constantCoeff P₀))) = 0
      simp
    simp [hgrad0]
  simp [hzero]

private lemma integral_pos_of_continuous_nonneg_pos_at {d : ℕ} {g : UnitSphere d → ℝ}
    (hg : Continuous g) (hnn : ∀ u, 0 ≤ g u) {u₀ : UnitSphere d} (hu₀ : 0 < g u₀) :
    0 < ∫ u, g u ∂(sphereProbMeasure d) := by
  let U : Set (UnitSphere d) := {u : UnitSphere d | g u₀ / 2 < g u}
  have hU_open : IsOpen U := isOpen_lt continuous_const hg
  have hu₀_mem : u₀ ∈ U := by change g u₀ / 2 < g u₀; linarith
  have hU_pos : 0 < sphereProbMeasure d U :=
    hU_open.measure_pos (sphereProbMeasure d) ⟨u₀, hu₀_mem⟩
  have hU_real_pos : 0 < (sphereProbMeasure d).real U := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hU_pos.ne' (measure_ne_top _ _)
  have hg_int : Integrable g (sphereProbMeasure d) :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 : (g u₀ / 2) * (sphereProbMeasure d).real U =
      ∫ _ in U, (g u₀ / 2) ∂(sphereProbMeasure d) := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  have h2 : ∫ _ in U, (g u₀ / 2) ∂(sphereProbMeasure d) ≤
      ∫ u in U, g u ∂(sphereProbMeasure d) :=
    setIntegral_mono_on (integrable_const _) hg_int.integrableOn hU_open.measurableSet
      fun u hu ↦ le_of_lt hu
  have h3 : ∫ u in U, g u ∂(sphereProbMeasure d) ≤ ∫ u, g u ∂(sphereProbMeasure d) :=
    setIntegral_le_integral hg_int (Filter.Eventually.of_forall hnn)
  have hprod_pos : 0 < (g u₀ / 2) * (sphereProbMeasure d).real U := by positivity
  linarith

/-- Sharpness of the mesh-norm hypothesis in
`PaperLib.Quadrature.marcinkiewiczZygmund_sphere_l1`: for every $d \ge 1$, the single-cell
partition $\{S^d\}$ is area-regular, yet there exist sample points $x_0 \in S^d$ and a
degree-$1$ polynomial $P$ violating the lower Marcinkiewicz–Zygmund bound. -/
theorem not_marcinkiewiczZygmund_sphere_l1_without_mesh {d : ℕ} (hd : 1 ≤ d) :
    ∃ (R : Fin 1 → Set (UnitSphere d)) (x : Fin 1 → UnitSphere d)
      (P : MvPolynomial (Fin (d + 1)) ℝ),
      IsAreaRegularPartition d 1 R ∧ (∀ i, x i ∈ R i) ∧ P.totalDegree ≤ 1 ∧
        ¬ ((1 / 2 : ℝ) * ∫ u, |sphereEval P u| ∂(sphereProbMeasure d) ≤
          ((1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 1, |sphereEval P (x i)|) := by
  let R : Fin 1 → Set (UnitSphere d) := fun _ ↦ Set.univ
  have hR : IsAreaRegularPartition d 1 R := by
    refine isAreaRegularPartition_of_closed_cover_measureReal le_rfl (fun _ ↦ isClosed_univ) ?_ ?_
    · ext u; simp [R]
    · intro _; simp [R]
  let e₀ : UnitSphere d := ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  let e₁ : UnitSphere d := ⟨EuclideanSpace.single ⟨1, by omega⟩ 1,
    mem_sphere_zero_iff_norm.mpr (by simp)⟩
  let P : MvPolynomial (Fin (d + 1)) ℝ := X 0
  refine ⟨R, fun _ ↦ e₁, P, hR, fun _ ↦ Set.mem_univ _, ?_, ?_⟩
  · exact (totalDegree_X (0 : Fin (d + 1))).le
  · have he₁_eval : sphereEval P e₁ = 0 := by
      simp [P, sphereEval_apply, e₁, PiLp.single_apply]
    have he₀_pos : 0 < |sphereEval P e₀| := by
      simp [P, sphereEval_apply, e₀, PiLp.single_apply]
    have hint_pos : 0 < ∫ u, |sphereEval P u| ∂(sphereProbMeasure d) :=
      integral_pos_of_continuous_nonneg_pos_at (sphereEval P).continuous.abs
        (fun _ ↦ abs_nonneg _) he₀_pos
    simp only [Nat.cast_one, inv_one, one_mul, Finset.univ_unique, Fin.default_eq_zero,
      Fin.isValue, Finset.sum_singleton, he₁_eval, abs_zero]
    linarith

/-- Sharpness of the mesh-norm hypothesis in
`PaperLib.Quadrature.marcinkiewiczZygmund_sphericalGrad`: for every $d \ge 1$, the single-cell
partition $\{S^d\}$ is area-regular, yet there exist sample points $x_0 \in S^d$ and
$P \in \mathrm{Pol}_1(S^d)$ violating the lower gradient Marcinkiewicz–Zygmund bound. -/
theorem not_marcinkiewiczZygmund_sphericalGrad_without_mesh {d : ℕ} (hd : 1 ≤ d) :
    ∃ (R : Fin 1 → Set (UnitSphere d)) (x : Fin 1 → UnitSphere d) (P : C(UnitSphere d, ℝ)),
      IsAreaRegularPartition d 1 R ∧ (∀ i, x i ∈ R i) ∧ P ∈ unitSpherePolySubmodule d 1 ∧
        ¬ ((3 * Real.sqrt d)⁻¹ * ∫ u, ‖sphericalGrad P u‖ ∂(sphereProbMeasure d) ≤
          ((1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 1, ‖sphericalGrad P (x i)‖) := by
  let R : Fin 1 → Set (UnitSphere d) := fun _ ↦ Set.univ
  have hR : IsAreaRegularPartition d 1 R := by
    refine isAreaRegularPartition_of_closed_cover_measureReal le_rfl (fun _ ↦ isClosed_univ) ?_ ?_
    · ext u; simp [R]
    · intro _; simp [R]
  let e₀ : UnitSphere d := ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  let e₁ : UnitSphere d := ⟨EuclideanSpace.single ⟨1, by omega⟩ 1,
    mem_sphere_zero_iff_norm.mpr (by simp)⟩
  let P₀ : MvPolynomial (Fin (d + 1)) ℝ := X 0
  let P : C(UnitSphere d, ℝ) := sphereEval P₀
  have hP_mem : P ∈ unitSpherePolySubmodule d 1 :=
    mem_unitSpherePolySubmodule_iff.mpr ⟨P₀, (totalDegree_X (0 : Fin (d + 1))).le, rfl⟩
  have hgrad_P0 : ∀ u : UnitSphere d,
      P₀.euclideanGrad u.1 = EuclideanSpace.single (0 : Fin (d + 1)) 1 := by
    intro u
    ext j
    by_cases hj : j = 0
    · subst hj
      change eval (fun i ↦ u.1 i) (pderiv 0 (X 0)) = EuclideanSpace.single 0 (1 : ℝ) 0
      simp
    · change eval (fun i ↦ u.1 i) (pderiv j (X 0)) = EuclideanSpace.single 0 (1 : ℝ) j
      have hp : pderiv j (X (0 : Fin (d + 1)) : MvPolynomial (Fin (d + 1)) ℝ) = 0 := by
        rw [pderiv_X, Pi.single_eq_of_ne (Ne.symm hj)]
      simp [hp, Ne.symm hj]
  have hgrad_e₀ : sphericalGrad P e₀ = 0 := by
    dsimp only [P]
    rw [sphericalGrad_sphereEval, hgrad_P0]
    have h1 : ⟪e₀.1, EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)⟫ = 1 := by
      simp [e₀]
    rw [h1, one_smul]
    simp [e₀]
  have hgrad_e₁ : 0 < ‖sphericalGrad P e₁‖ := by
    dsimp only [P]
    rw [sphericalGrad_sphereEval, hgrad_P0]
    have h0 : ⟪e₁.1, EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)⟫ = 0 := by
      rw [PiLp.inner_apply, Finset.sum_eq_single 0]
      · have hne : (0 : Fin (d + 1)) ≠ ⟨1, by omega⟩ := fun h ↦ by
          have hv := congrArg Fin.val h; simp at hv
        simp [e₁, hne]
      · intro k _ hk; simp [hk]
      · intro h0'; exact absurd (Finset.mem_univ 0) h0'
    rw [h0, zero_smul, sub_zero]
    simp
  have hint_pos : 0 < ∫ u, ‖sphericalGrad P u‖ ∂(sphereProbMeasure d) :=
    integral_pos_of_continuous_nonneg_pos_at (continuous_sphericalGrad_of_mem hP_mem).norm
      (fun _ ↦ norm_nonneg _) hgrad_e₁
  have : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hcoef_pos : 0 < (3 * Real.sqrt d)⁻¹ := by positivity
  refine ⟨R, fun _ ↦ e₀, P, hR, fun _ ↦ Set.mem_univ _, hP_mem, ?_⟩
  simp only [Nat.cast_one, inv_one, one_mul, Finset.univ_unique, Fin.default_eq_zero,
    Fin.isValue, Finset.sum_singleton, hgrad_e₀, norm_zero, not_le]
  exact mul_pos hcoef_pos hint_pos

end PaperLib.Quadrature

end
