module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.FullSimplex

/-!
# Planar Bivariate Simplex Splines via Micchelli's Recurrence

Reusable Layer 3 theory of planar bivariate simplex splines $M[\boldsymbol{K}]$ and area-normalized
splines $Q_A[\boldsymbol{K}] = A \cdot M[\boldsymbol{K}]$ on `EuclideanSpace ℝ (Fin 2)`: signed
and unsigned triangle area, Lebesgue volume bridge, half-open triangles via parabolic perturbation
$x + \varepsilon e_0 + \varepsilon^2 e_1$, the 4-point half-open signed-triangle identity,
Micchelli's recurrence, $\mathfrak{S}_{d+3}$ symmetry, convex-hull support, nonnegativity,
off-knotline affine covariance, knot insertion, directional derivative recurrence, and degree $0,1$
witnesses.

## Main declarations

- Planar area & volume bridge: `SimplexSpline.signedArea`, `SimplexSpline.triArea`,
  `SimplexSpline.signedArea_affineMap`, `SimplexSpline.triArea_affineMap`,
  `SimplexSpline.triArea_eq_volume_real_convexHull`, `SimplexSpline.triArea_eq_volume_real`,
  `SimplexSpline.sum_signedArea_div`, `SimplexSpline.sum_signedArea_smul`.
- Half-open triangles & parabolic perturbation: `SimplexSpline.halfPlanePos`,
  `SimplexSpline.halfPlanePos_iff_eventually_parabolic`, `SimplexSpline.memHalfOpenTriangle`,
  `SimplexSpline.memHalfOpenTriangle_iff_eventually_openSimplex`,
  `SimplexSpline.mem_convexHull_of_memHalfOpenTriangle`,
  `SimplexSpline.memHalfOpenTriangle_of_pos_barycentric`.
- Base spline & 4-point identity: `SimplexSpline.baseSpline`,
  `SimplexSpline.four_point_halfOpenTriangle_identity`, `SimplexSpline.hasPositiveArea`.
- Bivariate & area-normalized simplex splines: `SimplexSpline.bivSpline`,
  `SimplexSpline.areaSpline`, `SimplexSpline.bivSpline_sum_zero`,
  `SimplexSpline.bivSpline_recurrence`, `SimplexSpline.areaSpline_recurrence`,
  `SimplexSpline.bivSpline_comp_perm`, `SimplexSpline.areaSpline_comp_perm`,
  `SimplexSpline.bivSpline_eq_zero_of_notMem_convexHull`, `SimplexSpline.bivSpline_nonneg`,
  `SimplexSpline.areaSpline_nonneg`, `SimplexSpline.bivSpline_affineEquiv`,
  `SimplexSpline.areaSpline_affineEquiv`, `SimplexSpline.bivSpline_knotInsertion`,
  `SimplexSpline.hasDerivAt_bivSpline`.
- Witnesses: `SimplexSpline.stdTriangleKnots`, `SimplexSpline.linearWitnessKnots`,
  `SimplexSpline.exists_degree_zero_witness`, `SimplexSpline.exists_degree_one_witness`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped Topology

namespace SimplexSpline

private abbrev Pt := EuclideanSpace ℝ (Fin 2)

private noncomputable abbrev e0 : Pt := EuclideanSpace.single 0 1

private noncomputable abbrev e1 : Pt := EuclideanSpace.single 1 1

private noncomputable def paraPert (x : Pt) (ε : ℝ) : Pt := x + ε • e0 + (ε ^ 2) • e1

/-! ### Planar signed area and triangle area -/

section SignedArea

/-- Signed area $\frac{1}{2}\det(v - u, w - u)$ of the planar triangle $(u, v, w)$. -/
noncomputable def signedArea (u v w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)) / 2

/-- Definitional unfolding of `SimplexSpline.signedArea`. -/
theorem signedArea_def (u v w : EuclideanSpace ℝ (Fin 2)) :
    signedArea u v w = ((v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)) / 2 := rfl

/-- Unsigned area $|\mathrm{signedArea}(u, v, w)|$ of the planar triangle $(u, v, w)$. -/
noncomputable def triArea (u v w : EuclideanSpace ℝ (Fin 2)) : ℝ := |signedArea u v w|

/-- Definitional unfolding of `SimplexSpline.triArea`. -/
theorem triArea_def (u v w : EuclideanSpace ℝ (Fin 2)) : triArea u v w = |signedArea u v w| := rfl

/-- Unsigned triangle area is nonnegative. -/
theorem triArea_nonneg (u v w : EuclideanSpace ℝ (Fin 2)) : 0 ≤ triArea u v w := abs_nonneg _

@[simp, grind =] theorem triArea_eq_zero_iff (u v w : EuclideanSpace ℝ (Fin 2)) :
    triArea u v w = 0 ↔ signedArea u v w = 0 := abs_eq_zero

@[simp, grind =] theorem triArea_pos_iff (u v w : EuclideanSpace ℝ (Fin 2)) :
    0 < triArea u v w ↔ signedArea u v w ≠ 0 := abs_pos

@[simp, grind =] theorem signedArea_self_left (u v : EuclideanSpace ℝ (Fin 2)) :
    signedArea u u v = 0 := by simp [signedArea_def]

@[simp, grind =] theorem signedArea_self_right (u v : EuclideanSpace ℝ (Fin 2)) :
    signedArea u v v = 0 := by rw [signedArea_def]; ring

@[simp, grind =] theorem signedArea_self_outer (u v : EuclideanSpace ℝ (Fin 2)) :
    signedArea u v u = 0 := by simp [signedArea_def]

@[simp, grind =] theorem signedArea_add_right (u v w a : EuclideanSpace ℝ (Fin 2)) :
    signedArea (u + a) (v + a) (w + a) = signedArea u v w := by
  simp only [signedArea_def, PiLp.add_apply]; ring

/-- Cyclic invariance of planar signed area. -/
theorem signedArea_cycle (u v w : EuclideanSpace ℝ (Fin 2)) :
    signedArea v w u = signedArea u v w := by rw [signedArea_def, signedArea_def]; ring

/-- Swapping the last two vertices negates planar signed area. -/
theorem signedArea_swap (u v w : EuclideanSpace ℝ (Fin 2)) :
    signedArea u w v = -signedArea u v w := by rw [signedArea_def, signedArea_def]; ring

/-- Swapping the first two vertices negates planar signed area. -/
theorem signedArea_swap_left (u v w : EuclideanSpace ℝ (Fin 2)) :
    signedArea v u w = -signedArea u v w := by rw [signedArea_def, signedArea_def]; ring

/-- Cyclic invariance of unsigned triangle area. -/
theorem triArea_cycle (u v w : EuclideanSpace ℝ (Fin 2)) : triArea v w u = triArea u v w := by
  rw [triArea_def, triArea_def, signedArea_cycle]

/-- Swapping the last two vertices preserves unsigned triangle area. -/
theorem triArea_swap (u v w : EuclideanSpace ℝ (Fin 2)) : triArea u w v = triArea u v w := by
  rw [triArea_def, triArea_def, signedArea_swap, abs_neg]

/-- Swapping the first two vertices preserves unsigned triangle area. -/
theorem triArea_swap_left (u v w : EuclideanSpace ℝ (Fin 2)) : triArea v u w = triArea u v w := by
  rw [triArea_def, triArea_def, signedArea_swap_left, abs_neg]

private lemma perm_fin3_eq {α : Sort*} (f : Pt → Pt → Pt → α) (hcyc : ∀ a b c, f b c a = f a b c)
    (hsw : ∀ a b c, f a c b = f a b c) (K : Fin 3 → Pt) (σ : Equiv.Perm (Fin 3)) :
    f (K (σ 0)) (K (σ 1)) (K (σ 2)) = f (K 0) (K 1) (K 2) := by
  have h01 := σ.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have h02 := σ.injective.ne (by decide : (0 : Fin 3) ≠ 2)
  have h12 := σ.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  generalize σ 0 = x at h01 h02; generalize σ 1 = y at h01 h12; generalize σ 2 = z at h02 h12
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h01 h02 h12 ⊢ <;>
    (first
      | exact absurd rfl h01 | exact absurd rfl h02 | exact absurd rfl h12
      | exact hsw _ _ _ | exact hcyc _ _ _ | exact (hcyc _ _ _).symm
      | exact (hsw _ _ _).trans (hcyc _ _ _) | exact (hsw _ _ _).trans (hcyc _ _ _).symm)

/-- An affine self-map of $\mathbb{R}^2$ scales signed area by $\det f_{\mathrm{lin}}$. -/
theorem signedArea_affineMap (f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (u v w : EuclideanSpace ℝ (Fin 2)) :
    signedArea (f u) (f v) (f w) = LinearMap.det f.linear * signedArea u v w := by
  have hdet : LinearMap.det f.linear = f.linear e0 0 * f.linear e1 1 -
      f.linear e1 0 * f.linear e0 1 := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
    simp [e0, e1, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
  have hcomp : ∀ (z : Pt) (i : Fin 2), f.linear z i = z 0 * f.linear e0 i + z 1 * f.linear e1 i :=
    fun z i ↦ by
      have hz : z = z 0 • e0 + z 1 • e1 := by ext j; fin_cases j <;> simp [e0, e1]
      have h := congrArg (fun p : Pt ↦ p i)
        (by conv_lhs => rw [hz, map_add, map_smul, map_smul] : f.linear z = _); simpa using h
  have hsub : ∀ (p : Pt) (i : Fin 2), f p i - f u i = f.linear (p - u) i := fun p i ↦ by
    have h := f.linear_apply_vsub p u; rw [vsub_eq_sub, vsub_eq_sub] at h
    exact congrArg (fun q : Pt ↦ q i) h.symm
  rw [signedArea_def, signedArea_def, hsub v 0, hsub v 1, hsub w 0, hsub w 1, hcomp (v - u) 0,
    hcomp (v - u) 1, hcomp (w - u) 0, hcomp (w - u) 1, hdet]; simp only [PiLp.sub_apply]; ring

/-- An affine self-map of $\mathbb{R}^2$ scales unsigned area by $|\det f_{\mathrm{lin}}|$. -/
theorem triArea_affineMap (f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (u v w : EuclideanSpace ℝ (Fin 2)) :
    triArea (f u) (f v) (f w) = |LinearMap.det f.linear| * triArea u v w := by
  rw [triArea_def, triArea_def, signedArea_affineMap, abs_mul]

private lemma convex_combo_mem_hull {u v w : Pt} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hs : a + b + c = 1) :
    a • u + b • v + c • w ∈ convexHull ℝ ({u, v, w} : Set _) := by
  have hC := convex_convexHull ℝ ({u, v, w} : Set _)
  have hw : w ∈ convexHull ℝ ({u, v, w} : Set _) := subset_convexHull ℝ _ (by simp)
  by_cases hab : a + b = 0
  · simpa [show a = 0 by linarith, show b = 0 by linarith, show c = 1 by linarith] using hw
  · have hp : 0 < a + b := lt_of_le_of_ne (by linarith) (Ne.symm hab)
    have h1 := hC (subset_convexHull ℝ _ (by simp) : u ∈ _)
      (subset_convexHull ℝ _ (by simp) : v ∈ _) (div_nonneg ha hp.le) (div_nonneg hb hp.le)
      (by rw [← add_div, div_self hp.ne'])
    convert hC h1 hw hp.le hc hs using 1
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hp.ne']

/-- For any $u, v, w \in \mathbb{R}^2$, `triArea u v w` equals `volume.real (convexHull {u,v,w})`.
-/
theorem triArea_eq_volume_real_convexHull (u v w : EuclideanSpace ℝ (Fin 2)) :
    triArea u v w = MeasureTheory.volume.real (convexHull ℝ ({u, v, w} : Set _)) := by
  have hvol : volume (TauCeti.fullSimplex 2) = ENNReal.ofReal (1 / 2 : ℝ) := by
    have hr : volume.real (TauCeti.fullSimplex 2) = 1 / 2 := by
      rw [show volume.real (TauCeti.fullSimplex 2) = ∫ _ in TauCeti.fullSimplex 2, (1 : ℝ) by simp,
        TauCeti.setIntegral_fullSimplex_eq_iterated
          (continuousOn_const.integrableOn_compact (TauCeti.isCompact_fullSimplex 2)) 0,
        setIntegral_congr_fun (TauCeti.isClosed_coordinateSimplex _).measurableSet
          (g := fun y : Fin 1 → ℝ ↦ 1 - y 0) fun y hy ↦ by
            have hy1 : y 0 ≤ 1 := by simpa using ((TauCeti.mem_coordinateSimplex _ _).1 hy).2
            simp [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hy1)],
        show TauCeti.coordinateSimplex (Fin 1) = (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹'
          Icc (0 : ℝ) 1 by ext y; simp [TauCeti.mem_coordinateSimplex, Fin.forall_fin_one]]
      refine ((volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
        (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding (1 - ·) _).trans ?_
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_sub intervalIntegrable_const
          (continuous_id'.intervalIntegrable _ _), intervalIntegral.integral_const, integral_id]
      norm_num
    rw [← hr, Measure.real,
      ENNReal.ofReal_toReal (TauCeti.isCompact_fullSimplex 2).measure_lt_top.ne]
  let L : Pt →ₗ[ℝ] Pt :=
    { toFun := fun α ↦ α 0 • (v - u) + α 1 • (w - u)
      map_add' := fun _ _ ↦ by simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := fun _ _ ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul] }
  have hdet : LinearMap.det L = 2 * signedArea u v w := by
    have h := signedArea_affineMap (L.toAffineMap + AffineMap.const ℝ Pt u) 0 e0 e1
    have h01 : signedArea 0 e0 e1 = 1 / 2 := by simp [signedArea_def, e0, e1]
    have hl : (L.toAffineMap + AffineMap.const ℝ Pt u).linear = L := by ext; simp
    have hev : (L.toAffineMap + AffineMap.const ℝ Pt u) 0 = u ∧
        (L.toAffineMap + AffineMap.const ℝ Pt u) e0 = v ∧
        (L.toAffineMap + AffineMap.const ℝ Pt u) e1 = w :=
      ⟨by simp [L], by ext i; simp [L, e0], by ext i; simp [L, e1]⟩
    rw [hev.1, hev.2.1, hev.2.2, hl, h01] at h; linarith
  have himg : (fun z ↦ u + z) '' (L '' TauCeti.fullSimplex 2) =
      convexHull ℝ ({u, v, w} : Set _) := by
    ext p; refine ⟨?_, fun hp ↦ (convexHull_min ?_
        (((TauCeti.convex_fullSimplex 2).linear_image L).translate u)) hp⟩
    · rintro ⟨_, ⟨α, hα, rfl⟩, rfl⟩
      obtain ⟨hα0, hα1⟩ := TauCeti.mem_fullSimplex_iff.mp hα; rw [Fin.sum_univ_two] at hα1
      dsimp only; rw [show u + L α = (1 - α 0 - α 1) • u + α 0 • v + α 1 • w by
        dsimp [L]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        ring]
      exact convex_combo_mem_hull (by linarith) (hα0 0) (hα0 1) (by ring)
    · rintro y (rfl | rfl | rfl)
      · exact ⟨L 0, ⟨0, TauCeti.zero_mem_fullSimplex 2, rfl⟩, by simp⟩
      · exact ⟨L e0, ⟨e0, TauCeti.mem_fullSimplex_iff.mpr
          ⟨fun i ↦ by fin_cases i <;> simp [e0], by simp [e0]⟩, rfl⟩, by ext i; simp [L, e0]⟩
      · exact ⟨L e1, ⟨e1, TauCeti.mem_fullSimplex_iff.mpr
          ⟨fun i ↦ by fin_cases i <;> simp [e1], by simp [e1]⟩, rfl⟩, by ext i; simp [L, e1]⟩
  rw [← himg, Measure.real, Set.image_add_left, measure_preimage_add,
    Measure.addHaar_image_linearMap, hdet, hvol, ← ENNReal.ofReal_mul (abs_nonneg _),
    ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg _) (by norm_num)),
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), triArea_def]; ring

/-- For a planar triangle $T$, `triArea` of its vertices equals `volume.real T.closedInterior`. -/
theorem triArea_eq_volume_real (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    triArea (T.points 0) (T.points 1) (T.points 2) =
      MeasureTheory.volume.real T.closedInterior := by
  rw [triArea_eq_volume_real_convexHull, ← T.convexHull_eq_closedInterior]
  congr 2; ext y; simp only [mem_insert_iff, mem_singleton_iff, Set.mem_range]
  exact ⟨by rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩],
    fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi]⟩

/-- Subtriangle signed areas with $x$ sum to `signedArea u v w`. -/
theorem sum_signedArea_eq (u v w x : EuclideanSpace ℝ (Fin 2)) :
    signedArea x v w + signedArea u x w + signedArea u v x = signedArea u v w := by
  simp only [signedArea_def]; ring

/-- Homogeneous Cramer identity in $\mathbb{R}^2$. -/
theorem sum_signedArea_smul_eq (u v w x : EuclideanSpace ℝ (Fin 2)) :
    signedArea x v w • u + signedArea u x w • v + signedArea u v x • w =
      signedArea u v w • x := by ext i; fin_cases i <;> simp [signedArea_def] <;> ring

/-- Barycentric signed-area weights sum to $1$ whenever $(u, v, w)$ is noncollinear. -/
theorem sum_signedArea_div {u v w : EuclideanSpace ℝ (Fin 2)} (h : signedArea u v w ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    signedArea x v w / signedArea u v w + signedArea u x w / signedArea u v w +
      signedArea u v x / signedArea u v w = 1 := by
  rw [← add_div, ← add_div, sum_signedArea_eq, div_self h]

/-- Barycentric signed-area representation (Cramer's rule in $\mathbb{R}^2$). -/
theorem sum_signedArea_smul {u v w : EuclideanSpace ℝ (Fin 2)} (h : signedArea u v w ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    x = (signedArea x v w / signedArea u v w) • u + (signedArea u x w / signedArea u v w) • v +
      (signedArea u v x / signedArea u v w) • w := by
  calc x = (signedArea u v w)⁻¹ • (signedArea u v w • x) := by rw [inv_smul_smul₀ h]
    _ = _ := by rw [← sum_signedArea_smul_eq]; simp only [smul_add, smul_smul, div_eq_inv_mul]

private lemma signedArea_sum_smul_zero {n : ℕ} (u v : Pt) (p : Fin n → Pt) (μ : Fin n → ℝ)
    (hμ : ∑ i, μ i = 0) (hp : ∑ i, μ i • p i = 0) : ∑ i, μ i * signedArea u v (p i) = 0 := by
  have hc : ∀ k : Fin 2, ∑ i, μ i * p i k = 0 := fun k ↦ by
    simpa [PiLp.smul_apply, smul_eq_mul] using congrArg (fun z : Pt ↦ z k) hp
  have he : ∀ i, μ i * signedArea u v (p i) = ((v 0 - u 0) / 2) * (μ i * p i 1) -
      ((v 1 - u 1) / 2) * (μ i * p i 0) + (((v 1 - u 1) * u 0 - (v 0 - u 0) * u 1) / 2) * μ i :=
    fun i ↦ by rw [signedArea_def]; ring
  simp_rw [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, hc 0, hc 1, hμ]; ring

private lemma four_point_mu_mul_area (p : Fin 4 → Pt) (μ : Fin 4 → ℝ) (hsum : ∑ i, μ i = 0)
    (hvec : ∑ i, μ i • p i = 0) (i k : Fin 4) :
    μ i * ((-1 : ℝ) ^ (k : ℕ) * signedArea (p (k.succAbove 0)) (p (k.succAbove 1))
      (p (k.succAbove 2))) = μ k * ((-1 : ℝ) ^ (i : ℕ) * signedArea (p (i.succAbove 0))
      (p (i.succAbove 1)) (p (i.succAbove 2))) := by
  have hp := fun a b ↦ signedArea_sum_smul_zero (p a) (p b) p μ hsum hvec
  have h01 := hp 0 1; have h02 := hp 0 2; have h03 := hp 0 3
  have h12 := hp 1 2; have h13 := hp 1 3; have h23 := hp 2 3
  simp only [Fin.sum_univ_four, signedArea_self_right, signedArea_self_outer, mul_zero, zero_add,
    add_zero] at h01 h02 h03 h12 h13 h23
  rw [signedArea_swap (p 0) (p 1) (p 2)] at h02
  rw [signedArea_swap (p 0) (p 1) (p 3), signedArea_swap (p 0) (p 2) (p 3)] at h03
  rw [signedArea_cycle (p 0) (p 1) (p 2)] at h12
  rw [signedArea_cycle (p 0) (p 1) (p 3), signedArea_swap (p 1) (p 2) (p 3)] at h13
  rw [signedArea_cycle (p 0) (p 2) (p 3), signedArea_cycle (p 1) (p 2) (p 3)] at h23
  fin_cases i <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Fin.val_zero, Fin.val_one, Fin.val_two, Fin.succAbove, Fin.lt_def, Fin.val_castSucc,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, pow_zero,
    pow_one, one_mul, neg_mul] <;> norm_num <;> linarith

end SignedArea

/-! ### Half-open triangles via parabolic perturbation -/

section HalfOpenTriangle

/-- Lexicographic half-plane condition for
$\mathrm{signedArea}(u, v, x + \varepsilon e_0 + \varepsilon^2 e_1) > 0$ (small $\varepsilon > 0$).
-/
def halfPlanePos (u v x : EuclideanSpace ℝ (Fin 2)) : Prop :=
  0 < signedArea u v x ∨ (signedArea u v x = 0 ∧ 0 < u 1 - v 1) ∨
  (signedArea u v x = 0 ∧ u 1 = v 1 ∧ 0 < v 0 - u 0)

/-- Definitional unfolding of `SimplexSpline.halfPlanePos`. -/
theorem halfPlanePos_def (u v x : EuclideanSpace ℝ (Fin 2)) :
    halfPlanePos u v x = (0 < signedArea u v x ∨ (signedArea u v x = 0 ∧ 0 < u 1 - v 1) ∨
      (signedArea u v x = 0 ∧ u 1 = v 1 ∧ 0 < v 0 - u 0)) := rfl

private lemma quad_pos_eventually_iff (a b c : ℝ) :
    (0 < a ∨ (a = 0 ∧ 0 < b) ∨ (a = 0 ∧ b = 0 ∧ 0 < c)) ↔
      ∃ δ > 0, ∀ ε ∈ Ioo (0 : ℝ) δ, 0 < a + b * ε + c * ε ^ 2 := by
  have hnb : ∀ {p q r : ℝ}, 0 < p → ∃ s > 0, ∀ ε ∈ Ioo (0 : ℝ) s, 0 < p + q * ε + r * ε ^ 2 :=
    fun {p q r} hp ↦ ⟨min 1 (p / (|q| + |r| + 1)), lt_min zero_lt_one (div_pos hp (by positivity)),
      fun ε hε ↦ by
        have h1 : ε < 1 := hε.2.trans_le (min_le_left _ _)
        have h2 : (|q| + |r| + 1) * ε < p :=
          (lt_div_iff₀' (by positivity)).mp (hε.2.trans_le (min_le_right _ _))
        have h3 : -(q * ε) ≤ |q| * ε := by nlinarith [hε.1, neg_le_abs q]
        have h4 : -(r * ε ^ 2) ≤ |r| * ε := by
          have : ε ^ 2 ≤ ε := by nlinarith [hε.1]
          nlinarith [neg_le_abs r, sq_nonneg ε, abs_nonneg r]
        linarith [hε.1]⟩
  refine ⟨?_, fun ⟨δ, hδ, hpos⟩ ↦ ?_⟩
  · rintro (ha | ⟨rfl, hb⟩ | ⟨rfl, rfl, hc⟩)
    · exact hnb ha
    · obtain ⟨s, hs, h⟩ := hnb (p := b) (q := c) (r := 0) hb
      exact ⟨s, hs, fun ε hε ↦ by nlinarith [h ε hε, hε.1]⟩
    · exact ⟨1, zero_lt_one, fun ε hε ↦ by nlinarith [sq_pos_of_pos hε.1]⟩
  · have hlim : ∀ {p q r : ℝ}, (∀ ε ∈ Ioo (0 : ℝ) δ, 0 < p + q * ε + r * ε ^ 2) → 0 ≤ p :=
      fun {p q r} hp ↦ by
        by_contra hlt; push Not at hlt
        obtain ⟨s, hs, hn⟩ := hnb (q := -q) (r := -r) (neg_pos.mpr hlt)
        set ε := min (δ / 2) (s / 2); have hε : 0 < ε := lt_min (half_pos hδ) (half_pos hs)
        linarith [hp ε ⟨hε, (min_le_left _ _).trans_lt (half_lt_self hδ)⟩,
          hn ε ⟨hε, (min_le_right _ _).trans_lt (half_lt_self hs)⟩]
    rcases (hlim hpos).lt_or_eq with ha | rfl
    · exact Or.inl ha
    · have hb0 : 0 ≤ b := hlim (q := c) (r := 0) fun ε hε ↦ by nlinarith [hpos ε hε, hε.1]
      rcases hb0.lt_or_eq with hb | rfl
      · exact Or.inr (Or.inl ⟨rfl, hb⟩)
      · have h := hpos (δ / 2) ⟨half_pos hδ, half_lt_self hδ⟩; simp only [zero_add, zero_mul] at h
        exact Or.inr (Or.inr ⟨rfl, rfl, pos_of_mul_pos_left h (sq_nonneg _)⟩)

/-- Exact equivalence between `halfPlanePos` and strict positivity under parabolic perturbation. -/
theorem halfPlanePos_iff_eventually_parabolic (u v x : EuclideanSpace ℝ (Fin 2)) :
    halfPlanePos u v x ↔ ∃ δ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) δ,
        0 < signedArea u v (x + ε • EuclideanSpace.single 0 1 +
          (ε ^ 2) • EuclideanSpace.single 1 1) := by
  have hexp : ∀ ε : ℝ, signedArea u v (paraPert x ε) =
      signedArea u v x + ((u 1 - v 1) / 2) * ε + ((v 0 - u 0) / 2) * ε ^ 2 := fun ε ↦ by
    simp only [paraPert, e0, e1, signedArea_def, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
      Fin.isValue, ↓reduceIte, Fin.zero_ne_one, one_ne_zero, smul_eq_mul, mul_one, mul_zero,
      add_zero]; ring
  change halfPlanePos u v x ↔ ∃ δ > 0, ∀ ε ∈ Ioo (0 : ℝ) δ, 0 < signedArea u v (paraPert x ε)
  simp_rw [hexp, ← quad_pos_eventually_iff, halfPlanePos_def,
    div_pos_iff_of_pos_right (by norm_num : (0 : ℝ) < 2), div_eq_zero_iff, OfNat.ofNat_ne_zero,
    or_false, sub_eq_zero]

private lemma eventually_halfPlanePos_iff {u v x : Pt} (huv : u ≠ v) :
    ∃ δ > 0, ∀ ε ∈ Ioo (0 : ℝ) δ,
      (halfPlanePos u v x ↔ 0 < signedArea u v (paraPert x ε)) ∧
      signedArea u v (paraPert x ε) ≠ 0 := by
  have hs := signedArea_swap_left u v x
  have hnb : ¬ (halfPlanePos u v x ∧ halfPlanePos v u x) := fun ⟨h1, h2⟩ ↦ by
    rcases h1 with h1 | ⟨h1, h1'⟩ | ⟨h1, h1', h1''⟩ <;>
      rcases h2 with h2 | ⟨h2, h2'⟩ | ⟨h2, h2', h2''⟩ <;> linarith
  have hor : halfPlanePos u v x ∨ halfPlanePos v u x := by
    rw [halfPlanePos_def, halfPlanePos_def]
    rcases lt_trichotomy 0 (signedArea u v x) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases lt_trichotomy (v 1) (u 1) with h1 | h1 | h1
      · exact Or.inl (Or.inr (Or.inl ⟨h.symm, by linarith⟩))
      · rcases lt_trichotomy (u 0) (v 0) with h0 | h0 | h0
        · exact Or.inl (Or.inr (Or.inr ⟨h.symm, h1.symm, by linarith⟩))
        · exact absurd (by ext i; fin_cases i <;> simp [h0, h1]) huv
        · exact Or.inr (Or.inr (Or.inr ⟨by linarith, h1, by linarith⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
    · exact Or.inr (Or.inl (by linarith))
  rcases hor with h | h
  · obtain ⟨δ, hδ, hp⟩ := (halfPlanePos_iff_eventually_parabolic u v x).mp h
    exact ⟨δ, hδ, fun ε hε ↦ ⟨iff_of_true h (hp ε hε), (hp ε hε).ne'⟩⟩
  · obtain ⟨δ, hδ, hp⟩ := (halfPlanePos_iff_eventually_parabolic v u x).mp h
    exact ⟨δ, hδ, fun ε hε ↦ by
      have hlt : signedArea u v (paraPert x ε) < 0 := by
        have h' : 0 < signedArea v u (paraPert x ε) := hp ε hε; rw [signedArea_swap_left] at h'
        linarith
      exact ⟨iff_of_false (fun h' ↦ hnb ⟨h', h⟩) hlt.not_gt, hlt.ne⟩⟩

/-- Membership of $x$ in the half-open triangle $[u, v, w)$ defined via parabolic perturbation. -/
def memHalfOpenTriangle (u v w x : EuclideanSpace ℝ (Fin 2)) : Prop :=
  (0 < signedArea u v w ∧ halfPlanePos u v x ∧ halfPlanePos v w x ∧ halfPlanePos w u x) ∨
  (signedArea u v w < 0 ∧ halfPlanePos u w x ∧ halfPlanePos w v x ∧ halfPlanePos v u x)

/-- Definitional unfolding of `SimplexSpline.memHalfOpenTriangle`. -/
theorem memHalfOpenTriangle_def (u v w x : EuclideanSpace ℝ (Fin 2)) :
    memHalfOpenTriangle u v w x =
      ((0 < signedArea u v w ∧ halfPlanePos u v x ∧ halfPlanePos v w x ∧ halfPlanePos w u x) ∨
       (signedArea u v w < 0 ∧ halfPlanePos u w x ∧ halfPlanePos w v x ∧ halfPlanePos v u x)) :=
  rfl

/-- Cyclic invariance of half-open triangle membership. -/
theorem memHalfOpenTriangle_cycle (u v w x : EuclideanSpace ℝ (Fin 2)) :
    memHalfOpenTriangle v w u x ↔ memHalfOpenTriangle u v w x := by
  rw [memHalfOpenTriangle_def, memHalfOpenTriangle_def, signedArea_cycle]; tauto

/-- Swapping the last two vertices preserves half-open triangle membership. -/
theorem memHalfOpenTriangle_swap (u v w x : EuclideanSpace ℝ (Fin 2)) :
    memHalfOpenTriangle u w v x ↔ memHalfOpenTriangle u v w x := by
  rw [memHalfOpenTriangle_def, memHalfOpenTriangle_def, signedArea_swap,
    Left.neg_pos_iff, Left.neg_neg_iff]; tauto

/-- Swapping the first two vertices preserves half-open triangle membership. -/
theorem memHalfOpenTriangle_swap_left (u v w x : EuclideanSpace ℝ (Fin 2)) :
    memHalfOpenTriangle v u w x ↔ memHalfOpenTriangle u v w x := by
  rw [← memHalfOpenTriangle_cycle u v w, memHalfOpenTriangle_swap, memHalfOpenTriangle_cycle]

/-- Full $\mathfrak{S}_3$ permutation invariance of half-open triangle membership. -/
theorem memHalfOpenTriangle_comp_perm (K : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (σ : Equiv.Perm (Fin 3)) (x : EuclideanSpace ℝ (Fin 2)) :
    memHalfOpenTriangle (K (σ 0)) (K (σ 1)) (K (σ 2)) x ↔
      memHalfOpenTriangle (K 0) (K 1) (K 2) x :=
  iff_of_eq (perm_fin3_eq (fun a b c ↦ memHalfOpenTriangle a b c x)
    (fun a b c ↦ propext (memHalfOpenTriangle_cycle a b c x))
    (fun a b c ↦ propext (memHalfOpenTriangle_swap a b c x)) K σ)

/-- Exact equivalence between membership in $[u, v, w)$ and eventual strict positivity of all three
barycentric coordinates under parabolic perturbation. -/
theorem memHalfOpenTriangle_iff_eventually_openSimplex (u v w x : EuclideanSpace ℝ (Fin 2)) :
    memHalfOpenTriangle u v w x ↔
      signedArea u v w ≠ 0 ∧ ∃ δ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) δ,
        0 < signedArea (x + ε • EuclideanSpace.single 0 1 +
              (ε ^ 2) • EuclideanSpace.single 1 1) v w / signedArea u v w ∧
        0 < signedArea u (x + ε • EuclideanSpace.single 0 1 +
              (ε ^ 2) • EuclideanSpace.single 1 1) w / signedArea u v w ∧
        0 < signedArea u v (x + ε • EuclideanSpace.single 0 1 +
              (ε ^ 2) • EuclideanSpace.single 1 1) / signedArea u v w := by
  have hpos : ∀ {a b c : Pt}, 0 < signedArea a b c → (memHalfOpenTriangle a b c x ↔
      ∃ δ > 0, ∀ ε ∈ Ioo (0 : ℝ) δ, 0 < signedArea (paraPert x ε) b c / signedArea a b c ∧
        0 < signedArea a (paraPert x ε) c / signedArea a b c ∧
        0 < signedArea a b (paraPert x ε) / signedArea a b c) := fun {a b c} hA ↦ by
    set D := signedArea a b c
    have h1 : ∀ y, signedArea y b c = signedArea b c y := fun y ↦ (signedArea_cycle y b c).symm
    have h2 : ∀ y, signedArea a y c = signedArea c a y := fun y ↦ by
      rw [signedArea_cycle, signedArea_cycle]
    refine ⟨?_, fun ⟨δ, hδ, hp⟩ ↦ Or.inl ⟨hA,
      (halfPlanePos_iff_eventually_parabolic a b x).mpr ⟨δ, hδ, fun ε hε ↦
        (div_pos_iff_of_pos_right hA).mp (hp ε hε).2.2⟩,
      (halfPlanePos_iff_eventually_parabolic b c x).mpr ⟨δ, hδ, fun ε hε ↦ by
        rw [← h1]; exact (div_pos_iff_of_pos_right hA).mp (hp ε hε).1⟩,
      (halfPlanePos_iff_eventually_parabolic c a x).mpr ⟨δ, hδ, fun ε hε ↦ by
        rw [← h2]; exact (div_pos_iff_of_pos_right hA).mp (hp ε hε).2.1⟩⟩⟩
    rintro (⟨-, p1, p2, p3⟩ | ⟨hn, -⟩)
    · obtain ⟨δ₁, hδ₁, q1⟩ := (halfPlanePos_iff_eventually_parabolic a b x).mp p1
      obtain ⟨δ₂, hδ₂, q2⟩ := (halfPlanePos_iff_eventually_parabolic b c x).mp p2
      obtain ⟨δ₃, hδ₃, q3⟩ := (halfPlanePos_iff_eventually_parabolic c a x).mp p3
      refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun ε hε ↦ ?_⟩; rw [h1, h2]
      exact ⟨div_pos (q2 ε ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩) hA,
        div_pos (q3 ε ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩) hA,
        div_pos (q1 ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩) hA⟩
    · linarith
  by_cases hA : signedArea u v w = 0
  · simp [memHalfOpenTriangle_def, hA]
  · simp only [hA, ne_eq, not_false_eq_true, true_and]
    rcases lt_or_gt_of_ne hA with hlt | hgt
    · rw [← memHalfOpenTriangle_swap u v w x, hpos (by rw [signedArea_swap]; linarith)]
      refine exists_congr fun δ ↦ and_congr_right fun _ ↦ forall₂_congr fun ε _ ↦ ?_
      rw [signedArea_swap u v w, signedArea_swap _ v w, signedArea_swap u _ w,
        signedArea_swap u v _, neg_div_neg_eq, neg_div_neg_eq, neg_div_neg_eq]; tauto
    · exact hpos hgt

/-- Every point of $[u, v, w)$ lies in the closed triangle $\mathrm{conv}\{u, v, w\}$. -/
theorem mem_convexHull_of_memHalfOpenTriangle {u v w x : EuclideanSpace ℝ (Fin 2)}
    (hx : memHalfOpenTriangle u v w x) : x ∈ convexHull ℝ ({u, v, w} : Set _) := by
  have hnn : ∀ {a b : Pt}, halfPlanePos a b x → 0 ≤ signedArea a b x :=
    fun h ↦ by rcases h with h | ⟨h, -⟩ | ⟨h, -, -⟩ <;> linarith
  have hpos : ∀ {a b c : Pt}, 0 < signedArea a b c → halfPlanePos a b x → halfPlanePos b c x →
      halfPlanePos c a x → x ∈ convexHull ℝ ({a, b, c} : Set _) := fun {a b c} hA h1 h2 h3 ↦ by
    rw [sum_signedArea_smul hA.ne' x]
    exact convex_combo_mem_hull (div_nonneg ((signedArea_cycle x b c).symm ▸ hnn h2) hA.le)
      (div_nonneg ((by rw [signedArea_cycle, signedArea_cycle] :
        signedArea a x c = signedArea c a x) ▸ hnn h3) hA.le)
      (div_nonneg (hnn h1) hA.le) (sum_signedArea_div hA.ne' x)
  rcases hx with ⟨hA, h1, h2, h3⟩ | ⟨hA, h1, h2, h3⟩
  · exact hpos hA h1 h2 h3
  · have hm := hpos (by rw [signedArea_swap]; linarith) h1 h2 h3
    rwa [show ({u, w, v} : Set _) = {u, v, w} by ext; simp; tauto] at hm

private lemma halfPlanePos_iff_pos_of_ne {a b x : Pt} (h : signedArea a b x ≠ 0) :
    halfPlanePos a b x ↔ 0 < signedArea a b x :=
  ⟨fun hp ↦ by
    rcases hp with hp | ⟨hp, -⟩ | ⟨hp, -, -⟩; exacts [hp, absurd hp h, absurd hp h], Or.inl⟩

private lemma memHalfOpenTriangle_iff_pos_barycentric_of_ne {u v w x : Pt}
    (hA : signedArea u v w ≠ 0) (h1 : signedArea u v x ≠ 0) (h2 : signedArea v w x ≠ 0)
    (h3 : signedArea w u x ≠ 0) :
    memHalfOpenTriangle u v w x ↔ 0 < signedArea x v w / signedArea u v w ∧
      0 < signedArea u x w / signedArea u v w ∧ 0 < signedArea u v x / signedArea u v w := by
  have hpos : ∀ {a b c : Pt}, 0 < signedArea a b c → signedArea a b x ≠ 0 →
      signedArea b c x ≠ 0 → signedArea c a x ≠ 0 → (memHalfOpenTriangle a b c x ↔
        0 < signedArea x b c / signedArea a b c ∧ 0 < signedArea a x c / signedArea a b c ∧
        0 < signedArea a b x / signedArea a b c) := fun {a b c} hgt e1 e2 e3 ↦ by
    rw [memHalfOpenTriangle_def, eq_false hgt.not_gt, false_and, or_false, and_iff_right hgt,
      halfPlanePos_iff_pos_of_ne e1, halfPlanePos_iff_pos_of_ne e2, halfPlanePos_iff_pos_of_ne e3,
      div_pos_iff_of_pos_right hgt, div_pos_iff_of_pos_right hgt, div_pos_iff_of_pos_right hgt,
      (signedArea_cycle x b c).symm,
      show signedArea a x c = signedArea c a x by rw [signedArea_cycle, signedArea_cycle]]; tauto
  rcases lt_or_gt_of_ne hA with hlt | hgt
  · rw [← memHalfOpenTriangle_swap u v w x, hpos (by rw [signedArea_swap]; linarith)
      (by rw [signedArea_swap_left]; exact neg_ne_zero.mpr h3)
      (by rw [signedArea_swap_left]; exact neg_ne_zero.mpr h2)
      (by rw [signedArea_swap_left]; exact neg_ne_zero.mpr h1),
      signedArea_swap x v w, signedArea_swap u v x, signedArea_swap u x w, signedArea_swap u v w,
      neg_div_neg_eq, neg_div_neg_eq, neg_div_neg_eq]; tauto
  · exact hpos hgt h1 h2 h3

/-- Open interior inclusion into the half-open triangle $[u, v, w)$. -/
theorem memHalfOpenTriangle_of_pos_barycentric {u v w x : EuclideanSpace ℝ (Fin 2)}
    (hA : signedArea u v w ≠ 0) (ha : 0 < signedArea x v w / signedArea u v w)
    (hb : 0 < signedArea u x w / signedArea u v w)
    (hc : 0 < signedArea u v x / signedArea u v w) : memHalfOpenTriangle u v w x :=
  (memHalfOpenTriangle_iff_pos_barycentric_of_ne hA (fun h ↦ by simp [h] at hc)
    (fun h ↦ by rw [signedArea_cycle x v w] at h; simp [h] at ha)
    (fun h ↦ by rw [show signedArea w u x = signedArea u x w by
      rw [signedArea_cycle, signedArea_cycle]] at h; simp [h] at hb)).mpr ⟨ha, hb, hc⟩

/-- Degree-$0$ bivariate simplex spline (normalized half-open triangle indicator). -/
noncomputable def baseSpline (K : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  have := Classical.propDecidable (signedArea (K 0) (K 1) (K 2) = 0)
  have := Classical.propDecidable (memHalfOpenTriangle (K 0) (K 1) (K 2) x)
  if signedArea (K 0) (K 1) (K 2) = 0 then 0
  else if memHalfOpenTriangle (K 0) (K 1) (K 2) x then (triArea (K 0) (K 1) (K 2))⁻¹ else 0

/-- Definitional unfolding of `SimplexSpline.baseSpline`. -/
theorem baseSpline_def (K : Fin 3 → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    baseSpline K x =
      (have := Classical.propDecidable (signedArea (K 0) (K 1) (K 2) = 0)
       have := Classical.propDecidable (memHalfOpenTriangle (K 0) (K 1) (K 2) x)
       if signedArea (K 0) (K 1) (K 2) = 0 then 0
       else if memHalfOpenTriangle (K 0) (K 1) (K 2) x then (triArea (K 0) (K 1) (K 2))⁻¹
       else 0) := rfl

private def orientIndBool (a b c : Bool) : ℤ :=
  if a && b && !c then 1 else if !a && !b && c then -1 else 0

private lemma orientIndBool_plucker (b01 b02 b03 b12 b13 b23 : Bool)
    (h1 : !((b01 == b23) && (b02 != b13) && (b03 == b12)))
    (h2 : !((b01 != b23) && (b02 == b13) && (b03 != b12))) :
    orientIndBool b12 b23 b13 - orientIndBool b02 b23 b03 +
      orientIndBool b01 b13 b03 - orientIndBool b01 b12 b02 = 0 := by
  revert b01 b02 b03 b12 b13 b23 h1 h2; decide

private noncomputable def orientInd (u v w y : Pt) : ℝ :=
  have := Classical.propDecidable
    (0 < signedArea u v y ∧ 0 < signedArea v w y ∧ 0 < signedArea w u y)
  have := Classical.propDecidable
    (signedArea u v y < 0 ∧ signedArea v w y < 0 ∧ signedArea w u y < 0)
  if 0 < signedArea u v y ∧ 0 < signedArea v w y ∧ 0 < signedArea w u y then 1
  else if signedArea u v y < 0 ∧ signedArea v w y < 0 ∧ signedArea w u y < 0 then -1 else 0

private lemma orientInd_self_left (u v y : Pt) : orientInd u u v y = 0 := by simp [orientInd]

private lemma orientInd_self_right (u v y : Pt) : orientInd u v v y = 0 := by simp [orientInd]

private lemma orientInd_self_outer (u v y : Pt) : orientInd u v u y = 0 := by simp [orientInd]

private lemma orientInd_cycle (u v w y : Pt) : orientInd v w u y = orientInd u v w y := by
  unfold orientInd; split_ifs <;> tauto

private lemma orientInd_swap (u v w y : Pt) : orientInd u w v y = -orientInd u v w y := by
  unfold orientInd
  rw [signedArea_swap_left w u y, signedArea_swap_left v w y, signedArea_swap_left u v y]
  simp only [Left.neg_pos_iff, Left.neg_neg_iff]
  by_cases hp : 0 < signedArea u v y ∧ 0 < signedArea v w y ∧ 0 < signedArea w u y
  · rw [ite_eq_right (fun h ↦ by linarith), ite_eq_left ⟨hp.2.2, hp.2.1, hp.1⟩, ite_eq_left hp]
  · by_cases hn : signedArea u v y < 0 ∧ signedArea v w y < 0 ∧ signedArea w u y < 0
    · rw [ite_eq_left ⟨hn.2.2, hn.2.1, hn.1⟩, ite_eq_right hp, ite_eq_left hn, neg_neg]
    · rw [ite_eq_right (fun h ↦ hn ⟨h.2.2, h.2.1, h.1⟩),
        ite_eq_right (fun h ↦ hp ⟨h.2.2, h.2.1, h.1⟩), ite_eq_right hp, ite_eq_right hn, neg_zero]

private lemma signedArea_mul_baseSpline {K : Fin 3 → Pt} {x y : Pt}
    (hy : ∀ a b : Fin 3, K a ≠ K b →
      (halfPlanePos (K a) (K b) x ↔ 0 < signedArea (K a) (K b) y)) :
    signedArea (K 0) (K 1) (K 2) * baseSpline K x = orientInd (K 0) (K 1) (K 2) y := by
  have hsumA : ∀ u v w : Pt,
      signedArea u v y + signedArea v w y + signedArea w u y = signedArea u v w := fun u v w ↦ by
    have h := sum_signedArea_eq u v w y
    rw [(signedArea_cycle y v w).symm, show signedArea u y w = signedArea w u y by
      rw [signedArea_cycle, signedArea_cycle]] at h; linarith
  have hpos : ∀ {u v w : Pt}, 0 < signedArea u v w → (halfPlanePos u v x ↔ 0 < signedArea u v y) →
      (halfPlanePos v w x ↔ 0 < signedArea v w y) → (halfPlanePos w u x ↔ 0 < signedArea w u y) →
      signedArea u v w * (have := Classical.propDecidable (memHalfOpenTriangle u v w x)
        if memHalfOpenTriangle u v w x then (triArea u v w)⁻¹ else 0) = orientInd u v w y :=
    fun {u v w} hgt e1 e2 e3 ↦ by
      have hs := hsumA u v w
      have hm : memHalfOpenTriangle u v w x ↔
          0 < signedArea u v y ∧ 0 < signedArea v w y ∧ 0 < signedArea w u y := by
        rw [memHalfOpenTriangle_def, eq_false hgt.not_gt, false_and, or_false, and_iff_right hgt,
          e1, e2, e3]
      unfold orientInd
      by_cases hp : 0 < signedArea u v y ∧ 0 < signedArea v w y ∧ 0 < signedArea w u y
      · rw [ite_eq_left (hm.mpr hp), ite_eq_left hp, triArea_def, abs_of_pos hgt,
          mul_inv_cancel₀ hgt.ne']
      · rw [ite_eq_right (mt hm.mp hp), ite_eq_right hp, ite_eq_right (fun h ↦ by linarith),
          mul_zero]
  by_cases hT : signedArea (K 0) (K 1) (K 2) = 0
  · have hs := hsumA (K 0) (K 1) (K 2)
    rw [hT, zero_mul]; unfold orientInd; split_ifs <;> [linarith; linarith; rfl]
  · rw [baseSpline_def, ite_eq_right hT]
    rcases lt_or_gt_of_ne hT with hlt | hgt
    · have h := hpos (u := K 0) (v := K 2) (w := K 1) (by rw [signedArea_swap]; linarith)
        (hy 0 2 fun e ↦ hT (by rw [e, signedArea_self_outer]))
        (hy 2 1 fun e ↦ hT (by rw [e, signedArea_self_right]))
        (hy 1 0 fun e ↦ hT (by rw [e, signedArea_self_left]))
      rw [signedArea_swap, triArea_swap, orientInd_swap] at h
      have hiff := memHalfOpenTriangle_swap (K 0) (K 1) (K 2) x
      by_cases hm : memHalfOpenTriangle (K 0) (K 1) (K 2) x
      · rw [ite_eq_left (hiff.mpr hm)] at h; rw [ite_eq_left hm]; linarith
      · rw [ite_eq_right (mt hiff.mp hm)] at h; rw [ite_eq_right hm]; linarith
    · exact hpos hgt (hy 0 1 fun e ↦ hT (by rw [e, signedArea_self_left]))
        (hy 1 2 fun e ↦ hT (by rw [e, signedArea_self_right]))
        (hy 2 0 fun e ↦ hT (by rw [e, signedArea_self_outer]))

private lemma orientInd_four_sum (p : Fin 4 → Pt) (y : Pt)
    (hy : ∀ i j : Fin 4, p i ≠ p j → signedArea (p i) (p j) y ≠ 0) :
    orientInd (p 1) (p 2) (p 3) y - orientInd (p 0) (p 2) (p 3) y +
      orientInd (p 0) (p 1) (p 3) y - orientInd (p 0) (p 1) (p 2) y = 0 := by
  by_cases h01 : p 0 = p 1; · rw [h01, orientInd_self_left, orientInd_self_left]; ring
  by_cases h02 : p 0 = p 2
  · rw [h02, orientInd_self_left, orientInd_self_outer, ← orientInd_cycle (p 1) (p 2) (p 3),
      orientInd_swap, orientInd_cycle]; ring
  by_cases h03 : p 0 = p 3
  · rw [h03, orientInd_self_outer, orientInd_self_outer, orientInd_cycle]; ring
  by_cases h12 : p 1 = p 2; · rw [h12, orientInd_self_left, orientInd_self_right]; ring
  by_cases h13 : p 1 = p 3
  · rw [h13, orientInd_self_outer, orientInd_self_right, orientInd_swap]; ring
  by_cases h23 : p 2 = p 3; · rw [h23, orientInd_self_right, orientInd_self_right]; ring
  classical
  set s01 := signedArea (p 0) (p 1) y; set s02 := signedArea (p 0) (p 2) y
  set s03 := signedArea (p 0) (p 3) y; set s12 := signedArea (p 1) (p 2) y
  set s13 := signedArea (p 1) (p 3) y; set s23 := signedArea (p 2) (p 3) y
  have hpl : s01 * s23 - s02 * s13 + s03 * s12 = 0 := by
    simp only [s01, s02, s03, s12, s13, s23, signedArea_def]; ring
  let b01 := decide (0 < s01); let b02 := decide (0 < s02); let b03 := decide (0 < s03)
  let b12 := decide (0 < s12); let b13 := decide (0 < s13); let b23 := decide (0 < s23)
  have hm : ∀ {q r : ℝ}, q ≠ 0 → r ≠ 0 →
      ((decide (0 < q) == decide (0 < r)) = true → 0 < q * r) ∧
      ((decide (0 < q) != decide (0 < r)) = true → q * r < 0) := fun {q r} hq hr ↦ by
    rcases lt_or_gt_of_ne hq with hq' | hq' <;> rcases lt_or_gt_of_ne hr with hr' | hr' <;>
      simp [not_lt_of_gt, hq', hr'] <;> nlinarith
  have hp1 : !((b01 == b23) && (b02 != b13) && (b03 == b12)) = true := by
    rcases h : ((b01 == b23) && (b02 != b13) && (b03 == b12)) with _ | _
    · rfl
    · simp only [Bool.and_eq_true] at h
      linarith [(hm (hy 0 1 h01) (hy 2 3 h23)).1 h.1.1, (hm (hy 0 2 h02) (hy 1 3 h13)).2 h.1.2,
        (hm (hy 0 3 h03) (hy 1 2 h12)).1 h.2]
  have hp2 : !((b01 != b23) && (b02 == b13) && (b03 != b12)) = true := by
    rcases h : ((b01 != b23) && (b02 == b13) && (b03 != b12)) with _ | _
    · rfl
    · simp only [Bool.and_eq_true] at h
      linarith [(hm (hy 0 1 h01) (hy 2 3 h23)).2 h.1.1, (hm (hy 0 2 h02) (hy 1 3 h13)).1 h.1.2,
        (hm (hy 0 3 h03) (hy 1 2 h12)).2 h.2]
  have hc : ∀ i j k : Fin 4, p i ≠ p j → p j ≠ p k → p i ≠ p k →
      orientInd (p i) (p j) (p k) y = (orientIndBool (decide (0 < signedArea (p i) (p j) y))
        (decide (0 < signedArea (p j) (p k) y)) (decide (0 < signedArea (p i) (p k) y)) : ℝ) :=
    fun i j k hij hjk hik ↦ by
      unfold orientInd; rw [signedArea_swap_left (p i) (p k) y]
      rcases lt_or_gt_of_ne (hy i j hij) with ha | ha <;>
        rcases lt_or_gt_of_ne (hy j k hjk) with hb | hb <;>
        rcases lt_or_gt_of_ne (hy i k hik) with hc' | hc' <;>
        simp [orientIndBool, ha, hb, hc', lt_asymm]
  rw [hc 1 2 3 h12 h23 h13, hc 0 2 3 h02 h23 h03, hc 0 1 3 h01 h13 h03, hc 0 1 2 h01 h12 h02]
  exact_mod_cast orientIndBool_plucker b01 b02 b03 b12 b13 b23 hp1 hp2

/-- **4-point half-open signed-triangle identity**: for any four planar points $p_0, p_1, p_2, p_3$,
any $x \in \mathbb{R}^2$, and any weights $\mu$ with $\sum \mu_i = 0$ and $\sum \mu_i p_i = 0$,
$\sum_i \mu_i \cdot \mathrm{baseSpline}(p \circ i.\mathrm{succAbove})(x) = 0$. -/
theorem four_point_halfOpenTriangle_identity (p : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (μ : Fin 4 → ℝ) (hsum : ∑ i, μ i = 0)
    (hvec : ∑ i, μ i • p i = 0) :
    ∑ i : Fin 4, μ i * baseSpline (p ∘ i.succAbove) x = 0 := by
  by_cases hdeg : ∀ i : Fin 4,
      signedArea (p (i.succAbove 0)) (p (i.succAbove 1)) (p (i.succAbove 2)) = 0
  · exact sum_eq_zero fun i _ ↦ by simp [baseSpline_def, hdeg i]
  push Not at hdeg; obtain ⟨k, hk⟩ := hdeg
  let A : Fin 4 → ℝ := fun i ↦
    (-1 : ℝ) ^ (i : ℕ) * signedArea (p (i.succAbove 0)) (p (i.succAbove 1)) (p (i.succAbove 2))
  have hAk : A k ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hk
  have hμ : ∀ i : Fin 4, μ i = (μ k / A k) * A i := fun i ↦ by
    have := four_point_mu_mul_area p μ hsum hvec i k; field_simp [hAk]; linarith
  choose δp hδp_pos hδp using fun q : Fin 4 × Fin 4 ↦
    (by by_cases hab : p q.1 = p q.2
        · exact ⟨1, zero_lt_one, fun _ _ h ↦ absurd hab h⟩
        · obtain ⟨δ, hδ, hp⟩ := eventually_halfPlanePos_iff (x := x) hab
          exact ⟨δ, hδ, fun ε hε _ ↦ hp ε hε⟩ :
      ∃ δ > 0, ∀ ε ∈ Ioo (0 : ℝ) δ, p q.1 ≠ p q.2 →
        (halfPlanePos (p q.1) (p q.2) x ↔ 0 < signedArea (p q.1) (p q.2) (paraPert x ε)) ∧
        signedArea (p q.1) (p q.2) (paraPert x ε) ≠ 0)
  let δ := univ.inf' univ_nonempty δp
  have hδ : 0 < δ := (lt_inf'_iff _).mpr fun q _ ↦ hδp_pos q
  let y := paraPert x (δ / 2)
  have hy : ∀ a b : Fin 4, p a ≠ p b →
      (halfPlanePos (p a) (p b) x ↔ 0 < signedArea (p a) (p b) y) ∧
      signedArea (p a) (p b) y ≠ 0 := fun a b hab ↦
    hδp (a, b) (δ / 2) ⟨half_pos hδ, (half_lt_self hδ).trans_le (inf'_le δp (mem_univ (a, b)))⟩ hab
  have hterm : ∀ i : Fin 4, A i * baseSpline (p ∘ i.succAbove) x = (-1 : ℝ) ^ (i : ℕ) *
      orientInd (p (i.succAbove 0)) (p (i.succAbove 1)) (p (i.succAbove 2)) y := fun i ↦ by
    dsimp only [A]; rw [mul_assoc]; congr 1
    exact signedArea_mul_baseSpline fun a b hab ↦ (hy (i.succAbove a) (i.succAbove b) hab).1
  calc ∑ i : Fin 4, μ i * baseSpline (p ∘ i.succAbove) x
      = (μ k / A k) * ∑ i : Fin 4, A i * baseSpline (p ∘ i.succAbove) x := by
          rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by rw [hμ i, mul_assoc]
    _ = (μ k / A k) * (orientInd (p 1) (p 2) (p 3) y - orientInd (p 0) (p 2) (p 3) y +
          orientInd (p 0) (p 1) (p 3) y - orientInd (p 0) (p 1) (p 2) y) := by
          congr 1; simp_rw [hterm]; rw [Fin.sum_univ_four]
          simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.succAbove, Fin.lt_def,
            Fin.val_castSucc, Fin.castSucc_zero, Fin.castSucc_one, Fin.succ_zero_eq_one,
            Fin.succ_one_eq_two]; norm_num; ring
    _ = 0 := by rw [orientInd_four_sum p y (fun a b hab ↦ (hy a b hab).2), mul_zero]

end HalfOpenTriangle

/-! ### Recursive bivariate simplex splines and Micchelli's recurrence -/

section BivSpline

/-- Predicate asserting that a finite planar knot tuple contains a noncollinear triple. -/
def hasPositiveArea {n : ℕ} (K : Fin n → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ i j k, signedArea (K i) (K j) (K k) ≠ 0

/-- Definitional unfolding of `SimplexSpline.hasPositiveArea`. -/
theorem hasPositiveArea_def {n : ℕ} (K : Fin n → EuclideanSpace ℝ (Fin 2)) :
    hasPositiveArea K = (∃ i j k, signedArea (K i) (K j) (K k) ≠ 0) := rfl

private lemma triArea_comp_perm (K : Fin 3 → Pt) (σ : Equiv.Perm (Fin 3)) :
    triArea (K (σ 0)) (K (σ 1)) (K (σ 2)) = triArea (K 0) (K 1) (K 2) :=
  perm_fin3_eq triArea triArea_cycle triArea_swap K σ

private lemma hasPositiveArea_fin3_iff (K : Fin 3 → Pt) :
    hasPositiveArea K ↔ signedArea (K 0) (K 1) (K 2) ≠ 0 := by
  refine ⟨fun ⟨i, j, k, h⟩ h0 ↦ h ?_, fun h ↦ ⟨0, 1, 2, h⟩⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, signedArea_self_left, signedArea_self_right, signedArea_self_outer] <;>
    linarith [signedArea_cycle (K 0) (K 1) (K 2), signedArea_cycle (K 1) (K 2) (K 0),
      signedArea_swap (K 0) (K 1) (K 2), signedArea_swap (K 1) (K 2) (K 0),
      signedArea_swap_left (K 0) (K 1) (K 2), signedArea_swap_left (K 2) (K 1) (K 0)]

private lemma hasPositiveArea_of_comp_succAbove {n : ℕ} {K : Fin (n + 1) → Pt} {i : Fin (n + 1)}
    (h : hasPositiveArea (K ∘ i.succAbove)) : hasPositiveArea K :=
  let ⟨a, b, c, habc⟩ := h; ⟨i.succAbove a, i.succAbove b, i.succAbove c, habc⟩

private lemma hasPositiveArea_comp_succAbove_of_ne_zero {n : ℕ} {K : Fin (n + 1) → Pt}
    (hK : hasPositiveArea K) {μ : Fin (n + 1) → ℝ} (hsum : ∑ j, μ j = 0)
    (hvec : ∑ j, μ j • K j = 0) {i : Fin (n + 1)} (hi : μ i ≠ 0) :
    hasPositiveArea (K ∘ i.succAbove) := by
  obtain ⟨a, b, c, habc⟩ := hK
  have hbuild : ∀ p q r, p ≠ i → q ≠ i → r ≠ i → signedArea (K p) (K q) (K r) ≠ 0 →
      hasPositiveArea (K ∘ i.succAbove) := fun p q r hp hq hr h ↦ by
    obtain ⟨p', rfl⟩ := Fin.exists_succAbove_eq hp; obtain ⟨q', rfl⟩ := Fin.exists_succAbove_eq hq
    obtain ⟨r', rfl⟩ := Fin.exists_succAbove_eq hr; exact ⟨p', q', r', h⟩
  have hstep : ∀ p q, p ≠ i → q ≠ i → signedArea (K p) (K q) (K i) ≠ 0 →
      hasPositiveArea (K ∘ i.succAbove) := fun p q hp hq hpqi ↦ by
    by_contra hno; have h0 := signedArea_sum_smul_zero (K p) (K q) K μ hsum hvec
    rw [sum_eq_single i (fun j _ hji ↦ by
      by_cases hj : signedArea (K p) (K q) (K j) = 0; · rw [hj, mul_zero]
      exact absurd (hbuild p q j hp hq hji hj) hno) (by simp)] at h0
    exact mul_ne_zero hi hpqi h0
  by_cases ha : a = i
  · subst ha; exact hstep b c (fun e ↦ habc (by rw [e, signedArea_self_left]))
      (fun e ↦ habc (by rw [e, signedArea_self_outer])) (by rwa [signedArea_cycle])
  by_cases hb : b = i
  · subst hb; exact hstep c a (fun e ↦ habc (by rw [e, signedArea_self_right])) ha
      (by rwa [signedArea_cycle, signedArea_cycle])
  by_cases hc : c = i; · subst hc; exact hstep a b ha hb habc
  exact hbuild a b c ha hb hc habc

/-- Planar bivariate simplex spline $M[\boldsymbol{K}](x)$ of degree $d$ on $d + 3$ knots. -/
noncomputable def bivSpline :
    ∀ {d : ℕ}, (Fin (d + 3) → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) → ℝ
  | 0, K, x => baseSpline K x
  | d + 1, K, x =>
      have := Classical.propDecidable (hasPositiveArea K)
      if hK : hasPositiveArea K then
        let i := Classical.choose hK; let j := Classical.choose (Classical.choose_spec hK)
        let k := Classical.choose (Classical.choose_spec (Classical.choose_spec hK))
        let D := signedArea (K i) (K j) (K k)
        ∑ m : Fin (d + 4), (if m = i then signedArea x (K j) (K k) / D
          else if m = j then signedArea (K i) x (K k) / D
          else if m = k then signedArea (K i) (K j) x / D else 0) * bivSpline (K ∘ m.succAbove) x
      else 0

@[simp, grind =] theorem bivSpline_zero (K : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : bivSpline K x = baseSpline K x := rfl

private noncomputable def canonWeights {n : ℕ} (K : Fin n → Pt) (hK : hasPositiveArea K)
    (x : Pt) : Fin n → ℝ :=
  let i := Classical.choose hK; let j := Classical.choose (Classical.choose_spec hK)
  let k := Classical.choose (Classical.choose_spec (Classical.choose_spec hK))
  let D := signedArea (K i) (K j) (K k)
  fun m ↦ if m = i then signedArea x (K j) (K k) / D
    else if m = j then signedArea (K i) x (K k) / D
    else if m = k then signedArea (K i) (K j) x / D else 0

private lemma bivSpline_succ_eq_canon {d : ℕ} {K : Fin (d + 4) → Pt} (hK : hasPositiveArea K)
    (x : Pt) : bivSpline K x =
      ∑ m : Fin (d + 4), canonWeights K hK x m * bivSpline (K ∘ m.succAbove) x := by
  simp only [bivSpline, hK, ↓reduceDIte, canonWeights]

private lemma canonWeights_spec {n : ℕ} (K : Fin n → Pt) (hK : hasPositiveArea K) (x : Pt) :
    (∑ m, canonWeights K hK x m = 1) ∧ (∑ m, canonWeights K hK x m • K m = x) := by
  set i := Classical.choose hK; set j := Classical.choose (Classical.choose_spec hK)
  set k := Classical.choose (Classical.choose_spec (Classical.choose_spec hK))
  have hD : signedArea (K i) (K j) (K k) ≠ 0 :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hK))
  have hij : i ≠ j := fun e ↦ hD (by rw [e, signedArea_self_left])
  have hjk : j ≠ k := fun e ↦ hD (by rw [e, signedArea_self_right])
  have hik : i ≠ k := fun e ↦ hD (by rw [e, signedArea_self_outer])
  have h0 : ∀ m, m ∉ ({i, j, k} : Finset (Fin n)) → canonWeights K hK x m = 0 := fun m hm ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    unfold canonWeights; simp [i, j, k, hm.1, hm.2.1, hm.2.2]
  refine ⟨?_, ?_⟩
  · rw [← sum_subset (subset_univ ({i, j, k} : Finset _)) (fun m _ hm ↦ h0 m hm),
      sum_insert (by simp [hij, hik]), sum_insert (by simp [hjk]), sum_singleton, ← add_assoc]
    simpa [canonWeights, i, j, k, hij.symm, hik.symm, hjk.symm] using sum_signedArea_div hD x
  · rw [← sum_subset (subset_univ ({i, j, k} : Finset _)) (fun m _ hm ↦ by rw [h0 m hm, zero_smul]),
      sum_insert (by simp [hij, hik]), sum_insert (by simp [hjk]), sum_singleton, ← add_assoc]
    simpa [canonWeights, i, j, k, hij.symm, hik.symm, hjk.symm] using
      (sum_signedArea_smul hD x).symm

/-- Any bivariate simplex spline on collinear knots vanishes identically. -/
theorem bivSpline_eq_zero_of_not_hasPositiveArea {d : ℕ}
    {K : Fin (d + 3) → EuclideanSpace ℝ (Fin 2)} (hK : ¬ hasPositiveArea K)
    (x : EuclideanSpace ℝ (Fin 2)) : bivSpline K x = 0 := by
  cases d with
  | zero => rw [bivSpline_zero, baseSpline_def]; simp [show signedArea (K 0) (K 1) (K 2) = 0 from
      by_contra fun hne ↦ hK ((hasPositiveArea_fin3_iff K).mpr hne)]
  | succ d => simp [bivSpline, hK]

private lemma sum_succAbove_eq {n : ℕ} {M : Type*} [AddCommGroup M] (f : Fin (n + 1) → M)
    (i : Fin (n + 1)) {s : M} (hs : ∑ m, f m = s) : ∑ j, f (i.succAbove j) = s - f i :=
  eq_sub_of_add_eq' ((Fin.sum_univ_succAbove f i).symm.trans hs)

private lemma sum_antisym_succAbove {n : ℕ} {α : Type*} (K : Fin (n + 2) → α)
    (a b : Fin (n + 2) → ℝ) (F : (Fin n → α) → ℝ) :
    ∑ i : Fin (n + 2), ∑ j : Fin (n + 1), (a i * b (i.succAbove j) - b i * a (i.succAbove j)) *
        F (K ∘ i.succAbove ∘ j.succAbove) = 0 := by
  have hi : ∀ p : Fin (n + 2) × Fin (n + 1),
      ((p.1.succAbove p.2).succAbove (p.2.predAbove p.1),
        (p.2.predAbove p.1).predAbove (p.1.succAbove p.2)) = p := fun ⟨i, j⟩ ↦
    Prod.ext (Fin.succAbove_succAbove_predAbove i j) (Fin.predAbove_predAbove_succAbove i j)
  let e : Fin (n + 2) × Fin (n + 1) ≃ Fin (n + 2) × Fin (n + 1) :=
    ⟨fun p ↦ (p.1.succAbove p.2, p.2.predAbove p.1),
     fun p ↦ (p.1.succAbove p.2, p.2.predAbove p.1), hi, hi⟩
  set S := ∑ p : Fin (n + 2) × Fin (n + 1), (a p.1 * b (p.1.succAbove p.2) -
    b p.1 * a (p.1.succAbove p.2)) * F (K ∘ p.1.succAbove ∘ p.2.succAbove)
  have hS : S = -S := by
    dsimp only [S]; conv_lhs => rw [← Equiv.sum_comp e]
    rw [← sum_neg_distrib]; refine sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
    dsimp [e]; rw [Fin.succAbove_succAbove_predAbove,
      show K ∘ (i.succAbove j).succAbove ∘ (j.predAbove i).succAbove =
        K ∘ i.succAbove ∘ j.succAbove from funext fun k ↦
        congrArg K (Fin.succAbove_succAbove_succAbove_predAbove i j k)]; ring
  rw [← Fintype.sum_prod_type']; linarith

/-- Homogeneous linear-dependence identity: if $\sum \mu_i = 0$ and $\sum \mu_i K_i = 0$, then
$\sum \mu_i M[\boldsymbol{K} \setminus \{K_i\}](x) = 0$. -/
theorem bivSpline_sum_zero : ∀ {d : ℕ} (K : Fin (d + 4) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (μ : Fin (d + 4) → ℝ),
    ∑ i, μ i = 0 → ∑ i, μ i • K i = 0 →
      ∑ i : Fin (d + 4), μ i * bivSpline (K ∘ i.succAbove) x = 0
  | 0, K, x, μ, hsum, hvec => four_point_halfOpenTriangle_identity K x μ hsum hvec
  | d + 1, K, x, μ, hsum, hvec => by
    by_cases hK : hasPositiveArea K
    · let β := canonWeights K hK x
      have hβ1 := (canonWeights_spec K hK x).1; have hβx := (canonWeights_spec K hK x).2
      have hih : ∀ (K' : Fin (d + 4) → Pt) (hK' : hasPositiveArea K') (γ : Fin (d + 4) → ℝ),
          ∑ m, γ m = 1 → ∑ m, γ m • K' m = x →
            bivSpline K' x = ∑ m : Fin (d + 4), γ m * bivSpline (K' ∘ m.succAbove) x :=
        fun K' hK' γ hγ1 hγx ↦ by
          have hd := bivSpline_sum_zero K' x (fun m ↦ canonWeights K' hK' x m - γ m)
            (by rw [sum_sub_distrib, (canonWeights_spec K' hK' x).1, hγ1, sub_self])
            (by simp_rw [sub_smul]; rw [sum_sub_distrib, (canonWeights_spec K' hK' x).2, hγx,
                sub_self])
          simp_rw [sub_mul, sum_sub_distrib] at hd; linarith [bivSpline_succ_eq_canon hK' x]
      have hrow : ∀ i : Fin (d + 5), μ i * bivSpline (K ∘ i.succAbove) x =
          ∑ j : Fin (d + 4), (μ i * β (i.succAbove j) - β i * μ (i.succAbove j)) *
            bivSpline (K ∘ i.succAbove ∘ j.succAbove) x := fun i ↦ by
        by_cases hμi : μ i = 0
        · have hz := bivSpline_sum_zero (K ∘ i.succAbove) x (μ ∘ i.succAbove)
            (by simpa [hμi] using sum_succAbove_eq μ i hsum)
            (by simpa [hμi] using sum_succAbove_eq (fun m ↦ μ m • K m) i hvec)
          rw [hμi, zero_mul, show ∑ j : Fin (d + 4), (0 * β (i.succAbove j) -
              β i * μ (i.succAbove j)) * bivSpline (K ∘ i.succAbove ∘ j.succAbove) x =
              (-β i) * ∑ j : Fin (d + 4), (μ ∘ i.succAbove) j *
                bivSpline ((K ∘ i.succAbove) ∘ j.succAbove) x by
            rw [mul_sum]; refine sum_congr rfl fun j _ ↦ ?_
            change (0 * _ - _) * bivSpline ((K ∘ i.succAbove) ∘ j.succAbove) x = _; dsimp; ring,
            hz, mul_zero]
        · let γ : Fin (d + 4) → ℝ := fun j ↦ β (i.succAbove j) - (β i / μ i) * μ (i.succAbove j)
          rw [hih (K ∘ i.succAbove) (hasPositiveArea_comp_succAbove_of_ne_zero hK hsum hvec hμi) γ
            (by simp only [γ, sum_sub_distrib, ← mul_sum, sum_succAbove_eq β i hβ1,
                sum_succAbove_eq μ i hsum]; field_simp [hμi]; ring)
            (by simp only [γ, sub_smul, mul_smul, sum_sub_distrib, ← smul_sum, Function.comp_apply,
                sum_succAbove_eq (fun m ↦ β m • K m) i hβx,
                sum_succAbove_eq (fun m ↦ μ m • K m) i hvec, zero_sub, smul_neg]
                rw [smul_smul, div_mul_cancel₀ _ hμi]; abel), mul_sum]
          refine sum_congr rfl fun j _ ↦ ?_
          change μ i * (γ j * bivSpline (K ∘ i.succAbove ∘ j.succAbove) x) = _
          dsimp [γ]; field_simp [hμi]
      simp_rw [hrow]; exact sum_antisym_succAbove K μ β (fun L ↦ bivSpline L x)
    · exact sum_eq_zero fun i _ ↦ by
        rw [bivSpline_eq_zero_of_not_hasPositiveArea
          (fun h ↦ hK (hasPositiveArea_of_comp_succAbove h)), mul_zero]

/-- **Micchelli's recurrence**: for any knot tuple $K$ with positive area and any affine
coordinates $\beta$ of $x$ on $K$,
$M[\boldsymbol{K}](x) = \sum_i \beta_i M[\boldsymbol{K} \setminus \{K_i\}](x)$. -/
theorem bivSpline_recurrence {d : ℕ} {K : Fin (d + 4) → EuclideanSpace ℝ (Fin 2)}
    (hK : hasPositiveArea K) (x : EuclideanSpace ℝ (Fin 2)) (β : Fin (d + 4) → ℝ)
    (hβ1 : ∑ i, β i = 1) (hβx : ∑ i, β i • K i = x) :
    bivSpline K x = ∑ i : Fin (d + 4), β i * bivSpline (K ∘ i.succAbove) x := by
  have hd := bivSpline_sum_zero K x (fun i ↦ canonWeights K hK x i - β i)
    (by rw [sum_sub_distrib, (canonWeights_spec K hK x).1, hβ1, sub_self])
    (by simp_rw [sub_smul]; rw [sum_sub_distrib, (canonWeights_spec K hK x).2, hβx, sub_self])
  simp_rw [sub_mul, sum_sub_distrib] at hd; linarith [bivSpline_succ_eq_canon hK x]

/-- Area-normalized bivariate simplex spline
$Q_A[\boldsymbol{K}](x) = A \cdot M[\boldsymbol{K}](x)$. -/
noncomputable def areaSpline {d : ℕ} (A : ℝ) (K : Fin (d + 3) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ := A * bivSpline K x

/-- Definitional unfolding of `SimplexSpline.areaSpline`. -/
theorem areaSpline_def {d : ℕ} (A : ℝ) (K : Fin (d + 3) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : areaSpline A K x = A * bivSpline K x := rfl

/-- Area-normalized recurrence branch 1: `areaSpline` vanishes on collinear knots. -/
theorem areaSpline_eq_zero_of_not_hasPositiveArea {d : ℕ} (A : ℝ)
    {K : Fin (d + 3) → EuclideanSpace ℝ (Fin 2)} (hK : ¬ hasPositiveArea K)
    (x : EuclideanSpace ℝ (Fin 2)) : areaSpline A K x = 0 := by
  rw [areaSpline_def, bivSpline_eq_zero_of_not_hasPositiveArea hK, mul_zero]

/-- Area-normalized recurrence branch 2: degree-$0$ noncollinear triangle. -/
theorem areaSpline_zero {A : ℝ} {K : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hK : signedArea (K 0) (K 1) (K 2) ≠ 0) (x : EuclideanSpace ℝ (Fin 2)) :
    areaSpline A K x =
      (have := Classical.propDecidable (memHalfOpenTriangle (K 0) (K 1) (K 2) x)
       if memHalfOpenTriangle (K 0) (K 1) (K 2) x then A / triArea (K 0) (K 1) (K 2) else 0) := by
  rw [areaSpline_def, bivSpline_zero, baseSpline_def, ite_eq_right hK]
  split_ifs <;> simp [div_eq_mul_inv]

/-- Area-normalized recurrence branch 3: degree $d + 1$ with positive area. -/
theorem areaSpline_recurrence {d : ℕ} (A : ℝ) {K : Fin (d + 4) → EuclideanSpace ℝ (Fin 2)}
    (hK : hasPositiveArea K) (x : EuclideanSpace ℝ (Fin 2)) (β : Fin (d + 4) → ℝ)
    (hβ1 : ∑ i, β i = 1) (hβx : ∑ i, β i • K i = x) :
    areaSpline A K x = ∑ i : Fin (d + 4), β i * areaSpline A (K ∘ i.succAbove) x := by
  rw [areaSpline_def, bivSpline_recurrence hK x β hβ1 hβx, mul_sum]
  exact sum_congr rfl fun i _ ↦ by rw [areaSpline_def]; ring

/-- Full $\mathfrak{S}_{d+3}$ permutation invariance of `bivSpline`. -/
theorem bivSpline_comp_perm : ∀ {d : ℕ} (K : Fin (d + 3) → EuclideanSpace ℝ (Fin 2))
    (σ : Equiv.Perm (Fin (d + 3))) (x : EuclideanSpace ℝ (Fin 2)),
    bivSpline (K ∘ σ) x = bivSpline K x
  | 0, K, σ, x => by
    simp only [bivSpline_zero, baseSpline_def, Function.comp_apply]
    have htri := triArea_comp_perm K σ; have hmem := memHalfOpenTriangle_comp_perm K σ x
    have hz : signedArea (K (σ 0)) (K (σ 1)) (K (σ 2)) = 0 ↔ signedArea (K 0) (K 1) (K 2) = 0 := by
      rw [← triArea_eq_zero_iff, ← triArea_eq_zero_iff, htri]
    by_cases hA : signedArea (K 0) (K 1) (K 2) = 0
    · rw [ite_eq_left (hz.mpr hA), ite_eq_left hA]
    · rw [ite_eq_right (mt hz.mp hA), ite_eq_right hA]
      by_cases hm : memHalfOpenTriangle (K 0) (K 1) (K 2) x
      · rw [ite_eq_left (hmem.mpr hm), ite_eq_left hm, htri]
      · rw [ite_eq_right (mt hmem.mp hm), ite_eq_right hm]
  | d + 1, K, σ, x => by
    have hpos : hasPositiveArea (K ∘ σ) ↔ hasPositiveArea K :=
      ⟨fun ⟨i, j, k, h⟩ ↦ ⟨σ i, σ j, σ k, h⟩,
       fun ⟨i, j, k, h⟩ ↦ ⟨σ.symm i, σ.symm j, σ.symm k, by simpa using h⟩⟩
    by_cases hK : hasPositiveArea K
    · let β := canonWeights K hK x
      rw [bivSpline_recurrence (hpos.mpr hK) x (β ∘ σ)
          ((Equiv.sum_comp σ β).trans (canonWeights_spec K hK x).1)
          ((Equiv.sum_comp σ (fun j ↦ β j • K j)).trans (canonWeights_spec K hK x).2),
        bivSpline_recurrence hK x β (canonWeights_spec K hK x).1 (canonWeights_spec K hK x).2,
        ← Equiv.sum_comp σ (fun j ↦ β j * bivSpline (K ∘ j.succAbove) x)]
      refine sum_congr rfl fun i _ ↦ congrArg (β (σ i) * ·) ?_
      choose f hf using fun m : Fin (d + 3) ↦
        Fin.exists_succAbove_eq (σ.injective.ne (Fin.succAbove_ne i m))
      have hfi : Function.Injective f := fun m₁ m₂ h ↦
        Fin.succAbove_right_injective (σ.injective (by rw [← hf, ← hf, h]))
      let τ : Equiv.Perm (Fin (d + 3)) := Equiv.ofBijective f
        ⟨hfi, Finite.injective_iff_surjective.mp hfi⟩
      rw [show (K ∘ σ) ∘ i.succAbove = (K ∘ (σ i).succAbove) ∘ τ from
          funext fun m ↦ congrArg K (hf m).symm, bivSpline_comp_perm]
    · rw [bivSpline_eq_zero_of_not_hasPositiveArea (mt hpos.mp hK),
        bivSpline_eq_zero_of_not_hasPositiveArea hK]

/-- Full $\mathfrak{S}_{d+3}$ permutation invariance of `areaSpline`. -/
theorem areaSpline_comp_perm {d : ℕ} (A : ℝ) (K : Fin (d + 3) → EuclideanSpace ℝ (Fin 2))
    (σ : Equiv.Perm (Fin (d + 3))) (x : EuclideanSpace ℝ (Fin 2)) :
    areaSpline A (K ∘ σ) x = areaSpline A K x := by
  rw [areaSpline_def, areaSpline_def, bivSpline_comp_perm]

/-- Support containment: `bivSpline K x` vanishes outside `convexHull ℝ (Set.range K)`. -/
theorem bivSpline_eq_zero_of_notMem_convexHull : ∀ {d : ℕ}
    {K : Fin (d + 3) → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)},
    x ∉ convexHull ℝ (Set.range K) → bivSpline K x = 0
  | 0, K, x, hx => by
    rw [bivSpline_zero, baseSpline_def]; split_ifs with h0 hmem
    · rfl
    · exfalso; refine hx ((show ({K 0, K 1, K 2} : Set _) = Set.range K by
        ext y; simp only [mem_insert_iff, mem_singleton_iff, Set.mem_range]
        exact ⟨by rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩],
          fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi]⟩) ▸
        mem_convexHull_of_memHalfOpenTriangle hmem)
    · rfl
  | d + 1, K, x, hx => by
    by_cases hK : hasPositiveArea K
    · rw [bivSpline_recurrence hK x (canonWeights K hK x) (canonWeights_spec K hK x).1
        (canonWeights_spec K hK x).2]
      exact sum_eq_zero fun i _ ↦ by rw [bivSpline_eq_zero_of_notMem_convexHull
        (fun h ↦ hx (convexHull_mono (range_comp_subset_range i.succAbove K) h)), mul_zero]
    · exact bivSpline_eq_zero_of_not_hasPositiveArea hK x

/-- Nonnegativity of `bivSpline` everywhere on $\mathbb{R}^2$. -/
theorem bivSpline_nonneg : ∀ {d : ℕ} (K : Fin (d + 3) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)), 0 ≤ bivSpline K x
  | 0, K, x => by
    rw [bivSpline_zero, baseSpline_def]
    split_ifs <;> [exact le_rfl; exact inv_nonneg.mpr (triArea_nonneg _ _ _); exact le_rfl]
  | d + 1, K, x => by
    by_cases hK : hasPositiveArea K
    · by_cases hx : x ∈ convexHull ℝ (Set.range K)
      · rw [convexHull_range_eq_exists_affineCombination] at hx
        obtain ⟨s, w, hw0, hw1, hwx⟩ := hx
        let β : Fin (d + 4) → ℝ := fun i ↦ if i ∈ s then w i else 0
        rw [bivSpline_recurrence hK x β
          (by dsimp [β]; rw [sum_ite_mem, Finset.univ_inter]; exact hw1)
          (by rw [← hwx, affineCombination_eq_linear_combination s K w hw1]
              simp_rw [show ∀ i, β i • K i = if i ∈ s then w i • K i else 0 from fun i ↦ by
                dsimp [β]; split_ifs <;> simp, sum_ite_mem, Finset.univ_inter])]
        exact sum_nonneg fun i _ ↦ mul_nonneg (by dsimp [β]; split_ifs with hi; exacts [hw0 i hi,
          le_rfl]) (bivSpline_nonneg _ x)
      · rw [bivSpline_eq_zero_of_notMem_convexHull hx]
    · rw [bivSpline_eq_zero_of_not_hasPositiveArea hK]

/-- Nonnegativity of `areaSpline` for $A \ge 0$. -/
theorem areaSpline_nonneg {d : ℕ} {A : ℝ} (hA : 0 ≤ A)
    (K : Fin (d + 3) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ areaSpline A K x := mul_nonneg hA (bivSpline_nonneg K x)

private lemma det_affineEquiv_ne (Φ : Pt ≃ᵃ[ℝ] Pt) : LinearMap.det Φ.linear.toLinearMap ≠ 0 := by
  rw [← LinearEquiv.coe_det]; exact Units.ne_zero _

/-- Off-knotline affine covariance: $|\det \Phi_{\mathrm{lin}}| M[\Phi \circ K](\Phi x) = M[K](x)$.
-/
theorem bivSpline_affineEquiv : ∀ {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (K : Fin (d + 3) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)),
    (∀ i j : Fin (d + 3), K i ≠ K j → signedArea (K i) (K j) x ≠ 0) →
      |LinearMap.det Φ.linear.toLinearMap| * bivSpline (Φ ∘ K) (Φ x) = bivSpline K x
  | 0, Φ, K, x, hx => by
    have hdet := det_affineEquiv_ne Φ
    have hΦ : ∀ a b c, signedArea (Φ a) (Φ b) (Φ c) =
        LinearMap.det Φ.linear.toLinearMap * signedArea a b c :=
      fun a b c ↦ signedArea_affineMap Φ.toAffineMap a b c
    have hΦtri : triArea (Φ (K 0)) (Φ (K 1)) (Φ (K 2)) =
        |LinearMap.det Φ.linear.toLinearMap| * triArea (K 0) (K 1) (K 2) :=
      triArea_affineMap Φ.toAffineMap (K 0) (K 1) (K 2)
    simp only [bivSpline_zero, baseSpline_def, Function.comp_apply]
    by_cases h0 : signedArea (K 0) (K 1) (K 2) = 0; · simp [hΦ, h0]
    have h0' : signedArea (Φ (K 0)) (Φ (K 1)) (Φ (K 2)) ≠ 0 := by rw [hΦ]; exact mul_ne_zero hdet h0
    have he1 := hx 0 1 fun h ↦ h0 (by rw [h, signedArea_self_left])
    have he2 := hx 1 2 fun h ↦ h0 (by rw [h, signedArea_self_right])
    have he3 := hx 2 0 fun h ↦ h0 (by rw [h, signedArea_self_outer])
    have hmem : memHalfOpenTriangle (Φ (K 0)) (Φ (K 1)) (Φ (K 2)) (Φ x) ↔
        memHalfOpenTriangle (K 0) (K 1) (K 2) x := by
      rw [memHalfOpenTriangle_iff_pos_barycentric_of_ne h0' (by rw [hΦ]; exact mul_ne_zero hdet he1)
        (by rw [hΦ]; exact mul_ne_zero hdet he2) (by rw [hΦ]; exact mul_ne_zero hdet he3),
        memHalfOpenTriangle_iff_pos_barycentric_of_ne h0 he1 he2 he3]
      simp only [hΦ, mul_div_mul_left _ _ hdet]
    rw [ite_eq_right h0', ite_eq_right h0]
    by_cases hm : memHalfOpenTriangle (K 0) (K 1) (K 2) x
    · rw [ite_eq_left (hmem.mpr hm), ite_eq_left hm, hΦtri, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (abs_ne_zero.mpr hdet), one_mul]
    · rw [ite_eq_right (mt hmem.mp hm), ite_eq_right hm, mul_zero]
  | d + 1, Φ, K, x, hx => by
    have hdet := det_affineEquiv_ne Φ
    have hΦ : ∀ a b c, signedArea (Φ a) (Φ b) (Φ c) =
        LinearMap.det Φ.linear.toLinearMap * signedArea a b c :=
      fun a b c ↦ signedArea_affineMap Φ.toAffineMap a b c
    have hpos : hasPositiveArea (Φ ∘ K) ↔ hasPositiveArea K := by
      simp only [hasPositiveArea_def, Function.comp_apply, hΦ, mul_ne_zero_iff]
      exact ⟨fun ⟨i, j, k, _, h⟩ ↦ ⟨i, j, k, h⟩, fun ⟨i, j, k, h⟩ ↦ ⟨i, j, k, hdet, h⟩⟩
    by_cases hK : hasPositiveArea K
    · let β := canonWeights K hK x
      have hβ1 := (canonWeights_spec K hK x).1; have hβx := (canonWeights_spec K hK x).2
      have hβΦx : ∑ i, β i • (Φ ∘ K) i = Φ x := by
        have h := map_affineCombination univ K β hβ1 Φ.toAffineMap
        rw [affineCombination_eq_linear_combination _ _ _ hβ1,
          affineCombination_eq_linear_combination _ _ _ hβ1, hβx] at h; exact h.symm
      rw [bivSpline_recurrence (hpos.mpr hK) (Φ x) β hβ1 hβΦx,
        bivSpline_recurrence hK x β hβ1 hβx, mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, mul_comm |LinearMap.det Φ.linear.toLinearMap| (β i), mul_assoc]
      exact congrArg (β i * ·) (bivSpline_affineEquiv Φ (K ∘ i.succAbove) x
        fun a b hab ↦ hx (i.succAbove a) (i.succAbove b) hab)
    · rw [bivSpline_eq_zero_of_not_hasPositiveArea (mt hpos.mp hK),
        bivSpline_eq_zero_of_not_hasPositiveArea hK, mul_zero]

/-- Off-knotline affine invariance of `areaSpline`:
$Q_{|\det \Phi_{\mathrm{lin}}| A}[\Phi \circ K](\Phi x) = Q_A[K](x)$. -/
theorem areaSpline_affineEquiv {d : ℕ} (A : ℝ)
    (Φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (K : Fin (d + 3) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2))
    (hx : ∀ i j : Fin (d + 3), K i ≠ K j → signedArea (K i) (K j) x ≠ 0) :
    areaSpline (|LinearMap.det Φ.linear.toLinearMap| * A) (Φ ∘ K) (Φ x) = areaSpline A K x := by
  rw [areaSpline_def, areaSpline_def, mul_comm |LinearMap.det Φ.linear.toLinearMap| A, mul_assoc,
    bivSpline_affineEquiv Φ K x hx]

/-- Knot insertion: for $y = \sum \alpha_i K_i$ ($\sum \alpha_i = 1$),
$M[\boldsymbol{K}](x) = \sum \alpha_i M[\mathrm{update}(\boldsymbol{K}, i, y)](x)$. -/
theorem bivSpline_knotInsertion {d : ℕ} (K : Fin (d + 3) → EuclideanSpace ℝ (Fin 2))
    (y x : EuclideanSpace ℝ (Fin 2)) (α : Fin (d + 3) → ℝ)
    (hα1 : ∑ i, α i = 1) (hαy : ∑ i, α i • K i = y) :
    bivSpline K x = ∑ i : Fin (d + 3), α i * bivSpline (Function.update K i y) x := by
  let K' : Fin (d + 4) → Pt := Fin.cons y K; let μ : Fin (d + 4) → ℝ := Fin.cons (-1 : ℝ) α
  have hzero := bivSpline_sum_zero K' x μ (by rw [Fin.sum_univ_succ]; simp [μ, hα1])
    (by rw [Fin.sum_univ_succ]; simp [μ, K', hαy])
  rw [Fin.sum_univ_succ] at hzero
  have h0 : K' ∘ (0 : Fin (d + 4)).succAbove = K := funext fun j ↦ by simp [K']
  have hperm : ∀ i : Fin (d + 3),
      bivSpline (K' ∘ i.succ.succAbove) x = bivSpline (Function.update K i y) x := fun i ↦ by
    let f : Fin (d + 3) → Fin (d + 3) := Fin.cases i (fun k ↦ i.succAbove k)
    have hf : Function.Injective f := fun a b h ↦ by
      cases a using Fin.cases with
      | zero => cases b using Fin.cases with
        | zero => rfl | succ k => exact absurd h (Fin.succAbove_ne i k).symm
      | succ j => cases b using Fin.cases with
        | zero => exact absurd h (Fin.succAbove_ne i j)
        | succ k => exact congrArg Fin.succ (Fin.succAbove_right_injective h)
    let σ : Equiv.Perm (Fin (d + 3)) :=
      Equiv.ofBijective f ⟨hf, Finite.injective_iff_surjective.mp hf⟩
    rw [show K' ∘ i.succ.succAbove = Function.update K i y ∘ σ by
      funext m; cases m using Fin.cases with
      | zero =>
        have hv : i.succ.succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt i.succ 0 (Fin.succ_pos i)
        have hs0 : σ 0 = i := rfl; simp [K', hv, hs0]
      | succ k =>
        have hv : i.succ.succAbove k.succ = (i.succAbove k).succ := by
          by_cases h : k.castSucc < i
          · rw [Fin.succAbove_of_castSucc_lt i k h,
              Fin.succAbove_of_castSucc_lt i.succ k.succ (by simpa [Fin.lt_def] using h)]; rfl
          · push Not at h; rw [Fin.succAbove_of_le_castSucc i k h,
              Fin.succAbove_of_le_castSucc i.succ k.succ (by simpa [Fin.le_def] using h)]
        have hsk : σ k.succ = i.succAbove k := rfl; simp [K', hv, hsk],
      bivSpline_comp_perm (Function.update K i y) σ x]
  simp only [μ, Fin.cons_zero, Fin.cons_succ, h0] at hzero; simp_rw [hperm] at hzero; linarith

private lemma baseSpline_eventuallyEq_const {K : Fin 3 → Pt} {x u : Pt}
    (hx : ∀ i j : Fin 3, K i ≠ K j → signedArea (K i) (K j) x ≠ 0) :
    (fun t : ℝ ↦ baseSpline K (x + t • u)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ baseSpline K x := by
  by_cases h0 : signedArea (K 0) (K 1) (K 2) = 0
  · exact Eventually.of_forall fun t ↦ by simp [baseSpline_def, h0]
  have hkeep : ∀ a b : Pt, signedArea a b x ≠ 0 →
      ∀ᶠ t in 𝓝 (0 : ℝ), halfPlanePos a b (x + t • u) ↔ halfPlanePos a b x := fun a b hne ↦ by
    have hc : Continuous fun t : ℝ ↦ signedArea a b (x + t • u) := by
      rw [show (fun t : ℝ ↦ signedArea a b (x + t • u)) = fun t ↦
          ((b 0 - a 0) * (x 1 + t * u 1 - a 1) - (b 1 - a 1) * (x 0 + t * u 0 - a 0)) / 2 from
        funext fun t ↦ by simp [signedArea_def]]; fun_prop
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hc.continuousAt.eventually (Iio_mem_nhds (by simpa using hlt))).mono fun t ht ↦ by
        rw [halfPlanePos_iff_pos_of_ne ht.ne, halfPlanePos_iff_pos_of_ne hne]
        exact iff_of_false ht.not_gt hlt.not_gt
    · exact (hc.continuousAt.eventually (Ioi_mem_nhds (by simpa using hgt))).mono fun t ht ↦ by
        rw [halfPlanePos_iff_pos_of_ne ht.ne', halfPlanePos_iff_pos_of_ne hne]
        exact iff_of_true ht hgt
  filter_upwards [hkeep (K 0) (K 1) (hx 0 1 fun h ↦ h0 (by rw [h, signedArea_self_left])),
    hkeep (K 1) (K 2) (hx 1 2 fun h ↦ h0 (by rw [h, signedArea_self_right])),
    hkeep (K 2) (K 0) (hx 2 0 fun h ↦ h0 (by rw [h, signedArea_self_outer])),
    hkeep (K 0) (K 2) (hx 0 2 fun h ↦ h0 (by rw [h, signedArea_self_outer])),
    hkeep (K 2) (K 1) (hx 2 1 fun h ↦ h0 (by rw [h, signedArea_self_right])),
    hkeep (K 1) (K 0) (hx 1 0 fun h ↦ h0 (by rw [h, signedArea_self_left]))] with
    t h1 h2 h3 h4 h5 h6
  have hiff : memHalfOpenTriangle (K 0) (K 1) (K 2) (x + t • u) ↔
      memHalfOpenTriangle (K 0) (K 1) (K 2) x := by
    rw [memHalfOpenTriangle_def, memHalfOpenTriangle_def, h1, h2, h3, h4, h5, h6]
  rw [baseSpline_def, baseSpline_def, ite_eq_right h0, ite_eq_right h0]
  by_cases hm : memHalfOpenTriangle (K 0) (K 1) (K 2) x
  · rw [ite_eq_left (hiff.mpr hm), ite_eq_left hm]
  · rw [ite_eq_right (mt hiff.mp hm), ite_eq_right hm]

private lemma bivSpline_line_eq {d : ℕ} {K : Fin (d + 4) → Pt} (hK : hasPositiveArea K) {x u : Pt}
    {μ : Fin (d + 4) → ℝ} (hμ0 : ∑ i, μ i = 0) (hμu : ∑ i, μ i • K i = u) :
    (fun t : ℝ ↦ bivSpline K (x + t • u)) = fun t ↦ ∑ i : Fin (d + 4),
      (canonWeights K hK x i + t * μ i) * bivSpline (K ∘ i.succAbove) (x + t • u) :=
  funext fun t ↦ bivSpline_recurrence hK (x + t • u) (fun i ↦ canonWeights K hK x i + t * μ i)
    (by rw [sum_add_distrib, ← mul_sum, (canonWeights_spec K hK x).1, hμ0]; ring)
    (by simp_rw [add_smul, mul_smul]
        rw [sum_add_distrib, ← smul_sum, (canonWeights_spec K hK x).2, hμu])

private lemma hasDerivAt_bivSpline_of_not_pos {d : ℕ} {K : Fin (d + 4) → Pt}
    (hK : ¬ hasPositiveArea K) (x u : Pt) (μ : Fin (d + 4) → ℝ) :
    HasDerivAt (fun t : ℝ ↦ bivSpline K (x + t • u))
      ((d + 1 : ℝ) * ∑ i : Fin (d + 4), μ i * bivSpline (K ∘ i.succAbove) x) 0 := by
  rw [show (fun t : ℝ ↦ bivSpline K (x + t • u)) = fun _ ↦ 0 from funext fun _ ↦
      bivSpline_eq_zero_of_not_hasPositiveArea hK _, sum_eq_zero fun i _ ↦ by
      rw [bivSpline_eq_zero_of_not_hasPositiveArea
        (fun h ↦ hK (hasPositiveArea_of_comp_succAbove h)), mul_zero], mul_zero]
  exact hasDerivAt_const 0 0

/-- Directional derivative recurrence: for $u = \sum \mu_i K_i$ ($\sum \mu_i = 0$) and $x$ off all
knotlines of $K$, $t \mapsto M[\boldsymbol{K}](x + t u)$ has derivative
$(d + 1) \sum \mu_i M[\boldsymbol{K} \setminus \{K_i\}](x)$ at $t = 0$. -/
theorem hasDerivAt_bivSpline : ∀ {d : ℕ} (K : Fin (d + 4) → EuclideanSpace ℝ (Fin 2))
    (x u : EuclideanSpace ℝ (Fin 2)) (μ : Fin (d + 4) → ℝ), ∑ i, μ i = 0 → ∑ i, μ i • K i = u →
    (∀ i j : Fin (d + 4), K i ≠ K j → signedArea (K i) (K j) x ≠ 0) →
      HasDerivAt (fun t : ℝ ↦ bivSpline K (x + t • u))
        ((d + 1 : ℝ) * ∑ i : Fin (d + 4), μ i * bivSpline (K ∘ i.succAbove) x) 0
  | 0, K, x, u, μ, hμ0, hμu, hx => by
    by_cases hK : hasPositiveArea K; swap; · exact hasDerivAt_bivSpline_of_not_pos hK x u μ
    rw [bivSpline_line_eq hK hμ0 hμu]
    simpa using HasDerivAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ canonWeights K hK x i + t * μ i) (μ i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (μ i)).const_add (canonWeights K hK x i)
      have hc : HasDerivAt (fun t : ℝ ↦ bivSpline (K ∘ i.succAbove) (x + t • u)) 0 0 :=
        (hasDerivAt_const (0 : ℝ) (baseSpline (K ∘ i.succAbove) x)).congr_of_eventuallyEq
          (baseSpline_eventuallyEq_const fun a b hab ↦ hx (i.succAbove a) (i.succAbove b) hab)
      simpa using hlin.fun_mul hc
  | d + 1, K, x, u, μ, hμ0, hμu, hx => by
    by_cases hK : hasPositiveArea K; swap; · exact hasDerivAt_bivSpline_of_not_pos hK x u μ
    let β := canonWeights K hK x
    have hβ1 := (canonWeights_spec K hK x).1; have hβx := (canonWeights_spec K hK x).2
    have hsub : ∀ i : Fin (d + 5), ∃ D : ℝ,
        HasDerivAt (fun t : ℝ ↦ bivSpline (K ∘ i.succAbove) (x + t • u)) D 0 ∧
        β i * D = (d + 1 : ℝ) * ∑ j : Fin (d + 4),
            (β i * μ (i.succAbove j) - μ i * β (i.succAbove j)) *
              bivSpline (K ∘ i.succAbove ∘ j.succAbove) x +
          (d + 1 : ℝ) * μ i * bivSpline (K ∘ i.succAbove) x := fun i ↦ by
      by_cases hKi : hasPositiveArea (K ∘ i.succAbove)
      · let lam := canonWeights (K ∘ i.succAbove) hKi x
        let ν : Fin (d + 4) → ℝ := fun j ↦ canonWeights (K ∘ i.succAbove) hKi (x + u) j - lam j
        have hlam1 : ∑ j, lam j = 1 := (canonWeights_spec (K ∘ i.succAbove) hKi x).1
        have hlamx : ∑ j, lam j • K (i.succAbove j) = x := (canonWeights_spec _ hKi x).2
        have hν0 : ∑ j, ν j = 0 := by
          simp only [ν, lam, sum_sub_distrib, (canonWeights_spec _ hKi _).1, sub_self]
        have hνu : ∑ j, ν j • (K ∘ i.succAbove) j = u := by
          simp only [ν, lam, sub_smul, sum_sub_distrib, (canonWeights_spec _ hKi _).2,
            add_sub_cancel_left]
        refine ⟨_, hasDerivAt_bivSpline (K ∘ i.succAbove) x u ν hν0 hνu
          (fun a b hab ↦ hx (i.succAbove a) (i.succAbove b) hab), ?_⟩
        let η : Fin (d + 4) → ℝ := fun j ↦
          β i * μ (i.succAbove j) - μ i * β (i.succAbove j) + μ i * lam j - β i * ν j
        have hzero := bivSpline_sum_zero (K ∘ i.succAbove) x η
          (by simp only [η, sum_sub_distrib, sum_add_distrib, ← mul_sum,
              sum_succAbove_eq β i hβ1, sum_succAbove_eq μ i hμ0, hlam1, hν0]; ring)
          (by have hνu' : ∑ j, ν j • K (i.succAbove j) = u := hνu
              simp only [η, sub_smul, add_smul, mul_smul, sum_sub_distrib, sum_add_distrib,
                ← smul_sum, Function.comp_apply, sum_succAbove_eq (fun m ↦ β m • K m) i hβx,
                sum_succAbove_eq (fun m ↦ μ m • K m) i hμu, hlamx, hνu', smul_sub,
                smul_comm (β i) (μ i)]; abel)
        simp only [η, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, mul_assoc, ← mul_sum]
          at hzero
        rw [← bivSpline_recurrence hKi x lam hlam1 hlamx] at hzero
        simp only [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum, Function.comp_assoc] at hzero ⊢
        linear_combination -(d + 1 : ℝ) * hzero
      · refine ⟨0, by
          rw [show (fun t : ℝ ↦ bivSpline (K ∘ i.succAbove) (x + t • u)) = fun _ ↦ 0 from
            funext fun _ ↦ bivSpline_eq_zero_of_not_hasPositiveArea hKi _]
          exact hasDerivAt_const 0 0, ?_⟩
        rw [mul_zero, bivSpline_eq_zero_of_not_hasPositiveArea hKi, mul_zero, add_zero]
        symm; refine mul_eq_zero_of_right _ (sum_eq_zero fun j _ ↦ ?_)
        change _ * bivSpline ((K ∘ i.succAbove) ∘ j.succAbove) x = 0
        rw [bivSpline_eq_zero_of_not_hasPositiveArea
          (fun h ↦ hKi (hasPositiveArea_of_comp_succAbove h)), mul_zero]
    choose D hD_deriv hD_eq using hsub
    rw [bivSpline_line_eq hK hμ0 hμu]
    convert HasDerivAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ β i + t * μ i) (μ i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (μ i)).const_add (β i)
      simpa using hlin.fun_mul (hD_deriv i) using 1
    have hsumD : ∑ i : Fin (d + 5), β i * D i =
        (d + 1 : ℝ) * ∑ i : Fin (d + 5), μ i * bivSpline (K ∘ i.succAbove) x := by
      simp_rw [hD_eq, sum_add_distrib, ← mul_sum]
      rw [sum_antisym_succAbove K β μ (fun L ↦ bivSpline L x), mul_zero, zero_add]
      simp_rw [mul_assoc, ← mul_sum]
    rw [sum_add_distrib, hsumD]; push_cast; ring

end BivSpline

/-! ### Concrete degree-$0$ and degree-$1$ nontrivial witnesses -/

section Witnesses

/-- Standard planar triangle knots $(0, e_0, e_1)$ in $\mathbb{R}^2$. -/
noncomputable def stdTriangleKnots : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  Fin.cases 0 (Fin.cases (EuclideanSpace.single 0 1) (fun _ ↦ EuclideanSpace.single 1 1))

/-- Definitional unfolding of `SimplexSpline.stdTriangleKnots`. -/
theorem stdTriangleKnots_def : stdTriangleKnots =
    Fin.cases 0 (Fin.cases (EuclideanSpace.single 0 1) (fun _ ↦ EuclideanSpace.single 1 1)) := rfl

@[simp, grind =] theorem stdTriangleKnots_zero : stdTriangleKnots 0 = 0 := rfl

@[simp, grind =] theorem stdTriangleKnots_one :
    stdTriangleKnots 1 = EuclideanSpace.single 0 1 := rfl

@[simp, grind =] theorem stdTriangleKnots_two :
    stdTriangleKnots 2 = EuclideanSpace.single 1 1 := rfl

/-- Four planar knots $(0, e_0, e_1, (\tfrac{1}{3}, \tfrac{1}{3}))$ giving a degree-$1$ witness. -/
noncomputable def linearWitnessKnots : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  Fin.snoc stdTriangleKnots (WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 3 : ℝ)))

/-- Definitional unfolding of `SimplexSpline.linearWitnessKnots`. -/
theorem linearWitnessKnots_def : linearWitnessKnots =
    Fin.snoc stdTriangleKnots (WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 3 : ℝ))) := rfl

private lemma single_two_notMem_hull {n : ℕ} {K : Fin n → Pt} (hK : ∀ i, K i 0 ≤ 1) :
    EuclideanSpace.single 0 (2 : ℝ) ∉ convexHull ℝ (Set.range K) := fun h ↦ by
  have hle : (EuclideanSpace.single 0 (2 : ℝ) : Pt) 0 ≤ 1 :=
    convexHull_min (by rintro _ ⟨i, rfl⟩; exact hK i)
      (convex_halfSpace_le (EuclideanSpace.proj 0).isLinear 1) h; simp at hle

/-- Degree-$0$ witness: `stdTriangleKnots` has positive area, value $2$ at $(1/3, 1/3)$, and $0$ at
$(2, 0)$; the constant zero triple has zero area. -/
theorem exists_degree_zero_witness :
    hasPositiveArea stdTriangleKnots ∧
    bivSpline stdTriangleKnots (WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 3 : ℝ))) = 2 ∧
    bivSpline stdTriangleKnots (EuclideanSpace.single 0 2) = 0 ∧
    ¬ hasPositiveArea (fun _ : Fin 3 ↦ (0 : EuclideanSpace ℝ (Fin 2))) := by
  have hA : signedArea (stdTriangleKnots 0) (stdTriangleKnots 1) (stdTriangleKnots 2) = 1 / 2 := by
    simp [signedArea_def]
  have htri : triArea (stdTriangleKnots 0) (stdTriangleKnots 1) (stdTriangleKnots 2) = 1 / 2 := by
    rw [triArea_def, hA]; norm_num
  set p : Pt := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 3 : ℝ))
  have hmem :
      memHalfOpenTriangle (stdTriangleKnots 0) (stdTriangleKnots 1) (stdTriangleKnots 2) p :=
    memHalfOpenTriangle_of_pos_barycentric (by linarith)
      (by rw [hA]; simp [p, signedArea_def]; norm_num) (by rw [hA]; simp [p, signedArea_def])
      (by rw [hA]; simp [p, signedArea_def])
  refine ⟨⟨0, 1, 2, by linarith⟩, ?_, bivSpline_eq_zero_of_notMem_convexHull
      (single_two_notMem_hull fun i ↦ by fin_cases i <;> simp), fun ⟨_, _, _, h⟩ ↦ by simp at h⟩
  rw [bivSpline_zero, baseSpline_def, ite_eq_right (by linarith), ite_eq_left hmem, htri]; norm_num

/-- Degree-$1$ witness: `linearWitnessKnots` has positive area, positive value at $(1/3, 1/3)$,
and value $0$ outside its convex hull at $(2, 0)$. -/
theorem exists_degree_one_witness :
    hasPositiveArea linearWitnessKnots ∧
    0 < bivSpline linearWitnessKnots (WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 3 : ℝ))) ∧
    bivSpline linearWitnessKnots (EuclideanSpace.single 0 2) = 0 := by
  set p : Pt := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 3 : ℝ))
  have hcomp : linearWitnessKnots ∘ (3 : Fin 4).succAbove = stdTriangleKnots := funext fun i ↦ by
    rw [Function.comp_apply, linearWitnessKnots_def, show (3 : Fin 4) = Fin.last 3 from rfl,
      Fin.succAbove_last, Fin.snoc_castSucc]
  have hpos : hasPositiveArea linearWitnessKnots :=
    hasPositiveArea_of_comp_succAbove (i := 3) (by rw [hcomp]; exact exists_degree_zero_witness.1)
  have hval : bivSpline linearWitnessKnots p = 2 := by
    let β : Fin 4 → ℝ := fun i ↦ if i = 3 then 1 else 0
    rw [bivSpline_recurrence hpos p β (by simp [β]) (by
        rw [sum_eq_single 3 (fun j _ hj ↦ by simp [β, hj]) (by simp)]
        simp only [β, ↓reduceIte, one_smul, linearWitnessKnots_def,
          show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last]; rfl),
      sum_eq_single 3 (fun j _ hj ↦ by simp [β, hj]) (by simp)]
    simp only [β, ↓reduceIte, one_mul, hcomp]; exact exists_degree_zero_witness.2.1
  have hnot : EuclideanSpace.single 0 (2 : ℝ) ∉ convexHull ℝ (Set.range linearWitnessKnots) :=
    single_two_notMem_hull fun i ↦ by
      cases i using Fin.lastCases with
      | last => rw [linearWitnessKnots_def, Fin.snoc_last]; simp; norm_num
      | cast j => rw [linearWitnessKnots_def, Fin.snoc_castSucc]; fin_cases j <;> simp
  exact ⟨hpos, by linarith, bivSpline_eq_zero_of_notMem_convexHull hnot⟩

end Witnesses

end SimplexSpline
