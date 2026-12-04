module

public import PaperLib.Analysis.Approximation.SimplexBernstein.PeriodicModulus
public import PaperLib.Analysis.Approximation.SimplexBernstein.PolyApprox
public import PaperLib.Analysis.MvPolynomial.SphericalZonal

import PaperLib.Analysis.Approximation.Jackson.Bernstein
import PaperLib.Analysis.MvPolynomial.ReflectionSubspace

/-!
# Spherical Angular Modulus of Smoothness, Periodic Orbits, and Inverse Theorem

On the Euclidean unit sphere $\mathbb{S}^m \subset \mathbb{R}^{m+1}$ (`m ≥ 1`), we define planar
coordinate rotations $R_{ij,\theta}$, shift operators $T_{ij,\theta} G = G \circ R_{ij,\theta}$,
$r$-th order angular forward differences $\Delta_{ij,\theta}^r = (I - T_{ij,\theta})^r$, and the
Dai–Xu angular modulus of smoothness
$$\omega_r(G, t)_\infty = \max_{0 \le i < j \le m} \sup_{|\theta| \le t}
  \|(I - T_{ij,\theta})^r G\|_{\infty, \mathbb{S}^m}.$$
We establish its basic API, dilation bound, and non-vacuity witnesses, lift planar-rotation
orbits to `AddCircle (2 * Real.pi)`, prove the inverse Bernstein theorem
$E_k^{\mathbb{S}^m}(G) = O(k^{-s}) \implies \omega_r(G, t)_\infty = O(t^s)$ for all $m \ge 1$,
and prove the direct theorem on $\mathbb{S}^1$ (`m = 1`).

## Main declarations

* `MvPolynomial.spherePlaneRot`, `MvPolynomial.spherePlaneRot_def`,
  `MvPolynomial.spherePlaneRot_apply`, `MvPolynomial.spherePlaneRot_self`,
  `MvPolynomial.spherePlaneRot_zero`, `MvPolynomial.spherePlaneRot_add`,
  `MvPolynomial.spherePlaneRot_symm`, `MvPolynomial.inner_spherePlaneRot`,
  `MvPolynomial.measurePreserving_spherePlaneRot`.
* `MvPolynomial.sphereRotOp`, `MvPolynomial.sphereRotOp_def`, `MvPolynomial.sphereRotOp_apply`,
  `MvPolynomial.sphereRotOp_norm_le`, `MvPolynomial.sphereRotOp_zero`,
  `MvPolynomial.sphereRotOp_add`.
* `MvPolynomial.sphereAngularDiff`, `MvPolynomial.sphereAngularDiff_def`,
  `MvPolynomial.sphereAngularDiff_zero`, `MvPolynomial.sphereAngularDiff_succ`,
  `MvPolynomial.sphereAngularDiff_norm_le`.
* `MvPolynomial.sphereAngularModulus`, `MvPolynomial.sphereAngularModulus_def`,
  `MvPolynomial.sphereAngularModulus_nonneg`, `MvPolynomial.sphereAngularModulus_mono`,
  `MvPolynomial.sphereAngularModulus_zero`,
  `MvPolynomial.sphereAngularModulus_le_two_pow_mul_norm`,
  `MvPolynomial.le_sphereAngularModulus`, `MvPolynomial.sphereAngularModulus_le_iff`,
  `MvPolynomial.sphereAngularModulus_add_le`, `MvPolynomial.sphereAngularModulus_two_mul_le`,
  `MvPolynomial.sphereAngularModulus_const_one`,
  `MvPolynomial.sphereAngularModulus_firstCoordHarmonic_pos`.
* `MvPolynomial.orbitLift`, `MvPolynomial.orbitLift_coe`,
  `MvPolynomial.sphereAngularDiff_eq_iterDiff`,
  `MvPolynomial.orbitLift_evalOnSet_mem_trigPolySubspace`,
  `MvPolynomial.sphereAngularModulus_rate_of_bestPolyError_rate`,
  `MvPolynomial.bestPolyError_rate_of_sphereAngularModulus_rate_one`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal Finset NNReal Real RealInnerProductSpace

namespace MvPolynomial

local macro "𝔼 " n:term:arg : term => `(EuclideanSpace ℝ (Fin $n))
local macro "𝕊 " n:term:arg : term => `(Metric.sphere (0 : EuclideanSpace ℝ (Fin $n)) 1)
local macro "σₛ " n:term:arg : term =>
  `(MeasureTheory.Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin $n))))

/-! ### Section 1: Planar Rotations, Angular Differences, and Angular Modulus of Smoothness -/

section PlanarRotations

private lemma fin_sum_erase_two {n : ℕ} {i j : Fin n} (hij : i ≠ j) (f : Fin n → ℝ) :
    ∑ k : Fin n, f k = f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩), add_assoc]

private def planeRotVec {n : ℕ} (i j : Fin n) (θ : ℝ) (x : 𝔼 n) : 𝔼 n :=
  WithLp.toLp 2 fun k ↦ if i = j then x k else if k = i then Real.cos θ * x i - Real.sin θ * x j
    else if k = j then Real.sin θ * x i + Real.cos θ * x j else x k

private lemma planeRotVec_norm {n : ℕ} (i j : Fin n) (θ : ℝ) (x : 𝔼 n) :
    ‖planeRotVec i j θ x‖ = ‖x‖ := by
  by_cases hij : i = j
  · congr 1; exact PiLp.ext fun k ↦ by dsimp only [planeRotVec]; simp [hij]
  · refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    change ∑ k : Fin n, (planeRotVec i j θ x k) ^ 2 = ∑ k : Fin n, (x k) ^ 2
    have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, (planeRotVec i j θ x k) ^ 2 =
        ∑ k ∈ (Finset.univ.erase i).erase j, (x k) ^ 2 :=
      Finset.sum_congr rfl fun k hk ↦ by
        dsimp only [planeRotVec]
        simp [hij, (Finset.mem_erase.mp hk).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]
    rw [fin_sum_erase_two hij, fin_sum_erase_two hij, hrest]
    simp only [planeRotVec, hij, Ne.symm hij, ↓reduceIte]
    linear_combination (x i ^ 2 + x j ^ 2) * Real.sin_sq_add_cos_sq θ

private lemma planeRotVec_comp {n : ℕ} (i j : Fin n) (θ₁ θ₂ : ℝ) (x : 𝔼 n) :
    planeRotVec i j θ₂ (planeRotVec i j θ₁ x) = planeRotVec i j (θ₁ + θ₂) x := by
  refine PiLp.ext fun k ↦ ?_; dsimp only [planeRotVec]
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ↓reduceIte]
    by_cases hki : k = i
    · subst hki; simp only [↓reduceIte, Ne.symm hij, Real.cos_add, Real.sin_add]; ring
    · by_cases hkj : k = j
      · subst hkj; simp only [hki, ↓reduceIte, Real.cos_add, Real.sin_add]; ring
      · simp [hki, hkj]

private lemma planeRotVec_zero {n : ℕ} (i j : Fin n) (x : 𝔼 n) : planeRotVec i j 0 x = x := by
  refine PiLp.ext fun k ↦ ?_; dsimp only [planeRotVec]
  simp only [Real.cos_zero, Real.sin_zero]; split_ifs <;> simp_all

private def planeRotLIE {n : ℕ} (i j : Fin n) (θ : ℝ) : 𝔼 n ≃ₗᵢ[ℝ] 𝔼 n where
  toFun := planeRotVec i j θ
  invFun := planeRotVec i j (-θ)
  map_add' x y := PiLp.ext fun k ↦ by dsimp only [planeRotVec, PiLp.add_apply]; split_ifs <;> ring
  map_smul' c x := PiLp.ext fun k ↦ by
    dsimp only [planeRotVec, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
  left_inv x := by rw [planeRotVec_comp, add_neg_cancel, planeRotVec_zero]
  right_inv x := by rw [planeRotVec_comp, neg_add_cancel, planeRotVec_zero]
  norm_map' := planeRotVec_norm i j θ

/-- Rotation by angle `θ` in the `(i, j)` coordinate plane on the Euclidean unit sphere
`𝕊 (m + 1)` (the identity homeomorphism when `i = j`). -/
def spherePlaneRot (m : ℕ) (i j : Fin (m + 1)) (θ : ℝ) : 𝕊 (m + 1) ≃ₜ 𝕊 (m + 1) where
  toFun u := ⟨planeRotVec i j θ u.1, by
    rw [mem_sphere_zero_iff_norm, planeRotVec_norm]; exact mem_sphere_zero_iff_norm.mp u.2⟩
  invFun u := ⟨planeRotVec i j (-θ) u.1, by
    rw [mem_sphere_zero_iff_norm, planeRotVec_norm]; exact mem_sphere_zero_iff_norm.mp u.2⟩
  left_inv u := Subtype.ext <| by
    change planeRotVec i j (-θ) (planeRotVec i j θ u.1) = u.1
    rw [planeRotVec_comp, add_neg_cancel, planeRotVec_zero]
  right_inv u := Subtype.ext <| by
    change planeRotVec i j θ (planeRotVec i j (-θ) u.1) = u.1
    rw [planeRotVec_comp, neg_add_cancel, planeRotVec_zero]
  continuous_toFun := Continuous.subtype_mk
    ((planeRotLIE i j θ).continuous.comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk
    ((planeRotLIE i j (-θ)).continuous.comp continuous_subtype_val) _

/-- Definitional formula for `MvPolynomial.spherePlaneRot`. -/
theorem spherePlaneRot_def (m : ℕ) (i j : Fin (m + 1)) (θ : ℝ) (u : 𝕊 (m + 1)) :
    (spherePlaneRot m i j θ u : 𝔼 (m + 1)) =
      WithLp.toLp 2 fun k ↦ if i = j then u.1 k
        else if k = i then Real.cos θ * u.1 i - Real.sin θ * u.1 j
        else if k = j then Real.sin θ * u.1 i + Real.cos θ * u.1 j else u.1 k := by rfl

/-- Coordinatewise evaluation of `MvPolynomial.spherePlaneRot`. -/
@[simp, grind =]
theorem spherePlaneRot_apply (m : ℕ) (i j : Fin (m + 1)) (θ : ℝ) (u : 𝕊 (m + 1))
    (k : Fin (m + 1)) :
    (spherePlaneRot m i j θ u).1 k = if i = j then u.1 k
      else if k = i then Real.cos θ * u.1 i - Real.sin θ * u.1 j
      else if k = j then Real.sin θ * u.1 i + Real.cos θ * u.1 j else u.1 k := by rfl

/-- Rotation in a degenerate plane `(i, i)` is the identity homeomorphism. -/
@[simp, grind =]
theorem spherePlaneRot_self (m : ℕ) (i : Fin (m + 1)) (θ : ℝ) :
    spherePlaneRot m i i θ = Homeomorph.refl (𝕊 (m + 1)) :=
  Homeomorph.ext fun _ ↦ Subtype.ext <| PiLp.ext fun _ ↦ by simp

/-- Rotation by angle `0` is the identity homeomorphism. -/
@[simp, grind =]
theorem spherePlaneRot_zero (m : ℕ) (i j : Fin (m + 1)) :
    spherePlaneRot m i j 0 = Homeomorph.refl (𝕊 (m + 1)) :=
  Homeomorph.ext fun u ↦ Subtype.ext <| planeRotVec_zero i j u.1

/-- Group law `R_{ij, θ₁ + θ₂} = R_{ij, θ₂} ∘ R_{ij, θ₁}` for planar rotations. -/
theorem spherePlaneRot_add (m : ℕ) (i j : Fin (m + 1)) (θ₁ θ₂ : ℝ) :
    spherePlaneRot m i j (θ₁ + θ₂) =
      (spherePlaneRot m i j θ₁).trans (spherePlaneRot m i j θ₂) :=
  Homeomorph.ext fun u ↦ Subtype.ext <| (planeRotVec_comp i j θ₁ θ₂ u.1).symm

/-- Inverse of `spherePlaneRot m i j θ` is `spherePlaneRot m i j (-θ)`. -/
@[simp, grind =]
theorem spherePlaneRot_symm (m : ℕ) (i j : Fin (m + 1)) (θ : ℝ) :
    (spherePlaneRot m i j θ).symm = spherePlaneRot m i j (-θ) := Homeomorph.ext fun _ ↦ by rfl

/-- Planar rotation preserves Euclidean inner products on the unit sphere `𝕊 (m + 1)`. -/
theorem inner_spherePlaneRot (m : ℕ) (i j : Fin (m + 1)) (θ : ℝ) (u v : 𝕊 (m + 1)) :
    ⟪(spherePlaneRot m i j θ u : 𝔼 (m + 1)), (spherePlaneRot m i j θ v : 𝔼 (m + 1))⟫ =
      ⟪(u : 𝔼 (m + 1)), (v : 𝔼 (m + 1))⟫ :=
  (planeRotLIE i j θ).inner_map_map u.1 v.1

/-- Planar rotation preserves the surface measure `σₛ (m + 1)` on `𝕊 (m + 1)` for `1 ≤ m`. -/
theorem measurePreserving_spherePlaneRot {m : ℕ} (hm : 1 ≤ m) (i j : Fin (m + 1)) (θ : ℝ) :
    MeasurePreserving (spherePlaneRot m i j θ) (σₛ (m + 1)) (σₛ (m + 1)) := by
  let U := planeRotLIE i j θ
  have hrot_eq : (spherePlaneRot m i j θ : 𝕊 (m + 1) → 𝕊 (m + 1)) = U.unitSphereEquiv :=
    _root_.funext fun y ↦ Subtype.ext (LinearIsometryEquiv.coe_unitSphereEquiv_apply U y).symm
  rw [hrot_eq, toSphere_eq_smul_uniformSphereMeasure (by omega)]
  exact (measurePreserving_unitSphereEquiv U).smul_measure _

private lemma spherePlaneRot_periodic (m : ℕ) (i j : Fin (m + 1)) (θ : ℝ) (u : 𝕊 (m + 1)) :
    spherePlaneRot m i j (θ + 2 * Real.pi) u = spherePlaneRot m i j θ u :=
  Subtype.ext <| PiLp.ext fun _ ↦ by
    simp [spherePlaneRot_apply, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Planar rotation shift $T_{ij,\theta} G = G \circ R_{ij,\theta}$ on `C(𝕊 (m + 1), ℝ)`. -/
def sphereRotOp (m : ℕ) (i j : Fin (m + 1)) (θ : ℝ) : C(𝕊 (m + 1), ℝ) →L[ℝ] C(𝕊 (m + 1), ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun G ↦ G.comp ⟨spherePlaneRot m i j θ, (spherePlaneRot m i j θ).continuous⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun G ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg G)]; exact fun _ ↦ G.norm_coe_le_norm _

/-- Definitional formula for `MvPolynomial.sphereRotOp`. -/
theorem sphereRotOp_def (m : ℕ) (i j : Fin (m + 1)) (θ : ℝ) (G : C(𝕊 (m + 1), ℝ)) :
    sphereRotOp m i j θ G =
      G.comp ⟨spherePlaneRot m i j θ, (spherePlaneRot m i j θ).continuous⟩ := by rfl

/-- Pointwise evaluation of `MvPolynomial.sphereRotOp`. -/
@[simp, grind =]
theorem sphereRotOp_apply (m : ℕ) (i j : Fin (m + 1)) (θ : ℝ) (G : C(𝕊 (m + 1), ℝ))
    (u : 𝕊 (m + 1)) : sphereRotOp m i j θ G u = G (spherePlaneRot m i j θ u) := by rfl

/-- Contraction bound `‖sphereRotOp m i j θ G‖ ≤ ‖G‖`. -/
theorem sphereRotOp_norm_le (m : ℕ) (i j : Fin (m + 1)) (θ : ℝ) (G : C(𝕊 (m + 1), ℝ)) :
    ‖sphereRotOp m i j θ G‖ ≤ ‖G‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg G)]; exact fun _ ↦ G.norm_coe_le_norm _

/-- At `θ = 0`, `sphereRotOp m i j 0` is the identity operator. -/
@[simp, grind =]
theorem sphereRotOp_zero (m : ℕ) (i j : Fin (m + 1)) :
    sphereRotOp m i j 0 = ContinuousLinearMap.id ℝ C(𝕊 (m + 1), ℝ) :=
  ContinuousLinearMap.ext fun _ ↦ ContinuousMap.ext fun _ ↦ by simp

/-- Composition law `T_{ij, θ₁ + θ₂} = T_{ij, θ₁} ∘ T_{ij, θ₂}`. -/
theorem sphereRotOp_add (m : ℕ) (i j : Fin (m + 1)) (θ₁ θ₂ : ℝ) :
    sphereRotOp m i j (θ₁ + θ₂) = (sphereRotOp m i j θ₁).comp (sphereRotOp m i j θ₂) :=
  ContinuousLinearMap.ext fun _ ↦ ContinuousMap.ext fun _ ↦ by
    simp [sphereRotOp_apply, spherePlaneRot_add]

/-- Order-`r` angular forward difference `(I - T_{ij, θ}) ^ r` on `C(𝕊 (m + 1), ℝ)`. -/
def sphereAngularDiff (m : ℕ) (i j : Fin (m + 1)) (r : ℕ) (θ : ℝ) :
    C(𝕊 (m + 1), ℝ) →L[ℝ] C(𝕊 (m + 1), ℝ) :=
  (ContinuousLinearMap.id ℝ C(𝕊 (m + 1), ℝ) - sphereRotOp m i j θ) ^ r

/-- Definitional formula for `MvPolynomial.sphereAngularDiff`. -/
theorem sphereAngularDiff_def (m : ℕ) (i j : Fin (m + 1)) (r : ℕ) (θ : ℝ) :
    sphereAngularDiff m i j r θ =
      (ContinuousLinearMap.id ℝ C(𝕊 (m + 1), ℝ) - sphereRotOp m i j θ) ^ r := by rfl

/-- Zero-order angular difference is the identity operator. -/
@[simp, grind =]
theorem sphereAngularDiff_zero (m : ℕ) (i j : Fin (m + 1)) (θ : ℝ) :
    sphereAngularDiff m i j 0 θ = ContinuousLinearMap.id ℝ C(𝕊 (m + 1), ℝ) := by
  rw [sphereAngularDiff_def, pow_zero, ContinuousLinearMap.one_def]

/-- Inductive recurrence for `sphereAngularDiff`. -/
theorem sphereAngularDiff_succ (m : ℕ) (i j : Fin (m + 1)) (r : ℕ) (θ : ℝ) :
    sphereAngularDiff m i j (r + 1) θ =
      (ContinuousLinearMap.id ℝ C(𝕊 (m + 1), ℝ) - sphereRotOp m i j θ).comp
        (sphereAngularDiff m i j r θ) := by
  rw [sphereAngularDiff_def, pow_succ', ContinuousLinearMap.mul_def, sphereAngularDiff_def]

private lemma sphereAngularDiff_add_order (m : ℕ) (i j : Fin (m + 1)) (r₁ r₂ : ℕ) (θ : ℝ) :
    sphereAngularDiff m i j (r₁ + r₂) θ =
      (sphereAngularDiff m i j r₁ θ).comp (sphereAngularDiff m i j r₂ θ) := by
  rw [sphereAngularDiff_def, pow_add, ContinuousLinearMap.mul_def, sphereAngularDiff_def,
    sphereAngularDiff_def]

/-- Norm bound `‖sphereAngularDiff m i j r θ G‖ ≤ 2 ^ r * ‖G‖`. -/
theorem sphereAngularDiff_norm_le (m : ℕ) (i j : Fin (m + 1)) (r : ℕ) (θ : ℝ)
    (G : C(𝕊 (m + 1), ℝ)) : ‖sphereAngularDiff m i j r θ G‖ ≤ (2 : ℝ) ^ r * ‖G‖ := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [sphereAngularDiff_succ, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.id_apply, pow_succ', mul_assoc]
    linarith [norm_sub_le (sphereAngularDiff m i j k θ G)
        (sphereRotOp m i j θ (sphereAngularDiff m i j k θ G)),
      sphereRotOp_norm_le m i j θ (sphereAngularDiff m i j k θ G),
      mul_le_mul_of_nonneg_left ih (zero_le_two : (0 : ℝ) ≤ 2)]

/-- The Dai–Xu `r`-th order angular modulus of smoothness on the unit sphere `𝕊 (m + 1)`:
$$\omega_r(G, t)_\infty = \max_{0 \le i < j \le m} \sup_{|\theta| \le t}
  \|(I - T_{ij,\theta})^r G\|_{\infty, \mathbb{S}^m}$$
for `1 ≤ m` and `0 ≤ t`, totalized to `0` when `m = 0` or `t < 0`. -/
def sphereAngularModulus (m r : ℕ) (G : C(𝕊 (m + 1), ℝ)) (t : ℝ) : ℝ :=
  if h : 1 ≤ m ∧ 0 ≤ t then
    Finset.sup' (Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1 < p.2)
      ⟨(⟨0, by have := h.1; omega⟩, ⟨1, by have := h.1; omega⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr zero_lt_one⟩⟩
      (fun ij ↦ sSup {‖sphereAngularDiff m ij.1 ij.2 r θ G‖ | θ ∈ Set.Icc (-t) t})
  else 0

/-- Definitional formula for `MvPolynomial.sphereAngularModulus`. -/
theorem sphereAngularModulus_def (m r : ℕ) (G : C(𝕊 (m + 1), ℝ)) (t : ℝ) :
    sphereAngularModulus m r G t =
      if h : 1 ≤ m ∧ 0 ≤ t then
        Finset.sup' (Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1 < p.2)
          ⟨(⟨0, by have := h.1; omega⟩, ⟨1, by have := h.1; omega⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr zero_lt_one⟩⟩
          (fun ij ↦ sSup {‖sphereAngularDiff m ij.1 ij.2 r θ G‖ | θ ∈ Set.Icc (-t) t})
      else 0 := by rfl

/-- Pointwise lower bound `‖(I - T_{ij, θ})^r G‖ ≤ sphereAngularModulus m r G t`. -/
theorem le_sphereAngularModulus {m r : ℕ} (hm : 1 ≤ m) {i j : Fin (m + 1)} (hij : i < j)
    (G : C(𝕊 (m + 1), ℝ)) {t θ : ℝ} (hθ : θ ∈ Set.Icc (-t) t) :
    ‖sphereAngularDiff m i j r θ G‖ ≤ sphereAngularModulus m r G t := by
  have ht : 0 ≤ t := by linarith [hθ.1, hθ.2]
  rw [sphereAngularModulus_def, dite_eq_left ⟨hm, ht⟩]
  have hbdd : BddAbove {‖sphereAngularDiff m i j r θ G‖ | θ ∈ Set.Icc (-t) t} :=
    ⟨(2 : ℝ) ^ r * ‖G‖, by rintro _ ⟨φ, -, rfl⟩; exact sphereAngularDiff_norm_le m i j r φ G⟩
  exact (le_csSup hbdd ⟨θ, hθ, rfl⟩).trans
    (Finset.le_sup' (f := fun ij : Fin (m + 1) × Fin (m + 1) ↦
      sSup {‖sphereAngularDiff m ij.1 ij.2 r θ G‖ | θ ∈ Set.Icc (-t) t}) (b := (i, j))
      (by simp [hij]))

/-- Upper-bound characterization of `sphereAngularModulus` for `1 ≤ m` and `0 ≤ t`. -/
theorem sphereAngularModulus_le_iff {m r : ℕ} (hm : 1 ≤ m) (G : C(𝕊 (m + 1), ℝ))
    {t M : ℝ} (ht : 0 ≤ t) :
    sphereAngularModulus m r G t ≤ M ↔
      ∀ i j : Fin (m + 1), i < j → ∀ θ ∈ Set.Icc (-t) t,
        ‖sphereAngularDiff m i j r θ G‖ ≤ M :=
  ⟨fun hM i j hij θ hθ ↦ (le_sphereAngularModulus hm hij G hθ).trans hM, fun hM ↦ by
    rw [sphereAngularModulus_def, dite_eq_left ⟨hm, ht⟩]
    refine Finset.sup'_le _ _ fun ⟨i, j⟩ hij ↦
      csSup_le ⟨‖sphereAngularDiff m i j r 0 G‖, 0, ⟨by linarith, ht⟩, rfl⟩ ?_
    rintro _ ⟨θ, hθ, rfl⟩; exact hM i j (Finset.mem_filter.mp hij).2 θ hθ⟩

/-- Nonnegativity `0 ≤ sphereAngularModulus m r G t`. -/
theorem sphereAngularModulus_nonneg (m r : ℕ) (G : C(𝕊 (m + 1), ℝ)) (t : ℝ) :
    0 ≤ sphereAngularModulus m r G t := by
  by_cases h : 1 ≤ m ∧ 0 ≤ t
  · exact (norm_nonneg _).trans (le_sphereAngularModulus h.1
      (Fin.mk_lt_mk.mpr zero_lt_one : (⟨0, by omega⟩ : Fin (m + 1)) < ⟨1, by omega⟩)
      G ⟨by linarith [h.2], h.2⟩)
  · rw [sphereAngularModulus_def, dite_eq_right h]

/-- Monotonicity of `sphereAngularModulus m r G` in the step size `t`. -/
theorem sphereAngularModulus_mono (m r : ℕ) (G : C(𝕊 (m + 1), ℝ)) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    sphereAngularModulus m r G t₁ ≤ sphereAngularModulus m r G t₂ := by
  by_cases h1 : 1 ≤ m ∧ 0 ≤ t₁
  · rw [sphereAngularModulus_le_iff h1.1 G h1.2]
    exact fun i j hij θ hθ ↦ le_sphereAngularModulus h1.1 hij G ⟨by linarith [hθ.1], hθ.2.trans ht⟩
  · rw [sphereAngularModulus_def, dite_eq_right h1]; exact sphereAngularModulus_nonneg m r G t₂

/-- Vanishing on the zero function: `sphereAngularModulus m r 0 t = 0`. -/
@[simp]
theorem sphereAngularModulus_zero (m r : ℕ) (t : ℝ) : sphereAngularModulus m r 0 t = 0 := by
  by_cases h : 1 ≤ m ∧ 0 ≤ t
  · refine le_antisymm ?_ (sphereAngularModulus_nonneg m r 0 t)
    rw [sphereAngularModulus_le_iff h.1 0 h.2]; intro _ _ _ _ _; simp
  · rw [sphereAngularModulus_def, dite_eq_right h]

/-- Norm bound `sphereAngularModulus m r G t ≤ 2 ^ r * ‖G‖`. -/
theorem sphereAngularModulus_le_two_pow_mul_norm (m r : ℕ) (G : C(𝕊 (m + 1), ℝ)) (t : ℝ) :
    sphereAngularModulus m r G t ≤ (2 : ℝ) ^ r * ‖G‖ := by
  by_cases h : 1 ≤ m ∧ 0 ≤ t
  · rw [sphereAngularModulus_le_iff h.1 G h.2]
    exact fun i j _ θ _ ↦ sphereAngularDiff_norm_le m i j r θ G
  · rw [sphereAngularModulus_def, dite_eq_right h]; positivity

/-- Subadditivity `ω_r(G₁ + G₂, t) ≤ ω_r(G₁, t) + ω_r(G₂, t)`. -/
theorem sphereAngularModulus_add_le (m r : ℕ) (G₁ G₂ : C(𝕊 (m + 1), ℝ)) (t : ℝ) :
    sphereAngularModulus m r (G₁ + G₂) t ≤
      sphereAngularModulus m r G₁ t + sphereAngularModulus m r G₂ t := by
  by_cases h : 1 ≤ m ∧ 0 ≤ t
  · rw [sphereAngularModulus_le_iff h.1 (G₁ + G₂) h.2]; intro i j hij θ hθ; rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (le_sphereAngularModulus h.1 hij G₁ hθ)
      (le_sphereAngularModulus h.1 hij G₂ hθ))
  · rw [sphereAngularModulus_def, dite_eq_right h]
    exact add_nonneg (sphereAngularModulus_nonneg m r G₁ t) (sphereAngularModulus_nonneg m r G₂ t)

/-- Doubling-order bound `ω_{2r}(G, t) ≤ 2 ^ r * ω_r(G, t)`. -/
theorem sphereAngularModulus_two_mul_le (m r : ℕ) (G : C(𝕊 (m + 1), ℝ)) (t : ℝ) :
    sphereAngularModulus m (2 * r) G t ≤ (2 : ℝ) ^ r * sphereAngularModulus m r G t := by
  by_cases h : 1 ≤ m ∧ 0 ≤ t
  · rw [sphereAngularModulus_le_iff h.1 G h.2]; intro i j hij θ hθ
    rw [two_mul, sphereAngularDiff_add_order, ContinuousLinearMap.comp_apply]
    exact (sphereAngularDiff_norm_le m i j r θ _).trans
      (mul_le_mul_of_nonneg_left (le_sphereAngularModulus h.1 hij G hθ) (by positivity))
  · rw [sphereAngularModulus_def, dite_eq_right h]
    exact mul_nonneg (by positivity) (sphereAngularModulus_nonneg m r G t)

/-- Negative witness: the constant function `1` has zero `r`-th angular modulus for `1 ≤ r`. -/
theorem sphereAngularModulus_const_one {m r : ℕ} (hr : 1 ≤ r) (t : ℝ) :
    sphereAngularModulus m r (ContinuousMap.const (𝕊 (m + 1)) (1 : ℝ)) t = 0 := by
  by_cases h : 1 ≤ m ∧ 0 ≤ t
  · refine le_antisymm ?_ (sphereAngularModulus_nonneg m r _ t)
    rw [sphereAngularModulus_le_iff h.1 _ h.2]; intro i j _ θ _
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    rw [sphereAngularDiff_def, pow_succ, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply,
      show (ContinuousLinearMap.id ℝ C(𝕊 (m + 1), ℝ) - sphereRotOp m i j θ)
        (ContinuousMap.const (𝕊 (m + 1)) (1 : ℝ)) = 0 from ContinuousMap.ext fun _ ↦ by simp,
      map_zero, norm_zero]
  · rw [sphereAngularModulus_def, dite_eq_right h]

private def planeCirclePt {m : ℕ} (hm : 1 ≤ m) (α : ℝ) : 𝕊 (m + 1) :=
  let i0 : Fin (m + 1) := ⟨0, by omega⟩; let i1 : Fin (m + 1) := ⟨1, by omega⟩
  ⟨WithLp.toLp 2 fun k ↦ if k = i0 then Real.cos α else if k = i1 then Real.sin α else 0, by
    rw [mem_sphere_zero_iff_norm]
    have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    let v : 𝔼 (m + 1) := WithLp.toLp 2 fun k ↦
      if k = i0 then Real.cos α else if k = i1 then Real.sin α else 0
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      change ∑ k : Fin (m + 1),
        (if k = i0 then Real.cos α else if k = i1 then Real.sin α else 0) ^ 2 = 1
      rw [fin_sum_erase_two h01, Finset.sum_eq_zero fun k hk ↦ by
        simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1]]
      simp only [↓reduceIte, h01.symm, add_zero]; linarith [Real.sin_sq_add_cos_sq α]
    nlinarith [norm_nonneg v]⟩

private lemma sphereAngularDiff_firstCoordHarmonic_eq {m : ℕ} (hm : 1 ≤ m) (r : ℕ) (θ α : ℝ) :
    sphereAngularDiff m ⟨0, by omega⟩ ⟨1, by omega⟩ r θ
      (firstCoordHarmonic (m + 1) (by omega)) (planeCirclePt hm α) =
      (((1 - Complex.exp (Complex.I * θ)) ^ r) * Complex.exp (Complex.I * α)).re := by
  let i0 : Fin (m + 1) := ⟨0, by omega⟩; let i1 : Fin (m + 1) := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  induction r generalizing α with
  | zero =>
    rw [sphereAngularDiff_zero, ContinuousLinearMap.id_apply, firstCoordHarmonic_apply, pow_zero,
      one_mul, mul_comm Complex.I, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
      Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im,
      Complex.I_im, mul_one, sub_self, add_zero]; simp [planeCirclePt]
  | succ k ih =>
    rw [sphereAngularDiff_succ, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.id_apply, ContinuousMap.sub_apply, sphereRotOp_apply]
    have hrot : spherePlaneRot m i0 i1 θ (planeCirclePt hm α) = planeCirclePt hm (α + θ) := by
      refine Subtype.ext <| PiLp.ext fun l ↦ ?_
      rw [spherePlaneRot_apply]; simp only [h01, ↓reduceIte]
      by_cases hl0 : l = i0
      · subst hl0; simp only [↓reduceIte, h01.symm, planeCirclePt, i0, i1, Real.cos_add]; ring
      · by_cases hl1 : l = i1
        · subst hl1; simp only [hl0, ↓reduceIte, planeCirclePt, i0, i1, Real.sin_add]; ring
        · simp only [hl0, hl1, ↓reduceIte]
          have hpt (β : ℝ) : (planeCirclePt hm β).1 l = 0 := by
            dsimp only [planeCirclePt]; rw [ite_eq_right hl0, ite_eq_right hl1]
          rw [hpt, hpt]
    rw [ih α, hrot, ih (α + θ), ← Complex.sub_re]
    congr 1; rw [pow_succ', Complex.ofReal_add, mul_add, Complex.exp_add]; ring

/-- Positive witness: `firstCoordHarmonic` has strictly positive `r`-th angular modulus on
`𝕊 (m + 1)` for every `1 ≤ m` and `0 < t`. -/
theorem sphereAngularModulus_firstCoordHarmonic_pos {m : ℕ} (hm : 1 ≤ m) (r : ℕ)
    {t : ℝ} (ht : 0 < t) :
    0 < sphereAngularModulus m r (firstCoordHarmonic (m + 1) (by omega)) t := by
  let i0 : Fin (m + 1) := ⟨0, by omega⟩; let i1 : Fin (m + 1) := ⟨1, by omega⟩
  have hij : i0 < i1 := Fin.mk_lt_mk.mpr zero_lt_one
  set θ : ℝ := min t Real.pi
  have hθ_pos : 0 < θ := lt_min ht Real.pi_pos
  have hθ_pi : θ ≤ Real.pi := min_le_right t Real.pi
  set z : ℂ := (1 - Complex.exp (Complex.I * θ)) ^ r
  have hz_ne : z ≠ 0 := pow_ne_zero r <| sub_ne_zero.mpr fun heq ↦ by
    have hre := congrArg Complex.re heq.symm
    rw [Complex.one_re, mul_comm Complex.I, Complex.exp_mul_I] at hre
    simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
      Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_self,
      add_zero] at hre
    have hsin := Real.sin_pos_of_pos_of_lt_pi (half_pos hθ_pos) (by linarith)
    have h2 := Real.cos_two_mul' (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h2
    nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hpt (α : ℝ) : |(z * Complex.exp (Complex.I * α)).re| ≤
      sphereAngularModulus m r (firstCoordHarmonic (m + 1) (by omega)) t := by
    have hval := sphereAngularDiff_firstCoordHarmonic_eq hm r θ α
    have h1 : |(z * Complex.exp (Complex.I * α)).re| =
        ‖sphereAngularDiff m i0 i1 r θ (firstCoordHarmonic (m + 1) (by omega))
          (planeCirclePt hm α)‖ := by rw [Real.norm_eq_abs]; exact congrArg abs hval.symm
    rw [h1]
    exact (ContinuousMap.norm_coe_le_norm _ _).trans (le_sphereAngularModulus hm hij _
      ⟨by linarith [min_le_left t Real.pi], min_le_left _ _⟩)
  by_cases hre0 : z.re = 0
  · have him_ne : z.im ≠ 0 := fun him0 ↦ hz_ne (Complex.ext hre0 him0)
    have hval : (z * Complex.exp (Complex.I * (-(Real.pi / 2) : ℝ))).re = z.im := by
      rw [show Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ) = -(Real.pi / 2 * Complex.I) by
        push_cast; ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I]; simp
    exact (abs_pos.mpr him_ne).trans_le (hval ▸ hpt (-(Real.pi / 2)))
  · have hval : (z * Complex.exp (Complex.I * (0 : ℝ))).re = z.re := by simp
    exact (abs_pos.mpr hre0).trans_le (hval ▸ hpt 0)

end PlanarRotations

/-! ### Section 2: Periodic Orbits and Inverse Theorem via `PeriodicModulus` -/

section InverseAndCircle

private instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private lemma continuous_spherePlaneRot_orbit (m : ℕ) (i j : Fin (m + 1)) (u : 𝕊 (m + 1)) :
    Continuous fun θ : ℝ ↦ spherePlaneRot m i j θ u := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp <| continuous_pi fun k ↦ ?_) _
  change Continuous fun θ : ℝ ↦ (spherePlaneRot m i j θ u).1 k
  simp_rw [spherePlaneRot_apply]; split_ifs <;> fun_prop

private lemma periodic_orbit (m : ℕ) (i j : Fin (m + 1)) (G : C(𝕊 (m + 1), ℝ)) (u : 𝕊 (m + 1)) :
    Function.Periodic (fun θ : ℝ ↦ (G (spherePlaneRot m i j θ u) : ℂ)) (2 * Real.pi) :=
  fun θ ↦ by dsimp only; rw [spherePlaneRot_periodic]

/-- Complex-valued `2π`-periodic lift of a spherical function `G` along the `(i, j)` planar
rotation orbit through `u ∈ 𝕊 (m + 1)`. -/
def orbitLift (m : ℕ) (i j : Fin (m + 1)) (G : C(𝕊 (m + 1), ℝ)) (u : 𝕊 (m + 1)) :
    C(AddCircle (2 * Real.pi), ℂ) :=
  AddCircle.liftPeriodic (T := 2 * Real.pi) (fun θ : ℝ ↦ (G (spherePlaneRot m i j θ u) : ℂ))
    (periodic_orbit m i j G u)
    (Complex.continuous_ofReal.comp (G.continuous.comp (continuous_spherePlaneRot_orbit m i j u)))

/-- Evaluation of `MvPolynomial.orbitLift` on canonical circle cosets. -/
@[simp, grind =]
theorem orbitLift_coe (m : ℕ) (i j : Fin (m + 1)) (G : C(𝕊 (m + 1), ℝ)) (u : 𝕊 (m + 1))
    (θ : ℝ) :
    orbitLift m i j G u (θ : AddCircle (2 * Real.pi)) = (G (spherePlaneRot m i j θ u) : ℂ) :=
  AddCircle.liftPeriodic_coe _ _ _ θ

private lemma norm_orbitLift_le (m : ℕ) (i j : Fin (m + 1)) (G : C(𝕊 (m + 1), ℝ)) (u : 𝕊 (m + 1)) :
    ‖orbitLift m i j G u‖ ≤ ‖G‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg G)]; intro x
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  change ‖orbitLift m i j G u (θ : AddCircle (2 * Real.pi))‖ ≤ ‖G‖
  rw [orbitLift_coe, Complex.norm_real]; exact G.norm_coe_le_norm _

/-- Identification of the spherical `r`-th angular difference with the periodic `r`-th forward
difference along the lifted planar-rotation orbit. -/
theorem sphereAngularDiff_eq_iterDiff (m : ℕ) (i j : Fin (m + 1)) (r : ℕ) (θ : ℝ)
    (G : C(𝕊 (m + 1), ℝ)) (u : 𝕊 (m + 1)) (α : ℝ) :
    ((sphereAngularDiff m i j r θ G (spherePlaneRot m i j α u) : ℝ) : ℂ) =
      AddCircle.iterDiff r θ (orbitLift m i j G u) (α : AddCircle (2 * Real.pi)) := by
  induction r generalizing α with
  | zero => simp [orbitLift_coe]
  | succ _ ih =>
    rw [sphereAngularDiff_succ, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.id_apply, ContinuousMap.sub_apply, sphereRotOp_apply,
      Complex.ofReal_sub, AddCircle.iterDiff_succ, ih α,
      show spherePlaneRot m i j θ (spherePlaneRot m i j α u) = spherePlaneRot m i j (α + θ) u by
        rw [spherePlaneRot_add, Homeomorph.trans_apply],
      ih (α + θ), ← AddCircle.coe_add]

private lemma periodic_cos_complex :
    Function.Periodic (fun t : ℝ ↦ (Real.cos t : ℂ)) (2 * Real.pi) :=
  fun t ↦ by simp [Real.cos_add_two_pi]

private lemma periodic_sin_complex :
    Function.Periodic (fun t : ℝ ↦ (Real.sin t : ℂ)) (2 * Real.pi) :=
  fun t ↦ by simp [Real.sin_add_two_pi]

private lemma real_cos_mem_trigPolySubspace :
    AddCircle.liftPeriodic (T := 2 * Real.pi) (fun t : ℝ ↦ (Real.cos t : ℂ))
      periodic_cos_complex (by fun_prop) ∈ AddCircle.trigPolySubspace (2 * Real.pi) 1 := by
  rw [show AddCircle.liftPeriodic (T := 2 * Real.pi) (fun t : ℝ ↦ (Real.cos t : ℂ))
      periodic_cos_complex (by fun_prop) = AddCircle.trigCosine (2 * Real.pi) 1 by
    ext x; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    change AddCircle.liftPeriodic (T := 2 * Real.pi) _ _ _ (t : AddCircle (2 * Real.pi)) =
      AddCircle.trigCosine (2 * Real.pi) 1 (t : AddCircle (2 * Real.pi))
    rw [AddCircle.liftPeriodic_coe, AddCircle.trigCosine_coe]
    congr 1; push_cast; field_simp [(by positivity : 2 * Real.pi ≠ 0)]]
  exact AddCircle.trigCosine_mem_trigPolySubspace 1

private lemma real_sin_mem_trigPolySubspace :
    AddCircle.liftPeriodic (T := 2 * Real.pi) (fun t : ℝ ↦ (Real.sin t : ℂ))
      periodic_sin_complex (by fun_prop) ∈ AddCircle.trigPolySubspace (2 * Real.pi) 1 := by
  rw [show AddCircle.liftPeriodic (T := 2 * Real.pi) (fun t : ℝ ↦ (Real.sin t : ℂ))
      periodic_sin_complex (by fun_prop) =
      (1 / (2 * Complex.I)) • (fourier (T := 2 * Real.pi) 1 - fourier (T := 2 * Real.pi) (-1)) by
    ext x; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    change AddCircle.liftPeriodic (T := 2 * Real.pi) _ _ _ (t : AddCircle (2 * Real.pi)) =
      ((1 / (2 * Complex.I)) • (fourier (T := 2 * Real.pi) 1 - fourier (T := 2 * Real.pi) (-1)))
        (t : AddCircle (2 * Real.pi))
    rw [AddCircle.liftPeriodic_coe, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
      fourier_coe_apply, fourier_coe_apply, Complex.ofReal_sin, Complex.sin]
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (1 : ℤ) * (t : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
        (t : ℂ) * Complex.I by push_cast; field_simp [hpi],
      show 2 * (Real.pi : ℂ) * Complex.I * ((-1 : ℤ) : ℂ) * (t : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
        -(t : ℂ) * Complex.I by push_cast; field_simp [hpi], smul_eq_mul]
    field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _
    (AddCircle.fourier_mem_trigPolySubspace (by simp))
    (AddCircle.fourier_mem_trigPolySubspace (by simp)))

/-- Restricting a polynomial `P` of total degree `≤ d` along a planar-rotation orbit yields a
trigonometric polynomial of degree `≤ d` on `AddCircle (2 * Real.pi)`. -/
theorem orbitLift_evalOnSet_mem_trigPolySubspace {m d : ℕ} (i j : Fin (m + 1))
    {P : MvPolynomial (Fin (m + 1)) ℝ} (hP : P.totalDegree ≤ d) (u : 𝕊 (m + 1)) :
    orbitLift m i j (evalOnSet (𝕊 (m + 1)) P) u ∈ AddCircle.trigPolySubspace (2 * Real.pi) d := by
  let coordMap (k : Fin (m + 1)) := orbitLift m i j (evalOnSet (𝕊 (m + 1)) (X k)) u
  let cosC := AddCircle.liftPeriodic (T := 2 * Real.pi) (fun t : ℝ ↦ (Real.cos t : ℂ))
    periodic_cos_complex (by fun_prop)
  let sinC := AddCircle.liftPeriodic (T := 2 * Real.pi) (fun t : ℝ ↦ (Real.sin t : ℂ))
    periodic_sin_complex (by fun_prop)
  have hcoord (k : Fin (m + 1)) : coordMap k ∈ AddCircle.trigPolySubspace (2 * Real.pi) 1 := by
    by_cases hij : i = j
    · rw [show coordMap k = (u.1 k : ℂ) • (1 : C(AddCircle (2 * Real.pi), ℂ)) by
        ext x; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
        change coordMap k (t : AddCircle (2 * Real.pi)) = _
        simp [coordMap, orbitLift_coe, evalOnSet_apply, hij]]
      exact Submodule.smul_mem _ _ (AddCircle.one_mem_trigPolySubspace _ _)
    · by_cases hki : k = i
      · subst hki; rw [show coordMap k = (u.1 k : ℂ) • cosC - (u.1 j : ℂ) • sinC by
          ext x; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
          change coordMap k (t : AddCircle (2 * Real.pi)) =
            ((u.1 k : ℂ) • cosC - (u.1 j : ℂ) • sinC) (t : AddCircle (2 * Real.pi))
          dsimp only [coordMap, cosC, sinC]
          rw [orbitLift_coe, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
            ContinuousMap.smul_apply, AddCircle.liftPeriodic_coe, AddCircle.liftPeriodic_coe,
            evalOnSet_apply, eval_X, spherePlaneRot_apply]
          simp only [hij, ↓reduceIte, smul_eq_mul]; push_cast; ring]
        exact Submodule.sub_mem _ (Submodule.smul_mem _ _ real_cos_mem_trigPolySubspace)
          (Submodule.smul_mem _ _ real_sin_mem_trigPolySubspace)
      · by_cases hkj : k = j
        · subst hkj; rw [show coordMap k = (u.1 i : ℂ) • sinC + (u.1 k : ℂ) • cosC by
            ext x; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
            change coordMap k (t : AddCircle (2 * Real.pi)) =
              ((u.1 i : ℂ) • sinC + (u.1 k : ℂ) • cosC) (t : AddCircle (2 * Real.pi))
            dsimp only [coordMap, cosC, sinC]
            rw [orbitLift_coe, ContinuousMap.add_apply, ContinuousMap.smul_apply,
              ContinuousMap.smul_apply, AddCircle.liftPeriodic_coe, AddCircle.liftPeriodic_coe,
              evalOnSet_apply, eval_X, spherePlaneRot_apply]
            simp only [hij, hki, ↓reduceIte, smul_eq_mul]; push_cast; ring]
          exact Submodule.add_mem _ (Submodule.smul_mem _ _ real_sin_mem_trigPolySubspace)
            (Submodule.smul_mem _ _ real_cos_mem_trigPolySubspace)
        · rw [show coordMap k = (u.1 k : ℂ) • (1 : C(AddCircle (2 * Real.pi), ℂ)) by
            ext x; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
            change coordMap k (t : AddCircle (2 * Real.pi)) = _
            simp [coordMap, orbitLift_coe, evalOnSet_apply, hij, hki, hkj]]
          exact Submodule.smul_mem _ _ (AddCircle.one_mem_trigPolySubspace _ _)
  have hlift : orbitLift m i j (evalOnSet (𝕊 (m + 1)) P) u =
      ∑ s ∈ P.support, (P.coeff s : ℂ) • ∏ k ∈ s.support, (coordMap k) ^ (s k) := by
    ext x; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    change orbitLift m i j (evalOnSet (𝕊 (m + 1)) P) u (t : AddCircle (2 * Real.pi)) =
      (∑ s ∈ P.support, (P.coeff s : ℂ) • ∏ k ∈ s.support, (coordMap k) ^ (s k))
        (t : AddCircle (2 * Real.pi))
    rw [orbitLift_coe, evalOnSet_apply, eval_eq', Complex.ofReal_sum]
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply,
      smul_eq_mul, ContinuousMap.coe_prod, Finset.prod_apply, ContinuousMap.pow_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Complex.ofReal_mul, Complex.ofReal_prod]; congr 1
    rw [← Finset.prod_subset (Finset.subset_univ s.support) fun k _ hk ↦ by
      rw [Finsupp.notMem_support_iff.mp hk, pow_zero, Complex.ofReal_one]]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    dsimp only [coordMap]; rw [orbitLift_coe, evalOnSet_apply, eval_X, Complex.ofReal_pow]
  rw [hlift]; refine Submodule.sum_mem _ fun s hs ↦ Submodule.smul_mem _ _ ?_
  have hs_le : ∑ k ∈ s.support, s k ≤ d :=
    (Finset.le_sup (f := fun s : Fin (m + 1) →₀ ℕ ↦ s.sum fun _ e ↦ e) hs).trans hP
  have hprod : ∀ S : Finset (Fin (m + 1)),
      ∏ k ∈ S, (coordMap k) ^ (s k) ∈ AddCircle.trigPolySubspace (2 * Real.pi) (∑ k ∈ S, s k) := by
    intro S; induction S using Finset.cons_induction with
    | empty => simp [AddCircle.one_mem_trigPolySubspace]
    | cons a S _ ih =>
      rw [Finset.prod_cons, Finset.sum_cons]
      have hpow (k : ℕ) : (coordMap a) ^ k ∈ AddCircle.trigPolySubspace (2 * Real.pi) k := by
        induction k with
        | zero => simp [AddCircle.one_mem_trigPolySubspace]
        | succ k ihk => rw [pow_succ]; exact AddCircle.mul_mem_trigPolySubspace ihk (hcoord a)
      exact AddCircle.mul_mem_trigPolySubspace (hpow (s a)) ih
  exact AddCircle.trigPolySubspace_mono hs_le (hprod s.support)

private lemma sphereAngularModulus_le_of_mem_polyRestrictionSubmodule {m d r : ℕ}
    {Q : C(𝕊 (m + 1), ℝ)} (hQ : Q ∈ polyRestrictionSubmodule (𝕊 (m + 1)) d) {t : ℝ} (ht : 0 ≤ t) :
    sphereAngularModulus m r Q t ≤ ((d : ℝ) * t) ^ r * ‖Q‖ := by
  by_cases hm : 1 ≤ m
  · obtain ⟨P, hPdeg, rfl⟩ := mem_polyRestrictionSubmodule_iff.mp hQ
    rw [sphereAngularModulus_le_iff hm _ ht]; intro i j _ θ hθ
    rw [ContinuousMap.norm_le _ (by positivity)]; intro u
    have hdiff := sphereAngularDiff_eq_iterDiff m i j r θ (evalOnSet (𝕊 (m + 1)) P) u 0
    simp only [spherePlaneRot_zero, Homeomorph.refl_apply, id_eq, AddCircle.coe_zero] at hdiff
    rw [← Complex.norm_real, hdiff]
    have hb := AddCircle.norm_iterDiff_le_of_mem_trigPolySubspace
      (orbitLift_evalOnSet_mem_trigPolySubspace i j hPdeg u) r θ 0
    rw [mul_div_cancel_left₀ (d : ℝ) (by positivity)] at hb
    exact hb.trans (mul_le_mul
      (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (abs_le.mpr hθ) (Nat.cast_nonneg d)) r)
      (norm_orbitLift_le m i j _ u) (norm_nonneg _) (by positivity))
  · rw [sphereAngularModulus_def, dite_eq_right (fun h ↦ hm h.1)]; positivity

private lemma sphereAngularModulus_finsetSum_le {ι : Type*} (m r : ℕ) (S : Finset ι)
    (f : ι → C(𝕊 (m + 1), ℝ)) (t : ℝ) :
    sphereAngularModulus m r (∑ k ∈ S, f k) t ≤ ∑ k ∈ S, sphereAngularModulus m r (f k) t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (sphereAngularModulus_add_le m r (f a) _ t).trans (add_le_add_right ih _)

/-- Inverse Bernstein theorem on `𝕊 (m + 1)`: power-law decay `E_k(G) = O(k^{-s})` with `0 < s < r`
implies `sphereAngularModulus m r G t = O(t^s)` for all `t > 0`. -/
theorem sphereAngularModulus_rate_of_bestPolyError_rate {m r : ℕ} {s : ℝ}
    (hs0 : 0 < s) (hsr : s < (r : ℝ)) (G : C(𝕊 (m + 1), ℝ))
    (hbest : ∃ C > 0, ∀ k : ℕ, 1 ≤ k → bestPolyError (𝕊 (m + 1)) k G ≤ C * (k : ℝ) ^ (-s)) :
    ∃ C' > 0, ∀ t : ℝ, 0 < t → sphereAngularModulus m r G t ≤ C' * t ^ s := by
  obtain ⟨C, hC_pos, hC⟩ := hbest
  choose P hP_mem hP_err using fun k : ℕ ↦ exists_bestPolyApprox (𝕊 (m + 1)) k G
  let Q : ℕ → C(𝕊 (m + 1), ℝ) := fun j ↦ P (2 ^ j)
  have hQ_mem (j : ℕ) : Q j ∈ polyRestrictionSubmodule (𝕊 (m + 1)) (2 ^ j) := hP_mem (2 ^ j)
  have hQ_err (j : ℕ) : ‖G - Q j‖ ≤ C * ((2 : ℝ) ^ j) ^ (-s) := by
    rw [hP_err (2 ^ j)]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hC (2 ^ j) (Nat.one_le_pow j 2 two_pos)
  set a : ℝ := (2 : ℝ) ^ ((r : ℝ) - s)
  have ha_gt : 1 < a := Real.one_lt_rpow one_lt_two (sub_pos.mpr hsr)
  have ha_sub_pos : 0 < a - 1 := sub_pos.mpr ha_gt
  set C₁ : ℝ := (2 : ℝ) ^ r * ‖G‖; set C₂ : ℝ := (2 : ℝ) ^ r * C * (2 : ℝ) ^ s
  set C₃ : ℝ := ‖Q 0‖; set C₄ : ℝ := 2 * C * (2 : ℝ) ^ r * (2 : ℝ) ^ s / (a - 1)
  have hC1_nn : 0 ≤ C₁ := by positivity
  refine ⟨C₁ + C₂ + C₃ + C₄ + 1, by positivity, fun t ht ↦ ?_⟩
  rcases le_or_gt (1 : ℝ) t with h1t | ht1
  · calc sphereAngularModulus m r G t ≤ C₁ := sphereAngularModulus_le_two_pow_mul_norm m r G t
      _ ≤ C₁ * t ^ s := le_mul_of_one_le_right hC1_nn (Real.one_le_rpow h1t hs0.le)
      _ ≤ (C₁ + C₂ + C₃ + C₄ + 1) * t ^ s :=
          mul_le_mul_of_nonneg_right
            (by linarith [show 0 ≤ C₂ by positivity, norm_nonneg (Q 0), show 0 ≤ C₄ by positivity])
            (Real.rpow_nonneg ht.le _)
  · set q : ℕ := ⌊1 / t⌋₊
    have hq_ge : 1 ≤ q := (Nat.le_floor_iff (by positivity)).mpr
      (by exact_mod_cast (one_le_div ht).mpr ht1.le)
    set L : ℕ := Nat.log 2 q
    have h2L_t : (2 : ℝ) ^ L * t ≤ 1 := (le_div_iff₀ ht).mp <| by
      exact_mod_cast (Nat.cast_le (α := ℝ).mpr (Nat.pow_log_le_self 2 (Nat.ne_of_gt hq_ge))).trans
        (Nat.floor_le (by positivity))
    have hlt_2Ls : 1 / t < (2 : ℝ) ^ (L + 1) :=
      (Nat.lt_floor_add_one (1 / t)).trans_le
        (by exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two q)
    have h2L_inv : ((2 : ℝ) ^ L) ^ (-s) ≤ (2 : ℝ) ^ s * t ^ s := by
      rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity),
        ← Real.mul_rpow two_pos.le ht.le]
      refine Real.rpow_le_rpow (by positivity) ?_ hs0.le
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      rw [div_lt_iff₀ ht, pow_succ] at hlt_2Ls; linarith
    have hb1 : sphereAngularModulus m r (G - Q L) t ≤ C₂ * t ^ s :=
      (sphereAngularModulus_le_two_pow_mul_norm m r (G - Q L) t).trans <|
        (mul_le_mul_of_nonneg_left (hQ_err L) (by positivity)).trans <| by
          rw [← mul_assoc]
          exact (mul_le_mul_of_nonneg_left h2L_inv (by positivity)).trans_eq
            (by dsimp only [C₂]; ring)
    have hb2 : sphereAngularModulus m r (Q 0) t ≤ C₃ * t ^ s := by
      refine (sphereAngularModulus_le_of_mem_polyRestrictionSubmodule (hQ_mem 0) ht.le).trans ?_
      rw [pow_zero, Nat.cast_one, one_mul]
      have htr : t ^ r ≤ t ^ s := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge ht ht1.le hsr.le
      exact (mul_le_mul_of_nonneg_right htr (norm_nonneg _)).trans_eq (mul_comm _ _)
    have ha_pow (k : ℕ) : ((2 : ℝ) ^ k) ^ r * ((2 : ℝ) ^ k) ^ (-s) = a ^ k := by
      dsimp only [a]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ k) r, ← Real.rpow_add (by positivity),
        ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul two_pos.le,
        ← Real.rpow_natCast ((2 : ℝ) ^ ((r : ℝ) - s)) k, ← Real.rpow_mul two_pos.le]
      congr 1; ring
    let S_sum : C(𝕊 (m + 1), ℝ) := ∑ k ∈ Finset.range L, (Q (k + 1) - Q k)
    have hb3 : sphereAngularModulus m r S_sum t ≤ C₄ * t ^ s := by
      refine (sphereAngularModulus_finsetSum_le m r _ _ t).trans ?_
      have hterm (k : ℕ) : sphereAngularModulus m r (Q (k + 1) - Q k) t ≤
          2 * C * (2 : ℝ) ^ r * t ^ r * a ^ k := by
        have hmem_diff : Q (k + 1) - Q k ∈ polyRestrictionSubmodule (𝕊 (m + 1)) (2 ^ (k + 1)) :=
          Submodule.sub_mem _ (hQ_mem (k + 1))
            (polyRestrictionSubmodule_mono _ (Nat.pow_le_pow_right two_pos (Nat.le_succ k))
              (hQ_mem k))
        have hnorm_diff : ‖Q (k + 1) - Q k‖ ≤ 2 * C * ((2 : ℝ) ^ k) ^ (-s) := by
          rw [show Q (k + 1) - Q k = (G - Q k) - (G - Q (k + 1)) by abel]
          have h1 := norm_sub_le (G - Q k) (G - Q (k + 1))
          have h2 : ‖G - Q (k + 1)‖ ≤ ‖G - Q k‖ := by
            rw [hP_err (2 ^ (k + 1)), hP_err (2 ^ k)]
            exact bestPolyError_antitone (𝕊 (m + 1)) G
              (Nat.pow_le_pow_right two_pos (Nat.le_succ k))
          linarith [hQ_err k]
        refine (sphereAngularModulus_le_of_mem_polyRestrictionSubmodule hmem_diff ht.le).trans
          ((mul_le_mul_of_nonneg_left hnorm_diff (by positivity)).trans_eq ?_)
        rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ', mul_assoc (2 : ℝ), mul_pow, mul_pow,
          ← ha_pow k]; ring
      refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans ?_
      rw [← Finset.mul_sum, geom_sum_eq ha_gt.ne']
      refine (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) ha_sub_pos.le)
        (by positivity)).trans ?_
      have haL : t ^ r * a ^ L ≤ (2 : ℝ) ^ s * t ^ s := by
        rw [← ha_pow L, ← mul_assoc, ← mul_pow, mul_comm t]
        exact (mul_le_mul (pow_le_pow_left₀ (by positivity) h2L_t r) h2L_inv
          (by positivity) (by positivity)).trans_eq (by simp)
      calc 2 * C * (2 : ℝ) ^ r * t ^ r * (a ^ L / (a - 1))
          = (2 * C * (2 : ℝ) ^ r / (a - 1)) * (t ^ r * a ^ L) := by ring
        _ ≤ (2 * C * (2 : ℝ) ^ r / (a - 1)) * ((2 : ℝ) ^ s * t ^ s) :=
            mul_le_mul_of_nonneg_left haL (by positivity)
        _ = C₄ * t ^ s := by dsimp only [C₄]; ring
    have hG_eq : G = (G - Q L) + Q 0 + S_sum := by
      dsimp only [S_sum]; rw [Finset.sum_range_sub Q L]; abel
    have htri : sphereAngularModulus m r G t ≤
        (sphereAngularModulus m r (G - Q L) t + sphereAngularModulus m r (Q 0) t) +
          sphereAngularModulus m r S_sum t := by
      conv_lhs => rw [hG_eq]
      exact (sphereAngularModulus_add_le m r _ S_sum t).trans
        (add_le_add_left (sphereAngularModulus_add_le m r _ _ t) _)
    exact htri.trans <| (add_le_add (add_le_add hb1 hb2) hb3).trans <|
      (by ring : (C₂ * t ^ s + C₃ * t ^ s) + C₄ * t ^ s = (C₂ + C₃ + C₄) * t ^ s).le.trans
        (mul_le_mul_of_nonneg_right (by linarith [hC1_nn]) (Real.rpow_nonneg ht.le _))

/-! ### Direct Theorem on $\mathbb{S}^1$ (`m = 1`) via `bestTrigError_le_smoothModulus` -/

private lemma circleToSphere_mem (x : AddCircle (2 * Real.pi)) :
    (WithLp.toLp 2 ![((fourier (T := 2 * Real.pi) 1 x : ℂ)).re,
      ((fourier (T := 2 * Real.pi) 1 x : ℂ)).im] : 𝔼 2) ∈ 𝕊 2 := by
  rw [mem_sphere_zero_iff_norm]
  let w : 𝔼 2 := WithLp.toLp 2
    ![((fourier (T := 2 * Real.pi) 1 x : ℂ)).re, ((fourier (T := 2 * Real.pi) 1 x : ℂ)).im]
  have hnorm : ‖(fourier (T := 2 * Real.pi) 1 x : ℂ)‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
  have hsq : ‖w‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change ((fourier (T := 2 * Real.pi) 1 x : ℂ)).re ^ 2 +
      ((fourier (T := 2 * Real.pi) 1 x : ℂ)).im ^ 2 = 1
    have h2 := Complex.normSq_eq_norm_sq (fourier (T := 2 * Real.pi) 1 x : ℂ)
    rw [hnorm, one_pow, Complex.normSq_apply] at h2
    linarith [sq (((fourier (T := 2 * Real.pi) 1 x : ℂ)).re),
      sq (((fourier (T := 2 * Real.pi) 1 x : ℂ)).im)]
  nlinarith [norm_nonneg w]

private def circleToSphere : C(AddCircle (2 * Real.pi), 𝕊 2) :=
  ⟨fun x ↦ ⟨WithLp.toLp 2
      ![((fourier (T := 2 * Real.pi) 1 x : ℂ)).re, ((fourier (T := 2 * Real.pi) 1 x : ℂ)).im],
      circleToSphere_mem x⟩,
    Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦ by
      fin_cases i
      · exact Complex.continuous_re.comp (fourier (T := 2 * Real.pi) 1).continuous
      · exact Complex.continuous_im.comp (fourier (T := 2 * Real.pi) 1).continuous)
      circleToSphere_mem⟩

private lemma circleToSphere_coe (t : ℝ) :
    (circleToSphere (t : AddCircle (2 * Real.pi))).1 =
      WithLp.toLp 2 ![Real.cos t, Real.sin t] := by
  have hf1 : (fourier (T := 2 * Real.pi) 1 (t : AddCircle (2 * Real.pi)) : ℂ) =
      Complex.cos t + Complex.sin t * Complex.I := by
    rw [fourier_coe_apply, show 2 * (Real.pi : ℂ) * Complex.I * (1 : ℤ) * (t : ℂ) /
        ((2 * Real.pi : ℝ) : ℂ) = (t : ℂ) * Complex.I by
      have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      push_cast; field_simp [hpi], Complex.exp_mul_I]
  refine PiLp.ext fun i ↦ ?_
  change ![((fourier (T := 2 * Real.pi) 1 (t : AddCircle (2 * Real.pi)) : ℂ)).re,
    ((fourier (T := 2 * Real.pi) 1 (t : AddCircle (2 * Real.pi)) : ℂ)).im] i = _
  rw [hf1]; fin_cases i <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re,
    Complex.cos_ofReal_im, Complex.sin_ofReal_im]

private lemma circleToSphere_surjective : Function.Surjective circleToSphere := fun u ↦ by
  have hsq : (u.1 0) ^ 2 + (u.1 1) ^ 2 = 1 := by
    have h2 := EuclideanSpace.real_norm_sq_eq u.1
    rw [mem_sphere_zero_iff_norm.mp u.2, one_pow, Fin.sum_univ_two] at h2; exact h2.symm
  have hu0 : u.1 0 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  set α : ℝ := if 0 ≤ u.1 1 then Real.arccos (u.1 0) else -Real.arccos (u.1 0)
  have hsin_arccos : Real.sin (Real.arccos (u.1 0)) = |u.1 1| := by
    rw [Real.sin_arccos, show 1 - (u.1 0) ^ 2 = (u.1 1) ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  refine ⟨(α : AddCircle (2 * Real.pi)), Subtype.ext <| PiLp.ext fun i ↦ ?_⟩
  rw [circleToSphere_coe]
  by_cases h1 : 0 ≤ u.1 1
  · simp only [α, ite_eq_left h1]
    fin_cases i <;> simp [Real.cos_arccos hu0.1 hu0.2, hsin_arccos, abs_of_nonneg h1]
  · simp only [α, ite_eq_right h1, Real.cos_neg, Real.sin_neg]
    fin_cases i <;>
      simp [Real.cos_arccos hu0.1 hu0.2, hsin_arccos, abs_of_neg (lt_of_not_ge h1)]

private lemma spherePlaneRot_circleToSphere (θ t : ℝ) :
    spherePlaneRot 1 0 1 θ (circleToSphere (t : AddCircle (2 * Real.pi))) =
      circleToSphere ((t + θ : ℝ) : AddCircle (2 * Real.pi)) := by
  refine Subtype.ext <| PiLp.ext fun i ↦ ?_
  rw [spherePlaneRot_apply, circleToSphere_coe, circleToSphere_coe]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  fin_cases i
  · change (if (0 : Fin 2) = 1 then _ else if (0 : Fin 2) = 0 then _ else _) = Real.cos (t + θ)
    simp only [h01, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_add]; ring
  · change (if (0 : Fin 2) = 1 then _ else if (1 : Fin 2) = 0 then _
      else if (1 : Fin 2) = 1 then _ else _) = Real.sin (t + θ)
    simp only [h01, h01.symm, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.sin_add]; ring

private lemma exists_poly_cos_sin_nat (n : ℕ) :
    ∃ Pc Ps : MvPolynomial (Fin 2) ℝ, Pc.totalDegree ≤ n ∧ Ps.totalDegree ≤ n ∧
      ∀ t : ℝ, eval ![Real.cos t, Real.sin t] Pc = Real.cos ((n : ℝ) * t) ∧
        eval ![Real.cos t, Real.sin t] Ps = Real.sin ((n : ℝ) * t) := by
  induction n with
  | zero => exact ⟨1, 0, by simp, by simp, fun t ↦ by simp⟩
  | succ k ih =>
    obtain ⟨Pc, Ps, hdegc, hdegs, hev⟩ := ih
    refine ⟨Pc * X 0 - Ps * X 1, Ps * X 0 + Pc * X 1, ?_, ?_, fun t ↦ ?_⟩
    · exact (totalDegree_sub _ _).trans (max_le
        ((totalDegree_mul _ _).trans (by rw [totalDegree_X]; omega))
        ((totalDegree_mul _ _).trans (by rw [totalDegree_X]; omega)))
    · exact (totalDegree_add _ _).trans (max_le
        ((totalDegree_mul _ _).trans (by rw [totalDegree_X]; omega))
        ((totalDegree_mul _ _).trans (by rw [totalDegree_X]; omega)))
    · obtain ⟨hc, hs⟩ := hev t
      rw [map_sub, map_add, map_mul, map_mul, map_mul, map_mul, hc, hs,
        show eval ![Real.cos t, Real.sin t] (X (0 : Fin 2)) = Real.cos t by simp,
        show eval ![Real.cos t, Real.sin t] (X (1 : Fin 2)) = Real.sin t by simp,
        Nat.cast_succ, add_mul, one_mul, Real.cos_add, Real.sin_add]
      exact ⟨by ring, by ring⟩

private lemma exists_poly_re_trigPoly {k : ℕ} {Q : C(AddCircle (2 * Real.pi), ℂ)}
    (hQ : Q ∈ AddCircle.trigPolySubspace (2 * Real.pi) k) :
    ∃ P : MvPolynomial (Fin 2) ℝ, P.totalDegree ≤ k ∧
      ∀ x : AddCircle (2 * Real.pi), evalOnSet (𝕊 2) P (circleToSphere x) = (Q x).re := by
  choose Pc Ps hdegc hdegs hev using exists_poly_cos_sin_nat
  let b := AddCircle.trigPolyBasis (T := 2 * Real.pi) k; let c := b.repr ⟨Q, hQ⟩
  let P_mode (j : Finset.Icc (-(k : ℤ)) k) : MvPolynomial (Fin 2) ℝ :=
    C (c j).re * Pc j.1.natAbs - C ((if 0 ≤ j.1 then (1 : ℝ) else -1) * (c j).im) * Ps j.1.natAbs
  let P : MvPolynomial (Fin 2) ℝ := ∑ j : Finset.Icc (-(k : ℤ)) k, P_mode j
  have hP_deg : P.totalDegree ≤ k := totalDegree_finsetSum_le fun j _ ↦ by
    have hj_abs : j.1.natAbs ≤ k := by have := Finset.mem_Icc.mp j.2; omega
    exact (totalDegree_sub _ _).trans (max_le
      ((totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact (hdegc _).trans hj_abs))
      ((totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact (hdegs _).trans hj_abs)))
  refine ⟨P, hP_deg, fun x ↦ ?_⟩
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  change evalOnSet (𝕊 2) P (circleToSphere (t : AddCircle (2 * Real.pi))) =
    (Q (t : AddCircle (2 * Real.pi))).re
  have hQ_eq : Q = ∑ j : Finset.Icc (-(k : ℤ)) k, c j • fourier (T := 2 * Real.pi) j.1 := by
    simpa [c, b] using (congrArg Subtype.val (b.sum_repr ⟨Q, hQ⟩)).symm
  conv_rhs => rw [hQ_eq]
  rw [evalOnSet_apply, show (fun i ↦ (circleToSphere (t : AddCircle (2 * Real.pi))).1 i) =
      ![Real.cos t, Real.sin t] from _root_.funext fun i ↦ by rw [circleToSphere_coe]]
  simp only [P, P_mode, map_sum, map_sub, map_mul, eval_C, ContinuousMap.coe_sum,
    Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  obtain ⟨hc, hs⟩ := hev j.1.natAbs t
  rw [hc, hs, fourier_coe_apply,
    show 2 * (Real.pi : ℂ) * Complex.I * (j.1 : ℂ) * (t : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
      (((j.1 : ℝ) * t : ℝ) : ℂ) * Complex.I by
      have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      push_cast; field_simp [hpi], Complex.exp_mul_I]
  simp only [Complex.mul_re, Complex.add_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
    Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
    Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im, zero_add]
  rcases le_or_gt 0 j.1 with hj0 | hj0
  · have hnat : ((j.1.natAbs : ℕ) : ℝ) = (j.1 : ℝ) := by
      simpa only [Int.cast_natCast] using congrArg (Int.cast (R := ℝ)) (Int.natAbs_of_nonneg hj0)
    simp only [hj0, ↓reduceIte, hnat, one_mul]
  · have hnat : ((j.1.natAbs : ℕ) : ℝ) = -(j.1 : ℝ) := by
      simpa only [Int.cast_natCast, Int.cast_neg] using
        congrArg (Int.cast (R := ℝ)) (Int.ofNat_natAbs_of_nonpos hj0.le)
    simp only [not_le.mpr hj0, ↓reduceIte, hnat, neg_mul, Real.cos_neg, Real.sin_neg]; ring

/-- Direct Jackson theorem on the unit circle `𝕊 2`: power-law decay
`sphereAngularModulus 1 r G t = O(t^s)` for `1 ≤ r` implies `E_n(G) = O(n^{-s})`. -/
theorem bestPolyError_rate_of_sphereAngularModulus_rate_one {r : ℕ} (hr : 1 ≤ r) {s : ℝ}
    (G : C(𝕊 2, ℝ))
    (hmod : ∃ C > 0, ∀ t : ℝ, 0 < t → sphereAngularModulus 1 r G t ≤ C * t ^ s) :
    ∃ C' > 0, ∀ n : ℕ, 1 ≤ n → bestPolyError (𝕊 2) n G ≤ C' * (n : ℝ) ^ (-s) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := hmod
  obtain ⟨C_J, hCJ_pos, hJ⟩ := AddCircle.bestTrigError_le_smoothModulus (T := 2 * Real.pi) hr
  let f : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨fun x ↦ (G (circleToSphere x) : ℂ),
      Complex.continuous_ofReal.comp (G.continuous.comp circleToSphere.continuous)⟩
  have hsmooth_le (t : ℝ) (ht : 0 < t) :
      AddCircle.smoothModulus r f t ≤ sphereAngularModulus 1 r G t := by
    refine AddCircle.smoothModulus_le r f t fun h x hh ↦ ?_
    rw [max_eq_right ht.le] at hh
    obtain ⟨α, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    have hf_eq : (⇑f : AddCircle (2 * Real.pi) → ℂ) =
        orbitLift 1 0 1 G (circleToSphere (α : AddCircle (2 * Real.pi))) ∘
          (fun y ↦ y - (α : AddCircle (2 * Real.pi))) := by
      ext y; obtain ⟨β, rfl⟩ := QuotientAddGroup.mk'_surjective _ y
      change (G (circleToSphere (β : AddCircle (2 * Real.pi))) : ℂ) =
        orbitLift 1 0 1 G (circleToSphere (α : AddCircle (2 * Real.pi)))
          ((β : AddCircle (2 * Real.pi)) - (α : AddCircle (2 * Real.pi)))
      rw [← AddCircle.coe_sub, orbitLift_coe, spherePlaneRot_circleToSphere, add_sub_cancel]
    have hiter : AddCircle.iterDiff r h f (α : AddCircle (2 * Real.pi)) =
        AddCircle.iterDiff r h (orbitLift 1 0 1 G (circleToSphere (α : AddCircle (2 * Real.pi))))
          0 := by
      rw [hf_eq, show (orbitLift 1 0 1 G (circleToSphere (α : AddCircle (2 * Real.pi))) ∘
          fun y ↦ y - (α : AddCircle (2 * Real.pi))) =
        fun y ↦ orbitLift 1 0 1 G (circleToSphere (α : AddCircle (2 * Real.pi)))
          (y + (-(α : AddCircle (2 * Real.pi)))) by ext; simp [sub_eq_add_neg],
        AddCircle.iterDiff_translate, add_neg_cancel]
    change ‖AddCircle.iterDiff r h f (α : AddCircle (2 * Real.pi))‖ ≤ _
    rw [hiter]
    have hdiff := sphereAngularDiff_eq_iterDiff 1 0 1 r h G
      (circleToSphere (α : AddCircle (2 * Real.pi))) 0
    simp only [spherePlaneRot_zero, Homeomorph.refl_apply, id_eq, AddCircle.coe_zero] at hdiff
    rw [← hdiff, Complex.norm_real]
    exact (ContinuousMap.norm_coe_le_norm _ _).trans
      (le_sphereAngularModulus le_rfl (by decide : (0 : Fin 2) < 1) G (abs_le.mp hh))
  refine ⟨C_J * C₀ * (2 * Real.pi) ^ s, by positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨Q, hQ_mem, hQ_err⟩ :=
    AddCircle.exists_mem_trigPolySubspace_norm_sub_eq (T := 2 * Real.pi) n f
  obtain ⟨P, hP_deg, hP_eval⟩ := exists_poly_re_trigPoly hQ_mem
  have hbest_le : bestPolyError (𝕊 2) n G ≤ AddCircle.bestTrigError n f := by
    refine (bestPolyError_le_of_mem G (mem_polyRestrictionSubmodule_iff.mpr ⟨P, hP_deg, rfl⟩)).trans
      ?_
    rw [← hQ_err, ContinuousMap.norm_le _ (norm_nonneg _)]; intro u
    obtain ⟨x, rfl⟩ := circleToSphere_surjective u
    rw [ContinuousMap.sub_apply, hP_eval x, Real.norm_eq_abs,
      show G (circleToSphere x) - (Q x).re = ((f - Q) x).re by simp [f]]
    exact (Complex.abs_re_le_norm _).trans ((f - Q).norm_coe_le_norm x)
  calc bestPolyError (𝕊 2) n G
      ≤ C_J * AddCircle.smoothModulus r f (2 * Real.pi / (n : ℝ)) := hbest_le.trans (hJ n hn f)
    _ ≤ C_J * (C₀ * (2 * Real.pi / (n : ℝ)) ^ s) :=
        mul_le_mul_of_nonneg_left
          ((hsmooth_le _ (by positivity)).trans (hC₀ _ (by positivity))) hCJ_pos.le
    _ = (C_J * C₀ * (2 * Real.pi) ^ s) * (n : ℝ) ^ (-s) := by
        rw [Real.div_rpow (by positivity) hn_pos.le, Real.rpow_neg hn_pos.le, div_eq_mul_inv]; ring

end InverseAndCircle

end MvPolynomial
