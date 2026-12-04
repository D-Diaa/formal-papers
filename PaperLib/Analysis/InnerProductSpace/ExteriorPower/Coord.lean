module

public import PaperLib.Geometry.Sphere.Triangle
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.Coordinates

import TauCeti.Analysis.InnerProductSpace.Orthonormal.Sum
import TauCeti.LinearAlgebra.ExteriorPower.Plucker

/-!
# Coordinate Isometries, Cross-Product Duality, and Product Splittings for Real Exterior Powers

Canonical coordinate orthonormal bases and isometric equivalences for `⋀[ℝ]^k ℝ^d`, `k = 2`
minor identities and Plücker relations, `d = 3, k = 2` cross-product duality, `d = 6`
product-space orthogonal block splittings, orthogonal invariance, and concrete witnesses.

## Main declarations

* `OrthonormalBasis.exteriorPower_apply`, `exteriorPower.euclideanBasisFin`,
  `exteriorPower.euclideanEquivFin`: ordered basis evaluation, `Fin (d.choose k)` basis, and
  coordinate isometric equivalence `⋀[ℝ]^k ℝ^d ≃ₗᵢ[ℝ] ℝ^(d.choose k)` with minor & Parseval API.
* `exteriorPower.inner_ιMulti_two_orthonormalBasis`,
  `exteriorPower.inner_ιMulti_two_euclideanSingle`, `exteriorPower.euclideanEquivFin_two_ιMulti`,
  `exteriorPower.inner_ιMulti_two_eq_sum_minor_orthonormalBasis`,
  `exteriorPower.inner_ιMulti_two_eq_sum_minor`, `exteriorPower.plucker_two_rel`: `k = 2` minor
  evaluations, upper-triangular minor sum identities, and the 4-index Plücker relation.
* `exteriorPower.euclideanTwoFinThreeEquivCross`,
  `exteriorPower.ιMulti_two_finThree_eq_cross_coords`,
  `exteriorPower.cross_eq_of_orthonormal_tripleProd_pos`,
  `exteriorPower.ιMulti_two_finThree_eq_of_oriented_orthonormal`: `d = 3` cross-product isometry.
* `exteriorPower.euclideanTwoFinSixEquivFinFifteen`, `exteriorPower.euclideanAddEquivProd`,
  `exteriorPower.euclideanSixEquivProd`, `exteriorPower.euclideanInLeft`,
  `exteriorPower.euclideanInRight`, `exteriorPower.planarSubmodule`,
  `exteriorPower.cylindricalSubmodule`, `exteriorPower.sphericalSubmodule`: `⋀[ℝ]^2 ℝ⁶ ≃ₗᵢ ℝ¹⁵`,
  `ℝ^(m+n) ≃ₗᵢ ℝᵐ ×₂ ℝⁿ`, block orthogonality, and mixed cylindrical pairing.
* `LinearIsometry.exteriorPower`, `LinearIsometryEquiv.exteriorPower`,
  `exteriorPower.norm_map_linearIsometry`, `exteriorPower.euclideanCoordsIsometry`,
  `exteriorPower.euclideanCoordsIsometryEquiv`: functorial orthogonal invariance.
* `exteriorPower.euclideanTwoFinThreeEquivCross_sign_witness`,
  `exteriorPower.euclideanTwoFinSix_orthogonality_witness`,
  `exteriorPower.not_isSimple_two_finSix_witness`: non-vacuity and negative witnesses.
-/

public noncomputable section

open Module
open scoped InnerProductSpace Matrix

namespace OrthonormalBasis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {I : Type*} [Fintype I] [LinearOrder I]

/-- Each element of `b.exteriorPower k` is the ordered exterior product of `b` along `s`. -/
theorem exteriorPower_apply (b : OrthonormalBasis I ℝ E) (k : ℕ) (s : Set.powersetCard I k) :
    b.exteriorPower k s = exteriorPower.ιMulti_family ℝ k b s := by
  rw [← OrthonormalBasis.coe_toBasis, b.toBasis_exteriorPower k, exteriorPower.coe_basis,
    OrthonormalBasis.coe_toBasis]

end OrthonormalBasis

namespace exteriorPower

/-! ### 1. Core coordinate basis and isometric equivalence -/

section CoordinateEquiv

/-- Canonical `Fin (d.choose k)`-indexed orthonormal basis of `⋀[ℝ]^k ℝ^d`. -/
@[expose] def euclideanBasisFin (d k : ℕ) :
    OrthonormalBasis (Fin (d.choose k)) ℝ (⋀[ℝ]^k (EuclideanSpace ℝ (Fin d))) :=
  ((EuclideanSpace.basisFun (Fin d) ℝ).exteriorPower k).reindex
    (Set.powersetCard.finChooseEquiv d k)

theorem euclideanBasisFin_def (d k : ℕ) :
    euclideanBasisFin d k = ((EuclideanSpace.basisFun (Fin d) ℝ).exteriorPower k).reindex
      (Set.powersetCard.finChooseEquiv d k) := rfl

theorem euclideanBasisFin_apply (d k : ℕ) (s : Fin (d.choose k)) :
    euclideanBasisFin d k s = ιMulti_family ℝ k (EuclideanSpace.basisFun (Fin d) ℝ)
      ((Set.powersetCard.finChooseEquiv d k).symm s) := by
  rw [euclideanBasisFin_def, OrthonormalBasis.reindex_apply, OrthonormalBasis.exteriorPower_apply]

theorem euclideanBasisFin_apply_ιMulti (d k : ℕ) (s : Fin (d.choose k)) :
    euclideanBasisFin d k s = ιMulti ℝ k (fun i ↦ EuclideanSpace.single
      (Set.powersetCard.ofFinEmbEquiv.symm
        ((Set.powersetCard.finChooseEquiv d k).symm s) i) (1 : ℝ)) := by
  rw [euclideanBasisFin_apply, ιMulti_family]
  exact congrArg (ιMulti ℝ k) (funext fun i ↦ by simp [EuclideanSpace.basisFun_apply])

/-- Canonical linear isometric equivalence `⋀[ℝ]^k ℝ^d ≃ₗᵢ[ℝ] ℝ^(d.choose k)`. -/
@[expose] def euclideanEquivFin (d k : ℕ) :
    ⋀[ℝ]^k (EuclideanSpace ℝ (Fin d)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d.choose k)) :=
  (euclideanBasisFin d k).repr

theorem euclideanEquivFin_def (d k : ℕ) :
    euclideanEquivFin d k = (euclideanBasisFin d k).repr := rfl

@[simp, grind =] theorem euclideanEquivFin_apply (d k : ℕ)
    (x : ⋀[ℝ]^k (EuclideanSpace ℝ (Fin d))) (s : Fin (d.choose k)) :
    euclideanEquivFin d k x s = ⟪euclideanBasisFin d k s, x⟫_ℝ := by
  rw [euclideanEquivFin_def, OrthonormalBasis.repr_apply_apply]

@[simp] theorem euclideanEquivFin_symm_single (d k : ℕ) (s : Fin (d.choose k)) :
    (euclideanEquivFin d k).symm (EuclideanSpace.single s (1 : ℝ)) = euclideanBasisFin d k s := by
  rw [euclideanEquivFin_def, OrthonormalBasis.repr_symm_single]

theorem sum_repr_euclideanBasisFin (d k : ℕ) (x : ⋀[ℝ]^k (EuclideanSpace ℝ (Fin d))) :
    ∑ s : Fin (d.choose k), ⟪euclideanBasisFin d k s, x⟫_ℝ • euclideanBasisFin d k s = x := by
  simpa only [OrthonormalBasis.repr_apply_apply] using (euclideanBasisFin d k).sum_repr x

theorem euclideanEquivFin_inner (d k : ℕ) (x y : ⋀[ℝ]^k (EuclideanSpace ℝ (Fin d))) :
    ⟪euclideanEquivFin d k x, euclideanEquivFin d k y⟫_ℝ = ⟪x, y⟫_ℝ :=
  (euclideanEquivFin d k).inner_map_map x y

theorem euclideanEquivFin_norm (d k : ℕ) (x : ⋀[ℝ]^k (EuclideanSpace ℝ (Fin d))) :
    ‖euclideanEquivFin d k x‖ = ‖x‖ := (euclideanEquivFin d k).norm_map x

/-- Parseval identity for `⋀[ℝ]^k (EuclideanSpace ℝ (Fin d))`. -/
theorem sum_inner_euclideanBasisFin_sq (d k : ℕ) (x : ⋀[ℝ]^k (EuclideanSpace ℝ (Fin d))) :
    ∑ s : Fin (d.choose k), ⟪euclideanBasisFin d k s, x⟫_ℝ ^ 2 = ‖x‖ ^ 2 :=
  (euclideanBasisFin d k).sum_sq_inner_right x

/-- Determinant-minor formula for `euclideanEquivFin d k (ιMulti ℝ k u) s`. -/
theorem euclideanEquivFin_ιMulti (d k : ℕ) (u : Fin k → EuclideanSpace ℝ (Fin d))
    (s : Fin (d.choose k)) :
    euclideanEquivFin d k (ιMulti ℝ k u) s =
      (Matrix.of fun i j : Fin k ↦ u i (Set.powersetCard.ofFinEmbEquiv.symm
        ((Set.powersetCard.finChooseEquiv d k).symm s) j)).det := by
  rw [euclideanEquivFin_apply, euclideanBasisFin_apply_ιMulti, inner_ιMulti_ιMulti]
  exact congrArg Matrix.det (Matrix.ext fun i j ↦ by
    simp [Matrix.of_apply, EuclideanSpace.inner_single_left])

end CoordinateEquiv

/-! ### 2. General `k = 2` minor formulas, inner products, and Plücker relation -/

section TwoVectorMinors

/-- Pairing `ιMulti ℝ 2 ![u, v]` against `b i ∧ b j` gives the `2 × 2` coordinate minor. -/
theorem inner_ιMulti_two_orthonormalBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ E) (i j : Fin d) (u v : E) :
    ⟪ιMulti ℝ 2 ![b i, b j], ιMulti ℝ 2 ![u, v]⟫_ℝ =
      b.repr u i * b.repr v j - b.repr u j * b.repr v i := by
  rw [inner_ιMulti_two, ← b.repr_apply_apply u i, ← b.repr_apply_apply v j,
    ← b.repr_apply_apply v i, ← b.repr_apply_apply u j]; ring

theorem inner_ιMulti_two_euclideanSingle {d : ℕ} (i j : Fin d)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪ιMulti ℝ 2 ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)],
        ιMulti ℝ 2 ![u, v]⟫_ℝ = u i * v j - u j * v i := by
  simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
    inner_ιMulti_two_orthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ) i j u v

/-- Minor evaluation of `euclideanEquivFin d 2 (ιMulti ℝ 2 ![u, v]) s`. -/
theorem euclideanEquivFin_two_ιMulti (d : ℕ) (u v : EuclideanSpace ℝ (Fin d))
    (s : Fin (d.choose 2)) :
    let e := Set.powersetCard.ofFinEmbEquiv.symm
      ((Set.powersetCard.finChooseEquiv d 2).symm s)
    euclideanEquivFin d 2 (ιMulti ℝ 2 ![u, v]) s = u (e 0) * v (e 1) - u (e 1) * v (e 0) := by
  dsimp only; rw [euclideanEquivFin_ιMulti, Matrix.det_fin_two]; simp

theorem euclideanEquivFin_two_ιMulti_of_val_eq_pair {d : ℕ}
    (u v : EuclideanSpace ℝ (Fin d)) {s : Fin (d.choose 2)} {i j : Fin d} (hij : i < j)
    (hs : ((Set.powersetCard.finChooseEquiv d 2).symm s : Finset (Fin d)) = {i, j}) :
    euclideanEquivFin d 2 (ιMulti ℝ 2 ![u, v]) s = u i * v j - u j * v i := by
  set t := (Set.powersetCard.finChooseEquiv d 2).symm s
  set e := Set.powersetCard.ofFinEmbEquiv.symm t
  have he_lt : e 0 < e 1 := e.strictMono (by decide : (0 : Fin 2) < 1)
  have hm0 : e 0 ∈ ({i, j} : Finset (Fin d)) :=
    hs ▸ (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t (e 0)).mp ⟨0, rfl⟩
  have hm1 : e 1 ∈ ({i, j} : Finset (Fin d)) :=
    hs ▸ (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t (e 1)).mp ⟨1, rfl⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
  have he0 : e 0 = i := by
    rcases hm0 with h0 | h0 <;> rcases hm1 with h1 | h1
    · exact h0
    · exact h0
    · exact absurd (h0.symm ▸ h1.symm ▸ he_lt) (lt_asymm hij)
    · exact absurd (h0.trans h1.symm) he_lt.ne
  have he1 : e 1 = j := by
    rcases hm1 with h1 | h1; · exact absurd (he0.trans h1.symm) he_lt.ne
    · exact h1
  rw [euclideanEquivFin_two_ιMulti, he0, he1]

private lemma sum_minor_two_aux {d : ℕ} (a b c e : Fin d → ℝ) :
    (∑ i : Fin d, a i * c i) * (∑ j : Fin d, b j * e j) -
        (∑ i : Fin d, a i * e i) * (∑ j : Fin d, b j * c j) =
      ∑ i : Fin d, ∑ j : Fin d,
        if i < j then (a i * b j - a j * b i) * (c i * e j - c j * e i) else 0 := by
  set f : Fin d → Fin d → ℝ := fun i j ↦ (a i * b j - a j * b i) * (c i * e j - c j * e i)
  have hswap : (∑ i, ∑ j, if j < i then f i j else 0) =
      ∑ i, ∑ j, if i < j then f i j else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      split_ifs <;> [ (dsimp [f]; ring); rfl ]
  have hsplit : ∑ i, ∑ j, f i j = 2 * ∑ i, ∑ j, if i < j then f i j else 0 := by
    calc ∑ i, ∑ j, f i j
        = ∑ i, ∑ j, ((if i < j then f i j else 0) + (if j < i then f i j else 0)) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rcases lt_trichotomy i j with h | rfl | h <;> [simp [h, lt_asymm h]; simp [f];
              simp [h, lt_asymm h]]
      _ = (∑ i, ∑ j, if i < j then f i j else 0) + ∑ i, ∑ j, if j < i then f i j else 0 := by
          simp only [Finset.sum_add_distrib]
      _ = 2 * ∑ i, ∑ j, if i < j then f i j else 0 := by rw [hswap, two_mul]
  have hexp : ∑ i, ∑ j, f i j =
      2 * ((∑ i, a i * c i) * (∑ j, b j * e j) - (∑ i, a i * e i) * (∑ j, b j * c j)) := by
    have h1 : ∑ i, ∑ j, f i j = (∑ i, ∑ j, (a i * c i) * (b j * e j)) -
        (∑ i, ∑ j, (a i * e i) * (b j * c j)) + ((∑ i, ∑ j, (a j * c j) * (b i * e i)) -
        (∑ i, ∑ j, (a j * e j) * (b i * c i))) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by dsimp [f]; ring
    have hs1 : ∑ i, ∑ j, (a j * c j) * (b i * e i) = (∑ j, a j * c j) * (∑ i, b i * e i) := by
      rw [Finset.sum_comm, ← Finset.sum_mul_sum]
    have hs2 : ∑ i, ∑ j, (a j * e j) * (b i * c i) = (∑ j, a j * e j) * (∑ i, b i * c i) := by
      rw [Finset.sum_comm, ← Finset.sum_mul_sum]
    rw [h1, ← Finset.sum_mul_sum, ← Finset.sum_mul_sum, hs1, hs2]; ring
  linarith

/-- Explicit minor-sum inner product formula in any finite orthonormal basis `b`. -/
theorem inner_ιMulti_two_eq_sum_minor_orthonormalBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ E) (u v w z : E) :
    ⟪ιMulti ℝ 2 ![u, v], ιMulti ℝ 2 ![w, z]⟫_ℝ =
      ∑ i : Fin d, ∑ j : Fin d,
        if i < j then (b.repr u i * b.repr v j - b.repr u j * b.repr v i) *
          (b.repr w i * b.repr z j - b.repr w j * b.repr z i) else 0 := by
  rw [inner_ιMulti_two, b.inner_eq_sum_repr u w, b.inner_eq_sum_repr v z,
    b.inner_eq_sum_repr u z, b.inner_eq_sum_repr v w]
  simp only [conj_trivial]; exact sum_minor_two_aux (b.repr u) (b.repr v) (b.repr w) (b.repr z)

/-- Explicit minor-sum inner product formula in `EuclideanSpace ℝ (Fin d)`. -/
theorem inner_ιMulti_two_eq_sum_minor {d : ℕ} (u v w z : EuclideanSpace ℝ (Fin d)) :
    ⟪ιMulti ℝ 2 ![u, v], ιMulti ℝ 2 ![w, z]⟫_ℝ =
      ∑ i : Fin d, ∑ j : Fin d,
        if i < j then (u i * v j - u j * v i) * (w i * z j - w j * z i) else 0 := by
  simpa only [EuclideanSpace.basisFun_repr] using
    inner_ιMulti_two_eq_sum_minor_orthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ) u v w z

/-- Squared norm of a `2`-blade in `EuclideanSpace ℝ (Fin d)` as an upper-triangular minor sum. -/
theorem norm_sq_ιMulti_two_eq_sum_minor {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ‖ιMulti ℝ 2 ![u, v]‖ ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d, if i < j then (u i * v j - u j * v i) ^ 2 else 0 := by
  rw [← real_inner_self_eq_norm_sq, inner_ιMulti_two_eq_sum_minor]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring

/-- Four-index quadratic Plücker relation for any decomposable `2`-blade in `ℝ^d`. -/
theorem plucker_two_rel {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (i j k l : Fin d) :
    let p : Fin d → Fin d → ℝ := fun a b ↦
      ⟪ιMulti ℝ 2 ![EuclideanSpace.single a (1 : ℝ), EuclideanSpace.single b (1 : ℝ)],
        ιMulti ℝ 2 ![u, v]⟫_ℝ
    p i j * p k l - p i k * p j l + p i l * p j k = 0 := by
  dsimp only; simp only [inner_ιMulti_two_euclideanSingle]; ring

end TwoVectorMinors

/-! ### 3. Cross-product isometric equivalence in dimension `d = 3, k = 2` -/

section CrossProductIsometry

private def e3 (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i (1 : ℝ)

private def crossAlt :
    EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun v := (v 0).cross (v 1)
  map_update_add' := by
    intro dec v i x y; fin_cases i <;>
      simp [EuclideanSpace.cross_add_left, EuclideanSpace.cross_add_right]
  map_update_smul' := by
    intro dec v i c x; fin_cases i <;>
      simp [EuclideanSpace.cross_smul_left, EuclideanSpace.cross_smul_right]
  map_eq_zero_of_eq' v i j hv hij := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
      (try rw [show v 0 = v 1 from hv]); (try rw [show v 1 = v 0 from hv]);
      exact EuclideanSpace.cross_self _

private def toCrossLinear :
    ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  alternatingMapLinearEquiv crossAlt

private lemma toCrossLinear_ιMulti (u v : EuclideanSpace ℝ (Fin 3)) :
    toCrossLinear (ιMulti ℝ 2 ![u, v]) = u.cross v := by simp [toCrossLinear, crossAlt]

private def crossInvLinear :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 3)) where
  toFun w := w 0 • ιMulti ℝ 2 ![e3 1, e3 2] - w 1 • ιMulti ℝ 2 ![e3 0, e3 2] +
    w 2 • ιMulti ℝ 2 ![e3 0, e3 1]
  map_add' _ _ := by simp only [PiLp.add_apply, add_smul]; abel
  map_smul' _ _ := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_sub, smul_smul]

private lemma e3_cross_01 : (e3 0).cross (e3 1) = e3 2 := by
  ext i; fin_cases i <;> simp [e3, EuclideanSpace.ofLp_cross, _root_.cross_apply]

private lemma e3_cross_12 : (e3 1).cross (e3 2) = e3 0 := by
  ext i; fin_cases i <;> simp [e3, EuclideanSpace.ofLp_cross, _root_.cross_apply]

private lemma e3_cross_02 : (e3 0).cross (e3 2) = -e3 1 := by
  ext i; fin_cases i <;> simp [e3, EuclideanSpace.ofLp_cross, _root_.cross_apply]

private lemma e3_sum_repr (w : EuclideanSpace ℝ (Fin 3)) :
    w 0 • e3 0 + w 1 • e3 1 + w 2 • e3 2 = w := by
  have h := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w; rw [Fin.sum_univ_three] at h
  simpa [e3, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, add_assoc] using h

private lemma toCrossLinear_comp_crossInvLinear :
    toCrossLinear ∘ₗ crossInvLinear = LinearMap.id := by
  refine LinearMap.ext fun w ↦ ?_
  change toCrossLinear (w 0 • ιMulti ℝ 2 ![e3 1, e3 2] - w 1 • ιMulti ℝ 2 ![e3 0, e3 2] +
      w 2 • ιMulti ℝ 2 ![e3 0, e3 1]) = w
  simp only [map_add, map_sub, map_smul, toCrossLinear_ιMulti, e3_cross_12, e3_cross_02,
    e3_cross_01, smul_neg, sub_neg_eq_add]
  exact e3_sum_repr w

private lemma crossInvLinear_cross (u v : EuclideanSpace ℝ (Fin 3)) :
    crossInvLinear (u.cross v) = ιMulti ℝ 2 ![u, v] := by
  refine ext_inner_ιMulti_two fun a b ↦ ?_
  change ⟪(u.cross v) 0 • ιMulti ℝ 2 ![e3 1, e3 2] - (u.cross v) 1 • ιMulti ℝ 2 ![e3 0, e3 2] +
      (u.cross v) 2 • ιMulti ℝ 2 ![e3 0, e3 1], ιMulti ℝ 2 ![a, b]⟫_ℝ = _
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left,
    inner_ιMulti_two_euclideanSingle, e3]
  have hex : ⟪u.cross v, a.cross b⟫_ℝ = (u.cross v) 0 * (a 1 * b 2 - a 2 * b 1) -
      (u.cross v) 1 * (a 0 * b 2 - a 2 * b 0) + (u.cross v) 2 * (a 0 * b 1 - a 1 * b 0) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
    simp [EuclideanSpace.ofLp_cross, _root_.cross_apply]; ring
  rw [inner_ιMulti_two, ← hex, EuclideanSpace.inner_cross_cross]

private lemma crossInvLinear_comp_toCrossLinear :
    crossInvLinear ∘ₗ toCrossLinear = LinearMap.id := by
  refine linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
  change crossInvLinear (toCrossLinear (ιMulti ℝ 2 ![v 0, v 1])) = ιMulti ℝ 2 ![v 0, v 1]
  rw [toCrossLinear_ιMulti, crossInvLinear_cross]

private lemma inner_toCrossLinear (x y : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 3))) :
    ⟪toCrossLinear x, toCrossLinear y⟫_ℝ = ⟪x, y⟫_ℝ := by
  have hx : x ∈ Submodule.span ℝ (Set.range (ιMulti ℝ 2)) := by rw [ιMulti_span]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, rfl⟩ := hx; rw [show u = ![u 0, u 1] from by ext i j; fin_cases i <;> rfl]
    have hy : y ∈ Submodule.span ℝ (Set.range (ιMulti ℝ 2)) := by rw [ιMulti_span]; trivial
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v, rfl⟩ := hy; rw [show v = ![v 0, v 1] from by ext i j; fin_cases i <;> rfl]
      simp only [toCrossLinear_ιMulti, EuclideanSpace.inner_cross_cross, inner_ιMulti_two]
    | zero => simp
    | add _ _ _ _ ha hb => simp only [map_add, inner_add_right, ha, hb]
    | smul _ _ _ ha => simp only [map_smul, real_inner_smul_right, ha]
  | zero => simp
  | add _ _ _ _ ha hb => simp only [map_add, inner_add_left, ha, hb]
  | smul _ _ _ ha => simp only [map_smul, real_inner_smul_left, ha]

/-- Canonical linear isometric equivalence `⋀[ℝ]^2 ℝ³ ≃ₗᵢ[ℝ] ℝ³` sending `u ∧ v ↦ u × v`. -/
def euclideanTwoFinThreeEquivCross :
    ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 3)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toLinearEquiv := LinearEquiv.ofLinearMap toCrossLinear crossInvLinear
    toCrossLinear_comp_crossInvLinear crossInvLinear_comp_toCrossLinear
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]; exact inner_toCrossLinear x x

@[simp, grind =] theorem euclideanTwoFinThreeEquivCross_ιMulti (u v : EuclideanSpace ℝ (Fin 3)) :
    euclideanTwoFinThreeEquivCross (ιMulti ℝ 2 ![u, v]) = u.cross v := toCrossLinear_ιMulti u v

/-- **Lagrange identity** for a `2`-blade in `EuclideanSpace ℝ (Fin 3)`. -/
theorem norm_sq_ιMulti_two_finThree_eq_lagrange (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖ιMulti ℝ 2 ![u, v]‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_ιMulti_two, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm v u]; ring

theorem norm_sq_cross_eq_norm_sq_ιMulti (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖u.cross v‖ ^ 2 = ‖ιMulti ℝ 2 ![u, v]‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_cross, norm_sq_ιMulti_two_finThree_eq_lagrange]

theorem norm_ιMulti_two_finThree_eq_cross (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖ιMulti ℝ 2 ![u, v]‖ = ‖u.cross v‖ := by
  simpa only [euclideanTwoFinThreeEquivCross_ιMulti] using
    (euclideanTwoFinThreeEquivCross.norm_map (ιMulti ℝ 2 ![u, v])).symm

theorem euclideanTwoFinThreeEquivCross_e0_e1 :
    euclideanTwoFinThreeEquivCross (ιMulti ℝ 2 ![EuclideanSpace.single (0 : Fin 3) (1 : ℝ),
      EuclideanSpace.single (1 : Fin 3) (1 : ℝ)]) = EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  rw [euclideanTwoFinThreeEquivCross_ιMulti]; exact e3_cross_01

theorem euclideanTwoFinThreeEquivCross_e1_e2 :
    euclideanTwoFinThreeEquivCross (ιMulti ℝ 2 ![EuclideanSpace.single (1 : Fin 3) (1 : ℝ),
      EuclideanSpace.single (2 : Fin 3) (1 : ℝ)]) = EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
  rw [euclideanTwoFinThreeEquivCross_ιMulti]; exact e3_cross_12

theorem euclideanTwoFinThreeEquivCross_e0_e2 :
    euclideanTwoFinThreeEquivCross (ιMulti ℝ 2 ![EuclideanSpace.single (0 : Fin 3) (1 : ℝ),
      EuclideanSpace.single (2 : Fin 3) (1 : ℝ)]) = -EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
  rw [euclideanTwoFinThreeEquivCross_ιMulti]; exact e3_cross_02

/-- Explicit formula for `euclideanTwoFinThreeEquivCross.symm w`, with a minus sign on `e₀ ∧ e₂`. -/
theorem euclideanTwoFinThreeEquivCross_symm_apply (w : EuclideanSpace ℝ (Fin 3)) :
    let e0 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    let e1 := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
    let e2 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
    euclideanTwoFinThreeEquivCross.symm w =
      w 0 • ιMulti ℝ 2 ![e1, e2] - w 1 • ιMulti ℝ 2 ![e0, e2] +
        w 2 • ιMulti ℝ 2 ![e0, e1] := by
  apply euclideanTwoFinThreeEquivCross.injective
  simp only [LinearIsometryEquiv.apply_symm_apply, map_add, map_sub, map_smul,
    euclideanTwoFinThreeEquivCross_e1_e2, euclideanTwoFinThreeEquivCross_e0_e2,
    euclideanTwoFinThreeEquivCross_e0_e1, smul_neg, sub_neg_eq_add]
  exact (e3_sum_repr w).symm

theorem euclideanTwoFinThreeEquivCross_symm_e0 :
    euclideanTwoFinThreeEquivCross.symm (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
      ιMulti ℝ 2 ![EuclideanSpace.single (1 : Fin 3) (1 : ℝ),
        EuclideanSpace.single (2 : Fin 3) (1 : ℝ)] :=
  euclideanTwoFinThreeEquivCross.symm_apply_eq.mpr euclideanTwoFinThreeEquivCross_e1_e2.symm

theorem euclideanTwoFinThreeEquivCross_symm_e1 :
    euclideanTwoFinThreeEquivCross.symm (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) =
      -ιMulti ℝ 2 ![EuclideanSpace.single (0 : Fin 3) (1 : ℝ),
        EuclideanSpace.single (2 : Fin 3) (1 : ℝ)] :=
  euclideanTwoFinThreeEquivCross.symm_apply_eq.mpr
    (by rw [map_neg, euclideanTwoFinThreeEquivCross_e0_e2, neg_neg])

theorem euclideanTwoFinThreeEquivCross_symm_e2 :
    euclideanTwoFinThreeEquivCross.symm (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) =
      ιMulti ℝ 2 ![EuclideanSpace.single (0 : Fin 3) (1 : ℝ),
        EuclideanSpace.single (1 : Fin 3) (1 : ℝ)] :=
  euclideanTwoFinThreeEquivCross.symm_apply_eq.mpr euclideanTwoFinThreeEquivCross_e0_e1.symm

/-- Standard-basis decomposition of `ιMulti ℝ 2 ![e₁, e₂]` via `u = e₁.cross e₂`. -/
theorem ιMulti_two_finThree_eq_cross_coords (e₁ e₂ : EuclideanSpace ℝ (Fin 3)) :
    let e0' := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    let e1' := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
    let e2' := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
    let u := e₁.cross e₂
    ιMulti ℝ 2 ![e₁, e₂] = u 0 • ιMulti ℝ 2 ![e1', e2'] - u 1 • ιMulti ℝ 2 ![e0', e2'] +
      u 2 • ιMulti ℝ 2 ![e0', e1'] := (crossInvLinear_cross e₁ e₂).symm

/-- For a positively oriented orthonormal triple `![e₁, e₂, u]` in `ℝ³`, `e₁.cross e₂ = u`. -/
theorem cross_eq_of_orthonormal_tripleProd_pos {e₁ e₂ u : EuclideanSpace ℝ (Fin 3)}
    (ho : Orthonormal ℝ ![e₁, e₂, u]) (htp : 0 < EuclideanSpace.tripleProd e₁ e₂ u) :
    e₁.cross e₂ = u := by
  have he1 : ‖e₁‖ = 1 := ho.norm_eq_one 0
  have he2 : ‖e₂‖ = 1 := ho.norm_eq_one 1
  have hu : ‖u‖ = 1 := ho.norm_eq_one 2
  have h12 : ⟪e₁, e₂⟫_ℝ = 0 := ho.inner_eq_zero (by decide : (0 : Fin 3) ≠ 1)
  have h2u : ⟪e₂, u⟫_ℝ = 0 := ho.inner_eq_zero (by decide : (1 : Fin 3) ≠ 2)
  have hu1 : ⟪u, e₁⟫_ℝ = 0 := ho.inner_eq_zero (by decide : (2 : Fin 3) ≠ 0)
  have htp1 : EuclideanSpace.tripleProd e₁ e₂ u = 1 := by
    have hsq : EuclideanSpace.tripleProd e₁ e₂ u ^ 2 = 1 := by
      rw [EuclideanSpace.tripleProd_sq_of_norm_one he1 he2 hu, h12, h2u, hu1]; ring
    nlinarith [htp]
  have hinner : ⟪e₁.cross e₂, u⟫_ℝ = 1 := by
    rw [real_inner_comm, ← EuclideanSpace.tripleProd_def,
      ← EuclideanSpace.tripleProd_cyclic e₂ u e₁, ← EuclideanSpace.tripleProd_cyclic e₁ e₂ u, htp1]
  have hdiff : ‖e₁.cross e₂ - u‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, EuclideanSpace.norm_sq_cross, he1, he2, h12, hu, hinner]; ring
  rwa [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hdiff

/-- Standard-basis decomposition of `e₁ ∧ e₂` for a positively oriented orthonormal frame
`![e₁, e₂, u]` in `ℝ³`, with a minus sign on the `e₀' ∧ e₂'` term. -/
theorem ιMulti_two_finThree_eq_of_oriented_orthonormal {e₁ e₂ u : EuclideanSpace ℝ (Fin 3)}
    (ho : Orthonormal ℝ ![e₁, e₂, u]) (htp : 0 < EuclideanSpace.tripleProd e₁ e₂ u) :
    let e0' := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    let e1' := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
    let e2' := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
    ιMulti ℝ 2 ![e₁, e₂] = u 0 • ιMulti ℝ 2 ![e1', e2'] - u 1 • ιMulti ℝ 2 ![e0', e2'] +
      u 2 • ιMulti ℝ 2 ![e0', e1'] := by
  simpa only [cross_eq_of_orthonormal_tripleProd_pos ho htp] using
    ιMulti_two_finThree_eq_cross_coords e₁ e₂

end CrossProductIsometry

/-! ### 4. Coordinate isometry for `d = 6, k = 2` and product-space orthogonal splitting -/

section ProductSplittingAndSixDim

/-- Linear isometric equivalence `⋀[ℝ]^2 ℝ⁶ ≃ₗᵢ[ℝ] ℝ¹⁵` via `Nat.choose 6 2 = 15`. -/
@[expose] def euclideanTwoFinSixEquivFinFifteen :
    ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 6)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 15) :=
  (euclideanEquivFin 6 2).trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (by decide : Nat.choose 6 2 = 15)))

theorem euclideanTwoFinSixEquivFinFifteen_def :
    euclideanTwoFinSixEquivFinFifteen = (euclideanEquivFin 6 2).trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (by decide : Nat.choose 6 2 = 15))) :=
  rfl

/-- Linear isometric splitting `ℝ^(m + n) ≃ₗᵢ[ℝ] WithLp 2 (ℝ^m × ℝ^n)`. -/
@[expose] def euclideanAddEquivProd (m n : ℕ) :
    EuclideanSpace ℝ (Fin (m + n)) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 _)

theorem euclideanAddEquivProd_def (m n : ℕ) :
    euclideanAddEquivProd m n = (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
      (PiLp.sumPiLpEquivProdLpPiLp 2 _) := rfl

@[simp, grind =] theorem euclideanAddEquivProd_apply_fst (m n : ℕ)
    (x : EuclideanSpace ℝ (Fin (m + n))) (i : Fin m) :
    (euclideanAddEquivProd m n x).fst i = x (Fin.castAdd n i) := rfl

@[simp, grind =] theorem euclideanAddEquivProd_apply_snd (m n : ℕ)
    (x : EuclideanSpace ℝ (Fin (m + n))) (j : Fin n) :
    (euclideanAddEquivProd m n x).snd j = x (Fin.natAdd m j) := rfl

@[simp, grind =] theorem euclideanAddEquivProd_symm_apply_castAdd (m n : ℕ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))) (i : Fin m) :
    (euclideanAddEquivProd m n).symm p (Fin.castAdd n i) = p.ofLp.1 i := by
  simp [euclideanAddEquivProd_def]

@[simp, grind =] theorem euclideanAddEquivProd_symm_apply_natAdd (m n : ℕ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))) (j : Fin n) :
    (euclideanAddEquivProd m n).symm p (Fin.natAdd m j) = p.ofLp.2 j := by
  simp [euclideanAddEquivProd_def]

/-- `d = 6 = 3 + 3` specialization of `euclideanAddEquivProd`. -/
@[expose] def euclideanSixEquivProd :
    EuclideanSpace ℝ (Fin 6) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  euclideanAddEquivProd 3 3

theorem euclideanSixEquivProd_def : euclideanSixEquivProd = euclideanAddEquivProd 3 3 := rfl

/-- Isometric embedding of `EuclideanSpace ℝ (Fin m)` into the first block of `Fin (m + n)`. -/
@[expose] def euclideanInLeft (m n : ℕ) :
    EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + n)) where
  toLinearMap := (euclideanAddEquivProd m n).symm.toLinearMap ∘ₗ
    (WithLp.linearEquiv 2 ℝ
      (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))).symm.toLinearMap ∘ₗ
    LinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n))
  norm_map' u := by
    change ‖(euclideanAddEquivProd m n).symm (WithLp.toLp 2 (u, 0))‖ = ‖u‖
    rw [LinearIsometryEquiv.norm_map]; exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by simp)

/-- Isometric embedding of `EuclideanSpace ℝ (Fin n)` into the second block of `Fin (m + n)`. -/
@[expose] def euclideanInRight (m n : ℕ) :
    EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + n)) where
  toLinearMap := (euclideanAddEquivProd m n).symm.toLinearMap ∘ₗ
    (WithLp.linearEquiv 2 ℝ
      (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))).symm.toLinearMap ∘ₗ
    LinearMap.inr ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n))
  norm_map' v := by
    change ‖(euclideanAddEquivProd m n).symm (WithLp.toLp 2 (0, v))‖ = ‖v‖
    rw [LinearIsometryEquiv.norm_map]; exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by simp)

theorem euclideanInLeft_def (m n : ℕ) (u : EuclideanSpace ℝ (Fin m)) :
    euclideanInLeft m n u = (euclideanAddEquivProd m n).symm (WithLp.toLp 2 (u, 0)) := rfl

theorem euclideanInRight_def (m n : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    euclideanInRight m n v = (euclideanAddEquivProd m n).symm (WithLp.toLp 2 (0, v)) := rfl

@[simp, grind =] theorem euclideanInLeft_apply_castAdd (m n : ℕ) (u : EuclideanSpace ℝ (Fin m))
    (i : Fin m) : euclideanInLeft m n u (Fin.castAdd n i) = u i := by
  rw [euclideanInLeft_def, euclideanAddEquivProd_symm_apply_castAdd]

@[simp, grind =] theorem euclideanInLeft_apply_natAdd (m n : ℕ) (u : EuclideanSpace ℝ (Fin m))
    (j : Fin n) : euclideanInLeft m n u (Fin.natAdd m j) = 0 := by
  rw [euclideanInLeft_def, euclideanAddEquivProd_symm_apply_natAdd]; rfl

@[simp, grind =] theorem euclideanInRight_apply_castAdd (m n : ℕ) (v : EuclideanSpace ℝ (Fin n))
    (i : Fin m) : euclideanInRight m n v (Fin.castAdd n i) = 0 := by
  rw [euclideanInRight_def, euclideanAddEquivProd_symm_apply_castAdd]; rfl

@[simp, grind =] theorem euclideanInRight_apply_natAdd (m n : ℕ) (v : EuclideanSpace ℝ (Fin n))
    (j : Fin n) : euclideanInRight m n v (Fin.natAdd m j) = v j := by
  rw [euclideanInRight_def, euclideanAddEquivProd_symm_apply_natAdd]

private lemma castAdd_ne_natAdd {m n : ℕ} (i : Fin m) (j : Fin n) :
    Fin.castAdd n i ≠ Fin.natAdd m j := fun h ↦ by
  have hv := congrArg Fin.val h; simp at hv; omega

@[simp] theorem euclideanInLeft_single (m n : ℕ) (i : Fin m) (c : ℝ) :
    euclideanInLeft m n (EuclideanSpace.single i c) =
      EuclideanSpace.single (Fin.castAdd n i) c := by
  ext k; induction k using Fin.addCases with
  | left a => simp [PiLp.single_apply, Fin.castAdd_inj]
  | right b => simp [(castAdd_ne_natAdd i b).symm]

@[simp] theorem euclideanInRight_single (m n : ℕ) (j : Fin n) (c : ℝ) :
    euclideanInRight m n (EuclideanSpace.single j c) =
      EuclideanSpace.single (Fin.natAdd m j) c := by
  ext k; induction k using Fin.addCases with
  | left a => simp [castAdd_ne_natAdd a j]
  | right b => simp [PiLp.single_apply, Fin.natAdd_inj]

theorem inner_euclideanInLeft_euclideanInLeft (m n : ℕ)
    (u₁ u₂ : EuclideanSpace ℝ (Fin m)) :
    ⟪euclideanInLeft m n u₁, euclideanInLeft m n u₂⟫_ℝ = ⟪u₁, u₂⟫_ℝ :=
  (euclideanInLeft m n).inner_map_map u₁ u₂

theorem inner_euclideanInRight_euclideanInRight (m n : ℕ)
    (v₁ v₂ : EuclideanSpace ℝ (Fin n)) :
    ⟪euclideanInRight m n v₁, euclideanInRight m n v₂⟫_ℝ = ⟪v₁, v₂⟫_ℝ :=
  (euclideanInRight m n).inner_map_map v₁ v₂

@[simp] theorem inner_euclideanInLeft_euclideanInRight (m n : ℕ) (u : EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin n)) : ⟪euclideanInLeft m n u, euclideanInRight m n v⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]; simp

@[simp] theorem inner_euclideanInRight_euclideanInLeft (m n : ℕ) (v : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) : ⟪euclideanInRight m n v, euclideanInLeft m n u⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_euclideanInLeft_euclideanInRight]

theorem eq_euclideanInLeft_add_euclideanInRight (m n : ℕ)
    (x : EuclideanSpace ℝ (Fin (m + n))) :
    x = euclideanInLeft m n (euclideanAddEquivProd m n x).ofLp.1 +
      euclideanInRight m n (euclideanAddEquivProd m n x).ofLp.2 := by
  have hsum : euclideanInLeft m n (euclideanAddEquivProd m n x).ofLp.1 +
      euclideanInRight m n (euclideanAddEquivProd m n x).ofLp.2 =
      (euclideanAddEquivProd m n).symm (WithLp.toLp 2
        ((euclideanAddEquivProd m n x).ofLp.1, (euclideanAddEquivProd m n x).ofLp.2)) := by
    rw [euclideanInLeft_def, euclideanInRight_def, ← map_add]
    congr 1; apply WithLp.ofLp_injective 2; ext <;> simp
  rw [hsum]; exact ((euclideanAddEquivProd m n).symm_apply_apply x).symm

theorem inner_ιMulti_two_inLeft_inLeft_inLeft_inRight (m n : ℕ)
    (u₁ u₂ u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪ιMulti ℝ 2 ![euclideanInLeft m n u₁, euclideanInLeft m n u₂],
        ιMulti ℝ 2 ![euclideanInLeft m n u, euclideanInRight m n v]⟫_ℝ = 0 := by
  rw [inner_ιMulti_two]; simp

theorem inner_ιMulti_two_inLeft_inLeft_inRight_inRight (m n : ℕ)
    (u₁ u₂ : EuclideanSpace ℝ (Fin m)) (v₁ v₂ : EuclideanSpace ℝ (Fin n)) :
    ⟪ιMulti ℝ 2 ![euclideanInLeft m n u₁, euclideanInLeft m n u₂],
        ιMulti ℝ 2 ![euclideanInRight m n v₁, euclideanInRight m n v₂]⟫_ℝ = 0 := by
  rw [inner_ιMulti_two]; simp

theorem inner_ιMulti_two_inLeft_inRight_inRight_inRight (m n : ℕ)
    (u : EuclideanSpace ℝ (Fin m)) (v v₁ v₂ : EuclideanSpace ℝ (Fin n)) :
    ⟪ιMulti ℝ 2 ![euclideanInLeft m n u, euclideanInRight m n v],
        ιMulti ℝ 2 ![euclideanInRight m n v₁, euclideanInRight m n v₂]⟫_ℝ = 0 := by
  rw [inner_ιMulti_two]; simp

/-- Mixed inner product of cylindrical blades:
`⟪inLeft u₁ ∧ inRight v₁, inLeft u₂ ∧ inRight v₂⟫ = ⟪u₁, u₂⟫ * ⟪v₁, v₂⟫`. -/
theorem inner_ιMulti_two_inLeft_inRight (m n : ℕ)
    (u₁ u₂ : EuclideanSpace ℝ (Fin m)) (v₁ v₂ : EuclideanSpace ℝ (Fin n)) :
    ⟪ιMulti ℝ 2 ![euclideanInLeft m n u₁, euclideanInRight m n v₁],
        ιMulti ℝ 2 ![euclideanInLeft m n u₂, euclideanInRight m n v₂]⟫_ℝ =
      ⟪u₁, u₂⟫_ℝ * ⟪v₁, v₂⟫_ℝ := by rw [inner_ιMulti_two]; simp

theorem norm_ιMulti_two_inLeft_inRight (m n : ℕ)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    ‖ιMulti ℝ 2 ![euclideanInLeft m n u, euclideanInRight m n v]‖ = ‖u‖ * ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1 ?_
  rw [← real_inner_self_eq_norm_sq, inner_ιMulti_two_inLeft_inRight,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, mul_pow]

/-- Planar `(2, 0)` bivector subspace of `⋀[ℝ]^2 ℝ^(m + n)`. -/
@[expose] def planarSubmodule (m n : ℕ) :
    Submodule ℝ (⋀[ℝ]^2 (EuclideanSpace ℝ (Fin (m + n)))) :=
  Submodule.span ℝ {ξ | ∃ u₁ u₂ : EuclideanSpace ℝ (Fin m),
    ξ = ιMulti ℝ 2 ![euclideanInLeft m n u₁, euclideanInLeft m n u₂]}

/-- Cylindrical `(1, 1)` bivector subspace of `⋀[ℝ]^2 ℝ^(m + n)`. -/
@[expose] def cylindricalSubmodule (m n : ℕ) :
    Submodule ℝ (⋀[ℝ]^2 (EuclideanSpace ℝ (Fin (m + n)))) :=
  Submodule.span ℝ {ξ | ∃ (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)),
    ξ = ιMulti ℝ 2 ![euclideanInLeft m n u, euclideanInRight m n v]}

/-- Spherical `(0, 2)` bivector subspace of `⋀[ℝ]^2 ℝ^(m + n)`. -/
@[expose] def sphericalSubmodule (m n : ℕ) :
    Submodule ℝ (⋀[ℝ]^2 (EuclideanSpace ℝ (Fin (m + n)))) :=
  Submodule.span ℝ {ξ | ∃ v₁ v₂ : EuclideanSpace ℝ (Fin n),
    ξ = ιMulti ℝ 2 ![euclideanInRight m n v₁, euclideanInRight m n v₂]}

theorem planarSubmodule_def (m n : ℕ) : planarSubmodule m n = Submodule.span ℝ
    {ξ | ∃ u₁ u₂, ξ = ιMulti ℝ 2 ![euclideanInLeft m n u₁, euclideanInLeft m n u₂]} := rfl

theorem cylindricalSubmodule_def (m n : ℕ) : cylindricalSubmodule m n = Submodule.span ℝ
    {ξ | ∃ u v, ξ = ιMulti ℝ 2 ![euclideanInLeft m n u, euclideanInRight m n v]} := rfl

theorem sphericalSubmodule_def (m n : ℕ) : sphericalSubmodule m n = Submodule.span ℝ
    {ξ | ∃ v₁ v₂, ξ = ιMulti ℝ 2 ![euclideanInRight m n v₁, euclideanInRight m n v₂]} := rfl

theorem planarSubmodule_isOrtho_cylindricalSubmodule (m n : ℕ) :
    planarSubmodule m n ⟂ cylindricalSubmodule m n := by
  rw [planarSubmodule_def, cylindricalSubmodule_def, Submodule.isOrtho_span]
  rintro _ ⟨u₁, u₂, rfl⟩ _ ⟨u, v, rfl⟩
  exact inner_ιMulti_two_inLeft_inLeft_inLeft_inRight m n u₁ u₂ u v

theorem planarSubmodule_isOrtho_sphericalSubmodule (m n : ℕ) :
    planarSubmodule m n ⟂ sphericalSubmodule m n := by
  rw [planarSubmodule_def, sphericalSubmodule_def, Submodule.isOrtho_span]
  rintro _ ⟨u₁, u₂, rfl⟩ _ ⟨v₁, v₂, rfl⟩
  exact inner_ιMulti_two_inLeft_inLeft_inRight_inRight m n u₁ u₂ v₁ v₂

theorem cylindricalSubmodule_isOrtho_sphericalSubmodule (m n : ℕ) :
    cylindricalSubmodule m n ⟂ sphericalSubmodule m n := by
  rw [cylindricalSubmodule_def, sphericalSubmodule_def, Submodule.isOrtho_span]
  rintro _ ⟨u, v, rfl⟩ _ ⟨v₁, v₂, rfl⟩
  exact inner_ιMulti_two_inLeft_inRight_inRight_inRight m n u v v₁ v₂

/-- Pythagorean norm identity for planar, cylindrical, and spherical bivector components. -/
theorem norm_sq_add_three_blocks {m n : ℕ}
    {B₂₀ B₁₁ B₀₂ : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin (m + n)))}
    (h₂₀ : B₂₀ ∈ planarSubmodule m n) (h₁₁ : B₁₁ ∈ cylindricalSubmodule m n)
    (h₀₂ : B₀₂ ∈ sphericalSubmodule m n) :
    ‖B₂₀ + B₁₁ + B₀₂‖ ^ 2 = ‖B₂₀‖ ^ 2 + ‖B₁₁‖ ^ 2 + ‖B₀₂‖ ^ 2 := by
  have h1 := Submodule.isOrtho_iff_inner_eq.1
    (planarSubmodule_isOrtho_cylindricalSubmodule m n) B₂₀ h₂₀ B₁₁ h₁₁
  have h2 := Submodule.isOrtho_iff_inner_eq.1
    (planarSubmodule_isOrtho_sphericalSubmodule m n) B₂₀ h₂₀ B₀₂ h₀₂
  have h3 := Submodule.isOrtho_iff_inner_eq.1
    (cylindricalSubmodule_isOrtho_sphericalSubmodule m n) B₁₁ h₁₁ B₀₂ h₀₂
  have h12 : ⟪B₂₀ + B₁₁, B₀₂⟫_ℝ = 0 := by rw [inner_add_left, h2, h3, add_zero]
  rw [norm_add_sq_real, h12, mul_zero, add_zero, norm_add_sq_real, h1, mul_zero, add_zero]

/-- The planar, cylindrical, and spherical subspaces span `⋀[ℝ]^2 ℝ^(m + n)`. -/
theorem planarSubmodule_sup_cylindricalSubmodule_sup_sphericalSubmodule (m n : ℕ) :
    planarSubmodule m n ⊔ cylindricalSubmodule m n ⊔ sphericalSubmodule m n = ⊤ := by
  rw [eq_top_iff, ← ιMulti_span ℝ 2 (EuclideanSpace ℝ (Fin (m + n))), Submodule.span_le]
  rintro _ ⟨v, rfl⟩
  rw [show v = ![v 0, v 1] from by ext i j; fin_cases i <;> rfl, SetLike.mem_coe]
  let a₁ := (euclideanAddEquivProd m n (v 0)).ofLp.1
  let b₁ := (euclideanAddEquivProd m n (v 0)).ofLp.2
  let a₂ := (euclideanAddEquivProd m n (v 1)).ofLp.1
  let b₂ := (euclideanAddEquivProd m n (v 1)).ofLp.2
  have hexpand : ιMulti ℝ 2 ![v 0, v 1] =
      ιMulti ℝ 2 ![euclideanInLeft m n a₁, euclideanInLeft m n a₂] +
        (ιMulti ℝ 2 ![euclideanInLeft m n a₁, euclideanInRight m n b₂] -
          ιMulti ℝ 2 ![euclideanInLeft m n a₂, euclideanInRight m n b₁]) +
        ιMulti ℝ 2 ![euclideanInRight m n b₁, euclideanInRight m n b₂] := by
    refine ext_inner_ιMulti_two fun x y ↦ ?_
    rw [eq_euclideanInLeft_add_euclideanInRight m n (v 0),
      eq_euclideanInLeft_add_euclideanInRight m n (v 1)]
    simp only [inner_add_left, inner_sub_left, inner_ιMulti_two]; ring
  rw [hexpand]
  have h20 : ιMulti ℝ 2 ![euclideanInLeft m n a₁, euclideanInLeft m n a₂] ∈
      planarSubmodule m n := Submodule.subset_span ⟨a₁, a₂, rfl⟩
  have h11a : ιMulti ℝ 2 ![euclideanInLeft m n a₁, euclideanInRight m n b₂] ∈
      cylindricalSubmodule m n := Submodule.subset_span ⟨a₁, b₂, rfl⟩
  have h11b : ιMulti ℝ 2 ![euclideanInLeft m n a₂, euclideanInRight m n b₁] ∈
      cylindricalSubmodule m n := Submodule.subset_span ⟨a₂, b₁, rfl⟩
  have h02 : ιMulti ℝ 2 ![euclideanInRight m n b₁, euclideanInRight m n b₂] ∈
      sphericalSubmodule m n := Submodule.subset_span ⟨b₁, b₂, rfl⟩
  exact Submodule.add_mem_sup (Submodule.add_mem_sup h20 (sub_mem h11a h11b)) h02

end ProductSplittingAndSixDim

end exteriorPower

/-! ### 5. Orthogonal invariance and coordinate commutation -/

section OrthogonalInvariance

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-- Linear isometry `⋀[ℝ]^k E →ₗᵢ[ℝ] ⋀[ℝ]^k F` induced by `f : E →ₗᵢ[ℝ] F`. -/
@[expose] def _root_.LinearIsometry.exteriorPower (f : E →ₗᵢ[ℝ] F) (k : ℕ) :
    ⋀[ℝ]^k E →ₗᵢ[ℝ] ⋀[ℝ]^k F where
  toLinearMap := exteriorPower.map k f.toLinearMap
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, exteriorPower.inner_map_map]

@[simp] theorem _root_.LinearIsometry.exteriorPower_toLinearMap (f : E →ₗᵢ[ℝ] F) (k : ℕ) :
    (f.exteriorPower k).toLinearMap = exteriorPower.map k f.toLinearMap := rfl

@[simp] theorem _root_.LinearIsometry.exteriorPower_apply (f : E →ₗᵢ[ℝ] F) (k : ℕ)
    (x : ⋀[ℝ]^k E) : f.exteriorPower k x = exteriorPower.map k f.toLinearMap x := rfl

theorem _root_.LinearIsometry.exteriorPower_apply_ιMulti (f : E →ₗᵢ[ℝ] F) (k : ℕ)
    (v : Fin k → E) :
    f.exteriorPower k (exteriorPower.ιMulti ℝ k v) = exteriorPower.ιMulti ℝ k (f ∘ v) :=
  exteriorPower.map_apply_ιMulti f.toLinearMap v

theorem _root_.LinearIsometry.exteriorPower_inner (f : E →ₗᵢ[ℝ] F) (k : ℕ) (x y : ⋀[ℝ]^k E) :
    ⟪f.exteriorPower k x, f.exteriorPower k y⟫_ℝ = ⟪x, y⟫_ℝ := (f.exteriorPower k).inner_map_map x y

@[simp] theorem _root_.LinearIsometry.exteriorPower_id (k : ℕ) :
    (LinearIsometry.id : E →ₗᵢ[ℝ] E).exteriorPower k = LinearIsometry.id := by ext x; simp

@[simp] theorem _root_.LinearIsometry.exteriorPower_comp (g : F →ₗᵢ[ℝ] G) (f : E →ₗᵢ[ℝ] F)
    (k : ℕ) : (g.comp f).exteriorPower k = (g.exteriorPower k).comp (f.exteriorPower k) := by
  ext x
  simp only [LinearIsometry.coe_comp, Function.comp_apply, LinearIsometry.exteriorPower_apply]
  rw [← LinearMap.comp_apply, ← exteriorPower.map_comp]; rfl

/-- Linear isometric equivalence `⋀[ℝ]^k E ≃ₗᵢ[ℝ] ⋀[ℝ]^k F` induced by `f : E ≃ₗᵢ[ℝ] F`. -/
@[expose] def _root_.LinearIsometryEquiv.exteriorPower (f : E ≃ₗᵢ[ℝ] F) (k : ℕ) :
    ⋀[ℝ]^k E ≃ₗᵢ[ℝ] ⋀[ℝ]^k F where
  toLinearEquiv := f.toLinearEquiv.exteriorPower k
  norm_map' x := (f.toLinearIsometry.exteriorPower k).norm_map x

@[simp] theorem _root_.LinearIsometryEquiv.exteriorPower_toLinearIsometry (f : E ≃ₗᵢ[ℝ] F)
    (k : ℕ) : (f.exteriorPower k).toLinearIsometry = f.toLinearIsometry.exteriorPower k := by
  ext x; rfl

@[simp] theorem _root_.LinearIsometryEquiv.exteriorPower_apply (f : E ≃ₗᵢ[ℝ] F) (k : ℕ)
    (x : ⋀[ℝ]^k E) : f.exteriorPower k x = exteriorPower.map k f.toLinearMap x := rfl

theorem _root_.LinearIsometryEquiv.exteriorPower_apply_ιMulti (f : E ≃ₗᵢ[ℝ] F) (k : ℕ)
    (v : Fin k → E) :
    f.exteriorPower k (exteriorPower.ιMulti ℝ k v) = exteriorPower.ιMulti ℝ k (f ∘ v) :=
  exteriorPower.map_apply_ιMulti f.toLinearMap v

@[simp] theorem _root_.LinearIsometryEquiv.exteriorPower_symm (f : E ≃ₗᵢ[ℝ] F) (k : ℕ) :
    (f.exteriorPower k).symm = f.symm.exteriorPower k := by ext x; rfl

@[simp] theorem _root_.LinearIsometryEquiv.exteriorPower_refl (k : ℕ) :
    (LinearIsometryEquiv.refl ℝ E).exteriorPower k = LinearIsometryEquiv.refl ℝ _ := by
  ext x; simp

@[simp] theorem _root_.LinearIsometryEquiv.exteriorPower_trans (f : E ≃ₗᵢ[ℝ] F)
    (g : F ≃ₗᵢ[ℝ] G) (k : ℕ) :
    (f.trans g).exteriorPower k = (f.exteriorPower k).trans (g.exteriorPower k) := by
  ext x; simp only [LinearIsometryEquiv.exteriorPower_apply, LinearIsometryEquiv.trans_apply]
  rw [← LinearMap.comp_apply, ← exteriorPower.map_comp]; rfl

end OrthogonalInvariance

namespace exteriorPower

section CoordinateInvariance

/-- Real linear isometries preserve norms on exterior powers. -/
theorem norm_map_linearIsometry {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (f : E →ₗᵢ[ℝ] F) (k : ℕ) (x : ⋀[ℝ]^k E) :
    ‖map k f.toLinearMap x‖ = ‖x‖ := (f.exteriorPower k).norm_map x

/-- Conjugation of `f.exteriorPower k` by `euclideanEquivFin`. -/
@[expose] def euclideanCoordsIsometry {d₁ d₂ : ℕ} (k : ℕ)
    (f : EuclideanSpace ℝ (Fin d₁) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d₂)) :
    EuclideanSpace ℝ (Fin (d₁.choose k)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d₂.choose k)) :=
  (euclideanEquivFin d₂ k).toLinearIsometry.comp
    ((f.exteriorPower k).comp (euclideanEquivFin d₁ k).symm.toLinearIsometry)

theorem euclideanCoordsIsometry_def {d₁ d₂ : ℕ} (k : ℕ)
    (f : EuclideanSpace ℝ (Fin d₁) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d₂)) :
    euclideanCoordsIsometry k f = (euclideanEquivFin d₂ k).toLinearIsometry.comp
      ((f.exteriorPower k).comp (euclideanEquivFin d₁ k).symm.toLinearIsometry) := rfl

@[simp, grind =] theorem euclideanCoordsIsometry_apply_euclideanEquivFin {d₁ d₂ : ℕ} (k : ℕ)
    (f : EuclideanSpace ℝ (Fin d₁) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d₂))
    (x : ⋀[ℝ]^k (EuclideanSpace ℝ (Fin d₁))) :
    euclideanCoordsIsometry k f (euclideanEquivFin d₁ k x) =
      euclideanEquivFin d₂ k (map k f.toLinearMap x) := by simp [euclideanCoordsIsometry_def]

theorem euclideanEquivFin_map_inner {d₁ d₂ : ℕ} (k : ℕ)
    (f : EuclideanSpace ℝ (Fin d₁) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d₂))
    (x y : ⋀[ℝ]^k (EuclideanSpace ℝ (Fin d₁))) :
    ⟪euclideanEquivFin d₂ k (map k f.toLinearMap x),
        euclideanEquivFin d₂ k (map k f.toLinearMap y)⟫_ℝ =
      ⟪euclideanEquivFin d₁ k x, euclideanEquivFin d₁ k y⟫_ℝ := by
  rw [euclideanEquivFin_inner, euclideanEquivFin_inner, inner_map_map]

theorem euclideanEquivFin_map_norm {d₁ d₂ : ℕ} (k : ℕ)
    (f : EuclideanSpace ℝ (Fin d₁) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d₂))
    (x : ⋀[ℝ]^k (EuclideanSpace ℝ (Fin d₁))) :
    ‖euclideanEquivFin d₂ k (map k f.toLinearMap x)‖ = ‖euclideanEquivFin d₁ k x‖ := by
  rw [euclideanEquivFin_norm, euclideanEquivFin_norm, norm_map_linearIsometry]

/-- Coordinate isometric equivalence induced by `f : ℝ^(d₁) ≃ₗᵢ[ℝ] ℝ^(d₂)`. -/
@[expose] def euclideanCoordsIsometryEquiv {d₁ d₂ : ℕ} (k : ℕ)
    (f : EuclideanSpace ℝ (Fin d₁) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d₂)) :
    EuclideanSpace ℝ (Fin (d₁.choose k)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d₂.choose k)) :=
  (euclideanEquivFin d₁ k).symm.trans ((f.exteriorPower k).trans (euclideanEquivFin d₂ k))

theorem euclideanCoordsIsometryEquiv_def {d₁ d₂ : ℕ} (k : ℕ)
    (f : EuclideanSpace ℝ (Fin d₁) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d₂)) :
    euclideanCoordsIsometryEquiv k f = (euclideanEquivFin d₁ k).symm.trans
      ((f.exteriorPower k).trans (euclideanEquivFin d₂ k)) := rfl

@[simp, grind =] theorem euclideanCoordsIsometryEquiv_apply_euclideanEquivFin {d₁ d₂ : ℕ}
    (k : ℕ) (f : EuclideanSpace ℝ (Fin d₁) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d₂))
    (x : ⋀[ℝ]^k (EuclideanSpace ℝ (Fin d₁))) :
    euclideanCoordsIsometryEquiv k f (euclideanEquivFin d₁ k x) =
      euclideanEquivFin d₂ k (map k f.toLinearMap x) := by simp [euclideanCoordsIsometryEquiv_def]

@[simp] theorem euclideanCoordsIsometryEquiv_symm {d₁ d₂ : ℕ} (k : ℕ)
    (f : EuclideanSpace ℝ (Fin d₁) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d₂)) :
    (euclideanCoordsIsometryEquiv k f).symm = euclideanCoordsIsometryEquiv k f.symm := by
  ext x; rfl

theorem euclideanEquivFin_map_linearIsometryEquiv_apply {d₁ d₂ : ℕ} (k : ℕ)
    (f : EuclideanSpace ℝ (Fin d₁) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d₂))
    (x : ⋀[ℝ]^k (EuclideanSpace ℝ (Fin d₁))) (s : Fin (d₂.choose k)) :
    euclideanEquivFin d₂ k (map k f.toLinearMap x) s =
      ⟪map k f.symm.toLinearMap (euclideanBasisFin d₂ k s), x⟫_ℝ := by
  rw [euclideanEquivFin_apply]
  change ⟪euclideanBasisFin d₂ k s, (f.exteriorPower k) x⟫_ℝ =
    ⟪(f.symm.exteriorPower k) (euclideanBasisFin d₂ k s), x⟫_ℝ
  rw [← (f.symm.exteriorPower k).inner_map_map (euclideanBasisFin d₂ k s) ((f.exteriorPower k) x),
    ← LinearIsometryEquiv.exteriorPower_symm, (f.exteriorPower k).symm_apply_apply]

end CoordinateInvariance

/-! ### 6. Non-vacuity and negative witnesses -/

section Witnesses

/-- Concrete `d = 3` witness verifying orientation signs (`e₀ ∧ e₂ ↦ -e₁`) and Lagrange norm. -/
theorem euclideanTwoFinThreeEquivCross_sign_witness :
    let e0 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    let e1 := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
    let e2 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
    let u : EuclideanSpace ℝ (Fin 3) := !₂[1, 2, 3]
    let v : EuclideanSpace ℝ (Fin 3) := !₂[4, 5, 6]
    euclideanTwoFinThreeEquivCross (ιMulti ℝ 2 ![e0, e1]) = e2 ∧
      euclideanTwoFinThreeEquivCross (ιMulti ℝ 2 ![e1, e2]) = e0 ∧
      euclideanTwoFinThreeEquivCross (ιMulti ℝ 2 ![e0, e2]) = -e1 ∧
      euclideanTwoFinThreeEquivCross (ιMulti ℝ 2 ![e0, e2]) ≠ e1 ∧
      ‖ιMulti ℝ 2 ![u, v]‖ ^ 2 = 54 ∧ ‖u.cross v‖ ^ 2 = 54 := by
  dsimp only
  refine ⟨euclideanTwoFinThreeEquivCross_e0_e1, euclideanTwoFinThreeEquivCross_e1_e2,
    euclideanTwoFinThreeEquivCross_e0_e2, ?_, ?_, ?_⟩
  · rw [euclideanTwoFinThreeEquivCross_e0_e2]; intro h
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1) h
    norm_num [PiLp.single_apply] at h1
  · rw [norm_sq_ιMulti_two_finThree_eq_lagrange, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]; norm_num
  · rw [norm_sq_cross_eq_norm_sq_ιMulti, norm_sq_ιMulti_two_finThree_eq_lagrange,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
      Fin.sum_univ_three, Fin.sum_univ_three]; norm_num

/-- Concrete `d = 6` witness verifying block orthogonality and mixed cylindrical pairing. -/
theorem euclideanTwoFinSix_orthogonality_witness :
    let e0 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    let e1 := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
    let P := ιMulti ℝ 2 ![euclideanInLeft 3 3 e0, euclideanInLeft 3 3 e1]
    let C := ιMulti ℝ 2 ![euclideanInLeft 3 3 e0, euclideanInRight 3 3 e0]
    let S := ιMulti ℝ 2 ![euclideanInRight 3 3 e0, euclideanInRight 3 3 e1]
    let C' := ιMulti ℝ 2 ![euclideanInLeft 3 3 (e0 + e1), euclideanInRight 3 3 (2 • e0 + e1)]
    ‖P‖ = 1 ∧ ‖C‖ = 1 ∧ ‖S‖ = 1 ∧ ⟪P, C⟫_ℝ = 0 ∧ ⟪P, S⟫_ℝ = 0 ∧ ⟪C, S⟫_ℝ = 0 ∧
      ‖P + C + S‖ ^ 2 = 3 ∧ ⟪C, C'⟫_ℝ = 2 := by
  dsimp only
  have ho := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)
  have he0 : ‖e3 0‖ = 1 := by simp [e3, ho.norm_eq_one 0]
  have he1 : ‖e3 1‖ = 1 := by simp [e3, ho.norm_eq_one 1]
  have he01 : ⟪e3 0, e3 1⟫_ℝ = 0 := by
    simpa [e3] using ho.inner_eq_zero (by decide : (0 : Fin 3) ≠ 1)
  have hP1 : ‖ιMulti ℝ 2 ![euclideanInLeft 3 3 (e3 0), euclideanInLeft 3 3 (e3 1)]‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 <| by
      rw [← real_inner_self_eq_norm_sq, inner_ιMulti_two]; simp [he0, he1, he01]
  have hC1 : ‖ιMulti ℝ 2 ![euclideanInLeft 3 3 (e3 0), euclideanInRight 3 3 (e3 0)]‖ = 1 := by
    rw [norm_ιMulti_two_inLeft_inRight, he0, mul_one]
  have hS1 : ‖ιMulti ℝ 2 ![euclideanInRight 3 3 (e3 0), euclideanInRight 3 3 (e3 1)]‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 <| by
      rw [← real_inner_self_eq_norm_sq, inner_ιMulti_two]; simp [he0, he1, he01]
  have hsum : ‖ιMulti ℝ 2 ![euclideanInLeft 3 3 (e3 0), euclideanInLeft 3 3 (e3 1)] +
      ιMulti ℝ 2 ![euclideanInLeft 3 3 (e3 0), euclideanInRight 3 3 (e3 0)] +
      ιMulti ℝ 2 ![euclideanInRight 3 3 (e3 0), euclideanInRight 3 3 (e3 1)]‖ ^ 2 = 3 := by
    rw [norm_sq_add_three_blocks (Submodule.subset_span ⟨_, _, rfl⟩)
      (Submodule.subset_span ⟨_, _, rfl⟩) (Submodule.subset_span ⟨_, _, rfl⟩), hP1, hC1, hS1]
    norm_num
  have hCC' : ⟪ιMulti ℝ 2 ![euclideanInLeft 3 3 (e3 0), euclideanInRight 3 3 (e3 0)],
      ιMulti ℝ 2 ![euclideanInLeft 3 3 (e3 0 + e3 1),
        euclideanInRight 3 3 (2 • e3 0 + e3 1)]⟫_ℝ = 2 := by
    rw [inner_ιMulti_two_inLeft_inRight]
    simp [e3, inner_add_right, EuclideanSpace.inner_single_left]
  exact ⟨hP1, hC1, hS1, inner_ιMulti_two_inLeft_inLeft_inLeft_inRight 3 3 _ _ _ _,
    inner_ιMulti_two_inLeft_inLeft_inRight_inRight 3 3 _ _ _ _,
    inner_ιMulti_two_inLeft_inRight_inRight_inRight 3 3 _ _ _ _, hsum, hCC'⟩

/-- Negative witness: `e₀ ∧ e₁ + e₂ ∧ e₃` in `⋀[ℝ]^2 ℝ⁶` is not decomposable. -/
theorem not_isSimple_two_finSix_witness :
    let e := fun i : Fin 6 ↦ EuclideanSpace.single i (1 : ℝ)
    let ξ : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 6)) := ιMulti ℝ 2 ![e 0, e 1] + ιMulti ℝ 2 ![e 2, e 3]
    ξ ∉ Set.range (ιMulti ℝ 2) ∧
      ¬ ∃ (c : ℝ) (v : Fin 2 → EuclideanSpace ℝ (Fin 6)), ξ = c • ιMulti ℝ 2 v := by
  dsimp only
  let e : Fin 6 → EuclideanSpace ℝ (Fin 6) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let ξ : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 6)) := ιMulti ℝ 2 ![e 0, e 1] + ιMulti ℝ 2 ![e 2, e 3]
  have hnot_smul : ¬ ∃ (c : ℝ) (v : Fin 2 → EuclideanSpace ℝ (Fin 6)), ξ = c • ιMulti ℝ 2 v := by
    rintro ⟨c, v, hξ⟩
    have hupd : ιMulti ℝ 2 ![c • v 0, v 1] = c • ιMulti ℝ 2 ![v 0, v 1] := by
      calc ιMulti ℝ 2 ![c • v 0, v 1]
          = ιMulti ℝ 2 (Function.update ![v 0, v 1] 0 (c • v 0)) := by
            congr 1; ext i j; fin_cases i <;> rfl
        _ = c • ιMulti ℝ 2 (Function.update ![v 0, v 1] 0 (v 0)) :=
            (ιMulti ℝ 2).map_update_smul ![v 0, v 1] 0 c (v 0)
        _ = c • ιMulti ℝ 2 ![v 0, v 1] := by congr 2; ext i j; fin_cases i <;> rfl
    have hξ' : ξ = ιMulti ℝ 2 ![c • v 0, v 1] := by
      calc ξ = c • ιMulti ℝ 2 v := hξ
        _ = c • ιMulti ℝ 2 ![v 0, v 1] := by congr 2; ext i j; fin_cases i <;> rfl
        _ = ιMulti ℝ 2 ![c • v 0, v 1] := hupd.symm
    let p : Fin 6 → Fin 6 → ℝ := fun a b ↦ ⟪ιMulti ℝ 2 ![e a, e b], ξ⟫_ℝ
    have hp_rel : p 0 1 * p 2 3 - p 0 2 * p 1 3 + p 0 3 * p 1 2 = 0 := by
      simpa only [p, hξ'] using plucker_two_rel (c • v 0) (v 1) 0 1 2 3
    have hp_eval (a b : Fin 6) : p a b =
        ((if a = 0 then (1 : ℝ) else 0) * (if b = 1 then 1 else 0) -
          (if b = 0 then 1 else 0) * (if a = 1 then 1 else 0)) +
        ((if a = 2 then 1 else 0) * (if b = 3 then 1 else 0) -
          (if b = 2 then 1 else 0) * (if a = 3 then 1 else 0)) := by
      simp [p, ξ, inner_add_right, inner_ιMulti_two_euclideanSingle, e, PiLp.single_apply]
    norm_num [hp_eval] at hp_rel
  refine ⟨fun ⟨v, hv⟩ ↦ hnot_smul ⟨1, v, ?_⟩, hnot_smul⟩; rw [one_smul]; exact hv.symm

end Witnesses

end exteriorPower
