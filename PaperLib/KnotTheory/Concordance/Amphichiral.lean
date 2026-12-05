module

public import PaperLib.Algebra.Polynomial.FoxMilnor
public import PaperLib.KnotTheory.Slice.SliceTorus
public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.Geometry.Manifold.Orientation.Sphere
public import TauCeti.KnotTheory.SmoothLink.Basic

import Mathlib.Data.Nat.Factorization.Basic

/-!
# Amphichiral Smooth Links, Key-Chain Links, and Fox–Milnor Cancellation

## Main definitions

* `PaperLib.KnotTheory.IsOrientationPreservingSphereDiff`,
  `PaperLib.KnotTheory.IsOrientationReversingSphereDiff`: orientation-preserving and
  orientation-reversing `C^∞` self-diffeomorphisms of `S³`.
* `PaperLib.KnotTheory.diagSignIsometry`, `PaperLib.KnotTheory.reflectionCoordOneDiff`,
  `PaperLib.KnotTheory.pointFixedInvolutionDiff`, `PaperLib.KnotTheory.mirrorSphereDiff`:
  explicit diagonal orientation-reversing involutions on `S³` fixing `S²`, `S⁰`, or `unknot`.
* `PaperLib.KnotTheory.IsSignedAmphichiralMap`, `PaperLib.KnotTheory.IsSignedAmphichiral`,
  `PaperLib.KnotTheory.IsStronglySignedAmphichiral`,
  `PaperLib.KnotTheory.IsWeaklySignedAmphichiral`, `PaperLib.KnotTheory.IsNegativeAmphichiralMap`,
  `PaperLib.KnotTheory.IsNegativeAmphichiral`, `PaperLib.KnotTheory.IsStronglyNegativeAmphichiral`,
  `PaperLib.KnotTheory.IsWeaklyNegativeAmphichiral`, `PaperLib.KnotTheory.IsPositiveAmphichiralMap`,
  `PaperLib.KnotTheory.IsPositiveAmphichiral`, `PaperLib.KnotTheory.IsStronglyPositiveAmphichiral`,
  `PaperLib.KnotTheory.IsWeaklyPositiveAmphichiral`, `PaperLib.KnotTheory.pqSign`,
  `PaperLib.KnotTheory.IsPQAmphichiralMap`, `PaperLib.KnotTheory.IsPQAmphichiral`,
  `PaperLib.KnotTheory.IsStronglyPQAmphichiral`, `PaperLib.KnotTheory.IsWeaklyPQAmphichiral`, and
  their `PaperLib.KnotTheory.SmoothCircleEmbedding.*` specializations for knots.
* `PaperLib.KnotTheory.seifertFiberedLinkCore`, `PaperLib.KnotTheory.firstAxisCircleSet`,
  `PaperLib.KnotTheory.secondAxisCircleSet`, `PaperLib.KnotTheory.complexToEuclideanFour₂`,
  `PaperLib.KnotTheory.secondAxisCircle`, `PaperLib.KnotTheory.seifertFiberedLinkSet`,
  `PaperLib.KnotTheory.keyChainMeridianCircle`, `PaperLib.KnotTheory.keyChainLink`,
  `PaperLib.KnotTheory.keyChainLinkSet`: Seifert-fibered link sets `S(p, q | X)` and
  `(n + 1)`-component key-chain links `Hⁿ` in `S³`.
* `PaperLib.KnotTheory.trefoilAlexanderLaurent`,
  `PaperLib.KnotTheory.figureEightAlexanderLaurent`: symmetrized Alexander Laurent polynomials of
  the trefoil `3₁` and figure-eight knot `4₁`.

## Main results

* `PaperLib.KnotTheory.IsOrientationReversingSphereDiff.pow_of_odd`,
  `PaperLib.KnotTheory.isOrientationReversingSphereDiff_of_unitSphereDiffeomorph_det_neg`:
  parity closure and orthogonal determinant criterion on `Diff(S³)`.
* `PaperLib.KnotTheory.IsSignedAmphichiralMap.exists_odd_pow_order_two_pow`: odd-power
  `2`-primary order reduction for finite-order signed amphichiral diffeomorphisms, together with
  `unknot` amphichirality witnesses.
* `PaperLib.KnotTheory.linkingNumber_eq_zero_of_sign_eq`: linking-number parity obstruction.
* `PaperLib.KnotTheory.not_isFoxMilnorLaurent_trefoilAlexanderLaurent`,
  `PaperLib.KnotTheory.not_isFoxMilnorLaurent_figureEightAlexanderLaurent`,
  `PaperLib.KnotTheory.isFoxMilnorLaurent_trefoilSq_mul_iff`: Fox–Milnor determinant-square
  obstructions and trefoil-square cancellation.

## References

* A. Kawauchi, *A Survey of Knot Theory*, Birkhäuser, 1996, `doi:10.1007/978-3-0348-9227-8`,
  ISBN 3-7643-5124-1.
* R. Hartley, *Invertible amphicheiral knots*, Math. Ann. **252** (1980), 103–109,
  `doi:10.1007/bf01420117`.
* R. Hartley and A. Kawauchi, *Polynomials of amphicheiral knots*, Math. Ann. **243** (1979),
  63–70, `doi:10.1007/bf01420207`.
* G. Burde and H. Zieschang, *Knots*, 2nd ed., Walter de Gruyter, 2003,
  `doi:10.1515/9783110198034`, ISBN 3-11-017005-1.
* D. Eisenbud and W. D. Neumann, *Three-Dimensional Link Theory and Invariants of Plane Curve
  Singularities*, Annals of Mathematics Studies **110**, Princeton Univ. Press, 1986,
  `doi:10.1515/9781400881925`, ISBN 0-691-08381-9.
* R. H. Fox and J. W. Milnor, *Singularities of 2-spheres in 4-space and cobordism of knots*,
  Osaka J. Math. **3** (1966), 257–267, `doi:10.18910/7307`.
* W. B. R. Lickorish, *An Introduction to Knot Theory*, Graduate Texts in Mathematics **175**,
  Springer-Verlag, New York, 1997, `doi:10.1007/978-1-4612-0691-0`, ISBN 0-387-98254-X.
-/

public section

noncomputable section

open Metric Module Set Function TauCeti
open scoped Manifold ContDiff ComplexConjugate

namespace PaperLib.KnotTheory

attribute [local instance] finrank_euclideanSpace_fin_succ_fact finrank_real_complex_fact'

local notation "S³" => sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
local notation "DiffS³" => Diff (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞

/-! ### 1. Orientation-reversing diffeomorphisms of `S³` -/

section SphereOrientationDiff

/-- A `C^∞` self-diffeomorphism of `S³` is **orientation-preserving** if it preserves the
outward-normal orientation of `S³` everywhere. -/
@[expose] def IsOrientationPreservingSphereDiff (f : DiffS³) : Prop :=
  ∀ x : S³, Manifold.Orientation.IsOrientationPreservingAt
    ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation).sphereOrientation
    ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation).sphereOrientation f x

@[grind =] theorem isOrientationPreservingSphereDiff_iff (f : DiffS³) :
    IsOrientationPreservingSphereDiff f ↔
      ∀ x : S³, Manifold.Orientation.IsOrientationPreservingAt
        ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation).sphereOrientation
        ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation).sphereOrientation f x :=
  Iff.rfl

/-- A `C^∞` self-diffeomorphism of `S³` is **orientation-reversing** if it reverses the
outward-normal orientation of `S³` everywhere. -/
@[expose] def IsOrientationReversingSphereDiff (f : DiffS³) : Prop :=
  ∀ x : S³, Manifold.Orientation.IsOrientationReversingAt
    ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation).sphereOrientation
    ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation).sphereOrientation f x

@[grind =] theorem isOrientationReversingSphereDiff_iff (f : DiffS³) :
    IsOrientationReversingSphereDiff f ↔
      ∀ x : S³, Manifold.Orientation.IsOrientationReversingAt
        ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation).sphereOrientation
        ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation).sphereOrientation f x :=
  Iff.rfl

private abbrev stdS3Orient : Manifold.Orientation (𝓡 3) S³ (Fin 3) :=
  ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation).sphereOrientation

/-- The identity diffeomorphism of `S³` preserves orientation. -/
@[simp] theorem isOrientationPreservingSphereDiff_one :
    IsOrientationPreservingSphereDiff (1 : DiffS³) :=
  fun x ↦ Manifold.Orientation.isOrientationPreservingAt_id stdS3Orient x

/-- The identity diffeomorphism of `S³` does not reverse orientation. -/
@[simp] theorem not_isOrientationReversingSphereDiff_one :
    ¬ IsOrientationReversingSphereDiff (1 : DiffS³) := fun h ↦
  let x₀ : S³ := ⟨EuclideanSpace.single 0 1, by simp⟩
  Manifold.Orientation.not_isOrientationPreservingAt_and_isOrientationReversingAt
    stdS3Orient stdS3Orient _ x₀ ⟨isOrientationPreservingSphereDiff_one x₀, h x₀⟩

/-- An orientation-reversing diffeomorphism of `S³` is not orientation-preserving. -/
theorem IsOrientationReversingSphereDiff.not_preserving {f : DiffS³}
    (hf : IsOrientationReversingSphereDiff f) : ¬ IsOrientationPreservingSphereDiff f := fun hp ↦
  let x₀ : S³ := ⟨EuclideanSpace.single 0 1, by simp⟩
  Manifold.Orientation.not_isOrientationPreservingAt_and_isOrientationReversingAt
    stdS3Orient stdS3Orient f x₀ ⟨hp x₀, hf x₀⟩

/-- An orientation-preserving diffeomorphism of `S³` is not orientation-reversing. -/
theorem IsOrientationPreservingSphereDiff.not_reversing {f : DiffS³}
    (hf : IsOrientationPreservingSphereDiff f) : ¬ IsOrientationReversingSphereDiff f :=
  fun hr ↦ hr.not_preserving hf

/-- Composition of orientation-preserving diffeomorphisms of `S³` preserves orientation. -/
theorem IsOrientationPreservingSphereDiff.mul {f g : DiffS³}
    (hf : IsOrientationPreservingSphereDiff f) (hg : IsOrientationPreservingSphereDiff g) :
    IsOrientationPreservingSphereDiff (f * g) := fun x ↦ (hf (g x)).comp (hg x)

/-- Composition of two orientation-reversing diffeomorphisms of `S³` preserves orientation. -/
theorem IsOrientationReversingSphereDiff.mul_reversing {f g : DiffS³}
    (hf : IsOrientationReversingSphereDiff f) (hg : IsOrientationReversingSphereDiff g) :
    IsOrientationPreservingSphereDiff (f * g) := fun x ↦ (hf (g x)).comp (hg x)

/-- Composing an orientation-preserving map with an orientation-reversing one reverses
orientation. -/
theorem IsOrientationPreservingSphereDiff.mul_reversing {f g : DiffS³}
    (hf : IsOrientationPreservingSphereDiff f) (hg : IsOrientationReversingSphereDiff g) :
    IsOrientationReversingSphereDiff (f * g) := fun x ↦ (hf (g x)).comp_reversing (hg x)

/-- Composing an orientation-reversing map with an orientation-preserving one reverses
orientation. -/
theorem IsOrientationReversingSphereDiff.mul_preserving {f g : DiffS³}
    (hf : IsOrientationReversingSphereDiff f) (hg : IsOrientationPreservingSphereDiff g) :
    IsOrientationReversingSphereDiff (f * g) := fun x ↦ (hf (g x)).comp_preserving (hg x)

/-- The inverse of an orientation-preserving diffeomorphism of `S³` preserves orientation. -/
theorem IsOrientationPreservingSphereDiff.inv {f : DiffS³}
    (hf : IsOrientationPreservingSphereDiff f) : IsOrientationPreservingSphereDiff f⁻¹ :=
  fun y ↦ (hf (f.symm y)).diffeomorph_symm (by simp)

/-- The inverse of an orientation-reversing diffeomorphism of `S³` reverses orientation. -/
theorem IsOrientationReversingSphereDiff.inv {f : DiffS³}
    (hf : IsOrientationReversingSphereDiff f) : IsOrientationReversingSphereDiff f⁻¹ := fun y ↦
  (Manifold.Orientation.isOrientationPreservingAt_neg_left _ _ _ _).1 <|
    ((Manifold.Orientation.isOrientationPreservingAt_neg_right _ _ _ _).2
      (hf (f.symm y))).diffeomorph_symm (by simp)

@[simp] theorem isOrientationPreservingSphereDiff_inv_iff {f : DiffS³} :
    IsOrientationPreservingSphereDiff f⁻¹ ↔ IsOrientationPreservingSphereDiff f :=
  ⟨fun h ↦ by simpa using h.inv, IsOrientationPreservingSphereDiff.inv⟩

@[simp] theorem isOrientationReversingSphereDiff_inv_iff {f : DiffS³} :
    IsOrientationReversingSphereDiff f⁻¹ ↔ IsOrientationReversingSphereDiff f :=
  ⟨fun h ↦ by simpa using h.inv, IsOrientationReversingSphereDiff.inv⟩

/-- Any natural power of an orientation-preserving diffeomorphism of `S³` preserves
orientation. -/
theorem IsOrientationPreservingSphereDiff.pow {f : DiffS³}
    (hf : IsOrientationPreservingSphereDiff f) (k : ℕ) :
    IsOrientationPreservingSphereDiff (f ^ k) := by
  induction k with | zero => simp | succ k ih => rw [pow_succ]; exact ih.mul hf

/-- Every even power of an orientation-reversing diffeomorphism of `S³` preserves orientation. -/
theorem IsOrientationReversingSphereDiff.pow_even {f : DiffS³}
    (hf : IsOrientationReversingSphereDiff f) (k : ℕ) :
    IsOrientationPreservingSphereDiff (f ^ (2 * k)) := by
  rw [pow_mul]; exact (by rw [sq]; exact hf.mul_reversing hf :
    IsOrientationPreservingSphereDiff (f ^ 2)).pow k

/-- Every odd power of an orientation-reversing diffeomorphism of `S³` reverses orientation. -/
theorem IsOrientationReversingSphereDiff.pow_odd {f : DiffS³}
    (hf : IsOrientationReversingSphereDiff f) (k : ℕ) :
    IsOrientationReversingSphereDiff (f ^ (2 * k + 1)) := by
  rw [pow_succ]; exact (hf.pow_even k).mul_reversing hf

/-- An odd power `f ^ d` of an orientation-reversing diffeomorphism of `S³` reverses
orientation. -/
theorem IsOrientationReversingSphereDiff.pow_of_odd {f : DiffS³}
    (hf : IsOrientationReversingSphereDiff f) {d : ℕ} (hd : Odd d) :
    IsOrientationReversingSphereDiff (f ^ d) := by obtain ⟨k, rfl⟩ := hd; exact hf.pow_odd k

private theorem volumeForm_comp_linearEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} [Fact (finrank ℝ E = n + 1)]
    (o : Orientation ℝ E (Fin (n + 1))) (e : E ≃ₗ[ℝ] E) (v : Fin (n + 1) → E) :
    o.volumeForm (e ∘ v) = (e : E →ₗ[ℝ] E).det * o.volumeForm v := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  let b := ((stdOrthonormalBasis ℝ E).reindex (finCongr Fact.out)).adjustToOrientation o
  rw [o.volumeForm_robust b (OrthonormalBasis.orientation_adjustToOrientation _ _)]
  exact b.toBasis.det_comp (e : E →ₗ[ℝ] E) v

private theorem mpullback_unitSphereDiffeomorph_sphereVolumeForm
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 4)) (Fin 4))
    (e : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (u : S³) (v : Fin 3 → TangentSpace (𝓡 3) u) :
    o.sphereVolumeForm.1 (e.unitSphereDiffeomorph (n := 3) (k := 3) ∞ u) (fun i ↦
        mfderiv (𝓡 3) (𝓡 3) (e.unitSphereDiffeomorph (n := 3) (k := 3) ∞) u (v i)) =
      (e : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)).det *
        o.sphereVolumeForm.1 u v := by
  let φ := e.unitSphereDiffeomorph (n := 3) (k := 3) ∞
  have hfun : ⇑φ = e.unitSphereEquiv := funext fun y ↦ Subtype.ext <|
    (e.coe_unitSphereDiffeomorph_apply (n := 3) (k := 3) y).trans
      (e.coe_unitSphereEquiv_apply y).symm
  rw [Orientation.sphereVolumeForm_apply, Orientation.sphereVolumeForm_apply]
  have hcons :
      (Fin.cons ((φ u : S³) : EuclideanSpace ℝ (Fin 4)) fun i ↦
        mvfderiv (𝓡 3) ((↑) : S³ → EuclideanSpace ℝ (Fin 4)) (φ u)
          (mfderiv (𝓡 3) (𝓡 3) φ u (v i))) =
      e.toLinearEquiv ∘ Fin.cons (u : EuclideanSpace ℝ (Fin 4))
        (fun i ↦ mvfderiv (𝓡 3) ((↑) : S³ → EuclideanSpace ℝ (Fin 4)) u (v i)) := by
    funext i; refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [φ, Fin.cons_zero, Function.comp_apply, LinearIsometryEquiv.coe_toLinearEquiv,
        LinearIsometryEquiv.coe_unitSphereDiffeomorph_apply]
    · simp only [Fin.cons_succ, Function.comp_apply, LinearIsometryEquiv.coe_toLinearEquiv]
      rw [hfun]; exact e.mvfderiv_coe_sphere_unitSphereEquiv (n := 3) (k := 3) u (v j)
  rw [hcons, volumeForm_comp_linearEquiv]; rfl

private theorem unitSphereDiffeomorph_orient_iff
    (e : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) (u : S³) :
    let o := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation
    let φ := e.unitSphereDiffeomorph (n := 3) (k := 3) ∞
    let det := (e : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)).det
    let b : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) u) :=
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    let V := o.sphereVolumeForm.1 u ⇑b
    (Manifold.Orientation.IsOrientationPreservingAt o.sphereOrientation o.sphereOrientation φ u ↔
      (0 < V ↔ 0 < det * V)) ∧
    (Manifold.Orientation.IsOrientationReversingAt o.sphereOrientation o.sphereOrientation φ u ↔
      (0 < V ↔ det * V < 0)) := by
  intro o φ det b V
  let D := φ.mfderivToContinuousLinearEquiv (by simp) u
  have hD : (D : TangentSpace (𝓡 3) u →L[ℝ] TangentSpace (𝓡 3) (φ u)) =
      mfderiv (𝓡 3) (𝓡 3) φ u := φ.mfderivToContinuousLinearEquiv_coe (by simp)
  have hbb' : ∀ i, mfderiv (𝓡 3) (𝓡 3) φ u (b i) = (b.map D.toLinearEquiv) i :=
    fun i ↦ by simp [← hD]
  have hvol : o.sphereVolumeForm.1 (φ u) ⇑(b.map D.toLinearEquiv) = det * V := by
    rw [show ⇑(b.map D.toLinearEquiv) = fun i ↦ mfderiv (𝓡 3) (𝓡 3) φ u (b i) from
      funext fun i ↦ (hbb' i).symm]
    exact mpullback_unitSphereDiffeomorph_sphereVolumeForm o e u b
  refine ⟨?_, ?_⟩
  · rw [Manifold.Orientation.isOrientationPreservingAt_iff_of_basis b (b.map D.toLinearEquiv) hbb',
      o.orientation_eq_orientationAt_sphereOrientation_iff,
      o.orientation_eq_orientationAt_sphereOrientation_iff,
      ← o.sphereVolumeForm_apply (n := 3) u ⇑b,
      ← o.sphereVolumeForm_apply (n := 3) (φ u) ⇑(b.map D.toLinearEquiv), hvol]
  · rw [Manifold.Orientation.isOrientationReversingAt_iff_of_basis b (b.map D.toLinearEquiv) hbb',
      o.orientation_eq_orientationAt_sphereOrientation_iff,
      o.orientation_eq_neg_orientationAt_sphereOrientation_iff,
      ← o.sphereVolumeForm_apply (n := 3) u ⇑b,
      ← o.sphereVolumeForm_apply (n := 3) (φ u) ⇑(b.map D.toLinearEquiv), hvol]

/-- A linear isometry of `ℝ⁴` with negative determinant induces an orientation-reversing
diffeomorphism of `S³`. -/
theorem isOrientationReversingSphereDiff_of_unitSphereDiffeomorph_det_neg
    (e : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (he : (e : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)).det < 0) :
    IsOrientationReversingSphereDiff (e.unitSphereDiffeomorph (n := 3) (k := 3) ∞) := fun u ↦
  (unitSphereDiffeomorph_orient_iff e u).2.2 (by
    constructor
    · intro hV; exact mul_neg_of_neg_of_pos he hV
    · intro hprod; exact pos_of_mul_neg_right hprod he.le)

/-- A linear isometry of `ℝ⁴` with positive determinant induces an orientation-preserving
diffeomorphism of `S³`. -/
theorem isOrientationPreservingSphereDiff_of_unitSphereDiffeomorph_det_pos
    (e : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (he : 0 < (e : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)).det) :
    IsOrientationPreservingSphereDiff
      (e.unitSphereDiffeomorph (n := 3) (k := 3) ∞) := fun u ↦
  (unitSphereDiffeomorph_orient_iff e u).1.2 (mul_pos_iff_of_pos_left he).symm

/-- Diagonal sign reflection on `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def diagSignIsometry {n : ℕ} (ε : Fin n → ℤˣ) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 fun i ↦ (ε i : ℝ) * x i
  invFun x := WithLp.toLp 2 fun i ↦ (ε i : ℝ) * x i
  left_inv x := by ext i; rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
  right_inv x := by ext i; rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
  map_add' x y := by ext i; simp [mul_add]
  map_smul' r x := by ext i; simp; ring
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]

@[simp] theorem diagSignIsometry_apply {n : ℕ} (ε : Fin n → ℤˣ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (diagSignIsometry ε x) i = (ε i : ℝ) * x i := rfl

@[simp] theorem det_diagSignIsometry {n : ℕ} (ε : Fin n → ℤˣ) :
    (diagSignIsometry ε : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).det =
      ∏ i : Fin n, (ε i : ℝ) := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hmat : LinearMap.toMatrix b b
      (diagSignIsometry ε : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      Matrix.diagonal fun i ↦ (ε i : ℝ) := by
    ext i j; simp only [b, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply, Matrix.diagonal_apply]
    by_cases hij : i = j <;> simp [hij, EuclideanSpace.single]
  rw [← LinearMap.det_toMatrix b, hmat, Matrix.det_diagonal]

private theorem unitSphereDiffeomorph_diagSignIsometry_sq (ε : Fin 4 → ℤˣ) :
    ((diagSignIsometry ε).unitSphereDiffeomorph (n := 3) (k := 3) ∞) ^ 2 = 1 := by
  rw [sq]; refine _root_.Diffeomorph.ext fun x ↦ Subtype.ext <| by
    simp only [Diffeomorph.mul_apply, Diffeomorph.one_apply,
      LinearIsometryEquiv.coe_unitSphereDiffeomorph_apply]
    ext i; rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]

private theorem diagSignSphereDiff_complexProd (ε : Fin 4 → ℤˣ) (z₁ z₂ : ℂ)
    (w : WithLp 2 (ℂ × ℂ))
    (h : WithLp.toLp 2 (z₁, z₂) ∈ sphere (0 : WithLp 2 (ℂ × ℂ)) 1)
    (hw : ∀ i : Fin 4, (complexProdToEuclideanFour w) i =
      (ε i : ℝ) * (complexProdToEuclideanFour (WithLp.toLp 2 (z₁, z₂))) i) :
    complexProdToEuclideanFour.symm
      (((diagSignIsometry ε).unitSphereDiffeomorph (n := 3) (k := 3) ∞)
        ⟨complexProdToEuclideanFour (WithLp.toLp 2 (z₁, z₂)),
          by simpa only [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map] using
            mem_sphere_zero_iff_norm.1 h⟩) = w := by
  rw [LinearIsometryEquiv.symm_apply_eq]; ext i
  simpa [LinearIsometryEquiv.coe_unitSphereDiffeomorph_apply] using (hw i).symm

/-- Reflection `(z₁, z₂) ↦ (conj z₁, z₂)` on `S³` fixing `{x₁ = 0} ≅ S²`. -/
@[expose] def reflectionCoordOneDiff : DiffS³ :=
  (diagSignIsometry ![1, -1, 1, 1]).unitSphereDiffeomorph (n := 3) (k := 3) ∞

@[simp] theorem coe_reflectionCoordOneDiff_apply (x : S³) (i : Fin 4) :
    (reflectionCoordOneDiff x : EuclideanSpace ℝ (Fin 4)) i =
      (![(1 : ℤˣ), -1, 1, 1] i : ℝ) * (x : EuclideanSpace ℝ (Fin 4)) i := by
  rw [reflectionCoordOneDiff, LinearIsometryEquiv.coe_unitSphereDiffeomorph_apply]; rfl

/-- `reflectionCoordOneDiff` is an involution on `S³`. -/
theorem reflectionCoordOneDiff_sq : reflectionCoordOneDiff ^ 2 = 1 :=
  unitSphereDiffeomorph_diagSignIsometry_sq ![1, -1, 1, 1]

/-- `reflectionCoordOneDiff` reverses the outward-normal orientation of `S³`. -/
theorem isOrientationReversingSphereDiff_reflectionCoordOneDiff :
    IsOrientationReversingSphereDiff reflectionCoordOneDiff :=
  isOrientationReversingSphereDiff_of_unitSphereDiffeomorph_det_neg _
    (by rw [det_diagSignIsometry, Fin.prod_univ_four]; norm_num)

/-- In `ℂ × ℂ`, `reflectionCoordOneDiff` sends `(z₁, z₂)` to `(conj z₁, z₂)`. -/
theorem reflectionCoordOneDiff_complexProd (z₁ z₂ : ℂ)
    (h : WithLp.toLp 2 (z₁, z₂) ∈ sphere (0 : WithLp 2 (ℂ × ℂ)) 1) :
    complexProdToEuclideanFour.symm (reflectionCoordOneDiff
      ⟨complexProdToEuclideanFour (WithLp.toLp 2 (z₁, z₂)),
        by simpa only [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map] using
          mem_sphere_zero_iff_norm.1 h⟩) = WithLp.toLp 2 (conj z₁, z₂) :=
  diagSignSphereDiff_complexProd ![1, -1, 1, 1] z₁ z₂ _ h fun i ↦ by fin_cases i <;> simp

/-- `reflectionCoordOneDiff` fixes precisely the equator `{x₁ = 0} ≅ S²`. -/
theorem reflectionCoordOneDiff_fix_iff (x : S³) :
    reflectionCoordOneDiff x = x ↔ (x : EuclideanSpace ℝ (Fin 4)) 1 = 0 := by
  refine ⟨fun h ↦ ?_, fun hx1 ↦ Subtype.ext <| by ext i; fin_cases i <;> simp [hx1]⟩
  have h1 := congrArg (fun y : S³ ↦ (y : EuclideanSpace ℝ (Fin 4)) 1) h
  simp only [coe_reflectionCoordOneDiff_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
    Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at h1
  linarith

/-- `reflectionCoordOneDiff` maps `unknot` onto itself with reversed orientation. -/
theorem reflectionCoordOneDiff_unknot (z : Circle) :
    reflectionCoordOneDiff (unknot z) = unknot (circleReflection z) := by
  refine Subtype.ext ?_; ext i; fin_cases i <;> simp [coe_unknot_apply, EuclideanSpace.single]

/-- Involution `(z₁, z₂) ↦ (conj z₁, -z₂)` on `S³` fixing ONLY `{(±1, 0)} ≅ S⁰`. -/
@[expose] def pointFixedInvolutionDiff : DiffS³ :=
  (diagSignIsometry ![1, -1, -1, -1]).unitSphereDiffeomorph (n := 3) (k := 3) ∞

@[simp] theorem coe_pointFixedInvolutionDiff_apply (x : S³) (i : Fin 4) :
    (pointFixedInvolutionDiff x : EuclideanSpace ℝ (Fin 4)) i =
      (![(1 : ℤˣ), -1, -1, -1] i : ℝ) * (x : EuclideanSpace ℝ (Fin 4)) i := by
  rw [pointFixedInvolutionDiff, LinearIsometryEquiv.coe_unitSphereDiffeomorph_apply]; rfl

/-- `pointFixedInvolutionDiff` is an involution on `S³`. -/
theorem pointFixedInvolutionDiff_sq : pointFixedInvolutionDiff ^ 2 = 1 :=
  unitSphereDiffeomorph_diagSignIsometry_sq ![1, -1, -1, -1]

/-- `pointFixedInvolutionDiff` reverses the outward-normal orientation of `S³`. -/
theorem isOrientationReversingSphereDiff_pointFixedInvolutionDiff :
    IsOrientationReversingSphereDiff pointFixedInvolutionDiff :=
  isOrientationReversingSphereDiff_of_unitSphereDiffeomorph_det_neg _
    (by rw [det_diagSignIsometry, Fin.prod_univ_four]; norm_num)

/-- In `ℂ × ℂ`, `pointFixedInvolutionDiff` sends `(z₁, z₂)` to `(conj z₁, -z₂)`. -/
theorem pointFixedInvolutionDiff_complexProd (z₁ z₂ : ℂ)
    (h : WithLp.toLp 2 (z₁, z₂) ∈ sphere (0 : WithLp 2 (ℂ × ℂ)) 1) :
    complexProdToEuclideanFour.symm (pointFixedInvolutionDiff
      ⟨complexProdToEuclideanFour (WithLp.toLp 2 (z₁, z₂)),
        by simpa only [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map] using
          mem_sphere_zero_iff_norm.1 h⟩) = WithLp.toLp 2 (conj z₁, -z₂) :=
  diagSignSphereDiff_complexProd ![1, -1, -1, -1] z₁ z₂ _ h fun i ↦ by fin_cases i <;> simp

/-- The fixed-point set of `pointFixedInvolutionDiff` on `S³` is `{±e₀} ≅ S⁰`. -/
theorem pointFixedInvolutionDiff_fix_iff (x : S³) :
    pointFixedInvolutionDiff x = x ↔
      (x : EuclideanSpace ℝ (Fin 4)) = EuclideanSpace.single 0 (1 : ℝ) ∨
        (x : EuclideanSpace ℝ (Fin 4)) = -EuclideanSpace.single 0 (1 : ℝ) := by
  constructor
  · intro h
    have hx : ∀ i : Fin 4, i ≠ 0 → (x : EuclideanSpace ℝ (Fin 4)) i = 0 := fun i hi ↦ by
      have hi' := congrArg (fun y : S³ ↦ (y : EuclideanSpace ℝ (Fin 4)) i) h
      fin_cases i; · exact absurd rfl hi
      all_goals exact eq_zero_of_neg_eq (by simpa using hi')
    have hxnorm : ‖(x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by
      rw [mem_sphere_zero_iff_norm.1 x.2, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hxnorm
    simp only [Fin.sum_univ_four, hx 1 (by decide), hx 2 (by decide), hx 3 (by decide),
      zero_pow two_ne_zero, add_zero, Real.norm_eq_abs, sq_abs] at hxnorm
    rcases sq_eq_one_iff.1 hxnorm with h0 | h0
    · left; ext i; fin_cases i <;>
        simp [h0, hx 1 (by decide), hx 2 (by decide), hx 3 (by decide), EuclideanSpace.single]
    · right; ext i; fin_cases i <;>
        simp [h0, hx 1 (by decide), hx 2 (by decide), hx 3 (by decide), EuclideanSpace.single]
  · rintro (hx | hx) <;> refine Subtype.ext ?_ <;> ext i <;>
      fin_cases i <;> simp [hx, EuclideanSpace.single]

/-- `pointFixedInvolutionDiff` maps `unknot` onto itself with reversed orientation. -/
theorem pointFixedInvolutionDiff_unknot (z : Circle) :
    pointFixedInvolutionDiff (unknot z) = unknot (circleReflection z) := by
  refine Subtype.ext ?_; ext i; fin_cases i <;> simp [coe_unknot_apply, EuclideanSpace.single]

/-- Involution `(z₁, z₂) ↦ (z₁, conj z₂)` on `S³` fixing `unknot` pointwise. -/
@[expose] def mirrorSphereDiff : DiffS³ :=
  (diagSignIsometry ![1, 1, 1, -1]).unitSphereDiffeomorph (n := 3) (k := 3) ∞

@[simp] theorem coe_mirrorSphereDiff_apply (x : S³) (i : Fin 4) :
    (mirrorSphereDiff x : EuclideanSpace ℝ (Fin 4)) i =
      (![(1 : ℤˣ), 1, 1, -1] i : ℝ) * (x : EuclideanSpace ℝ (Fin 4)) i := by
  rw [mirrorSphereDiff, LinearIsometryEquiv.coe_unitSphereDiffeomorph_apply]; rfl

/-- `mirrorSphereDiff` is an involution on `S³`. -/
theorem mirrorSphereDiff_sq : mirrorSphereDiff ^ 2 = 1 :=
  unitSphereDiffeomorph_diagSignIsometry_sq ![1, 1, 1, -1]

/-- `mirrorSphereDiff` reverses the outward-normal orientation of `S³`. -/
theorem isOrientationReversingSphereDiff_mirrorSphereDiff :
    IsOrientationReversingSphereDiff mirrorSphereDiff :=
  isOrientationReversingSphereDiff_of_unitSphereDiffeomorph_det_neg _
    (by rw [det_diagSignIsometry, Fin.prod_univ_four]; norm_num)

/-- In `ℂ × ℂ`, `mirrorSphereDiff` sends `(z₁, z₂)` to `(z₁, conj z₂)`. -/
theorem mirrorSphereDiff_complexProd (z₁ z₂ : ℂ)
    (h : WithLp.toLp 2 (z₁, z₂) ∈ sphere (0 : WithLp 2 (ℂ × ℂ)) 1) :
    complexProdToEuclideanFour.symm (mirrorSphereDiff
      ⟨complexProdToEuclideanFour (WithLp.toLp 2 (z₁, z₂)),
        by simpa only [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map] using
          mem_sphere_zero_iff_norm.1 h⟩) = WithLp.toLp 2 (z₁, conj z₂) :=
  diagSignSphereDiff_complexProd ![1, 1, 1, -1] z₁ z₂ _ h fun i ↦ by fin_cases i <;> simp

@[simp] theorem mirrorSphereDiff_unknot (z : Circle) : mirrorSphereDiff (unknot z) = unknot z := by
  refine Subtype.ext ?_; ext i; fin_cases i <;> simp [coe_unknot_apply, EuclideanSpace.single]

/-- Non-vacuity witness: `Diff(S³)` contains both orientation-reversing and
non-orientation-reversing diffeomorphisms. -/
theorem exists_isOrientationReversingSphereDiff_and_not :
    (∃ f : DiffS³, IsOrientationReversingSphereDiff f) ∧
    (∃ f : DiffS³, ¬ IsOrientationReversingSphereDiff f) :=
  ⟨⟨reflectionCoordOneDiff, isOrientationReversingSphereDiff_reflectionCoordOneDiff⟩,
    ⟨1, not_isOrientationReversingSphereDiff_one⟩⟩

end SphereOrientationDiff

/-! ### 2. Amphichiral, `(p, q)`-amphichiral, strongly and weakly amphichiral links and knots -/

section AmphichiralLinks

private theorem isOrientationPreservingCircleDiffeomorph_pow
    {σ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle}
    (hσ : IsOrientationPreservingCircleDiffeomorph σ) (k : ℕ) :
    IsOrientationPreservingCircleDiffeomorph (σ ^ k) := by
  induction k with | zero => exact isOrientationPreservingCircleDiffeomorph_refl | succ k ih =>
    rw [pow_succ]; exact hσ.trans ih

private theorem isOrientationPreservingCircleDiffeomorph_conj_circleReflection
    {σ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle}
    (hσ : IsOrientationPreservingCircleDiffeomorph σ) :
    IsOrientationPreservingCircleDiffeomorph
      (circleReflection.trans (σ.trans circleReflection)) := by
  rw [isOrientationPreservingCircleDiffeomorph_iff] at hσ ⊢
  obtain ⟨F, hF, hFexp, hFpos⟩ := hσ
  refine ⟨fun t ↦ -F (-t), contDiff_neg.comp (hF.comp contDiff_neg),
    fun t ↦ by simp [Circle.exp_neg, hFexp (-t)], fun t ↦ ⟨?_, ?_⟩⟩
  · have hper := (hFpos (-t - 2 * Real.pi)).1
    rw [show -t - 2 * Real.pi + 2 * Real.pi = -t by ring] at hper
    dsimp only; rw [show -(t + 2 * Real.pi) = -t - 2 * Real.pi by ring]; linarith
  · have hd : HasDerivAt (fun s : ℝ ↦ -F (-s)) (-(deriv F (-t) * (-1))) t :=
      (((hF.differentiable (by simp)) (-t)).hasDerivAt.comp t (hasDerivAt_neg t)).neg
    rw [hd.deriv]; linarith [(hFpos (-t)).2]

private theorem isOrientationPreservingCircleDiffeomorph_reversing_pow_odd
    {σ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle}
    (hσ : IsOrientationPreservingCircleDiffeomorph (σ.trans circleReflection)) (k : ℕ) :
    IsOrientationPreservingCircleDiffeomorph ((σ ^ (2 * k + 1)).trans circleReflection) := by
  have hsq : IsOrientationPreservingCircleDiffeomorph (σ ^ 2) := by
    have heq : σ ^ 2 = (σ.trans circleReflection).trans
        (circleReflection.trans ((σ.trans circleReflection).trans circleReflection)) :=
      _root_.Diffeomorph.ext fun z ↦ by simp [sq]
    rw [heq]; exact hσ.trans (isOrientationPreservingCircleDiffeomorph_conj_circleReflection hσ)
  rw [show (σ ^ (2 * k + 1)).trans circleReflection =
      (σ ^ (2 * k)).trans (σ.trans circleReflection) from
    _root_.Diffeomorph.ext fun z ↦ by simp [pow_succ'], pow_mul]
  exact (isOrientationPreservingCircleDiffeomorph_pow hsq k).trans hσ

section SignedDefs

variable {n : ℕ} (L : SmoothLinkEmbedding (𝓡 3) S³ n) (ε : Fin n → ℤˣ) (f : DiffS³)

/-- Orientation-reversing `C^∞` diffeomorphism `f` of `S³` sending each component `L i` to itself
with orientation sign `ε i ∈ {±1}`. -/
@[expose] def IsSignedAmphichiralMap : Prop :=
  IsOrientationReversingSphereDiff f ∧
    ∀ i : Fin n, ∃ σ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle,
      (∀ z : Circle, f (L i z) = L i (σ z)) ∧
      (ε i = 1 → IsOrientationPreservingCircleDiffeomorph σ) ∧
      (ε i = -1 → IsOrientationPreservingCircleDiffeomorph (σ.trans circleReflection))

@[grind =] theorem isSignedAmphichiralMap_iff :
    IsSignedAmphichiralMap L ε f ↔
      IsOrientationReversingSphereDiff f ∧
        ∀ i : Fin n, ∃ σ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle,
          (∀ z : Circle, f (L i z) = L i (σ z)) ∧
          (ε i = 1 → IsOrientationPreservingCircleDiffeomorph σ) ∧
          (ε i = -1 → IsOrientationPreservingCircleDiffeomorph (σ.trans circleReflection)) :=
  Iff.rfl

/-- `L` is `ε`-signed amphichiral if some orientation-reversing diffeomorphism realizes `ε`. -/
@[expose] def IsSignedAmphichiral : Prop := ∃ f : DiffS³, IsSignedAmphichiralMap L ε f

/-- `L` is strongly `ε`-signed amphichiral if an orientation-reversing involution realizes `ε`. -/
@[expose] def IsStronglySignedAmphichiral : Prop :=
  ∃ f : DiffS³, IsSignedAmphichiralMap L ε f ∧ f ^ 2 = 1

/-- `L` is weakly `ε`-signed amphichiral if it is `ε`-signed amphichiral but not strongly. -/
@[expose] def IsWeaklySignedAmphichiral : Prop :=
  IsSignedAmphichiral L ε ∧ ¬ IsStronglySignedAmphichiral L ε

/-- Strong `ε`-signed amphichirality implies `ε`-signed amphichirality. -/
theorem IsStronglySignedAmphichiral.isSignedAmphichiral {L : SmoothLinkEmbedding (𝓡 3) S³ n}
    {ε : Fin n → ℤˣ} (h : IsStronglySignedAmphichiral L ε) : IsSignedAmphichiral L ε :=
  let ⟨f, hf, _⟩ := h; ⟨f, hf⟩

/-- `f` realizes negative amphichirality on `L` (reverses every component). -/
@[expose] def IsNegativeAmphichiralMap : Prop := IsSignedAmphichiralMap L (fun _ ↦ -1) f

/-- `L` is negatively amphichiral. -/
@[expose] def IsNegativeAmphichiral : Prop := IsSignedAmphichiral L (fun _ ↦ -1)

/-- `L` is strongly negatively amphichiral. -/
@[expose] def IsStronglyNegativeAmphichiral : Prop := IsStronglySignedAmphichiral L (fun _ ↦ -1)

/-- `L` is weakly negatively amphichiral. -/
@[expose] def IsWeaklyNegativeAmphichiral : Prop := IsWeaklySignedAmphichiral L (fun _ ↦ -1)

@[grind =] theorem isNegativeAmphichiralMap_iff :
    IsNegativeAmphichiralMap L f ↔
      IsOrientationReversingSphereDiff f ∧
        ∀ i : Fin n, ∃ σ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle,
          (∀ z : Circle, f (L i z) = L i (σ z)) ∧
          IsOrientationPreservingCircleDiffeomorph (σ.trans circleReflection) := by
  simp [IsNegativeAmphichiralMap, isSignedAmphichiralMap_iff]

/-- `f` realizes positive amphichirality on `L` (preserves every component). -/
@[expose] def IsPositiveAmphichiralMap : Prop := IsSignedAmphichiralMap L (fun _ ↦ 1) f

/-- `L` is positively amphichiral. -/
@[expose] def IsPositiveAmphichiral : Prop := IsSignedAmphichiral L (fun _ ↦ 1)

/-- `L` is strongly positively amphichiral. -/
@[expose] def IsStronglyPositiveAmphichiral : Prop := IsStronglySignedAmphichiral L (fun _ ↦ 1)

/-- `L` is weakly positively amphichiral. -/
@[expose] def IsWeaklyPositiveAmphichiral : Prop := IsWeaklySignedAmphichiral L (fun _ ↦ 1)

@[grind =] theorem isPositiveAmphichiralMap_iff :
    IsPositiveAmphichiralMap L f ↔
      IsOrientationReversingSphereDiff f ∧
        ∀ i : Fin n, ∃ σ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle,
          (∀ z : Circle, f (L i z) = L i (σ z)) ∧
          IsOrientationPreservingCircleDiffeomorph σ := by
  simp [IsPositiveAmphichiralMap, isSignedAmphichiralMap_iff]

end SignedDefs

/-- Sign assignment `-1` on the first `p` components and `+1` on the remaining `q` components. -/
@[expose] def pqSign (p q : ℕ) : Fin (p + q) → ℤˣ :=
  Fin.addCases (fun _ ↦ -1) (fun _ ↦ 1)

@[simp] theorem pqSign_castAdd (p q : ℕ) (i : Fin p) : pqSign p q (Fin.castAdd q i) = -1 := by
  simp [pqSign]

@[simp] theorem pqSign_natAdd (p q : ℕ) (j : Fin q) : pqSign p q (Fin.natAdd p j) = 1 := by
  simp [pqSign]

section PQDefs

variable (p q : ℕ) (L : SmoothLinkEmbedding (𝓡 3) S³ (p + q)) (f : DiffS³)

/-- `f` realizes `(p, q)`-amphichirality on `L`. -/
@[expose] def IsPQAmphichiralMap : Prop := IsSignedAmphichiralMap L (pqSign p q) f

/-- `L` is `(p, q)`-amphichiral. -/
@[expose] def IsPQAmphichiral : Prop := IsSignedAmphichiral L (pqSign p q)

/-- `L` is strongly `(p, q)`-amphichiral. -/
@[expose] def IsStronglyPQAmphichiral : Prop := IsStronglySignedAmphichiral L (pqSign p q)

/-- `L` is weakly `(p, q)`-amphichiral. -/
@[expose] def IsWeaklyPQAmphichiral : Prop := IsWeaklySignedAmphichiral L (pqSign p q)

@[grind =] theorem isPQAmphichiralMap_iff :
    IsPQAmphichiralMap p q L f ↔
      IsOrientationReversingSphereDiff f ∧
        (∀ i : Fin p, ∃ σ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle,
          (∀ z : Circle, f (L (Fin.castAdd q i) z) = L (Fin.castAdd q i) (σ z)) ∧
          IsOrientationPreservingCircleDiffeomorph (σ.trans circleReflection)) ∧
        (∀ j : Fin q, ∃ σ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle,
          (∀ z : Circle, f (L (Fin.natAdd p j) z) = L (Fin.natAdd p j) (σ z)) ∧
          IsOrientationPreservingCircleDiffeomorph σ) := by
  rw [IsPQAmphichiralMap, isSignedAmphichiralMap_iff]; constructor
  · rintro ⟨hf, hc⟩; refine ⟨hf, fun i ↦ ?_, fun j ↦ ?_⟩
    · obtain ⟨σ, hσ, _, hneg⟩ := hc (Fin.castAdd q i)
      exact ⟨σ, hσ, hneg (pqSign_castAdd p q i)⟩
    · obtain ⟨σ, hσ, hpos, _⟩ := hc (Fin.natAdd p j)
      exact ⟨σ, hσ, hpos (pqSign_natAdd p q j)⟩
  · rintro ⟨hf, hp, hq⟩
    refine ⟨hf, fun k ↦ Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k⟩
    · obtain ⟨σ, hσ, hneg⟩ := hp i
      exact ⟨σ, hσ, fun h1 ↦ absurd h1 (by simp), fun _ ↦ hneg⟩
    · obtain ⟨σ, hσ, hpos⟩ := hq j
      exact ⟨σ, hσ, fun _ ↦ hpos, fun h1 ↦ absurd h1 (by simp)⟩

end PQDefs

/-- `(n, 0)`-amphichirality coincides with negative amphichirality. -/
theorem isPQAmphichiral_zero_right_iff (n : ℕ) (L : SmoothLinkEmbedding (𝓡 3) S³ (n + 0)) :
    IsPQAmphichiral n 0 L ↔ IsNegativeAmphichiral L := by
  have hsign : pqSign n 0 = fun _ ↦ -1 :=
    funext fun k ↦ Fin.addCases (fun i ↦ pqSign_castAdd n 0 i) (fun j ↦ Fin.elim0 j) k
  simp [IsPQAmphichiral, IsNegativeAmphichiral, hsign]

/-- `(0, n)`-amphichirality coincides with positive amphichirality. -/
theorem isPQAmphichiral_zero_left_iff (n : ℕ) (L : SmoothLinkEmbedding (𝓡 3) S³ (0 + n)) :
    IsPQAmphichiral 0 n L ↔ IsPositiveAmphichiral L := by
  have hsign : pqSign 0 n = fun _ ↦ 1 :=
    funext fun k ↦ Fin.addCases (fun i ↦ Fin.elim0 i) (fun j ↦ pqSign_natAdd 0 n j) k
  simp [IsPQAmphichiral, IsPositiveAmphichiral, hsign]

namespace SmoothCircleEmbedding

variable (K : _root_.TauCeti.SmoothCircleEmbedding (𝓡 3) S³) (f : DiffS³)

/-- `f` realizes negative amphichirality on the smooth knot `K`. -/
@[expose] def IsNegativeAmphichiralMap : Prop :=
  PaperLib.KnotTheory.IsNegativeAmphichiralMap (SmoothLinkEmbedding.singleton K) f

@[grind =] theorem isNegativeAmphichiralMap_iff :
    IsNegativeAmphichiralMap K f ↔ IsOrientationReversingSphereDiff f ∧
      ∃ σ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle, (∀ z : Circle, f (K z) = K (σ z)) ∧
        IsOrientationPreservingCircleDiffeomorph (σ.trans circleReflection) := by
  rw [IsNegativeAmphichiralMap, PaperLib.KnotTheory.isNegativeAmphichiralMap_iff]; simp

/-- Smooth knot `K` is negatively amphichiral. -/
@[expose] def IsNegativeAmphichiral : Prop :=
  PaperLib.KnotTheory.IsNegativeAmphichiral (SmoothLinkEmbedding.singleton K)

/-- Smooth knot `K` is strongly negatively amphichiral. -/
@[expose] def IsStronglyNegativeAmphichiral : Prop :=
  PaperLib.KnotTheory.IsStronglyNegativeAmphichiral (SmoothLinkEmbedding.singleton K)

/-- Smooth knot `K` is weakly negatively amphichiral. -/
@[expose] def IsWeaklyNegativeAmphichiral : Prop :=
  PaperLib.KnotTheory.IsWeaklyNegativeAmphichiral (SmoothLinkEmbedding.singleton K)

/-- `f` realizes positive amphichirality on the smooth knot `K`. -/
@[expose] def IsPositiveAmphichiralMap : Prop :=
  PaperLib.KnotTheory.IsPositiveAmphichiralMap (SmoothLinkEmbedding.singleton K) f

@[grind =] theorem isPositiveAmphichiralMap_iff :
    IsPositiveAmphichiralMap K f ↔ IsOrientationReversingSphereDiff f ∧
      ∃ σ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle, (∀ z : Circle, f (K z) = K (σ z)) ∧
        IsOrientationPreservingCircleDiffeomorph σ := by
  rw [IsPositiveAmphichiralMap, PaperLib.KnotTheory.isPositiveAmphichiralMap_iff]; simp

/-- Smooth knot `K` is positively amphichiral. -/
@[expose] def IsPositiveAmphichiral : Prop :=
  PaperLib.KnotTheory.IsPositiveAmphichiral (SmoothLinkEmbedding.singleton K)

/-- Smooth knot `K` is strongly positively amphichiral. -/
@[expose] def IsStronglyPositiveAmphichiral : Prop :=
  PaperLib.KnotTheory.IsStronglyPositiveAmphichiral (SmoothLinkEmbedding.singleton K)

/-- Smooth knot `K` is weakly positively amphichiral. -/
@[expose] def IsWeaklyPositiveAmphichiral : Prop :=
  PaperLib.KnotTheory.IsWeaklyPositiveAmphichiral (SmoothLinkEmbedding.singleton K)

end SmoothCircleEmbedding

/-- **Odd-power stability**: every odd iterate `f ^ (2 * k + 1)` preserves
`IsSignedAmphichiralMap`. -/
theorem IsSignedAmphichiralMap.pow_odd {n : ℕ} {L : SmoothLinkEmbedding (𝓡 3) S³ n}
    {ε : Fin n → ℤˣ} {f : DiffS³} (hf : IsSignedAmphichiralMap L ε f) (k : ℕ) :
    IsSignedAmphichiralMap L ε (f ^ (2 * k + 1)) := by
  refine ⟨hf.1.pow_odd k, fun i ↦ ?_⟩
  obtain ⟨σ, hσ, hpos, hneg⟩ := hf.2 i
  refine ⟨σ ^ (2 * k + 1), fun z ↦ ?_,
    fun h1 ↦ isOrientationPreservingCircleDiffeomorph_pow (hpos h1) (2 * k + 1),
    fun h1 ↦ isOrientationPreservingCircleDiffeomorph_reversing_pow_odd (hneg h1) k⟩
  have himg : ∀ m : ℕ, ∀ w : Circle, (f ^ m) (L i w) = L i ((σ ^ m) w) := by
    intro m; induction m with
    | zero => intro w; simp
    | succ m ih => intro w; rw [pow_succ, Diffeomorph.mul_apply, hσ w, ih (σ w)]; rfl
  exact himg (2 * k + 1) z

/-- Any odd natural power `f ^ d` preserves `IsSignedAmphichiralMap`. -/
theorem IsSignedAmphichiralMap.pow_of_odd {n : ℕ} {L : SmoothLinkEmbedding (𝓡 3) S³ n}
    {ε : Fin n → ℤˣ} {f : DiffS³} (hf : IsSignedAmphichiralMap L ε f) {d : ℕ}
    (hd : Odd d) : IsSignedAmphichiralMap L ε (f ^ d) := by
  obtain ⟨k, rfl⟩ := hd; exact hf.pow_odd k

/-- **Odd-power `2`-primary reduction**: for any finite family of group homomorphisms
`φ i : Diff(S³) →* G i` on which `f` has finite order dividing `m i ≥ 1`, there exists odd `d`
such that `f ^ d` remains `ε`-signed amphichiral and `φ i (f ^ d)` has `2`-power order. -/
theorem IsSignedAmphichiralMap.exists_odd_pow_order_two_pow {n : ℕ}
    {L : SmoothLinkEmbedding (𝓡 3) S³ n} {ε : Fin n → ℤˣ} {f : DiffS³}
    (hf : IsSignedAmphichiralMap L ε f) {ι : Type*} [Finite ι] {G : ι → Type*}
    [∀ i, Group (G i)] (φ : ∀ i, DiffS³ →* G i) (m : ι → ℕ) (hm : ∀ i, 0 < m i)
    (hord : ∀ i, (φ i f) ^ (m i) = 1) :
    ∃ d : ℕ, Odd d ∧ IsSignedAmphichiralMap L ε (f ^ d) ∧
      ∀ i, ∃ r : ℕ, orderOf (φ i (f ^ d)) = 2 ^ r := by
  classical
  cases nonempty_fintype ι
  let M : ℕ := ∏ i : ι, m i
  have hM : 0 < M := Finset.prod_pos fun i _ ↦ hm i
  let d : ℕ := ordCompl[2] M
  have hd_odd : Odd d := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]; exact Nat.not_dvd_ordCompl Nat.prime_two hM.ne'
  refine ⟨d, hd_odd, hf.pow_of_odd hd_odd, fun i ↦ ?_⟩
  have hpow : (φ i (f ^ d)) ^ (ordProj[2] (m i)) = 1 := by
    rw [map_pow, ← pow_mul]
    have hm_dvd : m i ∣ d * ordProj[2] (m i) := by
      conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self (m i) 2]
      rw [mul_comm d]; exact mul_dvd_mul_left _
        (Nat.ordCompl_dvd_ordCompl_of_dvd (Finset.dvd_prod_of_mem m (Finset.mem_univ i)) 2)
    obtain ⟨t, ht⟩ := hm_dvd; rw [ht, pow_mul, hord i, one_pow]
  obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (orderOf_dvd_of_pow_eq_one hpow)
  exact ⟨r, hr⟩

/-- Single-homomorphism specialization of `IsSignedAmphichiralMap.exists_odd_pow_order_two_pow`. -/
theorem IsSignedAmphichiralMap.exists_odd_pow_order_two_pow_of_pos {n : ℕ}
    {L : SmoothLinkEmbedding (𝓡 3) S³ n} {ε : Fin n → ℤˣ} {f : DiffS³}
    (hf : IsSignedAmphichiralMap L ε f) {G : Type*} [Group G] (φ : DiffS³ →* G)
    {m : ℕ} (hm : 0 < m) (hord : (φ f) ^ m = 1) :
    ∃ d : ℕ, Odd d ∧ IsSignedAmphichiralMap L ε (f ^ d) ∧
      ∃ r : ℕ, orderOf (φ (f ^ d)) = 2 ^ r := by
  obtain ⟨d, hd, hfd, hr⟩ := hf.exists_odd_pow_order_two_pow (ι := Unit) (fun _ ↦ φ)
    (fun _ ↦ m) (fun _ ↦ hm) (fun _ ↦ hord)
  exact ⟨d, hd, hfd, hr ()⟩

/-! #### Unknot amphichirality witnesses -/

private theorem isNegativeAmphichiralMap_unknot_of_refl {f : DiffS³}
    (hf : IsOrientationReversingSphereDiff f)
    (hunk : ∀ z, f (unknot z) = unknot (circleReflection z)) :
    SmoothCircleEmbedding.IsNegativeAmphichiralMap unknot f := by
  rw [SmoothCircleEmbedding.isNegativeAmphichiralMap_iff]
  refine ⟨hf, circleReflection, hunk, ?_⟩
  rw [show circleReflection.trans circleReflection =
      _root_.Diffeomorph.refl (𝓡 1) Circle ∞ from _root_.Diffeomorph.ext fun z ↦ by simp]
  exact isOrientationPreservingCircleDiffeomorph_refl

/-- `reflectionCoordOneDiff` witnesses negative amphichirality of `unknot`. -/
theorem isNegativeAmphichiralMap_unknot_reflectionCoordOneDiff :
    SmoothCircleEmbedding.IsNegativeAmphichiralMap unknot reflectionCoordOneDiff :=
  isNegativeAmphichiralMap_unknot_of_refl
    isOrientationReversingSphereDiff_reflectionCoordOneDiff reflectionCoordOneDiff_unknot

/-- `pointFixedInvolutionDiff` witnesses negative amphichirality of `unknot`. -/
theorem isNegativeAmphichiralMap_unknot_pointFixedInvolutionDiff :
    SmoothCircleEmbedding.IsNegativeAmphichiralMap unknot pointFixedInvolutionDiff :=
  isNegativeAmphichiralMap_unknot_of_refl
    isOrientationReversingSphereDiff_pointFixedInvolutionDiff pointFixedInvolutionDiff_unknot

/-- The standard unknot is strongly negatively amphichiral. -/
theorem isStronglyNegativeAmphichiral_unknot :
    SmoothCircleEmbedding.IsStronglyNegativeAmphichiral unknot :=
  ⟨reflectionCoordOneDiff, isNegativeAmphichiralMap_unknot_reflectionCoordOneDiff,
    reflectionCoordOneDiff_sq⟩

/-- The standard unknot admits a strongly negative amphichiral involution fixing only `S⁰`. -/
theorem exists_stronglyNegativeAmphichiral_unknot_pointFixed :
    ∃ f : DiffS³, SmoothCircleEmbedding.IsNegativeAmphichiralMap unknot f ∧ f ^ 2 = 1 ∧
      ∀ x : S³, f x = x ↔
        (x : EuclideanSpace ℝ (Fin 4)) = EuclideanSpace.single 0 (1 : ℝ) ∨
          (x : EuclideanSpace ℝ (Fin 4)) = -EuclideanSpace.single 0 (1 : ℝ) :=
  ⟨pointFixedInvolutionDiff, isNegativeAmphichiralMap_unknot_pointFixedInvolutionDiff,
    pointFixedInvolutionDiff_sq, pointFixedInvolutionDiff_fix_iff⟩

/-- `mirrorSphereDiff` witnesses positive amphichirality of `unknot`. -/
theorem isPositiveAmphichiralMap_unknot_mirrorSphereDiff :
    SmoothCircleEmbedding.IsPositiveAmphichiralMap unknot mirrorSphereDiff := by
  rw [SmoothCircleEmbedding.isPositiveAmphichiralMap_iff]
  exact ⟨isOrientationReversingSphereDiff_mirrorSphereDiff,
    _root_.Diffeomorph.refl (𝓡 1) Circle ∞, mirrorSphereDiff_unknot,
    isOrientationPreservingCircleDiffeomorph_refl⟩

/-- The standard unknot is strongly positively amphichiral. -/
theorem isStronglyPositiveAmphichiral_unknot :
    SmoothCircleEmbedding.IsStronglyPositiveAmphichiral unknot :=
  ⟨mirrorSphereDiff, isPositiveAmphichiralMap_unknot_mirrorSphereDiff, mirrorSphereDiff_sq⟩

/-- The standard unknot is not weakly negatively amphichiral. -/
theorem not_isWeaklyNegativeAmphichiral_unknot :
    ¬ SmoothCircleEmbedding.IsWeaklyNegativeAmphichiral unknot :=
  fun h ↦ h.2 isStronglyNegativeAmphichiral_unknot

/-- The standard unknot is not weakly positively amphichiral. -/
theorem not_isWeaklyPositiveAmphichiral_unknot :
    ¬ SmoothCircleEmbedding.IsWeaklyPositiveAmphichiral unknot :=
  fun h ↦ h.2 isStronglyPositiveAmphichiral_unknot

/-- The identity diffeomorphism does not witness negative amphichirality of `unknot`. -/
theorem not_isNegativeAmphichiralMap_unknot_one :
    ¬ SmoothCircleEmbedding.IsNegativeAmphichiralMap unknot (1 : DiffS³) := by
  rw [SmoothCircleEmbedding.isNegativeAmphichiralMap_iff]
  rintro ⟨h, -⟩; exact not_isOrientationReversingSphereDiff_one h

/-- `mirrorSphereDiff` does not reverse `unknot` and hence is not negatively amphichiral on it. -/
theorem not_isNegativeAmphichiralMap_unknot_mirrorSphereDiff :
    ¬ SmoothCircleEmbedding.IsNegativeAmphichiralMap unknot mirrorSphereDiff := by
  rw [SmoothCircleEmbedding.isNegativeAmphichiralMap_iff]; rintro ⟨_, σ, hσ, hpres⟩
  have hrefl : σ = _root_.Diffeomorph.refl (𝓡 1) Circle ∞ := _root_.Diffeomorph.ext fun z ↦
    (unknot.isEmbedding.injective (by simpa [mirrorSphereDiff_unknot] using hσ z)).symm
  rw [hrefl] at hpres
  exact not_isOrientationPreservingCircleDiffeomorph_circleReflection
    (by simpa [_root_.Diffeomorph.refl_trans] using hpres)

/-- `reflectionCoordOneDiff` reverses `unknot` and hence is not positively amphichiral on it. -/
theorem not_isPositiveAmphichiralMap_unknot_reflectionCoordOneDiff :
    ¬ SmoothCircleEmbedding.IsPositiveAmphichiralMap unknot reflectionCoordOneDiff := by
  rw [SmoothCircleEmbedding.isPositiveAmphichiralMap_iff]; rintro ⟨_, σ, hσ, hpres⟩
  have hrefl : σ = circleReflection := _root_.Diffeomorph.ext fun z ↦
    (unknot.isEmbedding.injective (by simpa [reflectionCoordOneDiff_unknot] using hσ z)).symm
  rw [hrefl] at hpres; exact not_isOrientationPreservingCircleDiffeomorph_circleReflection hpres

end AmphichiralLinks

/-! ### 3. Seifert-fibered link sets and key-chain links in `S³` -/

section SeifertFiberedAndKeyChain

/-- Core locus `{ (z₁, z₂) ∈ S³ | z₁^p = z₂^q }` of a Seifert-fibered link in
`S³ ⊂ ℂ × ℂ`. -/
@[expose] def seifertFiberedLinkCore (p q : ℕ) : Set S³ :=
  {x | (complexProdToEuclideanFour.symm x).fst ^ p =
    (complexProdToEuclideanFour.symm x).snd ^ q}

@[simp] theorem mem_seifertFiberedLinkCore_iff (p q : ℕ) (x : S³) :
    x ∈ seifertFiberedLinkCore p q ↔
      (complexProdToEuclideanFour.symm x).fst ^ p =
        (complexProdToEuclideanFour.symm x).snd ^ q := Iff.rfl

/-- First coordinate circle `{(z₁, 0) ∈ S³}` in `S³ ⊂ ℂ × ℂ`. -/
@[expose] def firstAxisCircleSet : Set S³ := {x | (complexProdToEuclideanFour.symm x).snd = 0}

@[simp] theorem mem_firstAxisCircleSet_iff (x : S³) :
    x ∈ firstAxisCircleSet ↔ (complexProdToEuclideanFour.symm x).snd = 0 := Iff.rfl

/-- Second coordinate circle `{(0, z₂) ∈ S³}` in `S³ ⊂ ℂ × ℂ`. -/
@[expose] def secondAxisCircleSet : Set S³ := {x | (complexProdToEuclideanFour.symm x).fst = 0}

@[simp] theorem mem_secondAxisCircleSet_iff (x : S³) :
    x ∈ secondAxisCircleSet ↔ (complexProdToEuclideanFour.symm x).fst = 0 := Iff.rfl

/-- Isometric embedding `ℂ →ₗᵢ[ℝ] ℝ⁴` onto the second complex coordinate axis. -/
@[expose] def complexToEuclideanFour₂ : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toLinearMap := Complex.reLm.smulRight (EuclideanSpace.single 2 1) +
    Complex.imLm.smulRight (EuclideanSpace.single 3 1)
  norm_map' z := by
    simp only [LinearMap.add_apply, LinearMap.smulRight_apply, Complex.reLm_coe, Complex.imLm_coe]
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [norm_smul, inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left]; ring

@[simp] theorem complexToEuclideanFour₂_apply (w : ℂ) :
    complexToEuclideanFour₂ w =
      w.re • EuclideanSpace.single 2 1 + w.im • EuclideanSpace.single 3 1 := rfl

/-- Smooth circle embedding parametrizing the second coordinate axis `{(0, z₂) ∈ S³}`. -/
def secondAxisCircle : TauCeti.SmoothCircleEmbedding (𝓡 3) S³ :=
  TauCeti.SmoothCircleEmbedding.greatCircle complexToEuclideanFour₂

@[simp] theorem coe_secondAxisCircle_apply (z : Circle) :
    (secondAxisCircle z : EuclideanSpace ℝ (Fin 4)) =
      (z : ℂ).re • EuclideanSpace.single 2 1 + (z : ℂ).im • EuclideanSpace.single 3 1 := by
  rw [secondAxisCircle, TauCeti.SmoothCircleEmbedding.coe_greatCircle_apply (n := 3),
    complexToEuclideanFour₂_apply]

/-- Identification of `complexProdToEuclideanFour (0, w)` with `complexToEuclideanFour₂ w`. -/
theorem complexProdToEuclideanFour_zero_toLp (w : ℂ) :
    complexProdToEuclideanFour (WithLp.toLp 2 (0, w)) = complexToEuclideanFour₂ w := by
  ext i; fin_cases i <;> simp

private def circleOfNormSqOne {z : ℂ} (hz : ‖z‖ ^ 2 = 1) : Circle :=
  ⟨z, by simpa [Submonoid.unitSphere] using
    (sq_eq_one_iff.1 hz).resolve_right (by linarith [norm_nonneg z])⟩

private theorem complexProd_norm_sq_eq_one (x : S³) :
    ‖(complexProdToEuclideanFour.symm (x : EuclideanSpace ℝ (Fin 4))).fst‖ ^ 2 +
      ‖(complexProdToEuclideanFour.symm (x : EuclideanSpace ℝ (Fin 4))).snd‖ ^ 2 = 1 := by
  have hxnorm : ‖complexProdToEuclideanFour.symm (x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by
    rw [LinearIsometryEquiv.norm_map, mem_sphere_zero_iff_norm.1 x.2, one_pow]
  rwa [WithLp.prod_norm_sq_eq_of_L2] at hxnorm

/-- The first axis circle set equals the image of `unknot`. -/
theorem firstAxisCircleSet_eq_range_unknot : firstAxisCircleSet = Set.range unknot := by
  ext x; constructor
  · intro hx; rw [mem_firstAxisCircleSet_iff] at hx
    have hsq :
        ‖(complexProdToEuclideanFour.symm (x : EuclideanSpace ℝ (Fin 4))).fst‖ ^ 2 = 1 := by
      have hn := complexProd_norm_sq_eq_one x
      rwa [hx, norm_zero, zero_pow two_ne_zero, add_zero] at hn
    refine ⟨circleOfNormSqOne hsq, Subtype.ext ?_⟩
    rw [coe_unknot_apply, ← complexToEuclideanFour_apply,
      ← complexProdToEuclideanFour_toLp_zero,
      show WithLp.toLp 2 ((circleOfNormSqOne hsq : ℂ), (0 : ℂ)) =
        complexProdToEuclideanFour.symm x from congrArg (WithLp.toLp 2) (Prod.ext rfl hx.symm),
      LinearIsometryEquiv.apply_symm_apply]
  · rintro ⟨z, rfl⟩
    rw [mem_firstAxisCircleSet_iff, coe_unknot_apply, ← complexToEuclideanFour_apply,
      ← complexProdToEuclideanFour_toLp_zero, LinearIsometryEquiv.symm_apply_apply]; rfl

/-- The second axis circle set equals the image of `secondAxisCircle`. -/
theorem secondAxisCircleSet_eq_range_secondAxisCircle :
    secondAxisCircleSet = Set.range secondAxisCircle := by
  ext x; constructor
  · intro hx; rw [mem_secondAxisCircleSet_iff] at hx
    have hsq :
        ‖(complexProdToEuclideanFour.symm (x : EuclideanSpace ℝ (Fin 4))).snd‖ ^ 2 = 1 := by
      have hn := complexProd_norm_sq_eq_one x
      rwa [hx, norm_zero, zero_pow two_ne_zero, zero_add] at hn
    refine ⟨circleOfNormSqOne hsq, Subtype.ext ?_⟩
    rw [coe_secondAxisCircle_apply, ← complexToEuclideanFour₂_apply,
      ← complexProdToEuclideanFour_zero_toLp,
      show WithLp.toLp 2 ((0 : ℂ), (circleOfNormSqOne hsq : ℂ)) =
        complexProdToEuclideanFour.symm x from congrArg (WithLp.toLp 2) (Prod.ext hx.symm rfl),
      LinearIsometryEquiv.apply_symm_apply]
  · rintro ⟨z, rfl⟩
    rw [mem_secondAxisCircleSet_iff, coe_secondAxisCircle_apply,
      ← complexToEuclideanFour₂_apply, ← complexProdToEuclideanFour_zero_toLp,
      LinearIsometryEquiv.symm_apply_apply]; rfl

/-- **Seifert-fibered link set** `S(p, q | X) = S₁ ∪ S₂ ∪ S₃` in `S³ ⊂ ℂ × ℂ`. -/
@[expose] def seifertFiberedLinkSet (p q : ℕ) (X : Set (Fin 2)) : Set S³ :=
  seifertFiberedLinkCore p q ∪
    {x ∈ firstAxisCircleSet | (0 : Fin 2) ∈ X} ∪
    {x ∈ secondAxisCircleSet | (1 : Fin 2) ∈ X}

@[grind =] theorem mem_seifertFiberedLinkSet_iff (p q : ℕ) (X : Set (Fin 2)) (x : S³) :
    x ∈ seifertFiberedLinkSet p q X ↔ x ∈ seifertFiberedLinkCore p q ∨
      ((0 : Fin 2) ∈ X ∧ x ∈ firstAxisCircleSet) ∨
      ((1 : Fin 2) ∈ X ∧ x ∈ secondAxisCircleSet) := by
  simp only [seifertFiberedLinkSet, Set.mem_union, Set.mem_sep_iff]; tauto

/-- The two coordinate axis circles in `S³` are disjoint. -/
theorem disjoint_firstAxisCircleSet_secondAxisCircleSet :
    Disjoint firstAxisCircleSet secondAxisCircleSet := by
  rw [Set.disjoint_left]; intro x hx1 hx2
  rw [mem_firstAxisCircleSet_iff] at hx1; rw [mem_secondAxisCircleSet_iff] at hx2
  have hzero : complexProdToEuclideanFour.symm (x : EuclideanSpace ℝ (Fin 4)) = 0 :=
    congrArg (WithLp.toLp 2) (Prod.ext hx2 hx1)
  have hx0 : (x : EuclideanSpace ℝ (Fin 4)) = 0 := by
    have := congrArg complexProdToEuclideanFour hzero
    rwa [LinearIsometryEquiv.apply_symm_apply, map_zero] at this
  have hxnorm : ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
  rw [hx0, norm_zero] at hxnorm; exact zero_ne_one hxnorm

/-- For `p, q ≠ 0`, `seifertFiberedLinkCore p q` is disjoint from the first axis circle. -/
theorem disjoint_seifertFiberedLinkCore_firstAxisCircleSet {p q : ℕ}
    (hp : p ≠ 0) (hq : q ≠ 0) : Disjoint (seifertFiberedLinkCore p q) firstAxisCircleSet := by
  rw [Set.disjoint_left]; intro x hxcore hx1
  rw [mem_seifertFiberedLinkCore_iff] at hxcore; rw [mem_firstAxisCircleSet_iff] at hx1
  rw [hx1, zero_pow hq, pow_eq_zero_iff hp] at hxcore
  exact disjoint_firstAxisCircleSet_secondAxisCircleSet.ne_of_mem hx1 hxcore rfl

/-- For `p, q ≠ 0`, `seifertFiberedLinkCore p q` is disjoint from the second axis circle. -/
theorem disjoint_seifertFiberedLinkCore_secondAxisCircleSet {p q : ℕ}
    (hp : p ≠ 0) (hq : q ≠ 0) : Disjoint (seifertFiberedLinkCore p q) secondAxisCircleSet := by
  rw [Set.disjoint_left]; intro x hxcore hx2
  rw [mem_seifertFiberedLinkCore_iff] at hxcore; rw [mem_secondAxisCircleSet_iff] at hx2
  rw [hx2, zero_pow hp] at hxcore
  exact disjoint_firstAxisCircleSet_secondAxisCircleSet.ne_of_mem
    ((pow_eq_zero_iff hq).1 hxcore.symm) hx2 rfl

/-- For positive integers `p, q`, `seifertFiberedLinkCore p q` is nonempty. -/
theorem seifertFiberedLinkCore_nonempty_of_pos {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    (seifertFiberedLinkCore p q).Nonempty := by
  let g : ℝ → ℝ := fun t ↦ t ^ (2 * p) - (1 - t ^ 2) ^ q
  obtain ⟨r, hr, hgr⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    (by fun_prop : Continuous g).continuousOn
    (⟨by simp [g, zero_pow (by omega : 2 * p ≠ 0)], by simp [g, zero_pow hq.ne']⟩ :
      (0 : ℝ) ∈ Set.Icc (g 0) (g 1))
  have hr_sub : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hpow_eq : r ^ p = (Real.sqrt (1 - r ^ 2)) ^ q :=
    (sq_eq_sq₀ (pow_nonneg hr.1 p) (pow_nonneg (Real.sqrt_nonneg _) q)).1 <| by
      have h1 : (r ^ p) ^ 2 = r ^ (2 * p) := by ring
      have h2 : ((Real.sqrt (1 - r ^ 2)) ^ q) ^ 2 = (1 - r ^ 2) ^ q := by
        rw [← pow_mul, mul_comm q 2, pow_mul, Real.sq_sqrt hr_sub]
      rw [h1, h2]; dsimp [g] at hgr; linarith
  have hwnorm : ‖complexProdToEuclideanFour
      (WithLp.toLp 2 ((r : ℂ), (Real.sqrt (1 - r ^ 2) : ℂ)))‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      WithLp.prod_norm_sq_eq_of_L2]
    simp [Real.sq_sqrt hr_sub]
  refine ⟨⟨complexProdToEuclideanFour
    (WithLp.toLp 2 ((r : ℂ), (Real.sqrt (1 - r ^ 2) : ℂ))),
    mem_sphere_zero_iff_norm.2 hwnorm⟩, ?_⟩
  rw [mem_seifertFiberedLinkCore_iff, LinearIsometryEquiv.symm_apply_apply]
  change (r : ℂ) ^ p = (Real.sqrt (1 - r ^ 2) : ℂ) ^ q
  exact_mod_cast hpow_eq

private def cliffordScale : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  ((√2)⁻¹ : ℝ) • ((complexProdToEuclideanFour.toContinuousLinearEquiv :
      WithLp 2 (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).symm.toContinuousLinearMap)

private theorem cliffordScale_injective : Injective cliffordScale := fun _ _ hxy ↦
  WithLp.toLp_injective 2 <| complexProdToEuclideanFour.injective <|
    smul_right_injective _ (inv_ne_zero (Real.sqrt_ne_zero'.2 two_pos)) hxy

private theorem norm_meridianMap (ζ z : Circle) :
    ‖cliffordScale ((ζ : ℂ), (z : ℂ))‖ = 1 := by
  have h2 : ‖WithLp.toLp 2 ((ζ : ℂ), (z : ℂ))‖ = √2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]; norm_num
  change ‖((√2)⁻¹ : ℝ) • complexProdToEuclideanFour
    (WithLp.toLp 2 ((ζ : ℂ), (z : ℂ)))‖ = 1
  rw [norm_smul, LinearIsometryEquiv.norm_map, h2]; simp [abs_of_nonneg]

private def meridianSphereMap (ζ z : Circle) : S³ :=
  ⟨cliffordScale ((ζ : ℂ), (z : ℂ)), mem_sphere_zero_iff_norm.2 (norm_meridianMap ζ z)⟩

private theorem isSmoothEmbedding_meridian (ζ : Circle) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (meridianSphereMap ζ) := by
  have hmap : ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (fun z : Circle ↦ cliffordScale ((ζ : ℂ), (z : ℂ))) :=
    cliffordScale.contDiff.contMDiff.comp (contMDiff_const.prodMk_space contMDiff_coe_sphere)
  have hsmooth : ContMDiff (𝓡 1) (𝓡 3) ∞ (meridianSphereMap ζ) := hmap.codRestrict_sphere _
  have hinj : Injective (meridianSphereMap ζ) := fun z w hzw ↦
    Subtype.ext (Prod.mk.inj (cliffordScale_injective (congrArg Subtype.val hzw))).2
  refine ⟨hsmooth.isImmersion_of_injective_mfderiv (by simp) fun z ↦ ?_,
    (hsmooth.continuous.isClosedEmbedding hinj).isEmbedding⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (s * Complex.I))
      (Complex.exp (t * Complex.I) * Complex.I) t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).cexp
  have hd : HasDerivAt ((fun z : Circle ↦ cliffordScale ((ζ : ℂ), (z : ℂ))) ∘ Circle.exp)
      (cliffordScale (0, Complex.exp (t * Complex.I) * Complex.I)) t := by
    rw [show (fun z : Circle ↦ cliffordScale ((ζ : ℂ), (z : ℂ))) ∘ Circle.exp =
        fun s : ℝ ↦ cliffordScale ((ζ : ℂ), Complex.exp (s * Complex.I)) from
      funext fun s ↦ by simp [Circle.coe_exp]]
    exact cliffordScale.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t (ζ : ℂ)).prodMk hexp)
  have hne : deriv
      ((fun z : Circle ↦ cliffordScale ((ζ : ℂ), (z : ℂ))) ∘ Circle.exp) t ≠ 0 := by
    rw [hd.deriv, ← map_zero cliffordScale, cliffordScale_injective.ne_iff, Ne, Prod.mk_eq_zero]
    rintro ⟨-, h⟩; simp [Complex.exp_ne_zero, Complex.I_ne_zero] at h
  have hcomp := mfderiv_comp (Circle.exp t)
    ((contMDiff_coe_sphere (m := 1) (n := 3) (E := EuclideanSpace ℝ (Fin 4))).mdifferentiableAt
      one_ne_zero)
    (hsmooth.mdifferentiableAt (by simp))
  have hcurve := injective_mfderiv_of_deriv_comp_circleExp_ne_zero
    (hmap.mdifferentiableAt (by simp)) hne
  change Injective (mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
    (Subtype.val ∘ meridianSphereMap ζ) (Circle.exp t)) at hcurve
  rw [hcomp] at hcurve; exact Injective.of_comp hcurve

/-- A meridian circle `w ↦ (ζ, w) / √2` around the core unknot in `S³ ⊂ ℂ × ℂ`. -/
def keyChainMeridianCircle (ζ : Circle) : TauCeti.SmoothCircleEmbedding (𝓡 3) S³ :=
  SmoothEmbedding.ofIsSmoothEmbedding (meridianSphereMap ζ) (isSmoothEmbedding_meridian ζ)

@[simp] theorem coe_keyChainMeridianCircle_apply (ζ z : Circle) :
    (keyChainMeridianCircle ζ z : EuclideanSpace ℝ (Fin 4)) =
      ((√2)⁻¹ : ℝ) • complexProdToEuclideanFour (WithLp.toLp 2 ((ζ : ℂ), (z : ℂ))) :=
  congrArg Subtype.val
    (SmoothEmbedding.ofIsSmoothEmbedding_apply (meridianSphereMap ζ)
      (isSmoothEmbedding_meridian ζ) z)

private theorem circleExp_two_pi_div_injective (n : ℕ) :
    Injective fun k : Fin n ↦ Circle.exp (2 * Real.pi * (k : ℝ) / n) := by
  intro j k hjk; by_contra hne
  have hn : (0 : ℝ) < n :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 j)
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (by simpa [Circle.coe_exp] using congrArg Subtype.val hjk)
  have hre : 2 * Real.pi * (j : ℝ) / n = 2 * Real.pi * (k : ℝ) / n + m * (2 * Real.pi) := by
    simpa [Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.I_re] using
      congrArg Complex.im hm
  have hdiv : ((j : ℝ) - (k : ℝ)) / n = m := by
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [hn.ne', h2pi] at hre ⊢; linarith
  have habs : |m| < 1 := by
    exact_mod_cast (by
      rw [← hdiv, abs_div, abs_of_pos hn, div_lt_one hn, abs_lt]
      have hjn : (j : ℝ) < n := Nat.cast_lt.2 j.isLt
      have hkn : (k : ℝ) < n := Nat.cast_lt.2 k.isLt
      constructor <;> linarith : |(m : ℝ)| < 1)
  have hm0 : m = 0 := by rw [abs_lt] at habs; omega
  rw [hm0, Int.cast_zero, div_eq_zero_iff] at hdiv
  rcases hdiv with hdiff | hn0
  · exact hne (Fin.ext (by exact_mod_cast sub_eq_zero.1 hdiff))
  · linarith

/-- The concrete **`(n + 1)`-component key-chain link `Hⁿ`** in `S³`. -/
@[expose] def keyChainLink (n : ℕ) : SmoothLinkEmbedding (𝓡 3) S³ (n + 1) where
  component := Fin.cases unknot fun k : Fin n ↦
    keyChainMeridianCircle (Circle.exp (2 * Real.pi * (k : ℝ) / n))
  pairwiseDisjoint_range := by
    intro a b hab; rw [Function.onFun, Set.disjoint_left]; rintro x ⟨za, rfl⟩ ⟨zb, hzb⟩
    have hmer_ne : ∀ (ζ z₁ z₂ : Circle), unknot z₁ ≠ keyChainMeridianCircle ζ z₂ :=
      fun ζ z₁ z₂ h ↦ by
        have h2 := congrArg (fun y : S³ ↦
          (complexProdToEuclideanFour.symm (y : EuclideanSpace ℝ (Fin 4))).snd) h
        simp only [coe_unknot_apply, ← complexToEuclideanFour_apply,
          ← complexProdToEuclideanFour_toLp_zero, coe_keyChainMeridianCircle_apply,
          map_smul, LinearIsometryEquiv.symm_apply_apply] at h2
        have hsmul0 : ((√2)⁻¹ : ℝ) • (z₂ : ℂ) = 0 := h2.symm
        exact Circle.coe_ne_zero z₂
          ((smul_eq_zero.1 hsmul0).resolve_left (inv_ne_zero (Real.sqrt_ne_zero'.2 two_pos)))
    cases a using Fin.cases with
    | zero => cases b using Fin.cases with
      | zero => exact hab rfl | succ jb => exact hmer_ne _ za zb hzb.symm
    | succ ja => cases b using Fin.cases with
      | zero => exact hmer_ne _ zb za hzb
      | succ jb =>
        dsimp only [Fin.cases_succ] at hzb
        have h1 := congrArg (fun y : S³ ↦
          (complexProdToEuclideanFour.symm (y : EuclideanSpace ℝ (Fin 4))).fst) hzb
        have hsmul : ((√2)⁻¹ : ℝ) • (Circle.exp (2 * Real.pi * (jb : ℝ) / n) : ℂ) =
            ((√2)⁻¹ : ℝ) • (Circle.exp (2 * Real.pi * (ja : ℝ) / n) : ℂ) := by
          simpa [coe_keyChainMeridianCircle_apply] using h1
        have hc :=
          (smul_right_injective _ (inv_ne_zero (Real.sqrt_ne_zero'.2 two_pos)) hsmul).symm
        exact hab (congrArg Fin.succ (circleExp_two_pi_div_injective n (Subtype.ext hc)))

@[simp] theorem keyChainLink_zero (n : ℕ) : keyChainLink n 0 = unknot := rfl

@[simp] theorem keyChainLink_succ (n : ℕ) (k : Fin n) :
    keyChainLink n k.succ = keyChainMeridianCircle (Circle.exp (2 * Real.pi * (k : ℝ) / n)) := rfl

/-- Underlying subset in `S³` of the `(n + 1)`-component key-chain link `Hⁿ`. -/
@[expose] def keyChainLinkSet (n : ℕ) : Set S³ := (keyChainLink n).range

/-- Membership characterization for `keyChainLinkSet n`. -/
theorem mem_keyChainLinkSet_iff (n : ℕ) (x : S³) :
    x ∈ keyChainLinkSet n ↔ x ∈ Set.range unknot ∨
      ∃ k : Fin n, x ∈ Set.range
        (keyChainMeridianCircle (Circle.exp (2 * Real.pi * (k : ℝ) / n))) := by
  simp only [keyChainLinkSet, SmoothLinkEmbedding.mem_range_iff, Set.mem_range,
    Fin.exists_fin_succ, keyChainLink_zero, keyChainLink_succ]

/-- The key-chain link set `Hⁿ` is nonempty for all `n`. -/
theorem keyChainLinkSet_nonempty (n : ℕ) : (keyChainLinkSet n).Nonempty :=
  ⟨unknot 1, (mem_keyChainLinkSet_iff n _).2 (Or.inl ⟨1, rfl⟩)⟩

end SeifertFiberedAndKeyChain

/-! ### 4. Linking-number parity lemma -/

section LinkingNumberParity

/-- **Linking-number parity lemma**: if `lk i j = -((ε i) * (ε j) * lk i j)` with
`ε i, ε j ∈ {±1}`, then `ε i = ε j → lk i j = 0`. -/
theorem linkingNumber_eq_zero_of_sign_eq {ι : Type*} {lk : ι → ι → ℤ} {ε : ι → ℤˣ}
    {i j : ι} (h : lk i j = -((ε i : ℤ) * (ε j : ℤ) * lk i j)) (hij : ε i = ε j) :
    lk i j = 0 := by
  rw [hij] at h; rcases Int.units_eq_one_or (ε j) with h1 | h1 <;> simp [h1] at h <;> linarith

/-- Specialization of `linkingNumber_eq_zero_of_sign_eq` when both signs are `-1`. -/
theorem linkingNumber_eq_zero_of_neg_one {ι : Type*} {lk : ι → ι → ℤ} {ε : ι → ℤˣ}
    {i j : ι} (h : lk i j = -((ε i : ℤ) * (ε j : ℤ) * lk i j))
    (hi : ε i = -1) (hj : ε j = -1) : lk i j = 0 :=
  linkingNumber_eq_zero_of_sign_eq h (hi.trans hj.symm)

/-- Specialization of `linkingNumber_eq_zero_of_sign_eq` when both signs are `+1`. -/
theorem linkingNumber_eq_zero_of_one {ι : Type*} {lk : ι → ι → ℤ} {ε : ι → ℤˣ}
    {i j : ι} (h : lk i j = -((ε i : ℤ) * (ε j : ℤ) * lk i j))
    (hi : ε i = 1) (hj : ε j = 1) : lk i j = 0 :=
  linkingNumber_eq_zero_of_sign_eq h (hi.trans hj.symm)

/-- Sharpness witness: opposite signs allow nonzero linking numbers under sign-reversal
symmetry. -/
theorem exists_linkingNumber_parity_and_ne_zero :
    ∃ (lk : Fin 2 → Fin 2 → ℤ) (ε : Fin 2 → ℤˣ),
      (∀ i j, lk i j = -((ε i : ℤ) * (ε j : ℤ) * lk i j)) ∧ lk 0 1 ≠ 0 := by
  let lk : Fin 2 → Fin 2 → ℤ := fun i j ↦ if i = j then 0 else 1
  let ε : Fin 2 → ℤˣ := ![1, -1]
  refine ⟨lk, ε, fun i j ↦ ?_, by decide⟩
  fin_cases i <;> fin_cases j <;> simp [lk, ε]

end LinkingNumberParity

/-! ### 5. Trefoil-square Fox–Milnor cancellation -/

section FoxMilnorCancellation

open LaurentPolynomial

/-- Symmetrized Alexander Laurent polynomial `T - 1 + T⁻¹` of the trefoil knot. -/
@[expose] def trefoilAlexanderLaurent : LaurentPolynomial ℤ := T 1 - 1 + T (-1)

/-- Symmetrized Alexander Laurent polynomial `-T + 3 - T⁻¹` of the figure-eight knot. -/
@[expose] def figureEightAlexanderLaurent : LaurentPolynomial ℤ := -T 1 + 3 - T (-1)

@[simp] theorem invert_trefoilAlexanderLaurent :
    invert trefoilAlexanderLaurent = trefoilAlexanderLaurent := by
  simp only [trefoilAlexanderLaurent, map_add, map_sub, map_one, invert_T, neg_neg]; ring

@[simp] theorem invert_figureEightAlexanderLaurent :
    invert figureEightAlexanderLaurent = figureEightAlexanderLaurent := by
  simp only [figureEightAlexanderLaurent, map_add, map_sub, map_neg, map_ofNat, invert_T, neg_neg]
  ring

/-- Factorization of `Δ_{3₁}(T)` as `T⁻¹ · (X² - X + 1).toLaurent`. -/
theorem trefoilAlexanderLaurent_eq_T_mul :
    trefoilAlexanderLaurent =
      T (-1) * (Polynomial.X ^ 2 - Polynomial.X + 1 : Polynomial ℤ).toLaurent := by
  rw [trefoilAlexanderLaurent]
  simp only [map_add, map_sub, map_one, map_pow, Polynomial.toLaurent_X]
  rw [mul_add, mul_sub, mul_one, sq, ← mul_assoc, ← T_add, ← T_add]
  norm_num [T_zero]

private theorem trefoilAlexanderLaurent_ne_zero : trefoilAlexanderLaurent ≠ 0 := by
  intro h; have hev := congrArg (eval₂ (RingHom.id ℤ) (-1 : ℤˣ)) h
  simp [trefoilAlexanderLaurent] at hev

private theorem eval₂_neg_one_invert_int (f : LaurentPolynomial ℤ) :
    eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (invert f) = eval₂ (RingHom.id ℤ) (-1 : ℤˣ) f := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | C_mul_T n r =>
    have hneg : ((-1 : ℤˣ)⁻¹ : ℤˣ) = -1 := by ext; simp
    have hzpow : ((-1 : ℤˣ) ^ (-n) : ℤˣ) = (-1 : ℤˣ) ^ n := by
      rw [_root_.zpow_neg, ← _root_.inv_zpow, hneg]
    simp [invert_T, hzpow]

/-- Evaluation at `-1` of a Fox–Milnor Laurent polynomial has square absolute value. -/
theorem isSquare_natAbs_eval₂_neg_one_of_isFoxMilnorLaurent {P : LaurentPolynomial ℤ}
    (hP : P.IsFoxMilnorLaurent) : IsSquare (eval₂ (RingHom.id ℤ) (-1 : ℤˣ) P).natAbs := by
  obtain ⟨f, ε, k, hε, hEq⟩ := hP
  have hsq : eval₂ (RingHom.id ℤ) (-1 : ℤˣ) P =
      ε * ((-1 : ℤˣ) ^ k : ℤˣ) * (eval₂ (RingHom.id ℤ) (-1 : ℤˣ) f) ^ 2 := by
    rw [hEq]; simp [eval₂_neg_one_invert_int, sq]
  rw [hsq, Int.natAbs_mul, Int.natAbs_mul]
  have hε_abs : ε.natAbs = 1 := by rcases hε with rfl | rfl <;> rfl
  have hk_abs : (((-1 : ℤˣ) ^ k : ℤˣ) : ℤ).natAbs = 1 := by
    rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ k) with h | h <;> simp [h]
  rw [hε_abs, hk_abs, one_mul, one_mul, sq, Int.natAbs_mul]
  exact ⟨_, rfl⟩

/-- The trefoil Alexander polynomial `T - 1 + T⁻¹` fails the Fox–Milnor condition. -/
theorem not_isFoxMilnorLaurent_trefoilAlexanderLaurent :
    ¬ trefoilAlexanderLaurent.IsFoxMilnorLaurent := by
  have hequiv : LaurentUnitEquiv trefoilAlexanderLaurent
      (Polynomial.X ^ 2 - Polynomial.X + 1 : Polynomial ℤ).toLaurent :=
    ⟨1, -1, Or.inl rfl, by simpa using trefoilAlexanderLaurent_eq_T_mul⟩
  rw [IsFoxMilnorLaurent.congr hequiv]
  exact not_isFoxMilnorLaurent_toLaurent_X_sq_sub_X_add_one

/-- The figure-eight Alexander polynomial `-T + 3 - T⁻¹` fails the Fox–Milnor condition. -/
theorem not_isFoxMilnorLaurent_figureEightAlexanderLaurent :
    ¬ figureEightAlexanderLaurent.IsFoxMilnorLaurent := by
  intro h; have hsq := isSquare_natAbs_eval₂_neg_one_of_isFoxMilnorLaurent h
  have hev : (eval₂ (RingHom.id ℤ) (-1 : ℤˣ) figureEightAlexanderLaurent).natAbs = 5 := by
    rw [figureEightAlexanderLaurent]
    simp only [map_sub, map_add, map_neg, eval₂_T, map_ofNat]; decide
  rw [hev] at hsq; exact (by decide : Nat.Prime 5).not_isSquare hsq

/-- `Δ_{3₁}(T)²` satisfies the Fox–Milnor condition because `Δ_{3₁}(T⁻¹) = Δ_{3₁}(T)`. -/
theorem isFoxMilnorLaurent_trefoilAlexanderLaurent_sq :
    (trefoilAlexanderLaurent ^ 2).IsFoxMilnorLaurent :=
  ⟨trefoilAlexanderLaurent, 1, 0, Or.inl rfl, by simp [sq]⟩

/-- **Trefoil-square cancellation**: multiplying `P` by `Δ_{3₁}(T)² = (T - 1 + T⁻¹)²`
preserves and reflects `LaurentPolynomial.IsFoxMilnorLaurent`. -/
theorem isFoxMilnorLaurent_trefoilSq_mul_iff (P : LaurentPolynomial ℤ) :
    (trefoilAlexanderLaurent ^ 2 * P).IsFoxMilnorLaurent ↔ P.IsFoxMilnorLaurent := by
  by_cases hP0 : P = 0
  · subst hP0; simp
  · constructor
    · intro hmul
      exact (isFoxMilnorLaurent_iff_of_mul (pow_ne_zero 2 trefoilAlexanderLaurent_ne_zero)
        hP0 hmul).mp isFoxMilnorLaurent_trefoilAlexanderLaurent_sq
    · exact fun hP ↦ isFoxMilnorLaurent_trefoilAlexanderLaurent_sq.mul hP

/-- Negated form of trefoil-square cancellation for Fox–Milnor polynomials. -/
theorem not_isFoxMilnorLaurent_trefoilSq_mul_of_not {P : LaurentPolynomial ℤ}
    (hP : ¬ P.IsFoxMilnorLaurent) : ¬ (trefoilAlexanderLaurent ^ 2 * P).IsFoxMilnorLaurent :=
  fun h ↦ hP ((isFoxMilnorLaurent_trefoilSq_mul_iff P).1 h)

end FoxMilnorCancellation

end PaperLib.KnotTheory

end
