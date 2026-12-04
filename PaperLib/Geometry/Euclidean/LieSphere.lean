module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Planar Lie Sphere Geometry and the Lie Quadric

Formalizes the algebraic and projective foundations of planar Lie sphere geometry
(Benz, *Sphere Geometries of Möbius and Lie*, 2012, Chapter 2):

* **Lie quadratic and bilinear forms**: `LieSphere.lieQuadraticForm` defines the signature-$(2,3)$
  quadratic form $Q(x) = -x_0^2 - x_1^2 + x_2^2 + x_3 x_4$ on `Fin 5 → R`, together with its
  associated symmetric bilinear form `LieSphere.lieBilin`.
* **Lie quadric and oriented tangency**: `LieSphere.LieQuadric` defines the projective null quadric
  $\mathbb{L} \subset \mathbb{P}(K^5)$ and the projective-invariant oriented tangency relation
  `LieSphere.IsOrientedTangent`, along with the orientation-reversal involution
  `LieSphere.reverseOrientation` and axis-reflection involution `LieSphere.reflectSecondCoord`.
* **Classification of real oriented cycles**: `LieSphere.ofOrientedCircle`,
  `LieSphere.ofOrientedLine`, `LieSphere.pointInfinity`, and `LieSphere.realCycleClassification`
  establish the bijection between points of the real Lie quadric and oriented circles (including
  points of zero radius), oriented lines, and the point at infinity, together with exact analytic
  oriented-tangency equivalences.
* **Hermitian matrix correspondence**: `LieSphere.hermitianMatrixOfCycle` links Lie coordinates
  $[-b : -c : r : d : a] \in \mathbb{L}(\mathbb{R})$ to $2 \times 2$ indefinite complex
  Hermitian matrices in Möbius geometry.

## Main declarations

* `LieSphere.lieQuadraticForm`, `LieSphere.lieQuadraticForm_apply`, `LieSphere.lieBilin`,
  `LieSphere.lieBilin_apply`, `LieSphere.lieBilin_symm`, `LieSphere.lieBilin_self`.
* `LieSphere.LieQuadric`, `LieSphere.LieQuadric.ofVec`, `LieSphere.IsOrientedTangent`,
  `LieSphere.isOrientedTangent_ofVec_iff`, `LieSphere.isOrientedTangent_symm`.
* `LieSphere.reverseOrientation`, `LieSphere.reflectSecondCoord`,
  `LieSphere.ofOrientedCircle`, `LieSphere.ofOrientedLine`, `LieSphere.pointInfinity`,
  `LieSphere.realCycleClassification`, `LieSphere.ofOrientedCircle_isOrientedTangent_iff`,
  `LieSphere.ofOrientedCircle_isOrientedTangent_ofOrientedLine_iff`.
* `LieSphere.hermitianMatrixOfCycle`, `LieSphere.hermitianMatrixOfCycle_isHermitian`,
  `LieSphere.hermitianMatrixOfCycle_det`, `LieSphere.hermitian_quad_form_eq`.
-/

public section

open scoped LinearAlgebra.Projectivization Matrix

namespace LieSphere

section Forms

variable (R : Type*) [CommRing R]

private def lieQFun (x : Fin 5 → R) : R :=
  -(x 0) ^ 2 - (x 1) ^ 2 + (x 2) ^ 2 + x 3 * x 4

private def lieBilinAux : LinearMap.BilinForm R (Fin 5 → R) :=
  LinearMap.mk₂ R
    (fun x y ↦ -(2 * x 0 * y 0) - 2 * x 1 * y 1 + 2 * x 2 * y 2 + x 3 * y 4 + x 4 * y 3)
    (fun x₁ x₂ y ↦ by simp only [Pi.add_apply]; ring)
    (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun x y₁ y₂ ↦ by simp only [Pi.add_apply]; ring)
    (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- The planar Lie quadratic form $Q(x) = -x_0^2 - x_1^2 + x_2^2 + x_3 x_4$ on $R^5$. -/
def lieQuadraticForm : QuadraticForm R (Fin 5 → R) where
  toFun := lieQFun R
  toFun_smul a x := by
    simp only [lieQFun, Pi.smul_apply, smul_eq_mul]
    ring
  exists_companion' := ⟨lieBilinAux R, fun x y ↦ by
    simp only [lieQFun, lieBilinAux, LinearMap.mk₂_apply, Pi.add_apply]
    ring⟩

/-- Evaluation formula for `lieQuadraticForm`. -/
@[simp]
theorem lieQuadraticForm_apply (x : Fin 5 → R) :
    lieQuadraticForm R x = -(x 0) ^ 2 - (x 1) ^ 2 + (x 2) ^ 2 + x 3 * x 4 := by
  simp [lieQuadraticForm, lieQFun]

/-- Twice the Lie bilinear form on $R^5$, defined without division by $2$. -/
def twoLieBilin : LinearMap.BilinForm R (Fin 5 → R) :=
  QuadraticMap.polarBilin (lieQuadraticForm R)

/-- Evaluation formula for `twoLieBilin`. -/
@[simp]
theorem twoLieBilin_apply (x y : Fin 5 → R) :
    twoLieBilin R x y =
      -(2 * x 0 * y 0) - 2 * x 1 * y 1 + 2 * x 2 * y 2 + x 3 * y 4 + x 4 * y 3 := by
  simp only [twoLieBilin, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
    lieQuadraticForm_apply, Pi.add_apply]
  ring

/-- Symmetry of `twoLieBilin`. -/
theorem twoLieBilin_symm (x y : Fin 5 → R) :
    twoLieBilin R x y = twoLieBilin R y x := by
  simp only [twoLieBilin_apply]
  ring

/-- Diagonal evaluation of `twoLieBilin`. -/
theorem twoLieBilin_self (x : Fin 5 → R) :
    twoLieBilin R x x = 2 * lieQuadraticForm R x := by
  simp only [twoLieBilin_apply, lieQuadraticForm_apply]
  ring

/-- The normalized symmetric Lie bilinear form $B(x, y) = \frac{1}{2} \mathrm{polar}(Q)(x, y)$
when $2$ is invertible in $R$. -/
def lieBilin [Invertible (2 : R)] : LinearMap.BilinForm R (Fin 5 → R) :=
  QuadraticMap.associated (lieQuadraticForm R)

/-- Evaluation formula for `lieBilin`. -/
@[simp]
theorem lieBilin_apply [Invertible (2 : R)] (x y : Fin 5 → R) :
    lieBilin R x y =
      ⅟(2 : R) * (-(2 * x 0 * y 0) - 2 * x 1 * y 1 + 2 * x 2 * y 2 + x 3 * y 4 + x 4 * y 3) := by
  simp only [lieBilin, QuadraticMap.associated_apply, lieQuadraticForm_apply, Pi.add_apply]
  change ⅟(2 : R) * (-(x 0 + y 0) ^ 2 - (x 1 + y 1) ^ 2 + (x 2 + y 2) ^ 2 +
      (x 3 + y 3) * (x 4 + y 4) - (-x 0 ^ 2 - x 1 ^ 2 + x 2 ^ 2 + x 3 * x 4) -
    (-y 0 ^ 2 - y 1 ^ 2 + y 2 ^ 2 + y 3 * y 4)) = _
  ring

/-- Symmetry of `lieBilin`. -/
theorem lieBilin_symm [Invertible (2 : R)] (x y : Fin 5 → R) :
    lieBilin R x y = lieBilin R y x := by
  simp only [lieBilin_apply]
  congr 1
  ring

/-- Diagonal evaluation of `lieBilin`. -/
theorem lieBilin_self [Invertible (2 : R)] (x : Fin 5 → R) :
    lieBilin R x x = lieQuadraticForm R x :=
  QuadraticMap.associated_eq_self_apply R (lieQuadraticForm R) x

/-- Vanishing of `lieBilin` is equivalent to vanishing of `twoLieBilin`. -/
theorem lieBilin_eq_zero_iff [Invertible (2 : R)] [Nontrivial R] [NoZeroDivisors R]
    (x y : Fin 5 → R) :
    lieBilin R x y = 0 ↔ twoLieBilin R x y = 0 := by
  rw [lieBilin_apply, twoLieBilin_apply, mul_eq_zero]
  have hinv : (⅟(2 : R)) ≠ 0 := fun h ↦
    one_ne_zero (by rw [← mul_invOf_self (2 : R), h, mul_zero])
  simp [hinv]

end Forms

section Quadric

variable (K : Type*) [Field K]

/-- Projective predicate asserting that a point of $\mathbb{P}(K^5)$ lies on the Lie quadric. -/
def OnLieQuadric (p : ℙ K (Fin 5 → K)) : Prop :=
  Projectivization.lift (fun v ↦ lieQuadraticForm K v.1 = 0)
    (fun a b t h ↦ by
      have ha : a.1 = t • b.1 := h
      simp only [ha, lieQuadraticForm_apply, Pi.smul_apply, smul_eq_mul]
      by_cases ht : t = 0
      · exfalso
        apply a.2
        rw [ha, ht, zero_smul]
      · have hsq : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
        apply propext
        constructor
        · intro h1
          have h2 : t ^ 2 * (-(b.1 0) ^ 2 - (b.1 1) ^ 2 + (b.1 2) ^ 2 + b.1 3 * b.1 4) = 0 := by
            linear_combination h1
          exact (mul_eq_zero.mp h2).resolve_left hsq
        · intro h1
          linear_combination t ^ 2 * h1)
    p

@[simp]
theorem onLieQuadric_mk_iff (v : Fin 5 → K) (hv : v ≠ 0) :
    OnLieQuadric K (Projectivization.mk K v hv) ↔ lieQuadraticForm K v = 0 :=
  Iff.rfl

/-- The projective Lie quadric $\mathbb{L} \subset \mathbb{P}(K^5)$, parameterizing oriented
cycles in planar Lie sphere geometry. -/
@[ext]
structure LieQuadric where
  /-- The underlying point in $\mathbb{P}(K^5)$. -/
  toProj : ℙ K (Fin 5 → K)
  /-- Null condition with respect to the Lie quadratic form. -/
  onQuadric : OnLieQuadric K toProj

namespace LieQuadric

/-- Construct a point on the Lie quadric from a nonzero null vector in $K^5$. -/
def ofVec (v : Fin 5 → K) (hv : v ≠ 0) (hQ : lieQuadraticForm K v = 0) : LieQuadric K :=
  ⟨Projectivization.mk K v hv, hQ⟩

@[simp]
theorem toProj_ofVec (v : Fin 5 → K) (hv : v ≠ 0) (hQ : lieQuadraticForm K v = 0) :
    (ofVec K v hv hQ).toProj = Projectivization.mk K v hv := by
  simp [ofVec]

/-- Equality of two Lie quadric points constructed from nonzero null vectors. -/
theorem ofVec_eq_ofVec_iff (v w : Fin 5 → K) (hv : v ≠ 0) (hw : w ≠ 0)
    (hQv : lieQuadraticForm K v = 0) (hQw : lieQuadraticForm K w = 0) :
    ofVec K v hv hQv = ofVec K w hw hQw ↔ ∃ t : K, t ≠ 0 ∧ t • w = v := by
  rw [LieQuadric.ext_iff, toProj_ofVec, toProj_ofVec, Projectivization.mk_eq_mk_iff]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a.val, a.ne_zero, ha⟩
  · rintro ⟨t, ht, htw⟩
    exact ⟨Units.mk0 t ht, htw⟩

end LieQuadric

variable {K}

/-- Two oriented cycles $p, q \in \mathbb{L}$ are *orientedly tangent* when their representatives
are orthogonal under the Lie bilinear form (`twoLieBilin K = 0`). -/
def IsOrientedTangent (p q : LieQuadric K) : Prop :=
  twoLieBilin K p.toProj.rep q.toProj.rep = 0

/-- Characterizes `IsOrientedTangent` on arbitrary nonzero homogeneous representatives. -/
theorem isOrientedTangent_ofVec_iff (v w : Fin 5 → K) (hv : v ≠ 0) (hw : w ≠ 0)
    (hQv : lieQuadraticForm K v = 0) (hQw : lieQuadraticForm K w = 0) :
    IsOrientedTangent (LieQuadric.ofVec K v hv hQv) (LieQuadric.ofVec K w hw hQw) ↔
      twoLieBilin K v w = 0 := by
  unfold IsOrientedTangent
  have hp : (LieQuadric.ofVec K v hv hQv).toProj.rep ≠ 0 := Projectivization.rep_ne_zero _
  have hq : (LieQuadric.ofVec K w hw hQw).toProj.rep ≠ 0 := Projectivization.rep_ne_zero _
  have hrep1 : Projectivization.mk K (LieQuadric.ofVec K v hv hQv).toProj.rep hp =
      Projectivization.mk K v hv := Projectivization.mk_rep _
  have hrep2 : Projectivization.mk K (LieQuadric.ofVec K w hw hQw).toProj.rep hq =
      Projectivization.mk K w hw := Projectivization.mk_rep _
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff K _ _ hp hv).mp hrep1
  obtain ⟨b, hb⟩ := (Projectivization.mk_eq_mk_iff K _ _ hq hw).mp hrep2
  rw [← ha, ← hb]
  simp only [twoLieBilin_apply, Units.smul_def, Pi.smul_apply, smul_eq_mul]
  have hfac :
      -(2 * (a.val * v 0) * (b.val * w 0)) - 2 * (a.val * v 1) * (b.val * w 1) +
          2 * (a.val * v 2) * (b.val * w 2) +
          (a.val * v 3) * (b.val * w 4) + (a.val * v 4) * (b.val * w 3) =
        (a.val * b.val) *
          (-(2 * v 0 * w 0) - 2 * v 1 * w 1 + 2 * v 2 * w 2 + v 3 * w 4 + v 4 * w 3) := by
    ring
  rw [hfac, mul_eq_zero]
  simp [a.ne_zero, b.ne_zero]

/-- Every point on the Lie quadric is self-tangent (`IsOrientedTangent p p`). -/
theorem isOrientedTangent_refl (p : LieQuadric K) : IsOrientedTangent p p := by
  unfold IsOrientedTangent
  rw [twoLieBilin_self]
  have h : OnLieQuadric K p.toProj := p.onQuadric
  rw [← Projectivization.mk_rep p.toProj, onLieQuadric_mk_iff] at h
  rw [h, mul_zero]

/-- Oriented tangency is symmetric. -/
theorem isOrientedTangent_symm {p q : LieQuadric K} (h : IsOrientedTangent p q) :
    IsOrientedTangent q p := by
  unfold IsOrientedTangent at h ⊢
  rwa [twoLieBilin_symm]

variable (K)

private def revLinearMap : (Fin 5 → K) →ₗ[K] (Fin 5 → K) where
  toFun v := ![v 0, v 1, -v 2, v 3, v 4]
  map_add' v w := by
    ext i
    fin_cases i <;> simp [neg_add_rev, add_comm]
  map_smul' c v := by
    ext i
    fin_cases i <;> simp

private lemma revLinearMap_injective : Function.Injective (revLinearMap K) := by
  intro v w h
  ext i
  fin_cases i
  · exact congr_fun h 0
  · exact congr_fun h 1
  · exact neg_inj.mp (congr_fun h 2)
  · exact congr_fun h 3
  · exact congr_fun h 4

private lemma revLinearMap_quad (v : Fin 5 → K) (hQ : lieQuadraticForm K v = 0) :
    lieQuadraticForm K (revLinearMap K v) = 0 := by
  simp only [lieQuadraticForm_apply, revLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.cons_val, neg_sq] at hQ ⊢
  exact hQ

private def revFun (p : LieQuadric K) : LieQuadric K where
  toProj := p.toProj.map (revLinearMap K) (revLinearMap_injective K)
  onQuadric := by
    have hQp : lieQuadraticForm K p.toProj.rep = 0 := by
      have hp := p.onQuadric
      rwa [← Projectivization.mk_rep p.toProj, onLieQuadric_mk_iff] at hp
    have hrep := Projectivization.mk_rep p.toProj
    rw [← hrep, Projectivization.map_mk, onLieQuadric_mk_iff]
    exact revLinearMap_quad K p.toProj.rep hQp

private lemma revFun_involutive (p : LieQuadric K) : revFun K (revFun K p) = p := by
  ext
  change (p.toProj.map (revLinearMap K) (revLinearMap_injective K)).map
    (revLinearMap K) (revLinearMap_injective K) = p.toProj
  have hrep := Projectivization.mk_rep p.toProj
  rw [← hrep, Projectivization.map_mk, Projectivization.map_mk, Projectivization.mk_eq_mk_iff]
  refine ⟨1, ?_⟩
  ext i
  fin_cases i <;> simp [revLinearMap]

/-- Orientation-reversal involution on the Lie quadric, negating the radius/orientation
coordinate $x_2 \mapsto -x_2$. -/
def reverseOrientation : LieQuadric K ≃ LieQuadric K where
  toFun := revFun K
  invFun := revFun K
  left_inv := revFun_involutive K
  right_inv := revFun_involutive K

@[simp]
theorem reverseOrientation_ofVec (v : Fin 5 → K) (hv : v ≠ 0) (hQ : lieQuadraticForm K v = 0) :
    reverseOrientation K (LieQuadric.ofVec K v hv hQ) =
      LieQuadric.ofVec K ![v 0, v 1, -v 2, v 3, v 4]
        (by
          intro h
          apply hv
          ext i
          fin_cases i
          · exact congr_fun h 0
          · exact congr_fun h 1
          · have h2 := congr_fun h 2
            simp only [Matrix.cons_val, Pi.zero_apply, neg_eq_zero] at h2
            exact h2
          · exact congr_fun h 3
          · exact congr_fun h 4)
        (by
          simp only [lieQuadraticForm_apply, Matrix.cons_val, neg_sq] at hQ ⊢
          exact hQ) := by
  simp [reverseOrientation, revFun, LieQuadric.ofVec, revLinearMap, Projectivization.map_mk]

@[simp]
theorem reverseOrientation_symm_eq :
    (reverseOrientation K).symm = reverseOrientation K :=
  Equiv.ext fun _ ↦ rfl

@[simp]
theorem reverseOrientation_reverseOrientation (p : LieQuadric K) :
    reverseOrientation K (reverseOrientation K p) = p :=
  revFun_involutive K p

/-- Orientation reversal preserves oriented tangency. -/
theorem isOrientedTangent_reverseOrientation_iff (p q : LieQuadric K) :
    IsOrientedTangent (reverseOrientation K p) (reverseOrientation K q) ↔
      IsOrientedTangent p q := by
  obtain ⟨tp, hp⟩ := p
  obtain ⟨tq, hq⟩ := q
  have hvp : tp.rep ≠ 0 := Projectivization.rep_ne_zero tp
  have hvq : tq.rep ≠ 0 := Projectivization.rep_ne_zero tq
  have hQp : lieQuadraticForm K tp.rep = 0 := by
    rwa [← Projectivization.mk_rep tp, onLieQuadric_mk_iff] at hp
  have hQq : lieQuadraticForm K tq.rep = 0 := by
    rwa [← Projectivization.mk_rep tq, onLieQuadric_mk_iff] at hq
  have hp_eq : (⟨tp, hp⟩ : LieQuadric K) = LieQuadric.ofVec K tp.rep hvp hQp := by
    ext; exact (Projectivization.mk_rep tp).symm
  have hq_eq : (⟨tq, hq⟩ : LieQuadric K) = LieQuadric.ofVec K tq.rep hvq hQq := by
    ext; exact (Projectivization.mk_rep tq).symm
  rw [hp_eq, hq_eq, reverseOrientation_ofVec, reverseOrientation_ofVec,
    isOrientedTangent_ofVec_iff, isOrientedTangent_ofVec_iff]
  simp only [twoLieBilin_apply, Matrix.cons_val]
  constructor <;> intro h <;> linear_combination h

private def reflLinearMap : (Fin 5 → K) →ₗ[K] (Fin 5 → K) where
  toFun v := ![v 0, -v 1, v 2, v 3, v 4]
  map_add' v w := by
    ext i
    fin_cases i <;> simp [neg_add_rev, add_comm]
  map_smul' c v := by
    ext i
    fin_cases i <;> simp

private lemma reflLinearMap_injective : Function.Injective (reflLinearMap K) := by
  intro v w h
  ext i
  fin_cases i
  · exact congr_fun h 0
  · exact neg_inj.mp (congr_fun h 1)
  · exact congr_fun h 2
  · exact congr_fun h 3
  · exact congr_fun h 4

private lemma reflLinearMap_quad (v : Fin 5 → K) (hQ : lieQuadraticForm K v = 0) :
    lieQuadraticForm K (reflLinearMap K v) = 0 := by
  simp only [lieQuadraticForm_apply, reflLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.cons_val, neg_sq] at hQ ⊢
  exact hQ

private def reflFun (p : LieQuadric K) : LieQuadric K where
  toProj := p.toProj.map (reflLinearMap K) (reflLinearMap_injective K)
  onQuadric := by
    have hQp : lieQuadraticForm K p.toProj.rep = 0 := by
      have hp := p.onQuadric
      rwa [← Projectivization.mk_rep p.toProj, onLieQuadric_mk_iff] at hp
    have hrep := Projectivization.mk_rep p.toProj
    rw [← hrep, Projectivization.map_mk, onLieQuadric_mk_iff]
    exact reflLinearMap_quad K p.toProj.rep hQp

private lemma reflFun_involutive (p : LieQuadric K) : reflFun K (reflFun K p) = p := by
  ext
  change (p.toProj.map (reflLinearMap K) (reflLinearMap_injective K)).map
    (reflLinearMap K) (reflLinearMap_injective K) = p.toProj
  have hrep := Projectivization.mk_rep p.toProj
  rw [← hrep, Projectivization.map_mk, Projectivization.map_mk, Projectivization.mk_eq_mk_iff]
  refine ⟨1, ?_⟩
  ext i
  fin_cases i <;> simp [reflLinearMap]

/-- Reflection involution on the Lie quadric across the first coordinate axis, negating
the second center coordinate $x_1 \mapsto -x_1$. -/
def reflectSecondCoord : LieQuadric K ≃ LieQuadric K where
  toFun := reflFun K
  invFun := reflFun K
  left_inv := reflFun_involutive K
  right_inv := reflFun_involutive K

@[simp]
theorem reflectSecondCoord_ofVec (v : Fin 5 → K) (hv : v ≠ 0) (hQ : lieQuadraticForm K v = 0) :
    reflectSecondCoord K (LieQuadric.ofVec K v hv hQ) =
      LieQuadric.ofVec K ![v 0, -v 1, v 2, v 3, v 4]
        (by
          intro h
          apply hv
          ext i
          fin_cases i
          · exact congr_fun h 0
          · have h1 := congr_fun h 1
            simp only [Matrix.cons_val, Pi.zero_apply, neg_eq_zero] at h1
            exact h1
          · exact congr_fun h 2
          · exact congr_fun h 3
          · exact congr_fun h 4)
        (by
          simp only [lieQuadraticForm_apply, Matrix.cons_val, neg_sq] at hQ ⊢
          exact hQ) := by
  simp [reflectSecondCoord, reflFun, LieQuadric.ofVec, reflLinearMap, Projectivization.map_mk]

@[simp]
theorem reflectSecondCoord_symm_eq :
    (reflectSecondCoord K).symm = reflectSecondCoord K :=
  Equiv.ext fun _ ↦ rfl

@[simp]
theorem reflectSecondCoord_reflectSecondCoord (p : LieQuadric K) :
    reflectSecondCoord K (reflectSecondCoord K p) = p :=
  reflFun_involutive K p

/-- Reflection across the first coordinate axis preserves oriented tangency. -/
theorem isOrientedTangent_reflectSecondCoord_iff (p q : LieQuadric K) :
    IsOrientedTangent (reflectSecondCoord K p) (reflectSecondCoord K q) ↔
      IsOrientedTangent p q := by
  obtain ⟨tp, hp⟩ := p
  obtain ⟨tq, hq⟩ := q
  have hvp : tp.rep ≠ 0 := Projectivization.rep_ne_zero tp
  have hvq : tq.rep ≠ 0 := Projectivization.rep_ne_zero tq
  have hQp : lieQuadraticForm K tp.rep = 0 := by
    rwa [← Projectivization.mk_rep tp, onLieQuadric_mk_iff] at hp
  have hQq : lieQuadraticForm K tq.rep = 0 := by
    rwa [← Projectivization.mk_rep tq, onLieQuadric_mk_iff] at hq
  have hp_eq : (⟨tp, hp⟩ : LieQuadric K) = LieQuadric.ofVec K tp.rep hvp hQp := by
    ext; exact (Projectivization.mk_rep tp).symm
  have hq_eq : (⟨tq, hq⟩ : LieQuadric K) = LieQuadric.ofVec K tq.rep hvq hQq := by
    ext; exact (Projectivization.mk_rep tq).symm
  rw [hp_eq, hq_eq, reflectSecondCoord_ofVec, reflectSecondCoord_ofVec,
    isOrientedTangent_ofVec_iff, isOrientedTangent_ofVec_iff]
  simp only [twoLieBilin_apply, Matrix.cons_val]
  constructor <;> intro h <;> linear_combination h

/-- `reflectSecondCoord` and `reverseOrientation` commute. -/
theorem reflectSecondCoord_reverseOrientation_comm (p : LieQuadric K) :
    reflectSecondCoord K (reverseOrientation K p) =
      reverseOrientation K (reflectSecondCoord K p) := by
  obtain ⟨tp, hp⟩ := p
  have hvp : tp.rep ≠ 0 := Projectivization.rep_ne_zero tp
  have hQp : lieQuadraticForm K tp.rep = 0 := by
    rwa [← Projectivization.mk_rep tp, onLieQuadric_mk_iff] at hp
  have hp_eq : (⟨tp, hp⟩ : LieQuadric K) = LieQuadric.ofVec K tp.rep hvp hQp := by
    ext; exact (Projectivization.mk_rep tp).symm
  rw [hp_eq, reverseOrientation_ofVec, reflectSecondCoord_ofVec, reflectSecondCoord_ofVec,
    reverseOrientation_ofVec, LieQuadric.ofVec_eq_ofVec_iff]
  refine ⟨1, one_ne_zero, ?_⟩
  ext i
  fin_cases i <;> simp

end Quadric

section RealClassification

private lemma circleVec_ne_zero (c₀ c₁ r : ℝ) :
    (![c₀, c₁, r, c₀ ^ 2 + c₁ ^ 2 - r ^ 2, 1] : Fin 5 → ℝ) ≠ 0 := by
  intro h
  have h4 := congr_fun h 4
  simp at h4

private lemma circleVec_quad (c₀ c₁ r : ℝ) :
    lieQuadraticForm ℝ ![c₀, c₁, r, c₀ ^ 2 + c₁ ^ 2 - r ^ 2, 1] = 0 := by
  simp only [lieQuadraticForm_apply, Matrix.cons_val]
  ring

/-- The point on the real Lie quadric representing the oriented circle with center `(c₀, c₁)`,
radius `|r|`, and signed radius `r` (`r = 0` gives the Euclidean point `(c₀, c₁)`). -/
noncomputable def ofOrientedCircle (c₀ c₁ r : ℝ) : LieQuadric ℝ :=
  LieQuadric.ofVec ℝ ![c₀, c₁, r, c₀ ^ 2 + c₁ ^ 2 - r ^ 2, 1]
    (circleVec_ne_zero c₀ c₁ r) (circleVec_quad c₀ c₁ r)

/-- Unfolding lemma for `ofOrientedCircle`. -/
theorem ofOrientedCircle_def (c₀ c₁ r : ℝ) :
    ofOrientedCircle c₀ c₁ r =
      LieQuadric.ofVec ℝ ![c₀, c₁, r, c₀ ^ 2 + c₁ ^ 2 - r ^ 2, 1]
        (by intro h; have h4 := congr_fun h 4; simp at h4)
        (by simp only [lieQuadraticForm_apply, Matrix.cons_val]; ring) := by
  unfold ofOrientedCircle
  rfl

private lemma lineVec_ne_zero (n₀ n₁ d : ℝ) :
    (![n₀, n₁, 1, d, 0] : Fin 5 → ℝ) ≠ 0 := by
  intro h
  have h2 := congr_fun h 2
  simp at h2

private lemma lineVec_quad (n₀ n₁ d : ℝ) (hn : n₀ ^ 2 + n₁ ^ 2 = 1) :
    lieQuadraticForm ℝ ![n₀, n₁, 1, d, 0] = 0 := by
  simp only [lieQuadraticForm_apply, Matrix.cons_val]
  linear_combination -hn

/-- The point on the real Lie quadric representing the oriented line with unit normal `(n₀, n₁)`
(`n₀^2 + n₁^2 = 1`) and offset parameter `d`. -/
noncomputable def ofOrientedLine (n₀ n₁ d : ℝ) (hn : n₀ ^ 2 + n₁ ^ 2 = 1) : LieQuadric ℝ :=
  LieQuadric.ofVec ℝ ![n₀, n₁, 1, d, 0] (lineVec_ne_zero n₀ n₁ d) (lineVec_quad n₀ n₁ d hn)

/-- Unfolding lemma for `ofOrientedLine`. -/
theorem ofOrientedLine_def (n₀ n₁ d : ℝ) (hn : n₀ ^ 2 + n₁ ^ 2 = 1) :
    ofOrientedLine n₀ n₁ d hn =
      LieQuadric.ofVec ℝ ![n₀, n₁, 1, d, 0]
        (by intro h; have h2 := congr_fun h 2; simp at h2)
        (by simp only [lieQuadraticForm_apply, Matrix.cons_val]; linear_combination -hn) := by
  unfold ofOrientedLine
  rfl

private lemma infVec_ne_zero : (![0, 0, 0, 1, 0] : Fin 5 → ℝ) ≠ 0 := by
  intro h
  have h3 := congr_fun h 3
  simp at h3

private lemma infVec_quad : lieQuadraticForm ℝ ![0, 0, 0, 1, 0] = 0 := by
  simp [lieQuadraticForm_apply]

/-- The point at infinity `[0 : 0 : 0 : 1 : 0]` on the real Lie quadric. -/
noncomputable def pointInfinity : LieQuadric ℝ :=
  LieQuadric.ofVec ℝ ![0, 0, 0, 1, 0] infVec_ne_zero infVec_quad

/-- Unfolding lemma for `pointInfinity`. -/
theorem pointInfinity_def :
    pointInfinity =
      LieQuadric.ofVec ℝ ![0, 0, 0, 1, 0]
        (by intro h; have h3 := congr_fun h 3; simp at h3)
        (by simp [lieQuadraticForm_apply]) := by
  unfold pointInfinity
  rfl

/-- Two oriented circles are orientedly tangent iff `(c₁ - c₂)^2 + (d₁ - d₂)^2 = (r₁ - r₂)^2`. -/
theorem ofOrientedCircle_isOrientedTangent_iff (c₁ d₁ r₁ c₂ d₂ r₂ : ℝ) :
    IsOrientedTangent (ofOrientedCircle c₁ d₁ r₁) (ofOrientedCircle c₂ d₂ r₂) ↔
      (c₁ - c₂) ^ 2 + (d₁ - d₂) ^ 2 = (r₁ - r₂) ^ 2 := by
  unfold ofOrientedCircle
  rw [isOrientedTangent_ofVec_iff]
  simp only [twoLieBilin_apply, Matrix.cons_val]
  constructor <;> intro h <;> linear_combination h

/-- An oriented circle `(c₀, c₁, r)` is orientedly tangent to an oriented line `(n₀, n₁, d)` iff
`n₀ * c₀ + n₁ * c₁ - d / 2 = r`. -/
theorem ofOrientedCircle_isOrientedTangent_ofOrientedLine_iff
    (c₀ c₁ r n₀ n₁ d : ℝ) (hn : n₀ ^ 2 + n₁ ^ 2 = 1) :
    IsOrientedTangent (ofOrientedCircle c₀ c₁ r) (ofOrientedLine n₀ n₁ d hn) ↔
      n₀ * c₀ + n₁ * c₁ - d / 2 = r := by
  unfold ofOrientedCircle ofOrientedLine
  rw [isOrientedTangent_ofVec_iff]
  simp only [twoLieBilin_apply, Matrix.cons_val]
  constructor <;> intro h <;> linarith

/-- Two oriented lines are orientedly tangent iff they share the same unit normal. -/
theorem ofOrientedLine_isOrientedTangent_iff
    (n₀ n₁ d₁ m₀ m₁ d₂ : ℝ) (hn : n₀ ^ 2 + n₁ ^ 2 = 1) (hm : m₀ ^ 2 + m₁ ^ 2 = 1) :
    IsOrientedTangent (ofOrientedLine n₀ n₁ d₁ hn) (ofOrientedLine m₀ m₁ d₂ hm) ↔
      n₀ = m₀ ∧ n₁ = m₁ := by
  unfold ofOrientedLine
  rw [isOrientedTangent_ofVec_iff]
  simp only [twoLieBilin_apply, Matrix.cons_val]
  constructor
  · intro h
    have hsq : (n₀ - m₀) ^ 2 + (n₁ - m₁) ^ 2 = 0 := by
      linear_combination hn + hm + h
    have h0 : n₀ - m₀ = 0 := by nlinarith [sq_nonneg (n₀ - m₀), sq_nonneg (n₁ - m₁)]
    have h1 : n₁ - m₁ = 0 := by nlinarith [sq_nonneg (n₀ - m₀), sq_nonneg (n₁ - m₁)]
    exact ⟨sub_eq_zero.mp h0, sub_eq_zero.mp h1⟩
  · rintro ⟨rfl, rfl⟩
    linear_combination -2 * hn

/-- Classification of points on the real Lie quadric into oriented circles (including points),
oriented lines, and the point at infinity (Benz 2012, Chapter 2). -/
theorem realCycleClassification (p : LieQuadric ℝ) :
    (∃ c₀ c₁ r : ℝ, p = ofOrientedCircle c₀ c₁ r) ∨
      (∃ (n₀ n₁ d : ℝ) (hn : n₀ ^ 2 + n₁ ^ 2 = 1), p = ofOrientedLine n₀ n₁ d hn) ∨
      p = pointInfinity := by
  obtain ⟨tp, hp⟩ := p
  have hv : tp.rep ≠ 0 := Projectivization.rep_ne_zero tp
  have hQ : lieQuadraticForm ℝ tp.rep = 0 := by
    rwa [← Projectivization.mk_rep tp, onLieQuadric_mk_iff] at hp
  have hp_eq : (⟨tp, hp⟩ : LieQuadric ℝ) = LieQuadric.ofVec ℝ tp.rep hv hQ := by
    ext; exact (Projectivization.mk_rep tp).symm
  rw [hp_eq]
  simp only [lieQuadraticForm_apply] at hQ
  by_cases h4 : tp.rep 4 = 0
  · rw [h4, mul_zero, add_zero] at hQ
    by_cases h2 : tp.rep 2 = 0
    · rw [h2] at hQ
      have h0 : tp.rep 0 = 0 := by nlinarith [sq_nonneg (tp.rep 0), sq_nonneg (tp.rep 1)]
      have h1 : tp.rep 1 = 0 := by nlinarith [sq_nonneg (tp.rep 0), sq_nonneg (tp.rep 1)]
      have h3 : tp.rep 3 ≠ 0 := by
        intro h3
        apply hv
        ext i
        fin_cases i <;> simp [h0, h1, h2, h3, h4]
      right; right
      unfold pointInfinity
      rw [LieQuadric.ofVec_eq_ofVec_iff]
      refine ⟨tp.rep 3, h3, ?_⟩
      ext i
      fin_cases i <;> simp [h0, h1, h2, h4]
    · right; left
      have hn : (tp.rep 0 / tp.rep 2) ^ 2 + (tp.rep 1 / tp.rep 2) ^ 2 = 1 := by
        field_simp [h2]
        linarith
      refine ⟨tp.rep 0 / tp.rep 2, tp.rep 1 / tp.rep 2, tp.rep 3 / tp.rep 2, hn, ?_⟩
      unfold ofOrientedLine
      rw [LieQuadric.ofVec_eq_ofVec_iff]
      refine ⟨tp.rep 2, h2, ?_⟩
      ext i
      fin_cases i <;> simp [h4] <;> field_simp [h2]
  · left
    refine ⟨tp.rep 0 / tp.rep 4, tp.rep 1 / tp.rep 4, tp.rep 2 / tp.rep 4, ?_⟩
    unfold ofOrientedCircle
    rw [LieQuadric.ofVec_eq_ofVec_iff]
    refine ⟨tp.rep 4, h4, ?_⟩
    ext i
    fin_cases i <;> simp
    · field_simp [h4]
    · field_simp [h4]
    · field_simp [h4]
    · field_simp [h4]
      linear_combination -hQ

/-- The three classes in `realCycleClassification` are pairwise disjoint. -/
theorem ofOrientedCircle_ne_ofOrientedLine (c₀ c₁ r n₀ n₁ d : ℝ) (hn : n₀ ^ 2 + n₁ ^ 2 = 1) :
    ofOrientedCircle c₀ c₁ r ≠ ofOrientedLine n₀ n₁ d hn := by
  intro h
  unfold ofOrientedCircle ofOrientedLine at h
  rw [LieQuadric.ofVec_eq_ofVec_iff] at h
  rcases h with ⟨t, _, hvec⟩
  have h4 := congr_fun hvec 4
  simp at h4

/-- `ofOrientedCircle` is distinct from `pointInfinity`. -/
theorem ofOrientedCircle_ne_pointInfinity (c₀ c₁ r : ℝ) :
    ofOrientedCircle c₀ c₁ r ≠ pointInfinity := by
  intro h
  unfold ofOrientedCircle pointInfinity at h
  rw [LieQuadric.ofVec_eq_ofVec_iff] at h
  rcases h with ⟨t, _, hvec⟩
  have h4 := congr_fun hvec 4
  simp at h4

/-- `ofOrientedLine` is distinct from `pointInfinity`. -/
theorem ofOrientedLine_ne_pointInfinity (n₀ n₁ d : ℝ) (hn : n₀ ^ 2 + n₁ ^ 2 = 1) :
    ofOrientedLine n₀ n₁ d hn ≠ pointInfinity := by
  intro h
  unfold ofOrientedLine pointInfinity at h
  rw [LieQuadric.ofVec_eq_ofVec_iff] at h
  rcases h with ⟨t, _, hvec⟩
  have h2 := congr_fun hvec 2
  simp at h2

end RealClassification

section HermitianCorrespondence

/-- The $2 \times 2$ complex Hermitian matrix representing the unoriented cycle underlying
Lie coordinates `[-b : -c : r : d : a]` in Möbius geometry (Benz 2012, Chapter 2). -/
noncomputable def hermitianMatrixOfCycle (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(a : ℂ), (-b : ℂ) + (c : ℂ) * Complex.I;
     (-b : ℂ) - (c : ℂ) * Complex.I, (d : ℂ)]

/-- `hermitianMatrixOfCycle` is Hermitian. -/
theorem hermitianMatrixOfCycle_isHermitian (a b c d : ℝ) :
    (hermitianMatrixOfCycle a b c d).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hermitianMatrixOfCycle, Matrix.conjTranspose_apply, Complex.conj_I, sub_eq_add_neg]

/-- Determinant of `hermitianMatrixOfCycle a b c d` equals `a * d - (b^2 + c^2)`. -/
theorem hermitianMatrixOfCycle_det (a b c d : ℝ) :
    (hermitianMatrixOfCycle a b c d).det = ((a * d - (b ^ 2 + c ^ 2) : ℝ) : ℂ) := by
  simp only [hermitianMatrixOfCycle, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one]
  push_cast
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (c : ℂ) ^ 2 * hI

/-- Null condition on `[-b, -c, r, d, a]` expresses `r^2 = -det(H)`. -/
theorem lieQuadraticForm_cycle_eq_zero_iff (a b c d r : ℝ) :
    lieQuadraticForm ℝ ![-b, -c, r, d, a] = 0 ↔ r ^ 2 = -(a * d - (b ^ 2 + c ^ 2)) := by
  simp only [lieQuadraticForm_apply, Matrix.cons_val]
  constructor <;> intro h <;> linear_combination h

/-- Incidence of $z = x + i y \in \mathbb{C}$ with the Hermitian cycle matrix $H$ expands to
the Euclidean circle/line equation $a(x^2 + y^2) - 2bx - 2cy + d = 0$. -/
theorem hermitian_quad_form_eq (a b c d x y : ℝ) :
    star (![(x : ℂ) + (y : ℂ) * Complex.I, 1]) ⬝ᵥ
        (hermitianMatrixOfCycle a b c d).mulVec ![(x : ℂ) + (y : ℂ) * Complex.I, 1] =
      ((a * (x ^ 2 + y ^ 2) - 2 * b * x + 2 * c * y + d : ℝ) : ℂ) := by
  simp only [hermitianMatrixOfCycle, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
    Pi.star_apply, Complex.star_def, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_fin_one, Matrix.cons_val_one, map_add, map_mul, map_one, Complex.conj_ofReal,
    Complex.conj_I]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

end HermitianCorrespondence

end LieSphere
