module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet

/-!
# Signed-Permutation Octahedral Symmetry and Axial Lebedev Quadrature on $S^2$

This module develops the hyperoctahedral (signed-permutation) group $B_n$, its orthogonal action on
Euclidean space and round spheres, and the 6-node axial octahedral Lebedev rule on
$S^2 \subset \mathbb{R}^3$.

## Main declarations

* `EuclideanGeometry.SignedPerm`, `EuclideanGeometry.SignedPerm.card_signedPerm`,
  `EuclideanGeometry.SignedPerm.card_signedPerm_three`: group $B_n$ of order $n! \, 2^n$ (`48`).
* `EuclideanGeometry.SignedPerm.toLinearIsometryEquiv`,
  `EuclideanGeometry.SignedPerm.toLinearIsometryEquivHom`,
  `EuclideanGeometry.SignedPerm.toSphereEquiv`: isometric Euclidean and spherical actions.
* `EuclideanGeometry.SignedPerm.toMatrix`, `EuclideanGeometry.SignedPerm.toOrthogonalGroupHom`,
  `EuclideanGeometry.SignedPerm.IsProperRotation`,
  `EuclideanGeometry.SignedPerm.card_properRotation_three`,
  `EuclideanGeometry.SignedPerm.exists_proper_and_improper_signedPerm_three`: $O(n,\mathbb{R})$
  realization, proper rotations (`24` in $B_3$), and witnesses.
* `EuclideanGeometry.lebedevAxialNodes`, `EuclideanGeometry.lebedevAxialWeight`,
  `EuclideanGeometry.toSphereEquiv_lebedevAxialNodes`,
  `EuclideanGeometry.sum_lebedevAxialWeight_mul_comp_toSphereEquiv`: 6-node axial Lebedev rule.
* `EuclideanGeometry.toSphere_volume_finThree_real_univ`,
  `EuclideanGeometry.sum_lebedevAxialWeight_mul_eval_eq_integral_of_totalDegree_le_three`,
  `EuclideanGeometry.integral_coord_pow_four_toSphere_finThree`,
  `EuclideanGeometry.sum_lebedevAxialWeight_mul_coord_two_pow_four_ne_integral`,
  `EuclideanGeometry.exists_mvPolynomial_totalDegree_four_ne_integral`: degree-$\le 3$ exactness
  and degree-4 separation witness ($4\pi/3 \ne 4\pi/5$).
-/

@[expose] public section

open MeasureTheory Metric
open scoped ENNReal Matrix

namespace EuclideanGeometry

/-! ### Section 1: Hyperoctahedral signed-permutation group -/

/-- The hyperoctahedral (signed-permutation) group $B_n$ of degree `n`: permutations of `Fin n`
paired with coordinate sign-flip indicators. -/
@[ext]
structure SignedPerm (n : ℕ) where
  /-- The underlying coordinate permutation. -/
  perm : Equiv.Perm (Fin n)
  /-- Coordinate sign-flip indicators (`true` negates the target coordinate). -/
  signs : Fin n → Bool

namespace SignedPerm

section GroupStructure

variable {n : ℕ}

/-- Decidable equality on `SignedPerm n`. -/
instance instDecidableEq (n : ℕ) : DecidableEq (SignedPerm n)
  | ⟨p₁, s₁⟩, ⟨p₂, s₂⟩ =>
    if hp : p₁ = p₂ then
      if hs : s₁ = s₂ then isTrue (by rw [hp, hs])
      else isFalse (fun h ↦ hs (congrArg SignedPerm.signs h))
    else isFalse (fun h ↦ hp (congrArg SignedPerm.perm h))

/-- Real sign factor (`1` or `-1`) at target coordinate `i` of a signed permutation `g`. -/
noncomputable def sign (g : SignedPerm n) (i : Fin n) : ℝ := if g.signs i then -1 else 1

/-- Definitional equation for `SignedPerm.sign`. -/
theorem sign_def (g : SignedPerm n) (i : Fin n) :
    g.sign i = if g.signs i then (-1 : ℝ) else 1 := rfl

@[simp] theorem sign_sq (g : SignedPerm n) (i : Fin n) : g.sign i ^ 2 = 1 := by
  rw [sign_def]; cases g.signs i <;> norm_num

/-- Every coordinate sign factor of `g` is nonzero. -/
theorem sign_ne_zero (g : SignedPerm n) (i : Fin n) : g.sign i ≠ 0 := by
  rw [sign_def]; cases g.signs i <;> norm_num

/-- Finite enumeration of `SignedPerm n`. -/
instance instFintype (n : ℕ) : Fintype (SignedPerm n) :=
  Fintype.ofEquiv (Equiv.Perm (Fin n) × (Fin n → Bool))
    (Equiv.mk (fun p ↦ ⟨p.1, p.2⟩) (fun g ↦ (g.perm, g.signs)) (fun _ ↦ rfl) (fun _ ↦ rfl))

/-- The hyperoctahedral group `SignedPerm n` has cardinality `n! * 2 ^ n`. -/
theorem card_signedPerm (n : ℕ) : Fintype.card (SignedPerm n) = n.factorial * 2 ^ n := by
  rw [Fintype.card_congr (Equiv.mk (fun g : SignedPerm n ↦ (g.perm, g.signs))
    (fun p ↦ ⟨p.1, p.2⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)),
    Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

/-- The full octahedral symmetry group `SignedPerm 3` has order `48`. -/
theorem card_signedPerm_three : Fintype.card (SignedPerm 3) = 48 := by
  rw [card_signedPerm]; norm_num

private lemma perm_symm_one : (1 : Equiv.Perm (Fin n)).symm = 1 := rfl

private lemma perm_symm_mul (a b : Equiv.Perm (Fin n)) : (a * b).symm = b.symm * a.symm := rfl

private lemma perm_symm_inv (a : Equiv.Perm (Fin n)) : a⁻¹.symm = a := rfl

/-- Group structure on `SignedPerm n` realizing
$B_n \cong S_n \ltimes (\mathbb{Z}/2\mathbb{Z})^n$. -/
instance instGroup (n : ℕ) : Group (SignedPerm n) where
  one := ⟨1, fun _ ↦ false⟩
  mul g h := ⟨g.perm * h.perm, fun i ↦ Bool.xor (g.signs i) (h.signs (g.perm.symm i))⟩
  inv g := ⟨g.perm⁻¹, fun i ↦ g.signs (g.perm i)⟩
  mul_assoc a b c := SignedPerm.ext (mul_assoc _ _ _) (funext fun i ↦ by
    change Bool.xor (Bool.xor (a.signs i) (b.signs (a.perm.symm i)))
        (c.signs ((a.perm * b.perm).symm i)) =
      Bool.xor (a.signs i) (Bool.xor (b.signs (a.perm.symm i))
        (c.signs (b.perm.symm (a.perm.symm i))))
    rw [perm_symm_mul, Equiv.Perm.mul_apply, Bool.xor_assoc])
  one_mul g := SignedPerm.ext (one_mul _) (funext fun i ↦ by
    change Bool.xor false (g.signs ((1 : Equiv.Perm (Fin n)).symm i)) = g.signs i
    rw [perm_symm_one, Equiv.Perm.one_apply, Bool.false_xor])
  mul_one g := SignedPerm.ext (mul_one _) (funext fun i ↦ Bool.xor_false _)
  inv_mul_cancel g := SignedPerm.ext (inv_mul_cancel _) (funext fun i ↦ by
    change Bool.xor (g.signs (g.perm i)) (g.signs (g.perm⁻¹.symm i)) = false
    rw [perm_symm_inv, Bool.xor_self])

@[simp] theorem one_perm : (1 : SignedPerm n).perm = 1 := rfl

@[simp] theorem one_signs (i : Fin n) : (1 : SignedPerm n).signs i = false := rfl

@[simp] theorem mul_perm (g h : SignedPerm n) : (g * h).perm = g.perm * h.perm := rfl

@[simp] theorem mul_signs (g h : SignedPerm n) (i : Fin n) :
    (g * h).signs i = Bool.xor (g.signs i) (h.signs (g.perm.symm i)) := rfl

@[simp] theorem inv_perm (g : SignedPerm n) : g⁻¹.perm = g.perm⁻¹ := rfl

@[simp] theorem inv_signs (g : SignedPerm n) (i : Fin n) : g⁻¹.signs i = g.signs (g.perm i) := rfl

@[simp] theorem sign_one (i : Fin n) : (1 : SignedPerm n).sign i = 1 := by simp [sign_def]

@[simp] theorem sign_inv (g : SignedPerm n) (i : Fin n) : g⁻¹.sign i = g.sign (g.perm i) := rfl

/-- Multiplicative cocycle law for coordinate signs under composition of signed permutations. -/
theorem sign_mul (g h : SignedPerm n) (i : Fin n) :
    (g * h).sign i = g.sign i * h.sign (g.perm.symm i) := by
  have hxor (a b : Bool) : (if Bool.xor a b then (-1 : ℝ) else 1) =
      (if a then -1 else 1) * (if b then -1 else 1) := by cases a <;> cases b <;> norm_num
  exact hxor _ _

/-- Embed an unsigned coordinate permutation into `SignedPerm n`. -/
def ofPerm (σ : Equiv.Perm (Fin n)) : SignedPerm n := ⟨σ, fun _ ↦ false⟩

@[simp] theorem ofPerm_perm (σ : Equiv.Perm (Fin n)) : (ofPerm σ).perm = σ := rfl

@[simp] theorem ofPerm_signs (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (ofPerm σ).signs i = false := rfl

@[simp] theorem ofPerm_sign (σ : Equiv.Perm (Fin n)) (i : Fin n) : (ofPerm σ).sign i = 1 := by
  simp [sign_def]

/-- Group homomorphism embedding `Equiv.Perm (Fin n)` into `SignedPerm n`. -/
def ofPermHom (n : ℕ) : Equiv.Perm (Fin n) →* SignedPerm n where
  toFun := ofPerm
  map_one' := by ext <;> simp
  map_mul' _ _ := by ext i <;> simp

/-- Coordinate reflection in `SignedPerm n` negating coordinate `i` and fixing all others. -/
def coordFlip (i : Fin n) : SignedPerm n := ⟨1, fun j ↦ decide (j = i)⟩

@[simp] theorem coordFlip_perm (i : Fin n) : (coordFlip i).perm = 1 := rfl

@[simp] theorem coordFlip_signs (i j : Fin n) : (coordFlip i).signs j = decide (j = i) := rfl

@[simp] theorem coordFlip_mul_self (i : Fin n) : coordFlip i * coordFlip i = 1 := by
  ext j <;> simp [perm_symm_one]

end GroupStructure

/-! ### Section 2: Isometric action on `EuclideanSpace ℝ (Fin n)` and spheres -/

section IsometricAction

variable {n : ℕ}

/-- Linear isometry equivalence on `EuclideanSpace ℝ (Fin n)` induced by `g : SignedPerm n`. -/
noncomputable def toLinearIsometryEquiv (g : SignedPerm n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun v := WithLp.toLp 2 (fun i ↦ g.sign i * v (g.perm.symm i))
  invFun v := WithLp.toLp 2 (fun i ↦ g.sign (g.perm i) * v (g.perm i))
  left_inv v := by
    ext i; change g.sign (g.perm i) * (g.sign (g.perm i) * v (g.perm.symm (g.perm i))) = v i
    rw [← mul_assoc, ← sq, sign_sq, one_mul, Equiv.symm_apply_apply]
  right_inv v := by
    ext i; change g.sign i * (g.sign (g.perm (g.perm.symm i)) * v (g.perm (g.perm.symm i))) = v i
    rw [Equiv.apply_symm_apply, ← mul_assoc, ← sq, sign_sq, one_mul]
  map_add' u v := by ext i; simp [mul_add]
  map_smul' c v := by ext i; simp; ring
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    change ∑ i, (g.sign i * v (g.perm.symm i)) ^ 2 = ∑ i, v i ^ 2
    simp_rw [mul_pow, sign_sq, one_mul]; exact g.perm.symm.sum_comp (fun j ↦ v j ^ 2)

@[simp] theorem toLinearIsometryEquiv_apply_apply (g : SignedPerm n)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    g.toLinearIsometryEquiv v i = g.sign i * v (g.perm.symm i) := rfl

@[simp] theorem toLinearIsometryEquiv_one :
    (1 : SignedPerm n).toLinearIsometryEquiv = LinearIsometryEquiv.refl ℝ _ := by
  ext v i; simp [perm_symm_one]

@[simp] theorem toLinearIsometryEquiv_mul (g h : SignedPerm n) :
    (g * h).toLinearIsometryEquiv = g.toLinearIsometryEquiv * h.toLinearIsometryEquiv := by
  ext v i
  rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, toLinearIsometryEquiv_apply_apply,
    toLinearIsometryEquiv_apply_apply, toLinearIsometryEquiv_apply_apply, mul_perm, sign_mul,
    perm_symm_mul, Equiv.Perm.mul_apply, mul_assoc]

@[simp] theorem toLinearIsometryEquiv_inv (g : SignedPerm n) :
    g⁻¹.toLinearIsometryEquiv = g.toLinearIsometryEquiv.symm := by
  ext v i; change g⁻¹.sign i * v (g⁻¹.perm.symm i) = g.sign (g.perm i) * v (g.perm i)
  rw [inv_perm, perm_symm_inv, sign_inv]

/-- Group homomorphism from `SignedPerm n` into linear isometries of `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def toLinearIsometryEquivHom (n : ℕ) :
    SignedPerm n →* (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) where
  toFun := toLinearIsometryEquiv
  map_one' := toLinearIsometryEquiv_one
  map_mul' := toLinearIsometryEquiv_mul

@[simp] theorem toLinearIsometryEquiv_single (g : SignedPerm n) (i : Fin n) (a : ℝ) :
    g.toLinearIsometryEquiv (EuclideanSpace.single i a) =
      EuclideanSpace.single (g.perm i) (g.sign (g.perm i) * a) := by
  ext j; simp only [toLinearIsometryEquiv_apply_apply, PiLp.single_apply]
  by_cases hj : j = g.perm i
  · subst hj; simp
  · have h' : g.perm.symm j ≠ i := fun h ↦ hj ((Equiv.symm_apply_eq g.perm).mp h)
    simp only [hj, h', ↓reduceIte, mul_zero]

/-- Coordinate evaluation of `(coordFlip i).toLinearIsometryEquiv v`. -/
theorem toLinearIsometryEquiv_coordFlip_apply (i j : Fin n) (v : EuclideanSpace ℝ (Fin n)) :
    (coordFlip i).toLinearIsometryEquiv v j = if j = i then -v i else v j := by
  rw [toLinearIsometryEquiv_apply_apply, coordFlip_perm, perm_symm_one, Equiv.Perm.one_apply,
    sign_def, coordFlip_signs]
  by_cases hj : j = i <;> simp [hj]

/-- The representation `SignedPerm.toLinearIsometryEquiv` is faithful. -/
theorem toLinearIsometryEquiv_injective :
    Function.Injective (toLinearIsometryEquiv (n := n)) := by
  intro g h hgh
  have hsingle (i : Fin n) : EuclideanSpace.single (g.perm i) (g.sign (g.perm i)) =
      EuclideanSpace.single (h.perm i) (h.sign (h.perm i)) := by
    simpa [mul_one] using DFunLike.congr_fun hgh (EuclideanSpace.single i 1)
  have hperm : g.perm = h.perm := Equiv.ext fun i ↦ by
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v (g.perm i)) (hsingle i)
    simp only [PiLp.single_apply, ↓reduceIte] at hc
    split_ifs at hc with heq
    · exact heq
    · exact (g.sign_ne_zero _ hc).elim
  refine SignedPerm.ext hperm (funext fun j ↦ ?_)
  have hc := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) (hsingle (g.perm.symm j))
  simp only [PiLp.single_apply, Equiv.apply_symm_apply, ↓reduceIte, ← hperm, sign_def] at hc
  cases hg : g.signs j <;> cases hh : h.signs j <;>
    simp only [hg, hh, ↓reduceIte] at hc ⊢ <;> norm_num at hc

/-- Orthogonal group action of `SignedPerm n` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable instance instMulActionEuclideanSpace (n : ℕ) :
    MulAction (SignedPerm n) (EuclideanSpace ℝ (Fin n)) where
  smul g v := g.toLinearIsometryEquiv v
  one_smul v := by change (1 : SignedPerm n).toLinearIsometryEquiv v = v; simp
  mul_smul g h v := by
    change (g * h).toLinearIsometryEquiv v = g.toLinearIsometryEquiv (h.toLinearIsometryEquiv v)
    simp

@[simp] theorem smul_apply (g : SignedPerm n) (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (g • v) i = g.sign i * v (g.perm.symm i) := rfl

/-- Equivalence on any round sphere `Metric.sphere 0 r` induced by `g : SignedPerm n`. -/
noncomputable def toSphereEquiv (g : SignedPerm n) (r : ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r ≃
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r :=
  g.toLinearIsometryEquiv.toEquiv.subtypeEquiv (fun x ↦ by simp)

@[simp] theorem coe_toSphereEquiv_apply (g : SignedPerm n) (r : ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r) :
    (g.toSphereEquiv r x : EuclideanSpace ℝ (Fin n)) = g.toLinearIsometryEquiv x := rfl

@[simp] theorem toSphereEquiv_symm (g : SignedPerm n) (r : ℝ) :
    (g.toSphereEquiv r).symm = g⁻¹.toSphereEquiv r := by
  ext x i; change (g.toLinearIsometryEquiv.symm x.1) i = (g⁻¹.toLinearIsometryEquiv x.1) i
  rw [toLinearIsometryEquiv_inv]

@[simp] theorem toSphereEquiv_one (r : ℝ) :
    (1 : SignedPerm n).toSphereEquiv r = Equiv.refl _ := by ext x i; simp

/-- Multiplicativity of `toSphereEquiv` under group multiplication. -/
theorem toSphereEquiv_mul (g h : SignedPerm n) (r : ℝ) :
    (g * h).toSphereEquiv r = (h.toSphereEquiv r).trans (g.toSphereEquiv r) := by ext x i; simp

/-- The sphere restriction `g.toSphereEquiv r` is continuous. -/
theorem continuous_toSphereEquiv (g : SignedPerm n) (r : ℝ) : Continuous (g.toSphereEquiv r) :=
  (g.toLinearIsometryEquiv.continuous.comp continuous_subtype_val).subtype_mk _

/-- The sphere restriction `g.toSphereEquiv r` is measurable. -/
theorem measurable_toSphereEquiv (g : SignedPerm n) (r : ℝ) : Measurable (g.toSphereEquiv r) :=
  (g.continuous_toSphereEquiv r).measurable

/-- Group action of `SignedPerm n` on the round sphere `Metric.sphere 0 r`. -/
noncomputable instance instMulActionSphere (n : ℕ) (r : ℝ) :
    MulAction (SignedPerm n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r) where
  smul g x := g.toSphereEquiv r x
  one_smul x := by change (1 : SignedPerm n).toSphereEquiv r x = x; simp
  mul_smul g h x := congrFun (congrArg DFunLike.coe (toSphereEquiv_mul g h r)) x

end IsometricAction

/-! ### Section 3: Orthogonal matrix realization and proper rotations -/

section OrthogonalMatrix

variable {n : ℕ}

/-- Real signed permutation matrix associated with `g : SignedPerm n`. -/
noncomputable def toMatrix (g : SignedPerm n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal g.sign * Matrix.permMatrixHom g.perm

/-- Entrywise formula for `g.toMatrix`. -/
theorem toMatrix_apply (g : SignedPerm n) (i j : Fin n) :
    g.toMatrix i j = if j = g.perm.symm i then g.sign i else 0 := by
  rw [toMatrix, Matrix.diagonal_mul, Matrix.permMatrixHom_apply]
  change g.sign i * (Equiv.Perm.permMatrix ℝ g.perm⁻¹) i j = _
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_some_iff, Equiv.Perm.inv_def]
  by_cases h : j = g.perm.symm i
  · rw [h]; simp
  · simp only [h, ↓reduceIte]; simp [Ne.symm h]

/-- Matrix-vector multiplication by `g.toMatrix` computes the signed-permutation action. -/
theorem toMatrix_mulVec (g : SignedPerm n) (x : Fin n → ℝ) :
    g.toMatrix *ᵥ x = fun i ↦ g.sign i * x (g.perm.symm i) := by
  ext i; rw [toMatrix, ← Matrix.mulVec_mulVec, Matrix.permMatrixHom_apply,
    Matrix.permMatrix_mulVec, Matrix.mulVec_diagonal]; rfl

@[simp] theorem toMatrix_one : (1 : SignedPerm n).toMatrix = 1 := by
  rw [toMatrix, one_perm, map_one, Matrix.mul_one]
  ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]

@[simp] theorem toMatrix_mul (g h : SignedPerm n) :
    (g * h).toMatrix = g.toMatrix * h.toMatrix := by
  ext i j
  have hvec : ((g * h).toMatrix *ᵥ Pi.single j 1) i =
      ((g.toMatrix * h.toMatrix) *ᵥ Pi.single j 1) i := by
    rw [← Matrix.mulVec_mulVec, toMatrix_mulVec, toMatrix_mulVec, toMatrix_mulVec]
    simp only [sign_mul, mul_perm, perm_symm_mul, Equiv.Perm.mul_apply, mul_assoc]
  simpa [Matrix.mulVec_single_one] using hvec

@[simp] theorem toMatrix_transpose (g : SignedPerm n) : g.toMatrixᵀ = g⁻¹.toMatrix := by
  ext i j
  rw [Matrix.transpose_apply, toMatrix_apply, toMatrix_apply, inv_perm, perm_symm_inv, sign_inv]
  by_cases h : j = g.perm i
  · subst h; simp
  · have h' : i ≠ g.perm.symm j := fun hi ↦ h (by rw [hi, Equiv.apply_symm_apply])
    simp only [h, h', ↓reduceIte]

/-- Every signed permutation matrix belongs to the real orthogonal group `O(n, ℝ)`. -/
theorem toMatrix_mem_orthogonalGroup (g : SignedPerm n) :
    g.toMatrix ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, toMatrix_transpose, ← toMatrix_mul, mul_inv_cancel,
    toMatrix_one]

/-- Group homomorphism embedding `SignedPerm n` into `Matrix.orthogonalGroup (Fin n) ℝ`. -/
noncomputable def toOrthogonalGroupHom (n : ℕ) :
    SignedPerm n →* Matrix.orthogonalGroup (Fin n) ℝ where
  toFun g := ⟨g.toMatrix, g.toMatrix_mem_orthogonalGroup⟩
  map_one' := Subtype.ext toMatrix_one
  map_mul' g h := Subtype.ext (toMatrix_mul g h)

/-- The matrix representation `SignedPerm.toMatrix` is injective. -/
theorem toMatrix_injective : Function.Injective (toMatrix (n := n)) := by
  intro g h hgh; apply toLinearIsometryEquiv_injective; ext v i
  have hv := congrFun (congrArg (· *ᵥ v.ofLp) hgh) i; rwa [toMatrix_mulVec, toMatrix_mulVec] at hv

/-- Sign `±1` of the determinant of a signed permutation in `ℤˣ`. -/
def detSign (g : SignedPerm n) : ℤˣ :=
  (∏ i : Fin n, if g.signs i then (-1 : ℤˣ) else 1) * Equiv.Perm.sign g.perm

/-- Determinant of `g.toMatrix` equals `g.detSign` coerced to `ℝ`. -/
theorem toMatrix_det (g : SignedPerm n) : g.toMatrix.det = ((g.detSign : ℤ) : ℝ) := by
  rw [toMatrix, Matrix.det_mul, Matrix.det_diagonal, Matrix.permMatrixHom_apply,
    Matrix.det_permutation, Equiv.Perm.sign_inv, detSign, Units.val_mul, Int.cast_mul]
  congr 1
  have hprod : ((∏ i : Fin n, if g.signs i then (-1 : ℤˣ) else 1 : ℤˣ) : ℤ) =
      ∏ i : Fin n, ((if g.signs i then (-1 : ℤˣ) else 1 : ℤˣ) : ℤ) :=
    _root_.map_prod (Units.coeHom ℤ) _ Finset.univ
  rw [hprod, Int.cast_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [sign_def]; cases g.signs i <;> simp

private lemma units_int_cast_real_inj {u v : ℤˣ} (h : ((u : ℤ) : ℝ) = ((v : ℤ) : ℝ)) :
    u = v := Units.ext (Int.cast_injective h)

@[simp] theorem detSign_one : (1 : SignedPerm n).detSign = 1 :=
  units_int_cast_real_inj (by rw [← toMatrix_det, toMatrix_one, Matrix.det_one]; simp)

/-- Multiplicativity of `detSign` under composition of signed permutations. -/
theorem detSign_mul (g h : SignedPerm n) : (g * h).detSign = g.detSign * h.detSign :=
  units_int_cast_real_inj (by
    rw [← toMatrix_det, toMatrix_mul, Matrix.det_mul, toMatrix_det, toMatrix_det]
    simp [Units.val_mul])

@[simp] theorem detSign_coordFlip (i : Fin n) : (coordFlip i).detSign = -1 := by
  simp only [detSign, coordFlip_perm, Equiv.Perm.sign_one, mul_one, coordFlip_signs]
  rw [Finset.prod_eq_single i (fun j _ hj ↦ by simp [hj])
    (fun hi ↦ (hi (Finset.mem_univ i)).elim)]; simp

/-- Proper octahedral rotation predicate: a signed permutation with determinant `1` (`SO(n, ℝ)`). -/
def IsProperRotation (g : SignedPerm n) : Prop := g.toMatrix.det = 1

@[simp, grind =] theorem isProperRotation_iff (g : SignedPerm n) :
    g.IsProperRotation ↔ g.detSign = 1 := by
  rw [IsProperRotation, toMatrix_det]
  exact ⟨fun h ↦ units_int_cast_real_inj (by simpa using h), fun h ↦ by simp [h]⟩

/-- Computable decidability of `SignedPerm.IsProperRotation`. -/
instance instDecidablePredIsProperRotation (n : ℕ) :
    DecidablePred (IsProperRotation (n := n)) :=
  fun g ↦ decidable_of_iff (g.detSign = 1) (isProperRotation_iff g).symm

/-- Left multiplication by a coordinate reflection reverses properness of a rotation. -/
theorem isProperRotation_coordFlip_mul_iff (i : Fin n) (g : SignedPerm n) :
    (coordFlip i * g).IsProperRotation ↔ ¬ g.IsProperRotation := by
  simp only [isProperRotation_iff, detSign_mul, detSign_coordFlip, neg_one_mul]
  rcases Int.units_eq_one_or g.detSign with h | h <;> simp [h]

/-- Exact cardinality of the proper rotation subgroup of `SignedPerm (m + 1)`. -/
theorem card_properRotation (m : ℕ) :
    Fintype.card {g : SignedPerm (m + 1) // g.IsProperRotation} = (m + 1).factorial * 2 ^ m := by
  let e : {g : SignedPerm (m + 1) // g.IsProperRotation} ≃
      {g : SignedPerm (m + 1) // ¬ g.IsProperRotation} :=
    { toFun := fun g ↦ ⟨coordFlip 0 * g.1,
        (isProperRotation_coordFlip_mul_iff 0 g.1).not.mpr (not_not.mpr g.2)⟩
      invFun := fun g ↦ ⟨coordFlip 0 * g.1, (isProperRotation_coordFlip_mul_iff 0 g.1).mpr g.2⟩
      left_inv := fun g ↦ Subtype.ext (by dsimp; rw [← mul_assoc, coordFlip_mul_self, one_mul])
      right_inv := fun g ↦ Subtype.ext (by dsimp; rw [← mul_assoc, coordFlip_mul_self, one_mul]) }
  have hsum : Fintype.card {g : SignedPerm (m + 1) // g.IsProperRotation} +
      Fintype.card {g : SignedPerm (m + 1) // ¬ g.IsProperRotation} =
      Fintype.card (SignedPerm (m + 1)) := by
    rw [← Fintype.card_sum]; exact Fintype.card_congr (Equiv.sumCompl _)
  rw [← Fintype.card_congr e, card_signedPerm, pow_succ] at hsum
  exact Nat.cast_injective (show (Fintype.card {g : SignedPerm (m + 1) // g.IsProperRotation} : ℤ) =
    ((m + 1).factorial * 2 ^ m : ℕ) by push_cast at hsum ⊢; linarith)

/-- The proper octahedral rotation subgroup of `SignedPerm 3` has order `24`. -/
theorem card_properRotation_three :
    Fintype.card {g : SignedPerm 3 // g.IsProperRotation} = 24 := by
  rw [card_properRotation]; norm_num

/-- Non-triviality witnesses: `SignedPerm 3` contains nontrivial proper rotations and
improper reflections. -/
theorem exists_proper_and_improper_signedPerm_three :
    (∃ g : SignedPerm 3, g ≠ 1 ∧ g.IsProperRotation) ∧
      (∃ g : SignedPerm 3, ¬ g.IsProperRotation) := by
  refine ⟨⟨ofPerm (Equiv.swap 0 1) * coordFlip 0, ?_, ?_⟩, ⟨coordFlip 0, by simp⟩⟩
  · intro h; have hp := congrArg (fun x ↦ x.perm 0) h; simp at hp
  · have hswap : (ofPerm (Equiv.swap (0 : Fin 3) 1)).detSign = -1 := by
      simp [detSign, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]
    simp [isProperRotation_iff, detSign_mul, hswap]

end OrthogonalMatrix

end SignedPerm

/-! ### Section 4: 6-node axial octahedral Lebedev quadrature on $S^2$ -/

section AxialOctahedralRule

/-- Canonical bijection indexing the six axial directions `±e₀, ±e₁, ±e₂` as `Fin 3 × Bool`. -/
def lebedevAxialIndexEquiv : Fin 6 ≃ Fin 3 × Bool where
  toFun k := (⟨k.val / 2, by have := k.isLt; omega⟩, decide (k.val % 2 = 1))
  invFun p := ⟨2 * p.1.val + if p.2 then 1 else 0, by have := p.1.isLt; split_ifs <;> omega⟩
  left_inv k := by
    have hk := k.isLt; ext; dsimp; by_cases hmod : (k : ℕ) % 2 = 1 <;> simp [hmod] <;> omega
  right_inv p := by
    rcases p with ⟨⟨i, hi⟩, b⟩; cases b <;> refine Prod.ext (Fin.ext (by dsimp; omega)) (by simp)

/-- The six axial octahedral quadrature nodes `±e₀, ±e₁, ±e₂` on the unit sphere `S²`. -/
noncomputable def lebedevAxialNodes (k : Fin 6) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  let p := lebedevAxialIndexEquiv k
  ⟨EuclideanSpace.single p.1 (if p.2 then (-1 : ℝ) else 1), by
    rw [_root_.mem_sphere_zero_iff_norm, PiLp.norm_single]; split_ifs <;> simp⟩

/-- Equal quadrature weight `2π / 3 = 4π / 6` at each of the six axial octahedral nodes on `S²`. -/
noncomputable def lebedevAxialWeight : ℝ := 2 * Real.pi / 3

/-- The axial Lebedev quadrature weight `2π / 3` is strictly positive. -/
theorem lebedevAxialWeight_pos : 0 < lebedevAxialWeight := by rw [lebedevAxialWeight]; positivity

@[simp] theorem coe_lebedevAxialNodes_apply (k : Fin 6) (j : Fin 3) :
    (lebedevAxialNodes k : EuclideanSpace ℝ (Fin 3)) j =
      if j = (lebedevAxialIndexEquiv k).1 then
        (if (lebedevAxialIndexEquiv k).2 then (-1 : ℝ) else 1)
      else 0 := by
  change (EuclideanSpace.single (lebedevAxialIndexEquiv k).1
    (if (lebedevAxialIndexEquiv k).2 then (-1 : ℝ) else 1)) j = _
  rw [PiLp.single_apply]

/-- The six axial Lebedev nodes `lebedevAxialNodes` are pairwise distinct. -/
theorem lebedevAxialNodes_injective : Function.Injective lebedevAxialNodes := by
  intro j k hjk; apply lebedevAxialIndexEquiv.injective
  have hj := congrArg (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
    u.1 (lebedevAxialIndexEquiv j).1) hjk
  simp only [coe_lebedevAxialNodes_apply, ↓reduceIte] at hj
  by_cases h1 : (lebedevAxialIndexEquiv j).1 = (lebedevAxialIndexEquiv k).1
  · refine Prod.ext h1 ?_; simp only [h1, ↓reduceIte] at hj
    cases hj2 : (lebedevAxialIndexEquiv j).2 <;> cases hk2 : (lebedevAxialIndexEquiv k).2 <;>
      simp only [hj2, hk2, ↓reduceIte] at hj ⊢ <;> norm_num at hj
  · simp only [h1, ↓reduceIte] at hj
    cases hj2 : (lebedevAxialIndexEquiv j).2 <;> simp only [hj2, ↓reduceIte] at hj <;>
      norm_num at hj

/-- Induced permutation of `Fin 6` describing the octahedral group action on
`lebedevAxialNodes`. -/
def lebedevAxialFinEquiv (g : SignedPerm 3) : Fin 6 ≃ Fin 6 :=
  lebedevAxialIndexEquiv.trans (({
    toFun := fun p ↦ (g.perm p.1, Bool.xor p.2 (g.signs (g.perm p.1)))
    invFun := fun p ↦ (g.perm.symm p.1, Bool.xor p.2 (g.signs p.1))
    left_inv := fun _ ↦ by simp
    right_inv := fun _ ↦ by simp } : (Fin 3 × Bool) ≃ (Fin 3 × Bool)).trans
    lebedevAxialIndexEquiv.symm)

/-- Explicit equivariance of the 6-node axial configuration under every `g : SignedPerm 3`. -/
theorem toSphereEquiv_lebedevAxialNodes (g : SignedPerm 3) (k : Fin 6) :
    g.toSphereEquiv 1 (lebedevAxialNodes k) = lebedevAxialNodes (lebedevAxialFinEquiv g k) := by
  ext j
  change (g.toLinearIsometryEquiv (EuclideanSpace.single (lebedevAxialIndexEquiv k).1
    (if (lebedevAxialIndexEquiv k).2 then (-1 : ℝ) else 1))) j =
    (lebedevAxialNodes (lebedevAxialFinEquiv g k) : EuclideanSpace ℝ (Fin 3)) j
  rw [SignedPerm.toLinearIsometryEquiv_single, coe_lebedevAxialNodes_apply]
  have hidx : lebedevAxialIndexEquiv (lebedevAxialFinEquiv g k) =
      (g.perm (lebedevAxialIndexEquiv k).1,
        Bool.xor (lebedevAxialIndexEquiv k).2 (g.signs (g.perm (lebedevAxialIndexEquiv k).1))) :=
    lebedevAxialIndexEquiv.apply_symm_apply _
  rw [hidx, PiLp.single_apply]
  by_cases hj : j = g.perm (lebedevAxialIndexEquiv k).1
  · subst hj; simp only [↓reduceIte, SignedPerm.sign_def]
    cases (lebedevAxialIndexEquiv k).2 <;>
      cases g.signs (g.perm (lebedevAxialIndexEquiv k).1) <;> norm_num
  · simp only [hj, ↓reduceIte]

/-- Orbit invariance: every signed permutation `g : SignedPerm 3` permutes `lebedevAxialNodes`. -/
theorem exists_equiv_toSphereEquiv_lebedevAxialNodes (g : SignedPerm 3) :
    ∃ e : Fin 6 ≃ Fin 6,
      ∀ k, g.toSphereEquiv 1 (lebedevAxialNodes k) = lebedevAxialNodes (e k) :=
  ⟨lebedevAxialFinEquiv g, toSphereEquiv_lebedevAxialNodes g⟩

/-- Every `SignedPerm 3`-transformation leaves the 6-node axial Lebedev sum invariant. -/
theorem sum_lebedevAxialWeight_mul_comp_toSphereEquiv (g : SignedPerm 3)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) :
    ∑ k : Fin 6, lebedevAxialWeight * f (g.toSphereEquiv 1 (lebedevAxialNodes k)) =
      ∑ k : Fin 6, lebedevAxialWeight * f (lebedevAxialNodes k) := by
  simp_rw [toSphereEquiv_lebedevAxialNodes]
  exact (lebedevAxialFinEquiv g).sum_comp fun k ↦ lebedevAxialWeight * f (lebedevAxialNodes k)

end AxialOctahedralRule

/-! ### Section 5: Spherical measure invariance, degree-`3` exactness, and degree-`4` separation -/

section ExactnessAndSeparation

private noncomputable def toSphereMeasurableEquiv {n : ℕ} (g : SignedPerm n) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ᵐ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 where
  toEquiv := g.toSphereEquiv 1
  measurable_toFun := g.measurable_toSphereEquiv 1
  measurable_invFun := by rw [SignedPerm.toSphereEquiv_symm]; exact g⁻¹.measurable_toSphereEquiv 1

/-- Every signed permutation preserves `volume.toSphere` on the unit sphere of
`EuclideanSpace ℝ (Fin n)`. -/
theorem measurePreserving_toSphereEquiv {n : ℕ} (g : SignedPerm n) :
    MeasurePreserving (g.toSphereEquiv 1)
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  refine ⟨g.measurable_toSphereEquiv 1, ?_⟩
  have hmap := g.toLinearIsometryEquiv.map_toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))
  rw [g.toLinearIsometryEquiv.measurePreserving.map_eq] at hmap
  convert hmap; rfl

/-- Integration against `volume.toSphere` on the unit sphere is invariant under `SignedPerm n`. -/
theorem integral_comp_toSphereEquiv {n : ℕ} (g : SignedPerm n)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        f (g.toSphereEquiv 1 u) ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        f u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
  (show MeasurePreserving (toSphereMeasurableEquiv g) _ _ from
    measurePreserving_toSphereEquiv g).integral_comp' f

/-- Total surface area of the unit sphere $S^2 \subset \mathbb{R}^3$ is `4π` (`ENNReal.ofReal`). -/
theorem toSphere_volume_finThree_univ :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere Set.univ =
      ENNReal.ofReal (4 * Real.pi) := by
  rw [TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin]
  have hgamma : Real.Gamma ((3 : ℝ) / 2) = (1 / 2 : ℝ) * √Real.pi := by
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have hrpow : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * √Real.pi := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [Nat.cast_ofNat, hgamma, hrpow]
  have hpi : √Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  congr 1; field_simp [hpi]; norm_num

/-- Real-valued total surface area of the unit sphere $S^2 \subset \mathbb{R}^3$ is `4π`. -/
theorem toSphere_volume_finThree_real_univ :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real Set.univ = 4 * Real.pi := by
  rw [Measure.real, toSphere_volume_finThree_univ, ENNReal.toReal_ofReal (by positivity)]

private lemma eval_coord_prod_coordFlip {n : ℕ} (i : Fin n) (α : Fin n → ℕ)
    (hodd : Odd (α i)) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (∏ j : Fin n, ((SignedPerm.coordFlip i).toSphereEquiv 1 u).1 j ^ α j) =
      -(∏ j : Fin n, u.1 j ^ α j) := by
  have hterm (j : Fin n) : ((SignedPerm.coordFlip i).toSphereEquiv 1 u).1 j ^ α j =
      if j = i then -(u.1 i ^ α i) else u.1 j ^ α j := by
    rw [SignedPerm.coe_toSphereEquiv_apply, SignedPerm.toLinearIsometryEquiv_coordFlip_apply]
    split_ifs with hj
    · subst hj; exact hodd.neg_pow _
    · rfl
  simp_rw [hterm]
  rw [← Finset.mul_prod_erase Finset.univ
      (fun j ↦ if j = i then -(u.1 i ^ α i) else u.1 j ^ α j) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ u.1 j ^ α j) (Finset.mem_univ i)]
  have hrest :
      (∏ j ∈ Finset.univ.erase i, if j = i then -(u.1 i ^ α i) else u.1 j ^ α j) =
        ∏ j ∈ Finset.univ.erase i, u.1 j ^ α j :=
    Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
  simp [hrest]

/-- Every monomial on $S^{n-1}$ having an odd coordinate exponent has zero surface integral. -/
theorem integral_monomial_toSphere_eq_zero_of_odd {n : ℕ} (α : Fin n → ℕ)
    (hodd : ∃ i, Odd (α i)) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∏ j : Fin n, u.1 j ^ α j) ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere = 0 := by
  obtain ⟨i, hi⟩ := hodd
  have hinv := integral_comp_toSphereEquiv (SignedPerm.coordFlip i)
    (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ ∏ j : Fin n, u.1 j ^ α j)
  simp_rw [eval_coord_prod_coordFlip i α hi, integral_neg] at hinv; linarith

/-- Every monomial on $S^2$ having an odd coordinate exponent has zero 6-node quadrature sum. -/
theorem sum_lebedevAxialWeight_mul_monomial_eq_zero_of_odd (α : Fin 3 → ℕ)
    (hodd : ∃ i, Odd (α i)) :
    ∑ k : Fin 6, lebedevAxialWeight *
        (∏ j : Fin 3, (lebedevAxialNodes k).1 j ^ α j) = 0 := by
  obtain ⟨i, hi⟩ := hodd
  have hinv := sum_lebedevAxialWeight_mul_comp_toSphereEquiv (SignedPerm.coordFlip i)
    (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ ∏ j : Fin 3, u.1 j ^ α j)
  simp_rw [eval_coord_prod_coordFlip i α hi, mul_neg, Finset.sum_neg_distrib] at hinv; linarith

/-- Exactness of the 6-node axial Lebedev rule for the constant function `1` (`4π`). -/
theorem sum_lebedevAxialWeight_eq_integral_one :
    ∑ _k : Fin 6, lebedevAxialWeight =
      ∫ _u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (1 : ℝ) ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, lebedevAxialWeight,
    integral_const, smul_eq_mul, mul_one, toSphere_volume_finThree_real_univ]; ring

private lemma integral_coord_pow_two_mul_toSphere_finThree (i : Fin 3) (m : ℕ) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        u.1 i ^ (2 * m) ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      4 * Real.pi * ∏ k ∈ Finset.range m, ((1 / 2 : ℝ) + k) / ((1 / 2 : ℝ) + 1 + k) := by
  have hlaw : (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).map
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ u.1 i ^ 2) =
      ProbabilityTheory.betaMeasure (1 / 2) 1 := by
    have h := TauCeti.Probability.map_sq_eval_uniformSphereMeasure (ι := Fin 3) i
    rwa [show (((Fintype.card (Fin 3) : ℝ) - 1) / 2) = 1 by norm_num] at h
  have hmap : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, u.1 i ^ (2 * m)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) =
      ∫ x : ℝ, x ^ m ∂ProbabilityTheory.betaMeasure (1 / 2) 1 := by
    have hc : Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ u.1 i ^ 2) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp continuous_subtype_val).pow 2
    rw [← hlaw, integral_map hc.measurable.aemeasurable (continuous_pow m).aestronglyMeasurable]
    congr 1; funext u; rw [← pow_mul]
  have hbeta := TauCeti.Probability.integral_pow_betaMeasure_eq_prod
    (by norm_num : (0 : ℝ) < 1 / 2) one_pos m
  have hunif : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, u.1 i ^ (2 * m)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) =
      (4 * Real.pi)⁻¹ * ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        u.1 i ^ (2 * m) ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
    rw [TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure,
      toSphere_volume_finThree_univ, smul_eq_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (by positivity)]
  rw [hmap, hbeta] at hunif
  exact (inv_mul_eq_iff_eq_mul₀ (by positivity : (4 * Real.pi) ≠ 0)).mp hunif.symm

/-- Exact spherical surface integral of `u ↦ u.1 i ^ 2` on $S^2$ equals `4π / 3`. -/
theorem integral_coord_sq_toSphere_finThree (i : Fin 3) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        u.1 i ^ 2 ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere = 4 * Real.pi / 3 := by
  have h := integral_coord_pow_two_mul_toSphere_finThree i 1
  rw [Finset.prod_range_one, show (2 * 1 : ℕ) = 2 by rfl] at h
  rw [h]; norm_num; ring

private lemma sum_lebedevAxialNodes_coord_pow_two_mul {i : Fin 3} {m : ℕ} (hm : 1 ≤ m) :
    ∑ k : Fin 6, lebedevAxialWeight * (lebedevAxialNodes k).1 i ^ (2 * m) = 4 * Real.pi / 3 := by
  have hsq (k : Fin 6) :
      (lebedevAxialNodes k).1 i ^ 2 = if (lebedevAxialIndexEquiv k).1 = i then 1 else 0 := by
    rw [coe_lebedevAxialNodes_apply]
    by_cases h1 : (lebedevAxialIndexEquiv k).1 = i
    · simp only [h1, ↓reduceIte]; cases (lebedevAxialIndexEquiv k).2 <;> norm_num
    · simp only [Ne.symm h1, h1, ↓reduceIte]; norm_num
  have hterm (k : Fin 6) : lebedevAxialWeight * (lebedevAxialNodes k).1 i ^ (2 * m) =
      if (lebedevAxialIndexEquiv k).1 = i then lebedevAxialWeight else 0 := by
    rw [pow_mul, hsq, ite_pow, one_pow, zero_pow (by omega)]; split_ifs <;> simp
  simp_rw [hterm]
  rw [lebedevAxialIndexEquiv.sum_comp
      (fun p : Fin 3 × Bool ↦ if p.1 = i then lebedevAxialWeight else 0),
    Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp [lebedevAxialWeight, two_mul]; ring
  · intro j _ hj; simp [hj]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Exactness of the 6-node axial Lebedev rule on quadratic coordinate squares `u ↦ u.1 i ^ 2`. -/
theorem sum_lebedevAxialWeight_mul_coord_sq_eq_integral (i : Fin 3) :
    ∑ k : Fin 6, lebedevAxialWeight * (lebedevAxialNodes k).1 i ^ 2 =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        u.1 i ^ 2 ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
  rw [sum_lebedevAxialNodes_coord_pow_two_mul (i := i) (m := 1) le_rfl,
    integral_coord_sq_toSphere_finThree i]

private lemma monomial_le_three_eq_sum_eq_integral (α : Fin 3 →₀ ℕ)
    (hdeg : ∑ i : Fin 3, α i ≤ 3) :
    ∑ k : Fin 6, lebedevAxialWeight * (∏ i : Fin 3, (lebedevAxialNodes k).1 i ^ α i) =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (∏ i : Fin 3, u.1 i ^ α i) ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
  by_cases hodd : ∃ i, Odd (α i)
  · rw [sum_lebedevAxialWeight_mul_monomial_eq_zero_of_odd α hodd,
      integral_monomial_toSphere_eq_zero_of_odd α hodd]
  · push Not at hodd
    simp_rw [even_iff_exists_two_nsmul, smul_eq_mul] at hodd
    rcases hodd 0, hodd 1, hodd 2 with ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
    rw [Fin.sum_univ_three, ha, hb, hc] at hdeg
    by_cases hzero : a + b + c = 0
    · have hα0 : ∀ i : Fin 3, α i = 0 | 0 => by omega | 1 => by omega | 2 => by omega
      simp_rw [hα0, pow_zero, Finset.prod_const_one, mul_one]
      exact sum_lebedevAxialWeight_eq_integral_one
    · have hone : a + b + c = 1 := by omega
      have hsingle : ∃ i : Fin 3, α i = 2 ∧ ∀ j ≠ i, α j = 0 := by
        rcases eq_or_ne a 1 with rfl | ha0
        · exact ⟨0, by omega, fun | 0 => by simp | 1 => by omega | 2 => by omega⟩
        · rcases eq_or_ne b 1 with rfl | hb0
          · exact ⟨1, by omega, fun | 0 => by omega | 1 => by simp | 2 => by omega⟩
          · exact ⟨2, by omega, fun | 0 => by omega | 1 => by omega | 2 => by simp⟩
      obtain ⟨i, hi2, hi0⟩ := hsingle
      have hprod (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
          ∏ j : Fin 3, u.1 j ^ α j = u.1 i ^ 2 := by
        rw [Finset.prod_eq_single i (fun j _ hj ↦ by rw [hi0 j hj, pow_zero])
          (fun hi' ↦ (hi' (Finset.mem_univ i)).elim), hi2]
      simp_rw [hprod]; exact sum_lebedevAxialWeight_mul_coord_sq_eq_integral i

/-- **Degree-3 exactness of the 6-node axial octahedral Lebedev rule**: for every multivariate
polynomial `p : MvPolynomial (Fin 3) ℝ` of total degree at most `3`, the 6-node rule integrates `p`
exactly over the unit sphere $S^2$. -/
theorem sum_lebedevAxialWeight_mul_eval_eq_integral_of_totalDegree_le_three
    (p : MvPolynomial (Fin 3) ℝ) (hp : p.totalDegree ≤ 3) :
    ∑ k : Fin 6, lebedevAxialWeight * MvPolynomial.eval (lebedevAxialNodes k).1 p =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        MvPolynomial.eval u.1 p ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
  have heval (x : EuclideanSpace ℝ (Fin 3)) :
      MvPolynomial.eval x p = ∑ α ∈ p.support, p.coeff α * ∏ i : Fin 3, x i ^ α i :=
    MvPolynomial.eval_eq' x p
  simp_rw [heval]
  have hint (α : Fin 3 →₀ ℕ) :
      Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          p.coeff α * ∏ i : Fin 3, u.1 i ^ α i)
        (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
    Continuous.integrable_of_hasCompactSupport
      (continuous_const.mul (continuous_finsetProd _ fun i _ ↦
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp continuous_subtype_val).pow _))
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ fun α _ ↦ hint α]
  have hlhs :
      (∑ k : Fin 6, lebedevAxialWeight *
          ∑ α ∈ p.support, p.coeff α * ∏ i : Fin 3, (lebedevAxialNodes k).1 i ^ α i) =
        ∑ α ∈ p.support, p.coeff α *
          ∑ k : Fin 6, lebedevAxialWeight * ∏ i : Fin 3, (lebedevAxialNodes k).1 i ^ α i := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm (s := Finset.univ) (t := p.support)]
    exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hlhs]; refine Finset.sum_congr rfl fun α hα ↦ ?_; rw [integral_const_mul]; congr 1
  have hlt := MvPolynomial.le_totalDegree hα
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hlt
  exact monomial_le_three_eq_sum_eq_integral α (hlt.trans hp)

/-- Exactness of the 6-node axial Lebedev rule on coordinate functions `u ↦ u.1 i` (both `0`). -/
theorem sum_lebedevAxialWeight_mul_coord_eq_integral (i : Fin 3) :
    ∑ k : Fin 6, lebedevAxialWeight * (lebedevAxialNodes k).1 i =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        u.1 i ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
  simpa using sum_lebedevAxialWeight_mul_eval_eq_integral_of_totalDegree_le_three
    (MvPolynomial.X i) (by simp [MvPolynomial.totalDegree_X])

/-- Exactness of the 6-node axial Lebedev rule on quadratic products `u ↦ u.1 i * u.1 j`. -/
theorem sum_lebedevAxialWeight_mul_coord_mul_eq_integral (i j : Fin 3) :
    ∑ k : Fin 6, lebedevAxialWeight * ((lebedevAxialNodes k).1 i * (lebedevAxialNodes k).1 j) =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        u.1 i * u.1 j ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
  have hdeg : (MvPolynomial.X i * MvPolynomial.X j : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 3 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])
  simpa using sum_lebedevAxialWeight_mul_eval_eq_integral_of_totalDegree_le_three
    (MvPolynomial.X i * MvPolynomial.X j) hdeg

/-- Exactness of the 6-node axial Lebedev rule on all cubic monomials `u.1 i * u.1 j * u.1 l`. -/
theorem sum_lebedevAxialWeight_mul_coord_degThree_eq_integral (i j l : Fin 3) :
    ∑ k : Fin 6, lebedevAxialWeight *
        ((lebedevAxialNodes k).1 i * (lebedevAxialNodes k).1 j * (lebedevAxialNodes k).1 l) =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        u.1 i * u.1 j * u.1 l ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
  have h12 : (MvPolynomial.X i * MvPolynomial.X j : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])
  have hdeg : (MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X l :
      MvPolynomial (Fin 3) ℝ).totalDegree ≤ 3 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X]; omega)
  simpa using sum_lebedevAxialWeight_mul_eval_eq_integral_of_totalDegree_le_three
    (MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X l) hdeg

/-- Value of the 6-node axial Lebedev rule on `u ↦ u.1 i ^ 4` (`4π / 3`). -/
theorem sum_lebedevAxialWeight_mul_coord_pow_four (i : Fin 3) :
    ∑ k : Fin 6, lebedevAxialWeight * (lebedevAxialNodes k).1 i ^ 4 = 4 * Real.pi / 3 := by
  simpa [show (2 * 2 : ℕ) = 4 by norm_num] using
    sum_lebedevAxialNodes_coord_pow_two_mul (i := i) (m := 2) (by decide)

/-- Exact spherical surface integral of `u ↦ u.1 i ^ 4` on $S^2$ equals `4π / 5`. -/
theorem integral_coord_pow_four_toSphere_finThree (i : Fin 3) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        u.1 i ^ 4 ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere = 4 * Real.pi / 5 := by
  have h := integral_coord_pow_two_mul_toSphere_finThree i 2
  rw [Finset.prod_range_succ, Finset.prod_range_one, show (2 * 2 : ℕ) = 4 by rfl] at h
  rw [h]; norm_num; ring

/-- **Degree-4 separation witness**: the 6-node axial octahedral Lebedev rule is not exact for
`u ↦ u.1 2 ^ 4` on $S^2$ (`4π / 3 ≠ 4π / 5`). -/
theorem sum_lebedevAxialWeight_mul_coord_two_pow_four_ne_integral :
    ∑ k : Fin 6, lebedevAxialWeight * (lebedevAxialNodes k).1 2 ^ 4 ≠
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        u.1 2 ^ 4 ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
  rw [sum_lebedevAxialWeight_mul_coord_pow_four 2, integral_coord_pow_four_toSphere_finThree 2]
  have hpi : 0 < Real.pi := Real.pi_pos; linarith

/-- Polynomial degree-4 non-exactness witness for the 6-node axial octahedral Lebedev rule on
$S^2$. -/
theorem exists_mvPolynomial_totalDegree_four_ne_integral :
    ∃ p : MvPolynomial (Fin 3) ℝ, p.totalDegree = 4 ∧
      ∑ k : Fin 6, lebedevAxialWeight * MvPolynomial.eval (lebedevAxialNodes k).1 p ≠
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          MvPolynomial.eval u.1 p ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
  refine ⟨MvPolynomial.X 2 ^ 4, MvPolynomial.totalDegree_X_pow 2 4, ?_⟩
  simpa using sum_lebedevAxialWeight_mul_coord_two_pow_four_ne_integral

end ExactnessAndSeparation

end EuclideanGeometry
