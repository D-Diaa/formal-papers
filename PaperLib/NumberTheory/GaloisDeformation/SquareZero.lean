module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
public import TauCeti.RingTheory.Deformation.ArtinLocalAlg

/-!
# Square-Zero Ring Extensions, Matrix Congruence Kernels, and Second Cohomology

This module develops square-zero surjective ring extensions $\pi : A' \twoheadrightarrow A$
($\ker(\pi)^2 = 0$), the exact congruence kernel sequence
$0 \to M_n(\ker \pi) \to \mathrm{GL}_n(A') \to \mathrm{GL}_n(A) \to 1$, the lift-independent
distributive adjoint action of $\mathrm{GL}_n(A)$ on $M_n(\ker \pi)$, its specialization to small
extensions in `TauCeti.Deformation.ArtinLocalAlg Λ k`, and the explicit algebraic second
inhomogeneous cohomology group $H^2(G, M) = \ker(d^2) / \mathrm{im}(d^1)$ built directly on
`TauCeti.ContCohomology.d1`, `TauCeti.ContCohomology.d2`, and `groupCohomology.IsCoboundary₂`.

## Main declarations

* `GaloisDeformation.IsSquareZeroExtension`, `GaloisDeformation.IsSquareZeroExtension.mul_eq_zero`,
  `GaloisDeformation.isSquareZeroExtension_id`,
  `TauCeti.Deformation.ArtinLocalAlg.IsSmallExtension.isSquareZeroExtension`: square-zero
  surjective ring homomorphisms, small-extension specialization, and positive/negative witnesses on
  `ZMod 4 →+* ZMod 2` and `ZMod 8 →+* ZMod 2`.
* `GaloisDeformation.idealMatrixAddSubgroup`, `GaloisDeformation.oneAddSqZero`,
  `GaloisDeformation.gl_map_surjective_of_isSquareZeroExtension`,
  `GaloisDeformation.idealMatrixMulEquivKerGL`, `GaloisDeformation.gl_squareZero_shortExact`:
  unconditional surjectivity of $\mathrm{GL}_n(\pi)$ and explicit isomorphism
  $M_n(\ker \pi) \simeq^* \ker(\mathrm{GL}_n(\pi))$.
* `GaloisDeformation.sqZeroAdjointAction`, `GaloisDeformation.conj_oneAddSqZero`,
  `GaloisDeformation.AdjointSqZeroModule`,
  `GaloisDeformation.sqZeroAdjoint_eq_of_augmentation_eq`: lift-independent distributive
  $\mathrm{GL}_n(A)$-action on $M_n(\ker \pi)$, conjugation equivariance, $\rho$-twisted
  $G$-module, and $k$-vector space / residual-image dependence along small extensions.
* `GaloisDeformation.d1_range_le_ker_d2`, `GaloisDeformation.SecondCohomology`,
  `GaloisDeformation.SecondCohomology.mk`, `GaloisDeformation.SecondCohomology.mk_eq_zero_iff`,
  `GaloisDeformation.SecondCohomology.mk_eq_iff`, `GaloisDeformation.SecondCohomology.map`,
  `GaloisDeformation.SecondCohomology.congr`: explicit algebraic second cohomology built on
  `TauCeti.ContCohomology.d1` / `d2` and `groupCohomology.IsCoboundary₂`.
-/

@[expose] public section

open CategoryTheory TauCeti.Deformation

namespace GaloisDeformation

section SquareZeroRingHom

section Basic

variable {A' A : Type*} [CommRing A'] [CommRing A]

/-- A ring homomorphism `π : A' →+* A` between commutative rings is a *square-zero surjective
extension* if `π` is surjective and `RingHom.ker π ^ 2 = ⊥`. -/
def IsSquareZeroExtension (π : A' →+* A) : Prop :=
  Function.Surjective π ∧ RingHom.ker π ^ 2 = ⊥

/-- Unfolding characterization of `GaloisDeformation.IsSquareZeroExtension`. -/
@[grind =]
theorem isSquareZeroExtension_iff {π : A' →+* A} :
    IsSquareZeroExtension π ↔ Function.Surjective π ∧ RingHom.ker π ^ 2 = ⊥ := Iff.rfl

/-- Surjectivity projection from `GaloisDeformation.IsSquareZeroExtension`. -/
theorem IsSquareZeroExtension.surjective {π : A' →+* A} (hπ : IsSquareZeroExtension π) :
    Function.Surjective π := hπ.1

/-- Square-zero kernel ideal projection from `GaloisDeformation.IsSquareZeroExtension`. -/
theorem IsSquareZeroExtension.ker_sq_eq_bot {π : A' →+* A} (hπ : IsSquareZeroExtension π) :
    RingHom.ker π ^ 2 = ⊥ := hπ.2

/-- Products of two elements in `RingHom.ker π` vanish when `π` is a square-zero extension. -/
theorem IsSquareZeroExtension.mul_eq_zero {π : A' →+* A} (hπ : IsSquareZeroExtension π)
    {x y : A'} (hx : x ∈ RingHom.ker π) (hy : y ∈ RingHom.ker π) : x * y = 0 := by
  rw [← Ideal.mem_bot, ← hπ.ker_sq_eq_bot, pow_two]
  exact Ideal.mul_mem_mul hx hy

end Basic

/-- The identity homomorphism of any commutative ring is a square-zero extension. -/
theorem isSquareZeroExtension_id (R : Type*) [CommRing R] :
    IsSquareZeroExtension (RingHom.id R) := by
  refine ⟨Function.surjective_id, ?_⟩
  rw [(RingHom.injective_iff_ker_eq_bot (RingHom.id R)).mp Function.injective_id, pow_two,
    Submodule.bot_mul]

/-- Active positive witness with nonzero kernel on nontrivial finite rings: `ZMod 4 →+* ZMod 2`. -/
theorem isSquareZeroExtension_zmod_four_to_two :
    IsSquareZeroExtension (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) ∧
      RingHom.ker (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) ≠ ⊥ := by
  refine ⟨⟨ZMod.castHom_surjective _, ?_⟩, fun hbot ↦ ?_⟩
  · rw [eq_bot_iff, pow_two, Ideal.mul_le]
    intro x hx y hy
    rw [RingHom.mem_ker] at hx hy
    rw [Ideal.mem_bot]
    revert x y hx hy; decide
  · have h2 : (2 : ZMod 4) ∈ RingHom.ker (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) := by
      rw [RingHom.mem_ker]; decide
    exact (by decide : (2 : ZMod 4) ≠ 0) (Ideal.mem_bot.mp (hbot ▸ h2))

/-- Non-tautology witness on nontrivial finite rings: `ZMod 8 →+* ZMod 2` is surjective yet not
square-zero (`2 * 2 = 4 ≠ 0`). -/
theorem not_isSquareZeroExtension_zmod_eight_to_two :
    Function.Surjective (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)) ∧
      ¬ IsSquareZeroExtension (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)) := by
  refine ⟨ZMod.castHom_surjective _, fun hπ ↦ ?_⟩
  have h2 : (2 : ZMod 8) ∈ RingHom.ker (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)) := by
    rw [RingHom.mem_ker]; decide
  exact (by decide : (2 : ZMod 8) * 2 ≠ 0) (hπ.mul_eq_zero h2 h2)

end SquareZeroRingHom

/-- Every small extension in `TauCeti.Deformation.ArtinLocalAlg Λ k` is a square-zero surjective
ring homomorphism because its kernel lies in the maximal ideal and is annihilated by it. -/
theorem _root_.TauCeti.Deformation.ArtinLocalAlg.IsSmallExtension.isSquareZeroExtension
    {Λ k : Type*} [CommRing Λ] [Field k] [Algebra Λ k]
    {A' A : ArtinLocalAlg Λ k} {f : A' ⟶ A} (hf : ArtinLocalAlg.IsSmallExtension f) :
    IsSquareZeroExtension (f.hom.left.hom : A'.obj.left →+* A.obj.left) := by
  refine ⟨hf.surjective, ?_⟩
  rw [pow_two, eq_bot_iff, ← hf.maximalIdeal_mul_ker]
  refine Ideal.mul_mono_left fun x hx ↦ ?_
  have hx' : f.hom.left.hom x = 0 := RingHom.mem_ker.mp hx
  rw [← ArtinLocalAlg.augmentation_eq_zero_iff,
    ← ArtinLocalAlg.augmentation_hom_apply f x, hx', map_zero]

section IdealMatrix

variable {A' : Type*} [CommRing A']

/-- The additive subgroup `M_n(I) ≤ Matrix n n A'` of `n × n` matrices with entries in `I`. -/
def idealMatrixAddSubgroup (n : Type*) (I : Ideal A') : AddSubgroup (Matrix n n A') where
  carrier := {X : Matrix n n A' | ∀ i j, X i j ∈ I}
  zero_mem' := fun _ _ ↦ I.zero_mem
  add_mem' := fun hX hY i j ↦ I.add_mem (hX i j) (hY i j)
  neg_mem' := fun hX i j ↦ I.neg_mem (hX i j)

/-- Definitional unfolding of `GaloisDeformation.idealMatrixAddSubgroup`. -/
theorem idealMatrixAddSubgroup_def (n : Type*) (I : Ideal A') :
    (idealMatrixAddSubgroup n I : Set (Matrix n n A')) = {X | ∀ i j, X i j ∈ I} := rfl

/-- A matrix lies in `idealMatrixAddSubgroup n I` iff every entry belongs to `I`. -/
@[simp, grind =]
theorem mem_idealMatrixAddSubgroup_iff {n : Type*} {I : Ideal A'} {X : Matrix n n A'} :
    X ∈ idealMatrixAddSubgroup n I ↔ ∀ i j, X i j ∈ I := Iff.rfl

/-- Two-sided ideal stability of `idealMatrixAddSubgroup n I` under matrix multiplication. -/
theorem mul_idealMatrix_mul_mem {n : Type*} [Fintype n] {I : Ideal A'}
    (U V : Matrix n n A') {X : Matrix n n A'} (hX : X ∈ idealMatrixAddSubgroup n I) :
    U * X * V ∈ idealMatrixAddSubgroup n I := fun i j ↦ by
  rw [Matrix.mul_apply]
  exact I.sum_mem fun r _ ↦ I.mul_mem_right (V r j) <| by
    rw [Matrix.mul_apply]
    exact I.sum_mem fun s _ ↦ I.mul_mem_left (U i s) (hX s r)

/-- If `I * J = ⊥`, matrices with entries in `I` annihilate matrices with entries in `J`. -/
theorem mul_eq_zero_of_ideal_mul_eq_bot {n : Type*} [Fintype n] {I J : Ideal A'}
    (hIJ : I * J = ⊥) {X Y : Matrix n n A'}
    (hX : X ∈ idealMatrixAddSubgroup n I) (hY : Y ∈ idealMatrixAddSubgroup n J) :
    X * Y = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  exact Finset.sum_eq_zero fun l _ ↦
    Ideal.mem_bot.mp (hIJ ▸ Ideal.mul_mem_mul (hX i l) (hY l j))

/-- When `I ^ 2 = ⊥`, the product of any two matrices in `idealMatrixAddSubgroup n I` vanishes. -/
theorem mul_eq_zero_of_mem_idealMatrix {n : Type*} [Fintype n] {I : Ideal A'}
    (hI : I ^ 2 = ⊥) {X Y : Matrix n n A'}
    (hX : X ∈ idealMatrixAddSubgroup n I) (hY : Y ∈ idealMatrixAddSubgroup n I) :
    X * Y = 0 :=
  mul_eq_zero_of_ideal_mul_eq_bot (by rwa [← pow_two]) hX hY

private lemma mul_idealMatrix_mul_eq_of_ideal_mul_eq_bot {n : Type*} [Fintype n]
    {I J : Ideal A'} (hIJ : I * J = ⊥) {U₁ U₂ V₁ V₂ X : Matrix n n A'}
    (hU : U₁ - U₂ ∈ idealMatrixAddSubgroup n I)
    (hV : V₁ - V₂ ∈ idealMatrixAddSubgroup n I)
    (hX : X ∈ idealMatrixAddSubgroup n J) : U₁ * X * V₁ = U₂ * X * V₂ := by
  classical
  have h1 := mul_eq_zero_of_ideal_mul_eq_bot hIJ hU hX
  have hU₂X : U₂ * X ∈ idealMatrixAddSubgroup n J := by
    simpa only [Matrix.mul_one] using mul_idealMatrix_mul_mem U₂ 1 hX
  have h2 := mul_eq_zero_of_ideal_mul_eq_bot ((mul_comm J I).trans hIJ) hU₂X hV
  calc U₁ * X * V₁
      = (U₁ - U₂) * X * V₁ + (U₂ * X) * (V₁ - V₂) + U₂ * X * V₂ := by noncomm_ring
    _ = U₂ * X * V₂ := by rw [h1, zero_mul, h2, add_zero, zero_add]

end IdealMatrix

section GLExactness

variable {A' A n : Type*} [CommRing A'] [CommRing A] [Fintype n] [DecidableEq n] {π : A' →+* A}

/-- For a square-zero extension `π : A' →+* A`, the invertible matrix `I_n + X ∈ GL_n(A')` with
explicit inverse `I_n - X` attached to `X ∈ M_n(ker π)`. -/
def oneAddSqZero (hπ : IsSquareZeroExtension π)
    (X : idealMatrixAddSubgroup n (RingHom.ker π)) : Matrix.GeneralLinearGroup n A' where
  val := 1 + X.1
  inv := 1 - X.1
  val_inv := by
    have hXX := mul_eq_zero_of_mem_idealMatrix hπ.ker_sq_eq_bot X.2 X.2
    calc (1 + X.1) * (1 - X.1) = 1 - X.1 + X.1 - X.1 * X.1 := by noncomm_ring
      _ = 1 := by rw [hXX, sub_add_cancel, sub_zero]
  inv_val := by
    have hXX := mul_eq_zero_of_mem_idealMatrix hπ.ker_sq_eq_bot X.2 X.2
    calc (1 - X.1) * (1 + X.1) = 1 + X.1 - X.1 - X.1 * X.1 := by noncomm_ring
      _ = 1 := by rw [hXX, add_sub_cancel_right, sub_zero]

/-- Underlying matrix of `oneAddSqZero hπ X` is `1 + X.1`. -/
@[simp, grind =] theorem coe_oneAddSqZero (hπ : IsSquareZeroExtension π)
    (X : idealMatrixAddSubgroup n (RingHom.ker π)) :
    ((oneAddSqZero hπ X : Matrix.GeneralLinearGroup n A') : Matrix n n A') = 1 + X.1 := rfl

/-- Underlying matrix of `(oneAddSqZero hπ X)⁻¹` is `1 - X.1`. -/
@[simp, grind =] theorem coe_inv_oneAddSqZero (hπ : IsSquareZeroExtension π)
    (X : idealMatrixAddSubgroup n (RingHom.ker π)) :
    ((↑(oneAddSqZero hπ X)⁻¹ : Matrix.GeneralLinearGroup n A') : Matrix n n A') = 1 - X.1 := rfl

/-- `oneAddSqZero hπ` maps `0` to the identity matrix `1`. -/
@[simp, grind =] theorem oneAddSqZero_zero (hπ : IsSquareZeroExtension π) :
    oneAddSqZero (n := n) hπ 0 = 1 := by ext i j; simp

/-- `oneAddSqZero hπ` sends matrix addition in `M_n(ker π)` to multiplication in `GL_n(A')`. -/
@[simp, grind =] theorem oneAddSqZero_add (hπ : IsSquareZeroExtension π)
    (X Y : idealMatrixAddSubgroup n (RingHom.ker π)) :
    oneAddSqZero hπ (X + Y) = oneAddSqZero hπ X * oneAddSqZero hπ Y := by
  apply Units.ext
  have hXY := mul_eq_zero_of_mem_idealMatrix hπ.ker_sq_eq_bot X.2 Y.2
  calc 1 + (X.1 + Y.1) = 1 + X.1 + Y.1 + X.1 * Y.1 := by rw [hXY, add_zero]; abel
    _ = (1 + X.1) * (1 + Y.1) := by noncomm_ring

/-- `oneAddSqZero hπ` sends matrix negation in `M_n(ker π)` to group inversion in `GL_n(A')`. -/
@[simp, grind =] theorem oneAddSqZero_neg (hπ : IsSquareZeroExtension π)
    (X : idealMatrixAddSubgroup n (RingHom.ker π)) :
    oneAddSqZero hπ (-X) = (oneAddSqZero hπ X)⁻¹ := by
  apply Units.ext; change 1 + (-X.1) = 1 - X.1; abel

/-- Subtraction identity `U_I(X - Y) = U_I(X) U_I(Y)⁻¹` for `oneAddSqZero`. -/
theorem oneAddSqZero_sub (hπ : IsSquareZeroExtension π)
    (X Y : idealMatrixAddSubgroup n (RingHom.ker π)) :
    oneAddSqZero hπ (X - Y) = oneAddSqZero hπ X * (oneAddSqZero hπ Y)⁻¹ := by
  rw [sub_eq_add_neg, oneAddSqZero_add, oneAddSqZero_neg]

/-- Reduction of `oneAddSqZero hπ X` along `GL_n(π)` equals `1`. -/
@[simp, grind =] theorem map_oneAddSqZero (hπ : IsSquareZeroExtension π)
    (X : idealMatrixAddSubgroup n (RingHom.ker π)) :
    Matrix.GeneralLinearGroup.map π (oneAddSqZero hπ X) = 1 := by
  apply Units.ext
  change (RingHom.mapMatrix π) (1 + X.1) = 1
  have hX0 : (RingHom.mapMatrix π) X.1 = 0 := Matrix.ext fun i j ↦ RingHom.mem_ker.mp (X.2 i j)
  rw [map_add, map_one, hX0, add_zero]

/-- Every matrix `oneAddSqZero hπ X` lies in `(Matrix.GeneralLinearGroup.map π).ker`. -/
theorem oneAddSqZero_mem_ker (hπ : IsSquareZeroExtension π)
    (X : idealMatrixAddSubgroup n (RingHom.ker π)) :
    oneAddSqZero hπ X ∈ (Matrix.GeneralLinearGroup.map (n := n) π).ker :=
  MonoidHom.mem_ker.mpr (map_oneAddSqZero hπ X)

/-- The parameterization `oneAddSqZero hπ` is injective. -/
theorem oneAddSqZero_injective (hπ : IsSquareZeroExtension π) :
    Function.Injective (oneAddSqZero (n := n) hπ) := fun X Y hXY ↦ by
  ext i j; simpa using (Matrix.ext_iff.mpr (Units.ext_iff.mp hXY)) i j

/-- Equality of `oneAddSqZero hπ X` and `oneAddSqZero hπ Y` is equivalent to `X = Y`. -/
@[simp, grind =]
theorem oneAddSqZero_inj {hπ : IsSquareZeroExtension π}
    {X Y : idealMatrixAddSubgroup n (RingHom.ker π)} :
    oneAddSqZero hπ X = oneAddSqZero hπ Y ↔ X = Y :=
  (oneAddSqZero_injective hπ).eq_iff

/-- `oneAddSqZero hπ X` equals `1` if and only if `X = 0`. -/
@[simp, grind =]
theorem oneAddSqZero_eq_one_iff {hπ : IsSquareZeroExtension π}
    {X : idealMatrixAddSubgroup n (RingHom.ker π)} :
    oneAddSqZero hπ X = 1 ↔ X = 0 := by
  rw [← oneAddSqZero_zero hπ, oneAddSqZero_inj]

/-- An invertible matrix `w ∈ GL_n(A')` lies in `ker(GL_n(π))` iff `w - I_n ∈ M_n(ker π)`. -/
theorem mem_ker_gl_map_iff {w : Matrix.GeneralLinearGroup n A'} :
    w ∈ (Matrix.GeneralLinearGroup.map (n := n) π).ker ↔
      ((w : Matrix n n A') - 1) ∈ idealMatrixAddSubgroup n (RingHom.ker π) := by
  rw [MonoidHom.mem_ker, Units.ext_iff]
  change (RingHom.mapMatrix π) (w : Matrix n n A') = 1 ↔ _
  rw [← sub_eq_zero, ← map_one (RingHom.mapMatrix π), ← map_sub, ← Matrix.ext_iff]
  rfl

/-- Explicit multiplicative group isomorphism `M_n(ker π) ≃* ker(GL_n(π))`. -/
def idealMatrixMulEquivKerGL (hπ : IsSquareZeroExtension π) :
    Multiplicative (idealMatrixAddSubgroup n (RingHom.ker π)) ≃*
      (Matrix.GeneralLinearGroup.map (n := n) π).ker where
  toFun x := ⟨oneAddSqZero hπ (Multiplicative.toAdd x),
    oneAddSqZero_mem_ker hπ (Multiplicative.toAdd x)⟩
  invFun u := Multiplicative.ofAdd ⟨(u.1 : Matrix n n A') - 1, mem_ker_gl_map_iff.mp u.2⟩
  left_inv x := by ext i j; simp
  right_inv u := by ext i j; simp
  map_mul' x y :=
    Subtype.ext (oneAddSqZero_add hπ (Multiplicative.toAdd x) (Multiplicative.toAdd y))

/-- Underlying `GL_n(A')` element of `idealMatrixMulEquivKerGL hπ x`. -/
@[simp, grind =]
theorem coe_idealMatrixMulEquivKerGL_apply (hπ : IsSquareZeroExtension π)
    (x : Multiplicative (idealMatrixAddSubgroup n (RingHom.ker π))) :
    ((idealMatrixMulEquivKerGL hπ x : (Matrix.GeneralLinearGroup.map (n := n) π).ker) :
      Matrix.GeneralLinearGroup n A') = oneAddSqZero hπ (Multiplicative.toAdd x) := rfl

/-- Explicit inverse evaluation of `(idealMatrixMulEquivKerGL hπ).symm u` as `u - I_n`. -/
@[simp, grind =]
theorem idealMatrixMulEquivKerGL_symm_apply (hπ : IsSquareZeroExtension π)
    (u : (Matrix.GeneralLinearGroup.map (n := n) π).ker) :
    (idealMatrixMulEquivKerGL hπ).symm u =
      Multiplicative.ofAdd ⟨(u.1 : Matrix n n A') - 1, mem_ker_gl_map_iff.mp u.2⟩ := rfl

/-- Applying `oneAddSqZero hπ` to `u - I_n` for `u ∈ ker(GL_n(π))` recovers `u`. -/
@[simp, grind =]
theorem oneAddSqZero_sub_one (hπ : IsSquareZeroExtension π)
    (u : (Matrix.GeneralLinearGroup.map (n := n) π).ker) :
    oneAddSqZero hπ ⟨(u.1 : Matrix n n A') - 1, mem_ker_gl_map_iff.mp u.2⟩ = u.1 :=
  congrArg Subtype.val ((idealMatrixMulEquivKerGL hπ).apply_symm_apply u)

/-- Applying `oneAddSqZero hπ` to `(idealMatrixMulEquivKerGL hπ).symm u` recovers `u.1`. -/
theorem oneAddSqZero_toAdd_idealMatrixMulEquivKerGL_symm (hπ : IsSquareZeroExtension π)
    (u : (Matrix.GeneralLinearGroup.map (n := n) π).ker) :
    oneAddSqZero hπ (Multiplicative.toAdd ((idealMatrixMulEquivKerGL hπ).symm u)) = u.1 :=
  oneAddSqZero_sub_one hπ u

/-- Unconditional surjectivity of `GL_n(π) : GL_n(A') →* GL_n(A)` for any square-zero surjective
ring homomorphism `π : A' →+* A` of commutative rings. -/
theorem gl_map_surjective_of_isSquareZeroExtension (hπ : IsSquareZeroExtension π) :
    Function.Surjective (Matrix.GeneralLinearGroup.map (n := n) π) := by
  intro u
  let U₀ : Matrix n n A' := Matrix.of fun i j ↦ (hπ.surjective ((u : Matrix n n A) i j)).choose
  let V₀ : Matrix n n A' := Matrix.of fun i j ↦ (hπ.surjective ((↑u⁻¹ : Matrix n n A) i j)).choose
  have hU₀ : (RingHom.mapMatrix π) U₀ = (u : Matrix n n A) :=
    Matrix.ext fun i j ↦ (hπ.surjective ((u : Matrix n n A) i j)).choose_spec
  have hV₀ : (RingHom.mapMatrix π) V₀ = (↑u⁻¹ : Matrix n n A) :=
    Matrix.ext fun i j ↦ (hπ.surjective ((↑u⁻¹ : Matrix n n A) i j)).choose_spec
  let E : Matrix n n A' := U₀ * V₀ - 1
  have hE : E ∈ idealMatrixAddSubgroup n (RingHom.ker π) := fun i j ↦ by
    rw [RingHom.mem_ker]
    have hmap : (RingHom.mapMatrix π) E = 0 := by
      rw [map_sub, map_mul, hU₀, hV₀, Units.mul_inv, map_one, sub_self]
    exact congrFun (congrFun hmap i) j
  have hEE := mul_eq_zero_of_mem_idealMatrix hπ.ker_sq_eq_bot hE hE
  have hUV : U₀ * (V₀ * (1 - E)) = 1 := by
    have hUVE : U₀ * V₀ = 1 + E := eq_add_of_sub_eq' rfl
    calc U₀ * (V₀ * (1 - E)) = (U₀ * V₀) * (1 - E) := (Matrix.mul_assoc _ _ _).symm
      _ = (1 + E) * (1 - E) := by rw [hUVE]
      _ = 1 - E + E - E * E := by noncomm_ring
      _ = 1 := by rw [hEE, sub_add_cancel, sub_zero]
  exact ⟨⟨U₀, V₀ * (1 - E), hUV, mul_eq_one_comm.mp hUV⟩,
    Units.ext (Matrix.ext fun i j ↦ congrFun (congrFun hU₀ i) j)⟩

/-- Short exactness of `1 → M_n(ker π) → GL_n(A') → GL_n(A) → 1` for a square-zero extension. -/
theorem gl_squareZero_shortExact (hπ : IsSquareZeroExtension π) :
    Function.Injective (oneAddSqZero (n := n) hπ) ∧
      (∀ u', Matrix.GeneralLinearGroup.map π u' = 1 ↔
        ∃ X : idealMatrixAddSubgroup n (RingHom.ker π), oneAddSqZero hπ X = u') ∧
      Function.Surjective (Matrix.GeneralLinearGroup.map (n := n) π) :=
  ⟨oneAddSqZero_injective hπ, fun u' ↦
    ⟨fun hu' ↦ ⟨Multiplicative.toAdd ((idealMatrixMulEquivKerGL hπ).symm ⟨u', hu'⟩),
      oneAddSqZero_toAdd_idealMatrixMulEquivKerGL_symm hπ ⟨u', hu'⟩⟩,
    fun ⟨X, hX⟩ ↦ hX ▸ map_oneAddSqZero hπ X⟩,
    gl_map_surjective_of_isSquareZeroExtension hπ⟩

end GLExactness

section AdjointAction

variable {A' A n : Type*} [CommRing A'] [CommRing A] [Fintype n] [DecidableEq n] {π : A' →+* A}

/-- Lift-independence of `U * X * V` for `X ∈ M_n(ker π)` when `RingHom.ker π ^ 2 = ⊥`. -/
theorem mul_idealMatrix_mul_eq_of_mapMatrix_eq (hker : RingHom.ker π ^ 2 = ⊥)
    {U₁ U₂ V₁ V₂ : Matrix n n A'}
    (hU : (RingHom.mapMatrix π) U₁ = (RingHom.mapMatrix π) U₂)
    (hV : (RingHom.mapMatrix π) V₁ = (RingHom.mapMatrix π) V₂)
    {X : Matrix n n A'} (hX : X ∈ idealMatrixAddSubgroup n (RingHom.ker π)) :
    U₁ * X * V₁ = U₂ * X * V₂ := by
  have hUm : U₁ - U₂ ∈ idealMatrixAddSubgroup n (RingHom.ker π) := fun i j ↦ by
    rw [Matrix.sub_apply, RingHom.mem_ker, map_sub, sub_eq_zero]
    exact congrFun (congrFun hU i) j
  have hVm : V₁ - V₂ ∈ idealMatrixAddSubgroup n (RingHom.ker π) := fun i j ↦ by
    rw [Matrix.sub_apply, RingHom.mem_ker, map_sub, sub_eq_zero]
    exact congrFun (congrFun hV i) j
  exact mul_idealMatrix_mul_eq_of_ideal_mul_eq_bot (by rwa [← pow_two]) hUm hVm hX

private theorem sqZeroLift_conj_eq (hπ : IsSquareZeroExtension π)
    (u : Matrix.GeneralLinearGroup n A)
    {U V : Matrix n n A'} (hU : (RingHom.mapMatrix π) U = (u : Matrix n n A))
    (hV : (RingHom.mapMatrix π) V = (↑u⁻¹ : Matrix n n A))
    (X : idealMatrixAddSubgroup n (RingHom.ker π)) :
    ((gl_map_surjective_of_isSquareZeroExtension hπ u).choose : Matrix n n A') * X.1 *
      (↑(gl_map_surjective_of_isSquareZeroExtension hπ u).choose⁻¹ : Matrix n n A') =
      U * X.1 * V := by
  let u' := (gl_map_surjective_of_isSquareZeroExtension hπ u).choose
  have hu' := (gl_map_surjective_of_isSquareZeroExtension hπ u).choose_spec
  have hU' : (RingHom.mapMatrix π) (u' : Matrix n n A') = (RingHom.mapMatrix π) U :=
    (Units.ext_iff.mp hu').trans hU.symm
  have hinv : Matrix.GeneralLinearGroup.map π u'⁻¹ = u⁻¹ := by rw [map_inv, hu']
  have hV' : (RingHom.mapMatrix π) (↑u'⁻¹ : Matrix n n A') = (RingHom.mapMatrix π) V :=
    (Units.ext_iff.mp hinv).trans hV.symm
  exact mul_idealMatrix_mul_eq_of_mapMatrix_eq hπ.ker_sq_eq_bot hU' hV' X.2

/-- Scalar action underlying `GaloisDeformation.sqZeroAdjointAction`. -/
noncomputable instance instSMulSqZeroAdjoint :
    SMul (Matrix.GeneralLinearGroup n A)
      (idealMatrixAddSubgroup n (RingHom.ker π)) where
  smul u X :=
    @dite _ (IsSquareZeroExtension π) (Classical.propDecidable _)
      (fun hπ ↦
        let u' := (gl_map_surjective_of_isSquareZeroExtension hπ u).choose
        ⟨(u' : Matrix n n A') * X.1 * (↑u'⁻¹ : Matrix n n A'), mul_idealMatrix_mul_mem _ _ X.2⟩)
      (fun _ ↦ X)

private theorem sqZeroAdjoint_smul_pos (hπ : IsSquareZeroExtension π)
    (u : Matrix.GeneralLinearGroup n A)
    (X : idealMatrixAddSubgroup n (RingHom.ker π)) :
    u • X =
      ⟨((gl_map_surjective_of_isSquareZeroExtension hπ u).choose : Matrix n n A') * X.1 *
          (↑(gl_map_surjective_of_isSquareZeroExtension hπ u).choose⁻¹ : Matrix n n A'),
        mul_idealMatrix_mul_mem _ _ X.2⟩ :=
  @dite_eq_left_of_eq_true _ (IsSquareZeroExtension π) (Classical.propDecidable _) _ _
    (eq_true hπ)

private theorem sqZeroAdjoint_smul_neg (hπ : ¬ IsSquareZeroExtension π)
    (u : Matrix.GeneralLinearGroup n A)
    (X : idealMatrixAddSubgroup n (RingHom.ker π)) :
    u • X = X :=
  @dite_eq_right_of_eq_false _ (IsSquareZeroExtension π) (Classical.propDecidable _) _ _
    (eq_false hπ)

/-- Distributive left adjoint action of `GL_n(A)` on `M_n(ker π)`: for a square-zero extension
`π`, `u • X` equals `Ũ * X * Ṽ` for any entrywise lifts `Ũ, Ṽ` of `u, u⁻¹`. -/
noncomputable instance sqZeroAdjointAction :
    DistribMulAction (Matrix.GeneralLinearGroup n A)
      (idealMatrixAddSubgroup n (RingHom.ker π)) where
  one_smul X := by
    by_cases hπ : IsSquareZeroExtension π
    · rw [sqZeroAdjoint_smul_pos hπ]; apply Subtype.ext
      exact (sqZeroLift_conj_eq hπ 1 (map_one (RingHom.mapMatrix π))
        (by rw [inv_one, Units.val_one, map_one]) X).trans (by simp)
    · exact sqZeroAdjoint_smul_neg hπ 1 X
  mul_smul u v X := by
    by_cases hπ : IsSquareZeroExtension π
    · rw [sqZeroAdjoint_smul_pos hπ (u * v), sqZeroAdjoint_smul_pos hπ v,
        sqZeroAdjoint_smul_pos hπ u]
      let u' := (gl_map_surjective_of_isSquareZeroExtension hπ u).choose
      have hu' := (gl_map_surjective_of_isSquareZeroExtension hπ u).choose_spec
      let v' := (gl_map_surjective_of_isSquareZeroExtension hπ v).choose
      have hv' := (gl_map_surjective_of_isSquareZeroExtension hπ v).choose_spec
      apply Subtype.ext
      have huv : Matrix.GeneralLinearGroup.map π (u' * v') = u * v := by rw [map_mul, hu', hv']
      have hU := Units.ext_iff.mp huv
      have hinv : Matrix.GeneralLinearGroup.map π (v'⁻¹ * u'⁻¹) = (u * v)⁻¹ := by
        rw [← mul_inv_rev, map_inv, huv]
      refine (sqZeroLift_conj_eq hπ (u * v) hU (Units.ext_iff.mp hinv) X).trans ?_
      change (u' : Matrix n n A') * (v' : Matrix n n A') * X.1 *
          ((↑v'⁻¹ : Matrix n n A') * (↑u'⁻¹ : Matrix n n A')) =
        (u' : Matrix n n A') * ((v' : Matrix n n A') * X.1 * (↑v'⁻¹ : Matrix n n A')) *
          (↑u'⁻¹ : Matrix n n A')
      noncomm_ring
    · rw [sqZeroAdjoint_smul_neg hπ, sqZeroAdjoint_smul_neg hπ, sqZeroAdjoint_smul_neg hπ]
  smul_zero u := by
    by_cases hπ : IsSquareZeroExtension π
    · rw [sqZeroAdjoint_smul_pos hπ]; apply Subtype.ext
      change _ * (0 : Matrix n n A') * _ = 0
      rw [Matrix.mul_zero, Matrix.zero_mul]
    · exact sqZeroAdjoint_smul_neg hπ u 0
  smul_add u X Y := by
    by_cases hπ : IsSquareZeroExtension π
    · rw [sqZeroAdjoint_smul_pos hπ, sqZeroAdjoint_smul_pos hπ, sqZeroAdjoint_smul_pos hπ]
      apply Subtype.ext
      change _ * (X.1 + Y.1) * _ = _ * X.1 * _ + _ * Y.1 * _
      rw [Matrix.mul_add, Matrix.add_mul]
    · rw [sqZeroAdjoint_smul_neg hπ, sqZeroAdjoint_smul_neg hπ, sqZeroAdjoint_smul_neg hπ]

/-- Explicit lift-independent formula `(u • X).1 = U * X.1 * V` for entrywise lifts `U, V` of
`u` and `u⁻¹`. -/
theorem sqZeroAdjoint_val_eq_of_lifts (hπ : IsSquareZeroExtension π)
    (u : Matrix.GeneralLinearGroup n A) {U V : Matrix n n A'}
    (hU : (RingHom.mapMatrix π) U = (u : Matrix n n A))
    (hV : (RingHom.mapMatrix π) V = (↑u⁻¹ : Matrix n n A))
    (X : idealMatrixAddSubgroup n (RingHom.ker π)) :
    (u • X).1 = U * X.1 * V := by
  rw [sqZeroAdjoint_smul_pos hπ]
  exact sqZeroLift_conj_eq hπ u hU hV X

/-- Action of `GL_n(π)(u')` on `X ∈ M_n(ker π)` is conjugation `u' * X * u'⁻¹`. -/
@[simp, grind =]
theorem sqZeroAdjoint_map_val (hπ : IsSquareZeroExtension π)
    (u' : Matrix.GeneralLinearGroup n A') (X : idealMatrixAddSubgroup n (RingHom.ker π)) :
    (Matrix.GeneralLinearGroup.map π u' • X).1 =
      (u' : Matrix n n A') * X.1 * (↑u'⁻¹ : Matrix n n A') :=
  sqZeroAdjoint_val_eq_of_lifts hπ (Matrix.GeneralLinearGroup.map π u') rfl
    (by rw [← map_inv]; rfl) X

/-- Conjugating `oneAddSqZero hπ X` by `u' ∈ GL_n(A')` applies `GL_n(π)(u')` to `X`. -/
@[simp, grind =]
theorem conj_oneAddSqZero (hπ : IsSquareZeroExtension π)
    (u' : Matrix.GeneralLinearGroup n A') (X : idealMatrixAddSubgroup n (RingHom.ker π)) :
    u' * oneAddSqZero hπ X * u'⁻¹ =
      oneAddSqZero hπ (Matrix.GeneralLinearGroup.map π u' • X) := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, coe_oneAddSqZero, coe_oneAddSqZero, sqZeroAdjoint_map_val hπ]
  calc (u' : Matrix n n A') * (1 + X.1) * (↑u'⁻¹ : Matrix n n A')
      = (u' : Matrix n n A') * (↑u'⁻¹ : Matrix n n A') +
          (u' : Matrix n n A') * X.1 * (↑u'⁻¹ : Matrix n n A') := by noncomm_ring
    _ = 1 + (u' : Matrix n n A') * X.1 * (↑u'⁻¹ : Matrix n n A') := by rw [Units.mul_inv]

/-- Semidirect product multiplication law `(U_I(X) u') (U_I(Y) v') = U_I(X + π(u') • Y) (u' v')`. -/
theorem oneAddSqZero_mul_mul (hπ : IsSquareZeroExtension π)
    (X Y : idealMatrixAddSubgroup n (RingHom.ker π))
    (u' v' : Matrix.GeneralLinearGroup n A') :
    (oneAddSqZero hπ X * u') * (oneAddSqZero hπ Y * v') =
      oneAddSqZero hπ (X + Matrix.GeneralLinearGroup.map π u' • Y) * (u' * v') := by
  calc (oneAddSqZero hπ X * u') * (oneAddSqZero hπ Y * v')
      = oneAddSqZero hπ X * (u' * oneAddSqZero hπ Y * u'⁻¹) * (u' * v') := by group
    _ = oneAddSqZero hπ (X + Matrix.GeneralLinearGroup.map π u' • Y) * (u' * v') := by
        rw [conj_oneAddSqZero hπ, ← oneAddSqZero_add]

/-- The additive group `M_n(ker π)` equipped with the left `G`-action pulled back along `ρ`. -/
@[ext]
structure AdjointSqZeroModule {G : Type*} [Monoid G]
    (hπ : IsSquareZeroExtension π) (ρ : G →* Matrix.GeneralLinearGroup n A) where
  /-- The underlying matrix in `idealMatrixAddSubgroup n (RingHom.ker π)`. -/
  val : idealMatrixAddSubgroup n (RingHom.ker π)

namespace AdjointSqZeroModule

section Instances

variable {G : Type*} [Monoid G] (hπ : IsSquareZeroExtension π)
  (ρ : G →* Matrix.GeneralLinearGroup n A)

/-- Additive commutative group structure on `AdjointSqZeroModule hπ ρ`. -/
instance instAddCommGroup : AddCommGroup (AdjointSqZeroModule hπ ρ) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul k x := ⟨k • x.val⟩
  zsmul k x := ⟨k • x.val⟩
  add_assoc x y z := AdjointSqZeroModule.ext (add_assoc x.val y.val z.val)
  zero_add x := AdjointSqZeroModule.ext (zero_add x.val)
  add_zero x := AdjointSqZeroModule.ext (add_zero x.val)
  nsmul_zero x := AdjointSqZeroModule.ext (zero_smul ℕ x.val)
  nsmul_succ k x := AdjointSqZeroModule.ext (succ_nsmul x.val k)
  sub_eq_add_neg x y := AdjointSqZeroModule.ext (sub_eq_add_neg x.val y.val)
  zsmul_zero' x := AdjointSqZeroModule.ext (zero_smul ℤ x.val)
  zsmul_succ' k x := AdjointSqZeroModule.ext (SubNegMonoid.zsmul_succ' k x.val)
  zsmul_neg' k x := AdjointSqZeroModule.ext (SubNegMonoid.zsmul_neg' k x.val)
  neg_add_cancel x := AdjointSqZeroModule.ext (neg_add_cancel x.val)
  add_comm x y := AdjointSqZeroModule.ext (add_comm x.val y.val)

/-- Distributive left `G`-action on `AdjointSqZeroModule hπ ρ` via `g • x = ⟨ρ g • x.val⟩`. -/
noncomputable instance instDistribMulAction :
    DistribMulAction G (AdjointSqZeroModule hπ ρ) where
  smul g x := ⟨ρ g • x.val⟩
  one_smul x := AdjointSqZeroModule.ext (by change ρ 1 • x.val = x.val; rw [map_one, one_smul])
  mul_smul g h x := AdjointSqZeroModule.ext
    (by change ρ (g * h) • x.val = ρ g • (ρ h • x.val); rw [map_mul, mul_smul])
  smul_zero g := AdjointSqZeroModule.ext (smul_zero (ρ g))
  smul_add g x y := AdjointSqZeroModule.ext (smul_add (ρ g) x.val y.val)

variable {hπ ρ}

/-- Underlying matrix of `0 : AdjointSqZeroModule hπ ρ`. -/
@[simp, grind =] theorem zero_val : (0 : AdjointSqZeroModule hπ ρ).val = 0 := rfl

/-- Underlying matrix of `x + y` in `AdjointSqZeroModule hπ ρ`. -/
@[simp, grind =] theorem add_val (x y : AdjointSqZeroModule hπ ρ) :
    (x + y).val = x.val + y.val := rfl

/-- Underlying matrix of `-x` in `AdjointSqZeroModule hπ ρ`. -/
@[simp, grind =] theorem neg_val (x : AdjointSqZeroModule hπ ρ) : (-x).val = -x.val := rfl

/-- Underlying matrix of `x - y` in `AdjointSqZeroModule hπ ρ`. -/
@[simp, grind =] theorem sub_val (x y : AdjointSqZeroModule hπ ρ) :
    (x - y).val = x.val - y.val := rfl

/-- Underlying matrix of `g • x` in `AdjointSqZeroModule hπ ρ`. -/
@[simp, grind =] theorem smul_val (g : G) (x : AdjointSqZeroModule hπ ρ) :
    (g • x).val = ρ g • x.val := rfl

end Instances

end AdjointSqZeroModule

end AdjointAction

section SmallExtensionModuleAndAction

variable {Λ k : Type*} [CommRing Λ] [Field k] [Algebra Λ k]
  {A' A : ArtinLocalAlg Λ k} {f : A' ⟶ A}

/-- Along a small extension `f : A' ⟶ A`, multiplication on `ker f` depends only on the residue
image in `k` under `A'.augmentation`. -/
theorem smallExt_lift_mul_ker_eq (hf : ArtinLocalAlg.IsSmallExtension f)
    {c : k} {c₁ c₂ : A'.obj.left}
    (hc₁ : A'.augmentation c₁ = c) (hc₂ : A'.augmentation c₂ = c)
    {x : A'.obj.left} (hx : x ∈ RingHom.ker (f.hom.left.hom : A'.obj.left →+* A.obj.left)) :
    c₁ * x = c₂ * x := by
  have hmem : c₁ - c₂ ∈ IsLocalRing.maximalIdeal A'.obj.left := by
    rw [← ArtinLocalAlg.augmentation_eq_zero_iff, map_sub, hc₁, hc₂, sub_self]
  have h0 : (c₁ - c₂) * x = 0 :=
    Ideal.mem_bot.mp (hf.maximalIdeal_mul_ker ▸ Ideal.mul_mem_mul hmem hx)
  exact sub_eq_zero.mp (by rwa [sub_mul] at h0)

/-- Along a small extension `f : A' ⟶ A` in `ArtinLocalAlg Λ k`, the adjoint action of `GL_n(A)` on
`M_n(ker f)` depends only on the residual image in `GL_n(k)` under `A.augmentation`. -/
theorem sqZeroAdjoint_eq_of_augmentation_eq (hf : ArtinLocalAlg.IsSmallExtension f)
    {n : Type*} [Fintype n] [DecidableEq n]
    {u₁ u₂ : Matrix.GeneralLinearGroup n A.obj.left}
    (hu : Matrix.GeneralLinearGroup.map (A.augmentation : A.obj.left →+* k) u₁ =
      Matrix.GeneralLinearGroup.map (A.augmentation : A.obj.left →+* k) u₂)
    (X : idealMatrixAddSubgroup n
      (RingHom.ker (f.hom.left.hom : A'.obj.left →+* A.obj.left))) :
    u₁ • X = u₂ • X := by
  obtain ⟨u₁', hu₁'⟩ := gl_map_surjective_of_isSquareZeroExtension hf.isSquareZeroExtension u₁
  obtain ⟨u₂', hu₂'⟩ := gl_map_surjective_of_isSquareZeroExtension hf.isSquareZeroExtension u₂
  apply Subtype.ext
  rw [← hu₁', ← hu₂', sqZeroAdjoint_map_val hf.isSquareZeroExtension,
    sqZeroAdjoint_map_val hf.isSquareZeroExtension]
  have hcomp : (A.augmentation : A.obj.left →+* k).comp
      (f.hom.left.hom : A'.obj.left →+* A.obj.left) = (A'.augmentation : A'.obj.left →+* k) :=
    RingHom.ext fun x ↦ ArtinLocalAlg.augmentation_hom_apply f x
  have haug_eq : Matrix.GeneralLinearGroup.map (A'.augmentation : A'.obj.left →+* k) u₁' =
      Matrix.GeneralLinearGroup.map (A'.augmentation : A'.obj.left →+* k) u₂' := by
    rw [← hcomp, Matrix.GeneralLinearGroup.map_comp, MonoidHom.comp_apply, MonoidHom.comp_apply,
      hu₁', hu₂', hu]
  have haug_inv : Matrix.GeneralLinearGroup.map (A'.augmentation : A'.obj.left →+* k) u₁'⁻¹ =
      Matrix.GeneralLinearGroup.map (A'.augmentation : A'.obj.left →+* k) u₂'⁻¹ := by
    rw [map_inv, map_inv, haug_eq]
  have hU_max : (u₁' : Matrix n n A'.obj.left) - (u₂' : Matrix n n A'.obj.left) ∈
      idealMatrixAddSubgroup n (IsLocalRing.maximalIdeal A'.obj.left) := fun i j ↦ by
    rw [← ArtinLocalAlg.augmentation_eq_zero_iff, Matrix.sub_apply, map_sub, sub_eq_zero]
    exact congrArg (fun w : Matrix.GeneralLinearGroup n k ↦ (w : Matrix n n k) i j) haug_eq
  have hV_max : (↑u₁'⁻¹ : Matrix n n A'.obj.left) - (↑u₂'⁻¹ : Matrix n n A'.obj.left) ∈
      idealMatrixAddSubgroup n (IsLocalRing.maximalIdeal A'.obj.left) := fun i j ↦ by
    rw [← ArtinLocalAlg.augmentation_eq_zero_iff, Matrix.sub_apply, map_sub, sub_eq_zero]
    exact congrArg (fun w : Matrix.GeneralLinearGroup n k ↦ (w : Matrix n n k) i j) haug_inv
  exact mul_idealMatrix_mul_eq_of_ideal_mul_eq_bot hf.maximalIdeal_mul_ker hU_max hV_max X.2

/-- Any element `u ∈ GL_n(A)` with `GL_n(π_A)(u) = 1` acts trivially on `M_n(ker f)` for a small
extension `f : A' ⟶ A`. -/
theorem sqZeroAdjoint_eq_self_of_augmentation_eq_one (hf : ArtinLocalAlg.IsSmallExtension f)
    {n : Type*} [Fintype n] [DecidableEq n] {u : Matrix.GeneralLinearGroup n A.obj.left}
    (hu : Matrix.GeneralLinearGroup.map (A.augmentation : A.obj.left →+* k) u = 1)
    (X : idealMatrixAddSubgroup n
      (RingHom.ker (f.hom.left.hom : A'.obj.left →+* A.obj.left))) : u • X = X :=
  (sqZeroAdjoint_eq_of_augmentation_eq hf (by rw [hu, map_one]) X).trans (one_smul _ X)

end SmallExtensionModuleAndAction

section SecondCohomology

variable (G : Type*) [Monoid G] (M : Type*) [AddCommGroup M] [DistribMulAction G M]

/-- Every inhomogeneous 2-coboundary is an inhomogeneous 2-cocycle:
`range (d1 G M) ≤ ker (d2 G M)`. -/
theorem d1_range_le_ker_d2 :
    (TauCeti.ContCohomology.d1 G M).range ≤ (TauCeti.ContCohomology.d2 G M).ker := by
  rintro c ⟨b, rfl⟩
  exact AddMonoidHom.mem_ker.mpr (TauCeti.ContCohomology.d2_comp_d1_apply b)

/-- Explicit algebraic second inhomogeneous cohomology group
`H²(G, M) = ker (d2 G M) ⧸ range (d1 G M)`. -/
def SecondCohomology : Type _ :=
  (TauCeti.ContCohomology.d2 G M).ker ⧸
    (TauCeti.ContCohomology.d1 G M).range.addSubgroupOf (TauCeti.ContCohomology.d2 G M).ker

/-- Additive commutative group structure on `SecondCohomology G M`. -/
instance instAddCommGroupSecondCohomology : AddCommGroup (SecondCohomology G M) :=
  inferInstanceAs
    (AddCommGroup ((TauCeti.ContCohomology.d2 G M).ker ⧸
      (TauCeti.ContCohomology.d1 G M).range.addSubgroupOf (TauCeti.ContCohomology.d2 G M).ker))

variable {G M}

/-- The canonical quotient homomorphism `ker (d2 G M) →+ SecondCohomology G M`. -/
def SecondCohomology.mk : (TauCeti.ContCohomology.d2 G M).ker →+ SecondCohomology G M :=
  QuotientAddGroup.mk'
    ((TauCeti.ContCohomology.d1 G M).range.addSubgroupOf (TauCeti.ContCohomology.d2 G M).ker)

/-- Definitional unfolding of `GaloisDeformation.SecondCohomology.mk`. -/
theorem SecondCohomology.mk_def :
    (SecondCohomology.mk : (TauCeti.ContCohomology.d2 G M).ker →+ SecondCohomology G M) =
      QuotientAddGroup.mk'
        ((TauCeti.ContCohomology.d1 G M).range.addSubgroupOf (TauCeti.ContCohomology.d2 G M).ker) :=
  rfl

/-- Surjectivity of `SecondCohomology.mk`. -/
theorem SecondCohomology.mk_surjective :
    Function.Surjective
      (SecondCohomology.mk : (TauCeti.ContCohomology.d2 G M).ker →+ SecondCohomology G M) :=
  QuotientAddGroup.mk'_surjective _

/-- A 2-cocycle represents `0` in `SecondCohomology G M` iff it is a 2-coboundary. -/
@[simp, grind =]
theorem SecondCohomology.mk_eq_zero_iff {c : (TauCeti.ContCohomology.d2 G M).ker} :
    SecondCohomology.mk c = 0 ↔ groupCohomology.IsCoboundary₂ (c : G × G → M) := by
  change QuotientAddGroup.mk' _ c = 0 ↔ _
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf,
    AddMonoidHom.mem_range]
  simp [groupCohomology.IsCoboundary₂, funext_iff]

/-- Two 2-cocycles represent the same class iff their difference is a 2-coboundary. -/
theorem SecondCohomology.mk_eq_iff {c₁ c₂ : (TauCeti.ContCohomology.d2 G M).ker} :
    SecondCohomology.mk c₁ = SecondCohomology.mk c₂ ↔
      groupCohomology.IsCoboundary₂
        (fun p ↦ (c₁ : G × G → M) p - (c₂ : G × G → M) p) := by
  rw [← sub_eq_zero, ← map_sub, SecondCohomology.mk_eq_zero_iff]
  rfl

/-- Functorial additive homomorphism on `SecondCohomology` along a `G`-equivariant additive map. -/
def SecondCohomology.map {N : Type*} [AddCommGroup N] [DistribMulAction G N]
    (φ : M →+ N) (hφ : ∀ (g : G) (m : M), φ (g • m) = g • φ m) :
    SecondCohomology G M →+ SecondCohomology G N :=
  QuotientAddGroup.lift
    ((TauCeti.ContCohomology.d1 G M).range.addSubgroupOf (TauCeti.ContCohomology.d2 G M).ker)
    (SecondCohomology.mk.comp
      { toFun := fun c ↦ ⟨fun p ↦ φ (c.1 p), by
          rw [AddMonoidHom.mem_ker]; ext ⟨g, h, j⟩
          simpa only [TauCeti.ContCohomology.d2_apply, Pi.zero_apply, map_sub, map_add, map_zero,
            hφ] using congrArg φ (congrFun (AddMonoidHom.mem_ker.mp c.2) (g, h, j))⟩
        map_zero' := by ext p; simp
        map_add' := fun _ _ ↦ by ext p; simp })
    (by
      rintro c ⟨b, hb⟩
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, SecondCohomology.mk_eq_zero_iff]
      exact ⟨fun g ↦ φ (b g), fun g h ↦ by
        simpa [map_sub, map_add, hφ] using congrArg φ (congrFun hb (g, h))⟩)

/-- Evaluation of `SecondCohomology.map φ hφ` on a cohomology class `SecondCohomology.mk c`. -/
@[simp, grind =]
theorem SecondCohomology.map_mk {N : Type*} [AddCommGroup N] [DistribMulAction G N]
    (φ : M →+ N) (hφ : ∀ (g : G) (m : M), φ (g • m) = g • φ m)
    (c : (TauCeti.ContCohomology.d2 G M).ker) :
    SecondCohomology.map φ hφ (SecondCohomology.mk c) =
      SecondCohomology.mk ⟨fun p ↦ φ (c.1 p), by
        rw [AddMonoidHom.mem_ker]; ext ⟨g, h, j⟩
        simpa only [TauCeti.ContCohomology.d2_apply, Pi.zero_apply, map_sub, map_add, map_zero,
          hφ] using congrArg φ (congrFun (AddMonoidHom.mem_ker.mp c.2) (g, h, j))⟩ := rfl

/-- Additive isomorphism on `SecondCohomology` induced by a `G`-equivariant `AddEquiv`. -/
def SecondCohomology.congr {N : Type*} [AddCommGroup N] [DistribMulAction G N]
    (e : M ≃+ N) (he : ∀ (g : G) (m : M), e (g • m) = g • e m) :
    SecondCohomology G M ≃+ SecondCohomology G N where
  toFun := SecondCohomology.map e.toAddMonoidHom he
  invFun := SecondCohomology.map e.symm.toAddMonoidHom fun g m ↦
    e.injective (by
      change e (e.symm (g • m)) = e (g • e.symm m)
      rw [e.apply_symm_apply, he, e.apply_symm_apply])
  left_inv x := by obtain ⟨c, rfl⟩ := SecondCohomology.mk_surjective x; simp
  right_inv y := by obtain ⟨c, rfl⟩ := SecondCohomology.mk_surjective y; simp
  map_add' := map_add _

/-- Evaluation of `SecondCohomology.congr e he` on a cohomology class `SecondCohomology.mk c`. -/
@[simp, grind =]
theorem SecondCohomology.congr_mk {N : Type*} [AddCommGroup N] [DistribMulAction G N]
    (e : M ≃+ N) (he : ∀ (g : G) (m : M), e (g • m) = g • e m)
    (c : (TauCeti.ContCohomology.d2 G M).ker) :
    SecondCohomology.congr e he (SecondCohomology.mk c) =
      SecondCohomology.mk ⟨fun p ↦ e (c.1 p), by
        rw [AddMonoidHom.mem_ker]; ext ⟨g, h, j⟩
        simpa only [TauCeti.ContCohomology.d2_apply, Pi.zero_apply, map_sub, map_add, map_zero,
          he] using congrArg e (congrFun (AddMonoidHom.mem_ker.mp c.2) (g, h, j))⟩ := rfl

end SecondCohomology

end GaloisDeformation
