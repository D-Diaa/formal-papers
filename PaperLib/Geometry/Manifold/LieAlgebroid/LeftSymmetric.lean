module

public import PaperLib.Geometry.Manifold.LieAlgebroid.Connection
public import Mathlib.Algebra.NonAssoc.PreLie.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.VectorField
import TauCeti.Geometry.Manifold.Algebra.SmoothFunctions
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Left-Symmetric Algebroids, Sub-Adjacent Lie Algebroids, and Flat Connections

A left-symmetric algebroid over a real smooth manifold `M` is a real vector bundle `V → M`
equipped with a smooth fiberwise linear anchor `ρ : V → TM` and an `ℝ`-bilinear product
`(a, b) ↦ a ▹ b` on smooth sections `Γ(V)` that is `C^∞(M, ℝ)`-linear in the first slot, satisfies
the right Leibniz rule `a ▹ (f • b) = f • (a ▹ b) + (ρ(a) f) • b`, and has a left-symmetric
associator `(a ▹ b) ▹ c - a ▹ (b ▹ c) = (b ▹ a) ▹ c - b ▹ (a ▹ c)`. Every left-symmetric
algebroid `L` induces a sub-adjacent Lie algebroid `L.toLieAlgebroid`, a canonical flat connection
`L.leftMulConnection`, and a `LeftPreLieAlgebra ℝ` structure on `L.Sections`.

## Main declarations

* `Manifold.LeftSymmetricAlgebroid`, `LeftSymmetricAlgebroid.anchorField`,
  `LeftSymmetricAlgebroid.anchorDeriv`, `LeftSymmetricAlgebroid.productLinearMap`,
  `LeftSymmetricAlgebroid.associator`: core carrier, anchor derivations, bundled left
  multiplication, and associator.
* `Manifold.LeftSymmetricAlgebroid.subadjacentBracket`,
  `LeftSymmetricAlgebroid.toLieAlgebroid`, `LeftSymmetricAlgebroid.anchor_subadjacentBracket`:
  sub-adjacent commutator bracket and Lie algebroid.
* `Manifold.LeftSymmetricAlgebroid.leftMulConnection`,
  `LeftSymmetricAlgebroid.isFlat_leftMulConnection`, `LeftSymmetricAlgebroid.Sections`,
  `LeftSymmetricAlgebroid.sectionsEquiv`, `LeftSymmetricAlgebroid.Sections.instLeftPreLieRing`,
  `LeftSymmetricAlgebroid.Sections.instLeftPreLieAlgebra`: flat connection and pre-Lie sections.
* `Manifold.LeftSymmetricAlgebroid.abelian`, `LeftSymmetricAlgebroid.flatTangent`,
  `LeftSymmetricAlgebroid.flatTangent_toLieAlgebroid`,
  `LeftSymmetricAlgebroid.exists_flatTangent_product_ne_comm_and_associator_ne_zero`: canonical
  constructions and non-degeneracy witnesses on `ℝ`.

## References

* J. Liu, Y. Sheng, C. Bai, and Z. Chen, *Left-symmetric algebroids*, Math. Nachr. 289 (2016),
  1893–1908.
* K. C. H. Mackenzie, *General Theory of Lie Groupoids and Lie Algebroids*, Cambridge University
  Press (2005).
-/

public section

noncomputable section

open Bundle Manifold VectorField
open scoped ContDiff

namespace Manifold

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]

variable (I F V) in
/-- A left-symmetric algebroid structure on a real vector bundle `V → M`: a smooth fiberwise linear
anchor `ρ : V → TM` and an `ℝ`-bilinear product on smooth sections that is `C^∞(M, ℝ)`-linear on
the left, obeys the right Leibniz rule along `ρ`, and has a left-symmetric associator. -/
@[ext]
structure LeftSymmetricAlgebroid where
  /-- The anchor map, a smooth bundle homomorphism from `V` to `TM`. -/
  anchor : Cₛ^∞⟮I; F →L[ℝ] E, fun x ↦ V x →L[ℝ] TangentSpace I x⟯
  /-- The `ℝ`-bilinear left-symmetric product on smooth sections of `V`. -/
  product : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯
  /-- Left `C^∞(M, ℝ)`-linearity of the section product. -/
  product_smul_left (f : C^∞⟮I, M; ℝ⟯) (a b : Cₛ^∞⟮I; F, V⟯) :
    product (f • a) b = f • product a b
  /-- Pointwise right Leibniz rule for the section product along the anchor. -/
  product_smul_right_apply (a b : Cₛ^∞⟮I; F, V⟯) (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    product a (f • b) x = f x • product a b x + mvfderiv I f x (anchor x (a x)) • b x
  /-- Left-symmetry of the associator:
  `(a ▹ b) ▹ c - a ▹ (b ▹ c) = (b ▹ a) ▹ c - b ▹ (a ▹ c)`. -/
  associator_symm (a b c : Cₛ^∞⟮I; F, V⟯) :
    product (product a b) c - product a (product b c) =
      product (product b a) c - product b (product a c)

/-- Two left-symmetric algebroids are equal when their anchors and section products agree. -/
add_decl_doc LeftSymmetricAlgebroid.ext
/-- Equality of left-symmetric algebroids reduces to equality of anchors and section products. -/
add_decl_doc LeftSymmetricAlgebroid.ext_iff

namespace LeftSymmetricAlgebroid

variable (L : LeftSymmetricAlgebroid I F V)

/-- The anchor applied to smooth sections, as a `C^∞(M, ℝ)`-linear map to smooth vector fields. -/
def anchorField : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ where
  toFun a := ⟨fun x ↦ L.anchor x (a x), L.anchor.contMDiff.clm_bundle_apply a.contMDiff⟩
  map_add' a b := by ext x; simp
  map_smul' f a := by ext x; simp

@[simp] theorem anchorField_apply (a : Cₛ^∞⟮I; F, V⟯) (x : M) :
    L.anchorField a x = L.anchor x (a x) := (rfl)

/-- Directional derivative `ρ(a) f` of a smooth function `f` along the anchor of a section `a`. -/
def anchorDeriv (a : Cₛ^∞⟮I; F, V⟯) (f : C^∞⟮I, M; ℝ⟯) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x ↦ mvfderiv I f x (L.anchor x (a x)),
    contMDiffOn_univ.1 <| ContMDiffOn.contMDiffOn_mvfderiv_apply f.contMDiff.contMDiffOn
      isOpen_univ (L.anchorField a).contMDiff.contMDiffOn (by simp)⟩

@[simp] theorem anchorDeriv_apply (a : Cₛ^∞⟮I; F, V⟯) (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    L.anchorDeriv a f x = mvfderiv I f x (L.anchor x (a x)) := (rfl)

/-- The derivative along the anchor of the zero section vanishes. -/
@[simp] theorem anchorDeriv_zero_left (f : C^∞⟮I, M; ℝ⟯) : L.anchorDeriv 0 f = 0 := by
  ext x
  simp only [anchorDeriv_apply, ContMDiffSection.coe_zero, Pi.zero_apply, map_zero,
    ContMDiffMap.coe_zero]

/-- The derivative of a constant smooth function along the anchor vanishes. -/
@[simp] theorem anchorDeriv_const_right (a : Cₛ^∞⟮I; F, V⟯) (c : ℝ) :
    L.anchorDeriv a (ContMDiffMap.const c) = 0 := by
  ext x
  simp only [anchorDeriv_apply, ContMDiffMap.coe_zero, Pi.zero_apply]
  rw [ContMDiffMap.const, ContMDiffMap.coeFn_mk, mvfderiv_const, _root_.zero_apply]

/-- The derivative of the zero function along the anchor vanishes. -/
@[simp] theorem anchorDeriv_zero_right (a : Cₛ^∞⟮I; F, V⟯) : L.anchorDeriv a 0 = 0 :=
  L.anchorDeriv_const_right a 0

/-- The derivative along the anchor is additive in the section slot. -/
@[simp] theorem anchorDeriv_add_left (a b : Cₛ^∞⟮I; F, V⟯) (f : C^∞⟮I, M; ℝ⟯) :
    L.anchorDeriv (a + b) f = L.anchorDeriv a f + L.anchorDeriv b f := by
  ext x
  simp only [anchorDeriv_apply, ContMDiffSection.coe_add, Pi.add_apply, map_add,
    ContMDiffMap.coe_add]

/-- The derivative along the anchor is `C^∞(M, ℝ)`-linear in the section slot. -/
@[simp] theorem anchorDeriv_smul_left (g : C^∞⟮I, M; ℝ⟯) (a : Cₛ^∞⟮I; F, V⟯) (f : C^∞⟮I, M; ℝ⟯) :
    L.anchorDeriv (g • a) f = g * L.anchorDeriv a f := by
  ext x
  simp only [anchorDeriv_apply, ContMDiffSection.smul_apply, map_smul, smul_eq_mul,
    ContMDiffMap.coe_mul, Pi.mul_apply]

/-- The derivative along the anchor is additive in the function slot. -/
@[simp] theorem anchorDeriv_add_right (a : Cₛ^∞⟮I; F, V⟯) (f g : C^∞⟮I, M; ℝ⟯) :
    L.anchorDeriv a (f + g) = L.anchorDeriv a f + L.anchorDeriv a g := by
  ext x
  simp only [anchorDeriv_apply, ContMDiffMap.coe_add, Pi.add_apply,
    mvfderiv_add (f.contMDiff.mdifferentiableAt (by simp))
      (g.contMDiff.mdifferentiableAt (by simp)), _root_.add_apply]

/-- The Leibniz product rule `ρ(a)(f * g) = f * ρ(a) g + (ρ(a) f) * g`. -/
@[simp] theorem anchorDeriv_mul_right (a : Cₛ^∞⟮I; F, V⟯) (f g : C^∞⟮I, M; ℝ⟯) :
    L.anchorDeriv a (f * g) = f * L.anchorDeriv a g + L.anchorDeriv a f * g := by
  ext x
  simp only [anchorDeriv_apply, ContMDiffMap.coe_mul, ContMDiffMap.coe_add, Pi.mul_apply,
    Pi.add_apply, mvfderiv_mul (f.contMDiff.mdifferentiableAt (by simp))
      (g.contMDiff.mdifferentiableAt (by simp)), _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

attribute [simp] LeftSymmetricAlgebroid.product_smul_left

/-- Global sectionwise right Leibniz rule `a ▹ (f • b) = f • (a ▹ b) + (ρ(a) f) • b`. -/
@[simp] theorem product_smul_right (a b : Cₛ^∞⟮I; F, V⟯) (f : C^∞⟮I, M; ℝ⟯) :
    L.product a (f • b) = f • L.product a b + L.anchorDeriv a f • b := by
  ext x; simp [L.product_smul_right_apply]

/-- Left multiplication in `L`, bundled as a `C^∞(M, ℝ)`-linear map into `End_ℝ(Γ(V))`. -/
def productLinearMap : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯ where
  toFun a := L.product a
  map_add' a b := L.product.map_add a b
  map_smul' f a := by ext b x; simp [L.product_smul_left]

@[simp] theorem productLinearMap_apply (a b : Cₛ^∞⟮I; F, V⟯) :
    L.productLinearMap a b = L.product a b := (rfl)

/-- The associator `Ass(a, b, c) = (a ▹ b) ▹ c - a ▹ (b ▹ c)` of three smooth sections. -/
def associator (a b c : Cₛ^∞⟮I; F, V⟯) : Cₛ^∞⟮I; F, V⟯ :=
  L.product (L.product a b) c - L.product a (L.product b c)

theorem associator_def (a b c : Cₛ^∞⟮I; F, V⟯) :
    L.associator a b c = L.product (L.product a b) c - L.product a (L.product b c) := (rfl)

@[simp] theorem associator_apply (a b c : Cₛ^∞⟮I; F, V⟯) (x : M) :
    L.associator a b c x = L.product (L.product a b) c x - L.product a (L.product b c) x := (rfl)

/-- Symmetry of the associator in its first two arguments: `Ass(a, b, c) = Ass(b, a, c)`. -/
theorem associator_comm (a b c : Cₛ^∞⟮I; F, V⟯) :
    L.associator a b c = L.associator b a c := L.associator_symm a b c

/-! ### Sub-adjacent Lie bracket and sub-adjacent Lie algebroid -/

/-- The sub-adjacent commutator bracket `[a, b] = a ▹ b - b ▹ a` on smooth sections. -/
def subadjacentBracket : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯ :=
  L.product - L.product.flip

theorem subadjacentBracket_def : L.subadjacentBracket = L.product - L.product.flip := (rfl)

@[simp] theorem subadjacentBracket_apply (a b : Cₛ^∞⟮I; F, V⟯) :
    L.subadjacentBracket a b = L.product a b - L.product b a := (rfl)

/-- Alternation of the sub-adjacent commutator bracket: `[a, a] = 0`. -/
theorem subadjacentBracket_self (a : Cₛ^∞⟮I; F, V⟯) :
    L.subadjacentBracket a a = 0 := sub_self (L.product a a)

/-- Skew-symmetry of the sub-adjacent commutator bracket: `[a, b] = -[b, a]`. -/
theorem subadjacentBracket_swap (a b : Cₛ^∞⟮I; F, V⟯) :
    L.subadjacentBracket a b = -L.subadjacentBracket b a := by
  simp only [subadjacentBracket_apply, neg_sub]

/-- Left multiplication represents the sub-adjacent bracket by commutators:
`[a, b] ▹ c = a ▹ (b ▹ c) - b ▹ (a ▹ c)`. -/
theorem product_subadjacentBracket_eq_commutator (a b c : Cₛ^∞⟮I; F, V⟯) :
    L.product (L.subadjacentBracket a b) c =
      L.product a (L.product b c) - L.product b (L.product a c) := by
  rw [subadjacentBracket_apply, map_sub, LinearMap.sub_apply]
  exact sub_eq_sub_iff_sub_eq_sub.1 (L.associator_symm a b c)

/-- Jacobi identity (in Leibniz derivation form) for the sub-adjacent commutator bracket. -/
theorem subadjacentBracket_jacobi (a b c : Cₛ^∞⟮I; F, V⟯) :
    L.subadjacentBracket a (L.subadjacentBracket b c) =
      L.subadjacentBracket (L.subadjacentBracket a b) c +
        L.subadjacentBracket b (L.subadjacentBracket a c) := by
  have h1 := sub_eq_zero.2 (L.associator_symm a b c)
  have h2 := sub_eq_zero.2 (L.associator_symm b c a)
  have h3 := sub_eq_zero.2 (L.associator_symm c a b)
  simp only [subadjacentBracket_apply, map_sub, LinearMap.sub_apply]
  refine sub_eq_zero.1 ?_
  calc
    _ = -(L.product (L.product a b) c - L.product a (L.product b c) -
          (L.product (L.product b a) c - L.product b (L.product a c))) -
        (L.product (L.product b c) a - L.product b (L.product c a) -
          (L.product (L.product c b) a - L.product c (L.product b a))) -
        (L.product (L.product c a) b - L.product c (L.product a b) -
          (L.product (L.product a c) b - L.product a (L.product c b))) := by abel
    _ = 0 := by rw [h1, h2, h3]; simp

/-- Right Leibniz rule for the sub-adjacent commutator bracket along the anchor derivation. -/
theorem subadjacentBracket_smul_right (a b : Cₛ^∞⟮I; F, V⟯) (f : C^∞⟮I, M; ℝ⟯) :
    L.subadjacentBracket a (f • b) = f • L.subadjacentBracket a b + L.anchorDeriv a f • b := by
  rw [subadjacentBracket_apply, L.product_smul_right, L.product_smul_left,
    subadjacentBracket_apply, smul_sub]
  abel

/-- The sub-adjacent Lie algebroid of a left-symmetric algebroid `L`, sharing the same anchor and
equipped with the commutator bracket `L.subadjacentBracket`. -/
def toLieAlgebroid : TauCeti.LieAlgebroid I F V where
  anchor := L.anchor
  bracket := L.subadjacentBracket
  bracket_self := L.subadjacentBracket_self
  bracket_bracket := L.subadjacentBracket_jacobi
  bracket_smul_apply a b f x := by
    simpa only [ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.smul_apply,
      anchorDeriv_apply] using congr($(L.subadjacentBracket_smul_right a b f) x)

@[simp] theorem toLieAlgebroid_anchor : L.toLieAlgebroid.anchor = L.anchor := (rfl)

@[simp] theorem toLieAlgebroid_bracket : L.toLieAlgebroid.bracket = L.subadjacentBracket := (rfl)

@[simp] theorem toLieAlgebroid_anchorField : L.toLieAlgebroid.anchorField = L.anchorField := by
  ext a x; rw [TauCeti.LieAlgebroid.anchorField_apply, anchorField_apply, toLieAlgebroid_anchor]

@[simp] theorem toLieAlgebroid_anchorDeriv (a : Cₛ^∞⟮I; F, V⟯) (f : C^∞⟮I, M; ℝ⟯) :
    L.toLieAlgebroid.anchorDeriv a f = L.anchorDeriv a f := by
  ext x; rw [TauCeti.LieAlgebroid.anchorDeriv_apply, anchorDeriv_apply, toLieAlgebroid_anchor]

/-- Over a finite-dimensional Hausdorff base manifold, the anchor of a left-symmetric algebroid
over a smooth vector bundle intertwines the sub-adjacent bracket with `VectorField.mlieBracket`. -/
theorem anchor_subadjacentBracket [FiniteDimensional ℝ E] [T2Space M]
    [ContMDiffVectorBundle ∞ F V I] (a b : Cₛ^∞⟮I; F, V⟯) (x : M) :
    L.anchor x (L.subadjacentBracket a b x) =
      VectorField.mlieBracket I (L.anchorField a) (L.anchorField b) x := by
  simpa only [toLieAlgebroid_anchor, toLieAlgebroid_bracket, toLieAlgebroid_anchorField] using
    L.toLieAlgebroid.anchor_bracket a b x

/-! ### Canonical flat connection by left multiplication and left pre-Lie sections -/

/-- Left multiplication `∇_a b = a ▹ b` defines a canonical connection on `V` over the
sub-adjacent Lie algebroid `L.toLieAlgebroid`. -/
def leftMulConnection : L.toLieAlgebroid.Connection F V where
  nabla := L.productLinearMap
  nabla_smul a f s := by
    rw [productLinearMap_apply, productLinearMap_apply, toLieAlgebroid_anchorDeriv,
      L.product_smul_right]

@[simp] theorem leftMulConnection_nabla_apply (a b : Cₛ^∞⟮I; F, V⟯) :
    L.leftMulConnection.nabla a b = L.product a b := (rfl)

/-- The left-multiplication connection `L.leftMulConnection` over `L.toLieAlgebroid` is flat. -/
theorem isFlat_leftMulConnection : L.leftMulConnection.IsFlat := by
  rw [TauCeti.LieAlgebroid.Connection.isFlat_iff]; intro a b s
  rw [TauCeti.LieAlgebroid.Connection.curvature_apply]
  simp only [leftMulConnection_nabla_apply, toLieAlgebroid_bracket]
  rw [L.product_subadjacentBracket_eq_commutator, sub_self]

/-- Type synonym for the smooth sections `Γ(V)` indexed by `L`, carrying its left pre-Lie algebra
multiplication `s * t = s ▹ t`. -/
def Sections (_L : LeftSymmetricAlgebroid I F V) : Type _ := Cₛ^∞⟮I; F, V⟯

namespace Sections

/-- Additive commutative group structure on `L.Sections`. -/
instance instAddCommGroup : AddCommGroup L.Sections := inferInstanceAs (AddCommGroup Cₛ^∞⟮I; F, V⟯)

/-- Real vector space structure on `L.Sections`. -/
instance instModule : Module ℝ L.Sections := inferInstanceAs (Module ℝ Cₛ^∞⟮I; F, V⟯)

/-- `C^∞(M, ℝ)`-module structure on `L.Sections`. -/
instance instModuleContMDiffMap : Module C^∞⟮I, M; ℝ⟯ L.Sections :=
  inferInstanceAs (Module C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯)

/-- Scalar tower compatibility between `ℝ` and `C^∞(M, ℝ)` on `L.Sections`. -/
instance instIsScalarTower : IsScalarTower ℝ C^∞⟮I, M; ℝ⟯ L.Sections :=
  inferInstanceAs (IsScalarTower ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯)

/-- Commutativity of `ℝ` and `C^∞(M, ℝ)` scalar actions on `L.Sections`. -/
instance instSMulCommClass : SMulCommClass ℝ C^∞⟮I, M; ℝ⟯ L.Sections :=
  inferInstanceAs (SMulCommClass ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯)

end Sections

/-- Canonical `C^∞(M, ℝ)`-linear equivalence identifying `L.Sections` with `Cₛ^∞⟮I; F, V⟯`. -/
def sectionsEquiv : L.Sections ≃ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ := LinearEquiv.refl _ _

namespace Sections

/-- Multiplication on `L.Sections` given by `L.product`. -/
instance instMul : Mul L.Sections where
  mul s t := L.sectionsEquiv.symm (L.product (L.sectionsEquiv s) (L.sectionsEquiv t))

private theorem mul_def_aux (s t : L.Sections) :
    s * t = L.sectionsEquiv.symm (L.product (L.sectionsEquiv s) (L.sectionsEquiv t)) := rfl

/-- Non-unital non-associative ring structure on `L.Sections` given by `L.product`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing L.Sections :=
  { instAddCommGroup L, instMul L with
    left_distrib := fun _ _ _ ↦ by simp only [mul_def_aux, map_add]
    right_distrib := fun _ _ _ ↦ by simp only [mul_def_aux, map_add, LinearMap.add_apply]
    zero_mul := fun _ ↦ by simp only [mul_def_aux, map_zero, LinearMap.zero_apply]
    mul_zero := fun _ ↦ by simp only [mul_def_aux, map_zero] }

/-- Left pre-Lie ring structure on `L.Sections`. -/
instance instLeftPreLieRing : LeftPreLieRing L.Sections where
  assoc_symm' s t u := L.sectionsEquiv.injective <| by
    simp only [_root_.associator_apply, mul_def_aux, map_sub, LinearEquiv.apply_symm_apply]
    exact L.associator_symm _ _ _

end Sections

@[simp] theorem sectionsEquiv_mul (s t : L.Sections) :
    L.sectionsEquiv (s * t) = L.product (L.sectionsEquiv s) (L.sectionsEquiv t) :=
  L.sectionsEquiv.apply_symm_apply _

@[simp] theorem sectionsEquiv_associator (s t u : L.Sections) :
    L.sectionsEquiv (_root_.associator s t u) =
      L.associator (L.sectionsEquiv s) (L.sectionsEquiv t) (L.sectionsEquiv u) := by
  rw [_root_.associator_apply, map_sub, sectionsEquiv_mul, sectionsEquiv_mul, sectionsEquiv_mul,
    sectionsEquiv_mul, associator_def]

namespace Sections

/-- Scalar tower compatibility `r • (s * t) = (r • s) * t` over `ℝ` on `L.Sections`. -/
instance instIsScalarTowerReal : IsScalarTower ℝ L.Sections L.Sections where
  smul_assoc r s t := L.sectionsEquiv.injective <| by
    change L.sectionsEquiv ((r • s) * t) = L.sectionsEquiv (r • (s * t))
    rw [LinearMapClass.map_smul_of_tower L.sectionsEquiv r (s * t), sectionsEquiv_mul,
      sectionsEquiv_mul, LinearMapClass.map_smul_of_tower L.sectionsEquiv r s, map_smul,
      LinearMap.smul_apply]

/-- Scalar commutativity `r • (s * t) = s * (r • t)` over `ℝ` on `L.Sections`. -/
instance instSMulCommClassReal : SMulCommClass ℝ L.Sections L.Sections where
  smul_comm r s t := L.sectionsEquiv.injective <| by
    change L.sectionsEquiv (r • (s * t)) = L.sectionsEquiv (s * (r • t))
    rw [LinearMapClass.map_smul_of_tower L.sectionsEquiv r (s * t), sectionsEquiv_mul,
      sectionsEquiv_mul, LinearMapClass.map_smul_of_tower L.sectionsEquiv r t, map_smul]

/-- Left pre-Lie algebra structure over `ℝ` on `L.Sections`. -/
instance instLeftPreLieAlgebra : LeftPreLieAlgebra ℝ L.Sections where

end Sections

/-! ### Abelian and flat-tangent constructions and sharpness witnesses -/

variable (I F V) in
/-- The abelian left-symmetric algebroid on `V → M`, with zero anchor and zero section product. -/
def abelian : LeftSymmetricAlgebroid I F V where
  anchor := 0
  product := 0
  product_smul_left _ _ _ := by simp
  product_smul_right_apply _ _ _ _ := by
    simp only [LinearMap.zero_apply, ContMDiffSection.coe_zero, Pi.zero_apply, smul_zero,
      _root_.zero_apply, map_zero, zero_smul, add_zero]
  associator_symm _ _ _ := by simp

@[simp] theorem abelian_anchor_apply (x : M) (v : V x) :
    (abelian I F V).anchor x v = 0 := (rfl)

@[simp] theorem abelian_product_apply (a b : Cₛ^∞⟮I; F, V⟯) (x : M) :
    (abelian I F V).product a b x = 0 := (rfl)

/-- The sub-adjacent Lie algebroid of `abelian I F V` is `TauCeti.LieAlgebroid.abelian I F V`. -/
@[simp] theorem abelian_toLieAlgebroid :
    (abelian I F V).toLieAlgebroid = TauCeti.LieAlgebroid.abelian I F V := by ext x v <;> simp

end LeftSymmetricAlgebroid

end General

namespace LeftSymmetricAlgebroid

section FlatTangent

private abbrev toModelField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : E → Type _)⟯) : E → E := fun x ↦ X x

private theorem contDiff_toModelField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : E → Type _)⟯) :
    ContDiff ℝ ∞ (toModelField X) :=
  (contMDiff_vectorSpace_iff_contDiff (V := (X : ∀ x : E, TangentSpace 𝓘(ℝ, E) x))).1 X.contMDiff

private def flatTangentSection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → E) (hu : ContDiff ℝ ∞ u) :
    Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : E → Type _)⟯ :=
  ⟨fun x ↦ u x,
    (contMDiff_vectorSpace_iff_contDiff (V := fun x : E ↦ (u x : TangentSpace 𝓘(ℝ, E) x))).2 hu⟩

private theorem contDiff_flatTangent_product {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X Y : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : E → Type _)⟯) :
    ContDiff ℝ ∞ (fun x : E ↦ fderiv ℝ (toModelField Y) x (toModelField X x)) :=
  ((contDiff_toModelField Y).contDiff_fderiv_apply (m := ∞) (by simp)).comp
    (contDiff_id.prodMk (contDiff_toModelField X))

/-- The canonical flat left-symmetric algebroid on the tangent bundle of a real normed space `E`,
with the identity anchor and directional-derivative product `(X ▹ Y)(x) = DY(x)(X(x))`. -/
def flatTangent (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    LeftSymmetricAlgebroid 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : E → Type _) where
  anchor :=
    { toFun x := ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x)
      contMDiff_toFun :=
        TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const (c := fun _ ↦ .id ℝ E)
          (fun _ _ hx _ ↦ ContinuousLinearMap.inCoordinates_id hx) }
  product := LinearMap.mk₂ ℝ
    (fun X Y ↦ flatTangentSection (fun x ↦ fderiv ℝ (toModelField Y) x (toModelField X x))
      (contDiff_flatTangent_product X Y))
    (fun X₁ X₂ Y ↦ ContMDiffSection.ext fun x ↦
      map_add (fderiv ℝ (toModelField Y) x) (toModelField X₁ x) (toModelField X₂ x))
    (fun c X Y ↦ ContMDiffSection.ext fun x ↦
      map_smul (fderiv ℝ (toModelField Y) x) c (toModelField X x))
    (fun X Y₁ Y₂ ↦ ContMDiffSection.ext fun x ↦ by
      have h₁ : DifferentiableAt ℝ (toModelField Y₁) x :=
        (contDiff_toModelField Y₁).contDiffAt.differentiableAt (by simp)
      have h₂ : DifferentiableAt ℝ (toModelField Y₂) x :=
        (contDiff_toModelField Y₂).contDiffAt.differentiableAt (by simp)
      have hsum : toModelField (Y₁ + Y₂) = toModelField Y₁ + toModelField Y₂ := rfl
      change fderiv ℝ (toModelField (Y₁ + Y₂)) x (toModelField X x) =
        fderiv ℝ (toModelField Y₁) x (toModelField X x) +
          fderiv ℝ (toModelField Y₂) x (toModelField X x)
      rw [hsum, fderiv_add h₁ h₂, _root_.add_apply])
    (fun c X Y ↦ ContMDiffSection.ext fun x ↦ by
      have hY : DifferentiableAt ℝ (toModelField Y) x :=
        (contDiff_toModelField Y).contDiffAt.differentiableAt (by simp)
      have hsm : toModelField (c • Y) = c • toModelField Y := rfl
      change fderiv ℝ (toModelField (c • Y)) x (toModelField X x) =
        c • fderiv ℝ (toModelField Y) x (toModelField X x)
      rw [hsm, fderiv_const_smul hY, _root_.smul_apply])
  product_smul_left f X Y := ContMDiffSection.ext fun x ↦ by
    rw [ContMDiffSection.smul_apply]
    exact (congrArg (fderiv ℝ (toModelField Y) x) (ContMDiffSection.smul_apply f X x)).trans
      (map_smul (fderiv ℝ (toModelField Y) x) (f x) (toModelField X x))
  product_smul_right_apply X Y f x := by
    have hf : DifferentiableAt ℝ (f : E → ℝ) x :=
      (contMDiff_iff_contDiff.1 f.contMDiff).contDiffAt.differentiableAt (by simp)
    have hY : DifferentiableAt ℝ (toModelField Y) x :=
      (contDiff_toModelField Y).contDiffAt.differentiableAt (by simp)
    have hfY : toModelField (f • Y) = (f : E → ℝ) • toModelField Y :=
      funext fun y ↦ ContMDiffSection.smul_apply f Y y
    have hgoal : fderiv ℝ (toModelField (f • Y)) x (toModelField X x) =
        f x • fderiv ℝ (toModelField Y) x (toModelField X x) +
          mvfderiv 𝓘(ℝ, E) f x (X x) • toModelField Y x := by
      rw [hfY, TauCeti.mvfderiv_eq_fderiv_apply f x (X x), fderiv_smul hf hY, _root_.add_apply,
        _root_.smul_apply, ContinuousLinearMap.smulRight_apply]
    exact hgoal
  associator_symm X Y Z := ContMDiffSection.ext fun x ↦ by
    have hX : DifferentiableAt ℝ (toModelField X) x :=
      (contDiff_toModelField X).contDiffAt.differentiableAt (by simp)
    have hY : DifferentiableAt ℝ (toModelField Y) x :=
      (contDiff_toModelField Y).contDiffAt.differentiableAt (by simp)
    have hZ_cd : ContDiffAt ℝ ∞ (toModelField Z) x := (contDiff_toModelField Z).contDiffAt
    have hdZ : DifferentiableAt ℝ (fderiv ℝ (toModelField Z)) x :=
      (hZ_cd.fderiv_right (m := (1 : ℕ∞)) (by simp)).differentiableAt one_ne_zero
    have hgoal :
        fderiv ℝ (toModelField Z) x (fderiv ℝ (toModelField Y) x (toModelField X x)) -
            fderiv ℝ (fun y ↦ fderiv ℝ (toModelField Z) y (toModelField Y y)) x
              (toModelField X x) =
          fderiv ℝ (toModelField Z) x (fderiv ℝ (toModelField X) x (toModelField Y x)) -
            fderiv ℝ (fun y ↦ fderiv ℝ (toModelField Z) y (toModelField X y)) x
              (toModelField Y x) := by
      rw [fderiv_clm_apply hdZ hY, fderiv_clm_apply hdZ hX, _root_.add_apply, _root_.add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.flip_apply,
        (hZ_cd.isSymmSndFDerivAt (by simp)).eq (toModelField X x) (toModelField Y x)]
      abel
    exact hgoal

@[simp] theorem flatTangent_anchor_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (v : TangentSpace 𝓘(ℝ, E) x) : (flatTangent E).anchor x v = v := (rfl)

@[simp] theorem flatTangent_product_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X Y : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : E → Type _)⟯) (x : E) :
    (flatTangent E).product X Y x = fderiv ℝ (fun y : E ↦ (Y y : E)) x (X x) := (rfl)

/-- On a finite-dimensional real normed space `E`, the sub-adjacent Lie algebroid of
`flatTangent E` coincides with `TauCeti.LieAlgebroid.tangent 𝓘(ℝ, E) E`. -/
@[simp] theorem flatTangent_toLieAlgebroid (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    (flatTangent E).toLieAlgebroid = TauCeti.LieAlgebroid.tangent 𝓘(ℝ, E) E := by
  refine TauCeti.LieAlgebroid.ext
    (ContMDiffSection.ext fun x ↦ ContinuousLinearMap.ext fun v ↦ by simp)
    (LinearMap.ext fun X ↦ LinearMap.ext fun Y ↦ ContMDiffSection.ext fun x ↦ ?_)
  rw [toLieAlgebroid_bracket, subadjacentBracket_apply, ContMDiffSection.coe_sub, Pi.sub_apply,
    flatTangent_product_apply, flatTangent_product_apply,
    TauCeti.LieAlgebroid.tangent_bracket_apply]
  exact (congrFun (VectorField.mlieBracket_eq_lieBracket (𝕜 := ℝ) (F := E)
    (V := (X : ∀ y : E, TangentSpace 𝓘(ℝ, E) y))
    (W := (Y : ∀ y : E, TangentSpace 𝓘(ℝ, E) y))) x).symm

/-- Explicit non-degeneracy witnesses on `flatTangent ℝ`: its section product is neither
commutative, nor skew-symmetric, nor associative. -/
theorem exists_flatTangent_product_ne_comm_and_associator_ne_zero :
    (∃ X Y : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ, (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)⟯,
      (flatTangent ℝ).product X Y ≠ (flatTangent ℝ).product Y X) ∧
    (∃ X : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ, (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)⟯,
      (flatTangent ℝ).product X X ≠ 0) ∧
    (∃ X Y Z : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ, (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)⟯,
      (flatTangent ℝ).associator X Y Z ≠ 0) := by
  let c1 := flatTangentSection (fun _ : ℝ ↦ (1 : ℝ)) contDiff_const
  let lin := flatTangentSection (fun t : ℝ ↦ t) contDiff_id
  let quad := flatTangentSection (fun t : ℝ ↦ t ^ 2) (contDiff_id.pow 2)
  have hlin_val : toModelField lin = fun t : ℝ ↦ t := rfl
  have hquad_val : toModelField quad = fun t : ℝ ↦ t ^ 2 := rfl
  have hc1_val : toModelField c1 = fun _ : ℝ ↦ (1 : ℝ) := rfl
  have hprod_val (U W : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ, (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)⟯) (t : ℝ) :
      toModelField ((flatTangent ℝ).product U W) t =
        fderiv ℝ (toModelField W) t (toModelField U t) := rfl
  have hlin_prod (t : ℝ) : toModelField ((flatTangent ℝ).product lin lin) t = t := by
    rw [hprod_val, hlin_val]; simp
  have hquad_lin (t : ℝ) : toModelField ((flatTangent ℝ).product lin quad) t = 2 * t ^ 2 := by
    rw [hprod_val, hquad_val, hlin_val, (hasDerivAt_pow 2 t).hasFDerivAt.fderiv]
    simp [pow_two]; ring
  refine ⟨⟨c1, lin, fun h ↦ ?_⟩, ⟨lin, fun h ↦ ?_⟩, ⟨lin, lin, quad, fun h ↦ ?_⟩⟩
  · have h0 := congrArg (fun s ↦ toModelField s 0) h
    rw [hprod_val, hprod_val, hlin_val, hc1_val] at h0; simp at h0
  · have h1 : toModelField ((flatTangent ℝ).product lin lin) 1 = 0 :=
      congrArg (fun s ↦ toModelField s 1) h
    rw [hlin_prod 1] at h1
    exact one_ne_zero h1
  · have h1 : toModelField ((flatTangent ℝ).associator lin lin quad) 1 = 0 :=
      congrArg (fun s ↦ toModelField s 1) h
    have hass : toModelField ((flatTangent ℝ).associator lin lin quad) 1 =
        toModelField ((flatTangent ℝ).product ((flatTangent ℝ).product lin lin) quad) 1 -
          toModelField ((flatTangent ℝ).product lin ((flatTangent ℝ).product lin quad)) 1 := rfl
    have hlin_eq : (flatTangent ℝ).product lin lin = lin := ContMDiffSection.ext hlin_prod
    have h_iter :
        toModelField ((flatTangent ℝ).product lin ((flatTangent ℝ).product lin quad)) 1 = 4 := by
      rw [hprod_val, show toModelField ((flatTangent ℝ).product lin quad) = fun s ↦ 2 * s ^ 2 from
        funext hquad_lin, hlin_val, ((hasDerivAt_pow 2 (1 : ℝ)).const_mul 2).hasFDerivAt.fderiv]
      simp; norm_num
    rw [hass, hlin_eq, hquad_lin 1, h_iter] at h1; norm_num at h1

end FlatTangent

end LeftSymmetricAlgebroid

end Manifold
