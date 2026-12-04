module

public import PaperLib.Algebra.LieSuperalgebra.Basic
public import PaperLib.Algebra.NonAssoc.LeftSymmetric

import TauCeti.Algebra.DirectSum.HomogeneousExtend
import TauCeti.Algebra.DirectSum.Internal

/-!
# Skew-Symmetric Bicharacters, Associative, Lie, and Pre-Lie Color Algebras

Foundational theory of color-graded algebraic structures indexed by an additive abelian group `G`
and a skew-symmetric bicharacter `ε : G → G → Kˣ` over a commutative ring `K`:

1. **Skew-symmetric bicharacters (`PaperLib.LieColor.SkewBicharacter`)**: bicharacters
   `ε : G × G → Kˣ` satisfying `ε(a, b) * ε(b, a) = 1`, with unit-normalization, inversion
   identities, `ε(a, a) ∈ {1, -1}` over integral domains, the trivial bicharacter, field-map
   construction, and the Koszul sign bicharacter on `ZMod 2`.
2. **Bilinear homogeneous extension (`PaperLib.DirectSum.bilinearExtend`)**: canonical
   `K`-bilinear extension of a family `f a b : 𝒜 a →ₗ[K] ℬ b →ₗ[K] M` across internal direct-sum
   decompositions `𝒜` and `ℬ`, together with degree-`0` graded bilinear maps and actions
   (`PaperLib.LieColor.IsGradedBilinearMap`, `PaperLib.LieColor.IsGradedAction`).
3. **Associative, Lie, and pre-Lie color algebras**: `PaperLib.LieColor.IsEpsCommAssocAlgebra`,
   `PaperLib.LieColor.IsLieColorAlgebra` (with cyclic and derivation Jacobi equivalence),
   `PaperLib.LieColor.IsPreLieColorAlgebra`, the color commutator Lie color algebra
   `PaperLib.LieColor.commBracket`, left-multiplication Lie color representations, and bridges to
   `LieSuperalgebra` (`G = ZMod 2`) and ungraded `LinearMap.IsLeftSymmetric` (`Subsingleton G`).

## Main definitions

- `PaperLib.DirectSum.bilinearExtend`: canonical `K`-bilinear extension of homogeneous bilinear
  maps on internal direct-sum decompositions.
- `PaperLib.LieColor.SkewBicharacter`, `PaperLib.LieColor.SkewBicharacter.trivial`,
  `PaperLib.LieColor.SkewBicharacter.ofFieldMap`, `PaperLib.LieColor.SkewBicharacter.koszul`.
- `PaperLib.LieColor.IsGradedBilinearMap`, `PaperLib.LieColor.IsGradedAction`.
- `PaperLib.LieColor.IsEpsCommAssocAlgebra`, `PaperLib.LieColor.IsLieColorAlgebra`,
  `PaperLib.LieColor.IsPreLieColorAlgebra`, `PaperLib.LieColor.commBracket`.
- `PaperLib.LieColor.IsEpsCommAssocRepr`, `PaperLib.LieColor.IsLieColorRepr`,
  `PaperLib.LieColor.IsLieColorAlgebra.toLieSuperalgebra`.

## Main results

- `PaperLib.DirectSum.bilinearExtend_coe`, `PaperLib.DirectSum.bilinearExtend_of_mem`,
  `PaperLib.DirectSum.bilinearExtend_unique`.
- `PaperLib.LieColor.SkewBicharacter.val_self_eq_one_or_neg_one`.
- `PaperLib.LieColor.isLieColorAlgebra_iff_derivation`,
  `PaperLib.LieColor.IsPreLieColorAlgebra.isLieColorAlgebra_commBracket`,
  `PaperLib.LieColor.IsLieColorAlgebra.isLieColorRepr_ad`,
  `PaperLib.LieColor.IsEpsCommAssocAlgebra.isEpsCommAssocRepr_leftMul`,
  `PaperLib.LieColor.IsPreLieColorAlgebra.isLieColorRepr_leftMul`.
- `PaperLib.LieColor.isLieColorAlgebra_koszul_iff_lieSuperalgebra`,
  `PaperLib.LieColor.isPreLieColorAlgebra_subsingleton_iff`.

## References

- M. Scheunert, *Generalized Lie algebras*, J. Math. Phys. 20 (1979), no. 4, 712–720,
  DOI `10.1063/1.524113`.
- V. Rittenberg and D. Wyler, *Generalized superalgebras*, Nuclear Phys. B 139 (1978), no. 3,
  189–202, DOI `10.1016/0550-3213(78)90186-4`.
- Y. A. Bahturin, A. A. Mikhalev, V. M. Petrogradsky, and M. V. Zaicev,
  *Infinite Dimensional Lie Superalgebras*, De Gruyter Expositions in Mathematics 7,
  De Gruyter, 1992, DOI `10.1515/9783110851205`.
- I. M. Musson, *Lie Superalgebras and Enveloping Algebras*, Graduate Studies in Mathematics 131,
  American Mathematical Society, 2012, DOI `10.1090/gsm/131`.
-/

public section

open scoped DirectSum

/-! ### 1. Bilinear Homogeneous Extension on Internal Direct Sums -/

namespace PaperLib.DirectSum

section BilinearExtend

variable {K G A B M : Type*} [CommSemiring K] [DecidableEq G]
  [AddCommMonoid A] [Module K A] [AddCommMonoid B] [Module K B]
  [AddCommMonoid M] [Module K M]
  (𝒜 : G → Submodule K A) [_root_.DirectSum.Decomposition 𝒜]
  (ℬ : G → Submodule K B) [_root_.DirectSum.Decomposition ℬ]

/-- Extend a family of `K`-bilinear maps `f a b : 𝒜 a →ₗ[K] ℬ b →ₗ[K] M` prescribed on the
homogeneous pieces of internal direct-sum decompositions `𝒜` and `ℬ` to a single `K`-bilinear
map `A →ₗ[K] B →ₗ[K] M`. -/
noncomputable def bilinearExtend (f : ∀ a b : G, 𝒜 a →ₗ[K] ℬ b →ₗ[K] M) :
    A →ₗ[K] B →ₗ[K] M :=
  _root_.DirectSum.homogeneousExtend 𝒜 fun a ↦
    { toFun := fun x ↦ _root_.DirectSum.homogeneousExtend ℬ fun b ↦ f a b x
      map_add' := fun x₁ x₂ ↦ by
        refine _root_.DirectSum.decompose_lhom_ext ℬ fun b ↦ LinearMap.ext fun y ↦ ?_
        simp [_root_.DirectSum.homogeneousExtend_coe]
      map_smul' := fun r x ↦ by
        refine _root_.DirectSum.decompose_lhom_ext ℬ fun b ↦ LinearMap.ext fun y ↦ ?_
        simp [_root_.DirectSum.homogeneousExtend_coe] }

/-- Evaluating `PaperLib.DirectSum.bilinearExtend` on homogeneous subtypes `x : 𝒜 a` and `y : ℬ b`
recovers `f a b x y`. -/
@[simp, grind =]
theorem bilinearExtend_coe (f : ∀ a b : G, 𝒜 a →ₗ[K] ℬ b →ₗ[K] M) {a b : G}
    (x : 𝒜 a) (y : ℬ b) : bilinearExtend 𝒜 ℬ f (x : A) (y : B) = f a b x y := by
  unfold bilinearExtend
  rw [_root_.DirectSum.homogeneousExtend_coe]
  exact _root_.DirectSum.homogeneousExtend_coe ℬ (fun c ↦ f a c x) y

/-- Evaluating `PaperLib.DirectSum.bilinearExtend` on elements `x ∈ 𝒜 a` and `y ∈ ℬ b` recovers
`f a b ⟨x, hx⟩ ⟨y, hy⟩`. -/
theorem bilinearExtend_of_mem (f : ∀ a b : G, 𝒜 a →ₗ[K] ℬ b →ₗ[K] M) {a b : G}
    {x : A} {y : B} (hx : x ∈ 𝒜 a) (hy : y ∈ ℬ b) :
    bilinearExtend 𝒜 ℬ f x y = f a b ⟨x, hx⟩ ⟨y, hy⟩ :=
  bilinearExtend_coe 𝒜 ℬ f ⟨x, hx⟩ ⟨y, hy⟩

/-- A `K`-bilinear map out of `A × B` is uniquely determined by its values on homogeneous pairs
from `𝒜` and `ℬ`. -/
theorem bilinearExtend_unique (f : ∀ a b : G, 𝒜 a →ₗ[K] ℬ b →ₗ[K] M) (g : A →ₗ[K] B →ₗ[K] M)
    (hg : ∀ a b (x : 𝒜 a) (y : ℬ b), g (x : A) (y : B) = f a b x y) :
    g = bilinearExtend 𝒜 ℬ f := by
  refine _root_.DirectSum.decompose_lhom_ext 𝒜 fun a ↦ LinearMap.ext fun x ↦ ?_
  refine _root_.DirectSum.decompose_lhom_ext ℬ fun b ↦ LinearMap.ext fun y ↦ ?_
  simp only [LinearMap.comp_apply, Submodule.coe_subtype, bilinearExtend_coe]
  exact hg a b x y

/-- Two `K`-bilinear maps on internally decomposed modules coincide if they agree on all
homogeneous pairs. -/
theorem bilinearMap_ext_of_mem {g₁ g₂ : A →ₗ[K] B →ₗ[K] M}
    (h : ∀ (a b : G) {x : A} {y : B}, x ∈ 𝒜 a → y ∈ ℬ b → g₁ x y = g₂ x y) : g₁ = g₂ := by
  refine _root_.DirectSum.decompose_lhom_ext 𝒜 fun a ↦ LinearMap.ext fun x ↦ ?_
  refine _root_.DirectSum.decompose_lhom_ext ℬ fun b ↦ LinearMap.ext fun y ↦ ?_
  exact h a b x.2 y.2

end BilinearExtend

end PaperLib.DirectSum

namespace PaperLib.LieColor

/-! ### 2. Skew-Symmetric Bicharacters -/

/-- A skew-symmetric bicharacter `ε : G × G → Kˣ` on an additive abelian group `G` valued in the
units of a commutative monoid `K`, satisfying `ε(a, b) * ε(b, a) = 1` and multiplicativity in both
arguments. -/
@[ext]
structure SkewBicharacter (G K : Type*) [AddCommGroup G] [CommMonoid K] where
  /-- Underlying bicharacter function `G → G → Kˣ`. -/
  toFun : G → G → Kˣ
  /-- Skew-symmetry `ε(a, b) * ε(b, a) = 1`. -/
  skew : ∀ a b : G, toFun a b * toFun b a = 1
  /-- Multiplicativity in the second argument: `ε(a, b + c) = ε(a, b) * ε(a, c)`. -/
  map_add_right : ∀ a b c : G, toFun a (b + c) = toFun a b * toFun a c
  /-- Multiplicativity in the first argument: `ε(a + b, c) = ε(a, c) * ε(b, c)`. -/
  map_add_left : ∀ a b c : G, toFun (a + b) c = toFun a c * toFun b c

section BicharacterMonoid

variable {G K : Type*} [AddCommGroup G] [CommMonoid K]

/-- Coerce a skew-symmetric bicharacter `ε : SkewBicharacter G K` to its underlying function
`G → G → Kˣ`. -/
instance instCoeFun : CoeFun (SkewBicharacter G K) (fun _ ↦ G → G → Kˣ) :=
  ⟨SkewBicharacter.toFun⟩

namespace SkewBicharacter

variable (ε : SkewBicharacter G K)

@[simp] theorem coe_mk (f : G → G → Kˣ) (h₁ h₂ h₃) (a b : G) :
    (mk f h₁ h₂ h₃ : G → G → Kˣ) a b = f a b := rfl

/-- Skew-symmetry `ε a b * ε b a = 1`. -/
@[simp, grind =] theorem mul_swap (a b : G) : ε a b * ε b a = 1 := ε.skew a b

/-- Multiplicativity in the second argument. -/
@[simp, grind =] theorem map_add_right_apply (a b c : G) : ε a (b + c) = ε a b * ε a c :=
  ε.map_add_right a b c

/-- Multiplicativity in the first argument. -/
@[simp, grind =] theorem map_add_left_apply (a b c : G) : ε (a + b) c = ε a c * ε b c :=
  ε.map_add_left a b c

/-- Swapping arguments inverts the bicharacter: `ε b a = (ε a b)⁻¹`. -/
theorem swap_eq_inv (a b : G) : ε b a = (ε a b)⁻¹ := by
  apply mul_right_cancel (b := ε a b)
  rw [inv_mul_cancel, mul_comm, ε.mul_swap]

/-- Normalization `ε a 0 = 1`. -/
@[simp, grind =] theorem map_zero_right (a : G) : ε a 0 = 1 := by
  have h : ε a (0 + 0) = ε a 0 * ε a 0 := ε.map_add_right a 0 0
  rw [add_zero] at h
  simpa using mul_left_cancel (a := ε a 0) (by rw [mul_one, ← h])

/-- Normalization `ε 0 a = 1`. -/
@[simp, grind =] theorem map_zero_left (a : G) : ε 0 a = 1 := by
  have h : ε (0 + 0) a = ε 0 a * ε 0 a := ε.map_add_left 0 0 a
  rw [add_zero] at h
  simpa using mul_left_cancel (a := ε 0 a) (by rw [mul_one, ← h])

/-- Negation in the second argument inverts the bicharacter: `ε a (-b) = (ε a b)⁻¹`. -/
theorem map_neg_right (a b : G) : ε a (-b) = (ε a b)⁻¹ := by
  apply mul_right_cancel (b := ε a b)
  rw [← ε.map_add_right_apply, neg_add_cancel, ε.map_zero_right, inv_mul_cancel]

/-- Negation in the first argument inverts the bicharacter: `ε (-a) b = (ε a b)⁻¹`. -/
theorem map_neg_left (a b : G) : ε (-a) b = (ε a b)⁻¹ := by
  apply mul_right_cancel (b := ε a b)
  rw [← ε.map_add_left_apply, neg_add_cancel, ε.map_zero_left, inv_mul_cancel]

/-- Negation in the first argument swaps arguments: `ε (-a) b = ε b a`. -/
@[simp, grind =] theorem map_neg_left_eq_swap (a b : G) : ε (-a) b = ε b a := by
  rw [ε.map_neg_left, ε.swap_eq_inv a b]

/-- Negation in the second argument swaps arguments: `ε a (-b) = ε b a`. -/
@[simp, grind =] theorem map_neg_right_eq_swap (a b : G) : ε a (-b) = ε b a := by
  rw [ε.map_neg_right, ε.swap_eq_inv a b]

/-- Double negation invariance `ε (-a) (-b) = ε a b`. -/
@[grind =] theorem map_neg_neg (a b : G) : ε (-a) (-b) = ε a b := by
  rw [ε.map_neg_left_eq_swap, ε.map_neg_left_eq_swap]

/-- Every diagonal value squares to `1`: `ε a a * ε a a = 1`. -/
@[grind =] theorem self_mul_self (a : G) : ε a a * ε a a = 1 := ε.mul_swap a a

/-- Every diagonal value satisfies `(ε a a) ^ 2 = 1`. -/
@[simp, grind =] theorem self_sq (a : G) : (ε a a) ^ 2 = 1 := by
  rw [sq, ε.self_mul_self]

variable (G K) in
/-- The trivial bicharacter `ε(a, b) = 1` on any abelian group `G`. -/
def trivial : SkewBicharacter G K where
  toFun _ _ := 1
  skew _ _ := mul_one 1
  map_add_right _ _ _ := (mul_one 1).symm
  map_add_left _ _ _ := (mul_one 1).symm

@[simp, grind =] theorem trivial_apply (a b : G) : trivial G K a b = 1 := by
  unfold trivial; rfl

end SkewBicharacter

end BicharacterMonoid

section BicharacterRing

variable {G K : Type*} [AddCommGroup G] [CommRing K]

namespace SkewBicharacter

variable (ε : SkewBicharacter G K)

/-- Coerced skew-symmetry `(ε a b : K) * (ε b a : K) = 1`. -/
@[simp, grind =] theorem val_mul_swap (a b : G) : (ε a b : K) * (ε b a : K) = 1 := by
  rw [← Units.val_mul, ε.mul_swap, Units.val_one]

/-- Coerced multiplicativity in the second argument. -/
@[grind =] theorem val_map_add_right (a b c : G) :
    (ε a (b + c) : K) = (ε a b : K) * (ε a c : K) := by
  rw [ε.map_add_right_apply, Units.val_mul]

/-- Coerced multiplicativity in the first argument. -/
@[grind =] theorem val_map_add_left (a b c : G) :
    (ε (a + b) c : K) = (ε a c : K) * (ε b c : K) := by
  rw [ε.map_add_left_apply, Units.val_mul]

/-- Coerced normalization `(ε a 0 : K) = 1`. -/
@[grind =] theorem val_map_zero_right (a : G) : (ε a 0 : K) = 1 := by
  rw [ε.map_zero_right, Units.val_one]

/-- Coerced normalization `(ε 0 a : K) = 1`. -/
@[grind =] theorem val_map_zero_left (a : G) : (ε 0 a : K) = 1 := by
  rw [ε.map_zero_left, Units.val_one]

/-- Coerced negation identity `(ε (-a) b : K) = (ε b a : K)`. -/
@[grind =] theorem val_map_neg_left (a b : G) : (ε (-a) b : K) = (ε b a : K) := by
  rw [ε.map_neg_left_eq_swap]

/-- Coerced negation identity `(ε a (-b) : K) = (ε b a : K)`. -/
@[grind =] theorem val_map_neg_right (a b : G) : (ε a (-b) : K) = (ε b a : K) := by
  rw [ε.map_neg_right_eq_swap]

/-- Coerced diagonal involutivity `(ε a a : K) * (ε a a : K) = 1`. -/
@[grind =] theorem val_self_mul_self (a : G) : (ε a a : K) * (ε a a : K) = 1 :=
  ε.val_mul_swap a a

/-- Over an integral domain `K`, every diagonal bicharacter value satisfies `ε(a, a) = 1` or
`ε(a, a) = -1`. -/
theorem val_self_eq_one_or_neg_one [IsDomain K] (a : G) :
    (ε a a : K) = 1 ∨ (ε a a : K) = -1 := by
  have h : ((ε a a : K) - 1) * ((ε a a : K) + 1) = 0 := by
    calc ((ε a a : K) - 1) * ((ε a a : K) + 1)
        = (ε a a : K) * (ε a a : K) - 1 := by ring
      _ = 0 := sub_eq_zero.mpr (ε.val_self_mul_self a)
  rcases mul_eq_zero.mp h with h1 | h2
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h2)

/-- Over a trivial grading group `G`, any skew-symmetric bicharacter is identically `1`. -/
@[simp] theorem eq_one_of_subsingleton [Subsingleton G] (a b : G) : ε a b = 1 := by
  rw [Subsingleton.elim a 0, ε.map_zero_left]

variable (K) in
/-- The Koszul sign bicharacter `(-1) ^ (i * j)` on `ZMod 2` valued in `Kˣ`. -/
def koszul : SkewBicharacter (ZMod 2) K where
  toFun i j := Units.map (Int.castRingHom K).toMonoidHom (Superalgebra.koszulSign i j)
  skew i j := by
    rw [← map_mul, Superalgebra.koszulSign_comm j i, Superalgebra.koszulSign_mul_self, map_one]
  map_add_right i j k := by rw [← map_mul, Superalgebra.koszulSign_add_right]
  map_add_left i j k := by rw [← map_mul, Superalgebra.koszulSign_add_left]

@[simp, grind =] theorem val_koszul (i j : ZMod 2) :
    (koszul K i j : K) = ((Superalgebra.koszulSign i j : ℤ) : K) := by
  unfold koszul; rfl

/-- Scalar action of `(koszul K i j : K)` on any `K`-module coincides with the `ℤˣ`-action of
`Superalgebra.koszulSign i j`. -/
theorem val_koszul_smul {M : Type*} [AddCommGroup M] [Module K M] (i j : ZMod 2) (x : M) :
    (koszul K i j : K) • x = Superalgebra.koszulSign i j • x := by
  rw [val_koszul, Superalgebra.coe_koszulSign, Superalgebra.koszulSign_smul_eq_ite]
  split_ifs <;> simp

end SkewBicharacter

end BicharacterRing

section BicharacterField

variable {G K : Type*} [AddCommGroup G] [Field K]

namespace SkewBicharacter

/-- Construct a `SkewBicharacter G K` from a nonzero-valued skew-symmetric bicharacter map
`f : G → G → K` over a field `K`. -/
def ofFieldMap (f : G → G → K) (hne : ∀ a b : G, f a b ≠ 0)
    (hskew : ∀ a b : G, f a b * f b a = 1)
    (haddR : ∀ a b c : G, f a (b + c) = f a b * f a c)
    (haddL : ∀ a b c : G, f (a + b) c = f a c * f b c) : SkewBicharacter G K where
  toFun a b := Units.mk0 (f a b) (hne a b)
  skew a b := Units.ext (hskew a b)
  map_add_right a b c := Units.ext (haddR a b c)
  map_add_left a b c := Units.ext (haddL a b c)

@[simp, grind =] theorem val_ofFieldMap (f : G → G → K)
    (hne : ∀ a b : G, f a b ≠ 0) (hskew : ∀ a b : G, f a b * f b a = 1)
    (haddR : ∀ a b c : G, f a (b + c) = f a b * f a c)
    (haddL : ∀ a b c : G, f (a + b) c = f a c * f b c) (a b : G) :
    (ofFieldMap f hne hskew haddR haddL a b : K) = f a b := by
  unfold ofFieldMap; rfl

end SkewBicharacter

end BicharacterField

/-! ### 3. Graded Bilinear Maps and Graded Actions -/

section GradedMaps

variable {K G A V : Type*} [CommRing K] [AddCommGroup G]
  [AddCommGroup A] [Module K A] [AddCommGroup V] [Module K V]

/-- A `K`-bilinear map `φ : A →ₗ[K] A →ₗ[K] A` preserves the `G`-grading `𝒜` (of degree `0`) if
`φ x y ∈ 𝒜 (a + b)` for all `x ∈ 𝒜 a` and `y ∈ 𝒜 b`. -/
def IsGradedBilinearMap (𝒜 : G → Submodule K A) (φ : A →ₗ[K] A →ₗ[K] A) : Prop :=
  ∀ ⦃a b : G⦄ ⦃x y : A⦄, x ∈ 𝒜 a → y ∈ 𝒜 b → φ x y ∈ 𝒜 (a + b)

/-- Pointwise characterization of `PaperLib.LieColor.IsGradedBilinearMap`. -/
theorem isGradedBilinearMap_iff {𝒜 : G → Submodule K A} {φ : A →ₗ[K] A →ₗ[K] A} :
    IsGradedBilinearMap 𝒜 φ ↔
      ∀ (a b : G) (x y : A), x ∈ 𝒜 a → y ∈ 𝒜 b → φ x y ∈ 𝒜 (a + b) :=
  ⟨fun h _ _ _ _ hx hy ↦ h hx hy, fun h _ _ _ _ hx hy ↦ h _ _ _ _ hx hy⟩

/-- Applying a graded bilinear map to homogeneous elements lands in the sum degree. -/
theorem IsGradedBilinearMap.map_mem {𝒜 : G → Submodule K A} {φ : A →ₗ[K] A →ₗ[K] A}
    (hφ : IsGradedBilinearMap 𝒜 φ) {a b : G} {x y : A} (hx : x ∈ 𝒜 a) (hy : y ∈ 𝒜 b) :
    φ x y ∈ 𝒜 (a + b) := hφ hx hy

/-- The zero bilinear map is graded. -/
theorem isGradedBilinearMap_zero (𝒜 : G → Submodule K A) :
    IsGradedBilinearMap 𝒜 (0 : A →ₗ[K] A →ₗ[K] A) := fun _ _ _ _ _ _ ↦ by simp

/-- Sum of two graded bilinear maps is graded. -/
theorem IsGradedBilinearMap.add {𝒜 : G → Submodule K A} {φ ψ : A →ₗ[K] A →ₗ[K] A}
    (hφ : IsGradedBilinearMap 𝒜 φ) (hψ : IsGradedBilinearMap 𝒜 ψ) :
    IsGradedBilinearMap 𝒜 (φ + ψ) := fun _ _ _ _ hx hy ↦ by
  simpa only [LinearMap.add_apply] using add_mem (hφ hx hy) (hψ hx hy)

/-- Negation of a graded bilinear map is graded. -/
theorem IsGradedBilinearMap.neg {𝒜 : G → Submodule K A} {φ : A →ₗ[K] A →ₗ[K] A}
    (hφ : IsGradedBilinearMap 𝒜 φ) : IsGradedBilinearMap 𝒜 (-φ) := fun _ _ _ _ hx hy ↦ by
  simpa only [LinearMap.neg_apply] using neg_mem (hφ hx hy)

/-- Difference of two graded bilinear maps is graded. -/
theorem IsGradedBilinearMap.sub {𝒜 : G → Submodule K A} {φ ψ : A →ₗ[K] A →ₗ[K] A}
    (hφ : IsGradedBilinearMap 𝒜 φ) (hψ : IsGradedBilinearMap 𝒜 ψ) :
    IsGradedBilinearMap 𝒜 (φ - ψ) := by
  simpa only [sub_eq_add_neg] using hφ.add hψ.neg

/-- Scalar multiple of a graded bilinear map is graded. -/
theorem IsGradedBilinearMap.smul {𝒜 : G → Submodule K A} {φ : A →ₗ[K] A →ₗ[K] A}
    (hφ : IsGradedBilinearMap 𝒜 φ) (r : K) : IsGradedBilinearMap 𝒜 (r • φ) :=
  fun _ _ _ _ hx hy ↦ by
    simpa only [LinearMap.smul_apply] using Submodule.smul_mem _ r (hφ hx hy)

/-- A `K`-linear action `φ : A →ₗ[K] Module.End K V` is graded with respect to `𝒜` and `𝒱` if
`φ x v ∈ 𝒱 (a + b)` for all `x ∈ 𝒜 a` and `v ∈ 𝒱 b`. -/
def IsGradedAction (𝒜 : G → Submodule K A) (𝒱 : G → Submodule K V)
    (φ : A →ₗ[K] Module.End K V) : Prop :=
  ∀ ⦃a b : G⦄ ⦃x : A⦄ ⦃v : V⦄, x ∈ 𝒜 a → v ∈ 𝒱 b → φ x v ∈ 𝒱 (a + b)

/-- Pointwise characterization of `PaperLib.LieColor.IsGradedAction`. -/
theorem isGradedAction_iff {𝒜 : G → Submodule K A} {𝒱 : G → Submodule K V}
    {φ : A →ₗ[K] Module.End K V} :
    IsGradedAction 𝒜 𝒱 φ ↔
      ∀ (a b : G) (x : A) (v : V), x ∈ 𝒜 a → v ∈ 𝒱 b → φ x v ∈ 𝒱 (a + b) :=
  ⟨fun h _ _ _ _ hx hv ↦ h hx hv, fun h _ _ _ _ hx hv ↦ h _ _ _ _ hx hv⟩

/-- Applying a graded action to homogeneous elements lands in the sum degree. -/
theorem IsGradedAction.map_mem {𝒜 : G → Submodule K A} {𝒱 : G → Submodule K V}
    {φ : A →ₗ[K] Module.End K V} (hφ : IsGradedAction 𝒜 𝒱 φ) {a b : G} {x : A} {v : V}
    (hx : x ∈ 𝒜 a) (hv : v ∈ 𝒱 b) : φ x v ∈ 𝒱 (a + b) := hφ hx hv

/-- Left multiplication of a graded bilinear map `φ : A →ₗ[K] A →ₗ[K] A` (viewed as
`A →ₗ[K] Module.End K A`) is a graded action on `(A, 𝒜)`. -/
theorem IsGradedBilinearMap.isGradedAction {𝒜 : G → Submodule K A}
    {φ : A →ₗ[K] A →ₗ[K] A} (hφ : IsGradedBilinearMap 𝒜 φ) :
    IsGradedAction 𝒜 𝒜 φ := fun _ _ _ _ hx hy ↦ hφ hx hy

/-- Negation of a graded action is graded. -/
theorem IsGradedAction.neg {𝒜 : G → Submodule K A} {𝒱 : G → Submodule K V}
    {φ : A →ₗ[K] Module.End K V} (hφ : IsGradedAction 𝒜 𝒱 φ) : IsGradedAction 𝒜 𝒱 (-φ) :=
  fun _ _ _ _ hx hv ↦ by simpa only [LinearMap.neg_apply] using neg_mem (hφ hx hv)

end GradedMaps

/-! ### 4. Epsilon-Commutative Associative, Lie Color, and Pre-Lie Color Algebras -/

section Algebras

variable {K G A : Type*} [CommRing K] [AddCommGroup G] [AddCommGroup A] [Module K A]

/-- An `ε`-commutative associative algebra structure on an internally `G`-graded `K`-module
`(A, 𝒜)` for a `K`-bilinear multiplication `mul : A →ₗ[K] A →ₗ[K] A`. -/
class IsEpsCommAssocAlgebra (𝒜 : G → Submodule K A) (ε : SkewBicharacter G K)
    (mul : A →ₗ[K] A →ₗ[K] A) : Prop where
  /-- Multiplication preserves the `G`-grading. -/
  graded : IsGradedBilinearMap 𝒜 mul
  /-- Multiplication is associative. -/
  assoc : LinearMap.IsAssociative mul
  /-- Homogeneous `ε`-commutativity: `x · y = ε(a, b) (y · x)` for `x ∈ 𝒜 a`, `y ∈ 𝒜 b`. -/
  eps_comm : ∀ ⦃a b : G⦄ ⦃x y : A⦄, x ∈ 𝒜 a → y ∈ 𝒜 b → mul x y = (ε a b : K) • mul y x

/-- Characterization of `PaperLib.LieColor.IsEpsCommAssocAlgebra`. -/
theorem isEpsCommAssocAlgebra_iff {𝒜 : G → Submodule K A} {ε : SkewBicharacter G K}
    {mul : A →ₗ[K] A →ₗ[K] A} :
    IsEpsCommAssocAlgebra 𝒜 ε mul ↔
      IsGradedBilinearMap 𝒜 mul ∧ LinearMap.IsAssociative mul ∧
        ∀ (a b : G) (x y : A), x ∈ 𝒜 a → y ∈ 𝒜 b → mul x y = (ε a b : K) • mul y x :=
  ⟨fun h ↦ ⟨h.graded, h.assoc, fun _ _ _ _ hx hy ↦ h.eps_comm hx hy⟩,
   fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, fun {a b x y} hx hy ↦ h₃ a b x y hx hy⟩⟩

/-- Associativity in an `ε`-commutative associative algebra. -/
theorem IsEpsCommAssocAlgebra.mul_assoc {𝒜 : G → Submodule K A} {ε : SkewBicharacter G K}
    {mul : A →ₗ[K] A →ₗ[K] A} (h : IsEpsCommAssocAlgebra 𝒜 ε mul) (x y z : A) :
    mul (mul x y) z = mul x (mul y z) := h.assoc x y z

/-- A Lie color algebra structure on an internally `G`-graded `K`-module `(A, 𝒜)` for a
`K`-bilinear bracket `bracket : A →ₗ[K] A →ₗ[K] A`. -/
class IsLieColorAlgebra (𝒜 : G → Submodule K A) (ε : SkewBicharacter G K)
    (bracket : A →ₗ[K] A →ₗ[K] A) : Prop where
  /-- Bracket preserves the `G`-grading. -/
  graded : IsGradedBilinearMap 𝒜 bracket
  /-- Graded skew-symmetry: `[x, y] = -ε(a, b) [y, x]` for `x ∈ 𝒜 a`, `y ∈ 𝒜 b`. -/
  skew : ∀ ⦃a b : G⦄ ⦃x y : A⦄, x ∈ 𝒜 a → y ∈ 𝒜 b →
    bracket x y = -((ε a b : K) • bracket y x)
  /-- Cyclic color Jacobi identity on homogeneous triples. -/
  jacobi : ∀ ⦃a b c : G⦄ ⦃x y z : A⦄, x ∈ 𝒜 a → y ∈ 𝒜 b → z ∈ 𝒜 c →
    (ε c a : K) • bracket x (bracket y z) + (ε b c : K) • bracket z (bracket x y) +
      (ε a b : K) • bracket y (bracket z x) = 0

/-- Characterization of `PaperLib.LieColor.IsLieColorAlgebra`. -/
theorem isLieColorAlgebra_iff {𝒜 : G → Submodule K A} {ε : SkewBicharacter G K}
    {bracket : A →ₗ[K] A →ₗ[K] A} :
    IsLieColorAlgebra 𝒜 ε bracket ↔
      IsGradedBilinearMap 𝒜 bracket ∧
        (∀ (a b : G) (x y : A), x ∈ 𝒜 a → y ∈ 𝒜 b →
          bracket x y = -((ε a b : K) • bracket y x)) ∧
        (∀ (a b c : G) (x y z : A), x ∈ 𝒜 a → y ∈ 𝒜 b → z ∈ 𝒜 c →
          (ε c a : K) • bracket x (bracket y z) + (ε b c : K) • bracket z (bracket x y) +
            (ε a b : K) • bracket y (bracket z x) = 0) :=
  ⟨fun h ↦ ⟨h.graded, fun _ _ _ _ hx hy ↦ h.skew hx hy,
      fun _ _ _ _ _ _ hx hy hz ↦ h.jacobi hx hy hz⟩,
   fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, fun {a b x y} hx hy ↦ h₂ a b x y hx hy,
      fun {a b c x y z} hx hy hz ↦ h₃ a b c x y z hx hy hz⟩⟩

/-- Derivation form of the color Jacobi identity in any Lie color algebra:
`[x, [y, z]] = [[x, y], z] + ε(a, b) [y, [x, z]]` for `x ∈ 𝒜 a`, `y ∈ 𝒜 b`, and any `z : A`. -/
theorem IsLieColorAlgebra.jacobi_derivation [DecidableEq G] {𝒜 : G → Submodule K A}
    [_root_.DirectSum.Decomposition 𝒜] {ε : SkewBicharacter G K} {bracket : A →ₗ[K] A →ₗ[K] A}
    (h : IsLieColorAlgebra 𝒜 ε bracket) {a b : G} {x y : A} (z : A)
    (hx : x ∈ 𝒜 a) (hy : y ∈ 𝒜 b) :
    bracket x (bracket y z) =
      bracket (bracket x y) z + (ε a b : K) • bracket y (bracket x z) := by
  have hhom : ∀ {c : G} {w : A}, w ∈ 𝒜 c →
      bracket x (bracket y w) =
        bracket (bracket x y) w + (ε a b : K) • bracket y (bracket x w) :=
    fun {c w} hw ↦ by
      have hcyc := congrArg ((ε a c : K) • ·) (h.jacobi hx hy hw)
      simp only [smul_add, smul_zero, smul_smul, ε.val_mul_swap a c, one_smul] at hcyc
      have h2 : ((ε a c : K) * (ε b c : K)) • bracket w (bracket x y) =
          -bracket (bracket x y) w := by
        rw [h.skew hw (h.graded hx hy), smul_neg, smul_smul, ← ε.val_map_add_left,
          ε.val_mul_swap (a + b) c, one_smul]
      have h3 : ((ε a c : K) * (ε a b : K)) • bracket y (bracket w x) =
          -((ε a b : K) • bracket y (bracket x w)) := by
        rw [h.skew hw hx, map_neg, map_smul, smul_neg, smul_smul, mul_right_comm,
          ε.val_mul_swap a c, one_mul]
      rw [h2, h3] at hcyc
      exact eq_of_sub_eq_zero (by rw [← hcyc]; abel)
  induction z using _root_.DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous c w => exact hhom w.2
  | add z₁ z₂ hz₁ hz₂ =>
    simp only [map_add, hz₁, hz₂, smul_add]; abel

/-- Equivalence between `PaperLib.LieColor.IsLieColorAlgebra` and the derivation form of color
Jacobi. -/
theorem isLieColorAlgebra_iff_derivation [DecidableEq G] {𝒜 : G → Submodule K A}
    [_root_.DirectSum.Decomposition 𝒜] {ε : SkewBicharacter G K} {bracket : A →ₗ[K] A →ₗ[K] A} :
    IsLieColorAlgebra 𝒜 ε bracket ↔
      IsGradedBilinearMap 𝒜 bracket ∧
        (∀ (a b : G) (x y : A), x ∈ 𝒜 a → y ∈ 𝒜 b →
          bracket x y = -((ε a b : K) • bracket y x)) ∧
        (∀ (a b : G) (x y z : A), x ∈ 𝒜 a → y ∈ 𝒜 b →
          bracket x (bracket y z) =
            bracket (bracket x y) z + (ε a b : K) • bracket y (bracket x z)) := by
  refine ⟨fun h ↦ ⟨h.graded, fun _ _ _ _ hx hy ↦ h.skew hx hy,
      fun _ _ _ _ z hx hy ↦ h.jacobi_derivation z hx hy⟩,
    fun ⟨hgr, hsk, hjac⟩ ↦ ⟨hgr, fun {a b x y} hx hy ↦ hsk a b x y hx hy,
      fun {a b c x y z} hx hy hz ↦ ?_⟩⟩
  have hd := congrArg ((ε c a : K) • ·) (hjac a b x y z hx hy)
  have h1 : (ε c a : K) • bracket (bracket x y) z =
      -((ε b c : K) • bracket z (bracket x y)) := by
    rw [hsk (a + b) c (bracket x y) z (hgr hx hy) hz, smul_neg, smul_smul,
      ε.val_map_add_left, ← mul_assoc, ε.val_mul_swap c a, one_mul]
  have h2 : (ε c a : K) • ((ε a b : K) • bracket y (bracket x z)) =
      -((ε a b : K) • bracket y (bracket z x)) := by
    rw [hsk a c x z hx hz, map_neg, map_smul, smul_neg, smul_neg, smul_smul, smul_smul,
      mul_right_comm (ε c a : K) (ε a b : K) (ε a c : K), ε.val_mul_swap c a, one_mul]
  rw [smul_add, h1, h2] at hd
  calc (ε c a : K) • bracket x (bracket y z) + (ε b c : K) • bracket z (bracket x y) +
      (ε a b : K) • bracket y (bracket z x)
      = (-((ε b c : K) • bracket z (bracket x y)) +
          -((ε a b : K) • bracket y (bracket z x))) +
          (ε b c : K) • bracket z (bracket x y) +
          (ε a b : K) • bracket y (bracket z x) := by
        rw [hd]
    _ = 0 := by abel

/-- A pre-Lie color algebra structure on an internally `G`-graded `K`-module `(A, 𝒜)` for a
`K`-bilinear multiplication `mul : A →ₗ[K] A →ₗ[K] A`. -/
class IsPreLieColorAlgebra (𝒜 : G → Submodule K A) (ε : SkewBicharacter G K)
    (mul : A →ₗ[K] A →ₗ[K] A) : Prop where
  /-- Multiplication preserves the `G`-grading. -/
  graded : IsGradedBilinearMap 𝒜 mul
  /-- Pre-Lie color identity on homogeneous elements:
  `(x · y) · z - x · (y · z) = ε(a, b) ((y · x) · z - y · (x · z))`. -/
  pre_lie : ∀ ⦃a b c : G⦄ ⦃x y z : A⦄, x ∈ 𝒜 a → y ∈ 𝒜 b → z ∈ 𝒜 c →
    mul (mul x y) z - mul x (mul y z) =
      (ε a b : K) • (mul (mul y x) z - mul y (mul x z))

/-- Characterization of `PaperLib.LieColor.IsPreLieColorAlgebra`. -/
theorem isPreLieColorAlgebra_iff {𝒜 : G → Submodule K A} {ε : SkewBicharacter G K}
    {mul : A →ₗ[K] A →ₗ[K] A} :
    IsPreLieColorAlgebra 𝒜 ε mul ↔
      IsGradedBilinearMap 𝒜 mul ∧
        ∀ (a b c : G) (x y z : A), x ∈ 𝒜 a → y ∈ 𝒜 b → z ∈ 𝒜 c →
          mul (mul x y) z - mul x (mul y z) =
            (ε a b : K) • (mul (mul y x) z - mul y (mul x z)) :=
  ⟨fun h ↦ ⟨h.graded, fun _ _ _ _ _ _ hx hy hz ↦ h.pre_lie hx hy hz⟩,
   fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun {a b c x y z} hx hy hz ↦ h₂ a b c x y z hx hy hz⟩⟩

/-- In any pre-Lie color algebra, the pre-Lie color identity holds for arbitrary third argument
`z : A`. -/
theorem IsPreLieColorAlgebra.pre_lie_right [DecidableEq G] {𝒜 : G → Submodule K A}
    [_root_.DirectSum.Decomposition 𝒜] {ε : SkewBicharacter G K} {mul : A →ₗ[K] A →ₗ[K] A}
    (h : IsPreLieColorAlgebra 𝒜 ε mul) {a b : G} {x y : A} (z : A)
    (hx : x ∈ 𝒜 a) (hy : y ∈ 𝒜 b) :
    mul (mul x y) z - mul x (mul y z) =
      (ε a b : K) • (mul (mul y x) z - mul y (mul x z)) := by
  induction z using _root_.DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous c w => exact h.pre_lie hx hy w.2
  | add z₁ z₂ hz₁ hz₂ =>
    simp only [map_add]
    rw [show mul (mul x y) z₁ + mul (mul x y) z₂ - (mul x (mul y z₁) + mul x (mul y z₂)) =
        (mul (mul x y) z₁ - mul x (mul y z₁)) + (mul (mul x y) z₂ - mul x (mul y z₂)) by abel,
      hz₁, hz₂, ← smul_add]
    congr 1; abel

section Commutator

variable [DecidableEq G] (𝒜 : G → Submodule K A) [_root_.DirectSum.Decomposition 𝒜]
  (ε : SkewBicharacter G K) (mul : A →ₗ[K] A →ₗ[K] A)

/-- The color commutator `[x, y] = x · y - ε(a, b) (y · x)` extended bilinearly across the
internal direct-sum decomposition `𝒜`. -/
noncomputable def commBracket : A →ₗ[K] A →ₗ[K] A :=
  PaperLib.DirectSum.bilinearExtend 𝒜 𝒜 fun a b ↦
    LinearMap.mk₂ K (fun x y ↦ mul (x : A) (y : A) - (ε a b : K) • mul (y : A) (x : A))
      (fun x₁ x₂ y ↦ by
        simp only [Submodule.coe_add, map_add, LinearMap.add_apply, smul_add]; abel)
      (fun r x y ↦ by
        simp only [SetLike.val_smul, map_smul, LinearMap.smul_apply, smul_sub,
          smul_comm (ε a b : K)])
      (fun x y₁ y₂ ↦ by
        simp only [Submodule.coe_add, map_add, LinearMap.add_apply, smul_add]; abel)
      (fun r x y ↦ by
        simp only [SetLike.val_smul, map_smul, LinearMap.smul_apply, smul_sub,
          smul_comm (ε a b : K)])

/-- Evaluation of `PaperLib.LieColor.commBracket` on homogeneous elements `x ∈ 𝒜 a` and `y ∈ 𝒜 b`.
-/
theorem commBracket_of_mem {a b : G} {x y : A} (hx : x ∈ 𝒜 a) (hy : y ∈ 𝒜 b) :
    commBracket 𝒜 ε mul x y = mul x y - (ε a b : K) • mul y x :=
  PaperLib.DirectSum.bilinearExtend_of_mem 𝒜 𝒜 _ hx hy

/-- Evaluation of `PaperLib.LieColor.commBracket` on homogeneous subtype elements. -/
@[simp, grind =]
theorem commBracket_coe {a b : G} (x : 𝒜 a) (y : 𝒜 b) :
    commBracket 𝒜 ε mul (x : A) (y : A) = mul x y - (ε a b : K) • mul y x :=
  commBracket_of_mem 𝒜 ε mul x.2 y.2

private lemma graded_commBracket (hgr : IsGradedBilinearMap 𝒜 mul) :
    IsGradedBilinearMap 𝒜 (commBracket 𝒜 ε mul) := fun a b x y hx hy ↦ by
  rw [commBracket_of_mem 𝒜 ε mul hx hy]
  refine sub_mem (hgr hx hy) (Submodule.smul_mem _ _ ?_)
  simpa only [add_comm b a] using hgr hy hx

private lemma skew_commBracket {a b : G} {x y : A} (hx : x ∈ 𝒜 a) (hy : y ∈ 𝒜 b) :
    commBracket 𝒜 ε mul x y = -((ε a b : K) • commBracket 𝒜 ε mul y x) := by
  rw [commBracket_of_mem 𝒜 ε mul hx hy, commBracket_of_mem 𝒜 ε mul hy hx, smul_sub, smul_smul,
    ε.val_mul_swap, one_smul, neg_sub]

end Commutator

section CommutatorThm

variable [DecidableEq G]

/-- Scheunert color commutator: the color commutator bracket `[x, y] = x · y - ε(a, b) (y · x)`
of any pre-Lie color algebra `(A, ·, ε)` makes `A` a Lie color algebra. -/
theorem IsPreLieColorAlgebra.isLieColorAlgebra_commBracket {𝒜 : G → Submodule K A}
    [_root_.DirectSum.Decomposition 𝒜] {ε : SkewBicharacter G K} {mul : A →ₗ[K] A →ₗ[K] A}
    (h : IsPreLieColorAlgebra 𝒜 ε mul) :
    IsLieColorAlgebra 𝒜 ε (commBracket 𝒜 ε mul) := by
  rw [isLieColorAlgebra_iff_derivation]
  refine ⟨graded_commBracket 𝒜 ε mul h.graded,
    fun _ _ _ _ hx hy ↦ skew_commBracket 𝒜 ε mul hx hy, fun a b x y z hx hy ↦ ?_⟩
  induction z using _root_.DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add z₁ z₂ hz₁ hz₂ =>
    simp only [map_add, hz₁, hz₂, smul_add]; abel
  | @homogeneous c w =>
    have hw : (w : A) ∈ 𝒜 c := w.2
    have hxy := h.graded hx hy
    have hyw := h.graded hy hw
    have hxw := h.graded hx hw
    have hyx : mul y x ∈ 𝒜 (a + b) := add_comm b a ▸ h.graded hy hx
    have hwy : mul (w : A) y ∈ 𝒜 (b + c) := add_comm c b ▸ h.graded hw hy
    have hwx : mul (w : A) x ∈ 𝒜 (a + c) := add_comm c a ▸ h.graded hw hx
    have hlhs : commBracket 𝒜 ε mul x (commBracket 𝒜 ε mul y (w : A)) =
        mul x (mul y (w : A)) - (ε b c : K) • mul x (mul (w : A) y) -
          (ε a (b + c) : K) •
            (mul (mul y (w : A)) x - (ε b c : K) • mul (mul (w : A) y) x) := by
      rw [commBracket_of_mem 𝒜 ε mul hy hw, map_sub, map_smul,
        commBracket_of_mem 𝒜 ε mul hx hyw, commBracket_of_mem 𝒜 ε mul hx hwy]
      module
    have hrhs1 : commBracket 𝒜 ε mul (commBracket 𝒜 ε mul x y) (w : A) =
        mul (mul x y) (w : A) - (ε (a + b) c : K) • mul (w : A) (mul x y) -
          (ε a b : K) •
            (mul (mul y x) (w : A) - (ε (a + b) c : K) • mul (w : A) (mul y x)) := by
      rw [commBracket_of_mem 𝒜 ε mul hx hy, map_sub, LinearMap.sub_apply, map_smul,
        LinearMap.smul_apply, commBracket_of_mem 𝒜 ε mul hxy hw,
        commBracket_of_mem 𝒜 ε mul hyx hw]
    have hrhs2 : (ε a b : K) • commBracket 𝒜 ε mul y (commBracket 𝒜 ε mul x (w : A)) =
        (ε a b : K) • (mul y (mul x (w : A)) - (ε a c : K) • mul y (mul (w : A) x) -
          (ε b (a + c) : K) •
            (mul (mul x (w : A)) y - (ε a c : K) • mul (mul (w : A) x) y)) := by
      rw [commBracket_of_mem 𝒜 ε mul hx hw, map_sub, map_smul,
        commBracket_of_mem 𝒜 ε mul hy hxw, commBracket_of_mem 𝒜 ε mul hy hwx]
      module
    rw [hlhs, hrhs1, hrhs2]
    have hp1 : mul (mul x y) (w : A) - mul x (mul y (w : A)) -
        (ε a b : K) • (mul (mul y x) (w : A) - mul y (mul x (w : A))) = 0 :=
      sub_eq_zero.mpr (h.pre_lie hx hy hw)
    have hp2 : mul (mul x (w : A)) y - mul x (mul (w : A) y) -
        (ε a c : K) • (mul (mul (w : A) x) y - mul (w : A) (mul x y)) = 0 :=
      sub_eq_zero.mpr (h.pre_lie hx hw hy)
    have hp3 : mul (mul y (w : A)) x - mul y (mul (w : A) x) -
        (ε b c : K) • (mul (mul (w : A) y) x - mul (w : A) (mul y x)) = 0 :=
      sub_eq_zero.mpr (h.pre_lie hy hw hx)
    have hcomb :
        (mul x (mul y (w : A)) - (ε b c : K) • mul x (mul (w : A) y) -
          (ε a (b + c) : K) •
            (mul (mul y (w : A)) x - (ε b c : K) • mul (mul (w : A) y) x)) -
        ((mul (mul x y) (w : A) - (ε (a + b) c : K) • mul (w : A) (mul x y) -
          (ε a b : K) •
            (mul (mul y x) (w : A) - (ε (a + b) c : K) • mul (w : A) (mul y x))) +
         (ε a b : K) • (mul y (mul x (w : A)) - (ε a c : K) • mul y (mul (w : A) x) -
          (ε b (a + c) : K) •
            (mul (mul x (w : A)) y - (ε a c : K) • mul (mul (w : A) x) y))) =
        -(mul (mul x y) (w : A) - mul x (mul y (w : A)) -
            (ε a b : K) • (mul (mul y x) (w : A) - mul y (mul x (w : A)))) +
          (ε b c : K) • (mul (mul x (w : A)) y - mul x (mul (w : A) y) -
            (ε a c : K) • (mul (mul (w : A) x) y - mul (w : A) (mul x y))) -
          ((ε a b : K) * (ε a c : K)) • (mul (mul y (w : A)) x - mul y (mul (w : A) x) -
            (ε b c : K) • (mul (mul (w : A) y) x - mul (w : A) (mul y x))) := by
      simp only [smul_sub, smul_smul, ε.val_map_add_left, ε.val_map_add_right]
      have h1 : (ε a b : K) * (ε b a : K) = 1 := ε.val_mul_swap a b
      have h2 : (ε a b : K) * ((ε b a : K) * (ε b c : K)) = (ε b c : K) := by
        rw [← mul_assoc, h1, one_mul]
      have h3 : (ε a b : K) * (((ε b a : K) * (ε b c : K)) * (ε a c : K)) =
          (ε b c : K) * (ε a c : K) := by
        rw [← mul_assoc, h2]
      have h4 : (ε a b : K) * ((ε a c : K) * (ε b c : K)) =
          (ε a c : K) * (ε b c : K) * (ε a b : K) := by ring
      have h5 : (ε b c : K) * (ε a c : K) = (ε a c : K) * (ε b c : K) := mul_comm _ _
      simp only [h2, h3, h4, h5]
      module
    apply eq_of_sub_eq_zero
    rw [hcomb, hp1, hp2, hp3, smul_zero, smul_zero, neg_zero, add_zero, sub_zero]

end CommutatorThm

end Algebras

/-! ### 5. Representations of Color Algebras -/

section Representations

variable {K G A V : Type*} [CommRing K] [AddCommGroup G]
  [AddCommGroup A] [Module K A] [AddCommGroup V] [Module K V]

/-- A representation `(V, μ)` of an `ε`-commutative associative algebra `(A, mul, ε)` is a graded
`K`-linear map `μ : A →ₗ[K] Module.End K V` satisfying `μ(x · y) = μ(x) ∘ₗ μ(y)`. -/
class IsEpsCommAssocRepr (𝒜 : G → Submodule K A) (𝒱 : G → Submodule K V)
    (ε : SkewBicharacter G K) (mul : A →ₗ[K] A →ₗ[K] A)
    (μ : A →ₗ[K] Module.End K V) : Prop where
  /-- The action `μ` is graded (`μ(𝒜 a)(𝒱 b) ⊆ 𝒱 (a + b)`). -/
  graded : IsGradedAction 𝒜 𝒱 μ
  /-- Multiplicativity `μ(x · y) = μ(x) ∘ₗ μ(y)`. -/
  map_mul : ∀ x y : A, μ (mul x y) = μ x ∘ₗ μ y

/-- Characterization of `PaperLib.LieColor.IsEpsCommAssocRepr`. -/
theorem isEpsCommAssocRepr_iff {𝒜 : G → Submodule K A} {𝒱 : G → Submodule K V}
    {ε : SkewBicharacter G K} {mul : A →ₗ[K] A →ₗ[K] A} {μ : A →ₗ[K] Module.End K V} :
    IsEpsCommAssocRepr 𝒜 𝒱 ε mul μ ↔
      IsGradedAction 𝒜 𝒱 μ ∧ ∀ x y : A, μ (mul x y) = μ x ∘ₗ μ y :=
  ⟨fun h ↦ ⟨h.graded, h.map_mul⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- A representation `(V, ρ)` of a Lie color algebra `(A, bracket, ε)` is a graded `K`-linear map
`ρ : A →ₗ[K] Module.End K V` satisfying `ρ([x, y]) = ρ(x) ∘ₗ ρ(y) - ε(a, b) (ρ(y) ∘ₗ ρ(x))`
for all `x ∈ 𝒜 a`, `y ∈ 𝒜 b`. -/
class IsLieColorRepr (𝒜 : G → Submodule K A) (𝒱 : G → Submodule K V)
    (ε : SkewBicharacter G K) (bracket : A →ₗ[K] A →ₗ[K] A)
    (ρ : A →ₗ[K] Module.End K V) : Prop where
  /-- The action `ρ` is graded (`ρ(𝒜 a)(𝒱 b) ⊆ 𝒱 (a + b)`). -/
  graded : IsGradedAction 𝒜 𝒱 ρ
  /-- Homomorphism property on homogeneous elements:
  `ρ([x, y]) = ρ(x) ∘ₗ ρ(y) - ε(a, b) (ρ(y) ∘ₗ ρ(x))`. -/
  map_bracket : ∀ ⦃a b : G⦄ ⦃x y : A⦄, x ∈ 𝒜 a → y ∈ 𝒜 b →
    ρ (bracket x y) = ρ x ∘ₗ ρ y - (ε a b : K) • (ρ y ∘ₗ ρ x)

/-- Characterization of `PaperLib.LieColor.IsLieColorRepr`. -/
theorem isLieColorRepr_iff {𝒜 : G → Submodule K A} {𝒱 : G → Submodule K V}
    {ε : SkewBicharacter G K} {bracket : A →ₗ[K] A →ₗ[K] A} {ρ : A →ₗ[K] Module.End K V} :
    IsLieColorRepr 𝒜 𝒱 ε bracket ρ ↔
      IsGradedAction 𝒜 𝒱 ρ ∧
        ∀ (a b : G) (x y : A), x ∈ 𝒜 a → y ∈ 𝒜 b →
          ρ (bracket x y) = ρ x ∘ₗ ρ y - (ε a b : K) • (ρ y ∘ₗ ρ x) :=
  ⟨fun h ↦ ⟨h.graded, fun _ _ _ _ hx hy ↦ h.map_bracket hx hy⟩,
   fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun {a b x y} hx hy ↦ h₂ a b x y hx hy⟩⟩

/-- Adjoint representation `(A, ad)` of a Lie color algebra `(A, bracket, ε)`. -/
theorem IsLieColorAlgebra.isLieColorRepr_ad [DecidableEq G] {𝒜 : G → Submodule K A}
    [_root_.DirectSum.Decomposition 𝒜] {ε : SkewBicharacter G K} {bracket : A →ₗ[K] A →ₗ[K] A}
    (h : IsLieColorAlgebra 𝒜 ε bracket) :
    IsLieColorRepr 𝒜 𝒜 ε bracket bracket where
  graded := h.graded.isGradedAction
  map_bracket {_ _ _ _} hx hy := LinearMap.ext fun z ↦ by
    simpa only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply] using
      (eq_sub_of_add_eq (h.jacobi_derivation z hx hy).symm)

/-- Regular representation `(A, ℒ)` of an `ε`-commutative associative algebra `(A, mul, ε)`. -/
theorem IsEpsCommAssocAlgebra.isEpsCommAssocRepr_leftMul {𝒜 : G → Submodule K A}
    {ε : SkewBicharacter G K} {mul : A →ₗ[K] A →ₗ[K] A} (h : IsEpsCommAssocAlgebra 𝒜 ε mul) :
    IsEpsCommAssocRepr 𝒜 𝒜 ε mul mul where
  graded := h.graded.isGradedAction
  map_mul x y := LinearMap.ext fun z ↦ h.mul_assoc x y z

/-- For any pre-Lie color algebra `(A, mul, ε)`, left multiplication `L_x y = x · y` is a
representation of the induced Lie color algebra `(A, commBracket 𝒜 ε mul, ε)`. -/
theorem IsPreLieColorAlgebra.isLieColorRepr_leftMul [DecidableEq G] {𝒜 : G → Submodule K A}
    [_root_.DirectSum.Decomposition 𝒜] {ε : SkewBicharacter G K} {mul : A →ₗ[K] A →ₗ[K] A}
    (h : IsPreLieColorAlgebra 𝒜 ε mul) :
    IsLieColorRepr 𝒜 𝒜 ε (commBracket 𝒜 ε mul) mul where
  graded := h.graded.isGradedAction
  map_bracket {a b x y} hx hy := LinearMap.ext fun z ↦ by
    simp only [commBracket_of_mem 𝒜 ε mul hx hy, map_sub, LinearMap.sub_apply,
      map_smul, LinearMap.smul_apply, LinearMap.comp_apply]
    have hp := h.pre_lie_right z hx hy
    apply eq_of_sub_eq_zero
    have hp0 : (mul (mul x y) z - mul x (mul y z)) -
        (ε a b : K) • (mul (mul y x) z - mul y (mul x z)) = 0 := sub_eq_zero.mpr hp
    rw [← hp0]
    simp only [smul_sub]
    abel

end Representations

/-! ### 6. Bridges to Lie Superalgebras and Ungraded Left-Symmetric Algebras -/

section Bridges

variable {K A : Type*} [CommRing K] [AddCommGroup A] [Module K A]

/-- When `G = ZMod 2` and `ε = SkewBicharacter.koszul K`, a Lie color algebra structure on
`(A, 𝒜)` with bracket `br` induces a `LieSuperalgebra K 𝒜`. -/
@[instance_reducible]
def IsLieColorAlgebra.toLieSuperalgebra {𝒜 : ZMod 2 → Submodule K A}
    [_root_.DirectSum.Decomposition 𝒜] {br : A →ₗ[K] A →ₗ[K] A}
    (h : IsLieColorAlgebra 𝒜 (SkewBicharacter.koszul K) br) : LieSuperalgebra K 𝒜 where
  bracket := br
  bracket_mem_grading := h.graded
  bracket_skew {i j x y} hx hy := by
    rw [h.skew hx hy, SkewBicharacter.val_koszul_smul]
  bracket_jacobi {i j x y} z hx hy := by
    rw [h.jacobi_derivation z hx hy, SkewBicharacter.val_koszul_smul]

/-- The bracket of `IsLieColorAlgebra.toLieSuperalgebra` is the original bracket `br`. -/
@[simp]
theorem IsLieColorAlgebra.toLieSuperalgebra_bracket {𝒜 : ZMod 2 → Submodule K A}
    [_root_.DirectSum.Decomposition 𝒜] {br : A →ₗ[K] A →ₗ[K] A}
    (h : IsLieColorAlgebra 𝒜 (SkewBicharacter.koszul K) br) :
    h.toLieSuperalgebra.bracket = br := by
  unfold toLieSuperalgebra; rfl

/-- Conversely, every `LieSuperalgebra K 𝒜` is a Lie color algebra for `G = ZMod 2` and
`SkewBicharacter.koszul K`. -/
theorem LieSuperalgebra.isLieColorAlgebra (𝒜 : ZMod 2 → Submodule K A)
    [_root_.DirectSum.Decomposition 𝒜] [LieSuperalgebra K 𝒜] :
    IsLieColorAlgebra 𝒜 (SkewBicharacter.koszul K) (LieSuperalgebra.bracket 𝒜) := by
  rw [isLieColorAlgebra_iff_derivation]
  refine ⟨fun {_ _ _ _} hx hy ↦ LieSuperalgebra.bracket_mem_grading hx hy,
    fun i j x y hx hy ↦ ?_, fun i j x y z hx hy ↦ ?_⟩
  · rw [LieSuperalgebra.bracket_skew hx hy, SkewBicharacter.val_koszul_smul]
  · rw [LieSuperalgebra.bracket_jacobi z hx hy, SkewBicharacter.val_koszul_smul]

/-- Characterization of `IsLieColorAlgebra` over `ZMod 2` with the Koszul bicharacter. -/
theorem isLieColorAlgebra_koszul_iff_lieSuperalgebra (𝒜 : ZMod 2 → Submodule K A)
    [_root_.DirectSum.Decomposition 𝒜] (br : A →ₗ[K] A →ₗ[K] A) :
    IsLieColorAlgebra 𝒜 (SkewBicharacter.koszul K) br ↔
      ∃ inst : LieSuperalgebra K 𝒜, inst.bracket = br :=
  ⟨fun h ↦ ⟨h.toLieSuperalgebra, rfl⟩,
   fun ⟨_, hbr⟩ ↦ hbr ▸ LieSuperalgebra.isLieColorAlgebra 𝒜⟩

/-- Over a trivial grading group `[Subsingleton G]`, `IsPreLieColorAlgebra` on the full-space
grading `fun _ ↦ ⊤` is equivalent to `LinearMap.IsLeftSymmetric`. -/
theorem isPreLieColorAlgebra_subsingleton_iff {G : Type*} [AddCommGroup G] [Subsingleton G]
    (ε : SkewBicharacter G K) (mul : A →ₗ[K] A →ₗ[K] A) :
    IsPreLieColorAlgebra (fun _ : G ↦ (⊤ : Submodule K A)) ε mul ↔
      LinearMap.IsLeftSymmetric mul := by
  refine ⟨fun h x y z ↦ ?_, fun h ↦ ⟨fun _ _ _ _ _ _ ↦ trivial, fun {a b _ x y z} _ _ _ ↦ ?_⟩⟩
  · have hp := h.pre_lie (a := 0) (b := 0) (c := 0) (x := x) (y := y) (z := z)
      trivial trivial trivial
    simpa [LinearMap.mulAssociator_apply] using hp
  · rw [ε.eq_one_of_subsingleton a b, Units.val_one, one_smul]
    exact h x y z

end Bridges

end PaperLib.LieColor
