module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Map

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FinCases

/-!
# Higher Chow Groups, Higher Chow–Künneth Quotients, Affine Bundles, and Finite Quotients

Foundational $\mathbb{Q}$-linear algebra for degree-one higher Chow groups, higher Chow–Künneth
decompositions, projective and affine bundle excision, and finite-group invariant averaging over
fields of characteristic zero.

## Main definitions

- `PaperLib.Submodule.fixedPoints`: the $k$-submodule $M^G \subseteq M$ of $G$-invariant elements.
- `PaperLib.AlgebraicGeometry.HigherChow.higherKunnethRel` and
  `PaperLib.AlgebraicGeometry.HigherChow.higherKunnethLHS`: quotient of
  $(C_{X,1} \otimes_{\mathbb{Q}} C_{Y,0}) \oplus (C_{X,0} \otimes_{\mathbb{Q}} C_{Y,1})$ by
  base-action balancing relations
  $(\alpha \cdot \beta_X) \otimes \beta_Y - \beta_X \otimes (\alpha \cdot \beta_Y)$, with
  universal `lift` and functorial `map`.
- `PaperLib.AlgebraicGeometry.HigherChow.baseActionMap` and
  `PaperLib.AlgebraicGeometry.HigherChow.IndecomposableHigherChow`: cokernel
  $C_1 / (K_1 \cdot C_0)$.
- `PaperLib.AlgebraicGeometry.HigherChow.HasCKgP`,
  `PaperLib.AlgebraicGeometry.HigherChow.HasCKP`,
  `PaperLib.AlgebraicGeometry.HigherChow.HasCKgPUpTo`,
  `PaperLib.AlgebraicGeometry.HigherChow.HasHigherCKgP`, and
  `PaperLib.AlgebraicGeometry.HigherChow.HasHigherCKP`: pure-`Prop` Chow–Künneth properties.
- `PaperLib.AlgebraicGeometry.HigherChow.higherKunnethLHSEquivRight` and
  `PaperLib.AlgebraicGeometry.HigherChow.HasHigherCKP.equivRight`: specialization
  $C_{X,0} \otimes_{\mathbb{Q}} C_{Y,1} \simeq_{\mathbb{Q}} C_{XY,1}$.
- `PaperLib.AlgebraicGeometry.HigherChow.affineBundleHigherChowEquiv` and
  `PaperLib.AlgebraicGeometry.HigherChow.affineBundleHigherChowEquivOfBasis`: affine bundle
  invariance from localization exactness and projective-bundle basis splitting.
- `PaperLib.AlgebraicGeometry.HigherChow.finiteQuotientAvgMap`,
  `PaperLib.AlgebraicGeometry.HigherChow.finiteQuotientPullbackEquiv`,
  `PaperLib.AlgebraicGeometry.HigherChow.tensorProductFixedPointsEquiv`, and
  `PaperLib.AlgebraicGeometry.HigherChow.tensorProductFixedPointsEquivLeft`: $G$-invariants over
  $\mathrm{char}(k)=0$ and tensor commutation.

## Main results

- `PaperLib.Submodule.mem_fixedPoints`, `PaperLib.Submodule.fixedPoints_eq_top_of_trivial`.
- `PaperLib.AlgebraicGeometry.HigherChow.subsingleton_indecomposableHigherChow_iff`.
- `PaperLib.AlgebraicGeometry.HigherChow.injective_of_projectiveBundle_pushforward`,
  `PaperLib.AlgebraicGeometry.HigherChow.injective_of_projectiveBundle_pushforward_single`.
- `PaperLib.AlgebraicGeometry.HigherChow.finiteQuotientAvgMap_subtype`,
  `PaperLib.AlgebraicGeometry.HigherChow.finiteQuotient_pushforward_surjective`.

## References

- S. Bloch, *Algebraic cycles and higher K-theory*, Advances in Mathematics 61 (1986), 267–304.
  DOI: 10.1016/0001-8708(86)90081-2.
- J. P. Murre, *On a conjectural filtration on the Chow groups of an algebraic variety*,
  Indagationes Mathematicae 4 (1993), 177–188. DOI: 10.1016/0019-3577(93)90038-z.
- W. Fulton, *Intersection Theory*, 2nd ed., Springer, New York, 1998.
  DOI: 10.1007/978-1-4612-1700-8.
- C. Voisin, *Hodge Theory and Complex Algebraic Geometry I*, Cambridge University Press, 2002.
  DOI: 10.1017/cbo9780511615344.
- C. Voisin, *Hodge Theory and Complex Algebraic Geometry II*, Cambridge University Press, 2003.
  DOI: 10.1017/cbo9780511615177.
- C. Vial, *Chow–Künneth decomposition for 3- and 4-folds fibred by varieties with trivial Chow
  group of zero-cycles*, Journal of Algebraic Geometry 24 (2015), 51–80.
  DOI: 10.1090/s1056-3911-2014-00616-0.
- L. Fu, R. Laterveer, C. Vial, *Multiplicative Chow–Künneth decompositions and varieties of
  cohomological K3 type*, Annali di Matematica Pura ed Applicata 200 (2021), 2085–2126.
  DOI: 10.1007/s10231-021-01070-0.
-/

public section

namespace PaperLib.Submodule
section FixedPoints
variable {k : Type*} (G M : Type*) [Monoid G] [Semiring k] [AddCommMonoid M]
  [Module k M] [DistribMulAction G M] [SMulCommClass G k M]

/-- The $k$-submodule $M^G \subseteq M$ of elements fixed by every element of $G$. -/
@[expose] def fixedPoints : Submodule k M where
  carrier := MulAction.fixedPoints G M
  zero_mem' := smul_zero
  add_mem' ha hb g := by rw [smul_add, ha g, hb g]
  smul_mem' c x hx g := by rw [smul_comm, hx g]

/-- Unfolding lemma for `PaperLib.Submodule.fixedPoints G M`. -/
lemma fixedPoints_def : (fixedPoints (k := k) G M : Set M) = MulAction.fixedPoints G M := by rfl

variable {G M}

/-- Membership in `PaperLib.Submodule.fixedPoints G M` means invariance under every $g \in G$. -/
@[simp, grind =]
theorem mem_fixedPoints {x : M} :
    x ∈ fixedPoints (k := k) G M ↔ ∀ g : G, g • x = x := Iff.rfl

/-- The underlying set of `PaperLib.Submodule.fixedPoints G M` is `MulAction.fixedPoints G M`. -/
@[simp, grind =]
theorem coe_fixedPoints : (fixedPoints (k := k) G M : Set M) = MulAction.fixedPoints G M := rfl

/-- If $G$ acts trivially on $M$, then `PaperLib.Submodule.fixedPoints G M = ⊤`. -/
theorem fixedPoints_eq_top_of_trivial (htriv : ∀ (g : G) (x : M), g • x = x) :
    fixedPoints (k := k) G M = ⊤ := eq_top_iff.mpr fun x _ g ↦ htriv g x

end FixedPoints
end PaperLib.Submodule

namespace PaperLib.AlgebraicGeometry.HigherChow
open scoped TensorProduct

/-! ### 1. Higher Chow–Künneth left-hand side -/

section HigherKunnethLHS
variable {K1 CX0 CX1 CY0 CY1 : Type*} [AddCommGroup K1] [Module ℚ K1]
  [AddCommGroup CX0] [Module ℚ CX0] [AddCommGroup CX1] [Module ℚ CX1]
  [AddCommGroup CY0] [Module ℚ CY0] [AddCommGroup CY1] [Module ℚ CY1]

/-- The $\mathbb{Q}$-submodule of $(C_{X,1} \otimes_{\mathbb{Q}} C_{Y,0}) \times
(C_{X,0} \otimes_{\mathbb{Q}} C_{Y,1})$ generated by
$((\alpha \cdot \beta_X) \otimes \beta_Y, -(\beta_X \otimes (\alpha \cdot \beta_Y)))$. -/
@[expose] def higherKunnethRel (actX : K1 →ₗ[ℚ] CX0 →ₗ[ℚ] CX1)
    (actY : K1 →ₗ[ℚ] CY0 →ₗ[ℚ] CY1) :
    Submodule ℚ ((CX1 ⊗[ℚ] CY0) × (CX0 ⊗[ℚ] CY1)) :=
  Submodule.span ℚ
    {p | ∃ (α : K1) (βX : CX0) (βY : CY0),
      p = ((actX α βX) ⊗ₜ[ℚ] βY, -(βX ⊗ₜ[ℚ] (actY α βY)))}

/-- Unfolding lemma for `higherKunnethRel`. -/
lemma higherKunnethRel_def (actX : K1 →ₗ[ℚ] CX0 →ₗ[ℚ] CX1)
    (actY : K1 →ₗ[ℚ] CY0 →ₗ[ℚ] CY1) :
    higherKunnethRel actX actY = Submodule.span ℚ {p | ∃ (α : K1) (βX : CX0) (βY : CY0),
      p = ((actX α βX) ⊗ₜ[ℚ] βY, -(βX ⊗ₜ[ℚ] (actY α βY)))} := by rfl

/-- The degree-$1$ higher Chow–Künneth domain
$((C_{X,1} \otimes_{\mathbb{Q}} C_{Y,0}) \oplus (C_{X,0} \otimes_{\mathbb{Q}} C_{Y,1})) /
(K_1 \otimes_{\mathbb{Q}} C_{X,0} \otimes_{\mathbb{Q}} C_{Y,0})$. -/
@[expose] def higherKunnethLHS (actX : K1 →ₗ[ℚ] CX0 →ₗ[ℚ] CX1)
    (actY : K1 →ₗ[ℚ] CY0 →ₗ[ℚ] CY1) : Type _ :=
  ((CX1 ⊗[ℚ] CY0) × (CX0 ⊗[ℚ] CY1)) ⧸ higherKunnethRel actX actY

/-- Unfolding lemma for `higherKunnethLHS actX actY`. -/
lemma higherKunnethLHS_def (actX : K1 →ₗ[ℚ] CX0 →ₗ[ℚ] CX1)
    (actY : K1 →ₗ[ℚ] CY0 →ₗ[ℚ] CY1) :
    higherKunnethLHS actX actY =
      (((CX1 ⊗[ℚ] CY0) × (CX0 ⊗[ℚ] CY1)) ⧸ higherKunnethRel actX actY) := by rfl

/-- Additive commutative group structure on `higherKunnethLHS actX actY`. -/
instance instAddCommGroupHigherKunnethLHS (actX : K1 →ₗ[ℚ] CX0 →ₗ[ℚ] CX1)
    (actY : K1 →ₗ[ℚ] CY0 →ₗ[ℚ] CY1) : AddCommGroup (higherKunnethLHS actX actY) :=
  inferInstanceAs
    (AddCommGroup (((CX1 ⊗[ℚ] CY0) × (CX0 ⊗[ℚ] CY1)) ⧸ higherKunnethRel actX actY))

/-- Rational vector space structure on `higherKunnethLHS actX actY`. -/
instance instModuleHigherKunnethLHS (actX : K1 →ₗ[ℚ] CX0 →ₗ[ℚ] CX1)
    (actY : K1 →ₗ[ℚ] CY0 →ₗ[ℚ] CY1) : Module ℚ (higherKunnethLHS actX actY) :=
  inferInstanceAs
    (Module ℚ (((CX1 ⊗[ℚ] CY0) × (CX0 ⊗[ℚ] CY1)) ⧸ higherKunnethRel actX actY))
namespace higherKunnethLHS
variable {actX : K1 →ₗ[ℚ] CX0 →ₗ[ℚ] CX1} {actY : K1 →ₗ[ℚ] CY0 →ₗ[ℚ] CY1}
/-- Canonical quotient linear map onto `higherKunnethLHS actX actY`. -/
@[expose] def mk (actX : K1 →ₗ[ℚ] CX0 →ₗ[ℚ] CX1) (actY : K1 →ₗ[ℚ] CY0 →ₗ[ℚ] CY1) :
    ((CX1 ⊗[ℚ] CY0) × (CX0 ⊗[ℚ] CY1)) →ₗ[ℚ] higherKunnethLHS actX actY :=
  (higherKunnethRel actX actY).mkQ

/-- Unfolding lemma for `higherKunnethLHS.mk`. -/
lemma mk_def (actX : K1 →ₗ[ℚ] CX0 →ₗ[ℚ] CX1)
    (actY : K1 →ₗ[ℚ] CY0 →ₗ[ℚ] CY1) :
    mk actX actY = (higherKunnethRel actX actY).mkQ := by rfl

/-- The canonical quotient map `higherKunnethLHS.mk` is surjective. -/
theorem mk_surjective : Function.Surjective (mk actX actY) := Submodule.mkQ_surjective _

/-- Left inclusion $C_{X,1} \otimes_{\mathbb{Q}} C_{Y,0} \to \mathrm{higherKunnethLHS}$. -/
@[expose] def inl (actX : K1 →ₗ[ℚ] CX0 →ₗ[ℚ] CX1) (actY : K1 →ₗ[ℚ] CY0 →ₗ[ℚ] CY1) :
    (CX1 ⊗[ℚ] CY0) →ₗ[ℚ] higherKunnethLHS actX actY :=
  (mk actX actY).comp (LinearMap.inl ℚ (CX1 ⊗[ℚ] CY0) (CX0 ⊗[ℚ] CY1))

/-- Unfolding lemma for `higherKunnethLHS.inl`. -/
lemma inl_def (actX : K1 →ₗ[ℚ] CX0 →ₗ[ℚ] CX1)
    (actY : K1 →ₗ[ℚ] CY0 →ₗ[ℚ] CY1) :
    inl actX actY =
      (mk actX actY).comp (LinearMap.inl ℚ (CX1 ⊗[ℚ] CY0) (CX0 ⊗[ℚ] CY1)) := by rfl

/-- Right inclusion $C_{X,0} \otimes_{\mathbb{Q}} C_{Y,1} \to \mathrm{higherKunnethLHS}$. -/
@[expose] def inr (actX : K1 →ₗ[ℚ] CX0 →ₗ[ℚ] CX1) (actY : K1 →ₗ[ℚ] CY0 →ₗ[ℚ] CY1) :
    (CX0 ⊗[ℚ] CY1) →ₗ[ℚ] higherKunnethLHS actX actY :=
  (mk actX actY).comp (LinearMap.inr ℚ (CX1 ⊗[ℚ] CY0) (CX0 ⊗[ℚ] CY1))

/-- Unfolding lemma for `higherKunnethLHS.inr`. -/
lemma inr_def (actX : K1 →ₗ[ℚ] CX0 →ₗ[ℚ] CX1)
    (actY : K1 →ₗ[ℚ] CY0 →ₗ[ℚ] CY1) :
    inr actX actY =
      (mk actX actY).comp (LinearMap.inr ℚ (CX1 ⊗[ℚ] CY0) (CX0 ⊗[ℚ] CY1)) := by rfl

/-- Decomposition of `mk (x, y)` into `inl x + inr y`. -/
@[simp, grind =]
theorem mk_eq_inl_add_inr (x : CX1 ⊗[ℚ] CY0) (y : CX0 ⊗[ℚ] CY1) :
    mk actX actY (x, y) = inl actX actY x + inr actX actY y := by
  have hxy : (x, y) = (x, (0 : CX0 ⊗[ℚ] CY1)) + ((0 : CX1 ⊗[ℚ] CY0), y) :=
    Prod.ext (add_zero x).symm (zero_add y).symm
  rw [hxy, map_add]; rfl

/-- Balancing identity in `higherKunnethLHS`:
$\mathrm{inl}((\alpha \cdot \beta_X) \otimes \beta_Y) =
\mathrm{inr}(\beta_X \otimes (\alpha \cdot \beta_Y))$. -/
@[simp, grind =]
theorem inl_actX_eq_inr_actY (α : K1) (βX : CX0) (βY : CY0) :
    inl actX actY ((actX α βX) ⊗ₜ[ℚ] βY) =
      inr actX actY (βX ⊗ₜ[ℚ] (actY α βY)) := by
  have hmem : ((actX α βX) ⊗ₜ[ℚ] βY, -(βX ⊗ₜ[ℚ] (actY α βY))) ∈
      higherKunnethRel actX actY := Submodule.subset_span ⟨α, βX, βY, rfl⟩
  have hzero : mk actX actY ((actX α βX) ⊗ₜ[ℚ] βY, -(βX ⊗ₜ[ℚ] (actY α βY))) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hmem
  rw [mk_eq_inl_add_inr, map_neg, add_eq_zero_iff_eq_neg, neg_neg] at hzero
  exact hzero

/-- Base-action compatibility ensures `higherKunnethRel` lies in `ker (f1.coprod f2)`. -/
lemma lift_ker {Z : Type*} [AddCommGroup Z] [Module ℚ Z]
    (f1 : (CX1 ⊗[ℚ] CY0) →ₗ[ℚ] Z) (f2 : (CX0 ⊗[ℚ] CY1) →ₗ[ℚ] Z)
    (hcompat : ∀ (α : K1) (βX : CX0) (βY : CY0),
      f1 ((actX α βX) ⊗ₜ[ℚ] βY) = f2 (βX ⊗ₜ[ℚ] (actY α βY))) :
    higherKunnethRel actX actY ≤ LinearMap.ker (f1.coprod f2) := by
  rw [higherKunnethRel_def, Submodule.span_le]
  rintro _ ⟨α, βX, βY, rfl⟩
  simp [LinearMap.mem_ker, hcompat α βX βY]

/-- Universal property of `higherKunnethLHS`: any pair of $\mathbb{Q}$-linear maps
$f_1 : C_{X,1} \otimes C_{Y,0} \to Z$ and $f_2 : C_{X,0} \otimes C_{Y,1} \to Z$ compatible with
the base action factors uniquely through `higherKunnethLHS actX actY`. -/
@[expose] def lift {Z : Type*} [AddCommGroup Z] [Module ℚ Z]
    (f1 : (CX1 ⊗[ℚ] CY0) →ₗ[ℚ] Z) (f2 : (CX0 ⊗[ℚ] CY1) →ₗ[ℚ] Z)
    (hcompat : ∀ (α : K1) (βX : CX0) (βY : CY0),
      f1 ((actX α βX) ⊗ₜ[ℚ] βY) = f2 (βX ⊗ₜ[ℚ] (actY α βY))) :
    higherKunnethLHS actX actY →ₗ[ℚ] Z :=
  (higherKunnethRel actX actY).liftQ (f1.coprod f2) (lift_ker f1 f2 hcompat)

/-- Unfolding lemma for `higherKunnethLHS.lift`. -/
lemma lift_def {Z : Type*} [AddCommGroup Z] [Module ℚ Z]
    (f1 : (CX1 ⊗[ℚ] CY0) →ₗ[ℚ] Z) (f2 : (CX0 ⊗[ℚ] CY1) →ₗ[ℚ] Z)
    (hcompat : ∀ (α : K1) (βX : CX0) (βY : CY0),
      f1 ((actX α βX) ⊗ₜ[ℚ] βY) = f2 (βX ⊗ₜ[ℚ] (actY α βY))) :
    lift f1 f2 hcompat =
      (higherKunnethRel actX actY).liftQ (f1.coprod f2) (lift_ker f1 f2 hcompat) := by rfl

/-- Evaluation of `higherKunnethLHS.lift` on a quotient class `mk (x, y)`. -/
@[simp, grind =]
theorem lift_mk {Z : Type*} [AddCommGroup Z] [Module ℚ Z]
    (f1 : (CX1 ⊗[ℚ] CY0) →ₗ[ℚ] Z) (f2 : (CX0 ⊗[ℚ] CY1) →ₗ[ℚ] Z)
    (hcompat : ∀ (α : K1) (βX : CX0) (βY : CY0),
      f1 ((actX α βX) ⊗ₜ[ℚ] βY) = f2 (βX ⊗ₜ[ℚ] (actY α βY)))
    (x : CX1 ⊗[ℚ] CY0) (y : CX0 ⊗[ℚ] CY1) :
    lift f1 f2 hcompat (mk actX actY (x, y)) = f1 x + f2 y := rfl

/-- Evaluation of `higherKunnethLHS.lift` on `inl x`. -/
@[simp, grind =]
theorem lift_inl {Z : Type*} [AddCommGroup Z] [Module ℚ Z]
    (f1 : (CX1 ⊗[ℚ] CY0) →ₗ[ℚ] Z) (f2 : (CX0 ⊗[ℚ] CY1) →ₗ[ℚ] Z)
    (hcompat : ∀ (α : K1) (βX : CX0) (βY : CY0),
      f1 ((actX α βX) ⊗ₜ[ℚ] βY) = f2 (βX ⊗ₜ[ℚ] (actY α βY)))
    (x : CX1 ⊗[ℚ] CY0) :
    lift f1 f2 hcompat (inl actX actY x) = f1 x := by
  rw [inl_def, LinearMap.comp_apply, LinearMap.inl_apply]
  exact (lift_mk f1 f2 hcompat x 0).trans (by simp)

/-- Evaluation of `higherKunnethLHS.lift` on `inr y`. -/
@[simp, grind =]
theorem lift_inr {Z : Type*} [AddCommGroup Z] [Module ℚ Z]
    (f1 : (CX1 ⊗[ℚ] CY0) →ₗ[ℚ] Z) (f2 : (CX0 ⊗[ℚ] CY1) →ₗ[ℚ] Z)
    (hcompat : ∀ (α : K1) (βX : CX0) (βY : CY0),
      f1 ((actX α βX) ⊗ₜ[ℚ] βY) = f2 (βX ⊗ₜ[ℚ] (actY α βY)))
    (y : CX0 ⊗[ℚ] CY1) :
    lift f1 f2 hcompat (inr actX actY y) = f2 y := by
  rw [inr_def, LinearMap.comp_apply, LinearMap.inr_apply]
  exact (lift_mk f1 f2 hcompat 0 y).trans (by simp)

/-- Induction principle on `higherKunnethLHS actX actY`. -/
@[elab_as_elim]
theorem induction_on {motive : higherKunnethLHS actX actY → Prop}
    (z : higherKunnethLHS actX actY)
    (hmk : ∀ (x : CX1 ⊗[ℚ] CY0) (y : CX0 ⊗[ℚ] CY1), motive (mk actX actY (x, y))) :
    motive z := by obtain ⟨⟨x, y⟩, rfl⟩ := mk_surjective z; exact hmk x y

/-- Extensionality for $\mathbb{Q}$-linear maps out of `higherKunnethLHS actX actY`. -/
@[ext]
theorem hom_ext {Z : Type*} [AddCommGroup Z] [Module ℚ Z]
    {f g : higherKunnethLHS actX actY →ₗ[ℚ] Z}
    (hl : f.comp (inl actX actY) = g.comp (inl actX actY))
    (hr : f.comp (inr actX actY) = g.comp (inr actX actY)) : f = g := by
  ext z; induction z using induction_on with
  | hmk x y =>
    simp only [mk_eq_inl_add_inr, map_add]
    exact congrArg₂ (· + ·) (LinearMap.congr_fun hl x) (LinearMap.congr_fun hr y)

section Map
variable {CX0' CX1' CY0' CY1' : Type*}
  [AddCommGroup CX0'] [Module ℚ CX0'] [AddCommGroup CX1'] [Module ℚ CX1']
  [AddCommGroup CY0'] [Module ℚ CY0'] [AddCommGroup CY1'] [Module ℚ CY1']
  {actX' : K1 →ₗ[ℚ] CX0' →ₗ[ℚ] CX1'} {actY' : K1 →ₗ[ℚ] CY0' →ₗ[ℚ] CY1'}

/-- Functoriality of `higherKunnethLHS` along $\mathbb{Q}$-linear maps intertwining the base
actions on $X$ and $Y$. -/
@[expose] def map (fX0 : CX0 →ₗ[ℚ] CX0') (fX1 : CX1 →ₗ[ℚ] CX1')
    (fY0 : CY0 →ₗ[ℚ] CY0') (fY1 : CY1 →ₗ[ℚ] CY1')
    (hX : ∀ (α : K1) (βX : CX0), fX1 (actX α βX) = actX' α (fX0 βX))
    (hY : ∀ (α : K1) (βY : CY0), fY1 (actY α βY) = actY' α (fY0 βY)) :
    higherKunnethLHS actX actY →ₗ[ℚ] higherKunnethLHS actX' actY' :=
  lift ((inl actX' actY').comp (TensorProduct.map fX1 fY0))
    ((inr actX' actY').comp (TensorProduct.map fX0 fY1)) fun α βX βY ↦ by
      simp [hX α βX, hY α βY, inl_actX_eq_inr_actY]

/-- Action of `higherKunnethLHS.map` on `inl x`. -/
@[simp, grind =]
theorem map_inl (fX0 : CX0 →ₗ[ℚ] CX0') (fX1 : CX1 →ₗ[ℚ] CX1')
    (fY0 : CY0 →ₗ[ℚ] CY0') (fY1 : CY1 →ₗ[ℚ] CY1')
    (hX : ∀ (α : K1) (βX : CX0), fX1 (actX α βX) = actX' α (fX0 βX))
    (hY : ∀ (α : K1) (βY : CY0), fY1 (actY α βY) = actY' α (fY0 βY))
    (x : CX1 ⊗[ℚ] CY0) :
    map fX0 fX1 fY0 fY1 hX hY (inl actX actY x) =
      inl actX' actY' (TensorProduct.map fX1 fY0 x) := by simp [map]

/-- Action of `higherKunnethLHS.map` on `inr y`. -/
@[simp, grind =]
theorem map_inr (fX0 : CX0 →ₗ[ℚ] CX0') (fX1 : CX1 →ₗ[ℚ] CX1')
    (fY0 : CY0 →ₗ[ℚ] CY0') (fY1 : CY1 →ₗ[ℚ] CY1')
    (hX : ∀ (α : K1) (βX : CX0), fX1 (actX α βX) = actX' α (fX0 βX))
    (hY : ∀ (α : K1) (βY : CY0), fY1 (actY α βY) = actY' α (fY0 βY))
    (y : CX0 ⊗[ℚ] CY1) :
    map fX0 fX1 fY0 fY1 hX hY (inr actX actY y) =
      inr actX' actY' (TensorProduct.map fX0 fY1 y) := by simp [map]
end Map
end higherKunnethLHS
end HigherKunnethLHS

/-! ### 2. Indecomposable higher Chow groups -/
section IndecomposableHigherChow
variable {K1 C0 C1 : Type*} [AddCommGroup K1] [Module ℚ K1]
  [AddCommGroup C0] [Module ℚ C0] [AddCommGroup C1] [Module ℚ C1]

/-- The $\mathbb{Q}$-linear base action map $K_1 \otimes_{\mathbb{Q}} C_0 \to_{\mathbb{Q}} C_1$
induced by a $\mathbb{Q}$-bilinear pairing $K_1 \to_{\mathbb{Q}} C_0 \to_{\mathbb{Q}} C_1$. -/
@[expose] def baseActionMap (act : K1 →ₗ[ℚ] C0 →ₗ[ℚ] C1) : (K1 ⊗[ℚ] C0) →ₗ[ℚ] C1 :=
  TensorProduct.lift act

/-- Unfolding lemma for `baseActionMap`. -/
lemma baseActionMap_def (act : K1 →ₗ[ℚ] C0 →ₗ[ℚ] C1) :
    baseActionMap act = TensorProduct.lift act := by rfl

/-- Evaluation of `baseActionMap act` on a pure tensor $\alpha \otimes \beta$. -/
@[simp, grind =]
theorem baseActionMap_tmul (act : K1 →ₗ[ℚ] C0 →ₗ[ℚ] C1) (α : K1) (β : C0) :
    baseActionMap act (α ⊗ₜ[ℚ] β) = act α β := rfl

/-- The indecomposable higher Chow quotient $C_1 / \mathrm{im}(K_1 \otimes_{\mathbb{Q}} C_0)$. -/
@[expose] def IndecomposableHigherChow (act : K1 →ₗ[ℚ] C0 →ₗ[ℚ] C1) : Type _ :=
  C1 ⧸ LinearMap.range (baseActionMap act)

/-- Unfolding lemma for `IndecomposableHigherChow act`. -/
lemma indecomposableHigherChow_def (act : K1 →ₗ[ℚ] C0 →ₗ[ℚ] C1) :
    IndecomposableHigherChow act = (C1 ⧸ LinearMap.range (baseActionMap act)) := by rfl

/-- Additive commutative group structure on `IndecomposableHigherChow act`. -/
instance instAddCommGroupIndecomposableHigherChow (act : K1 →ₗ[ℚ] C0 →ₗ[ℚ] C1) :
    AddCommGroup (IndecomposableHigherChow act) :=
  inferInstanceAs (AddCommGroup (C1 ⧸ LinearMap.range (baseActionMap act)))

/-- Rational vector space structure on `IndecomposableHigherChow act`. -/
instance instModuleIndecomposableHigherChow (act : K1 →ₗ[ℚ] C0 →ₗ[ℚ] C1) :
    Module ℚ (IndecomposableHigherChow act) :=
  inferInstanceAs (Module ℚ (C1 ⧸ LinearMap.range (baseActionMap act)))

namespace IndecomposableHigherChow
variable {act : K1 →ₗ[ℚ] C0 →ₗ[ℚ] C1}
/-- Canonical quotient map $C_1 \to_{\mathbb{Q}} \overline{\mathrm{CH}}^*(X, 1)$. -/
@[expose] def mk (act : K1 →ₗ[ℚ] C0 →ₗ[ℚ] C1) : C1 →ₗ[ℚ] IndecomposableHigherChow act :=
  (LinearMap.range (baseActionMap act)).mkQ

/-- Unfolding lemma for `IndecomposableHigherChow.mk`. -/
lemma mk_def (act : K1 →ₗ[ℚ] C0 →ₗ[ℚ] C1) :
    mk act = (LinearMap.range (baseActionMap act)).mkQ := by rfl

/-- The quotient map `IndecomposableHigherChow.mk` is surjective. -/
theorem mk_surjective : Function.Surjective (mk act) := Submodule.mkQ_surjective _

/-- Base scalar products vanish in `IndecomposableHigherChow`. -/
@[simp, grind =]
theorem mk_act_eq_zero (α : K1) (β : C0) : mk act (act α β) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr ⟨α ⊗ₜ[ℚ] β, rfl⟩

/-- Universal property of `IndecomposableHigherChow`: any $\mathbb{Q}$-linear map vanishing on
all base scalar products $\alpha \cdot \beta$ factors uniquely through
`IndecomposableHigherChow act`. -/
@[expose] def lift {Z : Type*} [AddCommGroup Z] [Module ℚ Z]
    (f : C1 →ₗ[ℚ] Z) (hf : ∀ (α : K1) (β : C0), f (act α β) = 0) :
    IndecomposableHigherChow act →ₗ[ℚ] Z :=
  (LinearMap.range (baseActionMap act)).liftQ f <| by
    rintro _ ⟨x, rfl⟩; rw [LinearMap.mem_ker]
    induction x using TensorProduct.inductionOn with
    | tmul α β => exact hf α β
    | add x y hx hy => simp [map_add, hx, hy]

/-- Evaluation of `IndecomposableHigherChow.lift` on a quotient class `mk x`. -/
@[simp, grind =]
theorem lift_mk {Z : Type*} [AddCommGroup Z] [Module ℚ Z]
    (f : C1 →ₗ[ℚ] Z) (hf : ∀ (α : K1) (β : C0), f (act α β) = 0) (x : C1) :
    lift f hf (mk act x) = f x := rfl
end IndecomposableHigherChow

/-- If the base action map $K_1 \otimes_{\mathbb{Q}} C_0 \to C_1$ is surjective, then the
indecomposable quotient vanishes (`Subsingleton`). -/
theorem subsingleton_indecomposableHigherChow_of_surjective {act : K1 →ₗ[ℚ] C0 →ₗ[ℚ] C1}
    (hsurj : Function.Surjective (baseActionMap act)) :
    Subsingleton (IndecomposableHigherChow act) := by
  rw [indecomposableHigherChow_def, LinearMap.range_eq_top.mpr hsurj]; infer_instance

/-- The indecomposable quotient `IndecomposableHigherChow act` is trivial (`Subsingleton`) if and
only if the base action map `baseActionMap act` is surjective. -/
theorem subsingleton_indecomposableHigherChow_iff {act : K1 →ₗ[ℚ] C0 →ₗ[ℚ] C1} :
    Subsingleton (IndecomposableHigherChow act) ↔ Function.Surjective (baseActionMap act) := by
  refine ⟨fun _ y ↦ ?_, subsingleton_indecomposableHigherChow_of_surjective⟩
  exact (Submodule.Quotient.mk_eq_zero _).mp
    (Subsingleton.elim (IndecomposableHigherChow.mk act y) 0)
end IndecomposableHigherChow

/-! ### 3. Pure-Prop Chow–Künneth properties and specialization -/

section ChowKunnethProps

/-- Chow–Künneth generating property (`CKgP`): surjectivity of $\kappa$. -/
@[expose] def HasCKgP {A B : Type*} (κ : A → B) : Prop := Function.Surjective κ

/-- Unfolding lemma for `HasCKgP`. -/
lemma hasCKgP_def {A B : Type*} (κ : A → B) : HasCKgP κ = Function.Surjective κ := by rfl

/-- Characterization of `HasCKgP κ` as surjectivity. -/
@[simp, grind =]
theorem hasCKgP_iff {A B : Type*} {κ : A → B} : HasCKgP κ ↔ Function.Surjective κ := Iff.rfl

/-- Chow–Künneth property (`CKP`): bijectivity of the exterior product map $\kappa$. -/
@[expose] def HasCKP {A B : Type*} (κ : A → B) : Prop := Function.Bijective κ

/-- Unfolding lemma for `HasCKP`. -/
lemma hasCKP_def {A B : Type*} (κ : A → B) : HasCKP κ = Function.Bijective κ := by rfl

/-- Characterization of `HasCKP κ` as bijectivity. -/
@[simp, grind =]
theorem hasCKP_iff {A B : Type*} {κ : A → B} : HasCKP κ ↔ Function.Bijective κ := Iff.rfl

/-- `HasCKP` implies `HasCKgP`. -/
theorem HasCKP.hasCKgP {A B : Type*} {κ : A → B} (h : HasCKP κ) : HasCKgP κ := h.surjective

/-- `HasCKP` implies injectivity. -/
theorem HasCKP.injective {A B : Type*} {κ : A → B} (h : HasCKP κ) : Function.Injective κ := h.1

/-- Linear equivalence extracted from `HasCKP` for a $\mathbb{Q}$-linear map. -/
@[expose] noncomputable def HasCKP.toLinearEquiv {A B : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] {κ : A →ₗ[ℚ] B} (h : HasCKP κ) : A ≃ₗ[ℚ] B :=
  LinearEquiv.ofBijective κ h

/-- Codimension-bounded Chow–Künneth generating property (`CKgP` up to codimension $d$):
surjectivity of $\kappa_k$ for all $k \le d$. -/
@[expose] def HasCKgPUpTo {A B : ℕ → Type*} (κ : ∀ k, A k → B k) (d : ℕ) : Prop :=
  ∀ k ≤ d, Function.Surjective (κ k)

/-- Unfolding lemma for `HasCKgPUpTo`. -/
lemma hasCKgPUpTo_def {A B : ℕ → Type*} (κ : ∀ k, A k → B k) (d : ℕ) :
    HasCKgPUpTo κ d = (∀ k ≤ d, Function.Surjective (κ k)) := by rfl

/-- Characterization of `HasCKgPUpTo κ d`. -/
@[grind =]
theorem hasCKgPUpTo_iff {A B : ℕ → Type*} {κ : ∀ k, A k → B k} {d : ℕ} :
    HasCKgPUpTo κ d ↔ ∀ k ≤ d, Function.Surjective (κ k) := Iff.rfl

/-- `HasCKgPUpTo` is antitone in the codimension bound $d$. -/
theorem HasCKgPUpTo.mono {A B : ℕ → Type*} {κ : ∀ k, A k → B k} {d₁ d₂ : ℕ}
    (h : HasCKgPUpTo κ d₂) (hle : d₁ ≤ d₂) : HasCKgPUpTo κ d₁ :=
  fun k hk ↦ h k (hk.trans hle)

/-- `HasCKgPUpTo κ d` implies `HasCKgP (κ k)` for every $k \le d$. -/
theorem HasCKgPUpTo.hasCKgP {A B : ℕ → Type*} {κ : ∀ k, A k → B k} {d : ℕ}
    (h : HasCKgPUpTo κ d) {k : ℕ} (hk : k ≤ d) : HasCKgP (κ k) := h k hk

section HigherCK
variable {K1 CX0 CX1 CY0 CY1 CXY1 : Type*} [AddCommGroup K1] [Module ℚ K1]
  [AddCommGroup CX0] [Module ℚ CX0] [AddCommGroup CX1] [Module ℚ CX1]
  [AddCommGroup CY0] [Module ℚ CY0] [AddCommGroup CY1] [Module ℚ CY1]
  [AddCommGroup CXY1] [Module ℚ CXY1]

/-- Higher Chow–Künneth generating property (`HCKgP`): surjectivity of a $\mathbb{Q}$-linear
map out of `higherKunnethLHS actX actY`. -/
@[expose] def HasHigherCKgP {actX : K1 →ₗ[ℚ] CX0 →ₗ[ℚ] CX1}
    {actY : K1 →ₗ[ℚ] CY0 →ₗ[ℚ] CY1}
    (κ₁ : higherKunnethLHS actX actY →ₗ[ℚ] CXY1) : Prop := Function.Surjective κ₁

/-- Unfolding lemma for `HasHigherCKgP`. -/
lemma hasHigherCKgP_def {actX : K1 →ₗ[ℚ] CX0 →ₗ[ℚ] CX1}
    {actY : K1 →ₗ[ℚ] CY0 →ₗ[ℚ] CY1}
    (κ₁ : higherKunnethLHS actX actY →ₗ[ℚ] CXY1) :
    HasHigherCKgP κ₁ = Function.Surjective κ₁ := by rfl

/-- Characterization of `HasHigherCKgP`. -/
@[simp, grind =]
theorem hasHigherCKgP_iff {actX : K1 →ₗ[ℚ] CX0 →ₗ[ℚ] CX1}
    {actY : K1 →ₗ[ℚ] CY0 →ₗ[ℚ] CY1}
    {κ₁ : higherKunnethLHS actX actY →ₗ[ℚ] CXY1} :
    HasHigherCKgP κ₁ ↔ Function.Surjective κ₁ := Iff.rfl

/-- Higher Chow–Künneth property (`HCKP`): bijectivity of a $\mathbb{Q}$-linear map out of
`higherKunnethLHS actX actY`. -/
@[expose] def HasHigherCKP {actX : K1 →ₗ[ℚ] CX0 →ₗ[ℚ] CX1}
    {actY : K1 →ₗ[ℚ] CY0 →ₗ[ℚ] CY1}
    (κ₁ : higherKunnethLHS actX actY →ₗ[ℚ] CXY1) : Prop := Function.Bijective κ₁

/-- Unfolding lemma for `HasHigherCKP`. -/
lemma hasHigherCKP_def {actX : K1 →ₗ[ℚ] CX0 →ₗ[ℚ] CX1}
    {actY : K1 →ₗ[ℚ] CY0 →ₗ[ℚ] CY1}
    (κ₁ : higherKunnethLHS actX actY →ₗ[ℚ] CXY1) :
    HasHigherCKP κ₁ = Function.Bijective κ₁ := by rfl

/-- Characterization of `HasHigherCKP`. -/
@[simp, grind =]
theorem hasHigherCKP_iff {actX : K1 →ₗ[ℚ] CX0 →ₗ[ℚ] CX1}
    {actY : K1 →ₗ[ℚ] CY0 →ₗ[ℚ] CY1}
    {κ₁ : higherKunnethLHS actX actY →ₗ[ℚ] CXY1} :
    HasHigherCKP κ₁ ↔ Function.Bijective κ₁ := Iff.rfl

/-- `HasHigherCKP` implies `HasHigherCKgP`. -/
theorem HasHigherCKP.hasHigherCKgP {actX : K1 →ₗ[ℚ] CX0 →ₗ[ℚ] CX1}
    {actY : K1 →ₗ[ℚ] CY0 →ₗ[ℚ] CY1}
    {κ₁ : higherKunnethLHS actX actY →ₗ[ℚ] CXY1} (h : HasHigherCKP κ₁) :
    HasHigherCKgP κ₁ := h.surjective

/-- When the indecomposable quotient on $X$ vanishes and $K_1 \otimes_{\mathbb{Q}} C_{X,0} \to
C_{X,1}$ is injective (hence an isomorphism), `higherKunnethLHS actX actY` is canonically
isomorphic to $C_{X,0} \otimes_{\mathbb{Q}} C_{Y,1}$. -/
@[expose] noncomputable def higherKunnethLHSEquivRight
    (actX : K1 →ₗ[ℚ] CX0 →ₗ[ℚ] CX1) (actY : K1 →ₗ[ℚ] CY0 →ₗ[ℚ] CY1)
    (hsub : Subsingleton (IndecomposableHigherChow actX))
    (hinj : Function.Injective (baseActionMap actX)) :
    higherKunnethLHS actX actY ≃ₗ[ℚ] (CX0 ⊗[ℚ] CY1) :=
  let eX : (K1 ⊗[ℚ] CX0) ≃ₗ[ℚ] CX1 :=
    LinearEquiv.ofBijective (baseActionMap actX)
      ⟨hinj, subsingleton_indecomposableHigherChow_iff.mp hsub⟩
  let f1 : (CX1 ⊗[ℚ] CY0) →ₗ[ℚ] (CX0 ⊗[ℚ] CY1) :=
    ((TensorProduct.lift actY).lTensor CX0).comp
      (((TensorProduct.assoc ℚ CX0 K1 CY0).toLinearMap).comp
        (((TensorProduct.comm ℚ K1 CX0).toLinearMap.rTensor CY0).comp
          (eX.symm.toLinearMap.rTensor CY0)))
  have hf1 : ∀ (α : K1) (βX : CX0) (βY : CY0),
      f1 ((actX α βX) ⊗ₜ[ℚ] βY) = βX ⊗ₜ[ℚ] (actY α βY) := by
    intro α βX βY
    have heX : eX.symm (actX α βX) = α ⊗ₜ[ℚ] βX :=
      eX.injective ((eX.apply_symm_apply _).trans rfl)
    simp only [f1, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe, heX,
      TensorProduct.comm_tmul, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
      TensorProduct.lift.tmul]
  let fwd : higherKunnethLHS actX actY →ₗ[ℚ] (CX0 ⊗[ℚ] CY1) :=
    higherKunnethLHS.lift f1 LinearMap.id fun α βX βY ↦ by
      simpa only [LinearMap.id_apply] using hf1 α βX βY
  LinearEquiv.ofLinearMap fwd (higherKunnethLHS.inr actX actY)
    (by ext x; simp [fwd])
    (by
      apply higherKunnethLHS.hom_ext
      · apply TensorProduct.ext'
        intro x y
        simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, higherKunnethLHS.lift_inl]
        obtain ⟨t, ht⟩ := eX.surjective x
        have hact : ∀ s : K1 ⊗[ℚ] CX0,
            higherKunnethLHS.inr actX actY (f1 (baseActionMap actX s ⊗ₜ[ℚ] y)) =
              higherKunnethLHS.inl actX actY (baseActionMap actX s ⊗ₜ[ℚ] y) := by
          intro s
          induction s using TensorProduct.inductionOn with
          | tmul α βX =>
            rw [baseActionMap_tmul, hf1 α βX y, higherKunnethLHS.inl_actX_eq_inr_actY]
          | add t₁ t₂ ht₁ ht₂ => simp only [map_add, TensorProduct.add_tmul, ht₁, ht₂]
        exact ht ▸ hact t
      · ext x; simp [fwd])

/-- Evaluation of `higherKunnethLHSEquivRight` on `inr y`. -/
@[simp, grind =]
theorem higherKunnethLHSEquivRight_inr
    (actX : K1 →ₗ[ℚ] CX0 →ₗ[ℚ] CX1) (actY : K1 →ₗ[ℚ] CY0 →ₗ[ℚ] CY1)
    (hsub : Subsingleton (IndecomposableHigherChow actX))
    (hinj : Function.Injective (baseActionMap actX)) (y : CX0 ⊗[ℚ] CY1) :
    higherKunnethLHSEquivRight actX actY hsub hinj
      (higherKunnethLHS.inr actX actY y) = y := by simp [higherKunnethLHSEquivRight]

/-- Specialization of `HasHigherCKP`: when $\overline{\mathrm{CH}}^*(X, 1) = 0$ and
$K_1 \otimes_{\mathbb{Q}} C_{X,0} \xrightarrow{\sim} C_{X,1}$, `HasHigherCKP κ₁` yields a
$\mathbb{Q}$-linear equivalence $C_{X,0} \otimes_{\mathbb{Q}} C_{Y,1} \simeq_{\mathbb{Q}}
C_{XY,1}$. -/
@[expose] noncomputable def HasHigherCKP.equivRight
    {actX : K1 →ₗ[ℚ] CX0 →ₗ[ℚ] CX1} {actY : K1 →ₗ[ℚ] CY0 →ₗ[ℚ] CY1}
    {κ₁ : higherKunnethLHS actX actY →ₗ[ℚ] CXY1} (hκ : HasHigherCKP κ₁)
    (hsub : Subsingleton (IndecomposableHigherChow actX))
    (hinj : Function.Injective (baseActionMap actX)) :
    (CX0 ⊗[ℚ] CY1) ≃ₗ[ℚ] CXY1 :=
  (higherKunnethLHSEquivRight actX actY hsub hinj).symm.trans (LinearEquiv.ofBijective κ₁ hκ)

end HigherCK
end ChowKunnethProps

/-! ### 4. Projective and affine bundle higher Chow excision -/

section AffineBundleHigherChow
variable {C1_X C1_PF C1_PE C1_B C0_PF C0_PE : Type*}
  [AddCommGroup C1_X] [Module ℚ C1_X] [AddCommGroup C1_PF] [Module ℚ C1_PF]
  [AddCommGroup C1_PE] [Module ℚ C1_PE] [AddCommGroup C1_B] [Module ℚ C1_B]
  [AddCommGroup C0_PF] [Module ℚ C0_PF] [AddCommGroup C0_PE] [Module ℚ C0_PE]

/-- From a projective-bundle basis splitting where $i_1$ maps the $r$ basis summands of
$\mathbb{P}(F)$ onto the shifted summands $1, \dots, r$ of $\mathbb{P}(E)$, deduce both
injectivity of $i_1$ and bijectivity of the degree-$0$ pullback $p^* : C_{X,1} \to C_{P_E,1} /
\mathrm{im}(i_1)$. -/
theorem injective_of_projectiveBundle_pushforward {r : ℕ}
    (basisPF : (Fin r → C1_X) ≃ₗ[ℚ] C1_PF)
    (basisPE : (Fin (r + 1) → C1_X) ≃ₗ[ℚ] C1_PE) (i1 : C1_PF →ₗ[ℚ] C1_PE)
    (hi1 : ∀ f : Fin r → C1_X, i1 (basisPF f) = basisPE (Fin.cons 0 f)) :
    Function.Injective i1 ∧
      Function.Bijective ((LinearMap.range i1).mkQ.comp
        (basisPE.toLinearMap.comp
          (LinearMap.single ℚ (fun _ : Fin (r + 1) ↦ C1_X) 0))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    obtain ⟨fa, rfl⟩ := basisPF.surjective a; obtain ⟨fb, rfl⟩ := basisPF.surjective b
    rw [hi1 fa, hi1 fb] at hab
    have hcons : Fin.cons (0 : C1_X) fa = Fin.cons (0 : C1_X) fb := basisPE.injective hab
    congr 1; ext ℓ; exact congr_fun hcons ℓ.succ
  · intro a b hab
    change (LinearMap.range i1).mkQ (basisPE (Pi.single 0 a)) =
      (LinearMap.range i1).mkQ (basisPE (Pi.single 0 b)) at hab
    rw [← sub_eq_zero, ← map_sub, ← map_sub, ← Pi.single_sub,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hab
    obtain ⟨c, hc⟩ := hab; obtain ⟨fc, rfl⟩ := basisPF.surjective c; rw [hi1 fc] at hc
    have h0 := congr_fun (basisPE.injective hc) 0
    simp only [Fin.cons_zero, Pi.single_eq_same] at h0; exact sub_eq_zero.mp h0.symm
  · intro q; obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
    let v : Fin (r + 1) → C1_X := basisPE.symm y
    let tail : Fin r → C1_X := fun ℓ ↦ v ℓ.succ
    have hv : v = Pi.single 0 (v 0) + Fin.cons 0 tail := by
      ext j; refine Fin.cases (by simp) (fun ℓ ↦ by simp [tail, Fin.succ_ne_zero]) j
    refine ⟨v 0, ?_⟩
    change (LinearMap.range i1).mkQ (basisPE (Pi.single 0 (v 0))) = (LinearMap.range i1).mkQ y
    have hdiff : basisPE (Pi.single 0 (v 0)) - y = -i1 (basisPF tail) := by
      rw [hi1 tail, ← basisPE.apply_symm_apply y]
      change basisPE (Pi.single 0 (v 0)) - basisPE v = -basisPE (Fin.cons 0 tail)
      nth_rw 2 [hv]; rw [map_add, sub_add_cancel_left]
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, hdiff, neg_mem_iff]
    exact LinearMap.mem_range_self i1 (basisPF tail)

/-- Basis-element formulation of `injective_of_projectiveBundle_pushforward` via singletons
$c_1^\ell \cap q^* \alpha \mapsto c_1^{\ell+1} \cap p^* \alpha$. -/
theorem injective_of_projectiveBundle_pushforward_single {r : ℕ}
    (basisPF : (Fin r → C1_X) ≃ₗ[ℚ] C1_PF)
    (basisPE : (Fin (r + 1) → C1_X) ≃ₗ[ℚ] C1_PE) (i1 : C1_PF →ₗ[ℚ] C1_PE)
    (hi1 : ∀ (ℓ : Fin r) (α : C1_X),
      i1 (basisPF (Pi.single ℓ α)) = basisPE (Pi.single ℓ.succ α)) :
    Function.Injective i1 ∧
      Function.Bijective ((LinearMap.range i1).mkQ.comp
        (basisPE.toLinearMap.comp
          (LinearMap.single ℚ (fun _ : Fin (r + 1) ↦ C1_X) 0))) := by
  refine injective_of_projectiveBundle_pushforward basisPF basisPE i1 fun f ↦ ?_
  have hf : f = ∑ ℓ : Fin r, Pi.single ℓ (f ℓ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hcons : Fin.cons (0 : C1_X) f =
      ∑ ℓ : Fin r, Pi.single (M := fun _ : Fin (r + 1) ↦ C1_X) ℓ.succ (f ℓ) := by
    ext j
    refine Fin.cases (by simp [Finset.sum_apply, Fin.succ_ne_zero])
      (fun k ↦ by simp [Finset.sum_apply, Pi.single_apply]) j
  nth_rw 1 [hf]; rw [map_sum, map_sum, hcons, map_sum]
  exact Finset.sum_congr rfl fun ℓ _ ↦ hi1 ℓ (f ℓ)

/-- **Affine bundle invariance in higher Chow groups**: across an exact localization sequence
$C_{P_F,1} \xrightarrow{i_1} C_{P_E,1} \xrightarrow{j_1} C_{B,1} \xrightarrow{\partial}
C_{P_F,0} \xrightarrow{i_0} C_{P_E,0}$ with $i_0$ injective, if
$p^* : C_{X,1} \to C_{P_E,1} / \mathrm{im}(i_1)$ is bijective, then $j_1 \circ p^*$ is a
$\mathbb{Q}$-linear isomorphism $C_{X,1} \simeq_{\mathbb{Q}} C_{B,1}$. -/
@[expose] noncomputable def affineBundleHigherChowEquiv
    (i1 : C1_PF →ₗ[ℚ] C1_PE) (j1 : C1_PE →ₗ[ℚ] C1_B)
    (bdry : C1_B →ₗ[ℚ] C0_PF) (i0 : C0_PF →ₗ[ℚ] C0_PE) (pStar : C1_X →ₗ[ℚ] C1_PE)
    (hex1 : Function.Exact i1 j1) (hex2 : Function.Exact j1 bdry)
    (hex3 : Function.Exact bdry i0) (hi0 : Function.Injective i0)
    (hp : Function.Bijective ((LinearMap.range i1).mkQ.comp pStar)) : C1_X ≃ₗ[ℚ] C1_B :=
  have hj1_surj : Function.Surjective j1 := fun b ↦
    (hex2 b).mp (hi0 (((hex3 (bdry b)).mpr ⟨b, rfl⟩).trans (map_zero i0).symm))
  have hker : LinearMap.ker j1 = LinearMap.range i1 := LinearMap.exact_iff.mp hex1
  let j1Bar : (C1_PE ⧸ LinearMap.range i1) ≃ₗ[ℚ] C1_B :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (j1.quotKerEquivOfSurjective hj1_surj)
  (LinearEquiv.ofBijective _ hp).trans j1Bar

/-- Evaluation of `affineBundleHigherChowEquiv` as $j_1(p^*(\alpha))$. -/
@[simp, grind =]
theorem affineBundleHigherChowEquiv_apply
    (i1 : C1_PF →ₗ[ℚ] C1_PE) (j1 : C1_PE →ₗ[ℚ] C1_B)
    (bdry : C1_B →ₗ[ℚ] C0_PF) (i0 : C0_PF →ₗ[ℚ] C0_PE) (pStar : C1_X →ₗ[ℚ] C1_PE)
    (hex1 : Function.Exact i1 j1) (hex2 : Function.Exact j1 bdry)
    (hex3 : Function.Exact bdry i0) (hi0 : Function.Injective i0)
    (hp : Function.Bijective ((LinearMap.range i1).mkQ.comp pStar)) (α : C1_X) :
    affineBundleHigherChowEquiv i1 j1 bdry i0 pStar hex1 hex2 hex3 hi0 hp α =
      j1 (pStar α) := rfl

/-- Combined projective-bundle basis form of `affineBundleHigherChowEquiv`. -/
@[expose] noncomputable def affineBundleHigherChowEquivOfBasis {r : ℕ}
    (basisPF : (Fin r → C1_X) ≃ₗ[ℚ] C1_PF)
    (basisPE : (Fin (r + 1) → C1_X) ≃ₗ[ℚ] C1_PE)
    (i1 : C1_PF →ₗ[ℚ] C1_PE) (j1 : C1_PE →ₗ[ℚ] C1_B)
    (bdry : C1_B →ₗ[ℚ] C0_PF) (i0 : C0_PF →ₗ[ℚ] C0_PE)
    (hi1 : ∀ f : Fin r → C1_X, i1 (basisPF f) = basisPE (Fin.cons 0 f))
    (hex1 : Function.Exact i1 j1) (hex2 : Function.Exact j1 bdry)
    (hex3 : Function.Exact bdry i0) (hi0 : Function.Injective i0) : C1_X ≃ₗ[ℚ] C1_B :=
  affineBundleHigherChowEquiv i1 j1 bdry i0
    (basisPE.toLinearMap.comp (LinearMap.single ℚ (fun _ : Fin (r + 1) ↦ C1_X) 0))
    hex1 hex2 hex3 hi0
    (injective_of_projectiveBundle_pushforward basisPF basisPE i1 hi1).2

end AffineBundleHigherChow

/-! ### 5. Finite-group averaging and fixed-point tensor compatibility -/

section FiniteGroupAveraging
variable (G : Type*) [Group G] [Fintype G]

/-- The $k$-linear averaging projection $M \to_k M^G$ sending $m \mapsto
\frac{1}{|G|} \sum_{g \in G} g \cdot m$. -/
@[expose] noncomputable def finiteQuotientAvgMap (k : Type*) [Field k]
    {M : Type*} [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M] :
    M →ₗ[k] PaperLib.Submodule.fixedPoints (k := k) G M where
  toFun m := ⟨(Fintype.card G : k)⁻¹ • ∑ g : G, g • m, fun h ↦ by
    rw [smul_comm, Finset.smul_sum]; congr 1
    refine Fintype.sum_bijective (fun g ↦ h * g) (Group.mulLeft_bijective h) _ _ fun g ↦ ?_
    rw [mul_smul]⟩
  map_add' _ _ := Subtype.ext <| by simp [Finset.sum_add_distrib, smul_add]
  map_smul' c _ := Subtype.ext <| by simp [smul_comm _ c, Finset.smul_sum, smul_smul, mul_comm c]

variable {k M : Type*} [Field k] [AddCommGroup M] [Module k M] [DistribMulAction G M]
  [SMulCommClass G k M]

/-- Unfolding lemma for the underlying value of `finiteQuotientAvgMap`. -/
@[simp, grind =]
theorem coe_finiteQuotientAvgMap (m : M) :
    (finiteQuotientAvgMap G k m : M) = (Fintype.card G : k)⁻¹ • ∑ g : G, g • m := rfl

section CharZero
variable [CharZero k]

private lemma card_group_ne_zero : (Fintype.card G : k) ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

/-- The averaging projection restricts to the identity on `PaperLib.Submodule.fixedPoints G M`. -/
@[simp, grind =]
theorem finiteQuotientAvgMap_subtype (m : PaperLib.Submodule.fixedPoints (k := k) G M) :
    finiteQuotientAvgMap G k (m : M) = m := by
  ext; rw [coe_finiteQuotientAvgMap]
  have hsum : (∑ g : G, g • (m : M)) = ∑ _ : G, (m : M) :=
    Finset.sum_congr rfl fun g _ ↦ m.2 g
  rw [hsum, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
    inv_mul_cancel₀ (card_group_ne_zero G), one_smul]

/-- **Finite quotient pullback equivalence**: if $\pi^* : Q \to_k M$ lands in $G$-invariants and
$\pi_* : M \to_k Q$ satisfies $\pi_*(\pi^* q) = |G| \cdot q$ and $\pi^*(\pi_* m) = \sum_g g \cdot
m$, then $\pi^*$ induces a $k$-linear isomorphism $Q \simeq_k M^G$. -/
@[expose] noncomputable def finiteQuotientPullbackEquiv {Q : Type*} [AddCommGroup Q] [Module k Q]
    (πStar : Q →ₗ[k] M) (πPush : M →ₗ[k] Q)
    (hinv : ∀ (g : G) (q : Q), g • πStar q = πStar q)
    (hpush_pull : ∀ q : Q, πPush (πStar q) = (Fintype.card G : k) • q)
    (hpull_push : ∀ m : M, πStar (πPush m) = ∑ g : G, g • m) :
    Q ≃ₗ[k] PaperLib.Submodule.fixedPoints (k := k) G M :=
  LinearEquiv.ofLinearMap
    (πStar.codRestrict (PaperLib.Submodule.fixedPoints (k := k) G M) fun q g ↦ hinv g q)
    (((Fintype.card G : k)⁻¹ • πPush).comp (PaperLib.Submodule.fixedPoints (k := k) G M).subtype)
    (by
      ext ⟨m, hm⟩; change πStar ((Fintype.card G : k)⁻¹ • πPush m) = m
      rw [map_smul, hpull_push m]
      have hsum : (∑ g : G, g • m) = ∑ _ : G, m := Finset.sum_congr rfl fun g _ ↦ hm g
      rw [hsum, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
        inv_mul_cancel₀ (card_group_ne_zero G), one_smul])
    (by
      ext q; change (Fintype.card G : k)⁻¹ • πPush (πStar q) = q
      rw [hpush_pull q, smul_smul, inv_mul_cancel₀ (card_group_ne_zero G), one_smul])

/-- Forward evaluation of `finiteQuotientPullbackEquiv`. -/
@[simp, grind =]
theorem finiteQuotientPullbackEquiv_apply {Q : Type*} [AddCommGroup Q] [Module k Q]
    (πStar : Q →ₗ[k] M) (πPush : M →ₗ[k] Q)
    (hinv : ∀ (g : G) (q : Q), g • πStar q = πStar q)
    (hpush_pull : ∀ q : Q, πPush (πStar q) = (Fintype.card G : k) • q)
    (hpull_push : ∀ m : M, πStar (πPush m) = ∑ g : G, g • m) (q : Q) :
    (finiteQuotientPullbackEquiv G πStar πPush hinv hpush_pull hpull_push q : M) =
      πStar q := rfl

/-- Inverse evaluation of `finiteQuotientPullbackEquiv`. -/
@[simp, grind =]
theorem finiteQuotientPullbackEquiv_symm_apply {Q : Type*} [AddCommGroup Q] [Module k Q]
    (πStar : Q →ₗ[k] M) (πPush : M →ₗ[k] Q)
    (hinv : ∀ (g : G) (q : Q), g • πStar q = πStar q)
    (hpush_pull : ∀ q : Q, πPush (πStar q) = (Fintype.card G : k) • q)
    (hpull_push : ∀ m : M, πStar (πPush m) = ∑ g : G, g • m)
    (m : PaperLib.Submodule.fixedPoints (k := k) G M) :
    (finiteQuotientPullbackEquiv G πStar πPush hinv hpush_pull hpull_push).symm m =
      (Fintype.card G : k)⁻¹ • πPush m := rfl

omit [DistribMulAction G M] [SMulCommClass G k M] in
/-- Over a field of characteristic zero, the finite-quotient pushforward $\pi_* : M \to_k Q$ is
surjective whenever $\pi_*(\pi^* q) = |G| \cdot q$. -/
theorem finiteQuotient_pushforward_surjective {Q : Type*} [AddCommGroup Q] [Module k Q]
    (πStar : Q →ₗ[k] M) (πPush : M →ₗ[k] Q)
    (hpush_pull : ∀ q : Q, πPush (πStar q) = (Fintype.card G : k) • q) :
    Function.Surjective πPush := by
  intro q; refine ⟨πStar ((Fintype.card G : k)⁻¹ • q), ?_⟩
  rw [map_smul, map_smul, hpush_pull, smul_smul, inv_mul_cancel₀ (card_group_ne_zero G), one_smul]

/-- **Tensor product fixed-point isomorphism** (trivial action on the left factor $N$):
$(N \otimes_k M)^G \simeq_k N \otimes_k M^G$. -/
@[expose] noncomputable def tensorProductFixedPointsEquiv (N : Type*) [AddCommGroup N] [Module k N]
    [DistribMulAction G (N ⊗[k] M)] [SMulCommClass G k (N ⊗[k] M)]
    (hsmul : ∀ (g : G) (n : N) (m : M), g • (n ⊗ₜ[k] m) = n ⊗ₜ[k] (g • m)) :
    PaperLib.Submodule.fixedPoints (k := k) G (N ⊗[k] M) ≃ₗ[k]
      (N ⊗[k] PaperLib.Submodule.fixedPoints (k := k) G M) :=
  let incl := (PaperLib.Submodule.fixedPoints (k := k) G M).subtype
  LinearEquiv.ofLinearMap
    ((LinearMap.lTensor N (finiteQuotientAvgMap G k)).comp
      (PaperLib.Submodule.fixedPoints (k := k) G (N ⊗[k] M)).subtype)
    ((LinearMap.lTensor N incl).codRestrict _ fun z g ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul n m => simp [hsmul, incl, m.2 g]
      | add x y hx hy => simp [smul_add, hx, hy])
    (TensorProduct.ext' fun n m ↦ by
      change LinearMap.lTensor N (finiteQuotientAvgMap G k)
        (LinearMap.lTensor N incl (n ⊗ₜ[k] m)) = n ⊗ₜ[k] m
      simp [incl])
    (by
      ext ⟨z, hz⟩
      change (LinearMap.lTensor N incl) ((LinearMap.lTensor N (finiteQuotientAvgMap G k)) z) = z
      rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
      have hcomp : ∀ x : N ⊗[k] M,
          (LinearMap.lTensor N (incl.comp (finiteQuotientAvgMap G k))) x =
            (Fintype.card G : k)⁻¹ • ∑ g : G, g • x := by
        intro x
        induction x using TensorProduct.inductionOn with
        | tmul n m =>
          rw [LinearMap.lTensor_tmul, LinearMap.comp_apply, Submodule.subtype_apply,
            coe_finiteQuotientAvgMap, TensorProduct.tmul_smul, TensorProduct.tmul_sum]
          simp [hsmul]
        | add x y hx hy => simp only [map_add, hx, hy, smul_add, Finset.sum_add_distrib]
      rw [hcomp z]
      have hsum : (∑ g : G, g • z) = ∑ _ : G, z := Finset.sum_congr rfl fun g _ ↦ hz g
      rw [hsum, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
        inv_mul_cancel₀ (card_group_ne_zero G), one_smul])

/-- Inverse evaluation of `tensorProductFixedPointsEquiv` on a pure tensor $n \otimes m$. -/
@[simp, grind =]
theorem tensorProductFixedPointsEquiv_symm_tmul (N : Type*) [AddCommGroup N] [Module k N]
    [DistribMulAction G (N ⊗[k] M)] [SMulCommClass G k (N ⊗[k] M)]
    (hsmul : ∀ (g : G) (n : N) (m : M), g • (n ⊗ₜ[k] m) = n ⊗ₜ[k] (g • m))
    (n : N) (m : PaperLib.Submodule.fixedPoints (k := k) G M) :
    ((tensorProductFixedPointsEquiv G N hsmul).symm (n ⊗ₜ[k] m) : N ⊗[k] M) =
      n ⊗ₜ[k] (m : M) := rfl

/-- **Tensor product fixed-point isomorphism** (trivial action on the right factor $N$):
$(M \otimes_k N)^G \simeq_k M^G \otimes_k N$. -/
@[expose] noncomputable def tensorProductFixedPointsEquivLeft (N : Type*)
    [AddCommGroup N] [Module k N]
    [DistribMulAction G (M ⊗[k] N)] [SMulCommClass G k (M ⊗[k] N)]
    (hsmul : ∀ (g : G) (m : M) (n : N), g • (m ⊗ₜ[k] n) = (g • m) ⊗ₜ[k] n) :
    PaperLib.Submodule.fixedPoints (k := k) G (M ⊗[k] N) ≃ₗ[k]
      (PaperLib.Submodule.fixedPoints (k := k) G M ⊗[k] N) :=
  let incl := (PaperLib.Submodule.fixedPoints (k := k) G M).subtype
  LinearEquiv.ofLinearMap
    ((LinearMap.rTensor N (finiteQuotientAvgMap G k)).comp
      (PaperLib.Submodule.fixedPoints (k := k) G (M ⊗[k] N)).subtype)
    ((LinearMap.rTensor N incl).codRestrict _ fun z g ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul m n => simp [hsmul, incl, m.2 g]
      | add x y hx hy => simp [smul_add, hx, hy])
    (TensorProduct.ext' fun m n ↦ by
      change LinearMap.rTensor N (finiteQuotientAvgMap G k)
        (LinearMap.rTensor N incl (m ⊗ₜ[k] n)) = m ⊗ₜ[k] n
      simp [incl])
    (by
      ext ⟨z, hz⟩
      change (LinearMap.rTensor N incl) ((LinearMap.rTensor N (finiteQuotientAvgMap G k)) z) = z
      rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
      have hcomp : ∀ x : M ⊗[k] N,
          (LinearMap.rTensor N (incl.comp (finiteQuotientAvgMap G k))) x =
            (Fintype.card G : k)⁻¹ • ∑ g : G, g • x := by
        intro x
        induction x using TensorProduct.inductionOn with
        | tmul m n =>
          rw [LinearMap.rTensor_tmul, LinearMap.comp_apply, Submodule.subtype_apply,
            coe_finiteQuotientAvgMap, ← TensorProduct.smul_tmul', TensorProduct.sum_tmul]
          simp only [hsmul]
        | add x y hx hy => simp only [map_add, hx, hy, smul_add, Finset.sum_add_distrib]
      rw [hcomp z]
      have hsum : (∑ g : G, g • z) = ∑ _ : G, z := Finset.sum_congr rfl fun g _ ↦ hz g
      rw [hsum, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
        inv_mul_cancel₀ (card_group_ne_zero G), one_smul])

/-- Inverse evaluation of `tensorProductFixedPointsEquivLeft` on a pure tensor $m \otimes n$. -/
@[simp, grind =]
theorem tensorProductFixedPointsEquivLeft_symm_tmul (N : Type*) [AddCommGroup N] [Module k N]
    [DistribMulAction G (M ⊗[k] N)] [SMulCommClass G k (M ⊗[k] N)]
    (hsmul : ∀ (g : G) (m : M) (n : N), g • (m ⊗ₜ[k] n) = (g • m) ⊗ₜ[k] n)
    (m : PaperLib.Submodule.fixedPoints (k := k) G M) (n : N) :
    ((tensorProductFixedPointsEquivLeft G N hsmul).symm (m ⊗ₜ[k] n) : M ⊗[k] N) =
      (m : M) ⊗ₜ[k] n := rfl

end CharZero
end FiniteGroupAveraging

/-! ### 6. Concrete `[Nontrivial]` witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness where the base action $K_1 \otimes_{\mathbb{Q}} C_0 \to C_1$
is surjective (so `IndecomposableHigherChow` is `Subsingleton`) and `higherKunnethLHS` is
nontrivial (isomorphic to $\mathbb{Q}$). -/
theorem subsingleton_indecomposableHigherChow_rat :
    Subsingleton (IndecomposableHigherChow (LinearMap.lsmul ℚ ℚ)) :=
  subsingleton_indecomposableHigherChow_of_surjective fun y ↦ ⟨1 ⊗ₜ[ℚ] y, by simp⟩

/-- Nontriviality of `higherKunnethLHS` for the scalar multiplication action on $\mathbb{Q}$. -/
theorem nontrivial_higherKunnethLHS_rat :
    Nontrivial (higherKunnethLHS (LinearMap.lsmul ℚ ℚ) (LinearMap.lsmul ℚ ℚ)) := by
  have heq : baseActionMap (LinearMap.lsmul ℚ ℚ) = (TensorProduct.lid ℚ ℚ).toLinearMap :=
    TensorProduct.ext' fun _ _ ↦ rfl
  have hinj : Function.Injective (baseActionMap (LinearMap.lsmul ℚ ℚ)) := by
    rw [heq]; exact (TensorProduct.lid ℚ ℚ).injective
  let e := higherKunnethLHSEquivRight (LinearMap.lsmul ℚ ℚ) (LinearMap.lsmul ℚ ℚ)
    subsingleton_indecomposableHigherChow_rat hinj
  exact (e.trans (TensorProduct.lid ℚ ℚ)).symm.injective.nontrivial

/-- Negative `[Nontrivial]` witness for `IndecomposableHigherChow`: embedding the base action into
the first coordinate of $\mathbb{Q} \times \mathbb{Q}$ leaves a nontrivial cokernel. -/
theorem nontrivial_indecomposableHigherChow_prod :
    Nontrivial (IndecomposableHigherChow
      ((LinearMap.llcomp ℚ ℚ ℚ (ℚ × ℚ) (LinearMap.inl ℚ ℚ ℚ)).comp
        (LinearMap.lsmul ℚ ℚ))) := by
  let act : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ × ℚ :=
    (LinearMap.llcomp ℚ ℚ ℚ (ℚ × ℚ) (LinearMap.inl ℚ ℚ ℚ)).comp
      (LinearMap.lsmul ℚ ℚ)
  refine ⟨⟨IndecomposableHigherChow.mk act (0, 1), 0, fun h ↦ ?_⟩⟩
  change (LinearMap.range (baseActionMap act)).mkQ (0, 1) = 0 at h
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
  obtain ⟨t, ht⟩ := h
  have h2 : ∀ s : ℚ ⊗[ℚ] ℚ, (baseActionMap act s).2 = 0 := fun s ↦ by
    induction s using TensorProduct.inductionOn with
    | tmul _ _ => simp [act]
    | add x y hx hy => simp [map_add, hx, hy]
  have heq : (baseActionMap act t).2 = (1 : ℚ) := congrArg Prod.snd ht
  rw [h2 t] at heq; exact zero_ne_one heq

/-- Coordinate-permutation action of $\mathfrak{S}_2$ on $\mathbb{Q}^2$. -/
@[expose] def permFinTwoSMul (σ : Equiv.Perm (Fin 2)) (v : Fin 2 → ℚ) : Fin 2 → ℚ :=
  fun i ↦ v (σ⁻¹ i)

/-- `DistribMulAction` of $\mathfrak{S}_2$ on $\mathbb{Q}^2$ by coordinate permutation. -/
scoped instance instDistribMulActionPermFinTwo :
    DistribMulAction (Equiv.Perm (Fin 2)) (Fin 2 → ℚ) where
  smul := permFinTwoSMul
  one_smul _ := rfl
  mul_smul σ τ v := funext fun i ↦ by
    change v ((σ * τ)⁻¹ i) = v (τ⁻¹ (σ⁻¹ i)); rw [mul_inv_rev]; rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

/-- `SMulCommClass` between $\mathfrak{S}_2$ and $\mathbb{Q}$ on $\mathbb{Q}^2$. -/
scoped instance instSMulCommClassPermFinTwo :
    SMulCommClass (Equiv.Perm (Fin 2)) ℚ (Fin 2 → ℚ) where
  smul_comm _ _ _ := rfl

/-- Concrete `[Nontrivial]` finite-quotient averaging witness on $\mathbb{Q}^2$ under
$\mathfrak{S}_2$ swapping coordinates: $\mathbb{Q} \simeq_{\mathbb{Q}}
(\mathbb{Q}^2)^{\mathfrak{S}_2}$ with `PaperLib.Submodule.fixedPoints` strictly smaller than
`⊤`. -/
theorem exists_finiteQuotientPullbackEquiv_finTwo :
    ∃ (πStar : ℚ →ₗ[ℚ] (Fin 2 → ℚ)) (πPush : (Fin 2 → ℚ) →ₗ[ℚ] ℚ),
      Function.Injective πStar ∧
      Nonempty (ℚ ≃ₗ[ℚ]
        PaperLib.Submodule.fixedPoints (k := ℚ) (Equiv.Perm (Fin 2)) (Fin 2 → ℚ)) ∧
      Function.Surjective πPush ∧
      PaperLib.Submodule.fixedPoints (k := ℚ) (Equiv.Perm (Fin 2)) (Fin 2 → ℚ) ≠ ⊤ := by
  let πStar : ℚ →ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun q _ := q, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let πPush : (Fin 2 → ℚ) →ₗ[ℚ] ℚ :=
    { toFun v := v 0 + v 1, map_add' u v := by dsimp; ring, map_smul' c v := by dsimp; ring }
  have hinv : ∀ (σ : Equiv.Perm (Fin 2)) (q : ℚ), σ • πStar q = πStar q :=
    fun _ _ ↦ funext fun _ ↦ rfl
  have hpush_pull : ∀ q : ℚ,
      πPush (πStar q) = (Fintype.card (Equiv.Perm (Fin 2)) : ℚ) • q := fun q ↦ by
    simp only [πPush, πStar, LinearMap.coe_mk, AddHom.coe_mk, Fintype.card_perm,
      Fintype.card_fin, Nat.factorial_two, Nat.cast_ofNat, smul_eq_mul]; ring
  have hpull_push : ∀ v : Fin 2 → ℚ,
      πStar (πPush v) = ∑ σ : Equiv.Perm (Fin 2), σ • v := by
    intro v
    have hperm : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1 := by decide
    have hsum : (∑ σ : Equiv.Perm (Fin 2), σ • v) = (1 : Equiv.Perm (Fin 2)) • v +
        (Equiv.swap (0 : Fin 2) 1) • v := by
      rw [Fintype.sum_eq_add 1 (Equiv.swap 0 1) (by decide)]
      rintro σ ⟨h1, h2⟩; exfalso
      rcases hperm σ with rfl | rfl <;> [exact h1 rfl; exact h2 rfl]
    ext i; rw [hsum]; fin_cases i
    · change v 0 + v 1 =
        v ((1 : Equiv.Perm (Fin 2))⁻¹ 0) + v ((Equiv.swap 0 1)⁻¹ 0); simp
    · change v 0 + v 1 =
        v ((1 : Equiv.Perm (Fin 2))⁻¹ 1) + v ((Equiv.swap 0 1)⁻¹ 1); simp [add_comm]
  refine ⟨πStar, πPush, fun a b hab ↦ congr_fun hab 0,
    ⟨finiteQuotientPullbackEquiv (Equiv.Perm (Fin 2)) πStar πPush
      hinv hpush_pull hpull_push⟩,
    finiteQuotient_pushforward_surjective (Equiv.Perm (Fin 2)) πStar πPush hpush_pull,
    fun htop ↦ ?_⟩
  have hmem : (![1, 0] : Fin 2 → ℚ) ∈
      PaperLib.Submodule.fixedPoints (k := ℚ) (Equiv.Perm (Fin 2)) (Fin 2 → ℚ) := by
    rw [htop]; trivial
  have h01 := congr_fun (hmem (Equiv.swap 0 1)) 0
  change (![1, 0] : Fin 2 → ℚ) ((Equiv.swap (0 : Fin 2) 1)⁻¹ 0) =
    (![1, 0] : Fin 2 → ℚ) 0 at h01
  norm_num at h01

end Witnesses
end PaperLib.AlgebraicGeometry.HigherChow
