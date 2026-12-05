/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import PaperLib.Algebra.NonAssociative.LieYamaguti.BasicExt

/-!
# Yamaguti's Enveloping Lie Algebra of a Lie–Yamaguti Algebra

Construction and functoriality of Yamaguti's standard enveloping Lie algebra (`EnvelopingLie R E`)
associated to an arbitrary Lie–Yamaguti algebra `E` over a commutative ring `R`, together with its
canonical reductive decomposition (`isReductiveDecomposition_enveloping`) whose complement recovers
`E` via the Nomizu–Yamaguti construction (`envelopingComplementEquiv`). All results are proved
unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.LieYamagutiAlgebra.curvEnd`, `PaperLib.LieYamagutiAlgebra.curvEndBil`,
  `PaperLib.LieYamagutiAlgebra.curvEndAlt`, `PaperLib.LieYamagutiAlgebra.curvEndExterior`:
  curvature endomorphisms and their alternating/exterior-square lifts.
* `PaperLib.LieYamagutiAlgebra.envelopingHolonomy`,
  `PaperLib.LieYamagutiAlgebra.curvEndHolonomy`: Yamaguti's holonomy Lie subalgebra in
  `Module.End R E`.
* `PaperLib.LieYamagutiAlgebra.EnvelopingLie`,
  `PaperLib.LieYamagutiAlgebra.envelopingHolonomySubalgebra`,
  `PaperLib.LieYamagutiAlgebra.envelopingComplement`: the standard enveloping Lie algebra
  `envelopingHolonomy R E × E` and its canonical reductive splitting.
* `PaperLib.LieYamagutiAlgebra.envelopingComplementEquiv`: canonical `LieYamagutiEquiv`
  identifying `envelopingComplement R E` with `E`.
* `PaperLib.LieYamagutiHom.envelopingHolonomyHom`, `PaperLib.LieYamagutiHom.envelopingLieHom`:
  functorial Lie algebra homomorphisms induced by a surjective Lie–Yamaguti homomorphism.

## Main results

* `PaperLib.LieYamagutiAlgebra.envelopingHolonomy_induction`: span induction principle on
  `envelopingHolonomy R E`.
* `PaperLib.LieYamagutiAlgebra.isReductiveDecomposition_enveloping`:
  `(envelopingHolonomySubalgebra R E, envelopingComplement R E)` is a reductive decomposition of
  `EnvelopingLie R E`.
* `PaperLib.LieYamagutiAlgebra.isLieAbelian_envelopingLie_of_isAbelian`: `EnvelopingLie R E` is
  Lie-abelian whenever `E` is abelian.
* `PaperLib.LieYamagutiHom.envelopingLieHom_surjective`,
  `PaperLib.LieYamagutiHom.envelopingLieHom_id`,
  `PaperLib.LieYamagutiHom.envelopingLieHom_comp`,
  `PaperLib.LieYamagutiHom.envelopingLieHom_ker_characterization`,
  `PaperLib.LieYamagutiHom.envelopingLieHom_ker_eq_bot_iff`: surjectivity, functoriality, and
  kernel characterization of `envelopingLieHom`.

## References

* K. Yamaguti, *On the Lie triple system and its generalization*, J. Sci. Hiroshima Univ. Ser. A
  **21** (1958), 155–160.
* K. Nomizu, *Invariant Affine Connections on Homogeneous Spaces*, Amer. J. Math. **76** (1954),
  33–65, `doi:10.2307/2372398`.
* M. K. Kinyon and A. Weinstein, *Leibniz algebras, Courant algebroids, and multiplications on
  reductive homogeneous spaces*, Amer. J. Math. **123** (2001), no. 3, 525–550,
  `doi:10.1353/ajm.2001.0017`.
* P. Benito, A. Elduque, and F. Martín-Herce, *Irreducible Lie–Yamaguti algebras*, J. Pure Appl.
  Algebra **213** (2009), no. 5, 795–808, `doi:10.1016/j.jpaa.2008.09.003`.
* W. G. Lister, *A Structure Theory of Lie Triple Systems*, Trans. Amer. Math. Soc. **72** (1952),
  217–242, `doi:10.1090/s0002-9947-1952-0045702-9`.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Graduate Texts in
  Mathematics, vol. 9, Springer-Verlag, New York–Berlin, 1972, `doi:10.1007/978-1-4612-6398-2`.
* R. D. Schafer, *An Introduction to Nonassociative Algebras*, Pure and Applied Mathematics,
  vol. 22, Academic Press, New York, 1966.
-/

universe u v v₁ v₂ v₃

public section

namespace PaperLib

open LieYamagutiAlgebra (torsion curvature bianchi_first bianchi_second curvature_self
  curvature_skew curvature_torsion curvature_curvature torsion_self torsion_skew IsAbelian)
open LieYamagutiHom (map_torsion map_curvature)

namespace LieYamagutiAlgebra

/-! ### 1. Curvature endomorphisms, alternating/exterior lifts, and holonomy subalgebra -/

section CurvatureEnd
variable {R : Type u} {E : Type v} [CommRing R] [AddCommGroup E] [Module R E]
  [LieYamagutiAlgebra R E]

/-- The curvature endomorphism `z ↦ curvature x y z` in `Module.End R E`. -/
@[expose] def curvEnd (x y : E) : Module.End R E := curvature (R := R) x y

/-- Definitional characterization of `curvEnd`. -/
theorem curvEnd_def (x y : E) : curvEnd (R := R) x y = curvature (R := R) x y := rfl

@[simp, grind =] theorem curvEnd_apply (x y z : E) :
    curvEnd (R := R) x y z = curvature (R := R) x y z := rfl

/-- Diagonal vanishing `curvEnd x x = 0` of curvature endomorphisms. -/
theorem curvEnd_self (x : E) : curvEnd (R := R) x x = 0 :=
  LinearMap.ext fun z ↦ curvature_self (R := R) x z

/-- Skew-symmetry `curvEnd x y = -curvEnd y x` of curvature endomorphisms. -/
theorem curvEnd_skew (x y : E) : curvEnd (R := R) x y = -curvEnd (R := R) y x :=
  LinearMap.ext fun z ↦ curvature_skew (R := R) x y z

/-- The curvature endomorphism bundled as an `R`-bilinear map `E →ₗ[R] E →ₗ[R] Module.End R E`. -/
@[expose] def curvEndBil : E →ₗ[R] E →ₗ[R] Module.End R E := curvature (R := R)

/-- Definitional characterization of `curvEndBil`. -/
theorem curvEndBil_def : (curvEndBil (R := R) (E := E)) = curvature (R := R) := rfl

@[simp, grind =] theorem curvEndBil_apply (x y : E) :
    curvEndBil (R := R) x y = curvEnd (R := R) x y := rfl

/-- The curvature endomorphism bundled as an `R`-alternating map
`E [⋀^Fin 2]→ₗ[R] Module.End R E`. -/
@[expose] def curvEndAlt : E [⋀^Fin 2]→ₗ[R] Module.End R E where
  toFun v := curvEnd (R := R) (v 0) (v 1)
  map_update_add' v i x y := by
    fin_cases i <;> simp [curvEnd, Function.update_self, Function.update_of_ne]
  map_update_smul' v i c x := by
    fin_cases i <;> simp [curvEnd, Function.update_self, Function.update_of_ne]
  map_eq_zero_of_eq' v i j hv hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · dsimp at hv ⊢; rw [hv]; exact curvEnd_self (R := R) (v 1)
    · dsimp at hv ⊢; rw [hv]; exact curvEnd_self (R := R) (v 0)
    · exact absurd rfl hij

@[simp, grind =] theorem curvEndAlt_apply (v : Fin 2 → E) :
    curvEndAlt (R := R) v = curvEnd (R := R) (v 0) (v 1) := rfl

/-- The universal linear factorization `(⋀[R]^2 E) →ₗ[R] Module.End R E` of `curvEndAlt` across
the second exterior power. -/
noncomputable def curvEndExterior : (⋀[R]^2 E) →ₗ[R] Module.End R E :=
  exteriorPower.alternatingMapLinearEquiv (curvEndAlt (R := R) (E := E))

@[simp, grind =] theorem curvEndExterior_apply_iotaMulti (v : Fin 2 → E) :
    curvEndExterior (R := R) (exteriorPower.ιMulti R 2 v) = curvEnd (R := R) (v 0) (v 1) :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ v

/-- Evaluation of `curvEndExterior` on a pure wedge `x ∧ y` (`exteriorPower.ιMulti R 2 ![x, y]`). -/
theorem curvEndExterior_apply_wedge (x y : E) :
    curvEndExterior (R := R) (exteriorPower.ιMulti R 2 ![x, y]) = curvEnd (R := R) x y := by
  simp
end CurvatureEnd

section Holonomy
attribute [local instance 100] LieRing.ofAssociativeRing

private lemma neg_curvEnd_lie_neg_curvEnd_mem_span {R : Type u} {E : Type v} [CommRing R]
    [AddCommGroup E] [Module R E] [LieYamagutiAlgebra R E] (u v x y : E) :
    ⁅-curvEnd (R := R) u v, -curvEnd (R := R) x y⁆ ∈
      Submodule.span R (Set.range fun p : E × E ↦ -curvEnd (R := R) p.1 p.2) := by
  let S := Submodule.span R (Set.range fun p : E × E ↦ -curvEnd (R := R) p.1 p.2)
  have h1 : -curvEnd (R := R) (curvature (R := R) u v x) y ∈ S :=
    Submodule.subset_span ⟨(curvature (R := R) u v x, y), rfl⟩
  have h2 : -curvEnd (R := R) x (curvature (R := R) u v y) ∈ S :=
    Submodule.subset_span ⟨(x, curvature (R := R) u v y), rfl⟩
  have heq : ⁅-curvEnd (R := R) u v, -curvEnd (R := R) x y⁆ =
      -(-curvEnd (R := R) (curvature (R := R) u v x) y) +
        -(-curvEnd (R := R) x (curvature (R := R) u v y)) := by
    ext z
    simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, mul_apply_eq_comp,
      LinearMap.neg_apply, LinearMap.add_apply, map_neg, curvEnd_apply, neg_neg,
      curvature_curvature (R := R) u v x y z]
    abel
  rw [heq]
  exact S.add_mem (S.neg_mem h1) (S.neg_mem h2)

/-- Yamaguti's *enveloping holonomy Lie subalgebra* in `Module.End R E`, defined as the
`R`-submodule spanned by `{-curvEnd x y | x, y ∈ E}` and closed under endomorphism commutator. -/
@[expose] def envelopingHolonomy (R : Type u) (E : Type v) [CommRing R] [AddCommGroup E]
    [Module R E] [LieYamagutiAlgebra R E] : LieSubalgebra R (Module.End R E) where
  __ := Submodule.span R (Set.range fun p : E × E ↦ -curvEnd (R := R) p.1 p.2)
  lie_mem' {ξ η} hξ hη := by
    let S := Submodule.span R (Set.range fun p : E × E ↦ -curvEnd (R := R) p.1 p.2)
    have hgen : ∀ x y : E, ⁅ξ, -curvEnd (R := R) x y⁆ ∈ S := by
      intro x y
      induction hξ using Submodule.span_induction with
      | mem _ hp =>
        obtain ⟨⟨u, v⟩, rfl⟩ := hp
        exact neg_curvEnd_lie_neg_curvEnd_mem_span u v x y
      | zero => rw [zero_lie]; exact S.zero_mem
      | add _ _ _ _ ih₁ ih₂ => rw [add_lie]; exact S.add_mem ih₁ ih₂
      | smul c _ _ ih => rw [smul_lie]; exact S.smul_mem c ih
    induction hη using Submodule.span_induction with
    | mem _ hp =>
      obtain ⟨⟨x, y⟩, rfl⟩ := hp
      exact hgen x y
    | zero => rw [lie_zero]; exact S.zero_mem
    | add _ _ _ _ ih₁ ih₂ => rw [lie_add]; exact S.add_mem ih₁ ih₂
    | smul c _ _ ih => rw [lie_smul]; exact S.smul_mem c ih

section HolonomyAPI
variable {R : Type u} {E : Type v} [CommRing R] [AddCommGroup E] [Module R E]
  [LieYamagutiAlgebra R E]

/-- Definitional characterization of the underlying submodule of `envelopingHolonomy R E`. -/
theorem envelopingHolonomy_toSubmodule_def :
    (envelopingHolonomy R E).toSubmodule =
      Submodule.span R (Set.range fun p : E × E ↦ -curvEnd (R := R) p.1 p.2) := rfl

/-- Every negated curvature endomorphism `-curvEnd x y` belongs to `envelopingHolonomy R E`. -/
theorem neg_curvEnd_mem_envelopingHolonomy (x y : E) :
    -curvEnd (R := R) x y ∈ envelopingHolonomy R E :=
  Submodule.subset_span ⟨(x, y), rfl⟩

/-- Every curvature endomorphism `curvEnd x y` belongs to `envelopingHolonomy R E`. -/
theorem curvEnd_mem_envelopingHolonomy (x y : E) :
    curvEnd (R := R) x y ∈ envelopingHolonomy R E := by
  simpa using (envelopingHolonomy R E).neg_mem (neg_curvEnd_mem_envelopingHolonomy x y)

/-- Curvature endomorphism `curvEnd x y` viewed as an element of `envelopingHolonomy R E`. -/
@[expose] def curvEndHolonomy (x y : E) : envelopingHolonomy R E :=
  ⟨curvEnd (R := R) x y, curvEnd_mem_envelopingHolonomy x y⟩

@[simp, grind =] theorem coe_curvEndHolonomy (x y : E) :
    (curvEndHolonomy (R := R) x y : Module.End R E) = curvEnd (R := R) x y := rfl

@[simp, grind =] theorem coe_curvEndHolonomy_apply (x y z : E) :
    (curvEndHolonomy (R := R) x y : Module.End R E) z = curvature (R := R) x y z := rfl

@[simp] theorem curvEndHolonomy_zero_left (y : E) : curvEndHolonomy (R := R) 0 y = 0 := by
  apply Subtype.ext; ext z; simp [curvEnd_apply]

@[simp] theorem curvEndHolonomy_zero_right (x : E) : curvEndHolonomy (R := R) x 0 = 0 := by
  apply Subtype.ext; ext z; simp [curvEnd_apply]

/-- Span induction principle for elements of `envelopingHolonomy R E` in terms of the generators
`-curvEnd x y`. -/
theorem envelopingHolonomy_induction {p : envelopingHolonomy R E → Prop}
    (neg_curv : ∀ x y : E,
      p ⟨-curvEnd (R := R) x y, neg_curvEnd_mem_envelopingHolonomy x y⟩)
    (zero : p 0) (add : ∀ ξ η, p ξ → p η → p (ξ + η))
    (smul : ∀ (c : R) ξ, p ξ → p (c • ξ)) (ξ : envelopingHolonomy R E) : p ξ := by
  rcases ξ with ⟨f, hf⟩
  induction hf using Submodule.span_induction with
  | mem _ hp =>
    obtain ⟨⟨x, y⟩, rfl⟩ := hp
    exact neg_curv x y
  | zero => exact zero
  | add _ _ hx hy ih₁ ih₂ => exact add ⟨_, hx⟩ ⟨_, hy⟩ ih₁ ih₂
  | smul c _ hx ih => exact smul c ⟨_, hx⟩ ih
end HolonomyAPI
end Holonomy

/-! ### 2. Yamaguti's standard enveloping Lie algebra and reductive decomposition -/

/-- Yamaguti's standard *enveloping Lie algebra* `envelopingHolonomy R E × E` of a
Lie–Yamaguti algebra `E` over `R`, equipped with Yamaguti's Lie bracket
`⁅(ξ, v), (η, w)⁆ = (⁅ξ, η⁆ - curvEndHolonomy v w, ξ.1 w - η.1 v - torsion v w)`. -/
@[expose] def EnvelopingLie (R : Type u) (E : Type v) [CommRing R] [AddCommGroup E] [Module R E]
    [LieYamagutiAlgebra R E] : Type v :=
  envelopingHolonomy R E × E

namespace EnvelopingLie
section Operations
variable {R : Type u} {E : Type v} [CommRing R] [AddCommGroup E] [Module R E]
  [LieYamagutiAlgebra R E]

/-- Constructs an element `(ξ, v)` of `EnvelopingLie R E`. -/
@[expose] def mk (ξ : envelopingHolonomy R E) (v : E) : EnvelopingLie R E := (ξ, v)

/-- The holonomy endomorphism component in `envelopingHolonomy R E`. -/
@[expose] def hol (X : EnvelopingLie R E) : envelopingHolonomy R E := X.1

/-- The complement vector component in `E`. -/
@[expose] def vec (X : EnvelopingLie R E) : E := X.2

/-- Extensionality for `EnvelopingLie R E` in terms of `hol` and `vec`. -/
@[ext] theorem ext {X Y : EnvelopingLie R E} (hhol : X.hol = Y.hol) (hvec : X.vec = Y.vec) :
    X = Y :=
  Prod.ext hhol hvec

@[simp] theorem mk_hol (ξ : envelopingHolonomy R E) (v : E) : (mk ξ v).hol = ξ := rfl

@[simp] theorem mk_vec (ξ : envelopingHolonomy R E) (v : E) : (mk ξ v).vec = v := rfl

@[simp] theorem mk_hol_vec (X : EnvelopingLie R E) : mk X.hol X.vec = X := rfl

instance instAddCommGroup : AddCommGroup (EnvelopingLie R E) :=
  inferInstanceAs (AddCommGroup (envelopingHolonomy R E × E))

@[simp] theorem zero_hol : (0 : EnvelopingLie R E).hol = 0 := rfl

@[simp] theorem zero_vec : (0 : EnvelopingLie R E).vec = 0 := rfl

@[simp] theorem add_hol (X Y : EnvelopingLie R E) : (X + Y).hol = X.hol + Y.hol := rfl

@[simp] theorem add_vec (X Y : EnvelopingLie R E) : (X + Y).vec = X.vec + Y.vec := rfl

@[simp] theorem neg_hol (X : EnvelopingLie R E) : (-X).hol = -X.hol := rfl

@[simp] theorem neg_vec (X : EnvelopingLie R E) : (-X).vec = -X.vec := rfl

@[simp] theorem sub_hol (X Y : EnvelopingLie R E) : (X - Y).hol = X.hol - Y.hol := rfl

@[simp] theorem sub_vec (X Y : EnvelopingLie R E) : (X - Y).vec = X.vec - Y.vec := rfl
end Operations
end EnvelopingLie

section EnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R : Type u} {E : Type v} [CommRing R] [AddCommGroup E] [Module R E]
  [LieYamagutiAlgebra R E]

/-- Yamaguti's Lie bracket on `EnvelopingLie R E`. -/
instance instBracketEnvelopingLie :
    Bracket (EnvelopingLie R E) (EnvelopingLie R E) where
  bracket X Y :=
    EnvelopingLie.mk (⁅X.hol, Y.hol⁆ - curvEndHolonomy (R := R) X.vec Y.vec)
      (X.hol.1 Y.vec - Y.hol.1 X.vec - torsion (R := R) X.vec Y.vec)

@[simp, grind =] theorem envelopingLie_hol_bracket (X Y : EnvelopingLie R E) :
    ⁅X, Y⁆.hol = ⁅X.hol, Y.hol⁆ - curvEndHolonomy (R := R) X.vec Y.vec := rfl

@[simp, grind =] theorem envelopingLie_vec_bracket (X Y : EnvelopingLie R E) :
    ⁅X, Y⁆.vec = X.hol.1 Y.vec - Y.hol.1 X.vec - torsion (R := R) X.vec Y.vec := rfl

private lemma holonomy_bracket_curvEndHolonomy (ξ : envelopingHolonomy R E) (y z : E) :
    ⁅ξ, curvEndHolonomy (R := R) y z⁆ =
      curvEndHolonomy (R := R) (ξ.1 y) z + curvEndHolonomy (R := R) y (ξ.1 z) := by
  induction ξ using envelopingHolonomy_induction with
  | neg_curv u v =>
    apply Subtype.ext; ext w
    change ((-curvEnd (R := R) u v * curvEnd (R := R) y z -
      curvEnd (R := R) y z * -curvEnd (R := R) u v) w) =
      (curvEnd (R := R) ((-curvEnd (R := R) u v) y) z +
        curvEnd (R := R) y ((-curvEnd (R := R) u v) z)) w
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.neg_apply,
      LinearMap.add_apply, map_neg, curvEnd_apply,
      curvature_curvature (R := R) u v y z w]
    abel
  | zero =>
    simp only [zero_lie, ZeroMemClass.coe_zero, LinearMap.zero_apply,
      curvEndHolonomy_zero_left, curvEndHolonomy_zero_right, add_zero]
  | add ξ₁ ξ₂ ih₁ ih₂ =>
    rw [add_lie, ih₁, ih₂]
    apply Subtype.ext; ext w
    simp [map_add]
    abel
  | smul c ξ ih =>
    rw [smul_lie, ih]
    apply Subtype.ext; ext w
    simp [smul_add]

private lemma holonomy_torsion_deriv (ξ : envelopingHolonomy R E) (y z : E) :
    ξ.1 (torsion (R := R) y z) =
      torsion (R := R) (ξ.1 y) z + torsion (R := R) y (ξ.1 z) := by
  induction ξ using envelopingHolonomy_induction with
  | neg_curv u v =>
    simp only [LinearMap.neg_apply, curvEnd_apply, curvature_torsion (R := R) u v y z,
      map_neg, neg_add]
  | zero => simp
  | add ξ₁ ξ₂ ih₁ ih₂ =>
    change ξ₁.1 (torsion (R := R) y z) + ξ₂.1 (torsion (R := R) y z) = _
    rw [ih₁, ih₂]
    simp only [AddMemClass.coe_add, LinearMap.add_apply, map_add]
    abel
  | smul c ξ ih =>
    simp only [SetLike.val_smul, LinearMap.smul_apply, ih, map_smul, smul_add]

private lemma cyclic_enveloping_bracket_hol_eq_zero (X Y Z : EnvelopingLie R E) :
    (⁅⁅X, Y⁆, Z⁆ + ⁅⁅Y, Z⁆, X⁆ + ⁅⁅Z, X⁆, Y⁆).hol = 0 := by
  have hjac : ⁅⁅X.hol, Y.hol⁆, Z.hol⁆ + ⁅⁅Y.hol, Z.hol⁆, X.hol⁆ +
      ⁅⁅Z.hol, X.hol⁆, Y.hol⁆ = 0 := by
    have h1 : ⁅⁅X.hol, Y.hol⁆, Z.hol⁆ =
        -⁅⁅Z.hol, X.hol⁆, Y.hol⁆ - ⁅⁅Y.hol, Z.hol⁆, X.hol⁆ := by
      rw [← lie_skew ⁅X.hol, Y.hol⁆ Z.hol, leibniz_lie Z.hol X.hol Y.hol,
        ← lie_skew Z.hol Y.hol, lie_neg, ← lie_skew X.hol ⁅Y.hol, Z.hol⁆]
      abel
    rw [h1]; abel
  apply Subtype.ext; ext w
  have hsub (ξ₁ ξ₂ : envelopingHolonomy R E) (a b : E) :
      ⁅ξ₁ - curvEndHolonomy (R := R) a b, ξ₂⁆.1 w =
        ⁅ξ₁, ξ₂⁆.1 w + ⁅ξ₂, curvEndHolonomy (R := R) a b⁆.1 w := by
    rw [sub_lie, ← lie_skew (curvEndHolonomy (R := R) a b) ξ₂, sub_neg_eq_add]; rfl
  have hξ : ⁅X.hol, curvEndHolonomy (R := R) Y.vec Z.vec⁆.1 w =
      curvature (R := R) (X.hol.1 Y.vec) Z.vec w + curvature (R := R) Y.vec (X.hol.1 Z.vec) w :=
    congrArg (fun a : envelopingHolonomy R E ↦ a.1 w)
      (holonomy_bracket_curvEndHolonomy X.hol Y.vec Z.vec)
  have hη : ⁅Y.hol, curvEndHolonomy (R := R) Z.vec X.vec⁆.1 w =
      curvature (R := R) (Y.hol.1 Z.vec) X.vec w + curvature (R := R) Z.vec (Y.hol.1 X.vec) w :=
    congrArg (fun a : envelopingHolonomy R E ↦ a.1 w)
      (holonomy_bracket_curvEndHolonomy Y.hol Z.vec X.vec)
  have hζ : ⁅Z.hol, curvEndHolonomy (R := R) X.vec Y.vec⁆.1 w =
      curvature (R := R) (Z.hol.1 X.vec) Y.vec w + curvature (R := R) X.vec (Z.hol.1 Y.vec) w :=
    congrArg (fun a : envelopingHolonomy R E ↦ a.1 w)
      (holonomy_bracket_curvEndHolonomy Z.hol X.vec Y.vec)
  have hjac_w : ⁅⁅X.hol, Y.hol⁆, Z.hol⁆.1 w + ⁅⁅Y.hol, Z.hol⁆, X.hol⁆.1 w +
      ⁅⁅Z.hol, X.hol⁆, Y.hol⁆.1 w = 0 :=
    congrArg (fun a : envelopingHolonomy R E ↦ a.1 w) hjac
  have hb2 := bianchi_second (R := R) X.vec Y.vec Z.vec w
  change (⁅⁅X.hol, Y.hol⁆ - curvEndHolonomy (R := R) X.vec Y.vec, Z.hol⁆.1 w -
        curvature (R := R) (X.hol.1 Y.vec - Y.hol.1 X.vec -
          torsion (R := R) X.vec Y.vec) Z.vec w) +
      (⁅⁅Y.hol, Z.hol⁆ - curvEndHolonomy (R := R) Y.vec Z.vec, X.hol⁆.1 w -
        curvature (R := R) (Y.hol.1 Z.vec - Z.hol.1 Y.vec -
          torsion (R := R) Y.vec Z.vec) X.vec w) +
      (⁅⁅Z.hol, X.hol⁆ - curvEndHolonomy (R := R) Z.vec X.vec, Y.hol⁆.1 w -
        curvature (R := R) (Z.hol.1 X.vec - X.hol.1 Z.vec -
          torsion (R := R) Z.vec X.vec) Y.vec w) = 0
  have hjac_a : ⁅⁅X.hol, Y.hol⁆, Z.hol⁆.1 w =
      -⁅⁅Y.hol, Z.hol⁆, X.hol⁆.1 w - ⁅⁅Z.hol, X.hol⁆, Y.hol⁆.1 w := by
    rw [eq_sub_of_add_eq (eq_sub_of_add_eq hjac_w)]; abel
  have hb2_a : curvature (R := R) (torsion (R := R) X.vec Y.vec) Z.vec w =
      -curvature (R := R) (torsion (R := R) Y.vec Z.vec) X.vec w -
        curvature (R := R) (torsion (R := R) Z.vec X.vec) Y.vec w := by
    rw [eq_sub_of_add_eq (eq_sub_of_add_eq hb2)]; abel
  rw [hsub ⁅X.hol, Y.hol⁆ Z.hol X.vec Y.vec, hsub ⁅Y.hol, Z.hol⁆ X.hol Y.vec Z.vec,
    hsub ⁅Z.hol, X.hol⁆ Y.hol Z.vec X.vec, hξ, hη, hζ]
  simp only [map_sub, LinearMap.sub_apply]
  rw [hjac_a, hb2_a, curvature_skew (R := R) X.vec (Z.hol.1 Y.vec) w,
    curvature_skew (R := R) Y.vec (X.hol.1 Z.vec) w,
    curvature_skew (R := R) Z.vec (Y.hol.1 X.vec) w]
  abel

private lemma cyclic_enveloping_bracket_vec_eq_zero (X Y Z : EnvelopingLie R E) :
    (⁅⁅X, Y⁆, Z⁆ + ⁅⁅Y, Z⁆, X⁆ + ⁅⁅Z, X⁆, Y⁆).vec = 0 := by
  have hξ := holonomy_torsion_deriv X.hol Y.vec Z.vec
  have hη := holonomy_torsion_deriv Y.hol Z.vec X.vec
  have hζ := holonomy_torsion_deriv Z.hol X.vec Y.vec
  have hb1 := bianchi_first (R := R) X.vec Y.vec Z.vec
  change ((⁅X.hol, Y.hol⁆ - curvEndHolonomy (R := R) X.vec Y.vec).1 Z.vec -
        Z.hol.1 (X.hol.1 Y.vec - Y.hol.1 X.vec - torsion (R := R) X.vec Y.vec) -
        torsion (R := R) (X.hol.1 Y.vec - Y.hol.1 X.vec -
          torsion (R := R) X.vec Y.vec) Z.vec) +
      ((⁅Y.hol, Z.hol⁆ - curvEndHolonomy (R := R) Y.vec Z.vec).1 X.vec -
        X.hol.1 (Y.hol.1 Z.vec - Z.hol.1 Y.vec - torsion (R := R) Y.vec Z.vec) -
        torsion (R := R) (Y.hol.1 Z.vec - Z.hol.1 Y.vec -
          torsion (R := R) Y.vec Z.vec) X.vec) +
      ((⁅Z.hol, X.hol⁆ - curvEndHolonomy (R := R) Z.vec X.vec).1 Y.vec -
        Y.hol.1 (Z.hol.1 X.vec - X.hol.1 Z.vec - torsion (R := R) Z.vec X.vec) -
        torsion (R := R) (Z.hol.1 X.vec - X.hol.1 Z.vec -
          torsion (R := R) Z.vec X.vec) Y.vec) = 0
  simp only [AddSubgroupClass.coe_sub, LinearMap.sub_apply, LieSubalgebra.coe_bracket,
    LieRing.of_associative_ring_bracket, mul_apply_eq_comp, coe_curvEndHolonomy_apply, map_sub]
  rw [hξ, hη, hζ, torsion_skew (R := R) X.vec (Z.hol.1 Y.vec),
    torsion_skew (R := R) Y.vec (X.hol.1 Z.vec),
    torsion_skew (R := R) Z.vec (Y.hol.1 X.vec)]
  have hb1_a : curvature (R := R) X.vec Y.vec Z.vec -
      torsion (R := R) (torsion (R := R) X.vec Y.vec) Z.vec =
      -(curvature (R := R) Y.vec Z.vec X.vec -
        torsion (R := R) (torsion (R := R) Y.vec Z.vec) X.vec) -
      (curvature (R := R) Z.vec X.vec Y.vec -
        torsion (R := R) (torsion (R := R) Z.vec X.vec) Y.vec) := by
    rw [eq_sub_of_add_eq (eq_sub_of_add_eq hb1)]; abel
  have hcurv : curvature (R := R) X.vec Y.vec Z.vec =
      torsion (R := R) (torsion (R := R) X.vec Y.vec) Z.vec -
      (curvature (R := R) Y.vec Z.vec X.vec -
        torsion (R := R) (torsion (R := R) Y.vec Z.vec) X.vec) -
      (curvature (R := R) Z.vec X.vec Y.vec -
        torsion (R := R) (torsion (R := R) Z.vec X.vec) Y.vec) := by
    rw [eq_add_of_sub_eq hb1_a]; abel
  rw [hcurv]
  abel

private lemma cyclic_enveloping_bracket_eq_zero (X Y Z : EnvelopingLie R E) :
    ⁅⁅X, Y⁆, Z⁆ + ⁅⁅Y, Z⁆, X⁆ + ⁅⁅Z, X⁆, Y⁆ = 0 :=
  EnvelopingLie.ext (cyclic_enveloping_bracket_hol_eq_zero X Y Z)
    (cyclic_enveloping_bracket_vec_eq_zero X Y Z)

private lemma envelopingLie_bracket_skew (A B : EnvelopingLie R E) : ⁅A, B⁆ = -⁅B, A⁆ := by
  apply EnvelopingLie.ext
  · apply Subtype.ext; ext w
    change (⁅A.hol, B.hol⁆ - curvEndHolonomy (R := R) A.vec B.vec).1 w =
      -(⁅B.hol, A.hol⁆ - curvEndHolonomy (R := R) B.vec A.vec).1 w
    rw [← lie_skew A.hol B.hol]
    simp only [AddSubgroupClass.coe_sub, NegMemClass.coe_neg, LinearMap.sub_apply,
      LinearMap.neg_apply, coe_curvEndHolonomy_apply, curvature_skew (R := R) A.vec B.vec w]
    abel
  · change A.hol.1 B.vec - B.hol.1 A.vec - torsion (R := R) A.vec B.vec =
      -(B.hol.1 A.vec - A.hol.1 B.vec - torsion (R := R) B.vec A.vec)
    simp only [torsion_skew (R := R) A.vec B.vec]
    abel

private lemma envelopingLie_bracket_neg_left (A B : EnvelopingLie R E) : ⁅-A, B⁆ = -⁅A, B⁆ := by
  apply EnvelopingLie.ext
  · apply Subtype.ext; ext w
    change (⁅-A.hol, B.hol⁆ - curvEndHolonomy (R := R) (-A.vec) B.vec).1 w =
      -(⁅A.hol, B.hol⁆ - curvEndHolonomy (R := R) A.vec B.vec).1 w
    rw [neg_lie]
    simp only [AddSubgroupClass.coe_sub, NegMemClass.coe_neg, LinearMap.sub_apply,
      LinearMap.neg_apply, coe_curvEndHolonomy_apply, map_neg]
    abel
  · change (-A.hol).1 B.vec - B.hol.1 (-A.vec) - torsion (R := R) (-A.vec) B.vec =
      -(A.hol.1 B.vec - B.hol.1 A.vec - torsion (R := R) A.vec B.vec)
    simp only [NegMemClass.coe_neg, LinearMap.neg_apply, map_neg]
    abel

/-- `EnvelopingLie R E` forms a `LieRing` under Yamaguti's bracket. -/
instance instLieRingEnvelopingLie : LieRing (EnvelopingLie R E) where
  add_lie X Y Z := by
    apply EnvelopingLie.ext
    · apply Subtype.ext; ext w
      change (⁅X.hol + Y.hol, Z.hol⁆ - curvEndHolonomy (R := R) (X.vec + Y.vec) Z.vec).1 w =
        (⁅X.hol, Z.hol⁆ - curvEndHolonomy (R := R) X.vec Z.vec).1 w +
          (⁅Y.hol, Z.hol⁆ - curvEndHolonomy (R := R) Y.vec Z.vec).1 w
      rw [add_lie, AddSubgroupClass.coe_sub, show (⁅X.hol, Z.hol⁆ + ⁅Y.hol, Z.hol⁆).1 =
        ⁅X.hol, Z.hol⁆.1 + ⁅Y.hol, Z.hol⁆.1 from rfl]
      simp only [AddSubgroupClass.coe_sub, LinearMap.sub_apply, LinearMap.add_apply,
        coe_curvEndHolonomy_apply, map_add]
      abel
    · change (X.hol.1 Z.vec + Y.hol.1 Z.vec) - Z.hol.1 (X.vec + Y.vec) -
        torsion (R := R) (X.vec + Y.vec) Z.vec =
        (X.hol.1 Z.vec - Z.hol.1 X.vec - torsion (R := R) X.vec Z.vec) +
          (Y.hol.1 Z.vec - Z.hol.1 Y.vec - torsion (R := R) Y.vec Z.vec)
      simp only [map_add, LinearMap.add_apply]
      abel
  lie_add X Y Z := by
    apply EnvelopingLie.ext
    · apply Subtype.ext; ext w
      change (⁅X.hol, Y.hol + Z.hol⁆ - curvEndHolonomy (R := R) X.vec (Y.vec + Z.vec)).1 w =
        (⁅X.hol, Y.hol⁆ - curvEndHolonomy (R := R) X.vec Y.vec).1 w +
          (⁅X.hol, Z.hol⁆ - curvEndHolonomy (R := R) X.vec Z.vec).1 w
      rw [lie_add, AddSubgroupClass.coe_sub, show (⁅X.hol, Y.hol⁆ + ⁅X.hol, Z.hol⁆).1 =
        ⁅X.hol, Y.hol⁆.1 + ⁅X.hol, Z.hol⁆.1 from rfl]
      simp only [AddSubgroupClass.coe_sub, LinearMap.sub_apply, LinearMap.add_apply,
        coe_curvEndHolonomy_apply, map_add]
      abel
    · change X.hol.1 (Y.vec + Z.vec) - (Y.hol.1 X.vec + Z.hol.1 X.vec) -
        torsion (R := R) X.vec (Y.vec + Z.vec) =
        (X.hol.1 Y.vec - Y.hol.1 X.vec - torsion (R := R) X.vec Y.vec) +
          (X.hol.1 Z.vec - Z.hol.1 X.vec - torsion (R := R) X.vec Z.vec)
      simp only [map_add]
      abel
  lie_self X := by
    apply EnvelopingLie.ext
    · apply Subtype.ext; ext w
      change (⁅X.hol, X.hol⁆ - curvEndHolonomy (R := R) X.vec X.vec).1 w = 0
      rw [lie_self]
      simp only [AddSubgroupClass.coe_sub, LinearMap.sub_apply, ZeroMemClass.coe_zero,
        LinearMap.zero_apply, coe_curvEndHolonomy_apply, curvature_self (R := R), sub_self]
    · change X.hol.1 X.vec - X.hol.1 X.vec - torsion (R := R) X.vec X.vec = 0
      simp only [torsion_self (R := R), sub_self]
  leibniz_lie X Y Z := by
    have hlieneg : ∀ A B : EnvelopingLie R E, ⁅A, -B⁆ = -⁅A, B⁆ := fun A B ↦ by
      rw [envelopingLie_bracket_skew A (-B), envelopingLie_bracket_neg_left,
        envelopingLie_bracket_skew B A, neg_neg]
    have hc := cyclic_enveloping_bracket_eq_zero X Y Z
    rw [envelopingLie_bracket_skew ⁅Y, Z⁆ X, envelopingLie_bracket_skew ⁅Z, X⁆ Y,
      envelopingLie_bracket_skew Z X, hlieneg Y ⁅X, Z⁆, neg_neg] at hc
    exact eq_add_of_sub_eq (eq_of_sub_eq_zero (by rw [← neg_zero, ← hc]; abel))

/-- `EnvelopingLie R E` forms a `LieAlgebra R` under Yamaguti's bracket. -/
instance instLieAlgebraEnvelopingLie : LieAlgebra R (EnvelopingLie R E) where
  smul c X := EnvelopingLie.mk (c • X.hol) (c • X.vec)
  one_smul X := EnvelopingLie.ext (one_smul _ _) (one_smul _ _)
  mul_smul c d X := EnvelopingLie.ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero c := EnvelopingLie.ext (smul_zero _) (smul_zero _)
  smul_add c X Y := EnvelopingLie.ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul c d X := EnvelopingLie.ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul X := EnvelopingLie.ext (zero_smul _ _) (zero_smul _ _)
  lie_smul c X Y := by
    apply EnvelopingLie.ext
    · apply Subtype.ext; ext w
      change (⁅X.hol, c • Y.hol⁆ - curvEndHolonomy (R := R) X.vec (c • Y.vec)).1 w =
        c • (⁅X.hol, Y.hol⁆ - curvEndHolonomy (R := R) X.vec Y.vec).1 w
      rw [lie_smul]
      simp only [AddSubgroupClass.coe_sub, SetLike.val_smul, LinearMap.sub_apply,
        LinearMap.smul_apply, coe_curvEndHolonomy_apply, map_smul, smul_sub]
    · change X.hol.1 (c • Y.vec) - c • Y.hol.1 X.vec - torsion (R := R) X.vec (c • Y.vec) =
        c • (X.hol.1 Y.vec - Y.hol.1 X.vec - torsion (R := R) X.vec Y.vec)
      simp only [map_smul, smul_sub]

@[simp] theorem EnvelopingLie.smul_hol (c : R) (X : EnvelopingLie R E) :
    (c • X).hol = c • X.hol := rfl

@[simp] theorem EnvelopingLie.smul_vec (c : R) (X : EnvelopingLie R E) :
    (c • X).vec = c • X.vec := rfl

variable (R E) in
/-- The holonomy Lie subalgebra `envelopingHolonomy R E × 0` inside `EnvelopingLie R E`. -/
@[expose] def envelopingHolonomySubalgebra : LieSubalgebra R (EnvelopingLie R E) where
  carrier := { X : EnvelopingLie R E | X.vec = 0 }
  zero_mem' := rfl
  add_mem' {X Y} hX hY := by
    change (X + Y).vec = 0
    rw [EnvelopingLie.add_vec, show X.vec = 0 from hX, show Y.vec = 0 from hY, add_zero]
  smul_mem' c {X} hX := by
    change (c • X).vec = 0
    rw [EnvelopingLie.smul_vec, show X.vec = 0 from hX, smul_zero]
  lie_mem' {X Y} hX hY := by
    change ⁅X, Y⁆.vec = 0
    rw [envelopingLie_vec_bracket, show X.vec = 0 from hX, show Y.vec = 0 from hY,
      map_zero, map_zero, torsion_self, sub_zero, sub_zero]

@[simp, grind =] theorem mem_envelopingHolonomySubalgebra_iff {X : EnvelopingLie R E} :
    X ∈ envelopingHolonomySubalgebra R E ↔ X.vec = 0 := Iff.rfl

variable (R E) in
/-- The canonical reductive complement submodule `0 × E` inside `EnvelopingLie R E`. -/
@[expose] def envelopingComplement : Submodule R (EnvelopingLie R E) where
  carrier := { X : EnvelopingLie R E | X.hol = 0 }
  zero_mem' := rfl
  add_mem' {X Y} hX hY := by
    change (X + Y).hol = 0
    rw [EnvelopingLie.add_hol, show X.hol = 0 from hX, show Y.hol = 0 from hY, add_zero]
  smul_mem' c {X} hX := by
    change (c • X).hol = 0
    rw [EnvelopingLie.smul_hol, show X.hol = 0 from hX, smul_zero]

@[simp, grind =] theorem mem_envelopingComplement_iff {X : EnvelopingLie R E} :
    X ∈ envelopingComplement R E ↔ X.hol = 0 := Iff.rfl

variable (R E) in
/-- `(envelopingHolonomySubalgebra R E, envelopingComplement R E)` is a reductive decomposition
of `EnvelopingLie R E`. -/
theorem isReductiveDecomposition_enveloping :
    _root_.LieAlgebra.IsReductiveDecomposition
      (envelopingHolonomySubalgebra R E) (envelopingComplement R E) := by
  refine ⟨⟨Submodule.disjoint_def.mpr fun X hXH hXP ↦ EnvelopingLie.ext hXP hXH,
    codisjoint_iff.mpr <| eq_top_iff.mpr fun X _ ↦ Submodule.mem_sup.mpr
      ⟨EnvelopingLie.mk X.hol 0, rfl, EnvelopingLie.mk 0 X.vec, rfl,
        EnvelopingLie.ext (add_zero _) (zero_add _)⟩⟩, ?_⟩
  intro X hX Y hY
  rw [mem_envelopingHolonomySubalgebra_iff] at hX
  rw [mem_envelopingComplement_iff] at hY ⊢
  simp [hX, hY]

private lemma envelopingLie_split (X : EnvelopingLie R E) :
    X = EnvelopingLie.mk X.hol 0 + EnvelopingLie.mk 0 X.vec :=
  EnvelopingLie.ext (add_zero _).symm (zero_add _).symm

private lemma projLeft_enveloping (X : EnvelopingLie R E) :
    (((isReductiveDecomposition_enveloping R E).projLeft X :
      envelopingHolonomySubalgebra R E) : EnvelopingLie R E) = EnvelopingLie.mk X.hol 0 := by
  conv_lhs => rw [envelopingLie_split X]
  rw [map_add, Submodule.coe_add,
    (isReductiveDecomposition_enveloping R E).projLeft_apply_of_mem_left
      (mem_envelopingHolonomySubalgebra_iff.mpr rfl),
    (isReductiveDecomposition_enveloping R E).projLeft_apply_of_mem_right
      (mem_envelopingComplement_iff.mpr rfl),
    ZeroMemClass.coe_zero, add_zero]

private lemma projRight_enveloping (X : EnvelopingLie R E) :
    (((isReductiveDecomposition_enveloping R E).projRight X :
      envelopingComplement R E) : EnvelopingLie R E) = EnvelopingLie.mk 0 X.vec := by
  conv_lhs => rw [envelopingLie_split X]
  rw [map_add, Submodule.coe_add,
    (isReductiveDecomposition_enveloping R E).projRight_apply_of_mem_left
      (mem_envelopingHolonomySubalgebra_iff.mpr rfl),
    (isReductiveDecomposition_enveloping R E).projRight_apply_of_mem_right
      (mem_envelopingComplement_iff.mpr rfl),
    ZeroMemClass.coe_zero, zero_add]

/-- If `E` is an abelian Lie–Yamaguti algebra (`torsion = 0` and `curvature = 0`), then its
enveloping Lie algebra `EnvelopingLie R E` is Lie-abelian. -/
theorem isLieAbelian_envelopingLie_of_isAbelian (h : IsAbelian R E) :
    IsLieAbelian (EnvelopingLie R E) := by
  rcases h with ⟨hT, hK⟩
  have hhol : ∀ ξ : envelopingHolonomy R E, ξ = 0 := by
    intro ξ
    induction ξ using envelopingHolonomy_induction with
    | neg_curv x y =>
      apply Subtype.ext; ext z
      simp [curvEnd_apply, hK]
    | zero => rfl
    | add _ _ ih₁ ih₂ => rw [ih₁, ih₂, add_zero]
    | smul c _ ih => rw [ih, smul_zero]
  refine ⟨fun X Y ↦ ?_⟩
  apply EnvelopingLie.ext
  · simp only [envelopingLie_hol_bracket, hhol X.hol, hhol Y.hol, lie_zero, zero_sub]
    apply Subtype.ext; ext z
    simp [hK]
  · simp [hhol X.hol, hhol Y.hol, hT]
end EnvelopingAlgebra

section EnvelopingEquiv
variable (R : Type u) (E : Type v) [CommRing R] [AddCommGroup E] [Module R E]
  [LieYamagutiAlgebra R E]

/-- Canonical `LieYamagutiEquiv` identifying `envelopingComplement R E` (equipped with the
induced Nomizu–Yamaguti reductive decomposition structure) with `E`. -/
noncomputable def envelopingComplementEquiv :
    @LieYamagutiEquiv R (envelopingComplement R E) E _ _ _
      (LieAlgebra.IsReductiveDecomposition.lieYamagutiAlgebra
        (isReductiveDecomposition_enveloping R E)) _ _ _ :=
  let _ := LieAlgebra.IsReductiveDecomposition.lieYamagutiAlgebra
    (isReductiveDecomposition_enveloping R E)
  LieYamagutiEquiv.mkOfTorsionCurvature
    { toFun := fun p ↦ p.1.vec
      invFun := fun v ↦ ⟨EnvelopingLie.mk 0 v, rfl⟩
      left_inv := fun p ↦ Subtype.ext (EnvelopingLie.ext p.2.symm rfl)
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (fun p q ↦ by
      let h := isReductiveDecomposition_enveloping R E
      have hp : p.1.hol = 0 := p.2
      have hq : q.1.hol = 0 := q.2
      have ht := congrArg EnvelopingLie.vec
        (LieAlgebra.IsReductiveDecomposition.coe_torsion_lieYamagutiAlgebra_apply h p q)
      rw [projRight_enveloping, envelopingLie_vec_bracket] at ht
      change ((@torsion R (envelopingComplement R E) _ _ _
        (LieAlgebra.IsReductiveDecomposition.lieYamagutiAlgebra h) p q :
          envelopingComplement R E) : EnvelopingLie R E).vec =
        -(p.1.hol.1 q.1.vec - q.1.hol.1 p.1.vec - torsion (R := R) p.1.vec q.1.vec) at ht
      simp only [hp, hq, ZeroMemClass.coe_zero, LinearMap.zero_apply, sub_self,
        zero_sub, neg_neg] at ht
      exact ht)
    (fun p q r ↦ by
      let h := isReductiveDecomposition_enveloping R E
      have hp : p.1.hol = 0 := p.2
      have hq : q.1.hol = 0 := q.2
      have hr : r.1.hol = 0 := r.2
      have hk := congrArg EnvelopingLie.vec
        (LieAlgebra.IsReductiveDecomposition.coe_curvature_lieYamagutiAlgebra_apply h p q r)
      rw [projLeft_enveloping, envelopingLie_hol_bracket] at hk
      change ((@curvature R (envelopingComplement R E) _ _ _
        (LieAlgebra.IsReductiveDecomposition.lieYamagutiAlgebra h) p q r :
          envelopingComplement R E) : EnvelopingLie R E).vec =
        -(((⁅p.1.hol, q.1.hol⁆ - curvEndHolonomy (R := R) p.1.vec q.1.vec).1 r.1.vec -
          r.1.hol.1 0 - torsion (R := R) 0 r.1.vec)) at hk
      simp only [hp, hq, hr, lie_zero, zero_sub, NegMemClass.coe_neg, LinearMap.neg_apply,
        coe_curvEndHolonomy_apply, ZeroMemClass.coe_zero, LinearMap.zero_apply, sub_zero,
        map_zero, neg_neg] at hk
      exact hk)

@[simp, grind =] theorem envelopingComplementEquiv_apply (p : envelopingComplement R E) :
    envelopingComplementEquiv R E p = p.1.vec := by
  dsimp [envelopingComplementEquiv]; rfl

@[simp, grind =] theorem envelopingComplementEquiv_symm_apply (v : E) :
    (@LieYamagutiEquiv.symm R (envelopingComplement R E) E _ _ _
      (LieAlgebra.IsReductiveDecomposition.lieYamagutiAlgebra
        (isReductiveDecomposition_enveloping R E)) _ _ _
      (envelopingComplementEquiv R E)) v = ⟨EnvelopingLie.mk 0 v, rfl⟩ := by
  dsimp [envelopingComplementEquiv]; rfl
end EnvelopingEquiv
end LieYamagutiAlgebra

/-! ### 3. Functoriality on surjective Lie–Yamaguti homomorphisms -/

namespace LieYamagutiHom
section EnvelopingFunctoriality
open PaperLib.LieYamagutiAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type u} {E₁ : Type v₁} {E₂ : Type v₂} {E₃ : Type v₃} [CommRing R]
  [AddCommGroup E₁] [Module R E₁] [AddCommGroup E₂] [Module R E₂] [AddCommGroup E₃] [Module R E₃]
  [LieYamagutiAlgebra R E₁] [LieYamagutiAlgebra R E₂] [LieYamagutiAlgebra R E₃]

private lemma holonomy_maps_ker {ψ : LieYamagutiHom R E₁ E₂}
    (ξ : envelopingHolonomy R E₁) {u : E₁} (hu : u ∈ LinearMap.ker (ψ : E₁ →ₗ[R] E₂)) :
    ξ.1 u ∈ LinearMap.ker (ψ : E₁ →ₗ[R] E₂) := by
  induction ξ using envelopingHolonomy_induction with
  | neg_curv x y =>
    rw [LinearMap.mem_ker] at hu ⊢
    change ψ (-(curvEnd (R := R) x y u)) = 0
    simp [curvEnd_apply, show ψ u = 0 from hu]
  | zero => exact (LinearMap.ker (ψ : E₁ →ₗ[R] E₂)).zero_mem
  | add _ _ ih₁ ih₂ => exact (LinearMap.ker (ψ : E₁ →ₗ[R] E₂)).add_mem ih₁ ih₂
  | smul c _ ih => exact (LinearMap.ker (ψ : E₁ →ₗ[R] E₂)).smul_mem c ih

private lemma surjInv_holonomy_eq {ψ : LieYamagutiHom R E₁ E₂}
    (hψ : Function.Surjective ψ) (ξ : envelopingHolonomy R E₁) (w₁ : E₁) :
    ψ (ξ.1 (Function.surjInv hψ (ψ w₁))) = ψ (ξ.1 w₁) := by
  have hd : Function.surjInv hψ (ψ w₁) - w₁ ∈ LinearMap.ker (ψ : E₁ →ₗ[R] E₂) := by
    rw [LinearMap.mem_ker]
    change ψ (Function.surjInv hψ (ψ w₁) - w₁) = 0
    rw [map_sub, Function.surjInv_eq hψ, sub_self]
  have hk : ψ (ξ.1 (Function.surjInv hψ (ψ w₁) - w₁)) = 0 :=
    LinearMap.mem_ker.mp (holonomy_maps_ker ξ hd)
  rw [map_sub, map_sub] at hk
  exact sub_eq_zero.mp hk

private noncomputable def holonomyDescEnd {ψ : LieYamagutiHom R E₁ E₂}
    (hψ : Function.Surjective ψ) (ξ : envelopingHolonomy R E₁) : Module.End R E₂ where
  toFun w₂ := ψ (ξ.1 (Function.surjInv hψ w₂))
  map_add' w₂ w₂' := by
    obtain ⟨w₁, rfl⟩ := hψ w₂
    obtain ⟨w₁', rfl⟩ := hψ w₂'
    rw [← map_add ψ, surjInv_holonomy_eq hψ ξ (w₁ + w₁'),
      surjInv_holonomy_eq hψ ξ w₁, surjInv_holonomy_eq hψ ξ w₁', map_add, map_add]
  map_smul' c w₂ := by
    obtain ⟨w₁, rfl⟩ := hψ w₂
    rw [RingHom.id_apply, ← map_smul ψ, surjInv_holonomy_eq hψ ξ (c • w₁),
      surjInv_holonomy_eq hψ ξ w₁, map_smul, map_smul]

private lemma holonomyDesc_mem {ψ : LieYamagutiHom R E₁ E₂}
    (hψ : Function.Surjective ψ) (ξ : envelopingHolonomy R E₁) :
    holonomyDescEnd hψ ξ ∈ envelopingHolonomy R E₂ := by
  induction ξ using envelopingHolonomy_induction with
  | neg_curv v₁ v₂ =>
    have heq : holonomyDescEnd hψ
        ⟨-curvEnd (R := R) v₁ v₂, neg_curvEnd_mem_envelopingHolonomy v₁ v₂⟩ =
        -curvEnd (R := R) (ψ v₁) (ψ v₂) := by
      ext w₂
      obtain ⟨w₁, rfl⟩ := hψ w₂
      have hs := surjInv_holonomy_eq hψ
        ⟨-curvEnd (R := R) v₁ v₂, neg_curvEnd_mem_envelopingHolonomy v₁ v₂⟩ w₁
      change ψ ((-curvEnd (R := R) v₁ v₂) (Function.surjInv hψ (ψ w₁))) =
        (-curvEnd (R := R) (ψ v₁) (ψ v₂)) (ψ w₁)
      rw [hs]
      simp [curvEnd_apply]
    rw [heq]
    exact neg_curvEnd_mem_envelopingHolonomy (ψ v₁) (ψ v₂)
  | zero =>
    have hz : holonomyDescEnd hψ 0 = 0 := by ext w₂; simp [holonomyDescEnd]
    rw [hz]; exact (envelopingHolonomy R E₂).zero_mem
  | add ξ₁ ξ₂ ih₁ ih₂ =>
    have hadd : holonomyDescEnd hψ (ξ₁ + ξ₂) =
        holonomyDescEnd hψ ξ₁ + holonomyDescEnd hψ ξ₂ := by
      ext w₂; simp [holonomyDescEnd]
    rw [hadd]; exact (envelopingHolonomy R E₂).add_mem ih₁ ih₂
  | smul c ξ ih =>
    have hsmul : holonomyDescEnd hψ (c • ξ) = c • holonomyDescEnd hψ ξ := by
      ext w₂; simp [holonomyDescEnd]
    rw [hsmul]; exact (envelopingHolonomy R E₂).smul_mem c ih

/-- Induced Lie algebra homomorphism `envelopingHolonomy R E₁ →ₗ⁅R⁆ envelopingHolonomy R E₂` on
enveloping holonomy subalgebras for a surjective Lie–Yamaguti homomorphism `ψ`. -/
noncomputable def envelopingHolonomyHom {ψ : LieYamagutiHom R E₁ E₂}
    (hψ : Function.Surjective ψ) :
    envelopingHolonomy R E₁ →ₗ⁅R⁆ envelopingHolonomy R E₂ :=
  { toFun := fun ξ ↦ ⟨holonomyDescEnd hψ ξ, holonomyDesc_mem hψ ξ⟩
    map_add' := fun _ _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ by simp [holonomyDescEnd]
    map_smul' := fun _ _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ by simp [holonomyDescEnd]
    map_lie' := fun {ξ η} ↦ by
      apply Subtype.ext; ext w₂
      obtain ⟨w₁, rfl⟩ := hψ w₂
      change holonomyDescEnd hψ ⁅ξ, η⁆ (ψ w₁) =
        (holonomyDescEnd hψ ξ * holonomyDescEnd hψ η -
          holonomyDescEnd hψ η * holonomyDescEnd hψ ξ) (ψ w₁)
      rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp]
      dsimp [holonomyDescEnd]
      rw [map_sub, surjInv_holonomy_eq hψ ξ (η.1 (Function.surjInv hψ (ψ w₁))),
        surjInv_holonomy_eq hψ η (ξ.1 (Function.surjInv hψ (ψ w₁)))] }

@[simp, grind =] theorem coe_envelopingHolonomyHom_apply_map {ψ : LieYamagutiHom R E₁ E₂}
    (hψ : Function.Surjective ψ) (ξ : envelopingHolonomy R E₁) (w₁ : E₁) :
    (envelopingHolonomyHom hψ ξ : Module.End R E₂) (ψ w₁) = ψ (ξ.1 w₁) := by
  dsimp [envelopingHolonomyHom]
  exact surjInv_holonomy_eq hψ ξ w₁

/-- Functorial Lie algebra homomorphism `EnvelopingLie R E₁ →ₗ⁅R⁆ EnvelopingLie R E₂` induced by a
surjective Lie–Yamaguti homomorphism `ψ : LieYamagutiHom R E₁ E₂`, sending `(0, v) ↦ (0, ψ v)` and
`(-curvEndHolonomy v₁ v₂, 0) ↦ (-curvEndHolonomy (ψ v₁) (ψ v₂), 0)`. -/
noncomputable def envelopingLieHom {ψ : LieYamagutiHom R E₁ E₂}
    (hψ : Function.Surjective ψ) : EnvelopingLie R E₁ →ₗ⁅R⁆ EnvelopingLie R E₂ :=
  { toFun := fun X ↦ EnvelopingLie.mk (envelopingHolonomyHom hψ X.hol) (ψ X.vec)
    map_add' := fun X Y ↦ EnvelopingLie.ext
      (by dsimp [EnvelopingLie.mk, EnvelopingLie.hol]; exact map_add _ X.hol Y.hol)
      (by dsimp [EnvelopingLie.mk, EnvelopingLie.vec]; exact map_add _ X.vec Y.vec)
    map_smul' := fun c X ↦ EnvelopingLie.ext
      (by dsimp [EnvelopingLie.mk, EnvelopingLie.hol]; exact map_smul _ c X.hol)
      (by dsimp [EnvelopingLie.mk, EnvelopingLie.vec]; exact map_smul _ c X.vec)
    map_lie' := fun {X Y} ↦ by
      refine EnvelopingLie.ext (Subtype.ext (LinearMap.ext fun w₂ ↦ ?_)) ?_
      · dsimp [EnvelopingLie.mk, EnvelopingLie.hol, EnvelopingLie.vec]
        obtain ⟨w₁, rfl⟩ := hψ w₂
        change (envelopingHolonomyHom hψ (⁅X.hol, Y.hol⁆ - curvEndHolonomy (R := R) X.vec Y.vec) :
          Module.End R E₂) (ψ w₁) =
          (⁅envelopingHolonomyHom hψ X.hol, envelopingHolonomyHom hψ Y.hol⁆ -
            curvEndHolonomy (R := R) (ψ X.vec) (ψ Y.vec) : Module.End R E₂) (ψ w₁)
        rw [map_sub, LieHom.map_lie]
        simp only [AddSubgroupClass.coe_sub, LieSubalgebra.coe_bracket,
          LieRing.of_associative_ring_bracket, LinearMap.sub_apply, mul_apply_eq_comp,
          coe_envelopingHolonomyHom_apply_map, coe_curvEndHolonomy, curvEnd_apply, map_curvature]
      · dsimp [EnvelopingLie.mk, EnvelopingLie.hol, EnvelopingLie.vec]
        change ψ (X.hol.1 Y.vec - Y.hol.1 X.vec - torsion (R := R) X.vec Y.vec) =
          (envelopingHolonomyHom hψ X.hol : Module.End R E₂) (ψ Y.vec) -
            (envelopingHolonomyHom hψ Y.hol : Module.End R E₂) (ψ X.vec) -
            torsion (R := R) (ψ X.vec) (ψ Y.vec)
        simp only [map_sub, map_torsion, coe_envelopingHolonomyHom_apply_map] }

@[simp] theorem envelopingLieHom_apply_hol {ψ : LieYamagutiHom R E₁ E₂}
    (hψ : Function.Surjective ψ) (X : EnvelopingLie R E₁) :
    (envelopingLieHom hψ X).hol = envelopingHolonomyHom hψ X.hol := by
  dsimp [envelopingLieHom]

@[simp] theorem envelopingLieHom_apply_vec {ψ : LieYamagutiHom R E₁ E₂}
    (hψ : Function.Surjective ψ) (X : EnvelopingLie R E₁) :
    (envelopingLieHom hψ X).vec = ψ X.vec := by
  dsimp [envelopingLieHom]

/-- `envelopingLieHom hψ` agrees with `ψ` on the complement `envelopingComplement R E₁`. -/
@[simp, grind =] theorem envelopingLieHom_apply_complement {ψ : LieYamagutiHom R E₁ E₂}
    (hψ : Function.Surjective ψ) (v : E₁) :
    envelopingLieHom hψ (EnvelopingLie.mk 0 v) = EnvelopingLie.mk 0 (ψ v) :=
  EnvelopingLie.ext ((envelopingLieHom_apply_hol hψ _).trans (map_zero _))
    (envelopingLieHom_apply_vec hψ _)

/-- `envelopingLieHom hψ` maps `(-curvEndHolonomy v₁ v₂, 0)` to
`(-curvEndHolonomy (ψ v₁) (ψ v₂), 0)`. -/
@[simp, grind =] theorem envelopingLieHom_apply_neg_curvEnd {ψ : LieYamagutiHom R E₁ E₂}
    (hψ : Function.Surjective ψ) (v₁ v₂ : E₁) :
    envelopingLieHom hψ (EnvelopingLie.mk (-curvEndHolonomy (R := R) v₁ v₂) 0) =
      EnvelopingLie.mk (-curvEndHolonomy (R := R) (ψ v₁) (ψ v₂)) 0 := by
  refine EnvelopingLie.ext (Subtype.ext (LinearMap.ext fun w₂ ↦ ?_))
    ((envelopingLieHom_apply_vec hψ _).trans (map_zero ψ))
  obtain ⟨w₁, rfl⟩ := hψ w₂
  rw [envelopingLieHom_apply_hol]
  change (envelopingHolonomyHom hψ (-curvEndHolonomy (R := R) v₁ v₂) : Module.End R E₂) (ψ w₁) =
    (-curvEnd (R := R) (ψ v₁) (ψ v₂)) (ψ w₁)
  rw [coe_envelopingHolonomyHom_apply_map]
  simp [curvEnd_apply]

/-- `envelopingLieHom hψ` maps `(curvEndHolonomy v₁ v₂, 0)` to
`(curvEndHolonomy (ψ v₁) (ψ v₂), 0)`. -/
@[simp, grind =] theorem envelopingLieHom_apply_curvEnd {ψ : LieYamagutiHom R E₁ E₂}
    (hψ : Function.Surjective ψ) (v₁ v₂ : E₁) :
    envelopingLieHom hψ (EnvelopingLie.mk (curvEndHolonomy (R := R) v₁ v₂) 0) =
      EnvelopingLie.mk (curvEndHolonomy (R := R) (ψ v₁) (ψ v₂)) 0 := by
  have h1 : EnvelopingLie.mk (-curvEndHolonomy (R := R) v₁ v₂) (0 : E₁) =
      -EnvelopingLie.mk (curvEndHolonomy (R := R) v₁ v₂) 0 :=
    EnvelopingLie.ext rfl neg_zero.symm
  have h2 : EnvelopingLie.mk (-curvEndHolonomy (R := R) (ψ v₁) (ψ v₂)) (0 : E₂) =
      -EnvelopingLie.mk (curvEndHolonomy (R := R) (ψ v₁) (ψ v₂)) 0 :=
    EnvelopingLie.ext rfl neg_zero.symm
  have h := envelopingLieHom_apply_neg_curvEnd hψ v₁ v₂
  rw [h1, h2, map_neg] at h
  exact neg_injective h

/-- `envelopingLieHom hψ` is surjective whenever `ψ` is surjective. -/
theorem envelopingLieHom_surjective {ψ : LieYamagutiHom R E₁ E₂}
    (hψ : Function.Surjective ψ) : Function.Surjective (envelopingLieHom hψ) := by
  have hhol : Function.Surjective (envelopingHolonomyHom hψ) := by
    intro ζ
    induction ζ using envelopingHolonomy_induction with
    | neg_curv y₁ y₂ =>
      obtain ⟨x₁, rfl⟩ := hψ y₁
      obtain ⟨x₂, rfl⟩ := hψ y₂
      exact ⟨-curvEndHolonomy (R := R) x₁ x₂,
        congrArg EnvelopingLie.hol (envelopingLieHom_apply_neg_curvEnd hψ x₁ x₂)⟩
    | zero => exact ⟨0, map_zero _⟩
    | add _ _ ih₁ ih₂ =>
      obtain ⟨ξ₁, rfl⟩ := ih₁
      obtain ⟨ξ₂, rfl⟩ := ih₂
      exact ⟨ξ₁ + ξ₂, map_add _ _ _⟩
    | smul c _ ih =>
      obtain ⟨ξ, rfl⟩ := ih
      exact ⟨c • ξ, map_smul _ _ _⟩
  intro Y
  obtain ⟨ξ, hξ⟩ := hhol Y.hol
  obtain ⟨w₁, hw₁⟩ := hψ Y.vec
  exact ⟨EnvelopingLie.mk ξ w₁,
    EnvelopingLie.ext ((envelopingLieHom_apply_hol hψ _).trans hξ)
      ((envelopingLieHom_apply_vec hψ _).trans hw₁)⟩

/-- `envelopingLieHom hψ` maps `envelopingHolonomySubalgebra R E₁` into
`envelopingHolonomySubalgebra R E₂`. -/
theorem envelopingLieHom_mem_holonomy {ψ : LieYamagutiHom R E₁ E₂}
    (hψ : Function.Surjective ψ) {X : EnvelopingLie R E₁}
    (hX : X ∈ envelopingHolonomySubalgebra R E₁) :
    envelopingLieHom hψ X ∈ envelopingHolonomySubalgebra R E₂ := by
  rw [mem_envelopingHolonomySubalgebra_iff] at hX ⊢
  rw [envelopingLieHom_apply_vec, hX, map_zero]

/-- `envelopingLieHom hψ` maps `envelopingComplement R E₁` into `envelopingComplement R E₂`. -/
theorem envelopingLieHom_mem_complement {ψ : LieYamagutiHom R E₁ E₂}
    (hψ : Function.Surjective ψ) {X : EnvelopingLie R E₁}
    (hX : X ∈ envelopingComplement R E₁) :
    envelopingLieHom hψ X ∈ envelopingComplement R E₂ := by
  rw [mem_envelopingComplement_iff] at hX ⊢
  rw [envelopingLieHom_apply_hol, hX, map_zero]

/-- `envelopingLieHom` sends the identity homomorphism to `LieHom.id`. -/
@[simp] theorem envelopingLieHom_id
    (hid : Function.Surjective (PaperLib.LieYamagutiHom.id : LieYamagutiHom R E₁ E₁) :=
      Function.surjective_id) :
    envelopingLieHom hid = LieHom.id := by
  refine LieHom.ext fun X ↦ EnvelopingLie.ext (Subtype.ext (LinearMap.ext fun w ↦ ?_))
    (envelopingLieHom_apply_vec hid X)
  rw [envelopingLieHom_apply_hol]
  exact coe_envelopingHolonomyHom_apply_map hid X.hol w

/-- `envelopingLieHom` preserves composition of surjective Lie–Yamaguti homomorphisms. -/
@[simp] theorem envelopingLieHom_comp {φ : LieYamagutiHom R E₂ E₃} {ψ : LieYamagutiHom R E₁ E₂}
    (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ)
    (hφψ : Function.Surjective (φ.comp ψ) := hφ.comp hψ) :
    envelopingLieHom hφψ = (envelopingLieHom hφ).comp (envelopingLieHom hψ) := by
  refine LieHom.ext fun X ↦ EnvelopingLie.ext (Subtype.ext (LinearMap.ext fun w₃ ↦ ?_)) rfl
  obtain ⟨w₁, rfl⟩ := hφψ w₃
  rw [envelopingLieHom_apply_hol, LieHom.comp_apply, envelopingLieHom_apply_hol,
    envelopingLieHom_apply_hol]
  change (envelopingHolonomyHom hφψ X.hol : Module.End R E₃) ((φ.comp ψ) w₁) =
    (envelopingHolonomyHom hφ (envelopingHolonomyHom hψ X.hol) : Module.End R E₃) (φ (ψ w₁))
  rw [coe_envelopingHolonomyHom_apply_map hφψ X.hol w₁,
    coe_envelopingHolonomyHom_apply_map hφ (envelopingHolonomyHom hψ X.hol) (ψ w₁),
    coe_envelopingHolonomyHom_apply_map hψ X.hol w₁]
  rfl

/-- Kernel characterization of `envelopingLieHom hψ`: an element `X : EnvelopingLie R E₁` lies in
`LieHom.ker (envelopingLieHom hψ)` if and only if `X.hol.1 v ∈ LinearMap.ker (ψ : E₁ →ₗ[R] E₂)` for
every `v : E₁` and `X.vec ∈ LinearMap.ker (ψ : E₁ →ₗ[R] E₂)`. -/
theorem envelopingLieHom_ker_characterization {ψ : LieYamagutiHom R E₁ E₂}
    (hψ : Function.Surjective ψ) (X : EnvelopingLie R E₁) :
    X ∈ LieHom.ker (envelopingLieHom hψ) ↔
      (∀ v : E₁, X.hol.1 v ∈ LinearMap.ker (ψ : E₁ →ₗ[R] E₂)) ∧
        X.vec ∈ LinearMap.ker (ψ : E₁ →ₗ[R] E₂) := by
  rw [LieHom.mem_ker]
  refine ⟨fun hX ↦ ⟨fun v ↦ ?_, ?_⟩, fun ⟨hX1, hX2⟩ ↦ ?_⟩
  · have h1 : (envelopingHolonomyHom hψ X.hol : Module.End R E₂) (ψ v) = 0 := by
      simpa using congrArg (fun Y : EnvelopingLie R E₂ ↦ Y.hol.1 (ψ v)) hX
    rw [coe_envelopingHolonomyHom_apply_map] at h1
    rwa [LinearMap.mem_ker]
  · have h2 : ψ X.vec = 0 := by simpa using congrArg EnvelopingLie.vec hX
    rwa [LinearMap.mem_ker]
  · refine EnvelopingLie.ext (Subtype.ext (LinearMap.ext fun w₂ ↦ ?_)) ?_
    · obtain ⟨v, rfl⟩ := hψ w₂
      rw [envelopingLieHom_apply_hol]
      change (envelopingHolonomyHom hψ X.hol : Module.End R E₂) (ψ v) = 0
      rw [coe_envelopingHolonomyHom_apply_map]
      exact LinearMap.mem_ker.mp (hX1 v)
    · rw [envelopingLieHom_apply_vec]
      change ψ X.vec = 0
      exact LinearMap.mem_ker.mp hX2

/-- `envelopingLieHom hψ` has trivial kernel if and only if `ψ` is bijective. -/
theorem envelopingLieHom_ker_eq_bot_iff {ψ : LieYamagutiHom R E₁ E₂}
    (hψ : Function.Surjective ψ) :
    LieHom.ker (envelopingLieHom hψ) = ⊥ ↔ Function.Bijective ψ := by
  refine ⟨fun hker ↦ ⟨fun x y hxy ↦ ?_, hψ⟩, fun ⟨hinj, _⟩ ↦ ?_⟩
  · have hmem : EnvelopingLie.mk 0 (x - y) ∈ LieHom.ker (envelopingLieHom hψ) := by
      rw [envelopingLieHom_ker_characterization hψ]
      refine ⟨fun _ ↦ by simp, ?_⟩
      rw [LinearMap.mem_ker]
      change ψ (EnvelopingLie.mk 0 (x - y)).vec = 0
      rw [EnvelopingLie.mk_vec, map_sub, hxy, sub_self]
    rw [hker, LieSubmodule.mem_bot] at hmem
    exact sub_eq_zero.mp (by simpa using congrArg EnvelopingLie.vec hmem)
  · rw [eq_bot_iff]
    intro X hX
    rw [envelopingLieHom_ker_characterization hψ] at hX
    rw [LieSubmodule.mem_bot]
    refine EnvelopingLie.ext (Subtype.ext (LinearMap.ext fun v ↦ ?_)) ?_
    · exact hinj (by simpa using LinearMap.mem_ker.mp (hX.1 v))
    · exact hinj (by simpa using LinearMap.mem_ker.mp hX.2)
end EnvelopingFunctoriality
end LieYamagutiHom

end PaperLib
