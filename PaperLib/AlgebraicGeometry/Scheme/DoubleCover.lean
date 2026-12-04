/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.Threefold.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Branched Quadratic Double Covers, Ruling Coverings, and Eichler Conic-Bundle Lifts

This module develops three explicit algebraic-geometric mechanisms over commutative rings and
fields, proved unconditionally under standard Lean axioms:

1. **Affine quadratic double covers, Galois sheet-swapping, and ramification--branch isomorphism**:
   For `f : R` in any `CommRing R`, we define `PaperLib.AlgebraicGeometry.doubleCoverPoly f`,
   `PaperLib.AlgebraicGeometry.doubleCoverAlgebra f := AdjoinRoot (doubleCoverPoly f)`,
   `PaperLib.AlgebraicGeometry.doubleCoverScheme f` with finite projection
   `PaperLib.AlgebraicGeometry.doubleCoverProj f`, the Galois involution
   `PaperLib.AlgebraicGeometry.doubleCoverInvolution f` and
   `PaperLib.AlgebraicGeometry.doubleCoverAutomorphism f`, and the closed immersions
   `PaperLib.AlgebraicGeometry.branchImmersion f` and
   `PaperLib.AlgebraicGeometry.ramificationImmersion f`, proving an unconditional rank-`2`
   `R`-basis `PaperLib.AlgebraicGeometry.doubleCoverBasis f`, the isomorphism
   `PaperLib.AlgebraicGeometry.ramificationBranchIso f`, smoothness of
   `doubleCoverScheme (MvPolynomial.X 0) ≅ affineThreeSpace K` over any field `K`, and
   nontriviality of the sheet-swapping automorphism whenever `(2 : R) ≠ 0` (in particular over
   `ℚ`).
2. **Ruling-fiber complements and general-position three-point coverings**:
   On Cartesian products `P₁ × P₂` and scheme fiber products `Limits.pullback f₁ f₂`, we
   characterize indexed coverings by ruling-fiber complements, prove that any three points with
   pairwise distinct first and second projections cover the product, and prove that no two points
   cover any product `P₁ × P₂` (with `3`-point positive and `2`-point negative specializations on
   `ℤ × ℤ`).
3. **Degenerating conic-bundle quadratic forms and Eichler orthogonal lifts**:
   Over any `CommRing K`, we define `PaperLib.AlgebraicGeometry.conicBundleQuadForm`
   (`q_t(x, y, z) = x y + t z^2`) and `PaperLib.AlgebraicGeometry.degenerateConicQuadForm`
   (`q_0(x, y, z) = x y`), construct the `K`-linear automorphisms
   `PaperLib.AlgebraicGeometry.degenerateConicAut`,
   `PaperLib.AlgebraicGeometry.eichlerTorusAut`,
   `PaperLib.AlgebraicGeometry.eichlerUnipotentOne`,
   `PaperLib.AlgebraicGeometry.eichlerUnipotentTwo`, and
   `PaperLib.AlgebraicGeometry.eichlerOrthogonalLift`, and prove explicit inverses, quadratic
   scaling, quadratic-form preservation, and specialization at `t = 0`.

## Main definitions

- `PaperLib.AlgebraicGeometry.doubleCoverPoly`, `PaperLib.AlgebraicGeometry.doubleCoverAlgebra`,
  `PaperLib.AlgebraicGeometry.doubleCoverScheme`, `PaperLib.AlgebraicGeometry.doubleCoverProj`,
  `PaperLib.AlgebraicGeometry.doubleCoverInvolution`,
  `PaperLib.AlgebraicGeometry.doubleCoverAutomorphism`,
  `PaperLib.AlgebraicGeometry.branchScheme`, `PaperLib.AlgebraicGeometry.branchImmersion`,
  `PaperLib.AlgebraicGeometry.ramificationIdeal`, `PaperLib.AlgebraicGeometry.ramificationAlgebra`,
  `PaperLib.AlgebraicGeometry.ramificationQuotientHom`,
  `PaperLib.AlgebraicGeometry.ramificationScheme`,
  `PaperLib.AlgebraicGeometry.ramificationImmersion`,
  `PaperLib.AlgebraicGeometry.doubleCoverBasis`,
  `PaperLib.AlgebraicGeometry.ramificationBranchAlgEquiv`,
  `PaperLib.AlgebraicGeometry.ramificationBranchIso`,
  `PaperLib.AlgebraicGeometry.hyperplaneDoubleCoverAlgEquiv`,
  `PaperLib.AlgebraicGeometry.hyperplaneDoubleCoverIsoAffineThreeSpace`.
- `PaperLib.AlgebraicGeometry.firstRulingLine`, `PaperLib.AlgebraicGeometry.secondRulingLine`,
  `PaperLib.AlgebraicGeometry.rulingComplement`,
  `PaperLib.AlgebraicGeometry.schemeFirstRulingLine`,
  `PaperLib.AlgebraicGeometry.schemeSecondRulingLine`,
  `PaperLib.AlgebraicGeometry.schemeRulingComplement`.
- `PaperLib.AlgebraicGeometry.conicBundleQuadForm`,
  `PaperLib.AlgebraicGeometry.degenerateConicQuadForm`,
  `PaperLib.AlgebraicGeometry.degenerateConicAut`,
  `PaperLib.AlgebraicGeometry.eichlerTorusAut`,
  `PaperLib.AlgebraicGeometry.eichlerUnipotentOne`,
  `PaperLib.AlgebraicGeometry.eichlerUnipotentTwo`,
  `PaperLib.AlgebraicGeometry.eichlerOrthogonalLift`.

## Main results

- `PaperLib.AlgebraicGeometry.monic_doubleCoverPoly`,
  `PaperLib.AlgebraicGeometry.natDegree_doubleCoverPoly`,
  `PaperLib.AlgebraicGeometry.degree_doubleCoverPoly`,
  `PaperLib.AlgebraicGeometry.root_sq_doubleCoverPoly`,
  `PaperLib.AlgebraicGeometry.finrank_doubleCoverAlgebra`,
  `PaperLib.AlgebraicGeometry.doubleCoverInvolution_trans_self`,
  `PaperLib.AlgebraicGeometry.doubleCoverAutomorphism_hom_comp_proj`,
  `PaperLib.AlgebraicGeometry.doubleCoverAutomorphism_hom_comp_self`,
  `PaperLib.AlgebraicGeometry.ramificationBranchIso_hom_comp_branchImmersion`,
  `PaperLib.AlgebraicGeometry.doubleCoverAutomorphism_hom_ne_id`,
  `PaperLib.AlgebraicGeometry.doubleCoverAutomorphism_hom_ne_id_rat`.
- `PaperLib.AlgebraicGeometry.iUnion_rulingComplement_eq_univ_iff`,
  `PaperLib.AlgebraicGeometry.rulingComplement_union_three_eq_univ`,
  `PaperLib.AlgebraicGeometry.schemeRulingComplement_union_three_eq_univ`,
  `PaperLib.AlgebraicGeometry.rulingComplement_union_two_ne_univ`,
  `PaperLib.AlgebraicGeometry.rulingComplement_union_three_int_eq_univ`,
  `PaperLib.AlgebraicGeometry.rulingComplement_union_two_int_ne_univ`.
- `PaperLib.AlgebraicGeometry.conicBundleQuadForm_eichlerOrthogonalLift`,
  `PaperLib.AlgebraicGeometry.eichlerOrthogonalLift_zero`.

## References

* [R. Hartshorne, *Algebraic Geometry*][har77] (1977), Graduate Texts in Mathematics 52,
  Springer-Verlag, New York-Heidelberg, Ch. II, Sections 2–4, ISBN 0-387-90244-9, MR463157.
* [R. Elman, N. Karpenko, and A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic
  Forms*][elman-karpenko-merkurjev-2008] (2008), AMS Colloquium Publications 56,
  doi:10.1090/coll/056, ISBN 978-0-8218-4329-1, MR2427530.
* M. Eichler, *Quadratische Formen und orthogonale Gruppen*, Die Grundlehren der mathematischen
  Wissenschaften 63, Springer-Verlag, Berlin, 1952.

## Tags

double cover, branch locus, ramification locus, ruling complement, conic bundle, Eichler lift
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial

universe u v

namespace PaperLib.AlgebraicGeometry

section QuadraticDoubleCover

variable {R : Type u} [CommRing R]

/-- The defining monic quadratic polynomial $w^2 - f \in R[w]$ of an affine quadratic double cover
over a commutative ring $R$. -/
@[expose] noncomputable def doubleCoverPoly (f : R) : R[X] := X ^ 2 - C f

/-- Definitional unfolding of `doubleCoverPoly f`. -/
theorem doubleCoverPoly_def (f : R) : doubleCoverPoly f = X ^ 2 - C f := rfl

/-- Unconditionally over every commutative ring $R$, $w^2 - f \in R[w]$ is monic. -/
theorem monic_doubleCoverPoly (f : R) : (doubleCoverPoly f).Monic :=
  monic_X_pow_sub_C f (by decide : 2 ≠ 0)

/-- Over a nontrivial commutative ring $R$, $w^2 - f \in R[w]$ has natural degree $2$. -/
@[simp, grind =] theorem natDegree_doubleCoverPoly [Nontrivial R] (f : R) :
    (doubleCoverPoly f).natDegree = 2 := natDegree_X_pow_sub_C (n := 2) f

/-- Over a nontrivial commutative ring $R$, $w^2 - f \in R[w]$ has degree $2$. -/
@[simp, grind =] theorem degree_doubleCoverPoly [Nontrivial R] (f : R) :
    (doubleCoverPoly f).degree = 2 := degree_X_pow_sub_C (by decide : 0 < 2) f

/-- The quadratic double-cover $R$-algebra $A_f := R[w] / (w^2 - f)$, modeled canonically via
`AdjoinRoot (doubleCoverPoly f)`. -/
noncomputable abbrev doubleCoverAlgebra (f : R) : Type u := AdjoinRoot (doubleCoverPoly f)

/-- The adjoined square root $[w] \in A_f$ satisfies $[w]^2 = [f]$. -/
@[simp, grind =] theorem root_sq_doubleCoverPoly (f : R) :
    AdjoinRoot.root (doubleCoverPoly f) ^ 2 = AdjoinRoot.of (doubleCoverPoly f) f := by
  have h := AdjoinRoot.eval₂_root (doubleCoverPoly f)
  rw [doubleCoverPoly_def, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h
  exact sub_eq_zero.mp h

/-- The affine quadratic double cover scheme $Y_f := \mathrm{Spec}(A_f)$ over $\mathrm{Spec}(R)$. -/
@[expose] noncomputable def doubleCoverScheme (f : R) : Scheme.{u} :=
  Spec (.of (doubleCoverAlgebra f))

/-- Definitional unfolding of `doubleCoverScheme f`. -/
theorem doubleCoverScheme_def (f : R) :
    doubleCoverScheme f = Spec (.of (doubleCoverAlgebra f)) := rfl

/-- Every affine quadratic double cover `doubleCoverScheme f` is an affine scheme. -/
instance instIsAffineDoubleCoverScheme (f : R) : IsAffine (doubleCoverScheme f) :=
  inferInstanceAs (IsAffine (Spec (.of (doubleCoverAlgebra f))))

/-- Canonical $\mathrm{Spec}(R)$-scheme structure on `doubleCoverScheme f`. -/
noncomputable instance instOverDoubleCoverScheme (f : R) :
    (doubleCoverScheme f).Over (Spec (.of R)) where
  hom := Spec.map (CommRingCat.ofHom (algebraMap R (doubleCoverAlgebra f)))

/-- The canonical projection morphism $\pi_f : Y_f \to \mathrm{Spec}(R)$ of the affine quadratic
double cover. -/
noncomputable def doubleCoverProj (f : R) : doubleCoverScheme f ⟶ Spec (.of R) :=
  doubleCoverScheme f ↘ Spec (.of R)

/-- Definitional unfolding of `doubleCoverProj f`. -/
theorem doubleCoverProj_def (f : R) :
    doubleCoverProj f = Spec.map (CommRingCat.ofHom (algebraMap R (doubleCoverAlgebra f))) := by rfl

/-- The structure morphism of `doubleCoverScheme f` over `Spec R` is `doubleCoverProj f`. -/
@[simp, grind =] theorem over_doubleCoverScheme (f : R) :
    (doubleCoverScheme f ↘ Spec (.of R)) = doubleCoverProj f := by rfl

private lemma eval₂_neg_root_doubleCoverPoly (f : R) :
    (doubleCoverPoly f).eval₂ (Algebra.ofId R (doubleCoverAlgebra f))
      (-AdjoinRoot.root (doubleCoverPoly f)) = 0 := by
  have h1 : (X ^ 2 - C f : R[X]).eval₂ (AdjoinRoot.of (doubleCoverPoly f))
      (-AdjoinRoot.root (doubleCoverPoly f)) =
    (X ^ 2 - C f : R[X]).eval₂ (AdjoinRoot.of (doubleCoverPoly f))
      (AdjoinRoot.root (doubleCoverPoly f)) := by
    simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, neg_sq]
  change (X ^ 2 - C f : R[X]).eval₂ (AdjoinRoot.of (doubleCoverPoly f))
    (-AdjoinRoot.root (doubleCoverPoly f)) = 0
  exact h1.trans (AdjoinRoot.eval₂_root (doubleCoverPoly f))

/-- The sheet-swapping $R$-algebra involution $\iota_f : A_f \simeqₐ[R] A_f$ sending $[w]$ to
$-[w]$. -/
noncomputable def doubleCoverInvolution (f : R) :
    doubleCoverAlgebra f ≃ₐ[R] doubleCoverAlgebra f :=
  AlgEquiv.ofAlgHom
    (AdjoinRoot.liftAlgHom (doubleCoverPoly f) (Algebra.ofId R (doubleCoverAlgebra f))
      (-AdjoinRoot.root (doubleCoverPoly f)) (eval₂_neg_root_doubleCoverPoly f))
    (AdjoinRoot.liftAlgHom (doubleCoverPoly f) (Algebra.ofId R (doubleCoverAlgebra f))
      (-AdjoinRoot.root (doubleCoverPoly f)) (eval₂_neg_root_doubleCoverPoly f))
    (AdjoinRoot.algHom_ext (by simp))
    (AdjoinRoot.algHom_ext (by simp))

/-- The sheet-swapping involution negates the adjoined square root $[w]$. -/
@[simp, grind =] theorem doubleCoverInvolution_root (f : R) :
    doubleCoverInvolution f (AdjoinRoot.root (doubleCoverPoly f)) =
      -AdjoinRoot.root (doubleCoverPoly f) := by simp [doubleCoverInvolution]

/-- The sheet-swapping involution fixes every scalar from the base ring $R$. -/
@[simp, grind =] theorem doubleCoverInvolution_of (f r : R) :
    doubleCoverInvolution f (AdjoinRoot.of (doubleCoverPoly f) r) =
      AdjoinRoot.of (doubleCoverPoly f) r := (doubleCoverInvolution f).commutes r

/-- The sheet-swapping involution is its own inverse. -/
@[simp, grind =] theorem doubleCoverInvolution_symm (f : R) :
    (doubleCoverInvolution f).symm = doubleCoverInvolution f := by ext; simp [doubleCoverInvolution]

/-- Applying `doubleCoverInvolution f` twice is the identity on `doubleCoverAlgebra f`. -/
@[simp, grind =] theorem doubleCoverInvolution_apply_apply (f : R) (x : doubleCoverAlgebra f) :
    doubleCoverInvolution f (doubleCoverInvolution f x) = x := by
  simpa only [doubleCoverInvolution_symm] using (doubleCoverInvolution f).symm_apply_apply x

/-- The sheet-swapping $R$-algebra automorphism $\iota_f$ is an involution:
$\iota_f \circ \iota_f = \mathrm{id}_{A_f}$. -/
@[simp, grind =] theorem doubleCoverInvolution_trans_self (f : R) :
    (doubleCoverInvolution f).trans (doubleCoverInvolution f) = AlgEquiv.refl := by
  ext x; exact doubleCoverInvolution_apply_apply f x

/-- The sheet-swapping scheme automorphism $\sigma_f := \mathrm{Spec}(\iota_f) : Y_f \cong Y_f$. -/
noncomputable def doubleCoverAutomorphism (f : R) :
    doubleCoverScheme f ≅ doubleCoverScheme f :=
  Scheme.Spec.mapIso (doubleCoverInvolution f).toCommRingCatIso.op

/-- Definitional unfolding of `doubleCoverAutomorphism f`. -/
theorem doubleCoverAutomorphism_def (f : R) :
    doubleCoverAutomorphism f = Scheme.Spec.mapIso (doubleCoverInvolution f).toCommRingCatIso.op :=
  by rfl

/-- The sheet-swapping scheme automorphism commutes with $\pi_f$: $\pi_f \circ \sigma_f = \pi_f$. -/
@[reassoc (attr := simp)] theorem doubleCoverAutomorphism_hom_comp_proj (f : R) :
    (doubleCoverAutomorphism f).hom ≫ doubleCoverProj f = doubleCoverProj f := by
  rw [doubleCoverAutomorphism_def, doubleCoverProj_def]
  change Spec.map (CommRingCat.ofHom (doubleCoverInvolution f).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (doubleCoverAlgebra f))) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1; ext r; exact (doubleCoverInvolution f).commutes r

/-- `doubleCoverAutomorphism f` is an automorphism over $\mathrm{Spec}(R)$. -/
instance instIsOverDoubleCoverAutomorphismHom (f : R) :
    (doubleCoverAutomorphism f).hom.IsOver (Spec (.of R)) where
  comp_over := doubleCoverAutomorphism_hom_comp_proj f

/-- The inverse of `doubleCoverAutomorphism f` equals its forward morphism. -/
@[simp, grind =] theorem doubleCoverAutomorphism_inv (f : R) :
    (doubleCoverAutomorphism f).inv = (doubleCoverAutomorphism f).hom := by
  rw [doubleCoverAutomorphism_def]
  change Spec.map (CommRingCat.ofHom (doubleCoverInvolution f).symm.toRingHom) =
    Spec.map (CommRingCat.ofHom (doubleCoverInvolution f).toRingHom)
  rw [doubleCoverInvolution_symm]

/-- The sheet-swapping scheme automorphism is involutive:
$\sigma_f \circ \sigma_f = \mathrm{id}_{Y_f}$. -/
@[reassoc (attr := simp)] theorem doubleCoverAutomorphism_hom_comp_self (f : R) :
    (doubleCoverAutomorphism f).hom ≫ (doubleCoverAutomorphism f).hom =
      𝟙 (doubleCoverScheme f) := by
  conv_lhs => rw [← doubleCoverAutomorphism_inv f]
  exact (doubleCoverAutomorphism f).inv_hom_id

/-- The branch closed subscheme $B_f := \mathrm{Spec}(R / (f))$ of $\mathrm{Spec}(R)$. -/
@[expose] noncomputable def branchScheme (f : R) : Scheme.{u} :=
  Spec (.of (R ⧸ Ideal.span {f}))

/-- Definitional unfolding of `branchScheme f`. -/
theorem branchScheme_def (f : R) : branchScheme f = Spec (.of (R ⧸ Ideal.span {f})) := rfl

/-- Every branch scheme `branchScheme f` is an affine scheme. -/
instance instIsAffineBranchScheme (f : R) : IsAffine (branchScheme f) :=
  inferInstanceAs (IsAffine (Spec (.of (R ⧸ Ideal.span {f}))))

/-- Canonical morphism $i_{B_f} : B_f \to \mathrm{Spec}(R)$ induced by
$R \twoheadrightarrow R / (f)$. -/
noncomputable def branchImmersion (f : R) : branchScheme f ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f})))

/-- Definitional unfolding of `branchImmersion f`. -/
theorem branchImmersion_def (f : R) :
    branchImmersion f = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f}))) := by
  rfl

/-- The ideal $(w, f) \trianglelefteq R[w]$ cutting out the ramification locus. -/
@[expose] noncomputable def ramificationIdeal (f : R) : Ideal R[X] := Ideal.span {X, C f}

/-- Definitional unfolding of `ramificationIdeal f`. -/
theorem ramificationIdeal_def (f : R) : ramificationIdeal f = Ideal.span {X, C f} := rfl

/-- The coordinate $R$-algebra $R[w] / (w, f)$ of the ramification closed subscheme. -/
noncomputable abbrev ramificationAlgebra (f : R) : Type u := R[X] ⧸ ramificationIdeal f

private lemma doubleCoverPoly_mem_ramificationIdeal (f : R) :
    doubleCoverPoly f ∈ ramificationIdeal f := by
  rw [doubleCoverPoly_def, ramificationIdeal_def, Ideal.mem_span_pair]
  exact ⟨X, -1, by ring⟩

/-- The surjective $R$-algebra quotient map $A_f \twoheadrightarrow R[w] / (w, f)$ defining the
ramification subscheme inside $Y_f$. -/
noncomputable def ramificationQuotientHom (f : R) :
    doubleCoverAlgebra f →ₐ[R] ramificationAlgebra f :=
  AdjoinRoot.liftAlgHom (doubleCoverPoly f)
    (Algebra.ofId R (ramificationAlgebra f))
    (Ideal.Quotient.mk (ramificationIdeal f) X)
    (by
      rw [Algebra.toRingHom_ofId]
      have hmap : algebraMap R (ramificationAlgebra f) =
          (Ideal.Quotient.mk (ramificationIdeal f)).comp C := rfl
      rw [hmap, ← hom_eval₂, eval₂_C_X]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (doubleCoverPoly_mem_ramificationIdeal f))

/-- Action of `ramificationQuotientHom f` on quotient classes in
`AdjoinRoot (doubleCoverPoly f)`. -/
@[simp, grind =] theorem ramificationQuotientHom_mk (f : R) (p : R[X]) :
    ramificationQuotientHom f (AdjoinRoot.mk (doubleCoverPoly f) p) =
      Ideal.Quotient.mk (ramificationIdeal f) p := by
  rw [ramificationQuotientHom, AdjoinRoot.liftAlgHom_mk, Algebra.toRingHom_ofId]
  have hmap : algebraMap R (ramificationAlgebra f) =
      (Ideal.Quotient.mk (ramificationIdeal f)).comp C := rfl
  rw [hmap, ← hom_eval₂, eval₂_C_X]

/-- The ramification quotient algebra homomorphism is surjective. -/
theorem ramificationQuotientHom_surjective (f : R) :
    Function.Surjective (ramificationQuotientHom f) := fun y ↦ by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨AdjoinRoot.mk (doubleCoverPoly f) p, ramificationQuotientHom_mk f p⟩

/-- The ramification closed subscheme $R_f := \mathrm{Spec}(R[w] / (w, f))$. -/
@[expose] noncomputable def ramificationScheme (f : R) : Scheme.{u} :=
  Spec (.of (ramificationAlgebra f))

/-- Definitional unfolding of `ramificationScheme f`. -/
theorem ramificationScheme_def (f : R) :
    ramificationScheme f = Spec (.of (ramificationAlgebra f)) := rfl

/-- Every ramification scheme `ramificationScheme f` is an affine scheme. -/
instance instIsAffineRamificationScheme (f : R) : IsAffine (ramificationScheme f) :=
  inferInstanceAs (IsAffine (Spec (.of (ramificationAlgebra f))))

/-- Canonical morphism $i_{R_f} : R_f \to Y_f$ induced by $A_f \twoheadrightarrow R[w] / (w, f)$. -/
noncomputable def ramificationImmersion (f : R) : ramificationScheme f ⟶ doubleCoverScheme f :=
  Spec.map (CommRingCat.ofHom (ramificationQuotientHom f).toRingHom)

/-- Definitional unfolding of `ramificationImmersion f`. -/
theorem ramificationImmersion_def (f : R) :
    ramificationImmersion f = Spec.map (CommRingCat.ofHom (ramificationQuotientHom f).toRingHom) :=
  by rfl

private noncomputable def doubleCoverEquivFun (f : R) :
    doubleCoverAlgebra f ≃ₗ[R] (Fin 2 → R) :=
  LinearEquiv.mk
    { toFun := fun x i ↦ (AdjoinRoot.modByMonicHom (monic_doubleCoverPoly f) x).coeff i
      map_add' := fun x y ↦ funext fun i ↦ by simp only [map_add, coeff_add, Pi.add_apply]
      map_smul' := fun r x ↦ funext fun i ↦ by
        simp only [map_smul, AddMonoidAlgebra.coeff_smul_apply, Pi.smul_apply, RingHom.id_apply] }
    (fun c ↦ AdjoinRoot.mk (doubleCoverPoly f) (C (c 0) + C (c 1) * X))
    (fun x ↦ by
      cases subsingleton_or_nontrivial R with
      | inl _ =>
        have : Subsingleton (doubleCoverAlgebra f) := Module.subsingleton R _
        exact Subsingleton.elim _ _
      | inr _ =>
        have hdeg : (doubleCoverPoly f).degree ≤ ((2 : ℕ) : WithBot ℕ) :=
          (degree_doubleCoverPoly f).le
        induction x using AdjoinRoot.induction_on with | ih p =>
        change AdjoinRoot.mk (doubleCoverPoly f)
            (C ((AdjoinRoot.modByMonicHom (monic_doubleCoverPoly f)
                (AdjoinRoot.mk (doubleCoverPoly f) p)).coeff 0) +
              C ((AdjoinRoot.modByMonicHom (monic_doubleCoverPoly f)
                (AdjoinRoot.mk (doubleCoverPoly f) p)).coeff 1) * X) =
          AdjoinRoot.mk (doubleCoverPoly f) p
        rw [AdjoinRoot.modByMonicHom_mk, eq_comm, AdjoinRoot.mk_eq_mk]
        have hsum : p %ₘ doubleCoverPoly f =
            C ((p %ₘ doubleCoverPoly f).coeff 0) + C ((p %ₘ doubleCoverPoly f).coeff 1) * X := by
          have h1 := sum_modByMonic_coeff (monic_doubleCoverPoly f) (n := 2) (p := p) hdeg
          rw [Fin.sum_univ_two] at h1
          simpa only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one,
            ← C_mul_X_pow_eq_monomial] using h1.symm
        rw [← hsum, modByMonic_eq_sub_mul_div, sub_sub_cancel]
        exact dvd_mul_right _ _)
    (fun c ↦ funext fun i ↦ by
      nontriviality R
      change (AdjoinRoot.modByMonicHom (monic_doubleCoverPoly f)
          (AdjoinRoot.mk (doubleCoverPoly f) (C (c 0) + C (c 1) * X))).coeff i = c i
      rw [AdjoinRoot.modByMonicHom_mk]
      have hlt : (C (c 0) + C (c 1) * X).degree < (doubleCoverPoly f).degree := by
        rw [degree_doubleCoverPoly f]
        refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
        · exact degree_C_le.trans_lt (by decide)
        · exact (degree_C_mul_X_le (c 1)).trans_lt (by decide)
      rw [(modByMonic_eq_self_iff (monic_doubleCoverPoly f)).mpr hlt]
      match i with
      | ⟨0, _⟩ => simp
      | ⟨1, _⟩ => simp)

/-- Unconditionally over every commutative ring $R$, the coordinate algebra $A_f = R[w] / (w^2 - f)$
admits an explicit rank-$2$ $R$-basis $(1, [w])$. -/
noncomputable def doubleCoverBasis (f : R) : Module.Basis (Fin 2) R (doubleCoverAlgebra f) :=
  Module.Basis.ofEquivFun (doubleCoverEquivFun f)

/-- The zeroth basis vector of `doubleCoverBasis f` is $1 \in A_f$. -/
@[simp, grind =] theorem doubleCoverBasis_zero (f : R) : doubleCoverBasis f 0 = 1 := by
  rw [doubleCoverBasis, Module.Basis.coe_ofEquivFun]
  change AdjoinRoot.mk (doubleCoverPoly f)
    (C ((Pi.single (M := fun _ : Fin 2 ↦ R) 0 1) 0) +
      C ((Pi.single (M := fun _ : Fin 2 ↦ R) 0 1) 1) * X) = 1
  simp

/-- The first basis vector of `doubleCoverBasis f` is the adjoined square root $[w] \in A_f$. -/
@[simp, grind =] theorem doubleCoverBasis_one (f : R) :
    doubleCoverBasis f 1 = AdjoinRoot.root (doubleCoverPoly f) := by
  rw [doubleCoverBasis, Module.Basis.coe_ofEquivFun]
  change AdjoinRoot.mk (doubleCoverPoly f)
    (C ((Pi.single (M := fun _ : Fin 2 ↦ R) 1 1) 0) +
      C ((Pi.single (M := fun _ : Fin 2 ↦ R) 1 1) 1) * X) = AdjoinRoot.root (doubleCoverPoly f)
  simp

/-- Coordinates of an element of `doubleCoverAlgebra f` with respect to `doubleCoverBasis f`. -/
@[simp] theorem doubleCoverBasis_repr_apply (f : R) (x : doubleCoverAlgebra f) (i : Fin 2) :
    (doubleCoverBasis f).repr x i =
      (AdjoinRoot.modByMonicHom (monic_doubleCoverPoly f) x).coeff i := by
  rw [doubleCoverBasis, Module.Basis.ofEquivFun_repr_apply]; rfl

/-- Unconditionally over every commutative ring $R$, $A_f$ is a free $R$-module. -/
instance instModuleFreeDoubleCoverAlgebra (f : R) : Module.Free R (doubleCoverAlgebra f) :=
  (monic_doubleCoverPoly f).free_adjoinRoot

/-- Unconditionally over every commutative ring $R$, $A_f$ is a finite $R$-module. -/
instance instModuleFiniteDoubleCoverAlgebra (f : R) : Module.Finite R (doubleCoverAlgebra f) :=
  (monic_doubleCoverPoly f).finite_adjoinRoot

/-- Over a nontrivial commutative ring $R$, $A_f$ has `Module.finrank` equal to $2$ over $R$. -/
theorem finrank_doubleCoverAlgebra [Nontrivial R] (f : R) :
    Module.finrank R (doubleCoverAlgebra f) = 2 := by
  rw [Module.finrank_eq_card_basis (doubleCoverBasis f), Fintype.card_fin]

/-- Unconditionally over every commutative ring $R$, the projection $\pi_f$ is a finite morphism. -/
instance instIsFiniteDoubleCoverProj (f : R) : IsFinite (doubleCoverProj f) := by
  change IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R (doubleCoverAlgebra f))))
  rw [IsFinite.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finite_algebraMap]
  exact inferInstance

/-- The branch inclusion $i_{B_f} : B_f \hookrightarrow \mathrm{Spec}(R)$ is a closed immersion. -/
instance instIsClosedImmersionBranchImmersion (f : R) :
    IsClosedImmersion (branchImmersion f) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

/-- The ramification inclusion $i_{R_f} : R_f \hookrightarrow Y_f$ is a closed immersion. -/
instance instIsClosedImmersionRamificationImmersion (f : R) :
    IsClosedImmersion (ramificationImmersion f) :=
  IsClosedImmersion.spec_of_surjective _ (ramificationQuotientHom_surjective f)

/-- Evaluation at $w = 0$ induces a canonical $R$-algebra isomorphism
$R[w] / (w, f) \simeqₐ[R] R / (f)$. -/
noncomputable def ramificationBranchAlgEquiv (f : R) :
    ramificationAlgebra f ≃ₐ[R] (R ⧸ Ideal.span {f}) :=
  AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ (ramificationIdeal f)
      ((Ideal.Quotient.mkₐ R (Ideal.span {f})).comp (aeval (0 : R)))
      (fun p hp ↦ by
        rw [ramificationIdeal_def, Ideal.mem_span_pair] at hp
        obtain ⟨a, b, rfl⟩ := hp
        simp only [AlgHom.comp_apply, map_add, map_mul, aeval_X, aeval_C, Algebra.algebraMap_self,
          RingHom.id_apply, mul_zero, zero_add, map_zero, Ideal.Quotient.mkₐ_eq_mk]
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f), mul_zero]))
    (Ideal.Quotient.liftₐ (Ideal.span {f})
      (Algebra.ofId R (ramificationAlgebra f))
      (fun r hr ↦ by
        rw [Ideal.mem_span_singleton] at hr
        obtain ⟨q, rfl⟩ := hr
        rw [map_mul, Algebra.ofId_apply]
        have hf : algebraMap R (ramificationAlgebra f) f = 0 := by
          change Ideal.Quotient.mk (ramificationIdeal f) (C f) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem, ramificationIdeal_def, Ideal.mem_span_pair]
          exact ⟨0, 1, by simp⟩
        rw [hf, zero_mul]))
    (Ideal.Quotient.algHom_ext R (Subsingleton.elim _ _))
    (Ideal.Quotient.algHom_ext R (Polynomial.algHom_ext <| by
      change Ideal.Quotient.mk (ramificationIdeal f) (C (aeval (0 : R) X)) =
        Ideal.Quotient.mk (ramificationIdeal f) X
      rw [aeval_X, map_zero, map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem,
        ramificationIdeal_def, Ideal.mem_span_pair]
      exact ⟨1, 0, by simp⟩))

/-- Forward action of `ramificationBranchAlgEquiv f` by evaluation at `0`. -/
@[simp, grind =] theorem ramificationBranchAlgEquiv_mk (f : R) (p : R[X]) :
    ramificationBranchAlgEquiv f (Ideal.Quotient.mk (ramificationIdeal f) p) =
      Ideal.Quotient.mk (Ideal.span {f}) (p.eval 0) := by
  have h : ramificationBranchAlgEquiv f (Ideal.Quotient.mk (ramificationIdeal f) p) =
      ((Ideal.Quotient.mkₐ R (Ideal.span {f})).comp (aeval (0 : R))) p := rfl
  rw [h, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, aeval_def, eval₂_at_zero,
    Algebra.algebraMap_self, RingHom.id_apply, coeff_zero_eq_eval_zero]

/-- Inverse action of `ramificationBranchAlgEquiv f` sending `[r]` to `[C r]`. -/
@[simp, grind =] theorem ramificationBranchAlgEquiv_symm_mk (f r : R) :
    (ramificationBranchAlgEquiv f).symm (Ideal.Quotient.mk (Ideal.span {f}) r) =
      Ideal.Quotient.mk (ramificationIdeal f) (C r) := by
  rw [ramificationBranchAlgEquiv]; rfl

/-- Canonical scheme isomorphism $\rho_f : R_f \cong B_f$ between the ramification subscheme and
the branch subscheme. -/
noncomputable def ramificationBranchIso (f : R) :
    ramificationScheme f ≅ branchScheme f :=
  Scheme.Spec.mapIso (ramificationBranchAlgEquiv f).symm.toCommRingCatIso.op

/-- Definitional unfolding of `ramificationBranchIso f`. -/
theorem ramificationBranchIso_def (f : R) :
    ramificationBranchIso f =
      Scheme.Spec.mapIso (ramificationBranchAlgEquiv f).symm.toCommRingCatIso.op := by rfl

/-- The ramification--branch scheme isomorphism commutes with $\pi_f$:
$i_{B_f} \circ \rho_f = \pi_f \circ i_{R_f}$. -/
@[reassoc (attr := simp)] theorem ramificationBranchIso_hom_comp_branchImmersion (f : R) :
    (ramificationBranchIso f).hom ≫ branchImmersion f =
      ramificationImmersion f ≫ doubleCoverProj f := by
  rw [ramificationBranchIso_def, branchImmersion_def, ramificationImmersion_def,
    doubleCoverProj_def]
  change Spec.map (CommRingCat.ofHom (ramificationBranchAlgEquiv f).symm.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f}))) =
    Spec.map (CommRingCat.ofHom (ramificationQuotientHom f).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (doubleCoverAlgebra f)))
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 1; ext r
  change (ramificationBranchAlgEquiv f).symm (Ideal.Quotient.mk (Ideal.span {f}) r) =
    ramificationQuotientHom f (AdjoinRoot.mk (doubleCoverPoly f) (C r))
  rw [ramificationBranchAlgEquiv_symm_mk, ramificationQuotientHom_mk]

/-- Over any commutative ring $R$ with $2 \neq 0$, the sheet-swapping $R$-algebra involution
$\iota_f$ is nontrivial. -/
theorem doubleCoverInvolution_ne_refl {f : R} (h2 : (2 : R) ≠ 0) :
    doubleCoverInvolution f ≠ AlgEquiv.refl := by
  intro h
  have hroot : doubleCoverInvolution f (AdjoinRoot.root (doubleCoverPoly f)) =
      AdjoinRoot.root (doubleCoverPoly f) := by
    rw [h]; rfl
  rw [doubleCoverInvolution_root] at hroot
  have hrepr := congrArg (fun z ↦ (doubleCoverBasis f).repr z 1) hroot
  rw [map_neg, Finsupp.coe_neg, Pi.neg_apply, ← doubleCoverBasis_one,
    Module.Basis.repr_self, Finsupp.single_eq_same] at hrepr
  apply h2
  calc (2 : R) = 1 + 1 := one_add_one_eq_two.symm
    _ = (-1 : R) + 1 := by rw [hrepr]
    _ = 0 := neg_add_cancel 1

/-- Over any commutative ring $R$ with $2 \neq 0$, the sheet-swapping scheme morphism $\sigma_f$
is not the identity morphism. -/
theorem doubleCoverAutomorphism_hom_ne_id {f : R} (h2 : (2 : R) ≠ 0) :
    (doubleCoverAutomorphism f).hom ≠ 𝟙 (doubleCoverScheme f) := by
  intro h
  apply doubleCoverInvolution_ne_refl (f := f) h2
  have hmap : CommRingCat.ofHom (doubleCoverInvolution f).toRingHom =
      𝟙 (CommRingCat.of (doubleCoverAlgebra f)) := by
    apply _root_.AlgebraicGeometry.Spec.map_injective
    rw [Spec.map_id]
    exact h
  ext x
  exact congrArg (fun ψ : CommRingCat.of (doubleCoverAlgebra f) ⟶ _ ↦ ψ x) hmap

/-- Over any commutative ring $R$ with $2 \neq 0$, the sheet-swapping scheme automorphism
$\sigma_f$ is not `Iso.refl`. -/
theorem doubleCoverAutomorphism_ne_refl {f : R} (h2 : (2 : R) ≠ 0) :
    doubleCoverAutomorphism f ≠ Iso.refl (doubleCoverScheme f) := fun h ↦
  doubleCoverAutomorphism_hom_ne_id h2 (congrArg Iso.hom h)

end QuadraticDoubleCover

section SmoothHyperplaneDoubleCover

/-- Over any field $K$, the double-cover coordinate algebra of $K[X_0, X_1, X_2]$ branched along the
coordinate hyperplane $f = X_0$ is $K$-algebra isomorphic to $K[T_0, T_1, T_2]$ via
$(X_0, X_1, X_2, [w]) \mapsto (T_0^2, T_1, T_2, T_0)$. -/
noncomputable def hyperplaneDoubleCoverAlgEquiv (K : Type u) [Field K] :
    doubleCoverAlgebra (MvPolynomial.X 0 : MvPolynomial (Fin 3) K) ≃ₐ[K]
      MvPolynomial (Fin 3) K :=
  let p : (MvPolynomial (Fin 3) K)[X] :=
    doubleCoverPoly (MvPolynomial.X 0 : MvPolynomial (Fin 3) K)
  let fwd : AdjoinRoot p →ₐ[K] MvPolynomial (Fin 3) K :=
    AdjoinRoot.liftAlgHom p
      (MvPolynomial.aeval ![MvPolynomial.X 0 ^ 2, MvPolynomial.X 1, MvPolynomial.X 2])
      (MvPolynomial.X 0) (by simp [p, doubleCoverPoly_def])
  let bwd : MvPolynomial (Fin 3) K →ₐ[K] AdjoinRoot p :=
    MvPolynomial.aeval
      ![AdjoinRoot.root p, AdjoinRoot.of p (MvPolynomial.X 1), AdjoinRoot.of p (MvPolynomial.X 2)]
  AlgEquiv.ofAlgHom fwd bwd
    (by ext i; fin_cases i <;> simp [fwd, bwd])
    (AdjoinRoot.algHom_ext'
      (by
        ext i; fin_cases i
        · change bwd (fwd (AdjoinRoot.of p (MvPolynomial.X 0))) =
            AdjoinRoot.of p (MvPolynomial.X 0)
          simp only [fwd, bwd, AdjoinRoot.liftAlgHom_of, MvPolynomial.aeval_X,
            Matrix.cons_val_zero, map_pow]
          exact root_sq_doubleCoverPoly (MvPolynomial.X 0 : MvPolynomial (Fin 3) K)
        · change bwd (fwd (AdjoinRoot.of p (MvPolynomial.X 1))) =
            AdjoinRoot.of p (MvPolynomial.X 1)
          simp [fwd, bwd]
        · change bwd (fwd (AdjoinRoot.of p (MvPolynomial.X 2))) =
            AdjoinRoot.of p (MvPolynomial.X 2)
          simp [fwd, bwd])
      (by change bwd (fwd (AdjoinRoot.root p)) = AdjoinRoot.root p; simp [fwd, bwd]))

/-- `hyperplaneDoubleCoverAlgEquiv K` sends the adjoined square root $[w]$ to $X_0$. -/
@[simp, grind =] theorem hyperplaneDoubleCoverAlgEquiv_root (K : Type u) [Field K] :
    hyperplaneDoubleCoverAlgEquiv K
        (AdjoinRoot.root (doubleCoverPoly (MvPolynomial.X 0 : MvPolynomial (Fin 3) K))) =
      MvPolynomial.X 0 := by simp [hyperplaneDoubleCoverAlgEquiv]

/-- The inverse of `hyperplaneDoubleCoverAlgEquiv K` sends $X_0$ to $[w]$. -/
@[simp, grind =] theorem hyperplaneDoubleCoverAlgEquiv_symm_X_zero (K : Type u) [Field K] :
    (hyperplaneDoubleCoverAlgEquiv K).symm (MvPolynomial.X 0) =
      AdjoinRoot.root (doubleCoverPoly (MvPolynomial.X 0 : MvPolynomial (Fin 3) K)) := by
  simp [hyperplaneDoubleCoverAlgEquiv]

/-- The inverse of `hyperplaneDoubleCoverAlgEquiv K` sends $X_1$ to its scalar image. -/
@[simp, grind =] theorem hyperplaneDoubleCoverAlgEquiv_symm_X_one (K : Type u) [Field K] :
    (hyperplaneDoubleCoverAlgEquiv K).symm (MvPolynomial.X 1) =
      AdjoinRoot.of (doubleCoverPoly (MvPolynomial.X 0 : MvPolynomial (Fin 3) K))
        (MvPolynomial.X 1) := by simp [hyperplaneDoubleCoverAlgEquiv]

/-- The inverse of `hyperplaneDoubleCoverAlgEquiv K` sends $X_2$ to its scalar image. -/
@[simp, grind =] theorem hyperplaneDoubleCoverAlgEquiv_symm_X_two (K : Type u) [Field K] :
    (hyperplaneDoubleCoverAlgEquiv K).symm (MvPolynomial.X 2) =
      AdjoinRoot.of (doubleCoverPoly (MvPolynomial.X 0 : MvPolynomial (Fin 3) K))
        (MvPolynomial.X 2) := by simp [hyperplaneDoubleCoverAlgEquiv]

/-- Canonical $\mathrm{Spec}(K)$-scheme structure on the coordinate-hyperplane double cover
$Y_{X_0}$ over a field $K$. -/
noncomputable instance instOverSpecFieldHyperplaneDoubleCover (K : Type u) [Field K] :
    (doubleCoverScheme (MvPolynomial.X 0 : MvPolynomial (Fin 3) K)).Over (Spec (.of K)) where
  hom := Spec.map (CommRingCat.ofHom
    (algebraMap K (doubleCoverAlgebra (MvPolynomial.X 0 : MvPolynomial (Fin 3) K))))

/-- Explicit $K$-scheme isomorphism $Y_{X_0} \cong \mathbb{A}^3_K$ between the double cover of
$\mathbb{A}^3_K$ branched along $X_0 = 0$ and `affineThreeSpace K`. -/
noncomputable def hyperplaneDoubleCoverIsoAffineThreeSpace (K : Type u) [Field K] :
    doubleCoverScheme (MvPolynomial.X 0 : MvPolynomial (Fin 3) K) ≅ affineThreeSpace K :=
  (Scheme.Spec.mapIso
      ((hyperplaneDoubleCoverAlgEquiv K).trans
        (MvPolynomial.renameEquiv K Equiv.ulift.symm)).toCommRingCatIso.op).symm ≪≫
    (AffineSpace.SpecIso (ULift.{u} (Fin 3)) (.of K)).symm

/-- Definitional unfolding of `hyperplaneDoubleCoverIsoAffineThreeSpace K`. -/
theorem hyperplaneDoubleCoverIsoAffineThreeSpace_def (K : Type u) [Field K] :
    hyperplaneDoubleCoverIsoAffineThreeSpace K =
      (Scheme.Spec.mapIso
          ((hyperplaneDoubleCoverAlgEquiv K).trans
            (MvPolynomial.renameEquiv K Equiv.ulift.symm)).toCommRingCatIso.op).symm ≪≫
        (AffineSpace.SpecIso (ULift.{u} (Fin 3)) (.of K)).symm := by rfl

/-- `hyperplaneDoubleCoverIsoAffineThreeSpace K` is a morphism over $\mathrm{Spec}(K)$. -/
instance instIsOverHyperplaneDoubleCoverIsoHom (K : Type u) [Field K] :
    (hyperplaneDoubleCoverIsoAffineThreeSpace K).hom.IsOver (Spec (.of K)) where
  comp_over := by
    change (Spec.map (CommRingCat.ofHom
          ((hyperplaneDoubleCoverAlgEquiv K).trans
            (MvPolynomial.renameEquiv K Equiv.ulift.symm)).symm.toRingHom) ≫
        (AffineSpace.SpecIso (ULift.{u} (Fin 3)) (.of K)).inv) ≫
      (𝔸(ULift.{u} (Fin 3); Spec (.of K)) ↘ Spec (.of K)) =
      Spec.map (CommRingCat.ofHom
        (algebraMap K (doubleCoverAlgebra (MvPolynomial.X 0 : MvPolynomial (Fin 3) K))))
    rw [Category.assoc, AffineSpace.SpecIso_inv_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 1; ext c
    exact ((hyperplaneDoubleCoverAlgEquiv K).trans
      (MvPolynomial.renameEquiv K Equiv.ulift.symm)).symm.commutes c

/-- Over any field $K$, the hyperplane double cover $Y_{X_0}$ is a smooth algebraic threefold over
$K$. -/
instance instIsSmoothThreefoldOverHyperplaneDoubleCover (K : Type u) [Field K] :
    (doubleCoverScheme (MvPolynomial.X 0 : MvPolynomial (Fin 3) K)).IsSmoothThreefoldOver K :=
  (Scheme.isSmoothThreefoldOver_iff_of_iso K
    (hyperplaneDoubleCoverIsoAffineThreeSpace K)).mpr inferInstance

/-- Over $K = \mathbb{Q}$, the Galois sheet-swapping morphism $\sigma_{X_0}$ on $Y_{X_0}$ is not
the identity morphism. -/
theorem doubleCoverAutomorphism_hom_ne_id_rat :
    (doubleCoverAutomorphism (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ)).hom ≠
      𝟙 (doubleCoverScheme (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ)) :=
  doubleCoverAutomorphism_hom_ne_id fun h ↦ by
    have hq : (2 : ℚ) = 0 := by
      simpa only [map_ofNat, map_zero] using congrArg MvPolynomial.constantCoeff h
    norm_num at hq

/-- Over $K = \mathbb{Q}$, the Galois sheet-swapping automorphism $\sigma_{X_0}$ on $Y_{X_0}$ is not
`Iso.refl`. -/
theorem doubleCoverAutomorphism_ne_refl_rat :
    doubleCoverAutomorphism (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) ≠
      Iso.refl (doubleCoverScheme (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ)) :=
  doubleCoverAutomorphism_ne_refl fun h ↦ by
    have hq : (2 : ℚ) = 0 := by
      simpa only [map_ofNat, map_zero] using congrArg MvPolynomial.constantCoeff h
    norm_num at hq

end SmoothHyperplaneDoubleCover

section RulingCoverings

section ProductRulings

variable {P₁ : Type u} {P₂ : Type v}

/-- First ruling line $L_{1, p} = \{(x_1, x_2) \in P_1 \times P_2 \mid x_1 = p_1\}$ through $p$. -/
def firstRulingLine (p : P₁ × P₂) : Set (P₁ × P₂) := {q | q.1 = p.1}

/-- Definitional unfolding of `firstRulingLine p`. -/
theorem firstRulingLine_def (p : P₁ × P₂) : firstRulingLine p = {q | q.1 = p.1} := by rfl

/-- Membership characterization for `firstRulingLine p`. -/
@[simp, grind =]
theorem mem_firstRulingLine_iff {p q : P₁ × P₂} : q ∈ firstRulingLine p ↔ q.1 = p.1 := by rfl

/-- Second ruling line $L_{2, p} = \{(x_1, x_2) \in P_1 \times P_2 \mid x_2 = p_2\}$ through $p$. -/
def secondRulingLine (p : P₁ × P₂) : Set (P₁ × P₂) := {q | q.2 = p.2}

/-- Definitional unfolding of `secondRulingLine p`. -/
theorem secondRulingLine_def (p : P₁ × P₂) : secondRulingLine p = {q | q.2 = p.2} := by rfl

/-- Membership characterization for `secondRulingLine p`. -/
@[simp, grind =]
theorem mem_secondRulingLine_iff {p q : P₁ × P₂} : q ∈ secondRulingLine p ↔ q.2 = p.2 := by rfl

/-- Ruling-fiber complement $U_p := (P_1 \times P_2) \setminus (L_{1, p} \cup L_{2, p})$. -/
def rulingComplement (p : P₁ × P₂) : Set (P₁ × P₂) :=
  Set.univ \ (firstRulingLine p ∪ secondRulingLine p)

/-- Definitional unfolding of `rulingComplement p`. -/
theorem rulingComplement_def (p : P₁ × P₂) :
    rulingComplement p = Set.univ \ (firstRulingLine p ∪ secondRulingLine p) := by rfl

/-- Membership characterization for `rulingComplement p`. -/
@[grind =] theorem mem_rulingComplement_iff {p q : P₁ × P₂} :
    q ∈ rulingComplement p ↔ q.1 ≠ p.1 ∧ q.2 ≠ p.2 := by simp [rulingComplement_def, not_or]

/-- An indexed family $\{U_p\}_{p \in I}$ of ruling-fiber complements covers $P_1 \times P_2$ if and
only if every $q \in P_1 \times P_2$ admits $p \in I$ with $q_1 \neq p_1$ and $q_2 \neq p_2$. -/
theorem iUnion_rulingComplement_eq_univ_iff (I : Set (P₁ × P₂)) :
    (⋃ p ∈ I, rulingComplement p) = Set.univ ↔
      ∀ q : P₁ × P₂, ∃ p ∈ I, q.1 ≠ p.1 ∧ q.2 ≠ p.2 := by
  rw [Set.eq_univ_iff_forall]
  exact forall_congr' fun q ↦ by simp only [Set.mem_iUnion, exists_prop, mem_rulingComplement_iff]

/-- **Three-point general-position ruling covering on $P_1 \times P_2$.** Any three points
$p_1, p_2, p_3 \in P_1 \times P_2$ with pairwise distinct first projections and pairwise distinct
second projections satisfy $U_{p_1} \cup U_{p_2} \cup U_{p_3} = P_1 \times P_2$. -/
theorem rulingComplement_union_three_eq_univ {p₁ p₂ p₃ : P₁ × P₂}
    (h12_fst : p₁.1 ≠ p₂.1) (h13_fst : p₁.1 ≠ p₃.1) (h23_fst : p₂.1 ≠ p₃.1)
    (h12_snd : p₁.2 ≠ p₂.2) (h13_snd : p₁.2 ≠ p₃.2) (h23_snd : p₂.2 ≠ p₃.2) :
    rulingComplement p₁ ∪ rulingComplement p₂ ∪ rulingComplement p₃ = Set.univ := by
  ext ⟨x, y⟩
  simp only [Set.mem_union, mem_rulingComplement_iff, Set.mem_univ, iff_true]
  by_cases hx1 : x = p₁.1
  · subst hx1
    by_cases hy2 : y = p₂.2
    · subst hy2; exact Or.inr ⟨h13_fst, h23_snd⟩
    · exact Or.inl (Or.inr ⟨h12_fst, hy2⟩)
  · by_cases hy1 : y = p₁.2
    · subst hy1
      by_cases hx2 : x = p₂.1
      · subst hx2; exact Or.inr ⟨h23_fst, h13_snd⟩
      · exact Or.inl (Or.inr ⟨hx2, h12_snd⟩)
    · exact Or.inl (Or.inl ⟨hx1, hy1⟩)

/-- For any two points $p_1, p_2 \in P_1 \times P_2$, the crossing point $(p_1^{(1)}, p_2^{(2)})$
lies outside $U_{p_1} \cup U_{p_2}$, so $U_{p_1} \cup U_{p_2} \neq P_1 \times P_2$. -/
theorem rulingComplement_union_two_ne_univ (p₁ p₂ : P₁ × P₂) :
    rulingComplement p₁ ∪ rulingComplement p₂ ≠ Set.univ := by
  intro h
  have hmem : (p₁.1, p₂.2) ∈ rulingComplement p₁ ∪ rulingComplement p₂ := by
    rw [h]; exact Set.mem_univ _
  simp only [Set.mem_union, mem_rulingComplement_iff, ne_eq, not_true_eq_false, false_and,
    and_false, or_self] at hmem

end ProductRulings

section SchemePullbackRulings

variable {X₁ X₂ S : Scheme.{u}} (f₁ : X₁ ⟶ S) (f₂ : X₂ ⟶ S)

/-- First ruling locus $\{q \in X_1 \times_S X_2 \mid \mathrm{pr}_1(q) = \mathrm{pr}_1(p)\}$ on a
scheme fiber product. -/
def schemeFirstRulingLine (p : ↑(pullback f₁ f₂)) : Set ↑(pullback f₁ f₂) :=
  {q | pullback.fst f₁ f₂ q = pullback.fst f₁ f₂ p}

/-- Definitional unfolding of `schemeFirstRulingLine f₁ f₂ p`. -/
theorem schemeFirstRulingLine_def (p : ↑(pullback f₁ f₂)) :
    schemeFirstRulingLine f₁ f₂ p = {q | pullback.fst f₁ f₂ q = pullback.fst f₁ f₂ p} := by rfl

/-- Membership characterization for `schemeFirstRulingLine f₁ f₂ p`. -/
@[simp, grind =] theorem mem_schemeFirstRulingLine_iff {p q : ↑(pullback f₁ f₂)} :
    q ∈ schemeFirstRulingLine f₁ f₂ p ↔ pullback.fst f₁ f₂ q = pullback.fst f₁ f₂ p := by rfl

/-- Second ruling locus $\{q \in X_1 \times_S X_2 \mid \mathrm{pr}_2(q) = \mathrm{pr}_2(p)\}$ on a
scheme fiber product. -/
def schemeSecondRulingLine (p : ↑(pullback f₁ f₂)) : Set ↑(pullback f₁ f₂) :=
  {q | pullback.snd f₁ f₂ q = pullback.snd f₁ f₂ p}

/-- Definitional unfolding of `schemeSecondRulingLine f₁ f₂ p`. -/
theorem schemeSecondRulingLine_def (p : ↑(pullback f₁ f₂)) :
    schemeSecondRulingLine f₁ f₂ p = {q | pullback.snd f₁ f₂ q = pullback.snd f₁ f₂ p} := by rfl

/-- Membership characterization for `schemeSecondRulingLine f₁ f₂ p`. -/
@[simp, grind =] theorem mem_schemeSecondRulingLine_iff {p q : ↑(pullback f₁ f₂)} :
    q ∈ schemeSecondRulingLine f₁ f₂ p ↔ pullback.snd f₁ f₂ q = pullback.snd f₁ f₂ p := by rfl

/-- Ruling-fiber complement $(X_1 \times_S X_2) \setminus (L_{1, p} \cup L_{2, p})$ on a scheme
fiber product. -/
def schemeRulingComplement (p : ↑(pullback f₁ f₂)) : Set ↑(pullback f₁ f₂) :=
  Set.univ \ (schemeFirstRulingLine f₁ f₂ p ∪ schemeSecondRulingLine f₁ f₂ p)

/-- Definitional unfolding of `schemeRulingComplement f₁ f₂ p`. -/
theorem schemeRulingComplement_def (p : ↑(pullback f₁ f₂)) :
    schemeRulingComplement f₁ f₂ p =
      Set.univ \ (schemeFirstRulingLine f₁ f₂ p ∪ schemeSecondRulingLine f₁ f₂ p) := by rfl

/-- Membership characterization for `schemeRulingComplement f₁ f₂ p`. -/
@[grind =] theorem mem_schemeRulingComplement_iff {p q : ↑(pullback f₁ f₂)} :
    q ∈ schemeRulingComplement f₁ f₂ p ↔
      pullback.fst f₁ f₂ q ≠ pullback.fst f₁ f₂ p ∧
        pullback.snd f₁ f₂ q ≠ pullback.snd f₁ f₂ p := by
  simp [schemeRulingComplement_def, not_or]

/-- **Three-point general-position ruling covering on $X_1 \times_S X_2$.** Any three points of
$X_1 \times_S X_2$ with pairwise distinct first projections and pairwise distinct second projections
have ruling-fiber complements covering $X_1 \times_S X_2$. -/
theorem schemeRulingComplement_union_three_eq_univ {p₁ p₂ p₃ : ↑(pullback f₁ f₂)}
    (h12_fst : pullback.fst f₁ f₂ p₁ ≠ pullback.fst f₁ f₂ p₂)
    (h13_fst : pullback.fst f₁ f₂ p₁ ≠ pullback.fst f₁ f₂ p₃)
    (h23_fst : pullback.fst f₁ f₂ p₂ ≠ pullback.fst f₁ f₂ p₃)
    (h12_snd : pullback.snd f₁ f₂ p₁ ≠ pullback.snd f₁ f₂ p₂)
    (h13_snd : pullback.snd f₁ f₂ p₁ ≠ pullback.snd f₁ f₂ p₃)
    (h23_snd : pullback.snd f₁ f₂ p₂ ≠ pullback.snd f₁ f₂ p₃) :
    schemeRulingComplement f₁ f₂ p₁ ∪ schemeRulingComplement f₁ f₂ p₂ ∪
      schemeRulingComplement f₁ f₂ p₃ = Set.univ := by
  let pair : ↑(pullback f₁ f₂) → X₁ × X₂ := fun q ↦ (pullback.fst f₁ f₂ q, pullback.snd f₁ f₂ q)
  have hpre (p : ↑(pullback f₁ f₂)) :
      schemeRulingComplement f₁ f₂ p = pair ⁻¹' rulingComplement (pair p) := by
    ext q; simp [pair, mem_schemeRulingComplement_iff, mem_rulingComplement_iff]
  rw [hpre p₁, hpre p₂, hpre p₃, ← Set.preimage_union, ← Set.preimage_union,
    rulingComplement_union_three_eq_univ h12_fst h13_fst h23_fst h12_snd h13_snd h23_snd,
    Set.preimage_univ]

end SchemePullbackRulings

section RulingWitnesses

/-- Positive non-vacuity witness on $\mathbb{Z} \times \mathbb{Z}$: the three diagonal points
$(0, 0), (1, 1), (2, 2)$ have ruling-fiber complements covering $\mathbb{Z} \times \mathbb{Z}$. -/
theorem rulingComplement_union_three_int_eq_univ :
    rulingComplement ((0 : ℤ), (0 : ℤ)) ∪ rulingComplement ((1 : ℤ), (1 : ℤ)) ∪
      rulingComplement ((2 : ℤ), (2 : ℤ)) = Set.univ :=
  rulingComplement_union_three_eq_univ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- Sharpness / negative non-tautology witness on $\mathbb{Z} \times \mathbb{Z}$: no two points can
cover $\mathbb{Z} \times \mathbb{Z}$ by their ruling-fiber complements. -/
theorem rulingComplement_union_two_int_ne_univ (p₁ p₂ : ℤ × ℤ) :
    rulingComplement p₁ ∪ rulingComplement p₂ ≠ Set.univ :=
  rulingComplement_union_two_ne_univ p₁ p₂

end RulingWitnesses

end RulingCoverings

section EichlerConicBundle

variable {K : Type u} [CommRing K]

private lemma units_mul_inv_cancel_prod (u : Kˣ) (x y : K) :
    ((u : K) * x) * ((↑u⁻¹ : K) * y) = x * y := by
  rw [mul_mul_mul_comm, Units.mul_inv, one_mul]

/-- Degenerating conic-bundle quadratic form $q_t(x, y, z) = x y + t z^2$ on $K^3$. -/
def conicBundleQuadForm (t : K) (v : Fin 3 → K) : K := v 0 * v 1 + t * v 2 ^ 2

/-- Evaluation formula for `conicBundleQuadForm t v`. -/
@[grind =] theorem conicBundleQuadForm_apply (t : K) (v : Fin 3 → K) :
    conicBundleQuadForm t v = v 0 * v 1 + t * v 2 ^ 2 := by rfl

/-- Degenerate rank-$2$ conic quadratic form $q_0(x, y, z) = x y$ on $K^3$. -/
def degenerateConicQuadForm (v : Fin 3 → K) : K := v 0 * v 1

/-- Evaluation formula for `degenerateConicQuadForm v`. -/
@[grind =]
theorem degenerateConicQuadForm_apply (v : Fin 3 → K) : degenerateConicQuadForm v = v 0 * v 1 := by
  rfl

/-- At $t = 0$, `conicBundleQuadForm 0` coincides with `degenerateConicQuadForm`. -/
@[simp, grind =] theorem conicBundleQuadForm_zero (v : Fin 3 → K) :
    conicBundleQuadForm 0 v = degenerateConicQuadForm v := by
  simp [conicBundleQuadForm_apply, degenerateConicQuadForm_apply]

/-- Quadratic scaling law $q_0(c v) = c^2 q_0(v)$. -/
theorem degenerateConicQuadForm_smul (c : K) (v : Fin 3 → K) :
    degenerateConicQuadForm (c • v) = c ^ 2 * degenerateConicQuadForm v := by
  simp only [degenerateConicQuadForm_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Quadratic scaling law $q_t(c v) = c^2 q_t(v)$. -/
theorem conicBundleQuadForm_smul (t c : K) (v : Fin 3 → K) :
    conicBundleQuadForm t (c • v) = c ^ 2 * conicBundleQuadForm t v := by
  simp only [conicBundleQuadForm_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Unipotent-by-torus $K$-linear automorphism $\Phi_0(u, a, b)(x, y, z) =
(u x, u^{-1} y, a x + b y + z)$ of the degenerate conic $q_0(x, y, z) = x y$. -/
def degenerateConicAut (u : Kˣ) (a b : K) : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) where
  toFun v := ![(u : K) * v 0, (↑u⁻¹ : K) * v 1, a * v 0 + b * v 1 + v 2]
  map_add' v w := funext fun i ↦ by
    fin_cases i
    · exact mul_add (u : K) (v 0) (w 0)
    · exact mul_add (↑u⁻¹ : K) (v 1) (w 1)
    · change a * (v 0 + w 0) + b * (v 1 + w 1) + (v 2 + w 2) =
        (a * v 0 + b * v 1 + v 2) + (a * w 0 + b * w 1 + w 2); ring
  map_smul' r v := funext fun i ↦ by
    fin_cases i
    · change (u : K) * (r * v 0) = r * ((u : K) * v 0); ring
    · change (↑u⁻¹ : K) * (r * v 1) = r * ((↑u⁻¹ : K) * v 1); ring
    · change a * (r * v 0) + b * (r * v 1) + r * v 2 = r * (a * v 0 + b * v 1 + v 2); ring
  invFun v := ![(↑u⁻¹ : K) * v 0, (u : K) * v 1,
    -a * ((↑u⁻¹ : K) * v 0) - b * ((u : K) * v 1) + v 2]
  left_inv v := by
    have hu1 : (↑u⁻¹ : K) * ((u : K) * v 0) = v 0 := by rw [← mul_assoc, Units.inv_mul, one_mul]
    have hu2 : (u : K) * ((↑u⁻¹ : K) * v 1) = v 1 := by rw [← mul_assoc, Units.mul_inv, one_mul]
    ext i; fin_cases i
    · exact hu1
    · exact hu2
    · change -a * ((↑u⁻¹ : K) * ((u : K) * v 0)) - b * ((u : K) * ((↑u⁻¹ : K) * v 1)) +
        (a * v 0 + b * v 1 + v 2) = v 2
      rw [hu1, hu2]; ring
  right_inv v := by
    have hu1 : (u : K) * ((↑u⁻¹ : K) * v 0) = v 0 := by rw [← mul_assoc, Units.mul_inv, one_mul]
    have hu2 : (↑u⁻¹ : K) * ((u : K) * v 1) = v 1 := by rw [← mul_assoc, Units.inv_mul, one_mul]
    ext i; fin_cases i
    · exact hu1
    · exact hu2
    · change a * ((↑u⁻¹ : K) * v 0) + b * ((u : K) * v 1) +
        (-a * ((↑u⁻¹ : K) * v 0) - b * ((u : K) * v 1) + v 2) = v 2; ring

/-- Coordinate formula for `degenerateConicAut u a b v`. -/
theorem degenerateConicAut_apply (u : Kˣ) (a b : K) (v : Fin 3 → K) :
    degenerateConicAut u a b v = ![(u : K) * v 0, (↑u⁻¹ : K) * v 1, a * v 0 + b * v 1 + v 2] := by
  rfl

/-- Zeroth coordinate of `degenerateConicAut u a b v`. -/
@[simp, grind =] theorem degenerateConicAut_apply_zero (u : Kˣ) (a b : K) (v : Fin 3 → K) :
    degenerateConicAut u a b v 0 = (u : K) * v 0 := by rfl

/-- First coordinate of `degenerateConicAut u a b v`. -/
@[simp, grind =] theorem degenerateConicAut_apply_one (u : Kˣ) (a b : K) (v : Fin 3 → K) :
    degenerateConicAut u a b v 1 = (↑u⁻¹ : K) * v 1 := by rfl

/-- Second coordinate of `degenerateConicAut u a b v`. -/
@[simp, grind =] theorem degenerateConicAut_apply_two (u : Kˣ) (a b : K) (v : Fin 3 → K) :
    degenerateConicAut u a b v 2 = a * v 0 + b * v 1 + v 2 := by rfl

/-- Inverse formula for $\Phi_0(u, a, b)$:
$(x, y, z) \mapsto (u^{-1} x, u y, -a u^{-1} x - b u y + z)$. -/
@[grind =] theorem degenerateConicAut_symm_apply (u : Kˣ) (a b : K) (v : Fin 3 → K) :
    (degenerateConicAut u a b).symm v =
      ![(↑u⁻¹ : K) * v 0, (u : K) * v 1,
        -a * ((↑u⁻¹ : K) * v 0) - b * ((u : K) * v 1) + v 2] := by rfl

/-- Zeroth coordinate of `(degenerateConicAut u a b).symm v`. -/
@[simp, grind =] theorem degenerateConicAut_symm_apply_zero (u : Kˣ) (a b : K) (v : Fin 3 → K) :
    (degenerateConicAut u a b).symm v 0 = (↑u⁻¹ : K) * v 0 := by rfl

/-- First coordinate of `(degenerateConicAut u a b).symm v`. -/
@[simp, grind =] theorem degenerateConicAut_symm_apply_one (u : Kˣ) (a b : K) (v : Fin 3 → K) :
    (degenerateConicAut u a b).symm v 1 = (u : K) * v 1 := by rfl

/-- Second coordinate of `(degenerateConicAut u a b).symm v`. -/
@[simp, grind =] theorem degenerateConicAut_symm_apply_two (u : Kˣ) (a b : K) (v : Fin 3 → K) :
    (degenerateConicAut u a b).symm v 2 =
      -a * ((↑u⁻¹ : K) * v 0) - b * ((u : K) * v 1) + v 2 := by rfl

/-- Hyperbolic torus $K$-linear automorphism $\Sigma(u)(x, y, z) = (u x, u^{-1} y, z)$ on $K^3$. -/
def eichlerTorusAut (u : Kˣ) : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) where
  toFun v := ![(u : K) * v 0, (↑u⁻¹ : K) * v 1, v 2]
  map_add' v w := funext fun i ↦ by
    fin_cases i
    · exact mul_add (u : K) (v 0) (w 0)
    · exact mul_add (↑u⁻¹ : K) (v 1) (w 1)
    · rfl
  map_smul' r v := funext fun i ↦ by
    fin_cases i
    · change (u : K) * (r * v 0) = r * ((u : K) * v 0); ring
    · change (↑u⁻¹ : K) * (r * v 1) = r * ((↑u⁻¹ : K) * v 1); ring
    · rfl
  invFun v := ![(↑u⁻¹ : K) * v 0, (u : K) * v 1, v 2]
  left_inv v := by ext i; fin_cases i <;> simp [← mul_assoc]
  right_inv v := by ext i; fin_cases i <;> simp [← mul_assoc]

/-- Coordinate formula for `eichlerTorusAut u v`. -/
theorem eichlerTorusAut_apply (u : Kˣ) (v : Fin 3 → K) :
    eichlerTorusAut u v = ![(u : K) * v 0, (↑u⁻¹ : K) * v 1, v 2] := by rfl

/-- Zeroth coordinate of `eichlerTorusAut u v`. -/
@[simp, grind =] theorem eichlerTorusAut_apply_zero (u : Kˣ) (v : Fin 3 → K) :
    eichlerTorusAut u v 0 = (u : K) * v 0 := by rfl

/-- First coordinate of `eichlerTorusAut u v`. -/
@[simp, grind =] theorem eichlerTorusAut_apply_one (u : Kˣ) (v : Fin 3 → K) :
    eichlerTorusAut u v 1 = (↑u⁻¹ : K) * v 1 := by rfl

/-- Second coordinate of `eichlerTorusAut u v`. -/
@[simp, grind =]
theorem eichlerTorusAut_apply_two (u : Kˣ) (v : Fin 3 → K) : eichlerTorusAut u v 2 = v 2 := by rfl

/-- Inverse formula $\Sigma(u)^{-1} = \Sigma(u^{-1})$. -/
@[simp, grind =]
theorem eichlerTorusAut_symm (u : Kˣ) : (eichlerTorusAut u).symm = eichlerTorusAut u⁻¹ := by
  ext v i; fin_cases i <;> rfl

/-- First Eichler unipotent $K$-linear automorphism
$E_1(t, a)(x, y, z) = (x,\; y - 2 t a z - t a^2 x,\; a x + z)$. -/
def eichlerUnipotentOne (t a : K) : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) where
  toFun v := ![v 0, v 1 - 2 * t * a * v 2 - t * a ^ 2 * v 0, a * v 0 + v 2]
  map_add' v w := funext fun i ↦ by
    fin_cases i
    · rfl
    · change (v 1 + w 1) - 2 * t * a * (v 2 + w 2) - t * a ^ 2 * (v 0 + w 0) =
        (v 1 - 2 * t * a * v 2 - t * a ^ 2 * v 0) +
          (w 1 - 2 * t * a * w 2 - t * a ^ 2 * w 0); ring
    · change a * (v 0 + w 0) + (v 2 + w 2) = (a * v 0 + v 2) + (a * w 0 + w 2); ring
  map_smul' r v := funext fun i ↦ by
    fin_cases i
    · rfl
    · change r * v 1 - 2 * t * a * (r * v 2) - t * a ^ 2 * (r * v 0) =
        r * (v 1 - 2 * t * a * v 2 - t * a ^ 2 * v 0); ring
    · change a * (r * v 0) + r * v 2 = r * (a * v 0 + v 2); ring
  invFun v := ![v 0, v 1 - 2 * t * (-a) * v 2 - t * (-a) ^ 2 * v 0, (-a) * v 0 + v 2]
  left_inv v := funext fun i ↦ by
    fin_cases i
    · rfl
    · change (v 1 - 2 * t * a * v 2 - t * a ^ 2 * v 0) - 2 * t * (-a) * (a * v 0 + v 2) -
        t * (-a) ^ 2 * v 0 = v 1; ring
    · change (-a) * v 0 + (a * v 0 + v 2) = v 2; ring
  right_inv v := funext fun i ↦ by
    fin_cases i
    · rfl
    · change (v 1 - 2 * t * (-a) * v 2 - t * (-a) ^ 2 * v 0) - 2 * t * a * ((-a) * v 0 + v 2) -
        t * a ^ 2 * v 0 = v 1; ring
    · change a * v 0 + ((-a) * v 0 + v 2) = v 2; ring

/-- Coordinate formula for `eichlerUnipotentOne t a v`. -/
theorem eichlerUnipotentOne_apply (t a : K) (v : Fin 3 → K) :
    eichlerUnipotentOne t a v =
      ![v 0, v 1 - 2 * t * a * v 2 - t * a ^ 2 * v 0, a * v 0 + v 2] := by rfl

/-- Zeroth coordinate of `eichlerUnipotentOne t a v`. -/
@[simp, grind =] theorem eichlerUnipotentOne_apply_zero (t a : K) (v : Fin 3 → K) :
    eichlerUnipotentOne t a v 0 = v 0 := by rfl

/-- First coordinate of `eichlerUnipotentOne t a v`. -/
@[simp, grind =] theorem eichlerUnipotentOne_apply_one (t a : K) (v : Fin 3 → K) :
    eichlerUnipotentOne t a v 1 = v 1 - 2 * t * a * v 2 - t * a ^ 2 * v 0 := by rfl

/-- Second coordinate of `eichlerUnipotentOne t a v`. -/
@[simp, grind =] theorem eichlerUnipotentOne_apply_two (t a : K) (v : Fin 3 → K) :
    eichlerUnipotentOne t a v 2 = a * v 0 + v 2 := by rfl

/-- Inverse formula $E_1(t, a)^{-1} = E_1(t, -a)$. -/
@[simp, grind =] theorem eichlerUnipotentOne_symm (t a : K) :
    (eichlerUnipotentOne t a).symm = eichlerUnipotentOne t (-a) := by
  ext v i; fin_cases i <;> rfl

/-- Second Eichler unipotent $K$-linear automorphism
$E_2(t, b)(x, y, z) = (x - 2 t b z - t b^2 y,\; y,\; b y + z)$. -/
def eichlerUnipotentTwo (t b : K) : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) where
  toFun v := ![v 0 - 2 * t * b * v 2 - t * b ^ 2 * v 1, v 1, b * v 1 + v 2]
  map_add' v w := funext fun i ↦ by
    fin_cases i
    · change (v 0 + w 0) - 2 * t * b * (v 2 + w 2) - t * b ^ 2 * (v 1 + w 1) =
        (v 0 - 2 * t * b * v 2 - t * b ^ 2 * v 1) +
          (w 0 - 2 * t * b * w 2 - t * b ^ 2 * w 1); ring
    · rfl
    · change b * (v 1 + w 1) + (v 2 + w 2) = (b * v 1 + v 2) + (b * w 1 + w 2); ring
  map_smul' r v := funext fun i ↦ by
    fin_cases i
    · change r * v 0 - 2 * t * b * (r * v 2) - t * b ^ 2 * (r * v 1) =
        r * (v 0 - 2 * t * b * v 2 - t * b ^ 2 * v 1); ring
    · rfl
    · change b * (r * v 1) + r * v 2 = r * (b * v 1 + v 2); ring
  invFun v := ![v 0 - 2 * t * (-b) * v 2 - t * (-b) ^ 2 * v 1, v 1, (-b) * v 1 + v 2]
  left_inv v := funext fun i ↦ by
    fin_cases i
    · change (v 0 - 2 * t * b * v 2 - t * b ^ 2 * v 1) - 2 * t * (-b) * (b * v 1 + v 2) -
        t * (-b) ^ 2 * v 1 = v 0; ring
    · rfl
    · change (-b) * v 1 + (b * v 1 + v 2) = v 2; ring
  right_inv v := funext fun i ↦ by
    fin_cases i
    · change (v 0 - 2 * t * (-b) * v 2 - t * (-b) ^ 2 * v 1) - 2 * t * b * ((-b) * v 1 + v 2) -
        t * b ^ 2 * v 1 = v 0; ring
    · rfl
    · change b * v 1 + ((-b) * v 1 + v 2) = v 2; ring

/-- Coordinate formula for `eichlerUnipotentTwo t b v`. -/
theorem eichlerUnipotentTwo_apply (t b : K) (v : Fin 3 → K) :
    eichlerUnipotentTwo t b v =
      ![v 0 - 2 * t * b * v 2 - t * b ^ 2 * v 1, v 1, b * v 1 + v 2] := by rfl

/-- Zeroth coordinate of `eichlerUnipotentTwo t b v`. -/
@[simp, grind =] theorem eichlerUnipotentTwo_apply_zero (t b : K) (v : Fin 3 → K) :
    eichlerUnipotentTwo t b v 0 = v 0 - 2 * t * b * v 2 - t * b ^ 2 * v 1 := by rfl

/-- First coordinate of `eichlerUnipotentTwo t b v`. -/
@[simp, grind =] theorem eichlerUnipotentTwo_apply_one (t b : K) (v : Fin 3 → K) :
    eichlerUnipotentTwo t b v 1 = v 1 := by rfl

/-- Second coordinate of `eichlerUnipotentTwo t b v`. -/
@[simp, grind =] theorem eichlerUnipotentTwo_apply_two (t b : K) (v : Fin 3 → K) :
    eichlerUnipotentTwo t b v 2 = b * v 1 + v 2 := by rfl

/-- Inverse formula $E_2(t, b)^{-1} = E_2(t, -b)$. -/
@[simp, grind =] theorem eichlerUnipotentTwo_symm (t b : K) :
    (eichlerUnipotentTwo t b).symm = eichlerUnipotentTwo t (-b) := by
  ext v i; fin_cases i <;> rfl

/-- Composite Eichler orthogonal lift
$\widetilde{\Phi}_t(u, a, b) := \Sigma(u) \circ E_1(t, a) \circ E_2(t, b)$. -/
def eichlerOrthogonalLift (t : K) (u : Kˣ) (a b : K) : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) :=
  (eichlerUnipotentTwo t b).trans ((eichlerUnipotentOne t a).trans (eichlerTorusAut u))

/-- Definitional unfolding of `eichlerOrthogonalLift t u a b`. -/
theorem eichlerOrthogonalLift_def (t : K) (u : Kˣ) (a b : K) :
    eichlerOrthogonalLift t u a b =
      (eichlerUnipotentTwo t b).trans ((eichlerUnipotentOne t a).trans (eichlerTorusAut u)) := by
  rfl

/-- Action of `eichlerOrthogonalLift t u a b` on a vector $v \in K^3$. -/
@[grind =] theorem eichlerOrthogonalLift_apply (t : K) (u : Kˣ) (a b : K) (v : Fin 3 → K) :
    eichlerOrthogonalLift t u a b v =
      eichlerTorusAut u (eichlerUnipotentOne t a (eichlerUnipotentTwo t b v)) := by rfl

/-- Inverse formula $\widetilde{\Phi}_t(u, a, b)^{-1} =
E_2(t, -b) \circ E_1(t, -a) \circ \Sigma(u^{-1})$. -/
@[simp, grind =] theorem eichlerOrthogonalLift_symm (t : K) (u : Kˣ) (a b : K) :
    (eichlerOrthogonalLift t u a b).symm =
      (eichlerTorusAut u⁻¹).trans
        ((eichlerUnipotentOne t (-a)).trans (eichlerUnipotentTwo t (-b))) := by
  ext v i; simp [eichlerOrthogonalLift_def]

/-- $\Phi_0(u, a, b)$ preserves the degenerate conic quadratic form $q_0(x, y, z) = x y$. -/
@[simp, grind =]
theorem degenerateConicQuadForm_degenerateConicAut (u : Kˣ) (a b : K) (v : Fin 3 → K) :
    degenerateConicQuadForm (degenerateConicAut u a b v) = degenerateConicQuadForm v := by
  simp only [degenerateConicQuadForm_apply, degenerateConicAut_apply_zero,
    degenerateConicAut_apply_one]
  exact units_mul_inv_cancel_prod u (v 0) (v 1)

/-- $\Sigma(u)$ preserves the conic-bundle quadratic form $q_t$. -/
@[simp, grind =] theorem conicBundleQuadForm_eichlerTorusAut (t : K) (u : Kˣ) (v : Fin 3 → K) :
    conicBundleQuadForm t (eichlerTorusAut u v) = conicBundleQuadForm t v := by
  simp only [conicBundleQuadForm_apply, eichlerTorusAut_apply_zero, eichlerTorusAut_apply_one,
    eichlerTorusAut_apply_two]
  rw [units_mul_inv_cancel_prod u (v 0) (v 1)]

/-- $E_1(t, a)$ preserves the conic-bundle quadratic form $q_t$. -/
@[simp, grind =] theorem conicBundleQuadForm_eichlerUnipotentOne (t a : K) (v : Fin 3 → K) :
    conicBundleQuadForm t (eichlerUnipotentOne t a v) = conicBundleQuadForm t v := by
  simp only [conicBundleQuadForm_apply, eichlerUnipotentOne_apply_zero,
    eichlerUnipotentOne_apply_one, eichlerUnipotentOne_apply_two]
  ring

/-- $E_2(t, b)$ preserves the conic-bundle quadratic form $q_t$. -/
@[simp, grind =] theorem conicBundleQuadForm_eichlerUnipotentTwo (t b : K) (v : Fin 3 → K) :
    conicBundleQuadForm t (eichlerUnipotentTwo t b v) = conicBundleQuadForm t v := by
  simp only [conicBundleQuadForm_apply, eichlerUnipotentTwo_apply_zero,
    eichlerUnipotentTwo_apply_one, eichlerUnipotentTwo_apply_two]
  ring

/-- The composite Eichler lift $\widetilde{\Phi}_t(u, a, b)$ preserves $q_t$. -/
@[simp, grind =]
theorem conicBundleQuadForm_eichlerOrthogonalLift (t : K) (u : Kˣ) (a b : K) (v : Fin 3 → K) :
    conicBundleQuadForm t (eichlerOrthogonalLift t u a b v) = conicBundleQuadForm t v := by
  rw [eichlerOrthogonalLift_apply, conicBundleQuadForm_eichlerTorusAut,
    conicBundleQuadForm_eichlerUnipotentOne, conicBundleQuadForm_eichlerUnipotentTwo]

/-- Specialization at $t = 0$: $\widetilde{\Phi}_0(u, a, b) = \Phi_0(u, a, b)$. -/
@[simp, grind =] theorem eichlerOrthogonalLift_zero (u : Kˣ) (a b : K) :
    eichlerOrthogonalLift 0 u a b = degenerateConicAut u a b := by
  ext v i
  fin_cases i
  · simp [eichlerOrthogonalLift_apply]
  · simp [eichlerOrthogonalLift_apply]
  · simp only [Fin.reduceFinMk, eichlerOrthogonalLift_apply, eichlerTorusAut_apply_two,
      eichlerUnipotentOne_apply_two, eichlerUnipotentTwo_apply_zero, eichlerUnipotentTwo_apply_two,
      degenerateConicAut_apply_two]
    ring

end EichlerConicBundle

-- Sanity checks verifying `doubleCoverInvolution`, `ramificationBranchIso`, and
-- `eichlerOrthogonalLift` on concrete parameters.
example :
    (doubleCoverInvolution (3 : ℤ)).trans (doubleCoverInvolution (3 : ℤ)) = AlgEquiv.refl :=
  doubleCoverInvolution_trans_self (3 : ℤ)

example (t a b : ℤ) (u : ℤˣ) (v : Fin 3 → ℤ) :
    conicBundleQuadForm t (eichlerOrthogonalLift t u a b v) = conicBundleQuadForm t v :=
  conicBundleQuadForm_eichlerOrthogonalLift t u a b v

end PaperLib.AlgebraicGeometry
