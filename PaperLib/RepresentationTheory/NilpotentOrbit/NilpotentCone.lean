/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.NilpotentOrbit.GrothendieckSpringer
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.NilpotentCone

/-!
# Scheme-Theoretic Nilpotent Cone Points and Grothendieck--Springer Projections

This module defines the `k`-points of the scheme-theoretic nilpotent cone of an affine algebraic
group scheme of finite type `Spec H` over a field `k` and proves that, in characteristic zero with
nondegenerate Killing form, the Lie algebra projection from the parabolic Grothendieck--Springer
incidence locus of any family of `ad`-nilpotent Lie subalgebras lands in the nilpotent cone, under
standard Lean axioms.

## Main definitions

- `PaperLib.NilpotentOrbit.nilpotentConePoints`: `k`-points of the nilpotent cone of an affine
  group `Spec H` cut out inside its Lie algebra `𝔤` by `TauCeti.nilpotentConeIdeal`.

## Main results

- `PaperLib.NilpotentOrbit.mem_nilpotentConePoints_iff`: membership characterization for
  `PaperLib.NilpotentOrbit.nilpotentConePoints`.
- `PaperLib.NilpotentOrbit.parabolicGrothendieckSpringerLieProj_mem_nilpotentConePoints`: in
  characteristic zero with nondegenerate Killing form, the Lie projection from the parabolic
  Grothendieck--Springer incidence locus of `ad`-nilpotent subalgebras lands in
  `PaperLib.NilpotentOrbit.nilpotentConePoints`.

## References

- N. Chriss and V. Ginzburg, *Representation Theory and Complex Geometry*, Birkhäuser Boston, 2009,
  DOI: `10.1007/978-0-8176-4938-8`.
- J. E. Humphreys, *Conjugacy Classes in Semisimple Algebraic Groups*, Mathematical Surveys and
  Monographs, vol. 43, American Mathematical Society, 2011, DOI: `10.1090/surv/043`.
-/

public section

namespace PaperLib.NilpotentOrbit

open TauCeti

section NilpotentConeLocus

universe u

/-- The set of `k`-points of the nilpotent cone of an affine group `Spec H`, cut out inside its
Lie algebra `𝔤` by `TauCeti.nilpotentConeIdeal k H`. -/
def nilpotentConePoints (k : Type u) [Field k] (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    Set (Module.Dual k (Bialgebra.CotangentSpace k H)) :=
  {x | nilpotentConeIdeal k H ≤ RingHom.ker (SymmetricAlgebra.lift (Module.Dual.eval k _ x))}

/-- Membership characterization for `PaperLib.NilpotentOrbit.nilpotentConePoints`. -/
@[simp, grind =]
theorem mem_nilpotentConePoints_iff {k : Type u} [Field k]
    {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    {x : Module.Dual k (Bialgebra.CotangentSpace k H)} :
    x ∈ nilpotentConePoints k H ↔
      nilpotentConeIdeal k H ≤ RingHom.ker (SymmetricAlgebra.lift (Module.Dual.eval k _ x)) :=
  Iff.rfl

/-- Over a field of characteristic zero whose group Lie algebra `𝔤` has nondegenerate Killing
form, any point `p ∈ PaperLib.LieAlgebra.parabolicGrothendieckSpringer nilBAt` in the incidence
locus of a family of `ad`-nilpotent subalgebras `nilBAt` projects to a `k`-point of the nilpotent
cone `PaperLib.NilpotentOrbit.nilpotentConePoints k H`. -/
theorem parabolicGrothendieckSpringerLieProj_mem_nilpotentConePoints {k : Type u} [Field k]
    [CharZero k] (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    [LieAlgebra.IsKilling k (Module.Dual k (Bialgebra.CotangentSpace k H))]
    {FlagB : Type*}
    (nilBAt : FlagB → LieSubalgebra k (Module.Dual k (Bialgebra.CotangentSpace k H)))
    (hnil : ∀ xB x, x ∈ nilBAt xB → IsNilpotent (LieAlgebra.ad k _ x))
    (p : PaperLib.LieAlgebra.parabolicGrothendieckSpringer nilBAt) :
    PaperLib.LieAlgebra.parabolicGrothendieckSpringerLieProj p ∈ nilpotentConePoints k H := by
  rw [mem_nilpotentConePoints_iff]
  refine nilpotentConeIdeal_le_ker_lift_eval_of_isNilpotent ?_
  exact hnil (PaperLib.LieAlgebra.parabolicGrothendieckSpringerFlagProj p) _
    (PaperLib.LieAlgebra.parabolicGrothendieckSpringerLieProj_mem_radP p)

end NilpotentConeLocus

end PaperLib.NilpotentOrbit
