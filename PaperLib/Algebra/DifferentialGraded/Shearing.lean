/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.DifferentialGraded.BaseChange
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.RingTheory.GradedAlgebra.Coarsen

import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Bigraded Differential Graded Algebras and Even-Weight Shearing

This module develops internally `(ℤ × ℤ)`-graded differential graded `R`-algebras and the
even-weight shearing functor under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Sheared `ℤ`-grading (`TauCeti.shearedSubmodule`,
   `PaperLib.Algebra.DifferentialGraded.instGradedAlgebraShearedSubmodule`)**:
   for an internally `(ℤ × ℤ)`-graded `R`-algebra `𝒜 : ℤ × ℤ → Submodule R A` and any shift
   parameter `s : ℤ`, the sheared `ℤ`-grading
   `shearedSubmodule 𝒜 s n := ⨆ (pq : ℤ × ℤ) (_ : pq.1 + s * pq.2 = n), 𝒜 pq`
   is the coarsening of `𝒜` along the additive homomorphism `(p, q) ↦ p + s * q` and inherits a
   canonical `GradedAlgebra` structure via `TauCeti.coarsenGrading`.
2. **Even-weight shearing theorem (`TauCeti.isDGAlgebra_sheared_of_even`)**:
   if `d : A →ₗ[R] A` has bidegree `(1, 0)`, squares to zero, and satisfies the graded Leibniz rule
   with respect to the first (cohomological) degree `p` (`TauCeti.IsBigradedDGAlgebra`), then for
   every even integer `s` (in particular `s = 2 * k`), `d` makes `shearedSubmodule 𝒜 s` into a
   differential graded `R`-algebra (`IsDGAlgebra (shearedSubmodule 𝒜 s) d`), because shifting by
   `2 * k * q` preserves the Koszul parity sign `(-1)^p`.
3. **Bigraded cohomology and sheared identification**:
   for any `h : IsBigradedDGAlgebra 𝒜 d`, `h.Cohomology` carries an internal `(ℤ × ℤ)`-grading
   `h.bigradedCohomologyGrading`, and for every even `s` there is a canonical `R`-algebra
   equivalence `cohomologyEquivSheared h hs` from `h.Cohomology` to
   `(isDGAlgebra_sheared_of_even h hs).Cohomology` identifying
   `shearedSubmodule h.bigradedCohomologyGrading s n` with
   `(isDGAlgebra_sheared_of_even h hs).cohomologyGrading n`. In particular, bidegree `(p, q)`
   cohomology shifts into degree `p + 2 * k * q`.
4. **Functoriality, quasi-isomorphisms, and formality**:
   every bigraded DG algebra morphism `f : BigradedDGAlgHom hA hB` induces a sheared morphism
   `dgAlgHomSheared f hs`, preserving identities, composition, quasi-isomorphisms
   (`isQuasiIso_sheared_iff`), and formality (`isFormal_sheared_of_isFormal`).
5. **Nontrivial witnesses and parity sharpness**:
   `MvPolynomial (Fin 1) ℚ` with generator in bidegree `(2, 1)` sheared by `s = 2` places `X 0`
   in degree `4` and is formal, whereas `TrivSqZeroExt (TrivSqZeroExt ℚ ℚ) (TrivSqZeroExt ℚ ℚ)`
   exhibits a nontrivial bigraded DG algebra for which every odd shearing (`Odd s`, e.g. `s = 1`)
   violates the Koszul-signed Leibniz law.

## Main definitions

* `TauCeti.shearHom`, `TauCeti.shearedSubmodule`,
  `PaperLib.Algebra.DifferentialGraded.instGradedAlgebraShearedSubmodule`:
  shearing homomorphism `(p, q) ↦ p + s * q` and the resulting sheared `ℤ`-graded `R`-algebra.
* `TauCeti.IsBigradedDGAlgebra`: internally `(ℤ × ℤ)`-graded differential graded `R`-algebra with
  differential of bidegree `(1, 0)` and Koszul Leibniz rule in the first coordinate.
* `TauCeti.IsBigradedDGAlgebra.cycles`, `TauCeti.IsBigradedDGAlgebra.boundaries`,
  `TauCeti.IsBigradedDGAlgebra.Cohomology`, `TauCeti.IsBigradedDGAlgebra.bigradedCyclesDeg`,
  `TauCeti.IsBigradedDGAlgebra.bigradedCohomologyGrading`: bigraded cohomology algebra.
* `TauCeti.cohomologyEquivSheared`,
  `PaperLib.Algebra.DifferentialGraded.dgAlgEquivShearedCohomology`: canonical algebra and
  DG algebra equivalences identifying sheared bigraded cohomology with the cohomology of the
  sheared DG algebra.
* `TauCeti.BigradedDGAlgHom`, `PaperLib.Algebra.DifferentialGraded.dgAlgHomSheared`,
  `TauCeti.BigradedDGAlgHom.IsQuasiIso`, `TauCeti.HasBigradedDGQuasiIsoZigZag`,
  `TauCeti.IsBigradedDGAlgebra.IsBigradedFormal`:
  morphisms, functorial shearing, quasi-isomorphisms, and bigraded formality.

## Main results

* `TauCeti.isDGAlgebra_sheared_of_even`, `TauCeti.IsBigradedDGAlgebra.sheared`: even-weight
  shearing preserves the Koszul-signed DG algebra axioms.
* `TauCeti.map_cohomologyEquivSheared_bigradedCohomologyGrading`,
  `TauCeti.mem_sheared_cohomologyGrading_of_mem_bigraded`: bigraded-to-sheared cohomology grading
  identification.
* `TauCeti.dgAlgHom_sheared_id`, `TauCeti.dgAlgHom_sheared_comp`,
  `TauCeti.isQuasiIso_sheared_iff`, `TauCeti.isFormal_sheared_of_isFormal`: functoriality,
  quasi-isomorphism invariance, and formality preservation under even-weight shearing.
* `TauCeti.mvPolynomial_fin1_bideg21_sheared_witness`,
  `TauCeti.exists_bigradedDGAlgebra_not_isDGAlgebra_odd_sheared_witness`: positive formal witness
  and odd-shearing sharpness counterexample.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  DOI `10.1017/cbo9781139644136`.
* C. Năstăsescu and F. Van Oystaeyen, *Methods of Graded Rings*, Lecture Notes in Mathematics
  1836, Springer, 2004, DOI `10.1007/b94904`.
* Y. Félix, S. Halperin, and J.-C. Thomas, *Rational Homotopy Theory*, Graduate Texts in
  Mathematics 205, Springer, 2001, DOI `10.1007/978-1-4613-0105-9`.
* B. Keller, *On differential graded categories*, in *Proceedings of the International Congress of
  Mathematicians (Madrid, 2006)*, EMS Press, 2007, pp. 151–190, DOI `10.4171/022-2/8`.
-/

public section

open scoped DirectSum

universe uR uA uB uC

namespace TauCeti

/-! ### Sheared grading of a `(ℤ × ℤ)`-graded algebra -/

section ShearedGrading

/-- The additive shearing homomorphism `(p, q) ↦ p + s * q` from `ℤ × ℤ` to `ℤ`. -/
@[expose]
def shearHom (s : ℤ) : ℤ × ℤ →+ ℤ where
  toFun pq := pq.1 + s * pq.2
  map_zero' := by simp
  map_add' pq₁ pq₂ := by dsimp; ring

@[simp, grind =]
theorem shearHom_apply (s p q : ℤ) : shearHom s (p, q) = p + s * q := rfl

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]

/-- The **sheared `ℤ`-grading** of a `(ℤ × ℤ)`-graded `R`-algebra `𝒜` with shift parameter `s : ℤ`:
its degree-`n` piece is the supremum of all `𝒜 (p, q)` with `p + s * q = n`. -/
@[expose]
def shearedSubmodule (𝒜 : ℤ × ℤ → Submodule R A) (s : ℤ) (n : ℤ) : Submodule R A :=
  coarsenGrading 𝒜 (shearHom s) n

/-- Definitional equality for `shearedSubmodule`. -/
theorem shearedSubmodule_def (𝒜 : ℤ × ℤ → Submodule R A) (s n : ℤ) :
    shearedSubmodule 𝒜 s n = ⨆ (pq : ℤ × ℤ) (_ : pq.1 + s * pq.2 = n), 𝒜 pq :=
  coarsenGrading_apply 𝒜 (shearHom s) n

/-- `shearedSubmodule 𝒜 s` is the coarsening of `𝒜` along `shearHom s`. -/
theorem shearedSubmodule_eq_coarsenGrading (𝒜 : ℤ × ℤ → Submodule R A) (s : ℤ) :
    shearedSubmodule 𝒜 s = coarsenGrading 𝒜 (shearHom s) := rfl

/-- Each bigraded piece `𝒜 (p, q)` embeds into the sheared piece of degree `p + s * q`. -/
theorem le_shearedSubmodule (𝒜 : ℤ × ℤ → Submodule R A) (s p q : ℤ) :
    𝒜 (p, q) ≤ shearedSubmodule 𝒜 s (p + s * q) :=
  le_coarsenGrading 𝒜 (shearHom s) (p, q)

/-- Every element of bidegree `(p, q)` lies in the sheared degree `p + s * q`. -/
theorem mem_shearedSubmodule_of_mem {𝒜 : ℤ × ℤ → Submodule R A} (s : ℤ) {p q : ℤ} {a : A}
    (ha : a ∈ 𝒜 (p, q)) : a ∈ shearedSubmodule 𝒜 s (p + s * q) :=
  le_shearedSubmodule 𝒜 s p q ha

/-- Universal property of the sheared degree-`n` submodule. -/
theorem shearedSubmodule_le_iff {𝒜 : ℤ × ℤ → Submodule R A} {s n : ℤ} {N : Submodule R A} :
    shearedSubmodule 𝒜 s n ≤ N ↔ ∀ p q : ℤ, p + s * q = n → 𝒜 (p, q) ≤ N := by
  rw [shearedSubmodule_eq_coarsenGrading, coarsenGrading_le_iff]
  exact ⟨fun h p q hpq ↦ h (p, q) hpq, fun h ⟨p, q⟩ hpq ↦ h p q hpq⟩

/-- Induction principle for membership in `shearedSubmodule 𝒜 s n`. -/
@[elab_as_elim]
theorem shearedSubmodule_induction {𝒜 : ℤ × ℤ → Submodule R A} {s n : ℤ}
    {motive : A → Prop} {x : A} (hx : x ∈ shearedSubmodule 𝒜 s n)
    (mem : ∀ p q : ℤ, p + s * q = n → ∀ y ∈ 𝒜 (p, q), motive y)
    (zero : motive 0) (add : ∀ y z, motive y → motive z → motive (y + z)) : motive x :=
  coarsenGrading_induction hx (fun ⟨p, q⟩ hpq y hy ↦ mem p q hpq y hy) zero add

/-- Membership characterization for `shearedSubmodule 𝒜 s n` in terms of bigraded components. -/
theorem mem_shearedSubmodule_iff {𝒜 : ℤ × ℤ → Submodule R A} [GradedAlgebra 𝒜]
    {s n : ℤ} {a : A} :
    a ∈ shearedSubmodule 𝒜 s n ↔
      ∀ pq : ℤ × ℤ, pq.1 + s * pq.2 ≠ n → (DirectSum.decompose 𝒜 a pq : A) = 0 :=
  mem_coarsenGrading_iff 𝒜 (shearHom s)

end ShearedGrading

end TauCeti

namespace PaperLib.Algebra.DifferentialGraded

open TauCeti

/-- The sheared family `shearedSubmodule 𝒜 s` equips `A` with an internal `ℤ`-graded `R`-algebra
structure. -/
noncomputable instance instGradedAlgebraShearedSubmodule {R : Type uR} {A : Type uA}
    [CommRing R] [Ring A] [Algebra R A] (𝒜 : ℤ × ℤ → Submodule R A)
    [GradedAlgebra 𝒜] (s : ℤ) : GradedAlgebra (shearedSubmodule 𝒜 s) :=
  (inferInstance : GradedAlgebra (coarsenGrading 𝒜 (shearHom s)))

end PaperLib.Algebra.DifferentialGraded

namespace TauCeti

open PaperLib.Algebra.DifferentialGraded

/-! ### Bigraded DG algebras and the even-weight shearing theorem -/

section BigradedDGAlgebra

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]

/-- A **bigraded differential graded `R`-algebra**: an internally `(ℤ × ℤ)`-graded `R`-algebra
`𝒜` together with an `R`-linear differential `d` of bidegree `(1, 0)` that squares to zero and
satisfies the graded Leibniz rule with respect to the first (cohomological) degree `p`. -/
structure IsBigradedDGAlgebra (𝒜 : ℤ × ℤ → Submodule R A) [GradedAlgebra 𝒜]
    (d : A →ₗ[R] A) : Prop where
  /-- The differential has bidegree `(1, 0)`. -/
  map_mem : ∀ {p q : ℤ} {a : A}, a ∈ 𝒜 (p, q) → d a ∈ 𝒜 (p + 1, q)
  /-- The differential squares to zero. -/
  sq_zero (a : A) : d (d a) = 0
  /-- The graded Leibniz rule with respect to the first coordinate `p`. -/
  leibniz : ∀ {p q : ℤ} {a : A}, a ∈ 𝒜 (p, q) → ∀ b : A,
    d (a * b) = d a * b + p.negOnePow • (a * d b)

/-- Every `(ℤ × ℤ)`-graded `R`-algebra with zero differential is a bigraded DG algebra. -/
theorem isBigradedDGAlgebra_zero (𝒜 : ℤ × ℤ → Submodule R A) [GradedAlgebra 𝒜] :
    IsBigradedDGAlgebra 𝒜 (0 : A →ₗ[R] A) where
  map_mem := fun _ ↦ zero_mem _
  sq_zero _ := rfl
  leibniz := fun _ _ ↦ by simp

variable {𝒜 : ℤ × ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}

/-- **Even-Weight Shearing Theorem**: if `h : IsBigradedDGAlgebra 𝒜 d`, then for every even
integer `s` (in particular `s = 2 * k`), shearing the bigrading by `s` produces an internally
`ℤ`-graded differential graded `R`-algebra `IsDGAlgebra (shearedSubmodule 𝒜 s) d`. -/
theorem isDGAlgebra_sheared_of_even (h : IsBigradedDGAlgebra 𝒜 d) {s : ℤ} (hs : Even s) :
    IsDGAlgebra (shearedSubmodule 𝒜 s) d where
  map_mem := fun {n a} ha ↦
    shearedSubmodule_induction ha
      (fun p q hpq y hy ↦ by
        have hdeg : (p + 1) + s * q = n + 1 := by omega
        rw [← hdeg]
        exact mem_shearedSubmodule_of_mem s (h.map_mem hy))
      (by simp)
      (fun y z hy hz ↦ by rw [map_add]; exact add_mem hy hz)
  sq_zero := h.sq_zero
  leibniz := fun {n a} ha b ↦
    shearedSubmodule_induction ha
      (fun p q hpq y hy ↦ by
        obtain ⟨k, hk⟩ := hs
        have hsign : n.negOnePow = p.negOnePow := by
          have hn : n = p + 2 * (k * q) := by
            rw [← hpq, hk]
            ring
          rw [hn, Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]
        rw [hsign]
        exact h.leibniz hy b)
      (by simp)
      (fun y z hy hz ↦ by
        rw [add_mul, map_add, add_mul, map_add, add_mul, smul_add, hy, hz]
        abel)

namespace IsBigradedDGAlgebra

/-- Even-weight shearing by `2 * k` (`k : ℤ`) turns a bigraded DG algebra into a `ℤ`-graded DG
algebra. -/
theorem sheared (h : IsBigradedDGAlgebra 𝒜 d) (k : ℤ) :
    IsDGAlgebra (shearedSubmodule 𝒜 (2 * k)) d :=
  isDGAlgebra_sheared_of_even h (even_two_mul k)

/-- The differential of a bigraded DG algebra is homogeneous of bidegree `(1, 0)`. -/
theorem isHomogeneous_d (h : IsBigradedDGAlgebra 𝒜 d) :
    TauCeti.LinearMap.IsHomogeneous d 𝒜 𝒜 (1, 0) :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun ⟨p, q⟩ _ ha ↦ by
    simpa [Prod.mk_add_mk] using h.map_mem ha

/-- The cycles subalgebra of a bigraded DG algebra (the cycles of its zero-sheared DG algebra). -/
noncomputable abbrev cycles (h : IsBigradedDGAlgebra 𝒜 d) : Subalgebra R A :=
  (isDGAlgebra_sheared_of_even h Even.zero).cycles

/-- The boundaries two-sided ideal of a bigraded DG algebra. -/
noncomputable abbrev boundaries (h : IsBigradedDGAlgebra 𝒜 d) : TwoSidedIdeal h.cycles :=
  (isDGAlgebra_sheared_of_even h Even.zero).boundaries

/-- The cohomology algebra of a bigraded DG algebra. -/
abbrev Cohomology (h : IsBigradedDGAlgebra 𝒜 d) :=
  (isDGAlgebra_sheared_of_even h Even.zero).Cohomology

/-- The cycles subalgebra is homogeneous for the `(ℤ × ℤ)`-grading `𝒜`. -/
theorem isHomogeneous_cycles (h : IsBigradedDGAlgebra 𝒜 d) :
    DirectSum.SetLike.IsHomogeneous 𝒜 h.cycles.toSubmodule := fun pq z hz ↦ by
  rw [Subalgebra.mem_toSubmodule, (isDGAlgebra_sheared_of_even h Even.zero).mem_cycles] at hz ⊢
  rw [h.isHomogeneous_d.map_decompose pq z, hz, DirectSum.decompose_zero,
    DirectSum.zero_apply, ZeroMemClass.coe_zero]

/-- The `(ℤ × ℤ)`-grading on `h.cycles` induced by `𝒜`. -/
@[expose]
noncomputable def bigradedCyclesDeg (h : IsBigradedDGAlgebra 𝒜 d) (pq : ℤ × ℤ) :
    Submodule R h.cycles :=
  h.cycles.grading 𝒜 pq

@[simp]
theorem mem_bigradedCyclesDeg (h : IsBigradedDGAlgebra 𝒜 d) {pq : ℤ × ℤ} {z : h.cycles} :
    z ∈ h.bigradedCyclesDeg pq ↔ (z : A) ∈ 𝒜 pq :=
  Subalgebra.mem_grading_iff _ _

/-- `h.cycles` inherits a `(ℤ × ℤ)`-graded `R`-algebra structure. -/
noncomputable instance instGradedAlgebraBigradedCyclesDeg (h : IsBigradedDGAlgebra 𝒜 d) :
    GradedAlgebra h.bigradedCyclesDeg :=
  Subalgebra.gradedAlgebra h.isHomogeneous_cycles

/-- The boundary ideal of `h.cycles` is homogeneous with respect to `h.bigradedCyclesDeg`. -/
theorem isHomogeneous_boundaries (h : IsBigradedDGAlgebra 𝒜 d) :
    h.boundaries.asIdeal.IsHomogeneous h.bigradedCyclesDeg := by
  intro pq z hz
  rw [TwoSidedIdeal.mem_asIdeal, (isDGAlgebra_sheared_of_even h Even.zero).mem_boundaries] at hz ⊢
  have hcoe : ((DirectSum.decompose h.bigradedCyclesDeg z pq : h.cycles) : A) =
      (DirectSum.decompose 𝒜 (z : A) pq : A) := by
    simpa only [AlgHom.toLinearMap_apply, Subalgebra.coe_val] using
      DirectSum.map_decompose_restrict 𝒜 h.bigradedCyclesDeg h.cycles.val.toLinearMap
        (fun _ _ ↦ h.mem_bigradedCyclesDeg) pq z
  rw [hcoe]
  obtain ⟨a, ha⟩ := hz
  refine ⟨(DirectSum.decompose 𝒜 a (pq.1 - 1, pq.2) : A), ?_⟩
  have hpq : (pq.1 - 1, pq.2) + ((1 : ℤ), (0 : ℤ)) = pq := by
    ext <;> simp
  rw [h.isHomogeneous_d.map_decompose (pq.1 - 1, pq.2) a, hpq, ha]

/-- The `(ℤ × ℤ)`-grading on the cohomology algebra `h.Cohomology`. -/
@[expose]
noncomputable def bigradedCohomologyGrading (h : IsBigradedDGAlgebra 𝒜 d) (pq : ℤ × ℤ) :
    Submodule R h.Cohomology :=
  GradedAlgebra.quotientPiece h.bigradedCyclesDeg h.boundaries.asIdeal pq

/-- Membership characterization for `bigradedCohomologyGrading`. -/
theorem mem_bigradedCohomologyGrading (h : IsBigradedDGAlgebra 𝒜 d) {pq : ℤ × ℤ}
    {x : h.Cohomology} :
    x ∈ h.bigradedCohomologyGrading pq ↔
      ∃ z : h.cycles, (z : A) ∈ 𝒜 pq ∧ Ideal.Quotient.mk h.boundaries.asIdeal z = x :=
  (GradedAlgebra.mem_quotientPiece_iff h.bigradedCyclesDeg h.boundaries.asIdeal).trans (by
    simp only [h.mem_bigradedCyclesDeg])

/-- `h.Cohomology` is a `(ℤ × ℤ)`-graded `R`-algebra under `h.bigradedCohomologyGrading`. -/
noncomputable instance instGradedAlgebraBigradedCohomologyGrading (h : IsBigradedDGAlgebra 𝒜 d) :
    GradedAlgebra h.bigradedCohomologyGrading :=
  GradedAlgebra.gradedAlgebraQuotientPiece h.bigradedCyclesDeg h.boundaries.asIdeal
    h.isHomogeneous_boundaries

end IsBigradedDGAlgebra

/-- Canonical `R`-algebra equivalence between the cohomology of a bigraded DG algebra `h` and the
cohomology of its `s`-sheared DG algebra for any even integer `s` (induced by the identity on
cycles). -/
@[expose]
noncomputable def cohomologyEquivSheared (h : IsBigradedDGAlgebra 𝒜 d) {s : ℤ} (hs : Even s) :
    h.Cohomology ≃ₐ[R] (isDGAlgebra_sheared_of_even h hs).Cohomology :=
  let toCyc : h.cycles →ₐ[R] (isDGAlgebra_sheared_of_even h hs).cycles :=
    { toFun := fun z ↦ ⟨z.1, (isDGAlgebra_sheared_of_even h hs).mem_cycles.mpr
        ((isDGAlgebra_sheared_of_even h Even.zero).mem_cycles.mp z.2)⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  let invCyc : (isDGAlgebra_sheared_of_even h hs).cycles →ₐ[R] h.cycles :=
    { toFun := fun z ↦ ⟨z.1, (isDGAlgebra_sheared_of_even h Even.zero).mem_cycles.mpr
        ((isDGAlgebra_sheared_of_even h hs).mem_cycles.mp z.2)⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  let fwd : h.Cohomology →ₐ[R] (isDGAlgebra_sheared_of_even h hs).Cohomology :=
    Ideal.Quotient.liftₐ h.boundaries.asIdeal
      ((Ideal.Quotient.mkₐ R (isDGAlgebra_sheared_of_even h hs).boundaries.asIdeal).comp toCyc)
      fun z hz ↦ by
        rw [TwoSidedIdeal.mem_asIdeal, (isDGAlgebra_sheared_of_even h Even.zero).mem_boundaries]
          at hz
        exact (isDGAlgebra_sheared_of_even h hs).quotientMk_eq_zero_iff.mpr
          ((isDGAlgebra_sheared_of_even h hs).mem_boundaries.mpr hz)
  let bwd : (isDGAlgebra_sheared_of_even h hs).Cohomology →ₐ[R] h.Cohomology :=
    Ideal.Quotient.liftₐ (isDGAlgebra_sheared_of_even h hs).boundaries.asIdeal
      ((Ideal.Quotient.mkₐ R h.boundaries.asIdeal).comp invCyc)
      fun z hz ↦ by
        rw [TwoSidedIdeal.mem_asIdeal, (isDGAlgebra_sheared_of_even h hs).mem_boundaries] at hz
        exact (isDGAlgebra_sheared_of_even h Even.zero).quotientMk_eq_zero_iff.mpr
          ((isDGAlgebra_sheared_of_even h Even.zero).mem_boundaries.mpr hz)
  { toFun := fwd
    invFun := bwd
    left_inv := fun x ↦ by
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
      change bwd (fwd (Ideal.Quotient.mk h.boundaries.asIdeal z)) =
        Ideal.Quotient.mk h.boundaries.asIdeal z
      have h1 : fwd (Ideal.Quotient.mk h.boundaries.asIdeal z) =
          Ideal.Quotient.mk (isDGAlgebra_sheared_of_even h hs).boundaries.asIdeal (toCyc z) :=
        Ideal.Quotient.lift_mk h.boundaries.asIdeal _ _
      have h2 : bwd (Ideal.Quotient.mk (isDGAlgebra_sheared_of_even h hs).boundaries.asIdeal
            (toCyc z)) = Ideal.Quotient.mk h.boundaries.asIdeal (invCyc (toCyc z)) :=
        Ideal.Quotient.lift_mk (isDGAlgebra_sheared_of_even h hs).boundaries.asIdeal _ _
      rw [h1, h2]
      rfl
    right_inv := fun x ↦ by
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
      have h1 : bwd (Ideal.Quotient.mk (isDGAlgebra_sheared_of_even h hs).boundaries.asIdeal z) =
          Ideal.Quotient.mk h.boundaries.asIdeal (invCyc z) :=
        Ideal.Quotient.lift_mk (isDGAlgebra_sheared_of_even h hs).boundaries.asIdeal _ _
      have h2 : fwd (Ideal.Quotient.mk h.boundaries.asIdeal (invCyc z)) =
          Ideal.Quotient.mk (isDGAlgebra_sheared_of_even h hs).boundaries.asIdeal
            (toCyc (invCyc z)) :=
        Ideal.Quotient.lift_mk h.boundaries.asIdeal _ _
      rw [h1, h2]
      rfl
    map_mul' := fwd.map_mul
    map_add' := fwd.map_add
    commutes' := fwd.commutes }

@[simp]
theorem cohomologyEquivSheared_mk (h : IsBigradedDGAlgebra 𝒜 d) {s : ℤ} (hs : Even s)
    (z : h.cycles) :
    cohomologyEquivSheared h hs (Ideal.Quotient.mk h.boundaries.asIdeal z) =
      Ideal.Quotient.mk (isDGAlgebra_sheared_of_even h hs).boundaries.asIdeal
        ⟨z.1, (isDGAlgebra_sheared_of_even h hs).mem_cycles.mpr
          ((isDGAlgebra_sheared_of_even h Even.zero).mem_cycles.mp z.2)⟩ :=
  rfl

/-- **Bigraded-to-sheared cohomology identification**: for every even integer `s`, the canonical
equivalence `cohomologyEquivSheared h hs` carries the `s`-sheared bigraded cohomology grading onto
the cohomology grading of `isDGAlgebra_sheared_of_even h hs`. -/
theorem map_cohomologyEquivSheared_bigradedCohomologyGrading (h : IsBigradedDGAlgebra 𝒜 d)
    {s : ℤ} (hs : Even s) (n : ℤ) :
    Submodule.map (cohomologyEquivSheared h hs).toLinearMap
        (shearedSubmodule h.bigradedCohomologyGrading s n) =
      (isDGAlgebra_sheared_of_even h hs).cohomologyGrading n := by
  classical
  let h0 := isDGAlgebra_sheared_of_even h Even.zero
  let hs' := isDGAlgebra_sheared_of_even h hs
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, shearedSubmodule_le_iff]
    intro p q hpq x hx
    obtain ⟨z, hz_mem, rfl⟩ := h.mem_bigradedCohomologyGrading.mp hx
    rw [Submodule.mem_comap, AlgEquiv.toLinearMap_apply, cohomologyEquivSheared_mk]
    refine hs'.mem_cohomologyGrading.mpr ⟨⟨z.1, hs'.mem_cycles.mpr (h0.mem_cycles.mp z.2)⟩, ?_, rfl⟩
    rw [← hpq]
    exact mem_shearedSubmodule_of_mem s hz_mem
  · intro y hy
    obtain ⟨z, hz_mem, rfl⟩ := hs'.mem_cohomologyGrading.mp hy
    let z0 : h.cycles := ⟨z.1, h0.mem_cycles.mpr (hs'.mem_cycles.mp z.2)⟩
    refine ⟨Ideal.Quotient.mk h.boundaries.asIdeal z0, ?_, by
      rw [AlgEquiv.toLinearMap_apply, cohomologyEquivSheared_mk]⟩
    have hsum : z0 = ∑ pq ∈ (DirectSum.decompose h.bigradedCyclesDeg z0).support,
        (DirectSum.decompose h.bigradedCyclesDeg z0 pq : h.cycles) :=
      (DirectSum.sum_support_decompose h.bigradedCyclesDeg z0).symm
    rw [hsum, map_sum]
    refine Submodule.sum_mem _ fun pq _ ↦ ?_
    have hcoe : ((DirectSum.decompose h.bigradedCyclesDeg z0 pq : h.cycles) : A) =
        (DirectSum.decompose 𝒜 (z0 : A) pq : A) := by
      simpa only [AlgHom.toLinearMap_apply, Subalgebra.coe_val] using
        DirectSum.map_decompose_restrict 𝒜 h.bigradedCyclesDeg h.cycles.val.toLinearMap
          (fun _ _ ↦ h.mem_bigradedCyclesDeg) pq z0
    by_cases hpq : pq.1 + s * pq.2 = n
    · rw [← hpq]
      refine mem_shearedSubmodule_of_mem s ?_
      exact h.mem_bigradedCohomologyGrading.mpr
        ⟨(DirectSum.decompose h.bigradedCyclesDeg z0 pq : h.cycles),
          (h.mem_bigradedCyclesDeg.mp (DirectSum.decompose h.bigradedCyclesDeg z0 pq).2), rfl⟩
    · have hz0 : (DirectSum.decompose h.bigradedCyclesDeg z0 pq : h.cycles) = 0 := by
        apply Subtype.ext
        rw [hcoe, Subalgebra.coe_zero]
        exact (mem_shearedSubmodule_iff.mp hz_mem) pq hpq
      rw [hz0, map_zero]
      exact zero_mem _

/-- A bigraded cohomology class of bidegree `(p, q)` maps into degree `p + 2 * k * q` in the
cohomology of the `(2 * k)`-sheared DG algebra. -/
theorem mem_sheared_cohomologyGrading_of_mem_bigraded (h : IsBigradedDGAlgebra 𝒜 d)
    (k p q : ℤ) {x : h.Cohomology} (hx : x ∈ h.bigradedCohomologyGrading (p, q)) :
    cohomologyEquivSheared h (even_two_mul k) x ∈
      (h.sheared k).cohomologyGrading (p + 2 * k * q) := by
  rw [← map_cohomologyEquivSheared_bigradedCohomologyGrading h (even_two_mul k)]
  exact ⟨x, mem_shearedSubmodule_of_mem (2 * k) hx, rfl⟩

end BigradedDGAlgebra

end TauCeti

namespace PaperLib.Algebra.DifferentialGraded

open TauCeti

/-- Canonical DG algebra equivalence identifying the `s`-sheared bigraded cohomology DG algebra
with the cohomology DG algebra of the `s`-sheared DG algebra. -/
@[expose]
noncomputable def dgAlgEquivShearedCohomology {R : Type uR} {A : Type uA}
    [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ × ℤ → Submodule R A} [GradedAlgebra 𝒜]
    {d : A →ₗ[R] A} (h : IsBigradedDGAlgebra 𝒜 d) {s : ℤ} (hs : Even s) :
    DGAlgEquiv
      (isDGAlgebra_sheared_of_even (isBigradedDGAlgebra_zero h.bigradedCohomologyGrading) hs)
      (isDGAlgebra_zero (isDGAlgebra_sheared_of_even h hs).cohomologyGrading) where
  toAlgEquiv := cohomologyEquivSheared h hs
  map_mem' {n x} hx := by
    rw [← map_cohomologyEquivSheared_bigradedCohomologyGrading h hs n]
    exact ⟨x, hx, rfl⟩
  map_d' _ := by rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

end PaperLib.Algebra.DifferentialGraded

namespace TauCeti

open PaperLib.Algebra.DifferentialGraded

@[simp, grind =]
theorem dgAlgEquiv_sheared_cohomology_apply {R : Type uR} {A : Type uA}
    [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ × ℤ → Submodule R A} [GradedAlgebra 𝒜]
    {d : A →ₗ[R] A} (h : IsBigradedDGAlgebra 𝒜 d) {s : ℤ} (hs : Even s) (x : h.Cohomology) :
    dgAlgEquivShearedCohomology h hs x = cohomologyEquivSheared h hs x := by
  rw [← DGAlgEquiv.coe_toAlgEquiv]
  rfl

/-! ### Bigraded DG algebra morphisms, functoriality, quasi-isomorphisms, and formality -/

section Functoriality

variable {R : Type uR} [CommRing R]

/-- A morphism of bigraded differential graded `R`-algebras: a `(ℤ × ℤ)`-graded `R`-algebra
homomorphism commuting with the differentials. -/
structure BigradedDGAlgHom {A : Type uA} {B : Type uB} [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] {𝒜 : ℤ × ℤ → Submodule R A} {ℬ : ℤ × ℤ → Submodule R B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}
    (hA : IsBigradedDGAlgebra 𝒜 dA) (hB : IsBigradedDGAlgebra ℬ dB)
    extends 𝒜 →ₐᵍ[R] ℬ where
  /-- A bigraded DG algebra morphism commutes with the differentials. -/
  map_d' (a : A) : dB (toGradedAlgHom a) = toGradedAlgHom (dA a)

namespace BigradedDGAlgHom

variable {A : Type uA} {B : Type uB} {C : Type uC} [Ring A] [Ring B] [Ring C]
  [Algebra R A] [Algebra R B] [Algebra R C]
  {𝒜 : ℤ × ℤ → Submodule R A} {ℬ : ℤ × ℤ → Submodule R B} {𝒞 : ℤ × ℤ → Submodule R C}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ] [GradedAlgebra 𝒞]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {dC : C →ₗ[R] C}
  {hA : IsBigradedDGAlgebra 𝒜 dA} {hB : IsBigradedDGAlgebra ℬ dB}
  {hC : IsBigradedDGAlgebra 𝒞 dC}

theorem toGradedAlgHom_injective :
    Function.Injective (toGradedAlgHom : BigradedDGAlgHom hA hB → 𝒜 →ₐᵍ[R] ℬ) := by
  rintro ⟨f, _⟩ ⟨g, _⟩ h
  cases h
  rfl

instance : FunLike (BigradedDGAlgHom hA hB) A B where
  coe f := f.toGradedAlgHom
  coe_injective _ _ h := toGradedAlgHom_injective <| GradedAlgHom.ext fun a ↦ congrFun h a

instance : GradedFunLike (BigradedDGAlgHom hA hB) 𝒜 ℬ where
  map_mem f := f.toGradedAlgHom.map_mem

instance : AlgHomClass (BigradedDGAlgHom hA hB) R A B where
  map_add f := f.toGradedAlgHom.map_add
  map_zero f := f.toGradedAlgHom.map_zero
  map_mul f := f.toGradedAlgHom.map_mul
  map_one f := f.toGradedAlgHom.map_one
  commutes f := f.toGradedAlgHom.commutes

@[ext]
theorem ext {f g : BigradedDGAlgHom hA hB} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h

@[simp]
theorem map_d (f : BigradedDGAlgHom hA hB) (a : A) : dB (f a) = f (dA a) :=
  f.map_d' a

/-- The identity morphism of a bigraded DG algebra. -/
@[expose]
protected def id (hA : IsBigradedDGAlgebra 𝒜 dA) : BigradedDGAlgHom hA hA where
  toGradedAlgHom := GradedAlgHom.id R 𝒜
  map_d' _ := rfl

@[simp, grind =]
theorem id_apply (hA : IsBigradedDGAlgebra 𝒜 dA) (a : A) : BigradedDGAlgHom.id hA a = a := rfl

/-- Composition of morphisms of bigraded DG algebras. -/
@[expose]
def comp (g : BigradedDGAlgHom hB hC) (f : BigradedDGAlgHom hA hB) : BigradedDGAlgHom hA hC where
  toGradedAlgHom := g.toGradedAlgHom.comp f.toGradedAlgHom
  map_d' a := by
    rw [GradedAlgHom.comp_apply, GradedAlgHom.comp_apply, g.map_d', f.map_d']

@[simp, grind =]
theorem comp_apply (g : BigradedDGAlgHom hB hC) (f : BigradedDGAlgHom hA hB) (a : A) :
    g.comp f a = g (f a) := rfl

end BigradedDGAlgHom

end Functoriality

end TauCeti

namespace PaperLib.Algebra.DifferentialGraded

open TauCeti

/-- Functorial action of even-weight shearing on a bigraded DG algebra morphism `f`. -/
@[expose]
def dgAlgHomSheared {R : Type uR} [CommRing R] {A : Type uA} {B : Type uB} [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] {𝒜 : ℤ × ℤ → Submodule R A} {ℬ : ℤ × ℤ → Submodule R B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}
    {hA : IsBigradedDGAlgebra 𝒜 dA} {hB : IsBigradedDGAlgebra ℬ dB}
    (f : BigradedDGAlgHom hA hB) {s : ℤ} (hs : Even s) :
    DGAlgHom (isDGAlgebra_sheared_of_even hA hs) (isDGAlgebra_sheared_of_even hB hs) where
  toGradedAlgHom :=
    { toAlgHom := f.toGradedAlgHom.toAlgHom
      map_mem := fun {n a} ha ↦
        shearedSubmodule_induction ha
          (fun p q hpq y hy ↦ by
            rw [← hpq]
            exact mem_shearedSubmodule_of_mem s (GradedFunLike.map_mem f hy))
          (by simp)
          (fun y z hy hz ↦ by rw [map_add]; exact add_mem hy hz) }
  map_d' := f.map_d'

end PaperLib.Algebra.DifferentialGraded

namespace TauCeti

open PaperLib.Algebra.DifferentialGraded

section Functoriality

variable {R : Type uR} [CommRing R] {A : Type uA} {B : Type uB} {C : Type uC}
  [Ring A] [Ring B] [Ring C] [Algebra R A] [Algebra R B] [Algebra R C]
  {𝒜 : ℤ × ℤ → Submodule R A} {ℬ : ℤ × ℤ → Submodule R B} {𝒞 : ℤ × ℤ → Submodule R C}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ] [GradedAlgebra 𝒞]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {dC : C →ₗ[R] C}
  {hA : IsBigradedDGAlgebra 𝒜 dA} {hB : IsBigradedDGAlgebra ℬ dB}
  {hC : IsBigradedDGAlgebra 𝒞 dC}

@[simp, grind =]
theorem dgAlgHom_sheared_apply (f : BigradedDGAlgHom hA hB) {s : ℤ} (hs : Even s) (a : A) :
    dgAlgHomSheared f hs a = f a := by
  rw [← DGAlgHom.coe_toGradedAlgHom]; rfl

/-- Even-weight shearing preserves identity morphisms. -/
@[simp]
theorem dgAlgHom_sheared_id (hA : IsBigradedDGAlgebra 𝒜 dA) {s : ℤ} (hs : Even s) :
    dgAlgHomSheared (BigradedDGAlgHom.id hA) hs =
      DGAlgHom.id (isDGAlgebra_sheared_of_even hA hs) := by ext a; simp

/-- Even-weight shearing preserves composition of morphisms. -/
@[simp]
theorem dgAlgHom_sheared_comp (g : BigradedDGAlgHom hB hC) (f : BigradedDGAlgHom hA hB)
    {s : ℤ} (hs : Even s) :
    dgAlgHomSheared (g.comp f) hs =
      (dgAlgHomSheared g hs).comp (dgAlgHomSheared f hs) := by ext a; simp

/-- A bigraded DG algebra morphism is a **quasi-isomorphism** if its induced cohomology map (at
shift `0`, equivalently at any even shift) is bijective. -/
@[expose]
def BigradedDGAlgHom.IsQuasiIso (f : BigradedDGAlgHom hA hB) : Prop :=
  DGAlgHom.IsQuasiIso (dgAlgHomSheared f Even.zero)

/-- Definitional equality for `BigradedDGAlgHom.IsQuasiIso`. -/
theorem BigradedDGAlgHom.isQuasiIso_def (f : BigradedDGAlgHom hA hB) :
    f.IsQuasiIso = DGAlgHom.IsQuasiIso (dgAlgHomSheared f Even.zero) := rfl

/-- Naturality of `cohomologyEquivSheared` with respect to bigraded DG algebra morphisms. -/
theorem cohomologyMap_dgAlgHom_sheared_comp_equiv (f : BigradedDGAlgHom hA hB)
    {s : ℤ} (hs : Even s) (x : hA.Cohomology) :
    (dgAlgHomSheared f hs).cohomologyMap (cohomologyEquivSheared hA hs x) =
      cohomologyEquivSheared hB hs ((dgAlgHomSheared f Even.zero).cohomologyMap x) := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [cohomologyEquivSheared_mk, DGAlgHom.cohomologyMap_mk, DGAlgHom.cohomologyMap_mk,
    cohomologyEquivSheared_mk]
  exact congrArg (Ideal.Quotient.mk _) (Subtype.ext <| by
    rw [DGAlgHom.cyclesMap_apply_coe, DGAlgHom.cyclesMap_apply_coe, dgAlgHom_sheared_apply,
      dgAlgHom_sheared_apply])

/-- **Quasi-isomorphism invariance under even-weight shearing**: for every even integer `s`,
`dgAlgHomSheared f hs` is a DG quasi-isomorphism if and only if `f` is a bigraded
quasi-isomorphism. -/
@[grind =]
theorem isQuasiIso_sheared_iff (f : BigradedDGAlgHom hA hB) {s : ℤ} (hs : Even s) :
    DGAlgHom.IsQuasiIso (dgAlgHomSheared f hs) ↔ f.IsQuasiIso := by
  rw [BigradedDGAlgHom.isQuasiIso_def, DGAlgHom.isQuasiIso_iff, DGAlgHom.isQuasiIso_iff]
  have hcomp : ⇑(dgAlgHomSheared f hs).cohomologyMap ∘ ⇑(cohomologyEquivSheared hA hs) =
      ⇑(cohomologyEquivSheared hB hs) ∘ ⇑(dgAlgHomSheared f Even.zero).cohomologyMap :=
    funext (cohomologyMap_dgAlgHom_sheared_comp_equiv f hs)
  have hA_bij : Function.Bijective ⇑(cohomologyEquivSheared hA hs) :=
    (cohomologyEquivSheared hA hs).bijective
  have hB_bij : Function.Bijective ⇑(cohomologyEquivSheared hB hs) :=
    (cohomologyEquivSheared hB hs).bijective
  constructor
  · intro h
    have h1 : Function.Bijective
        (⇑(dgAlgHomSheared f hs).cohomologyMap ∘ ⇑(cohomologyEquivSheared hA hs)) :=
      h.comp hA_bij
    rw [hcomp] at h1
    exact (hB_bij.of_comp_iff' _).mp h1
  · intro h
    have h1 : Function.Bijective
        (⇑(cohomologyEquivSheared hB hs) ∘ ⇑(dgAlgHomSheared f Even.zero).cohomologyMap) :=
      hB_bij.comp h
    rw [← hcomp] at h1
    exact (hA_bij.of_comp_iff _).mp h1

end Functoriality

section BigradedFormality

/-- Equivalence relation generated by quasi-isomorphisms of bigraded DG `R`-algebras in the same
universe `uA`. -/
inductive HasBigradedDGQuasiIsoZigZag {R : Type uR} [CommRing R] :
    ∀ {A : Type uA} [Ring A] [Algebra R A] {𝒜 : ℤ × ℤ → Submodule R A} [GradedAlgebra 𝒜]
      {dA : A →ₗ[R] A}, IsBigradedDGAlgebra 𝒜 dA →
      ∀ {B : Type uA} [Ring B] [Algebra R B] {ℬ : ℤ × ℤ → Submodule R B} [GradedAlgebra ℬ]
      {dB : B →ₗ[R] B}, IsBigradedDGAlgebra ℬ dB → Prop
  | refl {A : Type uA} [Ring A] [Algebra R A] {𝒜 : ℤ × ℤ → Submodule R A} [GradedAlgebra 𝒜]
      {dA : A →ₗ[R] A} (hA : IsBigradedDGAlgebra 𝒜 dA) :
      HasBigradedDGQuasiIsoZigZag hA hA
  | of_hom {A B : Type uA} [Ring A] [Ring B] [Algebra R A] [Algebra R B]
      {𝒜 : ℤ × ℤ → Submodule R A} {ℬ : ℤ × ℤ → Submodule R B}
      [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
      {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}
      {hA : IsBigradedDGAlgebra 𝒜 dA} {hB : IsBigradedDGAlgebra ℬ dB}
      (f : BigradedDGAlgHom hA hB) (hf : f.IsQuasiIso) :
      HasBigradedDGQuasiIsoZigZag hA hB
  | symm {A B : Type uA} [Ring A] [Ring B] [Algebra R A] [Algebra R B]
      {𝒜 : ℤ × ℤ → Submodule R A} {ℬ : ℤ × ℤ → Submodule R B}
      [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
      {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}
      {hA : IsBigradedDGAlgebra 𝒜 dA} {hB : IsBigradedDGAlgebra ℬ dB} :
      HasBigradedDGQuasiIsoZigZag hA hB → HasBigradedDGQuasiIsoZigZag hB hA
  | trans {A B C : Type uA} [Ring A] [Ring B] [Ring C]
      [Algebra R A] [Algebra R B] [Algebra R C]
      {𝒜 : ℤ × ℤ → Submodule R A} {ℬ : ℤ × ℤ → Submodule R B} {𝒞 : ℤ × ℤ → Submodule R C}
      [GradedAlgebra 𝒜] [GradedAlgebra ℬ] [GradedAlgebra 𝒞]
      {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {dC : C →ₗ[R] C}
      {hA : IsBigradedDGAlgebra 𝒜 dA} {hB : IsBigradedDGAlgebra ℬ dB}
      {hC : IsBigradedDGAlgebra 𝒞 dC} :
      HasBigradedDGQuasiIsoZigZag hA hB → HasBigradedDGQuasiIsoZigZag hB hC →
      HasBigradedDGQuasiIsoZigZag hA hC

variable {R : Type uR} [CommRing R]

/-- A bigraded DG `R`-algebra is **bigraded formal** if it is connected to its zero-differential
bigraded cohomology DG algebra by a zig-zag of bigraded DG quasi-isomorphisms. -/
@[expose]
def IsBigradedDGAlgebra.IsBigradedFormal {A : Type uA} [Ring A] [Algebra R A]
    {𝒜 : ℤ × ℤ → Submodule R A} [GradedAlgebra 𝒜] {dA : A →ₗ[R] A}
    (hA : IsBigradedDGAlgebra 𝒜 dA) : Prop :=
  HasBigradedDGQuasiIsoZigZag hA (isBigradedDGAlgebra_zero hA.bigradedCohomologyGrading)

/-- Definitional equality for `IsBigradedDGAlgebra.IsBigradedFormal`. -/
theorem IsBigradedDGAlgebra.isBigradedFormal_def {A : Type uA} [Ring A] [Algebra R A]
    {𝒜 : ℤ × ℤ → Submodule R A} [GradedAlgebra 𝒜] {dA : A →ₗ[R] A}
    (hA : IsBigradedDGAlgebra 𝒜 dA) :
    hA.IsBigradedFormal =
      HasBigradedDGQuasiIsoZigZag hA (isBigradedDGAlgebra_zero hA.bigradedCohomologyGrading) := rfl

@[simp, grind =]
theorem IsBigradedDGAlgebra.isBigradedFormal_iff {A : Type uA} [Ring A] [Algebra R A]
    {𝒜 : ℤ × ℤ → Submodule R A} [GradedAlgebra 𝒜] {dA : A →ₗ[R] A}
    (hA : IsBigradedDGAlgebra 𝒜 dA) :
    hA.IsBigradedFormal ↔
      HasBigradedDGQuasiIsoZigZag hA (isBigradedDGAlgebra_zero hA.bigradedCohomologyGrading) :=
  Iff.rfl

/-- Every zero-differential bigraded DG algebra is bigraded formal. -/
theorem IsBigradedDGAlgebra.IsBigradedFormal.of_zero {A : Type uA} [Ring A] [Algebra R A]
    (𝒜 : ℤ × ℤ → Submodule R A) [GradedAlgebra 𝒜] :
    (isBigradedDGAlgebra_zero 𝒜).IsBigradedFormal := by
  let h0 := isBigradedDGAlgebra_zero 𝒜
  let f : BigradedDGAlgHom h0 (isBigradedDGAlgebra_zero h0.bigradedCohomologyGrading) :=
    { toGradedAlgHom :=
        { toAlgHom := (algEquivCohomologyOfZero (shearedSubmodule 𝒜 0)).toAlgHom
          map_mem := fun {pq a} ha ↦ h0.mem_bigradedCohomologyGrading.mpr
            ⟨⟨a, (isDGAlgebra_sheared_of_even h0 Even.zero).mem_cycles.mpr rfl⟩, ha,
              (algEquivCohomologyOfZero_apply (shearedSubmodule 𝒜 0) a).symm⟩ }
      map_d' := fun _ ↦ by rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero] }
  have hbij : Function.Bijective (dgAlgHomSheared f Even.zero) := by
    have hfn : ⇑(dgAlgHomSheared f Even.zero) =
        ⇑(algEquivCohomologyOfZero (shearedSubmodule 𝒜 0)) := funext fun a ↦ by
      rw [dgAlgHom_sheared_apply]
      rfl
    rw [hfn]
    exact (algEquivCohomologyOfZero (shearedSubmodule 𝒜 0)).bijective
  have hf : f.IsQuasiIso := by
    rw [BigradedDGAlgHom.isQuasiIso_def, ← DGAlgEquiv.toDGAlgHom_ofBijective _ hbij]
    exact (DGAlgEquiv.ofBijective (dgAlgHomSheared f Even.zero) hbij).isQuasiIso
  exact HasBigradedDGQuasiIsoZigZag.of_hom f hf

/-- Even-weight shearing transports a bigraded zig-zag of quasi-isomorphisms to a `ℤ`-graded
zig-zag of DG quasi-isomorphisms. -/
theorem HasBigradedDGQuasiIsoZigZag.sheared {A B : Type uA} [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] {𝒜 : ℤ × ℤ → Submodule R A} {ℬ : ℤ × ℤ → Submodule R B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}
    {hA : IsBigradedDGAlgebra 𝒜 dA} {hB : IsBigradedDGAlgebra ℬ dB}
    (hz : HasBigradedDGQuasiIsoZigZag hA hB) {s : ℤ} (hs : Even s) :
    HasDGQuasiIsoZigZag (isDGAlgebra_sheared_of_even hA hs)
      (isDGAlgebra_sheared_of_even hB hs) := by
  induction hz with
  | refl _ => exact HasDGQuasiIsoZigZag.refl _
  | of_hom f hf =>
    exact HasDGQuasiIsoZigZag.of_hom (dgAlgHomSheared f hs)
      ((isQuasiIso_sheared_iff f hs).mpr hf)
  | symm _ ih => exact HasDGQuasiIsoZigZag.symm ih
  | trans _ _ ih₁ ih₂ => exact HasDGQuasiIsoZigZag.trans ih₁ ih₂

/-- **Formality preservation under even-weight shearing**: if a bigraded DG `R`-algebra `hA` is
bigraded formal, then for every even integer `s` (in particular `s = 2 * k`), the sheared DG
algebra `isDGAlgebra_sheared_of_even hA hs` is formal (connected by a zig-zag of DG
quasi-isomorphisms to its zero-differential cohomology DG algebra). -/
theorem isFormal_sheared_of_isFormal {A : Type uA} [Ring A] [Algebra R A]
    {𝒜 : ℤ × ℤ → Submodule R A} [GradedAlgebra 𝒜] {dA : A →ₗ[R] A}
    (hA : IsBigradedDGAlgebra 𝒜 dA) (hf : hA.IsBigradedFormal) {s : ℤ} (hs : Even s) :
    HasDGQuasiIsoZigZag (isDGAlgebra_sheared_of_even hA hs)
      (isDGAlgebra_zero (isDGAlgebra_sheared_of_even hA hs).cohomologyGrading) :=
  HasDGQuasiIsoZigZag.trans (hf.sheared hs)
    (HasDGQuasiIsoZigZag.of_equiv (dgAlgEquivShearedCohomology hA hs))

end BigradedFormality

/-! ### Concrete positive witness and odd-shearing sharpness counterexample -/

section Witnesses

/-- **Positive witness**: `MvPolynomial (Fin 1) ℚ` with generator `X 0` in bidegree `(2, 1)` and
zero differential is a nontrivial bigraded formal DG algebra; shearing by `s = 2` (`k = 1`)
produces a formal DG algebra with nontrivial cohomology that places `X 0 ≠ 0` in degree `4` (and
not in degree `2`). -/
theorem mvPolynomial_fin1_bideg21_sheared_witness :
    let w : Fin 1 → ℤ × ℤ := fun _ ↦ (2, 1)
    let _ : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule ℚ w) :=
      MvPolynomial.weightedGradedAlgebra ℚ w
    let h := isBigradedDGAlgebra_zero (MvPolynomial.weightedHomogeneousSubmodule ℚ w)
    (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ≠ 0 ∧
      (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ∈
        shearedSubmodule (MvPolynomial.weightedHomogeneousSubmodule ℚ w) 2 4 ∧
      (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ∉
        shearedSubmodule (MvPolynomial.weightedHomogeneousSubmodule ℚ w) 2 2 ∧
      Nontrivial (h.sheared 1).Cohomology ∧
      HasDGQuasiIsoZigZag (h.sheared 1) (isDGAlgebra_zero (h.sheared 1).cohomologyGrading) := by
  let w : Fin 1 → ℤ × ℤ := fun _ ↦ (2, 1)
  let _ : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule ℚ w) :=
    MvPolynomial.weightedGradedAlgebra ℚ w
  let h := isBigradedDGAlgebra_zero (MvPolynomial.weightedHomogeneousSubmodule ℚ w)
  have hXne : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ≠ 0 := MvPolynomial.X_ne_zero 0
  have hX_bideg : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ∈
      MvPolynomial.weightedHomogeneousSubmodule ℚ w (2, 1) :=
    MvPolynomial.isWeightedHomogeneous_X ℚ w 0
  have hX4 : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ∈
      shearedSubmodule (MvPolynomial.weightedHomogeneousSubmodule ℚ w) 2 4 := by
    have := mem_shearedSubmodule_of_mem 2 hX_bideg
    simpa using this
  have hXnot2 : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ∉
      shearedSubmodule (MvPolynomial.weightedHomogeneousSubmodule ℚ w) 2 2 := by
    intro hmem
    have hcomp := (mem_shearedSubmodule_iff.mp hmem) (2, 1) (by decide)
    rw [DirectSum.decompose_of_mem_same _ hX_bideg] at hcomp
    exact hXne hcomp
  have hnt : Nontrivial (h.sheared 1).Cohomology :=
    (algEquivCohomologyOfZero (shearedSubmodule (MvPolynomial.weightedHomogeneousSubmodule ℚ w)
      (2 * 1))).toEquiv.symm.nontrivial
  have hform : HasDGQuasiIsoZigZag (h.sheared 1)
      (isDGAlgebra_zero (h.sheared 1).cohomologyGrading) :=
    isFormal_sheared_of_isFormal h (IsBigradedDGAlgebra.IsBigradedFormal.of_zero _) (even_two_mul 1)
  exact ⟨hXne, hX4, hXnot2, hnt, hform⟩

private abbrev RawBiTsze := TrivSqZeroExt (TrivSqZeroExt ℚ ℚ) (TrivSqZeroExt ℚ ℚ)

private def biTsze : Type := RawBiTsze

private noncomputable instance : Ring biTsze :=
  inferInstanceAs (Ring RawBiTsze)

private noncomputable instance : Algebra ℚ biTsze :=
  inferInstanceAs (Algebra ℚ RawBiTsze)

private instance : Nontrivial biTsze :=
  inferInstanceAs (Nontrivial RawBiTsze)

private def biTsze.of (x : RawBiTsze) : biTsze := x

private def biTsze.to (x : biTsze) : RawBiTsze := x

@[ext]
private theorem biTsze.ext {x y : biTsze} (h : x.to = y.to) : x = y := h

@[simp]
private theorem biTsze.to_of (x : RawBiTsze) : (biTsze.of x).to = x := rfl

@[simp]
private theorem biTsze.to_zero : (0 : biTsze).to = 0 := rfl

@[simp]
private theorem biTsze.to_one : (1 : biTsze).to = 1 := rfl

@[simp]
private theorem biTsze.to_add (x y : biTsze) : (x + y).to = x.to + y.to := rfl

@[simp]
private theorem biTsze.to_neg (x : biTsze) : (-x).to = -x.to := rfl

@[simp]
private theorem biTsze.to_mul (x y : biTsze) : (x * y).to = x.to * y.to := rfl

@[simp]
private theorem biTsze.to_smul (r : ℚ) (x : biTsze) :
    (r • x).to = TrivSqZeroExt.inl (TrivSqZeroExt.inl r) * x.to := by
  have hsmul : (r • x).to = algebraMap ℚ RawBiTsze r * x.to := Algebra.smul_def r x.to
  rw [hsmul, TrivSqZeroExt.algebraMap_eq_inl', TrivSqZeroExt.algebraMap_eq_inl]

private def biTszePiece (pq : ℤ × ℤ) : Submodule ℚ biTsze where
  carrier := {x | (pq ≠ (0, 0) → x.to.fst.fst = 0) ∧ (pq ≠ (0, 1) → x.to.fst.snd = 0) ∧
    (pq ≠ (-1, 0) → x.to.snd.fst = 0) ∧ (pq ≠ (-1, 1) → x.to.snd.snd = 0)}
  zero_mem' := by simp
  add_mem' := fun ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ ↦
    ⟨fun h ↦ by simp [a1 h, b1 h], fun h ↦ by simp [a2 h, b2 h],
     fun h ↦ by simp [a3 h, b3 h], fun h ↦ by simp [a4 h, b4 h]⟩
  smul_mem' := fun r _ ⟨a1, a2, a3, a4⟩ ↦
    ⟨fun h ↦ by simp [a1 h], fun h ↦ by simp [a2 h],
     fun h ↦ by simp [a3 h], fun h ↦ by simp [a4 h]⟩

private theorem mem_biTszePiece {pq : ℤ × ℤ} {x : biTsze} :
    x ∈ biTszePiece pq ↔ (pq ≠ (0, 0) → x.to.fst.fst = 0) ∧ (pq ≠ (0, 1) → x.to.fst.snd = 0) ∧
      (pq ≠ (-1, 0) → x.to.snd.fst = 0) ∧ (pq ≠ (-1, 1) → x.to.snd.snd = 0) :=
  Iff.rfl

private def mkRawBiTsze (a b c d : ℚ) : RawBiTsze :=
  ⟨⟨a, b⟩, ⟨c, d⟩⟩

@[simp]
private theorem mkRawBiTsze_fst_fst (a b c d : ℚ) : (mkRawBiTsze a b c d).fst.fst = a := rfl

@[simp]
private theorem mkRawBiTsze_fst_snd (a b c d : ℚ) : (mkRawBiTsze a b c d).fst.snd = b := rfl

@[simp]
private theorem mkRawBiTsze_snd_fst (a b c d : ℚ) : (mkRawBiTsze a b c d).snd.fst = c := rfl

@[simp]
private theorem mkRawBiTsze_snd_snd (a b c d : ℚ) : (mkRawBiTsze a b c d).snd.snd = d := rfl

@[instance_reducible]
private noncomputable def gradedAlgebraBiTsze : GradedAlgebra biTszePiece := by
  classical
  let mk (pq : ℤ × ℤ) (f : biTsze → RawBiTsze) (hz : f 0 = 0)
      (ha : ∀ x y, f (x + y) = f x + f y)
      (hm : ∀ x, biTsze.of (f x) ∈ biTszePiece pq) : biTsze →+ ⨁ p : ℤ × ℤ, biTszePiece p :=
    (DirectSum.of (fun p ↦ biTszePiece p) pq).comp
      { toFun := fun x ↦ ⟨biTsze.of (f x), hm x⟩
        map_zero' := Subtype.ext (biTsze.ext hz)
        map_add' := fun x y ↦ Subtype.ext (biTsze.ext (ha x y)) }
  let d00 := mk (0, 0) (fun x ↦ TrivSqZeroExt.inl (TrivSqZeroExt.inl x.to.fst.fst))
    (by simp) (fun _ _ ↦ by ext <;> simp) (fun _ ↦ by simp [mem_biTszePiece])
  let d01 := mk (0, 1) (fun x ↦ TrivSqZeroExt.inl (TrivSqZeroExt.inr x.to.fst.snd))
    (by simp) (fun _ _ ↦ by ext <;> simp) (fun _ ↦ by simp [mem_biTszePiece])
  let dm10 := mk (-1, 0) (fun x ↦ TrivSqZeroExt.inr (TrivSqZeroExt.inl x.to.snd.fst))
    (by simp) (fun _ _ ↦ by ext <;> simp) (fun _ ↦ by simp [mem_biTszePiece])
  let dm11 := mk (-1, 1) (fun x ↦ TrivSqZeroExt.inr (TrivSqZeroExt.inr x.to.snd.snd))
    (by simp) (fun _ _ ↦ by ext <;> simp) (fun _ ↦ by simp [mem_biTszePiece])
  let dec : biTsze →+ ⨁ pq : ℤ × ℤ, biTszePiece pq := d00 + d01 + dm10 + dm11
  refine
    { one_mem := by
        rw [mem_biTszePiece]
        refine ⟨fun h ↦ absurd rfl h, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
      mul_mem := fun {i j a b} ha hb ↦ ?_
      decompose' := dec
      left_inv := fun x ↦ by
        simp only [dec, map_add, DirectSum.coeAddMonoidHom_of, AddMonoidHom.add_apply,
          d00, d01, dm10, dm11, mk, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        ext <;> simp
      right_inv := fun s ↦ ?_ }
  · obtain ⟨a1, a2, a3, a4⟩ := mem_biTszePiece.mp ha
    obtain ⟨b1, b2, b3, b4⟩ := mem_biTszePiece.mp hb
    have hprod : ∀ (u v : ℤ × ℤ) {x y : ℚ}, (i ≠ u → x = 0) → (j ≠ v → y = 0) →
        i + j ≠ u + v → x * y = 0 := fun u v {x y} hx hy hij ↦ by
      by_cases hi : i = u
      · rw [hy (fun hj ↦ hij (by rw [hi, hj])), mul_zero]
      · rw [hx hi, zero_mul]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · simp only [biTsze.to_mul, TrivSqZeroExt.fst_mul]
      exact hprod (0, 0) (0, 0) a1 b1 (by simpa using h)
    · simp only [biTsze.to_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, smul_eq_mul,
        op_smul_eq_mul]
      rw [hprod (0, 0) (0, 1) a1 b2 (by simpa using h),
        hprod (0, 1) (0, 0) a2 b1 (by simpa using h), add_zero]
    · simp only [biTsze.to_mul, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add,
        smul_eq_mul, op_smul_eq_mul, TrivSqZeroExt.fst_mul]
      rw [hprod (0, 0) (-1, 0) a1 b3 (by simpa using h),
        hprod (-1, 0) (0, 0) a3 b1 (by simpa using h), add_zero]
    · simp only [biTsze.to_mul, TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_add,
        smul_eq_mul, op_smul_eq_mul]
      rw [hprod (0, 0) (-1, 1) a1 b4 (by simpa using h),
        hprod (0, 1) (-1, 0) a2 b3 (by rwa [show ((0 : ℤ), (1 : ℤ)) + (-1, 0) = (-1, 1) by decide]),
        hprod (-1, 0) (0, 1) a3 b2 (by rwa [show ((-1 : ℤ), (0 : ℤ)) + (0, 1) = (-1, 1) by decide]),
        hprod (-1, 1) (0, 0) a4 b1 (by simpa using h)]
      simp
  · induction s using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | of k x =>
      obtain ⟨h1, h2, h3, h4⟩ := mem_biTszePiece.mp x.2
      have hof : ∀ {y : biTszePiece k}, (y : biTsze) = (x : biTsze) →
          DirectSum.of (fun p ↦ biTszePiece p) k y = DirectSum.of (fun p ↦ biTszePiece p) k x :=
        fun hy ↦ congrArg _ (Subtype.ext hy)
      have hof0 : ∀ {pq : ℤ × ℤ} (y : biTszePiece pq), (y : biTsze) = 0 →
          DirectSum.of (fun p ↦ biTszePiece p) pq y = 0 :=
        fun y hy ↦ by have hy' : y = 0 := Subtype.ext hy; rw [hy', map_zero]
      simp only [DirectSum.coeAddMonoidHom_of, dec, AddMonoidHom.add_apply, d00, d01, dm10,
        dm11, mk, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      by_cases hk1 : k = (0, 0)
      · subst hk1
        have e2 : (x : biTsze).to.fst.snd = 0 := h2 (by decide)
        have e3 : (x : biTsze).to.snd.fst = 0 := h3 (by decide)
        have e4 : (x : biTsze).to.snd.snd = 0 := h4 (by decide)
        have m0 : (⟨biTsze.of (TrivSqZeroExt.inl (TrivSqZeroExt.inl (x : biTsze).to.fst.fst)),
            by simp [mem_biTszePiece]⟩ : biTszePiece (0, 0)).1 = (x : biTsze) := by
          apply biTsze.ext; apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext
          · rfl
          · exact e2.symm
          · exact e3.symm
          · exact e4.symm
        have m1 : (⟨biTsze.of (TrivSqZeroExt.inl (TrivSqZeroExt.inr (x : biTsze).to.fst.snd)),
            by simp [mem_biTszePiece]⟩ : biTszePiece (0, 1)).1 = 0 := by
          apply biTsze.ext; apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp [e2]
        have m2 : (⟨biTsze.of (TrivSqZeroExt.inr (TrivSqZeroExt.inl (x : biTsze).to.snd.fst)),
            by simp [mem_biTszePiece]⟩ : biTszePiece (-1, 0)).1 = 0 := by
          apply biTsze.ext; apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp [e3]
        have m3 : (⟨biTsze.of (TrivSqZeroExt.inr (TrivSqZeroExt.inr (x : biTsze).to.snd.snd)),
            by simp [mem_biTszePiece]⟩ : biTszePiece (-1, 1)).1 = 0 := by
          apply biTsze.ext; apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp [e4]
        rw [hof m0, hof0 _ m1, hof0 _ m2, hof0 _ m3, add_zero, add_zero, add_zero]
      by_cases hk2 : k = (0, 1)
      · subst hk2
        have e1 : (x : biTsze).to.fst.fst = 0 := h1 (by decide)
        have e3 : (x : biTsze).to.snd.fst = 0 := h3 (by decide)
        have e4 : (x : biTsze).to.snd.snd = 0 := h4 (by decide)
        have m0 : (⟨biTsze.of (TrivSqZeroExt.inl (TrivSqZeroExt.inl (x : biTsze).to.fst.fst)),
            by simp [mem_biTszePiece]⟩ : biTszePiece (0, 0)).1 = 0 := by
          apply biTsze.ext; apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp [e1]
        have m1 : (⟨biTsze.of (TrivSqZeroExt.inl (TrivSqZeroExt.inr (x : biTsze).to.fst.snd)),
            by simp [mem_biTszePiece]⟩ : biTszePiece (0, 1)).1 = (x : biTsze) := by
          apply biTsze.ext; apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext
          · exact e1.symm
          · rfl
          · exact e3.symm
          · exact e4.symm
        have m2 : (⟨biTsze.of (TrivSqZeroExt.inr (TrivSqZeroExt.inl (x : biTsze).to.snd.fst)),
            by simp [mem_biTszePiece]⟩ : biTszePiece (-1, 0)).1 = 0 := by
          apply biTsze.ext; apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp [e3]
        have m3 : (⟨biTsze.of (TrivSqZeroExt.inr (TrivSqZeroExt.inr (x : biTsze).to.snd.snd)),
            by simp [mem_biTszePiece]⟩ : biTszePiece (-1, 1)).1 = 0 := by
          apply biTsze.ext; apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp [e4]
        rw [hof0 _ m0, hof m1, hof0 _ m2, hof0 _ m3, zero_add, add_zero, add_zero]
      by_cases hk3 : k = (-1, 0)
      · subst hk3
        have e1 : (x : biTsze).to.fst.fst = 0 := h1 (by decide)
        have e2 : (x : biTsze).to.fst.snd = 0 := h2 (by decide)
        have e4 : (x : biTsze).to.snd.snd = 0 := h4 (by decide)
        have m0 : (⟨biTsze.of (TrivSqZeroExt.inl (TrivSqZeroExt.inl (x : biTsze).to.fst.fst)),
            by simp [mem_biTszePiece]⟩ : biTszePiece (0, 0)).1 = 0 := by
          apply biTsze.ext; apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp [e1]
        have m1 : (⟨biTsze.of (TrivSqZeroExt.inl (TrivSqZeroExt.inr (x : biTsze).to.fst.snd)),
            by simp [mem_biTszePiece]⟩ : biTszePiece (0, 1)).1 = 0 := by
          apply biTsze.ext; apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp [e2]
        have m2 : (⟨biTsze.of (TrivSqZeroExt.inr (TrivSqZeroExt.inl (x : biTsze).to.snd.fst)),
            by simp [mem_biTszePiece]⟩ : biTszePiece (-1, 0)).1 = (x : biTsze) := by
          apply biTsze.ext; apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext
          · exact e1.symm
          · exact e2.symm
          · rfl
          · exact e4.symm
        have m3 : (⟨biTsze.of (TrivSqZeroExt.inr (TrivSqZeroExt.inr (x : biTsze).to.snd.snd)),
            by simp [mem_biTszePiece]⟩ : biTszePiece (-1, 1)).1 = 0 := by
          apply biTsze.ext; apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp [e4]
        rw [hof0 _ m0, hof0 _ m1, hof m2, hof0 _ m3, zero_add, zero_add, add_zero]
      by_cases hk4 : k = (-1, 1)
      · subst hk4
        have e1 : (x : biTsze).to.fst.fst = 0 := h1 (by decide)
        have e2 : (x : biTsze).to.fst.snd = 0 := h2 (by decide)
        have e3 : (x : biTsze).to.snd.fst = 0 := h3 (by decide)
        have m0 : (⟨biTsze.of (TrivSqZeroExt.inl (TrivSqZeroExt.inl (x : biTsze).to.fst.fst)),
            by simp [mem_biTszePiece]⟩ : biTszePiece (0, 0)).1 = 0 := by
          apply biTsze.ext; apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp [e1]
        have m1 : (⟨biTsze.of (TrivSqZeroExt.inl (TrivSqZeroExt.inr (x : biTsze).to.fst.snd)),
            by simp [mem_biTszePiece]⟩ : biTszePiece (0, 1)).1 = 0 := by
          apply biTsze.ext; apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp [e2]
        have m2 : (⟨biTsze.of (TrivSqZeroExt.inr (TrivSqZeroExt.inl (x : biTsze).to.snd.fst)),
            by simp [mem_biTszePiece]⟩ : biTszePiece (-1, 0)).1 = 0 := by
          apply biTsze.ext; apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp [e3]
        have m3 : (⟨biTsze.of (TrivSqZeroExt.inr (TrivSqZeroExt.inr (x : biTsze).to.snd.snd)),
            by simp [mem_biTszePiece]⟩ : biTszePiece (-1, 1)).1 = (x : biTsze) := by
          apply biTsze.ext; apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext
          · exact e1.symm
          · exact e2.symm
          · exact e3.symm
          · rfl
        rw [hof0 _ m0, hof0 _ m1, hof0 _ m2, hof m3, zero_add, zero_add, zero_add]
      · have hx0 : x = 0 := Subtype.ext (biTsze.ext (TrivSqZeroExt.ext
          (TrivSqZeroExt.ext (h1 hk1) (h2 hk2)) (TrivSqZeroExt.ext (h3 hk3) (h4 hk4))))
        subst hx0
        rw [hof0 _ rfl, hof0 _ rfl, hof0 _ rfl, hof0 _ rfl, map_zero, add_zero, add_zero, add_zero]

private noncomputable def biTszeDiff : biTsze →ₗ[ℚ] biTsze where
  toFun x := biTsze.of (TrivSqZeroExt.inl x.to.snd)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

private theorem isBigradedDGAlgebra_biTsze :
    @IsBigradedDGAlgebra ℚ biTsze _ _ _ biTszePiece gradedAlgebraBiTsze biTszeDiff := by
  let _ := gradedAlgebraBiTsze
  refine
    { map_mem := fun {p q a} ha ↦ ?_
      sq_zero := fun _ ↦ by ext <;> simp [biTszeDiff]
      leibniz := fun {p q a} ha b ↦ ?_ }
  · obtain ⟨_, _, a3, a4⟩ := mem_biTszePiece.mp ha
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
    · exact a3 fun hpq ↦ h (by cases hpq; simp)
    · exact a4 fun hpq ↦ h (by cases hpq; simp)
  · obtain ⟨a1, a2, a3, a4⟩ := mem_biTszePiece.mp ha
    by_cases hp0 : p = 0
    · subst hp0
      have h3 : a.to.snd.fst = 0 := a3 fun h ↦ by cases h
      have h4 : a.to.snd.snd = 0 := a4 fun h ↦ by cases h
      ext <;> simp [biTszeDiff, h3, h4]
    by_cases hpm1 : p = -1
    · subst hpm1
      have h1 : a.to.fst.fst = 0 := a1 fun h ↦ by cases h
      have h2 : a.to.fst.snd = 0 := a2 fun h ↦ by cases h
      ext <;> simp [biTszeDiff, h1, h2, mul_comm]
    · have ha0 : a = 0 := by
        ext <;> simp [a1 (fun h ↦ hp0 (congrArg Prod.fst h)),
          a2 (fun h ↦ hp0 (congrArg Prod.fst h)),
          a3 (fun h ↦ hpm1 (congrArg Prod.fst h)),
          a4 (fun h ↦ hpm1 (congrArg Prod.fst h))]
      subst ha0; simp

/-- **Sharpness counterexample (odd shearing fails the Koszul-signed Leibniz law)**: over `ℚ`,
the nontrivial bigraded DG algebra `TrivSqZeroExt (TrivSqZeroExt ℚ ℚ) (TrivSqZeroExt ℚ ℚ)` with
`d(f, g) = (g, 0)` satisfies `IsBigradedDGAlgebra` (so every even shearing yields a DG algebra),
yet for every odd integer `s` (in particular `s = 1`), `shearedSubmodule 𝒜 s` fails
`IsDGAlgebra` because the Koszul sign on `a ∈ 𝒜 (0, 1)` flips from `(-1)^0 = 1` to
`(-1)^(0 + s * 1) = -1`. -/
theorem exists_bigradedDGAlgebra_not_isDGAlgebra_odd_sheared_witness :
    ∃ (A : Type) (instR : Ring A) (instA : Algebra ℚ A)
      (𝒜 : ℤ × ℤ → @Submodule ℚ A _ _ (@Algebra.toModule ℚ A _ instR.toSemiring instA))
      (instG : @GradedAlgebra (ℤ × ℤ) ℚ A _ _ _ instR.toSemiring instA 𝒜)
      (d : @LinearMap ℚ ℚ _ _ (.id ℚ) A A _ _
        (@Algebra.toModule ℚ A _ instR.toSemiring instA)
        (@Algebra.toModule ℚ A _ instR.toSemiring instA)),
      Nontrivial A ∧
      @IsBigradedDGAlgebra ℚ A _ instR instA 𝒜 instG d ∧
      (∀ s : ℤ, Odd s → ¬ @IsDGAlgebra ℚ A _ instR instA
        (@shearedSubmodule ℚ A _ instR instA 𝒜 s)
        (@instGradedAlgebraShearedSubmodule ℚ A _ instR instA 𝒜 instG s) d) := by
  let _ := gradedAlgebraBiTsze
  refine ⟨biTsze, inferInstance, inferInstance, biTszePiece, gradedAlgebraBiTsze, biTszeDiff,
    inferInstance, isBigradedDGAlgebra_biTsze, fun s hs hdg ↦ ?_⟩
  let a : biTsze := biTsze.of (TrivSqZeroExt.inl (TrivSqZeroExt.inr 1))
  let b : biTsze := biTsze.of (TrivSqZeroExt.inr (TrivSqZeroExt.inl 1))
  have ha : a ∈ shearedSubmodule biTszePiece s s := by
    have ha01 : a ∈ biTszePiece (0, 1) := by simp [a, mem_biTszePiece]
    simpa using mem_shearedSubmodule_of_mem s ha01
  have hleib := hdg.leibniz ha b
  obtain ⟨k, rfl⟩ := hs
  have hneg : (2 * k + 1 : ℤ).negOnePow = -1 := by simp [Int.negOnePow_add]
  rw [hneg, Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul] at hleib
  have hfst := congrArg (fun x : biTsze ↦ x.to.fst.snd) hleib
  simp only [a, b, biTszeDiff, biTsze.to_mul, biTsze.to_add, biTsze.to_neg, biTsze.to_of,
    TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_neg,
    TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr] at hfst
  norm_num at hfst

end Witnesses

end TauCeti
