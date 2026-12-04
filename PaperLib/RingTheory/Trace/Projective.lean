/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Algebra.DualNumber.Basic
public import TauCeti.RingTheory.Trace.Projective

import Mathlib.RingTheory.DualNumber

/-!
# Projective Algebra Traces, Finite Products, and Scalar Towers

Building on `TauCeti.RingTheory.Trace.Projective`, this module develops the algebraic calculus of
the projective endomorphism trace `LinearMap.projectiveTrace`, the projective algebra trace
`Algebra.projectiveTrace`, and the symmetric projective trace pairing `Algebra.projectiveTraceForm`
across finite products, scalar towers, nilpotent elements, and ideal quotients:

1. **Symmetry, Frobenius associativity, and isomorphism invariance**: over any commutative semiring
   `R`, the projective trace pairing $B_{S/R}(x, y) = \mathrm{Tr}_{S/R}(x y)$ is symmetric and
   Frobenius-associative, and `R`-algebra equivalences preserve $B_{S/R}$, left-separability,
   nondegeneracy, and perfection (`Function.Bijective`).
2. **Finite dependent product projectivity, traces, and trace pairings**: finite dependent products
   of projective modules over any semiring are projective, endomorphism and algebra traces
   decompose as sums of coordinate traces, and left-separability, nondegeneracy, and perfection of
   $B_{S/R}$ hold on a finite or binary product if and only if they hold on each factor.
3. **Scalar-tower transitivity and metric adjointness**: rank-one tensor induction and trace
   cyclicity establish $\mathrm{tr}_R(f|_R) = \mathrm{Tr}_{A/R}(\mathrm{tr}_A(f))$ and
   transitivity $\mathrm{Tr}_{S/R}(\mathrm{Tr}_{T/S}(x)) = \mathrm{Tr}_{T/R}(x)$ over arbitrary
   commutative semirings, realizing $\mathrm{Tr}_{T/S}$ as the metric adjoint of $\iota_{S,T}$.
4. **Nilpotence, reducedness descent, ideal-quotient reduction, and separation witnesses**: over
   commutative rings, nilpotent elements have nilpotent projective trace, left-separability over a
   reduced base forces reducedness, reduction modulo any ideal $I \subseteq R$ commutes with
   `Algebra.projectiveTrace`, and concrete nontrivial witnesses separate non-free clopen quotients
   $(\mathbb{Q} \times \mathbb{Q}) / ((0, 1))$ (perfect `projectiveTraceForm`, `¬ Module.Free`,
   vanishing basis `Algebra.trace`) from ramified dual numbers $\mathbb{Q}[\varepsilon]$
   ($\mathrm{Tr}(1) = 2$, $\varepsilon \ne 0$ in the radical of `projectiveTraceForm`).

All results are proved unconditionally under standard Lean axioms.

## Main results

* `Module.Projective.pi`: finite dependent products of projective modules over a semiring are
  projective.
* `LinearMap.projectiveTrace_pi`, `LinearMap.projectiveTrace_piMap`: diagonal-block and
  coordinatewise trace formulas on finite dependent products of finitely generated projective
  modules.
* `Algebra.projectiveTraceForm_comm`, `Algebra.flip_projectiveTraceForm`,
  `Algebra.projectiveTraceForm_mul_left`, `Algebra.projectiveTraceForm_mul_right`,
  `Algebra.projectiveTraceForm_nondegenerate_iff_separatingLeft`: symmetry and Frobenius
  associativity of `Algebra.projectiveTraceForm`.
* `Algebra.projectiveTraceForm_algEquiv`, `Algebra.projectiveTraceForm_separatingLeft_congr`,
  `Algebra.projectiveTraceForm_nondegenerate_congr`,
  `Algebra.projectiveTraceForm_bijective_congr`: invariance of `Algebra.projectiveTraceForm` and
  its nondegeneracy properties under `AlgEquiv`.
* `Algebra.projectiveTrace_pi`, `Algebra.projectiveTraceForm_pi_apply`,
  `Algebra.projectiveTraceForm_pi_separatingLeft_iff`,
  `Algebra.projectiveTraceForm_pi_nondegenerate_iff`,
  `Algebra.projectiveTraceForm_pi_bijective_iff`, `Algebra.projectiveTraceForm_prod_apply`,
  `Algebra.projectiveTraceForm_prod_separatingLeft_iff`,
  `Algebra.projectiveTraceForm_prod_nondegenerate_iff`,
  `Algebra.projectiveTraceForm_prod_bijective_iff`: finite and binary product decompositions for
  projective algebra traces and trace pairings.
* `LinearMap.projectiveTrace_restrictScalars`, `Algebra.projectiveTrace_algebraMap_mul`,
  `Algebra.projectiveTrace_projectiveTrace`, `Algebra.projectiveTrace_comp_projectiveTrace`,
  `Algebra.projectiveTrace_projectiveTraceForm`, `Algebra.projectiveTraceForm_algebraMap_left`,
  `Algebra.projectiveTraceForm_algebraMap_right`: scalar-tower transitivity and metric adjointness
  of projective module and algebra traces.
* `Algebra.isNilpotent_projectiveTrace_of_isNilpotent`,
  `Algebra.isReduced_of_projectiveTraceForm_separatingLeft`,
  `Algebra.isReduced_of_projectiveTraceForm_nondegenerate`,
  `Algebra.isReduced_of_projectiveTraceForm_bijective`: nilpotence preservation and reducedness
  descent for finitely generated projective algebras over commutative rings.
* `Algebra.instModuleFiniteQuotientMap`, `Algebra.instModuleProjectiveQuotientMap`,
  `Algebra.projectiveTrace_quotient_map_mk`, `Algebra.projectiveTrace_mem_of_mem_map`,
  `Algebra.projectiveTrace_mem_radical_of_pow_mem_map`: ideal-quotient compatibility and radical
  containment for `Algebra.projectiveTrace`.
* `DualNumber.instModuleFree`, `Algebra.instModuleProjectiveRatProdQuotient`,
  `Algebra.bijective_projectiveTraceForm_ratProd_quotient`, `Algebra.projectiveTrace_dualNumber`,
  `Algebra.projectiveTraceForm_dualNumber_apply`, `Algebra.projectiveTrace_dualNumber_rat`:
  non-free clopen quotient and ramified dual-number separation witnesses.

## References

* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin,
  Ch. II, §4, ISBN 3-540-64243-9.
* [F. DeMeyer and E. Ingraham, *Separable Algebras over Commutative Rings*][demeyer-ingraham-1971]
  (1971), Lecture Notes in Mathematics 181, Springer-Verlag, Berlin, Ch. I–II,
  doi:10.1007/bfb0061226.
* [J. Neukirch, *Algebraic Number Theory*][neukirch-1999] (1999), Grundlehren der mathematischen
  Wissenschaften 322, Springer-Verlag, Berlin, Ch. I, §2, doi:10.1007/978-3-662-03983-0.

## Tags

projective module, projective trace, trace pairing, Frobenius associativity, scalar tower,
ideal quotient, dual numbers
-/

public section

open scoped TensorProduct
open DualNumber TrivSqZeroExt

/-! ### 1. Finite Dependent Product Projectivity and Endomorphism Traces -/

namespace Module.Projective

/-- A finite dependent product of projective modules over a semiring is projective, via the
finitely supported direct-sum equivalence `DFinsupp.linearEquivFunOnFintype`. -/
instance pi {R ι : Type*} [Semiring R] [Finite ι] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [∀ i, Module.Projective R (M i)] :
    Module.Projective R (∀ i, M i) := by
  have := Fintype.ofFinite ι
  exact .of_equiv' DFinsupp.linearEquivFunOnFintype

end Module.Projective

namespace LinearMap

section Pi

variable {R ι : Type*} [CommSemiring R] [Fintype ι] {M : ι → Type*}
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
  [∀ i, Module.Finite R (M i)] [∀ i, Module.Projective R (M i)]

/-- On a finite dependent product of finitely generated projective modules over a commutative
semiring, the projective trace of any endomorphism `T` equals the sum of the projective traces of
its diagonal blocks `proj i ∘ₗ T ∘ₗ single R M i`. -/
theorem projectiveTrace_pi [DecidableEq ι] (T : ((i : ι) → M i) →ₗ[R] (i : ι) → M i) :
    projectiveTrace R ((i : ι) → M i) T =
      ∑ i, projectiveTrace R (M i) (proj i ∘ₗ T ∘ₗ single R M i) := by
  have hT : T = ∑ i, (T ∘ₗ single R M i) ∘ₗ proj i := by
    apply LinearMap.ext
    intro x
    conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
    simp [LinearMap.sum_apply]
  conv_lhs => rw [hT]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact projectiveTrace_cyclic (proj i) (T ∘ₗ single R M i)

/-- The projective trace of a coordinatewise endomorphism `LinearMap.piMap f` on a finite dependent
product of finitely generated projective modules equals the sum of the component projective traces.
-/
@[simp, grind =]
theorem projectiveTrace_piMap (f : ∀ i, M i →ₗ[R] M i) :
    projectiveTrace R ((i : ι) → M i) (piMap f) = ∑ i, projectiveTrace R (M i) (f i) := by
  classical
  rw [projectiveTrace_pi]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  ext x
  simp

end Pi

/-! ### 2. Scalar-Tower Restriction of Projective Endomorphism Traces -/

section RestrictScalars

variable (R : Type*) {A M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [Module.Finite R A] [Module.Projective R A]
  [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
  [Module.Finite A M] [Module.Projective A M]

/-- **Scalar-tower transitivity of the projective endomorphism trace**: for a finitely generated
projective `R`-algebra `A` over a commutative semiring `R` and a finitely generated projective
`A`-module `M` with compatible `R`-action, restricting an `A`-linear endomorphism `f : M →ₗ[A] M`
to `R` satisfies `\mathrm{tr}_R(f|_R) = \mathrm{Tr}_{A/R}(\mathrm{tr}_A(f))`. -/
theorem projectiveTrace_restrictScalars (f : M →ₗ[A] M) :
    have := Module.Finite.trans (R := R) A M
    have := Module.Projective.trans (R := R) A M
    projectiveTrace R M (f.restrictScalars R) =
      Algebra.projectiveTrace R A (projectiveTrace A M f) := by
  have := Module.Finite.trans (R := R) A M
  have := Module.Projective.trans (R := R) A M
  change projectiveTrace R M (f.restrictScalars R) =
    Algebra.projectiveTrace R A (projectiveTrace A M f)
  induction f using induction_on_smulRight with
  | smulRight φ m =>
    have hcomp1 : (φ.smulRight m).restrictScalars R =
        (toSpanSingleton A M m).restrictScalars R ∘ₗ φ.restrictScalars R := by
      ext x
      simp
    have hcomp2 : φ.restrictScalars R ∘ₗ (toSpanSingleton A M m).restrictScalars R =
        Algebra.lmul R A (φ m) := by
      ext a
      simp [smul_eq_mul, mul_comm]
    rw [hcomp1, projectiveTrace_cyclic, hcomp2, ← Algebra.projectiveTrace_apply,
      projectiveTrace_smulRight]
  | add f₁ f₂ h₁ h₂ =>
    simp [h₁, h₂]

end RestrictScalars

end LinearMap

/-! ### 3. Symmetry, Frobenius Associativity, Isomorphism Invariance, and Finite Products -/

namespace Algebra

section SymmetryAndEquiv

variable {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
  [Algebra R S] [Algebra R T]
  [Module.Finite R S] [Module.Projective R S]
  [Module.Finite R T] [Module.Projective R T]

/-- Symmetry `B_{S/R}(x, y) = B_{S/R}(y, x)` of the projective trace pairing on a finitely generated
projective commutative `R`-algebra. -/
theorem projectiveTraceForm_comm (x y : S) :
    projectiveTraceForm R S x y = projectiveTraceForm R S y x :=
  projectiveTraceForm_isSymm.eq x y

/-- Flipping the arguments of `Algebra.projectiveTraceForm` leaves it unchanged. -/
@[simp, grind =]
theorem flip_projectiveTraceForm :
    (projectiveTraceForm R S).flip = projectiveTraceForm R S :=
  LinearMap.BilinForm.isSymm_iff_flip.mp projectiveTraceForm_isSymm

/-- Frobenius associativity `B_{S/R}(x * y, z) = B_{S/R}(x, y * z)` of the projective trace
pairing. -/
theorem projectiveTraceForm_mul_left (x y z : S) :
    projectiveTraceForm R S (x * y) z = projectiveTraceForm R S x (y * z) := by
  simp [mul_assoc]

/-- Twisted Frobenius associativity `B_{S/R}(y * x, z) = B_{S/R}(x, z * y)` of the projective trace
pairing on a commutative `R`-algebra. -/
theorem projectiveTraceForm_mul_right (x y z : S) :
    projectiveTraceForm R S (y * x) z = projectiveTraceForm R S x (z * y) := by
  simp [mul_comm y x, mul_comm z y, mul_assoc]

/-- By symmetry of `Algebra.projectiveTraceForm`, two-sided nondegeneracy is equivalent to
left-separability over any commutative semiring. -/
theorem projectiveTraceForm_nondegenerate_iff_separatingLeft :
    (projectiveTraceForm R S).Nondegenerate ↔ (projectiveTraceForm R S).SeparatingLeft := by
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  rw [← LinearMap.flip_separatingLeft]
  change (projectiveTraceForm R S).flip.SeparatingLeft
  rwa [flip_projectiveTraceForm]

/-- Any `R`-algebra isomorphism `e : S ≃ₐ[R] T` between finitely generated projective commutative
`R`-algebras preserves the projective trace pairing: `B_{T/R}(e x, e y) = B_{S/R}(x, y)`. -/
@[grind =]
theorem projectiveTraceForm_algEquiv (e : S ≃ₐ[R] T) (x y : S) :
    projectiveTraceForm R T (e x) (e y) = projectiveTraceForm R S x y := by
  rw [projectiveTraceForm_apply, ← map_mul, projectiveTrace_eq_of_algEquiv,
    projectiveTraceForm_apply]

/-- Left-separability of `Algebra.projectiveTraceForm` is invariant under `R`-algebra isomorphisms.
-/
theorem projectiveTraceForm_separatingLeft_congr (e : S ≃ₐ[R] T) :
    (projectiveTraceForm R S).SeparatingLeft ↔ (projectiveTraceForm R T).SeparatingLeft := by
  have hcongr : projectiveTraceForm R S =
      e.toLinearEquiv.symm.arrowCongr
        (e.toLinearEquiv.symm.arrowCongr (LinearEquiv.refl R R)) (projectiveTraceForm R T) := by
    ext x y
    simpa using (projectiveTraceForm_algEquiv e x y).symm
  rw [hcongr, LinearMap.separatingLeft_congr_iff]

/-- Nondegeneracy of `Algebra.projectiveTraceForm` is invariant under `R`-algebra isomorphisms. -/
theorem projectiveTraceForm_nondegenerate_congr (e : S ≃ₐ[R] T) :
    (projectiveTraceForm R S).Nondegenerate ↔ (projectiveTraceForm R T).Nondegenerate := by
  rw [projectiveTraceForm_nondegenerate_iff_separatingLeft,
    projectiveTraceForm_nondegenerate_iff_separatingLeft,
    projectiveTraceForm_separatingLeft_congr e]

/-- Perfection (bijectivity of `S → Module.Dual R S`) of `Algebra.projectiveTraceForm` is invariant
under `R`-algebra isomorphisms. -/
theorem projectiveTraceForm_bijective_congr (e : S ≃ₐ[R] T) :
    Function.Bijective (projectiveTraceForm R S) ↔
      Function.Bijective (projectiveTraceForm R T) := by
  let ψ : Module.Dual R S ≃ₗ[R] Module.Dual R T := e.toLinearEquiv.congrLeft R R
  have hcomp : ⇑ψ ∘ ⇑(projectiveTraceForm R S) = ⇑(projectiveTraceForm R T) ∘ ⇑e := by
    funext x
    ext y
    change projectiveTraceForm R S x (e.symm y) = projectiveTraceForm R T (e x) y
    rw [← projectiveTraceForm_algEquiv e, e.apply_symm_apply]
  rw [← EquivLike.comp_bijective _ ψ, hcomp, EquivLike.bijective_comp e]

end SymmetryAndEquiv

section PiAlgebra

variable {R ι : Type*} [CommSemiring R] {S : ι → Type*}
  [∀ i, CommSemiring (S i)] [∀ i, Algebra R (S i)]
  [∀ i, Module.Finite R (S i)] [∀ i, Module.Projective R (S i)]

private theorem bijective_pi_map {κ : Type*} {α β : κ → Type*} [∀ i, Nonempty (α i)]
    {f : ∀ i, α i → β i} :
    Function.Bijective (Pi.map f) ↔ ∀ i, Function.Bijective (f i) :=
  ⟨fun ⟨hinj, hsurj⟩ i ↦ ⟨fun x y hxy ↦ by
      classical
      let a₀ : ∀ j, α j := fun j ↦ Classical.arbitrary (α j)
      have h : Pi.map f (Function.update a₀ i x) = Pi.map f (Function.update a₀ i y) := by
        funext j
        rcases eq_or_ne j i with rfl | hij
        · simpa using hxy
        · simp [hij]
      simpa using congr_fun (hinj h) i,
    fun b ↦ by
      classical
      let a₀ : ∀ j, α j := fun j ↦ Classical.arbitrary (α j)
      obtain ⟨a, ha⟩ := hsurj (Function.update (Pi.map f a₀) i b)
      exact ⟨a i, by simpa using congr_fun ha i⟩⟩,
    fun h ↦ Function.Bijective.piMap h⟩

/-- On a finite dependent product `\prod_i S_i` of finitely generated projective commutative
`R`-algebras, the projective algebra trace equals the sum of the component projective traces. -/
@[simp, grind =]
theorem projectiveTrace_pi [Fintype ι] (x : ∀ i, S i) :
    projectiveTrace R (∀ i, S i) x = ∑ i, projectiveTrace R (S i) (x i) := by
  have h : lmul R (∀ i, S i) x = LinearMap.piMap fun i ↦ lmul R (S i) (x i) := by
    ext y i
    simp
  rw [projectiveTrace_apply, h, LinearMap.projectiveTrace_piMap]
  simp_rw [projectiveTrace_apply]

/-- On a finite dependent product `\prod_i S_i` of finitely generated projective commutative
`R`-algebras, the projective trace pairing decomposes as the sum of the factor trace pairings. -/
theorem projectiveTraceForm_pi_apply [Fintype ι] (x y : ∀ i, S i) :
    projectiveTraceForm R (∀ i, S i) x y = ∑ i, projectiveTraceForm R (S i) (x i) (y i) := by
  simp

private theorem projectiveTraceForm_pi_single_right [Finite ι] [DecidableEq ι]
    (x : ∀ i, S i) (i : ι) (z : S i) :
    projectiveTraceForm R (∀ i, S i) x (Pi.single i z) =
      projectiveTraceForm R (S i) (x i) z := by
  have := Fintype.ofFinite ι
  rw [projectiveTraceForm_pi_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

/-- The projective trace pairing on a finite dependent product `\prod_i S_i` is left-separating if
and only if the projective trace pairing on each factor `S_i` is left-separating. -/
@[simp]
theorem projectiveTraceForm_pi_separatingLeft_iff [Finite ι] :
    (projectiveTraceForm R (∀ i, S i)).SeparatingLeft ↔
      ∀ i, (projectiveTraceForm R (S i)).SeparatingLeft := by
  classical
  have := Fintype.ofFinite ι
  constructor
  · intro h i z hz
    have hzero : (Pi.single i z : ∀ i, S i) = 0 :=
      h _ fun y ↦ by
        rw [projectiveTraceForm_comm, projectiveTraceForm_pi_single_right,
          projectiveTraceForm_comm]
        exact hz (y i)
    simpa using congr_fun hzero i
  · intro h x hx
    funext i
    exact h i (x i) fun z ↦ by
      rw [← projectiveTraceForm_pi_single_right]
      exact hx _

/-- The projective trace pairing on a finite dependent product `\prod_i S_i` is nondegenerate if
and only if the projective trace pairing on each factor `S_i` is nondegenerate. -/
@[simp]
theorem projectiveTraceForm_pi_nondegenerate_iff [Finite ι] :
    (projectiveTraceForm R (∀ i, S i)).Nondegenerate ↔
      ∀ i, (projectiveTraceForm R (S i)).Nondegenerate := by
  simp_rw [projectiveTraceForm_nondegenerate_iff_separatingLeft,
    projectiveTraceForm_pi_separatingLeft_iff]

/-- The projective trace pairing on a finite dependent product `\prod_i S_i` is perfect
(bijective as a map into the dual module) if and only if the projective trace pairing on each
factor `S_i` is perfect. -/
@[simp]
theorem projectiveTraceForm_pi_bijective_iff [Finite ι] :
    Function.Bijective (projectiveTraceForm R (∀ i, S i)) ↔
      ∀ i, Function.Bijective (projectiveTraceForm R (S i)) := by
  classical
  have := Fintype.ofFinite ι
  let ψ : Module.Dual R (∀ i, S i) ≃ₗ[R] ∀ i, Module.Dual R (S i) :=
    (LinearMap.lsum R S R).symm
  have hcomp : ⇑ψ ∘ ⇑(projectiveTraceForm R (∀ i, S i)) =
      Pi.map fun i ↦ ⇑(projectiveTraceForm R (S i)) := by
    funext x i
    ext z
    exact projectiveTraceForm_pi_single_right x i z
  rw [← EquivLike.comp_bijective _ ψ, hcomp, bijective_pi_map]

end PiAlgebra

section ProdAlgebra

variable {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
  [Algebra R S] [Algebra R T]
  [Module.Finite R S] [Module.Projective R S]
  [Module.Finite R T] [Module.Projective R T]

/-- On a binary product `S × T` of finitely generated projective commutative `R`-algebras, the
projective trace pairing decomposes additively across the two factors. -/
theorem projectiveTraceForm_prod_apply (x y : S × T) :
    projectiveTraceForm R (S × T) x y =
      projectiveTraceForm R S x.1 y.1 + projectiveTraceForm R T x.2 y.2 := by
  rw [projectiveTraceForm_apply, Prod.mul_def, projectiveTrace_prod_apply,
    projectiveTraceForm_apply, projectiveTraceForm_apply]

/-- The projective trace pairing on `S × T` is left-separating if and only if the projective trace
pairings on `S` and `T` are both left-separating. -/
@[simp]
theorem projectiveTraceForm_prod_separatingLeft_iff :
    (projectiveTraceForm R (S × T)).SeparatingLeft ↔
      (projectiveTraceForm R S).SeparatingLeft ∧ (projectiveTraceForm R T).SeparatingLeft := by
  constructor
  · intro h
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · exact congrArg Prod.fst <| h (x, 0) fun p ↦ by
        rw [projectiveTraceForm_prod_apply, hx p.1]
        simp
    · exact congrArg Prod.snd <| h (0, y) fun p ↦ by
        rw [projectiveTraceForm_prod_apply, hy p.2]
        simp
  · rintro ⟨hS, hT⟩ ⟨x, y⟩ hxy
    refine Prod.ext (hS x fun s ↦ ?_) (hT y fun t ↦ ?_)
    · simpa [projectiveTraceForm_prod_apply] using hxy (s, 0)
    · simpa [projectiveTraceForm_prod_apply] using hxy (0, t)

/-- The projective trace pairing on `S × T` is nondegenerate if and only if the projective trace
pairings on `S` and `T` are both nondegenerate. -/
@[simp]
theorem projectiveTraceForm_prod_nondegenerate_iff :
    (projectiveTraceForm R (S × T)).Nondegenerate ↔
      (projectiveTraceForm R S).Nondegenerate ∧ (projectiveTraceForm R T).Nondegenerate := by
  simp_rw [projectiveTraceForm_nondegenerate_iff_separatingLeft,
    projectiveTraceForm_prod_separatingLeft_iff]

/-- The projective trace pairing on `S × T` is perfect (bijective into the dual module) if and only
if the projective trace pairings on `S` and `T` are both perfect. -/
@[simp]
theorem projectiveTraceForm_prod_bijective_iff :
    Function.Bijective (projectiveTraceForm R (S × T)) ↔
      Function.Bijective (projectiveTraceForm R S) ∧
        Function.Bijective (projectiveTraceForm R T) := by
  let ψ : Module.Dual R (S × T) ≃ₗ[R] Module.Dual R S × Module.Dual R T :=
    (Module.dualProdDualEquivDual R S T).symm
  have hcomp : ⇑ψ ∘ ⇑(projectiveTraceForm R (S × T)) =
      Prod.map ⇑(projectiveTraceForm R S) ⇑(projectiveTraceForm R T) := by
    funext ⟨x, y⟩
    refine Prod.ext (LinearMap.ext fun s ↦ ?_) (LinearMap.ext fun t ↦ ?_)
    · simp [ψ]
    · simp [ψ]
  rw [← EquivLike.comp_bijective _ ψ, hcomp, Prod.map_bijective]

end ProdAlgebra

/-! ### 4. Scalar-Tower Transitivity and Metric Adjointness of Projective Algebra Traces -/

section Tower

/-- `S`-linearity of `Algebra.projectiveTrace S T` via multiplication by `algebraMap S T s`:
`\mathrm{Tr}_{T/S}(\iota_{S,T}(s) x) = s \cdot \mathrm{Tr}_{T/S}(x)`. -/
@[simp, grind =]
theorem projectiveTrace_algebraMap_mul {S T : Type*} [CommSemiring S] [CommSemiring T]
    [Algebra S T] [Module.Finite S T] [Module.Projective S T] (s : S) (x : T) :
    projectiveTrace S T (algebraMap S T s * x) = s * projectiveTrace S T x := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

section Trans

variable (R S T : Type*) [CommSemiring R] [CommSemiring S] [CommSemiring T]
  [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
  [Module.Finite R S] [Module.Projective R S]
  [Module.Finite S T] [Module.Projective S T]

variable {R S T} in
/-- **Scalar-tower transitivity of the projective algebra trace**: along a tower `R → S → T` of
commutative semirings with `S` finitely generated projective over `R` and `T` finitely generated
projective over `S`, `\mathrm{Tr}_{S/R}(\mathrm{Tr}_{T/S}(x)) = \mathrm{Tr}_{T/R}(x)`. -/
theorem projectiveTrace_projectiveTrace (x : T) :
    have := Module.Finite.trans (R := R) S T
    have := Module.Projective.trans (R := R) S T
    projectiveTrace R S (projectiveTrace S T x) = projectiveTrace R T x := by
  have := Module.Finite.trans (R := R) S T
  have := Module.Projective.trans (R := R) S T
  change projectiveTrace R S (projectiveTrace S T x) = projectiveTrace R T x
  have hlmul : (lmul S T x).restrictScalars R = lmul R T x := by
    ext y
    rfl
  rw [projectiveTrace_apply (R := R) (S := T), ← hlmul, LinearMap.projectiveTrace_restrictScalars R,
    projectiveTrace_apply (R := S) (S := T)]

/-- Bundled `R`-linear map composition form of scalar-tower transitivity:
`projectiveTrace R S ∘ₗ (projectiveTrace S T).restrictScalars R = projectiveTrace R T`. -/
theorem projectiveTrace_comp_projectiveTrace :
    have := Module.Finite.trans (R := R) S T
    have := Module.Projective.trans (R := R) S T
    projectiveTrace R S ∘ₗ (projectiveTrace S T).restrictScalars R = projectiveTrace R T := by
  have := Module.Finite.trans (R := R) S T
  have := Module.Projective.trans (R := R) S T
  ext x
  exact projectiveTrace_projectiveTrace x

variable {R S T} in
/-- Along a scalar tower `R → S → T` of finitely generated projective commutative algebras,
applying `\mathrm{Tr}_{S/R}` to `B_{T/S}(x, y)` yields `B_{T/R}(x, y)`. -/
theorem projectiveTrace_projectiveTraceForm (x y : T) :
    have := Module.Finite.trans (R := R) S T
    have := Module.Projective.trans (R := R) S T
    projectiveTrace R S (projectiveTraceForm S T x y) = projectiveTraceForm R T x y := by
  have := Module.Finite.trans (R := R) S T
  have := Module.Projective.trans (R := R) S T
  change projectiveTrace R S (projectiveTraceForm S T x y) = projectiveTraceForm R T x y
  rw [projectiveTraceForm_apply, projectiveTraceForm_apply, projectiveTrace_projectiveTrace]

variable {R S T} in
/-- **Metric adjointness on the left**: along a scalar tower `R → S → T` of finitely generated
projective commutative algebras, `B_{T/R}(\iota_{S,T}(s), x) = B_{S/R}(s, \mathrm{Tr}_{T/S}(x))`. -/
theorem projectiveTraceForm_algebraMap_left (s : S) (x : T) :
    have := Module.Finite.trans (R := R) S T
    have := Module.Projective.trans (R := R) S T
    projectiveTraceForm R T (algebraMap S T s) x =
      projectiveTraceForm R S s (projectiveTrace S T x) := by
  have := Module.Finite.trans (R := R) S T
  have := Module.Projective.trans (R := R) S T
  change projectiveTraceForm R T (algebraMap S T s) x =
    projectiveTraceForm R S s (projectiveTrace S T x)
  rw [projectiveTraceForm_apply, ← projectiveTrace_projectiveTrace (R := R) (S := S),
    projectiveTrace_algebraMap_mul, projectiveTraceForm_apply]

variable {R S T} in
/-- **Metric adjointness on the right**: along a scalar tower `R → S → T` of finitely generated
projective commutative algebras, `B_{T/R}(x, \iota_{S,T}(s)) = B_{S/R}(\mathrm{Tr}_{T/S}(x), s)`. -/
theorem projectiveTraceForm_algebraMap_right (x : T) (s : S) :
    have := Module.Finite.trans (R := R) S T
    have := Module.Projective.trans (R := R) S T
    projectiveTraceForm R T x (algebraMap S T s) =
      projectiveTraceForm R S (projectiveTrace S T x) s := by
  have := Module.Finite.trans (R := R) S T
  have := Module.Projective.trans (R := R) S T
  change projectiveTraceForm R T x (algebraMap S T s) =
    projectiveTraceForm R S (projectiveTrace S T x) s
  rw [projectiveTraceForm_comm x (algebraMap S T s), projectiveTraceForm_algebraMap_left,
    projectiveTraceForm_comm]

end Trans

end Tower

/-! ### 5. Nilpotence, Reducedness Descent, and Ideal-Quotient Reduction -/

section NilpotentAndQuotient

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [Module.Finite R S] [Module.Projective R S]

/-- Over a commutative ring `R`, every nilpotent element `x` of a finitely generated projective
commutative `R`-algebra `S` has nilpotent projective trace `\mathrm{Tr}_{S/R}(x)` in `R`. -/
theorem isNilpotent_projectiveTrace_of_isNilpotent {x : S} (hx : IsNilpotent x) :
    IsNilpotent (projectiveTrace R S x) := by
  rw [projectiveTrace_apply]
  exact LinearMap.isNilpotent_projectiveTrace_of_isNilpotent (hx.map (lmul R S))

/-- If `R` is a reduced commutative ring and `S` is a finitely generated projective commutative
`R`-algebra whose projective trace pairing `B_{S/R}` is left-separating, then `S` is reduced. -/
theorem isReduced_of_projectiveTraceForm_separatingLeft [IsReduced R]
    (h : (projectiveTraceForm R S).SeparatingLeft) : IsReduced S :=
  ⟨fun x hx ↦ h x fun y ↦ by
    rw [projectiveTraceForm_apply]
    exact (isNilpotent_projectiveTrace_of_isNilpotent
      ((Commute.all x y).isNilpotent_mul_right hx)).eq_zero⟩

/-- If `R` is a reduced commutative ring and `S` is a finitely generated projective commutative
`R`-algebra with nondegenerate projective trace pairing, then `S` is reduced. -/
theorem isReduced_of_projectiveTraceForm_nondegenerate [IsReduced R]
    (h : (projectiveTraceForm R S).Nondegenerate) : IsReduced S :=
  isReduced_of_projectiveTraceForm_separatingLeft h.1

/-- If `R` is a reduced commutative ring and `S` is a finitely generated projective commutative
`R`-algebra with perfect (bijective) projective trace pairing, then `S` is reduced. -/
theorem isReduced_of_projectiveTraceForm_bijective [IsReduced R]
    (h : Function.Bijective (projectiveTraceForm R S)) : IsReduced S :=
  isReduced_of_projectiveTraceForm_separatingLeft
    (LinearMap.separatingLeft_iff_ker_eq_bot.mpr (LinearMap.ker_eq_bot.mpr h.1))

/-- For any ideal `I` of `R` and finitely generated `R`-algebra `S`, the reduced algebra
`S ⧸ I.map (algebraMap R S)` is finitely generated as an `R ⧸ I`-module. -/
instance instModuleFiniteQuotientMap (I : Ideal R) :
    Module.Finite (R ⧸ I) (S ⧸ I.map (algebraMap R S)) :=
  .equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S I).symm.toLinearEquiv

/-- For any ideal `I` of `R` and projective `R`-algebra `S`, the reduced algebra
`S ⧸ I.map (algebraMap R S)` is projective as an `R ⧸ I`-module. -/
instance instModuleProjectiveQuotientMap (I : Ideal R) :
    Module.Projective (R ⧸ I) (S ⧸ I.map (algebraMap R S)) :=
  .of_equiv' (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S I).symm.toLinearEquiv

/-- **Ideal-quotient compatibility of the projective algebra trace**: for any ideal `I` of `R`,
the projective trace of `x + I S` in `S ⧸ I S` over `R ⧸ I` equals the residue modulo `I` of
`projectiveTrace R S x`. -/
@[simp, grind =]
theorem projectiveTrace_quotient_map_mk (I : Ideal R) (x : S) :
    projectiveTrace (R ⧸ I) (S ⧸ I.map (algebraMap R S)) (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk I (projectiveTrace R S x) := by
  rw [← projectiveTrace_eq_of_algEquiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S I),
    Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk, projectiveTrace_tmul, one_mul,
    Ideal.Quotient.algebraMap_eq]

/-- The projective trace maps the extended ideal `I S = I.map (algebraMap R S)` into `I`. -/
theorem projectiveTrace_mem_of_mem_map {I : Ideal R} {x : S} (hx : x ∈ I.map (algebraMap R S)) :
    projectiveTrace R S x ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← projectiveTrace_quotient_map_mk,
    Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

/-- If a positive power `x ^ n` (`0 < n`) lies in the extended ideal `I S`, then
`projectiveTrace R S x` lies in the radical `\sqrt{I}` (`I.radical`). -/
theorem projectiveTrace_mem_radical_of_pow_mem_map {I : Ideal R} {x : S} {n : ℕ} (hn : 0 < n)
    (hx : x ^ n ∈ I.map (algebraMap R S)) :
    projectiveTrace R S x ∈ I.radical := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hnil : IsNilpotent (Ideal.Quotient.mk (I.map (algebraMap R S)) x) :=
    ⟨k + 1, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr hx]⟩
  obtain ⟨m, hm⟩ := isNilpotent_projectiveTrace_of_isNilpotent (R := R ⧸ I) hnil
  rw [projectiveTrace_quotient_map_mk, ← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hm
  exact ⟨m, hm⟩

end NilpotentAndQuotient

end Algebra

/-! ### 6. Non-Free Clopen Quotient and Ramified Dual-Number Separation Witnesses -/

namespace DualNumber

/-- The dual-number algebra `DualNumber R` is free of rank two over any semiring `R`, via
`TauCeti.dualNumberBasis R`. -/
instance instModuleFree (R : Type*) [Semiring R] : Module.Free R (DualNumber R) :=
  .of_basis (TauCeti.dualNumberBasis R)

end DualNumber

namespace Algebra

section Witnesses

private def ratProdQuotSection :
    ((ℚ × ℚ) ⧸ Ideal.span {((0 : ℚ), (1 : ℚ))}) →ₗ[ℚ × ℚ] ℚ × ℚ :=
  Submodule.liftQ _
    (lmul (ℚ × ℚ) (ℚ × ℚ) ((1 : ℚ), (0 : ℚ)))
    (by
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker]
      ext <;> simp)

private theorem mkQ_comp_ratProdQuotSection :
    (Ideal.span {((0 : ℚ), (1 : ℚ))}).mkQ ∘ₗ ratProdQuotSection = LinearMap.id := by
  have hsec (x : ℚ × ℚ) :
      ratProdQuotSection (Ideal.Quotient.mk (Ideal.span {((0 : ℚ), (1 : ℚ))}) x) = (1, 0) * x := rfl
  apply LinearMap.ext
  intro z
  obtain ⟨⟨q₁, q₂⟩, rfl⟩ := Ideal.Quotient.mk_surjective z
  simp only [LinearMap.comp_apply, LinearMap.id_apply, hsec, Submodule.mkQ_apply,
    Ideal.Quotient.mk_eq_mk]
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  exact ⟨(0, -q₂), by ext <;> simp⟩

/-- The clopen quotient `(ℚ × ℚ) ⧸ Ideal.span {(0, 1)}` is a direct summand of `ℚ × ℚ`, hence
projective over `ℚ × ℚ`. -/
instance instModuleProjectiveRatProdQuotient :
    Module.Projective (ℚ × ℚ) ((ℚ × ℚ) ⧸ Ideal.span {((0 : ℚ), (1 : ℚ))}) :=
  .of_split ratProdQuotSection _ mkQ_comp_ratProdQuotSection

/-- **Non-free clopen quotient separation witness**: over `R = ℚ × ℚ`, the finitely generated
projective quotient algebra `S = (ℚ × ℚ) ⧸ ((0, 1))` has a perfect (bijective) projective trace
pairing and `projectiveTrace (ℚ × ℚ) S 1 = (1, 0)`, yet is not free over `ℚ × ℚ`, so its
basis-defined `Algebra.trace` vanishes identically. -/
theorem bijective_projectiveTraceForm_ratProd_quotient :
    Function.Bijective
      (projectiveTraceForm (ℚ × ℚ) ((ℚ × ℚ) ⧸ Ideal.span {((0 : ℚ), (1 : ℚ))})) ∧
    projectiveTrace (ℚ × ℚ) ((ℚ × ℚ) ⧸ Ideal.span {((0 : ℚ), (1 : ℚ))}) 1 = (1, 0) ∧
    ¬ Module.Free (ℚ × ℚ) ((ℚ × ℚ) ⧸ Ideal.span {((0 : ℚ), (1 : ℚ))}) ∧
    trace (ℚ × ℚ) ((ℚ × ℚ) ⧸ Ideal.span {((0 : ℚ), (1 : ℚ))}) = 0 := by
  set I : Ideal (ℚ × ℚ) := Ideal.span {((0 : ℚ), (1 : ℚ))}
  have hsec (x : ℚ × ℚ) : ratProdQuotSection (Ideal.Quotient.mk I x) = (1, 0) * x := rfl
  -- Step 1: Compute the projective trace on every residue class via cyclicity.
  have htr : ∀ q : ℚ × ℚ,
      projectiveTrace (ℚ × ℚ) ((ℚ × ℚ) ⧸ I) (Ideal.Quotient.mk I q) = (q.1, 0) := by
    intro q
    have hmul : lmul (ℚ × ℚ) ((ℚ × ℚ) ⧸ I) (Ideal.Quotient.mk I q) =
        I.mkQ ∘ₗ lmul (ℚ × ℚ) (ℚ × ℚ) q ∘ₗ ratProdQuotSection := by
      apply LinearMap.ext
      intro z
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      simp only [LinearMap.comp_apply, coe_lmul_eq_mul, LinearMap.mul_apply', hsec,
        Submodule.mkQ_apply, Ideal.Quotient.mk_eq_mk, ← map_mul]
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ⟨(0, q.2 * x.2), by ext <;> simp⟩
    rw [projectiveTrace_apply, hmul, LinearMap.projectiveTrace_cyclic,
      LinearMap.projectiveTrace_self_apply]
    have h1 : I.mkQ (1 : ℚ × ℚ) = Ideal.Quotient.mk I 1 := rfl
    simp only [LinearMap.comp_apply, h1, hsec, coe_lmul_eq_mul, LinearMap.mul_apply']
    ext <;> simp
  have htr1 : projectiveTrace (ℚ × ℚ) ((ℚ × ℚ) ⧸ I) 1 = (1, 0) := htr 1
  -- Step 2: Establish bijectivity (perfection) of the projective trace pairing.
  have hbij : Function.Bijective (projectiveTraceForm (ℚ × ℚ) ((ℚ × ℚ) ⧸ I)) := by
    constructor
    · intro z₁ z₂ hxy
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z₁
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z₂
      have h1 := LinearMap.congr_fun hxy 1
      rw [projectiveTraceForm_apply, projectiveTraceForm_apply, mul_one, mul_one, htr, htr,
        Prod.mk.injEq] at h1
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ⟨(0, x.2 - y.2), Prod.ext (by simp [h1.1]) (by simp)⟩
    · intro φ
      refine ⟨Ideal.Quotient.mk I (φ 1), LinearMap.ext fun z ↦ ?_⟩
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hkill : ((0 : ℚ), (1 : ℚ)) * φ 1 = 0 := by
        rw [← smul_eq_mul, ← φ.map_smul]
        have h0 : (((0 : ℚ), (1 : ℚ)) • (1 : (ℚ × ℚ) ⧸ I)) = 0 := by
          change Ideal.Quotient.mk I ((0, 1) * 1) = 0
          rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.subset_span rfl
        rw [h0, map_zero]
      have hφ2 : (φ 1).2 = 0 := by simpa using congrArg Prod.snd hkill
      have hy : Ideal.Quotient.mk I y = y • (1 : (ℚ × ℚ) ⧸ I) := by
        change Ideal.Quotient.mk I y = Ideal.Quotient.mk I (y * 1)
        rw [mul_one]
      rw [projectiveTraceForm_apply, ← map_mul, htr, hy, φ.map_smul, smul_eq_mul]
      ext <;> simp [hφ2, mul_comm]
  -- Step 3: Show that `(ℚ × ℚ) ⧸ I` is nontrivial yet annihilated by `(0, 1)`, hence not free.
  have hnf : ¬ Module.Free (ℚ × ℚ) ((ℚ × ℚ) ⧸ I) := by
    intro _
    have h10 : (1 : (ℚ × ℚ) ⧸ I) ≠ 0 := by
      intro h0
      have := congrArg (projectiveTrace (ℚ × ℚ) ((ℚ × ℚ) ⧸ I)) h0
      rw [htr1, map_zero] at this
      exact absurd (congrArg Prod.fst this) one_ne_zero
    have : Nontrivial ((ℚ × ℚ) ⧸ I) := ⟨⟨1, 0, h10⟩⟩
    have h := eq_of_smul_eq_smul (α := (ℚ × ℚ) ⧸ I) (m₁ := ((0 : ℚ), (1 : ℚ))) (m₂ := 0)
      fun m ↦ by
        obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective m
        rw [zero_smul]
        change Ideal.Quotient.mk I ((0, 1) * q) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact ⟨q, rfl⟩
    exact one_ne_zero (congrArg Prod.snd h)
  -- Step 4: Conclude that the basis-defined `Algebra.trace` vanishes identically.
  have htr0 : trace (ℚ × ℚ) ((ℚ × ℚ) ⧸ I) = 0 :=
    trace_eq_zero_of_not_exists_basis _ fun ⟨_, ⟨b⟩⟩ ↦ hnf (.of_basis b)
  exact ⟨hbij, htr1, hnf, htr0⟩

/-- On `DualNumber R` over any commutative semiring `R`, the projective algebra trace sends
`a + b ε` to `2 * a`. -/
@[simp, grind =]
theorem projectiveTrace_dualNumber (R : Type*) [CommSemiring R] (z : DualNumber R) :
    projectiveTrace R (DualNumber R) z = 2 * z.fst := by
  rw [projectiveTrace_apply, LinearMap.projectiveTrace_eq_trace,
    LinearMap.trace_eq_matrix_trace R (TauCeti.dualNumberBasis R), Matrix.trace_fin_two]
  simp [LinearMap.toMatrix_apply, two_mul]

/-- On `DualNumber R` over any commutative semiring `R`, the projective trace pairing sends
`(x, y)` to `2 * (x.fst * y.fst)`. -/
theorem projectiveTraceForm_dualNumber_apply (R : Type*) [CommSemiring R] (x y : DualNumber R) :
    projectiveTraceForm R (DualNumber R) x y = 2 * (x.fst * y.fst) := by
  rw [projectiveTraceForm_apply, projectiveTrace_dualNumber, fst_mul]

/-- **Ramified dual-number separation witness**: over `ℚ`, `DualNumber ℚ` is finite free of rank two
with `projectiveTrace ℚ (DualNumber ℚ) 1 = 2`, while `DualNumber.eps ≠ 0` lies in the radical of
`projectiveTraceForm ℚ (DualNumber ℚ)`, so `projectiveTraceForm ℚ (DualNumber ℚ)` is not
left-separating. -/
theorem projectiveTrace_dualNumber_rat :
    projectiveTrace ℚ (DualNumber ℚ) 1 = 2 ∧
    (DualNumber.eps : DualNumber ℚ) ≠ 0 ∧
    (∀ y : DualNumber ℚ, projectiveTraceForm ℚ (DualNumber ℚ) DualNumber.eps y = 0) ∧
    ¬ (projectiveTraceForm ℚ (DualNumber ℚ)).SeparatingLeft :=
  ⟨by simp, DualNumber.eps_ne_zero, fun y ↦ by simp,
    fun hsep ↦ DualNumber.eps_ne_zero (hsep DualNumber.eps fun y ↦ by simp)⟩

end Witnesses

end Algebra
