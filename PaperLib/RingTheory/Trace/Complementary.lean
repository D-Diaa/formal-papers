module

public import TauCeti.RingTheory.Trace.IntegralBasis

import TauCeti.RingTheory.Etale.Discriminant
import TauCeti.RingTheory.Trace.Projective

/-!
# Complementary Modules, Cramer Adjugate Lifts, and Five-Way Self-Duality

Let $A$ be an integral domain with fraction field $K$, and let $L / K$ be a finite separable field
extension. Building on `TauCeti.RingTheory.Trace.IntegralBasis` and
`TauCeti.RingTheory.Trace.Projective`, this module develops the Cramer adjugate lift on the
complementary module $B^\vee$ and the five-way self-duality equivalence characterizing étale finite
free orders over arbitrary integral domains:

- **Cramer adjugate lift and cokernel annihilation**: for any commutative $A$-algebra $B$ with a
  finite $A$-basis $b$ whose localization at $A^0$ is $L$, `Module.Basis.traceDualCramerLift` maps
  the complementary module $B^\vee \subseteq L$ back to $B$ by multiplying $b^\vee$-coordinates by
  $\mathrm{adj}(M_{\mathrm{Tr}}(b))$. It satisfies the two-sided identities
  $\mathrm{Cram}_b \circ \eta_B = \mathrm{disc}_A(b) \cdot \mathrm{id}_B$ and
  $\eta_B \circ \mathrm{Cram}_b = \mathrm{disc}_A(b) \cdot \mathrm{id}_{B^\vee}$ with
  $\mathrm{disc}_A(b) \ne 0$ (`Module.Basis.discr_ne_zero_of_isSeparable`), annihilating the
  complementary-module cokernel $B^\vee / \mathrm{im}(\eta_B)$.
- **Five-way self-duality equivalence**: `Module.Basis.isUnit_discr_tfae` proves the equivalence of
  (1) $\mathrm{disc}_A(b) \in A^\times$, (2) $M_{\mathrm{Tr}}(b) \in M_\iota(A)^\times$,
  (3) surjectivity of $\eta_B : B \to B^\vee$, (4) bijectivity of `Algebra.traceForm A B`, and
  (5) `Algebra.Etale A B`.

## Main declarations

- `Module.Basis.discr_ne_zero_of_isSeparable`: nonvanishing of $\mathrm{disc}_A(b)$ for an integral
  basis localizing to a finite separable field extension.
- `Module.Basis.traceDualCramerLift`: Cramer adjugate lift $B^\vee \to_A B$.
- `Module.Basis.traceDualCramerLift_comp_algebraToTraceDual`,
  `Module.Basis.algebraToTraceDual_comp_traceDualCramerLift`,
  `Module.Basis.discr_smul_coe_eq_algebraMap_traceDualCramerLift`,
  `Module.Basis.discr_smul_traceDual_quotient_eq_zero`: two-sided adjugate annihilation identities.
- `Module.Basis.isUnit_discr_tfae`,
  `Module.Basis.range_algebraToTraceDual_eq_top_iff_isUnit_discr`,
  `Module.Basis.subsingleton_traceDual_quotient_iff_etale`: five-way self-duality equivalence.
-/

public section

open Module
open scoped Matrix nonZeroDivisors

namespace Module.Basis

section DiscrNeZero

variable {A K B L ι : Type*} [CommRing A] [Field K] [CommRing B] [Field L]
  [Algebra A K] [Algebra A B] [Algebra B L] [Algebra K L] [Algebra A L]
  [IsScalarTower A K L] [IsScalarTower A B L] [IsFractionRing A K]
  [IsLocalization (Algebra.algebraMapSubmonoid B A⁰) L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L] [Fintype ι] [DecidableEq ι]

include K L in
/-- If `b` is a finite `A`-basis of `B` whose localization at `A⁰` is a finite separable field
extension `L / K`, then the discriminant `Algebra.discr A b` is nonzero in `A`. -/
theorem discr_ne_zero_of_isSeparable (b : Basis ι A B) :
    Algebra.discr A b ≠ 0 := by
  intro h
  have hz := Algebra.discr_localizationLocalization A A⁰ L (Rₘ := K) b
  rw [h, map_zero] at hz
  exact Algebra.discr_not_zero_of_basis K (b.localizationLocalization K A⁰ L) hz

end DiscrNeZero

section CramerLift

variable {A K B L ι : Type*} [CommRing A] [IsDomain A] [Field K] [CommRing B] [Field L]
  [Algebra A K] [Algebra A B] [Algebra B L] [Algebra K L] [Algebra A L]
  [IsScalarTower A K L] [IsScalarTower A B L] [IsFractionRing A K]
  [IsLocalization (Algebra.algebraMapSubmonoid B A⁰) L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L] [Fintype ι] [DecidableEq ι]

/-- The **Cramer adjugate lift** from the complementary module
`Bᵛ = (Algebra.traceForm K L).dualSubmodule ((1 : Submodule B L).restrictScalars A)` back to `B`,
sending `x ∈ Bᵛ` to the element of `B` whose `b`-coordinates are obtained by multiplying the
`bᵛ`-coordinates of `x` by `(Algebra.traceMatrix A b).adjugate`. -/
noncomputable def traceDualCramerLift (b : Basis ι A B) :
    ((Algebra.traceForm K L).dualSubmodule ((1 : Submodule B L).restrictScalars A)) →ₗ[A] B :=
  b.equivFun.symm.toLinearMap ∘ₗ
    Matrix.mulVecLin (Algebra.traceMatrix A b).adjugate ∘ₗ
    (b.traceDualIntegralBasis (K := K) (L := L)).equivFun.toLinearMap

/-- Explicit unfolding equation for `Module.Basis.traceDualCramerLift`. -/
theorem traceDualCramerLift_def (b : Basis ι A B) :
    b.traceDualCramerLift (K := K) (L := L) =
      b.equivFun.symm.toLinearMap ∘ₗ
        Matrix.mulVecLin (Algebra.traceMatrix A b).adjugate ∘ₗ
        (b.traceDualIntegralBasis (K := K) (L := L)).equivFun.toLinearMap :=
  (rfl)

/-- In `b`-coordinates, `Module.Basis.traceDualCramerLift` acts as multiplication by the adjugate
of `Algebra.traceMatrix A b` on `bᵛ`-coordinates. -/
theorem equivFun_traceDualCramerLift (b : Basis ι A B)
    (x : (Algebra.traceForm K L).dualSubmodule ((1 : Submodule B L).restrictScalars A)) :
    b.equivFun (b.traceDualCramerLift (K := K) (L := L) x) =
      (Algebra.traceMatrix A b).adjugate *ᵥ
        (b.traceDualIntegralBasis (K := K) (L := L)).equivFun x :=
  b.equivFun.apply_symm_apply _

/-- The `i`-th `b`-coordinate of `Module.Basis.traceDualCramerLift` equals the `i`-th entry of the
adjugate of `Algebra.traceMatrix A b` applied to the `bᵛ`-coordinate vector. -/
@[simp, grind =]
theorem repr_traceDualCramerLift (b : Basis ι A B)
    (x : (Algebra.traceForm K L).dualSubmodule ((1 : Submodule B L).restrictScalars A)) (i : ι) :
    b.repr (b.traceDualCramerLift (K := K) (L := L) x) i =
      ((Algebra.traceMatrix A b).adjugate *ᵥ
        (b.traceDualIntegralBasis (K := K) (L := L)).equivFun x) i :=
  congrFun (b.equivFun_traceDualCramerLift (K := K) (L := L) x) i

/-- Explicit basis expansion of `Module.Basis.traceDualCramerLift`:
`Cram_b(x) = ∑ i, (∑ j, adj(M_Tr(b))_{i, j} [x]_{bᵛ, j}) • b_i`. -/
theorem traceDualCramerLift_apply (b : Basis ι A B)
    (x : (Algebra.traceForm K L).dualSubmodule ((1 : Submodule B L).restrictScalars A)) :
    b.traceDualCramerLift (K := K) (L := L) x =
      ∑ i, (∑ j, (Algebra.traceMatrix A b).adjugate i j *
        (b.traceDualIntegralBasis (K := K) (L := L)).repr x j) • b i := by
  conv_lhs => rw [← b.sum_repr (b.traceDualCramerLift (K := K) (L := L) x)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [b.repr_traceDualCramerLift, Matrix.mulVec, dotProduct]
  rfl

/-- With respect to the complementary-module basis `bᵛ` of `Bᵛ` and `b` of `B`, the matrix of
`Module.Basis.traceDualCramerLift` is the adjugate of `Algebra.traceMatrix A b`. -/
@[simp]
theorem toMatrix_traceDualCramerLift (b : Basis ι A B) :
    LinearMap.toMatrix (b.traceDualIntegralBasis (K := K) (L := L)) b
      (b.traceDualCramerLift (K := K) (L := L)) =
      (Algebra.traceMatrix A b).adjugate := by
  ext i j
  rw [LinearMap.toMatrix_apply, b.repr_traceDualCramerLift, Matrix.mulVec, dotProduct]
  simp

/-- Composing `Module.Basis.traceDualCramerLift` after `Module.Basis.algebraToTraceDual` equals
scalar multiplication by `Algebra.discr A b` on `B`. -/
@[simp]
theorem traceDualCramerLift_comp_algebraToTraceDual (b : Basis ι A B) :
    b.traceDualCramerLift (K := K) (L := L) ∘ₗ b.algebraToTraceDual (K := K) (L := L) =
      Algebra.discr A b • LinearMap.id := by
  ext x
  apply b.equivFun.injective
  have h := DFunLike.congr_fun
    (b.traceDualIntegralBasis_equivFun_comp_algebraToTraceDual (K := K) (L := L)) x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply,
    LinearMap.id_apply, map_smul] at h ⊢
  rw [b.equivFun_traceDualCramerLift, h, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
    Matrix.adjugate_mul, ← Algebra.discr_def, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- Applying `Module.Basis.traceDualCramerLift` to `b.algebraToTraceDual x` scales `x : B` by
`Algebra.discr A b`. -/
@[simp, grind =]
theorem traceDualCramerLift_algebraToTraceDual (b : Basis ι A B) (x : B) :
    b.traceDualCramerLift (K := K) (L := L) (b.algebraToTraceDual (K := K) (L := L) x) =
      Algebra.discr A b • x :=
  DFunLike.congr_fun (b.traceDualCramerLift_comp_algebraToTraceDual (K := K) (L := L)) x

/-- Composing `Module.Basis.algebraToTraceDual` after `Module.Basis.traceDualCramerLift` equals
scalar multiplication by `Algebra.discr A b` on the complementary module `Bᵛ`. -/
@[simp]
theorem algebraToTraceDual_comp_traceDualCramerLift (b : Basis ι A B) :
    b.algebraToTraceDual (K := K) (L := L) ∘ₗ b.traceDualCramerLift (K := K) (L := L) =
      Algebra.discr A b • LinearMap.id := by
  ext x : 1
  apply (b.traceDualIntegralBasis (K := K) (L := L)).equivFun.injective
  have h := DFunLike.congr_fun
    (b.traceDualIntegralBasis_equivFun_comp_algebraToTraceDual (K := K) (L := L))
    (b.traceDualCramerLift (K := K) (L := L) x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply,
    LinearMap.id_apply, map_smul] at h ⊢
  rw [h, b.equivFun_traceDualCramerLift, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
    Matrix.mul_adjugate, ← Algebra.discr_def, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- Applying `Module.Basis.algebraToTraceDual` to `b.traceDualCramerLift x` scales `x : Bᵛ` by
`Algebra.discr A b`. -/
@[simp, grind =]
theorem algebraToTraceDual_traceDualCramerLift (b : Basis ι A B)
    (x : (Algebra.traceForm K L).dualSubmodule ((1 : Submodule B L).restrictScalars A)) :
    b.algebraToTraceDual (K := K) (L := L) (b.traceDualCramerLift (K := K) (L := L) x) =
      Algebra.discr A b • x :=
  DFunLike.congr_fun (b.algebraToTraceDual_comp_traceDualCramerLift (K := K) (L := L)) x

/-- Scaling any element `x ∈ Bᵛ` by `Algebra.discr A b` inside `L` yields the image of its Cramer
adjugate lift `b.traceDualCramerLift x ∈ B`. -/
theorem discr_smul_coe_eq_algebraMap_traceDualCramerLift (b : Basis ι A B)
    (x : (Algebra.traceForm K L).dualSubmodule ((1 : Submodule B L).restrictScalars A)) :
    Algebra.discr A b • (x : L) = algebraMap B L (b.traceDualCramerLift (K := K) (L := L) x) := by
  have h := congrArg Subtype.val (b.algebraToTraceDual_traceDualCramerLift (K := K) (L := L) x)
  simpa only [coe_algebraToTraceDual, SetLike.val_smul] using h.symm

/-- The discriminant `Algebra.discr A b` annihilates every class in the complementary-module
quotient `Bᵛ ⧸ im(algebraToTraceDual)`. -/
@[simp]
theorem discr_smul_traceDual_quotient_eq_zero (b : Basis ι A B)
    (q : ((Algebra.traceForm K L).dualSubmodule ((1 : Submodule B L).restrictScalars A)) ⧸
      LinearMap.range (b.algebraToTraceDual (K := K) (L := L))) :
    Algebra.discr A b • q = 0 := by
  refine Submodule.Quotient.induction_on _ q fun x ↦ ?_
  rw [← Submodule.Quotient.mk_smul, ← b.algebraToTraceDual_traceDualCramerLift (K := K) (L := L) x,
    Submodule.Quotient.mk_eq_zero]
  exact ⟨b.traceDualCramerLift (K := K) (L := L) x, rfl⟩

/-- The discriminant `Algebra.discr A b` belongs to the `A`-module annihilator of the
complementary-module cokernel `Bᵛ ⧸ im(algebraToTraceDual)`. -/
theorem discr_mem_annihilator_traceDual_quotient (b : Basis ι A B) :
    Algebra.discr A b ∈ Module.annihilator A
      (((Algebra.traceForm K L).dualSubmodule ((1 : Submodule B L).restrictScalars A)) ⧸
        LinearMap.range (b.algebraToTraceDual (K := K) (L := L))) :=
  Module.mem_annihilator.mpr (b.discr_smul_traceDual_quotient_eq_zero (K := K) (L := L))

/-- **Five-way self-duality equivalence.** For a finite free `A`-algebra `B` with `A`-basis `b`
over an integral domain `A` with fraction field `K` whose localization at `A⁰` is a finite
separable extension `L / K`, the following are equivalent:
1. `Algebra.discr A b` is a unit in `A`;
2. `Algebra.traceMatrix A b` is invertible in `Matrix ι ι A`;
3. `b.algebraToTraceDual : B →ₗ[A] Bᵛ` is surjective;
4. the trace pairing `Algebra.traceForm A B : B →ₗ[A] Dual A B` is bijective;
5. `B` is an étale `A`-algebra. -/
theorem isUnit_discr_tfae (b : Basis ι A B) :
    [IsUnit (Algebra.discr A b),
      IsUnit (Algebra.traceMatrix A b),
      Function.Surjective (b.algebraToTraceDual (K := K) (L := L)),
      Function.Bijective (Algebra.traceForm A B),
      Algebra.Etale A B].TFAE := by
  have : Module.Free A B := Module.Free.of_basis b
  have : Module.Finite A B := Module.Finite.of_basis b
  tfae_have 1 ↔ 2 := by
    rw [Algebra.discr_def, Matrix.isUnit_iff_isUnit_det]
  tfae_have 2 ↔ 3 := by
    rw [← Matrix.mulVec_surjective_iff_isUnit, ← Matrix.coe_mulVecLin,
      ← LinearMap.range_eq_top, ← LinearMap.range_eq_top,
      ← Submodule.Quotient.subsingleton_iff, ← Submodule.Quotient.subsingleton_iff]
    exact (b.traceDualQuotientEquiv (K := K) (L := L)).subsingleton_congr.symm
  tfae_have 1 ↔ 5 := (TauCeti.Algebra.etale_iff_isUnit_discr b).symm
  tfae_have 5 ↔ 4 := by
    rw [Algebra.etale_iff_projectiveTraceForm_bijective, Algebra.projectiveTraceForm_eq_traceForm]
  tfae_finish

/-- The canonical inclusion `b.algebraToTraceDual : B →ₗ[A] Bᵛ` has range `⊤` if and only if
`Algebra.discr A b` is a unit in `A`. -/
theorem range_algebraToTraceDual_eq_top_iff_isUnit_discr (b : Basis ι A B) :
    LinearMap.range (b.algebraToTraceDual (K := K) (L := L)) = ⊤ ↔
      IsUnit (Algebra.discr A b) :=
  LinearMap.range_eq_top.trans ((b.isUnit_discr_tfae (K := K) (L := L)).out 3 1)

end CramerLift

section SubsingletonQuotient

variable {A K B L ι : Type*} [CommRing A] [IsDomain A] [Field K] [CommRing B] [Field L]
  [Algebra A K] [Algebra A B] [Algebra B L] [Algebra K L] [Algebra A L]
  [IsScalarTower A K L] [IsScalarTower A B L] [IsFractionRing A K]
  [IsLocalization (Algebra.algebraMapSubmonoid B A⁰) L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L] [Finite ι]

/-- The complementary-module cokernel `Bᵛ ⧸ im(algebraToTraceDual)` is trivial if and only if `B`
is étale over `A`. -/
theorem subsingleton_traceDual_quotient_iff_etale (b : Basis ι A B) :
    Subsingleton
        (((Algebra.traceForm K L).dualSubmodule ((1 : Submodule B L).restrictScalars A)) ⧸
          LinearMap.range (b.algebraToTraceDual (K := K) (L := L))) ↔
      Algebra.Etale A B := by
  classical
  let _ := Fintype.ofFinite ι
  exact Submodule.Quotient.subsingleton_iff.trans
    (LinearMap.range_eq_top.trans ((b.isUnit_discr_tfae (K := K) (L := L)).out 3 5))

end SubsingletonQuotient

end Module.Basis

