/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Symplectic.ExactSymplectomorphism
public import PaperLib.Geometry.SymplecticFloer.ConleyZehnder.Defs
public import Mathlib.Geometry.Manifold.Instances.Icc
public import TauCeti.Geometry.Symplectic.Darboux.EuclideanBasis
public import TauCeti.Geometry.Symplectic.Liouville.CylindricalEnd
public import TauCeti.Geometry.Symplectic.Liouville.Domain
public import TauCeti.Geometry.Symplectic.Liouville.Radial
public import TauCeti.Geometry.Symplectic.Liouville.RadialHamiltonian

import PaperLib.Geometry.SymplecticFloer.ConleyZehnder.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorField.Prod
import TauCeti.Geometry.Symplectic.Manifold.Rescale

/-!
# Abstract Contact Open Books, Codimension-Zero Fixed Families, and Compatible Growth

This module develops foundational definitions and theorems for abstract contact open books on
Liouville domains, compact connected codimension-zero fixed-point submanifolds with corners, and
compatible radial Hamiltonian growth on cylindrical ends under standard Lean axioms:

1. **Abstract contact open books and graded isotopies
   (`PaperLib.ContactOpenBook.AbstractContactOpenBook`,
   `PaperLib.ContactOpenBook.GradedACOBIsotopy`)**: a smooth diffeomorphism
   $\varphi \colon M \simeq_m M$ preserving a Liouville domain $(W, \omega, \alpha)$, equal to the
   identity on an open collar around $\partial W$, and satisfying
   $\varphi^* \alpha - \alpha = -dA$ for a smooth action function $A \colon M \to \mathbb{R}$,
   together with identity/composition/iteration laws, pullback preservation of $\omega$, exact
   symplectomorphism bridges, action constancy on open fixed sets, and smooth graded isotopies
   equipped with a continuous symplectic trivialization of $(TM, \omega)$ coupling the vertical
   symplectic frame path to the linearized monodromy $d\varphi_t$.
2. **Codimension-zero fixed families (`PaperLib.ContactOpenBook.CodimZeroFixedFamily`)**: a compact
   connected fixed-point component $B \subseteq \mathrm{Fix}(\varphi) \cap W$ equipped with a
   codimension-zero manifold-with-corners chart atlas covering $B$, boundary splitting into domain
   boundary $\partial^W B = B \cap \partial W$ and positive/negative interior frontiers
   $\partial^\pm B$ relative to a collar Hamiltonian, vanishing criteria for $\partial^- B$, and
   constancy of the action $A$ across $B$.
3. **Compatible Hamiltonian growth (`PaperLib.ContactOpenBook.GrowsCompatibly`)**: an equivalence
   relation on Hamiltonians asymptotic to positive radial slopes along the cylindrical end,
   together with rescaling and Hamiltonian vector field proportionality identities.
4. **Concrete examples and non-exact obstructions**: the Euclidean closed unit-disk abstract
   contact open book, its constant graded isotopy, an explicit manifold-with-corners
   `CodimZeroFixedFamily` on $[-1/2, 1/2]^2 \subseteq D^2$, and the non-existence of an abstract
   contact open book for a non-exact cylinder momentum shift on $(\mathbb{R}/\mathbb{Z}) \times
   \mathbb{R}$.

## Main definitions

- `PaperLib.ContactOpenBook.AbstractContactOpenBook`, `AbstractContactOpenBook.refl`,
  `AbstractContactOpenBook.comp`, `AbstractContactOpenBook.iterate`.
- `PaperLib.ContactOpenBook.GradedACOBIsotopy`, `GradedACOBIsotopy.linearizedMonodromyEquiv`,
  `GradedACOBIsotopy.gradingFrame`, `GradedACOBIsotopy.gradingPath`,
  `GradedACOBIsotopy.conleyZehnderAt`, `GradedACOBIsotopy.refl`.
- `PaperLib.ContactOpenBook.CodimZeroFixedFamily`, `CodimZeroFixedFamily.boundaryW`,
  `CodimZeroFixedFamily.interiorFrontier`, `CodimZeroFixedFamily.posBoundary`,
  `CodimZeroFixedFamily.negBoundary`.
- `PaperLib.ContactOpenBook.GrowsCompatibly`.
- `PaperLib.ContactOpenBook.closedUnitDisk`, `PaperLib.ContactOpenBook.stdSymplecticTwoForm`,
  `PaperLib.ContactOpenBook.stdRadialOneForm`, `PaperLib.ContactOpenBook.closedUnitDiskACOB`,
  `PaperLib.ContactOpenBook.closedUnitDiskACOBIsotopy`,
  `PaperLib.ContactOpenBook.closedUnitDiskFixedFamily`.

## Main results

- `AbstractContactOpenBook.phi_iterate`, `AbstractContactOpenBook.action_iterate`,
  `AbstractContactOpenBook.isExactSymplectomorphismWith`,
  `AbstractContactOpenBook.mem_exactSymplectomorphismSubgroup`,
  `AbstractContactOpenBook.mpullback_symplecticForm`,
  `AbstractContactOpenBook.action_const_on_open_fixed`.
- `GradedACOBIsotopy.isSymplectomorphism_linearizedMonodromyEquiv`,
  `GradedACOBIsotopy.coe_gradingFrame`, `GradedACOBIsotopy.continuous_gradingFrame`,
  `GradedACOBIsotopy.gradingPath_apply`, `GradedACOBIsotopy.conleyZehnderAt_eq_of_homotopic`,
  `GradedACOBIsotopy.conleyZehnderAt_refl`.
- `CodimZeroFixedFamily.negBoundary_eq_empty_of_nonneg`,
  `CodimZeroFixedFamily.frontier_subset_boundaryW_union_interiorFrontier`,
  `CodimZeroFixedFamily.action_const`.
- `GrowsCompatibly.symm`, `GrowsCompatibly.trans`, `GrowsCompatibly.refl_of_isLinearAtInfinity`,
  `GrowsCompatibly.equivalence_on_positiveSlope`, `GrowsCompatibly.const_smul`,
  `GrowsCompatibly.hamiltonianVectorField_eq_smul_liouvilleRadial`.
- `isLiouvilleDomain_closedUnitDisk`, `conleyZehnderAt_closedUnitDiskACOBIsotopy`,
  `not_exists_acob_cylinderMomentumShift`.

## References

- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, Oxford University Press, 1995.
  DOI: `10.1093/oso/9780198511779.001.0001`.
- P. Seidel, *Fukaya Categories and Picard–Lefschetz Theory*, European Mathematical Society, 2008.
  DOI: `10.4171/063`.
- U. Frauenfelder and O. van Koert, *The Restricted Three-Body Problem and Holomorphic Curves*,
  Birkhäuser, 2018. DOI: `10.1007/978-3-319-72278-8`.
- J. B. Etnyre and B. Özbağcı, *Invariants of contact structures from open books*, Trans. Amer.
  Math. Soc. 360 (2008), 3133–3147. DOI: `10.1090/s0002-9947-08-04459-0`.
- V. L. Ginzburg, *The Conley conjecture*, Ann. of Math. 172 (2010), 1127–1180.
  DOI: `10.4007/annals.2010.172.1127`.
- A. Floer, *Morse theory for Lagrangian intersections*, J. Differential Geom. 28 (1988), 513–547.
  DOI: `10.4310/jdg/1214442477`.
-/

public section

noncomputable section

open Set Topology TauCeti
open scoped Manifold

namespace PaperLib.ContactOpenBook

/-! ### 1. Abstract Contact Open Books and Graded ACOB Isotopies -/

section AbstractContactOpenBook

/-- An **abstract contact open book** on a Liouville domain `(M, ω, α, W)` consists of a smooth
self-diffeomorphism `φ : Diffeomorph I I M M (⊤ : ℕ∞)` preserving `W`, equal to the identity on an
open collar around `frontier W`, together with a smooth action function `action : M → ℝ`
satisfying `φ^* α - α = -d(action)`. -/
structure AbstractContactOpenBook {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] (ω : SmoothTwoForm I M) (α : SmoothForm I M ℝ 1)
    (W : Set M) where
  /-- The underlying Liouville domain structure. -/
  domain : IsLiouvilleDomain ω α W
  /-- The monodromy diffeomorphism of the ambient symplectic manifold. -/
  φ : Diffeomorph I I M M (⊤ : ℕ∞)
  /-- The monodromy preserves the Liouville domain `W`. -/
  image_domain : ⇑φ '' W = W
  /-- An open collar neighborhood of the boundary `frontier W`. -/
  collar : Set M
  /-- The collar is open. -/
  isOpen_collar : IsOpen collar
  /-- The collar contains the boundary `frontier W`. -/
  frontier_subset_collar : frontier W ⊆ collar
  /-- The monodromy is the identity on the collar. -/
  eq_on_collar : ∀ x ∈ collar, φ x = x
  /-- The smooth action function `A : M → ℝ`. -/
  action : M → ℝ
  /-- Smoothness of the action function. -/
  contMDiff_action : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) action
  /-- Exactness of the monodromy with negative primitive `-action`: `φ^* α - α = -d(action)`. -/
  mpullback_sub_eq : mpullback I I φ α.1 - α.1 = -mextDeriv (RoughForm.ofFunction I action)

namespace AbstractContactOpenBook

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M}

/-- The identity abstract contact open book on any Liouville domain, with zero action and
`Set.univ` collar. -/
@[expose, simps]
def refl (hW : IsLiouvilleDomain ω α W) : AbstractContactOpenBook I M ω α W where
  domain := hW
  φ := 1
  image_domain := by simp
  collar := univ
  isOpen_collar := isOpen_univ
  frontier_subset_collar := subset_univ _
  eq_on_collar _ _ := rfl
  action := 0
  contMDiff_action := contMDiff_const
  mpullback_sub_eq := by simp [mextDeriv_ofFunction_zero]

/-- Composition of two abstract contact open books on the same Liouville domain: `A₂.comp A₁` has
monodromy `A₂.φ * A₁.φ` (`A₂.φ ∘ A₁.φ`), collar `A₂.collar ∩ A₁.collar`, and cocycle action
`A₂.action ∘ A₁.φ + A₁.action`. -/
@[expose, simps]
def comp (A₂ A₁ : AbstractContactOpenBook I M ω α W) :
    AbstractContactOpenBook I M ω α W where
  domain := A₁.domain
  φ := A₂.φ * A₁.φ
  image_domain := by
    rw [Diffeomorph.coe_mul, Set.image_comp, A₁.image_domain, A₂.image_domain]
  collar := A₂.collar ∩ A₁.collar
  isOpen_collar := A₂.isOpen_collar.inter A₁.isOpen_collar
  frontier_subset_collar := subset_inter A₂.frontier_subset_collar A₁.frontier_subset_collar
  eq_on_collar x hx := by
    rw [Diffeomorph.coe_mul, Function.comp_apply, A₁.eq_on_collar x hx.2, A₂.eq_on_collar x hx.1]
  action := A₂.action ∘ A₁.φ + A₁.action
  contMDiff_action := (A₂.contMDiff_action.comp A₁.φ.contMDiff).add A₁.contMDiff_action
  mpullback_sub_eq := by
    have h₁ : mpullback I I A₁.φ α.1 - α.1 = -mextDeriv (RoughForm.ofFunction I A₁.action) :=
      A₁.mpullback_sub_eq
    have h₂ : mpullback I I A₂.φ α.1 - α.1 = -mextDeriv (RoughForm.ofFunction I A₂.action) :=
      A₂.mpullback_sub_eq
    have hpull : mpullback I I (A₂.φ * A₁.φ) α.1 =
        mpullback I I A₁.φ (mpullback I I A₂.φ α.1) := by
      rw [Diffeomorph.coe_mul,
        mpullback_comp (A₁.φ.mdifferentiable (by simp)) (A₂.φ.mdifferentiable (by simp))]
    have hadd : mpullback I I (A₂.φ * A₁.φ) α.1 - α.1 =
        mpullback I I A₁.φ (mpullback I I A₂.φ α.1 - α.1) + (mpullback I I A₁.φ α.1 - α.1) := by
      rw [hpull, mpullback_sub]; abel
    have hmp_neg : ∀ η : RoughForm I M ℝ 1, mpullback I I A₁.φ (-η) = -mpullback I I A₁.φ η :=
      fun η ↦ by funext x; ext v; simp [mpullback_apply]
    rw [hadd, h₁, h₂, hmp_neg,
      mpullback_mextDeriv_ofFunction (A₁.φ.mdifferentiable (by simp))
        (A₂.contMDiff_action.mdifferentiable (by simp)),
      ← neg_add, mextDeriv_ofFunction_add
        ((A₂.contMDiff_action.comp A₁.φ.contMDiff).mdifferentiable (by simp))
        (A₁.contMDiff_action.mdifferentiable (by simp))]

/-- The `n`-fold iterate of an abstract contact open book under composition. -/
@[expose]
def iterate (A : AbstractContactOpenBook I M ω α W) : ℕ → AbstractContactOpenBook I M ω α W
  | 0 => refl A.domain
  | n + 1 => A.comp (A.iterate n)

@[simp]
theorem iterate_zero (A : AbstractContactOpenBook I M ω α W) :
    A.iterate 0 = refl A.domain := rfl

@[simp]
theorem iterate_succ (A : AbstractContactOpenBook I M ω α W) (n : ℕ) :
    A.iterate (n + 1) = A.comp (A.iterate n) := rfl

/-- The monodromy of the `n`-th iterate is `A.φ ^ n`. -/
@[simp]
theorem phi_iterate (A : AbstractContactOpenBook I M ω α W) (n : ℕ) :
    (A.iterate n).φ = A.φ ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ, comp_φ, ih, pow_succ']

/-- The action of the `n`-th iterate is the Birkhoff sum `∑ i ∈ range n, A.action ((A.φ ^ i) x)`. -/
@[simp]
theorem action_iterate (A : AbstractContactOpenBook I M ω α W) (n : ℕ) (x : M) :
    (A.iterate n).action x = ∑ i ∈ Finset.range n, A.action ((A.φ ^ i) x) := by
  induction n with
  | zero => simp [iterate_zero]
  | succ n ih =>
    rw [iterate_succ, comp_action, Pi.add_apply, Function.comp_apply, phi_iterate, ih,
      Finset.sum_range_succ, add_comm]

/-- Any abstract contact open book gives an exact symplectomorphism `(A.φ, -A.action)`. -/
theorem isExactSymplectomorphismWith (A : AbstractContactOpenBook I M ω α W) :
    PaperLib.Symplectic.IsExactSymplectomorphismWith A.φ α α (-A.action) := by
  rw [PaperLib.Symplectic.isExactSymplectomorphismWith_iff]
  refine ⟨A.contMDiff_action.neg, ?_⟩
  have hneg : -A.action = (-1 : ℝ) • A.action := by ext x; simp
  rw [hneg, RoughForm.ofFunction_smul, mextDeriv_smul, neg_one_smul, A.mpullback_sub_eq]

/-- The monodromy of an abstract contact open book lies in
`PaperLib.Symplectic.exactSymplectomorphismSubgroup α`. -/
theorem mem_exactSymplectomorphismSubgroup (A : AbstractContactOpenBook I M ω α W) :
    A.φ ∈ PaperLib.Symplectic.exactSymplectomorphismSubgroup α :=
  ⟨-A.action, A.isExactSymplectomorphismWith⟩

/-- Every abstract contact open book preserves the ambient symplectic two-form: `φ^* ω = ω`. -/
theorem mpullback_symplecticForm (A : AbstractContactOpenBook I M ω α W) :
    SmoothForm.mpullback A.φ A.φ.contMDiff ω = ω := by
  have hω : ω = mextDerivₗ I 1 α := Subtype.ext (by
    rw [mextDerivₗ_apply, A.domain.mextDeriv_eq])
  let A_sm : ContMDiffMap I 𝓘(ℝ) M ℝ (⊤ : ℕ∞) := ⟨A.action, A.contMDiff_action⟩
  let dA : SmoothForm I M ℝ 1 := mextDerivₗ I 0 (SmoothForm.ofFunction A_sm)
  have hsub : SmoothForm.mpullback A.φ A.φ.contMDiff α - α = -dA := by
    apply Subtype.ext
    change (SmoothForm.mpullback A.φ A.φ.contMDiff α).1 - α.1 = -(dA.1)
    rw [SmoothForm.coe_mpullback, mextDerivₗ_apply, SmoothForm.coe_ofFunction]
    exact A.mpullback_sub_eq
  have hpull_dα : SmoothForm.mpullback A.φ A.φ.contMDiff (mextDerivₗ I 1 α) =
      mextDerivₗ I 1 α := by
    rw [← SmoothForm.mextDerivₗ_mpullback]
    have heq : SmoothForm.mpullback A.φ A.φ.contMDiff α = α + (-dA) :=
      (eq_add_of_sub_eq hsub).trans (add_comm _ _)
    rw [heq, map_add, map_neg]
    have hd2 : mextDerivₗ I 1 dA = 0 := by
      apply Subtype.ext
      rw [mextDerivₗ_apply]
      have hdA : dA.1 = mextDeriv (RoughForm.ofFunction I A.action) := by
        dsimp [dA]
        rw [mextDerivₗ_apply, SmoothForm.coe_ofFunction]
        rfl
      rw [hdA]
      exact mextDeriv_mextDeriv_ofFunction (A.contMDiff_action.of_le (by simp))
    rw [hd2, neg_zero, add_zero]
  exact (congrArg (SmoothForm.mpullback A.φ A.φ.contMDiff) hω).trans (hpull_dα.trans hω.symm)

/-- On any connected open subset `U` pointwise fixed by `A.φ`, the action `A.action` is
constant. -/
theorem action_const_on_open_fixed (A : AbstractContactOpenBook I M ω α W) {U : Set M}
    (hU : IsOpen U) (hUconn : IsPreconnected U) (hfix : ∀ x ∈ U, A.φ x = x) :
    ∀ x ∈ U, ∀ y ∈ U, A.action x = A.action y := by
  have hderiv : ∀ x ∈ U, mfderiv I 𝓘(ℝ) A.action x = 0 := fun x hx ↦ by
    have hloc : (A.φ : M → M) =ᶠ[𝓝 x] id := Filter.eventually_of_mem (hU.mem_nhds hx) hfix
    have hmf_pt : ∀ u : TangentSpace I x, (mfderiv I I A.φ x u : E) = (u : E) := fun u ↦ by
      rw [hloc.mfderiv_eq, mfderiv_id]
      rfl
    have hpt_eq : ∀ (v : Fin 1 → TangentSpace I x) (y : M) (_ : x = y)
        (w : Fin 1 → TangentSpace I y) (hw : ∀ i, (w i : E) = (v i : E)),
        α.1 y w = α.1 x v := by
      rintro v y rfl w hw
      congr 1
      ext i
      exact hw i
    have hpull : mpullback I I A.φ α.1 x = α.1 x := by
      ext v
      rw [mpullback_apply]
      exact hpt_eq v (A.φ x) (hfix x hx).symm (fun i ↦ mfderiv I I A.φ x (v i))
        (fun i ↦ hmf_pt (v i))
    have hmext : mextDeriv (RoughForm.ofFunction I A.action) x = 0 := by
      have h0 : (mpullback I I A.φ α.1 - α.1) x = 0 := by
        rw [Pi.sub_apply, hpull, sub_self]
      rw [A.mpullback_sub_eq, Pi.neg_apply, neg_eq_zero] at h0
      exact h0
    exact (mextDeriv_ofFunction_apply_eq_zero_iff).1 hmext
  have hdiff : MDifferentiableOn I 𝓘(ℝ) A.action U :=
    (A.contMDiff_action.mdifferentiable (by simp)).mdifferentiableOn
  intro x hx y hy
  have hconst_loc : ∀ z ∈ U, A.action =ᶠ[𝓝 z] fun _ ↦ A.action z := fun z hz ↦
    hdiff.eventuallyEq_const_of_mfderiv_eq_zero hU hderiv hz
  let S₁ : Set M := {z ∈ U | A.action z = A.action x}
  let S₂ : Set M := {z ∈ U | A.action z ≠ A.action x}
  have hS₁ : IsOpen S₁ := isOpen_iff_mem_nhds.2 fun z ⟨hzU, hzx⟩ ↦
    Filter.mem_of_superset (Filter.inter_mem (hU.mem_nhds hzU) (hconst_loc z hzU))
      fun w ⟨hwU, hwa⟩ ↦ ⟨hwU, hwa.trans hzx⟩
  have hS₂ : IsOpen S₂ := isOpen_iff_mem_nhds.2 fun z ⟨hzU, hzx⟩ ↦
    Filter.mem_of_superset (Filter.inter_mem (hU.mem_nhds hzU) (hconst_loc z hzU))
      fun w ⟨hwU, hwa⟩ ↦ ⟨hwU, fun hwx ↦ hzx (hwa.symm.trans hwx)⟩
  have hcov : U ⊆ S₁ ∪ S₂ := fun z hz ↦ by
    by_cases hzx : A.action z = A.action x
    · exact Or.inl ⟨hz, hzx⟩
    · exact Or.inr ⟨hz, hzx⟩
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_iff.2 fun z ⟨hz1, hz2⟩ ↦ hz2.2 hz1.2
  have hU_sub : U ⊆ S₁ ∨ U ⊆ S₂ := hUconn.subset_or_subset hS₁ hS₂ hdisj hcov
  rcases hU_sub with h1 | h2
  · exact (h1 hy).2.symm
  · exact absurd rfl (h2 hx).2

end AbstractContactOpenBook

/-- A **graded abstract contact open book isotopy** on a $2n$-dimensional Liouville domain
`(M, ω, α, W)`: a smooth path of abstract contact open books starting at `start` and ending at
`finish`, equipped with a continuous symplectic trivialization `triv` of `(TM, ω)` over `M`.
The induced symplectic matrix path `gradingFrame t x ∈ GLSymplectic (Fin n) ℝ` is the
linearized monodromy `mfderiv I I (family t).φ x` expressed in `triv`. -/
structure GradedACOBIsotopy {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] (ω : SmoothTwoForm I M)
    (α : SmoothForm I M ℝ 1) (W : Set M) (n : ℕ) where
  /-- The model space has real dimension `2 * n`. -/
  finrank_eq : Module.finrank ℝ E = 2 * n
  /-- Initial abstract contact open book. -/
  start : AbstractContactOpenBook I M ω α W
  /-- Terminal abstract contact open book. -/
  finish : AbstractContactOpenBook I M ω α W
  /-- Time-indexed family of abstract contact open books along `[0, 1]`. -/
  family : unitInterval → AbstractContactOpenBook I M ω α W
  /-- Endpoints agree with `start` and `finish`. -/
  family_zero : family 0 = start
  family_one : family 1 = finish
  /-- Joint smoothness of `(t, x) ↦ (family t).φ x`. -/
  contMDiff_family :
    ContMDiff ((𝓡∂ 1).prod I) I (⊤ : ℕ∞) (fun p : unitInterval × M ↦ ((family p.1).φ p.2 : M))
  /-- Symplectic trivialization of `(TM, ω)` identifying each fiber `T_x M` with
  `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`. -/
  triv : (x : M) → TangentSpace I x ≃L[ℝ] (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
  /-- Every fiber equivalence `triv x` pulls back `stdSymplecticForm` to `ω_x`. -/
  isSymplectomorphism_triv : ∀ x : M,
    (start.domain.isSymplectic.isNondegenerate.symplecticFormAt x).IsSymplectomorphism
      (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))) (triv x).toLinearEquiv
  /-- Continuity of the trivialization on `TangentBundle I M`. -/
  continuous_triv : Continuous (fun v : TangentBundle I M ↦ triv v.1 v.2)
  /-- Continuity of the inverse trivialization `M × (ℝ^n × ℝ^n) → TangentBundle I M`. -/
  continuous_triv_symm :
    Continuous (fun p : M × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
      (⟨p.1, (triv p.1).symm p.2⟩ : TangentBundle I M))

namespace GradedACOBIsotopy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M} {n : ℕ}

/-- The linearized monodromy `mfderiv I I (G.family t).φ x` expressed in the symplectic
trivialization `G.triv` as a linear automorphism of `ℝ^n × ℝ^n`. -/
def linearizedMonodromyEquiv (G : GradedACOBIsotopy I M ω α W n) (t : unitInterval) (x : M) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  ((G.triv x).symm.toLinearEquiv.trans
    (((G.family t).φ.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv)).trans
    (G.triv ((G.family t).φ x)).toLinearEquiv

/-- Evaluation of `GradedACOBIsotopy.linearizedMonodromyEquiv` in terms of `mfderiv`. -/
@[simp]
theorem linearizedMonodromyEquiv_apply (G : GradedACOBIsotopy I M ω α W n) (t : unitInterval)
    (x : M) (v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    G.linearizedMonodromyEquiv t x v =
      G.triv ((G.family t).φ x) (mfderiv I I (G.family t).φ x ((G.triv x).symm v)) := by
  change G.triv ((G.family t).φ x)
      (((G.family t).φ.mfderivToContinuousLinearEquiv (by simp) x :
        TangentSpace I x →L[ℝ] TangentSpace I ((G.family t).φ x)) ((G.triv x).symm v)) = _
  rw [(G.family t).φ.mfderivToContinuousLinearEquiv_coe (by simp) (x := x)]

/-- The trivialized linearized monodromy `G.linearizedMonodromyEquiv t x` is a linear
symplectomorphism of `(ℝ^n × ℝ^n, stdSymplecticForm)`. -/
theorem isSymplectomorphism_linearizedMonodromyEquiv (G : GradedACOBIsotopy I M ω α W n)
    (t : unitInterval) (x : M) :
    (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).IsSymplectomorphism
      (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))) (G.linearizedMonodromyEquiv t x) := by
  have hnd : ω.IsNondegenerate := G.start.domain.isSymplectic.isNondegenerate
  have hmf : (hnd.symplecticFormAt x).IsSymplectomorphism
      (hnd.symplecticFormAt ((G.family t).φ x))
      (((G.family t).φ.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv) := by
    rw [SymplecticForm.isSymplectomorphism_iff]
    intro v w
    rw [hnd.symplecticFormAt_apply, hnd.symplecticFormAt_apply]
    have hcoe := (G.family t).φ.mfderivToContinuousLinearEquiv_coe (by simp) (x := x)
    have hv : (((G.family t).φ.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv v) =
        mfderiv I I (G.family t).φ x v := congrArg (· v) hcoe
    have hw : (((G.family t).φ.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv w) =
        mfderiv I I (G.family t).φ x w := congrArg (· w) hcoe
    rw [hv, hw]
    have hpull := congrArg (fun η ↦ SmoothBundleForm.eval₂ η x v w)
      (G.family t).mpullback_symplecticForm
    rw [SmoothForm.eval₂_mpullback] at hpull
    exact hpull
  exact ((G.isSymplectomorphism_triv x).symm.trans hmf).trans
    (G.isSymplectomorphism_triv ((G.family t).φ x))

private lemma toMatrix_mem_symplecticGroup_of_isSymplectomorphism
    {L : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hL : (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).IsSymplectomorphism
      (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))) L) :
    LinearMap.toMatrix (stdSymplecticBasis (Fin n)) (stdSymplecticBasis (Fin n)) L.toLinearMap ∈
      Matrix.symplecticGroup (Fin n) ℝ := by
  let b := stdSymplecticBasis (Fin n)
  let A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := LinearMap.toMatrix b b L.toLinearMap
  have hATJ : A.transpose * Matrix.J (Fin n) ℝ * A = Matrix.J (Fin n) ℝ := by
    ext i j
    have hJ : LinearMap.BilinForm.toMatrix b
        (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).toBilinForm =
        Matrix.J (Fin n) ℝ := toMatrix_stdSymplecticBasis (ι := Fin n)
    have hbil : stdSymplecticForm (V := EuclideanSpace ℝ (Fin n)) (L (b i)) (L (b j)) =
        stdSymplecticForm (V := EuclideanSpace ℝ (Fin n)) (b i) (b j) :=
      (SymplecticForm.isSymplectomorphism_iff.mp hL) (b i) (b j)
    have hLi : L (b i) = ∑ k, A k i • b k := by
      rw [← b.sum_repr (L (b i))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [A, LinearMap.toMatrix_apply]
    have hLj : L (b j) = ∑ l, A l j • b l := by
      rw [← b.sum_repr (L (b j))]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp [A, LinearMap.toMatrix_apply]
    have hLHS : stdSymplecticForm (V := EuclideanSpace ℝ (Fin n)) (L (b i)) (L (b j)) =
        (A.transpose * Matrix.J (Fin n) ℝ * A) i j := by
      rw [hLi, hLj]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.transpose_apply, ← hJ, LinearMap.BilinForm.toMatrix_apply,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    have hRHS : stdSymplecticForm (V := EuclideanSpace ℝ (Fin n)) (b i) (b j) =
        Matrix.J (Fin n) ℝ i j := by
      rw [← hJ, LinearMap.BilinForm.toMatrix_apply]
    rw [← hLHS, hbil, hRHS]
  have hAT : A.transpose ∈ Matrix.symplecticGroup (Fin n) ℝ := by
    rw [SymplecticGroup.mem_iff, Matrix.transpose_transpose]
    exact hATJ
  simpa [Matrix.transpose_transpose] using SymplecticGroup.transpose_mem hAT

/-- The symplectic matrix `gradingFrame t x ∈ GLSymplectic (Fin n) ℝ` representing the linearized
monodromy `mfderiv I I (G.family t).φ x` in the symplectic trivialization `G.triv` relative to
`stdSymplecticBasis (Fin n)`. -/
def gradingFrame (G : GradedACOBIsotopy I M ω α W n) (t : unitInterval) (x : M) :
    GLSymplectic (Fin n) ℝ :=
  let b := stdSymplecticBasis (Fin n)
  let L := G.linearizedMonodromyEquiv t x
  let u : GL (Fin n ⊕ Fin n) ℝ :=
    { val := LinearMap.toMatrix b b L.toLinearMap
      inv := LinearMap.toMatrix b b L.symm.toLinearMap
      val_inv := by
        rw [← LinearMap.toMatrix_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
          LinearEquiv.refl_toLinearMap, LinearMap.toMatrix_id]
      inv_val := by
        rw [← LinearMap.toMatrix_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
          LinearEquiv.refl_toLinearMap, LinearMap.toMatrix_id] }
  ⟨u, GLSymplectic.mem_iff_mem_symplecticGroup.mpr
    (toMatrix_mem_symplecticGroup_of_isSymplectomorphism
      (G.isSymplectomorphism_linearizedMonodromyEquiv t x))⟩

/-- The underlying matrix of `G.gradingFrame t x` is the matrix of
`G.linearizedMonodromyEquiv t x` in `stdSymplecticBasis (Fin n)`. -/
@[simp]
theorem coe_gradingFrame (G : GradedACOBIsotopy I M ω α W n) (t : unitInterval) (x : M) :
    ((G.gradingFrame t x : GL (Fin n ⊕ Fin n) ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) =
      LinearMap.toMatrix (stdSymplecticBasis (Fin n)) (stdSymplecticBasis (Fin n))
        (G.linearizedMonodromyEquiv t x).toLinearMap := by
  rfl

/-- Continuity of the vertical symplectic frame grading `(t, x) ↦ G.gradingFrame t x`, derived
from joint smoothness of `G.family` and continuity of the symplectic trivialization `G.triv`. -/
theorem continuous_gradingFrame (G : GradedACOBIsotopy I M ω α W n) :
    Continuous (Function.uncurry G.gradingFrame) := by
  let b := stdSymplecticBasis (Fin n)
  let F : unitInterval × M → M := fun p ↦ (G.family p.1).φ p.2
  have hF_tm : Continuous (tangentMap ((𝓡∂ 1).prod I) I F) :=
    G.contMDiff_family.continuous_tangentMap (by simp)
  have hval : Continuous (fun p : unitInterval × M ↦
      ((G.gradingFrame p.1 p.2 : GL (Fin n ⊕ Fin n) ℝ) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have hsj : Continuous (fun x : M ↦
        (⟨x, (G.triv x).symm (b j)⟩ : TangentBundle I M)) :=
      G.continuous_triv_symm.comp (continuous_id.prodMk continuous_const)
    have hsec : Continuous (fun p : unitInterval × M ↦
        (⟨(p.1, p.2), ((0 : EuclideanSpace ℝ (Fin 1)), (G.triv p.2).symm (b j))⟩ :
          TangentBundle ((𝓡∂ 1).prod I) (unitInterval × M))) :=
      (contMDiff_equivTangentBundleProd_symm (I := 𝓡∂ 1) (I' := I) (n := 0)).continuous.comp
        (((Bundle.contMDiff_zeroSection (IB := 𝓡∂ 1) (n := 0) ℝ
            (TangentSpace (𝓡∂ 1) : unitInterval → Type _)).continuous.comp continuous_fst).prodMk
          (hsj.comp continuous_snd))
    have hcomp : Continuous (fun p : unitInterval × M ↦
        (b.equivFun.toContinuousLinearEquiv (G.triv ((tangentMap ((𝓡∂ 1).prod I) I F
          ⟨(p.1, p.2), ((0 : EuclideanSpace ℝ (Fin 1)), (G.triv p.2).symm (b j))⟩).1)
          (tangentMap ((𝓡∂ 1).prod I) I F
            ⟨(p.1, p.2), ((0 : EuclideanSpace ℝ (Fin 1)), (G.triv p.2).symm (b j))⟩).2)) i) := by
      have hcoord : Continuous (fun v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          b.equivFun.toContinuousLinearEquiv v i) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n ↦ ℝ) i).comp
          b.equivFun.toContinuousLinearEquiv.toContinuousLinearMap).continuous
      exact hcoord.comp (G.continuous_triv.comp (hF_tm.comp hsec))
    refine hcomp.congr fun p ↦ ?_
    have hmf_eq : mfderiv ((𝓡∂ 1).prod I) I F (p.1, p.2)
        ((0 : EuclideanSpace ℝ (Fin 1)), (G.triv p.2).symm (b j)) =
        mfderiv I I (G.family p.1).φ p.2 ((G.triv p.2).symm (b j)) := by
      have hι : ContMDiff I ((𝓡∂ 1).prod I) (⊤ : ℕ∞) (fun y : M ↦ (p.1, y)) :=
        contMDiff_const.prodMk contMDiff_id
      have hcomp_mf := mfderiv_comp (I := I) (I' := (𝓡∂ 1).prod I) (I'' := I)
        (f := fun y : M ↦ (p.1, y)) (g := F) p.2
        (G.contMDiff_family.mdifferentiable (by simp) (p.1, p.2))
        (hι.mdifferentiable (by simp) p.2)
      have hι_mf : mfderiv I ((𝓡∂ 1).prod I) (fun y : M ↦ (p.1, y)) p.2
          ((G.triv p.2).symm (b j)) =
          ((0 : EuclideanSpace ℝ (Fin 1)), (G.triv p.2).symm (b j)) := by
        have hpm := mfderiv_prodMk (I := I) (I' := 𝓡∂ 1) (I'' := I)
          (f := fun _ : M ↦ p.1) (g := id) (x := p.2)
          mdifferentiableAt_const mdifferentiableAt_id
        rw [mfderiv_const, mfderiv_id] at hpm
        exact DFunLike.congr_fun hpm ((G.triv p.2).symm (b j))
      have hfg : F ∘ (fun y : M ↦ (p.1, y)) = (G.family p.1).φ := rfl
      rw [hfg] at hcomp_mf
      have happ := DFunLike.congr_fun hcomp_mf ((G.triv p.2).symm (b j))
      rw [ContinuousLinearMap.comp_apply, hι_mf] at happ
      exact happ.symm
    change b.repr (G.triv ((G.family p.1).φ p.2)
        (mfderiv ((𝓡∂ 1).prod I) I F (p.1, p.2)
          ((0 : EuclideanSpace ℝ (Fin 1)), (G.triv p.2).symm (b j)))) i =
      ((G.gradingFrame p.1 p.2 : GL (Fin n ⊕ Fin n) ℝ) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) i j
    rw [hmf_eq, coe_gradingFrame, LinearMap.toMatrix_apply, LinearEquiv.coe_coe,
      linearizedMonodromyEquiv_apply]
  have hinv : Continuous (fun p : unitInterval × M ↦
      (((G.gradingFrame p.1 p.2 : GL (Fin n ⊕ Fin n) ℝ)⁻¹ : GL (Fin n ⊕ Fin n) ℝ) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) := by
    have hsp : ∀ p : unitInterval × M,
        (((G.gradingFrame p.1 p.2 : GL (Fin n ⊕ Fin n) ℝ)⁻¹ : GL (Fin n ⊕ Fin n) ℝ) :
          Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) =
          -(Matrix.J (Fin n) ℝ *
            (((G.gradingFrame p.1 p.2 : GL (Fin n ⊕ Fin n) ℝ) :
              Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)).transpose *
            Matrix.J (Fin n) ℝ) := fun p ↦ by
      let A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
        ((G.gradingFrame p.1 p.2 : GL (Fin n ⊕ Fin n) ℝ) :
          Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
      let Ainv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
        (((G.gradingFrame p.1 p.2 : GL (Fin n ⊕ Fin n) ℝ)⁻¹ : GL (Fin n ⊕ Fin n) ℝ) :
          Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
      have hsymp : A * Matrix.J (Fin n) ℝ * A.transpose = Matrix.J (Fin n) ℝ :=
        SymplecticGroup.mem_iff.mp
          (GLSymplectic.mem_iff_mem_symplecticGroup.mp (G.gradingFrame p.1 p.2).2)
      have hmul' : Ainv * A = 1 := by
        exact_mod_cast (G.gradingFrame p.1 p.2 : GL (Fin n ⊕ Fin n) ℝ).inv_val
      have h1 : Matrix.J (Fin n) ℝ * A.transpose = Ainv * Matrix.J (Fin n) ℝ := by
        calc Matrix.J (Fin n) ℝ * A.transpose
            = (Ainv * A) * (Matrix.J (Fin n) ℝ * A.transpose) := by rw [hmul', Matrix.one_mul]
          _ = Ainv * (A * Matrix.J (Fin n) ℝ * A.transpose) := by simp only [Matrix.mul_assoc]
          _ = Ainv * Matrix.J (Fin n) ℝ := by rw [hsymp]
      calc Ainv
          = -(Ainv * (Matrix.J (Fin n) ℝ * Matrix.J (Fin n) ℝ)) := by
              rw [Matrix.J_squared, Matrix.mul_neg, Matrix.mul_one, neg_neg]
        _ = -((Ainv * Matrix.J (Fin n) ℝ) * Matrix.J (Fin n) ℝ) := by rw [Matrix.mul_assoc]
        _ = -(Matrix.J (Fin n) ℝ * A.transpose * Matrix.J (Fin n) ℝ) := by rw [← h1]
    have hT : Continuous (fun p : unitInterval × M ↦
        (((G.gradingFrame p.1 p.2 : GL (Fin n ⊕ Fin n) ℝ) :
          Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)).transpose) :=
      continuous_pi fun i ↦ continuous_pi fun j ↦
        (continuous_apply i).comp ((continuous_apply j).comp hval)
    have hcont_rhs : Continuous (fun p : unitInterval × M ↦
        -(Matrix.J (Fin n) ℝ *
          (((G.gradingFrame p.1 p.2 : GL (Fin n ⊕ Fin n) ℝ) :
            Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)).transpose *
          Matrix.J (Fin n) ℝ)) :=
      continuous_neg.comp
        (continuous_mul.comp
          ((continuous_mul.comp (continuous_const.prodMk hT)).prodMk continuous_const))
    exact hcont_rhs.congr fun p ↦ (hsp p).symm
  exact Continuous.subtype_mk (Units.continuous_iff.mpr ⟨hval, hinv⟩) _

/-- The continuous path `t ↦ G.gradingFrame t x` in `GLSymplectic (Fin n) ℝ` at a point `x : M`. -/
def gradingPath (G : GradedACOBIsotopy I M ω α W n) (x : M) :
    Path (G.gradingFrame 0 x) (G.gradingFrame 1 x) where
  toFun t := G.gradingFrame t x
  continuous_toFun := by
    have h := G.continuous_gradingFrame.comp
      (Continuous.prodMk continuous_id (continuous_const (y := x)))
    exact h
  source' := rfl
  target' := rfl

/-- Evaluation of `GradedACOBIsotopy.gradingPath` at a parameter `t : unitInterval`. -/
@[simp]
theorem gradingPath_apply (G : GradedACOBIsotopy I M ω α W n) (x : M) (t : unitInterval) :
    G.gradingPath x t = G.gradingFrame t x := by
  rfl

/-- The Robbin–Salamon–Conley–Zehnder path index along a graded abstract contact open book
isotopy at any base point `x : M`. -/
@[expose]
def conleyZehnderAt (G : GradedACOBIsotopy I M ω α W n) (x : M) : ℝ :=
  GLSymplectic.conleyZehnderIndex (G.gradingPath x)

/-- Homotopic grading frame paths at `x` yield identical Conley–Zehnder indices along a graded
ACOB isotopy. -/
theorem conleyZehnderAt_eq_of_homotopic (G₁ G₂ : GradedACOBIsotopy I M ω α W n)
    (x : M) (h0 : G₁.gradingFrame 0 x = G₂.gradingFrame 0 x)
    (h1 : G₁.gradingFrame 1 x = G₂.gradingFrame 1 x)
    (h : (G₁.gradingPath x).Homotopic ((G₂.gradingPath x).cast h0 h1)) :
    G₁.conleyZehnderAt x = G₂.conleyZehnderAt x := by
  unfold conleyZehnderAt
  rw [GLSymplectic.conleyZehnderIndex_eq_of_homotopic h, GLSymplectic.conleyZehnderIndex_cast]

/-- The constant graded abstract contact open book isotopy at `A` for any continuous symplectic
trivialization `triv` of `(TM, ω)`. -/
@[expose]
def refl (A : AbstractContactOpenBook I M ω α W) (hdim : Module.finrank ℝ E = 2 * n)
    (triv : (x : M) → TangentSpace I x ≃L[ℝ] (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (hsymp : ∀ x : M,
      (A.domain.isSymplectic.isNondegenerate.symplecticFormAt x).IsSymplectomorphism
        (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))) (triv x).toLinearEquiv)
    (hcont : Continuous (fun v : TangentBundle I M ↦ triv v.1 v.2))
    (hcont_symm : Continuous (fun p : M × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
      (⟨p.1, (triv p.1).symm p.2⟩ : TangentBundle I M))) :
    GradedACOBIsotopy I M ω α W n where
  finrank_eq := hdim
  start := A
  finish := A
  family _ := A
  family_zero := rfl
  family_one := rfl
  contMDiff_family := A.φ.contMDiff.comp contMDiff_snd
  triv := triv
  isSymplectomorphism_triv := hsymp
  continuous_triv := hcont
  continuous_triv_symm := hcont_symm

/-- The Conley–Zehnder index of a constant graded ACOB isotopy vanishes at every point. -/
@[simp]
theorem conleyZehnderAt_refl (A : AbstractContactOpenBook I M ω α W)
    (hdim : Module.finrank ℝ E = 2 * n)
    (triv : (x : M) → TangentSpace I x ≃L[ℝ] (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (hsymp : ∀ x : M,
      (A.domain.isSymplectic.isNondegenerate.symplecticFormAt x).IsSymplectomorphism
        (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))) (triv x).toLinearEquiv)
    (hcont : Continuous (fun v : TangentBundle I M ↦ triv v.1 v.2))
    (hcont_symm : Continuous (fun p : M × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
      (⟨p.1, (triv p.1).symm p.2⟩ : TangentBundle I M))) (x : M) :
    (refl A hdim triv hsymp hcont hcont_symm).conleyZehnderAt x = 0 := by
  let G := refl A hdim triv hsymp hcont hcont_symm
  have h10 : G.gradingFrame 1 x = G.gradingFrame 0 x := rfl
  have hconst : G.gradingPath x = (Path.refl (G.gradingFrame 0 x)).cast rfl h10 := by
    ext t i j
    rfl
  unfold conleyZehnderAt
  rw [show (refl A hdim triv hsymp hcont hcont_symm).gradingPath x =
      (Path.refl (G.gradingFrame 0 x)).cast rfl h10 from hconst,
    GLSymplectic.conleyZehnderIndex_cast, GLSymplectic.conleyZehnderIndex_refl]

end GradedACOBIsotopy

end AbstractContactOpenBook

/-! ### 2. Codimension-Zero Fixed Families with Corners and Boundary Splitting -/

section CodimZeroFixedFamily

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]

/-- A **codimension-zero fixed family** of an abstract contact open book `A` on a `d`-dimensional
manifold `(M, ω, α, W)` is a compact, connected subset `B ⊆ Fix(A.φ) ∩ W` that is a genuine
codimension-zero submanifold with corners: `B` has nonempty preconnected interior, equals the
closure of its interior, and every point `x ∈ B` is covered by a smooth manifold-with-corners
chart `chart : PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) M ...`
identifying `B` locally with a corner sector `{z | ∀ i ∈ S, 0 ≤ z i}`. -/
structure CodimZeroFixedFamily {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M}
    (A : AbstractContactOpenBook I M ω α W) (d : ℕ) where
  /-- The underlying fixed-point subset `B ⊆ M`. -/
  carrier : Set M
  /-- Every point of `B` is fixed by `A.φ`. -/
  subset_fixedPoints : carrier ⊆ Function.fixedPoints A.φ
  /-- `B` is contained in the Liouville domain `W`. -/
  subset_domain : carrier ⊆ W
  /-- `B` is compact. -/
  isCompact : IsCompact carrier
  /-- `B` is connected. -/
  isConnected : IsConnected carrier
  /-- `B` has nonempty interior in `M`. -/
  nonempty_interior : (interior carrier).Nonempty
  /-- The interior of `B` is preconnected. -/
  isPreconnected_interior : IsPreconnected (interior carrier)
  /-- `B` is the closure of its interior (no isolated low-dimensional whiskers). -/
  subset_closure_interior : carrier ⊆ closure (interior carrier)
  /-- Smooth manifold-with-corners chart atlas covering `B` in codimension zero. -/
  hasCornerAtlas : ∀ x ∈ carrier,
    ∃ (chart : PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) M
        (EuclideanSpace ℝ (Fin d)) (⊤ : ℕ∞))
      (S : Set (Fin d)),
      x ∈ chart.source ∧
      chart.source ∩ carrier = chart.source ∩ chart ⁻¹' {z | ∀ i ∈ S, 0 ≤ z i}

namespace CodimZeroFixedFamily

variable {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M}
  {A : AbstractContactOpenBook I M ω α W} {d : ℕ} (B : CodimZeroFixedFamily A d)

/-- The **domain boundary** $\partial^W B = B \cap \partial W$ of a codimension-zero fixed
family. -/
@[expose]
def boundaryW : Set M := B.carrier ∩ frontier W

/-- The **interior frontier** $\partial^{\mathrm{int}} B = \partial B \setminus \partial W$
separating `B` from the rest of the interior of `W`. -/
@[expose]
def interiorFrontier : Set M := frontier B.carrier \ frontier W

/-- The **positive collar boundary** $\partial^+ B \subseteq \partial B \setminus \partial W$
where the Liouville/radial derivative `dH(Z) > 0` of a collar Hamiltonian `H` is positive. -/
@[expose]
def posBoundary (Z : (x : M) → TangentSpace I x) (H : M → ℝ) : Set M :=
  {x ∈ B.interiorFrontier | 0 < mvfderiv I H x (Z x)}

/-- The **negative collar boundary** $\partial^- B \subseteq \partial B \setminus \partial W$
where the Liouville/radial derivative `dH(Z) < 0` of a collar Hamiltonian `H` is negative. -/
@[expose]
def negBoundary (Z : (x : M) → TangentSpace I x) (H : M → ℝ) : Set M :=
  {x ∈ B.interiorFrontier | mvfderiv I H x (Z x) < 0}

@[simp]
theorem mem_boundaryW_iff {x : M} : x ∈ B.boundaryW ↔ x ∈ B.carrier ∧ x ∈ frontier W :=
  Iff.rfl

@[simp]
theorem mem_interiorFrontier_iff {x : M} :
    x ∈ B.interiorFrontier ↔ x ∈ frontier B.carrier ∧ x ∉ frontier W :=
  Iff.rfl

@[simp]
theorem mem_posBoundary_iff (Z : (x : M) → TangentSpace I x) (H : M → ℝ) {x : M} :
    x ∈ B.posBoundary Z H ↔ x ∈ B.interiorFrontier ∧ 0 < mvfderiv I H x (Z x) :=
  Iff.rfl

@[simp]
theorem mem_negBoundary_iff (Z : (x : M) → TangentSpace I x) (H : M → ℝ) {x : M} :
    x ∈ B.negBoundary Z H ↔ x ∈ B.interiorFrontier ∧ mvfderiv I H x (Z x) < 0 :=
  Iff.rfl

/-- Along the interior frontier of `B`, if `0 ≤ dH(Z)` everywhere then the negative collar
boundary $\partial^- B$ is empty. -/
theorem negBoundary_eq_empty_of_nonneg (Z : (x : M) → TangentSpace I x) (H : M → ℝ)
    (hnonneg : ∀ x ∈ B.interiorFrontier, 0 ≤ mvfderiv I H x (Z x)) :
    B.negBoundary Z H = ∅ :=
  Set.eq_empty_of_forall_notMem fun x hx ↦ (hnonneg x hx.1).not_gt hx.2

/-- Every point of `frontier B` lies either in the domain boundary `B.boundaryW` or in the
interior frontier `B.interiorFrontier`. -/
theorem frontier_subset_boundaryW_union_interiorFrontier [T2Space M] :
    frontier B.carrier ⊆ B.boundaryW ∪ B.interiorFrontier := fun x hx ↦ by
  by_cases hW : x ∈ frontier W
  · exact Or.inl ⟨(B.isCompact.isClosed.frontier_subset) hx, hW⟩
  · exact Or.inr ⟨hx, hW⟩

/-- The action function `A.action` is constant across every codimension-zero fixed family `B`. -/
theorem action_const : ∀ x ∈ B.carrier, ∀ y ∈ B.carrier, A.action x = A.action y := by
  obtain ⟨x₀, hx₀⟩ := B.nonempty_interior
  have hint : ∀ y ∈ interior B.carrier, A.action y = A.action x₀ := fun y hy ↦
    A.action_const_on_open_fixed isOpen_interior B.isPreconnected_interior
      (fun z hz ↦ B.subset_fixedPoints (interior_subset hz)) y hy x₀ hx₀
  have hcl : ∀ x ∈ closure (interior B.carrier), A.action x = A.action x₀ :=
    (isClosed_eq A.contMDiff_action.continuous continuous_const).closure_subset_iff.mpr hint
  intro x hx y hy
  rw [hcl x (B.subset_closure_interior hx), hcl y (B.subset_closure_interior hy)]

end CodimZeroFixedFamily

end CodimZeroFixedFamily

/-! ### 3. Compatible Hamiltonian Growth on Cylindrical Ends -/

section GrowsCompatibly

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Two Hamiltonians `H₁, H₂ : M → ℝ` **grow compatibly** relative to a Liouville field `Z` and
domain `W` if both are linear at infinity with strictly positive slopes `a₁, a₂ > 0` (so their
radial derivatives are positive multiples of each other outside a compact set). -/
@[expose]
def GrowsCompatibly (Z : (x : M) → TangentSpace I x) (W : Set M) (H₁ H₂ : M → ℝ) : Prop :=
  ∃ (a₁ a₂ : ℝ), 0 < a₁ ∧ 0 < a₂ ∧ IsLinearAtInfinity Z W H₁ a₁ ∧ IsLinearAtInfinity Z W H₂ a₂

namespace GrowsCompatibly

variable {Z : (x : M) → TangentSpace I x} {W : Set M}

/-- Symmetry of compatible Hamiltonian growth. -/
theorem symm {H₁ H₂ : M → ℝ} (h : GrowsCompatibly Z W H₁ H₂) :
    GrowsCompatibly Z W H₂ H₁ :=
  let ⟨a₁, a₂, ha₁, ha₂, h₁, h₂⟩ := h
  ⟨a₂, a₁, ha₂, ha₁, h₂, h₁⟩

/-- Transitivity of compatible Hamiltonian growth. -/
theorem trans {H₁ H₂ H₃ : M → ℝ} (h₁₂ : GrowsCompatibly Z W H₁ H₂)
    (h₂₃ : GrowsCompatibly Z W H₂ H₃) :
    GrowsCompatibly Z W H₁ H₃ :=
  let ⟨a₁, _, ha₁, _, hl₁, _⟩ := h₁₂
  let ⟨_, a₃, _, ha₃, _, hl₃⟩ := h₂₃
  ⟨a₁, a₃, ha₁, ha₃, hl₁, hl₃⟩

/-- Reflexivity on any Hamiltonian with positive linear slope at infinity. -/
theorem refl_of_isLinearAtInfinity {H₁ : M → ℝ} {a : ℝ} (ha : 0 < a)
    (hH : IsLinearAtInfinity Z W H₁ a) : GrowsCompatibly Z W H₁ H₁ :=
  ⟨a, a, ha, ha, hH, hH⟩

/-- Compatible Hamiltonian growth is an equivalence relation on the subtype of Hamiltonians with
positive linear growth at infinity. -/
theorem equivalence_on_positiveSlope :
    Equivalence (fun f g : {F : M → ℝ // ∃ slope > 0, IsLinearAtInfinity Z W F slope} ↦
      GrowsCompatibly Z W f.1 g.1) where
  refl f := let ⟨_slope, hsl, hf⟩ := f.2; refl_of_isLinearAtInfinity hsl hf
  symm h := h.symm
  trans h₁₂ h₂₃ := h₁₂.trans h₂₃

/-- Positive scalar rescaling preserves compatible growth. -/
theorem const_smul {H₁ H₂ : M → ℝ} (h : GrowsCompatibly Z W H₁ H₂) {c : ℝ} (hc : 0 < c) :
    GrowsCompatibly Z W (c • H₁) H₂ := by
  obtain ⟨a₁, a₂, ha₁, ha₂, h₁, h₂⟩ := h
  exact ⟨c * a₁, a₂, mul_pos hc ha₁, ha₂, h₁.const_smul c, h₂⟩

/-- On the cylindrical end of a Liouville completion, if `H₁` and `H₂` grow compatibly with slopes
`a₁, a₂ > 0`, then at sufficiently large radial coordinate `r`, their Hamiltonian vector fields are
`a₁ • X_r` and `a₂ • X_r`, hence satisfy `a₂ • X_{H₁} = a₁ • X_{H₂}`. -/
theorem hamiltonianVectorField_eq_smul_liouvilleRadial
    [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
    {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1}
    (hcomp : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.1 = α.1)
    {H₁ H₂ : M → ℝ} (hgrow : GrowsCompatibly Z W H₁ H₂) :
    ∃ (a₁ a₂ R : ℝ), 0 < a₁ ∧ 0 < a₂ ∧ 1 ≤ R ∧
      ∀ x, R ≤ liouvilleRadialCoordinate Z W x →
        a₂ • ω.hamiltonianVectorField H₁ x = a₁ • ω.hamiltonianVectorField H₂ x := by
  obtain ⟨a₁, a₂, ha₁, ha₂, hlin₁, hlin₂⟩ := hgrow
  obtain ⟨R₁, b₁, hb₁⟩ := (hcomp.isLinearAtInfinity_iff hZ).1 hlin₁
  obtain ⟨R₂, b₂, hb₂⟩ := (hcomp.isLinearAtInfinity_iff hZ).1 hlin₂
  let R := max 1 (max R₁ R₂) + 1
  refine ⟨a₁, a₂, R, ha₁, ha₂, by grind, fun x hx ↦ ?_⟩
  have hr_gt1 : 1 < liouvilleRadialCoordinate Z W x := by grind
  have hxW : x ∉ W := (hcomp.one_lt_liouvilleRadialCoordinate_iff hZ).1 hr_gt1
  have hopen : IsOpen {y : M | max 1 (max R₁ R₂) < liouvilleRadialCoordinate Z W y} :=
    isOpen_lt continuous_const (hcomp.continuous_liouvilleRadialCoordinate hZ)
  have hxmem : x ∈ {y : M | max 1 (max R₁ R₂) < liouvilleRadialCoordinate Z W y} := by grind
  have hev₁ : H₁ =ᶠ[𝓝 x] fun y ↦ (fun t ↦ a₁ * t + b₁) (liouvilleRadialCoordinate Z W y) :=
    Filter.eventually_of_mem (hopen.mem_nhds hxmem) fun y hy ↦ hb₁ y (by grind)
  have hev₂ : H₂ =ᶠ[𝓝 x] fun y ↦ (fun t ↦ a₂ * t + b₂) (liouvilleRadialCoordinate Z W y) :=
    Filter.eventually_of_mem (hopen.mem_nhds hxmem) fun y hy ↦ hb₂ y (by grind)
  have hdiff₁ : DifferentiableAt ℝ (fun t : ℝ ↦ a₁ * t + b₁) (liouvilleRadialCoordinate Z W x) :=
    by fun_prop
  have hdiff₂ : DifferentiableAt ℝ (fun t : ℝ ↦ a₂ * t + b₂) (liouvilleRadialCoordinate Z W x) :=
    by fun_prop
  have hX₁ := hcomp.hamiltonianVectorField_eq_smul_of_eventuallyEq hZ hxW hev₁ hdiff₁
  have hX₂ := hcomp.hamiltonianVectorField_eq_smul_of_eventuallyEq hZ hxW hev₂ hdiff₂
  have hd₁ : deriv (fun t : ℝ ↦ a₁ * t + b₁) (liouvilleRadialCoordinate Z W x) = a₁ := by
    simp
  have hd₂ : deriv (fun t : ℝ ↦ a₂ * t + b₂) (liouvilleRadialCoordinate Z W x) = a₂ := by
    simp
  rw [hX₁, hX₂, hd₁, hd₂, smul_smul, smul_smul, mul_comm a₂ a₁]

end GrowsCompatibly

end GrowsCompatibly

/-! ### 4. Concrete Examples and Non-Exact Obstructions -/

section BasicExamples

/-- The closed Euclidean unit disk in `ℝ × ℝ` as a Liouville domain for the standard symplectic
form and radial primitive. -/
@[expose]
def closedUnitDisk : Set (ℝ × ℝ) := {x : ℝ × ℝ | ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 ≤ 1}

/-- The standard constant symplectic smooth two-form on `ℝ × ℝ`. -/
@[expose]
def stdSymplecticTwoForm : SmoothTwoForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) :=
  (stdSymplecticForm (V := ℝ)).constSmooth

/-- The radial Liouville one-form on `ℝ × ℝ`. -/
@[expose]
def stdRadialOneForm : SmoothForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ℝ 1 :=
  (stdSymplecticForm (V := ℝ)).radialPrimitive

/-- The closed Euclidean unit disk in `ℝ × ℝ` is a Liouville domain. -/
theorem isLiouvilleDomain_closedUnitDisk :
    IsLiouvilleDomain stdSymplecticTwoForm stdRadialOneForm closedUnitDisk := by
  let σ := stdSymplecticForm (V := ℝ)
  let Z : (x : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) x := fun x ↦ (2⁻¹ : ℝ) • x
  have hZ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent (⊤ : ℕ∞) (T% Z) :=
    contMDiff_vectorSpace_iff_contDiff.mpr ((contDiff_const (c := (2⁻¹ : ℝ))).smul contDiff_id)
  have hW_cpt : IsCompact closedUnitDisk := by
    refine (isCompact_closedBall (0 : ℝ × ℝ) 1).of_isClosed_subset
      (isClosed_le (((continuous_norm.comp continuous_fst).pow 2).add
        ((continuous_norm.comp continuous_snd).pow 2)) continuous_const) fun x hx ↦ ?_
    rw [closedUnitDisk, Set.mem_ofPred_eq] at hx
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le (by nlinarith [norm_nonneg x.1, sq_nonneg ‖x.2‖])
      (by nlinarith [norm_nonneg x.2, sq_nonneg ‖x.1‖])
  refine ⟨(SymplecticForm.isSymplectic_constSmooth σ).isNondegenerate,
    σ.mextDeriv_radialPrimitive, hW_cpt,
    by simp [ModelWithCorners.interior_eq_univ], Z, hZ, σ.constSmooth_interior_two_inv_smul,
    fun x : ℝ × ℝ ↦ ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2, 1,
    ((continuous_norm.comp continuous_fst).pow 2).add
      ((continuous_norm.comp continuous_snd).pow 2), rfl, fun x hx ↦ ?_⟩
  refine ⟨(((contDiff_norm_sq ℝ).comp contDiff_fst).add
      ((contDiff_norm_sq ℝ).comp contDiff_snd)).contMDiff.contMDiffAt, ?_⟩
  have hfd := ((hasStrictFDerivAt_norm_sq x.1).hasFDerivAt.comp x hasFDerivAt_fst).add
    ((hasStrictFDerivAt_norm_sq x.2).hasFDerivAt.comp x hasFDerivAt_snd)
  rw [mvfderiv_eq_fderiv_apply, show fderiv ℝ (fun y : ℝ × ℝ ↦ ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2) x =
    _ from hfd.fderiv]
  change (2 : ℕ) • inner ℝ x.1 ((2⁻¹ : ℝ) • x.1) + (2 : ℕ) • inner ℝ x.2 ((2⁻¹ : ℝ) • x.2) > 0
  rw [inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, nsmul_eq_mul, nsmul_eq_mul]
  have hx1 : ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 = 1 := hx
  nlinarith

/-- The identity abstract contact open book on the closed unit disk in `ℝ × ℝ`. -/
@[expose]
def closedUnitDiskACOB :
    AbstractContactOpenBook 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) stdSymplecticTwoForm stdRadialOneForm
      closedUnitDisk :=
  AbstractContactOpenBook.refl isLiouvilleDomain_closedUnitDisk

/-- The constant graded abstract contact open book isotopy on the closed unit disk in `ℝ × ℝ`,
equipped with the canonical constant symplectic trivialization `ℝ × ℝ ≃L[ℝ] ℝ¹ × ℝ¹`. -/
@[expose]
def closedUnitDiskACOBIsotopy :
    GradedACOBIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) stdSymplecticTwoForm stdRadialOneForm closedUnitDisk 1 :=
  let e1 : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
      (EuclideanSpace.equiv (Fin 1) ℝ).symm
  let triv₀ : (ℝ × ℝ) ≃L[ℝ] (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    e1.prodCongr e1
  GradedACOBIsotopy.refl closedUnitDiskACOB
    (by simp [Module.finrank_prod])
    (fun _ ↦ triv₀)
    (fun x ↦ by
      rw [SymplecticForm.isSymplectomorphism_iff]
      intro v w
      rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
        stdSymplecticForm_apply, stdSymplecticTwoForm,
        SymplecticForm.fromTangentSpace_constSmooth_apply, stdSymplecticForm_apply]
      change inner ℝ (e1 v.1) (e1 w.2) - inner ℝ (e1 v.2) (e1 w.1) =
        inner ℝ v.1 w.2 - inner ℝ v.2 w.1
      simp [e1, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm])
    (triv₀.continuous.comp
      (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).continuous))
    ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm.continuous.comp
      (continuous_fst.prodMk (triv₀.symm.continuous.comp continuous_snd)))

/-- The Conley–Zehnder index of `closedUnitDiskACOBIsotopy` vanishes at every point. -/
@[simp]
theorem conleyZehnderAt_closedUnitDiskACOBIsotopy (x : ℝ × ℝ) :
    closedUnitDiskACOBIsotopy.conleyZehnderAt x = 0 :=
  GradedACOBIsotopy.conleyZehnderAt_refl _ _ _ _ _ _ x

/-- The closed square `[-1/2, 1/2] × [-1/2, 1/2]` inside the Euclidean unit disk in `ℝ × ℝ` as a
compact connected codimension-zero fixed family with corners for `closedUnitDiskACOB`. -/
@[expose]
def closedUnitDiskFixedFamily :
    CodimZeroFixedFamily closedUnitDiskACOB 2 where
  carrier := Metric.closedBall (0 : ℝ × ℝ) (2⁻¹)
  subset_fixedPoints _ _ := rfl
  subset_domain x hx := by
    have hm := Metric.mem_closedBall.1 hx
    rw [dist_zero_right, Prod.norm_def, max_le_iff] at hm
    change ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 ≤ 1
    nlinarith [norm_nonneg x.1, norm_nonneg x.2, hm.1, hm.2]
  isCompact := isCompact_closedBall 0 (2⁻¹)
  isConnected := (convex_closedBall (0 : ℝ × ℝ) (2⁻¹)).isConnected
    ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
  nonempty_interior := ⟨0, by
    rw [interior_closedBall 0 (by norm_num)]
    exact Metric.mem_ball_self (by norm_num)⟩
  isPreconnected_interior := by
    rw [interior_closedBall (0 : ℝ × ℝ) (by norm_num)]
    exact (convex_ball (0 : ℝ × ℝ) (2⁻¹)).isPreconnected
  subset_closure_interior := by
    rw [interior_closedBall (0 : ℝ × ℝ) (by norm_num),
      closure_ball (0 : ℝ × ℝ) (by norm_num)]
  hasCornerAtlas x hx := by
    let s₁ : ℝ := if 0 ≤ x.1 then 1 else -1
    let s₂ : ℝ := if 0 ≤ x.2 then 1 else -1
    have hs₁ : s₁ * s₁ = 1 := by dsimp [s₁]; split_ifs <;> norm_num
    have hs₂ : s₂ * s₂ = 1 := by dsimp [s₂]; split_ifs <;> norm_num
    let φ : (ℝ × ℝ) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun p ↦ WithLp.toLp 2 ![2⁻¹ - s₁ * p.1, 2⁻¹ - s₂ * p.2]
        invFun := fun z ↦ (s₁ * (2⁻¹ - z 0), s₂ * (2⁻¹ - z 1))
        left_inv := fun p ↦ by
          ext
          · calc s₁ * (2⁻¹ - (2⁻¹ - s₁ * p.1)) = (s₁ * s₁) * p.1 := by ring
              _ = p.1 := by rw [hs₁, one_mul]
          · calc s₂ * (2⁻¹ - (2⁻¹ - s₂ * p.2)) = (s₂ * s₂) * p.2 := by ring
              _ = p.2 := by rw [hs₂, one_mul]
        right_inv := fun z ↦ by
          ext i; fin_cases i
          · dsimp
            calc 2⁻¹ - s₁ * (s₁ * (2⁻¹ - z 0)) = 2⁻¹ - (s₁ * s₁) * (2⁻¹ - z 0) := by ring
              _ = z 0 := by rw [hs₁]; ring
          · dsimp
            calc 2⁻¹ - s₂ * (s₂ * (2⁻¹ - z 1)) = 2⁻¹ - (s₂ * s₂) * (2⁻¹ - z 1) := by ring
              _ = z 1 := by rw [hs₂]; ring
        linear :=
          { toFun := fun p ↦ WithLp.toLp 2 ![-s₁ * p.1, -s₂ * p.2]
            invFun := fun z ↦ (-s₁ * z 0, -s₂ * z 1)
            left_inv := fun p ↦ by
              ext
              · calc -s₁ * (-s₁ * p.1) = (s₁ * s₁) * p.1 := by ring
                  _ = p.1 := by rw [hs₁, one_mul]
              · calc -s₂ * (-s₂ * p.2) = (s₂ * s₂) * p.2 := by ring
                  _ = p.2 := by rw [hs₂, one_mul]
            right_inv := fun z ↦ by
              ext i; fin_cases i
              · dsimp
                calc -s₁ * (-s₁ * z 0) = (s₁ * s₁) * z 0 := by ring
                  _ = z 0 := by rw [hs₁, one_mul]
              · dsimp
                calc -s₂ * (-s₂ * z 1) = (s₂ * s₂) * z 1 := by ring
                  _ = z 1 := by rw [hs₂, one_mul]
            map_add' := fun p q ↦ by ext i; fin_cases i <;> simp <;> ring
            map_smul' := fun c p ↦ by ext i; fin_cases i <;> simp <;> ring }
        map_vadd' := fun p q ↦ by
          ext i; fin_cases i <;> simp <;> ring }
    let src : Set (ℝ × ℝ) := {p : ℝ × ℝ | -2⁻¹ < s₁ * p.1 ∧ -2⁻¹ < s₂ * p.2}
    let tgt : Set (EuclideanSpace ℝ (Fin 2)) := {z | z 0 < 1 ∧ z 1 < 1}
    have hsrc_open : IsOpen src :=
      (isOpen_lt continuous_const (continuous_const.mul continuous_fst)).inter
        (isOpen_lt continuous_const (continuous_const.mul continuous_snd))
    have htgt_open : IsOpen tgt :=
      (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const).inter
        (isOpen_lt (PiLp.continuous_apply 2 _ 1) continuous_const)
    have hx_src : x ∈ src := by
      have hx_le : |x.1| ≤ 2⁻¹ ∧ |x.2| ≤ 2⁻¹ := by
        have hm := Metric.mem_closedBall.1 hx
        rw [dist_zero_right, Prod.norm_def, max_le_iff] at hm
        simpa [Real.norm_eq_abs] using hm
      have h1 : 0 ≤ s₁ * x.1 := by dsimp [s₁]; split_ifs with h <;> nlinarith
      have h2 : 0 ≤ s₂ * x.2 := by dsimp [s₂]; split_ifs with h <;> nlinarith
      exact ⟨by linarith, by linarith⟩
    let φCont : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := φ.linear.toContinuousLinearEquiv
    have hcont_to : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (⊤ : ℕ∞) φ src := by
      have hfun : (φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) = fun p ↦ φ 0 + φCont p := by
        ext p i; fin_cases i <;> simp [φ, φCont] <;> ring
      rw [hfun]
      exact (contDiff_const.add φCont.contDiff).contMDiff.contMDiffOn
    have hcont_inv :
        ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ × ℝ) (⊤ : ℕ∞) φ.symm tgt := by
      have hinvFun : (φ.symm : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ) =
          fun z ↦ (s₁ * (2⁻¹ - z 0), s₂ * (2⁻¹ - z 1)) := rfl
      rw [hinvFun]
      refine (ContDiff.contMDiff ?_).contMDiffOn
      let coord : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun i ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap
      have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun z : EuclideanSpace ℝ (Fin 2) ↦ s₁ * (2⁻¹ - z 0)) :=
        contDiff_const.mul (contDiff_const.sub (coord 0).contDiff)
      have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun z : EuclideanSpace ℝ (Fin 2) ↦ s₂ * (2⁻¹ - z 1)) :=
        contDiff_const.mul (contDiff_const.sub (coord 1).contDiff)
      exact h0.prodMk h1
    let pe : PartialEquiv (ℝ × ℝ) (EuclideanSpace ℝ (Fin 2)) :=
      { toFun := φ
        invFun := φ.symm
        source := src
        target := tgt
        map_source' := fun p hp ↦ ⟨by dsimp [φ]; linarith [hp.1], by dsimp [φ]; linarith [hp.2]⟩
        map_target' := fun z hz ↦ by
          refine ⟨?_, ?_⟩
          · change -2⁻¹ < s₁ * (s₁ * (2⁻¹ - z 0))
            rw [← mul_assoc, hs₁, one_mul]; linarith [hz.1]
          · change -2⁻¹ < s₂ * (s₂ * (2⁻¹ - z 1))
            rw [← mul_assoc, hs₂, one_mul]; linarith [hz.2]
        left_inv' := fun p _ ↦ φ.left_inv p
        right_inv' := fun z _ ↦ φ.right_inv z }
    let chart : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ℝ × ℝ)
        (EuclideanSpace ℝ (Fin 2)) (⊤ : ℕ∞) :=
      ⟨pe, hsrc_open, htgt_open, hcont_to, hcont_inv⟩
    refine ⟨chart, Set.univ, hx_src, ?_⟩
    ext p
    have hchart_app : chart p = φ p := rfl
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ,
      forall_true_left, hchart_app, Metric.mem_closedBall, dist_zero_right,
      Prod.norm_def, Real.norm_eq_abs, max_le_iff]
    change p ∈ src ∧ |p.1| ≤ 2⁻¹ ∧ |p.2| ≤ 2⁻¹ ↔ p ∈ src ∧ ∀ i : Fin 2, 0 ≤ (φ p) i
    refine and_congr_right fun hp ↦ ?_
    have hp1 : -2⁻¹ < s₁ * p.1 := hp.1
    have hp2 : -2⁻¹ < s₂ * p.2 := hp.2
    have hs₁' : s₁ = 1 ∨ s₁ = -1 := by dsimp [s₁]; split_ifs <;> simp
    have hs₂' : s₂ = 1 ∨ s₂ = -1 := by dsimp [s₂]; split_ifs <;> simp
    constructor
    · intro ⟨h1, h2⟩ i
      fin_cases i
      · change 0 ≤ 2⁻¹ - s₁ * p.1
        rcases hs₁' with h | h <;> rw [h] <;> linarith [(abs_le.1 h1).1, (abs_le.1 h1).2]
      · change 0 ≤ 2⁻¹ - s₂ * p.2
        rcases hs₂' with h | h <;> rw [h] <;> linarith [(abs_le.1 h2).1, (abs_le.1 h2).2]
    · intro h
      have h0 : 0 ≤ 2⁻¹ - s₁ * p.1 := h 0
      have h1 : 0 ≤ 2⁻¹ - s₂ * p.2 := h 1
      constructor
      · rcases hs₁' with hs | hs <;> rw [hs] at hp1 h0 <;>
          exact abs_le.2 ⟨by linarith, by linarith⟩
      · rcases hs₂' with hs | hs <;> rw [hs] at hp2 h1 <;>
          exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Non-exact cylinder momentum shift obstruction**: on the cylinder
`(AddCircle 1 × ℝ)` with Liouville one-form `PaperLib.Symplectic.cylinderLiouvilleForm 1` and
symplectic form `mextDerivₗ _ 1 (PaperLib.Symplectic.cylinderLiouvilleForm 1)`, no nontrivial
momentum shift `PaperLib.Symplectic.cylinderMomentumShift 1 c` (`c ≠ 0`) can be the monodromy
of an `AbstractContactOpenBook` on any Liouville domain `W`. -/
theorem not_exists_acob_cylinderMomentumShift {c : ℝ} (hc : c ≠ 0) :
    ¬ ∃ (W : Set (AddCircle (1 : ℝ) × ℝ))
        (A : AbstractContactOpenBook (𝓘(ℝ).prod 𝓘(ℝ)) (AddCircle (1 : ℝ) × ℝ)
          (mextDerivₗ (𝓘(ℝ).prod 𝓘(ℝ)) 1 (PaperLib.Symplectic.cylinderLiouvilleForm 1))
          (PaperLib.Symplectic.cylinderLiouvilleForm 1) W),
        A.φ = PaperLib.Symplectic.cylinderMomentumShift 1 c := by
  rintro ⟨W, A, hφ⟩
  have hex : (PaperLib.Symplectic.cylinderMomentumShift (1 : ℝ) c) ∈
      PaperLib.Symplectic.exactSymplectomorphismSubgroup
        (PaperLib.Symplectic.cylinderLiouvilleForm (1 : ℝ)) := by
    rw [← hφ]
    exact A.mem_exactSymplectomorphismSubgroup
  rw [PaperLib.Symplectic.cylinderMomentumShift_mem_exactSymplectomorphismSubgroup_iff] at hex
  exact hc hex

end BasicExamples

end PaperLib.ContactOpenBook
