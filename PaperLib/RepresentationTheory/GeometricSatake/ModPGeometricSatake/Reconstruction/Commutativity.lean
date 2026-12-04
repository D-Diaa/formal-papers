module

public import Mathlib.Algebra.Module.Projective
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.TensorProduct

import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
import TauCeti.Algebra.HopfAlgebra.FiniteDual.Basic

/-!
# Commutativity of Bialgebras from Symmetric Braiding on Comodules

Bialgebraic commutativity criteria deduced from symmetric braiding on right comodules, proved
under standard Lean axioms:

* Shows that commutativity of a `k`-bialgebra `H` implies that the tensor flip
  `TensorProduct.comm k M N` intertwines the diagonal right `H`-coactions on `M ⊗[k] N` and
  `N ⊗[k] M`, and conversely that such intertwining forces all matrix coefficients of `M` and `N`
  to commute in `H`.
* Deduces global commutativity of `H` (`CommSemiring H`) from any spanning family of comodules
  and characterizes commutativity of `H` in terms of all right comodules `ComoduleCat k H`.
* Over any commutative semiring `k` for a `k`-projective bialgebra `H` (in particular over any
  field `k`), proves that every element of a `k`-projective coalgebra is a matrix coefficient of a
  finitely generated comodule `FGComoduleCat k H`, and characterizes commutativity of `H`
  (`CommSemiring H` / `CommRing H`) in terms of `FGComoduleCat k H`.

## Main definitions

* `PaperLib.Comodule.commSemiringOfCommMapCoact`: upgrades a `k`-bialgebra `H` whose right
  comodules have comodule-morphism tensor flips to a `CommSemiring H` with identical underlying
  `Semiring H`.
* `PaperLib.Comodule.commSemiringOfFGComoduleCatCommMapCoact`,
  `PaperLib.Comodule.commRingOfFGComoduleCatCommMapCoact`: upgrades a `k`-projective bialgebra `H`
  whose finitely generated right comodules have comodule-morphism tensor flips to a
  `CommSemiring H` / `CommRing H` with identical underlying `Semiring H` / `Ring H`.

## Main results

* `PaperLib.Comodule.comm_map_coact_of_mul_comm`: if `H` has commutative multiplication, then
  `TensorProduct.comm k M N` intertwines the diagonal right `H`-coactions.
* `PaperLib.Comodule.matrixCoefficient_mul_comm_of_comm_map_coact`: braiding-induced
  commutativity of matrix coefficients.
* `PaperLib.Comodule.mul_comm_of_span_matrixCoefficientSubmodule_eq_top`: global commutativity
  from any spanning family of comodules.
* `PaperLib.Comodule.mul_comm_of_comm_map_coact`,
  `PaperLib.Comodule.mul_comm_iff_comm_map_coact`: characterization of global commutativity via
  all right comodules `ComoduleCat k H`.
* `PaperLib.Comodule.exists_fgComoduleCat_matrixCoefficient_eq`: every element of a projective
  coalgebra is a matrix coefficient of a finitely generated right comodule.
* `PaperLib.Comodule.mul_comm_of_fgComoduleCat_comm_map_coact`,
  `PaperLib.Comodule.mul_comm_iff_fgComoduleCat_comm_map_coact`: characterization of global
  commutativity of a projective bialgebra via `FGComoduleCat k H`.

## References

* P. Deligne and J. S. Milne, *Tannakian Categories* (1982), Hodge Cycles, Motives, and Shimura
  Varieties, Lecture Notes in Mathematics 900, 101-228, Section 2, Proposition 2.16,
  doi:10.1007/978-3-540-38955-2_4.
* W. C. Waterhouse, *Introduction to Affine Group Schemes* (1979), Graduate Texts in Mathematics 66,
  Chapter 3, Sections 3.2-3.4, doi:10.1007/978-1-4612-6217-6, ISBN 978-0-387-90421-4.
* S. Montgomery, *Hopf Algebras and Their Actions on Rings* (1993), CBMS Regional Conference Series
  in Mathematics 82, Chapter 5, Section 5.1, doi:10.1090/cbms/082, ISBN 978-0-8218-0738-5.

## Tags

bialgebra, comodule, matrix coefficient, Tannakian reconstruction, commutativity
-/

public section

open TensorProduct WithConv TauCeti TauCeti.Comodule
open scoped TensorProduct

namespace PaperLib.Comodule

universe u v w x

section SemiringBialgebra

variable {k : Type u} [CommSemiring k] {H : Type v} [Semiring H] [Bialgebra k H]

attribute [local instance] TauCeti.Comodule.tensor

/-- If a `k`-bialgebra `H` has commutative multiplication, then `TensorProduct.comm k M N`
intertwines the diagonal right `H`-coactions on `M ⊗[k] N` and `N ⊗[k] M`. -/
theorem comm_map_coact_of_mul_comm {M : Type w} {N : Type x}
    [AddCommMonoid M] [Module k M] [Comodule k H M] [AddCommMonoid N] [Module k N] [Comodule k H N]
    (hH : ∀ x y : H, x * y = y * x) :
    TensorProduct.map (TensorProduct.comm k M N).toLinearMap (LinearMap.id : H →ₗ[k] H) ∘ₗ
        coact (R := k) (C := H) (M := M ⊗[k] N) =
      coact (R := k) (C := H) (M := N ⊗[k] M) ∘ₗ (TensorProduct.comm k M N).toLinearMap := by
  let _ : CommSemiring H := { ‹Semiring H› with mul_comm := hH }
  apply TensorProduct.ext'
  intro m n
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul, tensor_coact,
    tensorCoact_tmul]
  exact tensorCombine_comm (R := k) (C := H) (M := M) (N := N)
    (coact (R := k) (C := H) (M := M) m) (coact (R := k) (C := H) (M := N) n)

/-- **Braiding / flip commutativity of matrix coefficients**: if `TensorProduct.comm k M N`
intertwines the diagonal right `H`-coactions, then every matrix coefficient of `M` commutes with
every matrix coefficient of `N` in `H`. -/
theorem matrixCoefficient_mul_comm_of_comm_map_coact {M : Type w} {N : Type x}
    [AddCommMonoid M] [Module k M] [Comodule k H M] [AddCommMonoid N] [Module k N] [Comodule k H N]
    (hcomm : TensorProduct.map (TensorProduct.comm k M N).toLinearMap (LinearMap.id : H →ₗ[k] H) ∘ₗ
        coact (R := k) (C := H) (M := M ⊗[k] N) =
      coact (R := k) (C := H) (M := N ⊗[k] M) ∘ₗ (TensorProduct.comm k M N).toLinearMap)
    (φ : Module.Dual k M) (ψ : Module.Dual k N) (m : M) (n : N) :
    matrixCoefficient (R := k) (C := H) φ m * matrixCoefficient (R := k) (C := H) ψ n =
      matrixCoefficient (R := k) (C := H) ψ n * matrixCoefficient (R := k) (C := H) φ m := by
  let τ : Hom k H (M ⊗[k] N) (N ⊗[k] M) :=
    { toLinearMap := (TensorProduct.comm k M N).toLinearMap, map_coact := hcomm }
  have hdual : (TensorProduct.dualDistrib k N M (ψ ⊗ₜ[k] φ)).comp τ.toLinearMap =
      TensorProduct.dualDistrib k M N (φ ⊗ₜ[k] ψ) :=
    TensorProduct.ext' fun _ _ ↦ by simp [τ, mul_comm]
  calc
    matrixCoefficient (R := k) (C := H) φ m * matrixCoefficient (R := k) (C := H) ψ n
      = matrixCoefficient (R := k) (C := H) (M := M ⊗[k] N)
          ((TensorProduct.dualDistrib k N M (ψ ⊗ₜ[k] φ)).comp τ.toLinearMap) (m ⊗ₜ[k] n) := by
        rw [hdual]
        exact (matrixCoefficient_tensor φ ψ m n).symm
    _ = matrixCoefficient (R := k) (C := H) (M := N ⊗[k] M)
          (TensorProduct.dualDistrib k N M (ψ ⊗ₜ[k] φ)) (n ⊗ₜ[k] m) :=
        (matrixCoefficient_map τ _ _).symm
    _ = matrixCoefficient (R := k) (C := H) ψ n * matrixCoefficient (R := k) (C := H) φ m :=
        matrixCoefficient_tensor ψ φ n m

/-- If a family `(M i)` of right `H`-comodules has comodule-morphism tensor flips for all pairs
`(i, j)` and its matrix coefficients span `H` over `k`, then `H` has commutative multiplication. -/
theorem mul_comm_of_span_matrixCoefficientSubmodule_eq_top {ι : Type*} (M : ι → Type w)
    [∀ i, AddCommMonoid (M i)] [∀ i, Module k (M i)] [∀ i, Comodule k H (M i)]
    (hcomm : ∀ i j,
      TensorProduct.map (TensorProduct.comm k (M i) (M j)).toLinearMap (LinearMap.id : H →ₗ[k] H) ∘ₗ
          coact (R := k) (C := H) (M := M i ⊗[k] M j) =
        coact (R := k) (C := H) (M := M j ⊗[k] M i) ∘ₗ
          (TensorProduct.comm k (M i) (M j)).toLinearMap)
    (hspan : (⨆ i, matrixCoefficientSubmodule (R := k) (C := H) (M := M i)) = ⊤)
    (x y : H) : x * y = y * x := by
  have hS : Submodule.span k (⋃ i, matrixCoefficientSet (R := k) (C := H) (M := M i)) = ⊤ := by
    rw [Submodule.span_iUnion]
    exact hspan
  have hx : x ∈ Submodule.span k (⋃ i, matrixCoefficientSet (R := k) (C := H) (M := M i)) := by
    rw [hS]
    trivial
  have hy : y ∈ Submodule.span k (⋃ i, matrixCoefficientSet (R := k) (C := H) (M := M i)) := by
    rw [hS]
    trivial
  induction hx using Submodule.span_induction with
  | mem a ha =>
    rcases Set.mem_iUnion.mp ha with ⟨i, hai⟩
    rcases (mem_matrixCoefficientSet_iff (R := k) (C := H) (M := M i) a).mp hai with ⟨φ, m, rfl⟩
    induction hy using Submodule.span_induction with
    | mem b hb =>
      rcases Set.mem_iUnion.mp hb with ⟨j, hbj⟩
      rcases (mem_matrixCoefficientSet_iff (R := k) (C := H) (M := M j) b).mp hbj with ⟨ψ, n, rfl⟩
      exact matrixCoefficient_mul_comm_of_comm_map_coact (hcomm i j) φ ψ m n
    | zero => simp
    | add _ _ _ _ hb₁ hb₂ => rw [mul_add, add_mul, hb₁, hb₂]
    | smul _ _ _ hb => rw [mul_smul_comm, smul_mul_assoc, hb]
  | zero => simp
  | add _ _ _ _ ha₁ ha₂ => rw [add_mul, mul_add, ha₁, ha₂]
  | smul _ _ _ ha => rw [smul_mul_assoc, mul_smul_comm, ha]

/-- Global commutativity of a `k`-bialgebra `H` when `TensorProduct.comm k M N` is a comodule
morphism for all right `H`-comodules `M, N : ComoduleCat k H`. -/
theorem mul_comm_of_comm_map_coact
    (hcomm : ∀ M N : ComoduleCat.{u, v, v} k H,
      TensorProduct.map (TensorProduct.comm k M N).toLinearMap (LinearMap.id : H →ₗ[k] H) ∘ₗ
          coact (R := k) (C := H) (M := M ⊗[k] N) =
        coact (R := k) (C := H) (M := N ⊗[k] M) ∘ₗ (TensorProduct.comm k M N).toLinearMap)
    (x y : H) : x * y = y * x := by
  let reg : ComoduleCat.{u, v, v} k H := ComoduleCat.of k H H
  rw [← matrixCoefficient_counit_self (R := k) (C := H) x,
    ← matrixCoefficient_counit_self (R := k) (C := H) y]
  exact matrixCoefficient_mul_comm_of_comm_map_coact (hcomm reg reg) _ _ x y

/-- A `k`-bialgebra `H` has commutative multiplication if and only if `TensorProduct.comm k M N`
intertwines the diagonal right `H`-coactions for all `M, N : ComoduleCat k H`. -/
theorem mul_comm_iff_comm_map_coact :
    (∀ x y : H, x * y = y * x) ↔
      ∀ M N : ComoduleCat.{u, v, v} k H,
        TensorProduct.map (TensorProduct.comm k M N).toLinearMap (LinearMap.id : H →ₗ[k] H) ∘ₗ
            coact (R := k) (C := H) (M := M ⊗[k] N) =
          coact (R := k) (C := H) (M := N ⊗[k] M) ∘ₗ (TensorProduct.comm k M N).toLinearMap :=
  ⟨fun hH _ _ ↦ comm_map_coact_of_mul_comm hH, mul_comm_of_comm_map_coact⟩

/-- Upgrade a `k`-bialgebra `H` whose right comodules have comodule-morphism tensor flips to a
`CommSemiring H` structure with identical underlying `Semiring H`. -/
@[expose, implicit_reducible]
def commSemiringOfCommMapCoact
    (hcomm : ∀ M N : ComoduleCat.{u, v, v} k H,
      TensorProduct.map (TensorProduct.comm k M N).toLinearMap (LinearMap.id : H →ₗ[k] H) ∘ₗ
          coact (R := k) (C := H) (M := M ⊗[k] N) =
        coact (R := k) (C := H) (M := N ⊗[k] M) ∘ₗ (TensorProduct.comm k M N).toLinearMap) :
    CommSemiring H where
  mul_comm := mul_comm_of_comm_map_coact hcomm

/-- The underlying `Semiring H` of `commSemiringOfCommMapCoact hcomm` is the given one. -/
@[simp]
theorem commSemiringOfCommMapCoact_toSemiring
    (hcomm : ∀ M N : ComoduleCat.{u, v, v} k H,
      TensorProduct.map (TensorProduct.comm k M N).toLinearMap (LinearMap.id : H →ₗ[k] H) ∘ₗ
          coact (R := k) (C := H) (M := M ⊗[k] N) =
        coact (R := k) (C := H) (M := N ⊗[k] M) ∘ₗ (TensorProduct.comm k M N).toLinearMap) :
    (commSemiringOfCommMapCoact hcomm).toSemiring = ‹Semiring H› :=
  rfl

end SemiringBialgebra

section ProjectiveFGCommutativity

variable {k : Type u} [CommSemiring k]

/-- For any `k`-projective coalgebra `C` (in particular any coalgebra over a field `k`), every
element `c : C` is a matrix coefficient of some finitely generated right `C`-comodule
`M : FGComoduleCat k C`. -/
theorem exists_fgComoduleCat_matrixCoefficient_eq {C : Type v}
    [AddCommMonoid C] [Module k C] [Coalgebra k C] [Module.Projective k C] (c : C) :
    ∃ (M : FGComoduleCat.{u, v, v} k C) (φ : Module.Dual k M) (v : M),
      matrixCoefficient (R := k) (C := C) (M := M) φ v = c := by
  obtain ⟨V, hV_fin, hc⟩ :=
    Subcomodule.exists_finite_subcomodule_mem (R := k) (C := C) (M := C) c
  let _ : Module.Finite k V := hV_fin
  let M : FGComoduleCat.{u, v, v} k C := FGComoduleCat.of (R := k) (C := C) V
  let v : V := ⟨c, hc⟩
  refine ⟨M, (Coalgebra.counit (R := k) (A := C)).comp (Subcomodule.subtype V).toLinearMap, v, ?_⟩
  have hmap :=
    matrixCoefficient_map (Subcomodule.subtype V) (Coalgebra.counit (R := k) (A := C)) v
  rw [Subcomodule.subtype_apply] at hmap
  exact hmap.symm.trans (matrixCoefficient_counit_self (R := k) (C := C) c)

section SemiringFG

variable {H : Type v} [Semiring H] [Bialgebra k H] [Module.Projective k H]

attribute [local instance] TauCeti.Comodule.tensor

/-- For any `k`-projective bialgebra `H` (in particular any bialgebra over a field `k`), if
`TensorProduct.comm k M N` is a comodule morphism for all finitely generated right `H`-comodules
`M, N : FGComoduleCat k H`, then `H` has commutative multiplication. -/
theorem mul_comm_of_fgComoduleCat_comm_map_coact
    (hcomm : ∀ M N : FGComoduleCat.{u, v, v} k H,
      TensorProduct.map (TensorProduct.comm k M N).toLinearMap (LinearMap.id : H →ₗ[k] H) ∘ₗ
          coact (R := k) (C := H) (M := M ⊗[k] N) =
        coact (R := k) (C := H) (M := N ⊗[k] M) ∘ₗ (TensorProduct.comm k M N).toLinearMap)
    (x y : H) : x * y = y * x := by
  obtain ⟨Mx, φx, vx, rfl⟩ := exists_fgComoduleCat_matrixCoefficient_eq (k := k) x
  obtain ⟨My, φy, vy, rfl⟩ := exists_fgComoduleCat_matrixCoefficient_eq (k := k) y
  exact matrixCoefficient_mul_comm_of_comm_map_coact (hcomm Mx My) φx φy vx vy

/-- A `k`-projective bialgebra `H` (in particular any bialgebra over a field `k`) has commutative
multiplication if and only if `TensorProduct.comm k M N` intertwines the diagonal right
`H`-coactions for all `M, N : FGComoduleCat k H`. -/
theorem mul_comm_iff_fgComoduleCat_comm_map_coact :
    (∀ x y : H, x * y = y * x) ↔
      ∀ M N : FGComoduleCat.{u, v, v} k H,
        TensorProduct.map (TensorProduct.comm k M N).toLinearMap (LinearMap.id : H →ₗ[k] H) ∘ₗ
            coact (R := k) (C := H) (M := M ⊗[k] N) =
          coact (R := k) (C := H) (M := N ⊗[k] M) ∘ₗ (TensorProduct.comm k M N).toLinearMap :=
  ⟨fun hH _ _ ↦ comm_map_coact_of_mul_comm hH, mul_comm_of_fgComoduleCat_comm_map_coact⟩

/-- Upgrade a `k`-projective bialgebra `H` whose finitely generated right comodules have
comodule-morphism tensor flips to a `CommSemiring H` structure with identical underlying
`Semiring H`. -/
@[expose, implicit_reducible]
def commSemiringOfFGComoduleCatCommMapCoact
    (hcomm : ∀ M N : FGComoduleCat.{u, v, v} k H,
      TensorProduct.map (TensorProduct.comm k M N).toLinearMap (LinearMap.id : H →ₗ[k] H) ∘ₗ
          coact (R := k) (C := H) (M := M ⊗[k] N) =
        coact (R := k) (C := H) (M := N ⊗[k] M) ∘ₗ (TensorProduct.comm k M N).toLinearMap) :
    CommSemiring H where
  mul_comm := mul_comm_of_fgComoduleCat_comm_map_coact hcomm

/-- The underlying `Semiring H` of `commSemiringOfFGComoduleCatCommMapCoact hcomm` is the given
one. -/
@[simp]
theorem commSemiringOfFGComoduleCatCommMapCoact_toSemiring
    (hcomm : ∀ M N : FGComoduleCat.{u, v, v} k H,
      TensorProduct.map (TensorProduct.comm k M N).toLinearMap (LinearMap.id : H →ₗ[k] H) ∘ₗ
          coact (R := k) (C := H) (M := M ⊗[k] N) =
        coact (R := k) (C := H) (M := N ⊗[k] M) ∘ₗ (TensorProduct.comm k M N).toLinearMap) :
    (commSemiringOfFGComoduleCatCommMapCoact hcomm).toSemiring = ‹Semiring H› :=
  rfl

end SemiringFG

section RingFG

variable {H : Type v} [Ring H] [Bialgebra k H] [Module.Projective k H]

attribute [local instance] TauCeti.Comodule.tensor

/-- Upgrade a `k`-projective bialgebra `H` (with underlying ring `H`, in particular over a field
`k`) whose finitely generated right comodules have comodule-morphism tensor flips to a
`CommRing H` structure with identical underlying `Ring H`. -/
@[expose, implicit_reducible]
def commRingOfFGComoduleCatCommMapCoact
    (hcomm : ∀ M N : FGComoduleCat.{u, v, v} k H,
      TensorProduct.map (TensorProduct.comm k M N).toLinearMap (LinearMap.id : H →ₗ[k] H) ∘ₗ
          coact (R := k) (C := H) (M := M ⊗[k] N) =
        coact (R := k) (C := H) (M := N ⊗[k] M) ∘ₗ (TensorProduct.comm k M N).toLinearMap) :
    CommRing H where
  mul_comm := mul_comm_of_fgComoduleCat_comm_map_coact hcomm

/-- The underlying `Ring H` of `commRingOfFGComoduleCatCommMapCoact hcomm` is the given one. -/
@[simp]
theorem commRingOfFGComoduleCatCommMapCoact_toRing
    (hcomm : ∀ M N : FGComoduleCat.{u, v, v} k H,
      TensorProduct.map (TensorProduct.comm k M N).toLinearMap (LinearMap.id : H →ₗ[k] H) ∘ₗ
          coact (R := k) (C := H) (M := M ⊗[k] N) =
        coact (R := k) (C := H) (M := N ⊗[k] M) ∘ₗ (TensorProduct.comm k M N).toLinearMap) :
    (commRingOfFGComoduleCatCommMapCoact hcomm).toRing = ‹Ring H› :=
  rfl

end RingFG

end ProjectiveFGCommutativity

section Witnesses

attribute [local instance] TauCeti.Comodule.tensor

private theorem comm_map_coact_monoidAlgebra_zmod_two_witness :
    Nontrivial (MonoidAlgebra ℤ (Multiplicative (ZMod 2))) ∧
      ∀ M N : FGComoduleCat.{0, 0, 0} ℤ (MonoidAlgebra ℤ (Multiplicative (ZMod 2))),
        let _ : Comodule ℤ (MonoidAlgebra ℤ (Multiplicative (ZMod 2))) (M ⊗[ℤ] N) :=
          Comodule.tensor ℤ (MonoidAlgebra ℤ (Multiplicative (ZMod 2))) M N
        let _ : Comodule ℤ (MonoidAlgebra ℤ (Multiplicative (ZMod 2))) (N ⊗[ℤ] M) :=
          Comodule.tensor ℤ (MonoidAlgebra ℤ (Multiplicative (ZMod 2))) N M
        TensorProduct.map (TensorProduct.comm ℤ M N).toLinearMap
            (LinearMap.id : MonoidAlgebra ℤ (Multiplicative (ZMod 2)) →ₗ[ℤ]
              MonoidAlgebra ℤ (Multiplicative (ZMod 2))) ∘ₗ
            coact (R := ℤ) (C := MonoidAlgebra ℤ (Multiplicative (ZMod 2))) (M := M ⊗[ℤ] N) =
          coact (R := ℤ) (C := MonoidAlgebra ℤ (Multiplicative (ZMod 2))) (M := N ⊗[ℤ] M) ∘ₗ
            (TensorProduct.comm ℤ M N).toLinearMap :=
  ⟨inferInstance, fun _ _ ↦ comm_map_coact_of_mul_comm mul_comm⟩

private theorem dualDistribEquiv_comm_apply_witness
    {k : Type u} [CommSemiring k] {H : Type v} [AddCommMonoid H] [Module k H]
    [Module.Finite k H] [Module.Projective k H]
    (w : ConvolutionDual k H ⊗[k] ConvolutionDual k H) (x y : H) :
    ConvolutionDual.dualDistribEquiv k H (TensorProduct.comm k _ _ w) (x ⊗ₜ[k] y) =
      ConvolutionDual.dualDistribEquiv k H w (y ⊗ₜ[k] x) := by
  induction w using TensorProduct.inductionOn with
  | add _ _ hw₁ hw₂ =>
    simpa only [map_add, LinearMap.add_apply] using congrArg₂ (· + ·) hw₁ hw₂
  | tmul _ _ => simp [mul_comm]

private theorem nontrivial_commBialgebra_monoidAlgebra_zmod_two :
    Nontrivial (ConvolutionDual ℤ (MonoidAlgebra ℤ (Multiplicative (ZMod 2)))) ∧
      ∀ φ ψ : ConvolutionDual ℤ (MonoidAlgebra ℤ (Multiplicative (ZMod 2))),
        φ * ψ = ψ * φ := by
  refine ⟨⟨1, 0, fun h ↦ ?_⟩, mul_comm⟩
  have h1 : (1 : ConvolutionDual ℤ (MonoidAlgebra ℤ (Multiplicative (ZMod 2)))).ofConv 1 = 0 :=
    DFunLike.congr_fun (congrArg WithConv.ofConv h) 1
  change (1 : ConvolutionDual ℤ (MonoidAlgebra ℤ (Multiplicative (ZMod 2)))) 1 = 0 at h1
  rw [LinearMap.convOne_apply, Bialgebra.counit_one, map_one] at h1
  exact one_ne_zero h1

private theorem not_isCocomm_matrix_fin_two_int :
    Nontrivial (ConvolutionDual ℤ (Matrix (Fin 2) (Fin 2) ℤ)) ∧
      ¬ Coalgebra.IsCocomm ℤ (ConvolutionDual ℤ (Matrix (Fin 2) (Fin 2) ℤ)) := by
  let φ00 : ConvolutionDual ℤ (Matrix (Fin 2) (Fin 2) ℤ) := WithConv.toConv
    { toFun := fun M ↦ M 0 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  refine ⟨⟨φ00, 0, fun h ↦ ?_⟩, fun _ ↦ ?_⟩
  · have h1 : φ00.ofConv (1 : Matrix (Fin 2) (Fin 2) ℤ) = 0 :=
      DFunLike.congr_fun (congrArg WithConv.ofConv h) 1
    change (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 0 at h1
    simp at h1
  · let E01 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single 0 1 1
    let E10 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single 1 0 1
    have hcomm := LinearMap.congr_fun (Coalgebra.IsCocomm.comm_comp_comul
      (R := ℤ) (A := ConvolutionDual ℤ (Matrix (Fin 2) (Fin 2) ℤ))) φ00
    have heval := DFunLike.congr_fun
      (congrArg (ConvolutionDual.dualDistribEquiv ℤ (Matrix (Fin 2) (Fin 2) ℤ)) hcomm)
      (E10 ⊗ₜ[ℤ] E01)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at heval
    rw [dualDistribEquiv_comm_apply_witness, ConvolutionDual.dualDistribEquiv_comul_apply,
      ConvolutionDual.dualDistribEquiv_comul_apply] at heval
    have h1 : φ00.ofConv (E01 * E10) = 1 := by
      change (E01 * E10) 0 0 = 1
      simp [E01, E10]
    have h0 : φ00.ofConv (E10 * E01) = 0 := by
      change (E10 * E01) 0 0 = 0
      simp [E01, E10]
    rw [h1, h0] at heval
    exact one_ne_zero heval

end Witnesses

end PaperLib.Comodule
