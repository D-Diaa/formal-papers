module

public import PaperLib.Algebra.HopfAlgebra.BicrossedProduct
public import PaperLib.Algebra.HopfAlgebra.PartialAction.Duality
public import TauCeti.Algebra.Coalgebra.Subcomodule.Finite

import PaperLib.Algebra.HopfAlgebra.MatchedPair
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.Coalgebra.Basic
import Mathlib.RingTheory.Coalgebra.Hom
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra
import TauCeti.Algebra.Coalgebra.Comodule.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
import TauCeti.Algebra.Coalgebra.Comodule.Fixed
import TauCeti.Algebra.Coalgebra.Subcomodule.Basic
import TauCeti.Algebra.Coalgebra.Subcomodule.Lattice

/-!
# Coinvariant Subrings and Subcomodule Filtrations on Bicrossed Products

This module develops coinvariant subrings and subalgebras for global right bialgebra coactions
`Bialgebra.IsGlobalCoaction` and `TauCeti.ComoduleAlgebra`, constructs the canonical right
tensor coaction on Takeuchi–Majid bicrossed products `Bialgebra.BicrossedProduct`, and studies
their finite subcomodule filtrations `TauCeti.Subcomodule.finiteSubcomodules`.

## Main declarations

- **Coinvariant subrings and subalgebras of global coactions**: `coinvariantSubring`,
  `coinvariantSubalgebra`, `globalCoaction_coinvariantSubring_closed`,
  `coinvariantSubalgebra_eq_comoduleAlgebra_coinvariants`, `coinvariantSubring_le_compBialgHom`,
  `coinvariantSubring_compBialgEquiv`, `coinvariantSubring_trivialCoaction`.
- **Canonical right tensor coaction on `BicrossedProduct`**: `bowtieRightLinear`,
  `bicrossedTensorCoaction`, `bicrossedProduct_bowtie_tensorCoaction_simp`,
  `bicrossedTensorCoaction_bowtie_eq_sum`, `bicrossedTensorCoaction_bowtie_one`,
  `bicrossedComodule` (explicit comodule structure, not registered as a global instance),
  `mem_fixedSubcomodule_bicrossedComodule_iff`, `includeLeft_range_eq_fixedSubcomodule`,
  `counitRetractRightBialgHom`, `isGlobalCoaction_bicrossedTensorCoaction_of_trivialRight`,
  `coinvariantSubring_bicrossedProduct_eq_includeLeft_range`, `coinvariantAlgEquivLeft`.
- **Finite subcomodule filtrations and 2-element monoid-with-zero witness**:
  `bowtieSubmodule`, `bowtieSubcomodule`, `bowtieSubcomodule_finite`,
  `bicrossedProduct_sSup_finiteSubcomodules_eq_top`, `twoElemZeroAction`,
  `twoElemMatchedPair`.
-/

public section

open scoped Coalgebra TensorProduct

namespace PaperLib.Algebra.SubcomodBicrossedInterop

universe u v w

/-! ### 1. Coinvariant subrings and subalgebras of global bialgebra coactions -/

section Coinvariants

section Semiring

variable {R : Type u} {H : Type v} {B : Type w} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [Semiring B] [Algebra R B]

/-- The **coinvariant subalgebra** $B^{\mathrm{co}\,H} = \{b \in B \mid \rho(b) = b \otimes 1\}$
of a global right $H$-coaction $\rho : B \to_R B \otimes_R H$. -/
def coinvariantSubalgebra {ρ : B →ₗ[R] B ⊗[R] H} (hρ : Bialgebra.IsGlobalCoaction ρ) :
    Subalgebra R B where
  carrier := {b : B | ρ b = b ⊗ₜ[R] (1 : H)}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [hρ.coact_mul, ha, hb, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  one_mem' := by
    simpa only [Set.mem_ofPred_eq, Algebra.TensorProduct.one_def] using hρ.coact_one
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_add, ha, hb, _root_.TensorProduct.add_tmul]
  zero_mem' := by simp
  algebraMap_mem' r := by
    simp only [Set.mem_ofPred_eq, Algebra.algebraMap_eq_smul_one, map_smul]
    rw [hρ.coact_one, Algebra.TensorProduct.one_def, _root_.TensorProduct.smul_tmul']

/-- Carrier characterization of `coinvariantSubalgebra`. -/
theorem coinvariantSubalgebra_def {ρ : B →ₗ[R] B ⊗[R] H} (hρ : Bialgebra.IsGlobalCoaction ρ) :
    (coinvariantSubalgebra hρ : Set B) = {b : B | ρ b = b ⊗ₜ[R] (1 : H)} := by
  rfl

/-- An element `b : B` lies in `coinvariantSubalgebra hρ` iff `ρ b = b ⊗ₜ[R] 1`. -/
@[simp, grind =]
theorem mem_coinvariantSubalgebra {ρ : B →ₗ[R] B ⊗[R] H} (hρ : Bialgebra.IsGlobalCoaction ρ)
    {b : B} :
    b ∈ coinvariantSubalgebra hρ ↔ ρ b = b ⊗ₜ[R] (1 : H) := by
  rfl

/-- `coinvariantSubalgebra hρ` coincides with `TauCeti.ComoduleAlgebra.coinvariants R H B` under
the induced `TauCeti.ComoduleAlgebra` instance `hρ.toComoduleAlgebra`. -/
theorem coinvariantSubalgebra_eq_comoduleAlgebra_coinvariants {ρ : B →ₗ[R] B ⊗[R] H}
    (hρ : Bialgebra.IsGlobalCoaction ρ) :
    let : TauCeti.ComoduleAlgebra R H B := hρ.toComoduleAlgebra
    coinvariantSubalgebra hρ = TauCeti.ComoduleAlgebra.coinvariants R H B := by
  let : TauCeti.ComoduleAlgebra R H B := hρ.toComoduleAlgebra
  ext b
  rw [mem_coinvariantSubalgebra, TauCeti.ComoduleAlgebra.mem_coinvariants]
  rfl

/-- Pushing a global right coaction forward along a bialgebra homomorphism enlarges its
coinvariant subalgebra. -/
theorem coinvariantSubalgebra_le_compBialgHom {H' : Type*} [Semiring H'] [Bialgebra R H']
    {ρ : B →ₗ[R] B ⊗[R] H} (hρ : Bialgebra.IsGlobalCoaction ρ) (π : H →ₐc[R] H') :
    coinvariantSubalgebra hρ ≤ coinvariantSubalgebra (hρ.compBialgHom π) := by
  intro b hb
  rw [mem_coinvariantSubalgebra] at hb ⊢
  rw [LinearMap.comp_apply, hb, LinearMap.lTensor_tmul]
  change b ⊗ₜ[R] π 1 = b ⊗ₜ[R] 1
  rw [map_one]

/-- Pushing a global right coaction forward along a bialgebra isomorphism preserves the coinvariant
subalgebra. -/
theorem coinvariantSubalgebra_compBialgEquiv {H' : Type*} [Semiring H'] [Bialgebra R H']
    {ρ : B →ₗ[R] B ⊗[R] H} (hρ : Bialgebra.IsGlobalCoaction ρ) (e : H ≃ₐc[R] H') :
    coinvariantSubalgebra (hρ.compBialgHom (e : H →ₐc[R] H')) = coinvariantSubalgebra hρ := by
  refine le_antisymm ?_ (coinvariantSubalgebra_le_compBialgHom hρ (e : H →ₐc[R] H'))
  intro b hb
  have hb' := coinvariantSubalgebra_le_compBialgHom
    (hρ.compBialgHom (e : H →ₐc[R] H')) (e.symm : H' →ₐc[R] H) hb
  rw [mem_coinvariantSubalgebra] at hb' ⊢
  have hcomp :
      ((e.symm : H' →ₐc[R] H) : H' →ₗ[R] H).lTensor B ∘ₗ
        (((e : H →ₐc[R] H') : H →ₗ[R] H').lTensor B ∘ₗ ρ) = ρ := by
    rw [← LinearMap.comp_assoc, ← LinearMap.lTensor_comp]
    have hid :
        ((e.symm : H' →ₐc[R] H) : H' →ₗ[R] H) ∘ₗ ((e : H →ₐc[R] H') : H →ₗ[R] H') =
          LinearMap.id :=
      LinearMap.ext fun x ↦ by
        change e.symm (e x) = x
        exact BialgEquiv.symm_apply_apply e x
    rw [hid, LinearMap.lTensor_id, LinearMap.id_comp]
  rwa [LinearMap.comp_apply, ← LinearMap.comp_apply
    (f := ((e.symm : H' →ₐc[R] H) : H' →ₗ[R] H).lTensor B), hcomp] at hb'

/-- The coinvariant subalgebra of the trivial coaction `Bialgebra.trivialCoaction` is all of
`B`. -/
theorem coinvariantSubalgebra_trivialCoaction :
    coinvariantSubalgebra (Bialgebra.isGlobalCoaction_trivialCoaction (k := R) (H := H) (A := B)) =
      ⊤ := by
  ext b
  simp [Bialgebra.trivialCoaction_apply]

end Semiring

section Ring

variable {R : Type u} {H : Type v} {B : Type w} [CommRing R] [Semiring H] [Bialgebra R H]
  [Ring B] [Algebra R B]

/-- The **coinvariant subring** $\{b \in B \mid \rho(b) = b \otimes 1\}$ of a global right
$H$-coaction $\rho : B \to_R B \otimes_R H$. -/
def coinvariantSubring {ρ : B →ₗ[R] B ⊗[R] H} (hρ : Bialgebra.IsGlobalCoaction ρ) :
    Subring B where
  carrier := {b : B | ρ b = b ⊗ₜ[R] (1 : H)}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [hρ.coact_mul, ha, hb, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  one_mem' := by
    simpa only [Set.mem_ofPred_eq, Algebra.TensorProduct.one_def] using hρ.coact_one
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_add, ha, hb, _root_.TensorProduct.add_tmul]
  zero_mem' := by simp
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [map_neg, ha, _root_.TensorProduct.neg_tmul]

/-- Carrier characterization of `coinvariantSubring`. -/
theorem coinvariantSubring_def {ρ : B →ₗ[R] B ⊗[R] H} (hρ : Bialgebra.IsGlobalCoaction ρ) :
    (coinvariantSubring hρ : Set B) = {b : B | ρ b = b ⊗ₜ[R] (1 : H)} := by
  rfl

/-- An element `b : B` lies in `coinvariantSubring hρ` iff `ρ b = b ⊗ₜ[R] 1`. -/
@[simp, grind =]
theorem mem_coinvariantSubring {ρ : B →ₗ[R] B ⊗[R] H} (hρ : Bialgebra.IsGlobalCoaction ρ)
    {b : B} :
    b ∈ coinvariantSubring hρ ↔ ρ b = b ⊗ₜ[R] (1 : H) := by
  rfl

/-- Converting `coinvariantSubalgebra hρ` to a `Subring` yields `coinvariantSubring hρ`. -/
theorem coinvariantSubalgebra_toSubring {ρ : B →ₗ[R] B ⊗[R] H}
    (hρ : Bialgebra.IsGlobalCoaction ρ) :
    (coinvariantSubalgebra hρ).toSubring = coinvariantSubring hρ := by
  rfl

/-- Explicit closure properties of `coinvariantSubring hρ` under `1`, `0`, `+`, `-`, `*`, and
`algebraMap R B`, together with set-level equality with `TauCeti.ComoduleAlgebra.coinvariants`. -/
theorem globalCoaction_coinvariantSubring_closed {ρ : B →ₗ[R] B ⊗[R] H}
    (hρ : Bialgebra.IsGlobalCoaction ρ) :
    (1 : B) ∈ coinvariantSubring hρ ∧
    (0 : B) ∈ coinvariantSubring hρ ∧
    (∀ x y : B, x ∈ coinvariantSubring hρ → y ∈ coinvariantSubring hρ →
      x + y ∈ coinvariantSubring hρ) ∧
    (∀ x : B, x ∈ coinvariantSubring hρ → -x ∈ coinvariantSubring hρ) ∧
    (∀ x y : B, x ∈ coinvariantSubring hρ → y ∈ coinvariantSubring hρ →
      x * y ∈ coinvariantSubring hρ) ∧
    (∀ r : R, algebraMap R B r ∈ coinvariantSubring hρ) ∧
    (let : TauCeti.ComoduleAlgebra R H B := hρ.toComoduleAlgebra
     (coinvariantSubring hρ : Set B) =
       (TauCeti.ComoduleAlgebra.coinvariants R H B : Set B)) := by
  refine ⟨(coinvariantSubring hρ).one_mem, (coinvariantSubring hρ).zero_mem,
    fun x y hx hy ↦ (coinvariantSubring hρ).add_mem hx hy,
    fun x hx ↦ (coinvariantSubring hρ).neg_mem hx,
    fun x y hx hy ↦ (coinvariantSubring hρ).mul_mem hx hy,
    fun r ↦ (coinvariantSubalgebra hρ).algebraMap_mem r, ?_⟩
  let : TauCeti.ComoduleAlgebra R H B := hρ.toComoduleAlgebra
  have hsub := congrArg (fun S : Subalgebra R B ↦ (S : Set B))
    (coinvariantSubalgebra_eq_comoduleAlgebra_coinvariants hρ)
  exact hsub

/-- Pushing a global right coaction forward along a bialgebra homomorphism enlarges its
coinvariant subring. -/
theorem coinvariantSubring_le_compBialgHom {H' : Type*} [Semiring H'] [Bialgebra R H']
    {ρ : B →ₗ[R] B ⊗[R] H} (hρ : Bialgebra.IsGlobalCoaction ρ) (π : H →ₐc[R] H') :
    coinvariantSubring hρ ≤ coinvariantSubring (hρ.compBialgHom π) := by
  exact coinvariantSubalgebra_le_compBialgHom hρ π

/-- Pushing a global right coaction forward along a bialgebra isomorphism preserves the coinvariant
subring. -/
theorem coinvariantSubring_compBialgEquiv {H' : Type*} [Semiring H'] [Bialgebra R H']
    {ρ : B →ₗ[R] B ⊗[R] H} (hρ : Bialgebra.IsGlobalCoaction ρ) (e : H ≃ₐc[R] H') :
    coinvariantSubring (hρ.compBialgHom (e : H →ₐc[R] H')) = coinvariantSubring hρ := by
  rw [← coinvariantSubalgebra_toSubring, coinvariantSubalgebra_compBialgEquiv,
    coinvariantSubalgebra_toSubring]

/-- The coinvariant subring of the trivial coaction `Bialgebra.trivialCoaction` is all of `B`. -/
theorem coinvariantSubring_trivialCoaction :
    coinvariantSubring (Bialgebra.isGlobalCoaction_trivialCoaction (k := R) (H := H) (A := B)) =
      ⊤ := by
  rw [← coinvariantSubalgebra_toSubring, coinvariantSubalgebra_trivialCoaction]
  rfl

end Ring

end Coinvariants

/-! ### 2. Canonical right tensor coaction on `Bialgebra.BicrossedProduct` -/

section BicrossedCoaction

section General

variable {R : Type u} {A : Type v} {H : Type w} [CommSemiring R] [Semiring A] [Bialgebra R A]
  [Semiring H] [Bialgebra R H] (mp : Bialgebra.MatchedPair R A H)

private lemma sum_right_counit_smul_gen {C ι : Type*} [AddCommMonoid C] [Module R C]
    [Coalgebra R C] {x : C} (r : Coalgebra.Repr R x ι) :
    ∑ i ∈ r.index, Coalgebra.counit (R := R) (r.right i) • r.left i = x := by
  simpa only [map_sum, _root_.TensorProduct.rid_tmul, one_smul] using
    congrArg (_root_.TensorProduct.rid R C) (Coalgebra.sum_tmul_counit_eq (R := R) r)

private lemma sum_counit_mul_counit_gen {C ι : Type*} [AddCommMonoid C] [Module R C]
    [Coalgebra R C] {x : C} (r : Coalgebra.Repr R x ι) :
    ∑ i ∈ r.index, Coalgebra.counit (R := R) (r.left i) *
      Coalgebra.counit (R := R) (r.right i) = Coalgebra.counit (R := R) x := by
  have h := congrArg (Coalgebra.counit (R := R) (A := C)) (Coalgebra.sum_counit_smul (R := R) r)
  simpa only [map_sum, map_smul, smul_eq_mul] using h

/-- For a fixed `a : A`, the $R$-linear map `H →ₗ[R] BicrossedProduct mp` sending `u ↦ a ⋈ u`. -/
noncomputable def bowtieRightLinear (a : A) : H →ₗ[R] Bialgebra.BicrossedProduct mp where
  toFun u := Bialgebra.BicrossedProduct.bowtie a u
  map_add' u v := Bialgebra.BicrossedProduct.bowtie_add a u v
  map_smul' r u := by
    rw [RingHom.id_apply, Bialgebra.BicrossedProduct.bowtie_smul,
      Bialgebra.BicrossedProduct.smul_bowtie]

/-- Definitional unfolding of `bowtieRightLinear`. -/
theorem bowtieRightLinear_def (a : A) :
    bowtieRightLinear mp a =
      { toFun := fun u ↦ Bialgebra.BicrossedProduct.bowtie a u
        map_add' := fun u v ↦ Bialgebra.BicrossedProduct.bowtie_add a u v
        map_smul' := fun r u ↦ by
          rw [RingHom.id_apply, Bialgebra.BicrossedProduct.bowtie_smul,
            Bialgebra.BicrossedProduct.smul_bowtie] } := by
  rfl

/-- Evaluation of `bowtieRightLinear mp a` on `u : H`. -/
@[simp, grind =]
theorem bowtieRightLinear_apply (a : A) (u : H) :
    bowtieRightLinear mp a u = Bialgebra.BicrossedProduct.bowtie a u := by
  rfl

/-- The canonical right $H$-coaction on `Bialgebra.BicrossedProduct mp` obtained by corestricting
its regular coalgebra comultiplication along `counitRetractRight mp`. -/
noncomputable def bicrossedTensorCoaction :
    Bialgebra.BicrossedProduct mp →ₗ[R] Bialgebra.BicrossedProduct mp ⊗[R] H :=
  (Bialgebra.BicrossedProduct.counitRetractRight mp :
    Bialgebra.BicrossedProduct mp →ₗ[R] H).lTensor (Bialgebra.BicrossedProduct mp) ∘ₗ
    Coalgebra.comul (R := R)

/-- Unfolding equation for `bicrossedTensorCoaction`. -/
theorem bicrossedTensorCoaction_def :
    bicrossedTensorCoaction mp =
      (Bialgebra.BicrossedProduct.counitRetractRight mp :
        Bialgebra.BicrossedProduct mp →ₗ[R] H).lTensor (Bialgebra.BicrossedProduct mp) ∘ₗ
        Coalgebra.comul (R := R) := by
  rfl

/-- On pure tensors `a ⋈ u`, `bicrossedTensorCoaction` equals
`(bowtieRightLinear mp a).rTensor H (Coalgebra.comul u)`. -/
@[simp, grind =]
theorem bicrossedProduct_bowtie_tensorCoaction_simp (a : A) (u : H) :
    bicrossedTensorCoaction mp (Bialgebra.BicrossedProduct.bowtie a u) =
      (bowtieRightLinear mp a).rTensor H (Coalgebra.comul (R := R) u) := by
  let ra := ℛ R a
  let ru := ℛ R u
  rw [bicrossedTensorCoaction_def, LinearMap.comp_apply,
    Bialgebra.BicrossedProduct.comul_bowtie_eq_sum ra ru, map_sum]
  have hinner : ∀ i ∈ ra.index,
      (Bialgebra.BicrossedProduct.counitRetractRight mp :
        Bialgebra.BicrossedProduct mp →ₗ[R] H).lTensor (Bialgebra.BicrossedProduct mp)
          (∑ j ∈ ru.index,
            Bialgebra.BicrossedProduct.bowtie (ra.left i) (ru.left j) ⊗ₜ[R]
              Bialgebra.BicrossedProduct.bowtie (ra.right i) (ru.right j)) =
        ∑ j ∈ ru.index,
          Bialgebra.BicrossedProduct.bowtie (Coalgebra.counit (R := R) (ra.right i) • ra.left i)
            (ru.left j) ⊗ₜ[R] ru.right j := fun i _ ↦ by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.lTensor_tmul]
    change Bialgebra.BicrossedProduct.bowtie (ra.left i) (ru.left j) ⊗ₜ[R]
        Bialgebra.BicrossedProduct.counitRetractRight mp
          (Bialgebra.BicrossedProduct.bowtie (ra.right i) (ru.right j)) = _
    rw [Bialgebra.BicrossedProduct.counitRetractRight_bowtie, _root_.TensorProduct.tmul_smul,
      _root_.TensorProduct.smul_tmul' (Coalgebra.counit (R := R) (ra.right i))
        (Bialgebra.BicrossedProduct.bowtie (mp := mp) (ra.left i) (ru.left j)) (ru.right j),
      Bialgebra.BicrossedProduct.smul_bowtie (mp := mp)]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  have houter : ∀ j ∈ ru.index,
      ∑ i ∈ ra.index,
        Bialgebra.BicrossedProduct.bowtie (Coalgebra.counit (R := R) (ra.right i) • ra.left i)
          (ru.left j) ⊗ₜ[R] ru.right j =
        Bialgebra.BicrossedProduct.bowtie a (ru.left j) ⊗ₜ[R] ru.right j := fun j _ ↦ by
    have hb :
        (∑ i ∈ ra.index,
          Bialgebra.BicrossedProduct.bowtie (mp := mp)
            (Coalgebra.counit (R := R) (ra.right i) • ra.left i) (ru.left j)) =
          Bialgebra.BicrossedProduct.bowtie (mp := mp) a (ru.left j) := by
      rw [← Bialgebra.BicrossedProduct.sum_bowtie, sum_right_counit_smul_gen ra]
    rw [← hb, _root_.TensorProduct.sum_tmul]
  rw [Finset.sum_congr rfl houter, ← ru.eq, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [LinearMap.rTensor_tmul, bowtieRightLinear_apply]

/-- Sweedler sum formula for `bicrossedTensorCoaction mp (bowtie a u)` along any coproduct
representation `ru` of `u`. -/
theorem bicrossedTensorCoaction_bowtie_eq_sum {ι : Type*} (a : A) {u : H}
    (ru : Coalgebra.Repr R u ι) :
    bicrossedTensorCoaction mp (Bialgebra.BicrossedProduct.bowtie a u) =
      ∑ j ∈ ru.index, Bialgebra.BicrossedProduct.bowtie a (ru.left j) ⊗ₜ[R] ru.right j := by
  rw [bicrossedProduct_bowtie_tensorCoaction_simp, ← ru.eq, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [LinearMap.rTensor_tmul, bowtieRightLinear_apply]

/-- On left-included elements `a ⋈ 1`, `bicrossedTensorCoaction` acts trivially as
`(a ⋈ 1) ⊗ₜ 1`. -/
theorem bicrossedTensorCoaction_bowtie_one (a : A) :
    bicrossedTensorCoaction mp (Bialgebra.BicrossedProduct.bowtie a (1 : H)) =
      Bialgebra.BicrossedProduct.bowtie a (1 : H) ⊗ₜ[R] (1 : H) := by
  rw [bicrossedProduct_bowtie_tensorCoaction_simp, Bialgebra.comul_one,
    Algebra.TensorProduct.one_def, LinearMap.rTensor_tmul, bowtieRightLinear_apply]

/-- Explicit right $H$-comodule structure on `Bialgebra.BicrossedProduct mp` induced by
`bicrossedTensorCoaction mp`. Not registered as a global instance. -/
@[implicit_reducible]
noncomputable def bicrossedComodule :
    TauCeti.Comodule R H (Bialgebra.BicrossedProduct mp) where
  coact := bicrossedTensorCoaction mp
  coassoc := by
    let : TauCeti.Comodule R (Bialgebra.BicrossedProduct mp) (Bialgebra.BicrossedProduct mp) :=
      TauCeti.Comodule.instSelf R (Bialgebra.BicrossedProduct mp)
    let C0 := TauCeti.Comodule.Corestrict (M := Bialgebra.BicrossedProduct mp)
      (Bialgebra.BicrossedProduct.counitRetractRight mp)
    have hcoact : bicrossedTensorCoaction mp = C0.coact := by
      change bicrossedTensorCoaction mp =
        TauCeti.Comodule.corestrictCoact (M := Bialgebra.BicrossedProduct mp)
          (Bialgebra.BicrossedProduct.counitRetractRight mp)
      rw [TauCeti.Comodule.corestrictCoact_eq_lTensor]
      rfl
    rw [hcoact]
    exact C0.coassoc
  lTensor_counit_comp_coact := by
    let : TauCeti.Comodule R (Bialgebra.BicrossedProduct mp) (Bialgebra.BicrossedProduct mp) :=
      TauCeti.Comodule.instSelf R (Bialgebra.BicrossedProduct mp)
    let C0 := TauCeti.Comodule.Corestrict (M := Bialgebra.BicrossedProduct mp)
      (Bialgebra.BicrossedProduct.counitRetractRight mp)
    have hcoact : bicrossedTensorCoaction mp = C0.coact := by
      change bicrossedTensorCoaction mp =
        TauCeti.Comodule.corestrictCoact (M := Bialgebra.BicrossedProduct mp)
          (Bialgebra.BicrossedProduct.counitRetractRight mp)
      rw [TauCeti.Comodule.corestrictCoact_eq_lTensor]
      rfl
    rw [hcoact]
    exact C0.lTensor_counit_comp_coact

/-- The coaction of `bicrossedComodule mp` is `bicrossedTensorCoaction mp`. -/
theorem bicrossedComodule_coact :
    let : TauCeti.Comodule R H (Bialgebra.BicrossedProduct mp) := bicrossedComodule mp
    TauCeti.Comodule.coact (R := R) (C := H) (M := Bialgebra.BicrossedProduct mp) =
      bicrossedTensorCoaction mp := by
  rfl

/-- An element of `Bialgebra.BicrossedProduct mp` belongs to the fixed subcomodule under
`bicrossedComodule mp` iff `bicrossedTensorCoaction mp x = x ⊗ₜ[R] 1`. -/
theorem mem_fixedSubcomodule_bicrossedComodule_iff (x : Bialgebra.BicrossedProduct mp) :
    let : TauCeti.Comodule R H (Bialgebra.BicrossedProduct mp) := bicrossedComodule mp
    x ∈ TauCeti.Comodule.fixedSubcomodule R H (Bialgebra.BicrossedProduct mp) ↔
      bicrossedTensorCoaction mp x = x ⊗ₜ[R] (1 : H) := by
  intro _
  rw [TauCeti.Comodule.mem_fixedSubcomodule, bicrossedComodule_coact]

/-- Left-retracting the first tensor factor of `bicrossedTensorCoaction mp x` recovers
`x.toTensor`. -/
theorem counitRetractLeft_rTensor_bicrossedTensorCoaction (x : Bialgebra.BicrossedProduct mp) :
    (Bialgebra.BicrossedProduct.counitRetractLeft mp :
        Bialgebra.BicrossedProduct mp →ₗ[R] A).rTensor H (bicrossedTensorCoaction mp x) =
      x.toTensor := by
  induction x using Bialgebra.BicrossedProduct.inductionOn with
  | hbowtie a u =>
    rw [bicrossedTensorCoaction_bowtie_eq_sum mp a (ℛ R u), map_sum,
      Bialgebra.BicrossedProduct.toTensor_bowtie]
    have hsum : ∑ j ∈ (ℛ R u).index,
        ((Bialgebra.BicrossedProduct.counitRetractLeft mp :
            Bialgebra.BicrossedProduct mp →ₗ[R] A).rTensor H)
          (Bialgebra.BicrossedProduct.bowtie a ((ℛ R u).left j) ⊗ₜ[R] (ℛ R u).right j) =
        ∑ j ∈ (ℛ R u).index,
          a ⊗ₜ[R] (Coalgebra.counit (R := R) ((ℛ R u).left j) • (ℛ R u).right j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [LinearMap.rTensor_tmul]
      change Bialgebra.BicrossedProduct.counitRetractLeft mp
          (Bialgebra.BicrossedProduct.bowtie a ((ℛ R u).left j)) ⊗ₜ[R] (ℛ R u).right j = _
      rw [Bialgebra.BicrossedProduct.counitRetractLeft_bowtie, _root_.TensorProduct.smul_tmul]
    rw [hsum, ← _root_.TensorProduct.tmul_sum, Coalgebra.sum_counit_smul (ℛ R u)]
  | hadd x y hx hy =>
    rw [map_add, map_add, hx, hy, Bialgebra.BicrossedProduct.toTensor_add]

/-- For every matched pair `mp`, the elements fixed by `bicrossedTensorCoaction mp` are
precisely the range of `Bialgebra.BicrossedProduct.includeLeft mp`. -/
theorem includeLeft_range_eq_fixedSubcomodule (x : Bialgebra.BicrossedProduct mp) :
    bicrossedTensorCoaction mp x = x ⊗ₜ[R] (1 : H) ↔
      ∃ a : A, Bialgebra.BicrossedProduct.includeLeft mp a = x := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · refine ⟨Bialgebra.BicrossedProduct.counitRetractLeft mp x, ?_⟩
    apply Bialgebra.BicrossedProduct.ext
    have h := congrArg
      ((Bialgebra.BicrossedProduct.counitRetractLeft mp :
        Bialgebra.BicrossedProduct mp →ₗ[R] A).rTensor H) hx
    rw [counitRetractLeft_rTensor_bicrossedTensorCoaction, LinearMap.rTensor_tmul] at h
    simpa only [CoalgHom.coe_linearMapOfClass, Bialgebra.BicrossedProduct.includeLeft_apply,
      Bialgebra.BicrossedProduct.toTensor_bowtie] using h.symm
  · rintro ⟨a, rfl⟩
    rw [Bialgebra.BicrossedProduct.includeLeft_apply]
    exact bicrossedTensorCoaction_bowtie_one mp a

end General

section TrivialRight

variable {R : Type u} {A : Type v} {H : Type w} [CommSemiring R] [Semiring A] [Bialgebra R A]
  [Semiring H] [Bialgebra R H] (mp : Bialgebra.MatchedPair R A H)

/-- When `mp` has trivial right action $u \triangleleft a = \varepsilon_A(a)\,u$, the coalgebra
retraction `counitRetractRight mp` upgrades to a bialgebra homomorphism $A \bowtie H \to H$. -/
noncomputable def counitRetractRightBialgHom
    (hright : ∀ (u : H) (a : A), mp.rightAct u a = Coalgebra.counit (R := R) a • u) :
    Bialgebra.BicrossedProduct mp →ₐc[R] H where
  toFun := Bialgebra.BicrossedProduct.counitRetractRight mp
  map_one' := by
    rw [Bialgebra.BicrossedProduct.one_def, Bialgebra.BicrossedProduct.counitRetractRight_bowtie,
      Bialgebra.counit_one, one_smul]
  map_mul' x y := by
    induction x using Bialgebra.BicrossedProduct.inductionOn with
    | hbowtie a u =>
      induction y using Bialgebra.BicrossedProduct.inductionOn with
      | hbowtie b v =>
        rw [Bialgebra.BicrossedProduct.bowtie_mul_bowtie a b (ℛ R u) (ℛ R b) v, map_sum]
        have hstep : ∀ i ∈ (ℛ R u).index,
            ∑ j ∈ (ℛ R b).index,
              Bialgebra.BicrossedProduct.counitRetractRight mp
                (Bialgebra.BicrossedProduct.bowtie
                  (a * mp.leftAct ((ℛ R u).left i) ((ℛ R b).left j))
                  (mp.rightAct ((ℛ R u).right i) ((ℛ R b).right j) * v)) =
              Coalgebra.counit (R := R) a • Coalgebra.counit (R := R) b •
                ((Coalgebra.counit (R := R) ((ℛ R u).left i) • (ℛ R u).right i) * v) :=
          fun i _ ↦ by
            have hinner : ∀ j ∈ (ℛ R b).index,
                Bialgebra.BicrossedProduct.counitRetractRight mp
                  (Bialgebra.BicrossedProduct.bowtie
                    (a * mp.leftAct ((ℛ R u).left i) ((ℛ R b).left j))
                    (mp.rightAct ((ℛ R u).right i) ((ℛ R b).right j) * v)) =
                  (Coalgebra.counit (R := R) ((ℛ R b).left j) *
                    Coalgebra.counit (R := R) ((ℛ R b).right j)) •
                    (Coalgebra.counit (R := R) a •
                      ((Coalgebra.counit (R := R) ((ℛ R u).left i) • (ℛ R u).right i) * v)) :=
              fun j _ ↦ by
                rw [Bialgebra.BicrossedProduct.counitRetractRight_bowtie, Bialgebra.counit_mul,
                  mp.counit_leftAct, hright, Algebra.smul_mul_assoc, smul_smul, smul_smul,
                  Algebra.smul_mul_assoc, smul_smul]
                congr 1
                ring
            rw [Finset.sum_congr rfl hinner, ← Finset.sum_smul,
              sum_counit_mul_counit_gen (ℛ R b),
              smul_comm (Coalgebra.counit (R := R) b) (Coalgebra.counit (R := R) a)]
        simp_rw [map_sum]
        rw [Finset.sum_congr rfl hstep, ← Finset.smul_sum, ← Finset.smul_sum, ← Finset.sum_mul,
          Coalgebra.sum_counit_smul (ℛ R u),
          Bialgebra.BicrossedProduct.counitRetractRight_bowtie,
          Bialgebra.BicrossedProduct.counitRetractRight_bowtie, Algebra.smul_mul_assoc,
          Algebra.mul_smul_comm, smul_smul]
      | hadd y₁ y₂ hy₁ hy₂ => simp only [mul_add, map_add, hy₁, hy₂]
    | hadd x₁ x₂ hx₁ hx₂ => simp only [add_mul, map_add, hx₁, hx₂]
  map_add' := (Bialgebra.BicrossedProduct.counitRetractRight mp).map_add
  map_smul' := (Bialgebra.BicrossedProduct.counitRetractRight mp).map_smul
  counit_comp := (Bialgebra.BicrossedProduct.counitRetractRight mp).counit_comp
  map_comp_comul := (Bialgebra.BicrossedProduct.counitRetractRight mp).map_comp_comul

/-- Evaluating `counitRetractRightBialgHom` agrees with `counitRetractRight`. -/
@[simp, grind =]
theorem counitRetractRightBialgHom_apply
    (hright : ∀ (u : H) (a : A), mp.rightAct u a = Coalgebra.counit (R := R) a • u)
    (x : Bialgebra.BicrossedProduct mp) :
    counitRetractRightBialgHom mp hright x =
      Bialgebra.BicrossedProduct.counitRetractRight mp x := by
  rfl

/-- When `mp` has trivial right action, `bicrossedTensorCoaction mp` is a global right coaction of
`H` on `BicrossedProduct mp`. -/
theorem isGlobalCoaction_bicrossedTensorCoaction_of_trivialRight
    (hright : ∀ (u : H) (a : A), mp.rightAct u a = Coalgebra.counit (R := R) a • u) :
    Bialgebra.IsGlobalCoaction (bicrossedTensorCoaction mp) := by
  let hself : Bialgebra.IsGlobalCoaction
      (Coalgebra.comul (R := R) (A := Bialgebra.BicrossedProduct mp)) := by
    let : TauCeti.ComoduleAlgebra R (Bialgebra.BicrossedProduct mp)
        (Bialgebra.BicrossedProduct mp) :=
      TauCeti.ComoduleAlgebra.instSelf R (Bialgebra.BicrossedProduct mp)
    exact Bialgebra.isGlobalCoaction_comoduleAlgebra_coact
  exact hself.compBialgHom (counitRetractRightBialgHom mp hright)

/-- Specialization of `isGlobalCoaction_bicrossedTensorCoaction_of_trivialRight` to
`MatchedPair.trivial`. -/
theorem isGlobalCoaction_bicrossedTensorCoaction_trivial :
    Bialgebra.IsGlobalCoaction
      (bicrossedTensorCoaction (Bialgebra.MatchedPair.trivial R A H)) := by
  exact isGlobalCoaction_bicrossedTensorCoaction_of_trivialRight _ fun u a ↦
    Bialgebra.MatchedPair.trivial_rightAct u a

/-- Specialization of `isGlobalCoaction_bicrossedTensorCoaction_of_trivialRight` to
`MatchedPair.ofMonoidHomAction`. -/
theorem isGlobalCoaction_bicrossedTensorCoaction_ofMonoidHomAction {M N : Type*}
    [Monoid M] [Monoid N] (act : N →* Monoid.End M) :
    Bialgebra.IsGlobalCoaction
      (bicrossedTensorCoaction (Bialgebra.MatchedPair.ofMonoidHomAction (R := R) act)) := by
  exact isGlobalCoaction_bicrossedTensorCoaction_of_trivialRight _ fun u a ↦
    Bialgebra.MatchedPair.ofMonoidHomAction_rightAct act u a

/-- When `mp` has trivial right action, the coinvariant subalgebra of `bicrossedTensorCoaction mp`
equals the range of `Bialgebra.BicrossedProduct.includeLeft mp`. -/
theorem coinvariantSubalgebra_bicrossedProduct_eq_includeLeft_range
    (hright : ∀ (u : H) (a : A), mp.rightAct u a = Coalgebra.counit (R := R) a • u) :
    coinvariantSubalgebra (isGlobalCoaction_bicrossedTensorCoaction_of_trivialRight mp hright) =
      (Bialgebra.BicrossedProduct.includeLeft mp).toAlgHom.range := by
  ext x
  rw [mem_coinvariantSubalgebra, includeLeft_range_eq_fixedSubcomodule, AlgHom.mem_range]
  rfl

/-- When `mp` has trivial right action over rings, the coinvariant subring of
`bicrossedTensorCoaction mp` equals the range of `includeLeft mp`. -/
theorem coinvariantSubring_bicrossedProduct_eq_includeLeft_range {R' : Type u} {A' : Type v}
    {H' : Type w} [CommRing R'] [Ring A'] [Bialgebra R' A'] [Ring H'] [Bialgebra R' H']
    (mp' : Bialgebra.MatchedPair R' A' H')
    (hright : ∀ (u : H') (a : A'), mp'.rightAct u a = Coalgebra.counit (R := R') a • u) :
    coinvariantSubring (isGlobalCoaction_bicrossedTensorCoaction_of_trivialRight mp' hright) =
      (Bialgebra.BicrossedProduct.includeLeft mp').toAlgHom.toRingHom.range := by
  ext x
  rw [mem_coinvariantSubring, includeLeft_range_eq_fixedSubcomodule, RingHom.mem_range]
  rfl

/-- Canonical $R$-algebra isomorphism from `A` onto the coinvariant subalgebra of
`BicrossedProduct mp` when `mp` has trivial right action. -/
noncomputable def coinvariantAlgEquivLeft
    (hright : ∀ (u : H) (a : A), mp.rightAct u a = Coalgebra.counit (R := R) a • u) :
    A ≃ₐ[R]
      coinvariantSubalgebra
        (isGlobalCoaction_bicrossedTensorCoaction_of_trivialRight mp hright) where
  toFun a :=
    ⟨Bialgebra.BicrossedProduct.includeLeft mp a,
      (includeLeft_range_eq_fixedSubcomodule mp _).mpr ⟨a, rfl⟩⟩
  invFun x := Bialgebra.BicrossedProduct.counitRetractLeft mp x.1
  left_inv a := by
    simp [Bialgebra.BicrossedProduct.includeLeft_apply]
  right_inv x := by
    obtain ⟨a, ha⟩ := (includeLeft_range_eq_fixedSubcomodule mp x.1).mp x.2
    apply Subtype.ext
    dsimp only
    rw [← ha]
    simp [Bialgebra.BicrossedProduct.includeLeft_apply]
  map_mul' a b := Subtype.ext (map_mul (Bialgebra.BicrossedProduct.includeLeft mp) a b)
  map_add' a b := Subtype.ext (map_add (Bialgebra.BicrossedProduct.includeLeft mp) a b)
  commutes' r := Subtype.ext ((Bialgebra.BicrossedProduct.includeLeft mp).toAlgHom.commutes r)

/-- Coercing `coinvariantAlgEquivLeft mp hright a` into `BicrossedProduct mp` recovers
`includeLeft mp a`. -/
@[simp]
theorem coinvariantAlgEquivLeft_apply
    (hright : ∀ (u : H) (a : A), mp.rightAct u a = Coalgebra.counit (R := R) a • u) (a : A) :
    (coinvariantAlgEquivLeft mp hright a : Bialgebra.BicrossedProduct mp) =
      Bialgebra.BicrossedProduct.includeLeft mp a := by
  rfl

/-- Evaluating `(coinvariantAlgEquivLeft mp hright).symm` at a coinvariant element `x` yields
`counitRetractLeft mp x.1`. -/
@[simp]
theorem coinvariantAlgEquivLeft_symm_apply
    (hright : ∀ (u : H) (a : A), mp.rightAct u a = Coalgebra.counit (R := R) a • u)
    (x : coinvariantSubalgebra
      (isGlobalCoaction_bicrossedTensorCoaction_of_trivialRight mp hright)) :
    (coinvariantAlgEquivLeft mp hright).symm x =
      Bialgebra.BicrossedProduct.counitRetractLeft mp x.1 := by
  rfl

end TrivialRight

end BicrossedCoaction

/-! ### 3. Finite subcomodule filtrations and 2-element monoid-with-zero witness -/

section Filtration

variable {R : Type u} {A : Type v} {H : Type w} [CommSemiring R] [Semiring A] [Bialgebra R A]
  [Semiring H] [Bialgebra R H] (mp : Bialgebra.MatchedPair R A H)

/-- The $R$-submodule of `BicrossedProduct mp` formed by the image of `M₀ ⊗[R] N` under
`toTensorLinearEquiv.symm`. -/
noncomputable def bowtieSubmodule (M₀ : Submodule R A) (N : Submodule R H) :
    Submodule R (Bialgebra.BicrossedProduct mp) :=
  LinearMap.range
    ((Bialgebra.BicrossedProduct.toTensorLinearEquiv mp).symm.toLinearMap ∘ₗ
      _root_.TensorProduct.map M₀.subtype N.subtype)

/-- Unfolding equation for `bowtieSubmodule`. -/
theorem bowtieSubmodule_def (M₀ : Submodule R A) (N : Submodule R H) :
    bowtieSubmodule mp M₀ N =
      LinearMap.range
        ((Bialgebra.BicrossedProduct.toTensorLinearEquiv mp).symm.toLinearMap ∘ₗ
          _root_.TensorProduct.map M₀.subtype N.subtype) := by
  rfl

/-- Every pure tensor `a ⋈ u` with `a ∈ M₀` and `u ∈ N` belongs to `bowtieSubmodule mp M₀ N`. -/
theorem bowtie_mem_bowtieSubmodule {M₀ : Submodule R A} {N : Submodule R H}
    {a : A} (ha : a ∈ M₀) {u : H} (hu : u ∈ N) :
    Bialgebra.BicrossedProduct.bowtie (mp := mp) a u ∈ bowtieSubmodule mp M₀ N := by
  exact ⟨⟨a, ha⟩ ⊗ₜ[R] ⟨u, hu⟩, rfl⟩

/-- `bowtieSubmodule mp M₀ N` is the $R$-span of pure tensors `bowtie a u` with `a ∈ M₀` and
`u ∈ N`. -/
theorem bowtieSubmodule_eq_span (M₀ : Submodule R A) (N : Submodule R H) :
    bowtieSubmodule mp M₀ N =
      Submodule.span R
        {z : Bialgebra.BicrossedProduct mp |
          ∃ a ∈ M₀, ∃ u ∈ N, z = Bialgebra.BicrossedProduct.bowtie a u} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro z ⟨w, rfl⟩
    induction w using _root_.TensorProduct.inductionOn with
    | tmul a u =>
      exact Submodule.subset_span ⟨a.1, a.2, u.1, u.2, rfl⟩
    | add x y hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
  · rintro z ⟨a, ha, u, hu, rfl⟩
    exact bowtie_mem_bowtieSubmodule mp ha hu

/-- Monotonicity of `bowtieSubmodule` in both arguments. -/
theorem bowtieSubmodule_mono {M₀ M₁ : Submodule R A} {N₀ N₁ : Submodule R H}
    (hM : M₀ ≤ M₁) (hN : N₀ ≤ N₁) :
    bowtieSubmodule mp M₀ N₀ ≤ bowtieSubmodule mp M₁ N₁ := by
  rw [bowtieSubmodule_eq_span, bowtieSubmodule_eq_span]
  refine Submodule.span_mono ?_
  rintro z ⟨a, ha, u, hu, rfl⟩
  exact ⟨a, hM ha, u, hN hu, rfl⟩

/-- Left counit retraction sends `bowtieSubmodule mp M₀ N` into `M₀`. -/
theorem counitRetractLeft_mem_of_mem_bowtieSubmodule {M₀ : Submodule R A} {N : Submodule R H}
    {z : Bialgebra.BicrossedProduct mp} (hz : z ∈ bowtieSubmodule mp M₀ N) :
    Bialgebra.BicrossedProduct.counitRetractLeft mp z ∈ M₀ := by
  rcases hz with ⟨w, rfl⟩
  induction w using _root_.TensorProduct.inductionOn with
  | tmul a u =>
    change Bialgebra.BicrossedProduct.counitRetractLeft mp
      (Bialgebra.BicrossedProduct.bowtie a.1 u.1) ∈ M₀
    rw [Bialgebra.BicrossedProduct.counitRetractLeft_bowtie]
    exact M₀.smul_mem _ a.2
  | add x y hx hy =>
    rw [map_add, map_add]
    exact M₀.add_mem hx hy

/-- Right counit retraction sends `bowtieSubmodule mp M₀ N` into `N`. -/
theorem counitRetractRight_mem_of_mem_bowtieSubmodule {M₀ : Submodule R A} {N : Submodule R H}
    {z : Bialgebra.BicrossedProduct mp} (hz : z ∈ bowtieSubmodule mp M₀ N) :
    Bialgebra.BicrossedProduct.counitRetractRight mp z ∈ N := by
  rcases hz with ⟨w, rfl⟩
  induction w using _root_.TensorProduct.inductionOn with
  | tmul a u =>
    change Bialgebra.BicrossedProduct.counitRetractRight mp
      (Bialgebra.BicrossedProduct.bowtie a.1 u.1) ∈ N
    rw [Bialgebra.BicrossedProduct.counitRetractRight_bowtie]
    exact N.smul_mem _ u.2
  | add x y hx hy =>
    rw [map_add, map_add]
    exact N.add_mem hx hy

/-- If `M₀` and `N` are finitely generated $R$-modules, then `bowtieSubmodule mp M₀ N` is
finitely generated as an $R$-module. -/
theorem bowtieSubmodule_finite (M₀ : Submodule R A) (N : Submodule R H)
    [Module.Finite R M₀] [Module.Finite R N] :
    Module.Finite R (bowtieSubmodule mp M₀ N) := by
  classical
  obtain ⟨s, hs⟩ := ‹Module.Finite R M₀›.fg_top
  obtain ⟨t, ht⟩ := ‹Module.Finite R N›.fg_top
  let gens : Finset (Bialgebra.BicrossedProduct mp) :=
    (s.image Subtype.val ×ˢ t.image Subtype.val).image
      fun p : A × H ↦ Bialgebra.BicrossedProduct.bowtie (mp := mp) p.1 p.2
  have hgen : bowtieSubmodule mp M₀ N ≤ Submodule.span R (gens : Set _) := by
    rintro z ⟨w, rfl⟩
    induction w using _root_.TensorProduct.inductionOn with
    | tmul a u =>
      have ha : a ∈ Submodule.span R (s : Set M₀) := hs ▸ Submodule.mem_top
      have hu : u ∈ Submodule.span R (t : Set N) := ht ▸ Submodule.mem_top
      refine Submodule.span_induction
        (p := fun a _ ↦ Bialgebra.BicrossedProduct.bowtie (mp := mp) a.1 u.1 ∈
          Submodule.span R (gens : Set _)) ?_ ?_ ?_ ?_ ha
      · intro a₀ ha₀
        refine Submodule.span_induction
          (p := fun u _ ↦ Bialgebra.BicrossedProduct.bowtie (mp := mp) a₀.1 u.1 ∈
            Submodule.span R (gens : Set _)) ?_ ?_ ?_ ?_ hu
        · intro u₀ hu₀
          apply Submodule.subset_span
          rw [Finset.mem_coe]
          refine Finset.mem_image.mpr ⟨(a₀.1, u₀.1), ?_, rfl⟩
          exact Finset.mem_product.mpr
            ⟨Finset.mem_image_of_mem _ ha₀, Finset.mem_image_of_mem _ hu₀⟩
        · simp
        · intro u₁ u₂ _ _ hu₁ hu₂
          simpa only [Submodule.coe_add, Bialgebra.BicrossedProduct.bowtie_add] using
            Submodule.add_mem _ hu₁ hu₂
        · intro r u₁ _ hu₁
          simpa only [SetLike.val_smul, Bialgebra.BicrossedProduct.bowtie_smul,
            ← Bialgebra.BicrossedProduct.smul_bowtie] using Submodule.smul_mem _ r hu₁
      · simp
      · intro a₁ a₂ _ _ ha₁ ha₂
        simpa only [Submodule.coe_add, Bialgebra.BicrossedProduct.add_bowtie] using
          Submodule.add_mem _ ha₁ ha₂
      · intro r a₁ _ ha₁
        simpa only [SetLike.val_smul, ← Bialgebra.BicrossedProduct.smul_bowtie] using
          Submodule.smul_mem _ r ha₁
    | add x y hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
  have hle : Submodule.span R (gens : Set _) ≤ bowtieSubmodule mp M₀ N := by
    refine Submodule.span_le.mpr ?_
    rintro z hz
    rw [Finset.mem_coe] at hz
    rcases Finset.mem_image.mp hz with ⟨⟨a, u⟩, hau, rfl⟩
    rcases Finset.mem_product.mp hau with ⟨ha, hu⟩
    rcases Finset.mem_image.mp ha with ⟨a', _, rfl⟩
    rcases Finset.mem_image.mp hu with ⟨u', _, rfl⟩
    exact bowtie_mem_bowtieSubmodule mp a'.2 u'.2
  have heq := le_antisymm hgen hle
  rw [heq]
  exact Module.Finite.span_of_finite R gens.finite_toSet

/-- Given a submodule `M₀` of `A` and a subcomodule `N` of the regular right `H`-comodule `H`,
`bowtieSubmodule mp M₀ N.toSubmodule` is a right `H`-subcomodule of `BicrossedProduct mp` under
`bicrossedComodule mp`. -/
noncomputable def bowtieSubcomodule (M₀ : Submodule R A) (N : TauCeti.Subcomodule R H H) :
    let : TauCeti.Comodule R H (Bialgebra.BicrossedProduct mp) := bicrossedComodule mp
    TauCeti.Subcomodule R H (Bialgebra.BicrossedProduct mp) := by
  let : TauCeti.Comodule R H (Bialgebra.BicrossedProduct mp) := bicrossedComodule mp
  refine TauCeti.Subcomodule.ofSubmodule (bowtieSubmodule mp M₀ N.toSubmodule) ?_
  rintro z hz
  rcases hz with ⟨w, rfl⟩
  induction w using _root_.TensorProduct.inductionOn with
  | tmul a u =>
    change bicrossedTensorCoaction mp (Bialgebra.BicrossedProduct.bowtie a.1 u.1) ∈ _
    rw [bicrossedProduct_bowtie_tensorCoaction_simp]
    have hu : Coalgebra.comul (R := R) u.1 ∈
        LinearMap.range (_root_.TensorProduct.map N.carrier.subtype (LinearMap.id : H →ₗ[R] H)) :=
      N.coact_mem u.2
    rcases hu with ⟨t, ht⟩
    rw [← ht]
    clear ht
    induction t using _root_.TensorProduct.inductionOn with
    | tmul v h =>
      rw [_root_.TensorProduct.map_tmul, Submodule.coe_subtype, LinearMap.id_apply,
        LinearMap.rTensor_tmul, bowtieRightLinear_apply]
      refine ⟨⟨Bialgebra.BicrossedProduct.bowtie a.1 v.1,
        bowtie_mem_bowtieSubmodule mp a.2 v.2⟩ ⊗ₜ[R] h, ?_⟩
      rfl
    | add t₁ t₂ ht₁ ht₂ =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ ht₁ ht₂
  | add x y hx hy =>
    rw [map_add, map_add]
    exact Submodule.add_mem _ hx hy

/-- The underlying submodule of `bowtieSubcomodule mp M₀ N` is
`bowtieSubmodule mp M₀ N.toSubmodule`. -/
@[simp]
theorem bowtieSubcomodule_toSubmodule (M₀ : Submodule R A) (N : TauCeti.Subcomodule R H H) :
    let : TauCeti.Comodule R H (Bialgebra.BicrossedProduct mp) := bicrossedComodule mp
    (bowtieSubcomodule mp M₀ N).toSubmodule = bowtieSubmodule mp M₀ N.toSubmodule := by
  rfl

/-- Pure tensors `a ⋈ u` with `a ∈ M₀` and `u ∈ N` lie in `bowtieSubcomodule mp M₀ N`. -/
theorem bowtie_mem_bowtieSubcomodule {M₀ : Submodule R A} {N : TauCeti.Subcomodule R H H}
    {a : A} (ha : a ∈ M₀) {u : H} (hu : u ∈ N) :
    let : TauCeti.Comodule R H (Bialgebra.BicrossedProduct mp) := bicrossedComodule mp
    Bialgebra.BicrossedProduct.bowtie (mp := mp) a u ∈ bowtieSubcomodule mp M₀ N := by
  exact bowtie_mem_bowtieSubmodule mp ha hu

/-- Monotonicity of `bowtieSubcomodule` in both arguments. -/
theorem bowtieSubcomodule_mono {M₀ M₁ : Submodule R A} {N₀ N₁ : TauCeti.Subcomodule R H H}
    (hM : M₀ ≤ M₁) (hN : N₀ ≤ N₁) :
    let : TauCeti.Comodule R H (Bialgebra.BicrossedProduct mp) := bicrossedComodule mp
    bowtieSubcomodule mp M₀ N₀ ≤ bowtieSubcomodule mp M₁ N₁ := by
  exact bowtieSubmodule_mono mp hM hN

/-- When `M₀` and `N.toSubmodule` are finitely generated $R$-modules, `bowtieSubcomodule mp M₀ N`
belongs to `TauCeti.Subcomodule.finiteSubcomodules`. -/
theorem bowtieSubcomodule_finite (M₀ : Submodule R A) (N : TauCeti.Subcomodule R H H)
    [Module.Finite R M₀] [Module.Finite R N.toSubmodule] :
    let : TauCeti.Comodule R H (Bialgebra.BicrossedProduct mp) := bicrossedComodule mp
    bowtieSubcomodule mp M₀ N ∈
      TauCeti.Subcomodule.finiteSubcomodules (R := R) (C := H)
        (M := Bialgebra.BicrossedProduct mp) := by
  intro _
  rw [TauCeti.Subcomodule.mem_finiteSubcomodules, bowtieSubcomodule_toSubmodule]
  exact bowtieSubmodule_finite mp M₀ N.toSubmodule

/-- When `H` is $R$-projective, every pure tensor `a ⋈ u` belongs to a finite subcomodule of the
form `bowtieSubcomodule mp (Submodule.span R {a}) N`. -/
theorem exists_bowtieSubcomodule_finite_mem [Module.Projective R H] (a : A) (u : H) :
    let : TauCeti.Comodule R H (Bialgebra.BicrossedProduct mp) := bicrossedComodule mp
    ∃ N : TauCeti.Subcomodule R H H,
      Module.Finite R N.toSubmodule ∧
      bowtieSubcomodule mp (Submodule.span R {a}) N ∈
        TauCeti.Subcomodule.finiteSubcomodules (R := R) (C := H)
          (M := Bialgebra.BicrossedProduct mp) ∧
      Bialgebra.BicrossedProduct.bowtie (mp := mp) a u ∈
        bowtieSubcomodule mp (Submodule.span R {a}) N := by
  intro _
  obtain ⟨N, hNfin, huN⟩ :=
    TauCeti.Subcomodule.exists_finite_subcomodule_mem (R := R) (C := H) (M := H) u
  have hMfin : Module.Finite R (Submodule.span R ({a} : Set A)) :=
    Module.Finite.span_of_finite R (Set.finite_singleton a)
  exact ⟨N, hNfin, bowtieSubcomodule_finite mp (Submodule.span R {a}) N,
    bowtie_mem_bowtieSubcomodule mp (Submodule.subset_span rfl) huN⟩

/-- **Local finiteness of bicrossed products**: when `H` is projective over `R`, the supremum of
all finite $H$-subcomodules of `BicrossedProduct mp` (under `bicrossedComodule mp`) is `⊤`,
witnessed by covering every pure tensor `a ⋈ u` with a finite `bowtieSubcomodule`. -/
theorem bicrossedProduct_sSup_finiteSubcomodules_eq_top [Module.Projective R H] :
    let : TauCeti.Comodule R H (Bialgebra.BicrossedProduct mp) := bicrossedComodule mp
    sSup (TauCeti.Subcomodule.finiteSubcomodules (R := R) (C := H)
      (M := Bialgebra.BicrossedProduct mp)) = ⊤ := by
  intro _
  refine top_unique fun z hz ↦ ?_
  clear hz
  induction z using Bialgebra.BicrossedProduct.inductionOn with
  | hbowtie a u =>
    obtain ⟨N, _, hfin, hmem⟩ := exists_bowtieSubcomodule_finite_mem mp a u
    exact le_sSup hfin hmem
  | hadd x y hx hy =>
    exact add_mem hx hy

end Filtration

/-! ### 4. Two-element monoid-with-zero noncommutative witness -/

section TwoElemWitness

private def constOneEnd : Monoid.End (Multiplicative (ZMod 2)) where
  toFun := fun _ ↦ 1
  map_one' := rfl
  map_mul' := fun _ _ ↦ (mul_one 1).symm

/-- Monoid homomorphism action `WithZero Unit →* Monoid.End (Multiplicative (ZMod 2))` sending
the adjoined zero `0` to the constant-`1` endomorphism and `1` to the identity. -/
def twoElemZeroAction : WithZero Unit →* Monoid.End (Multiplicative (ZMod 2)) where
  toFun := WithZero.recZeroCoe constOneEnd (fun _ ↦ MonoidHom.id (Multiplicative (ZMod 2)))
  map_one' := rfl
  map_mul' x y := by
    cases x using WithZero.cases_on with
    | zero =>
      cases y using WithZero.cases_on with
      | zero => rfl
      | coe _ =>
        ext m
        rfl
    | coe _ =>
      cases y using WithZero.cases_on with
      | zero =>
        ext m
        rfl
      | coe _ => rfl

/-- Evaluation of `twoElemZeroAction` at `0 : WithZero Unit` is constant `1`. -/
@[simp]
theorem twoElemZeroAction_zero (m : Multiplicative (ZMod 2)) :
    twoElemZeroAction (0 : WithZero Unit) m = 1 := by
  rfl

/-- Evaluation of `twoElemZeroAction` at `1 : WithZero Unit` is the identity. -/
theorem twoElemZeroAction_one (m : Multiplicative (ZMod 2)) :
    twoElemZeroAction (1 : WithZero Unit) m = m := by
  rfl

variable (R : Type u) [CommSemiring R]

/-- Semidirect matched pair on `(R[Z/2Z], R[{0, 1}])` induced by `twoElemZeroAction`. -/
noncomputable def twoElemMatchedPair :
    Bialgebra.MatchedPair R (MonoidAlgebra R (Multiplicative (ZMod 2)))
      (MonoidAlgebra R (WithZero Unit)) :=
  Bialgebra.MatchedPair.ofMonoidHomAction twoElemZeroAction

/-- Left action of `twoElemMatchedPair R` on basis singletons. -/
@[simp]
theorem twoElemMatchedPair_leftAct_single (n : WithZero Unit) (c : R)
    (m : Multiplicative (ZMod 2)) (d : R) :
    (twoElemMatchedPair R).leftAct (MonoidAlgebra.single n c) (MonoidAlgebra.single m d) =
      (c * d) • MonoidAlgebra.single (twoElemZeroAction n m) (1 : R) := by
  exact Bialgebra.MatchedPair.ofMonoidHomAction_leftAct_single twoElemZeroAction n c m d

/-- The right action of `twoElemMatchedPair R` is trivial (`ε(a) • u`). -/
@[simp]
theorem twoElemMatchedPair_rightAct (u : MonoidAlgebra R (WithZero Unit))
    (a : MonoidAlgebra R (Multiplicative (ZMod 2))) :
    (twoElemMatchedPair R).rightAct u a = Coalgebra.counit (R := R) a • u := by
  exact Bialgebra.MatchedPair.ofMonoidHomAction_rightAct twoElemZeroAction u a

/-- `bicrossedTensorCoaction (twoElemMatchedPair R)` is a global right coaction. -/
theorem isGlobalCoaction_bicrossedTensorCoaction_twoElemMatchedPair :
    Bialgebra.IsGlobalCoaction (bicrossedTensorCoaction (twoElemMatchedPair R)) := by
  exact isGlobalCoaction_bicrossedTensorCoaction_of_trivialRight _ fun u a ↦
    twoElemMatchedPair_rightAct R u a

private noncomputable def single_one_repr_witness {S M : Type*} [CommSemiring S]
    (m : M) : Coalgebra.Repr S (MonoidAlgebra.single m (1 : S)) Unit :=
  ⟨{()}, fun _ ↦ MonoidAlgebra.single m 1, fun _ ↦ MonoidAlgebra.single m 1, by simp⟩

private lemma single_span_subcomodule {S M : Type*} [CommRing S] (m : M) :
    let : TauCeti.Comodule S (MonoidAlgebra S M) (MonoidAlgebra S M) :=
      TauCeti.Comodule.instSelf S (MonoidAlgebra S M)
    ∀ ⦃x : MonoidAlgebra S M⦄, x ∈ Submodule.span S ({MonoidAlgebra.single m (1 : S)} :
        Set (MonoidAlgebra S M)) →
      Coalgebra.comul (R := S) x ∈
        LinearMap.range (_root_.TensorProduct.map
          (Submodule.span S ({MonoidAlgebra.single m (1 : S)} :
            Set (MonoidAlgebra S M))).subtype
          (LinearMap.id : MonoidAlgebra S M →ₗ[S] MonoidAlgebra S M)) := by
  intro _ x hx
  refine Submodule.span_induction (p := fun y _ ↦ Coalgebra.comul (R := S) y ∈ _)
    ?_ (by simp) ?_ ?_ hx
  · rintro _ rfl
    refine ⟨⟨MonoidAlgebra.single m 1, Submodule.subset_span rfl⟩ ⊗ₜ[S]
      MonoidAlgebra.single m 1, ?_⟩
    rw [_root_.TensorProduct.map_tmul, Submodule.coe_subtype, LinearMap.id_apply,
      MonoidAlgebra.comul_single, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
      _root_.TensorProduct.map_tmul, MonoidAlgebra.lsingle_apply]
  · intro y₁ y₂ _ _ hy₁ hy₂
    rw [map_add]
    exact Submodule.add_mem _ hy₁ hy₂
  · intro r y _ hy
    rw [map_smul]
    exact Submodule.smul_mem _ r hy

-- Noncommutative coinvariant and finite-filtration witness on the 2-element monoid-with-zero
-- bicrossed product `BicrossedProduct (twoElemMatchedPair ℚ)`:
-- 1. `BicrossedProduct (twoElemMatchedPair ℚ)` is noncommutative (`y₀ * x_σ ≠ x_σ * y₀`).
-- 2. `bicrossedTensorCoaction (twoElemMatchedPair ℚ)` is a global right coaction.
-- 3. `x_σ = single σ 1 ⋈ 1` belongs to `coinvariantSubring`, yet
--    `x_σ ∉ Set.range (algebraMap ℚ _)`.
-- 4. `y₀ = 1 ⋈ single 0 1` does not belong to `coinvariantSubring`
--    (so `coinvariantSubring ≠ ⊤`).
-- 5. Explicit 3-step strict filtration `F₀ < F₁ < F₂` by finite `bowtieSubcomodule`s.
example :
    let mp := twoElemMatchedPair ℚ
    let σ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
    let x_σ : Bialgebra.BicrossedProduct mp :=
      Bialgebra.BicrossedProduct.bowtie (MonoidAlgebra.single σ (1 : ℚ)) 1
    let y₀ : Bialgebra.BicrossedProduct mp :=
      Bialgebra.BicrossedProduct.bowtie 1 (MonoidAlgebra.single (0 : WithZero Unit) (1 : ℚ))
    let hglob : Bialgebra.IsGlobalCoaction (bicrossedTensorCoaction mp) :=
      isGlobalCoaction_bicrossedTensorCoaction_twoElemMatchedPair ℚ
    let : TauCeti.Comodule ℚ (MonoidAlgebra ℚ (WithZero Unit))
        (Bialgebra.BicrossedProduct mp) :=
      bicrossedComodule mp
    y₀ * x_σ ≠ x_σ * y₀ ∧
    x_σ ∈ coinvariantSubring hglob ∧
    (¬ ∃ r : ℚ, algebraMap ℚ (Bialgebra.BicrossedProduct mp) r = x_σ) ∧
    y₀ ∉ coinvariantSubring hglob ∧
    coinvariantSubring hglob ≠ ⊤ ∧
    ∃ (F₀ F₁ F₂ : TauCeti.Subcomodule ℚ (MonoidAlgebra ℚ (WithZero Unit))
        (Bialgebra.BicrossedProduct mp)),
      F₀ ∈ TauCeti.Subcomodule.finiteSubcomodules ∧
      F₁ ∈ TauCeti.Subcomodule.finiteSubcomodules ∧
      F₂ ∈ TauCeti.Subcomodule.finiteSubcomodules ∧
      F₀ < F₁ ∧ F₁ < F₂ ∧ (1 : Bialgebra.BicrossedProduct mp) ∈ F₀ ∧
      x_σ ∈ F₁ ∧ y₀ ∈ F₂ := by
  intro mp σ x_σ y₀ hglob _
  have hσ_ne : (1 : Multiplicative (ZMod 2)) ≠ σ := fun heq ↦ by
    have h0 : (0 : ZMod 2) = 1 := by simpa [σ] using congrArg Multiplicative.toAdd heq
    exact absurd h0 (by decide)
  have h0_ne : (0 : WithZero Unit) ≠ 1 := WithZero.zero_ne_coe
  let bA := MonoidAlgebra.basis (Multiplicative (ZMod 2)) ℚ
  let bH := MonoidAlgebra.basis (WithZero Unit) ℚ
  have hbA : ∀ g₁ g₂ : Multiplicative (ZMod 2),
      bA.coord g₁ (MonoidAlgebra.single g₂ (1 : ℚ)) = if g₂ = g₁ then 1 else 0 := fun g₁ g₂ ↦ by
    rw [← MonoidAlgebra.basis_apply (R := Multiplicative (ZMod 2)) (k := ℚ) g₂,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  have hbH : ∀ g₁ g₂ : WithZero Unit,
      bH.coord g₁ (MonoidAlgebra.single g₂ (1 : ℚ)) = if g₂ = g₁ then 1 else 0 := fun g₁ g₂ ↦ by
    rw [← MonoidAlgebra.basis_apply (R := WithZero Unit) (k := ℚ) g₂,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  have hbA_eq : bA.coord σ (MonoidAlgebra.single σ (1 : ℚ)) = 1 := by
    simp [hbA]
  have hbA_one : bA.coord σ (1 : MonoidAlgebra ℚ (Multiplicative (ZMod 2))) = 0 := by
    rw [MonoidAlgebra.one_def, hbA]
    split_ifs with h
    · exact absurd h hσ_ne
    · rfl
  have hbH_eq : bH.coord (0 : WithZero Unit) (MonoidAlgebra.single (0 : WithZero Unit) (1 : ℚ)) =
      1 := by
    simp [hbH]
  have hbH_one : bH.coord (0 : WithZero Unit) (1 : MonoidAlgebra ℚ (WithZero Unit)) = 0 := by
    rw [MonoidAlgebra.one_def, hbH]
    split_ifs with h
    · exact absurd h h0_ne.symm
    · rfl
  have hyx : y₀ * x_σ = y₀ := by
    change Bialgebra.BicrossedProduct.bowtie (mp := mp) 1
        (MonoidAlgebra.single (0 : WithZero Unit) (1 : ℚ)) *
      Bialgebra.BicrossedProduct.bowtie (MonoidAlgebra.single σ (1 : ℚ)) 1 = y₀
    rw [Bialgebra.BicrossedProduct.bowtie_mul_bowtie 1 (MonoidAlgebra.single σ 1)
      (single_one_repr_witness 0) (single_one_repr_witness σ) 1]
    simp only [single_one_repr_witness, Finset.sum_singleton, mul_one, mp,
      twoElemMatchedPair_leftAct_single, twoElemMatchedPair_rightAct, twoElemZeroAction_zero,
      MonoidAlgebra.counit_single, Bialgebra.counit_one, one_smul, ← MonoidAlgebra.one_def]
    rfl
  have hxy : x_σ * y₀ =
      Bialgebra.BicrossedProduct.bowtie (mp := mp) (MonoidAlgebra.single σ (1 : ℚ))
        (MonoidAlgebra.single (0 : WithZero Unit) (1 : ℚ)) := by
    change Bialgebra.BicrossedProduct.bowtie (mp := mp) (MonoidAlgebra.single σ (1 : ℚ)) 1 *
      Bialgebra.BicrossedProduct.bowtie 1 (MonoidAlgebra.single (0 : WithZero Unit) (1 : ℚ)) = _
    rw [Bialgebra.BicrossedProduct.bowtie_one_mul_bowtie, mul_one]
  have hnoncomm : y₀ * x_σ ≠ x_σ * y₀ := by
    rw [hyx, hxy]
    intro heq
    have hL := congrArg (Bialgebra.BicrossedProduct.counitRetractLeft mp) heq
    simp only [Bialgebra.BicrossedProduct.counitRetractLeft_bowtie,
      MonoidAlgebra.counit_single, Bialgebra.counit_one, one_smul, y₀] at hL
    have hev := congrArg (bA.coord σ) hL
    rw [hbA_one, hbA_eq] at hev
    norm_num at hev
  have hx_mem : x_σ ∈ coinvariantSubring hglob := by
    rw [mem_coinvariantSubring]
    exact bicrossedTensorCoaction_bowtie_one mp (MonoidAlgebra.single σ 1)
  have hx_not_scalar : ¬ ∃ r : ℚ, algebraMap ℚ (Bialgebra.BicrossedProduct mp) r = x_σ := by
    rintro ⟨r, hr⟩
    have hL := congrArg (Bialgebra.BicrossedProduct.counitRetractLeft mp) hr
    simp only [Bialgebra.BicrossedProduct.algebraMap_apply,
      Bialgebra.BicrossedProduct.counitRetractLeft_bowtie, Bialgebra.counit_one, one_smul,
      x_σ] at hL
    have hev := congrArg (bA.coord σ) hL
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hbA_one, smul_zero, hbA_eq] at hev
    norm_num at hev
  have hy_not_mem : y₀ ∉ coinvariantSubring hglob := by
    intro hy
    rw [mem_coinvariantSubring] at hy
    have hcom : bicrossedTensorCoaction mp y₀ =
        y₀ ⊗ₜ[ℚ] MonoidAlgebra.single (0 : WithZero Unit) (1 : ℚ) := by
      change bicrossedTensorCoaction mp (Bialgebra.BicrossedProduct.bowtie 1
        (MonoidAlgebra.single (0 : WithZero Unit) 1)) = _
      rw [bicrossedProduct_bowtie_tensorCoaction_simp, MonoidAlgebra.comul_single,
        Bialgebra.comul_one, Algebra.TensorProduct.one_def, _root_.TensorProduct.map_tmul,
        MonoidAlgebra.lsingle_apply, LinearMap.rTensor_tmul, bowtieRightLinear_apply]
    have heq := hcom.symm.trans hy
    have hcoord := congrArg (LinearMap.tensorComponent (bH.coord (0 : WithZero Unit))) heq
    rw [LinearMap.tensorComponent_tmul, LinearMap.tensorComponent_tmul] at hcoord
    rw [hbH_eq, hbH_one, one_smul, zero_smul] at hcoord
    have hc := congrArg (Coalgebra.counit (R := ℚ)) hcoord
    simp only [y₀, Bialgebra.BicrossedProduct.counit_bowtie, Bialgebra.counit_one,
      MonoidAlgebra.counit_single, mul_one, map_zero] at hc
    norm_num at hc
  have hne_top : coinvariantSubring hglob ≠ ⊤ := fun htop ↦
    hy_not_mem (htop.symm ▸ Subring.mem_top y₀)
  refine ⟨hnoncomm, hx_mem, hx_not_scalar, hy_not_mem, hne_top, ?_⟩
  let A := MonoidAlgebra ℚ (Multiplicative (ZMod 2))
  let H := MonoidAlgebra ℚ (WithZero Unit)
  let M₀ : Submodule ℚ A := Submodule.span ℚ ({(1 : A)} : Set A)
  let M₁ : Submodule ℚ A := Submodule.span ℚ ({(1 : A), MonoidAlgebra.single σ (1 : ℚ)} : Set A)
  let : TauCeti.Comodule ℚ H H := TauCeti.Comodule.instSelf ℚ H
  let N₁ : TauCeti.Subcomodule ℚ H H :=
    TauCeti.Subcomodule.ofSubmodule (Submodule.span ℚ ({(1 : H)} : Set H)) (fun m hm ↦ by
      change Coalgebra.comul (R := ℚ) m ∈
        LinearMap.range (_root_.TensorProduct.map
          (Submodule.span ℚ ({(1 : H)} : Set H)).subtype
          (LinearMap.id : H →ₗ[ℚ] H))
      have hm' : m ∈ Submodule.span ℚ
          ({MonoidAlgebra.single (1 : WithZero Unit) (1 : ℚ)} : Set H) := by
        simpa only [← MonoidAlgebra.one_def] using hm
      have hsub := single_span_subcomodule (S := ℚ) (1 : WithZero Unit) hm'
      simpa only [← MonoidAlgebra.one_def] using hsub)
  let N₀ : TauCeti.Subcomodule ℚ H H :=
    TauCeti.Subcomodule.ofSubmodule
      (Submodule.span ℚ ({MonoidAlgebra.single (0 : WithZero Unit) (1 : ℚ)} : Set H))
      (fun m hm ↦ single_span_subcomodule (S := ℚ) (0 : WithZero Unit) hm)
  let F₀ := bowtieSubcomodule mp M₀ N₁
  let F₁ := bowtieSubcomodule mp M₁ N₁
  let F₂ := bowtieSubcomodule mp M₁ (N₁ ⊔ N₀)
  have hM₀fin : Module.Finite ℚ M₀ := Module.Finite.span_of_finite ℚ (Set.finite_singleton _)
  have hM₁fin : Module.Finite ℚ M₁ :=
    Module.Finite.span_of_finite ℚ ((Set.finite_singleton _).insert _)
  have hN₁fin : Module.Finite ℚ N₁.toSubmodule :=
    Module.Finite.span_of_finite ℚ (Set.finite_singleton _)
  have hN₀fin : Module.Finite ℚ N₀.toSubmodule :=
    Module.Finite.span_of_finite ℚ (Set.finite_singleton _)
  have hN₁₀fin : Module.Finite ℚ (N₁ ⊔ N₀).toSubmodule :=
    TauCeti.Subcomodule.sup_finite N₁ N₀
  have hx_F₁ : x_σ ∈ F₁ :=
    bowtie_mem_bowtieSubcomodule mp
      (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)) (Submodule.subset_span rfl)
  have hx_nF₀ : x_σ ∉ F₀ := by
    intro hmem
    have hL := counitRetractLeft_mem_of_mem_bowtieSubmodule mp hmem
    have hLx : Bialgebra.BicrossedProduct.counitRetractLeft mp x_σ =
        MonoidAlgebra.single σ (1 : ℚ) := by
      simp [x_σ]
    rw [hLx, Submodule.mem_span_singleton] at hL
    rcases hL with ⟨r, hr⟩
    have hev := congrArg (bA.coord σ) hr
    rw [map_smul, hbA_one, smul_zero, hbA_eq] at hev
    norm_num at hev
  have hy_F₂ : y₀ ∈ F₂ :=
    bowtie_mem_bowtieSubcomodule mp
      (Submodule.subset_span (Set.mem_insert _ _))
      (TauCeti.Subcomodule.mem_sup.mpr ⟨0, zero_mem _,
        MonoidAlgebra.single (0 : WithZero Unit) 1, Submodule.subset_span rfl, zero_add _⟩)
  have hy_nF₁ : y₀ ∉ F₁ := by
    intro hmem
    have hR := counitRetractRight_mem_of_mem_bowtieSubmodule mp hmem
    have hRy : Bialgebra.BicrossedProduct.counitRetractRight mp y₀ =
        MonoidAlgebra.single (0 : WithZero Unit) (1 : ℚ) := by
      simp [y₀]
    rw [hRy] at hR
    change MonoidAlgebra.single (0 : WithZero Unit) (1 : ℚ) ∈
      Submodule.span ℚ ({(1 : H)} : Set H) at hR
    rw [Submodule.mem_span_singleton] at hR
    rcases hR with ⟨r, hr⟩
    have hev := congrArg (bH.coord (0 : WithZero Unit)) hr
    rw [map_smul, hbH_one, smul_zero, hbH_eq] at hev
    norm_num at hev
  have hF₀₁ : F₀ < F₁ :=
    lt_of_le_of_ne
      (bowtieSubcomodule_mono mp (Submodule.span_mono (Set.singleton_subset_iff.mpr
        (Set.mem_insert _ _))) le_rfl)
      fun heq ↦ hx_nF₀ (heq ▸ hx_F₁)
  have hF₁₂ : F₁ < F₂ :=
    lt_of_le_of_ne (bowtieSubcomodule_mono mp le_rfl le_sup_left) fun heq ↦ hy_nF₁ (heq ▸ hy_F₂)
  have hone_F₀ : (1 : Bialgebra.BicrossedProduct mp) ∈ F₀ := by
    rw [Bialgebra.BicrossedProduct.one_def]
    exact bowtie_mem_bowtieSubcomodule mp (Submodule.subset_span rfl) (Submodule.subset_span rfl)
  exact ⟨F₀, F₁, F₂, bowtieSubcomodule_finite mp M₀ N₁, bowtieSubcomodule_finite mp M₁ N₁,
    bowtieSubcomodule_finite mp M₁ (N₁ ⊔ N₀), hF₀₁, hF₁₂, hone_F₀, hx_F₁, hy_F₂⟩

end TwoElemWitness

end PaperLib.Algebra.SubcomodBicrossedInterop
