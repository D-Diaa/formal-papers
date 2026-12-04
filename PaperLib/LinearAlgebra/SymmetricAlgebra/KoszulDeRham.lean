/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.ExteriorAlgebra.BaseChange
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Derivation.Basic
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Functoriality
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Homogeneous

import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorAlgebra.AlgebraMapInv
import TauCeti.LinearAlgebra.ExteriorAlgebra.BaseChange
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.TensorProduct.Submodule

/-!
# Basis-Free Symmetric–Exterior Koszul–de Rham Complex and Algebraic Poincaré Lemma

For any module `M` over a commutative ring `R`, `SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M`
carries a canonical bigrading `PaperLib.SymmetricAlgebra.koszulDeRhamBidegree`, exterior parity
involution `PaperLib.SymmetricAlgebra.exteriorParityInvolution`, universal algebraic de Rham
differential `PaperLib.SymmetricAlgebra.deRhamDiff`, and `SymmetricAlgebra R M`-linear Koszul
contraction `PaperLib.SymmetricAlgebra.koszulDiff` without freeness or finiteness hypotheses on `M`.
We prove their odd graded Leibniz laws, square-zero identities, bidegree shifts, functoriality, the
Cartan homotopy formula `(d ∘ κ + κ ∘ d)(z) = (p + q) • z` on bidegree `(p, q)`, the algebraic
Poincaré lemma and Koszul exactness when `1 ≤ p + q` is invertible in `R` (in particular over
`ℚ`-algebras), and the characteristic-`2` de Rham obstruction on `ZMod 2`. All results are proved
under standard Lean axioms.

## Main definitions

- `PaperLib.SymmetricAlgebra.koszulDeRhamBidegree`: bidegree-`(p, q)` submodule of
  `SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M`.
- `PaperLib.SymmetricAlgebra.exteriorParityInvolution`: exterior grade involution `id ⊗ involute`.
- `PaperLib.SymmetricAlgebra.universalDerivation`: universal `R`-derivation
  `SymmetricAlgebra R M → SymmetricAlgebra R M ⊗[R] M`.
- `PaperLib.SymmetricAlgebra.deRhamWedge`: wedge multiplication map
  `(SymmetricAlgebra R M ⊗[R] M) ⊗[R] ExteriorAlgebra R M →ₗ[R]`
  `SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M`.
- `PaperLib.SymmetricAlgebra.deRhamDiff`: universal algebraic de Rham differential.
- `PaperLib.SymmetricAlgebra.tautologicalForm`: tautological `SymmetricAlgebra R M`-linear
  functional `SymmetricAlgebra R M ⊗[R] M →ₗ[SymmetricAlgebra R M] SymmetricAlgebra R M`.
- `PaperLib.SymmetricAlgebra.koszulDiff`: universal `SymmetricAlgebra R M`-linear Koszul
  contraction.
- `PaperLib.SymmetricAlgebra.cartanHomotopy`: total-degree Cartan homotopy operator
  `d ∘ κ + κ ∘ d`.

## Main results

- `PaperLib.SymmetricAlgebra.koszulDiff_tmul_iotaMulti`: alternating wedge deletion formula.
- `PaperLib.SymmetricAlgebra.deRhamDiff_mul`, `PaperLib.SymmetricAlgebra.koszulDiff_mul`: odd
  graded Leibniz rules with respect to `exteriorParityInvolution`.
- `PaperLib.SymmetricAlgebra.deRhamDiff_deRhamDiff`,
  `PaperLib.SymmetricAlgebra.koszulDiff_koszulDiff`: square-zero identities.
- `PaperLib.SymmetricAlgebra.deRhamDiff_map`, `PaperLib.SymmetricAlgebra.koszulDiff_map`:
  functoriality along any `R`-linear map `M →ₗ[R] N`.
- `PaperLib.SymmetricAlgebra.cartanHomotopy_mul`,
  `PaperLib.SymmetricAlgebra.cartanHomotopy_of_mem_koszulDeRhamBidegree`: derivation property and
  Cartan homotopy identity `(d ∘ κ + κ ∘ d)(z) = (p + q) • z`.
- `PaperLib.SymmetricAlgebra.deRhamDiff_eq_zero_iff_mem_range_of_isUnit`,
  `PaperLib.SymmetricAlgebra.koszulDiff_eq_zero_iff_mem_range_of_isUnit`,
  `PaperLib.SymmetricAlgebra.deRhamDiff_eq_zero_iff_mem_range_of_ratAlgebra`,
  `PaperLib.SymmetricAlgebra.koszulDiff_eq_zero_iff_mem_range_of_ratAlgebra`: basis-free algebraic
  Poincaré lemma and Koszul exactness.
- `PaperLib.SymmetricAlgebra.zmodTwo_koszulDeRham_obstruction`: characteristic-`2` de Rham
  cohomology obstruction on `ZMod 2`.

## References

- D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Springer, 1995,
  doi:10.1007/978-1-4612-5350-1.
- C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  doi:10.1017/cbo9781139644136.
- H. Cartan and S. Eilenberg, *Homological Algebra*, Princeton University Press, 1956,
  ISBN 978-0-691-04991-5.
-/

public section

open scoped TensorProduct

namespace PaperLib.SymmetricAlgebra

open _root_.SymmetricAlgebra

noncomputable section

section Defs


variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- The bidegree-`(p, q)` `R`-submodule of `SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M` spanned
by pure tensors of homogeneous symmetric degree `p` and exterior degree `q`. -/
def koszulDeRhamBidegree (p q : ℕ) :
    Submodule R (SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M) :=
  Submodule.map₂ (TensorProduct.mk R (SymmetricAlgebra R M) (ExteriorAlgebra R M))
    (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M p) (⋀[R]^q M)

/-- Explicit `Submodule.map₂` definition of `PaperLib.SymmetricAlgebra.koszulDeRhamBidegree`. -/
theorem koszulDeRhamBidegree_def (p q : ℕ) :
    koszulDeRhamBidegree R M p q =
      Submodule.map₂ (TensorProduct.mk R (SymmetricAlgebra R M) (ExteriorAlgebra R M))
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M p) (⋀[R]^q M) := by rfl

/-- The exterior parity involution `id ⊗ involute` on
`SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M`, acting by `ι_∧(m) ↦ -ι_∧(m)` on exterior terms. -/
def exteriorParityInvolution :
    (SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M) ≃ₐ[R]
      (SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M) :=
  Algebra.TensorProduct.congr AlgEquiv.refl
    (CliffordAlgebra.involuteEquiv (Q := (0 : QuadraticForm R M)))

/-- Explicit tensor-product congruence definition of
`PaperLib.SymmetricAlgebra.exteriorParityInvolution`. -/
theorem exteriorParityInvolution_def :
    exteriorParityInvolution R M = Algebra.TensorProduct.congr AlgEquiv.refl
      (CliffordAlgebra.involuteEquiv (Q := (0 : QuadraticForm R M))) := by rfl

/-- The universal `R`-derivation `SymmetricAlgebra R M → SymmetricAlgebra R M ⊗[R] M` sending
`ι R M m` to `1 ⊗ₜ m`. -/
def universalDerivation : Derivation R (SymmetricAlgebra R M) (SymmetricAlgebra R M ⊗[R] M) :=
  mkDerivation (TensorProduct.mk R (SymmetricAlgebra R M) M 1)

/-- Explicit `mkDerivation` definition of `PaperLib.SymmetricAlgebra.universalDerivation`. -/
theorem universalDerivation_def :
    universalDerivation R M =
      mkDerivation (TensorProduct.mk R (SymmetricAlgebra R M) M 1) := by rfl

/-- The `R`-linear wedge map sending `(a ⊗ₜ m) ⊗ₜ ω` to `a ⊗ₜ (ExteriorAlgebra.ι R m * ω)`. -/
def deRhamWedge :
    ((SymmetricAlgebra R M ⊗[R] M) ⊗[R] ExteriorAlgebra R M) →ₗ[R]
      (SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M) :=
  TensorProduct.map LinearMap.id
    (TensorProduct.lift (LinearMap.mul R (ExteriorAlgebra R M) ∘ₗ ExteriorAlgebra.ι R)) ∘ₗ
    (TensorProduct.assoc R (SymmetricAlgebra R M) M (ExteriorAlgebra R M)).toLinearMap

/-- Explicit composite linear-map definition of `PaperLib.SymmetricAlgebra.deRhamWedge`. -/
theorem deRhamWedge_def :
    deRhamWedge R M = TensorProduct.map LinearMap.id
      (TensorProduct.lift (LinearMap.mul R (ExteriorAlgebra R M) ∘ₗ ExteriorAlgebra.ι R)) ∘ₗ
      (TensorProduct.assoc R (SymmetricAlgebra R M) M (ExteriorAlgebra R M)).toLinearMap := by rfl

/-- The universal algebraic de Rham differential sending `f ⊗ₜ ω` to
`deRhamWedge R M (universalDerivation R M f ⊗ₜ ω)`. -/
def deRhamDiff :
    (SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M) →ₗ[R]
      (SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M) :=
  deRhamWedge R M ∘ₗ TensorProduct.map (universalDerivation R M).toLinearMap LinearMap.id

/-- Explicit composite definition of `PaperLib.SymmetricAlgebra.deRhamDiff`. -/
theorem deRhamDiff_def :
    deRhamDiff R M =
      deRhamWedge R M ∘ₗ
        TensorProduct.map (universalDerivation R M).toLinearMap LinearMap.id := by rfl

/-- The tautological `SymmetricAlgebra R M`-linear functional sending `s ⊗ₜ m` to `s * ι R M m`. -/
def tautologicalForm :
    (SymmetricAlgebra R M ⊗[R] M) →ₗ[SymmetricAlgebra R M] SymmetricAlgebra R M :=
  (SymmetricAlgebra.ι R M).liftBaseChange (SymmetricAlgebra R M)

/-- Explicit `liftBaseChange` definition of `PaperLib.SymmetricAlgebra.tautologicalForm`. -/
theorem tautologicalForm_def :
    tautologicalForm R M =
      (SymmetricAlgebra.ι R M).liftBaseChange (SymmetricAlgebra R M) := by rfl

/-- The universal `SymmetricAlgebra R M`-linear Koszul contraction conjugated across
`ExteriorAlgebra.baseChangeEquiv R M (SymmetricAlgebra R M)` from interior contraction against
`tautologicalForm R M`. -/
def koszulDiff :
    (SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M) →ₗ[SymmetricAlgebra R M]
      (SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M) :=
  (ExteriorAlgebra.baseChangeEquiv R M (SymmetricAlgebra R M)).symm.toLinearMap ∘ₗ
    CliffordAlgebra.contractLeft
      (Q := (0 : QuadraticForm (SymmetricAlgebra R M) (SymmetricAlgebra R M ⊗[R] M)))
      (tautologicalForm R M) ∘ₗ
    (ExteriorAlgebra.baseChangeEquiv R M (SymmetricAlgebra R M)).toLinearMap

/-- Explicit conjugated-contraction definition of `PaperLib.SymmetricAlgebra.koszulDiff`. -/
theorem koszulDiff_def :
    koszulDiff R M =
      (ExteriorAlgebra.baseChangeEquiv R M (SymmetricAlgebra R M)).symm.toLinearMap ∘ₗ
        CliffordAlgebra.contractLeft
          (Q := (0 : QuadraticForm (SymmetricAlgebra R M) (SymmetricAlgebra R M ⊗[R] M)))
          (tautologicalForm R M) ∘ₗ
        (ExteriorAlgebra.baseChangeEquiv R M (SymmetricAlgebra R M)).toLinearMap := by rfl

end Defs

section BasicAPI


variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Pure tensors of symmetric degree `p` and exterior degree `q` lie in bidegree `(p, q)`. -/
theorem tmul_mem_koszulDeRhamBidegree {p q : ℕ} {f : SymmetricAlgebra R M} {ω : ExteriorAlgebra R M}
    (hf : f ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule R M p) (hω : ω ∈ ⋀[R]^q M) :
    f ⊗ₜ[R] ω ∈ koszulDeRhamBidegree R M p q :=
  Submodule.apply_mem_map₂ (TensorProduct.mk R (SymmetricAlgebra R M) (ExteriorAlgebra R M)) hf hω

/-- The multiplicative identity `1 = 1 ⊗ₜ 1` has bidegree `(0, 0)`. -/
theorem one_mem_koszulDeRhamBidegree :
    (1 : SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M) ∈ koszulDeRhamBidegree R M 0 0 := by
  rw [Algebra.TensorProduct.one_def]
  exact tmul_mem_koszulDeRhamBidegree (SetLike.one_mem_graded _) (SetLike.one_mem_graded _)

/-- Multiplication in `SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M` adds bidegrees. -/
theorem mul_mem_koszulDeRhamBidegree {p₁ q₁ p₂ q₂ : ℕ}
    {x y : SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M}
    (hx : x ∈ koszulDeRhamBidegree R M p₁ q₁) (hy : y ∈ koszulDeRhamBidegree R M p₂ q₂) :
    x * y ∈ koszulDeRhamBidegree R M (p₁ + p₂) (q₁ + q₂) :=
  Submodule.map₂_le_map₂ (Submodule.mul_le.mpr fun _ ha _ hb ↦ SetLike.mul_mem_graded ha hb)
    (Submodule.mul_le.mpr fun _ ha _ hb ↦ SetLike.mul_mem_graded ha hb)
    (Submodule.map₂_tmul_mul_le _ _ _ _ (Submodule.mul_mem_mul hx hy))

private lemma koszulDeRhamBidegree_induction {p q : ℕ}
    {motive : (SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M) → Prop}
    (tmul : ∀ f ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule R M p,
      ∀ ω ∈ ⋀[R]^q M, motive (f ⊗ₜ[R] ω))
    (zero : motive 0) (add : ∀ x y, motive x → motive y → motive (x + y))
    (smul : ∀ (r : R) x, motive x → motive (r • x))
    {z : SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M}
    (hz : z ∈ koszulDeRhamBidegree R M p q) : motive z := by
  rw [koszulDeRhamBidegree_def, Submodule.map₂_eq_span_image2] at hz
  exact Submodule.span_induction (fun _ ⟨f, hf, ω, hω, h⟩ ↦ h ▸ tmul f hf ω hω) zero
    (fun x y _ _ ↦ add x y) (fun r x _ ↦ smul r x) hz

/-- Action of `exteriorParityInvolution` on a pure tensor `s ⊗ₜ ω`. -/
@[simp, grind =] theorem exteriorParityInvolution_tmul
    (s : SymmetricAlgebra R M) (ω : ExteriorAlgebra R M) :
    exteriorParityInvolution R M (s ⊗ₜ[R] ω) =
      s ⊗ₜ[R] CliffordAlgebra.involute (Q := (0 : QuadraticForm R M)) ω := by rfl

/-- `exteriorParityInvolution` is its own inverse `R`-algebra equivalence. -/
@[simp, grind =] theorem exteriorParityInvolution_symm :
    (exteriorParityInvolution R M).symm = exteriorParityInvolution R M := by
  ext z; induction z using TensorProduct.inductionOn with
  | tmul _ _ => rfl
  | add _ _ hx hy => simp only [map_add, hx, hy]

/-- `exteriorParityInvolution` is an involution on the symmetric–exterior algebra. -/
@[simp, grind =] theorem exteriorParityInvolution_apply_apply
    (z : SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M) :
    exteriorParityInvolution R M (exteriorParityInvolution R M z) = z := by
  simpa only [exteriorParityInvolution_symm] using
    (exteriorParityInvolution R M).symm_apply_apply z

/-- Evaluating `universalDerivation` on a generator `ι R M m` yields `1 ⊗ₜ m`. -/
@[simp, grind =] theorem universalDerivation_iota (m : M) :
    universalDerivation R M (ι R M m) = (1 : SymmetricAlgebra R M) ⊗ₜ[R] m := by
  simp [universalDerivation_def]

/-- Action of `deRhamWedge` on a pure tensor `(s ⊗ₜ m) ⊗ₜ ω`. -/
@[simp, grind =] theorem deRhamWedge_tmul_tmul
    (s : SymmetricAlgebra R M) (m : M) (ω : ExteriorAlgebra R M) :
    deRhamWedge R M ((s ⊗ₜ[R] m) ⊗ₜ[R] ω) = s ⊗ₜ[R] (ExteriorAlgebra.ι R m * ω) := by rfl

/-- Pure-tensor formula for `deRhamDiff`: `d(f ⊗ₜ ω) = w(δ(f) ⊗ₜ ω)`. -/
theorem deRhamDiff_tmul (f : SymmetricAlgebra R M) (ω : ExteriorAlgebra R M) :
    deRhamDiff R M (f ⊗ₜ[R] ω) = deRhamWedge R M (universalDerivation R M f ⊗ₜ[R] ω) := by rfl

/-- Evaluating `tautologicalForm` on a pure tensor `s ⊗ₜ m` yields `s * ι R M m`. -/
@[simp, grind =] theorem tautologicalForm_tmul (s : SymmetricAlgebra R M) (m : M) :
    tautologicalForm R M (s ⊗ₜ[R] m) = s * ι R M m := by simp [tautologicalForm_def, smul_eq_mul]

end BasicAPI

section Calculus


variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- On `koszulDeRhamBidegree R M p q`, `exteriorParityInvolution` acts by `(-1) ^ q`. -/
theorem exteriorParityInvolution_of_mem_koszulDeRhamBidegree {p q : ℕ}
    {z : SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M} (hz : z ∈ koszulDeRhamBidegree R M p q) :
    exteriorParityInvolution R M z = (-1 : R) ^ q • z :=
  koszulDeRhamBidegree_induction
    (motive := fun z ↦ exteriorParityInvolution R M z = (-1 : R) ^ q • z)
    (fun _ _ _ hω ↦ by rw [exteriorParityInvolution_tmul,
      _root_.TauCeti.ExteriorAlgebra.involute_of_mem_exteriorPower hω, TensorProduct.tmul_smul])
    (by simp) (fun _ _ hx hy ↦ by rw [map_add, hx, hy, smul_add])
    (fun _ _ hx ↦ by rw [map_smul, hx, smul_comm]) hz

/-- `deRhamDiff` vanishes on constant exterior forms `1 ⊗ₜ ω`. -/
@[simp, grind =] theorem deRhamDiff_one_tmul (ω : ExteriorAlgebra R M) :
    deRhamDiff R M (1 ⊗ₜ[R] ω) = 0 := by simp [deRhamDiff_tmul]

/-- `deRhamDiff` vanishes on scalar multiples `algebraMap R _ r ⊗ₜ ω`. -/
@[simp, grind =] theorem deRhamDiff_algebraMap_tmul (r : R) (ω : ExteriorAlgebra R M) :
    deRhamDiff R M (algebraMap R (SymmetricAlgebra R M) r ⊗ₜ[R] ω) = 0 := by simp [deRhamDiff_tmul]

/-- `deRhamDiff` vanishes on `1`. -/
@[simp, grind =] theorem deRhamDiff_one : deRhamDiff R M 1 = 0 := by
  rw [Algebra.TensorProduct.one_def, deRhamDiff_one_tmul]

/-- `deRhamDiff` vanishes on `R`-algebra scalars `algebraMap R _ r`. -/
@[grind =] theorem deRhamDiff_algebraMap (r : R) :
    deRhamDiff R M (algebraMap R (SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M) r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, deRhamDiff_one, smul_zero]

/-- On symmetric generators, `deRhamDiff` sends `ι R M m ⊗ₜ ω` to `1 ⊗ₜ (ι_∧ m * ω)`. -/
@[simp, grind =] theorem deRhamDiff_iota_tmul (m : M) (ω : ExteriorAlgebra R M) :
    deRhamDiff R M (ι R M m ⊗ₜ[R] ω) = 1 ⊗ₜ[R] (ExteriorAlgebra.ι R m * ω) := by
  rw [deRhamDiff_tmul, universalDerivation_iota, deRhamWedge_tmul_tmul]

/-- `koszulDiff` vanishes on symmetric scalars `s ⊗ₜ 1`. -/
@[simp, grind =] theorem koszulDiff_tmul_one (s : SymmetricAlgebra R M) :
    koszulDiff R M (s ⊗ₜ[R] 1) = 0 := by
  have hs : s ⊗ₜ[R] (1 : ExteriorAlgebra R M) =
      s • (1 : SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M) := by
    rw [Algebra.TensorProduct.one_def, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hs, map_smul, koszulDiff_def, LinearMap.comp_apply, LinearMap.comp_apply,
    AlgEquiv.toLinearMap_apply, AlgEquiv.toLinearMap_apply, map_one,
    CliffordAlgebra.contractLeft_one, map_zero, smul_zero]

/-- `koszulDiff` vanishes on `1`. -/
@[simp, grind =] theorem koszulDiff_one : koszulDiff R M 1 = 0 := by
  rw [Algebra.TensorProduct.one_def, koszulDiff_tmul_one]

/-- `koszulDiff` vanishes on `R`-algebra scalars `algebraMap R _ r`. -/
@[grind =] theorem koszulDiff_algebraMap (r : R) :
    koszulDiff R M (algebraMap R (SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M) r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, LinearMap.map_smul_of_tower, koszulDiff_one, smul_zero]

/-- On exterior generators, `koszulDiff` sends `s ⊗ₜ ι_∧ m` to `(s * ι R M m) ⊗ₜ 1`. -/
@[simp, grind =] theorem koszulDiff_tmul_iota (s : SymmetricAlgebra R M) (m : M) :
    koszulDiff R M (s ⊗ₜ[R] ExteriorAlgebra.ι R m) = (s * ι R M m) ⊗ₜ[R] 1 := by
  rw [koszulDiff_def, LinearMap.comp_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    AlgEquiv.toLinearMap_apply, ExteriorAlgebra.baseChangeEquiv_apply]
  change (ExteriorAlgebra.baseChangeEquiv R M (SymmetricAlgebra R M)).symm
      (CliffordAlgebra.contractLeft (Q := 0) (tautologicalForm R M)
        (CliffordAlgebra.ι 0 (s ⊗ₜ[R] m))) = _
  rw [CliffordAlgebra.contractLeft_ι, AlgEquiv.commutes, tautologicalForm_tmul]; rfl

/-- Alternating wedge deletion formula for `koszulDiff` on `s ⊗ₜ (v₀ ∧ ⋯ ∧ v_q)`. -/
theorem koszulDiff_tmul_iotaMulti (s : SymmetricAlgebra R M) {q : ℕ} (v : Fin (q + 1) → M) :
    koszulDiff R M (s ⊗ₜ[R] ExteriorAlgebra.ιMulti R (q + 1) v) =
      ∑ i : Fin (q + 1), (-1 : R) ^ (i : ℕ) •
        ((s * ι R M (v i)) ⊗ₜ[R] ExteriorAlgebra.ιMulti R q (i.removeNth v)) := by
  have hs : s ⊗ₜ[R] ExteriorAlgebra.ιMulti R (q + 1) v =
      s • ((1 : SymmetricAlgebra R M) ⊗ₜ[R] ExteriorAlgebra.ιMulti R (q + 1) v) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have h1 : ExteriorAlgebra.baseChangeEquiv R M (SymmetricAlgebra R M)
      ((1 : SymmetricAlgebra R M) ⊗ₜ[R] ExteriorAlgebra.ιMulti R (q + 1) v) =
      ExteriorAlgebra.ιMulti (SymmetricAlgebra R M) (q + 1) (fun i ↦ 1 ⊗ₜ[R] v i) :=
    (ExteriorAlgebra.baseChangeEquiv R M (SymmetricAlgebra R M)).symm.injective <| by
      rw [AlgEquiv.symm_apply_apply, ExteriorAlgebra.baseChangeEquiv_symm_ιMulti_tmul,
        Finset.prod_const_one]
  have h1q (i : Fin (q + 1)) :
      (ExteriorAlgebra.baseChangeEquiv R M (SymmetricAlgebra R M)).symm
        (ExteriorAlgebra.ιMulti (SymmetricAlgebra R M) q
          (i.removeNth fun j ↦ (1 : SymmetricAlgebra R M) ⊗ₜ[R] v j)) =
        (1 : SymmetricAlgebra R M) ⊗ₜ[R] ExteriorAlgebra.ιMulti R q (i.removeNth v) := by
    have hrem : (i.removeNth fun j ↦ (1 : SymmetricAlgebra R M) ⊗ₜ[R] v j) =
        fun j ↦ (1 : SymmetricAlgebra R M) ⊗ₜ[R] i.removeNth v j := by ext j; simp [Fin.removeNth]
    rw [hrem, ExteriorAlgebra.baseChangeEquiv_symm_ιMulti_tmul, Finset.prod_const_one]
  rw [hs, map_smul, koszulDiff_def, LinearMap.comp_apply, LinearMap.comp_apply,
    AlgEquiv.toLinearMap_apply, AlgEquiv.toLinearMap_apply, h1,
    _root_.TauCeti.ExteriorAlgebra.contractLeft_ιMulti, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, h1q i, tautologicalForm_tmul, one_mul, smul_smul, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one, TensorProduct.smul_tmul', Algebra.smul_def]
  have hcast : (-1 : SymmetricAlgebra R M) ^ (i : ℕ) =
      algebraMap R (SymmetricAlgebra R M) ((-1 : R) ^ (i : ℕ)) := by simp
  rw [hcast]; congr 1; ring

private lemma baseChangeEquiv_exteriorParityInvolution
    (z : SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M) :
    ExteriorAlgebra.baseChangeEquiv R M (SymmetricAlgebra R M) (exteriorParityInvolution R M z) =
      CliffordAlgebra.involute
        (Q := (0 : QuadraticForm (SymmetricAlgebra R M) (SymmetricAlgebra R M ⊗[R] M)))
        (ExteriorAlgebra.baseChangeEquiv R M (SymmetricAlgebra R M) z) := by
  let S := SymmetricAlgebra R M
  let σS : (S ⊗[R] ExteriorAlgebra R M) →ₐ[S] (S ⊗[R] ExteriorAlgebra R M) :=
    Algebra.TensorProduct.map (AlgHom.id S S) (CliffordAlgebra.involute (Q := 0))
  have heq : exteriorParityInvolution R M z = σS z := by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => rfl
    | add _ _ hx hy => simp only [map_add, hx, hy]
  apply (ExteriorAlgebra.baseChangeEquiv R M S).symm.injective
  rw [AlgEquiv.symm_apply_apply, heq]
  have hhom : σS.comp (ExteriorAlgebra.baseChangeEquiv R M S).symm.toAlgHom =
      (ExteriorAlgebra.baseChangeEquiv R M S).symm.toAlgHom.comp
        (CliffordAlgebra.involute (Q := 0)) := by
    apply CliffordAlgebra.hom_ext; apply TensorProduct.AlgebraTensorModule.ext; intro s m
    change σS ((ExteriorAlgebra.baseChangeEquiv R M S).symm (ExteriorAlgebra.ι S (s ⊗ₜ[R] m))) =
      (ExteriorAlgebra.baseChangeEquiv R M S).symm
        (CliffordAlgebra.involute (CliffordAlgebra.ι 0 (s ⊗ₜ[R] m)))
    rw [ExteriorAlgebra.baseChangeEquiv_symm_apply, CliffordAlgebra.involute_ι, map_neg]
    change s ⊗ₜ[R] CliffordAlgebra.involute (CliffordAlgebra.ι 0 m) =
      -(ExteriorAlgebra.baseChangeEquiv R M S).symm (ExteriorAlgebra.ι S (s ⊗ₜ[R] m))
    rw [CliffordAlgebra.involute_ι, TensorProduct.tmul_neg,
      ExteriorAlgebra.baseChangeEquiv_symm_apply]
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply] using
    AlgHom.congr_fun hhom (ExteriorAlgebra.baseChangeEquiv R M S z)

/-- `deRhamDiff` anticommutes with `exteriorParityInvolution`. -/
theorem exteriorParityInvolution_deRhamDiff
    (z : SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M) :
    exteriorParityInvolution R M (deRhamDiff R M z) =
      -deRhamDiff R M (exteriorParityInvolution R M z) := by
  induction z using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy, neg_add]
  | tmul f ω =>
    have hw (u : SymmetricAlgebra R M ⊗[R] M) :
        exteriorParityInvolution R M (deRhamWedge R M (u ⊗ₜ[R] ω)) =
          -deRhamWedge R M
            (u ⊗ₜ[R] CliffordAlgebra.involute (Q := (0 : QuadraticForm R M)) ω) := by
      induction u using TensorProduct.inductionOn with
      | add _ _ hx hy =>
        rw [TensorProduct.add_tmul, map_add, map_add, hx, hy, TensorProduct.add_tmul, map_add,
          neg_add]
      | tmul s m =>
        rw [deRhamWedge_tmul_tmul, exteriorParityInvolution_tmul, map_mul]
        change s ⊗ₜ[R] (CliffordAlgebra.involute (CliffordAlgebra.ι 0 m) *
            CliffordAlgebra.involute ω) = _
        rw [CliffordAlgebra.involute_ι, neg_mul, TensorProduct.tmul_neg, deRhamWedge_tmul_tmul]
    exact hw (universalDerivation R M f)

/-- `koszulDiff` anticommutes with `exteriorParityInvolution`. -/
theorem exteriorParityInvolution_koszulDiff
    (z : SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M) :
    exteriorParityInvolution R M (koszulDiff R M z) =
      -koszulDiff R M (exteriorParityInvolution R M z) := by
  apply (ExteriorAlgebra.baseChangeEquiv R M (SymmetricAlgebra R M)).injective
  rw [baseChangeEquiv_exteriorParityInvolution, map_neg, koszulDiff_def]
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.apply_symm_apply,
    baseChangeEquiv_exteriorParityInvolution, CliffordAlgebra.involute_contractLeft]

/-- Odd graded Leibniz rule for `deRhamDiff` with respect to `exteriorParityInvolution`. -/
theorem deRhamDiff_mul (α β : SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M) :
    deRhamDiff R M (α * β) =
      deRhamDiff R M α * β + exteriorParityInvolution R M α * deRhamDiff R M β := by
  have hpure (f g : SymmetricAlgebra R M) (ω η : ExteriorAlgebra R M) :
      deRhamDiff R M ((f ⊗ₜ[R] ω) * (g ⊗ₜ[R] η)) =
        deRhamDiff R M (f ⊗ₜ[R] ω) * (g ⊗ₜ[R] η) +
          exteriorParityInvolution R M (f ⊗ₜ[R] ω) * deRhamDiff R M (g ⊗ₜ[R] η) := by
    have hw1 (u : SymmetricAlgebra R M ⊗[R] M) :
        deRhamWedge R M ((g • u) ⊗ₜ[R] (ω * η)) = deRhamWedge R M (u ⊗ₜ[R] ω) * (g ⊗ₜ[R] η) := by
      induction u using TensorProduct.inductionOn with
      | add _ _ hx hy =>
        rw [smul_add, TensorProduct.add_tmul, map_add, TensorProduct.add_tmul, map_add, add_mul,
          hx, hy]
      | tmul a m =>
        rw [TensorProduct.smul_tmul', smul_eq_mul, deRhamWedge_tmul_tmul, deRhamWedge_tmul_tmul]
        simp [mul_comm g a, mul_assoc]
    have hw2 (v : SymmetricAlgebra R M ⊗[R] M) :
        deRhamWedge R M ((f • v) ⊗ₜ[R] (ω * η)) =
          exteriorParityInvolution R M (f ⊗ₜ[R] ω) * deRhamWedge R M (v ⊗ₜ[R] η) := by
      induction v using TensorProduct.inductionOn with
      | add _ _ hx hy =>
        rw [smul_add, TensorProduct.add_tmul, map_add, TensorProduct.add_tmul, map_add, mul_add,
          hx, hy]
      | tmul b m =>
        rw [TensorProduct.smul_tmul', smul_eq_mul, deRhamWedge_tmul_tmul, deRhamWedge_tmul_tmul,
          exteriorParityInvolution_tmul, Algebra.TensorProduct.tmul_mul_tmul, ← mul_assoc,
          ExteriorAlgebra.ι_mul_eq_involute_mul, mul_assoc]
    rw [Algebra.TensorProduct.tmul_mul_tmul, deRhamDiff_tmul, deRhamDiff_tmul, deRhamDiff_tmul,
      Derivation.leibniz, TensorProduct.add_tmul, map_add, hw1, hw2, add_comm]
  induction α using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [add_mul, map_add, hx, hy]; abel
  | tmul f ω =>
    induction β using TensorProduct.inductionOn with
    | add _ _ hx hy => simp only [mul_add, map_add, hx, hy]; abel
    | tmul g η => exact hpure f g ω η

/-- Odd graded Leibniz rule for `koszulDiff` with respect to `exteriorParityInvolution`. -/
theorem koszulDiff_mul (α β : SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M) :
    koszulDiff R M (α * β) =
      koszulDiff R M α * β + exteriorParityInvolution R M α * koszulDiff R M β := by
  apply (ExteriorAlgebra.baseChangeEquiv R M (SymmetricAlgebra R M)).injective
  rw [koszulDiff_def]
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.apply_symm_apply, map_add,
    map_mul, baseChangeEquiv_exteriorParityInvolution, CliffordAlgebra.contractLeft_mul]

/-- The algebraic de Rham differential squares to zero. -/
@[simp, grind =] theorem deRhamDiff_deRhamDiff
    (z : SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M) :
    deRhamDiff R M (deRhamDiff R M z) = 0 := by
  have htmul (f : SymmetricAlgebra R M) :
      ∀ ω : ExteriorAlgebra R M, deRhamDiff R M (deRhamDiff R M (f ⊗ₜ[R] ω)) = 0 := by
    induction f using SymmetricAlgebra.induction with
    | algebraMap _ => intro _; simp
    | ι _ => intro _; simp
    | add _ _ ha hb => intro _; rw [TensorProduct.add_tmul, map_add, map_add, ha, hb, add_zero]
    | mul a b ha hb =>
      intro ω
      have hprod : (a * b) ⊗ₜ[R] ω = (a ⊗ₜ[R] (1 : ExteriorAlgebra R M)) * (b ⊗ₜ[R] ω) := by simp
      have hσa : exteriorParityInvolution R M (a ⊗ₜ[R] (1 : ExteriorAlgebra R M)) =
          a ⊗ₜ[R] (1 : ExteriorAlgebra R M) := by simp
      have hσda : exteriorParityInvolution R M
          (deRhamDiff R M (a ⊗ₜ[R] (1 : ExteriorAlgebra R M))) =
          -deRhamDiff R M (a ⊗ₜ[R] (1 : ExteriorAlgebra R M)) := by
        rw [exteriorParityInvolution_deRhamDiff, hσa]
      rw [hprod, deRhamDiff_mul, hσa, map_add, deRhamDiff_mul, deRhamDiff_mul, ha 1, hb ω, hσda,
        hσa, zero_mul, zero_add, mul_zero, add_zero, ← add_mul, neg_add_cancel, zero_mul]
  induction z using TensorProduct.inductionOn with
  | tmul f ω => exact htmul f ω
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]

/-- Operator form of `d ∘ d = 0`. -/
@[simp] theorem deRhamDiff_comp_self : deRhamDiff R M ∘ₗ deRhamDiff R M = 0 :=
  LinearMap.ext deRhamDiff_deRhamDiff

/-- The Koszul contraction squares to zero. -/
@[simp, grind =] theorem koszulDiff_koszulDiff
    (z : SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M) :
    koszulDiff R M (koszulDiff R M z) = 0 := by
  rw [koszulDiff_def]
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.apply_symm_apply,
    CliffordAlgebra.contractLeft_contractLeft, map_zero]

/-- Operator form of `κ ∘ κ = 0`. -/
@[simp] theorem koszulDiff_comp_self : koszulDiff R M ∘ₗ koszulDiff R M = 0 :=
  LinearMap.ext koszulDiff_koszulDiff

/-- `deRhamDiff` vanishes on bidegree `(0, q)`. -/
theorem deRhamDiff_eq_zero_of_mem_zero {q : ℕ}
    {z : SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M} (hz : z ∈ koszulDeRhamBidegree R M 0 q) :
    deRhamDiff R M z = 0 :=
  koszulDeRhamBidegree_induction (motive := fun z ↦ deRhamDiff R M z = 0)
    (fun f hf ω _ ↦ by
      have hr : algebraMap R (SymmetricAlgebra R M)
          (TauCeti.SymmetricAlgebra.homogeneousSubmoduleZeroEquiv R M ⟨f, hf⟩) = f :=
        TauCeti.SymmetricAlgebra.algebraMap_homogeneousSubmoduleZeroEquiv_apply R M ⟨f, hf⟩
      rw [← hr, deRhamDiff_algebraMap_tmul])
    (map_zero _) (fun _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
    (fun _ _ hx ↦ by rw [map_smul, hx, smul_zero]) hz

/-- `deRhamDiff` maps bidegree `(p + 1, q)` into bidegree `(p, q + 1)`. -/
theorem deRhamDiff_mem_koszulDeRhamBidegree_succ {p q : ℕ}
    {z : SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M}
    (hz : z ∈ koszulDeRhamBidegree R M (p + 1) q) :
    deRhamDiff R M z ∈ koszulDeRhamBidegree R M p (q + 1) := by
  have hpure {k : ℕ} {f : SymmetricAlgebra R M}
      (hf : f ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule R M k)
      {ω : ExteriorAlgebra R M} (hω : ω ∈ ⋀[R]^q M) :
      deRhamDiff R M (f ⊗ₜ[R] ω) ∈ koszulDeRhamBidegree R M (k - 1) (q + 1) := by
    induction hf using Submodule.pow_induction_on_left' with
    | algebraMap _ => simp
    | add _ _ _ _ _ ihx ihy => rw [TensorProduct.add_tmul, map_add]; exact add_mem ihx ihy
    | mem_mul _ hm i x hx ih =>
      obtain ⟨v, rfl⟩ := hm; rw [Nat.succ_sub_one]
      have hd : deRhamDiff R M ((ι R M v * x) ⊗ₜ[R] ω) =
          x ⊗ₜ[R] (ExteriorAlgebra.ι R v * ω) +
            (ι R M v ⊗ₜ[R] (1 : ExteriorAlgebra R M)) * deRhamDiff R M (x ⊗ₜ[R] ω) := by
        have hprod : (ι R M v * x) ⊗ₜ[R] ω =
            (ι R M v ⊗ₜ[R] (1 : ExteriorAlgebra R M)) * (x ⊗ₜ[R] ω) := by simp
        rw [hprod, deRhamDiff_mul, deRhamDiff_iota_tmul, mul_one, exteriorParityInvolution_tmul,
          map_one, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [hd]; refine add_mem (tmul_mem_koszulDeRhamBidegree hx
        (_root_.TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower v hω)) ?_
      rcases i with _ | i
      · rw [deRhamDiff_eq_zero_of_mem_zero (tmul_mem_koszulDeRhamBidegree hx hω), mul_zero]
        exact zero_mem _
      · rw [Nat.succ_sub_one] at ih
        have h10 : ι R M v ⊗ₜ[R] (1 : ExteriorAlgebra R M) ∈ koszulDeRhamBidegree R M 1 0 :=
          tmul_mem_koszulDeRhamBidegree
            (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M v) (SetLike.one_mem_graded _)
        simpa only [Nat.add_comm 1 i, zero_add] using mul_mem_koszulDeRhamBidegree h10 ih
  exact koszulDeRhamBidegree_induction
    (motive := fun z ↦ deRhamDiff R M z ∈ koszulDeRhamBidegree R M p (q + 1))
    (fun _ hf _ hω ↦ by simpa only [Nat.add_sub_cancel] using hpure hf hω)
    (by rw [map_zero]; exact zero_mem _) (fun _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
    (fun r _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hx) hz

/-- When `1 ≤ p`, `deRhamDiff` maps bidegree `(p, q)` into bidegree `(p - 1, q + 1)`. -/
theorem deRhamDiff_mem_koszulDeRhamBidegree {p q : ℕ} (hp : 1 ≤ p)
    {z : SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M} (hz : z ∈ koszulDeRhamBidegree R M p q) :
    deRhamDiff R M z ∈ koszulDeRhamBidegree R M (p - 1) (q + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp; rw [Nat.add_comm 1 k, Nat.add_sub_cancel]
  exact deRhamDiff_mem_koszulDeRhamBidegree_succ (by rwa [Nat.add_comm k 1])

/-- `koszulDiff` vanishes on bidegree `(p, 0)`. -/
theorem koszulDiff_eq_zero_of_mem_zero {p : ℕ}
    {z : SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M} (hz : z ∈ koszulDeRhamBidegree R M p 0) :
    koszulDiff R M z = 0 :=
  koszulDeRhamBidegree_induction (motive := fun z ↦ koszulDiff R M z = 0)
    (fun _ _ _ hω ↦ by
      rw [ExteriorAlgebra.exteriorPower, pow_zero] at hω; obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hω
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, LinearMap.map_smul_of_tower,
        koszulDiff_tmul_one, smul_zero])
    (map_zero _) (fun _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
    (fun _ _ hx ↦ by rw [LinearMap.map_smul_of_tower, hx, smul_zero]) hz

/-- `koszulDiff` maps bidegree `(p, q + 1)` into bidegree `(p + 1, q)`. -/
theorem koszulDiff_mem_koszulDeRhamBidegree_succ {p q : ℕ}
    {z : SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M}
    (hz : z ∈ koszulDeRhamBidegree R M p (q + 1)) :
    koszulDiff R M z ∈ koszulDeRhamBidegree R M (p + 1) q := by
  refine koszulDeRhamBidegree_induction
    (motive := fun z ↦ koszulDiff R M z ∈ koszulDeRhamBidegree R M (p + 1) q)
    (fun f hf ω hω ↦ ?_) (by rw [map_zero]; exact zero_mem _)
    (fun _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
    (fun r _ hx ↦ by rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ r hx) hz
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree] at hω
  refine Submodule.span_induction
    (p := fun ω _ ↦ koszulDiff R M (f ⊗ₜ[R] ω) ∈ koszulDeRhamBidegree R M (p + 1) q)
    ?_ (by rw [TensorProduct.tmul_zero, map_zero]; exact zero_mem _)
    (fun _ _ _ _ hx hy ↦ by rw [TensorProduct.tmul_add, map_add]; exact add_mem hx hy)
    (fun r _ _ hx ↦ by
      rw [TensorProduct.tmul_smul, LinearMap.map_smul_of_tower]
      exact Submodule.smul_mem _ r hx) hω
  rintro _ ⟨v, rfl⟩; rw [koszulDiff_tmul_iotaMulti]
  refine sum_mem fun i _ ↦ Submodule.smul_mem _ _ (tmul_mem_koszulDeRhamBidegree
    (SetLike.mul_mem_graded hf (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M (v i))) ?_)
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree]; exact Submodule.subset_span ⟨i.removeNth v, rfl⟩

/-- When `1 ≤ q`, `koszulDiff` maps bidegree `(p, q)` into bidegree `(p + 1, q - 1)`. -/
theorem koszulDiff_mem_koszulDeRhamBidegree {p q : ℕ} (hq : 1 ≤ q)
    {z : SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M} (hz : z ∈ koszulDeRhamBidegree R M p q) :
    koszulDiff R M z ∈ koszulDeRhamBidegree R M (p + 1) (q - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hq; rw [Nat.add_comm 1 k, Nat.add_sub_cancel]
  exact koszulDiff_mem_koszulDeRhamBidegree_succ (by rwa [Nat.add_comm k 1])

/-- Functoriality of `deRhamDiff` along any `R`-linear map `g : M →ₗ[R] N`. -/
theorem deRhamDiff_map (g : M →ₗ[R] N) (z : SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M) :
    deRhamDiff R N
        (Algebra.TensorProduct.map (SymmetricAlgebra.map R g) (ExteriorAlgebra.map g) z) =
      Algebra.TensorProduct.map (SymmetricAlgebra.map R g) (ExteriorAlgebra.map g)
        (deRhamDiff R M z) := by
  have hδ (f : SymmetricAlgebra R M) :
      universalDerivation R N (SymmetricAlgebra.map R g f) =
        TensorProduct.map (SymmetricAlgebra.map R g).toLinearMap g (universalDerivation R M f) := by
    induction f using SymmetricAlgebra.induction with
    | algebraMap _ => simp
    | ι _ => simp [universalDerivation_def]
    | add _ _ ha hb => simp [ha, hb]
    | mul a b ha hb =>
      have hsmul (s : SymmetricAlgebra R M) (u : SymmetricAlgebra R M ⊗[R] M) :
          TensorProduct.map (SymmetricAlgebra.map R g).toLinearMap g (s • u) =
            SymmetricAlgebra.map R g s •
              TensorProduct.map (SymmetricAlgebra.map R g).toLinearMap g u := by
        induction u using TensorProduct.inductionOn with
        | tmul t m =>
          change TensorProduct.map (SymmetricAlgebra.map R g).toLinearMap g ((s * t) ⊗ₜ[R] m) = _
          simp [TensorProduct.smul_tmul', smul_eq_mul]
        | add _ _ hx hy => rw [smul_add, map_add, hx, hy, ← smul_add, ← map_add]
      rw [map_mul, Derivation.leibniz, Derivation.leibniz, map_add, ha, hb, hsmul, hsmul]
  have hw (u : SymmetricAlgebra R M ⊗[R] M) (ω : ExteriorAlgebra R M) :
      deRhamWedge R N (TensorProduct.map (SymmetricAlgebra.map R g).toLinearMap g u ⊗ₜ[R]
          ExteriorAlgebra.map g ω) =
        Algebra.TensorProduct.map (SymmetricAlgebra.map R g) (ExteriorAlgebra.map g)
          (deRhamWedge R M (u ⊗ₜ[R] ω)) := by
    induction u using TensorProduct.inductionOn with
    | tmul _ _ => simp
    | add _ _ hx hy =>
      rw [map_add, TensorProduct.add_tmul, map_add, TensorProduct.add_tmul, map_add, map_add, hx,
        hy]
  induction z using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | tmul f ω => rw [Algebra.TensorProduct.map_tmul, deRhamDiff_tmul, deRhamDiff_tmul, hδ, hw]

/-- Functoriality of `koszulDiff` along any `R`-linear map `g : M →ₗ[R] N`. -/
theorem koszulDiff_map (g : M →ₗ[R] N) (z : SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M) :
    koszulDiff R N
        (Algebra.TensorProduct.map (SymmetricAlgebra.map R g) (ExteriorAlgebra.map g) z) =
      Algebra.TensorProduct.map (SymmetricAlgebra.map R g) (ExteriorAlgebra.map g)
        (koszulDiff R M z) := by
  have htmul (ω : ExteriorAlgebra R M) : ∀ s : SymmetricAlgebra R M,
      koszulDiff R N (SymmetricAlgebra.map R g s ⊗ₜ[R] ExteriorAlgebra.map g ω) =
        Algebra.TensorProduct.map (SymmetricAlgebra.map R g) (ExteriorAlgebra.map g)
          (koszulDiff R M (s ⊗ₜ[R] ω)) := by
    induction ω using CliffordAlgebra.left_induction with
    | algebraMap _ =>
      intro _; simp [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
        LinearMap.map_smul_of_tower]
    | add _ _ hx hy => intro _; simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | ι_mul x m ih =>
      intro s
      change koszulDiff R N
          (SymmetricAlgebra.map R g s ⊗ₜ[R] ExteriorAlgebra.map g (ExteriorAlgebra.ι R m * x)) =
        Algebra.TensorProduct.map (SymmetricAlgebra.map R g) (ExteriorAlgebra.map g)
          (koszulDiff R M (s ⊗ₜ[R] (ExteriorAlgebra.ι R m * x)))
      have hm1 : SymmetricAlgebra.map R g s ⊗ₜ[R]
          ExteriorAlgebra.map g (ExteriorAlgebra.ι R m * x) =
          (SymmetricAlgebra.map R g s ⊗ₜ[R] ExteriorAlgebra.ι R (g m)) *
            (1 ⊗ₜ[R] ExteriorAlgebra.map g x) := by simp
      have hm2 : s ⊗ₜ[R] (ExteriorAlgebra.ι R m * x) =
          (s ⊗ₜ[R] ExteriorAlgebra.ι R m) * (1 ⊗ₜ[R] x) := by simp
      have h1 : (1 : SymmetricAlgebra R N) = SymmetricAlgebra.map R g 1 := (map_one _).symm
      rw [hm1, hm2, koszulDiff_mul, koszulDiff_mul, map_add, map_mul, map_mul,
        koszulDiff_tmul_iota, koszulDiff_tmul_iota, h1, ih 1]
      simp [exteriorParityInvolution_tmul]
  induction z using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | tmul s ω => exact htmul ω s

end Calculus

section CartanPoincare


variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- The universal Cartan homotopy (total-degree) operator `d ∘ κ + κ ∘ d` on
`SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M`. -/
def cartanHomotopy :
    (SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M) →ₗ[R]
      (SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M) :=
  deRhamDiff R M ∘ₗ (koszulDiff R M).restrictScalars R +
    (koszulDiff R M).restrictScalars R ∘ₗ deRhamDiff R M

/-- Explicit sum-of-composites definition of `PaperLib.SymmetricAlgebra.cartanHomotopy`. -/
theorem cartanHomotopy_def :
    cartanHomotopy R M = deRhamDiff R M ∘ₗ (koszulDiff R M).restrictScalars R +
      (koszulDiff R M).restrictScalars R ∘ₗ deRhamDiff R M := by rfl

variable {R M}

/-- Pointwise evaluation of `cartanHomotopy R M` as `d(κ(z)) + κ(d(z))`. -/
@[simp, grind =] theorem cartanHomotopy_apply
    (z : SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M) :
    cartanHomotopy R M z =
      deRhamDiff R M (koszulDiff R M z) + koszulDiff R M (deRhamDiff R M z) := by rfl

/-- `cartanHomotopy` is an `R`-algebra derivation of the symmetric–exterior algebra. -/
theorem cartanHomotopy_mul (α β : SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M) :
    cartanHomotopy R M (α * β) = cartanHomotopy R M α * β + α * cartanHomotopy R M β := by
  have hc1 : (-koszulDiff R M (exteriorParityInvolution R M α)) * deRhamDiff R M β +
      koszulDiff R M (exteriorParityInvolution R M α) * deRhamDiff R M β = 0 := by
    rw [← add_mul, neg_add_cancel, zero_mul]
  have hc2 : deRhamDiff R M (exteriorParityInvolution R M α) * koszulDiff R M β +
      (-deRhamDiff R M (exteriorParityInvolution R M α)) * koszulDiff R M β = 0 := by
    rw [← add_mul, add_neg_cancel, zero_mul]
  rw [cartanHomotopy_apply, cartanHomotopy_apply, cartanHomotopy_apply, koszulDiff_mul,
    deRhamDiff_mul, map_add, map_add, deRhamDiff_mul, deRhamDiff_mul, koszulDiff_mul,
    koszulDiff_mul, exteriorParityInvolution_koszulDiff, exteriorParityInvolution_deRhamDiff,
    exteriorParityInvolution_apply_apply, add_mul, mul_add]
  calc
    _ = (deRhamDiff R M (koszulDiff R M α) * β + koszulDiff R M (deRhamDiff R M α) * β) +
          (α * deRhamDiff R M (koszulDiff R M β) + α * koszulDiff R M (deRhamDiff R M β)) +
          ((-koszulDiff R M (exteriorParityInvolution R M α)) * deRhamDiff R M β +
            koszulDiff R M (exteriorParityInvolution R M α) * deRhamDiff R M β) +
          (deRhamDiff R M (exteriorParityInvolution R M α) * koszulDiff R M β +
            (-deRhamDiff R M (exteriorParityInvolution R M α)) * koszulDiff R M β) := by abel
    _ = _ := by rw [hc1, hc2, add_zero, add_zero]

/-- `cartanHomotopy` vanishes on `1`. -/
theorem cartanHomotopy_one : cartanHomotopy R M 1 = 0 := by simp [cartanHomotopy_apply]

/-- `cartanHomotopy` vanishes on `R`-algebra scalars `algebraMap R _ r`. -/
theorem cartanHomotopy_algebraMap (r : R) :
    cartanHomotopy R M (algebraMap R (SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M) r) = 0 := by
  simp [cartanHomotopy_apply]

/-- `deRhamDiff` commutes with `cartanHomotopy`. -/
theorem deRhamDiff_cartanHomotopy (z : SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M) :
    deRhamDiff R M (cartanHomotopy R M z) = cartanHomotopy R M (deRhamDiff R M z) := by
  simp [cartanHomotopy_apply]

/-- `koszulDiff` commutes with `cartanHomotopy`. -/
theorem koszulDiff_cartanHomotopy (z : SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M) :
    koszulDiff R M (cartanHomotopy R M z) = cartanHomotopy R M (koszulDiff R M z) := by
  simp [cartanHomotopy_apply]

/-- Universal Cartan homotopy identity: on `koszulDeRhamBidegree R M p q`, `cartanHomotopy` acts
as scalar multiplication by the total degree `p + q`. -/
theorem cartanHomotopy_of_mem_koszulDeRhamBidegree {p q : ℕ}
    {z : SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M} (hz : z ∈ koszulDeRhamBidegree R M p q) :
    cartanHomotopy R M z = (p + q) • z := by
  have hsym {k : ℕ} {f : SymmetricAlgebra R M}
      (hf : f ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule R M k) :
      cartanHomotopy R M (f ⊗ₜ[R] 1) = k • (f ⊗ₜ[R] 1) := by
    induction hf using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      rw [← Algebra.TensorProduct.algebraMap_apply r, cartanHomotopy_algebraMap, zero_smul]
    | add _ _ _ _ _ ihx ihy => rw [TensorProduct.add_tmul, map_add, ihx, ihy, smul_add]
    | mem_mul _ hm _ x _ ih =>
      obtain ⟨v, rfl⟩ := hm
      have hmul : (ι R M v * x) ⊗ₜ[R] (1 : ExteriorAlgebra R M) =
          (ι R M v ⊗ₜ[R] 1) * (x ⊗ₜ[R] 1) := by simp
      have hv : cartanHomotopy R M (ι R M v ⊗ₜ[R] 1) = ι R M v ⊗ₜ[R] 1 := by
        simp [cartanHomotopy_apply]
      rw [hmul, cartanHomotopy_mul, hv, ih, mul_smul_comm, ← hmul, succ_nsmul']
  have hext {l : ℕ} {ω : ExteriorAlgebra R M} (hω : ω ∈ ⋀[R]^l M) :
      cartanHomotopy R M (1 ⊗ₜ[R] ω) = l • (1 ⊗ₜ[R] ω) := by
    induction hω using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      have hr : (1 : SymmetricAlgebra R M) ⊗ₜ[R] algebraMap R (ExteriorAlgebra R M) r =
          algebraMap R (SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M) r := by
        rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
          Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def]
      rw [hr, cartanHomotopy_algebraMap, zero_smul]
    | add _ _ _ _ _ ihx ihy => rw [TensorProduct.tmul_add, map_add, ihx, ihy, smul_add]
    | mem_mul _ hm _ x _ ih =>
      obtain ⟨v, rfl⟩ := hm
      have hmul : (1 : SymmetricAlgebra R M) ⊗ₜ[R] (ExteriorAlgebra.ι R v * x) =
          (1 ⊗ₜ[R] ExteriorAlgebra.ι R v) * (1 ⊗ₜ[R] x) := by simp
      have hv : cartanHomotopy R M (1 ⊗ₜ[R] ExteriorAlgebra.ι R v) =
          1 ⊗ₜ[R] ExteriorAlgebra.ι R v := by simp [cartanHomotopy_apply]
      rw [hmul, cartanHomotopy_mul, hv, ih, mul_smul_comm, ← hmul, succ_nsmul']
  refine koszulDeRhamBidegree_induction (motive := fun z ↦ cartanHomotopy R M z = (p + q) • z)
    (fun f hf ω hω ↦ ?_) (by rw [map_zero, smul_zero])
    (fun _ _ hx hy ↦ by rw [map_add, hx, hy, smul_add])
    (fun r _ hx ↦ by rw [map_smul, hx, smul_comm]) hz
  have hmul : f ⊗ₜ[R] ω =
      (f ⊗ₜ[R] (1 : ExteriorAlgebra R M)) * ((1 : SymmetricAlgebra R M) ⊗ₜ[R] ω) := by simp
  rw [hmul, cartanHomotopy_mul, hsym hf, hext hω, smul_mul_assoc, mul_smul_comm, ← hmul, add_nsmul]

/-- Unexpanded Cartan homotopy formula `d(κ(z)) + κ(d(z)) = (p + q) • z` on bidegree `(p, q)`. -/
theorem deRhamDiff_koszulDiff_add_koszulDiff_deRhamDiff {p q : ℕ}
    {z : SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M} (hz : z ∈ koszulDeRhamBidegree R M p q) :
    deRhamDiff R M (koszulDiff R M z) + koszulDiff R M (deRhamDiff R M z) = (p + q) • z :=
  cartanHomotopy_of_mem_koszulDeRhamBidegree hz

/-- Primitive reconstruction `d(((p + q) : R)⁻¹ • κ z) = z` when `(p + q : R)` is a unit. -/
theorem deRhamDiff_koszulDiff_primitive_of_isUnit {p q : ℕ} (hu : IsUnit ((p + q : ℕ) : R))
    {z : SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M}
    (hz : z ∈ koszulDeRhamBidegree R M p q) (hdz : deRhamDiff R M z = 0) :
    deRhamDiff R M (Ring.inverse ((p + q : ℕ) : R) • koszulDiff R M z) = z := by
  have hcart := deRhamDiff_koszulDiff_add_koszulDiff_deRhamDiff hz
  rw [hdz, map_zero, add_zero, ← Nat.cast_smul_eq_nsmul R] at hcart
  rw [map_smul, hcart, smul_smul, Ring.inverse_mul_cancel _ hu, one_smul]

/-- When `1 ≤ q`, the homotopy primitive `Ring.inverse ((p + q : ℕ) : R) • koszulDiff R M z` lies in
bidegree `(p + 1, q - 1)`. -/
theorem koszulDiff_primitive_mem_koszulDeRhamBidegree_of_isUnit {p q : ℕ} (hq : 1 ≤ q)
    {z : SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M} (hz : z ∈ koszulDeRhamBidegree R M p q) :
    Ring.inverse ((p + q : ℕ) : R) • koszulDiff R M z ∈
      koszulDeRhamBidegree R M (p + 1) (q - 1) :=
  Submodule.smul_mem _ _ (koszulDiff_mem_koszulDeRhamBidegree hq hz)

/-- Basis-free algebraic Poincaré lemma: if `(p + q : R)` is a unit and
`z ∈ koszulDeRhamBidegree R M p q`, then `deRhamDiff R M z = 0` iff `z` lies in the image of `d`. -/
theorem deRhamDiff_eq_zero_iff_mem_range_of_isUnit {p q : ℕ} (hu : IsUnit ((p + q : ℕ) : R))
    {z : SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M} (hz : z ∈ koszulDeRhamBidegree R M p q) :
    deRhamDiff R M z = 0 ↔ z ∈ LinearMap.range (deRhamDiff R M) :=
  ⟨fun hdz ↦ ⟨Ring.inverse ((p + q : ℕ) : R) • koszulDiff R M z,
    deRhamDiff_koszulDiff_primitive_of_isUnit hu hz hdz⟩,
    fun ⟨w, hw⟩ ↦ hw ▸ deRhamDiff_deRhamDiff w⟩

/-- In exterior degree `0`, if `(p + 0 : R)` is a unit, any `d`-closed element of bidegree `(p, 0)`
vanishes. -/
theorem eq_zero_of_deRhamDiff_eq_zero_of_isUnit {p : ℕ} (hu : IsUnit ((p + 0 : ℕ) : R))
    {z : SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M}
    (hz : z ∈ koszulDeRhamBidegree R M p 0) (hdz : deRhamDiff R M z = 0) : z = 0 := by
  rw [← deRhamDiff_koszulDiff_primitive_of_isUnit hu hz hdz,
    koszulDiff_eq_zero_of_mem_zero hz, smul_zero, map_zero]

/-- Primitive reconstruction `κ(((p + q) : R)⁻¹ • d z) = z` when `(p + q : R)` is a unit. -/
theorem koszulDiff_deRhamDiff_primitive_of_isUnit {p q : ℕ} (hu : IsUnit ((p + q : ℕ) : R))
    {z : SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M}
    (hz : z ∈ koszulDeRhamBidegree R M p q) (hκz : koszulDiff R M z = 0) :
    koszulDiff R M (Ring.inverse ((p + q : ℕ) : R) • deRhamDiff R M z) = z := by
  have hcart := deRhamDiff_koszulDiff_add_koszulDiff_deRhamDiff hz
  rw [hκz, map_zero, zero_add, ← Nat.cast_smul_eq_nsmul R] at hcart
  rw [LinearMap.map_smul_of_tower, hcart, smul_smul, Ring.inverse_mul_cancel _ hu, one_smul]

/-- When `1 ≤ p`, the homotopy primitive `Ring.inverse ((p + q : ℕ) : R) • deRhamDiff R M z` lies in
bidegree `(p - 1, q + 1)`. -/
theorem deRhamDiff_primitive_mem_koszulDeRhamBidegree_of_isUnit {p q : ℕ} (hp : 1 ≤ p)
    {z : SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M} (hz : z ∈ koszulDeRhamBidegree R M p q) :
    Ring.inverse ((p + q : ℕ) : R) • deRhamDiff R M z ∈
      koszulDeRhamBidegree R M (p - 1) (q + 1) :=
  Submodule.smul_mem _ _ (deRhamDiff_mem_koszulDeRhamBidegree hp hz)

/-- Basis-free Koszul exactness (`S`-linear range): if `(p + q : R)` is a unit and
`z ∈ koszulDeRhamBidegree R M p q`, then `koszulDiff R M z = 0` iff `z` lies in the image of `κ`. -/
theorem koszulDiff_eq_zero_iff_mem_range_of_isUnit {p q : ℕ} (hu : IsUnit ((p + q : ℕ) : R))
    {z : SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M} (hz : z ∈ koszulDeRhamBidegree R M p q) :
    koszulDiff R M z = 0 ↔ z ∈ LinearMap.range (koszulDiff R M) :=
  ⟨fun hκz ↦ ⟨Ring.inverse ((p + q : ℕ) : R) • deRhamDiff R M z,
    koszulDiff_deRhamDiff_primitive_of_isUnit hu hz hκz⟩,
    fun ⟨w, hw⟩ ↦ hw ▸ koszulDiff_koszulDiff w⟩

/-- Basis-free Koszul exactness (`R`-linear range) when `(p + q : R)` is a unit. -/
theorem koszulDiff_eq_zero_iff_mem_range_restrictScalars_of_isUnit {p q : ℕ}
    (hu : IsUnit ((p + q : ℕ) : R)) {z : SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M}
    (hz : z ∈ koszulDeRhamBidegree R M p q) :
    koszulDiff R M z = 0 ↔ z ∈ LinearMap.range ((koszulDiff R M).restrictScalars R) :=
  koszulDiff_eq_zero_iff_mem_range_of_isUnit hu hz

/-- In symmetric degree `0`, if `(0 + q : R)` is a unit, any `κ`-closed element of bidegree `(0, q)`
vanishes. -/
theorem eq_zero_of_koszulDiff_eq_zero_of_isUnit {q : ℕ} (hu : IsUnit ((0 + q : ℕ) : R))
    {z : SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M}
    (hz : z ∈ koszulDeRhamBidegree R M 0 q) (hκz : koszulDiff R M z = 0) : z = 0 := by
  rw [← koszulDiff_deRhamDiff_primitive_of_isUnit hu hz hκz,
    deRhamDiff_eq_zero_of_mem_zero hz, smul_zero, map_zero]

private lemma isUnit_natCast_of_ratAlgebra [Algebra ℚ R] {n : ℕ} (hn : 1 ≤ n) :
    IsUnit ((n : ℕ) : R) := by
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simpa only [map_natCast] using (Ne.isUnit hn0).map (algebraMap ℚ R)

/-- Algebraic Poincaré lemma over a commutative `ℚ`-algebra for `1 ≤ p + q`. -/
theorem deRhamDiff_eq_zero_iff_mem_range_of_ratAlgebra [Algebra ℚ R] {p q : ℕ}
    (hpq : 1 ≤ p + q) {z : SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M}
    (hz : z ∈ koszulDeRhamBidegree R M p q) :
    deRhamDiff R M z = 0 ↔ z ∈ LinearMap.range (deRhamDiff R M) :=
  deRhamDiff_eq_zero_iff_mem_range_of_isUnit (isUnit_natCast_of_ratAlgebra hpq) hz

/-- Over a `ℚ`-algebra, every `d`-closed homogeneous polynomial of degree `1 ≤ p` vanishes. -/
theorem eq_zero_of_deRhamDiff_eq_zero_of_ratAlgebra [Algebra ℚ R] {p : ℕ} (hp : 1 ≤ p)
    {z : SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M}
    (hz : z ∈ koszulDeRhamBidegree R M p 0) (hdz : deRhamDiff R M z = 0) : z = 0 :=
  eq_zero_of_deRhamDiff_eq_zero_of_isUnit (isUnit_natCast_of_ratAlgebra (by omega)) hz hdz

/-- Explicit `deRhamDiff`-primitive over a commutative `ℚ`-algebra for `1 ≤ p + q`. -/
theorem deRhamDiff_koszulDiff_primitive_of_ratAlgebra [Algebra ℚ R] {p q : ℕ}
    (hpq : 1 ≤ p + q) {z : SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M}
    (hz : z ∈ koszulDeRhamBidegree R M p q) (hdz : deRhamDiff R M z = 0) :
    deRhamDiff R M (Ring.inverse ((p + q : ℕ) : R) • koszulDiff R M z) = z :=
  deRhamDiff_koszulDiff_primitive_of_isUnit (isUnit_natCast_of_ratAlgebra hpq) hz hdz

/-- Koszul exactness over a commutative `ℚ`-algebra for `1 ≤ p + q`. -/
theorem koszulDiff_eq_zero_iff_mem_range_of_ratAlgebra [Algebra ℚ R] {p q : ℕ}
    (hpq : 1 ≤ p + q) {z : SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M}
    (hz : z ∈ koszulDeRhamBidegree R M p q) :
    koszulDiff R M z = 0 ↔ z ∈ LinearMap.range (koszulDiff R M) :=
  koszulDiff_eq_zero_iff_mem_range_of_isUnit (isUnit_natCast_of_ratAlgebra hpq) hz

/-- Over a `ℚ`-algebra, every `κ`-closed constant exterior form of degree `1 ≤ q` vanishes. -/
theorem eq_zero_of_koszulDiff_eq_zero_of_ratAlgebra [Algebra ℚ R] {q : ℕ} (hq : 1 ≤ q)
    {z : SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M}
    (hz : z ∈ koszulDeRhamBidegree R M 0 q) (hκz : koszulDiff R M z = 0) : z = 0 :=
  eq_zero_of_koszulDiff_eq_zero_of_isUnit (isUnit_natCast_of_ratAlgebra (by omega)) hz hκz

/-- Explicit `koszulDiff`-primitive over a commutative `ℚ`-algebra for `1 ≤ p + q`. -/
theorem koszulDiff_deRhamDiff_primitive_of_ratAlgebra [Algebra ℚ R] {p q : ℕ}
    (hpq : 1 ≤ p + q) {z : SymmetricAlgebra R M ⊗[R] ExteriorAlgebra R M}
    (hz : z ∈ koszulDeRhamBidegree R M p q) (hκz : koszulDiff R M z = 0) :
    koszulDiff R M (Ring.inverse ((p + q : ℕ) : R) • deRhamDiff R M z) = z :=
  koszulDiff_deRhamDiff_primitive_of_isUnit (isUnit_natCast_of_ratAlgebra hpq) hz hκz

end CartanPoincare

section CharTwoObstruction

private def toPoly (R : Type*) [CommRing R] : SymmetricAlgebra R R →ₐ[R] Polynomial R :=
  lift (LinearMap.toSpanSingleton R (Polynomial R) Polynomial.X)

private def symCoeffOne (R : Type*) [CommRing R] : SymmetricAlgebra R R →ₗ[R] R :=
  Polynomial.lcoeff R 1 ∘ₗ (toPoly R).toLinearMap

private def extDegOneProj (R : Type*) [CommRing R] : ExteriorAlgebra R R →ₗ[R] R :=
  ExteriorAlgebra.algebraMapInv.toLinearMap ∘ₗ
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R R)) LinearMap.id

private def bidegOneOneProj (R : Type*) [CommRing R] :
    (SymmetricAlgebra R R ⊗[R] ExteriorAlgebra R R) →ₗ[R] R :=
  (TensorProduct.lid R R).toLinearMap ∘ₗ TensorProduct.map (symCoeffOne R) (extDegOneProj R)

private lemma toPoly_universalDerivation (R : Type*) [CommRing R] (f : SymmetricAlgebra R R) :
    (TensorProduct.rid R (Polynomial R))
      (TensorProduct.map (toPoly R).toLinearMap LinearMap.id (universalDerivation R R f)) =
      Polynomial.derivative (toPoly R f) := by
  induction f using SymmetricAlgebra.induction with
  | algebraMap _ => simp
  | ι _ => simp [toPoly, universalDerivation_def]
  | add _ _ ha hb => simp [ha, hb]
  | mul _ _ ha hb =>
    have hsmul (s : SymmetricAlgebra R R) (u : SymmetricAlgebra R R ⊗[R] R) :
        (TensorProduct.rid R (Polynomial R))
          (TensorProduct.map (toPoly R).toLinearMap LinearMap.id (s • u)) =
          toPoly R s * (TensorProduct.rid R (Polynomial R))
            (TensorProduct.map (toPoly R).toLinearMap LinearMap.id u) := by
      induction u using TensorProduct.inductionOn with
      | tmul t m =>
        change (TensorProduct.rid R (Polynomial R))
          (TensorProduct.map (toPoly R).toLinearMap LinearMap.id ((s * t) ⊗ₜ[R] m)) = _
        simp [Algebra.smul_def, mul_left_comm]
      | add _ _ hx hy => rw [smul_add, map_add, map_add, hx, hy, map_add, map_add, mul_add]
    rw [Derivation.leibniz, map_add, map_add, hsmul, hsmul, ha, hb, map_mul,
      Polynomial.derivative_mul]; ring

private lemma symCoeffOne_universalDerivation (R : Type*) [CommRing R]
    (f : SymmetricAlgebra R R) :
    (TensorProduct.rid R R)
      (TensorProduct.map (symCoeffOne R) LinearMap.id (universalDerivation R R f)) =
      (toPoly R f).coeff 2 * 2 := by
  have hmap : (TensorProduct.rid R R).toLinearMap ∘ₗ
      TensorProduct.map (symCoeffOne R) LinearMap.id =
      Polynomial.lcoeff R 1 ∘ₗ (TensorProduct.rid R (Polynomial R)).toLinearMap ∘ₗ
        TensorProduct.map (toPoly R).toLinearMap LinearMap.id :=
    TensorProduct.ext' fun _ _ ↦ by simp [symCoeffOne]
  have hlhs := LinearMap.congr_fun hmap (universalDerivation R R f)
  change (TensorProduct.rid R R)
      (TensorProduct.map (symCoeffOne R) LinearMap.id (universalDerivation R R f)) =
      Polynomial.lcoeff R 1 ((TensorProduct.rid R (Polynomial R))
        (TensorProduct.map (toPoly R).toLinearMap LinearMap.id (universalDerivation R R f))) at hlhs
  rw [hlhs, toPoly_universalDerivation]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_derivative]; ring

private lemma bidegOneOneProj_deRhamDiff_zmodTwo
    (w : SymmetricAlgebra (ZMod 2) (ZMod 2) ⊗[ZMod 2] ExteriorAlgebra (ZMod 2) (ZMod 2)) :
    bidegOneOneProj (ZMod 2) (deRhamDiff (ZMod 2) (ZMod 2) w) = 0 := by
  induction w using TensorProduct.inductionOn with
  | add _ _ hx hy => simp [hx, hy]
  | tmul f ω =>
    have hw (u : SymmetricAlgebra (ZMod 2) (ZMod 2) ⊗[ZMod 2] ZMod 2) :
        bidegOneOneProj (ZMod 2) (deRhamWedge (ZMod 2) (ZMod 2) (u ⊗ₜ[ZMod 2] ω)) =
          (TensorProduct.rid (ZMod 2) (ZMod 2)
            (TensorProduct.map (symCoeffOne (ZMod 2)) LinearMap.id u)) *
            ExteriorAlgebra.algebraMapInv ω := by
      induction u using TensorProduct.inductionOn with
      | add _ _ hx hy =>
        rw [TensorProduct.add_tmul, map_add, map_add, hx, hy, map_add, map_add, add_mul]
      | tmul s m =>
        simp only [deRhamWedge_tmul_tmul, bidegOneOneProj, LinearMap.comp_apply,
          LinearEquiv.coe_coe, TensorProduct.map_tmul, extDegOneProj, AlgHom.toLinearMap_apply,
          CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul, LinearMap.id_apply, smul_eq_mul,
          map_mul, ExteriorAlgebra.algebraMapInv_ι, zero_mul, sub_zero, TensorProduct.lid_tmul,
          TensorProduct.rid_tmul]; ring
    rw [deRhamDiff_tmul, hw, symCoeffOne_universalDerivation]
    have h2 : (2 : ZMod 2) = 0 := by rfl
    rw [h2, mul_zero, zero_mul]

/-- The element `ι 1 ⊗ₜ ι_∧ 1` over `ZMod 2` has bidegree `(1, 1)`. -/
theorem zmodTwo_koszulDeRham_obstruction_mem :
    ι (ZMod 2) (ZMod 2) 1 ⊗ₜ[ZMod 2] ExteriorAlgebra.ι (ZMod 2) (1 : ZMod 2) ∈
      koszulDeRhamBidegree (ZMod 2) (ZMod 2) 1 1 :=
  tmul_mem_koszulDeRhamBidegree
    (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule (ZMod 2) (ZMod 2) 1)
    (_root_.TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one (1 : ZMod 2))

/-- The bidegree-`(1, 1)` element `ι 1 ⊗ₜ ι_∧ 1` over `ZMod 2` is nonzero. -/
theorem zmodTwo_koszulDeRham_obstruction_ne_zero :
    (ι (ZMod 2) (ZMod 2) 1 ⊗ₜ[ZMod 2] ExteriorAlgebra.ι (ZMod 2) (1 : ZMod 2)) ≠ 0 := fun h ↦ by
  have h1 : bidegOneOneProj (ZMod 2)
      (ι (ZMod 2) (ZMod 2) 1 ⊗ₜ[ZMod 2] ExteriorAlgebra.ι (ZMod 2) (1 : ZMod 2)) = 1 := by
    simp [bidegOneOneProj, symCoeffOne, toPoly, extDegOneProj]
  rw [h, map_zero] at h1; exact zero_ne_one h1

/-- The bidegree-`(1, 1)` element `ι 1 ⊗ₜ ι_∧ 1` over `ZMod 2` is `deRhamDiff`-closed. -/
theorem deRhamDiff_zmodTwo_koszulDeRham_obstruction :
    deRhamDiff (ZMod 2) (ZMod 2)
      (ι (ZMod 2) (ZMod 2) 1 ⊗ₜ[ZMod 2] ExteriorAlgebra.ι (ZMod 2) (1 : ZMod 2)) = 0 := by
  rw [deRhamDiff_iota_tmul, ExteriorAlgebra.ι_sq_zero, TensorProduct.tmul_zero]

/-- In characteristic `2`, `ι 1 ⊗ₜ ι_∧ 1` over `ZMod 2` is not in the image of `deRhamDiff`. -/
theorem zmodTwo_koszulDeRham_obstruction_not_mem_range :
    (ι (ZMod 2) (ZMod 2) 1 ⊗ₜ[ZMod 2] ExteriorAlgebra.ι (ZMod 2) (1 : ZMod 2)) ∉
      LinearMap.range (deRhamDiff (ZMod 2) (ZMod 2)) := fun ⟨w, hw⟩ ↦ by
  have h1 : bidegOneOneProj (ZMod 2)
      (ι (ZMod 2) (ZMod 2) 1 ⊗ₜ[ZMod 2] ExteriorAlgebra.ι (ZMod 2) (1 : ZMod 2)) = 1 := by
    simp [bidegOneOneProj, symCoeffOne, toPoly, extDegOneProj]
  exact one_ne_zero (h1.symm.trans (hw ▸ bidegOneOneProj_deRhamDiff_zmodTwo w))

/-- Combined characteristic-`2` de Rham cohomology obstruction on `R = ZMod 2`, `M = ZMod 2`: the
bidegree-`(1, 1)` element `z = ι 1 ⊗ₜ ι_∧ 1` (total degree `1 + 1 = 2`) is nonzero and `d`-closed,
yet does not lie in the image of `deRhamDiff`. -/
theorem zmodTwo_koszulDeRham_obstruction :
    let z := ι (ZMod 2) (ZMod 2) 1 ⊗ₜ[ZMod 2] ExteriorAlgebra.ι (ZMod 2) (1 : ZMod 2)
    z ∈ koszulDeRhamBidegree (ZMod 2) (ZMod 2) 1 1 ∧ z ≠ 0 ∧
      deRhamDiff (ZMod 2) (ZMod 2) z = 0 ∧ z ∉ LinearMap.range (deRhamDiff (ZMod 2) (ZMod 2)) :=
  ⟨zmodTwo_koszulDeRham_obstruction_mem, zmodTwo_koszulDeRham_obstruction_ne_zero,
    deRhamDiff_zmodTwo_koszulDeRham_obstruction, zmodTwo_koszulDeRham_obstruction_not_mem_range⟩

end CharTwoObstruction

end

end PaperLib.SymmetricAlgebra
