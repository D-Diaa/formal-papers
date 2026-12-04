module

public import PaperLib.LinearAlgebra.Projective.TraceIdeal
public import Mathlib.Algebra.Azumaya.Defs
public import Mathlib.Algebra.Central.Defs
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Morita.Basic
public import Mathlib.RingTheory.PicardGroup
public import TauCeti.Algebra.Module.Generator
public import TauCeti.RingTheory.Morita.ModuleEnd

import Mathlib.Algebra.Azumaya.Basic
import Mathlib.RingTheory.Finiteness.Prod
import TauCeti.LinearAlgebra.Dual.End
import TauCeti.RingTheory.Flat.FractionRing

/-!
# Progenerators, Trace Ideals, Endomorphism Azumaya Algebras, and Morita Equivalence

A left module `P` over a semiring `R` is a **progenerator** (`Module.IsProgenerator R P`) when it
is finitely generated, projective, and a categorical generator (`TauCeti.Module.IsGenerator R P`).
Over a commutative ring `R`, finitely generated projective modules are progenerators if and only if
they are faithful, faithfully flat, or have nontrivial maximal-residue or prime-stalk fibers. For
any progenerator `P` over a commutative semiring `R`, `Module.End R P` is a central Azumaya
`R`-algebra, and over a commutative ring `R`, `P ⊗[R] ·` and `P →ₗ[Module.End R P] ·` establish an
explicit `R`-linear Morita equivalence between `R` and `Module.End R P`.

## Main declarations

* `Module.IsProgenerator`, `Module.isProgenerator_iff`, `Module.IsProgenerator.of_linearEquiv`,
  `LinearEquiv.isProgenerator_iff`, `Module.IsProgenerator.self`, `Module.IsProgenerator.of_free`,
  `Module.IsProgenerator.of_free_nontrivial`, `Module.IsProgenerator.pi_fin`,
  `Module.IsProgenerator.prod_left`, `Module.IsProgenerator.prod_right`,
  `Module.IsProgenerator.of_invertible`, `Module.IsProgenerator.tensorProduct`,
  `Module.IsProgenerator.dual`, `Module.IsProgenerator.baseChange`,
  `IsAzumaya.isProgenerator`, `IsAzumaya.faithfullyFlat`.
* `Module.traceIdeal`, `Module.traceIdeal_eq_range_contractLeft`,
  `Module.mem_traceIdeal_iff_exists_contractLeft`, `Module.isGenerator_iff_traceIdeal_eq_top`.
* `Module.isProgenerator_tfae`, `Module.isProgenerator_iff_faithfulSMul`,
  `Module.isProgenerator_iff_faithfullyFlat`.
* `Module.endTensorEndAlgEquiv`, `Module.mulLeftRight_end_bijective`,
  `Algebra.IsCentral.moduleEnd_of_isGenerator`, `Algebra.IsCentral.moduleEnd_of_isProgenerator`,
  `IsAzumaya.moduleEnd_of_isProgenerator`, `IsAzumaya.moduleEnd`.
* `Module.toHomTensor`, `Module.homTensorEquiv`, `MoritaEquivalence.moduleEnd`,
  `IsMoritaEquivalent.moduleEnd`.
* `Prod.instModuleProd`, `Module.exists_nontrivial_isProgenerator_not_free`,
  `Module.exists_nontrivial_finite_projective_not_isProgenerator`,
  `Module.traceIdeal_int_rat`, `Module.not_isGenerator_int_rat`.
-/

public section

open CategoryTheory
open scoped TensorProduct ModuleCat.Algebra

/-! ### Progenerators, permanence properties, and trace ideals -/

namespace Module

section Semiring

variable (R P : Type*) [Semiring R] [AddCommMonoid P] [Module R P]

/-- A module `P` over a semiring `R` is a **progenerator** when it is finitely generated
(`Module.Finite R P`), projective (`Module.Projective R P`), and a categorical generator
(`TauCeti.Module.IsGenerator R P`). -/
class IsProgenerator : Prop extends
    Module.Finite R P, Module.Projective R P, TauCeti.Module.IsGenerator R P

variable {R P}

/-- A module is a progenerator if and only if it is finite, projective, and a generator. -/
@[simp, grind =]
theorem isProgenerator_iff :
    Module.IsProgenerator R P ↔
      Module.Finite R P ∧ Module.Projective R P ∧ TauCeti.Module.IsGenerator R P :=
  ⟨fun h ↦ ⟨h.toFinite, h.toProjective, h.toIsGenerator⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦
      let _ := h₁; let _ := h₂; { toIsGenerator := h₃ }⟩

namespace IsProgenerator

/-- A module linearly equivalent to a progenerator is a progenerator. -/
theorem of_linearEquiv {Q : Type*} [AddCommMonoid Q] [Module R Q] [Module.IsProgenerator R P]
    (e : P ≃ₗ[R] Q) : Module.IsProgenerator R Q :=
  let _ : Module.Finite R Q := .equiv e
  let _ : Module.Projective R Q := .of_equiv e
  let _ : TauCeti.Module.IsGenerator R Q := .of_linearEquiv e.symm
  {}

variable (R) in
/-- The regular left module `R` over any semiring `R` is a progenerator. -/
instance self : Module.IsProgenerator R R where

/-- A finite free `R`-module `P` is a progenerator whenever `P` is nontrivial or `R` is a
subsingleton. -/
theorem of_free [Module.Free R P] [Module.Finite R P] (h : Nontrivial P ∨ Subsingleton R) :
    Module.IsProgenerator R P := by
  have hgen : TauCeti.Module.IsGenerator R P := by
    rcases h with _ | _
    · infer_instance
    · exact ⟨0, Fin.elim0, Fin.elim0, Subsingleton.elim _ _⟩
  exact { toIsGenerator := hgen }

/-- Every nontrivial finite free module over a semiring is a progenerator. -/
instance of_free_nontrivial [Module.Free R P] [Module.Finite R P] [Nontrivial P] :
    Module.IsProgenerator R P :=
  of_free (Or.inl inferInstance)

variable (R) in
/-- For any positive natural number `n` (`[NeZero n]`), the finite free module `Fin n → R` is a
progenerator over `R`. -/
instance pi_fin (n : ℕ) [NeZero n] : Module.IsProgenerator R (Fin n → R) :=
  have : TauCeti.Module.IsGenerator R (Fin n → R) :=
    .of_surjective (LinearMap.proj (0 : Fin n)) fun r ↦ ⟨fun _ ↦ r, rfl⟩
  {}

/-- A binary product of finite projective modules whose first factor is a progenerator is a
progenerator. -/
instance prod_left {Q : Type*} [AddCommMonoid Q] [Module R Q]
    [Module.IsProgenerator R P] [Module.Finite R Q] [Module.Projective R Q] :
    Module.IsProgenerator R (P × Q) where

/-- A binary product of finite projective modules whose second factor is a progenerator is a
progenerator. -/
instance prod_right {Q : Type*} [AddCommMonoid Q] [Module R Q]
    [Module.Finite R P] [Module.Projective R P] [Module.IsProgenerator R Q] :
    Module.IsProgenerator R (P × Q) where

end IsProgenerator

end Semiring

end Module

/-- Linear equivalences preserve `Module.IsProgenerator`. -/
theorem LinearEquiv.isProgenerator_iff {R P Q : Type*} [Semiring R]
    [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q] (e : P ≃ₗ[R] Q) :
    Module.IsProgenerator R P ↔ Module.IsProgenerator R Q :=
  ⟨fun _ ↦ Module.IsProgenerator.of_linearEquiv e,
    fun _ ↦ Module.IsProgenerator.of_linearEquiv e.symm⟩

namespace Module

section TraceIdealAndCommSemiring

variable (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Over a commutative semiring `R`, the trace ideal `Module.traceIdeal R M` coincides with the
range of the natural contraction pairing `contractLeft R M : Module.Dual R M ⊗[R] M →ₗ[R] R`. -/
theorem traceIdeal_eq_range_contractLeft :
    Module.traceIdeal R M = LinearMap.range (contractLeft R M) := by
  apply le_antisymm
  · rw [Module.traceIdeal_le_iff]
    intro φ m
    exact ⟨φ ⊗ₜ[R] m, rfl⟩
  · rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.inductionOn with
    | tmul φ m => exact Module.apply_mem_traceIdeal φ m
    | add x y ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy

variable {R M} in
/-- Membership characterization of `Module.traceIdeal R M` via `contractLeft R M`. -/
theorem mem_traceIdeal_iff_exists_contractLeft {r : R} :
    r ∈ Module.traceIdeal R M ↔ ∃ z : Module.Dual R M ⊗[R] M, contractLeft R M z = r := by
  rw [traceIdeal_eq_range_contractLeft, LinearMap.mem_range]

namespace IsProgenerator

variable {R}
variable {P Q : Type*} [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q]

/-- Every invertible `R`-module (`Module.Invertible R P`) in the Picard group of a commutative
semiring `R` is a progenerator. -/
instance of_invertible [Module.Invertible R P] : Module.IsProgenerator R P := by
  have hgen : TauCeti.Module.IsGenerator R P := by
    rw [Module.isGenerator_iff_traceIdeal_eq_top, Module.traceIdeal_eq_range_contractLeft,
      LinearMap.range_eq_top]
    exact (Module.Invertible.bijective (R := R) (M := P)).2
  exact { toIsGenerator := hgen }

/-- The tensor product of two generators over a commutative semiring is a generator. -/
theorem _root_.TauCeti.Module.IsGenerator.tensorProduct
    [TauCeti.Module.IsGenerator R P] [TauCeti.Module.IsGenerator R Q] :
    TauCeti.Module.IsGenerator R (P ⊗[R] Q) := by
  obtain ⟨m, φ, p, hp⟩ := TauCeti.Module.IsGenerator.exists_sum_eq_one (R := R) (M := P)
  obtain ⟨n, ψ, q, hq⟩ := TauCeti.Module.IsGenerator.exists_sum_eq_one (R := R) (M := Q)
  let e := finProdFinEquiv (m := m) (n := n)
  refine ⟨m * n, fun k ↦ TensorProduct.dualDistrib R P Q (φ (e.symm k).1 ⊗ₜ ψ (e.symm k).2),
    fun k ↦ p (e.symm k).1 ⊗ₜ q (e.symm k).2, ?_⟩
  have hsum : ∑ k : Fin (m * n),
      φ (e.symm k).1 (p (e.symm k).1) * ψ (e.symm k).2 (q (e.symm k).2) =
      ∑ ij : Fin m × Fin n, φ ij.1 (p ij.1) * ψ ij.2 (q ij.2) :=
    Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
  simp only [TensorProduct.dualDistrib_apply]
  rw [hsum, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, hq, mul_one, hp]

/-- The tensor product `P ⊗[R] Q` of two progenerators over a commutative semiring `R` is a
progenerator. -/
instance tensorProduct [Module.IsProgenerator R P] [Module.IsProgenerator R Q] :
    Module.IsProgenerator R (P ⊗[R] Q) :=
  have : TauCeti.Module.IsGenerator R (P ⊗[R] Q) := .tensorProduct
  {}

/-- The linear dual `Module.Dual R P` of any generator `P` over a commutative semiring `R` is a
generator. -/
theorem _root_.TauCeti.Module.IsGenerator.dual [TauCeti.Module.IsGenerator R P] :
    TauCeti.Module.IsGenerator R (Module.Dual R P) := by
  obtain ⟨n, φ, p, hp⟩ := TauCeti.Module.IsGenerator.exists_sum_eq_one (R := R) (M := P)
  exact ⟨n, fun i ↦ Module.Dual.eval R P (p i), φ, hp⟩

/-- The linear dual `Module.Dual R P` of a progenerator `P` over a commutative semiring `R` is a
progenerator. -/
instance dual [Module.IsProgenerator R P] : Module.IsProgenerator R (Module.Dual R P) :=
  have : TauCeti.Module.IsGenerator R (Module.Dual R P) := .dual
  {}

/-- Base change preserves generators: for any algebra `S` (not necessarily commutative) over a
commutative semiring `R` and any generator `P` over `R`, `S ⊗[R] P` is a left `S`-generator. -/
theorem _root_.TauCeti.Module.IsGenerator.baseChange (S : Type*) [Semiring S] [Algebra R S]
    [TauCeti.Module.IsGenerator R P] :
    TauCeti.Module.IsGenerator S (S ⊗[R] P) := by
  obtain ⟨n, φ, p, hp⟩ := TauCeti.Module.IsGenerator.exists_sum_eq_one (R := R) (M := P)
  let Φ : Fin n → (S ⊗[R] P →ₗ[S] S) := fun i ↦
    (TensorProduct.AlgebraTensorModule.rid R S S).toLinearMap ∘ₗ
      TensorProduct.AlgebraTensorModule.map (LinearMap.id (R := S) (M := S)) (φ i)
  refine ⟨n, Φ, fun i ↦ (1 : S) ⊗ₜ[R] p i, ?_⟩
  have hterm : ∀ i : Fin n, Φ i ((1 : S) ⊗ₜ[R] p i) = algebraMap R S (φ i (p i)) := fun i ↦ by
    simp [Φ, Algebra.algebraMap_eq_smul_one]
  simp_rw [hterm, ← map_sum, hp, map_one]

/-- Base change preserves progenerators: for any algebra `S` (not necessarily commutative) over a
commutative semiring `R` and any progenerator `P` over `R`, `S ⊗[R] P` is a left
`S`-progenerator. -/
instance baseChange (S : Type*) [Semiring S] [Algebra R S] [Module.IsProgenerator R P] :
    Module.IsProgenerator S (S ⊗[R] P) :=
  have : TauCeti.Module.IsGenerator S (S ⊗[R] P) := .baseChange S
  {}

end IsProgenerator

end TraceIdealAndCommSemiring

/-! ### Five-way characterization of finite projective progenerators -/

section ProgeneratorTFAE

variable (R P : Type*) [CommRing R] [AddCommGroup P] [Module R P]
  [Module.Finite R P] [Module.Projective R P]

/-- **Five-way characterization of progenerators.** For a finitely generated projective module `P`
over a commutative ring `R`, the following are equivalent:
1. `P` is a progenerator (`Module.IsProgenerator R P`), i.e. its trace ideal is `⊤`;
2. `P` is a faithful `R`-module (`FaithfulSMul R P`);
3. `P` is faithfully flat over `R` (`Module.FaithfullyFlat R P`);
4. every maximal residue fiber `(R ⧸ m.asIdeal) ⊗[R] P` is nontrivial;
5. every prime localization fiber `Localization.AtPrime p.asIdeal ⊗[R] P` is nontrivial. -/
theorem isProgenerator_tfae :
    [Module.IsProgenerator R P,
      FaithfulSMul R P,
      Module.FaithfullyFlat R P,
      ∀ m : MaximalSpectrum R, Nontrivial ((R ⧸ m.asIdeal) ⊗[R] P),
      ∀ p : PrimeSpectrum R, Nontrivial (Localization.AtPrime p.asIdeal ⊗[R] P)].TFAE := by
  tfae_have 1 → 2 := fun h ↦ by
    have : TauCeti.Module.IsGenerator R P := h.toIsGenerator
    infer_instance
  tfae_have 2 → 1 := fun _ ↦
    { toIsGenerator := Module.isGenerator_iff_faithfulSMul.mpr inferInstance }
  tfae_have 1 → 3 := fun h ↦ by
    refine { submodule_ne_top := fun m hm htop ↦ hm.ne_top ?_ }
    obtain ⟨n, φ, x, h1⟩ := h.exists_sum_eq_one
    rw [Ideal.eq_top_iff_one, ← h1]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hxi : x i ∈ m • (⊤ : Submodule R P) := htop.symm ▸ trivial
    refine Submodule.smul_induction_on hxi ?_ ?_
    · intro r hr y _
      simpa using Ideal.mul_mem_right (φ i y) m hr
    · intro a b ha hb
      rw [map_add]
      exact Ideal.add_mem m ha hb
  tfae_have 3 → 2 := fun _ ↦
    { eq_of_smul_eq_smul := fun {r s} hrs ↦ by
        have hf : DistribSMul.toLinearMap R R r - DistribSMul.toLinearMap R R s = 0 := by
          rw [Module.FaithfullyFlat.zero_iff_lTensor_zero R P]
          apply TensorProduct.ext'
          intro p x
          change p ⊗ₜ[R] (r * x - s * x) = 0
          rw [← sub_mul, ← smul_eq_mul, ← TensorProduct.smul_tmul, sub_smul, hrs, sub_self,
            TensorProduct.zero_tmul]
        simpa [sub_eq_zero] using LinearMap.congr_fun hf 1 }
  tfae_have 3 → 4 := fun _ m ↦ by
    have : Nontrivial (R ⧸ m.asIdeal) := Ideal.Quotient.nontrivial_iff.mpr m.isMaximal.ne_top
    infer_instance
  tfae_have 4 → 3 := fun h ↦ by
    refine { submodule_ne_top := fun m hm htop ↦ ?_ }
    have : Nontrivial ((R ⧸ m) ⊗[R] P) := h ⟨m, hm⟩
    have : Subsingleton (P ⧸ m • (⊤ : Submodule R P)) :=
      Submodule.Quotient.subsingleton_iff.mpr htop
    have hsub : Subsingleton ((R ⧸ m) ⊗[R] P) :=
      (TensorProduct.quotTensorEquivQuotSMul P m).subsingleton
    exact not_subsingleton ((R ⧸ m) ⊗[R] P) hsub
  tfae_have 3 → 5 := fun _ _ ↦ inferInstance
  tfae_have 5 → 4 := fun h m ↦ by
    have hmem : (⟨m.asIdeal, m.isMaximal.isPrime⟩ : PrimeSpectrum R) ∈ Module.support R P := by
      rw [Module.mem_support_iff,
        (LocalizedModule.equivTensorProduct m.asIdeal.primeCompl P).toEquiv.nontrivial_congr]
      exact h ⟨m.asIdeal, m.isMaximal.isPrime⟩
    have hzl : (⟨m.asIdeal, m.isMaximal.isPrime⟩ : PrimeSpectrum R) ∈
        PrimeSpectrum.zeroLocus (m.asIdeal : Set R) := fun _ hx ↦ hx
    have hq : (⟨m.asIdeal, m.isMaximal.isPrime⟩ : PrimeSpectrum R) ∈
        Module.support R (P ⧸ (m.asIdeal • ⊤ : Submodule R P)) := by
      rw [Module.support_quotient]
      exact ⟨hmem, hzl⟩
    have : Nontrivial (P ⧸ (m.asIdeal • ⊤ : Submodule R P)) :=
      Module.nonempty_support_iff.mp ⟨_, hq⟩
    exact (TensorProduct.quotTensorEquivQuotSMul P m.asIdeal).toEquiv.nontrivial
  tfae_finish

variable {R P}

/-- A finitely generated projective module over a commutative ring is a progenerator if and only if
it is faithful. -/
theorem isProgenerator_iff_faithfulSMul :
    Module.IsProgenerator R P ↔ FaithfulSMul R P :=
  (Module.isProgenerator_tfae R P).out 1 2 rfl rfl

/-- A finitely generated projective module over a commutative ring is a progenerator if and only if
it is faithfully flat. -/
theorem isProgenerator_iff_faithfullyFlat :
    Module.IsProgenerator R P ↔ Module.FaithfullyFlat R P :=
  (Module.isProgenerator_tfae R P).out 1 3 rfl rfl

end ProgeneratorTFAE

end Module

namespace IsAzumaya

/-- Every Azumaya algebra `A` over a commutative ring `R` is a progenerator as an `R`-module. -/
instance isProgenerator (R A : Type*) [CommRing R] [Ring A] [Algebra R A] [IsAzumaya R A] :
    Module.IsProgenerator R A :=
  (Module.isProgenerator_iff_faithfulSMul (R := R) (P := A)).mpr inferInstance

/-- Every Azumaya algebra `A` over a commutative ring `R` is faithfully flat over `R`. -/
instance faithfullyFlat (R A : Type*) [CommRing R] [Ring A] [Algebra R A] [IsAzumaya R A] :
    Module.FaithfullyFlat R A :=
  (Module.isProgenerator_iff_faithfullyFlat (R := R) (P := A)).mp inferInstance

end IsAzumaya

/-! ### Endomorphism algebra Azumaya theorem -/

section EndomorphismAzumaya

namespace Module

variable (R : Type*) [CommSemiring R]
  (P Q : Type*) [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q]
  [Module.Finite R P] [Module.Projective R P] [Module.Finite R Q] [Module.Projective R Q]

/-- For finite projective modules `P` and `Q` over a commutative semiring `R`, the canonical
map sending `f ⊗ₜ g` to `TensorProduct.map f g` is an `R`-algebra isomorphism
`Module.End R P ⊗[R] Module.End R Q ≃ₐ[R] Module.End R (P ⊗[R] Q)`. -/
noncomputable def endTensorEndAlgEquiv :
    Module.End R P ⊗[R] Module.End R Q ≃ₐ[R] Module.End R (P ⊗[R] Q) :=
  Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct
    (homTensorHomEquiv R P Q P Q)
    (fun _ _ _ _ ↦ by ext p q; simp)
    (by ext p q; simp)

/-- Definitional characterization of `Module.endTensorEndAlgEquiv` via `homTensorHomEquiv`. -/
theorem endTensorEndAlgEquiv_def :
    endTensorEndAlgEquiv R P Q =
      Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct
        (homTensorHomEquiv R P Q P Q)
        (fun _ _ _ _ ↦ by ext p q; simp)
        (by ext p q; simp) :=
  (rfl)

/-- Evaluating `Module.endTensorEndAlgEquiv R P Q (f ⊗ₜ g)` on a pure tensor `p ⊗ₜ q` yields
`f p ⊗ₜ g q`. -/
@[simp, grind =]
theorem endTensorEndAlgEquiv_tmul_apply_tmul (f : Module.End R P) (g : Module.End R Q)
    (p : P) (q : Q) :
    endTensorEndAlgEquiv R P Q (f ⊗ₜ g) (p ⊗ₜ q) = f p ⊗ₜ g q :=
  (rfl)

/-- The underlying `R`-linear equivalence of `Module.endTensorEndAlgEquiv R P Q` is
`homTensorHomEquiv R P Q P Q`. -/
@[simp]
theorem endTensorEndAlgEquiv_toLinearEquiv :
    (endTensorEndAlgEquiv R P Q).toLinearEquiv = homTensorHomEquiv R P Q P Q :=
  (rfl)

end Module

namespace Module

variable (R P : Type*) [CommSemiring R] [AddCommMonoid P] [Module R P]
  [Module.Finite R P] [Module.Projective R P]

/-- For **every** finite projective module `P` over a commutative semiring `R` (without any
faithfulness or generator hypothesis), the enveloping multiplication map
`AlgHom.mulLeftRight R (Module.End R P)` is bijective. -/
theorem mulLeftRight_end_bijective :
    Function.Bijective (AlgHom.mulLeftRight R (Module.End R P)) := by
  let e1 : Module.End R P ⊗[R] (Module.End R P)ᵐᵒᵖ ≃ₐ[R]
      Module.End R P ⊗[R] Module.End R (Module.Dual R P) :=
    Algebra.TensorProduct.congr AlgEquiv.refl (Module.dualEndAlgEquiv R P)
  let e2 : Module.End R P ⊗[R] Module.End R (Module.Dual R P) ≃ₐ[R]
      Module.End R (P ⊗[R] Module.Dual R P) :=
    Module.endTensorEndAlgEquiv R P (Module.Dual R P)
  let eP : P ⊗[R] Module.Dual R P ≃ₗ[R] Module.End R P :=
    TensorProduct.comm R P (Module.Dual R P) ≪≫ₗ dualTensorHomEquiv R P P
  let e3 : Module.End R (P ⊗[R] Module.Dual R P) ≃ₐ[R] Module.End R (Module.End R P) :=
    eP.conjAlgEquiv R
  suffices h : (AlgHom.mulLeftRight R (Module.End R P)).toLinearMap =
      (e1.trans (e2.trans e3)).toLinearMap by
    rw [show (AlgHom.mulLeftRight R (Module.End R P) : _ → _) =
      (AlgHom.mulLeftRight R (Module.End R P)).toLinearMap from rfl, h]
    exact (e1.trans (e2.trans e3)).bijective
  apply TensorProduct.ext'
  intro f g
  apply LinearMap.ext
  intro h
  obtain ⟨z, rfl⟩ := eP.surjective h
  induction z using TensorProduct.inductionOn with
  | tmul p φ => apply LinearMap.ext; intro x; simp [e1, e2, e3, eP]
  | add z₁ z₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]

end Module

namespace Algebra.IsCentral

/-- For any generator `P` over a commutative semiring `R`, the endomorphism algebra
`Module.End R P` is central over `R` by the double centralizer property of generators. -/
instance moduleEnd_of_isGenerator (R P : Type*) [CommSemiring R] [AddCommMonoid P] [Module R P]
    [TauCeti.Module.IsGenerator R P] :
    Algebra.IsCentral R (Module.End R P) where
  out f hf := by
    rw [Subalgebra.mem_center_iff] at hf
    let g : Module.End (Module.End R P) P :=
      { toFun := f
        map_add' := f.map_add'
        map_smul' := fun h x ↦ DFunLike.congr_fun (hf h).symm x }
    obtain ⟨r, hr⟩ := (TauCeti.toModuleEnd_moduleEnd_bijective_of_isGenerator R P).2 g
    rw [Algebra.mem_bot]
    exact ⟨r, LinearMap.ext fun x ↦ DFunLike.congr_fun hr x⟩

/-- For any progenerator `P` over a commutative semiring `R`, the endomorphism algebra
`Module.End R P` is central over `R`. -/
theorem moduleEnd_of_isProgenerator (R P : Type*) [CommSemiring R] [AddCommMonoid P] [Module R P]
    [Module.IsProgenerator R P] :
    Algebra.IsCentral R (Module.End R P) :=
  inferInstance

end Algebra.IsCentral

namespace IsAzumaya

/-- **Endomorphism Azumaya theorem.** For any progenerator `P` over a commutative semiring `R`, the
endomorphism algebra `Module.End R P` is an Azumaya `R`-algebra. -/
instance moduleEnd_of_isProgenerator (R P : Type*) [CommSemiring R] [AddCommMonoid P] [Module R P]
    [Module.IsProgenerator R P] :
    IsAzumaya R (Module.End R P) := by
  let eEnd : Module.Dual R P ⊗[R] P ≃ₗ[R] Module.End R P := dualTensorHomEquiv R P P
  have _ : Module.Finite R (Module.End R P) := .equiv eEnd
  have _ : Module.Projective R (Module.End R P) := .of_equiv eEnd
  have _ : FaithfulSMul R (Module.End R P) :=
    { eq_of_smul_eq_smul := fun {r s} hrs ↦
        eq_of_smul_eq_smul (α := P) fun p ↦ by
          simpa using DFunLike.congr_fun (hrs (LinearMap.id : Module.End R P)) p }
  exact { bij := Module.mulLeftRight_end_bijective R P }

/-- For any finitely generated, projective, faithful `R`-module `P` over a commutative ring `R`, the
endomorphism algebra `Module.End R P` is an Azumaya `R`-algebra. -/
theorem moduleEnd (R P : Type*) [CommRing R] [AddCommGroup P] [Module R P]
    [Module.Finite R P] [Module.Projective R P] [FaithfulSMul R P] :
    IsAzumaya R (Module.End R P) :=
  have : Module.IsProgenerator R P :=
    (Module.isProgenerator_iff_faithfulSMul (R := R) (P := P)).mpr inferInstance
  inferInstance

end IsAzumaya

end EndomorphismAzumaya

/-! ### Morita equivalence between `R` and `Module.End R P` -/

namespace Module

section UnitEquiv

variable (R P N : Type*) [CommSemiring R] [AddCommMonoid P] [Module R P]
  [AddCommMonoid N] [Module R N]

/-- The natural `R`-linear unit map `N →ₗ[R] (P →ₗ[Module.End R P] P ⊗[R] N)` sending `n` to
`p ↦ p ⊗ₜ[R] n`. -/
def toHomTensor : N →ₗ[R] (P →ₗ[Module.End R P] P ⊗[R] N) where
  toFun n :=
    { toFun p := p ⊗ₜ[R] n
      map_add' p₁ p₂ := TensorProduct.add_tmul p₁ p₂ n
      map_smul' _ _ := rfl }
  map_add' n₁ n₂ := by ext p; exact TensorProduct.tmul_add p n₁ n₂
  map_smul' r n := by ext p; exact TensorProduct.tmul_smul r p n

/-- Definitional equation for `Module.toHomTensor`. -/
theorem toHomTensor_def (n : N) :
    toHomTensor R P N n =
      { toFun p := p ⊗ₜ[R] n
        map_add' p₁ p₂ := TensorProduct.add_tmul p₁ p₂ n
        map_smul' _ _ := rfl } :=
  (rfl)

/-- Evaluating `Module.toHomTensor R P N n` at `p : P` gives the pure tensor `p ⊗ₜ[R] n`. -/
@[simp, grind =]
theorem toHomTensor_apply_apply (n : N) (p : P) :
    toHomTensor R P N n p = p ⊗ₜ[R] n :=
  (rfl)

/-- When `P` is a generator over a commutative semiring `R`, the unit map
`Module.toHomTensor R P N : N →ₗ[R] (P →ₗ[Module.End R P] P ⊗[R] N)` is bijective for every
`R`-module `N`. -/
theorem toHomTensor_bijective [TauCeti.Module.IsGenerator R P] :
    Function.Bijective (toHomTensor R P N) := by
  obtain ⟨n, φ, m, h1⟩ := TauCeti.Module.IsGenerator.exists_sum_eq_one (R := R) (M := P)
  let inv : (P →ₗ[Module.End R P] P ⊗[R] N) → N := fun T ↦
    ∑ i : Fin n, TensorProduct.lid R N ((φ i).rTensor N (T (m i)))
  have hleft : Function.LeftInverse inv (toHomTensor R P N) := fun x ↦ by
    simp [inv, ← Finset.sum_smul, h1]
  have hright : Function.RightInverse inv (toHomTensor R P N) := fun T ↦ by
    ext p
    simp only [inv, toHomTensor_apply_apply, TensorProduct.tmul_sum]
    have key : ∀ (i : Fin n) (z : P ⊗[R] N),
        p ⊗ₜ[R] TensorProduct.lid R N ((φ i).rTensor N z) =
          TensorProduct.AlgebraTensorModule.map ((φ i).smulRight p)
            (LinearMap.id (R := R) (M := N)) z := by
      intro i z
      induction z using TensorProduct.inductionOn with
      | tmul q x => simp [TensorProduct.smul_tmul]
      | add z₁ z₂ ih₁ ih₂ => simp [map_add, TensorProduct.tmul_add, ih₁, ih₂]
    simp_rw [key]
    have hT : ∀ i : Fin n,
        TensorProduct.AlgebraTensorModule.map ((φ i).smulRight p)
            (LinearMap.id (R := R) (M := N)) (T (m i)) =
          T (((φ i).smulRight p : Module.End R P) • m i) :=
      fun i ↦ (T.map_smul ((φ i).smulRight p : Module.End R P) (m i)).symm
    simp_rw [hT, ← map_sum]
    congr 1
    simp [Module.End.smul_def, ← Finset.sum_smul, h1]
  exact ⟨hleft.injective, hright.surjective⟩

/-- The Morita unit `R`-linear equivalence `N ≃ₗ[R] (P →ₗ[Module.End R P] P ⊗[R] N)` for any
generator `P` over a commutative semiring `R`. -/
noncomputable def homTensorEquiv [TauCeti.Module.IsGenerator R P] :
    N ≃ₗ[R] (P →ₗ[Module.End R P] P ⊗[R] N) :=
  LinearEquiv.ofBijective (toHomTensor R P N) (toHomTensor_bijective R P N)

/-- Definitional characterization of `Module.homTensorEquiv` via `Module.toHomTensor`. -/
theorem homTensorEquiv_def [TauCeti.Module.IsGenerator R P] :
    homTensorEquiv R P N =
      LinearEquiv.ofBijective (toHomTensor R P N) (toHomTensor_bijective R P N) :=
  (rfl)

/-- Evaluating `Module.homTensorEquiv R P N n` at `p : P` gives the pure tensor `p ⊗ₜ[R] n`. -/
@[simp, grind =]
theorem homTensorEquiv_apply_apply [TauCeti.Module.IsGenerator R P] (n : N) (p : P) :
    homTensorEquiv R P N n p = p ⊗ₜ[R] n :=
  (rfl)

end UnitEquiv

end Module

section MoritaModuleEnd

universe u

/-- Internal type synonym equipping a left `Module.End R P`-module `M` with its induced compatible
`R`-module structure without introducing global instance diamonds. -/
private def EndScalarMod (_R _P M : Type u) : Type u := M

section EndScalarModInstances

variable {R P M : Type u} [CommRing R] [AddCommGroup P] [Module R P]
  [AddCommGroup M] [Module (Module.End R P) M]

private instance : AddCommGroup (EndScalarMod R P M) :=
  inferInstanceAs (AddCommGroup M)

private instance : Module (Module.End R P) (EndScalarMod R P M) :=
  inferInstanceAs (Module (Module.End R P) M)

private instance : Module R (EndScalarMod R P M) :=
  Module.compHom M (algebraMap R (Module.End R P))

private instance : IsScalarTower R (Module.End R P) (EndScalarMod R P M) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

variable (R P M) in
private def endScalarModEquiv : EndScalarMod R P M ≃ₗ[Module.End R P] M :=
  LinearEquiv.refl (Module.End R P) M

end EndScalarModInstances

private lemma bijective_lsmul_moduleEnd (R P : Type u) [CommRing R] [AddCommGroup P] [Module R P] :
    Function.Bijective
      (Algebra.lsmul R R P : Module.End R P →ₐ[R] Module.End R P) := by
  have h : (Algebra.lsmul R R P : Module.End R P →ₐ[R] Module.End R P) = AlgHom.id R _ := by
    ext; rfl
  rw [h]
  exact Function.bijective_id

private noncomputable def toModuleEndFunctor (R P : Type u) [CommRing R] [AddCommGroup P]
    [Module R P] : ModuleCat R ⥤ ModuleCat (Module.End R P) where
  obj N := ModuleCat.of (Module.End R P) (P ⊗[R] N)
  map f := ModuleCat.ofHom
    (TensorProduct.AlgebraTensorModule.lTensor (Module.End R P) P f.hom)
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp

private noncomputable def fromModuleEndFunctor (R P : Type u) [CommRing R] [AddCommGroup P]
    [Module R P] : ModuleCat (Module.End R P) ⥤ ModuleCat R where
  obj M := ModuleCat.of R (P →ₗ[Module.End R P] EndScalarMod R P M)
  map {M₁ M₂} g := ModuleCat.ofHom
    (LinearMap.compRight (M := P) R
      ((endScalarModEquiv R P M₂).symm.toLinearMap ∘ₗ g.hom ∘ₗ
        (endScalarModEquiv R P M₁).toLinearMap))
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

private def endScalarModTensorHomEquiv (R P N : Type u) [CommRing R] [AddCommGroup P] [Module R P]
    [AddCommGroup N] [Module R N] :
    (P →ₗ[Module.End R P] P ⊗[R] N) ≃ₗ[R]
      (P →ₗ[Module.End R P] EndScalarMod R P (P ⊗[R] N)) where
  toFun T := (endScalarModEquiv R P (P ⊗[R] N)).symm.toLinearMap ∘ₗ T
  invFun T := (endScalarModEquiv R P (P ⊗[R] N)).toLinearMap ∘ₗ T
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_smul' r T := by
    ext p
    change r • T p = algebraMap R (Module.End R P) r • T p
    exact (IsScalarTower.algebraMap_smul (Module.End R P) r (T p)).symm

private noncomputable def moduleEndUnitIso (R P : Type u) [CommRing R] [AddCommGroup P]
    [Module R P] [Module.IsProgenerator R P] :
    𝟭 (ModuleCat R) ≅ toModuleEndFunctor R P ⋙ fromModuleEndFunctor R P :=
  NatIso.ofComponents
    (fun N ↦ LinearEquiv.toModuleIso (X₁ := N)
      (X₂ := (toModuleEndFunctor R P ⋙ fromModuleEndFunctor R P).obj N)
      (Module.homTensorEquiv R P N ≪≫ₗ endScalarModTensorHomEquiv R P N))
    (fun _ ↦ by apply ModuleCat.hom_ext; ext _; rfl)

private noncomputable def moduleEndCounitIso (R P : Type u) [CommRing R] [AddCommGroup P]
    [Module R P] [Module.IsProgenerator R P] :
    fromModuleEndFunctor R P ⋙ toModuleEndFunctor R P ≅ 𝟭 (ModuleCat (Module.End R P)) :=
  NatIso.ofComponents
    (fun M ↦ LinearEquiv.toModuleIso
      (X₁ := (fromModuleEndFunctor R P ⋙ toModuleEndFunctor R P).obj M) (X₂ := M)
      (TauCeti.isotypicTensorEquivOfBijective
        (M := EndScalarMod R P M) (bijective_lsmul_moduleEnd R P) ≪≫ₗ
        endScalarModEquiv R P M))
    (fun {M₁ M₂} g ↦ by
      apply ModuleCat.hom_ext
      apply TensorProduct.AlgebraTensorModule.curry_injective
      ext p (T : P →ₗ[Module.End R P] EndScalarMod R P M₁)
      change endScalarModEquiv R P M₂
          (TauCeti.isotypicTensorEquivOfBijective
            (M := EndScalarMod R P M₂) (bijective_lsmul_moduleEnd R P)
            (p ⊗ₜ[R] ((endScalarModEquiv R P M₂).symm.toLinearMap ∘ₗ g.hom ∘ₗ
              (endScalarModEquiv R P M₁).toLinearMap ∘ₗ T))) =
        g.hom (endScalarModEquiv R P M₁
          (TauCeti.isotypicTensorEquivOfBijective
            (M := EndScalarMod R P M₁) (bijective_lsmul_moduleEnd R P) (p ⊗ₜ[R] T)))
      rw [TauCeti.isotypicTensorEquivOfBijective_apply, TauCeti.isotypicEval_tmul,
        TauCeti.isotypicTensorEquivOfBijective_apply, TauCeti.isotypicEval_tmul]
      rfl)

/-- **Morita theorem for progenerators.** For any progenerator `P` over a commutative ring `R`,
tensoring with `P` (`N ↦ P ⊗[R] N`) and taking `Module.End R P`-linear maps out of `P`
(`M ↦ P →ₗ[Module.End R P] M`) form an explicit `R`-linear Morita equivalence between `R` and
`Module.End R P`, with unit `Module.homTensorEquiv` and counit
`TauCeti.isotypicTensorEquivOfBijective`. -/
noncomputable def MoritaEquivalence.moduleEnd (R P : Type u) [CommRing R] [AddCommGroup P]
    [Module R P] [Module.IsProgenerator R P] :
    MoritaEquivalence R R (Module.End R P) where
  eqv :=
    { functor := toModuleEndFunctor R P
      inverse := fromModuleEndFunctor R P
      unitIso := moduleEndUnitIso R P
      counitIso := moduleEndCounitIso R P
      functor_unitIso_comp := fun N ↦ by
        apply ModuleCat.hom_ext
        apply TensorProduct.AlgebraTensorModule.curry_injective
        ext p x
        change endScalarModEquiv R P (P ⊗[R] N)
            (TauCeti.isotypicTensorEquivOfBijective (M := EndScalarMod R P (P ⊗[R] N))
              (bijective_lsmul_moduleEnd R P)
              (p ⊗ₜ[R] endScalarModTensorHomEquiv R P N (Module.homTensorEquiv R P N x))) =
          p ⊗ₜ[R] x
        rw [TauCeti.isotypicTensorEquivOfBijective_apply, TauCeti.isotypicEval_tmul]
        exact Module.homTensorEquiv_apply_apply R P N x p }
  linear :=
    { map_smul := fun f r ↦ by
        apply ModuleCat.hom_ext
        apply TensorProduct.AlgebraTensorModule.curry_injective
        ext p x
        change p ⊗ₜ[R] (r • f.hom x) = algebraMap R (Module.End R P) r • (p ⊗ₜ[R] f.hom x)
        rw [← TensorProduct.smul_tmul, ← IsScalarTower.algebraMap_smul (Module.End R P),
          TensorProduct.smul_tmul'] }

/-- Any commutative ring `R` is Morita equivalent over `R` to the endomorphism algebra
`Module.End R P` of any `R`-progenerator `P`. -/
theorem IsMoritaEquivalent.moduleEnd (R P : Type u) [CommRing R] [AddCommGroup P] [Module R P]
    [Module.IsProgenerator R P] :
    IsMoritaEquivalent R R (Module.End R P) :=
  ⟨⟨MoritaEquivalence.moduleEnd R P⟩⟩

end MoritaModuleEnd

/-! ### Domain-authentic `[Nontrivial]` witnesses -/

namespace Prod

/-- Componentwise module structure on `M × N` over a product semiring `R × S`, scoped to `Prod` so
it does not compete globally with diagonal `Prod.instModule`. -/
@[instance_reducible]
scoped instance instModuleProd {R S M N : Type*} [Semiring R] [Semiring S]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module S N] :
    Module (R × S) (M × N) where
  smul rs mn := (rs.1 • mn.1, rs.2 • mn.2)
  one_smul mn := Prod.ext (one_smul R mn.1) (one_smul S mn.2)
  mul_smul rs₁ rs₂ mn := Prod.ext (mul_smul rs₁.1 rs₂.1 mn.1) (mul_smul rs₁.2 rs₂.2 mn.2)
  smul_zero rs := Prod.ext (smul_zero rs.1) (smul_zero rs.2)
  smul_add rs mn₁ mn₂ := Prod.ext (smul_add rs.1 mn₁.1 mn₂.1) (smul_add rs.2 mn₁.2 mn₂.2)
  add_smul rs₁ rs₂ mn := Prod.ext (add_smul rs₁.1 rs₂.1 mn.1) (add_smul rs₁.2 rs₂.2 mn.2)
  zero_smul mn := Prod.ext (zero_smul R mn.1) (zero_smul S mn.2)

open scoped Prod in
/-- Componentwise scalar multiplication of `(r, s) : R × S` on `(m, n) : M × N` equals
`(r • m, s • n)`. -/
@[simp, grind =]
theorem moduleProd_smul_mk {R S M N : Type*} [Semiring R] [Semiring S]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module S N]
    (r : R) (s : S) (m : M) (n : N) :
    (r, s) • (m, n) = (r • m, s • n) :=
  (rfl)

end Prod

namespace Module

section ProdWitnesses

open scoped Prod

private def splitInNonFree : ℤ × (ℤ × ℤ) →ₗ[ℤ × ℤ] Fin 2 → (ℤ × ℤ) where
  toFun x i := Fin.cases (x.1, x.2.1) (fun _ ↦ ((0 : ℤ), x.2.2)) i
  map_add' x y := by funext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp
  map_smul' r x := by
    rcases r with ⟨_, _⟩; rcases x with ⟨_, ⟨_, _⟩⟩
    funext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp

private def splitOutNonFree : (Fin 2 → (ℤ × ℤ)) →ₗ[ℤ × ℤ] ℤ × (ℤ × ℤ) where
  toFun f := ((f 0).1, ((f 0).2, (f 1).2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma splitOutNonFree_comp_splitInNonFree :
    splitOutNonFree ∘ₗ splitInNonFree = LinearMap.id := by
  apply LinearMap.ext; intro _; rfl

/-- The componentwise `(ℤ × ℤ)`-module `ℤ × (ℤ × ℤ)` is a progenerator over `ℤ × ℤ` (hence its
endomorphism algebra is Azumaya over `ℤ × ℤ`). -/
theorem isProgenerator_int_prod_int_prod_int :
    Module.IsProgenerator (ℤ × ℤ) (ℤ × (ℤ × ℤ)) := by
  have _ : Module.Finite (ℤ × ℤ) (ℤ × (ℤ × ℤ)) :=
    .of_surjective splitOutNonFree
      (LinearMap.surjective_of_comp_eq_id splitInNonFree splitOutNonFree
        splitOutNonFree_comp_splitInNonFree)
  have _ : Module.Projective (ℤ × ℤ) (ℤ × (ℤ × ℤ)) :=
    .of_split splitInNonFree splitOutNonFree splitOutNonFree_comp_splitInNonFree
  let π : ℤ × (ℤ × ℤ) →ₗ[ℤ × ℤ] ℤ × ℤ :=
    { toFun x := (x.1, x.2.1), map_add' _ _ := rfl, map_smul' _ _ := rfl }
  exact { toIsGenerator := .of_surjective π fun ⟨a, b⟩ ↦ ⟨(a, (b, 0)), rfl⟩ }

/-- The progenerator `ℤ × (ℤ × ℤ)` over `ℤ × ℤ` is not free, because its underlying `ℤ`-module has
odd rank `3` whereas any finite free `(ℤ × ℤ)`-module has even `ℤ`-rank `2 * n`. -/
theorem not_free_int_prod_int_prod_int :
    ¬ Module.Free (ℤ × ℤ) (ℤ × (ℤ × ℤ)) := by
  intro _
  have : Module.IsProgenerator (ℤ × ℤ) (ℤ × (ℤ × ℤ)) := isProgenerator_int_prod_int_prod_int
  let b := Module.Free.chooseBasis (ℤ × ℤ) (ℤ × (ℤ × ℤ))
  let ι := Module.Free.ChooseBasisIndex (ℤ × ℤ) (ℤ × (ℤ × ℤ))
  have : Finite ι := Module.Finite.finite_basis b
  let _ : Fintype ι := Fintype.ofFinite ι
  let eZ : (ℤ × (ℤ × ℤ)) ≃ₗ[ℤ] (ι → (ℤ × ℤ)) :=
    { __ := b.repr.toAddEquiv.trans (Finsupp.linearEquivFunOnFinite ℤ (ℤ × ℤ) ι).toAddEquiv
      map_smul' n x := by
        have hx : n • x = ((n : ℤ), (n : ℤ)) • x := by rcases x with ⟨_, ⟨_, _⟩⟩; simp
        change (fun i ↦ b.repr (n • x) i) = n • fun i ↦ b.repr x i
        rw [hx, b.repr.map_smul]
        funext i
        ext <;> simp }
  have h1 : Module.finrank ℤ (ℤ × (ℤ × ℤ)) = 3 := by simp [Module.finrank_prod]
  have h2 : Module.finrank ℤ (ι → (ℤ × ℤ)) = Fintype.card ι * 2 := by
    simp [Module.finrank_pi_fintype, Module.finrank_prod]
  have heq := LinearEquiv.finrank_eq eZ
  omega

/-- Positive non-free `[Nontrivial]` witness: `ℤ × (ℤ × ℤ)` over `ℤ × ℤ` is a nontrivial non-free
progenerator whose endomorphism algebra is Azumaya over `ℤ × ℤ`. -/
theorem exists_nontrivial_isProgenerator_not_free :
    ∃ (R P : Type) (_ : CommRing R) (_ : Nontrivial R) (_ : AddCommGroup P) (_ : Nontrivial P)
      (_ : Module R P) (_ : Module.IsProgenerator R P),
      ¬ Module.Free R P ∧ IsAzumaya R (Module.End R P) := by
  have : Module.IsProgenerator (ℤ × ℤ) (ℤ × (ℤ × ℤ)) := isProgenerator_int_prod_int_prod_int
  exact ⟨ℤ × ℤ, ℤ × (ℤ × ℤ), inferInstance, inferInstance, inferInstance, inferInstance,
    Prod.instModuleProd, this, not_free_int_prod_int_prod_int, inferInstance⟩

private def splitInHalf : ℤ × PUnit →ₗ[ℤ × ℤ] ℤ × ℤ where
  toFun x := (x.1, 0)
  map_add' _ _ := by ext <;> simp
  map_smul' r x := by rcases r with ⟨_, _⟩; rcases x with ⟨_, ⟨⟩⟩; simp

private def splitOutHalf : ℤ × ℤ →ₗ[ℤ × ℤ] ℤ × PUnit where
  toFun y := (y.1, PUnit.unit)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma splitOutHalf_comp_splitInHalf : splitOutHalf ∘ₗ splitInHalf = LinearMap.id := by
  apply LinearMap.ext; intro _; rfl

/-- The `(ℤ × ℤ)`-module `ℤ × PUnit` is finitely generated over `ℤ × ℤ`. -/
theorem finite_int_prod_punit : Module.Finite (ℤ × ℤ) (ℤ × PUnit) :=
  .of_surjective splitOutHalf
    (LinearMap.surjective_of_comp_eq_id splitInHalf splitOutHalf splitOutHalf_comp_splitInHalf)

/-- The `(ℤ × ℤ)`-module `ℤ × PUnit` is projective over `ℤ × ℤ`. -/
theorem projective_int_prod_punit : Module.Projective (ℤ × ℤ) (ℤ × PUnit) :=
  .of_split splitInHalf splitOutHalf splitOutHalf_comp_splitInHalf

/-- The nontrivial finite projective `(ℤ × ℤ)`-module `ℤ × PUnit` is not faithful over `ℤ × ℤ`. -/
theorem not_faithfulSMul_int_prod_punit : ¬ FaithfulSMul (ℤ × ℤ) (ℤ × PUnit) := by
  intro _
  have h : ((0 : ℤ), (1 : ℤ)) = ((0 : ℤ), (0 : ℤ)) :=
    eq_of_smul_eq_smul (α := ℤ × PUnit) fun ⟨_, ⟨⟩⟩ ↦ by simp
  exact one_ne_zero (congrArg Prod.snd h)

/-- The nontrivial finite projective `(ℤ × ℤ)`-module `ℤ × PUnit` is not a progenerator over
`ℤ × ℤ`. -/
theorem not_isProgenerator_int_prod_punit : ¬ Module.IsProgenerator (ℤ × ℤ) (ℤ × PUnit) := by
  intro h
  have : TauCeti.Module.IsGenerator (ℤ × ℤ) (ℤ × PUnit) := h.toIsGenerator
  exact not_faithfulSMul_int_prod_punit inferInstance

/-- Although `AlgHom.mulLeftRight (ℤ × ℤ) (Module.End (ℤ × ℤ) (ℤ × PUnit))` is bijective, the
endomorphism algebra `Module.End (ℤ × ℤ) (ℤ × PUnit)` is not Azumaya over `ℤ × ℤ` because `(0, 1)`
acts trivially. -/
theorem not_isAzumaya_end_int_prod_punit :
    ¬ IsAzumaya (ℤ × ℤ) (Module.End (ℤ × ℤ) (ℤ × PUnit)) := by
  intro _
  have h : ((0 : ℤ), (1 : ℤ)) = ((0 : ℤ), (0 : ℤ)) :=
    eq_of_smul_eq_smul (α := Module.End (ℤ × ℤ) (ℤ × PUnit)) fun f ↦ by
      apply LinearMap.ext
      rintro ⟨a, ⟨⟩⟩
      change ((0 : ℤ), (1 : ℤ)) • f (a, PUnit.unit) = ((0 : ℤ), (0 : ℤ)) • f (a, PUnit.unit)
      rcases f (a, PUnit.unit) with ⟨_, ⟨⟩⟩
      simp
  exact one_ne_zero (congrArg Prod.snd h)

/-- Negative `[Nontrivial]` witness: `ℤ × PUnit` over `ℤ × ℤ` is a nontrivial finitely generated
projective module that is neither faithful nor a progenerator and whose endomorphism algebra is not
Azumaya over `ℤ × ℤ`. -/
theorem exists_nontrivial_finite_projective_not_isProgenerator :
    ∃ (R P : Type) (_ : CommRing R) (_ : Nontrivial R) (_ : AddCommGroup P) (_ : Nontrivial P)
      (_ : Module R P) (_ : Module.Finite R P) (_ : Module.Projective R P),
      ¬ FaithfulSMul R P ∧ ¬ Module.IsProgenerator R P ∧ ¬ IsAzumaya R (Module.End R P) :=
  ⟨ℤ × ℤ, ℤ × PUnit, inferInstance, inferInstance, inferInstance,
    ⟨((1 : ℤ), PUnit.unit), ((0 : ℤ), PUnit.unit), fun h ↦ one_ne_zero (congrArg Prod.fst h)⟩,
    Prod.instModuleProd, finite_int_prod_punit, projective_int_prod_punit,
    not_faithfulSMul_int_prod_punit, not_isProgenerator_int_prod_punit,
    not_isAzumaya_end_int_prod_punit⟩

end ProdWitnesses

section RatOverIntWitness

/-- Every `ℤ`-linear functional `ℚ →ₗ[ℤ] ℤ` vanishes identically because `ℚ` is divisible while `ℤ`
has no nonzero infinitely divisible elements. -/
theorem dual_int_rat_eq_zero (φ : Module.Dual ℤ ℚ) : φ = 0 := by
  ext q
  by_contra hne
  let n : ℕ := (φ q).natAbs + 1
  have hn_q : (n : ℚ) ≠ 0 := by positivity
  have hdiv : φ q = (n : ℤ) * φ (q / n) := by
    have hq : (n : ℤ) • (q / (n : ℚ)) = q := by
      rw [zsmul_eq_mul, Int.cast_natCast, mul_div_cancel₀ _ hn_q]
    calc φ q = φ ((n : ℤ) • (q / (n : ℚ))) := by rw [hq]
      _ = (n : ℤ) • φ (q / (n : ℚ)) := φ.map_smul (n : ℤ) (q / (n : ℚ))
      _ = (n : ℤ) * φ (q / (n : ℚ)) := zsmul_eq_mul _ _
  have hdvd : (n : ℤ) ∣ φ q := ⟨φ (q / n), hdiv⟩
  have hle : (n : ℤ).natAbs ≤ (φ q).natAbs := Int.natAbs_le_of_dvd_ne_zero hdvd hne
  omega

/-- Although `ℚ` is a faithful flat `ℤ`-module (`FaithfulSMul ℤ ℚ` and `Module.Flat ℤ ℚ`), its trace
ideal over `ℤ` is `⊥`. -/
@[simp, grind =]
theorem traceIdeal_int_rat : Module.traceIdeal ℤ ℚ = ⊥ := by
  rw [eq_bot_iff, Module.traceIdeal_le_iff]
  intro φ q
  rw [dual_int_rat_eq_zero φ, LinearMap.zero_apply, Submodule.mem_bot]

/-- The faithful flat `ℤ`-module `ℚ` is not a generator (and hence not a progenerator) over `ℤ`. -/
theorem not_isGenerator_int_rat :
    FaithfulSMul ℤ ℚ ∧ Module.Flat ℤ ℚ ∧ ¬ TauCeti.Module.IsGenerator ℤ ℚ ∧
      ¬ Module.IsProgenerator ℤ ℚ := by
  refine ⟨inferInstance, inferInstance, ?_, fun h ↦ ?_⟩
  · rw [Module.isGenerator_iff_traceIdeal_eq_top, traceIdeal_int_rat]
    exact bot_ne_top
  · have hgen : TauCeti.Module.IsGenerator ℤ ℚ := h.toIsGenerator
    rw [Module.isGenerator_iff_traceIdeal_eq_top, traceIdeal_int_rat] at hgen
    exact bot_ne_top hgen

end RatOverIntWitness

end Module
