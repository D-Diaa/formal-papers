/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import TauCeti.QuantumGroups.UqSl2.Hopf

import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.Tactic.Module

/-!
# Generic Quantized Enveloping Algebra $U_q(\mathfrak{sl}_2)$ over Arbitrary Fields

Defines `QuantumGroup.UqSl2 F q` over an arbitrary field `F` and parameter `q : F` by generators
`E`, `F`, `K`, `K⁻¹` and standard Drinfeld–Jimbo relations, establishes the universal property,
constructs the unconditional `Bialgebra` and `HopfAlgebra` structures for every `q : F`, provides
base change `ringMap` and the Hopf-compatible `ℂ`-equivalence `equivTauCeti` with
`TauCeti.UqSl2 q`, and constructs the standard two-dimensional Type I and Type II representations.

## Main declarations

* `QuantumGroup.UqSl2.Generator`, `QuantumGroup.UqSl2.Rel`, `QuantumGroup.UqSl2`: presentation.
* `QuantumGroup.UqSl2.mkAlgHom`, `generator`, `e`, `f`, `k`, `kInv`, `kUnit`: generators/relations.
* `QuantumGroup.UqSl2.lift`, `hom_ext`, `adjoin_range_generator`, `induction`, `liftEquiv`:
  universal property and structural induction.
* `QuantumGroup.UqSl2.comul`, `counit`, `instBialgebra`, `antipodeOp`, `instHopfAlgebra`:
  unconditional Hopf algebra structure for every `q : F`.
* `QuantumGroup.UqSl2.ringMap`, `QuantumGroup.UqSl2.equivTauCeti`: base change and `TauCeti` bridge.
* `QuantumGroup.UqSl2.stdRepTypeI`, `stdRepTypeII`,
  `not_exists_linearEquiv_stdRepTypeI_stdRepTypeII`: standard 2D representations and separation.
-/

public section

open scoped TensorProduct

universe u v w

namespace QuantumGroup

namespace UqSl2

/-! ### 1. Presentation over an arbitrary field -/

/-- The four generators of the presentation of `UqSl2 F q`. -/
inductive Generator | e | f | k | kInv
  deriving DecidableEq

/-- `Generator` has four elements. -/
instance instFintypeGenerator : Fintype Generator :=
  Fintype.ofList [.e, .f, .k, .kInv] fun g ↦ by cases g <;> simp

/-- The defining relations for `U_q(sl₂)` over a field `F`, on the free `F`-algebra. -/
inductive Rel {F : Type u} [Field F] (q : F) :
    FreeAlgebra F Generator → FreeAlgebra F Generator → Prop
  | k_mul_kInv : Rel q (FreeAlgebra.ι F .k * FreeAlgebra.ι F .kInv) 1
  | kInv_mul_k : Rel q (FreeAlgebra.ι F .kInv * FreeAlgebra.ι F .k) 1
  | k_mul_e : Rel q (FreeAlgebra.ι F .k * FreeAlgebra.ι F .e)
      (q ^ 2 • (FreeAlgebra.ι F .e * FreeAlgebra.ι F .k))
  | k_mul_f : Rel q (FreeAlgebra.ι F .k * FreeAlgebra.ι F .f)
      (q⁻¹ ^ 2 • (FreeAlgebra.ι F .f * FreeAlgebra.ι F .k))
  | e_mul_f_sub_f_mul_e : Rel q
      (FreeAlgebra.ι F .e * FreeAlgebra.ι F .f - FreeAlgebra.ι F .f * FreeAlgebra.ι F .e)
      ((q - q⁻¹)⁻¹ • (FreeAlgebra.ι F .k - FreeAlgebra.ι F .kInv))

end UqSl2

/-- The quantized enveloping algebra `U_q(sl₂)` over an arbitrary field `F` with parameter
`q : F`, presented by generators `E`, `F`, `K`, and `K⁻¹`. -/
@[expose]
def UqSl2 (F : Type u) [Field F] (q : F) : Type u := RingQuot (UqSl2.Rel q)

namespace UqSl2

/-- Ring structure on `UqSl2 F q`. -/
instance instRing (F : Type u) [Field F] (q : F) : Ring (UqSl2 F q) :=
  inferInstanceAs (Ring (RingQuot (Rel q)))

/-- Inhabited instance on `UqSl2 F q`. -/
instance instInhabited (F : Type u) [Field F] (q : F) : Inhabited (UqSl2 F q) := ⟨0⟩

/-- `F`-algebra structure on `UqSl2 F q`. -/
instance instAlgebra (F : Type u) [Field F] (q : F) : Algebra F (UqSl2 F q) :=
  inferInstanceAs (Algebra F (RingQuot (Rel q)))

section Presentation

variable {F : Type u} [Field F]

/-- The quotient `F`-algebra homomorphism from the free algebra to `UqSl2 F q`. -/
def mkAlgHom (q : F) : FreeAlgebra F Generator →ₐ[F] UqSl2 F q := RingQuot.mkAlgHom F (Rel q)

/-- Definitional formula for `QuantumGroup.UqSl2.mkAlgHom`. -/
theorem mkAlgHom_def (q : F) : mkAlgHom q = RingQuot.mkAlgHom F (Rel q) := (rfl)

/-- The image of a presentation generator in `UqSl2 F q`. -/
def generator (q : F) (g : Generator) : UqSl2 F q := mkAlgHom q (FreeAlgebra.ι F g)

/-- Definitional formula for `QuantumGroup.UqSl2.generator`. -/
theorem generator_def (q : F) (g : Generator) :
    generator q g = mkAlgHom q (FreeAlgebra.ι F g) := (rfl)

/-- The quotient map sends each free generator to the corresponding generator of `UqSl2 F q`. -/
@[simp] theorem mkAlgHom_ι (q : F) (g : Generator) :
    mkAlgHom q (FreeAlgebra.ι F g) = generator q g := (rfl)

/-- The quotient map from the free algebra onto `UqSl2 F q` is surjective. -/
theorem mkAlgHom_surjective (q : F) : Function.Surjective (mkAlgHom q) :=
  RingQuot.mkAlgHom_surjective F (Rel q)

/-- The raising generator `E` of `UqSl2 F q`. -/
def e (q : F) : UqSl2 F q := generator q .e

/-- Definitional formula for `QuantumGroup.UqSl2.e`. -/
theorem e_def (q : F) : e q = generator q .e := (rfl)

/-- The lowering generator `F` of `UqSl2 F q`. -/
def f (q : F) : UqSl2 F q := generator q .f

/-- Definitional formula for `QuantumGroup.UqSl2.f`. -/
theorem f_def (q : F) : f q = generator q .f := (rfl)

/-- The weight generator `K` of `UqSl2 F q`. -/
def k (q : F) : UqSl2 F q := generator q .k

/-- Definitional formula for `QuantumGroup.UqSl2.k`. -/
theorem k_def (q : F) : k q = generator q .k := (rfl)

/-- The inverse weight generator `K⁻¹` of `UqSl2 F q`. -/
def kInv (q : F) : UqSl2 F q := generator q .kInv

/-- Definitional formula for `QuantumGroup.UqSl2.kInv`. -/
theorem kInv_def (q : F) : kInv q = generator q .kInv := (rfl)

variable {q : F}

private theorem mkAlgHom_rel {a b : FreeAlgebra F Generator} (h : Rel q a b) :
    mkAlgHom q a = mkAlgHom q b := by rw [mkAlgHom_def]; exact RingQuot.mkAlgHom_rel F h

/-- `K` is a left inverse of `K⁻¹`. -/
@[simp] theorem k_mul_kInv : k q * kInv q = 1 := by
  simpa only [map_mul, map_one, mkAlgHom_ι, ← k_def, ← kInv_def] using
    mkAlgHom_rel (Rel.k_mul_kInv (q := q))

/-- `K⁻¹` is a left inverse of `K`. -/
@[simp] theorem kInv_mul_k : kInv q * k q = 1 := by
  simpa only [map_mul, map_one, mkAlgHom_ι, ← kInv_def, ← k_def] using
    mkAlgHom_rel (Rel.kInv_mul_k (q := q))

/-- The defining commutation relation `K * E = q ^ 2 • (E * K)`. -/
theorem k_mul_e : k q * e q = q ^ 2 • (e q * k q) := by
  simpa only [map_mul, map_smul, mkAlgHom_ι, ← k_def, ← e_def] using
    mkAlgHom_rel (Rel.k_mul_e (q := q))

/-- The defining commutation relation `K * F = q⁻¹ ^ 2 • (F * K)`. -/
theorem k_mul_f : k q * f q = q⁻¹ ^ 2 • (f q * k q) := by
  simpa only [map_mul, map_smul, mkAlgHom_ι, ← k_def, ← f_def] using
    mkAlgHom_rel (Rel.k_mul_f (q := q))

/-- The defining commutator relation `E * F - F * E = (q - q⁻¹)⁻¹ • (K - K⁻¹)`. -/
theorem e_mul_f_sub_f_mul_e : e q * f q - f q * e q = (q - q⁻¹)⁻¹ • (k q - kInv q) := by
  simpa only [map_sub, map_mul, map_smul, mkAlgHom_ι, ← e_def, ← f_def, ← k_def, ← kInv_def] using
    mkAlgHom_rel (Rel.e_mul_f_sub_f_mul_e (q := q))

/-- The generator `K`, packaged as a unit with inverse `K⁻¹`. -/
def kUnit (q : F) : (UqSl2 F q)ˣ := ⟨k q, kInv q, k_mul_kInv, kInv_mul_k⟩

/-- The underlying value of `kUnit q` is `k q`. -/
@[simp] theorem kUnit_val : (kUnit q : UqSl2 F q) = k q := (rfl)

/-- The inverse of `kUnit q` has underlying value `kInv q`. -/
@[simp] theorem kUnit_inv : ((kUnit q)⁻¹ : (UqSl2 F q)ˣ) = kInv q := (rfl)

/-- Left multiplication by `K` cancels left multiplication by `K⁻¹`. -/
@[simp] theorem k_mul_kInv_mul (x : UqSl2 F q) : k q * (kInv q * x) = x :=
  Units.mul_inv_cancel_left (kUnit q) x

/-- Left multiplication by `K⁻¹` cancels left multiplication by `K`. -/
@[simp] theorem kInv_mul_k_mul (x : UqSl2 F q) : kInv q * (k q * x) = x :=
  Units.inv_mul_cancel_left (kUnit q) x

/-- At `q = 0`, the relation `K * E = 0` forces `E = 0`. -/
@[simp] theorem e_zero : e (0 : F) = 0 := by rw [← kInv_mul_k_mul (e (0 : F)), k_mul_e]; simp

/-- At `q = 0`, the relation `K * F = 0` forces `F = 0`. -/
@[simp] theorem f_zero : f (0 : F) = 0 := by rw [← kInv_mul_k_mul (f (0 : F)), k_mul_f]; simp

/-- The relation `E * K⁻¹ = q ^ 2 • (K⁻¹ * E)`. -/
theorem e_mul_kInv : e q * kInv q = q ^ 2 • (kInv q * e q) := by
  have h := (SemiconjBy.units_inv_symm_left (a := kUnit q) (x := e q) (y := q ^ 2 • e q)
    (by rw [SemiconjBy, kUnit_val, k_mul_e, smul_mul_assoc])).eq
  rw [kUnit_inv, mul_smul_comm] at h; exact h.symm

/-- The inverse-generator commutation relation `K⁻¹ * E = q⁻¹ ^ 2 • (E * K⁻¹)`. -/
theorem kInv_mul_e : kInv q * e q = q⁻¹ ^ 2 • (e q * kInv q) := by
  rcases eq_or_ne q 0 with rfl | hq <;> [simp; (rw [e_mul_kInv, smul_smul]; simp [hq])]

/-- The relation `F * K⁻¹ = q⁻¹ ^ 2 • (K⁻¹ * F)`. -/
theorem f_mul_kInv : f q * kInv q = q⁻¹ ^ 2 • (kInv q * f q) := by
  have h := (SemiconjBy.units_inv_symm_left (a := kUnit q) (x := f q) (y := q⁻¹ ^ 2 • f q)
    (by rw [SemiconjBy, kUnit_val, k_mul_f, smul_mul_assoc])).eq
  rw [kUnit_inv, mul_smul_comm] at h; exact h.symm

/-- The inverse-generator commutation relation `K⁻¹ * F = q ^ 2 • (F * K⁻¹)`. -/
theorem kInv_mul_f : kInv q * f q = q ^ 2 • (f q * kInv q) := by
  rcases eq_or_ne q 0 with rfl | hq <;> [simp; (rw [f_mul_kInv, smul_smul]; simp [hq])]

/-- The relation `E * K = q⁻¹ ^ 2 • (K * E)`. -/
theorem e_mul_k : e q * k q = q⁻¹ ^ 2 • (k q * e q) := by
  calc e q * k q = k q * (kInv q * e q) * k q := by rw [k_mul_kInv_mul]
    _ = q⁻¹ ^ 2 • (k q * e q) := by
      rw [kInv_mul_e, mul_smul_comm, smul_mul_assoc]; simp only [mul_assoc, kInv_mul_k, mul_one]

/-- The relation `F * K = q ^ 2 • (K * F)`. -/
theorem f_mul_k : f q * k q = q ^ 2 • (k q * f q) := by
  calc f q * k q = k q * (kInv q * f q) * k q := by rw [k_mul_kInv_mul]
    _ = q ^ 2 • (k q * f q) := by
      rw [kInv_mul_f, mul_smul_comm, smul_mul_assoc]; simp only [mul_assoc, kInv_mul_k, mul_one]

end Presentation

/-! ### 2. Universal property and structural induction -/

section UniversalProperty

variable {F : Type u} [Field F] {q : F} {A : Type v} [Ring A] [Algebra F A]

/-- Universal property of `UqSl2 F q`: elements `e'`, `f'`, `k'`, `kInv'` satisfying the
defining relations induce an `F`-algebra homomorphism `UqSl2 F q →ₐ[F] A`. -/
def lift (e' f' k' kInv' : A) (hk1 : k' * kInv' = 1) (hk2 : kInv' * k' = 1)
    (hke : k' * e' = q ^ 2 • (e' * k')) (hkf : k' * f' = q⁻¹ ^ 2 • (f' * k'))
    (hef : e' * f' - f' * e' = (q - q⁻¹)⁻¹ • (k' - kInv')) : UqSl2 F q →ₐ[F] A :=
  RingQuot.liftAlgHom F ⟨FreeAlgebra.lift F
    (fun g ↦ match g with | .e => e' | .f => f' | .k => k' | .kInv => kInv'), by
    rintro a b (h | h | h | h | h)
    · simpa only [map_mul, map_one, FreeAlgebra.lift_ι_apply] using hk1
    · simpa only [map_mul, map_one, FreeAlgebra.lift_ι_apply] using hk2
    · simpa only [map_mul, map_smul, FreeAlgebra.lift_ι_apply] using hke
    · simpa only [map_mul, map_smul, FreeAlgebra.lift_ι_apply] using hkf
    · simpa only [map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply] using hef⟩

section LiftAPI

variable {e' f' k' kInv' : A} {hk1 : k' * kInv' = 1} {hk2 : kInv' * k' = 1}
  {hke : k' * e' = q ^ 2 • (e' * k')} {hkf : k' * f' = q⁻¹ ^ 2 • (f' * k')}
  {hef : e' * f' - f' * e' = (q - q⁻¹)⁻¹ • (k' - kInv')}

/-- Evaluating `lift` on quotient images via `FreeAlgebra.lift`. -/
theorem lift_mkAlgHom (a : FreeAlgebra F Generator) :
    lift e' f' k' kInv' hk1 hk2 hke hkf hef (mkAlgHom q a) =
      FreeAlgebra.lift F
        (fun g ↦ match g with | .e => e' | .f => f' | .k => k' | .kInv => kInv') a :=
  RingQuot.liftAlgHom_mkAlgHom_apply F _ _ a

/-- Evaluating `lift` on each presentation generator. -/
@[simp] theorem lift_generator (g : Generator) :
    lift e' f' k' kInv' hk1 hk2 hke hkf hef (generator q g) =
      match g with | .e => e' | .f => f' | .k => k' | .kInv => kInv' := by
  rw [generator_def, lift_mkAlgHom, FreeAlgebra.lift_ι_apply]

/-- `lift` sends `e q` to `e'`. -/
@[simp] theorem lift_e : lift e' f' k' kInv' hk1 hk2 hke hkf hef (e q) = e' := by
  rw [e_def, lift_generator]

/-- `lift` sends `f q` to `f'`. -/
@[simp] theorem lift_f : lift e' f' k' kInv' hk1 hk2 hke hkf hef (f q) = f' := by
  rw [f_def, lift_generator]

/-- `lift` sends `k q` to `k'`. -/
@[simp] theorem lift_k : lift e' f' k' kInv' hk1 hk2 hke hkf hef (k q) = k' := by
  rw [k_def, lift_generator]

/-- `lift` sends `kInv q` to `kInv'`. -/
@[simp] theorem lift_kInv : lift e' f' k' kInv' hk1 hk2 hke hkf hef (kInv q) = kInv' := by
  rw [kInv_def, lift_generator]

end LiftAPI

/-- The four presentation generators generate `UqSl2 F q` as an `F`-algebra. -/
theorem adjoin_range_generator (q : F) : Algebra.adjoin F (Set.range (generator q)) = ⊤ := by
  rw [Algebra.adjoin_range_eq_range_freeAlgebra_lift]
  have h : FreeAlgebra.lift F (generator q) = mkAlgHom q := by
    apply FreeAlgebra.hom_ext; funext g; simp
  rw [h, AlgHom.range_eq_top]; exact mkAlgHom_surjective q

/-- Structural induction on `UqSl2 F q`. -/
@[elab_as_elim]
theorem induction {C : UqSl2 F q → Prop} (algebraMap : ∀ c, C (algebraMap F (UqSl2 F q) c))
    (generator : ∀ g, C (generator q g)) (mul : ∀ a b, C a → C b → C (a * b))
    (add : ∀ a b, C a → C b → C (a + b)) (a : UqSl2 F q) : C a := by
  have ha : a ∈ Algebra.adjoin F (Set.range (UqSl2.generator q)) := by
    rw [adjoin_range_generator]; exact Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem _ ha => obtain ⟨g, rfl⟩ := ha; exact generator g
  | algebraMap c => exact algebraMap c
  | add _ _ _ _ ha hb => exact add _ _ ha hb
  | mul _ _ _ _ ha hb => exact mul _ _ ha hb

/-- Two `F`-algebra homomorphisms out of `UqSl2 F q` agreeing on `E`, `F`, and `K` are equal. -/
@[ext high]
theorem hom_ext {G H : UqSl2 F q →ₐ[F] A}
    (he : G (e q) = H (e q)) (hf : G (f q) = H (f q)) (hk : G (k q) = H (k q)) : G = H := by
  have hkInv : G (kInv q) = H (kInv q) :=
    left_inv_eq_right_inv (a := H (k q)) (by rw [← hk, ← map_mul, kInv_mul_k, map_one])
      (by rw [← map_mul, k_mul_kInv, map_one])
  apply AlgHom.ext; intro a
  induction a using UqSl2.induction with
  | algebraMap c => rw [AlgHom.commutes, AlgHom.commutes]
  | generator g =>
    cases g <;> simp only [← e_def, ← f_def, ← k_def, ← kInv_def, he, hf, hk, hkInv]
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- An element of `UqSl2 F q` commuting with `E`, `F`, and `K` is central. -/
theorem commute_of_commute_generators {z : UqSl2 F q} (he : Commute (e q) z)
    (hf : Commute (f q) z) (hk : Commute (k q) z) (a : UqSl2 F q) : Commute a z := by
  have hkInv : Commute (kInv q) z := by
    rw [← kUnit_inv]; exact Commute.units_inv_left (by rwa [kUnit_val])
  refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (R := F)
    (s := Set.range (generator q)) (by rw [adjoin_range_generator]; exact Algebra.mem_top) ?_).symm
  rintro _ ⟨g, rfl⟩
  cases g <;>
    simp only [← e_def, ← f_def, ← k_def, ← kInv_def, he.symm, hf.symm, hk.symm, hkInv.symm]

/-- Algebra homomorphisms from `UqSl2 F q` are equivalent to relation-preserving generator maps. -/
def liftEquiv : (UqSl2 F q →ₐ[F] A) ≃
    {g : Generator → A // g .k * g .kInv = 1 ∧ g .kInv * g .k = 1 ∧
      g .k * g .e = q ^ 2 • (g .e * g .k) ∧ g .k * g .f = q⁻¹ ^ 2 • (g .f * g .k) ∧
      g .e * g .f - g .f * g .e = (q - q⁻¹)⁻¹ • (g .k - g .kInv)} where
  toFun G :=
    ⟨fun gen ↦ G (generator q gen),
      by simp only [← k_def, ← kInv_def, ← map_mul, k_mul_kInv, map_one],
      by simp only [← k_def, ← kInv_def, ← map_mul, kInv_mul_k, map_one],
      by simpa only [← k_def, ← e_def, map_mul, map_smul] using congrArg G (k_mul_e (q := q)),
      by simpa only [← k_def, ← f_def, map_mul, map_smul] using congrArg G (k_mul_f (q := q)),
      by simpa only [← e_def, ← f_def, ← k_def, ← kInv_def, map_sub, map_mul, map_smul] using
        congrArg G (e_mul_f_sub_f_mul_e (q := q))⟩
  invFun x := lift (x.1 .e) (x.1 .f) (x.1 .k) (x.1 .kInv)
    x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2
  left_inv G := hom_ext (by simp [← e_def]) (by simp [← f_def]) (by simp [← k_def])
  right_inv x := Subtype.ext (funext fun g ↦ by cases g <;> simp)

/-- Forward evaluation of `liftEquiv`. -/
@[simp] theorem liftEquiv_apply (G : UqSl2 F q →ₐ[F] A) (g : Generator) :
    (liftEquiv G).1 g = G (generator q g) := (rfl)

/-- Inverse evaluation of `liftEquiv`. -/
@[simp] theorem liftEquiv_symm_apply (x : {g : Generator → A //
    g .k * g .kInv = 1 ∧ g .kInv * g .k = 1 ∧ g .k * g .e = q ^ 2 • (g .e * g .k) ∧
      g .k * g .f = q⁻¹ ^ 2 • (g .f * g .k) ∧
      g .e * g .f - g .f * g .e = (q - q⁻¹)⁻¹ • (g .k - g .kInv)}) :
    liftEquiv.symm x = lift (x.1 .e) (x.1 .f) (x.1 .k) (x.1 .kInv)
      x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := (rfl)

end UniversalProperty

/-! ### 3. Unconditional bialgebra and Hopf algebra structure -/

section Hopf

variable {F : Type u} [Field F] (q : F)

private theorem comul_ef_rel :
    (e q ⊗ₜ[F] 1 + k q ⊗ₜ[F] e q) * (f q ⊗ₜ[F] kInv q + 1 ⊗ₜ[F] f q) -
      (f q ⊗ₜ[F] kInv q + 1 ⊗ₜ[F] f q) * (e q ⊗ₜ[F] 1 + k q ⊗ₜ[F] e q) =
    (q - q⁻¹)⁻¹ • (k q ⊗ₜ[F] k q - kInv q ⊗ₜ[F] kInv q) := by
  by_cases hq : q = 0
  · subst hq; simp
  · simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rw [k_mul_f, e_mul_kInv]
    simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_smul, inv_pow,
      mul_inv_cancel₀ (pow_ne_zero 2 hq), one_smul]
    calc _ = (e q * f q - f q * e q) ⊗ₜ[F] kInv q + k q ⊗ₜ[F] (e q * f q - f q * e q) := by
            simp only [TensorProduct.sub_tmul, TensorProduct.tmul_sub]; abel
      _ = _ := by
            rw [e_mul_f_sub_f_mul_e]; simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul,
              TensorProduct.sub_tmul, TensorProduct.tmul_sub, smul_sub]; module

/-- The coproduct on `UqSl2 F q`, defined unconditionally for every `q : F`. -/
def comul : UqSl2 F q →ₐ[F] UqSl2 F q ⊗[F] UqSl2 F q :=
  lift (e q ⊗ₜ[F] 1 + k q ⊗ₜ[F] e q) (f q ⊗ₜ[F] kInv q + 1 ⊗ₜ[F] f q)
    (k q ⊗ₜ[F] k q) (kInv q ⊗ₜ[F] kInv q)
    (by simp [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def])
    (by simp [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def])
    (by simp [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, k_mul_e,
      TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_add])
    (by simp [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, k_mul_f,
      TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_add])
    (comul_ef_rel q)

/-- The counit of `UqSl2 F q`, defined unconditionally for every `q : F`. -/
def counit : UqSl2 F q →ₐ[F] F :=
  lift 0 0 1 1 (by simp) (by simp) (by simp) (by simp) (by simp)

/-- Unconditional bialgebra structure on `UqSl2 F q` for every field `F` and `q : F`. -/
noncomputable instance instBialgebra : Bialgebra F (UqSl2 F q) :=
  Bialgebra.ofAlgHom (comul q) (counit q)
    (by apply hom_ext <;> simp [comul, TensorProduct.tmul_add, TensorProduct.add_tmul, add_assoc,
      Algebra.TensorProduct.one_def])
    (by apply hom_ext <;> simp [comul, counit])
    (by apply hom_ext <;> simp [comul, counit])

private theorem antipode_ef_rel :
    MulOpposite.op (-(kInv q * e q)) * MulOpposite.op (-(f q * k q)) -
      MulOpposite.op (-(f q * k q)) * MulOpposite.op (-(kInv q * e q)) =
    (q - q⁻¹)⁻¹ • (MulOpposite.op (kInv q) - MulOpposite.op (k q)) := by
  apply MulOpposite.unop_injective
  by_cases hq : q = 0
  · subst hq; simp
  · simp only [MulOpposite.unop_sub, MulOpposite.unop_mul, MulOpposite.unop_op,
      MulOpposite.unop_smul, neg_mul_neg]
    have h : kInv q * e q * (f q * k q) = e q * f q := by
      rw [kInv_mul_e, smul_mul_assoc, mul_assoc, ← mul_assoc (kInv q), kInv_mul_f,
        smul_mul_assoc, mul_smul_comm, smul_smul]; simp [mul_assoc, hq]
    rw [h]; simp only [mul_assoc, ← mul_assoc (k q), k_mul_kInv, one_mul]
    rw [← neg_sub, e_mul_f_sub_f_mul_e, ← smul_neg, neg_sub]

/-- The antipode on `UqSl2 F q` as an `F`-algebra map into `(UqSl2 F q)ᵐᵒᵖ`,
defined unconditionally for every `q : F`. -/
def antipodeOp : UqSl2 F q →ₐ[F] (UqSl2 F q)ᵐᵒᵖ :=
  lift (MulOpposite.op (-(kInv q * e q))) (MulOpposite.op (-(f q * k q)))
    (MulOpposite.op (kInv q)) (MulOpposite.op (k q))
    (MulOpposite.unop_injective <| by simp) (MulOpposite.unop_injective <| by simp)
    (MulOpposite.unop_injective <| by
      simp only [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_smul,
        neg_mul, mul_neg, mul_assoc]; rw [e_mul_kInv]; simp)
    (MulOpposite.unop_injective <| by
      by_cases hq : q = 0; · subst hq; simp
      · simp only [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_smul,
          neg_mul, mul_neg, mul_assoc]; rw [← mul_assoc (kInv q), kInv_mul_f]; simp [mul_assoc, hq])
    (antipode_ef_rel q)

/-- Unconditional Hopf algebra structure on `UqSl2 F q` for every field `F` and `q : F`. -/
noncomputable instance instHopfAlgebra : HopfAlgebra F (UqSl2 F q) :=
  HopfAlgebra.ofAntipodeOfAdjoin (antipodeOp q) (adjoin_range_generator q)
    (by rintro _ ⟨g, rfl⟩; cases g <;>
      simp [Coalgebra.comul, Coalgebra.counit, ← e_def, ← f_def, ← k_def, ← kInv_def,
        comul, counit, antipodeOp, mul_assoc])
    (by rintro _ ⟨g, rfl⟩; cases g <;>
      simp [Coalgebra.comul, Coalgebra.counit, ← e_def, ← f_def, ← k_def, ← kInv_def,
        comul, counit, antipodeOp, ← mul_assoc (k q)])

/-- The coproduct of `e q`. -/
@[simp] theorem comul_e : Coalgebra.comul (R := F) (e q) = e q ⊗ₜ[F] 1 + k q ⊗ₜ[F] e q :=
  lift_e

/-- The coproduct of `f q`. -/
@[simp] theorem comul_f : Coalgebra.comul (R := F) (f q) = f q ⊗ₜ[F] kInv q + 1 ⊗ₜ[F] f q :=
  lift_f

/-- The weight generator `k q` is group-like. -/
@[simp] theorem comul_k : Coalgebra.comul (R := F) (k q) = k q ⊗ₜ[F] k q := lift_k

/-- The inverse weight generator `kInv q` is group-like. -/
@[simp] theorem comul_kInv : Coalgebra.comul (R := F) (kInv q) = kInv q ⊗ₜ[F] kInv q :=
  lift_kInv

/-- The counit vanishes on `e q`. -/
@[simp] theorem counit_e : Coalgebra.counit (R := F) (e q) = 0 := lift_e

/-- The counit vanishes on `f q`. -/
@[simp] theorem counit_f : Coalgebra.counit (R := F) (f q) = 0 := lift_f

/-- The counit sends `k q` to `1`. -/
@[simp] theorem counit_k : Coalgebra.counit (R := F) (k q) = 1 := lift_k

/-- The counit sends `kInv q` to `1`. -/
@[simp] theorem counit_kInv : Coalgebra.counit (R := F) (kInv q) = 1 := lift_kInv

/-- The antipode of `e q` is `-(kInv q * e q)`. -/
@[simp] theorem antipode_e : HopfAlgebra.antipode F (e q) = -(kInv q * e q) := by
  change (antipodeOp q (e q)).unop = _; simp [antipodeOp]

/-- The antipode of `f q` is `-(f q * k q)`. -/
@[simp] theorem antipode_f : HopfAlgebra.antipode F (f q) = -(f q * k q) := by
  change (antipodeOp q (f q)).unop = _; simp [antipodeOp]

/-- The antipode sends `k q` to `kInv q`. -/
@[simp] theorem antipode_k : HopfAlgebra.antipode F (k q) = kInv q := by
  change (antipodeOp q (k q)).unop = _; simp [antipodeOp]

/-- The antipode sends `kInv q` to `k q`. -/
@[simp] theorem antipode_kInv : HopfAlgebra.antipode F (kInv q) = k q := by
  change (antipodeOp q (kInv q)).unop = _; simp [antipodeOp]

/-- The constructed coproduct agrees with `Coalgebra.comul`. -/
@[simp] theorem comul_apply (x : UqSl2 F q) : comul q x = Coalgebra.comul x := (rfl)

/-- The constructed counit agrees with `Coalgebra.counit`. -/
@[simp] theorem counit_apply (x : UqSl2 F q) : counit q x = Coalgebra.counit x := (rfl)

/-- The opposite-valued antipode agrees with `MulOpposite.op (HopfAlgebra.antipode F x)`. -/
@[simp] theorem antipodeOp_apply (x : UqSl2 F q) :
    antipodeOp q x = MulOpposite.op (HopfAlgebra.antipode F x) := (rfl)

end Hopf

/-! ### 4. Base change along field homomorphisms and complex equivalence with `TauCeti.UqSl2` -/

section BaseChange

@[instance_reducible]
private def ringMapBaseAlg {F : Type u} {L : Type v} [Field F] [Field L] (φ : F →+* L)
    (q : F) : Algebra F (UqSl2 L (φ q)) :=
  ((algebraMap L (UqSl2 L (φ q))).comp φ).toAlgebra' fun r x ↦ by
    simpa only [RingHom.coe_comp, Function.comp_apply] using Algebra.commutes (φ r) x

private def ringMapAlgHom {F : Type u} {L : Type v} [Field F] [Field L] (φ : F →+* L)
    (q : F) :
    let _ := ringMapBaseAlg φ q
    UqSl2 F q →ₐ[F] UqSl2 L (φ q) :=
  let _ := ringMapBaseAlg φ q
  RingQuot.liftAlgHom F ⟨FreeAlgebra.lift F (generator (φ q)), by
    rintro x y (h | h | h | h | h)
    · simp [← k_def, ← kInv_def]
    · simp [← k_def, ← kInv_def]
    · simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, ← e_def, ← k_def]
      change k (φ q) * e (φ q) =
        algebraMap L (UqSl2 L (φ q)) (φ (q ^ 2)) * (e (φ q) * k (φ q))
      rw [map_pow, ← @Algebra.smul_def L (UqSl2 L (φ q)), k_mul_e]
    · simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, ← f_def, ← k_def]
      change k (φ q) * f (φ q) =
        algebraMap L (UqSl2 L (φ q)) (φ (q⁻¹ ^ 2)) * (f (φ q) * k (φ q))
      rw [map_pow, map_inv₀, ← @Algebra.smul_def L (UqSl2 L (φ q)), k_mul_f]
    · simp only [map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply, ← e_def, ← f_def,
        ← k_def, ← kInv_def]
      change e (φ q) * f (φ q) - f (φ q) * e (φ q) =
        algebraMap L (UqSl2 L (φ q)) (φ ((q - q⁻¹)⁻¹)) * (k (φ q) - kInv (φ q))
      have hs : φ ((q - q⁻¹)⁻¹) = (φ q - (φ q)⁻¹)⁻¹ := by simp
      rw [hs, ← @Algebra.smul_def L (UqSl2 L (φ q)), e_mul_f_sub_f_mul_e]⟩

/-- Base-change ring homomorphism `UqSl2 F q →+* UqSl2 L (φ q)` induced by `φ : F →+* L`. -/
def ringMap {F : Type u} {L : Type v} [Field F] [Field L] (φ : F →+* L) {q : F} :
    UqSl2 F q →+* UqSl2 L (φ q) :=
  let _ := ringMapBaseAlg φ q
  (ringMapAlgHom φ q).toRingHom

section RingMapAPI

variable {F : Type u} {L : Type v} {M : Type w} [Field F] [Field L] [Field M]
  (φ : F →+* L) (ψ : L →+* M) (q : F)

/-- Base change sends each presentation generator to the corresponding generator over `L`. -/
@[simp] theorem ringMap_generator (g : Generator) :
    ringMap φ (generator q g) = generator (φ q) g := by
  let _ := ringMapBaseAlg φ q
  change ringMapAlgHom φ q (mkAlgHom q (FreeAlgebra.ι F g)) = generator (φ q) g
  exact (RingQuot.liftAlgHom_mkAlgHom_apply F _ _ (FreeAlgebra.ι F g)).trans
    (FreeAlgebra.lift_ι_apply _ g)

/-- Base change sends `e q` to `e (φ q)`. -/
@[simp] theorem ringMap_e : ringMap φ (e q) = e (φ q) := by rw [e_def, ringMap_generator, ← e_def]

/-- Base change sends `f q` to `f (φ q)`. -/
@[simp] theorem ringMap_f : ringMap φ (f q) = f (φ q) := by rw [f_def, ringMap_generator, ← f_def]

/-- Base change sends `k q` to `k (φ q)`. -/
@[simp] theorem ringMap_k : ringMap φ (k q) = k (φ q) := by rw [k_def, ringMap_generator, ← k_def]

/-- Base change sends `kInv q` to `kInv (φ q)`. -/
@[simp] theorem ringMap_kInv : ringMap φ (kInv q) = kInv (φ q) := by
  rw [kInv_def, ringMap_generator, ← kInv_def]

/-- Base change intertwines the scalar inclusions along `φ`. -/
@[simp] theorem ringMap_algebraMap (c : F) :
    ringMap φ (algebraMap F (UqSl2 F q) c) = algebraMap L (UqSl2 L (φ q)) (φ c) := by
  let _ := ringMapBaseAlg φ q
  rw [← AlgHom.commutes (mkAlgHom q) c]
  change ringMapAlgHom φ q (mkAlgHom q (algebraMap F (FreeAlgebra F Generator) c)) = _
  exact (RingQuot.liftAlgHom_mkAlgHom_apply F _ _ _).trans
    (AlgHom.commutes (FreeAlgebra.lift F (generator (φ q))) c)

/-- Base change along the identity ring homomorphism is the identity. -/
theorem ringMap_id (x : UqSl2 F q) : ringMap (RingHom.id F) x = x := by
  induction x using UqSl2.induction with
  | algebraMap c => rw [ringMap_algebraMap]; rfl
  | generator g => rw [ringMap_generator]; rfl
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- Base change is functorial under composition of field homomorphisms. -/
theorem ringMap_comp (x : UqSl2 F q) : ringMap (ψ.comp φ) x = ringMap ψ (ringMap φ x) := by
  induction x using UqSl2.induction with
  | algebraMap c => simp
  | generator g => simp
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

end RingMapAPI

private noncomputable def toTauCetiHom (q : ℂ) : UqSl2 ℂ q →ₐ[ℂ] TauCeti.UqSl2 q :=
  lift (TauCeti.UqSl2.e q) (TauCeti.UqSl2.f q) (TauCeti.UqSl2.k q) (TauCeti.UqSl2.kInv q)
    TauCeti.UqSl2.k_mul_kInv TauCeti.UqSl2.kInv_mul_k TauCeti.UqSl2.k_mul_e
    TauCeti.UqSl2.k_mul_f TauCeti.UqSl2.e_mul_f_sub_f_mul_e

private noncomputable def ofTauCetiTuple (q : ℂ) : TauCeti.UqSl2.GeneratorTuple q (UqSl2 ℂ q) where
  e := e q; f := f q; k := k q; kInv := kInv q
  k_mul_kInv := k_mul_kInv; kInv_mul_k := kInv_mul_k
  k_mul_e := k_mul_e; k_mul_f := k_mul_f; e_mul_f_sub_f_mul_e := e_mul_f_sub_f_mul_e

/-- Canonical `ℂ`-algebra isomorphism identifying `QuantumGroup.UqSl2 ℂ q` with
`TauCeti.UqSl2 q` for every complex parameter `q : ℂ`. -/
noncomputable def equivTauCeti (q : ℂ) : UqSl2 ℂ q ≃ₐ[ℂ] TauCeti.UqSl2 q :=
  AlgEquiv.ofAlgHom (toTauCetiHom q) (TauCeti.UqSl2.lift (ofTauCetiTuple q))
    (by apply TauCeti.UqSl2.hom_ext <;>
      simp [toTauCetiHom, ofTauCetiTuple, TauCeti.UqSl2.lift_generator,
        TauCeti.UqSl2.GeneratorTuple.toFun_e, TauCeti.UqSl2.GeneratorTuple.toFun_f,
        TauCeti.UqSl2.GeneratorTuple.toFun_k])
    (by apply hom_ext <;> simp [toTauCetiHom, ofTauCetiTuple, TauCeti.UqSl2.lift_generator])

/-- `equivTauCeti q` sends `e q` to `TauCeti.UqSl2.e q`. -/
@[simp] theorem equivTauCeti_e (q : ℂ) : equivTauCeti q (e q) = TauCeti.UqSl2.e q := lift_e

/-- `equivTauCeti q` sends `f q` to `TauCeti.UqSl2.f q`. -/
@[simp] theorem equivTauCeti_f (q : ℂ) : equivTauCeti q (f q) = TauCeti.UqSl2.f q := lift_f

/-- `equivTauCeti q` sends `k q` to `TauCeti.UqSl2.k q`. -/
@[simp] theorem equivTauCeti_k (q : ℂ) : equivTauCeti q (k q) = TauCeti.UqSl2.k q := lift_k

/-- `equivTauCeti q` sends `kInv q` to `TauCeti.UqSl2.kInv q`. -/
@[simp] theorem equivTauCeti_kInv (q : ℂ) : equivTauCeti q (kInv q) = TauCeti.UqSl2.kInv q :=
  lift_kInv

/-- `(equivTauCeti q).symm` sends `TauCeti.UqSl2.e q` to `e q`. -/
@[simp] theorem equivTauCeti_symm_e (q : ℂ) : (equivTauCeti q).symm (TauCeti.UqSl2.e q) = e q := by
  rw [AlgEquiv.symm_apply_eq, equivTauCeti_e]

/-- `(equivTauCeti q).symm` sends `TauCeti.UqSl2.f q` to `f q`. -/
@[simp] theorem equivTauCeti_symm_f (q : ℂ) : (equivTauCeti q).symm (TauCeti.UqSl2.f q) = f q := by
  rw [AlgEquiv.symm_apply_eq, equivTauCeti_f]

/-- `(equivTauCeti q).symm` sends `TauCeti.UqSl2.k q` to `k q`. -/
@[simp] theorem equivTauCeti_symm_k (q : ℂ) : (equivTauCeti q).symm (TauCeti.UqSl2.k q) = k q := by
  rw [AlgEquiv.symm_apply_eq, equivTauCeti_k]

/-- `(equivTauCeti q).symm` sends `TauCeti.UqSl2.kInv q` to `kInv q`. -/
@[simp] theorem equivTauCeti_symm_kInv (q : ℂ) :
    (equivTauCeti q).symm (TauCeti.UqSl2.kInv q) = kInv q := by
  rw [AlgEquiv.symm_apply_eq, equivTauCeti_kInv]

/-- `equivTauCeti q` intertwines the unconditional counit with `TauCeti.UqSl2.counit`. -/
theorem equivTauCeti_counit_eq (q : ℂ) (x : UqSl2 ℂ q) :
    TauCeti.UqSl2.counit q (equivTauCeti q x) = counit q x := by
  have h : (TauCeti.UqSl2.counit q).comp (equivTauCeti q).toAlgHom = counit q := by
    apply hom_ext <;> simp
  exact DFunLike.congr_fun h x

/-- `equivTauCeti q` intertwines comultiplication when `[Fact (q ≠ 0)]`. -/
theorem equivTauCeti_comul (q : ℂ) [Fact (q ≠ 0)] (x : UqSl2 ℂ q) :
    Coalgebra.comul (R := ℂ) (equivTauCeti q x) =
      Algebra.TensorProduct.map (equivTauCeti q).toAlgHom (equivTauCeti q).toAlgHom
        (Coalgebra.comul (R := ℂ) x) := by
  have h : (Bialgebra.comulAlgHom ℂ (TauCeti.UqSl2 q)).comp (equivTauCeti q).toAlgHom =
      (Algebra.TensorProduct.map (equivTauCeti q).toAlgHom (equivTauCeti q).toAlgHom).comp
        (Bialgebra.comulAlgHom ℂ (UqSl2 ℂ q)) := by apply hom_ext <;> simp
  exact DFunLike.congr_fun h x

/-- `equivTauCeti q` intertwines the coalgebra counit when `[Fact (q ≠ 0)]`. -/
theorem equivTauCeti_counit (q : ℂ) [Fact (q ≠ 0)] (x : UqSl2 ℂ q) :
    Coalgebra.counit (R := ℂ) (equivTauCeti q x) = Coalgebra.counit (R := ℂ) x := by
  simpa only [TauCeti.UqSl2.counit_apply, counit_apply] using equivTauCeti_counit_eq q x

/-- `equivTauCeti q` intertwines the Hopf algebra antipode when `[Fact (q ≠ 0)]`. -/
theorem equivTauCeti_antipode (q : ℂ) [Fact (q ≠ 0)] (x : UqSl2 ℂ q) :
    HopfAlgebra.antipode ℂ (equivTauCeti q x) = equivTauCeti q (HopfAlgebra.antipode ℂ x) := by
  have h : (TauCeti.UqSl2.antipodeOp q).comp (equivTauCeti q).toAlgHom =
      ((equivTauCeti q).toAlgHom.op).comp (antipodeOp q) := by apply hom_ext <;> simp
  exact MulOpposite.op_injective (DFunLike.congr_fun h x)

end BaseChange

/-! ### 5. Standard two-dimensional representations (Type I and Type II) -/

section StdReps

variable {F : Type u} [Field F]

private theorem ne_zero_of_sub_inv_ne_zero {q : F} (hq : q - q⁻¹ ≠ 0) : q ≠ 0 := by
  rintro rfl; simp at hq

private theorem fin_two_single_ne_zero (i : Fin 2) : (Pi.single i (1 : F) : Fin 2 → F) ≠ 0 := by
  intro h; have h' := congrFun h i; simp at h'

private def diagEnd (a b : F) : Module.End F (Fin 2 → F) where
  toFun v i := if i = 0 then a * v 0 else b * v 1
  map_add' v w := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' c v := by ext i; fin_cases i <;> simp [mul_left_comm]

private def antiDiagEnd (a b : F) : Module.End F (Fin 2 → F) where
  toFun v i := if i = 0 then a * v 1 else b * v 0
  map_add' v w := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' c v := by ext i; fin_cases i <;> simp [mul_left_comm]

private theorem diagEnd_one_one : diagEnd (1 : F) 1 = 1 :=
  LinearMap.ext fun v ↦ funext fun i ↦ by fin_cases i <;> simp [diagEnd]

private theorem diagEnd_mul_diagEnd (a₁ b₁ a₂ b₂ : F) :
    diagEnd a₁ b₁ * diagEnd a₂ b₂ = diagEnd (a₁ * a₂) (b₁ * b₂) :=
  LinearMap.ext fun v ↦ funext fun i ↦ by fin_cases i <;> simp [diagEnd, mul_assoc]

private theorem diagEnd_mul_antiDiagEnd (a₁ b₁ a₂ b₂ : F) :
    diagEnd a₁ b₁ * antiDiagEnd a₂ b₂ = antiDiagEnd (a₁ * a₂) (b₁ * b₂) :=
  LinearMap.ext fun v ↦ funext fun i ↦ by fin_cases i <;> simp [diagEnd, antiDiagEnd, mul_assoc]

private theorem antiDiagEnd_mul_diagEnd (a₁ b₁ a₂ b₂ : F) :
    antiDiagEnd a₁ b₁ * diagEnd a₂ b₂ = antiDiagEnd (a₁ * b₂) (b₁ * a₂) :=
  LinearMap.ext fun v ↦ funext fun i ↦ by fin_cases i <;> simp [diagEnd, antiDiagEnd, mul_assoc]

private theorem antiDiagEnd_mul_antiDiagEnd (a₁ b₁ a₂ b₂ : F) :
    antiDiagEnd a₁ b₁ * antiDiagEnd a₂ b₂ = diagEnd (a₁ * b₂) (b₁ * a₂) :=
  LinearMap.ext fun v ↦ funext fun i ↦ by fin_cases i <;> simp [diagEnd, antiDiagEnd, mul_assoc]

private theorem diagEnd_sub (a₁ b₁ a₂ b₂ : F) :
    diagEnd a₁ b₁ - diagEnd a₂ b₂ = diagEnd (a₁ - a₂) (b₁ - b₂) :=
  LinearMap.ext fun v ↦ funext fun i ↦ by fin_cases i <;> simp [diagEnd, sub_mul]

private theorem smul_diagEnd (c a b : F) : c • diagEnd a b = diagEnd (c * a) (c * b) :=
  LinearMap.ext fun v ↦ funext fun i ↦ by fin_cases i <;> simp [diagEnd, mul_assoc]

private theorem smul_antiDiagEnd (c a b : F) : c • antiDiagEnd a b = antiDiagEnd (c * a) (c * b) :=
  LinearMap.ext fun v ↦ funext fun i ↦ by fin_cases i <;> simp [antiDiagEnd, mul_assoc]

private def stdRepOfSign {q : F} (hq : q - q⁻¹ ≠ 0) (ε : F) (hε : ε * ε = 1) :
    UqSl2 F q →ₐ[F] Module.End F (Fin 2 → F) :=
  have hq0 := ne_zero_of_sub_inv_ne_zero hq
  lift (antiDiagEnd 0 1) (antiDiagEnd ε 0) (diagEnd (ε * q⁻¹) (ε * q))
    (diagEnd (ε * q) (ε * q⁻¹))
    (by rw [diagEnd_mul_diagEnd, ← diagEnd_one_one]; congr 1 <;>
      (rw [mul_mul_mul_comm, hε, one_mul]; field_simp [hq0]))
    (by rw [diagEnd_mul_diagEnd, ← diagEnd_one_one]; congr 1 <;>
      (rw [mul_mul_mul_comm, hε, one_mul]; field_simp [hq0]))
    (by
      rw [diagEnd_mul_antiDiagEnd, antiDiagEnd_mul_diagEnd, smul_antiDiagEnd]; congr 1
      · ring
      · field_simp [hq0])
    (by
      rw [diagEnd_mul_antiDiagEnd, antiDiagEnd_mul_diagEnd, smul_antiDiagEnd]; congr 1
      · calc ε * q⁻¹ * ε = (ε * ε) * q⁻¹ := by ring
          _ = q⁻¹ ^ 2 * (ε * (ε * q)) := by rw [hε]; field_simp [hq0]; rw [pow_two, hε]
      · ring)
    (by
      rw [antiDiagEnd_mul_antiDiagEnd, antiDiagEnd_mul_antiDiagEnd, diagEnd_sub, diagEnd_sub,
        smul_diagEnd]; congr 1
      · calc 0 * 0 - ε * 1 = -(ε * ((q - q⁻¹)⁻¹ * (q - q⁻¹))) := by rw [inv_mul_cancel₀ hq]; ring
          _ = (q - q⁻¹)⁻¹ * (ε * q⁻¹ - ε * q) := by ring
      · calc 1 * ε - 0 * 0 = ε * ((q - q⁻¹)⁻¹ * (q - q⁻¹)) := by rw [inv_mul_cancel₀ hq]; ring
          _ = (q - q⁻¹)⁻¹ * (ε * q - ε * q⁻¹) := by ring)

/-- Standard two-dimensional Type I representation of `UqSl2 F q` on `Fin 2 → F` for
`q - q⁻¹ ≠ 0`, with `Pi.single 0 1` of weight `q⁻¹` and `Pi.single 1 1` of weight `q`. -/
def stdRepTypeI {q : F} (hq : q - q⁻¹ ≠ 0) : UqSl2 F q →ₐ[F] Module.End F (Fin 2 → F) :=
  stdRepOfSign hq 1 (one_mul 1)

/-- Standard two-dimensional Type II representation of `UqSl2 F q` on `Fin 2 → F` for
`q - q⁻¹ ≠ 0`, with `Pi.single 0 1` of weight `-q⁻¹` and `Pi.single 1 1` of weight `-q`. -/
def stdRepTypeII {q : F} (hq : q - q⁻¹ ≠ 0) : UqSl2 F q →ₐ[F] Module.End F (Fin 2 → F) :=
  stdRepOfSign hq (-1) (by ring)

section StdRepEval

variable {q : F} (hq : q - q⁻¹ ≠ 0)

/-- Coordinate evaluation of `e q` in the Type I representation. -/
theorem stdRepTypeI_e_apply (v : Fin 2 → F) (i : Fin 2) :
    stdRepTypeI hq (e q) v i = if i = 0 then 0 else v 0 := by
  simp [stdRepTypeI, stdRepOfSign, antiDiagEnd]

/-- Coordinate evaluation of `f q` in the Type I representation. -/
theorem stdRepTypeI_f_apply (v : Fin 2 → F) (i : Fin 2) :
    stdRepTypeI hq (f q) v i = if i = 0 then v 1 else 0 := by
  simp [stdRepTypeI, stdRepOfSign, antiDiagEnd]

/-- Coordinate evaluation of `k q` in the Type I representation. -/
theorem stdRepTypeI_k_apply (v : Fin 2 → F) (i : Fin 2) :
    stdRepTypeI hq (k q) v i = if i = 0 then q⁻¹ * v 0 else q * v 1 := by
  simp [stdRepTypeI, stdRepOfSign, diagEnd]

/-- Coordinate evaluation of `kInv q` in the Type I representation. -/
theorem stdRepTypeI_kInv_apply (v : Fin 2 → F) (i : Fin 2) :
    stdRepTypeI hq (kInv q) v i = if i = 0 then q * v 0 else q⁻¹ * v 1 := by
  simp [stdRepTypeI, stdRepOfSign, diagEnd]

/-- Coordinate evaluation of `e q` in the Type II representation. -/
theorem stdRepTypeII_e_apply (v : Fin 2 → F) (i : Fin 2) :
    stdRepTypeII hq (e q) v i = if i = 0 then 0 else v 0 := by
  simp [stdRepTypeII, stdRepOfSign, antiDiagEnd]

/-- Coordinate evaluation of `f q` in the Type II representation. -/
theorem stdRepTypeII_f_apply (v : Fin 2 → F) (i : Fin 2) :
    stdRepTypeII hq (f q) v i = if i = 0 then -v 1 else 0 := by
  simp [stdRepTypeII, stdRepOfSign, antiDiagEnd]

/-- Coordinate evaluation of `k q` in the Type II representation. -/
theorem stdRepTypeII_k_apply (v : Fin 2 → F) (i : Fin 2) :
    stdRepTypeII hq (k q) v i = if i = 0 then (-q⁻¹) * v 0 else (-q) * v 1 := by
  simp [stdRepTypeII, stdRepOfSign, diagEnd]

/-- Coordinate evaluation of `kInv q` in the Type II representation. -/
theorem stdRepTypeII_kInv_apply (v : Fin 2 → F) (i : Fin 2) :
    stdRepTypeII hq (kInv q) v i = if i = 0 then (-q) * v 0 else (-q⁻¹) * v 1 := by
  simp [stdRepTypeII, stdRepOfSign, diagEnd]

/-- On `Pi.single 0 1`, `e q` acts by `Pi.single 1 1` in Type I. -/
@[simp] theorem stdRepTypeI_e_single_zero : stdRepTypeI hq (e q) (Pi.single 0 1) = Pi.single 1 1 :=
  by ext i; fin_cases i <;> simp [stdRepTypeI_e_apply]

/-- On `Pi.single 1 1`, `e q` vanishes in Type I. -/
@[simp] theorem stdRepTypeI_e_single_one : stdRepTypeI hq (e q) (Pi.single 1 1) = 0 := by
  ext i; fin_cases i <;> simp [stdRepTypeI_e_apply]

/-- On `Pi.single 0 1`, `f q` vanishes in Type I. -/
@[simp] theorem stdRepTypeI_f_single_zero : stdRepTypeI hq (f q) (Pi.single 0 1) = 0 := by
  ext i; fin_cases i <;> simp [stdRepTypeI_f_apply]

/-- On `Pi.single 1 1`, `f q` acts by `Pi.single 0 1` in Type I. -/
@[simp] theorem stdRepTypeI_f_single_one : stdRepTypeI hq (f q) (Pi.single 1 1) = Pi.single 0 1 :=
  by ext i; fin_cases i <;> simp [stdRepTypeI_f_apply]

/-- On `Pi.single 0 1`, `k q` acts by `q⁻¹` in Type I. -/
@[simp] theorem stdRepTypeI_k_single_zero :
    stdRepTypeI hq (k q) (Pi.single 0 1) = q⁻¹ • Pi.single 0 1 := by
  ext i; fin_cases i <;> simp [stdRepTypeI_k_apply]

/-- On `Pi.single 1 1`, `k q` acts by `q` in Type I. -/
@[simp] theorem stdRepTypeI_k_single_one :
    stdRepTypeI hq (k q) (Pi.single 1 1) = q • Pi.single 1 1 := by
  ext i; fin_cases i <;> simp [stdRepTypeI_k_apply]

/-- On `Pi.single 0 1`, `kInv q` acts by `q` in Type I. -/
@[simp] theorem stdRepTypeI_kInv_single_zero :
    stdRepTypeI hq (kInv q) (Pi.single 0 1) = q • Pi.single 0 1 := by
  ext i; fin_cases i <;> simp [stdRepTypeI_kInv_apply]

/-- On `Pi.single 1 1`, `kInv q` acts by `q⁻¹` in Type I. -/
@[simp] theorem stdRepTypeI_kInv_single_one :
    stdRepTypeI hq (kInv q) (Pi.single 1 1) = q⁻¹ • Pi.single 1 1 := by
  ext i; fin_cases i <;> simp [stdRepTypeI_kInv_apply]

/-- On `Pi.single 0 1`, `e q` acts by `Pi.single 1 1` in Type II. -/
@[simp] theorem stdRepTypeII_e_single_zero :
    stdRepTypeII hq (e q) (Pi.single 0 1) = Pi.single 1 1 := by
  ext i; fin_cases i <;> simp [stdRepTypeII_e_apply]

/-- On `Pi.single 1 1`, `e q` vanishes in Type II. -/
@[simp] theorem stdRepTypeII_e_single_one : stdRepTypeII hq (e q) (Pi.single 1 1) = 0 := by
  ext i; fin_cases i <;> simp [stdRepTypeII_e_apply]

/-- On `Pi.single 0 1`, `f q` vanishes in Type II. -/
@[simp] theorem stdRepTypeII_f_single_zero : stdRepTypeII hq (f q) (Pi.single 0 1) = 0 := by
  ext i; fin_cases i <;> simp [stdRepTypeII_f_apply]

/-- On `Pi.single 1 1`, `f q` acts by `-(Pi.single 0 1)` in Type II. -/
@[simp] theorem stdRepTypeII_f_single_one :
    stdRepTypeII hq (f q) (Pi.single 1 1) = -(Pi.single 0 1) := by
  ext i; fin_cases i <;> simp [stdRepTypeII_f_apply]

/-- On `Pi.single 0 1`, `k q` acts by `-q⁻¹` in Type II. -/
@[simp] theorem stdRepTypeII_k_single_zero :
    stdRepTypeII hq (k q) (Pi.single 0 1) = (-q⁻¹) • Pi.single 0 1 := by
  ext i; fin_cases i <;> simp [stdRepTypeII_k_apply]

/-- On `Pi.single 1 1`, `k q` acts by `-q` in Type II. -/
@[simp] theorem stdRepTypeII_k_single_one :
    stdRepTypeII hq (k q) (Pi.single 1 1) = (-q) • Pi.single 1 1 := by
  ext i; fin_cases i <;> simp [stdRepTypeII_k_apply]

/-- On `Pi.single 0 1`, `kInv q` acts by `-q` in Type II. -/
@[simp] theorem stdRepTypeII_kInv_single_zero :
    stdRepTypeII hq (kInv q) (Pi.single 0 1) = (-q) • Pi.single 0 1 := by
  ext i; fin_cases i <;> simp [stdRepTypeII_kInv_apply]

/-- On `Pi.single 1 1`, `kInv q` acts by `-q⁻¹` in Type II. -/
@[simp] theorem stdRepTypeII_kInv_single_one :
    stdRepTypeII hq (kInv q) (Pi.single 1 1) = (-q⁻¹) • Pi.single 1 1 := by
  ext i; fin_cases i <;> simp [stdRepTypeII_kInv_apply]

private theorem trace_fin_two (T : Module.End F (Fin 2 → F)) :
    LinearMap.trace F (Fin 2 → F) T = T (Pi.single 0 1) 0 + T (Pi.single 1 1) 1 := by
  rw [LinearMap.trace_eq_matrix_trace F (Pi.basisFun F (Fin 2)), Matrix.trace]
  simp [Fin.sum_univ_two]

/-- The trace of `k q` in Type I is `q + q⁻¹`. -/
@[simp] theorem trace_stdRepTypeI_k :
    LinearMap.trace F (Fin 2 → F) (stdRepTypeI hq (k q)) = q + q⁻¹ := by
  rw [trace_fin_two]; simp [add_comm]

/-- The trace of `kInv q` in Type I is `q + q⁻¹`. -/
@[simp] theorem trace_stdRepTypeI_kInv :
    LinearMap.trace F (Fin 2 → F) (stdRepTypeI hq (kInv q)) = q + q⁻¹ := by rw [trace_fin_two]; simp

/-- The trace of `e q` in Type I is `0`. -/
@[simp] theorem trace_stdRepTypeI_e :
    LinearMap.trace F (Fin 2 → F) (stdRepTypeI hq (e q)) = 0 := by rw [trace_fin_two]; simp

/-- The trace of `f q` in Type I is `0`. -/
@[simp] theorem trace_stdRepTypeI_f :
    LinearMap.trace F (Fin 2 → F) (stdRepTypeI hq (f q)) = 0 := by rw [trace_fin_two]; simp

/-- The trace of `k q` in Type II is `-(q + q⁻¹)`. -/
@[simp] theorem trace_stdRepTypeII_k :
    LinearMap.trace F (Fin 2 → F) (stdRepTypeII hq (k q)) = -(q + q⁻¹) := by
  rw [trace_fin_two]; simp [add_comm]

/-- The trace of `kInv q` in Type II is `-(q + q⁻¹)`. -/
@[simp] theorem trace_stdRepTypeII_kInv :
    LinearMap.trace F (Fin 2 → F) (stdRepTypeII hq (kInv q)) = -(q + q⁻¹) := by
  rw [trace_fin_two]; simp; ring

/-- The trace of `e q` in Type II is `0`. -/
@[simp] theorem trace_stdRepTypeII_e :
    LinearMap.trace F (Fin 2 → F) (stdRepTypeII hq (e q)) = 0 := by rw [trace_fin_two]; simp

/-- The trace of `f q` in Type II is `0`. -/
@[simp] theorem trace_stdRepTypeII_f :
    LinearMap.trace F (Fin 2 → F) (stdRepTypeII hq (f q)) = 0 := by rw [trace_fin_two]; simp

/-- Whenever `char F ≠ 2` and `q - q⁻¹ ≠ 0`, the standard Type I and Type II representations
are non-isomorphic. -/
theorem not_exists_linearEquiv_stdRepTypeI_stdRepTypeII [NeZero (2 : F)] :
    ¬ ∃ Φ : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F),
        ∀ a v, Φ (stdRepTypeI hq a v) = stdRepTypeII hq a (Φ v) := by
  rintro ⟨Φ, hΦ⟩
  have hq0 := ne_zero_of_sub_inv_ne_zero hq
  have hx0 : Φ (Pi.single 1 1) ≠ 0 :=
    fun h ↦ fin_two_single_ne_zero 1 (Φ.injective (by simp [h]))
  have he : stdRepTypeII hq (e q) (Φ (Pi.single 1 1)) = 0 := by
    rw [← hΦ (e q) (Pi.single 1 1), stdRepTypeI_e_single_one, map_zero]
  have h0 : Φ (Pi.single 1 1) 0 = 0 := by simpa [stdRepTypeII_e_apply] using congrFun he 1
  have h1 : Φ (Pi.single 1 1) 1 ≠ 0 := fun h1 ↦ hx0 (by ext i; fin_cases i <;> assumption)
  have hk1 := congrFun (hΦ (k q) (Pi.single 1 1)) 1
  rw [stdRepTypeI_k_single_one, map_smul, Pi.smul_apply, smul_eq_mul, stdRepTypeII_k_apply] at hk1
  simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at hk1
  have h2q : (2 : F) * q * Φ (Pi.single 1 1) 1 = 0 := by
    calc (2 : F) * q * Φ (Pi.single 1 1) 1
        = q * Φ (Pi.single 1 1) 1 - (-q) * Φ (Pi.single 1 1) 1 := by ring
      _ = 0 := sub_eq_zero.mpr hk1
  rcases mul_eq_zero.mp h2q with h2q0 | h1'
  · rcases mul_eq_zero.mp h2q0 with h2 | hq'
    exacts [NeZero.ne (2 : F) h2, hq0 hq']
  · exact h1 h1'

/-- Whenever `char F ≠ 2` and `q - q⁻¹ ≠ 0`, `stdRepTypeI hq` and `stdRepTypeII hq` differ. -/
theorem stdRepTypeI_ne_stdRepTypeII [NeZero (2 : F)] : stdRepTypeI hq ≠ stdRepTypeII hq :=
  fun h ↦ not_exists_linearEquiv_stdRepTypeI_stdRepTypeII hq
    ⟨LinearEquiv.refl F (Fin 2 → F), fun a v ↦ by simp [h]⟩

end StdRepEval

section StdRepConsequences

variable {q : F}

/-- Whenever `q - q⁻¹ ≠ 0`, the raising generator `e q` is nonzero. -/
theorem e_ne_zero (hq : q - q⁻¹ ≠ 0) : e q ≠ 0 := fun h ↦
  fin_two_single_ne_zero 1 <| by
    simpa only [map_zero, LinearMap.zero_apply, stdRepTypeI_e_single_zero] using
      congrArg (fun a ↦ stdRepTypeI hq a (Pi.single 0 1)) h

/-- Whenever `q - q⁻¹ ≠ 0`, the lowering generator `f q` is nonzero. -/
theorem f_ne_zero (hq : q - q⁻¹ ≠ 0) : f q ≠ 0 := fun h ↦
  fin_two_single_ne_zero 0 <| by
    simpa only [map_zero, LinearMap.zero_apply, stdRepTypeI_f_single_one] using
      congrArg (fun a ↦ stdRepTypeI hq a (Pi.single 1 1)) h

/-- Whenever `q - q⁻¹ ≠ 0`, `k q` and `kInv q` are distinct. -/
theorem k_ne_kInv (hq : q - q⁻¹ ≠ 0) : k q ≠ kInv q := fun h ↦ hq <| sub_eq_zero.mpr <| by
  simpa only [stdRepTypeI_k_single_one, stdRepTypeI_kInv_single_one, Pi.smul_apply,
    Pi.single_eq_same, smul_eq_mul, mul_one] using
    congrFun (congrArg (fun a ↦ stdRepTypeI hq a (Pi.single 1 1)) h) 1

/-- Whenever `q - q⁻¹ ≠ 0`, `e q` and `f q` do not commute. -/
theorem not_commute_e_f (hq : q - q⁻¹ ≠ 0) : ¬ Commute (e q) (f q) := fun h ↦
  fin_two_single_ne_zero 1 <| by
    simpa only [map_mul, mul_apply_eq_comp, stdRepTypeI_f_single_one,
      stdRepTypeI_e_single_zero, stdRepTypeI_e_single_one, map_zero] using
      congrArg (fun a ↦ stdRepTypeI hq a (Pi.single 1 1)) h.eq

/-- Whenever `q - q⁻¹ ≠ 0`, the algebra `UqSl2 F q` is nontrivial. -/
theorem nontrivial (hq : q - q⁻¹ ≠ 0) : Nontrivial (UqSl2 F q) := ⟨⟨e q, 0, e_ne_zero hq⟩⟩

end StdRepConsequences

section Witnesses

/-- Over `ℚ`, the parameter `q = 2` satisfies `q - q⁻¹ ≠ 0`. -/
theorem rat_two_sub_inv_ne_zero : (2 : ℚ) - (2 : ℚ)⁻¹ ≠ 0 := by norm_num

/-- Concrete witness over `ℚ` at `q = 2`: the Type I trace of `k 2` is `5 / 2`. -/
theorem trace_stdRepTypeI_k_rat_two :
    LinearMap.trace ℚ (Fin 2 → ℚ) (stdRepTypeI rat_two_sub_inv_ne_zero (k (2 : ℚ))) = 5 / 2 := by
  rw [trace_stdRepTypeI_k]; norm_num

/-- Concrete witness over `ℚ` at `q = 2`: the Type II trace of `k 2` is `-(5 / 2)`. -/
theorem trace_stdRepTypeII_k_rat_two :
    LinearMap.trace ℚ (Fin 2 → ℚ) (stdRepTypeII rat_two_sub_inv_ne_zero (k (2 : ℚ))) =
      -(5 / 2) := by
  rw [trace_stdRepTypeII_k]; norm_num

/-- Concrete witness over `ℚ` at `q = 2`: separation, nontriviality, and noncommutativity. -/
theorem rat_two_witness :
    stdRepTypeI rat_two_sub_inv_ne_zero ≠ stdRepTypeII rat_two_sub_inv_ne_zero ∧
      e (2 : ℚ) ≠ 0 ∧ ¬ Commute (e (2 : ℚ)) (f (2 : ℚ)) ∧ Nontrivial (UqSl2 ℚ 2) :=
  ⟨stdRepTypeI_ne_stdRepTypeII rat_two_sub_inv_ne_zero, e_ne_zero rat_two_sub_inv_ne_zero,
    not_commute_e_f rat_two_sub_inv_ne_zero, nontrivial rat_two_sub_inv_ne_zero⟩

end Witnesses

end StdReps

end UqSl2

end QuantumGroup
