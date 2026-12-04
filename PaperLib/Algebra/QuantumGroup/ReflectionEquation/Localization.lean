/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.ReflectionEquation.Basic
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Universal Noncommutative Localization, Cohn Matrix Localization, and Localized RE Algebras

This module develops general noncommutative localization constructions for associative algebras
over a commutative ring $R_0$, together with localized Reflection Equation Algebras:

1. **Universal Scalar Localization (`Algebra.UniversalLocalization`)**:
   Constructs $A\langle S^{-1} \rangle$ for any associative $R_0$-algebra $A$ and subset
   $S \subseteq A$ as a quotient of $\mathrm{FreeAlgebra}\, R_0\, (A \oplus S)$, proving its
   universal mapping property, generator extensionality, and preservation of central elements.
2. **Cohn's Universal Matrix Localization (`Algebra.MatrixUniversalLocalization`)**:
   Constructs the universal matrix-inverting localization $A\langle \Sigma^{-1} \rangle$ for any
   indexed family of square matrices $\Sigma = (M_k)_{k \in \kappa}$ with
   $M_k \in M_{d_k}(A)$, establishing two-sided matrix inverses, the universal mapping property,
   uniqueness of homomorphisms via uniqueness of matrix inverses, and preservation of the algebra
   center via diagonal matrix conjugation.
3. **Localized Reflection Equation Algebras (`ReflectionEquation.LocalizedREAlgebra`)**:
   Specializes universal localization to the universal $n \times n$ Reflection Equation Algebra
   `ReflectionEquation.REAlgebra q n` at an arbitrary subset $S$, providing the localized
   generating reflection matrix, universal mapping property, center preservation, and concrete
   nontriviality benchmarks.

## Main declarations

* `Algebra.UniversalLocalizationRel`, `Algebra.UniversalLocalization`,
  `Algebra.UniversalLocalization.ι`, `Algebra.UniversalLocalization.inv`,
  `Algebra.UniversalLocalization.unit`, `Algebra.UniversalLocalization.isUnit`,
  `Algebra.UniversalLocalization.lift`, `Algebra.UniversalLocalization.algHom_ext`,
  `Algebra.UniversalLocalization.commute_of_commute_generators`,
  `Algebra.UniversalLocalization.isCentral_ι_of_forall_commute`,
  `Algebra.UniversalLocalization.mem_center_ι`:
  universal noncommutative scalar localization, universal property, and center transfer.
* `Algebra.MatrixUniversalLocalizationRel`, `Algebra.MatrixUniversalLocalization`,
  `Algebra.MatrixUniversalLocalization.ι`, `Algebra.MatrixUniversalLocalization.invEntry`,
  `Algebra.MatrixUniversalLocalization.invMatrix`,
  `Algebra.MatrixUniversalLocalization.mapMatrix_mul_invMatrix`,
  `Algebra.MatrixUniversalLocalization.invMatrix_mul_mapMatrix`,
  `Algebra.MatrixUniversalLocalization.unitMatrix`,
  `Algebra.MatrixUniversalLocalization.isUnit_mapMatrix`,
  `Algebra.MatrixUniversalLocalization.lift`,
  `Algebra.MatrixUniversalLocalization.algHom_ext`,
  `Algebra.MatrixUniversalLocalization.commute_of_commute_generators`,
  `Algebra.MatrixUniversalLocalization.isCentral_ι_of_forall_commute`,
  `Algebra.MatrixUniversalLocalization.mem_center_ι`,
  `Algebra.MatrixUniversalLocalization.nontrivial_of_isUnit_mapMatrix`:
  Cohn's universal matrix localization, universal property, and center transfer.
* `ReflectionEquation.LocalizedREAlgebra`, `ReflectionEquation.locMap`,
  `ReflectionEquation.locGen`, `ReflectionEquation.locGenMatrix`,
  `ReflectionEquation.isReflectionMatrix_locGenMatrix`,
  `ReflectionEquation.LocalizedREAlgebra.lift`,
  `ReflectionEquation.LocalizedREAlgebra.algHom_ext`,
  `ReflectionEquation.LocalizedREAlgebra.mem_center_locMap`,
  `ReflectionEquation.nontrivial_localizedREAlgebra_of_witness`,
  `ReflectionEquation.isReflectionMatrix_antidiag2`,
  `ReflectionEquation.nontrivial_localizedREAlgebra_gen01`:
  general-$n$ localized Reflection Equation Algebras and nontriviality benchmarks.
-/

@[expose] public section

namespace Algebra

/-! ### 1. Universal Scalar Localization -/

/-- Defining relations on `FreeAlgebra R₀ (A ⊕ S)` for the universal noncommutative localization
of an associative `R₀`-algebra `A` at a subset `S : Set A`, identifying `Sum.inl a` with the
algebra structure of `A` and `Sum.inr s` with a two-sided inverse of `s.1`. -/
inductive UniversalLocalizationRel {R₀ : Type*} (A : Type*) [CommRing R₀] [Ring A]
    [Algebra R₀ A] (S : Set A) :
    FreeAlgebra R₀ (A ⊕ S) → FreeAlgebra R₀ (A ⊕ S) → Prop
  | one : UniversalLocalizationRel A S (FreeAlgebra.ι R₀ (Sum.inl (1 : A))) 1
  | add (a b : A) : UniversalLocalizationRel A S
      (FreeAlgebra.ι R₀ (Sum.inl (a + b)))
      (FreeAlgebra.ι R₀ (Sum.inl a) + FreeAlgebra.ι R₀ (Sum.inl b))
  | mul (a b : A) : UniversalLocalizationRel A S
      (FreeAlgebra.ι R₀ (Sum.inl (a * b)))
      (FreeAlgebra.ι R₀ (Sum.inl a) * FreeAlgebra.ι R₀ (Sum.inl b))
  | algebraMap (r : R₀) : UniversalLocalizationRel A S
      (FreeAlgebra.ι R₀ (Sum.inl (algebraMap R₀ A r)))
      (algebraMap R₀ (FreeAlgebra R₀ (A ⊕ S)) r)
  | mul_inv (s : S) : UniversalLocalizationRel A S
      (FreeAlgebra.ι R₀ (Sum.inl s.1) * FreeAlgebra.ι R₀ (Sum.inr s)) 1
  | inv_mul (s : S) : UniversalLocalizationRel A S
      (FreeAlgebra.ι R₀ (Sum.inr s) * FreeAlgebra.ι R₀ (Sum.inl s.1)) 1

/-- Universal noncommutative localization `A⟨S⁻¹⟩` of an associative `R₀`-algebra `A` at a
subset `S : Set A`. -/
def UniversalLocalization (R₀ A : Type*) [CommRing R₀] [Ring A] [Algebra R₀ A]
    (S : Set A) : Type _ :=
  RingQuot (UniversalLocalizationRel (R₀ := R₀) A S)

namespace UniversalLocalization

section

variable {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]

instance instRing (S : Set A) : Ring (UniversalLocalization R₀ A S) :=
  inferInstanceAs (Ring (RingQuot (UniversalLocalizationRel (R₀ := R₀) A S)))

instance instAlgebra (S : Set A) : Algebra R₀ (UniversalLocalization R₀ A S) :=
  inferInstanceAs (Algebra R₀ (RingQuot (UniversalLocalizationRel (R₀ := R₀) A S)))

instance instInhabited (S : Set A) : Inhabited (UniversalLocalization R₀ A S) :=
  inferInstanceAs (Inhabited (RingQuot (UniversalLocalizationRel (R₀ := R₀) A S)))

/-- Canonical `R₀`-algebra homomorphism `A →ₐ[R₀] UniversalLocalization R₀ A S`. -/
def ι (S : Set A) : A →ₐ[R₀] UniversalLocalization R₀ A S where
  toFun a := RingQuot.mkAlgHom R₀ (UniversalLocalizationRel (R₀ := R₀) A S)
    (FreeAlgebra.ι R₀ (Sum.inl a))
  map_one' := by
    let mk : FreeAlgebra R₀ (A ⊕ S) →ₐ[R₀] UniversalLocalization R₀ A S :=
      RingQuot.mkAlgHom R₀ (UniversalLocalizationRel (R₀ := R₀) A S)
    change mk (FreeAlgebra.ι R₀ (Sum.inl (1 : A))) = 1
    rw [← map_one mk]
    exact RingQuot.mkAlgHom_rel R₀ (UniversalLocalizationRel.one (R₀ := R₀) (A := A) (S := S))
  map_mul' a b := by
    let mk : FreeAlgebra R₀ (A ⊕ S) →ₐ[R₀] UniversalLocalization R₀ A S :=
      RingQuot.mkAlgHom R₀ (UniversalLocalizationRel (R₀ := R₀) A S)
    change mk (FreeAlgebra.ι R₀ (Sum.inl (a * b))) =
      mk (FreeAlgebra.ι R₀ (Sum.inl a)) * mk (FreeAlgebra.ι R₀ (Sum.inl b))
    rw [← map_mul mk]
    exact RingQuot.mkAlgHom_rel R₀ (UniversalLocalizationRel.mul a b)
  map_zero' := by
    let mk : FreeAlgebra R₀ (A ⊕ S) →ₐ[R₀] UniversalLocalization R₀ A S :=
      RingQuot.mkAlgHom R₀ (UniversalLocalizationRel (R₀ := R₀) A S)
    change mk (FreeAlgebra.ι R₀ (Sum.inl (0 : A))) = 0
    rw [← map_zero (algebraMap R₀ A), ← map_zero (algebraMap R₀ (UniversalLocalization R₀ A S)),
      ← AlgHom.commutes mk 0]
    exact RingQuot.mkAlgHom_rel R₀ (UniversalLocalizationRel.algebraMap 0)
  map_add' a b := by
    let mk : FreeAlgebra R₀ (A ⊕ S) →ₐ[R₀] UniversalLocalization R₀ A S :=
      RingQuot.mkAlgHom R₀ (UniversalLocalizationRel (R₀ := R₀) A S)
    change mk (FreeAlgebra.ι R₀ (Sum.inl (a + b))) =
      mk (FreeAlgebra.ι R₀ (Sum.inl a)) + mk (FreeAlgebra.ι R₀ (Sum.inl b))
    rw [← map_add mk]
    exact RingQuot.mkAlgHom_rel R₀ (UniversalLocalizationRel.add a b)
  commutes' r := by
    let mk : FreeAlgebra R₀ (A ⊕ S) →ₐ[R₀] UniversalLocalization R₀ A S :=
      RingQuot.mkAlgHom R₀ (UniversalLocalizationRel (R₀ := R₀) A S)
    change mk (FreeAlgebra.ι R₀ (Sum.inl (algebraMap R₀ A r))) =
      algebraMap R₀ (UniversalLocalization R₀ A S) r
    rw [← AlgHom.commutes mk r]
    exact RingQuot.mkAlgHom_rel R₀ (UniversalLocalizationRel.algebraMap r)

/-- Definitional application of `Algebra.UniversalLocalization.ι`. -/
theorem ι_apply (S : Set A) (a : A) :
    ι S a = RingQuot.mkAlgHom R₀ (UniversalLocalizationRel (R₀ := R₀) A S)
      (FreeAlgebra.ι R₀ (Sum.inl a)) :=
  rfl

/-- Canonical two-sided inverse in `UniversalLocalization R₀ A S` of an element `s : S`. -/
def inv (S : Set A) (s : S) : UniversalLocalization R₀ A S :=
  RingQuot.mkAlgHom R₀ (UniversalLocalizationRel (R₀ := R₀) A S)
    (FreeAlgebra.ι R₀ (Sum.inr s))

/-- Definitional expansion of `Algebra.UniversalLocalization.inv`. -/
theorem inv_def (S : Set A) (s : S) :
    inv S s = RingQuot.mkAlgHom R₀ (UniversalLocalizationRel (R₀ := R₀) A S)
      (FreeAlgebra.ι R₀ (Sum.inr s)) :=
  rfl

@[simp]
theorem mul_inv (S : Set A) (s : S) : ι (R₀ := R₀) S s.1 * inv (R₀ := R₀) S s = 1 := by
  let mk : FreeAlgebra R₀ (A ⊕ S) →ₐ[R₀] UniversalLocalization R₀ A S :=
    RingQuot.mkAlgHom R₀ (UniversalLocalizationRel (R₀ := R₀) A S)
  change mk (FreeAlgebra.ι R₀ (Sum.inl s.1)) * mk (FreeAlgebra.ι R₀ (Sum.inr s)) = 1
  rw [← map_mul mk, ← map_one mk]
  exact RingQuot.mkAlgHom_rel R₀ (UniversalLocalizationRel.mul_inv s)

@[simp]
theorem inv_mul (S : Set A) (s : S) : inv (R₀ := R₀) S s * ι (R₀ := R₀) S s.1 = 1 := by
  let mk : FreeAlgebra R₀ (A ⊕ S) →ₐ[R₀] UniversalLocalization R₀ A S :=
    RingQuot.mkAlgHom R₀ (UniversalLocalizationRel (R₀ := R₀) A S)
  change mk (FreeAlgebra.ι R₀ (Sum.inr s)) * mk (FreeAlgebra.ι R₀ (Sum.inl s.1)) = 1
  rw [← map_mul mk, ← map_one mk]
  exact RingQuot.mkAlgHom_rel R₀ (UniversalLocalizationRel.inv_mul s)

/-- Bundled unit in `(UniversalLocalization R₀ A S)ˣ` corresponding to `s : S`. -/
def unit (S : Set A) (s : S) : (UniversalLocalization R₀ A S)ˣ where
  val := ι S s.1
  inv := inv S s
  val_inv := UniversalLocalization.mul_inv S s
  inv_val := UniversalLocalization.inv_mul S s

@[simp]
theorem coe_unit (S : Set A) (s : S) :
    (unit (R₀ := R₀) S s : UniversalLocalization R₀ A S) = ι S s.1 :=
  rfl

@[simp]
theorem coe_unit_inv (S : Set A) (s : S) :
    (↑(unit (R₀ := R₀) S s)⁻¹ : UniversalLocalization R₀ A S) = inv S s :=
  rfl

/-- Every element of `S` becomes a unit in `UniversalLocalization R₀ A S`. -/
theorem isUnit (S : Set A) (s : S) : IsUnit (ι (R₀ := R₀) S s.1) :=
  ⟨unit S s, rfl⟩

/-- Universal mapping property of `UniversalLocalization R₀ A S`: any `R₀`-algebra homomorphism
`f : A →ₐ[R₀] B` mapping every element of `S` to a unit factors uniquely through `ι S`. -/
noncomputable def lift {B : Type*} [Ring B] [Algebra R₀ B] (S : Set A)
    (f : A →ₐ[R₀] B) (hf : ∀ s : S, IsUnit (f s.1)) :
    UniversalLocalization R₀ A S →ₐ[R₀] B :=
  RingQuot.liftAlgHom R₀
    ⟨FreeAlgebra.lift R₀ (Sum.elim f fun s ↦ (↑(hf s).unit⁻¹ : B)), by
      intro x y hrel
      induction hrel with
      | one => simp
      | add a b => simp
      | mul a b => simp
      | algebraMap r => simp
      | mul_inv s => simp
      | inv_mul s => simp⟩

@[simp, grind =]
theorem lift_ι {B : Type*} [Ring B] [Algebra R₀ B] (S : Set A)
    (f : A →ₐ[R₀] B) (hf : ∀ s : S, IsUnit (f s.1)) (a : A) :
    lift S f hf (ι S a) = f a := by
  change RingQuot.liftAlgHom R₀ _
    (RingQuot.mkAlgHom R₀ (UniversalLocalizationRel (R₀ := R₀) A S)
      (FreeAlgebra.ι R₀ (Sum.inl a))) = f a
  rw [RingQuot.liftAlgHom_mkAlgHom_apply]
  simp

/-- Left-inverse identity for `Algebra.UniversalLocalization.lift` on `inv S s`. -/
theorem lift_inv_mul {B : Type*} [Ring B] [Algebra R₀ B] (S : Set A)
    (f : A →ₐ[R₀] B) (hf : ∀ s : S, IsUnit (f s.1)) (s : S) :
    lift S f hf (inv S s) * f s.1 = 1 := by
  rw [← lift_ι S f hf s.1, ← map_mul, UniversalLocalization.inv_mul, map_one]

/-- Right-inverse identity for `Algebra.UniversalLocalization.lift` on `inv S s`. -/
theorem lift_mul_inv {B : Type*} [Ring B] [Algebra R₀ B] (S : Set A)
    (f : A →ₐ[R₀] B) (hf : ∀ s : S, IsUnit (f s.1)) (s : S) :
    f s.1 * lift S f hf (inv S s) = 1 := by
  rw [← lift_ι S f hf s.1, ← map_mul, UniversalLocalization.mul_inv, map_one]

/-- Extensionality for `R₀`-algebra homomorphisms out of `UniversalLocalization R₀ A S`:
agreement on the image of `ι S` forces equality on all of `UniversalLocalization R₀ A S`,
since two-sided inverses of `f (ι S s.1)` in `B` are unique. -/
@[ext]
theorem algHom_ext {B : Type*} [Ring B] [Algebra R₀ B] {S : Set A}
    {f g : UniversalLocalization R₀ A S →ₐ[R₀] B}
    (h : ∀ a : A, f (ι S a) = g (ι S a)) : f = g := by
  let mk : FreeAlgebra R₀ (A ⊕ S) →ₐ[R₀] UniversalLocalization R₀ A S :=
    RingQuot.mkAlgHom R₀ (UniversalLocalizationRel (R₀ := R₀) A S)
  have hcomp : f.comp mk = g.comp mk := by
    apply FreeAlgebra.hom_ext
    funext x
    rcases x with a | s
    · exact h a
    · have hinv₁ : f (inv S s) * f (ι S s.1) = 1 := by
        rw [← map_mul, UniversalLocalization.inv_mul, map_one]
      have hinv₂ : g (ι S s.1) * g (inv S s) = 1 := by
        rw [← map_mul, UniversalLocalization.mul_inv, map_one]
      change f (inv S s) = g (inv S s)
      calc f (inv S s)
          = f (inv S s) * 1 := (mul_one _).symm
        _ = f (inv S s) * (g (ι S s.1) * g (inv S s)) := by rw [hinv₂]
        _ = (f (inv S s) * f (ι S s.1)) * g (inv S s) := by rw [← h s.1, mul_assoc]
        _ = 1 * g (inv S s) := by rw [hinv₁]
        _ = g (inv S s) := one_mul _
  ext x
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective R₀ (UniversalLocalizationRel (R₀ := R₀) A S) x
  exact DFunLike.congr_fun hcomp y

/-- If `z : UniversalLocalization R₀ A S` commutes with `ι S a` for all `a : A` and with
`inv S s` for all `s : S`, then `z` commutes with every element of
`UniversalLocalization R₀ A S`. -/
theorem commute_of_commute_generators {S : Set A} (z : UniversalLocalization R₀ A S)
    (hA : ∀ a : A, Commute z (ι S a)) (hS : ∀ s : S, Commute z (inv S s)) :
    ∀ x : UniversalLocalization R₀ A S, Commute z x := by
  intro x
  let mk : FreeAlgebra R₀ (A ⊕ S) →ₐ[R₀] UniversalLocalization R₀ A S :=
    RingQuot.mkAlgHom R₀ (UniversalLocalizationRel (R₀ := R₀) A S)
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective R₀ (UniversalLocalizationRel (R₀ := R₀) A S) x
  change Commute z (mk y)
  induction y with
  | grade0 r =>
    rw [AlgHom.commutes]
    exact (Algebra.commutes r z).symm
  | grade1 u =>
    rcases u with a | s
    · exact hA a
    · exact hS s
  | mul a b ha hb =>
    rw [map_mul]
    exact ha.mul_right hb
  | add a b ha hb =>
    rw [map_add]
    exact ha.add_right hb

/-- Any central element `z : A` maps to a central element `ι S z` in
`UniversalLocalization R₀ A S`. -/
theorem isCentral_ι_of_forall_commute (S : Set A) (z : A) (hz : ∀ a : A, Commute z a) :
    ∀ x : UniversalLocalization R₀ A S, Commute (ι S z) x := by
  refine commute_of_commute_generators (ι (R₀ := R₀) S z) (fun a ↦ ?_) (fun s ↦ ?_)
  · rw [commute_iff_eq, ← map_mul, ← map_mul, (hz a).eq]
  · have hzs : Commute (ι (R₀ := R₀) S z) (ι S s.1) := by
      rw [commute_iff_eq, ← map_mul, ← map_mul, (hz s.1).eq]
    rw [commute_iff_eq]
    calc ι (R₀ := R₀) S z * inv S s
        = (inv S s * ι S s.1) * (ι S z * inv S s) := by
          rw [UniversalLocalization.inv_mul, one_mul]
      _ = inv S s * (ι S s.1 * ι S z) * inv S s := by simp only [mul_assoc]
      _ = inv S s * (ι S z * ι S s.1) * inv S s := by rw [hzs.symm.eq]
      _ = inv S s * ι S z * (ι S s.1 * inv S s) := by simp only [mul_assoc]
      _ = inv S s * ι S z := by rw [UniversalLocalization.mul_inv, mul_one]

/-- Mapping by `ι S` preserves membership in the `R₀`-algebra center `Subalgebra.center`. -/
theorem mem_center_ι (S : Set A) {z : A} (hz : z ∈ Subalgebra.center R₀ A) :
    ι S z ∈ Subalgebra.center R₀ (UniversalLocalization R₀ A S) := by
  rw [Subalgebra.mem_center_iff] at hz ⊢
  intro x
  exact (isCentral_ι_of_forall_commute S z (fun a ↦ (hz a).symm) x).symm.eq

end

end UniversalLocalization

/-! ### 2. Cohn's Universal Matrix Localization -/

/-- Defining relations on `FreeAlgebra R₀ (A ⊕ (Σ k : κ, Fin (d k) × Fin (d k)))` for Cohn's
universal matrix localization of an associative `R₀`-algebra `A` inverting an indexed family of
square matrices `M : ∀ k : κ, Matrix (Fin (d k)) (Fin (d k)) A`. -/
inductive MatrixUniversalLocalizationRel {R₀ : Type*} (A : Type*) [CommRing R₀] [Ring A]
    [Algebra R₀ A] {κ : Type*} {d : κ → ℕ} (M : ∀ k : κ, Matrix (Fin (d k)) (Fin (d k)) A) :
    FreeAlgebra R₀ (A ⊕ (Σ k : κ, Fin (d k) × Fin (d k))) →
      FreeAlgebra R₀ (A ⊕ (Σ k : κ, Fin (d k) × Fin (d k))) → Prop
  | one : MatrixUniversalLocalizationRel A M (FreeAlgebra.ι R₀ (Sum.inl (1 : A))) 1
  | add (a b : A) : MatrixUniversalLocalizationRel A M
      (FreeAlgebra.ι R₀ (Sum.inl (a + b)))
      (FreeAlgebra.ι R₀ (Sum.inl a) + FreeAlgebra.ι R₀ (Sum.inl b))
  | mul (a b : A) : MatrixUniversalLocalizationRel A M
      (FreeAlgebra.ι R₀ (Sum.inl (a * b)))
      (FreeAlgebra.ι R₀ (Sum.inl a) * FreeAlgebra.ι R₀ (Sum.inl b))
  | algebraMap (r : R₀) : MatrixUniversalLocalizationRel A M
      (FreeAlgebra.ι R₀ (Sum.inl (algebraMap R₀ A r)))
      (algebraMap R₀ (FreeAlgebra R₀ (A ⊕ (Σ k : κ, Fin (d k) × Fin (d k)))) r)
  | mul_inv (k : κ) (u v : Fin (d k)) : MatrixUniversalLocalizationRel A M
      (∑ t : Fin (d k),
        FreeAlgebra.ι R₀ (Sum.inl (M k u t)) * FreeAlgebra.ι R₀ (Sum.inr ⟨k, (t, v)⟩))
      (if u = v then 1 else 0)
  | inv_mul (k : κ) (u v : Fin (d k)) : MatrixUniversalLocalizationRel A M
      (∑ t : Fin (d k),
        FreeAlgebra.ι R₀ (Sum.inr ⟨k, (u, t)⟩) * FreeAlgebra.ι R₀ (Sum.inl (M k t v)))
      (if u = v then 1 else 0)

/-- Cohn's universal matrix localization `A⟨Σ⁻¹⟩` of an associative `R₀`-algebra `A` inverting an
indexed family of square matrices `M : ∀ k : κ, Matrix (Fin (d k)) (Fin (d k)) A`. -/
def MatrixUniversalLocalization (R₀ A : Type*) [CommRing R₀] [Ring A] [Algebra R₀ A]
    {κ : Type*} {d : κ → ℕ} (M : ∀ k : κ, Matrix (Fin (d k)) (Fin (d k)) A) : Type _ :=
  RingQuot (MatrixUniversalLocalizationRel (R₀ := R₀) A M)

namespace MatrixUniversalLocalization

section

variable {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
variable {κ : Type*} {d : κ → ℕ}

instance instRing (M : ∀ k : κ, Matrix (Fin (d k)) (Fin (d k)) A) :
    Ring (MatrixUniversalLocalization R₀ A M) :=
  inferInstanceAs (Ring (RingQuot (MatrixUniversalLocalizationRel (R₀ := R₀) A M)))

instance instAlgebra (M : ∀ k : κ, Matrix (Fin (d k)) (Fin (d k)) A) :
    Algebra R₀ (MatrixUniversalLocalization R₀ A M) :=
  inferInstanceAs (Algebra R₀ (RingQuot (MatrixUniversalLocalizationRel (R₀ := R₀) A M)))

instance instInhabited (M : ∀ k : κ, Matrix (Fin (d k)) (Fin (d k)) A) :
    Inhabited (MatrixUniversalLocalization R₀ A M) :=
  inferInstanceAs (Inhabited (RingQuot (MatrixUniversalLocalizationRel (R₀ := R₀) A M)))

/-- Canonical `R₀`-algebra homomorphism `A →ₐ[R₀] MatrixUniversalLocalization R₀ A M`. -/
def ι (M : ∀ k : κ, Matrix (Fin (d k)) (Fin (d k)) A) :
    A →ₐ[R₀] MatrixUniversalLocalization R₀ A M where
  toFun a := RingQuot.mkAlgHom R₀ (MatrixUniversalLocalizationRel (R₀ := R₀) A M)
    (FreeAlgebra.ι R₀ (Sum.inl a))
  map_one' := by
    let mk : FreeAlgebra R₀ (A ⊕ (Σ k : κ, Fin (d k) × Fin (d k))) →ₐ[R₀]
        MatrixUniversalLocalization R₀ A M :=
      RingQuot.mkAlgHom R₀ (MatrixUniversalLocalizationRel (R₀ := R₀) A M)
    change mk (FreeAlgebra.ι R₀ (Sum.inl (1 : A))) = 1
    rw [← map_one mk]
    exact RingQuot.mkAlgHom_rel R₀
      (MatrixUniversalLocalizationRel.one (R₀ := R₀) (A := A) (M := M))
  map_mul' a b := by
    let mk : FreeAlgebra R₀ (A ⊕ (Σ k : κ, Fin (d k) × Fin (d k))) →ₐ[R₀]
        MatrixUniversalLocalization R₀ A M :=
      RingQuot.mkAlgHom R₀ (MatrixUniversalLocalizationRel (R₀ := R₀) A M)
    change mk (FreeAlgebra.ι R₀ (Sum.inl (a * b))) =
      mk (FreeAlgebra.ι R₀ (Sum.inl a)) * mk (FreeAlgebra.ι R₀ (Sum.inl b))
    rw [← map_mul mk]
    exact RingQuot.mkAlgHom_rel R₀ (MatrixUniversalLocalizationRel.mul a b)
  map_zero' := by
    let mk : FreeAlgebra R₀ (A ⊕ (Σ k : κ, Fin (d k) × Fin (d k))) →ₐ[R₀]
        MatrixUniversalLocalization R₀ A M :=
      RingQuot.mkAlgHom R₀ (MatrixUniversalLocalizationRel (R₀ := R₀) A M)
    change mk (FreeAlgebra.ι R₀ (Sum.inl (0 : A))) = 0
    rw [← map_zero (algebraMap R₀ A),
      ← map_zero (algebraMap R₀ (MatrixUniversalLocalization R₀ A M)), ← AlgHom.commutes mk 0]
    exact RingQuot.mkAlgHom_rel R₀ (MatrixUniversalLocalizationRel.algebraMap 0)
  map_add' a b := by
    let mk : FreeAlgebra R₀ (A ⊕ (Σ k : κ, Fin (d k) × Fin (d k))) →ₐ[R₀]
        MatrixUniversalLocalization R₀ A M :=
      RingQuot.mkAlgHom R₀ (MatrixUniversalLocalizationRel (R₀ := R₀) A M)
    change mk (FreeAlgebra.ι R₀ (Sum.inl (a + b))) =
      mk (FreeAlgebra.ι R₀ (Sum.inl a)) + mk (FreeAlgebra.ι R₀ (Sum.inl b))
    rw [← map_add mk]
    exact RingQuot.mkAlgHom_rel R₀ (MatrixUniversalLocalizationRel.add a b)
  commutes' r := by
    let mk : FreeAlgebra R₀ (A ⊕ (Σ k : κ, Fin (d k) × Fin (d k))) →ₐ[R₀]
        MatrixUniversalLocalization R₀ A M :=
      RingQuot.mkAlgHom R₀ (MatrixUniversalLocalizationRel (R₀ := R₀) A M)
    change mk (FreeAlgebra.ι R₀ (Sum.inl (algebraMap R₀ A r))) =
      algebraMap R₀ (MatrixUniversalLocalization R₀ A M) r
    rw [← AlgHom.commutes mk r]
    exact RingQuot.mkAlgHom_rel R₀ (MatrixUniversalLocalizationRel.algebraMap r)

/-- Definitional application of `Algebra.MatrixUniversalLocalization.ι`. -/
theorem ι_apply (M : ∀ k : κ, Matrix (Fin (d k)) (Fin (d k)) A) (a : A) :
    ι M a = RingQuot.mkAlgHom R₀ (MatrixUniversalLocalizationRel (R₀ := R₀) A M)
      (FreeAlgebra.ι R₀ (Sum.inl a)) :=
  rfl

/-- `(u, v)`-entry of the formal inverse matrix of `M k` in
`MatrixUniversalLocalization R₀ A M`. -/
def invEntry (M : ∀ k : κ, Matrix (Fin (d k)) (Fin (d k)) A) (k : κ) (u v : Fin (d k)) :
    MatrixUniversalLocalization R₀ A M :=
  RingQuot.mkAlgHom R₀ (MatrixUniversalLocalizationRel (R₀ := R₀) A M)
    (FreeAlgebra.ι R₀ (Sum.inr ⟨k, (u, v)⟩))

/-- Definitional expansion of `Algebra.MatrixUniversalLocalization.invEntry`. -/
theorem invEntry_def (M : ∀ k : κ, Matrix (Fin (d k)) (Fin (d k)) A) (k : κ) (u v : Fin (d k)) :
    invEntry M k u v = RingQuot.mkAlgHom R₀ (MatrixUniversalLocalizationRel (R₀ := R₀) A M)
      (FreeAlgebra.ι R₀ (Sum.inr ⟨k, (u, v)⟩)) :=
  rfl

/-- Formal two-sided inverse matrix of `(ι M).mapMatrix (M k)` over
`MatrixUniversalLocalization R₀ A M`. -/
def invMatrix (M : ∀ k : κ, Matrix (Fin (d k)) (Fin (d k)) A) (k : κ) :
    Matrix (Fin (d k)) (Fin (d k)) (MatrixUniversalLocalization R₀ A M) :=
  Matrix.of fun u v ↦ invEntry M k u v

/-- Definitional expansion of `Algebra.MatrixUniversalLocalization.invMatrix`. -/
theorem invMatrix_def (M : ∀ k : κ, Matrix (Fin (d k)) (Fin (d k)) A) (k : κ) :
    invMatrix (R₀ := R₀) M k = Matrix.of fun u v ↦ invEntry (R₀ := R₀) M k u v :=
  rfl

@[simp, grind =]
theorem invMatrix_apply (M : ∀ k : κ, Matrix (Fin (d k)) (Fin (d k)) A)
    (k : κ) (u v : Fin (d k)) :
    invMatrix (R₀ := R₀) M k u v = invEntry (R₀ := R₀) M k u v :=
  rfl

/-- Right-inverse matrix identity `(ι M).toRingHom.mapMatrix (M k) * invMatrix M k = 1`. -/
theorem mapMatrix_mul_invMatrix (M : ∀ k : κ, Matrix (Fin (d k)) (Fin (d k)) A) (k : κ) :
    (ι (R₀ := R₀) M).toRingHom.mapMatrix (M k) * invMatrix (R₀ := R₀) M k = 1 := by
  let mk : FreeAlgebra R₀ (A ⊕ (Σ k : κ, Fin (d k) × Fin (d k))) →ₐ[R₀]
      MatrixUniversalLocalization R₀ A M :=
    RingQuot.mkAlgHom R₀ (MatrixUniversalLocalizationRel (R₀ := R₀) A M)
  ext u v
  rw [Matrix.mul_apply, Matrix.one_apply]
  change (∑ t : Fin (d k),
      mk (FreeAlgebra.ι R₀ (Sum.inl (M k u t))) * mk (FreeAlgebra.ι R₀ (Sum.inr ⟨k, (t, v)⟩))) =
    if u = v then 1 else 0
  simp_rw [← map_mul mk]
  rw [← map_sum mk]
  have hrel := RingQuot.mkAlgHom_rel R₀
    (MatrixUniversalLocalizationRel.mul_inv (R₀ := R₀) (A := A) (M := M) k u v)
  refine hrel.trans ?_
  by_cases huv : u = v <;> simp only [huv, ↓reduceIte, map_one, map_zero] <;> rfl

@[simp]
theorem map_mul_invMatrix (M : ∀ k : κ, Matrix (Fin (d k)) (Fin (d k)) A) (k : κ) :
    (M k).map (ι (R₀ := R₀) M) * invMatrix (R₀ := R₀) M k = 1 :=
  mapMatrix_mul_invMatrix M k

/-- Left-inverse matrix identity `invMatrix M k * (ι M).toRingHom.mapMatrix (M k) = 1`. -/
theorem invMatrix_mul_mapMatrix (M : ∀ k : κ, Matrix (Fin (d k)) (Fin (d k)) A) (k : κ) :
    invMatrix (R₀ := R₀) M k * (ι (R₀ := R₀) M).toRingHom.mapMatrix (M k) = 1 := by
  let mk : FreeAlgebra R₀ (A ⊕ (Σ k : κ, Fin (d k) × Fin (d k))) →ₐ[R₀]
      MatrixUniversalLocalization R₀ A M :=
    RingQuot.mkAlgHom R₀ (MatrixUniversalLocalizationRel (R₀ := R₀) A M)
  ext u v
  rw [Matrix.mul_apply, Matrix.one_apply]
  change (∑ t : Fin (d k),
      mk (FreeAlgebra.ι R₀ (Sum.inr ⟨k, (u, t)⟩)) * mk (FreeAlgebra.ι R₀ (Sum.inl (M k t v)))) =
    if u = v then 1 else 0
  simp_rw [← map_mul mk]
  rw [← map_sum mk]
  have hrel := RingQuot.mkAlgHom_rel R₀
    (MatrixUniversalLocalizationRel.inv_mul (R₀ := R₀) (A := A) (M := M) k u v)
  refine hrel.trans ?_
  by_cases huv : u = v <;> simp only [huv, ↓reduceIte, map_one, map_zero] <;> rfl

@[simp]
theorem invMatrix_mul_map (M : ∀ k : κ, Matrix (Fin (d k)) (Fin (d k)) A) (k : κ) :
    invMatrix (R₀ := R₀) M k * (M k).map (ι (R₀ := R₀) M) = 1 :=
  invMatrix_mul_mapMatrix M k

/-- Bundled matrix unit in
`(Matrix (Fin (d k)) (Fin (d k)) (MatrixUniversalLocalization R₀ A M))ˣ` corresponding to `M k`. -/
def unitMatrix (M : ∀ k : κ, Matrix (Fin (d k)) (Fin (d k)) A) (k : κ) :
    (Matrix (Fin (d k)) (Fin (d k)) (MatrixUniversalLocalization R₀ A M))ˣ where
  val := (ι M).toRingHom.mapMatrix (M k)
  inv := invMatrix M k
  val_inv := mapMatrix_mul_invMatrix M k
  inv_val := invMatrix_mul_mapMatrix M k

@[simp]
theorem coe_unitMatrix (M : ∀ k : κ, Matrix (Fin (d k)) (Fin (d k)) A) (k : κ) :
    (unitMatrix (R₀ := R₀) M k :
      Matrix (Fin (d k)) (Fin (d k)) (MatrixUniversalLocalization R₀ A M)) =
      (ι M).toRingHom.mapMatrix (M k) :=
  rfl

@[simp]
theorem coe_unitMatrix_inv (M : ∀ k : κ, Matrix (Fin (d k)) (Fin (d k)) A) (k : κ) :
    (↑(unitMatrix (R₀ := R₀) M k)⁻¹ :
      Matrix (Fin (d k)) (Fin (d k)) (MatrixUniversalLocalization R₀ A M)) =
      invMatrix M k :=
  rfl

/-- Every matrix `M k` becomes an invertible matrix over `MatrixUniversalLocalization R₀ A M`. -/
theorem isUnit_mapMatrix (M : ∀ k : κ, Matrix (Fin (d k)) (Fin (d k)) A) (k : κ) :
    IsUnit ((ι (R₀ := R₀) M).toRingHom.mapMatrix (M k)) :=
  ⟨unitMatrix M k, rfl⟩

/-- Universal mapping property of `MatrixUniversalLocalization R₀ A M`: any `R₀`-algebra
homomorphism `f : A →ₐ[R₀] B` sending every matrix `M k` to an invertible matrix over `B` factors
uniquely through `ι M`. -/
noncomputable def lift {B : Type*} [Ring B] [Algebra R₀ B]
    (M : ∀ k : κ, Matrix (Fin (d k)) (Fin (d k)) A)
    (f : A →ₐ[R₀] B) (hf : ∀ k : κ, IsUnit (f.toRingHom.mapMatrix (M k))) :
    MatrixUniversalLocalization R₀ A M →ₐ[R₀] B :=
  RingQuot.liftAlgHom R₀
    ⟨FreeAlgebra.lift R₀
        (Sum.elim f fun p ↦
          ((↑(hf p.1).unit⁻¹ : Matrix (Fin (d p.1)) (Fin (d p.1)) B) p.2.1 p.2.2)), by
      intro x y hrel
      induction hrel with
      | one => simp
      | add a b => simp
      | mul a b => simp
      | algebraMap r => simp
      | mul_inv k u v =>
        simp only [map_sum, map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr]
        have hmul :
            (∑ t : Fin (d k),
              f (M k u t) * (↑(hf k).unit⁻¹ : Matrix (Fin (d k)) (Fin (d k)) B) t v) =
            (f.toRingHom.mapMatrix (M k) *
              (↑(hf k).unit⁻¹ : Matrix (Fin (d k)) (Fin (d k)) B)) u v := by
          simp [Matrix.mul_apply]
        rw [hmul, (hf k).mul_val_inv, Matrix.one_apply]
        by_cases huv : u = v <;> simp [huv]
      | inv_mul k u v =>
        simp only [map_sum, map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr]
        have hmul :
            (∑ t : Fin (d k),
              (↑(hf k).unit⁻¹ : Matrix (Fin (d k)) (Fin (d k)) B) u t * f (M k t v)) =
            ((↑(hf k).unit⁻¹ : Matrix (Fin (d k)) (Fin (d k)) B) *
              f.toRingHom.mapMatrix (M k)) u v := by
          simp [Matrix.mul_apply]
        rw [hmul, (hf k).val_inv_mul, Matrix.one_apply]
        by_cases huv : u = v <;> simp [huv]⟩

@[simp, grind =]
theorem lift_ι {B : Type*} [Ring B] [Algebra R₀ B]
    (M : ∀ k : κ, Matrix (Fin (d k)) (Fin (d k)) A)
    (f : A →ₐ[R₀] B) (hf : ∀ k : κ, IsUnit (f.toRingHom.mapMatrix (M k))) (a : A) :
    lift M f hf (ι M a) = f a := by
  change RingQuot.liftAlgHom R₀ _
    (RingQuot.mkAlgHom R₀ (MatrixUniversalLocalizationRel (R₀ := R₀) A M)
      (FreeAlgebra.ι R₀ (Sum.inl a))) = f a
  rw [RingQuot.liftAlgHom_mkAlgHom_apply]
  simp

/-- Left-inverse matrix identity for `Algebra.MatrixUniversalLocalization.lift` on
`invMatrix M k`. -/
theorem lift_invMatrix_mul {B : Type*} [Ring B] [Algebra R₀ B]
    (M : ∀ k : κ, Matrix (Fin (d k)) (Fin (d k)) A)
    (f : A →ₐ[R₀] B) (hf : ∀ k : κ, IsUnit (f.toRingHom.mapMatrix (M k))) (k : κ) :
    (lift M f hf).toRingHom.mapMatrix (invMatrix M k) * f.toRingHom.mapMatrix (M k) = 1 := by
  have hmap : f.toRingHom.mapMatrix (M k) =
      (lift M f hf).toRingHom.mapMatrix ((ι M).toRingHom.mapMatrix (M k)) := by
    ext u v
    simp
  rw [hmap, ← map_mul (lift M f hf).toRingHom.mapMatrix, invMatrix_mul_mapMatrix, map_one]

/-- Right-inverse matrix identity for `Algebra.MatrixUniversalLocalization.lift` on
`invMatrix M k`. -/
theorem lift_mul_invMatrix {B : Type*} [Ring B] [Algebra R₀ B]
    (M : ∀ k : κ, Matrix (Fin (d k)) (Fin (d k)) A)
    (f : A →ₐ[R₀] B) (hf : ∀ k : κ, IsUnit (f.toRingHom.mapMatrix (M k))) (k : κ) :
    f.toRingHom.mapMatrix (M k) * (lift M f hf).toRingHom.mapMatrix (invMatrix M k) = 1 := by
  have hmap : f.toRingHom.mapMatrix (M k) =
      (lift M f hf).toRingHom.mapMatrix ((ι M).toRingHom.mapMatrix (M k)) := by
    ext u v
    simp
  rw [hmap, ← map_mul (lift M f hf).toRingHom.mapMatrix, mapMatrix_mul_invMatrix, map_one]

/-- Extensionality for `R₀`-algebra homomorphisms out of `MatrixUniversalLocalization R₀ A M`:
agreement on the image of `ι M` forces equality on all of `MatrixUniversalLocalization R₀ A M`
by uniqueness of two-sided matrix inverses in `Matrix (Fin (d k)) (Fin (d k)) B`. -/
@[ext]
theorem algHom_ext {B : Type*} [Ring B] [Algebra R₀ B]
    {M : ∀ k : κ, Matrix (Fin (d k)) (Fin (d k)) A}
    {f g : MatrixUniversalLocalization R₀ A M →ₐ[R₀] B}
    (h : ∀ a : A, f (ι M a) = g (ι M a)) : f = g := by
  let mk : FreeAlgebra R₀ (A ⊕ (Σ k : κ, Fin (d k) × Fin (d k))) →ₐ[R₀]
      MatrixUniversalLocalization R₀ A M :=
    RingQuot.mkAlgHom R₀ (MatrixUniversalLocalizationRel (R₀ := R₀) A M)
  have hcomp : f.comp mk = g.comp mk := by
    apply FreeAlgebra.hom_ext
    funext x
    rcases x with a | ⟨k, u, v⟩
    · exact h a
    · let fM : Matrix (Fin (d k)) (Fin (d k)) B :=
        f.toRingHom.mapMatrix ((ι M).toRingHom.mapMatrix (M k))
      let gM : Matrix (Fin (d k)) (Fin (d k)) B :=
        g.toRingHom.mapMatrix ((ι M).toRingHom.mapMatrix (M k))
      let fInv : Matrix (Fin (d k)) (Fin (d k)) B := f.toRingHom.mapMatrix (invMatrix M k)
      let gInv : Matrix (Fin (d k)) (Fin (d k)) B := g.toRingHom.mapMatrix (invMatrix M k)
      have hfgM : fM = gM := by
        ext i j
        exact h (M k i j)
      have hinv₁ : fInv * fM = 1 := by
        dsimp only [fInv, fM]
        rw [← map_mul f.toRingHom.mapMatrix, invMatrix_mul_mapMatrix, map_one]
      have hinv₂ : gM * gInv = 1 := by
        dsimp only [gInv, gM]
        rw [← map_mul g.toRingHom.mapMatrix, mapMatrix_mul_invMatrix, map_one]
      have hmat : fInv = gInv := by
        calc fInv
            = fInv * 1 := (Matrix.mul_one _).symm
          _ = fInv * (gM * gInv) := by rw [hinv₂]
          _ = (fInv * fM) * gInv := by rw [← hfgM, Matrix.mul_assoc]
          _ = 1 * gInv := by rw [hinv₁]
          _ = gInv := Matrix.one_mul _
      exact congrFun (congrFun hmat u) v
  ext x
  obtain ⟨y, rfl⟩ :=
    RingQuot.mkAlgHom_surjective R₀ (MatrixUniversalLocalizationRel (R₀ := R₀) A M) x
  exact DFunLike.congr_fun hcomp y

/-- If `z : MatrixUniversalLocalization R₀ A M` commutes with `ι M a` for all `a : A` and with
every inverse-matrix entry `invEntry M k u v`, then `z` commutes with every element of
`MatrixUniversalLocalization R₀ A M`. -/
theorem commute_of_commute_generators {M : ∀ k : κ, Matrix (Fin (d k)) (Fin (d k)) A}
    (z : MatrixUniversalLocalization R₀ A M)
    (hA : ∀ a : A, Commute z (ι M a))
    (hInv : ∀ (k : κ) (u v : Fin (d k)), Commute z (invEntry M k u v)) :
    ∀ x : MatrixUniversalLocalization R₀ A M, Commute z x := by
  intro x
  let mk : FreeAlgebra R₀ (A ⊕ (Σ k : κ, Fin (d k) × Fin (d k))) →ₐ[R₀]
      MatrixUniversalLocalization R₀ A M :=
    RingQuot.mkAlgHom R₀ (MatrixUniversalLocalizationRel (R₀ := R₀) A M)
  obtain ⟨y, rfl⟩ :=
    RingQuot.mkAlgHom_surjective R₀ (MatrixUniversalLocalizationRel (R₀ := R₀) A M) x
  change Commute z (mk y)
  induction y with
  | grade0 r =>
    rw [AlgHom.commutes]
    exact (Algebra.commutes r z).symm
  | grade1 w =>
    rcases w with a | ⟨k, u, v⟩
    · exact hA a
    · exact hInv k u v
  | mul a b ha hb =>
    rw [map_mul]
    exact ha.mul_right hb
  | add a b ha hb =>
    rw [map_add]
    exact ha.add_right hb

/-- Any central element `z : A` maps to a central element `ι M z` in
`MatrixUniversalLocalization R₀ A M`. -/
theorem isCentral_ι_of_forall_commute (M : ∀ k : κ, Matrix (Fin (d k)) (Fin (d k)) A)
    (z : A) (hz : ∀ a : A, Commute z a) :
    ∀ x : MatrixUniversalLocalization R₀ A M, Commute (ι M z) x := by
  refine commute_of_commute_generators (ι (R₀ := R₀) M z) (fun a ↦ ?_) (fun k u v ↦ ?_)
  · rw [commute_iff_eq, ← map_mul, ← map_mul, (hz a).eq]
  · let z' : MatrixUniversalLocalization R₀ A M := ι M z
    let D : Matrix (Fin (d k)) (Fin (d k)) (MatrixUniversalLocalization R₀ A M) :=
      Matrix.of fun i j ↦ if i = j then z' else 0
    let M' : Matrix (Fin (d k)) (Fin (d k)) (MatrixUniversalLocalization R₀ A M) :=
      (ι M).toRingHom.mapMatrix (M k)
    let W : Matrix (Fin (d k)) (Fin (d k)) (MatrixUniversalLocalization R₀ A M) :=
      invMatrix M k
    have hD_mul : ∀ (X : Matrix (Fin (d k)) (Fin (d k)) (MatrixUniversalLocalization R₀ A M))
        (i j : Fin (d k)), (D * X) i j = z' * X i j := by
      intro X i j
      simp [D, Matrix.mul_apply]
    have hmul_D : ∀ (X : Matrix (Fin (d k)) (Fin (d k)) (MatrixUniversalLocalization R₀ A M))
        (i j : Fin (d k)), (X * D) i j = X i j * z' := by
      intro X i j
      simp [D, Matrix.mul_apply]
    have hDM : D * M' = M' * D := by
      ext i j
      rw [hD_mul, hmul_D]
      change ι M z * ι M (M k i j) = ι M (M k i j) * ι M z
      rw [← map_mul, ← map_mul, (hz (M k i j)).eq]
    have hDW : D * W = W * D := by
      calc D * W
          = (W * M') * (D * W) := by rw [invMatrix_mul_mapMatrix, Matrix.one_mul]
        _ = W * (M' * D) * W := by simp only [Matrix.mul_assoc]
        _ = W * (D * M') * W := by rw [hDM.symm]
        _ = W * D * (M' * W) := by simp only [Matrix.mul_assoc]
        _ = W * D := by rw [mapMatrix_mul_invMatrix, Matrix.mul_one]
    rw [commute_iff_eq]
    have hentry := congrFun (congrFun hDW u) v
    rwa [hD_mul, hmul_D] at hentry

/-- Mapping by `ι M` preserves membership in the `R₀`-algebra center `Subalgebra.center`. -/
theorem mem_center_ι (M : ∀ k : κ, Matrix (Fin (d k)) (Fin (d k)) A)
    {z : A} (hz : z ∈ Subalgebra.center R₀ A) :
    ι M z ∈ Subalgebra.center R₀ (MatrixUniversalLocalization R₀ A M) := by
  rw [Subalgebra.mem_center_iff] at hz ⊢
  intro x
  exact (isCentral_ι_of_forall_commute M z (fun a ↦ (hz a).symm) x).symm.eq

/-- If there exists an `R₀`-algebra homomorphism `f : A →ₐ[R₀] B` into a nontrivial `R₀`-algebra
`B` sending every `M k` to an invertible matrix, then `MatrixUniversalLocalization R₀ A M` is
nontrivial. -/
theorem nontrivial_of_isUnit_mapMatrix {B : Type*} [Ring B] [Algebra R₀ B] [Nontrivial B]
    {M : ∀ k : κ, Matrix (Fin (d k)) (Fin (d k)) A}
    (f : A →ₐ[R₀] B) (hf : ∀ k : κ, IsUnit (f.toRingHom.mapMatrix (M k))) :
    Nontrivial (MatrixUniversalLocalization R₀ A M) :=
  (lift M f hf).domain_nontrivial

end

end MatrixUniversalLocalization

end Algebra

namespace ReflectionEquation

/-! ### 3. General Localized Reflection Equation Algebras & Benchmarks -/

section LocalizedREAlgebra

variable {R₀ : Type*} [CommRing R₀]

/-- Universal localization `𝒜(R, n)⟨S⁻¹⟩` of the `n × n` Reflection Equation Algebra
`REAlgebra q n` at an arbitrary subset `S : Set (REAlgebra q n)`. -/
def LocalizedREAlgebra (q : R₀ˣ) {n : ℕ} (S : Set (REAlgebra q n)) : Type _ :=
  Algebra.UniversalLocalization R₀ (REAlgebra q n) S

instance instRingLocalizedREAlgebra (q : R₀ˣ) {n : ℕ} (S : Set (REAlgebra q n)) :
    Ring (LocalizedREAlgebra q S) :=
  inferInstanceAs (Ring (Algebra.UniversalLocalization R₀ (REAlgebra q n) S))

instance instAlgebraLocalizedREAlgebra (q : R₀ˣ) {n : ℕ} (S : Set (REAlgebra q n)) :
    Algebra R₀ (LocalizedREAlgebra q S) :=
  inferInstanceAs (Algebra R₀ (Algebra.UniversalLocalization R₀ (REAlgebra q n) S))

instance instInhabitedLocalizedREAlgebra (q : R₀ˣ) {n : ℕ} (S : Set (REAlgebra q n)) :
    Inhabited (LocalizedREAlgebra q S) :=
  inferInstanceAs (Inhabited (Algebra.UniversalLocalization R₀ (REAlgebra q n) S))

/-- Canonical localization homomorphism `REAlgebra q n →ₐ[R₀] LocalizedREAlgebra q S`. -/
def locMap (q : R₀ˣ) {n : ℕ} (S : Set (REAlgebra q n)) :
    REAlgebra q n →ₐ[R₀] LocalizedREAlgebra q S :=
  Algebra.UniversalLocalization.ι S

/-- Definitional expansion of `ReflectionEquation.locMap`. -/
theorem locMap_def (q : R₀ˣ) {n : ℕ} (S : Set (REAlgebra q n)) :
    locMap q S = Algebra.UniversalLocalization.ι S :=
  rfl

/-- `(i, j)`-th matrix generator of `LocalizedREAlgebra q S`. -/
def locGen (q : R₀ˣ) {n : ℕ} (S : Set (REAlgebra q n)) (i j : Fin n) :
    LocalizedREAlgebra q S :=
  locMap q S (REAlgebra.gen q i j)

/-- Definitional expansion of `ReflectionEquation.locGen`. -/
theorem locGen_def (q : R₀ˣ) {n : ℕ} (S : Set (REAlgebra q n)) (i j : Fin n) :
    locGen q S i j = locMap q S (REAlgebra.gen q i j) :=
  rfl

/-- Generating `n × n` matrix of `LocalizedREAlgebra q S`. -/
def locGenMatrix (q : R₀ˣ) {n : ℕ} (S : Set (REAlgebra q n)) :
    Matrix (Fin n) (Fin n) (LocalizedREAlgebra q S) :=
  Matrix.of fun i j ↦ locGen q S i j

/-- Definitional expansion of `ReflectionEquation.locGenMatrix`. -/
theorem locGenMatrix_def (q : R₀ˣ) {n : ℕ} (S : Set (REAlgebra q n)) :
    locGenMatrix q S = Matrix.of fun i j ↦ locGen q S i j :=
  rfl

@[simp, grind =]
theorem locGenMatrix_apply (q : R₀ˣ) {n : ℕ} (S : Set (REAlgebra q n)) (i j : Fin n) :
    locGenMatrix q S i j = locGen q S i j :=
  rfl

/-- The generating `n × n` matrix `locGenMatrix q S` of `LocalizedREAlgebra q S` satisfies the
quadratic Reflection Equation `R L₁ R L₁ = L₁ R L₁ R`. -/
theorem isReflectionMatrix_locGenMatrix (q : R₀ˣ) {n : ℕ} (S : Set (REAlgebra q n)) :
    (locGenMatrix q S).IsReflectionMatrix q := by
  have h : locGenMatrix q S =
      (locMap q S).toRingHom.mapMatrix (REAlgebra.genMatrix q n) := by
    ext i j
    rfl
  rw [h]
  exact (REAlgebra.isReflectionMatrix_genMatrix q n).map (locMap q S)

namespace LocalizedREAlgebra

/-- Universal mapping property of `LocalizedREAlgebra q S`: any `n × n` reflection matrix `L` over
an `R₀`-algebra `B` whose associated evaluation homomorphism `REAlgebra.lift L hL` sends every
element of `S` to a unit in `B` induces a unique `R₀`-algebra homomorphism
`LocalizedREAlgebra q S →ₐ[R₀] B` sending `locGen q S i j ↦ L i j`. -/
noncomputable def lift {B : Type*} [Ring B] [Algebra R₀ B] {q : R₀ˣ} {n : ℕ}
    (S : Set (REAlgebra q n)) (L : Matrix (Fin n) (Fin n) B) (hL : L.IsReflectionMatrix q)
    (hS : ∀ s : S, IsUnit (REAlgebra.lift L hL s.1)) :
    LocalizedREAlgebra q S →ₐ[R₀] B :=
  Algebra.UniversalLocalization.lift S (REAlgebra.lift L hL) hS

@[simp, grind =]
theorem lift_locMap {B : Type*} [Ring B] [Algebra R₀ B] {q : R₀ˣ} {n : ℕ}
    (S : Set (REAlgebra q n)) (L : Matrix (Fin n) (Fin n) B) (hL : L.IsReflectionMatrix q)
    (hS : ∀ s : S, IsUnit (REAlgebra.lift L hL s.1)) (a : REAlgebra q n) :
    lift S L hL hS (locMap q S a) = REAlgebra.lift L hL a :=
  Algebra.UniversalLocalization.lift_ι S (REAlgebra.lift L hL) hS a

@[simp, grind =]
theorem lift_locGen {B : Type*} [Ring B] [Algebra R₀ B] {q : R₀ˣ} {n : ℕ}
    (S : Set (REAlgebra q n)) (L : Matrix (Fin n) (Fin n) B) (hL : L.IsReflectionMatrix q)
    (hS : ∀ s : S, IsUnit (REAlgebra.lift L hL s.1)) (i j : Fin n) :
    lift S L hL hS (locGen q S i j) = L i j := by
  rw [locGen_def, lift_locMap, REAlgebra.lift_gen]

/-- Extensionality for `R₀`-algebra homomorphisms out of `LocalizedREAlgebra q S`: two
homomorphisms agreeing on all matrix generators `locGen q S i j` are equal. -/
@[ext]
theorem algHom_ext {B : Type*} [Ring B] [Algebra R₀ B] {q : R₀ˣ} {n : ℕ}
    {S : Set (REAlgebra q n)} {f g : LocalizedREAlgebra q S →ₐ[R₀] B}
    (h : ∀ i j : Fin n, f (locGen q S i j) = g (locGen q S i j)) : f = g := by
  apply Algebra.UniversalLocalization.algHom_ext
  intro a
  change (f.comp (locMap q S)) a = (g.comp (locMap q S)) a
  congr 1
  apply REAlgebra.algHom_ext
  exact h

/-- Central elements of `REAlgebra q n` remain central in `LocalizedREAlgebra q S`. -/
theorem mem_center_locMap {q : R₀ˣ} {n : ℕ} (S : Set (REAlgebra q n))
    {z : REAlgebra q n} (hz : z ∈ Subalgebra.center R₀ (REAlgebra q n)) :
    locMap q S z ∈ Subalgebra.center R₀ (LocalizedREAlgebra q S) :=
  Algebra.UniversalLocalization.mem_center_ι S hz

end LocalizedREAlgebra

/-- Nontriviality criterion for `LocalizedREAlgebra q S`: if a nontrivial commutative base ring
`R₀` admits an `n × n` reflection matrix `L` over `R₀` whose evaluation homomorphism sends every
element of `S` to a unit, then `LocalizedREAlgebra q S` is nontrivial. -/
theorem nontrivial_localizedREAlgebra_of_witness [Nontrivial R₀] {q : R₀ˣ} {n : ℕ}
    {S : Set (REAlgebra q n)} (L : Matrix (Fin n) (Fin n) R₀)
    (hL : L.IsReflectionMatrix q) (hS : ∀ s : S, IsUnit (REAlgebra.lift L hL s.1)) :
    Nontrivial (LocalizedREAlgebra q S) :=
  (LocalizedREAlgebra.lift S L hL hS).domain_nontrivial

/-- The `2 × 2` anti-diagonal permutation matrix `[[0, 1], [1, 0]]` over `R₀` satisfies the
quadratic Reflection Equation for every unit `q : R₀ˣ`. -/
theorem isReflectionMatrix_antidiag2 (q : R₀ˣ) :
    (Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : R₀) else 1).IsReflectionMatrix q := by
  let L : Matrix (Fin 2) (Fin 2) R₀ := Matrix.of fun i j ↦ if i = j then 0 else 1
  change L.IsReflectionMatrix q
  rw [Matrix.isReflectionMatrix_iff]
  intro i₁ i₂ j₁ j₂
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have hsum : ∀ f : Fin 2 × Fin 2 → R₀,
      (∑ x, f x) = f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1) := by
    intro f
    rw [Fintype.sum_prod_type, huniv,
      Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    ring
  simp only [Matrix.mul_apply, hsum, embedRMatrix_apply, Matrix.legOne_apply,
    drinfeldRMatrix_apply, L]
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> simp <;> ring

/-- Non-vacuity benchmark: over any nontrivial commutative ring `R₀` and unit `q : R₀ˣ`, the
localized `2 × 2` Reflection Equation Algebra inverting the `(0, 1)` entry `REAlgebra.gen q 0 1`
is nontrivial. -/
theorem nontrivial_localizedREAlgebra_gen01 [Nontrivial R₀] (q : R₀ˣ) :
    Nontrivial (LocalizedREAlgebra q ({REAlgebra.gen q 0 1} : Set (REAlgebra q 2))) := by
  let L : Matrix (Fin 2) (Fin 2) R₀ := Matrix.of fun i j ↦ if i = j then 0 else 1
  refine nontrivial_localizedREAlgebra_of_witness L (isReflectionMatrix_antidiag2 q) ?_
  rintro ⟨x, rfl⟩
  simp [L]

end LocalizedREAlgebra

end ReflectionEquation
