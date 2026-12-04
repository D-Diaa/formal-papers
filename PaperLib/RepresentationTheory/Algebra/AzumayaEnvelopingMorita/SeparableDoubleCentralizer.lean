/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Etale.Separable
public import Mathlib.Algebra.Azumaya.Defs
public import TauCeti.Algebra.Subalgebra.Centralizer

import PaperLib.Algebra.BrauerGroup.Azumaya
import PaperLib.RepresentationTheory.Algebra.AzumayaEnvelopingMorita.AzumayaBrauerMorita
import Mathlib.Algebra.Azumaya.Matrix
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.MatrixAlgebra
import Mathlib.RingTheory.TwoSidedIdeal.Lattice
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.Module.Generator
import TauCeti.Algebra.Subalgebra.Center

/-!
# Double Centralizers and Commutant Splitting for Separable Subalgebras of Azumaya Algebras

Double-centralizer theory and commutant splitting inside an Azumaya `R`-algebra `A`, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **General associative separable subalgebras**: for any subalgebra `B : Subalgebra R A` admitting
   an enveloping separability element over `R`, `A` is a progenerator over `B ⊗[R] Aᵐᵒᵖ`, yielding
   double centralizer duality `C_A(C_A(B)) = B` and separability of the centralizer `C_A(B)`.
2. **Azumaya subalgebras**: canonical commutant splitting `B ⊗[R] C_A(B) ≃ₐ[R] A`, Azumaya
   property of the centralizer `C_A(B)` over `R`, and double centralizer duality `C_A(C_A(B)) = B`.
3. **Commutative separable subalgebras**: projectivity of `A` as a left `S`-module, double
   centralizer duality `C_A(C_A(S)) = S`, and Azumaya structure `IsAzumaya S C_A(S)`.

## Main definitions

* `PaperLib.RepresentationTheory.Algebra.azumayaSubalgebraTensorCentralizerAlgEquiv`: canonical
  `R`-algebra isomorphism `B ⊗[R] Subalgebra.centralizer R (B : Set A) ≃ₐ[R] A` for an Azumaya
  subalgebra `B : Subalgebra R A`.

## Main results

* `PaperLib.RepresentationTheory.Algebra.centralizer_centralizer_of_separable`: double centralizer
  identity `C_A(C_A(B)) = B` for any associative separable subalgebra `B ≤ A`.
* `PaperLib.RepresentationTheory.Algebra.exists_separabilityElement_centralizer`: existence of an
  enveloping separability element for `C_A(B)` over `R`.
* `PaperLib.RepresentationTheory.Algebra.azumayaSubalgebraTensorCentralizerAlgEquiv_def`,
  `PaperLib.RepresentationTheory.Algebra.azumayaSubalgebraTensorCentralizerAlgEquiv_tmul_apply`:
  characterizations of the commutant splitting isomorphism.
* `PaperLib.RepresentationTheory.Algebra.isAzumaya_centralizer_of_isAzumaya`,
  `PaperLib.RepresentationTheory.Algebra.centralizer_centralizer_of_isAzumaya`: Azumaya property of
  `C_A(B)` and double centralizer duality for Azumaya subalgebras `B ≤ A`.
* `PaperLib.RepresentationTheory.Algebra.projective_of_isSeparableAlgebra_subalgebra`,
  `PaperLib.RepresentationTheory.Algebra.centralizer_centralizer_of_isSeparableAlgebra`,
  `PaperLib.RepresentationTheory.Algebra.isAzumaya_centralizer_of_isSeparableAlgebra`: left
  `S`-projectivity of `A`, double centralizer duality `C_A(C_A(S)) = S`, and `IsAzumaya S C_A(S)`
  for commutative separable subalgebras `S ≤ A`.

## References

* M. Auslander and O. Goldman, *The Brauer group of a commutative ring* (1960), Transactions of the
  American Mathematical Society 97(3), 367-409, doi:10.1090/S0002-9947-1960-0121392-6, MR121392.
* F. DeMeyer and E. Ingraham, *Separable Algebras over Commutative Rings* (1971), Lecture Notes in
  Mathematics 181, Springer-Verlag, Berlin-New York, Chapter II, doi:10.1007/BFb0061226.

## Tags

Azumaya algebra, separable algebra, double centralizer, commutant splitting, Morita theory
-/

public section

open scoped TensorProduct
open MulOpposite

namespace PaperLib.RepresentationTheory.Algebra

/-! ### 1. Double Centralizers for General Separable, Azumaya,
  and Commutative Separable Subalgebras -/

section DoubleCentralizer

open PaperLib.RepresentationTheory.AzumayaCartanCoxeter
open scoped IsMulCommutative

private lemma exists_dual_basis_of_finite_projective (R P : Type*) [Semiring R] [AddCommMonoid P]
    [Module R P] [Module.Finite R P] [Module.Projective R P] :
    ∃ (m : ℕ) (b : Fin m → P) (φ : Fin m → P →ₗ[R] R), ∀ x : P, ∑ k : Fin m, φ k x • b k = x := by
  obtain ⟨m, p, i, _, _, hpi⟩ := Module.Finite.exists_comp_eq_id_of_projective R P
  refine ⟨m, fun k ↦ p (Pi.single k 1), fun k ↦ (LinearMap.proj k).comp i, fun x ↦ ?_⟩
  have hi : ∑ k : Fin m, i x k • (Pi.single k (1 : R) : Fin m → R) = i x := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [show ∑ k : Fin m, ((LinearMap.proj k).comp i) x • p (Pi.single k 1) =
      p (∑ k : Fin m, i x k • Pi.single k (1 : R)) from by simp [map_sum], hi]
  exact LinearMap.congr_fun hpi x

private noncomputable def tensorOpMapOfRingEquiv {Z S E : Type*} [CommRing Z] [CommRing S] [Ring E]
    [Algebra Z E] [Algebra S E] (e : Z ≃+* S) (hsmul : ∀ (z : Z) (x : E), e z • x = z • x) :
    let _ : Algebra Z S := RingHom.toAlgebra e.toRingHom
    let _ : IsScalarTower Z S E := IsScalarTower.of_algebraMap_smul hsmul
    E ⊗[Z] Eᵐᵒᵖ →ₗ[Z] E ⊗[S] Eᵐᵒᵖ :=
  let _ : Algebra Z S := RingHom.toAlgebra e.toRingHom
  let _ : IsScalarTower Z S E := IsScalarTower.of_algebraMap_smul hsmul
  let _ : IsScalarTower Z S Eᵐᵒᵖ := IsScalarTower.of_algebraMap_smul fun z v ↦
    unop_injective (by simp)
  TensorProduct.lift
    { toFun := fun a ↦
        { toFun := fun v ↦ a ⊗ₜ[S] v
          map_add' := fun _ _ ↦ TensorProduct.tmul_add _ _ _
          map_smul' := fun z v ↦ by
            rw [RingHom.id_apply, ← algebraMap_smul S z v, TensorProduct.tmul_smul,
              algebraMap_smul] }
      map_add' := fun _ _ ↦ by ext; simp [TensorProduct.add_tmul]
      map_smul' := fun z a ↦ by
        ext v; rw [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          LinearMap.coe_mk, AddHom.coe_mk, ← algebraMap_smul S z a, TensorProduct.smul_tmul',
          algebraMap_smul] }

private lemma tensorOpMapOfRingEquiv_tmul {Z S E : Type*} [CommRing Z] [CommRing S] [Ring E]
    [Algebra Z E] [Algebra S E] (e : Z ≃+* S) (hsmul : ∀ (z : Z) (x : E), e z • x = z • x)
    (a : E) (v : Eᵐᵒᵖ) :
    tensorOpMapOfRingEquiv e hsmul (a ⊗ₜ[Z] v) = a ⊗ₜ[S] v := rfl

private lemma isAzumaya_of_ringEquiv_smul {Z S E : Type*} [CommRing Z] [CommRing S] [Ring E]
    [Algebra Z E] [Algebra S E] [IsAzumaya Z E] (e : Z ≃+* S)
    (hsmul : ∀ (z : Z) (x : E), e z • x = z • x) : IsAzumaya S E := by
  -- Step 1: Transport faithfulness, finiteness, and projectivity of `E` from `Z` to `S`.
  obtain ⟨m, b, φ, hbas⟩ := exists_dual_basis_of_finite_projective Z E
  have hsmul_symm (s : S) (x : E) : e.symm s • x = s • x := by
    rw [← hsmul, e.apply_symm_apply]
  let _ : FaithfulSMul S E := ⟨fun {s₁ s₂} h ↦ e.symm.injective <|
    eq_of_smul_eq_smul (α := E) fun x ↦ by rw [hsmul_symm, hsmul_symm, h x]⟩
  let toFree : E →ₗ[S] (Fin m → S) :=
    { toFun := fun x k ↦ e (φ k x)
      map_add' := fun _ _ ↦ funext fun k ↦ by simp [map_add]
      map_smul' := fun s x ↦ funext fun k ↦ by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, ← hsmul_symm s x,
          (φ k).map_smul, map_mul, e.apply_symm_apply] }
  let fromFree : (Fin m → S) →ₗ[S] E := ∑ k : Fin m, (LinearMap.proj k).smulRight (b k)
  have hsplit : fromFree.comp toFree = LinearMap.id := LinearMap.ext fun x ↦ by
    simp only [LinearMap.comp_apply, LinearMap.id_apply, fromFree, LinearMap.sum_apply,
      LinearMap.smulRight_apply, LinearMap.proj_apply, toFree, LinearMap.coe_mk, AddHom.coe_mk]
    exact (Finset.sum_congr rfl fun k _ ↦ hsmul (φ k x) (b k)).trans (hbas x)
  let _ : Module.Projective S E := Module.Projective.of_split toFree fromFree hsplit
  let _ : Module.Finite S E :=
    Module.Finite.of_surjective fromFree (LinearMap.surjective_of_comp_eq_id toFree fromFree hsplit)
  -- Step 2: Transport `AlgHom.mulLeftRight` bijectivity across `E ⊗[Z] Eᵐᵒᵖ ↔ E ⊗[S] Eᵐᵒᵖ`.
  let Φ := tensorOpMapOfRingEquiv e hsmul
  let Ψ := tensorOpMapOfRingEquiv e.symm hsmul_symm
  have hΦΨ (w : E ⊗[S] Eᵐᵒᵖ) : Φ (Ψ w) = w := by
    induction w using TensorProduct.inductionOn with
    | tmul a v =>
      dsimp only [Φ, Ψ]; rw [tensorOpMapOfRingEquiv_tmul, tensorOpMapOfRingEquiv_tmul]
    | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  let toEndZ (f : Module.End S E) : Module.End Z E :=
    { toFun := f, map_add' := f.map_add
      map_smul' := fun z x ↦ by
        simp only [RingHom.id_apply, ← hsmul z x, ← hsmul z (f x), f.map_smul] }
  have hmul_compat (u : E ⊗[Z] Eᵐᵒᵖ) :
      toEndZ (AlgHom.mulLeftRight S E (Φ u)) = AlgHom.mulLeftRight Z E u := by
    induction u using TensorProduct.inductionOn with
    | tmul a v =>
      ext x; dsimp only [Φ, toEndZ, LinearMap.coe_mk, AddHom.coe_mk]
      rw [tensorOpMapOfRingEquiv_tmul, AlgHom.mulLeftRight_apply, AlgHom.mulLeftRight_apply]
    | add _ _ h₁ h₂ =>
      ext x
      have hx₁ := LinearMap.congr_fun h₁ x; have hx₂ := LinearMap.congr_fun h₂ x
      simp only [toEndZ, LinearMap.coe_mk, AddHom.coe_mk, map_add,
        LinearMap.add_apply] at hx₁ hx₂ ⊢
      rw [hx₁, hx₂]
  -- Step 3: Invert `AlgHom.mulLeftRight S E` using `envelopingAlgEquivEnd Z E`.
  let Ω (f : Module.End S E) : E ⊗[S] Eᵐᵒᵖ := Φ ((envelopingAlgEquivEnd Z E).symm (toEndZ f))
  refine { bij := Function.bijective_iff_has_inverse.mpr ⟨Ω, fun w ↦ ?_, fun f ↦ ?_⟩ }
  · change Φ ((envelopingAlgEquivEnd Z E).symm (toEndZ (AlgHom.mulLeftRight S E w))) = w
    rw [← hΦΨ w, hmul_compat]
    have hinv : (envelopingAlgEquivEnd Z E).symm (AlgHom.mulLeftRight Z E (Ψ w)) = Ψ w := by
      rw [← envelopingAlgEquivEnd_apply Z E (Ψ w), (envelopingAlgEquivEnd Z E).symm_apply_apply]
    rw [hinv, hΦΨ]
  · refine LinearMap.ext fun x ↦ ?_
    have h := LinearMap.congr_fun (hmul_compat ((envelopingAlgEquivEnd Z E).symm (toEndZ f))) x
    rw [envelopingAlgEquivEnd_symm_apply Z E (toEndZ f)] at h
    exact h

private lemma isSeparable_tensorProduct {R A B : Type*} [CommRing R] [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] (eA : A ⊗[R] Aᵐᵒᵖ) (heA₁ : AlgHom.mulLeftRight R A eA 1 = 1)
    (heA₂ : ∀ a : A, (a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * eA = ((1 : A) ⊗ₜ[R] op a) * eA)
    (eB : B ⊗[R] Bᵐᵒᵖ) (heB₁ : AlgHom.mulLeftRight R B eB 1 = 1)
    (heB₂ : ∀ b : B, (b ⊗ₜ[R] (1 : Bᵐᵒᵖ)) * eB = ((1 : B) ⊗ₜ[R] op b) * eB) :
    ∃ eAB : (A ⊗[R] B) ⊗[R] (A ⊗[R] B)ᵐᵒᵖ, AlgHom.mulLeftRight R (A ⊗[R] B) eAB 1 = 1 ∧
      ∀ w : A ⊗[R] B,
        (w ⊗ₜ[R] (1 : (A ⊗[R] B)ᵐᵒᵖ)) * eAB = ((1 : A ⊗[R] B) ⊗ₜ[R] op w) * eAB := by
  let φ : (A ⊗[R] Aᵐᵒᵖ) ⊗[R] (B ⊗[R] Bᵐᵒᵖ) ≃ₐ[R] (A ⊗[R] B) ⊗[R] (A ⊗[R] B)ᵐᵒᵖ :=
    (Algebra.TensorProduct.tensorTensorTensorComm R R R R A Aᵐᵒᵖ B Bᵐᵒᵖ).trans
      (Algebra.TensorProduct.congr .refl (Algebra.TensorProduct.opAlgEquiv R R A B))
  refine ⟨φ (eA ⊗ₜ[R] eB), ?_, fun w ↦ ?_⟩
  · have hmul (z₁ : A ⊗[R] Aᵐᵒᵖ) (z₂ : B ⊗[R] Bᵐᵒᵖ) :
        AlgHom.mulLeftRight R (A ⊗[R] B) (φ (z₁ ⊗ₜ[R] z₂)) 1 =
          AlgHom.mulLeftRight R A z₁ 1 ⊗ₜ[R] AlgHom.mulLeftRight R B z₂ 1 := by
      induction z₁ using TensorProduct.inductionOn with
      | tmul a₁ a₂ => induction z₂ using TensorProduct.inductionOn with
        | tmul b₁ b₂ =>
          dsimp only [φ]; rw [AlgEquiv.trans_apply]
          change AlgHom.mulLeftRight R _ ((a₁ ⊗ₜ[R] b₁) ⊗ₜ[R] op (a₂.unop ⊗ₜ[R] b₂.unop)) 1 = _
          simp [Algebra.TensorProduct.tmul_mul_tmul]
        | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, h₁, h₂]
      | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, h₁, h₂]
    rw [hmul, heA₁, heB₁, Algebra.TensorProduct.one_def]
  · induction w using TensorProduct.inductionOn with
    | tmul a b =>
      rw [show ((a ⊗ₜ[R] b) ⊗ₜ[R] (1 : (A ⊗[R] B)ᵐᵒᵖ)) =
          φ ((a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) ⊗ₜ[R] (b ⊗ₜ[R] (1 : Bᵐᵒᵖ))) from rfl,
        show ((1 : A ⊗[R] B) ⊗ₜ[R] op (a ⊗ₜ[R] b)) =
          φ (((1 : A) ⊗ₜ[R] op a) ⊗ₜ[R] ((1 : B) ⊗ₜ[R] op b)) from rfl,
        ← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, heA₂ a, heB₂ b]
    | add _ _ h₁ h₂ =>
      simp only [TensorProduct.add_tmul, op_add, TensorProduct.tmul_add, add_mul, h₁, h₂]

private lemma isSeparable_of_algEquiv {R S T : Type*} [CommRing R] [Ring S] [Ring T]
    [Algebra R S] [Algebra R T] (f : S ≃ₐ[R] T) (e : S ⊗[R] Sᵐᵒᵖ)
    (he₁ : AlgHom.mulLeftRight R S e 1 = 1)
    (he₂ : ∀ s : S, (s ⊗ₜ[R] (1 : Sᵐᵒᵖ)) * e = ((1 : S) ⊗ₜ[R] op s) * e) :
    ∃ e' : T ⊗[R] Tᵐᵒᵖ, AlgHom.mulLeftRight R T e' 1 = 1 ∧
      ∀ t : T, (t ⊗ₜ[R] (1 : Tᵐᵒᵖ)) * e' = ((1 : T) ⊗ₜ[R] op t) * e' := by
  let φ := Algebra.TensorProduct.congr f (AlgEquiv.op f)
  refine ⟨φ e, ?_, fun t ↦ ?_⟩
  · have hmul (z : S ⊗[R] Sᵐᵒᵖ) :
        AlgHom.mulLeftRight R T (φ z) 1 = f (AlgHom.mulLeftRight R S z 1) := by
      induction z using TensorProduct.inductionOn with
      | tmul u v =>
        obtain ⟨v, rfl⟩ := op_surjective v; simp [φ, AlgEquiv.op, AlgHom.mulLeftRight_apply]
      | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    rw [hmul, he₁, map_one]
  · obtain ⟨s, rfl⟩ := f.surjective t
    rw [show (f s ⊗ₜ[R] (1 : Tᵐᵒᵖ)) = φ (s ⊗ₜ[R] (1 : Sᵐᵒᵖ)) from by simp [φ],
      show ((1 : T) ⊗ₜ[R] op (f s)) = φ ((1 : S) ⊗ₜ[R] op s) from by simp [φ, AlgEquiv.op],
      ← map_mul, ← map_mul, he₂ s]

private lemma isSeparable_moduleEnd_of_isProgenerator {R E P : Type*} [CommRing R] [Ring E]
    [Algebra R E] [AddCommGroup P] [Module R P] [Module E P] [IsScalarTower R E P]
    (_hPro : Module.IsProgenerator E P) (eE : E ⊗[R] Eᵐᵒᵖ)
    (he₁ : AlgHom.mulLeftRight R E eE 1 = 1)
    (he₂ : ∀ w : E, (w ⊗ₜ[R] (1 : Eᵐᵒᵖ)) * eE = ((1 : E) ⊗ₜ[R] op w) * eE) :
    ∃ eEnd : (Module.End E P) ⊗[R] (Module.End E P)ᵐᵒᵖ,
      AlgHom.mulLeftRight R (Module.End E P) eEnd 1 = 1 ∧ ∀ f : Module.End E P,
        (f ⊗ₜ[R] (1 : (Module.End E P)ᵐᵒᵖ)) * eEnd = ((1 : Module.End E P) ⊗ₜ[R] op f) * eEnd := by
  -- Step 1: Contract a finite dual basis and generator system of `P` over `E` with `eE`.
  obtain ⟨r, b, π, hb_sum⟩ := exists_dual_basis_of_finite_projective E P
  obtain ⟨k, Ψ, m, hsum⟩ := (inferInstance : TauCeti.Module.IsGenerator E P).exists_sum_eq_one
  let Lmap (j : Fin k) (s : Fin r) : Eᵐᵒᵖ →ₗ[R] Module.End E P :=
    { toFun := fun v ↦ ((LinearMap.mulRight E v.unop).comp (Ψ j)).smulRight (b s)
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [mul_add, add_smul]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [smul_assoc] }
  let Rmap (j : Fin k) (s : Fin r) : E →ₗ[R] (Module.End E P)ᵐᵒᵖ :=
    { toFun := fun x ↦ op (((LinearMap.mulRight E x).comp (π s)).smulRight (m j))
      map_add' := fun _ _ ↦ by rw [← op_add]; congr 1; ext a; simp [mul_add, add_smul]
      map_smul' := fun _ _ ↦ by rw [← op_smul]; congr 1; ext a; simp [smul_assoc] }
  let pairMap (j : Fin k) (t s : Fin r) :=
    (TensorProduct.map (Lmap j t) (Rmap j s)).comp (TensorProduct.comm R E Eᵐᵒᵖ).toLinearMap
  have hpair (j t s x v) : pairMap j t s (x ⊗ₜ[R] v) = Lmap j t v ⊗ₜ[R] Rmap j s x := rfl
  let eEnd := ∑ s : Fin r, ∑ j : Fin k, pairMap j s s eE
  refine ⟨eEnd, ?_, fun f ↦ ?_⟩
  · -- Step 2: Verify normalization `AlgHom.mulLeftRight R (Module.End E P) eEnd 1 = 1`.
    have hterm (s : Fin r) (z : E ⊗[R] Eᵐᵒᵖ) (a : P) :
        ∑ j : Fin k, AlgHom.mulLeftRight R (Module.End E P) (pairMap j s s z) 1 a =
          (π s a * AlgHom.mulLeftRight R E z 1) • b s := by
      induction z using TensorProduct.inductionOn with
      | tmul x v =>
        obtain ⟨y, rfl⟩ := op_surjective v
        simp only [hpair, AlgHom.mulLeftRight_apply, mul_one, mul_apply_eq_comp, unop_op]
        rw [Finset.sum_congr rfl fun j _ ↦ show Lmap j s (op y) ((Rmap j s x).unop a) =
            (π s a * x * Ψ j (m j) * y) • b s by simp [Lmap, Rmap, map_smul, smul_smul, mul_assoc],
          ← Finset.sum_smul, show ∑ j, π s a * x * Ψ j (m j) * y =
            π s a * x * (∑ j, Ψ j (m j)) * y by simp_rw [Finset.mul_sum, Finset.sum_mul],
          hsum, mul_one, mul_assoc]
      | add _ _ h₁ h₂ =>
        simp only [map_add, Finset.sum_add_distrib, LinearMap.add_apply, mul_add, add_smul, h₁, h₂]
    ext a; simp only [eEnd, map_sum, LinearMap.coe_sum, Finset.sum_apply, one_apply_eq_self, hterm,
      he₁, mul_one, hb_sum]
  · -- Step 3: Verify intertwining `(f ⊗ₜ 1) * eEnd = (1 ⊗ₜ op f) * eEnd` by basis expansion.
    have hL_step (j : Fin k) (s : Fin r) (z : E ⊗[R] Eᵐᵒᵖ) :
        (f ⊗ₜ[R] (1 : (Module.End E P)ᵐᵒᵖ)) * pairMap j s s z =
          ∑ t : Fin r, pairMap j t s (((1 : E) ⊗ₜ[R] op (π t (f (b s)))) * z) := by
      induction z using TensorProduct.inductionOn with
      | tmul x v =>
        obtain ⟨y, rfl⟩ := op_surjective v
        simp only [hpair, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← op_mul,
          ← TensorProduct.sum_tmul]
        congr 1; ext a
        have h1 : (f * Lmap j s (op y)) a = (Ψ j a * y) • f (b s) := by simp [Lmap, map_smul]
        have h2 : (∑ t : Fin r, Lmap j t (op (y * π t (f (b s))))) a = (Ψ j a * y) • f (b s) := by
          simp only [LinearMap.coe_sum, Finset.sum_apply]
          rw [Finset.sum_congr rfl fun t _ ↦ show Lmap j t (op (y * π t (f (b s)))) a =
              Ψ j a • (y • (π t (f (b s)) • b t)) by simp [Lmap, mul_smul],
            ← Finset.smul_sum, ← Finset.smul_sum, hb_sum, ← mul_smul]
        exact h1.trans h2.symm
      | add _ _ h₁ h₂ => simp only [map_add, mul_add, Finset.sum_add_distrib, h₁, h₂]
    have hR_step (j : Fin k) (t : Fin r) (z : E ⊗[R] Eᵐᵒᵖ) :
        ((1 : Module.End E P) ⊗ₜ[R] op f) * pairMap j t t z =
          ∑ s : Fin r, pairMap j t s ((π t (f (b s)) ⊗ₜ[R] (1 : Eᵐᵒᵖ)) * z) := by
      induction z using TensorProduct.inductionOn with
      | tmul x v =>
        obtain ⟨y, rfl⟩ := op_surjective v
        simp only [hpair, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← TensorProduct.tmul_sum]
        congr 1; apply unop_injective
        have hunop_sum (g : Fin r → (Module.End E P)ᵐᵒᵖ) : (∑ s, g s).unop = ∑ s, (g s).unop :=
          op_injective <| by
            rw [op_unop]; exact ((map_sum (MulOpposite.opAddEquiv : Module.End E P ≃+ _)
              (fun s ↦ (g s).unop) Finset.univ).trans (by simp)).symm
        rw [unop_mul, unop_op, hunop_sum]; ext a; simp only [LinearMap.coe_sum, Finset.sum_apply]
        have hfa : f a = ∑ s : Fin r, π s a • f (b s) := by
          conv_lhs => rw [← hb_sum a, map_sum]
          exact Finset.sum_congr rfl fun s _ ↦ map_smul f _ _
        have h1 : ((Rmap j t x).unop * f) a =
            ∑ s : Fin r, (π s a * (π t (f (b s)) * x)) • m j := by
          simp only [mul_apply_eq_comp, LinearMap.comp_apply, Rmap, LinearMap.coe_mk,
            AddHom.coe_mk, unop_op, LinearMap.smulRight_apply, LinearMap.mulRight_apply, hfa,
            map_sum, map_smul, smul_smul]
        exact h1.trans (Finset.sum_congr rfl fun s _ ↦ by simp [Rmap, mul_assoc])
      | add _ _ h₁ h₂ => simp only [map_add, mul_add, Finset.sum_add_distrib, h₁, h₂]
    simp only [eEnd, Finset.mul_sum, hL_step, hR_step]; rw [Finset.sum_comm]
    have hswap (j : Fin k) : (∑ s, ∑ t, pairMap j t s (((1 : E) ⊗ₜ[R] op (π t (f (b s)))) * eE)) =
        ∑ t, ∑ s, pairMap j t s ((π t (f (b s)) ⊗ₜ[R] (1 : Eᵐᵒᵖ)) * eE) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun t _ ↦
        Finset.sum_congr rfl fun s _ ↦ congrArg (pairMap j t s) (he₂ (π t (f (b s)))).symm
    simp_rw [hswap]; rw [Finset.sum_comm]

private noncomputable def centralizerRingEquivEnvEnd (R : Type*) {A : Type*} [CommRing R] [Ring A]
    [Algebra R A] (B : Subalgebra R A) :
    let _ : Module (B ⊗[R] Aᵐᵒᵖ) A := TensorProduct.Algebra.module
    Subalgebra.centralizer R (B : Set A) ≃+* Module.End (B ⊗[R] Aᵐᵒᵖ) A :=
  let _ : Module (B ⊗[R] Aᵐᵒᵖ) A := TensorProduct.Algebra.module
  { toFun := fun c ↦
      { toFun := fun x ↦ (c : A) * x, map_add' := fun _ _ ↦ mul_add _ _ _
        map_smul' := fun w x ↦ by
          rw [RingHom.id_apply]
          induction w using TensorProduct.inductionOn with
          | tmul b a =>
            rw [TensorProduct.Algebra.smul_def, TensorProduct.Algebra.smul_def]
            change (c : A) * ((b : A) * (x * a.unop)) = (b : A) * ((c : A) * x * a.unop)
            rw [← mul_assoc (c : A) (b : A), (c.2 (b : A) b.2).symm, mul_assoc, mul_assoc]
          | add _ _ h₁ h₂ => simp only [add_smul, mul_add, h₁, h₂] }
    invFun := fun f ↦ ⟨f 1, (Subalgebra.mem_centralizer_iff R).mpr fun b hb ↦ by
      have hfL := f.map_smul ((⟨b, hb⟩ : B) ⊗ₜ[R] (1 : Aᵐᵒᵖ)) 1
      have hfR := f.map_smul ((1 : B) ⊗ₜ[R] op b) 1
      rw [show ((⟨b, hb⟩ : B) ⊗ₜ[R] (1 : Aᵐᵒᵖ)) • (1 : A) = b from by
          rw [TensorProduct.Algebra.smul_def]; simp [Subalgebra.smul_def],
        TensorProduct.Algebra.smul_def] at hfL
      rw [show ((1 : B) ⊗ₜ[R] op b) • (1 : A) = b from by rw [TensorProduct.Algebra.smul_def]; simp,
        TensorProduct.Algebra.smul_def] at hfR
      calc b * f 1 = f b := by simpa [Subalgebra.smul_def] using hfL.symm
        _ = f 1 * b := by simpa using hfR⟩
    left_inv := fun c ↦ Subtype.ext (mul_one (c : A))
    right_inv := fun f ↦ LinearMap.ext fun x ↦ by
      simpa [TensorProduct.Algebra.smul_def] using (f.map_smul ((1 : B) ⊗ₜ[R] op x) 1).symm
    map_mul' := fun c₁ c₂ ↦ LinearMap.ext fun x ↦ mul_assoc (c₁ : A) (c₂ : A) x
    map_add' := fun c₁ c₂ ↦ LinearMap.ext fun x ↦ add_mul (c₁ : A) (c₂ : A) x }

private noncomputable def envLeftRetractMap {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (B : Subalgebra R A) (ψ' : Aᵐᵒᵖ →ₗ[R] R) : B ⊗[R] Aᵐᵒᵖ →ₗ[R] B :=
  TensorProduct.lift <| LinearMap.mk₂ R (fun (b : B) (c : Aᵐᵒᵖ) ↦ ψ' c • b)
    (fun _ _ _ ↦ smul_add _ _ _) (fun _ _ _ ↦ smul_comm _ _ _) (fun _ _ _ ↦ by simp [add_smul])
    fun _ _ _ ↦ by simp [smul_smul]

private lemma env_commutant_eq_left_tmul {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    [IsAzumaya R A] (B : Subalgebra R A) (w : B ⊗[R] Aᵐᵒᵖ)
    (hw : ∀ a : A, ((1 : B) ⊗ₜ[R] op a) * w = w * ((1 : B) ⊗ₜ[R] op a)) :
    ∃ b : B, w = b ⊗ₜ[R] (1 : Aᵐᵒᵖ) := by
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_linearMap_one_eq_one R A
  let ψ' := ψ.comp (MulOpposite.opLinearEquiv R).symm.toLinearMap
  let ret := envLeftRetractMap B ψ'
  let eA := (envelopingAlgEquivEnd R Aᵐᵒᵖ).symm ((Algebra.linearMap R Aᵐᵒᵖ).comp ψ')
  have heA : AlgHom.mulLeftRight R Aᵐᵒᵖ eA = (Algebra.linearMap R Aᵐᵒᵖ).comp ψ' :=
    envelopingAlgEquivEnd_symm_apply R Aᵐᵒᵖ _
  obtain ⟨k, α, β', heA_eq⟩ := TensorProduct.exists_sum_tmul_eq eA
  have heA_eq' : eA = ∑ i : Fin k, α i ⊗ₜ[R] op (β' i).unop := by simpa using heA_eq
  have hsum_id (c : Aᵐᵒᵖ) : ∑ i : Fin k, α i * c * (β' i).unop = ψ' c • (1 : Aᵐᵒᵖ) := by
    simpa [heA_eq', AlgHom.mulLeftRight_apply, Algebra.linearMap_apply,
      Algebra.algebraMap_eq_smul_one] using LinearMap.congr_fun heA c
  have hret_eq (z : B ⊗[R] Aᵐᵒᵖ) :
      ∑ i : Fin k, ((1 : B) ⊗ₜ[R] α i) * z * ((1 : B) ⊗ₜ[R] (β' i).unop) =
        ret z ⊗ₜ[R] (1 : Aᵐᵒᵖ) := by
    induction z using TensorProduct.inductionOn with
    | tmul b c =>
      have hterm (i : Fin k) :
          ((1 : B) ⊗ₜ[R] α i) * (b ⊗ₜ[R] c) * ((1 : B) ⊗ₜ[R] (β' i).unop) =
            b ⊗ₜ[R] (α i * c * (β' i).unop) := by
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← TensorProduct.tmul_sum, hsum_id c,
        ← TensorProduct.smul_tmul (ψ' c) b (1 : Aᵐᵒᵖ)]
      dsimp only [ret, envLeftRetractMap]; rw [TensorProduct.lift.tmul]; rfl
    | add _ _ h₁ h₂ =>
      simp only [mul_add, add_mul, Finset.sum_add_distrib, map_add, TensorProduct.add_tmul, h₁, h₂]
  have hcomm_sum : ∑ i : Fin k, ((1 : B) ⊗ₜ[R] α i) * w * ((1 : B) ⊗ₜ[R] (β' i).unop) = w := by
    have h1 : ∑ i : Fin k, α i * (β' i).unop = 1 := by simpa [ψ', hψ] using hsum_id 1
    have hconj (i : Fin k) : ((1 : B) ⊗ₜ[R] α i) * w * ((1 : B) ⊗ₜ[R] (β' i).unop) =
        w * (((1 : B) ⊗ₜ[R] α i) * ((1 : B) ⊗ₜ[R] (β' i).unop)) := by
      obtain ⟨a, ha⟩ := op_surjective (α i); rw [← ha, hw a, mul_assoc]
    rw [Finset.sum_congr rfl fun i _ ↦ hconj i, ← Finset.mul_sum,
      show ∑ i, ((1 : B) ⊗ₜ[R] α i) * ((1 : B) ⊗ₜ[R] (β' i).unop) =
        (1 : B) ⊗ₜ[R] ∑ i, α i * (β' i).unop by
        simp_rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← TensorProduct.tmul_sum],
      h1, ← Algebra.TensorProduct.one_def, mul_one]
  exact ⟨ret w, hcomm_sum.symm.trans (hret_eq w)⟩

private noncomputable def centerSubalgebraEnvAlgEquiv {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] [IsAzumaya R A] (B : Subalgebra R A) :
    Subalgebra.center R B ≃ₐ[R] Subalgebra.center R (B ⊗[R] Aᵐᵒᵖ) :=
  let ψ := (Module.Projective.exists_linearMap_one_eq_one R A).choose
  have hψ : ψ 1 = 1 := (Module.Projective.exists_linearMap_one_eq_one R A).choose_spec
  let ret := envLeftRetractMap B (ψ.comp (MulOpposite.opLinearEquiv R).symm.toLinearMap)
  have hinj : Function.Injective (fun b : B ↦ b ⊗ₜ[R] (1 : Aᵐᵒᵖ)) := fun b₁ b₂ h ↦ by
    have hret (b : B) : ret (b ⊗ₜ[R] (1 : Aᵐᵒᵖ)) = b := by
      dsimp only [ret, envLeftRetractMap]; rw [TensorProduct.lift.tmul]; simp [hψ]
    simpa [hret] using congrArg ret h
  AlgEquiv.ofBijective
    { toFun := fun z ↦ ⟨z.1 ⊗ₜ[R] (1 : Aᵐᵒᵖ), Subalgebra.mem_center_iff.mpr fun w ↦ by
        induction w using TensorProduct.inductionOn with
        | tmul b _ => simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
            Subalgebra.mem_center_iff.mp z.2 b]
        | add _ _ h₁ h₂ => simp only [mul_add, add_mul, h₁, h₂]⟩
      map_one' := rfl, map_zero' := Subtype.ext (by simp)
      map_mul' := fun _ _ ↦ Subtype.ext (by simp [Algebra.TensorProduct.tmul_mul_tmul])
      map_add' := fun _ _ ↦ Subtype.ext (by simp [TensorProduct.add_tmul])
      commutes' := fun r ↦ Subtype.ext (by
        change algebraMap R B r ⊗ₜ[R] (1 : Aᵐᵒᵖ) = algebraMap R (B ⊗[R] Aᵐᵒᵖ) r
        simp [Algebra.TensorProduct.algebraMap_apply]) }
    ⟨fun _ _ h ↦ Subtype.ext (hinj (congrArg Subtype.val h)), fun w ↦ by
      obtain ⟨b, hb⟩ := env_commutant_eq_left_tmul B w.1 fun a ↦
        Subalgebra.mem_center_iff.mp w.2 ((1 : B) ⊗ₜ[R] op a)
      have hbZ : b ∈ Subalgebra.center R B := Subalgebra.mem_center_iff.mpr fun b' ↦ hinj <| by
        simpa [hb, Algebra.TensorProduct.tmul_mul_tmul] using
          Subalgebra.mem_center_iff.mp w.2 (b' ⊗ₜ[R] (1 : Aᵐᵒᵖ))
      exact ⟨⟨b, hbZ⟩, Subtype.ext hb.symm⟩⟩

private lemma isGenerator_of_center_azumaya_isProgenerator {Z E A : Type*} [CommRing Z] [Ring E]
    [Algebra Z E] [IsAzumaya Z E] [AddCommGroup A] [Module Z A] [Module E A]
    [IsScalarTower Z E A] [Module.Projective E A] (hProZ : Module.IsProgenerator Z A) :
    TauCeti.Module.IsGenerator E A := by
  let J := Module.traceIdeal E A
  let T : TwoSidedIdeal E := TwoSidedIdeal.mk' (J : Set E) J.zero_mem J.add_mem J.neg_mem
    (fun {x _} hy ↦ J.mul_mem_left x hy) (fun {_ y} hx ↦ Ideal.IsTwoSided.mul_mem_of_left y hx)
  have hT_top : T = ⊤ := by
    by_contra hne; let I := (IsAzumaya.idealOrderIso Z E).symm T
    obtain ⟨𝔪, h𝔪, hI𝔪⟩ := Ideal.exists_le_maximal I fun htop ↦
      hne (by simpa [I] using congrArg (IsAzumaya.idealOrderIso Z E) htop)
    refine (Module.isProgenerator_iff_faithfullyFlat.mp hProZ).submodule_ne_top
      (⟨𝔪, h𝔪⟩ : MaximalSpectrum Z).isMaximal (eq_top_iff.mpr fun a _ ↦ ?_)
    have ha : a ∈ J • (⊤ : Submodule E A) := by rw [Module.traceIdeal_smul_top]; trivial
    refine Submodule.smul_induction_on ha (fun e₀ he₀ _ _ ↦ ?_) fun _ _ ↦ Submodule.add_mem _
    have he₀' : e₀ ∈ 𝔪 • (⊤ : Submodule Z E) := Submodule.smul_mono_left hI𝔪 <|
      IsAzumaya.mem_idealOrderIso_apply_iff.mp
        (by simpa [I] using (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr he₀)
    exact Submodule.smul_induction_on he₀'
      (fun z hz _ _ ↦ by rw [smul_assoc]; exact Submodule.smul_mem_smul hz Submodule.mem_top)
      fun _ _ ha hb ↦ by simpa [add_smul] using Submodule.add_mem _ ha hb
  exact Module.one_mem_traceIdeal_iff.mp
    ((TwoSidedIdeal.mem_mk' _ _ _ _ _ _ (1 : E)).mp (hT_top ▸ TwoSidedIdeal.mem_top E))

private lemma isScalarTower_subalgebraEnv (R A : Type*) [CommRing R] [Ring A] [Algebra R A]
    (B : Subalgebra R A) :
    let _ : Module (B ⊗[R] Aᵐᵒᵖ) A := TensorProduct.Algebra.module
    IsScalarTower R (B ⊗[R] Aᵐᵒᵖ) A :=
  let _ : Module (B ⊗[R] Aᵐᵒᵖ) A := TensorProduct.Algebra.module
  IsScalarTower.of_algebraMap_smul (R := R) (A := B ⊗[R] Aᵐᵒᵖ) (M := A) fun r x ↦ by
    simp [Algebra.TensorProduct.algebraMap_apply, TensorProduct.Algebra.smul_def, Algebra.smul_def]

private lemma isProgenerator_subalgebraEnv {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    [IsAzumaya R A] (B : Subalgebra R A) (e : B ⊗[R] Bᵐᵒᵖ)
    (he₁ : AlgHom.mulLeftRight R B e 1 = 1)
    (he₂ : ∀ b : B, (b ⊗ₜ[R] (1 : Bᵐᵒᵖ)) * e = ((1 : B) ⊗ₜ[R] op b) * e) :
    let _ : Module (B ⊗[R] Aᵐᵒᵖ) A := TensorProduct.Algebra.module
    Module.IsProgenerator (B ⊗[R] Aᵐᵒᵖ) A := by
  -- Step 1: Exhibit `A` as a finite projective module over `E = B ⊗[R] Aᵐᵒᵖ` via `e`.
  let E := B ⊗[R] Aᵐᵒᵖ; let _ : Module E A := TensorProduct.Algebra.module
  let _ : IsScalarTower R E A := isScalarTower_subalgebraEnv R A B
  let ιE := Algebra.TensorProduct.map (AlgHom.id R B) (AlgHom.op B.val)
  let μ : E →ₗ[E] A :=
    { toFun := fun w ↦ w • (1 : A), map_add' := fun _ _ ↦ add_smul _ _ _
      map_smul' := fun _ _ ↦ by simp [mul_smul] }
  let σ : A →ₗ[E] E :=
    { toFun := fun x ↦ ((1 : B) ⊗ₜ[R] op x) * ιE e
      map_add' := fun _ _ ↦ by simp [op_add, TensorProduct.tmul_add, add_mul]
      map_smul' := fun w x ↦ by
        rw [RingHom.id_apply]
        induction w using TensorProduct.inductionOn with
        | tmul b a =>
          have hba : (b ⊗ₜ[R] a) • x = (b : A) * (x * a.unop) := by
            rw [TensorProduct.Algebra.smul_def]; simp [Subalgebra.smul_def]
          rw [hba, smul_eq_mul, show (1 : B) ⊗ₜ[R] op ((b : A) * (x * a.unop)) =
              ((1 : B) ⊗ₜ[R] (a * op x)) * ((1 : B) ⊗ₜ[R] op (b : A)) from by
              rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
              exact congrArg ((1 : B) ⊗ₜ[R] ·) (unop_injective (by simp)),
            mul_assoc, show ((1 : B) ⊗ₜ[R] op (b : A)) * ιE e = (b ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * ιE e from by
              have hR : (b ⊗ₜ[R] (1 : Aᵐᵒᵖ)) = ιE (b ⊗ₜ[R] (1 : Bᵐᵒᵖ)) := by
                change b ⊗ₜ[R] (1 : Aᵐᵒᵖ) = b ⊗ₜ[R] (AlgHom.op B.val) 1; simp
              rw [show ((1 : B) ⊗ₜ[R] op (b : A)) = ιE ((1 : B) ⊗ₜ[R] op b) from rfl, hR,
                ← map_mul, ← map_mul, (he₂ b).symm],
            ← mul_assoc, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
            Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, mul_one]
        | add _ _ h₁ h₂ => simp only [add_smul, op_add, TensorProduct.tmul_add, add_mul, h₁, h₂] }
  have hμσ : μ.comp σ = LinearMap.id := LinearMap.ext fun x ↦ by
    change (((1 : B) ⊗ₜ[R] op x) * ιE e) • (1 : A) = x
    have hmul (z : B ⊗[R] Bᵐᵒᵖ) : (ιE z) • (1 : A) = (AlgHom.mulLeftRight R B z 1 : A) := by
      induction z using TensorProduct.inductionOn with
      | tmul u v =>
        obtain ⟨v, rfl⟩ := op_surjective v; dsimp only [ιE]
        rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, TensorProduct.Algebra.smul_def]
        simp [Subalgebra.smul_def, AlgHom.op]
      | add _ _ h₁ h₂ => simp only [map_add, add_smul, LinearMap.add_apply, Subalgebra.coe_add,
          h₁, h₂]
    rw [mul_smul, hmul e, he₁, Subalgebra.coe_one, TensorProduct.Algebra.smul_def]; simp
  let _ : Module.Finite E A :=
    Module.Finite.of_surjective μ (LinearMap.surjective_of_comp_eq_id σ μ hμσ)
  let _ : Module.Projective E E := Module.Projective.of_basis (Module.Basis.singleton PUnit.{1} E)
  let _ : Module.Projective E A := Module.Projective.of_split σ μ hμσ
  -- Step 2: Show `E` is Azumaya over `Z = Z(E)` and `A` is a faithful `Z`-progenerator.
  obtain ⟨eA, heA₁, heA₂⟩ := isAssociativeSeparable_of_isAzumaya R Aᵐᵒᵖ
  obtain ⟨eE, heE₁, heE₂⟩ := isSeparable_tensorProduct e he₁ he₂ eA heA₁ heA₂
  let Z := Subalgebra.center R E
  have hFaithZ : FaithfulSMul Z A := ⟨fun {z₁ z₂} hz ↦ by
    obtain ⟨b₁, hb₁⟩ := (centerSubalgebraEnvAlgEquiv B).surjective z₁
    obtain ⟨b₂, hb₂⟩ := (centerSubalgebraEnvAlgEquiv B).surjective z₂
    have h1 : (z₁ : E) • (1 : A) = (z₂ : E) • (1 : A) := hz 1
    rw [← hb₁, ← hb₂] at h1
    change (b₁.1 ⊗ₜ[R] (1 : Aᵐᵒᵖ)) • (1 : A) = (b₂.1 ⊗ₜ[R] (1 : Aᵐᵒᵖ)) • (1 : A) at h1
    simp only [TensorProduct.Algebra.smul_def, one_smul, Subalgebra.smul_def, smul_eq_mul,
      mul_one] at h1
    exact hb₁.symm.trans
      ((congrArg (centerSubalgebraEnvAlgEquiv B) (Subtype.ext (Subtype.ext h1))).trans hb₂)⟩
  let hAzZ : IsAzumaya Z E := isAzumaya_center_of_separable eE heE₁ heE₂
  let _ : IsAzumaya Z E := hAzZ
  let _ : Module.Finite Z E := hAzZ.toFinite
  let _ : Module.Projective Z E := hAzZ.toProjective
  let _ : IsScalarTower Z E A :=
    IsScalarTower.of_algebraMap_smul (R := Z) (A := E) (M := A) fun _ _ ↦ rfl
  let _ : IsScalarTower R Z A :=
    IsScalarTower.of_algebraMap_smul (R := R) (A := Z) (M := A) fun r x ↦ by
      change (algebraMap R E r) • x = r • x; rw [IsScalarTower.algebraMap_smul]
  let _ : Module.Finite Z A := Module.Finite.trans E A
  let _ : Module.Projective Z A := Module.Projective.trans Z E A
  -- Step 3: Deduce that `A` is an `E`-generator from the Auslander-Goldman ideal correspondence.
  have _ : TauCeti.Module.IsGenerator E A := isGenerator_of_center_azumaya_isProgenerator (Z := Z)
    ((Module.isProgenerator_iff_faithfulSMul (R := Z) (P := A)).mpr hFaithZ)
  exact ⟨⟩

/-- **Double centralizer theorem for general separable subalgebras**: for any Azumaya
`R`-algebra `A` and any subalgebra `B : Subalgebra R A` admitting an enveloping separability
element over `R`, `C_A(C_A(B)) = B`. -/
theorem centralizer_centralizer_of_separable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    [IsAzumaya R A] (B : Subalgebra R A) (e : B ⊗[R] Bᵐᵒᵖ)
    (he₁ : AlgHom.mulLeftRight R B e 1 = 1)
    (he₂ : ∀ b : B, (b ⊗ₜ[R] (1 : Bᵐᵒᵖ)) * e = ((1 : B) ⊗ₜ[R] op b) * e) :
    Subalgebra.centralizer R (Subalgebra.centralizer R (B : Set A) : Set A) = B := by
  refine le_antisymm ?_ fun b hb c hc ↦ (hc b hb).symm
  -- Step 1: Identify `End_E(A) ≃+* C_A(B)` and apply Morita bicommutant duality to
  -- `x ∈ C_A(C_A(B))`.
  let E := B ⊗[R] Aᵐᵒᵖ; let _ : Module E A := TensorProduct.Algebra.module
  let _ : IsScalarTower R E A := isScalarTower_subalgebraEnv R A B
  have _ : Module.IsProgenerator E A := isProgenerator_subalgebraEnv B e he₁ he₂
  let eBicom := TauCeti.algEquivEndEndOfIsGenerator E A R
  let eEnd := centralizerRingEquivEnvEnd R B
  intro x hx
  let Lx : Module.End (Module.End E A) A :=
    { toFun := fun y ↦ x * y, map_add' := fun _ _ ↦ mul_add x _ _
      map_smul' := fun f y ↦ by
        obtain ⟨c, rfl⟩ := eEnd.surjective f; change x * ((c : A) * y) = (c : A) * (x * y)
        rw [← mul_assoc, ← hx (c : A) c.2, mul_assoc] }
  let w := eBicom.symm Lx
  have hw_eval (y : A) : w • y = x * y := TauCeti.algEquivEndEndOfIsGenerator_symm_smul R Lx y
  -- Step 2: Show `w` commutes with `1 ⊗ Aᵐᵒᵖ` and hence collapses to `b ⊗ₜ 1` with `b = x`.
  have hw_comm (a : A) : ((1 : B) ⊗ₜ[R] op a) * w = w * ((1 : B) ⊗ₜ[R] op a) := by
    apply eBicom.injective; ext y
    rw [TauCeti.algEquivEndEndOfIsGenerator_apply, TauCeti.algEquivEndEndOfIsGenerator_apply,
      mul_smul, mul_smul, hw_eval y,
      show ((1 : B) ⊗ₜ[R] op a) • (x * y) = x * y * a by simp [TensorProduct.Algebra.smul_def],
      show ((1 : B) ⊗ₜ[R] op a) • y = y * a by simp [TensorProduct.Algebra.smul_def],
      hw_eval (y * a), mul_assoc]
  obtain ⟨b, hwb⟩ := env_commutant_eq_left_tmul B w hw_comm
  have h1 := hw_eval 1
  rw [hwb, TensorProduct.Algebra.smul_def, one_smul, Subalgebra.smul_def, smul_eq_mul,
    mul_one] at h1
  exact (show (b : A) = x by simpa using h1) ▸ b.2

/-- **Separability of the centralizer**: for any Azumaya `R`-algebra `A` and any subalgebra
`B : Subalgebra R A` admitting an enveloping separability element over `R`, its centralizer
`Subalgebra.centralizer R (B : Set A)` also admits an enveloping separability element over `R`. -/
theorem exists_separabilityElement_centralizer {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    [IsAzumaya R A] (B : Subalgebra R A) (e : B ⊗[R] Bᵐᵒᵖ)
    (he₁ : AlgHom.mulLeftRight R B e 1 = 1)
    (he₂ : ∀ b : B, (b ⊗ₜ[R] (1 : Bᵐᵒᵖ)) * e = ((1 : B) ⊗ₜ[R] op b) * e) :
    let C := Subalgebra.centralizer R (B : Set A)
    ∃ eC : C ⊗[R] Cᵐᵒᵖ, AlgHom.mulLeftRight R C eC 1 = 1 ∧
      ∀ c : C, (c ⊗ₜ[R] (1 : Cᵐᵒᵖ)) * eC = ((1 : C) ⊗ₜ[R] op c) * eC := by
  let E := B ⊗[R] Aᵐᵒᵖ; let _ : Module E A := TensorProduct.Algebra.module
  let _ : IsScalarTower R E A := isScalarTower_subalgebraEnv R A B
  have hPro : Module.IsProgenerator E A := isProgenerator_subalgebraEnv B e he₁ he₂
  obtain ⟨eA, heA₁, heA₂⟩ := isAssociativeSeparable_of_isAzumaya R Aᵐᵒᵖ
  obtain ⟨eE, heE₁, heE₂⟩ := isSeparable_tensorProduct e he₁ he₂ eA heA₁ heA₂
  obtain ⟨eEnd, heEnd₁, heEnd₂⟩ := isSeparable_moduleEnd_of_isProgenerator hPro eE heE₁ heE₂
  let eAlg : Subalgebra.centralizer R (B : Set A) ≃ₐ[R] Module.End E A :=
    AlgEquiv.ofRingEquiv (f := centralizerRingEquivEnvEnd R B) fun r ↦ LinearMap.ext fun x ↦ by
      simp [centralizerRingEquivEnvEnd, Algebra.smul_def]
  exact isSeparable_of_algEquiv eAlg.symm eEnd heEnd₁ heEnd₂

/-- Canonical `R`-algebra isomorphism `B ⊗[R] C_A(B) ≃ₐ[R] A` for an Azumaya subalgebra
`B : Subalgebra R A`. -/
noncomputable def azumayaSubalgebraTensorCentralizerAlgEquiv {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] (B : Subalgebra R A) [IsAzumaya R B] :
    B ⊗[R] Subalgebra.centralizer R (B : Set A) ≃ₐ[R] A :=
  let C := Subalgebra.centralizer R (B : Set A)
  let μ : B ⊗[R] C →ₐ[R] A := Algebra.TensorProduct.lift B.val C.val
    fun b c ↦ show Commute (B.val b) (C.val c) from
      (Subalgebra.mem_centralizer_iff R).mp c.2 b.1 b.2
  AlgEquiv.ofBijective μ <| by
    -- Step 1: Let `B ⊗[R] Bᵐᵒᵖ` act on `A` and lift a dual basis of `B` across `B ⊗[R] Bᵐᵒᵖ`.
    let act : B ⊗[R] Bᵐᵒᵖ →ₐ[R] Module.End R A :=
      (AlgHom.mulLeftRight R A).comp (Algebra.TensorProduct.map B.val (AlgHom.op B.val))
    have hact_tmul (u : B) (v : Bᵐᵒᵖ) (x : A) :
        act (u ⊗ₜ[R] v) x = (u : A) * x * (v.unop : A) := by simp [act, AlgHom.mulLeftRight_apply]
    have hact_B (w : B ⊗[R] Bᵐᵒᵖ) (b : B) :
        act w (b : A) = ((envelopingAlgEquivEnd R B w b : B) : A) := by
      induction w using TensorProduct.inductionOn with
      | tmul _ _ => rw [hact_tmul, envelopingAlgEquivEnd_tmul_apply]; simp
      | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, Subalgebra.coe_add]
    have hact_mulC (w : B ⊗[R] Bᵐᵒᵖ) (b : B) (c : C) :
        act w ((b : A) * (c : A)) = act w (b : A) * (c : A) := by
      induction w using TensorProduct.inductionOn with
      | tmul u v => rw [hact_tmul, hact_tmul, mul_assoc ((u : A) * (b : A)),
          (Subalgebra.mem_centralizer_iff R).mp c.2 (v.unop : A) v.unop.2, ← mul_assoc (u : A),
          ← mul_assoc]
      | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, add_mul, h₁, h₂]
    obtain ⟨m, b_bas, φ, hbas⟩ := exists_dual_basis_of_finite_projective R B
    let w (k : Fin m) := (envelopingAlgEquivEnd R B).symm ((Algebra.linearMap R B).comp (φ k))
    have hw_C (k : Fin m) (x : A) : act (w k) x ∈ C :=
      (Subalgebra.mem_centralizer_iff R).mpr fun a ha ↦ by
      have hL : (a : A) * act (w k) x = act ((⟨a, ha⟩ ⊗ₜ[R] (1 : Bᵐᵒᵖ)) * w k) x := by
        rw [map_mul, mul_apply_eq_comp, hact_tmul]; simp
      have hR : act (((1 : B) ⊗ₜ[R] op ⟨a, ha⟩) * w k) x = act (w k) x * a := by
        rw [map_mul, mul_apply_eq_comp, hact_tmul]; simp
      rw [hL, envelopingAlgEquivEnd_symm_comp_comm (φ k) ⟨a, ha⟩, hR]
    have hsum_w : ∑ k : Fin m, (b_bas k ⊗ₜ[R] (1 : Bᵐᵒᵖ)) * w k = 1 := by
      apply (envelopingAlgEquivEnd R B).injective; refine LinearMap.ext fun b ↦ ?_
      simp [w, hbas b, Algebra.algebraMap_eq_smul_one]
    -- Step 2: Assemble the explicit inverse `x ↦ ∑ k, b_bas k ⊗ₜ (act (w k) x)` and verify laws.
    let inv : A →ₗ[R] B ⊗[R] C :=
      { toFun := fun x ↦ ∑ k : Fin m, b_bas k ⊗ₜ[R] ⟨act (w k) x, hw_C k x⟩
        map_add' := fun x₁ x₂ ↦ by
          simp_rw [show ∀ k, (⟨act (w k) (x₁ + x₂), hw_C k _⟩ : C) =
            ⟨act (w k) x₁, hw_C k x₁⟩ + ⟨act (w k) x₂, hw_C k x₂⟩ from fun _ ↦ Subtype.ext
              (map_add _ _ _), TensorProduct.tmul_add, Finset.sum_add_distrib]
        map_smul' := fun r x ↦ by
          simp_rw [show ∀ k, (⟨act (w k) (r • x), hw_C k _⟩ : C) =
            r • ⟨act (w k) x, hw_C k x⟩ from fun _ ↦ Subtype.ext (LinearMap.map_smul _ _ _),
            TensorProduct.tmul_smul, Finset.smul_sum, RingHom.id_apply] }
    refine Function.bijective_iff_has_inverse.mpr ⟨inv, fun z ↦ ?_, fun x ↦ ?_⟩
    · induction z using TensorProduct.inductionOn with
      | tmul b c =>
        change ∑ k : Fin m, b_bas k ⊗ₜ[R] ⟨act (w k) (μ (b ⊗ₜ[R] c)), hw_C k _⟩ = b ⊗ₜ[R] c
        dsimp only [μ]; rw [Algebra.TensorProduct.lift_tmul, B.coe_val, C.coe_val]
        have hterm (k : Fin m) :
            (⟨act (w k) ((b : A) * (c : A)), hw_C k _⟩ : C) = φ k b • c := Subtype.ext <| by
          dsimp only; rw [hact_mulC, hact_B, show envelopingAlgEquivEnd R B (w k) b =
            algebraMap R B (φ k b) from LinearMap.congr_fun
              ((envelopingAlgEquivEnd R B).apply_symm_apply _) b]; simp [Algebra.smul_def]
        rw [Finset.sum_congr rfl fun k _ ↦ congrArg (b_bas k ⊗ₜ[R] ·) (hterm k),
          Finset.sum_congr rfl fun k _ ↦ (TensorProduct.smul_tmul (φ k b) (b_bas k) c).symm,
          ← TensorProduct.sum_tmul, hbas b]
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    · change μ (∑ k : Fin m, b_bas k ⊗ₜ[R] ⟨act (w k) x, hw_C k x⟩) = x
      have hact_sum : ∑ k : Fin m, (b_bas k : A) * act (w k) x =
          act (∑ k : Fin m, (b_bas k ⊗ₜ[R] (1 : Bᵐᵒᵖ)) * w k) x := by
        simp only [map_sum, map_mul, LinearMap.coe_sum, Finset.sum_apply, mul_apply_eq_comp]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [hact_tmul]; simp
      rw [map_sum]; dsimp only [μ]; simp only [Algebra.TensorProduct.lift_tmul, B.coe_val,
        C.coe_val]
      rw [hact_sum, hsum_w, map_one, one_apply_eq_self]

/-- Definitional unfolding of `azumayaSubalgebraTensorCentralizerAlgEquiv`. -/
theorem azumayaSubalgebraTensorCentralizerAlgEquiv_def {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] (B : Subalgebra R A) [IsAzumaya R B] :
    (azumayaSubalgebraTensorCentralizerAlgEquiv B :
        B ⊗[R] Subalgebra.centralizer R (B : Set A) →ₐ[R] A) =
      Algebra.TensorProduct.lift B.val (Subalgebra.centralizer R (B : Set A)).val
        fun b c ↦ show Commute (B.val b) ((Subalgebra.centralizer R (B : Set A)).val c) from
          (Subalgebra.mem_centralizer_iff R).mp c.2 b.1 b.2 :=
  (rfl)

/-- Pure-tensor evaluation of `azumayaSubalgebraTensorCentralizerAlgEquiv`. -/
@[simp, grind =]
theorem azumayaSubalgebraTensorCentralizerAlgEquiv_tmul_apply {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] (B : Subalgebra R A) [IsAzumaya R B] (b : B)
    (c : Subalgebra.centralizer R (B : Set A)) :
    azumayaSubalgebraTensorCentralizerAlgEquiv B (b ⊗ₜ[R] c) = (b : A) * (c : A) :=
  (rfl)

/-- If `A` is Azumaya over `R` and `B : Subalgebra R A` is Azumaya over `R`, then its centralizer
`Subalgebra.centralizer R (B : Set A)` is also Azumaya over `R`. -/
theorem isAzumaya_centralizer_of_isAzumaya {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    [IsAzumaya R A] (B : Subalgebra R A) [IsAzumaya R B] :
    IsAzumaya R (Subalgebra.centralizer R (B : Set A)) := by
  let C := Subalgebra.centralizer R (B : Set A)
  obtain ⟨eB, heB₁, heB₂⟩ := isAssociativeSeparable_of_isAzumaya R B
  obtain ⟨eC, heC₁, heC₂⟩ := exists_separabilityElement_centralizer B eB heB₁ heB₂
  let _ : FaithfulSMul R C := ⟨fun {r₁ r₂} hr ↦ FaithfulSMul.algebraMap_injective R A <| by
    simpa [Algebra.smul_def] using congrArg Subtype.val (hr 1)⟩
  let _ : Algebra.IsCentral R C := ⟨fun z hz ↦ by
    have hzA : (z : A) ∈ Subalgebra.center R A := Subalgebra.mem_center_iff.mpr fun a ↦ by
      obtain ⟨w, rfl⟩ := (azumayaSubalgebraTensorCentralizerAlgEquiv B).surjective a
      induction w using TensorProduct.inductionOn with
      | tmul b c =>
        have hcz : (c : A) * (z : A) = (z : A) * (c : A) :=
          congrArg Subtype.val (Subalgebra.mem_center_iff.mp hz c)
        rw [azumayaSubalgebraTensorCentralizerAlgEquiv_tmul_apply, mul_assoc (b : A), hcz,
          ← mul_assoc (b : A), z.2 (b : A) b.2, mul_assoc]
      | add _ _ h₁ h₂ => simp only [map_add, mul_add, add_mul, h₁, h₂]
    obtain ⟨r, hr⟩ := Algebra.mem_bot.mp (Algebra.IsCentral.out hzA)
    exact Algebra.mem_bot.mpr ⟨r, Subtype.ext hr⟩⟩
  let _ : IsAzumaya (Subalgebra.center R C) C := isAzumaya_center_of_separable eC heC₁ heC₂
  exact isAzumaya_of_ringEquiv_smul (TauCeti.centerAlgEquivOfIsCentral R C).toRingEquiv fun z x ↦ by
    change (TauCeti.centerAlgEquivOfIsCentral R C z) • x = (z : C) * x
    rw [Algebra.smul_def, TauCeti.algebraMap_centerAlgEquivOfIsCentral R C z]

/-- **Double centralizer theorem for Azumaya subalgebras**: `C_A(C_A(B)) = B`. -/
theorem centralizer_centralizer_of_isAzumaya {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    [IsAzumaya R A] (B : Subalgebra R A) [IsAzumaya R B] :
    Subalgebra.centralizer R (Subalgebra.centralizer R (B : Set A) : Set A) = B :=
  let ⟨_, heB₁, heB₂⟩ := isAssociativeSeparable_of_isAzumaya R B
  centralizer_centralizer_of_separable B _ heB₁ heB₂

private lemma projective_of_isSeparableAlgebra_tower {R S A : Type*} [CommRing R] [CommSemiring S]
    [Ring A] [Algebra R S] [Algebra R A] [Module S A] [IsScalarTower R S A]
    [Module.Projective R A] [Algebra.IsSeparableAlgebra R S] : Module.Projective S A := by
  -- Step 1: Base-change `A` to the projective `S`-module `S ⊗[R] A`.
  let _ : Module.Projective S (S ⊗[R] A) :=
    @Module.Projective.tensorProduct S _ R S A _ _ _ _ _ _ _ _
      (Module.Projective.of_basis (Module.Basis.singleton PUnit.{1} S)) inferInstance
  let eS := Algebra.separabilityIdempotent R S
  let ev (a : A) : S ⊗[R] S →ₗ[R] S ⊗[R] A := TensorProduct.lift <| LinearMap.mk₂ R
    (fun s₁ s₂ ↦ s₁ ⊗ₜ[R] (s₂ • a)) (fun _ _ _ ↦ TensorProduct.add_tmul _ _ _)
    (fun _ _ _ ↦ TensorProduct.smul_tmul' _ _ _)
    (fun _ _ _ ↦ by simp [add_smul, TensorProduct.tmul_add])
    fun _ _ _ ↦ by simp [smul_assoc, TensorProduct.tmul_smul]
  have ev_tmul (a : A) (s₁ s₂ : S) : ev a (s₁ ⊗ₜ[R] s₂) = s₁ ⊗ₜ[R] (s₂ • a) := rfl
  let μ : S ⊗[R] A →ₗ[S] A := TensorProduct.AlgebraTensorModule.lift
    { toFun := fun s ↦ (LinearMap.lsmul S A s).restrictScalars R
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ add_smul _ _ _
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ mul_smul _ _ _ }
  -- Step 2: Split `μ : S ⊗[R] A →ₗ[S] A` via the separability idempotent `eS`.
  let σ : A →ₗ[S] S ⊗[R] A :=
    { toFun := fun a ↦ ev a eS
      map_add' := fun x y ↦ (show ∀ z : S ⊗[R] S, ev (x + y) z = ev x z + ev y z from fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul _ _ => simp [ev_tmul, smul_add, TensorProduct.tmul_add]
        | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂, add_add_add_comm]) eS
      map_smul' := fun s a ↦ by
        have hL (z : S ⊗[R] S) : ev (s • a) z = ev a (((1 : S) ⊗ₜ[R] s) * z) := by
          induction z using TensorProduct.inductionOn with
          | tmul _ s₂ => simp [Algebra.TensorProduct.tmul_mul_tmul, ev_tmul, smul_smul,
            mul_comm s₂ s]
          | add _ _ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]
        have hR (z : S ⊗[R] S) : s • ev a z = ev a ((s ⊗ₜ[R] (1 : S)) * z) := by
          induction z using TensorProduct.inductionOn with
          | tmul _ _ => simp [Algebra.TensorProduct.tmul_mul_tmul, ev_tmul,
            TensorProduct.smul_tmul']
          | add _ _ h₁ h₂ => simp only [smul_add, mul_add, map_add, h₁, h₂]
        rw [RingHom.id_apply, hL, ← Algebra.tmul_one_mul_separabilityIdempotent R S s, ← hR] }
  refine Module.Projective.of_split σ μ (LinearMap.ext fun a ↦ ?_)
  have hev_μ (z : S ⊗[R] S) : μ (ev a z) = (Algebra.TensorProduct.lmul' R z) • a := by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp [μ, ev_tmul, smul_smul, mul_comm]
    | add _ _ h₁ h₂ => simp only [map_add, add_smul, h₁, h₂]
  change μ (ev a eS) = a; rw [hev_μ, Algebra.lmul'_separabilityIdempotent, one_smul]

/-- If `A` is Azumaya over `R` and `S : Subalgebra R A` is a commutative separable subalgebra,
then `A` is projective as a left `S`-module. -/
theorem projective_of_isSeparableAlgebra_subalgebra {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] [IsAzumaya R A] (S : Subalgebra R A) [IsMulCommutative S]
    [Algebra.IsSeparableAlgebra R S] : Module.Projective S A :=
  projective_of_isSeparableAlgebra_tower (R := R) (S := S) (A := A)

/-- **Double centralizer theorem for commutative separable subalgebras**: for any Azumaya
`R`-algebra `A` and any commutative separable subalgebra `S : Subalgebra R A`,
`C_A(C_A(S)) = S`. -/
theorem centralizer_centralizer_of_isSeparableAlgebra {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] [IsAzumaya R A] (S : Subalgebra R A) [IsMulCommutative S]
    [Algebra.IsSeparableAlgebra R S] :
    Subalgebra.centralizer R (Subalgebra.centralizer R (S : Set A) : Set A) = S :=
  let ⟨_, he₁, he₂⟩ := exists_separabilityElement_of_isSeparableAlgebra R S
  centralizer_centralizer_of_separable S _ he₁ he₂

/-- If `A` is Azumaya over `R` and `S : Subalgebra R A` is a commutative separable subalgebra,
then its centralizer `Subalgebra.centralizer R (S : Set A)` is an Azumaya algebra over `S`. -/
theorem isAzumaya_centralizer_of_isSeparableAlgebra {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] [IsAzumaya R A] (S : Subalgebra R A) [IsMulCommutative S]
    [Algebra.IsSeparableAlgebra R S] :
    IsAzumaya S (Subalgebra.centralizer R (S : Set A)) := by
  let C := Subalgebra.centralizer R (S : Set A)
  obtain ⟨eS, heS₁, heS₂⟩ := exists_separabilityElement_of_isSeparableAlgebra R S
  obtain ⟨eCR, heCR₁, heCR₂⟩ := exists_separabilityElement_centralizer S eS heS₁ heS₂
  let _ : IsAzumaya (Subalgebra.center R C) C := isAzumaya_center_of_separable eCR heCR₁ heCR₂
  have hmemS (z : Subalgebra.center R C) : ((z : C) : A) ∈ S := by
    rw [← centralizer_centralizer_of_isSeparableAlgebra S]
    exact (Subalgebra.mem_centralizer_iff R).mpr fun c hc ↦
      congrArg Subtype.val (Subalgebra.mem_center_iff.mp z.2 ⟨c, hc⟩)
  have hS_le_C (s : S) : (s : A) ∈ C :=
    (Subalgebra.mem_centralizer_iff R).mpr fun a ha ↦
      congrArg Subtype.val (mul_comm (⟨a, ha⟩ : S) s)
  have hS_mem_Z (s : S) : (⟨(s : A), hS_le_C s⟩ : C) ∈ Subalgebra.center R C :=
    Subalgebra.mem_center_iff.mpr fun c ↦ Subtype.ext (c.2 (s : A) s.2).symm
  let eCS : Subalgebra.center R C ≃+* S :=
    { toFun := fun z ↦ ⟨((z : C) : A), hmemS z⟩
      invFun := fun s ↦ ⟨⟨(s : A), hS_le_C s⟩, hS_mem_Z s⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl }
  exact isAzumaya_of_ringEquiv_smul eCS fun z x ↦
    Subtype.ext (by rw [Subalgebra.coe_smul_centralizer]; rfl)

end DoubleCentralizer

/-! ### 2. Concrete Example for Double Centralizers -/

section SeparableDoubleCentralizerExamples

open scoped IsMulCommutative

private def diagonalRatTwoSubalgebra : Subalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
  (Matrix.diagonalAlgHom ℚ (α := ℚ) : (Fin 2 → ℚ) →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ).range

private theorem mem_diagonalRatTwoSubalgebra_iff (M : Matrix (Fin 2) (Fin 2) ℚ) :
    M ∈ diagonalRatTwoSubalgebra ↔ ∃ d : Fin 2 → ℚ, Matrix.diagonal d = M := by
  simp [diagonalRatTwoSubalgebra]

private theorem isMulCommutative_diagonalRatTwoSubalgebra :
    IsMulCommutative diagonalRatTwoSubalgebra := ⟨⟨fun a b ↦ Subtype.ext <| by
  obtain ⟨d₁, hd₁⟩ := (mem_diagonalRatTwoSubalgebra_iff a.1).mp a.2
  obtain ⟨d₂, hd₂⟩ := (mem_diagonalRatTwoSubalgebra_iff b.1).mp b.2
  simp [← hd₁, ← hd₂, Matrix.diagonal_mul_diagonal, mul_comm]⟩⟩

-- Non-vacuity check on `ℚ × ℚ ≤ M₂(ℚ)`: `diagonalRatTwoSubalgebra` is a proper nontrivial
-- commutative separable subalgebra equal to its centralizer and double centralizer.
example :
    IsMulCommutative diagonalRatTwoSubalgebra ∧
    (let _ : IsMulCommutative diagonalRatTwoSubalgebra :=
        isMulCommutative_diagonalRatTwoSubalgebra;
      Algebra.IsSeparableAlgebra ℚ diagonalRatTwoSubalgebra) ∧
    Nonempty (diagonalRatTwoSubalgebra ≃ₐ[ℚ] ℚ × ℚ) ∧
    Subalgebra.centralizer ℚ (diagonalRatTwoSubalgebra : Set (Matrix (Fin 2) (Fin 2) ℚ)) =
      diagonalRatTwoSubalgebra ∧
    Subalgebra.centralizer ℚ
      (Subalgebra.centralizer ℚ (diagonalRatTwoSubalgebra : Set (Matrix (Fin 2) (Fin 2) ℚ)) :
        Set (Matrix (Fin 2) (Fin 2) ℚ)) = diagonalRatTwoSubalgebra ∧
    diagonalRatTwoSubalgebra ≠ ⊥ ∧ diagonalRatTwoSubalgebra ≠ ⊤ := by
  let _ : IsMulCommutative diagonalRatTwoSubalgebra := isMulCommutative_diagonalRatTwoSubalgebra
  let _ : IsAzumaya ℚ (Matrix (Fin 2) (Fin 2) ℚ) := IsAzumaya.matrix ℚ (Fin 2)
  let eFn : (Fin 2 → ℚ) ≃ₐ[ℚ] diagonalRatTwoSubalgebra := AlgEquiv.ofBijective
    (Matrix.diagonalAlgHom ℚ (α := ℚ) : (Fin 2 → ℚ) →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ).rangeRestrict
    ⟨fun d₁ d₂ h ↦ funext fun i ↦ by
      have hij : Matrix.diagonal d₁ i i = Matrix.diagonal d₂ i i :=
        congrArg (fun M : diagonalRatTwoSubalgebra ↦ M.1 i i) h
      simpa using hij,
     fun ⟨M, hM⟩ ↦ let ⟨d, hd⟩ := (mem_diagonalRatTwoSubalgebra_iff M).mp hM; ⟨d, Subtype.ext hd⟩⟩
  let eProd : (Fin 2 → ℚ) ≃ₐ[ℚ] ℚ × ℚ :=
    { toFun := fun d ↦ (d 0, d 1), invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun d ↦ by ext i; fin_cases i <;> rfl, right_inv := fun _ ↦ Prod.ext rfl rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  have hSep : Algebra.IsSeparableAlgebra ℚ diagonalRatTwoSubalgebra :=
    Algebra.IsSeparableAlgebra.of_equiv eFn
  have hCent :
      Subalgebra.centralizer ℚ (diagonalRatTwoSubalgebra : Set (Matrix (Fin 2) (Fin 2) ℚ)) =
        diagonalRatTwoSubalgebra := le_antisymm
    (fun M hM ↦ by
      have hcomm := hM (Matrix.diagonal ![1, 0])
        ((mem_diagonalRatTwoSubalgebra_iff _).mpr ⟨![1, 0], rfl⟩)
      have h01 : M 0 1 = 0 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hcomm 0) 1
      have h10 : M 1 0 = 0 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using (congr_fun (congr_fun hcomm 1) 0).symm
      exact (mem_diagonalRatTwoSubalgebra_iff M).mpr ⟨fun i ↦ M i i, by
        ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10]⟩)
    (fun M hM N hN ↦ by
      obtain ⟨d₁, hd₁⟩ := (mem_diagonalRatTwoSubalgebra_iff M).mp hM
      obtain ⟨d₂, hd₂⟩ := (mem_diagonalRatTwoSubalgebra_iff N).mp hN
      simp [← hd₁, ← hd₂, Matrix.diagonal_mul_diagonal, mul_comm])
  refine ⟨isMulCommutative_diagonalRatTwoSubalgebra, hSep,
    ⟨eFn.symm.trans eProd⟩, hCent,
    centralizer_centralizer_of_isSeparableAlgebra diagonalRatTwoSubalgebra, fun hbot ↦ ?_,
    fun htop ↦ ?_⟩
  · obtain ⟨q, hq⟩ := Algebra.mem_bot.mp
      (hbot ▸ (mem_diagonalRatTwoSubalgebra_iff _).mpr ⟨![1, 0], rfl⟩)
    have h00 := congr_fun (congr_fun hq 0) 0; have h11 := congr_fun (congr_fun hq 1) 1
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00 h11
    linarith
  · obtain ⟨d, hd⟩ := (mem_diagonalRatTwoSubalgebra_iff _).mp
      (htop ▸ (Algebra.mem_top : Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ) ∈ ⊤))
    have h01 := congr_fun (congr_fun hd 0) 1
    simp only [Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.single_apply_same] at h01
    exact zero_ne_one h01

end SeparableDoubleCentralizerExamples

end PaperLib.RepresentationTheory.Algebra
