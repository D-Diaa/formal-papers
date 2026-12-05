module

public import PaperLib.Algebra.OreExtension.Division
public import PaperLib.Algebra.OreExtension.Noetherian
public import PaperLib.RingTheory.OreLocalization.ConductorIdeal
public import PaperLib.RingTheory.WeylAlgebra.CharP
public import PaperLib.RingTheory.WeylAlgebra.PositiveCharacteristic
public import Mathlib.Algebra.Field.TransferInstance
public import TauCeti.Algebra.OreExtension.Triangular
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Skew Fields, Simple Polynomial Modules, and Rational Ore Localizations of Weyl Algebras

This module establishes two-sided Noetherianity and the $(2n)$-step surjective iterated Ore
extension presentation of $A_n(k)$, the infinite family of simple twisted polynomial modules $N_f$
over $A_1(k)$ in characteristic zero, and the center, module-finiteness, and
positive-characteristic skew rational PID localization of the Weyl skew fields $D_n(k) = Q(A_n(k))$
under standard Lean axioms.

## Main declarations

* `WeylAlgebra.isIteratedSurjOreExtension_fin`, `WeylAlgebra.isNoetherianRing_fin`,
  `WeylAlgebra.isNoetherianRing_mulOpposite_fin`: iterated surjective Ore presentation and
  two-sided Noetherianity of $A_n(k)$ (and `isNoetherianRing_unit` for $A_1(k)$).
* `WeylAlgebra.PolyTwistModule`, `WeylAlgebra.hasInfinitelyManySimpleRightModules_unit`: twisted
  polynomial simple modules $N_f$ and infinitely many simple right $A_1(k)$-modules in char $0$.
* `WeylAlgebra.charZero_center_goldieQuotient`,
  `WeylAlgebra.charP_finite_over_center_goldieQuotient`, `WeylAlgebra.ratFuncOre`,
  `WeylAlgebra.charP_hasInfinitelyManySimpleRightModules_ratFuncOre`: center and skew rational Ore
  PID localization of $D_n(k)$.
-/

public section

open scoped Polynomial TensorProduct nonZeroDivisors

namespace WeylAlgebra

/-! ### 1. Noetherianity and iterated surjective Ore structure of $A_n(k)$ -/

section NoetherianAndIteratedOre

/-- Standard polynomial $\mathrm{id}$-derivation $\partial/\partial X$ on $A[X]$ over any
$k$-algebra $A$. -/
@[expose] noncomputable def polyDerivOver (k A : Type*) [CommSemiring k] [Semiring A]
    [Algebra k A] : TauCeti.SigmaDerivation (AlgHom.id k A[X]) where
  toFun := Polynomial.derivative
  map_add' := map_add Polynomial.derivative
  map_smul' _ p := by simp [Algebra.smul_def, Polynomial.algebraMap_apply]
  map_one' := Polynomial.derivative_one
  leibniz' p q := by dsimp; rw [Polynomial.derivative_mul, add_comm]

theorem polyDerivOver_def (k A : Type*) [CommSemiring k] [Semiring A] [Algebra k A] :
    (polyDerivOver k A : A[X] → A[X]) = Polynomial.derivative := rfl

@[simp, grind =]
theorem polyDerivOver_apply (k A : Type*) [CommSemiring k] [Semiring A] [Algebra k A]
    (p : A[X]) : polyDerivOver k A p = Polynomial.derivative p := rfl

private noncomputable def tensorWeylUnitFwd (k B : Type*) [CommRing k] [Ring B] [Algebra k B] :
    (B ⊗[k] WeylAlgebra k Unit) →ₐ[k]
      TauCeti.OreExtension (AlgHom.id k B[X]) (polyDerivOver k B) :=
  let T := TauCeti.OreExtension (AlgHom.id k B[X]) (polyDerivOver k B)
  let cHom : B[X] →ₐ[k] T := TauCeti.OreExtension.CAlgHom
  let fB : B →ₐ[k] T := cHom.comp Polynomial.CAlgHom
  let fA : WeylAlgebra k Unit →ₐ[k] T :=
    lift k ⟨(fun _ ↦ TauCeti.OreExtension.C Polynomial.X, fun _ ↦ TauCeti.OreExtension.X),
      ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ h ↦ (h rfl).elim, fun _ ↦ by
        rw [TauCeti.OreExtension.X_mul_C_id, polyDerivOver_apply, Polynomial.derivative_X,
          TauCeti.OreExtension.C_one]⟩⟩
  Algebra.TensorProduct.lift fB fA fun b w ↦ by
    induction w using WeylAlgebra.induction_on with
    | halg r => rw [fA.commutes]; exact (Algebra.commutes r (fB b)).symm
    | hX _ =>
      change cHom (Polynomial.C b) * fA (X k ()) = fA (X k ()) * cHom (Polynomial.C b)
      rw [show fA (X k ()) = TauCeti.OreExtension.C Polynomial.X from lift_X _ (),
        ← TauCeti.OreExtension.CAlgHom_eq_C, ← map_mul, ← map_mul, Polynomial.X_mul_C]
    | hD _ =>
      change cHom (Polynomial.C b) * fA (D k ()) = fA (D k ()) * cHom (Polynomial.C b)
      rw [show fA (D k ()) = TauCeti.OreExtension.X from lift_D _ ()]; symm
      change TauCeti.OreExtension.X * cHom (Polynomial.C b) = _
      rw [TauCeti.OreExtension.CAlgHom_eq_C, TauCeti.OreExtension.X_mul_C_id, polyDerivOver_apply,
        Polynomial.derivative_C, map_zero, add_zero]
    | hadd _ _ h1 h2 => rw [map_add]; exact h1.add_right h2
    | hmul _ _ h1 h2 => rw [map_mul]; exact h1.mul_right h2

/-- Canonical $k$-algebra isomorphism $B \otimes_k A_1(k) \simeq B[X][Y; \mathrm{id}, \partial_X]$
over any commutative ring `k` and `k`-algebra `B`. -/
noncomputable def tensorWeylUnitAlgEquiv (k B : Type*) [CommRing k] [Ring B] [Algebra k B] :
    (B ⊗[k] WeylAlgebra k Unit) ≃ₐ[k]
      TauCeti.OreExtension (AlgHom.id k B[X]) (polyDerivOver k B) :=
  let fwd := tensorWeylUnitFwd k B
  have hfx : fwd ((1 : B) ⊗ₜ[k] X k ()) = TauCeti.OreExtension.C Polynomial.X := by
    simp [fwd, tensorWeylUnitFwd, lift_X]
  have hfd : fwd ((1 : B) ⊗ₜ[k] D k ()) = TauCeti.OreExtension.X := by
    simp [fwd, tensorWeylUnitFwd, lift_D]
  let gPoly : B[X] →ₐ[k] (B ⊗[k] WeylAlgebra k Unit) :=
    (TauCeti.OreExtension.liftAlgHom (σ := AlgHom.id k B) (δ := 0)
      Algebra.TensorProduct.includeLeft ((1 : B) ⊗ₜ[k] X k ())
      (fun _ ↦ by simp [Algebra.TensorProduct.tmul_mul_tmul])).comp
      (TauCeti.OreExtension.polynomialAlgEquiv (k := k) (R := B)).symm.toAlgHom
  have hgC : ∀ b : B, gPoly (Polynomial.C b) = b ⊗ₜ[k] 1 := fun _ ↦ by simp [gPoly]
  have hgX : gPoly Polynomial.X = (1 : B) ⊗ₜ[k] X k () := by simp [gPoly]
  have hD_gPoly : ∀ p : B[X], ((1 : B) ⊗ₜ[k] D k ()) * gPoly p =
      gPoly (AlgHom.id k B[X] p) * ((1 : B) ⊗ₜ[k] D k ()) + gPoly (polyDerivOver k B p) := by
    intro p; dsimp only [AlgHom.id_apply, polyDerivOver_apply]
    induction p using Polynomial.induction_on' with
    | add _ _ hp hq =>
      rw [map_add, Polynomial.derivative_add, map_add, mul_add, add_mul, hp, hq]; abel
    | monomial m b =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, hgC, map_pow, hgX,
        Polynomial.derivative_C_mul_X_pow, Polynomial.C_mul_X_pow_eq_monomial,
        ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, hgC, map_pow, hgX,
        Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow]
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, one_pow, D_mul_X_pow_self,
        TensorProduct.tmul_add]
      congr 1; rw [← Nat.cast_smul_eq_nsmul k, ← TensorProduct.smul_tmul, Algebra.smul_def,
        map_natCast, (Nat.cast_commute m b).eq]
  let bwd := TauCeti.OreExtension.liftAlgHom gPoly ((1 : B) ⊗ₜ[k] D k ()) hD_gPoly
  AlgEquiv.ofAlgHom fwd bwd (TauCeti.OreExtension.algHom_ext (fun p ↦ by
    have hcomp : ((fwd.comp bwd).comp TauCeti.OreExtension.CAlgHom : B[X] →ₐ[k] _) =
        TauCeti.OreExtension.CAlgHom := by
      apply Polynomial.algHom_ext'
      · ext b : 1
        simp only [AlgHom.comp_apply, Polynomial.CAlgHom_apply, TauCeti.OreExtension.CAlgHom_eq_C]
        dsimp only [bwd]; rw [TauCeti.OreExtension.liftAlgHom_C, hgC]
        simp [fwd, tensorWeylUnitFwd, TauCeti.OreExtension.CAlgHom_eq_C]
      · simp only [AlgHom.comp_apply, TauCeti.OreExtension.CAlgHom_eq_C]
        dsimp only [bwd]; rw [TauCeti.OreExtension.liftAlgHom_C, hgX, hfx]
    simpa [TauCeti.OreExtension.CAlgHom_eq_C] using AlgHom.congr_fun hcomp p)
    (by simp [bwd, hfd])) (Algebra.TensorProduct.ext (by
      ext b; change bwd (fwd (b ⊗ₜ[k] 1)) = b ⊗ₜ[k] 1
      rw [show fwd (b ⊗ₜ[k] 1) = TauCeti.OreExtension.C (Polynomial.C b) by
        simp [fwd, tensorWeylUnitFwd, TauCeti.OreExtension.CAlgHom_eq_C],
        TauCeti.OreExtension.liftAlgHom_C, hgC])
    (algHom_ext (fun _ ↦ by
      change bwd (fwd (1 ⊗ₜ[k] X k ())) = 1 ⊗ₜ[k] X k ()
      rw [hfx, TauCeti.OreExtension.liftAlgHom_C, hgX]) fun _ ↦ by
      change bwd (fwd (1 ⊗ₜ[k] D k ())) = 1 ⊗ₜ[k] D k ()
      rw [hfd, TauCeti.OreExtension.liftAlgHom_X]))

/-- Evaluation of `tensorWeylUnitAlgEquiv` on $1 \otimes X$. -/
@[simp] theorem tensorWeylUnitAlgEquiv_one_tmul_X (k B : Type*) [CommRing k] [Ring B]
    [Algebra k B] : tensorWeylUnitAlgEquiv k B (1 ⊗ₜ[k] X k ()) =
      TauCeti.OreExtension.C Polynomial.X := by
  change tensorWeylUnitFwd k B (1 ⊗ₜ[k] X k ()) = _; simp [tensorWeylUnitFwd, lift_X]

/-- Evaluation of `tensorWeylUnitAlgEquiv` on $1 \otimes D$. -/
@[simp] theorem tensorWeylUnitAlgEquiv_one_tmul_D (k B : Type*) [CommRing k] [Ring B]
    [Algebra k B] : tensorWeylUnitAlgEquiv k B (1 ⊗ₜ[k] D k ()) = TauCeti.OreExtension.X := by
  change tensorWeylUnitFwd k B (1 ⊗ₜ[k] D k ()) = _; simp [tensorWeylUnitFwd, lift_D]

/-- Canonical inclusion $A_n(k) \to A_{n+1}(k)$ along `Fin.castSucc`. -/
@[expose] noncomputable def castSuccAlgHom (k : Type*) [CommSemiring k] (n : ℕ) :
    WeylAlgebra k (Fin n) →ₐ[k] WeylAlgebra k (Fin (n + 1)) :=
  lift k ⟨(fun i ↦ X k i.castSucc, fun i ↦ D k i.castSucc),
    ⟨fun _ _ ↦ X_mul_X _ _, fun _ _ ↦ D_mul_D _ _,
      fun _ _ hij ↦ D_mul_X_of_ne (Fin.castSucc_injective (n := n).ne hij),
      fun i ↦ D_mul_X_self i.castSucc⟩⟩

theorem castSuccAlgHom_def (k : Type*) [CommSemiring k] (n : ℕ) :
    castSuccAlgHom k n = lift k ⟨(fun i ↦ X k i.castSucc, fun i ↦ D k i.castSucc),
      ⟨fun i j ↦ X_mul_X i.castSucc j.castSucc, fun i j ↦ D_mul_D i.castSucc j.castSucc,
        fun _ _ hij ↦ D_mul_X_of_ne (Fin.castSucc_injective (n := n).ne hij),
        fun i ↦ D_mul_X_self i.castSucc⟩⟩ := rfl

@[simp, grind =] theorem castSuccAlgHom_X (k : Type*) [CommSemiring k] (n : ℕ) (i : Fin n) :
    castSuccAlgHom k n (X k i) = X k i.castSucc := lift_X _ i

@[simp, grind =] theorem castSuccAlgHom_D (k : Type*) [CommSemiring k] (n : ℕ) (i : Fin n) :
    castSuccAlgHom k n (D k i) = D k i.castSucc := lift_D _ i

private noncomputable def finSuccEquivTensorUnit (k : Type*) [CommRing k] (n : ℕ) :
    (WeylAlgebra k (Fin n) ⊗[k] WeylAlgebra k Unit) ≃ₐ[k] WeylAlgebra k (Fin (n + 1)) :=
  let lastHom : WeylAlgebra k Unit →ₐ[k] WeylAlgebra k (Fin (n + 1)) :=
    lift k ⟨(fun _ ↦ X k (Fin.last n), fun _ ↦ D k (Fin.last n)),
      ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ h ↦ (h rfl).elim, fun _ ↦ D_mul_X_self _⟩⟩
  have hcomm : ∀ (a : WeylAlgebra k (Fin n)) (w : WeylAlgebra k Unit),
      Commute (castSuccAlgHom k n a) (lastHom w) := fun a w ↦ by
    induction w using WeylAlgebra.induction_on with
    | halg r => rw [lastHom.commutes]; exact (Algebra.commutes r _).symm
    | hX _ =>
      rw [show lastHom (X k ()) = X k (Fin.last n) from lift_X _ ()]
      induction a using WeylAlgebra.induction_on with
      | halg r => rw [(castSuccAlgHom k n).commutes]; exact Algebra.commutes r _
      | hX i => rw [castSuccAlgHom_X]; exact commute_X _ _
      | hD i => rw [castSuccAlgHom_D]; exact commute_D_X_of_ne (Fin.castSucc_lt_last i).ne
      | hadd _ _ h1 h2 => rw [map_add]; exact h1.add_left h2
      | hmul _ _ h1 h2 => rw [map_mul]; exact h1.mul_left h2
    | hD _ =>
      rw [show lastHom (D k ()) = D k (Fin.last n) from lift_D _ ()]
      induction a using WeylAlgebra.induction_on with
      | halg r => rw [(castSuccAlgHom k n).commutes]; exact Algebra.commutes r _
      | hX i => rw [castSuccAlgHom_X]; exact (commute_D_X_of_ne (Fin.castSucc_lt_last i).ne').symm
      | hD i => rw [castSuccAlgHom_D]; exact commute_D _ _
      | hadd _ _ h1 h2 => rw [map_add]; exact h1.add_left h2
      | hmul _ _ h1 h2 => rw [map_mul]; exact h1.mul_left h2
    | hadd _ _ h1 h2 => rw [map_add]; exact h1.add_right h2
    | hmul _ _ h1 h2 => rw [map_mul]; exact h1.mul_right h2
  let fwd := Algebra.TensorProduct.lift (castSuccAlgHom k n) lastHom hcomm
  let xB : Fin (n + 1) → WeylAlgebra k (Fin n) ⊗[k] WeylAlgebra k Unit :=
    Fin.lastCases (1 ⊗ₜ[k] X k ()) (fun i ↦ X k i ⊗ₜ[k] 1)
  let dB : Fin (n + 1) → WeylAlgebra k (Fin n) ⊗[k] WeylAlgebra k Unit :=
    Fin.lastCases (1 ⊗ₜ[k] D k ()) (fun i ↦ D k i ⊗ₜ[k] 1)
  let bwd := lift k ⟨(xB, dB), ⟨
    Fin.lastCases (Fin.lastCases rfl fun _ ↦ by simp [xB, Algebra.TensorProduct.tmul_mul_tmul])
      fun _ ↦ Fin.lastCases (by simp [xB, Algebra.TensorProduct.tmul_mul_tmul])
        fun _ ↦ by simp [xB, Algebra.TensorProduct.tmul_mul_tmul, X_mul_X],
    Fin.lastCases (Fin.lastCases rfl fun _ ↦ by simp [dB, Algebra.TensorProduct.tmul_mul_tmul])
      fun _ ↦ Fin.lastCases (by simp [dB, Algebra.TensorProduct.tmul_mul_tmul])
        fun _ ↦ by simp [dB, Algebra.TensorProduct.tmul_mul_tmul, D_mul_D],
    fun i j hij ↦ by
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl <;>
        rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
      · simp [xB, dB, Algebra.TensorProduct.tmul_mul_tmul,
          D_mul_X_of_ne (fun e ↦ hij (congrArg Fin.castSucc e))]
      · simp [xB, dB, Algebra.TensorProduct.tmul_mul_tmul]
      · simp [xB, dB, Algebra.TensorProduct.tmul_mul_tmul]
      · exact (hij rfl).elim,
    Fin.lastCases (by simp [xB, dB, Algebra.TensorProduct.tmul_mul_tmul, D_mul_X_self,
      TensorProduct.tmul_add, Algebra.TensorProduct.one_def]) fun _ ↦ by
      simp [xB, dB, Algebra.TensorProduct.tmul_mul_tmul, D_mul_X_self, TensorProduct.add_tmul,
        Algebra.TensorProduct.one_def]⟩⟩
  AlgEquiv.ofAlgHom fwd bwd (algHom_ext
    (Fin.lastCases (by simp [fwd, bwd, xB, lastHom]) (fun _ ↦ by simp [fwd, bwd, xB]))
    (Fin.lastCases (by simp [fwd, bwd, dB, lastHom]) (fun _ ↦ by simp [fwd, bwd, dB])))
    (Algebra.TensorProduct.ext
      (algHom_ext (fun _ ↦ by simp [fwd, bwd, xB]) (fun _ ↦ by simp [fwd, bwd, dB]))
      (algHom_ext (fun _ ↦ by simp [fwd, bwd, xB, lastHom])
        (fun _ ↦ by simp [fwd, bwd, dB, lastHom])))

/-- Inductive $k$-algebra isomorphism $A_n(k)[X][Y; \mathrm{id}, \partial_X] \simeq A_{n+1}(k)$.
-/
noncomputable def succFinOreAlgEquiv (k : Type*) [CommRing k] (n : ℕ) :
    TauCeti.OreExtension (AlgHom.id k (WeylAlgebra k (Fin n))[X])
      (polyDerivOver k (WeylAlgebra k (Fin n))) ≃ₐ[k] WeylAlgebra k (Fin (n + 1)) :=
  (tensorWeylUnitAlgEquiv k (WeylAlgebra k (Fin n))).symm.trans (finSuccEquivTensorUnit k n)

/-- Over any Noetherian commutative ring `k`, `WeylAlgebra k Unit` is left Noetherian. -/
theorem isNoetherianRing_unit {k : Type*} [CommRing k] [IsNoetherianRing k] :
    IsNoetherianRing (WeylAlgebra k Unit) :=
  let _ : IsNoetherianRing (TauCeti.OreExtension (AlgHom.id k k[X]) (polyDerivSigma k)) :=
    TauCeti.OreExtension.isNoetherianRing_of_bijective Function.bijective_id
  isNoetherianRing_of_ringEquiv _ (oreExtensionAlgEquiv k).symm.toRingEquiv

instance instIsNoetherianRingUnit {k : Type*} [CommRing k] [IsNoetherianRing k] :
    IsNoetherianRing (WeylAlgebra k Unit) := isNoetherianRing_unit

/-- Over any Noetherian commutative ring `k`, `(WeylAlgebra k Unit)ᵐᵒᵖ` is left Noetherian. -/
theorem isNoetherianRing_mulOpposite_unit {k : Type*} [CommRing k] [IsNoetherianRing k] :
    IsNoetherianRing (WeylAlgebra k Unit)ᵐᵒᵖ :=
  isNoetherianRing_of_ringEquiv (WeylAlgebra k Unit) (transposeAlgEquiv k Unit).toRingEquiv

instance instIsNoetherianRingMulOppositeUnit {k : Type*} [CommRing k] [IsNoetherianRing k] :
    IsNoetherianRing (WeylAlgebra k Unit)ᵐᵒᵖ := isNoetherianRing_mulOpposite_unit

/-- For every commutative ring `k` and $n \in \mathbb{N}$, `WeylAlgebra k (Fin n)` is a
$(2n)$-step surjective iterated Ore extension of `k`. -/
theorem isIteratedSurjOreExtension_fin {k : Type*} [CommRing k] (n : ℕ) :
    PaperLib.OreExtension.IsIteratedSurjOreExtension k k (2 * n) (WeylAlgebra k (Fin n)) := by
  induction n with
  | zero =>
    simpa using PaperLib.OreExtension.IsIteratedSurjOreExtension.zero (isEmptyAlgEquiv k (Fin 0))
  | succ n ih =>
    have h1 := (PaperLib.OreExtension.IsIteratedSurjOreExtension.single
      (AlgHom.id k (WeylAlgebra k (Fin n))) 0 Function.surjective_id).trans_algEquiv
      (TauCeti.OreExtension.polynomialAlgEquiv (k := k) (R := WeylAlgebra k (Fin n)))
    have h2 := (PaperLib.OreExtension.IsIteratedSurjOreExtension.single
      (AlgHom.id k (WeylAlgebra k (Fin n))[X]) (polyDerivOver k (WeylAlgebra k (Fin n)))
      Function.surjective_id).trans_algEquiv (succFinOreAlgEquiv k n)
    exact (by omega : 2 * n + 1 + 1 = 2 * (n + 1)) ▸ (ih.trans h1).trans h2

/-- Over any Noetherian commutative ring `k`, `WeylAlgebra k (Fin n)` is left Noetherian. -/
theorem isNoetherianRing_fin {k : Type*} [CommRing k] [IsNoetherianRing k] (n : ℕ) :
    IsNoetherianRing (WeylAlgebra k (Fin n)) :=
  (isIteratedSurjOreExtension_fin n).isNoetherianRing

instance instIsNoetherianRingFin {k : Type*} [CommRing k] [IsNoetherianRing k] (n : ℕ) :
    IsNoetherianRing (WeylAlgebra k (Fin n)) := isNoetherianRing_fin n

/-- Over any Noetherian commutative ring `k`, `(WeylAlgebra k (Fin n))ᵐᵒᵖ` is left Noetherian. -/
theorem isNoetherianRing_mulOpposite_fin {k : Type*} [CommRing k] [IsNoetherianRing k] (n : ℕ) :
    IsNoetherianRing (WeylAlgebra k (Fin n))ᵐᵒᵖ :=
  isNoetherianRing_of_ringEquiv (WeylAlgebra k (Fin n)) (transposeAlgEquiv k (Fin n)).toRingEquiv

instance instIsNoetherianRingMulOppositeFin {k : Type*} [CommRing k] [IsNoetherianRing k]
    (n : ℕ) : IsNoetherianRing (WeylAlgebra k (Fin n))ᵐᵒᵖ := isNoetherianRing_mulOpposite_fin n

/-- Canonical left `OreLocalization.OreSet` structure on `(WeylAlgebra k Unit)⁰`. -/
noncomputable instance instOreSetNonZeroDivisorsUnit {k : Type*} [CommRing k] [IsDomain k]
    [IsNoetherianRing k] : OreLocalization.OreSet (WeylAlgebra k Unit)⁰ :=
  oreSetOfIsNoetherianDomain

/-- Canonical left `OreLocalization.OreSet` structure on `(WeylAlgebra k (Fin n))⁰`. -/
noncomputable instance instOreSetNonZeroDivisorsFin {k : Type*} [CommRing k] [IsDomain k]
    [IsNoetherianRing k] (n : ℕ) : OreLocalization.OreSet (WeylAlgebra k (Fin n))⁰ :=
  oreSetOfIsNoetherianDomain

end NoetherianAndIteratedOre


/-! ### 3. Twisted polynomial simple modules and infinitely many simple right $A_1(k)$-modules -/

section SimplePolynomialModules

/-- Standard $k$-linear differentiation map $p \mapsto p'$ on $k[X]$. -/
@[expose] noncomputable def polyDerivativeLinearMap (k : Type*) [CommSemiring k] :
    k[X] →ₗ[k] k[X] where
  toFun := Polynomial.derivative; map_add' := map_add Polynomial.derivative
  map_smul' _ p := by simp [Algebra.smul_def]

@[simp, grind =] theorem polyDerivativeLinearMap_apply (k : Type*) [CommSemiring k] (p : k[X]) :
    polyDerivativeLinearMap k p = Polynomial.derivative p := rfl

/-- Twisted differential action $A_1(k) \to \mathrm{End}_k(k[X])$ associated with $f \in k[X]$,
where $X$ acts by multiplication by $X$ and $D$ acts by $p \mapsto p' + f p$. -/
noncomputable def polyTwistEndAlgHom {k : Type*} [CommRing k] (f : k[X]) :
    WeylAlgebra k Unit →ₐ[k] Module.End k k[X] :=
  lift k ⟨(fun _ ↦ LinearMap.mulLeft k Polynomial.X,
      fun _ ↦ polyDerivativeLinearMap k + LinearMap.mulLeft k f),
    ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ h ↦ (h rfl).elim, fun _ ↦ LinearMap.ext fun p ↦ by
      change Polynomial.derivative (Polynomial.X * p) + f * (Polynomial.X * p) =
        Polynomial.X * (Polynomial.derivative p + f * p) + p
      rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul]; ring⟩⟩

@[simp, grind =] theorem polyTwistEndAlgHom_X {k : Type*} [CommRing k] (f p : k[X]) :
    polyTwistEndAlgHom f (X k ()) p = Polynomial.X * p := by
  change (lift k _ (X k ()) : Module.End k k[X]) p = _; rw [lift_X]; rfl

@[simp, grind =] theorem polyTwistEndAlgHom_D {k : Type*} [CommRing k] (f p : k[X]) :
    polyTwistEndAlgHom f (D k ()) p = Polynomial.derivative p + f * p := by
  change (lift k _ (D k ()) : Module.End k k[X]) p = _; rw [lift_D]; rfl

@[simp, grind =] theorem polyTwistEndAlgHom_ofPolynomialX {k : Type*} [CommRing k]
    (f q p : k[X]) : polyTwistEndAlgHom f (ofPolynomialX k q) p = q * p := by
  have h : (polyTwistEndAlgHom f).comp (ofPolynomialX k) = Algebra.lmul k k[X] := by
    apply Polynomial.algHom_ext; apply LinearMap.ext; intro r
    rw [AlgHom.comp_apply, ofPolynomialX_X, polyTwistEndAlgHom_X]; rfl
  exact LinearMap.congr_fun (AlgHom.congr_fun h q) p

/-- The twisted polynomial module $N_f$ over `WeylAlgebra k Unit` on $k[X]$, where $X$ acts as
multiplication by $X$ and $D$ acts as $p \mapsto p' + f p$. -/
@[ext] structure PolyTwistModule {k : Type*} [CommRing k] (_f : k[X]) where
  /-- Underlying polynomial in $k[X]$. -/
  toPoly : k[X]

noncomputable instance instAddCommGroupPolyTwistModule {k : Type*} [CommRing k] (f : k[X]) :
    AddCommGroup (PolyTwistModule f) :=
  (Equiv.mk PolyTwistModule.toPoly PolyTwistModule.mk (fun _ ↦ rfl) (fun _ ↦ rfl)).addCommGroup

noncomputable instance instModuleBasePolyTwistModule {k : Type*} [CommRing k] (f : k[X]) :
    Module k (PolyTwistModule f) :=
  (AddEquiv.mk (Equiv.mk PolyTwistModule.toPoly PolyTwistModule.mk (fun _ ↦ rfl) (fun _ ↦ rfl))
    fun _ _ ↦ rfl).module k

@[simp, grind =] theorem toPoly_zero {k : Type*} [CommRing k] (f : k[X]) :
    (0 : PolyTwistModule f).toPoly = 0 := rfl

@[simp, grind =] theorem toPoly_add {k : Type*} [CommRing k] (f : k[X])
    (a b : PolyTwistModule f) : (a + b).toPoly = a.toPoly + b.toPoly := rfl

@[simp, grind =] theorem toPoly_sub {k : Type*} [CommRing k] (f : k[X])
    (a b : PolyTwistModule f) : (a - b).toPoly = a.toPoly - b.toPoly := rfl

@[simp, grind =] theorem toPoly_neg {k : Type*} [CommRing k] (f : k[X]) (a : PolyTwistModule f) :
    (-a).toPoly = -a.toPoly := rfl

@[simp, grind =] theorem toPoly_smul_base {k : Type*} [CommRing k] (f : k[X]) (r : k)
    (a : PolyTwistModule f) : (r • a).toPoly = r • a.toPoly := rfl

/-- Canonical $k$-linear equivalence between `PolyTwistModule f` and $k[X]$. -/
@[expose] noncomputable def polyTwistLinearEquiv {k : Type*} [CommRing k] (f : k[X]) :
    PolyTwistModule f ≃ₗ[k] k[X] where
  toFun := PolyTwistModule.toPoly; invFun := PolyTwistModule.mk
  left_inv := fun _ ↦ rfl; right_inv := fun _ ↦ rfl
  map_add' := fun _ _ ↦ rfl; map_smul' := fun _ _ ↦ rfl

@[simp, grind =] theorem polyTwistLinearEquiv_apply {k : Type*} [CommRing k] (f : k[X])
    (m : PolyTwistModule f) : polyTwistLinearEquiv f m = m.toPoly := rfl

@[simp, grind =] theorem toPoly_polyTwistLinearEquiv_symm {k : Type*} [CommRing k] (f p : k[X]) :
    ((polyTwistLinearEquiv f).symm p).toPoly = p := rfl

noncomputable instance instSMulPolyTwistModule {k : Type*} [CommRing k] (f : k[X]) :
    SMul (WeylAlgebra k Unit) (PolyTwistModule f) := ⟨fun w a ↦ ⟨polyTwistEndAlgHom f w a.toPoly⟩⟩

@[simp, grind =] theorem toPoly_smul {k : Type*} [CommRing k] (f : k[X]) (w : WeylAlgebra k Unit)
    (m : PolyTwistModule f) : (w • m).toPoly = polyTwistEndAlgHom f w m.toPoly := rfl

noncomputable instance instModulePolyTwistModule {k : Type*} [CommRing k] (f : k[X]) :
    Module (WeylAlgebra k Unit) (PolyTwistModule f) where
  one_smul _ := PolyTwistModule.ext (by rw [toPoly_smul, map_one]; rfl)
  mul_smul _ _ _ := PolyTwistModule.ext (by rw [toPoly_smul, map_mul]; rfl)
  smul_zero _ := PolyTwistModule.ext (map_zero _)
  smul_add _ _ _ := PolyTwistModule.ext (map_add _ _ _)
  add_smul _ _ _ := PolyTwistModule.ext (by rw [toPoly_smul, map_add]; rfl)
  zero_smul _ := PolyTwistModule.ext (by rw [toPoly_smul, map_zero]; rfl)

instance instIsScalarTowerPolyTwistModule {k : Type*} [CommRing k] (f : k[X]) :
    IsScalarTower k (WeylAlgebra k Unit) (PolyTwistModule f) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦
    PolyTwistModule.ext (by rw [toPoly_smul, AlgHom.commutes]; rfl)

noncomputable instance instModuleOpPolyTwistModule {k : Type*} [CommRing k] (f : k[X]) :
    Module (WeylAlgebra k Unit)ᵐᵒᵖ (PolyTwistModule f) :=
  Module.compHom (PolyTwistModule f) (transposeAlgEquiv k Unit).symm.toRingHom

instance instIsScalarTowerOpPolyTwistModule {k : Type*} [CommRing k] (f : k[X]) :
    IsScalarTower k (WeylAlgebra k Unit)ᵐᵒᵖ (PolyTwistModule f) :=
  IsScalarTower.of_algebraMap_smul fun r m ↦ PolyTwistModule.ext (by
    change (((transposeAlgEquiv k Unit).symm (algebraMap k _ r)) • m).toPoly = r • m.toPoly
    rw [AlgEquiv.commutes, toPoly_smul, AlgHom.commutes]; rfl)

@[grind =] theorem toPoly_smul_X {k : Type*} [CommRing k] (f : k[X])
    (m : PolyTwistModule f) : (X k () • m).toPoly = Polynomial.X * m.toPoly := by simp

@[grind =] theorem toPoly_smul_D {k : Type*} [CommRing k] (f : k[X])
    (m : PolyTwistModule f) :
    (D k () • m).toPoly = Polynomial.derivative m.toPoly + f * m.toPoly := by simp

@[grind =] theorem toPoly_smul_ofPolynomialX {k : Type*} [CommRing k] (f q : k[X])
    (m : PolyTwistModule f) : (ofPolynomialX k q • m).toPoly = q * m.toPoly := by simp

theorem op_smul_polyTwistModule {k : Type*} [CommRing k] (f : k[X])
    (w : (WeylAlgebra k Unit)ᵐᵒᵖ) (m : PolyTwistModule f) :
    w • m = (transposeAlgEquiv k Unit).symm w • m := rfl

private theorem iterate_untwist_D_smul {k : Type*} [CommRing k] (f : k[X]) (n : ℕ)
    (m : PolyTwistModule f) :
    (((D k () - ofPolynomialX k f) ^ n) • m).toPoly = (Polynomial.derivative^[n]) m.toPoly := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_smul, sub_smul, toPoly_sub, toPoly_smul_D, toPoly_smul_ofPolynomialX,
      add_sub_cancel_right, ih, Function.iterate_succ_apply']

/-- Over a field `k` of characteristic zero, every twisted polynomial module `PolyTwistModule f`
is simple as a left `WeylAlgebra k Unit`-module. -/
theorem isSimpleModule_polyTwistModule {k : Type*} [Field k] [CharZero k] (f : k[X]) :
    IsSimpleModule (WeylAlgebra k Unit) (PolyTwistModule f) := by
  have : Nontrivial (PolyTwistModule f) :=
    ⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ zero_ne_one (congrArg PolyTwistModule.toPoly h)⟩⟩
  refine { eq_bot_or_eq_top := fun N ↦ or_iff_not_imp_left.mpr fun hN ↦ ?_ }
  obtain ⟨m, hmN, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
  let g := m.toPoly; have hg0 : g ≠ 0 := fun hg ↦ hm0 (PolyTwistModule.ext hg)
  let d := g.natDegree; let m' : PolyTwistModule f := ((D k () - ofPolynomialX k f) ^ d) • m
  have hm'_eq : m'.toPoly = Polynomial.C ((d.factorial : k) * g.leadingCoeff) := by
    rw [iterate_untwist_D_smul]; change (Polynomial.derivative^[d]) g = _; ext n
    rw [Polynomial.coeff_iterate_derivative, Polynomial.coeff_C]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [d, Nat.descFactorial_self, nsmul_eq_mul, Polynomial.coeff_natDegree]
    · simp [hn, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < n + d)]
  let c : k := (d.factorial : k) * g.leadingCoeff
  have hc0 : c ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
    (Polynomial.leadingCoeff_ne_zero.mpr hg0)
  have hone : (⟨1⟩ : PolyTwistModule f) ∈ N := by
    have hcm : algebraMap k (WeylAlgebra k Unit) c⁻¹ • m' = ⟨1⟩ := by
      ext1; rw [algebraMap_smul, toPoly_smul_base, hm'_eq, Algebra.smul_def,
        Polynomial.algebraMap_eq, ← Polynomial.C_mul, inv_mul_cancel₀ hc0, Polynomial.C_1]
    exact hcm ▸ N.smul_mem _ (N.smul_mem _ hmN)
  exact eq_top_iff.mpr fun y _ ↦
    (by ext1; simp : ofPolynomialX k y.toPoly • (⟨1⟩ : PolyTwistModule f) = y) ▸ N.smul_mem _ hone

/-- Over a field `k` of characteristic zero, every twisted polynomial module `PolyTwistModule f`
is simple as a right `WeylAlgebra k Unit`-module. -/
theorem isSimpleModule_op_polyTwistModule {k : Type*} [Field k] [CharZero k] (f : k[X]) :
    IsSimpleModule (WeylAlgebra k Unit)ᵐᵒᵖ (PolyTwistModule f) := by
  have : Nontrivial (PolyTwistModule f) :=
    ⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ zero_ne_one (congrArg PolyTwistModule.toPoly h)⟩⟩
  refine { eq_bot_or_eq_top := fun N ↦ ?_ }
  let N_left : Submodule (WeylAlgebra k Unit) (PolyTwistModule f) :=
    { carrier := N, add_mem' := N.add_mem', zero_mem' := N.zero_mem'
      smul_mem' := fun a _ hx ↦ by
        have h := N.smul_mem (transposeAlgEquiv k Unit a) hx
        rwa [op_smul_polyTwistModule, AlgEquiv.symm_apply_apply] at h }
  rcases (isSimpleModule_polyTwistModule f).eq_bot_or_eq_top N_left with hbot | htop
  · left; ext x; exact SetLike.ext_iff.mp hbot x
  · right; ext x; exact SetLike.ext_iff.mp htop x

/-- Over any integral domain `k`, two twisted polynomial left $A_1(k)$-modules `PolyTwistModule f`
and `PolyTwistModule h` are isomorphic if and only if $f = h$. -/
@[simp] theorem nonempty_linearEquiv_polyTwistModule_iff {k : Type*} [CommRing k] [IsDomain k]
    (f h : k[X]) :
    Nonempty (PolyTwistModule f ≃ₗ[WeylAlgebra k Unit] PolyTwistModule h) ↔ f = h := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun hfh ↦ ⟨hfh ▸ LinearEquiv.refl _ _⟩⟩
  let g : k[X] := (e ⟨1⟩).toPoly
  have hmul : ∀ p : k[X], (e ⟨p⟩).toPoly = p * g := fun p ↦ by
    rw [show (⟨p⟩ : PolyTwistModule f) = ofPolynomialX k p • ⟨1⟩ by ext1; simp,
      e.map_smul, toPoly_smul_ofPolynomialX]
  let q : k[X] := (e.symm ⟨1⟩).toPoly
  have hunit : IsUnit g := IsUnit.of_mul_eq_one q <| by
    rw [mul_comm, ← hmul q, show (⟨q⟩ : PolyTwistModule f) = e.symm ⟨1⟩ from rfl,
      LinearEquiv.apply_symm_apply]
  obtain ⟨u, _, hu⟩ := Polynomial.isUnit_iff.mp hunit
  have hD : (e (D k () • ⟨1⟩)).toPoly = (D k () • e ⟨1⟩).toPoly := by rw [e.map_smul]
  rw [show (D k () • (⟨1⟩ : PolyTwistModule f)) = ⟨f⟩ by ext1; simp, hmul f, toPoly_smul_D] at hD
  change f * g = Polynomial.derivative g + h * g at hD
  rw [← hu, Polynomial.derivative_C, zero_add] at hD
  exact mul_right_cancel₀ (hu ▸ hunit.ne_zero) hD

/-- Over any integral domain `k`, two twisted polynomial right $A_1(k)$-modules
`PolyTwistModule f` and `PolyTwistModule h` are isomorphic if and only if $f = h$. -/
@[simp] theorem nonempty_op_linearEquiv_polyTwistModule_iff {k : Type*} [CommRing k] [IsDomain k]
    (f h : k[X]) :
    Nonempty (PolyTwistModule f ≃ₗ[(WeylAlgebra k Unit)ᵐᵒᵖ] PolyTwistModule h) ↔ f = h :=
  ⟨fun ⟨e⟩ ↦ (nonempty_linearEquiv_polyTwistModule_iff f h).mp ⟨{ e with
    map_smul' := fun a x ↦ by
      simpa [op_smul_polyTwistModule] using e.map_smul (transposeAlgEquiv k Unit a) x }⟩,
    fun hfh ↦ ⟨hfh ▸ LinearEquiv.refl _ _⟩⟩

/-- Over any field `k` of characteristic zero, `WeylAlgebra k Unit` has infinitely many
isomorphism classes of simple right modules. -/
theorem hasInfinitelyManySimpleRightModules_unit {k : Type*} [Field k] [CharZero k] :
    HasInfinitelyManySimpleRightModules (WeylAlgebra k Unit) := by
  have _ : ∀ n : ℕ, IsSimpleModule (WeylAlgebra k Unit)ᵐᵒᵖ
      (PolyTwistModule (Polynomial.X ^ n : k[X])) :=
    fun n ↦ isSimpleModule_op_polyTwistModule (Polynomial.X ^ n)
  choose m hm using fun n : ℕ ↦
    exists_maximalRightIdeal_linearEquiv_of_isSimpleModule (WeylAlgebra k Unit)
      (PolyTwistModule (Polynomial.X ^ n : k[X]))
  refine hasInfinitelyManySimpleRightModules_of_seq (fun n ↦ (m n).1) (fun n ↦ (m n).2)
    fun i j hij ↦ ⟨fun eij ↦ ?_⟩
  obtain ⟨ei⟩ := hm i; obtain ⟨ej⟩ := hm j
  have hdeg := congrArg Polynomial.natDegree ((nonempty_op_linearEquiv_polyTwistModule_iff
    (Polynomial.X ^ i : k[X]) (Polynomial.X ^ j)).mp ⟨(ei.trans eij).trans ej.symm⟩)
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X_pow] at hdeg; exact hij hdeg

end SimplePolynomialModules

/-! ### 4. Center and module-finiteness of the Weyl skew fields $D_n(k)$ -/

section WeylSkewFieldCenter

/-- Over any field `k` of characteristic zero and any $n \in \mathbb{N}$, the center of the $n$-th
Weyl skew field `GoldieQuotient (WeylAlgebra k (Fin n))` is the base field `k` (`⊥`). -/
theorem charZero_center_goldieQuotient {k : Type*} [Field k] [CharZero k] (n : ℕ) :
    Subalgebra.center k (GoldieQuotient (WeylAlgebra k (Fin n))) = ⊥ := by
  let A := WeylAlgebra k (Fin n); let Q := GoldieQuotient A
  let ι : A →+* Q := OreLocalization.numeratorRingHom
  have hι_inj : Function.Injective ι := GoldieQuotient.numeratorRingHom_injective
  rw [eq_bot_iff]; intro c
  refine OreLocalization.ind (fun a d hc ↦ ?_) c
  let J : TwoSidedIdeal A := TwoSidedIdeal.mk'
    { r : A | ∃ b : A, (a /ₒ d : Q) * ι r = ι b } ⟨0, by simp⟩
    (fun ⟨bx, hbx⟩ ⟨by_, hby⟩ ↦ ⟨bx + by_, by rw [map_add, mul_add, hbx, hby, ← map_add]⟩)
    (fun ⟨bx, hbx⟩ ↦ ⟨-bx, by rw [map_neg, mul_neg, hbx, ← map_neg]⟩)
    (fun {x _} ⟨by_, hby⟩ ↦ ⟨x * by_, by
      rw [map_mul, ← mul_assoc, (Subalgebra.mem_center_iff.mp hc (ι x)).symm, mul_assoc, hby,
        ← map_mul]⟩)
    (fun ⟨bx, hbx⟩ ↦ ⟨bx * _, by rw [map_mul, ← mul_assoc, hbx, ← map_mul]⟩)
  have hd_mem : (d : A) ∈ J := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr ⟨a, by
    rw [(Subalgebra.mem_center_iff.mp hc (ι d)).symm]
    exact GoldieQuotient.numeratorRingHom_mul_oreDiv a d⟩
  have hJ_top : J = ⊤ := (eq_bot_or_eq_top J).resolve_left fun hbot ↦ by simp [hbot] at hd_mem
  have h1 : (1 : A) ∈ J := hJ_top ▸ Submodule.mem_top (R := A)
  obtain ⟨b, hb⟩ := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mp h1
  rw [map_one, mul_one] at hb
  have hb_center : b ∈ Subalgebra.center k A := Subalgebra.mem_center_iff.mpr fun x ↦
    hι_inj (by rw [map_mul, map_mul, ← hb]; exact Subalgebra.mem_center_iff.mp hc (ι x))
  rw [center_eq_bot k (Fin n), Algebra.mem_bot] at hb_center
  obtain ⟨r, rfl⟩ := hb_center; rw [hb]; exact Algebra.mem_bot.mpr ⟨r, rfl⟩

private theorem exists_mul_mem_center_ne_zero_charP {k : Type*} [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (n : ℕ) {d : WeylAlgebra k (Fin n)} (hd : d ≠ 0) :
    ∃ (u : WeylAlgebra k (Fin n)) (z : Subalgebra.center k (WeylAlgebra k (Fin n))),
      (z : WeylAlgebra k (Fin n)) ≠ 0 ∧ u * d = z := by
  classical
  let A := WeylAlgebra k (Fin n); let Z₀ := Subalgebra.center k A
  let b := restrictedCenterBasis k (Fin n) p
  let Rd : A →ₗ[Z₀] A :=
    { toFun := (· * d), map_add' := fun x y ↦ add_mul x y d
      map_smul' := fun z x ↦ mul_assoc z.1 x d }
  have hRd_inj : Function.Injective Rd := fun _ _ hxy ↦ mul_right_cancel₀ hd hxy
  let M := LinearMap.toMatrix b b Rd
  have hdet_ne : M.det ≠ 0 := fun hdet0 ↦ by
    let K₀ := FractionRing Z₀; let MK := (algebraMap Z₀ K₀).mapMatrix M
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
      (by rw [← RingHom.map_det, hdet0, map_zero] : MK.det = 0)
    obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples (M := Z₀⁰) Finset.univ v
    choose w hw using fun i ↦ hs i (Finset.mem_univ i)
    have hw_ne : w ≠ 0 := fun hw0 ↦ hv_ne <| funext fun i ↦ by
      have hi := hw i; rw [hw0, Pi.zero_apply, map_zero] at hi
      change 0 = (s : Z₀) • v i at hi; rw [Algebra.smul_def] at hi
      exact (mul_eq_zero.mp hi.symm).resolve_left
        ((map_ne_zero_iff _ (IsFractionRing.injective Z₀ K₀)).mpr (nonZeroDivisors.coe_ne_zero s))
    have hMw : M.mulVec w = 0 := funext fun i ↦ IsFractionRing.injective Z₀ K₀ <| by
      rw [Pi.zero_apply, map_zero]
      have hsum : algebraMap Z₀ K₀ ((M.mulVec w) i) = (s : Z₀) • (MK.mulVec v) i := by
        change algebraMap Z₀ K₀ (∑ j, M i j * w j) = (s : Z₀) • ∑ j, MK i j * v j
        rw [map_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul, hw j, show MK i j = algebraMap Z₀ K₀ (M i j) from rfl, mul_smul_comm]
      rw [hsum, congrFun hv0 i, Pi.zero_apply, smul_zero]
    have hRd_w : Rd (b.equivFun.symm w) = 0 := b.equivFun.injective <| by
      have hrepr : ⇑(b.repr (b.equivFun.symm w)) = w := by
        rw [← b.equivFun_apply, b.equivFun.apply_symm_apply]
      rw [map_zero, b.equivFun_apply, ← LinearMap.toMatrix_mulVec_repr b b Rd (b.equivFun.symm w),
        hrepr, hMw]
    exact hw_ne (b.equivFun.symm.injective
      ((hRd_inj (hRd_w.trans (map_zero Rd).symm)).trans (map_zero _).symm))
  let S : A →ₗ[Z₀] A := (LinearMap.toMatrix b b).symm M.adjugate
  have hRS : Rd.comp S = M.det • LinearMap.id := (LinearMap.toMatrix b b).injective <| by
    rw [LinearMap.toMatrix_comp b b b, LinearEquiv.apply_symm_apply, map_smul,
      LinearMap.toMatrix_id, Matrix.mul_adjugate]
  have h1 : S 1 * d = (M.det : A) * 1 := LinearMap.congr_fun hRS 1
  rw [mul_one] at h1; exact ⟨S 1, M.det, fun hz0 ↦ hdet_ne (Subtype.ext hz0), h1⟩

/-- Over any field `k` of prime characteristic `p > 0` and any $n \in \mathbb{N}$, the $n$-th Weyl
skew field `GoldieQuotient (WeylAlgebra k (Fin n))` is finitely generated as a module over its
center. -/
theorem charP_finite_over_center_goldieQuotient {k : Type*} [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (n : ℕ) :
    Module.Finite (Subalgebra.center k (GoldieQuotient (WeylAlgebra k (Fin n))))
      (GoldieQuotient (WeylAlgebra k (Fin n))) := by
  classical
  let A := WeylAlgebra k (Fin n); let Z₀ := Subalgebra.center k A
  let Q := GoldieQuotient A; let Z := Subalgebra.center k Q
  let ι : A →+* Q := OreLocalization.numeratorRingHom; let b := restrictedCenterBasis k (Fin n) p
  refine ⟨⟨Finset.univ.image (fun e ↦ ι (b e)), eq_top_iff.mpr fun q _ ↦ ?_⟩⟩
  refine OreLocalization.ind (fun a d ↦ ?_) q
  obtain ⟨u, z, hz_ne, hud⟩ :=
    exists_mul_mem_center_ne_zero_charP p n (nonZeroDivisors.coe_ne_zero d)
  have hzd : ι z * (a /ₒ d : Q) = ι (u * a) := by
    rw [← hud, map_mul, mul_assoc, GoldieQuotient.numeratorRingHom_mul_oreDiv, ← map_mul]
  have hιz_ne : ι z ≠ 0 := (GoldieQuotient.numeratorRingHom_eq_zero_iff (R := A)).not.mpr hz_ne
  have hq_eq : (a /ₒ d : Q) = (ι z)⁻¹ * ι (u * a) := by rw [← hzd, inv_mul_cancel_left₀ hιz_ne]
  have hua_sum : u * a = ∑ e, (b.repr (u * a) e : A) * b e := by
    conv_lhs => rw [← b.sum_repr (u * a)]
    rfl
  have hιz_center : (ι z)⁻¹ ∈ Z := Subalgebra.mem_center_iff.mpr <| Subring.mem_center_iff.mp <|
    GoldieQuotient.inv_mem_center <| GoldieQuotient.numeratorRingHom_mem_center <|
    Subring.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp z.2)
  rw [hq_eq, hua_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun e _ ↦ ?_
  let ce : Z₀ := b.repr (u * a) e
  have hιce_center : ι ce ∈ Z := Subalgebra.mem_center_iff.mpr <| Subring.mem_center_iff.mp <|
    GoldieQuotient.numeratorRingHom_mem_center <|
    Subring.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp ce.2)
  let γ : Z := ⟨(ι z)⁻¹ * ι ce, Z.mul_mem hιz_center hιce_center⟩
  rw [show (ι z)⁻¹ * ι ((ce : A) * b e) = γ • ι (b e) by rw [map_mul, ← mul_assoc]; rfl]
  exact Submodule.smul_mem _ γ
    (Submodule.subset_span (Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩))

end WeylSkewFieldCenter

/-! ### 5. Positive-characteristic skew rational Ore localization of $D_n(k)$ -/

section SkewRatFuncOre

/-- Over any division $k$-algebra `B`, the polynomial ring `B[X]` is a domain. -/
theorem isDomain_poly_of_divisionRing (k B : Type*) [Field k] [DivisionRing B] [Algebra k B] :
    IsDomain B[X] :=
  let e := TauCeti.OreExtension.polynomialAlgEquiv (k := k) (R := B)
  Function.Injective.isDomain e.symm.toRingHom e.symm.injective

/-- Over any division $k$-algebra `B`, the polynomial ring `B[X]` is left Noetherian. -/
theorem isNoetherianRing_poly_of_divisionRing (k B : Type*) [Field k] [DivisionRing B]
    [Algebra k B] : IsNoetherianRing B[X] :=
  let e := TauCeti.OreExtension.polynomialAlgEquiv (k := k) (R := B)
  let _ : IsNoetherianRing (TauCeti.OreExtension (AlgHom.id k B) 0) :=
    TauCeti.OreExtension.isNoetherianRing_of_bijective ⟨fun _ _ h ↦ h, fun x ↦ ⟨x, rfl⟩⟩
  isNoetherianRing_of_ringEquiv _ e.toRingEquiv

/-- Canonical left `OreLocalization.OreSet` structure on `B[X]⁰` for a division $k$-algebra `B`. -/
@[instance_reducible]
noncomputable def oreSetPolyDivision (k B : Type*) [Field k] [DivisionRing B] [Algebra k B] :
    OreLocalization.OreSet B[X]⁰ :=
  let _ := isDomain_poly_of_divisionRing k B; let _ := isNoetherianRing_poly_of_divisionRing k B
  oreSetOfIsNoetherianDomain

/-- Skew rational function division $k$-algebra $B(X) = Q(B[X])$ over a division $k$-algebra `B`,
with $X$ commuting with `B`. -/
@[ext] structure SkewRatFunc (k B : Type*) [Field k] [DivisionRing B] [Algebra k B] where
  /-- Underlying Ore fraction in $\mathrm{GoldieQuotient}(B[X])$. -/
  raw : @GoldieQuotient B[X] _ (oreSetPolyDivision k B)

noncomputable instance instDivisionRingSkewRatFunc (k B : Type*) [Field k]
    [DivisionRing B] [Algebra k B] : DivisionRing (SkewRatFunc k B) :=
  let _ := oreSetPolyDivision k B; let _ := isDomain_poly_of_divisionRing k B
  (Equiv.mk SkewRatFunc.raw SkewRatFunc.mk (fun _ ↦ rfl) (fun _ ↦ rfl)).divisionRing

noncomputable instance instAlgebraSkewRatFunc (k B : Type*) [Field k] [DivisionRing B]
    [Algebra k B] : Algebra k (SkewRatFunc k B) :=
  let _ := oreSetPolyDivision k B; let _ := isDomain_poly_of_divisionRing k B
  { algebraMap :=
      { toFun := fun c ↦ ⟨algebraMap k (GoldieQuotient B[X]) c⟩
        map_one' := SkewRatFunc.ext (map_one _)
        map_mul' := fun x y ↦ SkewRatFunc.ext (map_mul _ x y)
        map_zero' := SkewRatFunc.ext (map_zero _)
        map_add' := fun x y ↦ SkewRatFunc.ext (map_add _ x y) }
    smul := fun c q ↦ ⟨algebraMap k (GoldieQuotient B[X]) c * q.raw⟩
    commutes' := fun c q ↦ SkewRatFunc.ext (Algebra.commutes c q.raw)
    smul_def' := fun _ _ ↦ SkewRatFunc.ext rfl }

/-- Canonical injective $k$-algebra inclusion $B[X] \hookrightarrow B(X)$. -/
@[expose] noncomputable def ofPolySkewRatFunc (k B : Type*) [Field k] [DivisionRing B]
    [Algebra k B] : B[X] →ₐ[k] SkewRatFunc k B :=
  let _ := oreSetPolyDivision k B; let _ := isDomain_poly_of_divisionRing k B
  { toFun := fun p ↦ ⟨OreLocalization.numeratorRingHom (R := B[X]) (S := B[X]⁰) p⟩
    map_one' := SkewRatFunc.ext (map_one _), map_mul' := fun p q ↦ SkewRatFunc.ext (map_mul _ p q)
    map_zero' := SkewRatFunc.ext (map_zero _), map_add' := fun p q ↦ SkewRatFunc.ext (map_add _ p q)
    commutes' := fun _ ↦ SkewRatFunc.ext rfl }

theorem ofPolySkewRatFunc_injective (k B : Type*) [Field k] [DivisionRing B] [Algebra k B] :
    Function.Injective (ofPolySkewRatFunc k B) :=
  let _ := oreSetPolyDivision k B; let _ := isDomain_poly_of_divisionRing k B
  fun _ _ h ↦ GoldieQuotient.numeratorRingHom_injective (congrArg SkewRatFunc.raw h)

private theorem isLeftOreLocalization_ofPolySkewRatFunc (k B : Type*) [Field k] [DivisionRing B]
    [Algebra k B] :
    OreLocalization.IsLeftOreLocalization B[X]⁰ (ofPolySkewRatFunc k B).toRingHom := by
  let _ := oreSetPolyDivision k B; let _ := isDomain_poly_of_divisionRing k B
  refine OreLocalization.isLeftOreLocalization_iff.mpr ⟨ofPolySkewRatFunc_injective k B,
    fun s ↦ IsUnit.mk0 _ ((map_ne_zero_iff _ (ofPolySkewRatFunc_injective k B)).mpr
      (nonZeroDivisors.coe_ne_zero s)), fun q ↦ ?_⟩
  obtain ⟨a, s, hs⟩ := GoldieQuotient.isLeftOreLocalization_numeratorRingHom.exists_mul_eq q.raw
  exact ⟨a, s, SkewRatFunc.ext hs⟩

private noncomputable def skewRatFuncDerivPhi0 (k B : Type*) [Field k] [DivisionRing B]
    [Algebra k B] : B[X] →ₐ[k] Matrix (Fin 2) (Fin 2) (SkewRatFunc k B) :=
  let ι := ofPolySkewRatFunc k B
  { toFun := fun p ↦ Matrix.of ![![ι p, ι (Polynomial.derivative p)], ![0, ι p]]
    map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
    map_mul' := fun p q ↦ by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Polynomial.derivative_mul, add_comm]
    map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp
    map_add' := fun p q ↦ by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Polynomial.derivative_add]
    commutes' := fun c ↦ by
      have hc : ι (Polynomial.C (algebraMap k B c)) = algebraMap k (SkewRatFunc k B) c := by
        rw [← Polynomial.algebraMap_apply, AlgHom.commutes]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_matrix_apply, hc] }

private noncomputable def skewRatFuncDerivInvMat (k B : Type*) [Field k] [DivisionRing B]
    [Algebra k B] (s : B[X]⁰) : Matrix (Fin 2) (Fin 2) (SkewRatFunc k B) :=
  let ι := ofPolySkewRatFunc k B
  Matrix.of ![![(ι s)⁻¹, -(ι s)⁻¹ * ι (Polynomial.derivative (s : B[X])) * (ι s)⁻¹],
    ![0, (ι s)⁻¹]]

private noncomputable def skewRatFuncDerivUHom (k B : Type*) [Field k] [DivisionRing B]
    [Algebra k B] : B[X]⁰ →* (Matrix (Fin 2) (Fin 2) (SkewRatFunc k B))ˣ :=
  let Φ₀ := skewRatFuncDerivPhi0 k B; let invMat := skewRatFuncDerivInvMat k B
  have h_unit : ∀ s : B[X]⁰, Φ₀ (s : B[X]) * invMat s = 1 ∧ invMat s * Φ₀ (s : B[X]) = 1 :=
    fun s ↦ by
      have hs : ofPolySkewRatFunc k B (s : B[X]) ≠ 0 :=
        (map_ne_zero_iff (ofPolySkewRatFunc k B) (ofPolySkewRatFunc_injective k B)).mpr
          (nonZeroDivisors.coe_ne_zero s)
      refine ⟨Matrix.ext fun i j ↦ ?_, Matrix.ext fun i j ↦ ?_⟩ <;>
        · rw [Matrix.mul_apply, Fin.sum_univ_two]
          fin_cases i <;> fin_cases j <;>
            simp [Φ₀, skewRatFuncDerivPhi0, invMat, skewRatFuncDerivInvMat, hs, mul_assoc]
  { toFun := fun s ↦ ⟨Φ₀ (s : B[X]), invMat s, (h_unit s).1, (h_unit s).2⟩
    map_one' := Units.ext (map_one Φ₀)
    map_mul' := fun s t ↦ Units.ext (map_mul Φ₀ (s : B[X]) (t : B[X])) }

private theorem skewRatFuncDeriv_hf (k B : Type*) [Field k] [DivisionRing B] [Algebra k B]
    (s : B[X]⁰) : (skewRatFuncDerivPhi0 k B).toRingHom s = skewRatFuncDerivUHom k B s := rfl

private noncomputable def skewRatFuncDerivMat (k B : Type*) [Field k] [DivisionRing B]
    [Algebra k B] : SkewRatFunc k B →ₐ[k] Matrix (Fin 2) (Fin 2) (SkewRatFunc k B) :=
  let _ := oreSetPolyDivision k B; let _ := isDomain_poly_of_divisionRing k B
  let Φ₀ := skewRatFuncDerivPhi0 k B; let uHom := skewRatFuncDerivUHom k B
  let rawHom : SkewRatFunc k B →+* GoldieQuotient B[X] :=
    { toFun := SkewRatFunc.raw, map_one' := rfl, map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  { (OreLocalization.universalHom Φ₀.toRingHom uHom (skewRatFuncDeriv_hf k B)).comp rawHom with
    commutes' := fun c ↦ by
      change OreLocalization.universalHom Φ₀.toRingHom uHom (skewRatFuncDeriv_hf k B)
        (OreLocalization.numeratorRingHom (algebraMap k B[X] c)) = _
      rw [OreLocalization.numeratorRingHom_apply, OreLocalization.universalHom_apply,
        map_one, inv_one, Units.val_one, one_mul]; exact Φ₀.commutes c }

private theorem skewRatFuncDerivMat_diag {k B : Type*} [Field k] [DivisionRing B] [Algebra k B]
    (q : SkewRatFunc k B) :
    skewRatFuncDerivMat k B q 0 0 = AlgHom.id k (SkewRatFunc k B) q ∧
      skewRatFuncDerivMat k B q 1 1 = q := by
  let _ := oreSetPolyDivision k B; let _ := isDomain_poly_of_divisionRing k B
  let Φ₀ := skewRatFuncDerivPhi0 k B; let uHom := skewRatFuncDerivUHom k B
  rcases q with ⟨r⟩
  refine OreLocalization.ind (fun p s ↦ ?_) r
  have hs : ofPolySkewRatFunc k B (s : B[X]) ≠ 0 :=
    (map_ne_zero_iff (ofPolySkewRatFunc k B) (ofPolySkewRatFunc_injective k B)).mpr
      (nonZeroDivisors.coe_ne_zero s)
  have hinv : (ofPolySkewRatFunc k B (s : B[X]))⁻¹ * ofPolySkewRatFunc k B p = ⟨p /ₒ s⟩ := by
    have hmul : ofPolySkewRatFunc k B (s : B[X]) * ⟨p /ₒ s⟩ = ofPolySkewRatFunc k B p :=
      SkewRatFunc.ext (GoldieQuotient.numeratorRingHom_mul_oreDiv p s)
    rw [← hmul, inv_mul_cancel_left₀ hs]
  change (OreLocalization.universalHom Φ₀.toRingHom uHom (skewRatFuncDeriv_hf k B)
    (p /ₒ s)) 0 0 = _ ∧
    (OreLocalization.universalHom Φ₀.toRingHom uHom (skewRatFuncDeriv_hf k B)
      (p /ₒ s)) 1 1 = _
  rw [OreLocalization.universalHom_apply,
    show ((uHom s)⁻¹).val = skewRatFuncDerivInvMat k B s from rfl]
  dsimp [Φ₀, skewRatFuncDerivPhi0, skewRatFuncDerivInvMat, Matrix.mul_apply]
  simp [Fin.sum_univ_two, hinv]

/-- Unique extension of $\partial/\partial X$ from $B[X]$ to a $k$-linear derivation on
`SkewRatFunc k B`, constructed via $2 \times 2$ upper-triangular matrices. -/
noncomputable def skewRatFuncDeriv (k B : Type*) [Field k] [DivisionRing B] [Algebra k B] :
    TauCeti.SigmaDerivation (AlgHom.id k (SkewRatFunc k B)) :=
  TauCeti.SigmaDerivation.ofMatrix (skewRatFuncDerivMat k B)
    (fun q ↦ (skewRatFuncDerivMat_diag q).1) (fun q ↦ (skewRatFuncDerivMat_diag q).2)

@[simp, grind =]
theorem skewRatFuncDeriv_ofPolySkewRatFunc (k B : Type*) [Field k] [DivisionRing B] [Algebra k B]
    (p : B[X]) : skewRatFuncDeriv k B (ofPolySkewRatFunc k B p) =
      ofPolySkewRatFunc k B (Polynomial.derivative p) := by
  let _ := oreSetPolyDivision k B; let _ := isDomain_poly_of_divisionRing k B
  let Φ₀ := skewRatFuncDerivPhi0 k B; let uHom := skewRatFuncDerivUHom k B
  rw [skewRatFuncDeriv, TauCeti.SigmaDerivation.ofMatrix_apply]
  change (OreLocalization.universalHom Φ₀.toRingHom uHom (skewRatFuncDeriv_hf k B)
    (OreLocalization.numeratorRingHom (R := B[X]) (S := B[X]⁰) p)) 0 1 = _
  rw [OreLocalization.numeratorRingHom_apply, OreLocalization.universalHom_apply,
    map_one, inv_one, Units.val_one, one_mul]; rfl

/-- The skew rational Ore extension $R = B(X)[Y; \mathrm{id}, \partial_X]$ over a division
$k$-algebra `B`. -/
abbrev ratFuncOre (k B : Type*) [Field k] [DivisionRing B] [Algebra k B] : Type _ :=
  TauCeti.OreExtension (AlgHom.id k (SkewRatFunc k B)) (skewRatFuncDeriv k B)

noncomputable instance instOreSetNonZeroDivisorsRatFuncOre (k B : Type*) [Field k]
    [DivisionRing B] [Algebra k B] : OreLocalization.OreSet (ratFuncOre k B)⁰ :=
  let _ : IsNoetherianRing (ratFuncOre k B) := TauCeti.OreExtension.isNoetherianRing_of_bijective
    (σ := AlgHom.id k (SkewRatFunc k B)) (δ := skewRatFuncDeriv k B) Function.bijective_id
  oreSetOfIsNoetherianDomain

/-- For any division $k$-algebra `B`, `ratFuncOre k B` is a left and right principal ideal domain,
hence an HNP ring. -/
theorem ratFuncOre_isHNPRing (k B : Type*) [Field k] [DivisionRing B] [Algebra k B] :
    IsHNPRing (ratFuncOre k B) := by
  have : IsPrincipalIdealRing (ratFuncOre k B)ᵐᵒᵖ :=
    (TauCeti.OreExtension.isPrincipalIdealRing_mulOpposite_iff
      (σ := AlgHom.id k (SkewRatFunc k B)) (δ := skewRatFuncDeriv k B)).mpr Function.surjective_id
  exact isHNPRing_iff.mpr
    ⟨isRightHereditaryRing_iff_isHereditary_mulOpposite.mpr IsPrincipalIdealRing.isHereditary,
      isRightNoetherianRing_iff_isNoetherianRing_mulOpposite.mpr inferInstance,
      isPrimeRing_of_isDomain⟩

instance instIsDomainTensorWeylUnit {k B : Type*} [Field k] [DivisionRing B] [Algebra k B] :
    IsDomain (B ⊗[k] WeylAlgebra k Unit) :=
  have h1 := (PaperLib.OreExtension.IsIteratedSurjOreExtension.single (AlgHom.id k B) 0
    Function.surjective_id).trans_algEquiv (TauCeti.OreExtension.polynomialAlgEquiv (k := k))
  have h2 := PaperLib.OreExtension.IsIteratedSurjOreExtension.single (AlgHom.id k B[X])
    (polyDerivOver k B) Function.surjective_id
  let _ := (h1.trans h2).isDomain
  Function.Injective.isDomain (tensorWeylUnitAlgEquiv k B).toRingHom
    (tensorWeylUnitAlgEquiv k B).injective

instance instIsNoetherianRingTensorWeylUnit {k B : Type*} [Field k] [DivisionRing B]
    [Algebra k B] : IsNoetherianRing (B ⊗[k] WeylAlgebra k Unit) :=
  let _ := isNoetherianRing_poly_of_divisionRing k B
  let _ : IsNoetherianRing (TauCeti.OreExtension (AlgHom.id k B[X]) (polyDerivOver k B)) :=
    TauCeti.OreExtension.isNoetherianRing_of_bijective
      (σ := AlgHom.id k B[X]) (δ := polyDerivOver k B) Function.bijective_id
  isNoetherianRing_of_ringEquiv _ (tensorWeylUnitAlgEquiv k B).symm.toRingEquiv

noncomputable instance instOreSetNonZeroDivisorsTensorWeylUnit {k B : Type*} [Field k]
    [DivisionRing B] [Algebra k B] : OreLocalization.OreSet (B ⊗[k] WeylAlgebra k Unit)⁰ :=
  oreSetOfIsNoetherianDomain

/-- Canonical inclusion
$B[X][Y; \mathrm{id}, \partial_X] \to B(X)[Y; \mathrm{id}, \partial_X]$. -/
noncomputable def polyOreToRatFuncOre (k B : Type*) [Field k] [DivisionRing B]
    [Algebra k B] :
    TauCeti.OreExtension (AlgHom.id k B[X]) (polyDerivOver k B) →ₐ[k] ratFuncOre k B :=
  TauCeti.OreExtension.mapAlgHom (ofPolySkewRatFunc k B) (fun _ ↦ by simp)
    fun a ↦ (skewRatFuncDeriv_ofPolySkewRatFunc k B a).symm

/-- `polyOreToRatFuncOre` on constant coefficients. -/
theorem polyOreToRatFuncOre_C (k B : Type*) [Field k] [DivisionRing B] [Algebra k B]
    (p : B[X]) : polyOreToRatFuncOre k B (TauCeti.OreExtension.C p) =
      TauCeti.OreExtension.C (ofPolySkewRatFunc k B p) := TauCeti.OreExtension.mapAlgHom_C _ _ _ p

/-- `polyOreToRatFuncOre` sends $Y$ to $Y$. -/
theorem polyOreToRatFuncOre_X (k B : Type*) [Field k] [DivisionRing B] [Algebra k B] :
    polyOreToRatFuncOre k B TauCeti.OreExtension.X = TauCeti.OreExtension.X :=
  TauCeti.OreExtension.mapAlgHom_X _ _ _

private theorem polyOreToRatFuncOre_coeff (k B : Type*) [Field k] [DivisionRing B] [Algebra k B]
    (P : TauCeti.OreExtension (AlgHom.id k B[X]) (polyDerivOver k B)) (n : ℕ) :
    TauCeti.OreExtension.coeff (polyOreToRatFuncOre k B P) n =
      ofPolySkewRatFunc k B (TauCeti.OreExtension.coeff P n) := by
  induction P using TauCeti.OreExtension.induction_on with
  | zero => simp
  | add m a P _ _ ih =>
    rw [map_add, TauCeti.OreExtension.coeff_add, TauCeti.OreExtension.coeff_add, ih,
      show polyOreToRatFuncOre k B (TauCeti.OreExtension.monomial m a) =
        TauCeti.OreExtension.monomial m (ofPolySkewRatFunc k B a) from
        TauCeti.OreExtension.mapAlgHom_monomial (ofPolySkewRatFunc k B) _ _ m a,
      TauCeti.OreExtension.coeff_monomial, TauCeti.OreExtension.coeff_monomial]
    split_ifs <;> simp

/-- Common left polynomial denominator clearing in `ratFuncOre`. -/
theorem exists_clear_left_denom_ratFuncOre {k B ι : Type*} [Field k] [DivisionRing B]
    [Algebra k B] [Finite ι] (F : ι → ratFuncOre k B) :
    ∃ (u : B[X]⁰) (G : ι → TauCeti.OreExtension (AlgHom.id k B[X]) (polyDerivOver k B)),
      ∀ i, TauCeti.OreExtension.C (ofPolySkewRatFunc k B u) * F i =
        polyOreToRatFuncOre k B (G i) := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  let N := (Finset.univ.sup fun i ↦ (F i).natDegree) + 1
  obtain ⟨u, c, huc⟩ :=
    (isLeftOreLocalization_ofPolySkewRatFunc k B).exists_common_left_denom_finset Finset.univ
      (fun im : ι × Fin N ↦ TauCeti.OreExtension.coeff (F im.1) im.2.1)
  refine ⟨u, fun i ↦ ∑ m : Fin N, TauCeti.OreExtension.monomial m.1 (c (i, m)), fun i ↦ ?_⟩
  refine TauCeti.OreExtension.ext fun n ↦ ?_
  rw [TauCeti.OreExtension.coeff_C_mul, polyOreToRatFuncOre_coeff,
    TauCeti.OreExtension.finsetSum_coeff]
  by_cases hn : n < N
  · rw [Finset.sum_eq_single ⟨n, hn⟩ (fun m _ hm ↦ by
        simp [TauCeti.OreExtension.coeff_monomial, show m.1 ≠ n from fun h ↦ hm (Fin.ext h)])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp only [TauCeti.OreExtension.coeff_monomial, ↓reduceIte]
    exact huc (i, ⟨n, hn⟩) (Finset.mem_univ _)
  · have hlt : (F i).natDegree < n := by
      have := Finset.le_sup (f := fun j ↦ (F j).natDegree) (Finset.mem_univ i); omega
    rw [TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt hlt, mul_zero,
      Finset.sum_eq_zero fun m _ ↦ by
        simp [TauCeti.OreExtension.coeff_monomial, show m.1 ≠ n by omega],
      map_zero]

/-- For any division $k$-algebra `B`, the Goldie division ring of `ratFuncOre k B` is canonically
isomorphic as a $k$-algebra to `GoldieQuotient (B ⊗[k] WeylAlgebra k Unit)`. -/
noncomputable def goldieQuotientRatFuncOreEquivTensorUnit (k B : Type*) [Field k] [DivisionRing B]
    [Algebra k B] :
    GoldieQuotient (ratFuncOre k B) ≃ₐ[k] GoldieQuotient (B ⊗[k] WeylAlgebra k Unit) := by
  classical
  let f := ofPolySkewRatFunc k B; have hf := isLeftOreLocalization_ofPolySkewRatFunc k B
  let η : TauCeti.OreExtension (AlgHom.id k B[X]) (polyDerivOver k B) →ₐ[k] ratFuncOre k B :=
    polyOreToRatFuncOre k B
  have hη_inj : Function.Injective η := fun P Q hPQ ↦
    TauCeti.OreExtension.ext fun n ↦ hf.injective <| by
      have := congrArg (fun x ↦ TauCeti.OreExtension.coeff x n) hPQ
      rwa [polyOreToRatFuncOre_coeff, polyOreToRatFuncOre_coeff] at this
  let ι₁ : ratFuncOre k B →+* GoldieQuotient (ratFuncOre k B) := OreLocalization.numeratorRingHom
  let j : (B ⊗[k] WeylAlgebra k Unit) →+* GoldieQuotient (ratFuncOre k B) :=
    (ι₁.comp η.toRingHom).comp (tensorWeylUnitAlgEquiv k B).toRingHom
  have hj_inj : Function.Injective j :=
    (GoldieQuotient.numeratorRingHom_injective.comp hη_inj).comp
      (tensorWeylUnitAlgEquiv k B).injective
  have hj_ore : OreLocalization.IsLeftOreLocalization (B ⊗[k] WeylAlgebra k Unit)⁰ j := by
    refine OreLocalization.isLeftOreLocalization_iff.mpr ⟨hj_inj, fun s ↦ IsUnit.mk0 _
      ((map_ne_zero_iff j hj_inj).mpr (nonZeroDivisors.coe_ne_zero s)), fun q ↦ ?_⟩
    refine OreLocalization.ind (fun F G ↦ ?_) q
    obtain ⟨u, H, hH⟩ := exists_clear_left_denom_ratFuncOre (k := k) (B := B)
      (Bool.rec F (G : ratFuncOre k B))
    have hfu_ne : (TauCeti.OreExtension.C (f u) : ratFuncOre k B) ≠ 0 := fun h0 ↦
      nonZeroDivisors.coe_ne_zero u (hf.injective <| by
        have h0' := congrArg (fun x ↦ TauCeti.OreExtension.coeff x 0) h0
        simpa [TauCeti.OreExtension.coeff_C] using h0')
    have hG₀_ne : H true ≠ 0 := fun h0 ↦
      mul_ne_zero hfu_ne (nonZeroDivisors.coe_ne_zero G) (by simpa [h0] using hH true)
    let s₀ := (tensorWeylUnitAlgEquiv k B).symm (H true)
    have hs₀_ne := (map_ne_zero_iff _ (tensorWeylUnitAlgEquiv k B).symm.injective).mpr hG₀_ne
    refine ⟨(tensorWeylUnitAlgEquiv k B).symm (H false),
      ⟨s₀, mem_nonZeroDivisors_of_ne_zero hs₀_ne⟩, ?_⟩
    change ι₁ (η (tensorWeylUnitAlgEquiv k B s₀)) * (F /ₒ G) =
      ι₁ (η (tensorWeylUnitAlgEquiv k B ((tensorWeylUnitAlgEquiv k B).symm (H false))))
    rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, ← hH true, ← hH false, map_mul,
      map_mul, mul_assoc, GoldieQuotient.numeratorRingHom_mul_oreDiv]
  exact (AlgEquiv.ofRingEquiv (f := hj_ore.ringEquiv) fun c ↦ by
    change hj_ore.ringEquiv (OreLocalization.numeratorRingHom (algebraMap k _ c)) = _
    rw [hj_ore.ringEquiv_numeratorRingHom]
    change ι₁ (η (tensorWeylUnitAlgEquiv k B (algebraMap k _ c))) = _
    rw [AlgEquiv.commutes, η.commutes]; rfl).symm

/-- In prime characteristic `p > 0`, the $p$-th power `X ^ p` of the Ore indeterminate in
`ratFuncOre k B` lies in the center of `ratFuncOre k B`. -/
theorem X_pow_char_mem_center_ratFuncOre {k B : Type*} [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] [DivisionRing B] [Algebra k B] :
    (TauCeti.OreExtension.X : ratFuncOre k B) ^ p ∈ Subalgebra.center k (ratFuncOre k B) := by
  have hp : p.Prime := Fact.out; let R := ratFuncOre k B
  let ι := ofPolySkewRatFunc k B; let δ := skewRatFuncDeriv k B
  have : CharP B p := charP_of_injective_ringHom (algebraMap k B).injective p
  have : CharP B[X] p := Polynomial.charP
  have : CharP R p := charP_of_injective_ringHom (algebraMap k R).injective p
  have hXp_C : ∀ q : SkewRatFunc k B, (TauCeti.OreExtension.X : R) ^ p * TauCeti.OreExtension.C q =
      TauCeti.OreExtension.C q * (TauCeti.OreExtension.X : R) ^ p +
        TauCeti.OreExtension.C ((δ : _ → _)^[p] q) := fun q ↦ by
    rw [TauCeti.OreExtension.X_pow_mul_C_id, Finset.sum_range_succ, Nat.sub_self,
      Function.iterate_zero_apply, Nat.choose_self, one_smul, add_comm]; congr 1
    have hp_sub : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
    rw [← hp_sub, Finset.sum_range_succ', hp_sub, Nat.sub_zero, Nat.choose_zero_right,
      one_smul, pow_zero, mul_one, Finset.sum_eq_zero (fun i hi ↦ by
        have hlt : i + 1 < p := by have := Finset.mem_range.mp hi; have := hp.pos; omega
        rw [nsmul_eq_mul, (CharP.cast_eq_zero_iff R p _).mpr
          (Nat.Prime.dvd_choose_self hp (Nat.succ_ne_zero i) hlt), zero_mul]), zero_add]
  have hι_comm : ∀ f : B[X], (TauCeti.OreExtension.X : R) ^ p * TauCeti.OreExtension.C (ι f) =
      TauCeti.OreExtension.C (ι f) * (TauCeti.OreExtension.X : R) ^ p := fun f ↦ by
    have hι : ∀ (m : ℕ) (g : B[X]),
        (δ : _ → _)^[m] (ι g) = ι ((Polynomial.derivative^[m]) g) := fun m ↦ by
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro g
        rw [Function.iterate_succ_apply', ih, skewRatFuncDeriv_ofPolySkewRatFunc,
          Function.iterate_succ_apply']
    have hpoly : (Polynomial.derivative^[p]) f = 0 := by
      ext n; rw [Polynomial.coeff_iterate_derivative, Polynomial.coeff_zero,
        Nat.descFactorial_eq_factorial_mul_choose, nsmul_eq_mul, Nat.cast_mul,
        (CharP.cast_eq_zero_iff B p _).mpr (Nat.dvd_factorial hp.pos le_rfl), zero_mul, zero_mul]
    rw [hXp_C, hι p f, hpoly, map_zero, map_zero, add_zero]
  rw [Subalgebra.mem_center_iff]; intro w; symm
  change Commute ((TauCeti.OreExtension.X : R) ^ p) w
  refine TauCeti.OreExtension.induction_on_mul w (fun q ↦ ?_) (Commute.pow_left rfl p)
    (fun _ _ h1 h2 ↦ h1.add_right h2) (fun _ _ h1 h2 ↦ h1.mul_right h2)
  rw [commute_iff_eq, hXp_C q]
  obtain ⟨u, s, hus⟩ := (isLeftOreLocalization_ofPolySkewRatFunc k B).exists_mul_eq q
  change ι (s : B[X]) * q = ι u at hus
  have hprod : TauCeti.OreExtension.C (ι s * (δ : _ → _)^[p] q) = (0 : R) := by
    rw [TauCeti.OreExtension.C_mul, ← add_sub_cancel_left
        (TauCeti.OreExtension.C q * (TauCeti.OreExtension.X : R) ^ p)
        (TauCeti.OreExtension.C ((δ : _ → _)^[p] q)), ← hXp_C q, mul_sub, ← mul_assoc,
      ← mul_assoc, ← hι_comm (s : B[X]), mul_assoc, ← TauCeti.OreExtension.C_mul, hus,
      sub_eq_zero.mpr (hι_comm u)]
  have hc0 : ι s * (δ : _ → _)^[p] q = 0 := by
    simpa using congrArg (fun x : R ↦ TauCeti.OreExtension.coeff x 0) hprod
  have hs0 :=
    (map_ne_zero_iff ι (ofPolySkewRatFunc_injective k B)).mpr (nonZeroDivisors.coe_ne_zero s)
  rw [(mul_eq_zero.mp hc0).resolve_left hs0, map_zero, add_zero]

private noncomputable def centralPolyRatFuncOreAlgHom (k B : Type*) [Field k] (p : ℕ)
    [DivisionRing B] [Algebra k B] : k[X] →ₐ[k] ratFuncOre k B :=
  Polynomial.aeval ((TauCeti.OreExtension.X : ratFuncOre k B) ^ p)

private theorem centralPoly_monomial_mul_monomial {k B : Type*} [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] [DivisionRing B] [Algebra k B] (q : ℕ) (c : k) (r : ℕ) (d : SkewRatFunc k B) :
    centralPolyRatFuncOreAlgHom k B p (Polynomial.monomial q c) *
      TauCeti.OreExtension.monomial r d = TauCeti.OreExtension.monomial (p * q + r) (c • d) := by
  have hz : Commute ((TauCeti.OreExtension.X : ratFuncOre k B) ^ p) (TauCeti.OreExtension.C d) :=
    (Subalgebra.mem_center_iff.mp (X_pow_char_mem_center_ratFuncOre p)
      (TauCeti.OreExtension.C d)).symm
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
  simp only [centralPolyRatFuncOreAlgHom, Polynomial.aeval_C, Polynomial.aeval_X]
  rw [← TauCeti.OreExtension.C_mul_X_pow_eq_monomial, mul_assoc,
    ← mul_assoc (((TauCeti.OreExtension.X : ratFuncOre k B) ^ p) ^ q),
    (hz.pow_left q).eq, ← pow_mul, mul_assoc (TauCeti.OreExtension.C d), ← pow_add, ← mul_assoc,
    TauCeti.OreExtension.algebraMap_apply, ← TauCeti.OreExtension.C_mul, ← Algebra.smul_def,
    TauCeti.OreExtension.C_mul_X_pow_eq_monomial]

private theorem coeff_centralPolyRatFuncOreAlgHom_mul_monomial {k B : Type*} [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] [DivisionRing B] [Algebra k B] (P : k[X]) (r : Fin p)
    (d : SkewRatFunc k B) (m : ℕ) :
    TauCeti.OreExtension.coeff (centralPolyRatFuncOreAlgHom k B p P *
      TauCeti.OreExtension.monomial r.1 d) m = if m % p = r.1 then P.coeff (m / p) • d else 0 := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    rw [map_add, add_mul, TauCeti.OreExtension.coeff_add, ihP, ihQ, Polynomial.coeff_add, add_smul]
    split_ifs <;> simp
  | monomial q c =>
    have hp_pos : 0 < p := (Fact.out : p.Prime).pos
    rw [centralPoly_monomial_mul_monomial, TauCeti.OreExtension.coeff_monomial,
      Polynomial.coeff_monomial_apply]
    by_cases h1 : p * q + r.1 = m
    · subst h1; simp [show (p * q + r.1) % p = r.1 by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.2],
        show (p * q + r.1) / p = q by rw [Nat.mul_add_div hp_pos, Nat.div_eq_of_lt r.2, add_zero]]
    · simp only [h1, ↓reduceIte]; split_ifs with h2 h3
      · exfalso; apply h1; rw [h3, ← h2, Nat.div_add_mod]
      · simp
      · rfl

/-- In prime characteristic `p > 0`, `ratFuncOre k B` is a free module over its central polynomial
subalgebra $k[Y^p]$. -/
theorem free_over_centralPoly_ratFuncOre_charP {k B : Type*} [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] [DivisionRing B] [Algebra k B] :
    Module.Free
      (Algebra.adjoin k ({(TauCeti.OreExtension.X : ratFuncOre k B) ^ p} : Set (ratFuncOre k B)))
      (ratFuncOre k B) := by
  classical
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  let R := ratFuncOre k B; let z : R := (TauCeti.OreExtension.X : R) ^ p
  let Z := Algebra.adjoin k ({z} : Set R); let φ := centralPolyRatFuncOreAlgHom k B p
  have hφ_inj : Function.Injective φ := fun P Q hPQ ↦ by
    ext q
    have h := congrArg (fun x ↦ TauCeti.OreExtension.coeff (x *
      TauCeti.OreExtension.monomial (⟨0, hp_pos⟩ : Fin p).1 (1 : SkewRatFunc k B)) (p * q)) hPQ
    rw [coeff_centralPolyRatFuncOreAlgHom_mul_monomial,
      coeff_centralPolyRatFuncOreAlgHom_mul_monomial] at h
    simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ hp_pos, Algebra.smul_def,
      mul_one] at h
    exact (algebraMap k (SkewRatFunc k B)).injective h
  let eZ : k[X] ≃ₐ[k] Z := (AlgEquiv.ofInjective φ hφ_inj).trans
    (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval k z).symm)
  have hg_val : ∀ x : Z, (x : R) = φ (eZ.symm x) := fun x ↦
    (congrArg Subtype.val (eZ.apply_symm_apply x)).symm
  let bB := Module.Basis.ofVectorSpace k (SkewRatFunc k B)
  let v : Module.Basis.ofVectorSpaceIndex k (SkewRatFunc k B) × Fin p → R :=
    fun ir ↦ TauCeti.OreExtension.monomial ir.2.1 (bB ir.1)
  have hlin : LinearIndependent Z v := linearIndependent_iff'.mpr fun s g hsum ir₀ hir₀ ↦ by
    apply eZ.symm.injective; rw [map_zero]; ext q; rw [Polynomial.coeff_zero]
    let evalCoord : SkewRatFunc k B →ₗ[k] k := (Finsupp.lapply ir₀.1).comp bB.repr.toLinearMap
    have hcoeff := congrArg (fun x : R ↦
      evalCoord (TauCeti.OreExtension.coeff x (p * q + ir₀.2.1))) hsum
    rw [TauCeti.OreExtension.finsetSum_coeff, TauCeti.OreExtension.coeff_zero, map_zero,
      map_sum] at hcoeff
    have hmod : (p * q + ir₀.2.1) % p = ir₀.2.1 := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ir₀.2.2]
    have hdiv : (p * q + ir₀.2.1) / p = q := by
      rw [Nat.mul_add_div hp_pos, Nat.div_eq_of_lt ir₀.2.2, add_zero]
    rw [Finset.sum_eq_single ir₀ (fun ir _ hir_ne ↦ by
        change evalCoord (TauCeti.OreExtension.coeff ((g ir : R) *
          TauCeti.OreExtension.monomial ir.2.1 (bB ir.1)) (p * q + ir₀.2.1)) = 0
        rw [hg_val (g ir), coeff_centralPolyRatFuncOreAlgHom_mul_monomial, hmod, hdiv]
        by_cases h2 : ir.2 = ir₀.2
        · have h1 : ir.1 ≠ ir₀.1 := fun h ↦ hir_ne (Prod.ext h h2)
          simp [h2, evalCoord, bB.repr_self, h1]
        · have hne : ir₀.2.1 ≠ ir.2.1 := fun h ↦ h2 (Fin.ext h.symm)
          simp [hne])
      (fun h ↦ (h hir₀).elim)] at hcoeff
    change evalCoord (TauCeti.OreExtension.coeff ((g ir₀ : R) *
      TauCeti.OreExtension.monomial ir₀.2.1 (bB ir₀.1)) (p * q + ir₀.2.1)) = 0 at hcoeff
    rw [hg_val (g ir₀), coeff_centralPolyRatFuncOreAlgHom_mul_monomial, hmod, hdiv] at hcoeff
    simpa [evalCoord, bB.repr_self] using hcoeff
  have hspan : ⊤ ≤ Submodule.span Z (Set.range v) := fun w _ ↦ by
    induction w using TauCeti.OreExtension.induction_on with
    | zero => exact Submodule.zero_mem _
    | add m d w _ _ ih =>
      refine Submodule.add_mem _ ?_ (ih Submodule.mem_top)
      have hd_eq : TauCeti.OreExtension.monomial m d = ∑ i ∈ (bB.repr d).support,
          (TauCeti.OreExtension.monomial m ((bB.repr d i) • bB i) : R) := by
        rw [← map_sum]
        exact congrArg (TauCeti.OreExtension.monomial m)
          (by simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
            (bB.linearCombination_repr d).symm)
      rw [hd_eq]; refine Submodule.sum_mem _ fun i _ ↦ ?_
      let r : Fin p := ⟨m % p, Nat.mod_lt m hp_pos⟩
      rw [show TauCeti.OreExtension.monomial m ((bB.repr d i) • bB i) =
          eZ (Polynomial.monomial (m / p) (bB.repr d i)) • v (i, r) by
        change _ = (eZ (Polynomial.monomial (m / p) (bB.repr d i)) : R) * v (i, r)
        rw [hg_val, AlgEquiv.symm_apply_apply, centralPoly_monomial_mul_monomial, Nat.div_add_mod]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, r), rfl⟩)
  exact Module.Free.of_basis (Module.Basis.mk hlin hspan)

private noncomputable def euclidPolySeq (k : Type*) [Field k] : ℕ → k[X]
  | 0 => Polynomial.X
  | n + 1 =>
    let Q := Polynomial.X * (Finset.univ.prod fun i : Fin (n + 1) ↦ euclidPolySeq k i.1) + 1
    if h : 0 < Q.natDegree then (Polynomial.exists_irreducible_of_natDegree_pos h).choose
    else Polynomial.X
termination_by n => n
decreasing_by exact i.2

private theorem euclidPolySeq_spec {k : Type*} [Field k] (n : ℕ) :
    Irreducible (euclidPolySeq k n) ∧
      ∀ a < n, IsCoprime (euclidPolySeq k a) (euclidPolySeq k n) := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · rw [euclidPolySeq]
      exact ⟨Polynomial.irreducible_X, fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩
    · let G : k[X] := Finset.univ.prod fun i : Fin (m + 1) ↦ euclidPolySeq k i.1
      have hG_ne : G ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun a _ ↦ (ih a.1 a.2).1.ne_zero
      let Q : k[X] := Polynomial.X * G + 1
      have hQ_pos : 0 < Q.natDegree := by
        rw [Polynomial.natDegree_add_one, Polynomial.natDegree_X_mul hG_ne]; exact Nat.succ_pos _
      have heq : euclidPolySeq k (m + 1) =
          (Polynomial.exists_irreducible_of_natDegree_pos hQ_pos).choose := by
        rw [euclidPolySeq]; exact dite_eq_left hQ_pos
      have hirr : Irreducible (euclidPolySeq k (m + 1)) :=
        heq ▸ (Polynomial.exists_irreducible_of_natDegree_pos hQ_pos).choose_spec.1
      have hdvd : euclidPolySeq k (m + 1) ∣ Q :=
        heq ▸ (Polynomial.exists_irreducible_of_natDegree_pos hQ_pos).choose_spec.2
      refine ⟨hirr, fun a ha ↦ (Irreducible.coprime_iff_not_dvd (ih a ha).1).mpr fun hd ↦ ?_⟩
      exact (ih a ha).1.not_isUnit (isUnit_of_dvd_one ((dvd_add_right (dvd_mul_of_dvd_right
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ (⟨a, ha⟩ : Fin (m + 1)))) Polynomial.X)).mp
        (hd.trans hdvd)))

/-- Over any field `k` of prime characteristic `p > 0` and any division $k$-algebra `B`, the skew
rational Ore PID `ratFuncOre k B` has infinitely many isomorphism classes of simple right
modules. -/
theorem charP_hasInfinitelyManySimpleRightModules_ratFuncOre {k B : Type*} [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] [DivisionRing B] [Algebra k B] :
    HasInfinitelyManySimpleRightModules (ratFuncOre k B) := by
  classical
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  let R := ratFuncOre k B; let φ := centralPolyRatFuncOreAlgHom k B p
  have hφ_center : ∀ P : k[X], φ P ∈ Subalgebra.center k R := fun P ↦ by
    induction P using Polynomial.induction_on' with
    | add P Q ihP ihQ => rw [map_add]; exact (Subalgebra.center k R).add_mem ihP ihQ
    | monomial q c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      simp only [φ, centralPolyRatFuncOreAlgHom, Polynomial.aeval_C, Polynomial.aeval_X]
      exact (Subalgebra.center k R).mul_mem ((Subalgebra.center k R).algebraMap_mem c)
        ((Subalgebra.center k R).pow_mem (X_pow_char_mem_center_ratFuncOre p) q)
  let Pseq := euclidPolySeq k; let z : ℕ → R := fun n ↦ φ (Pseq n)
  have hz_not_right_inv : ∀ (n : ℕ) (g : R), z n * g ≠ 1 := fun n g hg ↦ by
    have hirr : Irreducible (Pseq n) := (euclidPolySeq_spec (k := k) n).1
    have hcoeff_z : TauCeti.OreExtension.coeff (z n) (p * (Pseq n).natDegree) ≠ 0 := by
      rw [← show z n * TauCeti.OreExtension.monomial (⟨0, hp_pos⟩ : Fin p).1
          (1 : SkewRatFunc k B) = z n by
          rw [TauCeti.OreExtension.monomial_zero_left, TauCeti.OreExtension.C_one, mul_one],
        coeff_centralPolyRatFuncOreAlgHom_mul_monomial]
      simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ hp_pos, Algebra.smul_def,
        mul_one, Polynomial.coeff_natDegree]
      exact (map_ne_zero_iff _ (algebraMap k (SkewRatFunc k B)).injective).mpr
        (Polynomial.leadingCoeff_ne_zero.mpr hirr.ne_zero)
    have hmul_deg := TauCeti.OreExtension.natDegree_mul
      (σ := AlgHom.id k (SkewRatFunc k B)) (δ := skewRatFuncDeriv k B) (p := z n) (q := g)
      (fun _ _ h ↦ h) (fun h0 ↦ hcoeff_z (by rw [h0, TauCeti.OreExtension.coeff_zero]))
      (fun h0 ↦ by rw [h0, mul_zero] at hg; exact zero_ne_one hg)
    rw [hg, TauCeti.OreExtension.natDegree_one] at hmul_deg
    have := TauCeti.OreExtension.le_natDegree_of_ne_zero hcoeff_z
    have := Nat.mul_pos hp_pos hirr.natDegree_pos; omega
  have hI_ne_top : ∀ n : ℕ, Ideal.span ({MulOpposite.op (z n)} : Set Rᵐᵒᵖ) ≠ ⊤ := fun n htop ↦ by
    obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp (htop ▸ Submodule.mem_top : (1 : Rᵐᵒᵖ) ∈ _)
    exact hz_not_right_inv n u.unop (congrArg MulOpposite.unop hu)
  choose Mop hMop using fun n : ℕ ↦ Ideal.exists_le_maximal _ (hI_ne_top n)
  let eOp : Rᵐᵒᵖ ≃ₗ[Rᵐᵒᵖ] R := (MulOpposite.opLinearEquiv Rᵐᵒᵖ).symm
  let M : ℕ → Submodule Rᵐᵒᵖ R := fun n ↦ Submodule.orderIsoMapComap eOp (Mop n)
  have hM_coatom : ∀ n : ℕ, IsCoatom (M n) := fun n ↦
    ((Submodule.orderIsoMapComap eOp).isCoatom_iff (Mop n)).mpr (Ideal.isMaximal_def.mp (hMop n).1)
  have hz_mem_M : ∀ n : ℕ, z n ∈ M n := fun n ↦
    ⟨MulOpposite.op (z n), (hMop n).2 (Ideal.subset_span (Set.mem_singleton _)), rfl⟩
  have h_ann : ∀ (n : ℕ) (x : R ⧸ M n), MulOpposite.op (z n) • x = 0 := fun n x ↦ by
    refine Submodule.Quotient.induction_on (M n) x fun r ↦ ?_
    change Submodule.Quotient.mk (r * φ (Pseq n)) = 0
    rw [Subalgebra.mem_center_iff.mp (hφ_center (Pseq n)) r, Submodule.Quotient.mk_eq_zero]
    exact (M n).smul_mem (MulOpposite.op r) (hz_mem_M n)
  refine hasInfinitelyManySimpleRightModules_of_seq M
    (fun n ↦ isSimpleModule_iff_isCoatom.mpr (hM_coatom n)) fun i j hij ↦ ⟨fun e ↦ ?_⟩
  have hcop : IsCoprime (Pseq i) (Pseq j) := by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    exacts [(euclidPolySeq_spec j).2 i hlt, (hij rfl).elim, ((euclidPolySeq_spec i).2 j hgt).symm]
  obtain ⟨a, b, hab⟩ := hcop
  have hbez : z i * φ a + z j * φ b = 1 := by
    rw [show z i * φ a + z j * φ b = φ (Pseq i * a + Pseq j * b) by simp [z, map_add, map_mul],
      mul_comm (Pseq i) a, mul_comm (Pseq j) b, hab, map_one]
  let x₀ : R ⧸ M i := Submodule.Quotient.mk 1
  have hzj_x₀ : MulOpposite.op (z j) • x₀ = 0 :=
    e.injective (by rw [map_zero, e.map_smul, h_ann j (e x₀)])
  have hx₀_zero : x₀ = 0 := by
    rw [← one_smul Rᵐᵒᵖ x₀, ← MulOpposite.op_one, ← hbez, MulOpposite.op_add, add_smul,
      MulOpposite.op_mul, MulOpposite.op_mul, mul_smul, mul_smul, h_ann i x₀, hzj_x₀,
      smul_zero, smul_zero, add_zero]
  apply (hM_coatom i).1; rw [eq_top_iff]; intro r _
  simpa using (M i).smul_mem (MulOpposite.op r) ((Submodule.Quotient.mk_eq_zero (M i)).mp hx₀_zero)

end SkewRatFuncOre


end WeylAlgebra
