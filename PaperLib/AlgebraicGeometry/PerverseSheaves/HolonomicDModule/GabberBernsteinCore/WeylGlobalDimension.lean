module

public import PaperLib.AlgebraicGeometry.HolonomicDModule.HolonomicSixFunctors
public import TauCeti.RingTheory.GlobalDimension
import PaperLib.Algebra.OreExtension.GlobalDimension
import PaperLib.Algebra.OreExtension.Opposite
import PaperLib.AlgebraicGeometry.DModules.BernsteinFiltration.Graded
import PaperLib.AlgebraicGeometry.DModules.GoodFiltration.Equivalence
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import TauCeti.Algebra.Homology.Ext.Presentation

/-!
# Global Dimension Bounds and Strict Filtered Free Presentations over the Weyl Algebra

Establishes $n \le \mathrm{gl.dim}(W_\sigma(K)) \le 2n$, $\mathrm{pd}(K[\sigma]) = n$, and strict
filtered free presentations under standard Lean axioms.

## Main definitions
- `PaperLib.WeylAlgebra.renameAlgHom`, `PaperLib.WeylAlgebra.renameAlgEquiv`,
  `PaperLib.WeylAlgebra.bernsteinShiftFiltration`, `PaperLib.WeylAlgebra.bernsteinFreeFiltration`.
## Main results
- `PaperLib.WeylAlgebra.globalDimension_le_two_mul_card`,
  `PaperLib.WeylAlgebra.projectiveDimension_mvPolynomial`,
  `PaperLib.WeylAlgebra.card_le_globalDimension`,
  `PaperLib.WeylAlgebra.exists_strict_filtered_free_presentation`.
## References
* J.-E. Björk, *Rings of Differential Operators*, North-Holland, 1979.
* J.-E. Roos, *Détermination de la dimension homologique globale des algèbres de Weyl*, 1972.
-/

public section

open WeylAlgebra CategoryTheory
open scoped DirectSum Polynomial

namespace PaperLib.WeylAlgebra

/-! ### 1. Renaming Equivalence and the `2n` Ore Global Dimension Upper Bound -/

section RenamingAndUpperBound

section Renaming

variable (k : Type*) {σ₁ σ₂ σ₃ : Type*} [CommSemiring k]

private theorem isWeylPair_rename {f : σ₁ → σ₂} (hf : Function.Injective f) :
    IsWeylPair (fun i ↦ X k (f i)) (fun i ↦ D k (f i)) :=
  ⟨fun i j ↦ X_mul_X (f i) (f j), fun i j ↦ D_mul_D (f i) (f j),
    fun _ _ hij ↦ D_mul_X_of_ne (hf.ne hij), fun i ↦ D_mul_X_self (f i)⟩

/-- Injective index maps induce $k$-algebra homomorphisms between Weyl algebras. -/
noncomputable def renameAlgHom (f : σ₁ → σ₂) (hf : Function.Injective f) :
    WeylAlgebra k σ₁ →ₐ[k] WeylAlgebra k σ₂ :=
  lift k ⟨(fun i ↦ X k (f i), fun i ↦ D k (f i)), isWeylPair_rename k hf⟩

/-- Evaluation of `renameAlgHom` on `X k i`. -/
@[simp, grind =] theorem renameAlgHom_X (f : σ₁ → σ₂) (hf : Function.Injective f) (i : σ₁) :
    renameAlgHom k f hf (X k i) = X k (f i) := lift_X _ i

/-- Evaluation of `renameAlgHom` on `D k i`. -/
@[simp, grind =] theorem renameAlgHom_D (f : σ₁ → σ₂) (hf : Function.Injective f) (i : σ₁) :
    renameAlgHom k f hf (D k i) = D k (f i) := lift_D _ i

/-- A bijection `e : σ₁ ≃ σ₂` induces a $k$-algebra isomorphism of Weyl algebras. -/
noncomputable def renameAlgEquiv (e : σ₁ ≃ σ₂) : WeylAlgebra k σ₁ ≃ₐ[k] WeylAlgebra k σ₂ :=
  AlgEquiv.ofAlgHom (renameAlgHom k e e.injective) (renameAlgHom k e.symm e.symm.injective)
    (algHom_ext (fun _ ↦ by simp) (fun _ ↦ by simp))
    (algHom_ext (fun _ ↦ by simp) (fun _ ↦ by simp))

/-- Definitional expansion of `WeylAlgebra.renameAlgEquiv`. -/
theorem renameAlgEquiv_def (e : σ₁ ≃ σ₂) :
    (renameAlgEquiv k e).toAlgHom = renameAlgHom k e e.injective := by
  ext i <;> simp [renameAlgEquiv]

/-- Evaluation of `renameAlgEquiv` on `X k i`. -/
@[simp, grind =] theorem renameAlgEquiv_X (e : σ₁ ≃ σ₂) (i : σ₁) :
    renameAlgEquiv k e (X k i) = X k (e i) := lift_X _ i

/-- Evaluation of `renameAlgEquiv` on `D k i`. -/
@[simp, grind =] theorem renameAlgEquiv_D (e : σ₁ ≃ σ₂) (i : σ₁) :
    renameAlgEquiv k e (D k i) = D k (e i) := lift_D _ i

/-- Evaluation of `(renameAlgEquiv k e).symm` on `X k j`. -/
@[grind =] theorem renameAlgEquiv_symm_X (e : σ₁ ≃ σ₂) (j : σ₂) :
    (renameAlgEquiv k e).symm (X k j) = X k (e.symm j) := lift_X _ j

/-- Evaluation of `(renameAlgEquiv k e).symm` on `D k j`. -/
@[grind =] theorem renameAlgEquiv_symm_D (e : σ₁ ≃ σ₂) (j : σ₂) :
    (renameAlgEquiv k e).symm (D k j) = D k (e.symm j) := lift_D _ j

/-- `renameAlgEquiv` on `Equiv.refl` is `AlgEquiv.refl`. -/
@[simp] theorem renameAlgEquiv_refl :
    renameAlgEquiv k (Equiv.refl σ₁) = AlgEquiv.refl :=
  algEquiv_ext (fun _ ↦ by simp) (fun _ ↦ by simp)

/-- `renameAlgEquiv` respects symmetry of equivalences. -/
@[simp] theorem renameAlgEquiv_symm (e : σ₁ ≃ σ₂) :
    (renameAlgEquiv k e).symm = renameAlgEquiv k e.symm :=
  algEquiv_ext (fun _ ↦ by rw [renameAlgEquiv_symm_X, renameAlgEquiv_X])
    (fun _ ↦ by rw [renameAlgEquiv_symm_D, renameAlgEquiv_D])

/-- `renameAlgEquiv` respects composition of equivalences. -/
theorem renameAlgEquiv_trans (e₁ : σ₁ ≃ σ₂) (e₂ : σ₂ ≃ σ₃) :
    (renameAlgEquiv k e₁).trans (renameAlgEquiv k e₂) = renameAlgEquiv k (e₁.trans e₂) :=
  algEquiv_ext (fun _ ↦ by simp) (fun _ ↦ by simp)

end Renaming

section GlobalDimensionTransfer

universe v u₁ u₂

private theorem globalDimension_le_of_ringEquiv {A : Type u₁} {B : Type u₂} [Ring A] [Ring B]
    [Small.{v} A] [Small.{v} B] (e : A ≃+* B) :
    TauCeti.globalDimension.{v} A ≤ TauCeti.globalDimension.{v} B := by
  refine (TauCeti.globalDimension_le_iff.{v} A (TauCeti.globalDimension.{v} B)).mpr fun M ↦ ?_
  let _ : Module B M := Module.compHom (M : Type v) e.symm.toRingHom
  let N : ModuleCat.{v} B := ModuleCat.of B M
  let _ : RingHomInvPair (e.symm : B →+* A) (e : A →+* B) := RingHomInvPair.of_ringEquiv e.symm
  let _ : RingHomInvPair (e : A →+* B) (e.symm : B →+* A) := RingHomInvPair.of_ringEquiv e
  let e' : N ≃ₛₗ[RingHomClass.toRingHom e.symm] M :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [← ModuleCat.projectiveDimension_eq_of_semiLinearEquiv.{v, v} e.symm e']
  exact ModuleCat.projectiveDimension_le_globalDimension N

/-- Left global dimension is invariant under arbitrary ring isomorphisms. -/
theorem globalDimension_eq_of_ringEquiv {A : Type u₁} {B : Type u₂} [Ring A] [Ring B]
    [Small.{v} A] [Small.{v} B] (e : A ≃+* B) :
    TauCeti.globalDimension.{v} A = TauCeti.globalDimension.{v} B :=
  le_antisymm (globalDimension_le_of_ringEquiv e) (globalDimension_le_of_ringEquiv e.symm)

/-- Left global dimension is invariant under arbitrary $k$-algebra isomorphisms. -/
theorem globalDimension_eq_of_algEquiv {k : Type*} {A : Type u₁} {B : Type u₂}
    [CommSemiring k] [Ring A] [Ring B] [Algebra k A] [Algebra k B] [Small.{v} A] [Small.{v} B]
    (e : A ≃ₐ[k] B) : TauCeti.globalDimension.{v} A = TauCeti.globalDimension.{v} B :=
  globalDimension_eq_of_ringEquiv e.toRingEquiv

end GlobalDimensionTransfer

section UpperBound

universe v u

private noncomputable def polyDerivSigma (k A : Type*) [CommSemiring k] [Semiring A]
    [Algebra k A] : TauCeti.SigmaDerivation (AlgHom.id k A[X]) where
  toFun := Polynomial.derivative
  map_add' := map_add Polynomial.derivative
  map_smul' _ p := by simp [Algebra.smul_def, Polynomial.algebraMap_apply]
  map_one' := Polynomial.derivative_one
  leibniz' p q := by dsimp; rw [Polynomial.derivative_mul, add_comm]

private theorem commute_castSucc_X_last (k : Type*) [CommRing k] (n : ℕ)
    (a : WeylAlgebra k (Fin n)) :
    Commute (renameAlgHom k Fin.castSucc (Fin.castSucc_injective n) a) (X k (Fin.last n)) := by
  induction a using induction_on with
  | halg r => rw [AlgHom.commutes]; exact Algebra.commutes r _
  | hX _ => rw [renameAlgHom_X]; exact commute_X _ _
  | hD i => rw [renameAlgHom_D]; exact commute_D_X_of_ne (Fin.castSucc_lt_last i).ne
  | hadd _ _ h₁ h₂ => rw [map_add]; exact h₁.add_left h₂
  | hmul _ _ h₁ h₂ => rw [map_mul]; exact h₁.mul_left h₂

private theorem commute_castSucc_D_last (k : Type*) [CommRing k] (n : ℕ)
    (a : WeylAlgebra k (Fin n)) :
    Commute (renameAlgHom k Fin.castSucc (Fin.castSucc_injective n) a) (D k (Fin.last n)) := by
  induction a using induction_on with
  | halg r => rw [AlgHom.commutes]; exact Algebra.commutes r _
  | hX i => rw [renameAlgHom_X]; exact (commute_D_X_of_ne (Fin.castSucc_lt_last i).ne').symm
  | hD _ => rw [renameAlgHom_D]; exact commute_D _ _
  | hadd _ _ h₁ h₂ => rw [map_add]; exact h₁.add_left h₂
  | hmul _ _ h₁ h₂ => rw [map_mul]; exact h₁.mul_left h₂

private noncomputable def polyFinSuccAlgHom (k : Type*) [CommRing k] (n : ℕ) :
    (WeylAlgebra k (Fin n))[X] →ₐ[k] WeylAlgebra k (Fin (n + 1)) :=
  (TauCeti.OreExtension.liftAlgHom (σ := AlgHom.id k (WeylAlgebra k (Fin n))) (δ := 0)
    (renameAlgHom k Fin.castSucc (Fin.castSucc_injective n)) (X k (Fin.last n)) fun a ↦ by
      rw [AlgHom.id_apply]
      change X k (Fin.last n) * renameAlgHom k Fin.castSucc (Fin.castSucc_injective n) a =
        renameAlgHom k Fin.castSucc (Fin.castSucc_injective n) a * X k (Fin.last n) +
        renameAlgHom k Fin.castSucc (Fin.castSucc_injective n) 0
      rw [map_zero, add_zero]; exact (commute_castSucc_X_last k n a).symm.eq).comp
    (TauCeti.OreExtension.polynomialAlgEquiv
      (k := k) (R := WeylAlgebra k (Fin n))).symm.toAlgHom

private noncomputable def finSuccOreAlgEquiv (k : Type*) [CommRing k] (n : ℕ) :
    TauCeti.OreExtension (AlgHom.id k (WeylAlgebra k (Fin n))[X])
      (polyDerivSigma k (WeylAlgebra k (Fin n))) ≃ₐ[k] WeylAlgebra k (Fin (n + 1)) :=
  let fPoly := polyFinSuccAlgHom k n
  have hfC : ∀ a : WeylAlgebra k (Fin n), fPoly (Polynomial.C a) =
      renameAlgHom k Fin.castSucc (Fin.castSucc_injective n) a :=
    fun a ↦ by simp [fPoly, polyFinSuccAlgHom]
  have hfX : fPoly Polynomial.X = X k (Fin.last n) := by simp [fPoly, polyFinSuccAlgHom]
  have hrel : ∀ p : (WeylAlgebra k (Fin n))[X], D k (Fin.last n) * fPoly p =
      fPoly (AlgHom.id k _ p) * D k (Fin.last n) + fPoly (polyDerivSigma k _ p) := fun p ↦ by
    dsimp only [AlgHom.id_apply]; change _ = _ + fPoly (Polynomial.derivative p)
    induction p using Polynomial.induction_on' with
    | add _ _ hp hq =>
      rw [map_add, Polynomial.derivative_add, map_add, mul_add, add_mul, hp, hq]; abel
    | monomial m a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, hfC, map_pow, hfX,
        Polynomial.derivative_C_mul_X_pow, Polynomial.C_mul_X_pow_eq_monomial,
        ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, hfC, map_pow, hfX, ← mul_assoc,
        ← (commute_castSucc_D_last k n a).eq, mul_assoc, D_mul_X_pow_self, mul_add, ← mul_assoc,
        mul_smul_comm, ← smul_mul_assoc, ← map_nsmul, nsmul_eq_mul, (Nat.cast_commute m a).eq]
  let fwd := TauCeti.OreExtension.liftAlgHom fPoly (D k (Fin.last n)) hrel
  let xB : Fin (n + 1) → TauCeti.OreExtension (AlgHom.id k (WeylAlgebra k (Fin n))[X])
      (polyDerivSigma k (WeylAlgebra k (Fin n))) :=
    Fin.lastCases (TauCeti.OreExtension.C Polynomial.X)
      fun i ↦ TauCeti.OreExtension.C (Polynomial.C (X k i))
  let dB : Fin (n + 1) → TauCeti.OreExtension (AlgHom.id k (WeylAlgebra k (Fin n))[X])
      (polyDerivSigma k (WeylAlgebra k (Fin n))) :=
    Fin.lastCases TauCeti.OreExtension.X fun i ↦ TauCeti.OreExtension.C (Polynomial.C (D k i))
  have hXC : ∀ a : WeylAlgebra k (Fin n), (TauCeti.OreExtension.X : TauCeti.OreExtension
        (AlgHom.id k (WeylAlgebra k (Fin n))[X]) (polyDerivSigma k (WeylAlgebra k (Fin n)))) *
        TauCeti.OreExtension.C (Polynomial.C a) =
        TauCeti.OreExtension.C (Polynomial.C a) * TauCeti.OreExtension.X := fun a ↦ by
    rw [TauCeti.OreExtension.X_mul_C_id]
    change _ + TauCeti.OreExtension.C (Polynomial.derivative (Polynomial.C a)) = _
    rw [Polynomial.derivative_C, map_zero, add_zero]
  let bwd := lift k ⟨(xB, dB), ⟨
    Fin.lastCases (Fin.lastCases rfl fun i ↦ by
      dsimp only [xB]; rw [Fin.lastCases_last, Fin.lastCases_castSucc,
        ← TauCeti.OreExtension.C_mul, ← TauCeti.OreExtension.C_mul, Polynomial.X_mul_C])
      (fun i ↦ Fin.lastCases (by
        dsimp only [xB]; rw [Fin.lastCases_last, Fin.lastCases_castSucc,
          ← TauCeti.OreExtension.C_mul, ← TauCeti.OreExtension.C_mul, Polynomial.X_mul_C])
        fun j ↦ by
          dsimp only [xB]; rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc,
            ← TauCeti.OreExtension.C_mul, ← TauCeti.OreExtension.C_mul, ← Polynomial.C_mul,
            ← Polynomial.C_mul, X_mul_X]),
    Fin.lastCases (Fin.lastCases rfl fun i ↦ by
      dsimp only [dB]; rw [Fin.lastCases_last, Fin.lastCases_castSucc]; exact hXC (D k i))
      (fun i ↦ Fin.lastCases (by
        dsimp only [dB]; rw [Fin.lastCases_last, Fin.lastCases_castSucc]; exact (hXC (D k i)).symm)
        fun j ↦ by
          dsimp only [dB]; rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc,
            ← TauCeti.OreExtension.C_mul, ← TauCeti.OreExtension.C_mul, ← Polynomial.C_mul,
            ← Polynomial.C_mul, D_mul_D]),
    fun i j hij ↦ by
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl <;>
        rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
      · dsimp only [xB, dB]; rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc,
          ← TauCeti.OreExtension.C_mul, ← TauCeti.OreExtension.C_mul, ← Polynomial.C_mul,
          ← Polynomial.C_mul, D_mul_X_of_ne (fun h ↦ hij (congrArg Fin.castSucc h))]
      · dsimp only [xB, dB]; rw [Fin.lastCases_last, Fin.lastCases_castSucc,
          ← TauCeti.OreExtension.C_mul, ← TauCeti.OreExtension.C_mul, Polynomial.X_mul_C]
      · dsimp only [xB, dB]; rw [Fin.lastCases_last, Fin.lastCases_castSucc]; exact hXC (X k j)
      · exact (hij rfl).elim,
    Fin.lastCases (by
      dsimp only [xB, dB]; rw [Fin.lastCases_last, Fin.lastCases_last,
        TauCeti.OreExtension.X_mul_C_id]
      change _ + TauCeti.OreExtension.C (Polynomial.derivative Polynomial.X) = _
      rw [Polynomial.derivative_X, TauCeti.OreExtension.C_one])
      fun i ↦ by dsimp only [xB, dB]; rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc,
        ← TauCeti.OreExtension.C_mul, ← TauCeti.OreExtension.C_mul, ← Polynomial.C_mul,
        ← Polynomial.C_mul, D_mul_X_self, Polynomial.C_add, Polynomial.C_1,
        ← TauCeti.OreExtension.CAlgHom_eq_C, map_add, map_one,
        TauCeti.OreExtension.CAlgHom_eq_C]⟩⟩
  AlgEquiv.ofAlgHom fwd bwd
    (algHom_ext (Fin.lastCases (by simp [fwd, bwd, xB, hfX]) (fun i ↦ by simp [fwd, bwd, xB, hfC]))
      (Fin.lastCases (by simp [fwd, bwd, dB]) (fun i ↦ by simp [fwd, bwd, dB, hfC])))
    (TauCeti.OreExtension.algHom_ext (fun p ↦ by
        have hcomp : ((bwd.comp fwd).comp TauCeti.OreExtension.CAlgHom :
            (WeylAlgebra k (Fin n))[X] →ₐ[k] _) = TauCeti.OreExtension.CAlgHom := by
          apply Polynomial.algHom_ext'
          · exact algHom_ext
              (fun _ ↦ by simp [fwd, bwd, hfC, xB, TauCeti.OreExtension.CAlgHom_eq_C])
              (fun _ ↦ by simp [fwd, bwd, hfC, dB, TauCeti.OreExtension.CAlgHom_eq_C])
          · simp [fwd, bwd, hfX, xB, TauCeti.OreExtension.CAlgHom_eq_C]
        simpa [TauCeti.OreExtension.CAlgHom_eq_C] using AlgHom.congr_fun hcomp p)
      (by simp [fwd, bwd, dB]))

private theorem globalDimension_fin_le_two_mul (K : Type u) [Field K] (n : ℕ) :
    TauCeti.globalDimension.{u} (WeylAlgebra K (Fin n)) ≤ ((2 * n : ℕ) : WithBot ℕ∞) := by
  induction n with
  | zero =>
    rw [globalDimension_eq_of_algEquiv (isEmptyAlgEquiv K (Fin 0)).symm,
      TauCeti.globalDimension_eq_zero_of_isSemisimpleRing.{u} K]; simp
  | succ n ih =>
    have h1 : TauCeti.globalDimension.{u} (WeylAlgebra K (Fin n))[X] ≤
        TauCeti.globalDimension.{u} (WeylAlgebra K (Fin n)) + 1 := by
      rw [globalDimension_eq_of_algEquiv.{u}
        (TauCeti.OreExtension.polynomialAlgEquiv (k := K) (R := WeylAlgebra K (Fin n))).symm]
      exact PaperLib.OreExtension.globalDimension_le_add_one.{u}
        (σ := AlgHom.id K (WeylAlgebra K (Fin n))) Function.bijective_id 0
    have h2 : TauCeti.globalDimension.{u} (WeylAlgebra K (Fin (n + 1))) ≤
        TauCeti.globalDimension.{u} (WeylAlgebra K (Fin n))[X] + 1 := by
      rw [globalDimension_eq_of_algEquiv.{u}
        (B := TauCeti.OreExtension (AlgHom.id K (WeylAlgebra K (Fin n))[X])
          (polyDerivSigma K (WeylAlgebra K (Fin n)))) (finSuccOreAlgEquiv K n).symm]
      exact PaperLib.OreExtension.globalDimension_le_add_one.{u}
        (σ := AlgHom.id K (WeylAlgebra K (Fin n))[X]) Function.bijective_id
        (polyDerivSigma K (WeylAlgebra K (Fin n)))
    calc TauCeti.globalDimension.{u} (WeylAlgebra K (Fin (n + 1)))
        ≤ TauCeti.globalDimension.{u} (WeylAlgebra K (Fin n))[X] + 1 := h2
      _ ≤ (TauCeti.globalDimension.{u} (WeylAlgebra K (Fin n)) + 1) + 1 := by gcongr
      _ ≤ (((2 * n : ℕ) : WithBot ℕ∞) + 1) + 1 := by gcongr
      _ = ((2 * (n + 1) : ℕ) : WithBot ℕ∞) := by rw [add_assoc]; norm_cast

/-- **Ore upper bound for Weyl algebras**: over any field $K$ and finite index type $\sigma$,
`globalDimension (WeylAlgebra K σ) ≤ 2 * Fintype.card σ`. -/
theorem globalDimension_le_two_mul_card (K : Type u) (σ : Type*) [Field K] [Fintype σ]
    [Small.{v} (WeylAlgebra K σ)] :
    TauCeti.globalDimension.{v} (WeylAlgebra K σ) ≤ ((2 * Fintype.card σ : ℕ) : WithBot ℕ∞) := by
  let e := renameAlgEquiv K (Fintype.equivFin σ)
  have _ : Small.{u} (WeylAlgebra K σ) := small_map e.toEquiv
  rw [TauCeti.globalDimension_eq_globalDimension.{v, u} (WeylAlgebra K σ),
    globalDimension_eq_of_algEquiv.{u} e]
  exact globalDimension_fin_le_two_mul K (Fintype.card σ)

/-- Every module over `WeylAlgebra K σ` has projective dimension at most `2 * Fintype.card σ`. -/
theorem module_hasProjectiveDimensionLE_two_mul_card (K : Type u) (σ : Type*) [Field K] [Fintype σ]
    [Small.{v} (WeylAlgebra K σ)] (M : ModuleCat.{v} (WeylAlgebra K σ)) :
    HasProjectiveDimensionLE M (2 * Fintype.card σ) :=
  (TauCeti.globalDimension_le_iff_hasProjectiveDimensionLE (WeylAlgebra K σ)
    (2 * Fintype.card σ)).mp (globalDimension_le_two_mul_card K σ) M

/-- **Opposite-ring Ore upper bound**:
`globalDimension (WeylAlgebra K σ)ᵐᵒᵖ ≤ 2 * Fintype.card σ`. -/
theorem globalDimension_mulOpposite_le_two_mul_card (K : Type u) (σ : Type*) [Field K] [Fintype σ]
    [Small.{v} (WeylAlgebra K σ)] : TauCeti.globalDimension.{v} (WeylAlgebra K σ)ᵐᵒᵖ ≤
      ((2 * Fintype.card σ : ℕ) : WithBot ℕ∞) := by
  have _ : Small.{v} (WeylAlgebra K σ)ᵐᵒᵖ := small_map MulOpposite.opEquiv.symm
  rw [globalDimension_eq_of_algEquiv.{v} (transposeAlgEquiv K σ).symm]
  exact globalDimension_le_two_mul_card K σ

end UpperBound

end RenamingAndUpperBound

/-! ### 2. Inductive Koszul Quotient `Ext` Calculation and Lower Bound `|σ| ≤ gl.dim(W_σ(K))` -/

section KoszulLowerBound

universe v u w

section PBWQuotients

private theorem pbwBasis_sum_repr {K σ : Type*} [Field K] [CharZero K] (w : WeylAlgebra K σ) :
    w = ∑ p ∈ ((pbwBasis K σ).repr w).support, (pbwBasis K σ).repr w p • pbwBasis K σ p :=
  ((pbwBasis K σ).linearCombination_repr w).symm.trans (Finsupp.linearCombination_apply _ _)

private theorem pbwBasis_mul_D_sum {K σ : Type*} [Field K] [CharZero K]
    (w : WeylAlgebra K σ) (s : σ) : w * D K s = ∑ p ∈ ((pbwBasis K σ).repr w).support,
      (pbwBasis K σ).repr w p • pbwBasis K σ (p.1, p.2 + Finsupp.single s 1) := by
  conv_lhs => rw [pbwBasis_sum_repr w]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [smul_mul_assoc, pbwBasis_apply, pbwBasis_apply, mul_assoc, ← DMonomial_single_one K s,
    ← DMonomial_add]

private theorem repr_pbwBasis_mul_D {K σ : Type*} [Field K] [CharZero K]
    (w : WeylAlgebra K σ) (s : σ) (α β : σ →₀ ℕ) :
    (pbwBasis K σ).repr (w * D K s) (α, β + Finsupp.single s 1) =
      (pbwBasis K σ).repr w (α, β) := by
  classical
  rw [pbwBasis_mul_D_sum, map_sum]
  change Finsupp.applyAddHom (α, β + Finsupp.single s 1) (∑ p ∈ _, _) = _
  rw [map_sum]
  simp only [Finsupp.applyAddHom_apply, map_smul, Finsupp.coe_smul, Pi.smul_apply,
    Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    show ∀ p : (σ →₀ ℕ) × (σ →₀ ℕ),
      (p.1, p.2 + Finsupp.single s 1) = (α, β + Finsupp.single s 1) ↔ p = (α, β) from
      fun p ↦ by simp [Prod.ext_iff], Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · exact (Finsupp.notMem_support_iff.mp hmem).symm

private noncomputable def leftDiffIdeal (K : Type u) {σ : Type w} [Field K] {n : ℕ}
    (b : Fin n ≃ σ) (k : ℕ) : Submodule (WeylAlgebra K σ) (WeylAlgebra K σ) :=
  Submodule.span (WeylAlgebra K σ) {w | ∃ i : Fin n, (i : ℕ) < k ∧ w = D K (b i)}

private theorem leftDiffIdeal_zero (K : Type u) {σ : Type w} [Field K] {n : ℕ} (b : Fin n ≃ σ) :
    leftDiffIdeal K b 0 = ⊥ := by
  rw [leftDiffIdeal, show {w : WeylAlgebra K σ | ∃ i : Fin n, (i : ℕ) < 0 ∧ w = D K (b i)} = ∅
    from by ext w; simp, Submodule.span_empty]

private theorem leftDiffIdeal_mono (K : Type u) {σ : Type w} [Field K] {n : ℕ} (b : Fin n ≃ σ)
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : leftDiffIdeal K b k₁ ≤ leftDiffIdeal K b k₂ :=
  Submodule.span_mono fun _ ⟨i, hi, hw⟩ ↦ ⟨i, hi.trans_le h, hw⟩

private theorem leftDiffIdeal_succ (K : Type u) {σ : Type w} [Field K] {n : ℕ} (b : Fin n ≃ σ)
    {k : ℕ} (hk : k < n) : leftDiffIdeal K b (k + 1) =
      leftDiffIdeal K b k ⊔ Submodule.span (WeylAlgebra K σ) {D K (b ⟨k, hk⟩)} := by
  rw [leftDiffIdeal, leftDiffIdeal, ← Submodule.span_union]; congr 1; ext w
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun ⟨i, hi, hw⟩ ↦ ?_, ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | hik
    · exact Or.inl ⟨i, hik, hw⟩
    · exact Or.inr (hw.trans (by congr 2; exact Fin.ext hik))
  · rintro (⟨i, hi, rfl⟩ | rfl)
    · exact ⟨i, hi.trans (Nat.lt_succ_self k), rfl⟩
    · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, rfl⟩

private noncomputable def pbwVanish (K : Type u) {σ : Type w} [Field K] [CharZero K] {n : ℕ}
    (b : Fin n ≃ σ) (k : ℕ) : Submodule K (WeylAlgebra K σ) where
  carrier := {w | ∀ α β : σ →₀ ℕ,
    (∀ i : Fin n, (i : ℕ) < k → β (b i) = 0) → (pbwBasis K σ).repr w (α, β) = 0}
  zero_mem' α β _ := by simp
  add_mem' ha hb α β h := by rw [map_add, Finsupp.add_apply, ha α β h, hb α β h, add_zero]
  smul_mem' c w hw α β h := by rw [map_smul, Finsupp.smul_apply, hw α β h, smul_zero]

private theorem mul_D_mem_pbwVanish (K : Type u) {σ : Type w} [Field K] [CharZero K] {n : ℕ}
    (b : Fin n ≃ σ) (k : ℕ) (u : WeylAlgebra K σ) (i : Fin n) (hi : (i : ℕ) < k) :
    u * D K (b i) ∈ pbwVanish K b k := by
  classical
  intro α β hβ; rw [pbwBasis_mul_D_sum, map_sum]
  change Finsupp.applyAddHom (α, β) (∑ p ∈ _, _) = 0; rw [map_sum]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [Finsupp.applyAddHom_apply, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
    Finsupp.single_apply]; split_ifs with heq
  · have hbi : ((p.2 + Finsupp.single (b i) (1 : ℕ)) : σ →₀ ℕ) (b i) = β (b i) :=
      congrArg (fun q : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ q.2 (b i)) heq
    rw [Finsupp.add_apply, Finsupp.single_eq_same, hβ i hi] at hbi; omega
  · simp

private theorem mem_leftDiffIdeal_iff_pbw (K : Type u) {σ : Type w} [Field K] [CharZero K]
    {n : ℕ} (b : Fin n ≃ σ) (k : ℕ) (w : WeylAlgebra K σ) :
    w ∈ leftDiffIdeal K b k ↔ w ∈ pbwVanish K b k := by
  classical
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · obtain ⟨c, hc, rfl⟩ := Submodule.mem_span_set.mp hw; refine Submodule.sum_mem _ fun g hg ↦ ?_
    obtain ⟨i, hi, rfl⟩ := hc hg; exact mul_D_mem_pbwVanish K b k (c (D K (b i))) i hi
  · rw [pbwBasis_sum_repr w]; refine Submodule.sum_mem _ fun p hp ↦ ?_
    have hp0 : (pbwBasis K σ).repr w p ≠ 0 := Finsupp.mem_support_iff.mp hp
    obtain ⟨i, hi, hpi⟩ : ∃ i : Fin n, (i : ℕ) < k ∧ p.2 (b i) ≠ 0 := by
      by_contra hall; push Not at hall; exact hp0 (hw p.1 p.2 hall)
    have hadd : (p.2 - Finsupp.single (b i) 1) + Finsupp.single (b i) 1 = p.2 := by
      ext s; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with hs <;> [subst hs; skip] <;> omega
    rw [show pbwBasis K σ p = (XMonomial K p.1 * DMonomial K (p.2 - Finsupp.single (b i) 1)) *
      D K (b i) from by rw [pbwBasis_apply, mul_assoc, ← DMonomial_single_one K (b i),
        ← DMonomial_add, hadd], Algebra.smul_def, ← mul_assoc, ← smul_eq_mul]
    exact (leftDiffIdeal K b k).smul_mem _ (Submodule.subset_span ⟨i, hi, rfl⟩)

private theorem one_notMem_leftDiffIdeal (K : Type u) {σ : Type w} [Field K] [CharZero K]
    {n : ℕ} (b : Fin n ≃ σ) (k : ℕ) : (1 : WeylAlgebra K σ) ∉ leftDiffIdeal K b k := by
  intro h; have h' := (mem_leftDiffIdeal_iff_pbw K b k 1).mp h 0 0 (fun _ _ ↦ rfl)
  rw [show (1 : WeylAlgebra K σ) = pbwBasis K σ (0, 0) from by
    rw [pbwBasis_apply, XMonomial_zero, DMonomial_zero, mul_one], Module.Basis.repr_self,
    Finsupp.single_eq_same] at h'; exact one_ne_zero h'

private theorem mul_D_mem_leftDiffIdeal (K : Type u) {σ : Type w} [Field K] {n : ℕ}
    (b : Fin n ≃ σ) {k : ℕ} (m : Fin n) {w : WeylAlgebra K σ} (hw : w ∈ leftDiffIdeal K b k) :
    w * D K (b m) ∈ leftDiffIdeal K b k := by
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [add_mul]; exact add_mem ha hb)
    (fun a _ _ ha ↦ by rw [smul_eq_mul, mul_assoc]; exact (leftDiffIdeal K b k).smul_mem a ha) hw
  rintro _ ⟨i, hi, rfl⟩; rw [D_mul_D]
  exact (leftDiffIdeal K b k).smul_mem (D K (b m)) (Submodule.subset_span ⟨i, hi, rfl⟩)

private noncomputable def rightMulQuot (K : Type u) {σ : Type w} [Field K] {n : ℕ}
    (b : Fin n ≃ σ) (k : ℕ) (m : Fin n) : (WeylAlgebra K σ ⧸ leftDiffIdeal K b k) →ₗ[
      WeylAlgebra K σ] (WeylAlgebra K σ ⧸ leftDiffIdeal K b k) :=
  Submodule.mapQ (leftDiffIdeal K b k) (leftDiffIdeal K b k)
    (LinearMap.mulRight (WeylAlgebra K σ) (D K (b m))) fun _ hw ↦ mul_D_mem_leftDiffIdeal K b m hw

private theorem rightMulQuot_mk (K : Type u) {σ : Type w} [Field K] {n : ℕ}
    (b : Fin n ≃ σ) (k : ℕ) (m : Fin n) (w : WeylAlgebra K σ) : rightMulQuot K b k m
      (Submodule.Quotient.mk w) = Submodule.Quotient.mk (w * D K (b m)) := rfl

private theorem rightMulQuot_injective (K : Type u) {σ : Type w} [Field K] [CharZero K]
    {n : ℕ} (b : Fin n ≃ σ) {k : ℕ} (hk : k < n) :
    Function.Injective (rightMulQuot K b k ⟨k, hk⟩) := by
  refine (injective_iff_map_eq_zero _).mpr fun q hq ↦ ?_
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [rightMulQuot_mk, Submodule.Quotient.mk_eq_zero, mem_leftDiffIdeal_iff_pbw] at hq
  rw [Submodule.Quotient.mk_eq_zero, mem_leftDiffIdeal_iff_pbw]; intro α β hβ
  rw [← repr_pbwBasis_mul_D w (b ⟨k, hk⟩) α β]; refine hq α _ fun i hi ↦ ?_
  have hne : b i ≠ b ⟨k, hk⟩ := b.injective.ne fun h ↦ by
    have : (i : ℕ) = k := congrArg Fin.val h; omega
  simp [Finsupp.add_apply, hne, hβ i hi]

private noncomputable def koszulStepF (K : Type u) {σ : Type w} [Field K] {n : ℕ}
    (b : Fin n ≃ σ) {k : ℕ} (hk : k < n) :
    ModuleCat.of (WeylAlgebra K σ) (WeylAlgebra K σ ⧸ leftDiffIdeal K b k) ⟶
      ModuleCat.of (WeylAlgebra K σ) (WeylAlgebra K σ ⧸ leftDiffIdeal K b k) :=
  ModuleCat.ofHom (rightMulQuot K b k ⟨k, hk⟩)

private noncomputable def koszulStepG (K : Type u) {σ : Type w} [Field K] {n : ℕ}
    (b : Fin n ≃ σ) {k : ℕ} (_hk : k < n) :
    ModuleCat.of (WeylAlgebra K σ) (WeylAlgebra K σ ⧸ leftDiffIdeal K b k) ⟶
      ModuleCat.of (WeylAlgebra K σ) (WeylAlgebra K σ ⧸ leftDiffIdeal K b (k + 1)) :=
  ModuleCat.ofHom (Submodule.factor (leftDiffIdeal_mono K b (Nat.le_succ k)))

private noncomputable def koszulStepShortComplex (K : Type u) {σ : Type w} [Field K]
    {n : ℕ} (b : Fin n ≃ σ) {k : ℕ} (hk : k < n) :
    ShortComplex (ModuleCat.{max u w} (WeylAlgebra K σ)) where
  X₁ := ModuleCat.of (WeylAlgebra K σ) (WeylAlgebra K σ ⧸ leftDiffIdeal K b k)
  X₂ := ModuleCat.of (WeylAlgebra K σ) (WeylAlgebra K σ ⧸ leftDiffIdeal K b k)
  X₃ := ModuleCat.of (WeylAlgebra K σ) (WeylAlgebra K σ ⧸ leftDiffIdeal K b (k + 1))
  f := koszulStepF K b hk; g := koszulStepG K b hk
  zero := ModuleCat.hom_ext (LinearMap.ext fun q ↦ by
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change (leftDiffIdeal K b (k + 1)).mkQ (w * D K (b ⟨k, hk⟩)) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact (leftDiffIdeal K b (k + 1)).smul_mem w
      (Submodule.subset_span ⟨⟨k, hk⟩, Nat.lt_succ_self k, rfl⟩))

private theorem koszulStepShortExact (K : Type u) {σ : Type w} [Field K] [CharZero K]
    {n : ℕ} (b : Fin n ≃ σ) {k : ℕ} (hk : k < n) :
    (koszulStepShortComplex K b hk).ShortExact := by
  refine ModuleCat.shortComplex_shortExact (koszulStepShortComplex K b hk) ?_ ?_ ?_
  · intro q; obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine ⟨fun hy ↦ ?_, fun ⟨q', hq'⟩ ↦
      hq' ▸ CategoryTheory.ShortComplex.moduleCat_zero_apply _ q'⟩
    change (leftDiffIdeal K b (k + 1)).mkQ y = 0 at hy
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      leftDiffIdeal_succ K b hk, Submodule.mem_sup] at hy
    rcases hy with ⟨y₁, hy₁, y₂, hy₂, hy_eq⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy₂
    refine ⟨(leftDiffIdeal K b k).mkQ c, ?_⟩
    rw [← Submodule.Quotient.mk_eq_zero (leftDiffIdeal K b k)] at hy₁
    change rightMulQuot K b k ⟨k, hk⟩ ((leftDiffIdeal K b k).mkQ c) =
      (leftDiffIdeal K b k).mkQ y
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, rightMulQuot_mk, ← hy_eq, ← hc,
      smul_eq_mul, Submodule.Quotient.mk_add, show Submodule.Quotient.mk y₁ = 0 from hy₁,
      zero_add]
  · exact rightMulQuot_injective K b hk
  · exact Submodule.factor_surjective (leftDiffIdeal_mono K b (Nat.le_succ k))

end PBWQuotients

section TransposeAndRightIdeal

private noncomputable def transposeOp (K : Type u) {σ : Type w} [Field K]
    (w : WeylAlgebra K σ) : WeylAlgebra K σ := (transposeAlgEquiv K σ w).unop

private theorem transposeOp_add (K : Type u) {σ : Type w} [Field K] (a b : WeylAlgebra K σ) :
    transposeOp K (a + b) = transposeOp K a + transposeOp K b := by simp [transposeOp]
private theorem transposeOp_mul (K : Type u) {σ : Type w} [Field K] (a b : WeylAlgebra K σ) :
    transposeOp K (a * b) = transposeOp K b * transposeOp K a := by simp [transposeOp]
private theorem transposeOp_D (K : Type u) {σ : Type w} [Field K] (s : σ) :
    transposeOp K (D K s) = -D K s := by simp [transposeOp]

private theorem transposeOp_involutive (K : Type u) {σ : Type w} [Field K]
    (w : WeylAlgebra K σ) : transposeOp K (transposeOp K w) = w := by
  induction w using induction_on with
  | halg _ | hX _ | hD _ => simp [transposeOp]
  | hadd _ _ ha hb => rw [transposeOp_add, transposeOp_add, ha, hb]
  | hmul _ _ ha hb => rw [transposeOp_mul, transposeOp_mul, ha, hb]

private noncomputable def rightDiffIdeal (K : Type u) {σ : Type w} [Field K] {n : ℕ}
    (b : Fin n ≃ σ) (k : ℕ) : Submodule K (WeylAlgebra K σ) :=
  Submodule.span K {w | ∃ (i : Fin n) (_ : (i : ℕ) < k) (u : WeylAlgebra K σ), w = D K (b i) * u}

private theorem mul_right_mem_rightDiffIdeal (K : Type u) {σ : Type w} [Field K] {n : ℕ}
    (b : Fin n ≃ σ) (k : ℕ) {w : WeylAlgebra K σ} (hw : w ∈ rightDiffIdeal K b k)
    (v : WeylAlgebra K σ) : w * v ∈ rightDiffIdeal K b k := by
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [add_mul]; exact add_mem ha hb)
    (fun c _ _ ha ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha) hw
  rintro _ ⟨i, hi, u, rfl⟩; rw [mul_assoc]; exact Submodule.subset_span ⟨i, hi, u * v, rfl⟩

private theorem mem_rightDiffIdeal_iff_transposeOp (K : Type u) {σ : Type w} [Field K]
    {n : ℕ} (b : Fin n ≃ σ) (k : ℕ) (w : WeylAlgebra K σ) :
    w ∈ rightDiffIdeal K b k ↔ transposeOp K w ∈ leftDiffIdeal K b k := by
  have hzero : transposeOp K (0 : WeylAlgebra K σ) = 0 := by simp [transposeOp]
  constructor
  · intro hw
    refine Submodule.span_induction ?_ (by rw [hzero]; exact zero_mem _)
      (fun a c _ _ ha hc ↦ by rw [transposeOp_add]; exact add_mem ha hc) (fun c a _ ha ↦ by
        rw [show transposeOp K (c • a) = c • transposeOp K a by simp [transposeOp],
          Algebra.smul_def]
        exact (leftDiffIdeal K b k).smul_mem _ ha) hw
    rintro _ ⟨i, hi, u, rfl⟩
    rw [transposeOp_mul, transposeOp_D, mul_neg, ← neg_mul, ← smul_eq_mul]
    exact (leftDiffIdeal K b k).smul_mem _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  · intro hw
    have htau : ∀ z ∈ leftDiffIdeal K b k, transposeOp K z ∈ rightDiffIdeal K b k := fun z hz ↦ by
      refine Submodule.span_induction ?_ (by rw [hzero]; exact zero_mem _)
        (fun a c _ _ ha hc ↦ by rw [transposeOp_add]; exact add_mem ha hc) (fun d a _ ha ↦ by
          rw [smul_eq_mul, transposeOp_mul]
          exact mul_right_mem_rightDiffIdeal K b k ha (transposeOp K d)) hz
      rintro _ ⟨i, hi, rfl⟩; rw [transposeOp_D, ← neg_one_smul K]
      exact (rightDiffIdeal K b k).smul_mem (-1 : K)
        (Submodule.subset_span ⟨i, hi, 1, (mul_one _).symm⟩)
    simpa only [transposeOp_involutive] using htau _ hw

private theorem rightDiffIdeal_zero (K : Type u) {σ : Type w} [Field K] {n : ℕ}
    (b : Fin n ≃ σ) : rightDiffIdeal K b 0 = ⊥ := by
  have hzero : transposeOp K (0 : WeylAlgebra K σ) = 0 := by simp [transposeOp]
  ext w; rw [mem_rightDiffIdeal_iff_transposeOp, leftDiffIdeal_zero, Submodule.mem_bot,
    Submodule.mem_bot]
  exact ⟨fun h ↦ by rw [← hzero, ← h, transposeOp_involutive], fun h ↦ by subst h; exact hzero⟩

private theorem D_mul_mem_rightDiffIdeal_iff (K : Type u) {σ : Type w} [Field K] [CharZero K]
    {n : ℕ} (b : Fin n ≃ σ) {k : ℕ} (hk : k < n) (w : WeylAlgebra K σ) :
    D K (b ⟨k, hk⟩) * w ∈ rightDiffIdeal K b k ↔ w ∈ rightDiffIdeal K b k := by
  rw [mem_rightDiffIdeal_iff_transposeOp, mem_rightDiffIdeal_iff_transposeOp,
    transposeOp_mul, transposeOp_D, mul_neg, Submodule.neg_mem_iff]
  refine ⟨fun h ↦ ?_, mul_D_mem_leftDiffIdeal K b ⟨k, hk⟩⟩
  have h0 : rightMulQuot K b k ⟨k, hk⟩ (Submodule.Quotient.mk (transposeOp K w)) = 0 := by
    rw [rightMulQuot_mk, Submodule.Quotient.mk_eq_zero]; exact h
  have hq0 := rightMulQuot_injective K b hk (h0.trans (map_zero _).symm)
  rwa [Submodule.Quotient.mk_eq_zero] at hq0

private theorem one_notMem_rightDiffIdeal (K : Type u) {σ : Type w} [Field K] [CharZero K]
    {n : ℕ} (b : Fin n ≃ σ) (k : ℕ) : (1 : WeylAlgebra K σ) ∉ rightDiffIdeal K b k := by
  rw [mem_rightDiffIdeal_iff_transposeOp, show transposeOp K (1 : WeylAlgebra K σ) = 1 by
    simp [transposeOp]]
  exact one_notMem_leftDiffIdeal K b k

end TransposeAndRightIdeal

section ExtInduction

private abbrev WMod (K : Type u) (σ : Type w) [Field K] :
    ModuleCat.{max u w} (WeylAlgebra K σ) := ModuleCat.of (WeylAlgebra K σ) (WeylAlgebra K σ)

private noncomputable abbrev KQuot (K : Type u) {σ : Type w} [Field K] {n : ℕ} (b : Fin n ≃ σ)
    (k : ℕ) : ModuleCat.{max u w} (WeylAlgebra K σ) :=
  ModuleCat.of (WeylAlgebra K σ) (WeylAlgebra K σ ⧸ leftDiffIdeal K b k)

private noncomputable def rightMulEnd (K : Type u) {σ : Type w} [Field K]
    (u : WeylAlgebra K σ) : WMod K σ ⟶ WMod K σ :=
  ModuleCat.ofHom (LinearMap.mulRight (WeylAlgebra K σ) u)

private theorem rightMulEnd_mul (K : Type u) {σ : Type w} [Field K] (u v : WeylAlgebra K σ) :
    rightMulEnd K (u * v) = rightMulEnd K u ≫ rightMulEnd K v :=
  ModuleCat.hom_ext (LinearMap.ext fun y ↦ by change y * (u * v) = (y * u) * v; rw [mul_assoc])

private noncomputable def koszulStepExtClass (K : Type u) {σ : Type w} [Field K] [CharZero K]
    {n : ℕ} (b : Fin n ≃ σ) [HasExt.{max u w} (ModuleCat.{max u w} (WeylAlgebra K σ))]
    {k : ℕ} (hk : k < n) : Abelian.Ext.{max u w} (KQuot K b (k + 1)) (KQuot K b k) 1 :=
  (koszulStepShortExact K b hk).extClass

private theorem koszulStep_extClass_naturality (K : Type u) {σ : Type w} [Field K] [CharZero K]
    {n : ℕ} (b : Fin n ≃ σ) [HasExt.{max u w} (ModuleCat.{max u w} (WeylAlgebra K σ))]
    {k : ℕ} (hk : k < n) (m : Fin n) : (koszulStepExtClass K b hk).comp
      (Abelian.Ext.mk₀ (ModuleCat.ofHom (rightMulQuot K b k m))) (add_zero 1) =
    (Abelian.Ext.mk₀ (ModuleCat.ofHom (rightMulQuot K b (k + 1) m))).comp
      (koszulStepExtClass K b hk) (zero_add 1) := by
  let φ : koszulStepShortComplex K b hk ⟶ koszulStepShortComplex K b hk :=
    { τ₁ := ModuleCat.ofHom (rightMulQuot K b k m), τ₂ := ModuleCat.ofHom (rightMulQuot K b k m)
      τ₃ := ModuleCat.ofHom (rightMulQuot K b (k + 1) m)
      comm₁₂ := ModuleCat.hom_ext (LinearMap.ext fun q ↦ by
        obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        change Submodule.Quotient.mk ((w * D K (b m)) * D K (b ⟨k, hk⟩)) =
          Submodule.Quotient.mk ((w * D K (b ⟨k, hk⟩)) * D K (b m))
        rw [mul_assoc, mul_assoc, D_mul_D])
      comm₂₃ := ModuleCat.hom_ext (LinearMap.ext fun q ↦ by
        obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl) }
  exact (koszulStepShortExact K b hk).extClass_naturality (koszulStepShortExact K b hk) φ

private theorem koszulStep_precomp_g_inj (K : Type u) {σ : Type w} [Field K] [CharZero K]
    {n : ℕ} (b : Fin n ≃ σ) [HasExt.{max u w} (ModuleCat.{max u w} (WeylAlgebra K σ))]
    {k : ℕ} (hk : k < n) : Function.Injective ((Abelian.Ext.mk₀ (koszulStepG K b hk)).precomp
      (WMod K σ) (zero_add 0)) := by
  have _ : Epi (koszulStepShortComplex K b hk).g := (koszulStepShortExact K b hk).epi_g
  exact Abelian.Ext.precomp_mk₀_injective_of_epi (WMod K σ) (koszulStepShortComplex K b hk).g

private theorem koszulStep_f_comp_g (K : Type u) {σ : Type w} [Field K]
    {n : ℕ} (b : Fin n ≃ σ) [HasExt.{max u w} (ModuleCat.{max u w} (WeylAlgebra K σ))]
    {k : ℕ} (hk : k < n) {j : ℕ} (x : Abelian.Ext.{max u w} (KQuot K b (k + 1)) (WMod K σ) j) :
    (Abelian.Ext.mk₀ (koszulStepF K b hk)).comp
      ((Abelian.Ext.mk₀ (koszulStepG K b hk)).comp x (zero_add j)) (zero_add j) = 0 := by
  have h0 : (Abelian.Ext.mk₀ (koszulStepShortComplex K b hk).f).comp
      (Abelian.Ext.mk₀ (koszulStepShortComplex K b hk).g) (zero_add 0) = 0 := by
    rw [Abelian.Ext.mk₀_comp_mk₀, (koszulStepShortComplex K b hk).zero, Abelian.Ext.mk₀_zero]
  have hx : ((Abelian.Ext.mk₀ (koszulStepShortComplex K b hk).f).comp
      (Abelian.Ext.mk₀ (koszulStepShortComplex K b hk).g) (zero_add 0)).comp
      (x : Abelian.Ext.{max u w} (koszulStepShortComplex K b hk).X₃ _ j) (zero_add j) =
      (Abelian.Ext.mk₀ (koszulStepShortComplex K b hk).f).comp
        ((Abelian.Ext.mk₀ (koszulStepShortComplex K b hk).g).comp x (zero_add j)) (zero_add j) :=
    Abelian.Ext.comp_assoc_of_second_deg_zero _ _ _ (zero_add j)
  exact hx.symm.trans ((congrArg (fun u ↦ u.comp (x : Abelian.Ext.{max u w}
    (koszulStepShortComplex K b hk).X₃ _ j) (zero_add j)) h0).trans
    (Abelian.Ext.zero_comp _ 0 _ j (zero_add j)))

private theorem koszulStep_exact₁ (K : Type u) {σ : Type w} [Field K] [CharZero K] {n : ℕ}
    (b : Fin n ≃ σ) [HasExt.{max u w} (ModuleCat.{max u w} (WeylAlgebra K σ))] {k : ℕ}
    (hk : k < n) {j₁ j₂ : ℕ} (h : 1 + j₁ = j₂)
    (y : Abelian.Ext.{max u w} (KQuot K b k) (WMod K σ) j₁)
    (hy : (koszulStepExtClass K b hk).comp y h = 0) :
    ∃ z : Abelian.Ext.{max u w} (KQuot K b k) (WMod K σ) j₁,
      (Abelian.Ext.mk₀ (koszulStepF K b hk)).comp z (zero_add j₁) = y :=
  Abelian.Ext.contravariant_sequence_exact₁ (koszulStepShortExact K b hk) _ y h hy

private theorem koszulStep_exact₃ (K : Type u) {σ : Type w} [Field K] [CharZero K] {n : ℕ}
    (b : Fin n ≃ σ) [HasExt.{max u w} (ModuleCat.{max u w} (WeylAlgebra K σ))] {k : ℕ}
    (hk : k < n) {j₀ j₁ : ℕ} (h : 1 + j₀ = j₁)
    (x : Abelian.Ext.{max u w} (KQuot K b (k + 1)) (WMod K σ) j₁)
    (hx : (Abelian.Ext.mk₀ (koszulStepG K b hk)).comp x (zero_add j₁) = 0) :
    ∃ y : Abelian.Ext.{max u w} (KQuot K b k) (WMod K σ) j₀,
      (koszulStepExtClass K b hk).comp y h = x :=
  Abelian.Ext.contravariant_sequence_exact₃ (koszulStepShortExact K b hk) _ x hx h

private theorem koszulStep_extClass_comp_f (K : Type u) {σ : Type w} [Field K] [CharZero K]
    {n : ℕ} (b : Fin n ≃ σ) [HasExt.{max u w} (ModuleCat.{max u w} (WeylAlgebra K σ))]
    {k : ℕ} (hk : k < n) {j : ℕ} (z : Abelian.Ext.{max u w} (KQuot K b k) (WMod K σ) j) :
    (koszulStepExtClass K b hk).comp ((Abelian.Ext.mk₀ (koszulStepF K b hk)).comp z (zero_add j))
      (Nat.add_comm 1 j) = 0 := (koszulStepShortExact K b hk).extClass_comp_assoc z

private noncomputable def koszulExtBase (K : Type u) {σ : Type w} [Field K] [CharZero K]
    {n : ℕ} (b : Fin n ≃ σ) [HasExt.{max u w} (ModuleCat.{max u w} (WeylAlgebra K σ))] :
    (k : ℕ) → (hk : k ≤ n) → Abelian.Ext.{max u w} (KQuot K b k) (WMod K σ) k
  | 0, _ => Abelian.Ext.mk₀ (ModuleCat.ofHom
      (Submodule.quotEquivOfEqBot _ (leftDiffIdeal_zero K b)).toLinearMap)
  | k + 1, hk => (koszulStepExtClass K b (Nat.lt_of_succ_le hk)).comp
      (koszulExtBase K b k (Nat.le_of_succ_le hk)) (Nat.add_comm 1 k)

private theorem koszulExtBase_rightMulQuot_comm (K : Type u) {σ : Type w} [Field K] [CharZero K]
    {n : ℕ} (b : Fin n ≃ σ) [HasExt.{max u w} (ModuleCat.{max u w} (WeylAlgebra K σ))] :
    ∀ (k : ℕ) (hk : k ≤ n) (m : Fin n),
      (Abelian.Ext.mk₀ (ModuleCat.ofHom (rightMulQuot K b k m))).comp
        (koszulExtBase K b k hk) (zero_add k) =
      (koszulExtBase K b k hk).comp (Abelian.Ext.mk₀ (rightMulEnd K (D K (b m)))) (add_zero k)
  | 0, hk, m => by
    rw [koszulExtBase, Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.mk₀_comp_mk₀]; congr 1
    refine ModuleCat.hom_ext (LinearMap.ext fun q ↦ by
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl)
  | k + 1, hk, m => by
    have hk' : k < n := Nat.lt_of_succ_le hk
    have ih := koszulExtBase_rightMulQuot_comm K b k (Nat.le_of_succ_le hk) m
    rw [koszulExtBase, ← Abelian.Ext.comp_assoc
      (Abelian.Ext.mk₀ (ModuleCat.ofHom (rightMulQuot K b (k + 1) m)))
      (koszulStepExtClass K b hk') (koszulExtBase K b k (Nat.le_of_succ_le hk)) (zero_add 1)
      (Nat.add_comm 1 k) (by omega), ← koszulStep_extClass_naturality K b hk' m,
      Abelian.Ext.comp_assoc_of_second_deg_zero, ih, ← Abelian.Ext.comp_assoc_of_third_deg_zero]

private noncomputable def koszulExtMap (K : Type u) {σ : Type w} [Field K] [CharZero K]
    {n : ℕ} (b : Fin n ≃ σ) [HasExt.{max u w} (ModuleCat.{max u w} (WeylAlgebra K σ))]
    (k : ℕ) (hk : k ≤ n) :
    WeylAlgebra K σ →+ Abelian.Ext.{max u w} (KQuot K b k) (WMod K σ) k where
  toFun w := (koszulExtBase K b k hk).comp (Abelian.Ext.mk₀ (rightMulEnd K w)) (add_zero k)
  map_zero' := by rw [show rightMulEnd K (0 : WeylAlgebra K σ) = 0 from ModuleCat.hom_ext
    (LinearMap.ext fun y ↦ by simp [rightMulEnd]), Abelian.Ext.mk₀_zero, Abelian.Ext.comp_zero]
  map_add' u v := by rw [show rightMulEnd K (u + v) = rightMulEnd K u + rightMulEnd K v from
    ModuleCat.hom_ext (LinearMap.ext fun y ↦ by simp [rightMulEnd, mul_add]),
    Abelian.Ext.mk₀_add, Abelian.Ext.comp_add]

private theorem koszulExtMap_smul (K : Type u) {σ : Type w} [Field K] [CharZero K] {n : ℕ}
    (b : Fin n ≃ σ) [HasExt.{max u w} (ModuleCat.{max u w} (WeylAlgebra K σ))] (k : ℕ)
    (hk : k ≤ n) (c : K) (a : WeylAlgebra K σ) : koszulExtMap K b k hk (c • a) =
    (koszulExtMap K b k hk a).comp (Abelian.Ext.mk₀
      (rightMulEnd K (algebraMap K (WeylAlgebra K σ) c))) (add_zero k) := by
  have hrend : rightMulEnd K (c • a) =
      rightMulEnd K a ≫ rightMulEnd K (algebraMap K (WeylAlgebra K σ) c) :=
    ModuleCat.hom_ext (LinearMap.ext fun y ↦ by
      change y * (c • a) = (y * a) * algebraMap K (WeylAlgebra K σ) c
      rw [mul_smul_comm, Algebra.smul_def, Algebra.commutes])
  change (koszulExtBase K b k hk).comp (Abelian.Ext.mk₀ (rightMulEnd K (c • a))) (add_zero k) = _
  rw [hrend, ← Abelian.Ext.mk₀_comp_mk₀, ← Abelian.Ext.comp_assoc_of_third_deg_zero]; rfl

private theorem koszulExt_zero (K : Type u) {σ : Type w} [Field K] [CharZero K] {n : ℕ}
    (b : Fin n ≃ σ) [HasExt.{max u w} (ModuleCat.{max u w} (WeylAlgebra K σ))] (hk : 0 ≤ n) :
    (∀ j : ℕ, j ≠ 0 → Subsingleton (Abelian.Ext.{max u w} (KQuot K b 0) (WMod K σ) j)) ∧
    Function.Surjective (koszulExtMap K b 0 hk) ∧
    (∀ w : WeylAlgebra K σ, koszulExtMap K b 0 hk w = 0 ↔ w ∈ rightDiffIdeal K b 0) := by
  let q₀ : (WeylAlgebra K σ ⧸ leftDiffIdeal K b 0) ≃ₗ[WeylAlgebra K σ] WeylAlgebra K σ :=
    Submodule.quotEquivOfEqBot _ (leftDiffIdeal_zero K b)
  have _ : Module.Projective (WeylAlgebra K σ) (WeylAlgebra K σ ⧸ leftDiffIdeal K b 0) :=
    Module.Projective.of_equiv q₀.symm
  have _ : Projective (KQuot K b 0) := ModuleCat.projective_of_categoryTheory_projective _
  refine ⟨fun j hj ↦ ?_, fun x ↦ ?_, fun w ↦ ?_⟩
  · rcases Nat.exists_eq_succ_of_ne_zero hj with ⟨j', rfl⟩
    exact ⟨fun x₁ x₂ ↦
      (Abelian.Ext.eq_zero_of_projective x₁).trans (Abelian.Ext.eq_zero_of_projective x₂).symm⟩
  · obtain ⟨φ, rfl⟩ := (Abelian.Ext.mk₀_bijective _ _).2 x
    refine ⟨φ.hom ((leftDiffIdeal K b 0).mkQ 1), ?_⟩
    change (Abelian.Ext.mk₀ (ModuleCat.ofHom q₀.toLinearMap)).comp
      (Abelian.Ext.mk₀ (rightMulEnd K _)) (add_zero 0) = Abelian.Ext.mk₀ φ
    rw [Abelian.Ext.mk₀_comp_mk₀]; congr 1; refine ModuleCat.hom_ext (LinearMap.ext fun q ↦ ?_)
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hq₀ : q₀ ((leftDiffIdeal K b 0).mkQ u) = u := rfl
    change q₀ ((leftDiffIdeal K b 0).mkQ u) * _ = φ.hom ((leftDiffIdeal K b 0).mkQ u)
    rw [hq₀, ← smul_eq_mul, ← φ.hom.map_smul]; congr 1
    change (leftDiffIdeal K b 0).mkQ (u * 1) = (leftDiffIdeal K b 0).mkQ u; rw [mul_one]
  · refine ⟨fun hw ↦ ?_, fun hw ↦ by
      rw [rightDiffIdeal_zero, Submodule.mem_bot] at hw; subst hw; exact map_zero _⟩
    change (Abelian.Ext.mk₀ (ModuleCat.ofHom q₀.toLinearMap)).comp
      (Abelian.Ext.mk₀ (rightMulEnd K w)) (add_zero 0) = 0 at hw
    rw [Abelian.Ext.mk₀_comp_mk₀, ← Abelian.Ext.mk₀_zero] at hw
    have h1 := ConcreteCategory.congr_hom ((Abelian.Ext.mk₀_bijective _ _).1 hw)
      ((leftDiffIdeal K b 0).mkQ 1)
    have hq1 : q₀ ((leftDiffIdeal K b 0).mkQ 1) = 1 := rfl
    change q₀ ((leftDiffIdeal K b 0).mkQ 1) * w = 0 at h1
    rw [hq1, one_mul] at h1; rw [rightDiffIdeal_zero, Submodule.mem_bot]; exact h1

private theorem koszulExtMap_precomp_f (K : Type u) {σ : Type w} [Field K] [CharZero K]
    {n : ℕ} (b : Fin n ≃ σ) [HasExt.{max u w} (ModuleCat.{max u w} (WeylAlgebra K σ))]
    {k : ℕ} (hk : k < n) (w : WeylAlgebra K σ) : (Abelian.Ext.mk₀ (koszulStepF K b hk)).comp
      (koszulExtMap K b k hk.le w) (zero_add k) =
    koszulExtMap K b k hk.le (D K (b ⟨k, hk⟩) * w) := by
  change (Abelian.Ext.mk₀ (ModuleCat.ofHom (rightMulQuot K b k ⟨k, hk⟩))).comp
    ((koszulExtBase K b k hk.le).comp (Abelian.Ext.mk₀ (rightMulEnd K w)) (add_zero k))
    (zero_add k) = _
  rw [← Abelian.Ext.comp_assoc_of_third_deg_zero, koszulExtBase_rightMulQuot_comm K b k hk.le
    ⟨k, hk⟩, Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀,
    ← rightMulEnd_mul]; rfl

private theorem koszulExtMap_delta (K : Type u) {σ : Type w} [Field K] [CharZero K] {n : ℕ}
    (b : Fin n ≃ σ) [HasExt.{max u w} (ModuleCat.{max u w} (WeylAlgebra K σ))] {k : ℕ}
    (hk : k + 1 ≤ n) (w : WeylAlgebra K σ) : (koszulStepExtClass K b (Nat.lt_of_succ_le hk)).comp
      (koszulExtMap K b k (Nat.le_of_succ_le hk) w) (Nat.add_comm 1 k) =
    koszulExtMap K b (k + 1) hk w :=
  (Abelian.Ext.comp_assoc_of_third_deg_zero (koszulStepExtClass K b (Nat.lt_of_succ_le hk))
    (koszulExtBase K b k (Nat.le_of_succ_le hk)) (Abelian.Ext.mk₀ (rightMulEnd K w))
    (Nat.add_comm 1 k)).symm

private theorem koszulExt_succ_van (K : Type u) {σ : Type w} [Field K] [CharZero K] {n : ℕ}
    (b : Fin n ≃ σ) [HasExt.{max u w} (ModuleCat.{max u w} (WeylAlgebra K σ))] {k : ℕ}
    (hk : k + 1 ≤ n) (ih_van : ∀ j : ℕ, j ≠ k → Subsingleton
      (Abelian.Ext.{max u w} (KQuot K b k) (WMod K σ) j))
    (ih_surj : Function.Surjective (koszulExtMap K b k (Nat.le_of_succ_le hk)))
    (ih_ker : ∀ w : WeylAlgebra K σ,
      koszulExtMap K b k (Nat.le_of_succ_le hk) w = 0 ↔ w ∈ rightDiffIdeal K b k) : ∀ j : ℕ,
    j ≠ k + 1 → Subsingleton (Abelian.Ext.{max u w} (KQuot K b (k + 1)) (WMod K σ) j) := by
  have hk' : k < n := Nat.lt_of_succ_le hk; intro j hj; refine ⟨fun x₁ x₂ ↦ ?_⟩
  suffices hzero : ∀ x : Abelian.Ext.{max u w} (KQuot K b (k + 1)) (WMod K σ) j, x = 0 from
    (hzero x₁).trans (hzero x₂).symm
  intro x; cases j with
  | zero =>
    apply koszulStep_precomp_g_inj K b hk'; rw [map_zero]; by_cases hk0 : k = 0
    · subst hk0
      obtain ⟨w, hw⟩ := ih_surj ((Abelian.Ext.mk₀ (koszulStepG K b hk')).comp x (zero_add 0))
      have hf0 := koszulStep_f_comp_g K b hk' x
      rw [← hw, koszulExtMap_precomp_f, ih_ker, D_mul_mem_rightDiffIdeal_iff K b hk',
        ← ih_ker] at hf0
      exact hw.symm.trans hf0
    · exact @Subsingleton.elim _ (ih_van 0 (Ne.symm hk0)) _ 0
  | succ j' =>
    have hgx0 : (Abelian.Ext.mk₀ (koszulStepG K b hk')).comp x (zero_add (j' + 1)) = 0 := by
      by_cases hjk : j' + 1 = k
      · have hg_exact := koszulStep_f_comp_g K b hk' x; subst hjk
        obtain ⟨w, hw⟩ := ih_surj
          ((Abelian.Ext.mk₀ (koszulStepG K b hk')).comp x (zero_add (j' + 1)))
        rw [← hw, koszulExtMap_precomp_f, ih_ker, D_mul_mem_rightDiffIdeal_iff K b hk',
          ← ih_ker] at hg_exact
        exact hw.symm.trans hg_exact
      · exact @Subsingleton.elim _ (ih_van (j' + 1) hjk) _ 0
    obtain ⟨y, hy⟩ := koszulStep_exact₃ K b hk' (j₀ := j') (by omega) x hgx0
    have hy0 : y = 0 := @Subsingleton.elim _ (ih_van j' (fun h ↦ hj (congrArg Nat.succ h))) y 0
    rw [← hy, hy0, Abelian.Ext.comp_zero]

private theorem koszulExt_succ_surj (K : Type u) {σ : Type w} [Field K] [CharZero K] {n : ℕ}
    (b : Fin n ≃ σ) [HasExt.{max u w} (ModuleCat.{max u w} (WeylAlgebra K σ))] {k : ℕ}
    (hk : k + 1 ≤ n) (ih_van : ∀ j : ℕ, j ≠ k → Subsingleton
      (Abelian.Ext.{max u w} (KQuot K b k) (WMod K σ) j))
    (ih_surj : Function.Surjective (koszulExtMap K b k (Nat.le_of_succ_le hk))) :
    Function.Surjective (koszulExtMap K b (k + 1) hk) := by
  have hk' : k < n := Nat.lt_of_succ_le hk; intro x
  have hgx0 : (Abelian.Ext.mk₀ (koszulStepG K b hk')).comp x (zero_add (k + 1)) = 0 :=
    @Subsingleton.elim _ (ih_van (k + 1) (Nat.succ_ne_self k)) _ 0
  obtain ⟨y, hy⟩ := koszulStep_exact₃ K b hk' (j₀ := k) (Nat.add_comm 1 k) x hgx0
  obtain ⟨w, rfl⟩ := ih_surj y; exact ⟨w, (koszulExtMap_delta K b hk w).symm.trans hy⟩

private theorem koszulExt_succ_ker (K : Type u) {σ : Type w} [Field K] [CharZero K] {n : ℕ}
    (b : Fin n ≃ σ) [HasExt.{max u w} (ModuleCat.{max u w} (WeylAlgebra K σ))] {k : ℕ}
    (hk : k + 1 ≤ n) (ih_surj : Function.Surjective (koszulExtMap K b k (Nat.le_of_succ_le hk)))
    (ih_ker : ∀ w : WeylAlgebra K σ,
      koszulExtMap K b k (Nat.le_of_succ_le hk) w = 0 ↔ w ∈ rightDiffIdeal K b k) :
    ∀ w : WeylAlgebra K σ,
      koszulExtMap K b (k + 1) hk w = 0 ↔ w ∈ rightDiffIdeal K b (k + 1) := by
  have hk' : k < n := Nat.lt_of_succ_le hk; have hkle : k ≤ n := Nat.le_of_succ_le hk
  intro w; constructor
  · intro hw; rw [← koszulExtMap_delta K b hk w] at hw
    obtain ⟨y, hy⟩ := koszulStep_exact₁ K b hk' (Nat.add_comm 1 k) (koszulExtMap K b k hkle w) hw
    obtain ⟨u, rfl⟩ := ih_surj y; rw [koszulExtMap_precomp_f] at hy
    have hdiff : w - D K (b ⟨k, hk'⟩) * u ∈ rightDiffIdeal K b k :=
      (ih_ker _).mp (by rw [map_sub, hy, sub_self])
    have hu : D K (b ⟨k, hk'⟩) * u ∈ rightDiffIdeal K b (k + 1) :=
      Submodule.subset_span ⟨⟨k, hk'⟩, Nat.lt_succ_self k, u, rfl⟩
    have hsub_le : rightDiffIdeal K b k ≤ rightDiffIdeal K b (k + 1) :=
      Submodule.span_mono fun _ ⟨i, hi, v, h⟩ ↦ ⟨i, hi.trans (Nat.lt_succ_self k), v, h⟩
    simpa only [sub_add_cancel] using (rightDiffIdeal K b (k + 1)).add_mem (hsub_le hdiff) hu
  · intro hw
    refine Submodule.span_induction ?_ (map_zero _) (fun a c _ _ ha hc ↦ by
      rw [map_add, ha, hc, add_zero]) (fun c a _ ha ↦ by
      rw [koszulExtMap_smul, ha, Abelian.Ext.zero_comp]) hw
    rintro _ ⟨i, hi, u, rfl⟩; rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | hik
    · rw [← koszulExtMap_delta K b hk, (ih_ker _).mpr (Submodule.subset_span ⟨i, hik, u, rfl⟩)]
      exact Abelian.Ext.comp_zero _ _ _ _ _
    · have hi_eq : i = ⟨k, hk'⟩ := Fin.ext hik; subst hi_eq
      rw [← koszulExtMap_delta K b hk, ← koszulExtMap_precomp_f]
      exact koszulStep_extClass_comp_f K b hk' (koszulExtMap K b k hkle u)

private theorem koszulExt_induction (K : Type u) {σ : Type w} [Field K] [CharZero K]
    {n : ℕ} (b : Fin n ≃ σ) [HasExt.{max u w} (ModuleCat.{max u w} (WeylAlgebra K σ))] :
    ∀ (k : ℕ) (hk : k ≤ n),
      (∀ j : ℕ, j ≠ k → Subsingleton (Abelian.Ext.{max u w} (KQuot K b k) (WMod K σ) j)) ∧
      Function.Surjective (koszulExtMap K b k hk) ∧
      (∀ w : WeylAlgebra K σ, koszulExtMap K b k hk w = 0 ↔ w ∈ rightDiffIdeal K b k)
  | 0, hk => koszulExt_zero K b hk
  | k + 1, hk =>
    have ih := koszulExt_induction K b k (Nat.le_of_succ_le hk)
    ⟨koszulExt_succ_van K b hk ih.1 ih.2.1 ih.2.2, koszulExt_succ_surj K b hk ih.1 ih.2.1,
     koszulExt_succ_ker K b hk ih.2.1 ih.2.2⟩

end ExtInduction

section MvPolynomialExtAndLowerBound

private theorem coeff_pbwBasis_smul_one {K σ : Type*} [Field K] [CharZero K]
    (w : WeylAlgebra K σ) (α : σ →₀ ℕ) :
    (w • (1 : MvPolynomial σ K)).coeff α = (pbwBasis K σ).repr w (α, 0) := by
  classical
  conv_lhs => rw [pbwBasis_sum_repr w]
  rw [Finset.sum_smul, MvPolynomial.coeff_sum]
  have hterm : ∀ p : (σ →₀ ℕ) × (σ →₀ ℕ),
      (pbwBasis K σ p • (1 : MvPolynomial σ K)).coeff α = if p = (α, 0) then 1 else 0 :=
    fun ⟨γ, β⟩ ↦ by
      rw [pbwBasis_apply, mul_smul]; by_cases hβ : β = 0
      · subst hβ; rw [DMonomial_zero, one_smul]
        change (toPolynomialEndAlgHom K σ (XMonomial K γ) (1 : MvPolynomial σ K)).coeff α = _
        rw [toPolynomialEndAlgHom_XMonomial, LinearMap.mulLeft_apply, mul_one,
          MvPolynomial.coeff_monomial]; simp [Prod.ext_iff]
      · obtain ⟨s, hs⟩ : ∃ s, β s ≠ 0 := by
          by_contra hall; push Not at hall; exact hβ (Finsupp.ext hall)
        have hne : (γ, β) ≠ (α, 0) := fun h ↦ hβ (congrArg Prod.snd h)
        have hsub : (β - Finsupp.single s 1) + Finsupp.single s 1 = β := by
          ext t; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs with ht <;> [subst ht; skip] <;> omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), ← hsub, DMonomial_add,
          DMonomial_single_one, mul_smul, D_smul_mvPolynomial_eq, MvPolynomial.pderiv_one]; simp
  rw [show ∑ p ∈ ((pbwBasis K σ).repr w).support,
      (((pbwBasis K σ).repr w p • pbwBasis K σ p) • (1 : MvPolynomial σ K)).coeff α =
      ∑ p ∈ ((pbwBasis K σ).repr w).support, if p = (α, 0) then (pbwBasis K σ).repr w p else 0
    from Finset.sum_congr rfl fun p _ ↦ by
      rw [smul_assoc, MvPolynomial.coeff_smul, smul_eq_mul, hterm, mul_ite, mul_one, mul_zero],
    Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · exact (Finsupp.notMem_support_iff.mp hmem).symm

private noncomputable def weylDiffQuotEquivMvPolynomial (K : Type u) {σ : Type w} [Field K]
    [CharZero K] [Fintype σ] :
    (WeylAlgebra K σ ⧸ leftDiffIdeal K (Fintype.equivFin σ).symm (Fintype.card σ))
      ≃ₗ[WeylAlgebra K σ] MvPolynomial σ K := by
  let b := (Fintype.equivFin σ).symm
  let θ : WeylAlgebra K σ →ₗ[WeylAlgebra K σ] MvPolynomial σ K :=
    LinearMap.toSpanSingleton (WeylAlgebra K σ) (MvPolynomial σ K) 1
  have hsurj : Function.Surjective θ := fun p ↦ ⟨ofMvPolynomialX K σ p, by
    change ofMvPolynomialX K σ p • (1 : MvPolynomial σ K) = p
    rw [smul_mvPolynomial_def, toPolynomialEndAlgHom_ofMvPolynomialX, LinearMap.mulLeft_apply,
      mul_one]⟩
  have hker : LinearMap.ker θ = leftDiffIdeal K b (Fintype.card σ) := by
    ext w; rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, mem_leftDiffIdeal_iff_pbw]
    refine ⟨fun hw α β hβ ↦ ?_, fun hw ↦ by
      ext α; simpa [coeff_pbwBasis_smul_one w α] using hw α 0 (fun _ _ ↦ rfl)⟩
    have hβ0 : β = 0 := Finsupp.ext fun s ↦ by simpa [b] using hβ (b.symm s) (b.symm s).isLt
    subst hβ0; simp [← coeff_pbwBasis_smul_one, hw]
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (θ.quotKerEquivOfSurjective hsurj)

private theorem ext_precomp_equiv_cancel {R : Type u} [Ring R] {M N P : Type v}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    [HasExt.{v} (ModuleCat.{v} R)] (e : M ≃ₗ[R] N) {j : ℕ}
    (x : Abelian.Ext.{v} (ModuleCat.of R N) (ModuleCat.of R P) j) :
    (Abelian.Ext.mk₀ (ModuleCat.ofHom e.symm.toLinearMap)).comp
      ((Abelian.Ext.mk₀ (ModuleCat.ofHom e.toLinearMap)).comp x (zero_add j))
      (zero_add j) = x := by
  rw [← Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀,
    show ModuleCat.ofHom e.symm.toLinearMap ≫ ModuleCat.ofHom e.toLinearMap =
      𝟙 (ModuleCat.of R N) from ModuleCat.hom_ext (LinearMap.ext fun p ↦ e.apply_symm_apply p),
    Abelian.Ext.mk₀_id_comp]

/-- Over a characteristic-zero field $K$ and finite index type $\sigma$, all `Ext` groups
$\mathrm{Ext}^j_{W_\sigma(K)}(K[\sigma], W_\sigma(K))$ vanish for $j \neq |\sigma|$. -/
theorem subsingleton_ext_mvPolynomial_of_ne (K : Type u) (σ : Type w) [Field K] [CharZero K]
    [Fintype σ] [HasExt.{max u w} (ModuleCat.{max u w} (WeylAlgebra K σ))] {j : ℕ}
    (hj : j ≠ Fintype.card σ) : Subsingleton (Abelian.Ext.{max u w}
      (ModuleCat.of (WeylAlgebra K σ) (MvPolynomial σ K))
      (ModuleCat.of (WeylAlgebra K σ) (WeylAlgebra K σ)) j) := by
  have hvan := (koszulExt_induction K (Fintype.equivFin σ).symm (Fintype.card σ) le_rfl).1 j hj
  let e := weylDiffQuotEquivMvPolynomial K (σ := σ); refine ⟨fun x y ↦ ?_⟩
  suffices h0 : ∀ z : Abelian.Ext.{max u w} (ModuleCat.of (WeylAlgebra K σ) (MvPolynomial σ K))
      (WMod K σ) j, z = 0 from (h0 x).trans (h0 y).symm
  intro z
  have hz0 : (Abelian.Ext.mk₀ (ModuleCat.ofHom e.toLinearMap)).comp z (zero_add j) = 0 :=
    @Subsingleton.elim _ hvan _ 0
  rw [← ext_precomp_equiv_cancel e z, hz0, Abelian.Ext.comp_zero]

/-- Over a characteristic-zero field $K$ and finite index type $\sigma$, the top `Ext` group
$\mathrm{Ext}^{|\sigma|}_{W_\sigma(K)}(K[\sigma], W_\sigma(K))$ is nontrivial. -/
theorem nontrivial_ext_mvPolynomial (K : Type u) (σ : Type w) [Field K] [CharZero K] [Fintype σ]
    [HasExt.{max u w} (ModuleCat.{max u w} (WeylAlgebra K σ))] : Nontrivial (Abelian.Ext.{max u w}
      (ModuleCat.of (WeylAlgebra K σ) (MvPolynomial σ K))
      (ModuleCat.of (WeylAlgebra K σ) (WeylAlgebra K σ)) (Fintype.card σ)) := by
  let b := (Fintype.equivFin σ).symm; let n := Fintype.card σ
  have hne : koszulExtMap K b n le_rfl 1 ≠ 0 := by
    intro h0; rw [(koszulExt_induction K b n le_rfl).2.2 1] at h0
    exact one_notMem_rightDiffIdeal K b n h0
  let e := weylDiffQuotEquivMvPolynomial K (σ := σ)
  refine ⟨⟨(Abelian.Ext.mk₀ (ModuleCat.ofHom e.symm.toLinearMap)).comp
    (koszulExtMap K b n le_rfl 1) (zero_add n), 0, fun hx0 ↦ hne ?_⟩⟩
  rw [← ext_precomp_equiv_cancel e.symm (koszulExtMap K b n le_rfl 1), e.symm_symm]
  simp only [hx0, Abelian.Ext.comp_zero]

/-- `WeylExt` vanishing in degrees `j ≠ Fintype.card σ` for `MvPolynomial σ K`. -/
theorem subsingleton_weylExt_mvPolynomial_of_ne (K σ : Type u) [Field K] [CharZero K]
    [Fintype σ] [HasExt.{u} (ModuleCat.{u} (WeylAlgebra K σ))]
    {j : ℕ} (hj : j ≠ Fintype.card σ) : Subsingleton (WeylExt K σ (MvPolynomial σ K) j) :=
  let _ := subsingleton_ext_mvPolynomial_of_ne K σ hj
  WeylExt.valEquiv.subsingleton_congr.mpr inferInstance

/-- Non-vanishing of the holonomic dual `WeylExt K σ (MvPolynomial σ K) (Fintype.card σ)`. -/
theorem nontrivial_weylExt_mvPolynomial (K σ : Type u) [Field K] [CharZero K]
    [Fintype σ] [HasExt.{u} (ModuleCat.{u} (WeylAlgebra K σ))] :
    Nontrivial (WeylExt K σ (MvPolynomial σ K) (Fintype.card σ)) :=
  let _ := nontrivial_ext_mvPolynomial K σ
  (WeylExt.valEquiv (R := K) (σ := σ) (M := MvPolynomial σ K) (j := Fintype.card σ)).nontrivial

private theorem hasProjectiveDimensionLE_koszulQuot (K : Type u) {σ : Type w} [Field K]
    [CharZero K] {n : ℕ} (b : Fin n ≃ σ) : ∀ k : ℕ, k ≤ n →
      HasProjectiveDimensionLE
        (ModuleCat.of (WeylAlgebra K σ) (WeylAlgebra K σ ⧸ leftDiffIdeal K b k)) k
  | 0, _ => by
    let q₀ : (WeylAlgebra K σ ⧸ leftDiffIdeal K b 0) ≃ₗ[WeylAlgebra K σ] WeylAlgebra K σ :=
      Submodule.quotEquivOfEqBot _ (leftDiffIdeal_zero K b)
    have _ : Module.Projective (WeylAlgebra K σ) (WeylAlgebra K σ ⧸ leftDiffIdeal K b 0) :=
      Module.Projective.of_equiv q₀.symm
    have _ : Projective
        (ModuleCat.of (WeylAlgebra K σ) (WeylAlgebra K σ ⧸ leftDiffIdeal K b 0)) :=
      ModuleCat.projective_of_categoryTheory_projective _
    exact (projective_iff_hasProjectiveDimensionLE_zero _).mp inferInstance
  | k + 1, hk => by
    have hk' : k < n := Nat.lt_of_succ_le hk
    have h₁ : HasProjectiveDimensionLT
        (ModuleCat.of (WeylAlgebra K σ) (WeylAlgebra K σ ⧸ leftDiffIdeal K b k)) (k + 1) :=
      hasProjectiveDimensionLE_koszulQuot K b k (Nat.le_of_succ_le hk)
    have h₂ : HasProjectiveDimensionLT
        (ModuleCat.of (WeylAlgebra K σ) (WeylAlgebra K σ ⧸ leftDiffIdeal K b k)) (k + 1 + 1) :=
      hasProjectiveDimensionLT_of_ge _ (k + 1) (k + 1 + 1) (Nat.le_succ (k + 1))
    exact (koszulStepShortExact K b hk').hasProjectiveDimensionLT_X₃ (k + 1) h₁ h₂

/-- The polynomial Weyl module `MvPolynomial σ K` has projective dimension at most
`Fintype.card σ`. -/
theorem hasProjectiveDimensionLE_mvPolynomial (K : Type u) (σ : Type w) [Field K] [CharZero K]
    [Fintype σ] : HasProjectiveDimensionLE (ModuleCat.of (WeylAlgebra K σ) (MvPolynomial σ K))
      (Fintype.card σ) := by
  have _ := hasProjectiveDimensionLE_koszulQuot K (Fintype.equivFin σ).symm (Fintype.card σ) le_rfl
  exact ModuleCat.hasProjectiveDimensionLE_of_linearEquiv.{max u w, max u w}
    (M := ModuleCat.of (WeylAlgebra K σ)
      (WeylAlgebra K σ ⧸ leftDiffIdeal K (Fintype.equivFin σ).symm (Fintype.card σ)))
    (weylDiffQuotEquivMvPolynomial K (σ := σ)) (Fintype.card σ)

/-- **Exact projective dimension of the polynomial module**: over a characteristic-zero field $K$
and finite index type $\sigma$, `projectiveDimension (MvPolynomial σ K) = Fintype.card σ`. -/
theorem projectiveDimension_mvPolynomial (K : Type u) (σ : Type w) [Field K] [CharZero K]
    [Fintype σ] : projectiveDimension (ModuleCat.of (WeylAlgebra K σ) (MvPolynomial σ K)) =
      ((Fintype.card σ : ℕ) : WithBot ℕ∞) := by
  refine le_antisymm ((projectiveDimension_le_iff _ _).mpr
    (hasProjectiveDimensionLE_mvPolynomial K σ)) ?_
  have _ : HasExt.{max u w} (ModuleCat.{max u w} (WeylAlgebra K σ)) :=
    hasExt_of_enoughProjectives.{max u w} _
  refine (projectiveDimension_ge_iff _ _).mpr fun hlt ↦ ?_
  obtain ⟨x, y, hxy⟩ := nontrivial_ext_mvPolynomial K σ
  exact hxy ((Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT x (Fintype.card σ) le_rfl).trans
    (Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT y (Fintype.card σ) le_rfl).symm)

/-- **Global dimension lower bound**: over a characteristic-zero field $K$ and finite index type
$\sigma$, `(Fintype.card σ : WithBot ℕ∞) ≤ TauCeti.globalDimension.{v} (WeylAlgebra K σ)`. -/
theorem card_le_globalDimension (K : Type u) (σ : Type w) [Field K] [CharZero K] [Fintype σ]
    [Small.{v} (WeylAlgebra K σ)] :
    ((Fintype.card σ : ℕ) : WithBot ℕ∞) ≤ TauCeti.globalDimension.{v} (WeylAlgebra K σ) := by
  rw [TauCeti.globalDimension_eq_globalDimension.{v, max u w} (WeylAlgebra K σ),
    ← projectiveDimension_mvPolynomial K σ]
  exact ModuleCat.projectiveDimension_le_globalDimension
    (ModuleCat.of (WeylAlgebra K σ) (MvPolynomial σ K))

/-- **Opposite-ring global dimension lower bound**:
`(Fintype.card σ : WithBot ℕ∞) ≤ TauCeti.globalDimension.{v} (WeylAlgebra K σ)ᵐᵒᵖ`. -/
theorem card_le_globalDimension_mulOpposite (K : Type u) (σ : Type w) [Field K] [CharZero K]
    [Fintype σ] [Small.{v} (WeylAlgebra K σ)] : ((Fintype.card σ : ℕ) : WithBot ℕ∞) ≤
      TauCeti.globalDimension.{v} (WeylAlgebra K σ)ᵐᵒᵖ := by
  have _ : Small.{v} (WeylAlgebra K σ)ᵐᵒᵖ := small_map MulOpposite.opEquiv.symm
  rw [globalDimension_eq_of_algEquiv.{v} (transposeAlgEquiv K σ).symm]
  exact card_le_globalDimension K σ

/-- Over any field $K$ and empty index type $\sigma$, `globalDimension (WeylAlgebra K σ) = 0`. -/
theorem globalDimension_eq_zero_of_isEmpty (K : Type u) (σ : Type w) [Field K] [IsEmpty σ]
    [Small.{v} (WeylAlgebra K σ)] : TauCeti.globalDimension.{v} (WeylAlgebra K σ) = 0 := by
  have _ : Small.{u} (WeylAlgebra K σ) := small_map (isEmptyAlgEquiv K σ).symm.toEquiv
  rw [TauCeti.globalDimension_eq_globalDimension.{v, u} (WeylAlgebra K σ),
    globalDimension_eq_of_algEquiv.{u} (isEmptyAlgEquiv K σ).symm]
  exact TauCeti.globalDimension_eq_zero_of_isSemisimpleRing.{u} K

end MvPolynomialExtAndLowerBound

end KoszulLowerBound

/-! ### 3. Shifted Bernstein Filtrations and Strict Filtered Free Presentations -/

section BernsteinShiftsAndStrictPresentations

open Algebra.Filtration

section ShiftAndFreeFiltrations

/-- The degree-`d` shifted Bernstein filtration on `WeylAlgebra k σ`: `⊥` below degree `d` and
`bernsteinFiltration k σ (n - d)` for `n ≥ d`. -/
noncomputable def bernsteinShiftFiltration (k σ : Type*) [CommRing k] (d n : ℕ) :
    Submodule k (WeylAlgebra k σ) := if n < d then ⊥ else bernsteinFiltration k σ (n - d)

/-- Definitional expansion of `WeylAlgebra.bernsteinShiftFiltration`. -/
theorem bernsteinShiftFiltration_def (k σ : Type*) [CommRing k] (d n : ℕ) :
    bernsteinShiftFiltration k σ d n = if n < d then ⊥ else bernsteinFiltration k σ (n - d) := by
  rfl

/-- Below shift degree `d`, `bernsteinShiftFiltration k σ d n = ⊥`. -/
@[simp, grind =] theorem bernsteinShiftFiltration_lt (k σ : Type*) [CommRing k] {d n : ℕ}
    (h : n < d) : bernsteinShiftFiltration k σ d n = ⊥ := by
  rw [bernsteinShiftFiltration_def, ite_eq_left_iff.mpr fun h' ↦ absurd h h']

/-- At or above shift degree `d`,
`bernsteinShiftFiltration k σ d n = bernsteinFiltration k σ (n - d)`. -/
@[simp, grind =] theorem bernsteinShiftFiltration_ge (k σ : Type*) [CommRing k] {d n : ℕ}
    (h : d ≤ n) : bernsteinShiftFiltration k σ d n = bernsteinFiltration k σ (n - d) := by
  rw [bernsteinShiftFiltration_def, ite_eq_right_iff.mpr fun h' ↦ absurd h' (not_lt.mpr h)]

/-- `bernsteinShiftFiltration` is monotone in the filtration degree. -/
theorem bernsteinShiftFiltration_mono (k σ : Type*) [CommRing k] (d : ℕ) :
    Monotone (bernsteinShiftFiltration k σ d) := fun m n hmn ↦ by
  by_cases hm : m < d
  · rw [bernsteinShiftFiltration_lt k σ hm]; exact bot_le
  · rw [bernsteinShiftFiltration_ge k σ (not_lt.mp hm),
      bernsteinShiftFiltration_ge k σ ((not_lt.mp hm).trans hmn)]
    exact bernsteinFiltration_mono (Nat.sub_le_sub_right hmn d)

instance instGradedSMulBernsteinShiftFiltration (k σ : Type*) [CommRing k] (d : ℕ) :
    SetLike.GradedSMul (bernsteinFiltration k σ) (bernsteinShiftFiltration k σ d) where
  smul_mem {p q} a w ha hw := by
    by_cases hq : q < d
    · rw [bernsteinShiftFiltration_lt k σ hq, Submodule.mem_bot] at hw; subst hw; simp
    · have hdq : d ≤ q := not_lt.mp hq; rw [bernsteinShiftFiltration_ge k σ hdq] at hw
      rw [vadd_eq_add, bernsteinShiftFiltration_ge k σ (hdq.trans (Nat.le_add_left q p)),
        Nat.add_sub_assoc hdq p, smul_eq_mul]
      exact bernsteinFiltration_mul_le p (q - d) (Submodule.mul_mem_mul ha hw)

instance instIsModuleFiltrationBernsteinShiftFiltration (k σ : Type*) [CommRing k] (d : ℕ) :
    IsModuleFiltration (bernsteinFiltration k σ) (prev (bernsteinFiltration k σ))
      (bernsteinShiftFiltration k σ d) (modulePrev (bernsteinShiftFiltration k σ d)) :=
  isModuleFiltration (bernsteinShiftFiltration_mono k σ d)

instance instIsExhaustiveModuleBernsteinShiftFiltration (k σ : Type*) [CommRing k] (d : ℕ) :
    IsExhaustiveModule (bernsteinShiftFiltration k σ d) :=
  (isExhaustiveModule_iff_forall_exists_mem (bernsteinShiftFiltration_mono k σ d)).mpr fun w ↦
    let ⟨m, hm⟩ := exists_mem (bernsteinFiltration k σ) w
    ⟨m + d, by rwa [bernsteinShiftFiltration_ge k σ (Nat.le_add_left d m), Nat.add_sub_cancel]⟩

private abbrev AG (k σ : Type*) [CommRing k] : Type _ :=
  AssociatedGraded (bernsteinFiltration k σ)
private noncomputable abbrev AGM (k σ : Type*) [CommRing k] (d : ℕ) : Type _ :=
  AssociatedGradedModule (bernsteinShiftFiltration k σ d)

private theorem modulePrev_bernsteinShiftFiltration_ge (k σ : Type*) [CommRing k] {d n : ℕ}
    (h : d ≤ n) : modulePrev (bernsteinShiftFiltration k σ d) n =
      prev (bernsteinFiltration k σ) (n - d) := by
  rcases n with _ | n
  · obtain rfl : d = 0 := Nat.le_zero.mp h; rw [modulePrev_zero, Nat.zero_sub, prev_zero]
  · rw [modulePrev_succ]; rcases eq_or_lt_of_le h with rfl | hlt
    · rw [Nat.sub_self, prev_zero, bernsteinShiftFiltration_lt k σ (Nat.lt_succ_self n)]
    · have hdn : d ≤ n := Nat.lt_succ_iff.mp hlt
      rw [Nat.sub_add_comm hdn, prev_succ, bernsteinShiftFiltration_ge k σ hdn]

private noncomputable def shiftGradedPieceMap (k σ : Type*) [CommRing k] (d n : ℕ) (h : d ≤ n) :
    GradedModulePiece (bernsteinShiftFiltration k σ d) n →ₗ[k]
      GradedPiece (bernsteinFiltration k σ) (n - d) :=
  Submodule.mapQ _ _
    { toFun := fun x ↦ ⟨x.1, by rw [← bernsteinShiftFiltration_ge k σ h]; exact x.2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } fun x hx ↦ by
      rw [Submodule.mem_comap, Submodule.subtype_apply] at hx
      change x.1 ∈ prev (bernsteinFiltration k σ) (n - d)
      rw [← modulePrev_bernsteinShiftFiltration_ge k σ h]; exact hx

private theorem shiftGradedPieceMap_modulePrincipalSymbol (k σ : Type*) [CommRing k] {d n : ℕ}
    (h : d ≤ n) (x : bernsteinShiftFiltration k σ d n) : shiftGradedPieceMap k σ d n h
      (modulePrincipalSymbol (bernsteinShiftFiltration k σ d) n x) =
      principalSymbol (bernsteinFiltration k σ) (n - d)
        ⟨x.1, by rw [← bernsteinShiftFiltration_ge k σ h]; exact x.2⟩ := rfl

private theorem symbol_congr_deg {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {F : ℕ → Submodule R A} {m n : ℕ} (h : m = n) {a b : A} (ha : a ∈ F m) (hb : b ∈ F n)
    (hab : a = b) : symbol F m ⟨a, ha⟩ = symbol F n ⟨b, hb⟩ := by subst h; subst hab; rfl

/-- The associated graded module of `bernsteinShiftFiltration k σ d` is isomorphic as an
`AssociatedGraded (bernsteinFiltration k σ)`-module to
`AssociatedGraded (bernsteinFiltration k σ)`. -/
noncomputable def associatedGradedBernsteinShiftEquiv (k σ : Type*) [CommRing k] (d : ℕ) :
    AssociatedGradedModule (bernsteinShiftFiltration k σ d) ≃ₗ[
      AssociatedGraded (bernsteinFiltration k σ)] AssociatedGraded (bernsteinFiltration k σ) := by
  have h1d : (1 : WeylAlgebra k σ) ∈ bernsteinShiftFiltration k σ d d := by
    rw [bernsteinShiftFiltration_ge k σ le_rfl, Nat.sub_self]; exact SetLike.one_mem_graded _
  let fwd : AG k σ →ₗ[AG k σ] AGM k σ d := LinearMap.toSpanSingleton (AG k σ) (AGM k σ d)
    (moduleSymbol (bernsteinShiftFiltration k σ d) d ⟨1, h1d⟩)
  let bwd : AGM k σ d →ₗ[k] AG k σ := DirectSum.toModule k ℕ (AG k σ) fun n ↦ if h : d ≤ n then
    (DirectSum.lof k ℕ (GradedPiece (bernsteinFiltration k σ)) (n - d)).comp
      (shiftGradedPieceMap k σ d n h) else 0
  have hleft : Function.LeftInverse bwd fwd := fun x ↦ by
    induction x using DirectSum.induction_on with
    | zero => simp only [map_zero]
    | of p u =>
      obtain ⟨a, rfl⟩ := principalSymbol_surjective (bernsteinFiltration k σ) p u
      rw [← DirectSum.lof_eq_of k, lof_principalSymbol]
      have ha' : a.1 ∈ bernsteinShiftFiltration k σ d (p + d) := by
        rw [bernsteinShiftFiltration_ge k σ (Nat.le_add_left d p), Nat.add_sub_cancel]; exact a.2
      have hfwd : fwd (symbol (bernsteinFiltration k σ) p a) =
          moduleSymbol (bernsteinShiftFiltration k σ d) (p + d) ⟨a.1, ha'⟩ := by
        dsimp only [fwd]; rw [LinearMap.toSpanSingleton_apply, symbol_smul_moduleSymbol]
        exact moduleSymbol_congr_deg rfl _ _ (by rw [smul_eq_mul, mul_one])
      rw [hfwd, ← lof_modulePrincipalSymbol]; dsimp only [bwd]; rw [DirectSum.toModule_lof]
      split_ifs with h
      · rw [LinearMap.comp_apply, shiftGradedPieceMap_modulePrincipalSymbol, lof_principalSymbol]
        exact symbol_congr_deg (Nat.add_sub_cancel p d) _ a.2 rfl
      · exact absurd (Nat.le_add_left d p) h
    | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  have hright : Function.RightInverse bwd fwd := fun y ↦ by
    induction y using DirectSum.induction_on with
    | zero => simp only [map_zero]
    | of n v =>
      obtain ⟨w, rfl⟩ := modulePrincipalSymbol_surjective (bernsteinShiftFiltration k σ d) n v
      rw [← DirectSum.lof_eq_of k]; dsimp only [bwd]; rw [DirectSum.toModule_lof]
      split_ifs with h
      · rw [LinearMap.comp_apply, shiftGradedPieceMap_modulePrincipalSymbol, lof_principalSymbol,
          lof_modulePrincipalSymbol]
        dsimp only [fwd]; rw [LinearMap.toSpanSingleton_apply, symbol_smul_moduleSymbol]
        exact moduleSymbol_congr_deg (Nat.sub_add_cancel h) _ _ (by rw [smul_eq_mul, mul_one])
      · rw [LinearMap.zero_apply, map_zero, lof_modulePrincipalSymbol]
        have hw0 : (w : WeylAlgebra k σ) = 0 := by
          rw [← Submodule.mem_bot (R := k), ← bernsteinShiftFiltration_lt k σ (not_le.mp h)]
          exact w.2
        rw [show w = 0 from Subtype.ext hw0, map_zero]
    | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  exact (LinearEquiv.ofBijective fwd ⟨hleft.injective, hright.surjective⟩).symm

/-- `AssociatedGradedModule (bernsteinShiftFiltration k σ d)` is free over `AssociatedGraded`. -/
theorem moduleFree_associatedGraded_bernsteinShiftFiltration (k σ : Type*) [CommRing k] (d : ℕ) :
    Module.Free (AssociatedGraded (bernsteinFiltration k σ))
      (AssociatedGradedModule (bernsteinShiftFiltration k σ d)) :=
  Module.Free.of_equiv (associatedGradedBernsteinShiftEquiv k σ d).symm

/-- `bernsteinShiftFiltration k σ d` is a good Bernstein filtration on `WeylAlgebra k σ`. -/
theorem isGoodModuleFiltration_bernsteinShiftFiltration (k σ : Type*) [CommRing k] (d : ℕ) :
    IsGoodModuleFiltration (bernsteinFiltration k σ) (bernsteinShiftFiltration k σ d) :=
  (isGoodModuleFiltration_iff _ _).mpr
    ⟨inferInstance, Module.Finite.equiv (associatedGradedBernsteinShiftEquiv k σ d).symm⟩

/-- Shifted Bernstein filtration on the finite-rank free module `Fin r → WeylAlgebra k σ` with
component degree shifts `deg : Fin r → ℕ`. -/
noncomputable def bernsteinFreeFiltration (k σ : Type*) [CommRing k] {r : ℕ} (deg : Fin r → ℕ)
    (n : ℕ) : Submodule k (Fin r → WeylAlgebra k σ) :=
  Submodule.pi Set.univ fun i ↦ bernsteinShiftFiltration k σ (deg i) n

/-- Definitional expansion of `WeylAlgebra.bernsteinFreeFiltration`. -/
theorem bernsteinFreeFiltration_def (k σ : Type*) [CommRing k] {r : ℕ} (deg : Fin r → ℕ)
    (n : ℕ) : bernsteinFreeFiltration k σ deg n =
      Submodule.pi Set.univ fun i ↦ bernsteinShiftFiltration k σ (deg i) n := by rfl

/-- Explicit coordinate expansion of `WeylAlgebra.bernsteinFreeFiltration`. -/
theorem bernsteinFreeFiltration_apply (k σ : Type*) [CommRing k] {r : ℕ}
    (deg : Fin r → ℕ) (n : ℕ) : bernsteinFreeFiltration k σ deg n = Submodule.pi Set.univ
      fun i ↦ if n < deg i then ⊥ else bernsteinFiltration k σ (n - deg i) := by rfl

/-- Membership characterization for `bernsteinFreeFiltration`. -/
theorem mem_bernsteinFreeFiltration_iff (k σ : Type*) [CommRing k] {r : ℕ}
    (deg : Fin r → ℕ) (n : ℕ) (v : Fin r → WeylAlgebra k σ) :
    v ∈ bernsteinFreeFiltration k σ deg n ↔
      ∀ i : Fin r, v i ∈ bernsteinShiftFiltration k σ (deg i) n := by
  rw [bernsteinFreeFiltration_def, Submodule.mem_pi]; simp

/-- `bernsteinFreeFiltration` is monotone in the filtration degree. -/
theorem bernsteinFreeFiltration_mono (k σ : Type*) [CommRing k] {r : ℕ} (deg : Fin r → ℕ) :
    Monotone (bernsteinFreeFiltration k σ deg) := fun _ _ hmn v hv ↦
  (mem_bernsteinFreeFiltration_iff k σ deg _ v).mpr fun i ↦ bernsteinShiftFiltration_mono k σ
    (deg i) hmn ((mem_bernsteinFreeFiltration_iff k σ deg _ v).mp hv i)

instance instGradedSMulBernsteinFreeFiltration (k σ : Type*) [CommRing k] {r : ℕ}
    (deg : Fin r → ℕ) :
    SetLike.GradedSMul (bernsteinFiltration k σ) (bernsteinFreeFiltration k σ deg) where
  smul_mem {p q} a v ha hv := by
    rw [vadd_eq_add]
    exact (mem_bernsteinFreeFiltration_iff k σ deg (p + q) (a • v)).mpr fun i ↦
      SetLike.GradedSMul.smul_mem ha ((mem_bernsteinFreeFiltration_iff k σ deg q v).mp hv i)

instance instIsModuleFiltrationBernsteinFreeFiltration (k σ : Type*) [CommRing k] {r : ℕ}
    (deg : Fin r → ℕ) : IsModuleFiltration (bernsteinFiltration k σ)
      (prev (bernsteinFiltration k σ)) (bernsteinFreeFiltration k σ deg)
      (modulePrev (bernsteinFreeFiltration k σ deg)) :=
  isModuleFiltration (bernsteinFreeFiltration_mono k σ deg)

instance instIsExhaustiveModuleBernsteinFreeFiltration (k σ : Type*) [CommRing k] {r : ℕ}
    (deg : Fin r → ℕ) : IsExhaustiveModule (bernsteinFreeFiltration k σ deg) :=
  (isExhaustiveModule_iff_forall_exists_mem (bernsteinFreeFiltration_mono k σ deg)).mpr fun v ↦ by
    classical
    choose f hf using fun i ↦ exists_mem_module (bernsteinShiftFiltration k σ (deg i)) (v i)
    exact ⟨Finset.univ.sup f, (mem_bernsteinFreeFiltration_iff k σ deg _ v).mpr fun i ↦
      bernsteinShiftFiltration_mono k σ (deg i) (Finset.le_sup (Finset.mem_univ i)) (hf i)⟩

/-- The associated graded module of `bernsteinFreeFiltration k σ deg` is free of rank `r` over
`AssociatedGraded (bernsteinFiltration k σ)`. -/
noncomputable def associatedGradedBernsteinFreeEquiv (k σ : Type*) [CommRing k] {r : ℕ}
    (deg : Fin r → ℕ) : AssociatedGradedModule (bernsteinFreeFiltration k σ deg) ≃ₗ[
      AssociatedGraded (bernsteinFiltration k σ)]
      (Fin r → AssociatedGraded (bernsteinFiltration k σ)) := by
  classical
  let evalᵢ : ∀ _ : Fin r, (Fin r → WeylAlgebra k σ) →ₗ[WeylAlgebra k σ] WeylAlgebra k σ :=
    LinearMap.proj
  have heval : ∀ i : Fin r, IsFilteredLinearMap (bernsteinFreeFiltration k σ deg)
      (bernsteinShiftFiltration k σ (deg i)) (evalᵢ i) := fun i ↦
    (isFilteredLinearMap_iff _ _ _).mpr fun n v hv ↦
      (mem_bernsteinFreeFiltration_iff k σ deg n v).mp hv i
  let singleᵢ : ∀ _ : Fin r, WeylAlgebra k σ →ₗ[WeylAlgebra k σ] (Fin r → WeylAlgebra k σ) :=
    LinearMap.single (WeylAlgebra k σ) (fun _ ↦ WeylAlgebra k σ)
  have hsingle : ∀ i : Fin r, IsFilteredLinearMap (bernsteinShiftFiltration k σ (deg i))
      (bernsteinFreeFiltration k σ deg) (singleᵢ i) := fun i ↦
    (isFilteredLinearMap_iff _ _ _).mpr fun n w hw ↦
      (mem_bernsteinFreeFiltration_iff k σ deg n _).mpr fun j ↦ by
        change (Pi.single i w : Fin r → WeylAlgebra k σ) j ∈ bernsteinShiftFiltration k σ (deg j) n
        rw [Pi.single_apply]; split_ifs with hij
        · subst hij; exact hw
        · exact zero_mem _
  let fwd : AssociatedGradedModule (bernsteinFreeFiltration k σ deg) →ₗ[AG k σ]
      ((i : Fin r) → AGM k σ (deg i)) := LinearMap.pi fun i ↦
    mapAssociatedGradedModule (bernsteinFiltration k σ) (heval i)
  let bwd : ((i : Fin r) → AGM k σ (deg i)) →ₗ[AG k σ]
      AssociatedGradedModule (bernsteinFreeFiltration k σ deg) := ∑ i : Fin r,
    (mapAssociatedGradedModule (bernsteinFiltration k σ) (hsingle i)).comp (LinearMap.proj i)
  have hleft : Function.LeftInverse bwd fwd := fun x ↦ by
    induction x using DirectSum.induction_on with
    | zero => simp only [map_zero]
    | of n u =>
      obtain ⟨v, rfl⟩ := modulePrincipalSymbol_surjective (bernsteinFreeFiltration k σ deg) n u
      rw [← DirectSum.lof_eq_of k, lof_modulePrincipalSymbol]
      simp only [bwd, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, fwd,
        LinearMap.pi_apply, mapAssociatedGradedModule_moduleSymbol]
      have hsum : (∑ i : Fin r, (⟨singleᵢ i (evalᵢ i v.1),
          ((isFilteredLinearMap_iff _ _ _).mp (hsingle i)) n
            (((isFilteredLinearMap_iff _ _ _).mp (heval i)) n v.2)⟩ :
          bernsteinFreeFiltration k σ deg n)) = v := by ext j; simp [singleᵢ, evalᵢ]
      rw [← map_sum (moduleSymbol (bernsteinFreeFiltration k σ deg) n), hsum]
    | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  have hright : Function.RightInverse bwd fwd := fun y ↦ by
    have hy_sum : y = ∑ j : Fin r, Pi.single j (y j) := by ext i; simp
    rw [hy_sum, map_sum, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    induction (y j) using DirectSum.induction_on with
    | zero => simp only [Pi.single_zero, map_zero]
    | of n u =>
      obtain ⟨w, rfl⟩ :=
        modulePrincipalSymbol_surjective (bernsteinShiftFiltration k σ (deg j)) n u
      rw [← DirectSum.lof_eq_of k, lof_modulePrincipalSymbol]
      refine funext fun i ↦ ?_; simp only [fwd, bwd, LinearMap.pi_apply, LinearMap.sum_apply,
        LinearMap.comp_apply, LinearMap.proj_apply, map_sum]
      rw [Finset.sum_eq_single j (fun x _ hxj ↦ by
          have h0 : (Pi.single j (moduleSymbol (bernsteinShiftFiltration k σ (deg j)) n w) :
              (i' : Fin r) → AGM k σ (deg i')) x = 0 := Pi.single_eq_of_ne hxj _
          rw [h0, map_zero, map_zero])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]
      have hsame : (Pi.single j (moduleSymbol (bernsteinShiftFiltration k σ (deg j)) n w) :
          (i' : Fin r) → AGM k σ (deg i')) j =
          moduleSymbol (bernsteinShiftFiltration k σ (deg j)) n w := Pi.single_eq_same j _
      rw [hsame, mapAssociatedGradedModule_moduleSymbol, mapAssociatedGradedModule_moduleSymbol]
      by_cases hij : i = j
      · subst hij; rw [Pi.single_eq_same]
        exact moduleSymbol_congr_deg rfl _ _ (by
          dsimp [evalᵢ, singleᵢ]; exact Pi.single_eq_same (M := fun _ ↦ WeylAlgebra k σ) i w.1)
      · rw [Pi.single_eq_of_ne hij]
        have h0 : evalᵢ i (singleᵢ j w.1) = 0 := by
          dsimp [evalᵢ, singleᵢ]
          exact Pi.single_eq_of_ne (M := fun _ ↦ WeylAlgebra k σ) hij w.1
        exact (moduleSymbol_congr_deg rfl _ (zero_mem _) h0).trans (map_zero _)
    | add _ _ hx hy => rw [Pi.single_add j _ _, map_add, map_add, hx, hy]
  exact (LinearEquiv.ofBijective fwd ⟨hleft.injective, hright.surjective⟩).trans
    (LinearEquiv.piCongrRight fun i ↦ associatedGradedBernsteinShiftEquiv k σ (deg i))

/-- `AssociatedGradedModule (bernsteinFreeFiltration k σ deg)` is free over `AssociatedGraded`. -/
theorem moduleFree_associatedGraded_bernsteinFreeFiltration (k σ : Type*) [CommRing k] {r : ℕ}
    (deg : Fin r → ℕ) : Module.Free (AssociatedGraded (bernsteinFiltration k σ))
      (AssociatedGradedModule (bernsteinFreeFiltration k σ deg)) :=
  Module.Free.of_equiv (associatedGradedBernsteinFreeEquiv k σ deg).symm

/-- `bernsteinFreeFiltration k σ deg` is a good Bernstein filtration on
`Fin r → WeylAlgebra k σ`. -/
theorem isGoodModuleFiltration_bernsteinFreeFiltration (k σ : Type*) [CommRing k] {r : ℕ}
    (deg : Fin r → ℕ) : IsGoodModuleFiltration (bernsteinFiltration k σ)
      (bernsteinFreeFiltration k σ deg) :=
  (isGoodModuleFiltration_iff _ _).mpr
    ⟨inferInstance, Module.Finite.equiv (associatedGradedBernsteinFreeEquiv k σ deg).symm⟩

end ShiftAndFreeFiltrations

section StrictPresentation

/-- **Strict filtered free presentation**: any module `M` equipped with a good Bernstein
filtration `Γ` admits a surjective `WeylAlgebra K σ`-linear map
`π : (Fin r → WeylAlgebra K σ) →ₗ[WeylAlgebra K σ] M` strictly preserving filtrations from
`bernsteinFreeFiltration K σ deg` onto `Γ`, with good induced subspace filtration on
`LinearMap.ker π` and exact sequence on associated graded modules. -/
theorem exists_strict_filtered_free_presentation (K σ M : Type*) [Field K] [CharZero K]
    [Finite σ] [AddCommGroup M] [Module K M] [Module (WeylAlgebra K σ) M]
    [IsScalarTower K (WeylAlgebra K σ) M] (Γ : ℕ → Submodule K M)
    [IsModuleFiltration (bernsteinFiltration K σ) (prev (bernsteinFiltration K σ)) Γ
      (modulePrev Γ)] (hΓ : IsGoodModuleFiltration (bernsteinFiltration K σ) Γ) :
    ∃ (r : ℕ) (deg : Fin r → ℕ)
      (π : (Fin r → WeylAlgebra K σ) →ₗ[WeylAlgebra K σ] M), Function.Surjective π ∧
      (∀ n : ℕ, (bernsteinFreeFiltration K σ deg n).map (π.restrictScalars K) = Γ n) ∧
      (∃ hfilt : IsFilteredLinearMap (bernsteinFreeFiltration K σ deg) Γ π,
        IsGoodModuleFiltration (bernsteinFiltration K σ)
          (subspaceFiltration (bernsteinFreeFiltration K σ deg) (LinearMap.ker π)) ∧
        Function.Injective (mapAssociatedGradedModule (bernsteinFiltration K σ)
          (isFilteredLinearMap_pullback (bernsteinFreeFiltration K σ deg)
            (LinearMap.ker π).subtype)) ∧
        Function.Surjective (mapAssociatedGradedModule (bernsteinFiltration K σ) hfilt) ∧
        Function.Exact (mapAssociatedGradedModule (bernsteinFiltration K σ)
            (isFilteredLinearMap_pullback (bernsteinFreeFiltration K σ deg)
              (LinearMap.ker π).subtype))
          (mapAssociatedGradedModule (bernsteinFiltration K σ) hfilt)) := by
  have _ := ((isGoodModuleFiltration_iff _ _).mp hΓ).1
  obtain ⟨r, deg, m, hgen⟩ :=
    (isGoodModuleFiltration_iff_exists_generators (bernsteinFiltration K σ) Γ).mp hΓ
  let π : (Fin r → WeylAlgebra K σ) →ₗ[WeylAlgebra K σ] M :=
    ∑ i : Fin r, (LinearMap.toSpanSingleton (WeylAlgebra K σ) M (m i).1).comp (LinearMap.proj i)
  have hstrict : ∀ n : ℕ, (bernsteinFreeFiltration K σ deg n).map (π.restrictScalars K) = Γ n :=
    fun n ↦ le_antisymm
      (by rintro _ ⟨v, hv, rfl⟩; rw [SetLike.mem_coe, mem_bernsteinFreeFiltration_iff] at hv
          simp only [LinearMap.restrictScalars_apply, π, LinearMap.sum_apply, LinearMap.comp_apply,
            LinearMap.proj_apply, LinearMap.toSpanSingleton_apply]
          refine Submodule.sum_mem _ fun i _ ↦ ?_; by_cases hlt : n < deg i
          · rw [show v i = 0 from by
              rw [← Submodule.mem_bot (R := K), ← bernsteinShiftFiltration_lt K σ hlt]; exact hv i,
              zero_smul]; exact zero_mem _
          · have hle : deg i ≤ n := not_lt.mp hlt
            rw [hgen n]; exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hle
              ⟨v i, by simpa [bernsteinShiftFiltration_ge K σ hle] using hv i, rfl⟩))
      (by rw [hgen n]; refine iSup₂_le fun i hi ↦ Submodule.map_le_iff_le_comap.mpr fun a ha ↦ ?_
          refine ⟨Pi.single i a, (mem_bernsteinFreeFiltration_iff K σ deg n _).mpr fun j ↦ ?_,
            by simp [π]⟩
          rw [Pi.single_apply]; split_ifs with hij
          · subst hij; rwa [bernsteinShiftFiltration_ge K σ hi]
          · exact zero_mem _)
  have hsurj : Function.Surjective π := fun x ↦ by
    obtain ⟨n, hn⟩ := exists_mem_module Γ x; rw [← hstrict n] at hn
    obtain ⟨v, _, rfl⟩ := hn; exact ⟨v, rfl⟩
  have hfilt : IsFilteredLinearMap (bernsteinFreeFiltration K σ deg) Γ π :=
    (isFilteredLinearMap_iff _ _ _).mpr fun n v hv ↦ by
      rw [← hstrict n]; exact Submodule.mem_map_of_mem hv
  have hgr : ∀ {Γ' : ℕ → Submodule K M} [IsModuleFiltration (bernsteinFiltration K σ)
        (prev (bernsteinFiltration K σ)) Γ' (modulePrev Γ')]
      (_ : Γ' = pushforwardModuleFiltration (bernsteinFreeFiltration K σ deg) π)
      (hf' : IsFilteredLinearMap (bernsteinFreeFiltration K σ deg) Γ' π),
      Function.Surjective (mapAssociatedGradedModule (bernsteinFiltration K σ) hf') ∧
      Function.Exact (mapAssociatedGradedModule (bernsteinFiltration K σ)
          (isFilteredLinearMap_pullback (bernsteinFreeFiltration K σ deg)
            (LinearMap.ker π).subtype))
        (mapAssociatedGradedModule (bernsteinFiltration K σ) hf') := by
    intro Γ' _ heq hf'; subst heq
    exact ⟨surjective_mapAssociatedGradedModule_pushforward
        (bernsteinFiltration K σ) (bernsteinFreeFiltration K σ deg) π,
      exact_mapAssociatedGradedModule_pullback_pushforward
        (bernsteinFiltration K σ) (bernsteinFreeFiltration K σ deg)
        (LinearMap.exact_iff.mpr (Submodule.range_subtype _).symm)⟩
  obtain ⟨hs, hex⟩ := hgr (by funext n; rw [pushforwardModuleFiltration_def, hstrict n]) hfilt
  exact ⟨r, deg, π, hsurj, hstrict, hfilt, isGoodModuleFiltration_subspace
      (isGoodModuleFiltration_bernsteinFreeFiltration K σ deg) (LinearMap.ker π),
    injective_mapAssociatedGradedModule_subspace (bernsteinFiltration K σ)
      (bernsteinFreeFiltration K σ deg) (LinearMap.ker π), hs, hex⟩

end StrictPresentation

section ConcreteWitnesses
example :
    (2 : WithBot ℕ∞) ≤ TauCeti.globalDimension.{0} (WeylAlgebra ℚ (Fin 2)) ∧
      TauCeti.globalDimension.{0} (WeylAlgebra ℚ (Fin 2)) ≤ 4 := by
  simpa using ⟨card_le_globalDimension ℚ (Fin 2), globalDimension_le_two_mul_card ℚ (Fin 2)⟩
example :
    projectiveDimension (ModuleCat.of (WeylAlgebra ℚ (Fin 2)) (MvPolynomial (Fin 2) ℚ)) = 2 := by
  simpa using projectiveDimension_mvPolynomial ℚ (Fin 2)
example :
    ∃ (r : ℕ) (deg : Fin r → ℕ)
      (π : (Fin r → WeylAlgebra ℚ (Fin 2)) →ₗ[WeylAlgebra ℚ (Fin 2)] MvPolynomial (Fin 2) ℚ),
      Function.Surjective π ∧ ∀ n : ℕ,
        (bernsteinFreeFiltration ℚ (Fin 2) deg n).map (π.restrictScalars ℚ) =
          stdModuleFiltration (bernsteinFiltration ℚ (Fin 2))
            ({1} : Finset (MvPolynomial (Fin 2) ℚ)) n := by
  have htop : Submodule.span (WeylAlgebra ℚ (Fin 2))
      (({1} : Finset (MvPolynomial (Fin 2) ℚ)) : Set (MvPolynomial (Fin 2) ℚ)) = ⊤ := by
    rw [Finset.coe_singleton, eq_top_iff]; intro p _; rw [Submodule.mem_span_singleton]
    refine ⟨ofMvPolynomialX ℚ (Fin 2) p, ?_⟩
    change ofMvPolynomialX ℚ (Fin 2) p • (1 : MvPolynomial (Fin 2) ℚ) = p
    rw [smul_mvPolynomial_def, toPolynomialEndAlgHom_ofMvPolynomialX, LinearMap.mulLeft_apply,
      mul_one]
  have _ := instIsModuleFiltrationStdModuleFiltration (bernsteinFiltration ℚ (Fin 2))
    ({1} : Finset (MvPolynomial (Fin 2) ℚ))
  obtain ⟨r, deg, π, hsurj, hstrict, _⟩ := exists_strict_filtered_free_presentation ℚ (Fin 2)
    (MvPolynomial (Fin 2) ℚ) (stdModuleFiltration (bernsteinFiltration ℚ (Fin 2))
      ({1} : Finset (MvPolynomial (Fin 2) ℚ)))
    (isGoodModuleFiltration_stdModuleFiltration (bernsteinFiltration ℚ (Fin 2)) htop)
  exact ⟨r, deg, π, hsurj, hstrict⟩
end ConcreteWitnesses
end BernsteinShiftsAndStrictPresentations
end PaperLib.WeylAlgebra
