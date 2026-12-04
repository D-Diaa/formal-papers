module

public import PaperLib.Algebra.AntiDendriform.ConnesCocycle
public import PaperLib.Algebra.AntiDendriform.MatchedPair
public import PaperLib.Algebra.AntiDendriform.Coalgebra
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.RingTheory.TensorProduct.Finite

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Duality, Double Constructions, and Matched-Pair Equivalences for Anti-Dendriform Algebras

This module establishes the duality and matched-pair characterization theorems for finitely
generated free anti-dendriform algebras over a commutative ring `R`:

1. **Double construction equivalence**: under `[Invertible (2 : R)]` and
   `[Module.Free R A] [Module.Finite R A]`, for `e : B ≃ₗ[R] Module.Dual R A`, existence of a
   compatible double construction of a commutative Connes cocycle (`HasCompatibleDoubleConnes e`),
   the coadjoint anti-dendriform matched-pair condition, and the dual associative matched-pair
   condition on `AntiDendriformTotal A` and `AntiDendriformTotal B` are equivalent (`List.TFAE` and
   pairwise `_iff`, with field specialization under `[Field k] [NeZero (2 : k)]`).
2. **Coalgebra duality and D-bialgebra characterization**: characteristic-free over any commutative
   ring `R` with `[Module.Free R A] [Module.Finite R A]`, dualizing bilinear operations on `B`
   along `e` yields comultiplications satisfying `IsCoalgebra` iff the operations satisfy the
   anti-dendriform axioms on `B`. For anti-dendriform algebras `A` and `B`, `IsDBialgebra` on `A`,
   `(D1)`–`(D3)` on both `A` and `B`, and the dual associative matched-pair condition are
   equivalent; under `[Invertible (2 : R)]`, all five duality conditions are equivalent.
3. **Nontrivial witnesses**: on `QuadraticNilpotent` over `ℚ`, the anti-diagonal pairing satisfies
   all five conditions while the diagonal pairing satisfies `IsCoalgebra` and fails all five.

## Main declarations

- Transfers: `AntiDendriformTotal.instModuleFree`, `AntiDendriformTotal.instModuleFinite`,
  `totalDualEquiv`, `dualTotalEquiv`, `dualTotalMul`, `doubleInl`, `doubleInr`;
  `NonUnitalAlgebra.IsAssocBimodule.conj`, `AntiDendriformModule.IsRepresentation.conj`,
  `dualActionOn`, `evalEquivOfDual`, `evalDualActionOn`, `isRepresentation_coadjointOn`,
  `isAssocBimodule_coadjointOn_total`.
- Double construction: `HasCompatibleDoubleConnes`, `doubleConstruction_tfae`,
  `doubleConstruction_tfae_of_field`, `hasCompatibleDoubleConnes_iff_isMatchedPair_coadjoint`,
  `isMatchedPair_coadjoint_iff_isAssocMatchedPair_coadjoint`,
  `hasCompatibleDoubleConnes_iff_isAssocMatchedPair_coadjoint`.
- Dual coalgebras & D-bialgebras: `dualizeMul`, `dualComul`, `dualComulDual`, `dualComulSucc`,
  `dualComulPrec`, `dualComulDualSucc`, `dualComulDualPrec`, `isCoalgebra_dualComul_iff`,
  `isCoalgebra_dualComul`, `isCoalgebra_dualComulDual`, `isDBialgebra_matchedPair_tfae`,
  `isDBialgebra_matchedPair_tfae_of_field`, `isDBialgebra_dualComul_iff_compat_and_dual`,
  `isDBialgebra_dualComul_iff_isAssocMatchedPair`, `compat_and_dual_iff_isAssocMatchedPair`,
  `antiDendriformDuality_tfae`, `antiDendriformDuality_tfae_of_field`.
- Witnesses: `QuadraticNilpotent.exists_nontrivial_duality_positive`,
  `QuadraticNilpotent.exists_nontrivial_duality_negative`.
-/

@[expose] public section

open scoped TensorProduct

/-! ### 1. Total-Algebra Module Transfers and Double-Pairing Embeddings -/

namespace AntiDendriformTotal

section FreeFinite
variable {R A : Type*} [CommRing R] [AntiDendriformRing A] [AntiDendriformModule R A]

/-- `AntiDendriformTotal A` is `R`-free whenever `A` is. -/
instance instModuleFree [Module.Free R A] : Module.Free R (AntiDendriformTotal A) :=
  Module.Free.of_equiv (ofTotalLinearEquiv R A)

/-- `AntiDendriformTotal A` is `R`-finite whenever `A` is. -/
instance instModuleFinite [Module.Finite R A] : Module.Finite R (AntiDendriformTotal A) :=
  Module.Finite.equiv (ofTotalLinearEquiv R A)

end FreeFinite

section DoubleMaps
variable (R A : Type*) [CommRing R] [AntiDendriformRing A] [AntiDendriformModule R A]

/-- Canonical `R`-linear equivalence `Module.Dual R (AntiDendriformTotal A) ≃ₗ[R] Module.Dual R A`.
-/
def totalDualEquiv : Module.Dual R (AntiDendriformTotal A) ≃ₗ[R] Module.Dual R A :=
  (ofTotalLinearEquiv R A).dualMap

@[simp, grind =] theorem totalDualEquiv_apply (a : Module.Dual R (AntiDendriformTotal A))
    (x : A) : totalDualEquiv R A a x = a (ofTotal x) := rfl

@[simp, grind =] theorem totalDualEquiv_symm_apply (a : Module.Dual R A)
    (x : AntiDendriformTotal A) : (totalDualEquiv R A).symm a x = a (ofTotal.symm x) := rfl

/-- Left `R`-linear inclusion `x ↦ (ofTotal x, 0)` into
`AntiDendriformTotal A × Module.Dual R (AntiDendriformTotal A)`. -/
def doubleInl : A →ₗ[R] (AntiDendriformTotal A × Module.Dual R (AntiDendriformTotal A)) :=
  (LinearMap.inl R (AntiDendriformTotal A) (Module.Dual R (AntiDendriformTotal A))).comp
    (ofTotalLinearEquiv R A).toLinearMap

@[simp, grind =] theorem doubleInl_apply (x : A) : doubleInl R A x = (ofTotal x, 0) := rfl

section WithDualEquiv
variable {R A} {B : Type*} [AntiDendriformRing B] [AntiDendriformModule R B]
  (e : B ≃ₗ[R] Module.Dual R A)

/-- Canonical `R`-linear equivalence `Module.Dual R (AntiDendriformTotal A) ≃ₗ[R] B`. -/
def dualTotalEquiv : Module.Dual R (AntiDendriformTotal A) ≃ₗ[R] B :=
  (totalDualEquiv R A).trans e.symm

@[simp, grind =] theorem dualTotalEquiv_apply (a : Module.Dual R (AntiDendriformTotal A)) :
    e (dualTotalEquiv e a) = totalDualEquiv R A a := by simp [dualTotalEquiv]

@[simp, grind =] theorem dualTotalEquiv_symm_apply (b : B) (x : AntiDendriformTotal A) :
    (dualTotalEquiv e).symm b x = e b (ofTotal.symm x) := rfl

/-- Total associative multiplication on `Module.Dual R (AntiDendriformTotal A)` transported from
`AntiDendriformRing.dot` on `B` along `dualTotalEquiv e`. -/
def dualTotalMul : Module.Dual R (AntiDendriformTotal A) →ₗ[R]
    Module.Dual R (AntiDendriformTotal A) →ₗ[R] Module.Dual R (AntiDendriformTotal A) :=
  LinearMap.mk₂ R
    (fun a b ↦ (dualTotalEquiv e).symm
      (AntiDendriformRing.dot (dualTotalEquiv e a) (dualTotalEquiv e b)))
    (fun _ _ _ ↦ by rw [map_add, AntiDendriformRing.add_dot, map_add])
    (fun _ _ _ ↦ by rw [map_smul, AntiDendriformModule.smul_dot, map_smul])
    (fun _ _ _ ↦ by rw [map_add, AntiDendriformRing.dot_add, map_add])
    (fun _ _ _ ↦ by rw [map_smul, AntiDendriformModule.dot_smul, map_smul])

/-- Definitional formula for `AntiDendriformTotal.dualTotalMul`. -/
theorem dualTotalMul_def (a b : Module.Dual R (AntiDendriformTotal A)) :
    dualTotalMul e a b = (dualTotalEquiv e).symm
      (AntiDendriformRing.dot (dualTotalEquiv e a) (dualTotalEquiv e b)) := rfl

@[simp, grind =] theorem dualTotalMul_apply (a b : Module.Dual R (AntiDendriformTotal A))
    (x : AntiDendriformTotal A) :
    dualTotalMul e a b x =
      e (AntiDendriformRing.dot (dualTotalEquiv e a) (dualTotalEquiv e b)) (ofTotal.symm x) := rfl

/-- Right `R`-linear inclusion `b ↦ (0, (dualTotalEquiv e).symm b)` into
`AntiDendriformTotal A × Module.Dual R (AntiDendriformTotal A)`. -/
def doubleInr : B →ₗ[R] (AntiDendriformTotal A × Module.Dual R (AntiDendriformTotal A)) :=
  (LinearMap.inr R (AntiDendriformTotal A) (Module.Dual R (AntiDendriformTotal A))).comp
    (dualTotalEquiv e).symm.toLinearMap

@[simp, grind =] theorem doubleInr_apply (b : B) :
    doubleInr e b = (0, (dualTotalEquiv e).symm b) := rfl

end WithDualEquiv
end DoubleMaps
end AntiDendriformTotal

/-! ### 2. Conjugated Dual Regular Actions and Involution Symmetry -/

namespace NonUnitalAlgebra

/-- Transport an associative bimodule `(l, r)` on `V` along a linear equivalence `e : V ≃ₗ[R] W`. -/
theorem IsAssocBimodule.conj {R A V W : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    {l r : A →ₗ[R] Module.End R V} (h : IsAssocBimodule l r) (e : V ≃ₗ[R] W) :
    IsAssocBimodule (e.conj.toLinearMap ∘ₗ l) (e.conj.toLinearMap ∘ₗ r) := by
  rw [isAssocBimodule_iff_apply]
  refine ⟨fun x y w ↦ ?_, fun x y w ↦ ?_, fun x y w ↦ ?_⟩ <;>
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.conj_apply]
  · rw [e.symm_apply_apply, h.left_mul_apply]
  · rw [e.symm_apply_apply, h.right_mul_apply]
  · rw [e.symm_apply_apply, e.symm_apply_apply, h.left_right_apply]

end NonUnitalAlgebra

namespace AntiDendriformModule

section EvalDualActions
variable {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B]

/-- Transfer a dual operator family `f : A →ₗ[R] Module.End R A` onto `B` along
`e : B ≃ₗ[R] Module.Dual R A`. -/
def dualActionOn (e : B ≃ₗ[R] Module.Dual R A) (f : A →ₗ[R] Module.End R A) :
    A →ₗ[R] Module.End R B :=
  e.symm.conj.toLinearMap ∘ₗ dualAction f

/-- Definitional formula for `AntiDendriformModule.dualActionOn`. -/
theorem dualActionOn_def (e : B ≃ₗ[R] Module.Dual R A) (f : A →ₗ[R] Module.End R A) :
    dualActionOn e f = e.symm.conj.toLinearMap ∘ₗ dualAction f := rfl

@[simp, grind =] theorem apply_dualActionOn (e : B ≃ₗ[R] Module.Dual R A)
    (f : A →ₗ[R] Module.End R A) (x y : A) (b : B) :
    e (dualActionOn e f x b) y = e b (f x y) := by simp [dualActionOn_def]

@[simp, grind =] theorem dualActionOn_zero (e : B ≃ₗ[R] Module.Dual R A) :
    dualActionOn e 0 = 0 := by ext x b; apply e.injective; ext y; simp

@[simp, grind =] theorem dualActionOn_add (e : B ≃ₗ[R] Module.Dual R A)
    (f g : A →ₗ[R] Module.End R A) :
    dualActionOn e (f + g) = dualActionOn e f + dualActionOn e g := by
  ext x b; apply e.injective; ext y; simp

@[simp, grind =] theorem dualActionOn_neg (e : B ≃ₗ[R] Module.Dual R A)
    (f : A →ₗ[R] Module.End R A) : dualActionOn e (-f) = -dualActionOn e f := by
  ext x b; apply e.injective; ext y; simp

/-- Canonical `R`-linear equivalence `A ≃ₗ[R] Module.Dual R B` induced by `Module.evalEquiv R A`
and `e : B ≃ₗ[R] Module.Dual R A` when `A` is reflexive. -/
noncomputable def evalEquivOfDual [Module.IsReflexive R A] (e : B ≃ₗ[R] Module.Dual R A) :
    A ≃ₗ[R] Module.Dual R B := (Module.evalEquiv R A).trans e.dualMap

/-- Definitional formula for `AntiDendriformModule.evalEquivOfDual`. -/
theorem evalEquivOfDual_def [Module.IsReflexive R A] (e : B ≃ₗ[R] Module.Dual R A) :
    evalEquivOfDual e = (Module.evalEquiv R A).trans e.dualMap := rfl

@[simp, grind =] theorem evalEquivOfDual_apply [Module.IsReflexive R A]
    (e : B ≃ₗ[R] Module.Dual R A) (x : A) (b : B) : evalEquivOfDual e x b = e b x := rfl

/-- Transfer a dual operator family `g : B →ₗ[R] Module.End R B` onto `A` via
`evalEquivOfDual e : A ≃ₗ[R] Module.Dual R B`. -/
noncomputable def evalDualActionOn [Module.IsReflexive R A] (e : B ≃ₗ[R] Module.Dual R A)
    (g : B →ₗ[R] Module.End R B) : B →ₗ[R] Module.End R A := dualActionOn (evalEquivOfDual e) g

/-- Definitional formula for `AntiDendriformModule.evalDualActionOn`. -/
theorem evalDualActionOn_def [Module.IsReflexive R A] (e : B ≃ₗ[R] Module.Dual R A)
    (g : B →ₗ[R] Module.End R B) :
    evalDualActionOn e g = dualActionOn (evalEquivOfDual e) g := rfl

@[simp, grind =] theorem apply_evalDualActionOn [Module.IsReflexive R A]
    (e : B ≃ₗ[R] Module.Dual R A) (g : B →ₗ[R] Module.End R B) (b₁ b₂ : B) (x : A) :
    e b₁ (evalDualActionOn e g b₂ x) = e (g b₂ b₁) x := by
  simpa only [evalDualActionOn_def, evalEquivOfDual_apply] using
    apply_dualActionOn (evalEquivOfDual e) g b₂ b₁ x

@[simp, grind =] theorem evalDualActionOn_zero [Module.IsReflexive R A]
    (e : B ≃ₗ[R] Module.Dual R A) : evalDualActionOn e 0 = 0 := by simp [evalDualActionOn_def]

@[simp, grind =] theorem evalDualActionOn_add [Module.IsReflexive R A]
    (e : B ≃ₗ[R] Module.Dual R A) (g₁ g₂ : B →ₗ[R] Module.End R B) :
    evalDualActionOn e (g₁ + g₂) = evalDualActionOn e g₁ + evalDualActionOn e g₂ := by
  simp [evalDualActionOn_def]

@[simp, grind =] theorem evalDualActionOn_neg [Module.IsReflexive R A]
    (e : B ≃ₗ[R] Module.Dual R A) (g : B →ₗ[R] Module.End R B) :
    evalDualActionOn e (-g) = -evalDualActionOn e g := by simp [evalDualActionOn_def]

/-- `evalEquivOfDual` is involutive when both `A` and `B` are reflexive. -/
@[simp] theorem evalEquivOfDual_evalEquivOfDual [Module.IsReflexive R A] [Module.IsReflexive R B]
    (e : B ≃ₗ[R] Module.Dual R A) : evalEquivOfDual (evalEquivOfDual e) = e := by ext b x; rfl

/-- Applying `evalDualActionOn` to `evalEquivOfDual e` recovers `dualActionOn e`. -/
@[simp] theorem evalDualActionOn_evalEquivOfDual [Module.IsReflexive R A] [Module.IsReflexive R B]
    (e : B ≃ₗ[R] Module.Dual R A) (f : A →ₗ[R] Module.End R A) :
    evalDualActionOn (evalEquivOfDual e) f = dualActionOn e f := by
  rw [evalDualActionOn_def, evalEquivOfDual_evalEquivOfDual]

end EvalDualActions

/-- Transport a representation `(lSucc, rSucc, lPrec, rPrec)` on `V` along `e : V ≃ₗ[R] W`. -/
theorem IsRepresentation.conj {R A V W : Type*} [CommRing R] [AntiDendriformRing A]
    [AntiDendriformModule R A] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    {lSucc rSucc lPrec rPrec : A →ₗ[R] Module.End R V}
    (h : IsRepresentation lSucc rSucc lPrec rPrec) (e : V ≃ₗ[R] W) :
    IsRepresentation (e.conj.toLinearMap ∘ₗ lSucc) (e.conj.toLinearMap ∘ₗ rSucc)
      (e.conj.toLinearMap ∘ₗ lPrec) (e.conj.toLinearMap ∘ₗ rPrec) := by
  have hc {φ ψ : Module.End R V} (hfg : φ = ψ) (w : W) :
      e (φ (e.symm w)) = e (ψ (e.symm w)) := by rw [hfg]
  refine ⟨fun x y ↦ ⟨?_, ?_, ?_⟩, fun x y ↦ ⟨?_, ?_, ?_⟩, fun x y ↦ ⟨?_, ?_, ?_⟩,
    fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩ <;>
    ext w <;> simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.add_apply,
      LinearEquiv.coe_coe, LinearEquiv.conj_apply]
  · simpa using hc (h.lSucc_comp_lSucc x y) w
  · simpa using hc (h.r1 x y).2.1 w
  · simpa using hc (h.r1 x y).2.2 w
  · simpa using hc (h.r2 x y).1 w
  · simpa using hc (h.r2 x y).2.1 w
  · simpa using hc (h.r2 x y).2.2 w
  · simpa using hc (h.r3 x y).1 w
  · simpa using hc (h.r3 x y).2.1 w
  · simpa using hc (h.r3 x y).2.2 w
  · simpa using hc (h.lPrec_succ x y) w
  · simpa using hc (h.rPrec_comp_rSucc x y) w
  · simpa using hc (h.rPrec_comp_lSucc x y) w

section CoadjointOn
variable {R A B : Type*} [CommRing R] [AntiDendriformRing A] [AntiDendriformModule R A]
  [AntiDendriformRing B] [AntiDendriformModule R B] (e : B ≃ₗ[R] Module.Dual R A)

/-- Dual regular representation of `A` transported onto `B` via `e : B ≃ₗ[R] Module.Dual R A`. -/
theorem isRepresentation_coadjointOn :
    IsRepresentation (-dualActionOn e (rDot R (A := A))) (dualActionOn e (lPrec R (A := A)))
      (dualActionOn e (rSucc R (A := A))) (-dualActionOn e (lDot R (A := A))) := by
  have hc := (isRepresentation_coadjoint R A).conj e.symm
  simpa only [LinearMap.comp_neg, LinearMap.comp_add, rDot_eq_rSucc_add_rPrec,
    lDot_eq_lSucc_add_lPrec, dualAction_add, dualActionOn_def, dualActionOn_add,
    add_comm (dualAction (rSucc R)) (dualAction (rPrec R)),
    add_comm (dualAction (lSucc R)) (dualAction (lPrec R))] using hc

/-- Dual associative bimodule `(-rPrec*, -lSucc*)` of `AntiDendriformTotal A` on
`AntiDendriformTotal B`. -/
theorem isAssocBimodule_coadjointOn_total :
    NonUnitalAlgebra.IsAssocBimodule
      (AntiDendriformTotal.liftTotalEnd (-dualActionOn e (rPrec R (A := A))))
      (AntiDendriformTotal.liftTotalEnd (-dualActionOn e (lSucc R (A := A)))) := by
  have hb := (isAssocBimodule_coadjoint_neg R A).conj
    (e.symm.trans (AntiDendriformTotal.ofTotalLinearEquiv R B))
  have h1 (f : A →ₗ[R] Module.End R A) :
      (e.symm.trans (AntiDendriformTotal.ofTotalLinearEquiv R B)).conj.toLinearMap ∘ₗ
        AntiDendriformTotal.liftAction (-dualAction f) =
      AntiDendriformTotal.liftTotalEnd (-dualActionOn e f) := by
    ext x b; apply AntiDendriformTotal.ofTotal.symm.injective
    simp [AntiDendriformTotal.liftTotalEnd_apply, AntiDendriformTotal.liftAction_apply,
      dualActionOn_def]
  rwa [h1, h1] at hb

/-- Eval-transferred dual associative bimodule `(-rPrec_B^*, -lSucc_B^*)` of
`AntiDendriformTotal B` on `AntiDendriformTotal A`. -/
theorem isAssocBimodule_evalCoadjointOn_total [Module.IsReflexive R A] :
    NonUnitalAlgebra.IsAssocBimodule
      (AntiDendriformTotal.liftTotalEnd (-evalDualActionOn e (rPrec R (A := B))))
      (AntiDendriformTotal.liftTotalEnd (-evalDualActionOn e (lSucc R (A := B)))) :=
  isAssocBimodule_coadjointOn_total (evalEquivOfDual e)

end CoadjointOn
end AntiDendriformModule

/-! ### 3. Double Construction and Matched-Pair Equivalence -/

namespace AntiDendriform

open AntiDendriformRing AntiDendriformModule AntiDendriformTotal NonUnitalAlgebra

local notation "DoubleSpace(" K ", " X ")" =>
  AntiDendriformTotal X × Module.Dual K (AntiDendriformTotal X)

local notation "CoadjMP(" K ", " X ", " Y ", " φ ")" =>
  IsMatchedPair
    (-dualActionOn φ (rDot K (A := X))) (dualActionOn φ (lPrec K (A := X)))
    (dualActionOn φ (rSucc K (A := X))) (-dualActionOn φ (lDot K (A := X)))
    (-evalDualActionOn φ (rDot K (A := Y))) (evalDualActionOn φ (lPrec K (A := Y)))
    (evalDualActionOn φ (rSucc K (A := Y))) (-evalDualActionOn φ (lDot K (A := Y)))

local notation "CoadjAssocMP(" K ", " X ", " Y ", " φ ")" =>
  IsAssocMatchedPair
    (liftTotalEnd (-dualActionOn φ (rPrec K (A := X))))
    (liftTotalEnd (-dualActionOn φ (lSucc K (A := X))))
    (liftTotalEnd (-evalDualActionOn φ (rPrec K (A := Y))))
    (liftTotalEnd (-evalDualActionOn φ (lSucc K (A := Y))))

section DoubleConstructionEquiv

variable {R A B : Type*} [CommRing R]
  [AntiDendriformRing A] [AntiDendriformModule R A]
  [AntiDendriformRing B] [AntiDendriformModule R B]

/-- Existence of a double construction of the commutative Connes cocycle on
`AntiDendriformTotal A × Module.Dual R (AntiDendriformTotal A)` whose Connes-compatible
anti-dendriform structure contains `A` and `B` as anti-dendriform subalgebras via `doubleInl R A`
and `doubleInr e`. -/
def HasCompatibleDoubleConnes [Invertible (2 : R)] [Module.Free R A] [Module.Finite R A]
    (e : B ≃ₗ[R] Module.Dual R A) : Prop :=
  ∃ mulD : DoubleSpace(R, A) →ₗ[R] DoubleSpace(R, A) →ₗ[R] DoubleSpace(R, A),
    ∃ h : IsDoubleConnesConstruction (dualTotalMul e) mulD,
      let _ := h.antiDendriformRing; let _ := h.antiDendriformModule
      (doubleInl R A).IsAntiDendriformHom ∧ (doubleInr e).IsAntiDendriformHom

/-- Definitional formula for `AntiDendriform.HasCompatibleDoubleConnes`. -/
theorem hasCompatibleDoubleConnes_def [Invertible (2 : R)] [Module.Free R A] [Module.Finite R A]
    (e : B ≃ₗ[R] Module.Dual R A) :
    HasCompatibleDoubleConnes e =
      (∃ mulD : DoubleSpace(R, A) →ₗ[R] DoubleSpace(R, A) →ₗ[R] DoubleSpace(R, A),
        ∃ h : IsDoubleConnesConstruction (dualTotalMul e) mulD,
          let _ := h.antiDendriformRing; let _ := h.antiDendriformModule
          (doubleInl R A).IsAntiDendriformHom ∧ (doubleInr e).IsAntiDendriformHom) := rfl

@[simp, grind =] theorem hasCompatibleDoubleConnes_iff [Invertible (2 : R)] [Module.Free R A]
    [Module.Finite R A] (e : B ≃ₗ[R] Module.Dual R A) :
    HasCompatibleDoubleConnes e ↔
      ∃ mulD : DoubleSpace(R, A) →ₗ[R] DoubleSpace(R, A) →ₗ[R] DoubleSpace(R, A),
        ∃ h : IsDoubleConnesConstruction (dualTotalMul e) mulD,
          let _ := h.antiDendriformRing; let _ := h.antiDendriformModule
          (doubleInl R A).IsAntiDendriformHom ∧ (doubleInr e).IsAntiDendriformHom := Iff.rfl

private lemma total_coadjointOn_l_eq (e : B ≃ₗ[R] Module.Dual R A) :
    (-dualActionOn e (rDot R (A := A))) + dualActionOn e (rSucc R (A := A)) =
      -dualActionOn e (rPrec R (A := A)) := by
  rw [rDot_eq_rSucc_add_rPrec, dualActionOn_add]; abel

private lemma total_coadjointOn_r_eq (e : B ≃ₗ[R] Module.Dual R A) :
    dualActionOn e (lPrec R (A := A)) + (-dualActionOn e (lDot R (A := A))) =
      -dualActionOn e (lSucc R (A := A)) := by
  rw [lDot_eq_lSucc_add_lPrec, dualActionOn_add]; abel

/-- Direction `(ii) ⇒ (iii)` of the double construction equivalence (characteristic-free). -/
theorem isAssocMatchedPair_coadjoint_of_isMatchedPair [Module.IsReflexive R A]
    (e : B ≃ₗ[R] Module.Dual R A) (hMP : CoadjMP(R, A, B, e)) :
    CoadjAssocMP(R, A, B, e) := by
  have h := hMP.isAssocMatchedPair_dot
  rwa [total_coadjointOn_l_eq, total_coadjointOn_r_eq, evalDualActionOn_def, evalDualActionOn_def,
    evalDualActionOn_def, evalDualActionOn_def, total_coadjointOn_l_eq,
    total_coadjointOn_r_eq] at h

private noncomputable def doubleMulOfBicrossed [Module.IsReflexive R A]
    (e : B ≃ₗ[R] Module.Dual R A) :
    DoubleSpace(R, A) →ₗ[R] DoubleSpace(R, A) →ₗ[R] DoubleSpace(R, A) :=
  let eP : DoubleSpace(R, A) ≃ₗ[R] (AntiDendriformTotal A × AntiDendriformTotal B) :=
    LinearEquiv.prodCongr (LinearEquiv.refl R _)
      ((dualTotalEquiv e).trans (ofTotalLinearEquiv R B))
  let bmul := bicrossedMul
    (liftTotalEnd (-dualActionOn e (rPrec R (A := A))))
    (liftTotalEnd (-dualActionOn e (lSucc R (A := A))))
    (liftTotalEnd (-evalDualActionOn e (rPrec R (A := B))))
    (liftTotalEnd (-evalDualActionOn e (lSucc R (A := B))))
  ((bmul.comp eP.toLinearMap).compl₂ eP.toLinearMap).compr₂ eP.symm.toLinearMap

private theorem doubleMulOfBicrossed_apply [Module.IsReflexive R A]
    (e : B ≃ₗ[R] Module.Dual R A)
    (x y : AntiDendriformTotal A) (a b : Module.Dual R (AntiDendriformTotal A)) :
    doubleMulOfBicrossed e (x, a) (y, b) =
      (ofTotal (dot (ofTotal.symm x) (ofTotal.symm y) -
          evalDualActionOn e (rPrec R (A := B)) (dualTotalEquiv e a) (ofTotal.symm y) -
          evalDualActionOn e (lSucc R (A := B)) (dualTotalEquiv e b) (ofTotal.symm x)),
       (dualTotalEquiv e).symm (dot (dualTotalEquiv e a) (dualTotalEquiv e b) -
          dualActionOn e (rPrec R (A := A)) (ofTotal.symm x) (dualTotalEquiv e b) -
          dualActionOn e (lSucc R (A := A)) (ofTotal.symm y) (dualTotalEquiv e a))) := by
  apply Prod.ext <;> simp only [doubleMulOfBicrossed, LinearMap.compr₂_apply,
    LinearMap.compl₂_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.prodCongr_apply,
    LinearEquiv.refl_apply, LinearEquiv.trans_apply, ofTotalLinearEquiv_apply, bicrossedMul_apply,
    liftTotalEnd_apply, ofTotal_symm_ofTotal, LinearMap.neg_apply, LinearEquiv.prodCongr_symm,
    LinearEquiv.refl_symm, LinearEquiv.trans_symm, ofTotalLinearEquiv_symm_apply]
  · apply ofTotal.symm.injective
    simp only [ofTotal_symm_ofTotal, symm_add, symm_mul]; abel
  · simp only [symm_add, symm_mul, ofTotal_symm_ofTotal, map_add, map_neg, map_sub]; abel

private theorem doublePairing_doubleMulOfBicrossed [Module.IsReflexive R A]
    (e : B ≃ₗ[R] Module.Dual R A) (u v w : DoubleSpace(R, A)) :
    doublePairing R (AntiDendriformTotal A) (doubleMulOfBicrossed e u v) w +
      doublePairing R (AntiDendriformTotal A) (doubleMulOfBicrossed e v w) u +
      doublePairing R (AntiDendriformTotal A) (doubleMulOfBicrossed e w u) v = 0 := by
  rcases u with ⟨x, a⟩; rcases v with ⟨y, b⟩; rcases w with ⟨z, c⟩
  simp only [doubleMulOfBicrossed_apply, doublePairing_apply]
  have ht (t : Module.Dual R (AntiDendriformTotal A)) (m : A) :
      t (ofTotal m) = e (dualTotalEquiv e t) m := by rw [dualTotalEquiv_apply, totalDualEquiv_apply]
  have h1 (p q : AntiDendriformTotal A) (r s t : Module.Dual R (AntiDendriformTotal A)) :
      t (ofTotal (dot (ofTotal.symm p) (ofTotal.symm q) -
          evalDualActionOn e (rPrec R (A := B)) (dualTotalEquiv e r) (ofTotal.symm q) -
          evalDualActionOn e (lSucc R (A := B)) (dualTotalEquiv e s) (ofTotal.symm p))) =
      e (dualTotalEquiv e t) (dot (ofTotal.symm p) (ofTotal.symm q)) -
        e (prec (dualTotalEquiv e t) (dualTotalEquiv e r)) (ofTotal.symm q) -
        e (succ (dualTotalEquiv e s) (dualTotalEquiv e t)) (ofTotal.symm p) := by
    simp only [ht, map_sub, apply_evalDualActionOn, rPrec_apply, lSucc_apply]
  have h2 (p q t : AntiDendriformTotal A) (r s : Module.Dual R (AntiDendriformTotal A)) :
      ((dualTotalEquiv e).symm (dot (dualTotalEquiv e r) (dualTotalEquiv e s) -
          dualActionOn e (rPrec R (A := A)) (ofTotal.symm p) (dualTotalEquiv e s) -
          dualActionOn e (lSucc R (A := A)) (ofTotal.symm q) (dualTotalEquiv e r))) t =
      e (dot (dualTotalEquiv e r) (dualTotalEquiv e s)) (ofTotal.symm t) -
        e (dualTotalEquiv e s) (prec (ofTotal.symm t) (ofTotal.symm p)) -
        e (dualTotalEquiv e r) (succ (ofTotal.symm q) (ofTotal.symm t)) := by
    simp only [dualTotalEquiv_symm_apply, map_sub, LinearMap.sub_apply, apply_dualActionOn,
      rPrec_apply, lSucc_apply]
  rw [h1 x y a b c, h2 x y z a b, h1 y z b c a, h2 y z x b c, h1 z x c a b, h2 z x y c a]
  simp only [dot_def, map_add, LinearMap.add_apply]; abel

/-- Direction `(iii) ⇒ (i)` of the double construction equivalence. -/
theorem hasCompatibleDoubleConnes_of_isAssocMatchedPair
    [Invertible (2 : R)] [Module.Free R A] [Module.Finite R A] (e : B ≃ₗ[R] Module.Dual R A)
    (hMP : CoadjAssocMP(R, A, B, e)) : HasCompatibleDoubleConnes e := by
  let mulD := doubleMulOfBicrossed e
  have hassoc_dual (a b c : Module.Dual R (AntiDendriformTotal A)) :
      dualTotalMul e (dualTotalMul e a b) c = dualTotalMul e a (dualTotalMul e b c) := by
    simp only [dualTotalMul_def, LinearEquiv.apply_symm_apply, dot_assoc]
  have hassoc_D : ∀ u v w, mulD (mulD u v) w = mulD u (mulD v w) := by
    let eP : DoubleSpace(R, A) ≃ₗ[R] (AntiDendriformTotal A × AntiDendriformTotal B) :=
      LinearEquiv.prodCongr (LinearEquiv.refl R _)
        ((dualTotalEquiv e).trans (ofTotalLinearEquiv R B))
    have hev (p q) : eP (mulD p q) = bicrossedMul
        (liftTotalEnd (-dualActionOn e (rPrec R (A := A))))
        (liftTotalEnd (-dualActionOn e (lSucc R (A := A))))
        (liftTotalEnd (-evalDualActionOn e (rPrec R (A := B))))
        (liftTotalEnd (-evalDualActionOn e (lSucc R (A := B)))) (eP p) (eP q) :=
      eP.apply_symm_apply _
    intro u v w; apply eP.injective
    rw [hev, hev, hev, hev]; exact isAssocMatchedPair_iff_assoc.mp hMP (eP u) (eP v) (eP w)
  have hinl (x y : AntiDendriformTotal A) : mulD (x, 0) (y, 0) = (x * y, 0) :=
    Prod.ext (ofTotal.symm.injective <| by simp [mulD, doubleMulOfBicrossed_apply])
      (by ext w; simp [mulD, doubleMulOfBicrossed_apply])
  have hinr (a b : Module.Dual R (AntiDendriformTotal A)) :
      mulD (0, a) (0, b) = (0, dualTotalMul e a b) :=
    Prod.ext (ofTotal.symm.injective <| by simp [mulD, doubleMulOfBicrossed_apply])
      (by ext w; simp [mulD, doubleMulOfBicrossed_apply])
  have hD : IsDoubleConnesConstruction (dualTotalMul e) mulD :=
    ⟨hassoc_dual, hassoc_D, hinl, hinr, doublePairing_doubleMulOfBicrossed e⟩
  let _ := hD.antiDendriformRing; let _ := hD.antiDendriformModule
  have hspec := hD.connesCompatible_spec
  have hsep := separatingLeft_doublePairing R (AntiDendriformTotal A)
  refine ⟨mulD, hD, ⟨fun x y ↦ sub_eq_zero.mp <| hsep _ fun ⟨z, c⟩ ↦ ?_,
      fun x y ↦ sub_eq_zero.mp <| hsep _ fun ⟨z, c⟩ ↦ ?_⟩,
    ⟨fun a b ↦ sub_eq_zero.mp <| hsep _ fun ⟨z, c⟩ ↦ ?_,
      fun a b ↦ sub_eq_zero.mp <| hsep _ fun ⟨z, c⟩ ↦ ?_⟩⟩
  · simp only [map_sub, LinearMap.sub_apply, doubleInl_apply, sub_eq_zero]
    rw [hspec.1]; simp [mulD, doubleMulOfBicrossed_apply, doublePairing_apply]
  · simp only [map_sub, LinearMap.sub_apply, doubleInl_apply, sub_eq_zero]
    rw [hspec.2]; simp [mulD, doubleMulOfBicrossed_apply, doublePairing_apply]
  · simp only [map_sub, LinearMap.sub_apply, doubleInr_apply, sub_eq_zero]
    rw [hspec.1]; simp [mulD, doubleMulOfBicrossed_apply, doublePairing_apply]
  · simp only [map_sub, LinearMap.sub_apply, doubleInr_apply, sub_eq_zero]
    rw [hspec.2]; simp [mulD, doubleMulOfBicrossed_apply, doublePairing_apply]

private lemma eq_of_doublePairing_inl_inr [Module.IsReflexive R A]
    (e : B ≃ₗ[R] Module.Dual R A) {u v : A × B}
    (h₁ : ∀ z : A, e u.2 z = e v.2 z) (h₂ : ∀ c : B, e c u.1 = e c v.1) : u = v :=
  Prod.ext ((evalEquivOfDual e).injective <| LinearMap.ext h₂) (e.injective <| LinearMap.ext h₁)

/-- Direction `(i) ⇒ (ii)` of the double construction equivalence. -/
theorem isMatchedPair_coadjoint_of_hasCompatibleDoubleConnes
    [Invertible (2 : R)] [Module.Free R A] [Module.Finite R A] (e : B ≃ₗ[R] Module.Dual R A)
    (hEx : HasCompatibleDoubleConnes e) : CoadjMP(R, A, B, e) := by
  rcases hEx with ⟨mulD, h, hinl, hinr⟩
  let instR := h.antiDendriformRing; let _ := h.antiDendriformModule
  have hspec := h.connesCompatible_spec
  let eP : (A × B) ≃ₗ[R] DoubleSpace(R, A) :=
    LinearEquiv.prodCongr (ofTotalLinearEquiv R A) (dualTotalEquiv e).symm
  have heP_inl (x : A) : eP (x, 0) = doubleInl R A x := by simp [eP]
  have heP_inr (b : B) : eP (0, b) = doubleInr e b := by
    have h0 : ofTotal (0 : A) = 0 := (ofTotalLinearEquiv R A).map_zero; simp [eP, h0]
  let succP (u v : A × B) : A × B := eP.symm (@succ _ instR (eP u) (eP v))
  let precP (u v : A × B) : A × B := eP.symm (@prec _ instR (eP u) (eP v))
  have hsp (u v w : A × B) : doublePairing R (AntiDendriformTotal A) (eP (succP u v)) (eP w) =
      -doublePairing R (AntiDendriformTotal A) (eP v) (mulD (eP w) (eP u)) := by
    simpa [succP] using hspec.1 (eP u) (eP v) (eP w)
  have hpp (u v w : A × B) : doublePairing R (AntiDendriformTotal A) (eP (precP u v)) (eP w) =
      -doublePairing R (AntiDendriformTotal A) (eP u) (mulD (eP v) (eP w)) := by
    simpa [precP] using hspec.2 (eP u) (eP v) (eP w)
  have hs_inl (x y : A) : succP (x, 0) (y, 0) = (succ x y, 0) :=
    eP.injective <| by simp only [succP, LinearEquiv.apply_symm_apply, heP_inl, hinl.map_succ]
  have hp_inl (x y : A) : precP (x, 0) (y, 0) = (prec x y, 0) :=
    eP.injective <| by simp only [precP, LinearEquiv.apply_symm_apply, heP_inl, hinl.map_prec]
  have hs_inr (a b : B) : succP (0, a) (0, b) = (0, succ a b) :=
    eP.injective <| by simp only [succP, LinearEquiv.apply_symm_apply, heP_inr, hinr.map_succ]
  have hp_inr (a b : B) : precP (0, a) (0, b) = (0, prec a b) :=
    eP.injective <| by simp only [precP, LinearEquiv.apply_symm_apply, heP_inr, hinr.map_prec]
  have hs_xr (x : A) (b : B) : succP (x, 0) (0, b) =
      (evalDualActionOn e (lPrec R (A := B)) b x, (-dualActionOn e (rDot R (A := A))) x b) := by
    refine eq_of_doublePairing_inl_inr e (fun z ↦ ?_) (fun c ↦ ?_)
    · simpa [eP, heP_inl, heP_inr, h.inl_mul] using hsp (x, 0) (0, b) (z, 0)
    · have hp2 := hpp (0, b) (0, c) (x, 0); rw [hp_inr] at hp2
      simpa [eP, heP_inl, heP_inr] using (hsp (x, 0) (0, b) (0, c)).trans hp2.symm
  have hs_rx (a : B) (y : A) : succP (0, a) (y, 0) =
      ((-evalDualActionOn e (rDot R (A := B))) a y, dualActionOn e (lPrec R (A := A)) y a) := by
    refine eq_of_doublePairing_inl_inr e (fun z ↦ ?_) (fun c ↦ ?_)
    · have hp2 := hpp (y, 0) (z, 0) (0, a); rw [hp_inl] at hp2
      simpa [eP, heP_inl, heP_inr] using (hsp (0, a) (y, 0) (z, 0)).trans hp2.symm
    · have hp1 := hsp (0, a) (y, 0) (0, c); rw [heP_inr c, heP_inr a] at hp1
      simpa [eP, heP_inl, heP_inr, h.inr_mul] using hp1
  have hp_xr (x : A) (b : B) : precP (x, 0) (0, b) =
      ((-evalDualActionOn e (lDot R (A := B))) b x, dualActionOn e (rSucc R (A := A)) x b) := by
    refine eq_of_doublePairing_inl_inr e (fun z ↦ ?_) (fun c ↦ ?_)
    · have hp2 := hsp (z, 0) (x, 0) (0, b); rw [hs_inl] at hp2
      simpa [eP, heP_inl, heP_inr] using (hpp (x, 0) (0, b) (z, 0)).trans hp2.symm
    · have hp1 := hpp (x, 0) (0, b) (0, c); rw [heP_inr b, heP_inr c] at hp1
      simpa [eP, heP_inl, heP_inr, h.inr_mul] using hp1
  have hp_rx (a : B) (y : A) : precP (0, a) (y, 0) =
      (evalDualActionOn e (rSucc R (A := B)) a y, (-dualActionOn e (lDot R (A := A))) y a) := by
    refine eq_of_doublePairing_inl_inr e (fun z ↦ ?_) (fun c ↦ ?_)
    · simpa [eP, heP_inl, heP_inr, h.inl_mul] using hpp (0, a) (y, 0) (z, 0)
    · have hp2 := hsp (0, c) (0, a) (y, 0); rw [hs_inr] at hp2
      simpa [eP, heP_inl, heP_inr] using (hpp (0, a) (y, 0) (0, c)).trans hp2.symm
  have hsplit (x : A) (a : B) : (x, a) = (x, 0) + (0, a) := by ext <;> simp
  have hsl (u₁ u₂ v) : succP (u₁ + u₂) v = succP u₁ v + succP u₂ v := by
    simp only [succP, map_add, @add_succ _ instR]
  have hsr (u v₁ v₂) : succP u (v₁ + v₂) = succP u v₁ + succP u v₂ := by
    simp only [succP, map_add, @succ_add _ instR]
  have hpl (u₁ u₂ v) : precP (u₁ + u₂) v = precP u₁ v + precP u₂ v := by
    simp only [precP, map_add, @add_prec _ instR]
  have hpr (u v₁ v₂) : precP u (v₁ + v₂) = precP u v₁ + precP u v₂ := by
    simp only [precP, map_add, @prec_add _ instR]
  have hsucc_eq (u v : A × B) : succP u v = bicrossedSucc
      (-dualActionOn e (rDot R (A := A))) (dualActionOn e (lPrec R (A := A)))
      (-evalDualActionOn e (rDot R (A := B))) (evalDualActionOn e (lPrec R (A := B))) u v := by
    rcases u with ⟨x, a⟩; rcases v with ⟨y, b⟩
    conv_lhs => rw [hsplit x a, hsplit y b, hsl, hsr, hsr, hs_inl, hs_xr, hs_rx, hs_inr]
    ext <;> simp [bicrossedSucc_apply] <;> abel
  have hprec_eq (u v : A × B) : precP u v = bicrossedPrec
      (dualActionOn e (rSucc R (A := A))) (-dualActionOn e (lDot R (A := A)))
      (evalDualActionOn e (rSucc R (A := B))) (-evalDualActionOn e (lDot R (A := B))) u v := by
    rcases u with ⟨x, a⟩; rcases v with ⟨y, b⟩
    conv_lhs => rw [hsplit x a, hsplit y b, hpl, hpr, hpr, hp_inl, hp_xr, hp_rx, hp_inr]
    ext <;> simp [bicrossedPrec_apply] <;> abel
  rw [isMatchedPair_iff_bicrossed]
  exact ⟨{ toAddCommGroup := Prod.instAddCommGroup
           prec := precP, succ := succP
           add_prec := hpl, prec_add := hpr, add_succ := hsl, succ_add := hsr
           succ_succ := fun u v w ↦ eP.injective <| by
             simp only [succP, precP, map_neg, map_add, LinearEquiv.apply_symm_apply]
             exact @succ_succ _ instR (eP u) (eP v) (eP w)
           succ_eq_neg_prec_dot := fun u v w ↦ eP.injective <| by
             simp only [succP, precP, map_neg, map_add, LinearEquiv.apply_symm_apply]
             exact @succ_eq_neg_prec_dot _ instR (eP u) (eP v) (eP w)
           prec_prec := fun u v w ↦ eP.injective <| by
             simp only [succP, precP, LinearEquiv.apply_symm_apply]
             exact @prec_prec _ instR (eP u) (eP v) (eP w)
           succ_prec := fun u v w ↦ eP.injective <| by
             simp only [succP, precP, LinearEquiv.apply_symm_apply]
             exact @succ_prec _ instR (eP u) (eP v) (eP w) },
    rfl, hsucc_eq, hprec_eq⟩

/-- **Double construction equivalence**: for finitely generated free anti-dendriform `R`-algebras
`A` and `B` equipped with `e : B ≃ₗ[R] Module.Dual R A` over a commutative ring `R` with
`[Invertible (2 : R)]`, existence of a compatible double Connes construction, the coadjoint
anti-dendriform matched-pair condition, and the dual associative matched-pair condition are
equivalent. -/
theorem doubleConstruction_tfae [Invertible (2 : R)] [Module.Free R A] [Module.Finite R A]
    (e : B ≃ₗ[R] Module.Dual R A) :
    List.TFAE [HasCompatibleDoubleConnes e, CoadjMP(R, A, B, e), CoadjAssocMP(R, A, B, e)] := by
  tfae_have 1 → 2 := isMatchedPair_coadjoint_of_hasCompatibleDoubleConnes e
  tfae_have 2 → 3 := isAssocMatchedPair_coadjoint_of_isMatchedPair e
  tfae_have 3 → 1 := hasCompatibleDoubleConnes_of_isAssocMatchedPair e
  tfae_finish

/-- Pairwise equivalence `(i) ↔ (ii)` of the double construction theorem. -/
theorem hasCompatibleDoubleConnes_iff_isMatchedPair_coadjoint
    [Invertible (2 : R)] [Module.Free R A] [Module.Finite R A] (e : B ≃ₗ[R] Module.Dual R A) :
    HasCompatibleDoubleConnes e ↔ CoadjMP(R, A, B, e) :=
  (doubleConstruction_tfae e).out 1 2

/-- Pairwise equivalence `(ii) ↔ (iii)` of the double construction theorem. -/
theorem isMatchedPair_coadjoint_iff_isAssocMatchedPair_coadjoint
    [Invertible (2 : R)] [Module.Free R A] [Module.Finite R A] (e : B ≃ₗ[R] Module.Dual R A) :
    CoadjMP(R, A, B, e) ↔ CoadjAssocMP(R, A, B, e) :=
  (doubleConstruction_tfae e).out 2 3

/-- Pairwise equivalence `(i) ↔ (iii)` of the double construction theorem. -/
theorem hasCompatibleDoubleConnes_iff_isAssocMatchedPair_coadjoint
    [Invertible (2 : R)] [Module.Free R A] [Module.Finite R A] (e : B ≃ₗ[R] Module.Dual R A) :
    HasCompatibleDoubleConnes e ↔ CoadjAssocMP(R, A, B, e) :=
  (doubleConstruction_tfae e).out 1 3

end DoubleConstructionEquiv

section DoubleConstructionField

/-- Field specialization of `AntiDendriform.doubleConstruction_tfae` under `[Field k]`
`[NeZero (2 : k)]` and `[FiniteDimensional k A]`. -/
theorem doubleConstruction_tfae_of_field {k A B : Type*} [Field k] [NeZero (2 : k)]
    [AntiDendriformRing A] [AntiDendriformModule k A]
    [AntiDendriformRing B] [AntiDendriformModule k B]
    [FiniteDimensional k A] (e : B ≃ₗ[k] Module.Dual k A) :
    let _ : Invertible (2 : k) := invertibleOfNonzero (NeZero.ne (2 : k))
    List.TFAE [HasCompatibleDoubleConnes e, CoadjMP(k, A, B, e), CoadjAssocMP(k, A, B, e)] := by
  let _ : Invertible (2 : k) := invertibleOfNonzero (NeZero.ne (2 : k))
  exact doubleConstruction_tfae e

end DoubleConstructionField

/-! ### 4. Dual Comultiplications and Anti-Dendriform Coalgebra Duality -/

section TensorPairingBasic
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private def triplePair (a b c : Module.Dual R M) (t : M ⊗[R] (M ⊗[R] M)) : R :=
  TensorProduct.dualDistrib R M (M ⊗[R] M) (a ⊗ₜ[R] TensorProduct.dualDistrib R M M (b ⊗ₜ[R] c)) t

@[simp] private lemma triplePair_add (a b c : Module.Dual R M) (t₁ t₂ : M ⊗[R] (M ⊗[R] M)) :
    triplePair a b c (t₁ + t₂) = triplePair a b c t₁ + triplePair a b c t₂ := map_add _ _ _

@[simp] private lemma triplePair_neg (a b c : Module.Dual R M) (t : M ⊗[R] (M ⊗[R] M)) :
    triplePair a b c (-t) = -triplePair a b c t := map_neg _ _

@[simp] private lemma triplePair_tmul (a b c : Module.Dual R M) (x y z : M) :
    triplePair a b c (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = a x * (b y * c z) := rfl

private lemma dualDistrib_rTensor_right (f : M →ₗ[R] M) (a b : Module.Dual R M) (t : M ⊗[R] M) :
    TensorProduct.dualDistrib R M M (a ⊗ₜ[R] b) (f.rTensor M t) =
      TensorProduct.dualDistrib R M M ((f.dualMap a) ⊗ₜ[R] b) t :=
  t.inductionOn (fun _ _ ↦ by simp) (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])

private lemma dualDistrib_lTensor_right (g : M →ₗ[R] M) (a b : Module.Dual R M) (t : M ⊗[R] M) :
    TensorProduct.dualDistrib R M M (a ⊗ₜ[R] b) (g.lTensor M t) =
      TensorProduct.dualDistrib R M M (a ⊗ₜ[R] (g.dualMap b)) t :=
  t.inductionOn (fun _ _ ↦ by simp) (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])

private lemma dualDistrib_comm_right (a b : Module.Dual R M) (t : M ⊗[R] M) :
    TensorProduct.dualDistrib R M M (a ⊗ₜ[R] b) (TensorProduct.comm R M M t) =
      TensorProduct.dualDistrib R M M (b ⊗ₜ[R] a) t :=
  t.inductionOn (fun _ _ ↦ by simp [mul_comm]) (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])

private lemma dualMap_comp_e {B : Type*} [AddCommGroup B] [Module R B]
    (e : B ≃ₗ[R] Module.Dual R M) (f : M →ₗ[R] Module.End R M) (x : M) (b : B) :
    (f x).dualMap (e b) = e (dualActionOn e f x b) := by ext y; simp

end TensorPairingBasic

section DualizeMul
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Free R M] [Module.Finite R M]

/-- Dualize an `R`-bilinear multiplication `op : M →ₗ[R] M →ₗ[R] M` to a comultiplication
`Module.Dual R M →ₗ[R] Module.Dual R M ⊗[R] Module.Dual R M`. -/
noncomputable def dualizeMul (op : M →ₗ[R] M →ₗ[R] M) :
    Module.Dual R M →ₗ[R] Module.Dual R M ⊗[R] Module.Dual R M :=
  (TensorProduct.dualDistribEquiv R M M).symm.toLinearMap ∘ₗ (TensorProduct.lift op).dualMap

/-- Definitional formula for `AntiDendriform.dualizeMul`. -/
theorem dualizeMul_def (op : M →ₗ[R] M →ₗ[R] M) :
    dualizeMul op =
      (TensorProduct.dualDistribEquiv R M M).symm.toLinearMap ∘ₗ
        (TensorProduct.lift op).dualMap := rfl

@[simp, grind =] theorem dualDistrib_dualizeMul (op : M →ₗ[R] M →ₗ[R] M) (a : Module.Dual R M)
    (x y : M) : TensorProduct.dualDistrib R M M (dualizeMul op a) (x ⊗ₜ[R] y) = a (op x y) := by
  rw [dualizeMul_def, LinearMap.comp_apply, LinearEquiv.coe_coe,
    ← TensorProduct.toLinearMap_dualDistribEquiv, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  rfl

private lemma eq_of_dualDistrib_tmul_eq {t₁ t₂ : M ⊗[R] M}
    (h : ∀ a b : Module.Dual R M,
      TensorProduct.dualDistrib R M M (a ⊗ₜ[R] b) t₁ =
        TensorProduct.dualDistrib R M M (a ⊗ₜ[R] b) t₂) : t₁ = t₂ := by
  let e : M ⊗[R] M ≃ₗ[R] Module.Dual R (Module.Dual R M ⊗[R] Module.Dual R M) :=
    (TensorProduct.congr (Module.evalEquiv R M) (Module.evalEquiv R M)).trans
      (TensorProduct.dualDistribEquiv R (Module.Dual R M) (Module.Dual R M))
  apply e.injective; apply LinearMap.ext; intro z
  refine z.inductionOn (fun a b ↦ ?_) (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
  have hev (t : M ⊗[R] M) : e t (a ⊗ₜ[R] b) = TensorProduct.dualDistrib R M M (a ⊗ₜ[R] b) t :=
    t.inductionOn (fun _ _ ↦ by simp [e]; ring) (fun _ _ hu hv ↦ by simp [map_add, hu, hv])
  rw [hev, hev, h a b]

private lemma eq_of_triplePair_eq {t₁ t₂ : M ⊗[R] (M ⊗[R] M)}
    (h : ∀ a b c : Module.Dual R M, triplePair a b c t₁ = triplePair a b c t₂) : t₁ = t₂ := by
  let e₃ : M ⊗[R] (M ⊗[R] M) ≃ₗ[R]
      Module.Dual R (Module.Dual R M ⊗[R] Module.Dual R (M ⊗[R] M)) :=
    (TensorProduct.congr (Module.evalEquiv R M) (Module.evalEquiv R (M ⊗[R] M))).trans
      (TensorProduct.dualDistribEquiv R (Module.Dual R M) (Module.Dual R (M ⊗[R] M)))
  apply e₃.injective; apply LinearMap.ext; intro w
  refine w.inductionOn (fun a ψ ↦ ?_) (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
  have hψ : TensorProduct.dualDistrib R M M ((TensorProduct.dualDistribEquiv R M M).symm ψ) = ψ :=
    by rw [← TensorProduct.toLinearMap_dualDistribEquiv]; exact LinearEquiv.apply_symm_apply _ ψ
  rw [← hψ]
  refine ((TensorProduct.dualDistribEquiv R M M).symm ψ).inductionOn (fun b c ↦ ?_)
    (fun _ _ h₁ h₂ ↦ by simp only [map_add, TensorProduct.tmul_add] at h₁ h₂ ⊢; rw [h₁, h₂])
  have hev (t : M ⊗[R] (M ⊗[R] M)) :
      e₃ t (a ⊗ₜ[R] TensorProduct.dualDistrib R M M (b ⊗ₜ[R] c)) = triplePair a b c t :=
    t.inductionOn (fun x yz ↦ yz.inductionOn (fun _ _ ↦ by simp [e₃]; ring)
      (fun _ _ hu hv ↦ by
        simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, triplePair_add] at hu hv ⊢
        rw [hu, hv])) (fun _ _ hu hv ↦ by simp [map_add, hu, hv])
  rw [hev, hev, h a b c]

end DualizeMul

section DualComulMaps
variable {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [Module.Free R A] [Module.Finite R A]

/-- Dualize an `R`-bilinear multiplication `op : B →ₗ[R] B →ₗ[R] B` onto `A` along
`e : B ≃ₗ[R] Module.Dual R A`. -/
noncomputable def dualComul (e : B ≃ₗ[R] Module.Dual R A) (op : B →ₗ[R] B →ₗ[R] B) :
    A →ₗ[R] A ⊗[R] A :=
  let _ : Module.Free R B := Module.Free.of_equiv e.symm
  let _ : Module.Finite R B := Module.Finite.equiv e.symm
  let eEval := evalEquivOfDual e
  (TensorProduct.congr eEval.symm eEval.symm).toLinearMap ∘ₗ dualizeMul op ∘ₗ eEval.toLinearMap

/-- Definitional formula for `AntiDendriform.dualComul`. -/
theorem dualComul_def (e : B ≃ₗ[R] Module.Dual R A) (op : B →ₗ[R] B →ₗ[R] B) :
    dualComul e op =
      let _ : Module.Free R B := Module.Free.of_equiv e.symm
      let _ : Module.Finite R B := Module.Finite.equiv e.symm
      let eEval := evalEquivOfDual e
      (TensorProduct.congr eEval.symm eEval.symm).toLinearMap ∘ₗ
        dualizeMul op ∘ₗ eEval.toLinearMap := rfl

private lemma dualDistrib_map_evalSymm (e : B ≃ₗ[R] Module.Dual R A) (b₁ b₂ : B)
    (t : Module.Dual R B ⊗[R] Module.Dual R B) :
    TensorProduct.dualDistrib R A A (e b₁ ⊗ₜ[R] e b₂)
        ((TensorProduct.congr (evalEquivOfDual e).symm (evalEquivOfDual e).symm).toLinearMap t) =
      TensorProduct.dualDistrib R B B t (b₁ ⊗ₜ[R] b₂) := by
  have he (b : B) (u : Module.Dual R B) : e b ((evalEquivOfDual e).symm u) = u b := by
    have h := LinearMap.congr_fun ((evalEquivOfDual e).apply_symm_apply u) b
    simpa only [evalEquivOfDual_apply] using h
  exact t.inductionOn (fun u v ↦ by
      simp only [LinearEquiv.coe_coe, TensorProduct.congr_tmul, TensorProduct.dualDistrib_apply,
        he])
    (fun _ _ h₁ h₂ ↦ by simp only [map_add, LinearMap.add_apply, h₁, h₂])

@[simp, grind =] theorem dualDistrib_dualComul (e : B ≃ₗ[R] Module.Dual R A)
    (op : B →ₗ[R] B →ₗ[R] B) (x : A) (b₁ b₂ : B) :
    TensorProduct.dualDistrib R A A (e b₁ ⊗ₜ[R] e b₂) (dualComul e op x) = e (op b₁ b₂) x := by
  let _ : Module.Free R B := Module.Free.of_equiv e.symm
  let _ : Module.Finite R B := Module.Finite.equiv e.symm
  rw [dualComul_def, LinearMap.comp_apply, LinearMap.comp_apply, dualDistrib_map_evalSymm,
    dualDistrib_dualizeMul]
  rfl

private lemma eq_dualTensor_iff_pair (e : B ≃ₗ[R] Module.Dual R A) (t₁ t₂ : A ⊗[R] A) :
    t₁ = t₂ ↔ ∀ b₁ b₂ : B, TensorProduct.dualDistrib R A A (e b₁ ⊗ₜ[R] e b₂) t₁ =
      TensorProduct.dualDistrib R A A (e b₁ ⊗ₜ[R] e b₂) t₂ :=
  ⟨fun h _ _ ↦ by rw [h], fun h ↦ eq_of_dualDistrib_tmul_eq fun a₁ a₂ ↦ by
    rw [← e.apply_symm_apply a₁, ← e.apply_symm_apply a₂]; exact h _ _⟩

private lemma dualComul_add (e : B ≃ₗ[R] Module.Dual R A) (op₁ op₂ : B →ₗ[R] B →ₗ[R] B) :
    dualComul e (op₁ + op₂) = dualComul e op₁ + dualComul e op₂ := by
  ext x : 1; rw [eq_dualTensor_iff_pair e]; intro b₁ b₂; simp

/-- Dualize an `R`-bilinear multiplication `op : A →ₗ[R] A →ₗ[R] A` onto `B` along
`e : B ≃ₗ[R] Module.Dual R A`. -/
noncomputable def dualComulDual (e : B ≃ₗ[R] Module.Dual R A) (op : A →ₗ[R] A →ₗ[R] A) :
    B →ₗ[R] B ⊗[R] B :=
  (TensorProduct.congr e.symm e.symm).toLinearMap ∘ₗ dualizeMul op ∘ₗ e.toLinearMap

/-- Definitional formula for `AntiDendriform.dualComulDual`. -/
theorem dualComulDual_def (e : B ≃ₗ[R] Module.Dual R A) (op : A →ₗ[R] A →ₗ[R] A) :
    dualComulDual e op =
      (TensorProduct.congr e.symm e.symm).toLinearMap ∘ₗ dualizeMul op ∘ₗ e.toLinearMap := rfl

@[simp, grind =] theorem dualDistrib_dualComulDual (e : B ≃ₗ[R] Module.Dual R A)
    (op : A →ₗ[R] A →ₗ[R] A) (b : B) (x y : A) :
    TensorProduct.dualDistrib R A A
        (TensorProduct.map e.toLinearMap e.toLinearMap (dualComulDual e op b)) (x ⊗ₜ[R] y) =
      e b (op x y) := by
  have hmap (s : Module.Dual R A ⊗[R] Module.Dual R A) :
      TensorProduct.map e.toLinearMap e.toLinearMap ((TensorProduct.congr e.symm e.symm) s) = s :=
    s.inductionOn (fun _ _ ↦ by simp) (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
  rw [dualComulDual_def, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, hmap, dualDistrib_dualizeMul]

/-- Symmetry identity: `dualComulDual e op` coincides with `dualComul (evalEquivOfDual e) op`. -/
theorem dualComul_evalEquivOfDual (e : B ≃ₗ[R] Module.Dual R A) (op : A →ₗ[R] A →ₗ[R] A) :
    let _ : Module.Free R B := Module.Free.of_equiv e.symm
    let _ : Module.Finite R B := Module.Finite.equiv e.symm
    dualComul (evalEquivOfDual e) op = dualComulDual e op := by
  let _ : Module.Free R B := Module.Free.of_equiv e.symm
  let _ : Module.Finite R B := Module.Finite.equiv e.symm
  ext b : 1; rw [eq_dualTensor_iff_pair (evalEquivOfDual e)]; intro x y
  rw [dualDistrib_dualComul, evalEquivOfDual_apply]
  have hpair (s : B ⊗[R] B) :
      TensorProduct.dualDistrib R B B (evalEquivOfDual e x ⊗ₜ[R] evalEquivOfDual e y) s =
        TensorProduct.dualDistrib R A A (TensorProduct.map e.toLinearMap e.toLinearMap s)
          (x ⊗ₜ[R] y) :=
    s.inductionOn (fun _ _ ↦ by simp)
      (fun _ _ h₁ h₂ ↦ by simp only [map_add, LinearMap.add_apply, h₁, h₂])
  rw [hpair, dualDistrib_dualComulDual]

private lemma triplePair_lTensor_dualComul (e : B ≃ₗ[R] Module.Dual R A)
    (op : B →ₗ[R] B →ₗ[R] B) (b₁ b₂ b₃ : B) (t : A ⊗[R] A) :
    triplePair (e b₁) (e b₂) (e b₃) ((dualComul e op).lTensor A t) =
      TensorProduct.dualDistrib R A A (e b₁ ⊗ₜ[R] e (op b₂ b₃)) t :=
  t.inductionOn (fun x y ↦ by
    simp only [LinearMap.lTensor_tmul, TensorProduct.dualDistrib_apply]
    have h1 (u : A ⊗[R] A) : triplePair (e b₁) (e b₂) (e b₃) (x ⊗ₜ[R] u) =
        e b₁ x * TensorProduct.dualDistrib R A A (e b₂ ⊗ₜ[R] e b₃) u :=
      u.inductionOn (fun _ _ ↦ by simp)
        (fun _ _ h₁ h₂ ↦ by simp only [TensorProduct.tmul_add, triplePair_add, map_add, h₁, h₂,
          mul_add])
    rw [h1, dualDistrib_dualComul])
    (fun _ _ h₁ h₂ ↦ by simp only [map_add, triplePair_add, h₁, h₂])

private lemma triplePair_assoc_rTensor_dualComul (e : B ≃ₗ[R] Module.Dual R A)
    (op : B →ₗ[R] B →ₗ[R] B) (b₁ b₂ b₃ : B) (t : A ⊗[R] A) :
    triplePair (e b₁) (e b₂) (e b₃) (TensorProduct.assoc R A A A ((dualComul e op).rTensor A t)) =
      TensorProduct.dualDistrib R A A (e (op b₁ b₂) ⊗ₜ[R] e b₃) t :=
  t.inductionOn (fun x y ↦ by
    simp only [LinearMap.rTensor_tmul, TensorProduct.dualDistrib_apply]
    have h1 (u : A ⊗[R] A) :
        triplePair (e b₁) (e b₂) (e b₃) (TensorProduct.assoc R A A A (u ⊗ₜ[R] y)) =
          TensorProduct.dualDistrib R A A (e b₁ ⊗ₜ[R] e b₂) u * e b₃ y :=
      u.inductionOn (fun _ _ ↦ by simp [mul_assoc])
        (fun _ _ h₁ h₂ ↦ by simp only [TensorProduct.add_tmul, map_add, triplePair_add, h₁, h₂,
          add_mul])
    rw [h1, dualDistrib_dualComul])
    (fun _ _ h₁ h₂ ↦ by simp only [map_add, triplePair_add, h₁, h₂])

private lemma eq_triple_iff_pair (e : B ≃ₗ[R] Module.Dual R A)
    (f g : A →ₗ[R] A ⊗[R] (A ⊗[R] A)) :
    f = g ↔ ∀ (x : A) (b₁ b₂ b₃ : B),
      triplePair (e b₁) (e b₂) (e b₃) (f x) = triplePair (e b₁) (e b₂) (e b₃) (g x) :=
  ⟨fun h _ _ _ _ ↦ by rw [h], fun h ↦ LinearMap.ext fun x ↦ eq_of_triplePair_eq fun a b c ↦ by
    rw [← e.apply_symm_apply a, ← e.apply_symm_apply b, ← e.apply_symm_apply c]; exact h x _ _ _⟩

/-- **Exact algebra/coalgebra duality**: for arbitrary `R`-bilinear maps
`opSucc opPrec : B →ₗ[R] B →ₗ[R] B` on a finitely generated free dual pair
`e : B ≃ₗ[R] Module.Dual R A`, `(dualComul e opSucc, dualComul e opPrec)` is an anti-dendriform
coalgebra on `A` if and only if `(opSucc, opPrec)` satisfies the anti-dendriform axioms `(A1)` and
`(A2)` on `B`. -/
theorem isCoalgebra_dualComul_iff (e : B ≃ₗ[R] Module.Dual R A)
    (opSucc opPrec : B →ₗ[R] B →ₗ[R] B) :
    IsCoalgebra (dualComul e opSucc) (dualComul e opPrec) ↔
      (∀ a b c : B, opPrec (opSucc a b) c = opSucc a (opPrec b c)) ∧
      (∀ a b c : B, opSucc a (opSucc b c) = -opSucc (opPrec a b + opSucc a b) c) ∧
      (∀ a b c : B, -opSucc (opPrec a b + opSucc a b) c = opPrec (opPrec a b) c) ∧
      (∀ a b c : B, opPrec (opPrec a b) c = -opPrec a (opPrec b c + opSucc b c)) := by
  have heq (u v : B) : (∀ x : A, e u x = e v x) ↔ u = v :=
    ⟨fun h ↦ e.injective (LinearMap.ext h), fun h _ ↦ by rw [h]⟩
  have hneg (u : B) (x : A) : -e u x = e (-u) x := by simp
  have hL (o₁ o₂ : B →ₗ[R] B →ₗ[R] B) (b₁ b₂ b₃ : B) (x : A) :
      triplePair (e b₁) (e b₂) (e b₃) (((dualComul e o₁).lTensor A ∘ₗ dualComul e o₂) x) =
        e (o₂ b₁ (o₁ b₂ b₃)) x := by
    rw [LinearMap.comp_apply, triplePair_lTensor_dualComul, dualDistrib_dualComul]
  have hR (o₁ o₂ : B →ₗ[R] B →ₗ[R] B) (b₁ b₂ b₃ : B) (x : A) :
      triplePair (e b₁) (e b₂) (e b₃) (((TensorProduct.assoc R A A A).toLinearMap ∘ₗ
        (dualComul e o₁).rTensor A ∘ₗ dualComul e o₂) x) = e (o₂ (o₁ b₁ b₂) b₃) x := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      triplePair_assoc_rTensor_dualComul, dualDistrib_dualComul]
  rw [isCoalgebra_iff, ← dualComul_add]
  simp only [eq_triple_iff_pair e, LinearMap.neg_apply, triplePair_neg, hL, hR,
    LinearMap.add_apply, hneg, add_comm (opSucc _ _) (opPrec _ _)]
  exact ⟨fun ⟨c1, c2, c3, c4⟩ ↦
      ⟨fun a b c ↦ (heq _ _).mp fun x ↦ c1 x a b c, fun a b c ↦ (heq _ _).mp fun x ↦ c2 x a b c,
       fun a b c ↦ (heq _ _).mp fun x ↦ c3 x a b c, fun a b c ↦ (heq _ _).mp fun x ↦ c4 x a b c⟩,
    fun ⟨c1, c2, c3, c4⟩ ↦
      ⟨fun x a b c ↦ (heq _ _).mpr (c1 a b c) x, fun x a b c ↦ (heq _ _).mpr (c2 a b c) x,
       fun x a b c ↦ (heq _ _).mpr (c3 a b c) x, fun x a b c ↦ (heq _ _).mpr (c4 a b c) x⟩⟩

end DualComulMaps

/-! ### 5. Matched-Pair Characterization of Anti-Dendriform D-Bialgebras -/

section PairHelpers
variable {R A B : Type*} [CommRing R]
  [AntiDendriformRing A] [AntiDendriformModule R A]
  [AntiDendriformRing B] [AntiDendriformModule R B]

private lemma eq_totalB_iff_pair (e : B ≃ₗ[R] Module.Dual R A) (a b : AntiDendriformTotal B) :
    a = b ↔ ∀ y : A, e (ofTotal.symm a) y = e (ofTotal.symm b) y :=
  ⟨fun h _ ↦ by rw [h], fun h ↦ ofTotal.symm.injective <| e.injective <| LinearMap.ext h⟩

private lemma eq_totalA_iff_pair [Module.IsReflexive R A] (e : B ≃ₗ[R] Module.Dual R A)
    (x y : AntiDendriformTotal A) :
    x = y ↔ ∀ b : B, e b (ofTotal.symm x) = e b (ofTotal.symm y) :=
  ⟨fun h _ ↦ by rw [h], fun h ↦ ofTotal.symm.injective <|
    (evalEquivOfDual e).injective <| LinearMap.ext h⟩

private lemma forall_total_iff {C : Type*}
    {P : AntiDendriformTotal C → Prop} : (∀ x, P x) ↔ ∀ x : C, P (ofTotal x) :=
  ofTotal.forall_congr_right

private lemma neg_eq_sub_iff {M : Type*} [AddCommGroup M] (a b c : M) :
    (-a = b + -c) ↔ (a = c - b) :=
  ⟨fun h ↦ eq_of_sub_eq_zero <| by
    have heq : a - (c - b) = -(-a - (b + -c)) := by abel
    rw [heq, h, sub_self, neg_zero],
   fun h ↦ eq_of_sub_eq_zero <| by
    have heq : -a - (b + -c) = -(a - (c - b)) := by abel
    rw [heq, h, sub_self, neg_zero]⟩

private lemma neg4_eq_zero_iff {M : Type*} [AddCommGroup M] (p q r s : M) :
    (p + -q - r - -s = 0) ↔ (q + r - p - s = 0) :=
  ⟨fun h ↦ by
    have heq : q + r - p - s = -(p + -q - r - -s) := by abel
    rw [heq, h, neg_zero],
   fun h ↦ by
    have heq : p + -q - r - -s = -(q + r - p - s) := by abel
    rw [heq, h, neg_zero]⟩

end PairHelpers

local notation "lTotA(" K ", " X ", " φ ")" => liftTotalEnd (-dualActionOn φ (rPrec K (A := X)))
local notation "rTotA(" K ", " X ", " φ ")" => liftTotalEnd (-dualActionOn φ (lSucc K (A := X)))
local notation "lTotB(" K ", " Y ", " φ ")" => liftTotalEnd (-evalDualActionOn φ (rPrec K (A := Y)))
local notation "rTotB(" K ", " Y ", " φ ")" => liftTotalEnd (-evalDualActionOn φ (lSucc K (A := Y)))

section DualBialgebraEquiv

variable {R A B : Type*} [CommRing R]
  [AntiDendriformRing A] [AntiDendriformModule R A]
  [AntiDendriformRing B] [AntiDendriformModule R B]
  [Module.Free R A] [Module.Finite R A]

/-- Comultiplication `Δ_≻ : A →ₗ[R] A ⊗[R] A` dualizing `succ` on `B`. -/
noncomputable def dualComulSucc (e : B ≃ₗ[R] Module.Dual R A) : A →ₗ[R] A ⊗[R] A :=
  dualComul e (lSucc R (A := B))

/-- Definitional formula for `AntiDendriform.dualComulSucc`. -/
theorem dualComulSucc_def (e : B ≃ₗ[R] Module.Dual R A) :
    dualComulSucc e = dualComul e (lSucc R (A := B)) := rfl

@[simp, grind =] theorem dualDistrib_dualComulSucc (e : B ≃ₗ[R] Module.Dual R A)
    (x : A) (b₁ b₂ : B) :
    TensorProduct.dualDistrib R A A (e b₁ ⊗ₜ[R] e b₂) (dualComulSucc e x) = e (succ b₁ b₂) x :=
  dualDistrib_dualComul e _ x b₁ b₂

/-- Comultiplication `Δ_≺ : A →ₗ[R] A ⊗[R] A` dualizing `prec` on `B`. -/
noncomputable def dualComulPrec (e : B ≃ₗ[R] Module.Dual R A) : A →ₗ[R] A ⊗[R] A :=
  dualComul e (lPrec R (A := B))

/-- Definitional formula for `AntiDendriform.dualComulPrec`. -/
theorem dualComulPrec_def (e : B ≃ₗ[R] Module.Dual R A) :
    dualComulPrec e = dualComul e (lPrec R (A := B)) := rfl

@[simp, grind =] theorem dualDistrib_dualComulPrec (e : B ≃ₗ[R] Module.Dual R A)
    (x : A) (b₁ b₂ : B) :
    TensorProduct.dualDistrib R A A (e b₁ ⊗ₜ[R] e b₂) (dualComulPrec e x) = e (prec b₁ b₂) x :=
  dualDistrib_dualComul e _ x b₁ b₂

/-- Comultiplication `δ_≻ : B →ₗ[R] B ⊗[R] B` dualizing `succ` on `A`. -/
noncomputable def dualComulDualSucc (e : B ≃ₗ[R] Module.Dual R A) : B →ₗ[R] B ⊗[R] B :=
  dualComulDual e (lSucc R (A := A))

/-- Definitional formula for `AntiDendriform.dualComulDualSucc`. -/
theorem dualComulDualSucc_def (e : B ≃ₗ[R] Module.Dual R A) :
    dualComulDualSucc e = dualComulDual e (lSucc R (A := A)) := rfl

@[simp, grind =] theorem dualDistrib_dualComulDualSucc (e : B ≃ₗ[R] Module.Dual R A)
    (b : B) (x y : A) :
    TensorProduct.dualDistrib R A A
        (TensorProduct.map e.toLinearMap e.toLinearMap (dualComulDualSucc e b)) (x ⊗ₜ[R] y) =
      e b (succ x y) := dualDistrib_dualComulDual e _ b x y

/-- Comultiplication `δ_≺ : B →ₗ[R] B ⊗[R] B` dualizing `prec` on `A`. -/
noncomputable def dualComulDualPrec (e : B ≃ₗ[R] Module.Dual R A) : B →ₗ[R] B ⊗[R] B :=
  dualComulDual e (lPrec R (A := A))

/-- Definitional formula for `AntiDendriform.dualComulDualPrec`. -/
theorem dualComulDualPrec_def (e : B ≃ₗ[R] Module.Dual R A) :
    dualComulDualPrec e = dualComulDual e (lPrec R (A := A)) := rfl

@[simp, grind =] theorem dualDistrib_dualComulDualPrec (e : B ≃ₗ[R] Module.Dual R A)
    (b : B) (x y : A) :
    TensorProduct.dualDistrib R A A
        (TensorProduct.map e.toLinearMap e.toLinearMap (dualComulDualPrec e b)) (x ⊗ₜ[R] y) =
      e b (prec x y) := dualDistrib_dualComulDual e _ b x y

private lemma dualComulSucc_evalEquivOfDual (e : B ≃ₗ[R] Module.Dual R A) :
    let _ : Module.Free R B := Module.Free.of_equiv e.symm
    let _ : Module.Finite R B := Module.Finite.equiv e.symm
    dualComulSucc (evalEquivOfDual e) = dualComulDualSucc e :=
  dualComul_evalEquivOfDual e (lSucc R (A := A))

private lemma dualComulPrec_evalEquivOfDual (e : B ≃ₗ[R] Module.Dual R A) :
    let _ : Module.Free R B := Module.Free.of_equiv e.symm
    let _ : Module.Finite R B := Module.Finite.equiv e.symm
    dualComulPrec (evalEquivOfDual e) = dualComulDualPrec e :=
  dualComul_evalEquivOfDual e (lPrec R (A := A))

/-- **Automatic coalgebra property on `A`**: dualizing an anti-dendriform algebra `B` along
`e : B ≃ₗ[R] Module.Dual R A` produces an anti-dendriform coalgebra on `A`. -/
theorem isCoalgebra_dualComul (e : B ≃ₗ[R] Module.Dual R A) :
    IsCoalgebra (dualComulSucc e) (dualComulPrec e) := by
  rw [dualComulSucc_def, dualComulPrec_def, isCoalgebra_dualComul_iff]
  refine ⟨fun a b c ↦ succ_prec a b c, fun a b c ↦ succ_succ a b c,
    fun a b c ↦ (succ_succ a b c).symm.trans (prec_prec a b c), fun a b c ↦ ?_⟩
  simp only [lSucc_apply, lPrec_apply]
  rw [add_comm, ← dot_def]; exact prec_prec_eq_neg_prec_dot a b c

/-- **Automatic coalgebra property on `B`**: dualizing an anti-dendriform algebra `A` along
`e : B ≃ₗ[R] Module.Dual R A` produces an anti-dendriform coalgebra on `B`. -/
theorem isCoalgebra_dualComulDual (e : B ≃ₗ[R] Module.Dual R A) :
    IsCoalgebra (dualComulDualSucc e) (dualComulDualPrec e) := by
  let _ : Module.Free R B := Module.Free.of_equiv e.symm
  let _ : Module.Finite R B := Module.Finite.equiv e.symm
  rw [← dualComulSucc_evalEquivOfDual e, ← dualComulPrec_evalEquivOfDual e]
  exact isCoalgebra_dualComul (evalEquivOfDual e)

private lemma dualDistrib_dualComulAdd (e : B ≃ₗ[R] Module.Dual R A) (x : A) (b₁ b₂ : B) :
    TensorProduct.dualDistrib R A A (e b₁ ⊗ₜ[R] e b₂) ((dualComulSucc e + dualComulPrec e) x) =
      e (dot b₁ b₂) x := by
  simp only [LinearMap.add_apply, map_add, dualDistrib_dualComulSucc, dualDistrib_dualComulPrec,
    dot_def]

private lemma pair_swap (e : B ≃ₗ[R] Module.Dual R A) (f : A →ₗ[R] Module.End R A)
    (g : B →ₗ[R] Module.End R B) (x y : A) (a b : B) :
    e b (f y (evalDualActionOn e g a x)) = e (g a (dualActionOn e f y b)) x := by
  rw [← apply_dualActionOn e f y (evalDualActionOn e g a x) b, apply_evalDualActionOn]

private lemma am1_iff_d4 (e : B ≃ₗ[R] Module.Dual R A) :
    (∀ (x : AntiDendriformTotal A) (a b : AntiDendriformTotal B),
      lTotA(R, A, e) x (a * b) =
        lTotA(R, A, e) (rTotB(R, B, e) a x) b + lTotA(R, A, e) x a * b) ↔
    IsCompatD4 (dualComulSucc e) (dualComulPrec e) := by
  rw [isCompatD4_iff]
  simp only [forall_total_iff, eq_totalB_iff_pair e, eq_dualTensor_iff_pair e,
    liftTotalEnd_apply, symm_mul, symm_add, ofTotal_symm_ofTotal, LinearMap.neg_apply, map_neg,
    map_add, map_sub, dualDistrib_rTensor_right, dualDistrib_lTensor_right, dualMap_comp_e,
    dualDistrib_dualComulAdd, dualDistrib_dualComulSucc]
  have hs (x y a b) : e b (prec y (evalDualActionOn e (lSucc R (A := B)) a x)) =
      e (succ a (dualActionOn e (lPrec R (A := A)) y b)) x :=
    pair_swap e (lPrec R) (lSucc R) x y a b
  simp only [LinearMap.add_apply, apply_dualActionOn, rPrec_apply, neg_dot, map_neg,
    LinearMap.neg_apply, neg_neg, hs, neg_eq_sub_iff]
  exact ⟨fun h x y a b ↦ h y a b x, fun h y a b x ↦ h x y a b⟩

private lemma am2_iff_d5 (e : B ≃ₗ[R] Module.Dual R A) :
    (∀ (x : AntiDendriformTotal A) (a b : AntiDendriformTotal B),
      rTotA(R, A, e) x (a * b) =
        rTotA(R, A, e) (lTotB(R, B, e) b x) a + a * rTotA(R, A, e) x b) ↔
    IsCompatD5 (dualComulSucc e) (dualComulPrec e) := by
  rw [isCompatD5_iff]
  simp only [forall_total_iff, eq_totalB_iff_pair e, eq_dualTensor_iff_pair e,
    liftTotalEnd_apply, symm_mul, symm_add, ofTotal_symm_ofTotal, LinearMap.neg_apply, map_neg,
    map_add, map_sub, dualDistrib_lTensor_right, dualDistrib_rTensor_right, dualMap_comp_e,
    dualDistrib_dualComulAdd, dualDistrib_dualComulPrec]
  have hs (x y a b) : e a (succ (evalDualActionOn e (rPrec R (A := B)) b x) y) =
      e (prec (dualActionOn e (rSucc R (A := A)) y a) b) x :=
    pair_swap e (rSucc R) (rPrec R) x y b a
  simp only [LinearMap.add_apply, apply_dualActionOn, lSucc_apply, dot_neg, map_neg,
    LinearMap.neg_apply, neg_neg, hs, neg_eq_sub_iff]
  exact ⟨fun h x y a b ↦ h x a b y, fun h x a b y ↦ h x y a b⟩

private lemma am3_iff_d1 (e : B ≃ₗ[R] Module.Dual R A) :
    (∀ (a : AntiDendriformTotal B) (x y : AntiDendriformTotal A),
      lTotB(R, B, e) a (x * y) =
        lTotB(R, B, e) (rTotA(R, A, e) x a) y + lTotB(R, B, e) a x * y) ↔
    IsCompatD1 (dualComulPrec e) := by
  rw [isCompatD1_iff]
  simp only [forall_total_iff, eq_totalA_iff_pair e, eq_dualTensor_iff_pair e,
    liftTotalEnd_apply, symm_mul, symm_add, ofTotal_symm_ofTotal, LinearMap.neg_apply, map_neg,
    map_add, map_sub, apply_evalDualActionOn, rPrec_apply, neg_dot, dualDistrib_rTensor_right,
    dualDistrib_lTensor_right, dualMap_comp_e, dualDistrib_dualComulPrec]
  have hs (x y a b) : e b (dot (evalDualActionOn e (rPrec R (A := B)) a x) y) =
      e (prec (dualActionOn e (rDot R (A := A)) y b) a) x := pair_swap e (rDot R) (rPrec R) x y a b
  simp_rw [neg_neg, hs, neg_eq_sub_iff]
  exact ⟨fun h x y b a ↦ h a x y b, fun h a x y b ↦ h x y b a⟩

private lemma am4_iff_d2 (e : B ≃ₗ[R] Module.Dual R A) :
    (∀ (a : AntiDendriformTotal B) (x y : AntiDendriformTotal A),
      rTotB(R, B, e) a (x * y) =
        rTotB(R, B, e) (lTotA(R, A, e) y a) x + x * rTotB(R, B, e) a y) ↔
    IsCompatD2 (dualComulSucc e) := by
  rw [isCompatD2_iff]
  simp only [forall_total_iff, eq_totalA_iff_pair e, eq_dualTensor_iff_pair e,
    liftTotalEnd_apply, symm_mul, symm_add, ofTotal_symm_ofTotal, LinearMap.neg_apply, map_neg,
    map_add, map_sub, apply_evalDualActionOn, lSucc_apply, dot_neg, dualDistrib_lTensor_right,
    dualDistrib_rTensor_right, dualMap_comp_e, dualDistrib_dualComulSucc]
  have hs (x y a b) : e b (dot x (evalDualActionOn e (lSucc R (A := B)) a y)) =
      e (succ a (dualActionOn e (lDot R (A := A)) x b)) y := pair_swap e (lDot R) (lSucc R) y x a b
  simp_rw [neg_neg, hs, neg_eq_sub_iff]
  exact ⟨fun h x y a b ↦ h a x y b, fun h a x y b ↦ h x y a b⟩

private lemma am5_iff_d6 (e : B ≃ₗ[R] Module.Dual R A) :
    (∀ (x : AntiDendriformTotal A) (a b : AntiDendriformTotal B),
      lTotA(R, A, e) (lTotB(R, B, e) a x) b + rTotA(R, A, e) x a * b -
        rTotA(R, A, e) (rTotB(R, B, e) b x) a - a * lTotA(R, A, e) x b = 0) ↔
    IsCompatD6 (dualComulSucc e) (dualComulPrec e) := by
  rw [isCompatD6_iff]
  simp only [forall_total_iff, eq_totalB_iff_pair e, eq_dualTensor_iff_pair e,
    liftTotalEnd_apply, symm_mul, symm_add, symm_sub, symm_zero, ofTotal_symm_ofTotal,
    LinearMap.neg_apply, map_zero, map_neg, map_add, map_sub, LinearMap.zero_apply,
    dualDistrib_rTensor_right, dualDistrib_lTensor_right, dualMap_comp_e, dualDistrib_dualComulAdd,
    dualDistrib_comm_right, dualDistrib_dualComulSucc, dualDistrib_dualComulPrec]
  have hs1 (x y a b) : e b (prec y (evalDualActionOn e (rPrec R (A := B)) a x)) =
      e (prec (dualActionOn e (lPrec R (A := A)) y b) a) x :=
    pair_swap e (lPrec R) (rPrec R) x y a b
  have hs2 (x y a b) : e a (succ (evalDualActionOn e (lSucc R (A := B)) b x) y) =
      e (succ b (dualActionOn e (rSucc R (A := A)) y a)) x :=
    pair_swap e (rSucc R) (lSucc R) x y b a
  simp only [LinearMap.add_apply, LinearMap.sub_apply, apply_dualActionOn, rPrec_apply,
    lSucc_apply, neg_dot, dot_neg, map_neg, LinearMap.neg_apply, neg_neg, hs1, hs2,
    neg4_eq_zero_iff]
  exact ⟨fun h x y a b ↦ h x a b y, fun h x a b y ↦ h x y a b⟩

private lemma am6_iff_d3 (e : B ≃ₗ[R] Module.Dual R A) :
    (∀ (x y : AntiDendriformTotal A) (a : AntiDendriformTotal B),
      lTotB(R, B, e) (lTotA(R, A, e) x a) y + rTotB(R, B, e) a x * y -
        rTotB(R, B, e) (rTotA(R, A, e) y a) x - x * lTotB(R, B, e) a y = 0) ↔
    IsCompatD3 (dualComulSucc e) (dualComulPrec e) := by
  rw [isCompatD3_iff]
  simp only [forall_total_iff, eq_totalA_iff_pair e, eq_dualTensor_iff_pair e,
    liftTotalEnd_apply, symm_mul, symm_add, symm_sub, symm_zero, ofTotal_symm_ofTotal,
    LinearMap.neg_apply, map_zero, map_neg, map_add, map_sub, apply_evalDualActionOn, rPrec_apply,
    lSucc_apply, neg_dot, dot_neg, dualDistrib_lTensor_right, dualDistrib_rTensor_right,
    dualDistrib_comm_right, dualMap_comp_e, dualDistrib_dualComulSucc, dualDistrib_dualComulPrec]
  have hs1 (x y a b) : e b (dot (evalDualActionOn e (lSucc R (A := B)) a x) y) =
      e (succ a (dualActionOn e (rDot R (A := A)) y b)) x := pair_swap e (rDot R) (lSucc R) x y a b
  have hs2 (x y a b) : e b (dot x (evalDualActionOn e (rPrec R (A := B)) a y)) =
      e (prec (dualActionOn e (lDot R (A := A)) x b) a) y := pair_swap e (lDot R) (rPrec R) y x a b
  simp_rw [neg_neg, hs1, hs2, neg4_eq_zero_iff]

/-- `(D4)` on `A` for `(dualComulSucc e, dualComulPrec e)` is equivalent to `(D1)` on `B`. -/
theorem isCompatD4_dualComul_iff_isCompatD1_dual (e : B ≃ₗ[R] Module.Dual R A) :
    IsCompatD4 (dualComulSucc e) (dualComulPrec e) ↔ IsCompatD1 (dualComulDualPrec e) := by
  let _ : Module.Free R B := Module.Free.of_equiv e.symm
  let _ : Module.Finite R B := Module.Finite.equiv e.symm
  rw [← am1_iff_d4 e, ← dualComulPrec_evalEquivOfDual e, ← am3_iff_d1 (evalEquivOfDual e)]
  simp only [evalDualActionOn_def, evalEquivOfDual_evalEquivOfDual]

/-- `(D5)` on `A` for `(dualComulSucc e, dualComulPrec e)` is equivalent to `(D2)` on `B`. -/
theorem isCompatD5_dualComul_iff_isCompatD2_dual (e : B ≃ₗ[R] Module.Dual R A) :
    IsCompatD5 (dualComulSucc e) (dualComulPrec e) ↔ IsCompatD2 (dualComulDualSucc e) := by
  let _ : Module.Free R B := Module.Free.of_equiv e.symm
  let _ : Module.Finite R B := Module.Finite.equiv e.symm
  rw [← am2_iff_d5 e, ← dualComulSucc_evalEquivOfDual e, ← am4_iff_d2 (evalEquivOfDual e)]
  simp only [evalDualActionOn_def, evalEquivOfDual_evalEquivOfDual]

/-- `(D6)` on `A` for `(dualComulSucc e, dualComulPrec e)` is equivalent to `(D3)` on `B`. -/
theorem isCompatD6_dualComul_iff_isCompatD3_dual (e : B ≃ₗ[R] Module.Dual R A) :
    IsCompatD6 (dualComulSucc e) (dualComulPrec e) ↔
      IsCompatD3 (dualComulDualSucc e) (dualComulDualPrec e) := by
  let _ : Module.Free R B := Module.Free.of_equiv e.symm
  let _ : Module.Finite R B := Module.Finite.equiv e.symm
  rw [← am5_iff_d6 e, ← dualComulSucc_evalEquivOfDual e, ← dualComulPrec_evalEquivOfDual e,
    ← am6_iff_d3 (evalEquivOfDual e)]
  simp only [evalDualActionOn_def, evalEquivOfDual_evalEquivOfDual]
  exact ⟨fun h a b x ↦ h x a b, fun h x a b ↦ h a b x⟩

end DualBialgebraEquiv

local notation "DualD123(" φ ")" =>
  (IsCompatD1 (dualComulPrec φ) ∧ IsCompatD2 (dualComulSucc φ) ∧
    IsCompatD3 (dualComulSucc φ) (dualComulPrec φ)) ∧
  (IsCompatD1 (dualComulDualPrec φ) ∧ IsCompatD2 (dualComulDualSucc φ) ∧
    IsCompatD3 (dualComulDualSucc φ) (dualComulDualPrec φ))

section DualBialgebraMain
variable {R A B : Type*} [CommRing R] [AntiDendriformRing A] [AntiDendriformModule R A]
  [AntiDendriformRing B] [AntiDendriformModule R B] [Module.Free R A] [Module.Finite R A]

/-- Pairwise equivalence `(i) ↔ (ii)`: `IsDBialgebra` on `A` iff `(D1)`–`(D3)` on `A` and `B`. -/
theorem isDBialgebra_dualComul_iff_compat_and_dual (e : B ≃ₗ[R] Module.Dual R A) :
    IsDBialgebra (dualComulSucc e) (dualComulPrec e) ↔ DualD123(e) := by
  rw [isDBialgebra_iff, isBialgebraCompat_iff, isCompatD4_dualComul_iff_isCompatD1_dual e,
    isCompatD5_dualComul_iff_isCompatD2_dual e, isCompatD6_dualComul_iff_isCompatD3_dual e]
  exact ⟨fun ⟨_, h1, h2, h3, h4, h5, h6⟩ ↦ ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩⟩,
    fun ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩⟩ ↦ ⟨isCoalgebra_dualComul e, h1, h2, h3, h4, h5, h6⟩⟩

/-- Pairwise equivalence `(i) ↔ (iii)`: `IsDBialgebra` on `A` iff `(-rPrec*, -lSucc*)` forms an
associative matched pair on `AntiDendriformTotal A` and `AntiDendriformTotal B`. -/
theorem isDBialgebra_dualComul_iff_isAssocMatchedPair (e : B ≃ₗ[R] Module.Dual R A) :
    IsDBialgebra (dualComulSucc e) (dualComulPrec e) ↔ CoadjAssocMP(R, A, B, e) := by
  rw [isDBialgebra_iff, isBialgebraCompat_iff, isAssocMatchedPair_iff,
    am1_iff_d4 e, am2_iff_d5 e, am3_iff_d1 e, am4_iff_d2 e, am5_iff_d6 e, am6_iff_d3 e]
  exact ⟨fun ⟨_, h1, h2, h3, h4, h5, h6⟩ ↦
      ⟨isAssocBimodule_coadjointOn_total e, isAssocBimodule_evalCoadjointOn_total e,
        h4, h5, h1, h2, h6, h3⟩,
    fun ⟨_, _, h4, h5, h1, h2, h6, h3⟩ ↦ ⟨isCoalgebra_dualComul e, h1, h2, h3, h4, h5, h6⟩⟩

/-- Pairwise equivalence `(ii) ↔ (iii)` of the D-bialgebra matched-pair characterization. -/
theorem compat_and_dual_iff_isAssocMatchedPair (e : B ≃ₗ[R] Module.Dual R A) :
    DualD123(e) ↔ CoadjAssocMP(R, A, B, e) :=
  (isDBialgebra_dualComul_iff_compat_and_dual e).symm.trans
    (isDBialgebra_dualComul_iff_isAssocMatchedPair e)

/-- **Matched-pair characterization of anti-dendriform D-bialgebras** (characteristic-free):
`IsDBialgebra` on `A`, `(D1)`–`(D3)` on `A` and `B`, and the associative matched-pair condition on
`AntiDendriformTotal A` and `AntiDendriformTotal B` are equivalent. -/
theorem isDBialgebra_matchedPair_tfae (e : B ≃ₗ[R] Module.Dual R A) :
    List.TFAE [IsDBialgebra (dualComulSucc e) (dualComulPrec e), DualD123(e),
      CoadjAssocMP(R, A, B, e)] := by
  tfae_have 1 ↔ 2 := isDBialgebra_dualComul_iff_compat_and_dual e
  tfae_have 1 ↔ 3 := isDBialgebra_dualComul_iff_isAssocMatchedPair e
  tfae_finish

/-- **Combined five-way anti-dendriform duality equivalence**: under `[Invertible (2 : R)]`,
`IsDBialgebra` on `A`, `(D1)`–`(D3)` on `A` and `B`, the dual associative matched pair, the
coadjoint anti-dendriform matched pair, and `HasCompatibleDoubleConnes e` are equivalent. -/
theorem antiDendriformDuality_tfae [Invertible (2 : R)] (e : B ≃ₗ[R] Module.Dual R A) :
    List.TFAE [IsDBialgebra (dualComulSucc e) (dualComulPrec e), DualD123(e),
      CoadjAssocMP(R, A, B, e), CoadjMP(R, A, B, e), HasCompatibleDoubleConnes e] := by
  tfae_have 1 ↔ 2 := isDBialgebra_dualComul_iff_compat_and_dual e
  tfae_have 1 ↔ 3 := isDBialgebra_dualComul_iff_isAssocMatchedPair e
  tfae_have 4 ↔ 3 := isMatchedPair_coadjoint_iff_isAssocMatchedPair_coadjoint e
  tfae_have 5 ↔ 3 := hasCompatibleDoubleConnes_iff_isAssocMatchedPair_coadjoint e
  tfae_finish

end DualBialgebraMain

section DualBialgebraField

/-- Field specialization of `isDBialgebra_matchedPair_tfae` (no characteristic restriction). -/
theorem isDBialgebra_matchedPair_tfae_of_field {k A B : Type*} [Field k]
    [AntiDendriformRing A] [AntiDendriformModule k A] [AntiDendriformRing B]
    [AntiDendriformModule k B] [FiniteDimensional k A] (e : B ≃ₗ[k] Module.Dual k A) :
    List.TFAE [IsDBialgebra (dualComulSucc e) (dualComulPrec e), DualD123(e),
      CoadjAssocMP(k, A, B, e)] :=
  isDBialgebra_matchedPair_tfae e

/-- Field specialization of `antiDendriformDuality_tfae` under `[NeZero (2 : k)]`. -/
theorem antiDendriformDuality_tfae_of_field {k A B : Type*} [Field k] [NeZero (2 : k)]
    [AntiDendriformRing A] [AntiDendriformModule k A] [AntiDendriformRing B]
    [AntiDendriformModule k B] [FiniteDimensional k A] (e : B ≃ₗ[k] Module.Dual k A) :
    let _ : Invertible (2 : k) := invertibleOfNonzero (NeZero.ne (2 : k))
    List.TFAE [IsDBialgebra (dualComulSucc e) (dualComulPrec e), DualD123(e),
      CoadjAssocMP(k, A, B, e), CoadjMP(k, A, B, e), HasCompatibleDoubleConnes e] := by
  let _ : Invertible (2 : k) := invertibleOfNonzero (NeZero.ne (2 : k))
  exact antiDendriformDuality_tfae e

end DualBialgebraField

/-! ### 6. Nontrivial Positive and Negative Witnesses over `ℚ` -/

namespace QuadraticNilpotent

/-- `QuadraticNilpotent` is finite-dimensional over `ℚ`. -/
instance instModuleFinite : Module.Finite ℚ QuadraticNilpotent :=
  Module.Finite.equiv
    ({ toFun := fun v ↦ v 0 • e₀ + v 1 • e₁
       invFun := fun x i ↦ if i = 0 then coord₀ x else coord₁ x
       left_inv := fun v ↦ by ext i; fin_cases i <;> simp
       right_inv := fun x ↦ by ext i; fin_cases i <;> simp
       map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
       map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp } : (Fin 2 → ℚ) ≃ₗ[ℚ] _)

private lemma coord_decomp (u : QuadraticNilpotent) : u = coord₀ u • e₀ + coord₁ u • e₁ := by
  ext i; fin_cases i <;> simp

private lemma succ_eq_coord (x y : QuadraticNilpotent) :
    succ x y = (coord₀ x * coord₀ y) • e₁ := by
  have he1 : e₁ = succ e₀ e₀ := by
    ext i; fin_cases i
    · change (0 : ℚ) = (succ e₀ e₀) 0; rfl
    · change (1 : ℚ) = (succ e₀ e₀) 1; exact (mul_one (1 : ℚ)).symm
  have hp0 (u v : QuadraticNilpotent) : prec u v = 0 := rfl
  have hs1r (u : QuadraticNilpotent) : succ u e₁ = 0 := by rw [he1, prec_prec, hp0]
  have hs10 : succ e₁ e₀ = 0 := by
    rw [he1]; have hs := succ_succ e₀ e₀ e₀
    rw [hp0, zero_add, prec_prec, hp0] at hs; exact neg_eq_zero.mp hs.symm
  have hs1l (u : QuadraticNilpotent) : succ e₁ u = 0 := by
    nth_rw 1 [coord_decomp u]
    rw [succ_add, succ_smul, succ_smul, hs10, hs1r, smul_zero, smul_zero, add_zero]
  nth_rw 1 [coord_decomp x]; nth_rw 1 [coord_decomp y]
  simp only [add_succ, succ_add, smul_succ, succ_smul, hs1r, hs1l, smul_zero, add_zero, ← he1,
    smul_smul]; rw [mul_comm]

private lemma prec_eq_zero' (x y : QuadraticNilpotent) : prec x y = 0 := rfl

/-- Anti-diagonal isomorphism `b ↦ (x ↦ b 0 * x 1 + b 1 * x 0)` on `QuadraticNilpotent`. -/
def antiDiagDualEquiv : QuadraticNilpotent ≃ₗ[ℚ] Module.Dual ℚ QuadraticNilpotent where
  toFun b := coord₀ b • coord₁ + coord₁ b • coord₀
  invFun φ := φ e₁ • e₀ + φ e₀ • e₁
  left_inv b := by ext i; fin_cases i <;> simp
  right_inv φ := by ext x; nth_rw 2 [coord_decomp x]; simp [mul_comm]; ring
  map_add' b₁ b₂ := by ext x; simp; ring
  map_smul' r b := by ext x; simp; ring

@[simp, grind =] theorem antiDiagDualEquiv_apply (b x : QuadraticNilpotent) :
    antiDiagDualEquiv b x = coord₀ b * coord₁ x + coord₁ b * coord₀ x := rfl

/-- Diagonal isomorphism `b ↦ (x ↦ b 0 * x 0 + b 1 * x 1)` on `QuadraticNilpotent`. -/
def diagDualEquiv : QuadraticNilpotent ≃ₗ[ℚ] Module.Dual ℚ QuadraticNilpotent where
  toFun b := coord₀ b • coord₀ + coord₁ b • coord₁
  invFun φ := φ e₀ • e₀ + φ e₁ • e₁
  left_inv b := by ext i; fin_cases i <;> simp
  right_inv φ := by ext x; nth_rw 2 [coord_decomp x]; simp [mul_comm]
  map_add' b₁ b₂ := by ext x; simp; ring
  map_smul' r b := by ext x; simp; ring

@[simp, grind =] theorem diagDualEquiv_apply (b x : QuadraticNilpotent) :
    diagDualEquiv b x = coord₀ b * coord₀ x + coord₁ b * coord₁ x := rfl

/-- Under `antiDiagDualEquiv`, the dual comultiplications coincide with `(comulSucc, 0)`. -/
theorem dualComul_antiDiagDualEquiv :
    dualComulSucc antiDiagDualEquiv = comulSucc ∧ dualComulPrec antiDiagDualEquiv = 0 :=
  ⟨by ext x : 1; rw [eq_dualTensor_iff_pair antiDiagDualEquiv]; intro b₁ b₂
      simp [succ_eq_coord]; ring,
   by ext x : 1; rw [eq_dualTensor_iff_pair antiDiagDualEquiv]; intro b₁ b₂; simp [prec_eq_zero']⟩

/-- Under `diagDualEquiv`, the dual comultiplications coincide with
`(coord₁.smulRight (e₀ ⊗ₜ e₀), 0)`. -/
theorem dualComul_diagDualEquiv :
    dualComulSucc diagDualEquiv = coord₁.smulRight (e₀ ⊗ₜ[ℚ] e₀) ∧
      dualComulPrec diagDualEquiv = 0 :=
  ⟨by ext x : 1; rw [eq_dualTensor_iff_pair diagDualEquiv]; intro b₁ b₂; simp [succ_eq_coord]; ring,
   by ext x : 1; rw [eq_dualTensor_iff_pair diagDualEquiv]; intro b₁ b₂; simp [prec_eq_zero']⟩

/-- **Positive `[Nontrivial]` duality witness**: `QuadraticNilpotent` with `antiDiagDualEquiv`
satisfies all five equivalent duality conditions simultaneously. -/
theorem exists_nontrivial_duality_positive :
    let _ : Invertible (2 : ℚ) := invertibleOfNonzero (NeZero.ne (2 : ℚ))
    dot e₀ e₀ ≠ 0 ∧
      IsDBialgebra (dualComulSucc antiDiagDualEquiv) (dualComulPrec antiDiagDualEquiv) ∧
      CoadjAssocMP(ℚ, QuadraticNilpotent, QuadraticNilpotent, antiDiagDualEquiv) ∧
      CoadjMP(ℚ, QuadraticNilpotent, QuadraticNilpotent, antiDiagDualEquiv) ∧
      HasCompatibleDoubleConnes antiDiagDualEquiv := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (NeZero.ne (2 : ℚ))
  have hDB : IsDBialgebra (dualComulSucc antiDiagDualEquiv) (dualComulPrec antiDiagDualEquiv) := by
    rw [dualComul_antiDiagDualEquiv.1, dualComul_antiDiagDualEquiv.2]
    exact isDBialgebra_comulSucc.2
  have htfae := antiDendriformDuality_tfae antiDiagDualEquiv
  exact ⟨not_isAntiZinbiel.1, hDB, (htfae.out 1 3).mp hDB, (htfae.out 1 4).mp hDB,
    (htfae.out 1 5).mp hDB⟩

/-- **Negative `[Nontrivial]` duality witness**: `QuadraticNilpotent` with `diagDualEquiv`
satisfies `IsCoalgebra` while failing all five equivalent duality conditions. -/
theorem exists_nontrivial_duality_negative :
    let _ : Invertible (2 : ℚ) := invertibleOfNonzero (NeZero.ne (2 : ℚ))
    IsCoalgebra (dualComulSucc diagDualEquiv) (dualComulPrec diagDualEquiv) ∧
      ¬ IsDBialgebra (dualComulSucc diagDualEquiv) (dualComulPrec diagDualEquiv) ∧
      ¬ CoadjAssocMP(ℚ, QuadraticNilpotent, QuadraticNilpotent, diagDualEquiv) ∧
      ¬ CoadjMP(ℚ, QuadraticNilpotent, QuadraticNilpotent, diagDualEquiv) ∧
      ¬ HasCompatibleDoubleConnes diagDualEquiv := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (NeZero.ne (2 : ℚ))
  have hnotDB : ¬ IsDBialgebra (dualComulSucc diagDualEquiv) (dualComulPrec diagDualEquiv) := by
    rw [dualComul_diagDualEquiv.1, dualComul_diagDualEquiv.2]
    exact isCoalgebra_and_not_isDBialgebra_coord₁.2.2
  have htfae := antiDendriformDuality_tfae diagDualEquiv
  exact ⟨isCoalgebra_dualComul diagDualEquiv, hnotDB,
    fun h ↦ hnotDB ((htfae.out 1 3).mpr h), fun h ↦ hnotDB ((htfae.out 1 4).mpr h),
    fun h ↦ hnotDB ((htfae.out 1 5).mpr h)⟩

end QuadraticNilpotent

end AntiDendriform
