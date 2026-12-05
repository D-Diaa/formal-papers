module

public import PaperLib.GroupTheory.AsymptoticRigidity.AmalgamHomology
public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup

import PaperLib.AlgebraicGeometry.Endomorphism.AxGrothendieck.AlgClosed
import PaperLib.AlgebraicGeometry.Endomorphism.AxGrothendieck.DefinableGraph
import PaperLib.AlgebraicGeometry.Endomorphism.AxGrothendieck.General
import PaperLib.AlgebraicGeometry.Endomorphism.AxGrothendieck.Jacobson

/-!
# Index-Three Sharpness and Mal'cev Linear Residual Finiteness

Under standard Lean axioms, algebraic and linear-representation foundations for Burger--Mozes
simple tree-product
lattices:

1. **Index-three sharpness counterexample in $F_2$**: explicit Reidemeister--Schreier free basis
   of the index-$3$ subgroup $\ker(\pi_0) \le F_2$ (`Group.f2ModThreeKer`) and a twisted subgroup
   isomorphism $\phi : \ker(\pi_0) \simeq^* \ker(\pi_0 \circ \sigma)$ at $f = 2$, $d = 3$
   ($g = 4 = 2f$) whose Mayer--Vietoris map is injective
   (`Group.injective_mayerVietorisMap_f2ModThree`), yielding vanishing rational $H_2^{\mathrm{MV}}$
   (`Group.subsingleton_amalgamSecondRatHomology_f2ModThree`).
2. **Mal'cev's linear residual finiteness theorem and simple-group rigidity**: every infinite simple
   group fails `Group.ResiduallyFinite` (`IsSimpleGroup.not_residuallyFinite_of_infinite`), every
   finitely generated subgroup of $\mathrm{GL}_n(K)$ over a commutative integral domain $K$ is
   residually finite (`Matrix.GeneralLinearGroup.residuallyFinite_of_fg`), and every homomorphism
   from a finitely generated infinite simple group into $\mathrm{GL}_n(K)$ or into the unitary group
   `unitary (Matrix n n K)` is trivial.

## Main declarations

- `Group.f2ModThreeSwapAut`, `Group.f2ModThreeSwapKer`, `Group.index_f2ModThreeSwapKer`,
  `Group.f2KerBasisWord`, `Group.f2KerEvalHom`, `Group.bijective_f2KerEvalHom`,
  `Group.f2ModThreeKerFreeEquiv`, `Group.f2FourBasisTwistAut`, `Group.f2ModThreeSwapKerEquiv`,
  `Group.f2ModThreeKerIso`, `Group.injective_mayerVietorisMap_f2ModThree`,
  `Group.subsingleton_amalgamSecondRatHomology_f2ModThree`: Reidemeister--Schreier basis and
  index-$3$ sharpness counterexample in `FreeGroup (Fin 2)`.
- `IsSimpleGroup.not_residuallyFinite_of_infinite`,
  `Matrix.GeneralLinearGroup.residuallyFinite_of_fg`,
  `Matrix.GeneralLinearGroup.monoidHom_eq_one_of_isSimpleGroup`,
  `Matrix.unitary_monoidHom_eq_one_of_isSimpleGroup`: proved under standard Lean axioms, Mal'cev
  linear residual finiteness
  and representation rigidity for finitely generated infinite simple groups.
-/

@[expose] public section

/-! ### 1. Index-Three Sharpness Counterexample in `FreeGroup (Fin 2)` -/

section IndexThreeSchreierBasis

namespace Group

/-- Automorphism $\sigma$ of $F_2$ swapping generators $0$ and $1$. -/
def f2ModThreeSwapAut : FreeGroup (Fin 2) ≃* FreeGroup (Fin 2) :=
  FreeGroup.freeGroupCongr (Equiv.swap (0 : Fin 2) 1)

/-- Definitional unfolding of `Group.f2ModThreeSwapAut`. -/
lemma f2ModThreeSwapAut_def :
    f2ModThreeSwapAut = FreeGroup.freeGroupCongr (Equiv.swap (0 : Fin 2) 1) := rfl

/-- `Group.f2ModThreeSwapAut` maps generator `0` to generator `1`. -/
@[simp, grind =] lemma f2ModThreeSwapAut_of_zero :
    f2ModThreeSwapAut (FreeGroup.of 0) = FreeGroup.of 1 := by simp [f2ModThreeSwapAut]

/-- `Group.f2ModThreeSwapAut` maps generator `1` to generator `0`. -/
@[simp, grind =] lemma f2ModThreeSwapAut_of_one :
    f2ModThreeSwapAut (FreeGroup.of 1) = FreeGroup.of 0 := by simp [f2ModThreeSwapAut]

/-- `Group.f2ModThreeSwapAut` is an involution on `FreeGroup (Fin 2)`. -/
@[simp, grind =] lemma f2ModThreeSwapAut_apply_self (w : FreeGroup (Fin 2)) :
    f2ModThreeSwapAut (f2ModThreeSwapAut w) = w := by
  have hcomp : f2ModThreeSwapAut.toMonoidHom.comp f2ModThreeSwapAut.toMonoidHom =
      MonoidHom.id (FreeGroup (Fin 2)) := by apply FreeGroup.ext_hom; intro i; fin_cases i <;> simp
  exact DFunLike.congr_fun hcomp w

/-- The inverse of `Group.f2ModThreeSwapAut` coincides with `Group.f2ModThreeSwapAut`. -/
@[simp, grind =] lemma f2ModThreeSwapAut_symm_apply (w : FreeGroup (Fin 2)) :
    f2ModThreeSwapAut.symm w = f2ModThreeSwapAut w :=
  f2ModThreeSwapAut.injective (by rw [MulEquiv.apply_symm_apply, f2ModThreeSwapAut_apply_self])

/-- Second index-$3$ subgroup $G_2 = \ker(\pi_0 \circ \sigma) \le F_2$. -/
def f2ModThreeSwapKer : Subgroup (FreeGroup (Fin 2)) :=
  (f2ModThreeHom.comp f2ModThreeSwapAut.toMonoidHom).ker

/-- Definitional unfolding of `Group.f2ModThreeSwapKer`. -/
lemma f2ModThreeSwapKer_def :
    f2ModThreeSwapKer = (f2ModThreeHom.comp f2ModThreeSwapAut.toMonoidHom).ker := rfl

/-- Membership characterization for `Group.f2ModThreeSwapKer`. -/
@[simp, grind =] lemma mem_f2ModThreeSwapKer_iff (w : FreeGroup (Fin 2)) :
    w ∈ f2ModThreeSwapKer ↔ f2ModThreeHom (f2ModThreeSwapAut w) = 1 := Iff.rfl

/-- `Group.f2ModThreeSwapKer` has finite index in $\mathrm{FreeGroup}(\mathrm{Fin}\ 2)$. -/
instance instFiniteIndexF2ModThreeSwapKer : f2ModThreeSwapKer.FiniteIndex :=
  Subgroup.finiteIndex_ker (f2ModThreeHom.comp f2ModThreeSwapAut.toMonoidHom)

/-- `Group.f2ModThreeSwapKer` has exact index $3$ in $\mathrm{FreeGroup}(\mathrm{Fin}\ 2)$. -/
@[simp, grind =] theorem index_f2ModThreeSwapKer : f2ModThreeSwapKer.index = 3 := by
  have hsurj : Function.Surjective (f2ModThreeHom.comp f2ModThreeSwapAut.toMonoidHom) :=
    surjective_f2ModThreeHom.comp f2ModThreeSwapAut.surjective
  rw [f2ModThreeSwapKer_def, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj]
  have e : (⊤ : Subgroup (Multiplicative (ZMod 3))) ≃ Multiplicative (ZMod 3) := Equiv.Set.univ _
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

/-- Four Reidemeister--Schreier basis words of `Group.f2ModThreeKer` in $F_2$. -/
def f2KerBasisWord (i : Fin 4) : FreeGroup (Fin 2) :=
  if i = 0 then FreeGroup.of 0 ^ 3 else if i = 1 then FreeGroup.of 1
  else if i = 2 then FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹
  else FreeGroup.of 0 ^ 2 * FreeGroup.of 1 * (FreeGroup.of 0 ^ 2)⁻¹

/-- Definitional unfolding of `Group.f2KerBasisWord`. -/
lemma f2KerBasisWord_def (i : Fin 4) : f2KerBasisWord i =
    if i = 0 then FreeGroup.of 0 ^ 3 else if i = 1 then FreeGroup.of 1
    else if i = 2 then FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹
    else FreeGroup.of 0 ^ 2 * FreeGroup.of 1 * (FreeGroup.of 0 ^ 2)⁻¹ := rfl

/-- Evaluation of `Group.f2KerBasisWord` at index `0`. -/
@[simp, grind =] lemma f2KerBasisWord_zero : f2KerBasisWord 0 = FreeGroup.of 0 ^ 3 := rfl

/-- Evaluation of `Group.f2KerBasisWord` at index `1`. -/
@[simp, grind =] lemma f2KerBasisWord_one : f2KerBasisWord 1 = FreeGroup.of 1 := rfl

/-- Evaluation of `Group.f2KerBasisWord` at index `2`. -/
@[simp, grind =] lemma f2KerBasisWord_two :
    f2KerBasisWord 2 = FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ := rfl

/-- Evaluation of `Group.f2KerBasisWord` at index `3`. -/
@[simp, grind =] lemma f2KerBasisWord_three :
    f2KerBasisWord 3 = FreeGroup.of 0 ^ 2 * FreeGroup.of 1 * (FreeGroup.of 0 ^ 2)⁻¹ := rfl

/-- Every basis word `Group.f2KerBasisWord i` lies in `Group.f2ModThreeKer`. -/
lemma mem_f2ModThreeKer_f2KerBasisWord (i : Fin 4) : f2KerBasisWord i ∈ f2ModThreeKer := by
  rw [mem_f2ModThreeKer_iff]
  fin_cases i
  · dsimp
    rw [map_pow, f2ModThreeHom_of_zero]
    exact Multiplicative.toAdd.injective (by decide)
  all_goals simp

/-- Evaluation homomorphism from $\mathrm{FreeGroup}(\mathrm{Fin}\ 4)$ to `Group.f2ModThreeKer`
sending generator $i$ to `Group.f2KerBasisWord` $i$. -/
def f2KerEvalHom : FreeGroup (Fin 4) →* f2ModThreeKer :=
  FreeGroup.lift fun i ↦ ⟨f2KerBasisWord i, mem_f2ModThreeKer_f2KerBasisWord i⟩

/-- Definitional unfolding of `Group.f2KerEvalHom`. -/
lemma f2KerEvalHom_def : f2KerEvalHom =
    FreeGroup.lift fun i ↦ ⟨f2KerBasisWord i, mem_f2ModThreeKer_f2KerBasisWord i⟩ := rfl

/-- Evaluation of `Group.f2KerEvalHom` on a free generator `FreeGroup.of i`. -/
@[simp, grind =] lemma f2KerEvalHom_of (i : Fin 4) :
    f2KerEvalHom (FreeGroup.of i) = ⟨f2KerBasisWord i, mem_f2ModThreeKer_f2KerBasisWord i⟩ := by
  simp [f2KerEvalHom_def]

private def f2KerStepZero : Equiv.Perm (FreeGroup (Fin 4) × Fin 3) where
  toFun s := if s.2 = 0 then (s.1, 1) else if s.2 = 1 then (s.1, 2) else (s.1 * FreeGroup.of 0, 0)
  invFun s := if s.2 = 0 then (s.1 * (FreeGroup.of 0)⁻¹, 2)
    else if s.2 = 1 then (s.1, 0) else (s.1, 1)
  left_inv := fun ⟨_, r⟩ ↦ by fin_cases r <;> simp
  right_inv := fun ⟨_, r⟩ ↦ by fin_cases r <;> simp

private def f2KerStepOne : Equiv.Perm (FreeGroup (Fin 4) × Fin 3) where
  toFun s := if s.2 = 0 then (s.1 * FreeGroup.of 1, 0)
    else if s.2 = 1 then (s.1 * FreeGroup.of 2, 1) else (s.1 * FreeGroup.of 3, 2)
  invFun s := if s.2 = 0 then (s.1 * (FreeGroup.of 1)⁻¹, 0)
    else if s.2 = 1 then (s.1 * (FreeGroup.of 2)⁻¹, 1) else (s.1 * (FreeGroup.of 3)⁻¹, 2)
  left_inv := fun ⟨_, r⟩ ↦ by fin_cases r <;> simp
  right_inv := fun ⟨_, r⟩ ↦ by fin_cases r <;> simp

private def f2KerRightAct : FreeGroup (Fin 2) →* (Equiv.Perm (FreeGroup (Fin 4) × Fin 3))ᵐᵒᵖ :=
  FreeGroup.lift fun i ↦ if i = 0 then MulOpposite.op f2KerStepZero else MulOpposite.op f2KerStepOne

private lemma unop_f2KerRightAct_zero :
    MulOpposite.unop (f2KerRightAct (FreeGroup.of 0)) = f2KerStepZero := by simp [f2KerRightAct]

private lemma unop_f2KerRightAct_one :
    MulOpposite.unop (f2KerRightAct (FreeGroup.of 1)) = f2KerStepOne := by simp [f2KerRightAct]

private def f2KerStateEval (s : FreeGroup (Fin 4) × Fin 3) : FreeGroup (Fin 2) :=
  (f2KerEvalHom s.1 : FreeGroup (Fin 2)) * FreeGroup.of 0 ^ s.2.1

private lemma f2KerStateEval_act (s : FreeGroup (Fin 4) × Fin 3) (u : FreeGroup (Fin 2)) :
    f2KerStateEval ((MulOpposite.unop (f2KerRightAct u)) s) = f2KerStateEval s * u := by
  induction u using FreeGroup.induction_on generalizing s with
  | one => simp [f2KerStateEval]
  | of i =>
    rcases s with ⟨w, r⟩; fin_cases i
    · change f2KerStateEval ((MulOpposite.unop (f2KerRightAct (FreeGroup.of 0))) (w, r)) = _
      rw [unop_f2KerRightAct_zero]; fin_cases r
      · simp [f2KerStepZero, f2KerStateEval]
      · simp [f2KerStepZero, f2KerStateEval, sq, mul_assoc]
      · simp [f2KerStepZero, f2KerStateEval, pow_succ, mul_assoc]
    · change f2KerStateEval ((MulOpposite.unop (f2KerRightAct (FreeGroup.of 1))) (w, r)) = _
      rw [unop_f2KerRightAct_one]; fin_cases r
      · simp [f2KerStepOne, f2KerStateEval]
      · simp [f2KerStepOne, f2KerStateEval, mul_assoc]
      · simp [f2KerStepOne, f2KerStateEval, sq, mul_assoc]
  | inv_of i ih =>
    let s' := (MulOpposite.unop (f2KerRightAct (FreeGroup.of i)⁻¹)) s
    have hs' : (MulOpposite.unop (f2KerRightAct (FreeGroup.of i))) s' = s := by
      change ((MulOpposite.unop
        (f2KerRightAct (FreeGroup.of i)⁻¹ * f2KerRightAct (FreeGroup.of i)))) s = s
      rw [← map_mul, inv_mul_cancel, map_one]; rfl
    exact eq_mul_inv_of_mul_eq (hs' ▸ ih s').symm
  | mul u₁ u₂ ih₁ ih₂ =>
    simp only [map_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply]; rw [ih₂, ih₁, mul_assoc]

private lemma f2KerRightAct_left_mul (v w : FreeGroup (Fin 4)) (r : Fin 3) (u : FreeGroup (Fin 2)) :
    (MulOpposite.unop (f2KerRightAct u)) (v * w, r) =
      (v * ((MulOpposite.unop (f2KerRightAct u)) (w, r)).1,
        ((MulOpposite.unop (f2KerRightAct u)) (w, r)).2) := by
  have hstep : ∀ (p : Equiv.Perm (FreeGroup (Fin 4) × Fin 3)),
      (p = f2KerStepZero ∨ p = f2KerStepOne ∨ p = f2KerStepZero.symm ∨ p = f2KerStepOne.symm) →
      ∀ (w' : FreeGroup (Fin 4)) (r' : Fin 3),
        p (v * w', r') = (v * (p (w', r')).1, (p (w', r')).2) := by
    rintro p (rfl | rfl | rfl | rfl) w' r' <;> fin_cases r' <;>
      simp [f2KerStepZero, f2KerStepOne, mul_assoc]
  induction u using FreeGroup.induction_on generalizing w r with
  | one => rfl
  | of i =>
    fin_cases i
    · exact hstep _ (Or.inl unop_f2KerRightAct_zero) w r
    · exact hstep _ (Or.inr (Or.inl unop_f2KerRightAct_one)) w r
  | inv_of i _ =>
    fin_cases i
    · exact hstep _ (Or.inr (Or.inr (Or.inl (by
        rw [map_inv]; exact congrArg Equiv.symm unop_f2KerRightAct_zero)))) w r
    · exact hstep _ (Or.inr (Or.inr (Or.inr (by
        rw [map_inv]; exact congrArg Equiv.symm unop_f2KerRightAct_one)))) w r
  | mul u₁ u₂ ih₁ ih₂ =>
    simp only [map_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply]; rw [ih₁, ih₂]

private lemma f2KerRightAct_evalGen (w : FreeGroup (Fin 4)) :
    (MulOpposite.unop (f2KerRightAct (f2KerEvalHom w : FreeGroup (Fin 2)))) (1, 0) = (w, 0) := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of i =>
    rw [f2KerEvalHom_of]
    fin_cases i
    · simp [pow_succ, unop_f2KerRightAct_zero, f2KerStepZero]
    · simp [unop_f2KerRightAct_one, f2KerStepOne]
    · simp [unop_f2KerRightAct_zero, unop_f2KerRightAct_one, f2KerStepZero, f2KerStepOne]
    · simp [sq, mul_inv_rev, unop_f2KerRightAct_zero, unop_f2KerRightAct_one,
        f2KerStepZero, f2KerStepOne]
  | inv_of i ih =>
    have hinv : (f2KerEvalHom (FreeGroup.of i)⁻¹ : FreeGroup (Fin 2)) =
        (f2KerEvalHom (FreeGroup.of i) : FreeGroup (Fin 2))⁻¹ := by simp
    rw [hinv]; apply (MulOpposite.unop (f2KerRightAct (f2KerEvalHom (FreeGroup.of i)))).injective
    have hcancel : (MulOpposite.unop (f2KerRightAct (f2KerEvalHom (FreeGroup.of i))))
        ((MulOpposite.unop (f2KerRightAct (f2KerEvalHom (FreeGroup.of i) : FreeGroup (Fin 2))⁻¹))
          (1, 0)) = (1, 0) := by
      change ((MulOpposite.unop
        (f2KerRightAct (f2KerEvalHom (FreeGroup.of i) : FreeGroup (Fin 2))⁻¹ *
          f2KerRightAct (f2KerEvalHom (FreeGroup.of i))))) (1, 0) = (1, 0)
      rw [← map_mul, inv_mul_cancel, map_one]; rfl
    have hrhs := f2KerRightAct_left_mul (FreeGroup.of i)⁻¹ 1 0
      (f2KerEvalHom (FreeGroup.of i) : FreeGroup (Fin 2))
    rw [mul_one] at hrhs; rw [hcancel, hrhs, ih, inv_mul_cancel]
  | mul w₁ w₂ ih₁ ih₂ =>
    simp only [map_mul, Subgroup.coe_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply]
    have h2 := f2KerRightAct_left_mul w₁ 1 0 (f2KerEvalHom w₂ : FreeGroup (Fin 2))
    rw [mul_one] at h2; rw [ih₁, h2, ih₂]

/-- Bijectivity of `Group.f2KerEvalHom` onto the index-$3$ subgroup `Group.f2ModThreeKer`. -/
theorem bijective_f2KerEvalHom : Function.Bijective f2KerEvalHom := by
  refine ⟨fun w₁ w₂ hw ↦ ?_, fun u ↦ ⟨((MulOpposite.unop (f2KerRightAct u.1)) (1, 0)).1, ?_⟩⟩
  · have h1 := f2KerRightAct_evalGen w₁
    rw [hw, f2KerRightAct_evalGen w₂] at h1
    exact (Prod.mk.inj h1).1.symm
  · apply Subtype.ext
    have hsnd : ((MulOpposite.unop (f2KerRightAct u.1)) (1, 0)).2 = 0 := by
      have heq := congrArg f2ModThreeHom (f2KerStateEval_act (1, 0) u.1)
      have hker : ∀ w : FreeGroup (Fin 4),
          f2ModThreeHom (f2KerEvalHom w : FreeGroup (Fin 2)) = 1 := fun w ↦ (f2KerEvalHom w).2
      have hu : f2ModThreeHom u.1 = 1 := u.2
      simp only [f2KerStateEval, map_mul, hker, Subgroup.coe_one, map_one, one_mul, map_pow,
        f2ModThreeHom_of_zero, Fin.val_zero, pow_zero, hu] at heq
      have hadd := congrArg Multiplicative.toAdd heq
      simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, toAdd_one] at hadd
      have hcast := congrArg ZMod.val hadd
      rw [ZMod.val_natCast_of_lt ((MulOpposite.unop (f2KerRightAct u.1)) (1, 0)).2.2,
        ZMod.val_zero] at hcast
      exact Fin.ext hcast
    have heval := f2KerStateEval_act (1, 0) u.1
    have hinit : f2KerStateEval (1, 0) = 1 := by simp [f2KerStateEval]
    rwa [f2KerStateEval, hsnd, Fin.val_zero, pow_zero, mul_one, hinit, one_mul] at heval

/-- Reidemeister--Schreier isomorphism between $\mathrm{FreeGroup}(\mathrm{Fin}\ 4)$ and
`Group.f2ModThreeKer`. -/
noncomputable def f2ModThreeKerFreeEquiv : FreeGroup (Fin 4) ≃* f2ModThreeKer :=
  MulEquiv.ofBijective f2KerEvalHom bijective_f2KerEvalHom

/-- Definitional unfolding of `Group.f2ModThreeKerFreeEquiv` as a monoid homomorphism. -/
lemma f2ModThreeKerFreeEquiv_def :
    f2ModThreeKerFreeEquiv.toMonoidHom = f2KerEvalHom := rfl

/-- Evaluation of `Group.f2ModThreeKerFreeEquiv` agrees with `Group.f2KerEvalHom`. -/
@[simp, grind =] lemma f2ModThreeKerFreeEquiv_apply (w : FreeGroup (Fin 4)) :
    f2ModThreeKerFreeEquiv w = f2KerEvalHom w := rfl

/-- Left-inverse cancellation of `Group.f2ModThreeKerFreeEquiv.symm` on `Group.f2KerEvalHom`. -/
@[simp, grind =] lemma f2ModThreeKerFreeEquiv_symm_f2KerEvalHom (w : FreeGroup (Fin 4)) :
    f2ModThreeKerFreeEquiv.symm (f2KerEvalHom w) = w :=
  f2ModThreeKerFreeEquiv.symm_apply_apply w

/-- Nielsen automorphism of $\mathrm{FreeGroup}(\mathrm{Fin}\ 4)$ sending $(y_0,y_1,y_2,y_3)$ to
$(y_2 y_1^{-1}, y_3 y_1^{-1}, y_0, y_1)$. -/
def f2FourBasisTwistAut : FreeGroup (Fin 4) ≃* FreeGroup (Fin 4) :=
  MonoidHom.toMulEquiv
    (FreeGroup.lift fun i ↦ if i = 0 then FreeGroup.of 2 * (FreeGroup.of 1)⁻¹
      else if i = 1 then FreeGroup.of 3 * (FreeGroup.of 1)⁻¹
      else if i = 2 then FreeGroup.of 0 else FreeGroup.of 1)
    (FreeGroup.lift fun i ↦ if i = 0 then FreeGroup.of 2 else if i = 1 then FreeGroup.of 3
      else if i = 2 then FreeGroup.of 0 * FreeGroup.of 3 else FreeGroup.of 1 * FreeGroup.of 3)
    (by apply FreeGroup.ext_hom; intro i; fin_cases i <;> simp)
    (by apply FreeGroup.ext_hom; intro i; fin_cases i <;> simp)

/-- Definitional unfolding of `Group.f2FourBasisTwistAut` as a monoid homomorphism. -/
lemma f2FourBasisTwistAut_def : f2FourBasisTwistAut.toMonoidHom =
    FreeGroup.lift fun i : Fin 4 ↦ if i = 0 then FreeGroup.of 2 * (FreeGroup.of 1)⁻¹
      else if i = 1 then FreeGroup.of 3 * (FreeGroup.of 1)⁻¹
      else if i = 2 then FreeGroup.of 0 else FreeGroup.of 1 := rfl

/-- Action of `Group.f2FourBasisTwistAut` on generator `0`. -/
@[simp, grind =] lemma f2FourBasisTwistAut_of_zero :
    f2FourBasisTwistAut (FreeGroup.of 0) = FreeGroup.of 2 * (FreeGroup.of 1)⁻¹ := by
  simp [f2FourBasisTwistAut]

/-- Action of `Group.f2FourBasisTwistAut` on generator `1`. -/
@[simp, grind =] lemma f2FourBasisTwistAut_of_one :
    f2FourBasisTwistAut (FreeGroup.of 1) = FreeGroup.of 3 * (FreeGroup.of 1)⁻¹ := by
  simp [f2FourBasisTwistAut]

/-- Action of `Group.f2FourBasisTwistAut` on generator `2`. -/
@[simp, grind =] lemma f2FourBasisTwistAut_of_two :
    f2FourBasisTwistAut (FreeGroup.of 2) = FreeGroup.of 0 := by simp [f2FourBasisTwistAut]

/-- Action of `Group.f2FourBasisTwistAut` on generator `3`. -/
@[simp, grind =] lemma f2FourBasisTwistAut_of_three :
    f2FourBasisTwistAut (FreeGroup.of 3) = FreeGroup.of 1 := by simp [f2FourBasisTwistAut]

/-- Action of `Group.f2FourBasisTwistAut.symm` on generator `0`. -/
@[simp, grind =] lemma f2FourBasisTwistAut_symm_of_zero :
    f2FourBasisTwistAut.symm (FreeGroup.of 0) = FreeGroup.of 2 := by simp [f2FourBasisTwistAut]

/-- Action of `Group.f2FourBasisTwistAut.symm` on generator `1`. -/
@[simp, grind =] lemma f2FourBasisTwistAut_symm_of_one :
    f2FourBasisTwistAut.symm (FreeGroup.of 1) = FreeGroup.of 3 := by simp [f2FourBasisTwistAut]

/-- Action of `Group.f2FourBasisTwistAut.symm` on generator `2`. -/
@[simp, grind =] lemma f2FourBasisTwistAut_symm_of_two :
    f2FourBasisTwistAut.symm (FreeGroup.of 2) = FreeGroup.of 0 * FreeGroup.of 3 := by
  simp [f2FourBasisTwistAut]

/-- Action of `Group.f2FourBasisTwistAut.symm` on generator `3`. -/
@[simp, grind =] lemma f2FourBasisTwistAut_symm_of_three :
    f2FourBasisTwistAut.symm (FreeGroup.of 3) = FreeGroup.of 1 * FreeGroup.of 3 := by
  simp [f2FourBasisTwistAut]

/-- Subgroup isomorphism `Group.f2ModThreeKer` $\simeq^*$ `Group.f2ModThreeSwapKer` induced by the
generator-swapping involution `Group.f2ModThreeSwapAut`. -/
def f2ModThreeSwapKerEquiv : f2ModThreeKer ≃* f2ModThreeSwapKer where
  toFun x := ⟨f2ModThreeSwapAut x.1, by
    rw [mem_f2ModThreeSwapKer_iff, f2ModThreeSwapAut_apply_self]; exact x.2⟩
  invFun y := ⟨f2ModThreeSwapAut y.1, y.2⟩
  left_inv x := Subtype.ext (f2ModThreeSwapAut_apply_self x.1)
  right_inv y := Subtype.ext (f2ModThreeSwapAut_apply_self y.1)
  map_mul' x y := Subtype.ext (map_mul f2ModThreeSwapAut x.1 y.1)

/-- Definitional unfolding of `Group.f2ModThreeSwapKerEquiv` in `FreeGroup (Fin 2)`. -/
lemma f2ModThreeSwapKerEquiv_def (x : f2ModThreeKer) :
    (f2ModThreeSwapKerEquiv x : FreeGroup (Fin 2)) = f2ModThreeSwapAut x.1 := rfl

/-- Underlying value of `Group.f2ModThreeSwapKerEquiv` under coercion to `FreeGroup (Fin 2)`. -/
@[simp, grind =] lemma coe_f2ModThreeSwapKerEquiv_apply (x : f2ModThreeKer) :
    (f2ModThreeSwapKerEquiv x : FreeGroup (Fin 2)) = f2ModThreeSwapAut x.1 := rfl

/-- Underlying value of `Group.f2ModThreeSwapKerEquiv.symm` under coercion to
`FreeGroup (Fin 2)`. -/
@[simp, grind =] lemma coe_f2ModThreeSwapKerEquiv_symm_apply (y : f2ModThreeSwapKer) :
    (f2ModThreeSwapKerEquiv.symm y : FreeGroup (Fin 2)) = f2ModThreeSwapAut y.1 := rfl

/-- Twisted isomorphism between `Group.f2ModThreeKer` and `Group.f2ModThreeSwapKer`. -/
noncomputable def f2ModThreeKerIso : f2ModThreeKer ≃* f2ModThreeSwapKer :=
  f2ModThreeKerFreeEquiv.symm.trans
    (f2FourBasisTwistAut.trans (f2ModThreeKerFreeEquiv.trans f2ModThreeSwapKerEquiv))

/-- Definitional unfolding of `Group.f2ModThreeKerIso`. -/
lemma f2ModThreeKerIso_def : f2ModThreeKerIso =
    f2ModThreeKerFreeEquiv.symm.trans
      (f2FourBasisTwistAut.trans (f2ModThreeKerFreeEquiv.trans f2ModThreeSwapKerEquiv)) := rfl

/-- Underlying value of `Group.f2ModThreeKerIso` under coercion to `FreeGroup (Fin 2)`. -/
@[simp, grind =] lemma coe_f2ModThreeKerIso_apply (x : f2ModThreeKer) :
    (f2ModThreeKerIso x : FreeGroup (Fin 2)) =
      f2ModThreeSwapAut
        (f2KerEvalHom (f2FourBasisTwistAut (f2ModThreeKerFreeEquiv.symm x)) :
          FreeGroup (Fin 2)) := rfl

/-- Underlying value of `Group.f2ModThreeKerIso.symm` under coercion to `FreeGroup (Fin 2)`. -/
@[simp, grind =] lemma coe_f2ModThreeKerIso_symm_apply (y : f2ModThreeSwapKer) :
    (f2ModThreeKerIso.symm y : FreeGroup (Fin 2)) =
      (f2KerEvalHom
        (f2FourBasisTwistAut.symm (f2ModThreeKerFreeEquiv.symm (f2ModThreeSwapKerEquiv.symm y))) :
          FreeGroup (Fin 2)) := rfl

private noncomputable def f2RatCoordEquiv :
    RatAbelianization (FreeGroup (Fin 2)) ≃ₗ[ℚ] (Fin 2 → ℚ) :=
  (freeGroupBasisRatAbelianization (FreeGroupBasis.ofFreeGroup (Fin 2))).equivFun

private lemma f2RatCoordEquiv_elem_apply (q : ℚ) (i j : Fin 2) :
    f2RatCoordEquiv (ratAbelianizationElem q (FreeGroup.of i)) j = if i = j then q else 0 := by
  have hq : ratAbelianizationElem q (FreeGroup.of i) =
      q • freeGroupBasisRatAbelianization (FreeGroupBasis.ofFreeGroup (Fin 2)) i := by simp
  rw [f2RatCoordEquiv, hq, map_smul, Pi.smul_apply, Module.Basis.equivFun_self, smul_eq_mul,
    mul_ite, mul_one, mul_zero]

/-- Boundary counterexample at $f = 2$, $[F : G_i] = 3$ ($g = 4 = 2f$): for `Group.f2ModThreeKer`,
`Group.f2ModThreeSwapKer`, and `Group.f2ModThreeKerIso`, `Group.mayerVietorisMap` is injective. -/
theorem injective_mayerVietorisMap_f2ModThree :
    Function.Injective
      (mayerVietorisMap f2ModThreeKer.subtype
        (f2ModThreeSwapKer.subtype.comp f2ModThreeKerIso.toMonoidHom)) := by
  let bG : Module.Basis (Fin 4) ℚ (RatAbelianization f2ModThreeKer) :=
    (freeGroupBasisRatAbelianization (FreeGroupBasis.ofFreeGroup (Fin 4))).map
      (ratAbelianizationLinearEquiv f2ModThreeKerFreeEquiv)
  let eOut := f2RatCoordEquiv.prodCongr f2RatCoordEquiv
  let L : (Fin 4 → ℚ) →ₗ[ℚ] ((Fin 2 → ℚ) × (Fin 2 → ℚ)) :=
    eOut.toLinearMap.comp ((mayerVietorisMap f2ModThreeKer.subtype
      (f2ModThreeSwapKer.subtype.comp f2ModThreeKerIso.toMonoidHom)).comp
      bG.equivFun.symm.toLinearMap)
  suffices hL : Function.Injective L from fun u v huv ↦ bG.equivFun.injective (hL (by
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, huv]))
  have hbG : ∀ k : Fin 4, bG.equivFun.symm (Pi.single k 1) =
      ratAbelianizationElem 1 (f2ModThreeKerFreeEquiv (FreeGroup.of k)) := fun k ↦ by
    have hself : bG.equivFun (bG k) = Pi.single k 1 := by
      ext j; fin_cases k <;> fin_cases j <;> simp [Module.Basis.equivFun_self]
    rw [← hself, LinearEquiv.symm_apply_apply]
    change ratAbelianizationLinearEquiv f2ModThreeKerFreeEquiv
      (freeGroupBasisRatAbelianization (FreeGroupBasis.ofFreeGroup (Fin 4)) k) = _
    simp
  have hcol : ∀ k : Fin 4, L (Pi.single k 1) =
      if k = 0 then (![3, 0], ![0, 0]) else if k = 1 then (![0, 1], ![0, 0])
      else if k = 2 then (![0, 1], ![0, -3]) else (![0, 1], ![-1, 0]) := fun k ↦ by
    have hL_k : L (Pi.single k 1) =
        (f2RatCoordEquiv (ratAbelianizationElem 1 (f2KerBasisWord k)),
          -f2RatCoordEquiv (ratAbelianizationElem 1
            (f2ModThreeSwapAut (f2KerEvalHom (f2FourBasisTwistAut (FreeGroup.of k)) :
              FreeGroup (Fin 2))))) := by
      simp only [L, eOut, LinearMap.comp_apply, LinearEquiv.coe_coe, hbG k, mayerVietorisMap_apply,
        ratAbelianizationMap_elem, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        Subgroup.coe_subtype, LinearEquiv.prodCongr_apply, map_neg]
      rw [coe_f2ModThreeKerIso_apply, MulEquiv.symm_apply_apply]
      simp
    rw [hL_k]
    fin_cases k <;> refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
    · fin_cases j <;> simp [f2RatCoordEquiv_elem_apply]
    · fin_cases j <;> simp
    · fin_cases j <;> simp [f2RatCoordEquiv_elem_apply]
    · fin_cases j <;> simp
    · fin_cases j <;> simp [f2RatCoordEquiv_elem_apply]
    · fin_cases j <;> simp [f2RatCoordEquiv_elem_apply]
    · fin_cases j <;> simp [f2RatCoordEquiv_elem_apply]
    · fin_cases j <;> simp [f2RatCoordEquiv_elem_apply]
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro c hc
  rw [LinearMap.mem_ker] at hc
  have hsum : c = c 0 • Pi.single 0 1 + c 1 • Pi.single 1 1 +
      c 2 • Pi.single 2 1 + c 3 • Pi.single 3 1 := by ext i; fin_cases i <;> simp
  rw [hsum, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    hcol 0, hcol 1, hcol 2, hcol 3] at hc
  have h10 := congrFun (congrArg Prod.fst hc) 0; have h11 := congrFun (congrArg Prod.fst hc) 1
  have h20 := congrFun (congrArg Prod.snd hc) 0; have h21 := congrFun (congrArg Prod.snd hc) 1
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq, Prod.smul_mk, Prod.mk_add_mk,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] at h10 h11 h20 h21
  have hc0 : c 0 = 0 := by linarith
  have hc3 : c 3 = 0 := by linarith
  have hc2 : c 2 = 0 := by linarith
  have hc1 : c 1 = 0 := by linarith
  ext i; fin_cases i; exacts [hc0, hc1, hc2, hc3]

/-- Vanishing (`Subsingleton`) of `Group.AmalgamSecondRatHomology` for `Group.f2ModThreeKerIso`. -/
theorem subsingleton_amalgamSecondRatHomology_f2ModThree :
    Subsingleton
      (AmalgamSecondRatHomology f2ModThreeKer.subtype
        (f2ModThreeSwapKer.subtype.comp f2ModThreeKerIso.toMonoidHom)) := by
  have hbot : AmalgamSecondRatHomology f2ModThreeKer.subtype
      (f2ModThreeSwapKer.subtype.comp f2ModThreeKerIso.toMonoidHom) = ⊥ :=
    (amalgamSecondRatHomology_def _ _).trans
      (LinearMap.ker_eq_bot.mpr injective_mayerVietorisMap_f2ModThree)
  exact hbot ▸ inferInstance

end Group

end IndexThreeSchreierBasis

/-! ### 2. standard Lean axioms Mal'cev Linear Residual Finiteness and Simple-Group Rigidity -/

section MalcevLinearResidualFiniteness

/-- Every infinite simple group fails `Group.ResiduallyFinite`. -/
theorem IsSimpleGroup.not_residuallyFinite_of_infinite {G : Type*} [Group G] [Infinite G]
    [IsSimpleGroup G] : ¬ Group.ResiduallyFinite G := by
  intro hRF
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨H, hgH⟩ := Group.exists_finiteIndexNormalSubgroup_notMem g hg
  have : H.toSubgroup.Normal := H.isNormal'
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H.toSubgroup with hbot | htop
  · have hfinQ : Finite (G ⧸ H.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
    have hfinG : Finite G :=
      Finite.of_equiv (G ⧸ H.toSubgroup)
        ((QuotientGroup.quotientBot.symm.trans
          (QuotientGroup.quotientMulEquivOfEq hbot.symm)).symm.toEquiv)
    exact not_finite G
  · exact hgH (by change g ∈ H.toSubgroup; rw [htop]; trivial)

namespace Matrix

namespace GeneralLinearGroup

/-- **Mal'cev's Theorem**: every finitely generated subgroup `H` of `Matrix.GeneralLinearGroup n K`
over a commutative integral domain `K` is residually finite (`Group.ResiduallyFinite`). -/
theorem residuallyFinite_of_fg {n K : Type*} [DecidableEq n] [Fintype n] [CommRing K]
    [IsDomain K] (H : Subgroup (Matrix.GeneralLinearGroup n K)) [Group.FG H] :
    Group.ResiduallyFinite H := by
  classical
  obtain ⟨S, hS⟩ := (‹Group.FG H›).out
  let T : Set K :=
    (Set.range fun p : S × n × n ↦ (p.1.1.1 : Matrix n n K) p.2.1 p.2.2) ∪
    (Set.range fun p : S × n × n ↦ ((p.1.1⁻¹).1 : Matrix n n K) p.2.1 p.2.2)
  have hT_fin : T.Finite := (Set.finite_range _).union (Set.finite_range _)
  let R : Subalgebra ℤ K := Algebra.adjoin ℤ T
  have : Algebra.FiniteType ℤ R := Algebra.FiniteType.adjoin_of_finite hT_fin
  have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := ℤ) (B := R)
  have hbot_prime : (⊥ : Ideal R).IsPrime :=
    ⟨bot_ne_top, fun {x y} hxy ↦ by simpa [Ideal.mem_bot] using hxy⟩
  have hbot_jac : (⊥ : Ideal R).jacobson = ⊥ :=
    IsJacobsonRing.out ‹IsJacobsonRing R› hbot_prime.isRadical
  have hmem : ∀ h : H, (∀ i j, (h.1 : Matrix n n K) i j ∈ R) ∧
      (∀ i j, ((h⁻¹).1 : Matrix n n K) i j ∈ R) := by
    intro h
    have hcl : h ∈ Subsemigroup.closure (S : Set H) := by rw [hS]; trivial
    refine Subsemigroup.closure_induction (p := fun x _ ↦
      (∀ i j, (x.1 : Matrix n n K) i j ∈ R) ∧ (∀ i j, ((x⁻¹).1 : Matrix n n K) i j ∈ R))
      ?_ ?_ hcl
    · intro x hx
      refine ⟨fun i j ↦ Algebra.subset_adjoin (Or.inl ⟨(⟨x, hx⟩, i, j), rfl⟩),
        fun i j ↦ Algebra.subset_adjoin (Or.inr ⟨(⟨x, hx⟩, i, j), rfl⟩)⟩
    · rintro x y - - ⟨hx, hxinv⟩ ⟨hy, hyinv⟩
      refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
      · change ((x.1 : Matrix n n K) * (y.1 : Matrix n n K)) i j ∈ R
        rw [Matrix.mul_apply]
        exact R.sum_mem fun k _ ↦ R.mul_mem (hx i k) (hy k j)
      · have hxy : (((x * y)⁻¹).1 : Matrix n n K) =
            ((y⁻¹).1 : Matrix n n K) * ((x⁻¹).1 : Matrix n n K) := by
          rw [_root_.mul_inv_rev]; rfl
        rw [hxy, Matrix.mul_apply]
        exact R.sum_mem fun k _ ↦ R.mul_mem (hyinv i k) (hxinv k j)
  let matOf (h : H) : Matrix n n R := Matrix.of fun i j ↦ ⟨(h.1 : Matrix n n K) i j, (hmem h).1 i j⟩
  let invOf (h : H) : Matrix n n R :=
    Matrix.of fun i j ↦ ⟨((h⁻¹).1 : Matrix n n K) i j, (hmem h).2 i j⟩
  have hmul_mat (h₁ h₂ : H) : matOf (h₁ * h₂) = matOf h₁ * matOf h₂ := by
    ext i j
    change ((h₁.1 : Matrix n n K) * (h₂.1 : Matrix n n K)) i j =
      R.val (∑ k : n, matOf h₁ i k * matOf h₂ k j)
    rw [Matrix.mul_apply, map_sum]; rfl
  have hone_mat : matOf 1 = 1 := by
    ext i j
    change (1 : Matrix n n K) i j = ((1 : Matrix n n R) i j : K)
    simp only [Matrix.one_apply]; split_ifs <;> rfl
  let liftR : H →* Matrix.GeneralLinearGroup n R :=
    { toFun h := ⟨matOf h, invOf h,
        by
          have h1 : matOf h * invOf h = matOf (h * h⁻¹) := (hmul_mat h h⁻¹).symm
          rw [mul_inv_cancel, hone_mat] at h1; exact h1,
        by
          have h2 : invOf h * matOf h = matOf (h⁻¹ * h) := (hmul_mat h⁻¹ h).symm
          rw [inv_mul_cancel, hone_mat] at h2; exact h2⟩
      map_one' := Units.ext hone_mat
      map_mul' h₁ h₂ := Units.ext (hmul_mat h₁ h₂) }
  refine Group.residuallyFinite_of_forall_exists_finite_monoidHom fun h hh ↦ ?_
  have hval_ne : h.1 ≠ 1 := fun h1 ↦ hh (Subtype.ext h1)
  have hex : ∃ i j : n, (h.1 : Matrix n n K) i j ≠ (1 : Matrix n n K) i j := by
    by_contra hall; push Not at hall
    exact hval_ne (Matrix.GeneralLinearGroup.ext hall)
  obtain ⟨i, j, hij⟩ := hex
  let a : R := (liftR h : Matrix n n R) i j - (1 : Matrix n n R) i j
  have ha0 : a ≠ 0 := by
    intro ha
    have hcoe : (a : K) = 0 := congrArg Subtype.val ha
    have h1coe : (((1 : Matrix n n R) i j : R) : K) = (1 : Matrix n n K) i j := by
      simp only [Matrix.one_apply]; split_ifs <;> rfl
    have hsub : (h.1 : Matrix n n K) i j - (1 : Matrix n n K) i j = 0 := by
      rw [← h1coe]; exact hcoe
    exact hij (sub_eq_zero.mp hsub)
  have ha_not : a ∉ (⊥ : Ideal R).jacobson := by rw [hbot_jac, Ideal.mem_bot]; exact ha0
  rw [Ideal.jacobson, Submodule.mem_sInf] at ha_not
  push Not at ha_not
  obtain ⟨𝔪, ⟨-, h𝔪⟩, ha𝔪⟩ := ha_not
  have : Finite (R ⧸ 𝔪) := Ideal.finite_quotient_of_finiteType Int.finite_quotient_of_isMaximal 𝔪
  have : Finite (Matrix.GeneralLinearGroup n (R ⧸ 𝔪)) :=
    Finite.of_injective (fun u : (Matrix n n (R ⧸ 𝔪))ˣ ↦ (u : Matrix n n (R ⧸ 𝔪)))
      Units.val_injective
  refine ⟨Matrix.GeneralLinearGroup n (R ⧸ 𝔪), inferInstance, inferInstance,
    (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk 𝔪)).comp liftR, fun h1 ↦ ha𝔪 ?_⟩
  have hij_eq := congrArg
    (fun u : Matrix.GeneralLinearGroup n (R ⧸ 𝔪) ↦ (u : Matrix n n (R ⧸ 𝔪)) i j) h1
  change Ideal.Quotient.mk 𝔪 ((liftR h : Matrix n n R) i j) = (1 : Matrix n n (R ⧸ 𝔪)) i j at hij_eq
  have h1_mk : Ideal.Quotient.mk 𝔪 ((1 : Matrix n n R) i j) = (1 : Matrix n n (R ⧸ 𝔪)) i j := by
    simp only [Matrix.one_apply]; split_ifs <;> simp
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hij_eq, h1_mk, sub_self]

/-- Every homomorphism from a finitely generated infinite simple group into
`Matrix.GeneralLinearGroup n K` over a commutative integral domain `K` is trivial (`ρ = 1`). -/
theorem monoidHom_eq_one_of_isSimpleGroup {Γ n K : Type*} [Group Γ] [Group.FG Γ] [Infinite Γ]
    [IsSimpleGroup Γ] [DecidableEq n] [Fintype n] [CommRing K] [IsDomain K]
    (ρ : Γ →* Matrix.GeneralLinearGroup n K) : ρ = 1 := by
  have : ρ.ker.Normal := ρ.normal_ker
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ρ.ker with hbot | htop
  · exfalso
    have hinj : Function.Injective ρ := (MonoidHom.ker_eq_bot_iff ρ).mp hbot
    have hbij : Function.Bijective ρ.rangeRestrict :=
      ⟨fun x y h ↦ hinj (congrArg Subtype.val h), ρ.rangeRestrict_surjective⟩
    let e : Γ ≃* ρ.range := MulEquiv.ofBijective ρ.rangeRestrict hbij
    have : Group.FG ρ.range := Group.fg_of_surjective ρ.rangeRestrict_surjective
    have : Group.ResiduallyFinite ρ.range := residuallyFinite_of_fg ρ.range
    have hRF : Group.ResiduallyFinite Γ := by
      refine Group.residuallyFinite_iff_forall_finiteIndexNormalSubgroup.mpr fun g hg ↦ ?_
      apply e.injective
      rw [map_one]
      exact Group.eq_one_of_forall_finiteIndexNormalSubgroup (e g) fun K ↦
        hg (K.comap e.toMonoidHom)
    exact IsSimpleGroup.not_residuallyFinite_of_infinite hRF
  · ext1 g
    exact MonoidHom.mem_ker.mp (htop.symm ▸ Subgroup.mem_top g)

end GeneralLinearGroup

/-- Every homomorphism from a finitely generated infinite simple group into the matrix unitary
group `unitary (Matrix n n K)` (equivalently `Matrix.unitaryGroup n K`) over a commutative
integral domain `K` with `StarRing K` is trivial (`ρ = 1`). -/
theorem unitary_monoidHom_eq_one_of_isSimpleGroup {Γ n K : Type*} [Group Γ] [Group.FG Γ]
    [Infinite Γ] [IsSimpleGroup Γ] [DecidableEq n] [Fintype n] [CommRing K] [IsDomain K]
    [StarRing K] (ρ : Γ →* unitary (Matrix n n K)) : ρ = 1 := by
  have hcomp : Unitary.toUnits.comp ρ = (1 : Γ →* Matrix.GeneralLinearGroup n K) :=
    GeneralLinearGroup.monoidHom_eq_one_of_isSimpleGroup (Unitary.toUnits.comp ρ)
  ext1 g
  apply Unitary.toUnits_injective
  have hg := DFunLike.congr_fun hcomp g
  simpa using hg

end Matrix

end MalcevLinearResidualFiniteness
