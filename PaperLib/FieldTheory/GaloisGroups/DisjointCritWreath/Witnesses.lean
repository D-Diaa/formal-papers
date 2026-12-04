module

public import PaperLib.FieldTheory.GaloisGroups.DisjointCritWreath.WreathIsomorphism
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.ComputeDegree
import TauCeti.FieldTheory.RatFunc.Transcendental

/-!
# Domain-Authentic Positive and Sharpness Witnesses for Disjoint-Orbit Wreath Products

This module provides concrete domain-authentic witnesses complementing
`PaperLib.FieldTheory.GaloisGroups.DisjointCritWreath.WreathIsomorphism`:

1. **Positive witness (`X^2 + 1` over `ℚ`)**:
   `Polynomial.exists_X_sq_add_one_rat_wreath` and
   `Polynomial.exists_iteratedPreimageField_X_sq_add_one_rat_wreath` verify that
   $X^2 + 1 \in \mathbb{Q}[X]$ has disjoint injective affine critical orbit of $0$, hence
   satisfies the full tame polynomial wreath isomorphism
   $\mathrm{Aut}_{F(t)}(E) \simeq W_{\mathcal{Q}}$ over any $L = \mathbb{Q}(t)$ and inside
   `Polynomial.iteratedPreimageField`.
2. **Wild-characteristic sharpness witness (`X^2 + X + 1` over `𝔽_4`)**:
   `Polynomial.not_wreath_iso_X_sq_add_X_add_one_gf4` proves that $p(X) = X^2 + X + 1$ over
   $K = \mathbb{F}_4$ (`GaloisField 2 2`) satisfies $p' = 1 \ne 0$, has empty affine critical locus
   (hence vacuously disjoint and injective), and has full first-level group
   $\mathcal{Q} = \mathrm{Sym}(\mathrm{Fin}\,2)$ so
   $W_{\mathcal{Q}} = \mathrm{Aut}((\mathrm{Fin}\,2)^*)$, yet $(2 : \mathbb{F}_4) = 0$ forces
   $\mathrm{Aut}_{F(t)}(E)$ to be metabelian while $\mathrm{Aut}((\mathrm{Fin}\,2)^*)$ is
   non-metabelian, giving `IsEmpty ((E ≃ₐ[Ft] E) ≃* W_Q)`. Thus the tameness condition
   $(d : K) \ne 0$ in
   `Polynomial.range_fixingSubgroup_arborealGalHom_one_right_of_disjoint_affineCritOrbits`
   cannot be dropped.

## Main declarations

* `Polynomial.exists_X_sq_add_one_charZero_wreath`
* `Polynomial.exists_X_sq_add_one_rat_wreath`
* `Polynomial.exists_iteratedPreimageField_X_sq_add_one_charZero_wreath`
* `Polynomial.exists_iteratedPreimageField_X_sq_add_one_rat_wreath`
* `Polynomial.not_wreath_iso_X_sq_add_X_add_one_gf4`
-/

@[expose] public section

open Polynomial IntermediateField Module
open scoped commutatorElement

namespace Polynomial

section Witnesses

private lemma disjoint_affineCritOrbits_X_sq_add_one_charZero {K : Type*} [Field K] [CharZero K] :
    let p : K[X] := X ^ 2 + 1
    ∀ a : AlgebraicClosure K, aeval a p.derivative = 0 →
      ∀ b : AlgebraicClosure K, aeval b p.derivative = 0 →
      ∀ m n : ℕ, (fun y ↦ aeval y p)^[m] a = (fun y ↦ aeval y p)^[n] b ↔ m = n ∧ a = b := by
  intro p a ha b hb m n
  have hp_deriv : p.derivative = 2 * X := by
    dsimp only [p]
    rw [derivative_add, derivative_X_pow, derivative_one, add_zero, Nat.cast_ofNat,
      show (2 - 1 : ℕ) = 1 from rfl, pow_one, map_ofNat]
  have ha0 : a = 0 := by
    rw [hp_deriv, map_mul, map_ofNat, aeval_X, mul_eq_zero] at ha
    exact ha.elim (fun h2 ↦ absurd h2 (Nat.cast_ne_zero.mpr (by decide : (2 : ℕ) ≠ 0))) id
  have hb0 : b = 0 := by
    rw [hp_deriv, map_mul, map_ofNat, aeval_X, mul_eq_zero] at hb
    exact hb.elim (fun h2 ↦ absurd h2 (Nat.cast_ne_zero.mpr (by decide : (2 : ℕ) ≠ 0))) id
  subst ha0 hb0
  let seq : ℕ → ℕ := Nat.rec 0 (fun _ acc ↦ acc ^ 2 + 1)
  have hseq_mono : StrictMono seq := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    change seq k < seq k ^ 2 + 1
    cases k with
    | zero => decide
    | succ j =>
      have hge1 : 1 ≤ seq (j + 1) := Nat.succ_le_succ (Nat.zero_le _)
      nlinarith
  have heq_alg : ∀ k : ℕ, (fun y : AlgebraicClosure K ↦ aeval y p)^[k] 0 =
      Nat.cast (seq k) := fun k ↦ by
    induction k with
    | zero =>
      change (0 : AlgebraicClosure K) = Nat.cast 0
      rw [Nat.cast_zero]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      change aeval (Nat.cast (seq k) : AlgebraicClosure K) p = Nat.cast (seq k ^ 2 + 1)
      simp [p]
  rw [heq_alg m, heq_alg n]
  refine ⟨fun heq ↦ ?_, fun ⟨hmn, _⟩ ↦ by subst hmn; rfl⟩
  exact ⟨hseq_mono.injective (Nat.cast_injective heq), rfl⟩

/-- **Positive witness ($X^2 + 1$ over any $L = K(t)$ in characteristic zero)**:
`X ^ 2 + 1 : K[X]` satisfies the full Juul–Tucker iterated wreath isomorphism
$\mathrm{Aut}_{F(t)}(E) \simeq W_{\mathcal{Q}}$ over any purely transcendental extension
$L = K(t)$ of a characteristic-zero field $K$. -/
theorem exists_X_sq_add_one_charZero_wreath {K L E : Type*} [Field K] [CharZero K] [Field L]
    [Algebra K L] [Field E] [Algebra K E] [Algebra L E] [IsScalarTower K L E]
    {t : L} (ht : Transcendental K t) (htop : IntermediateField.adjoin K ({t} : Set L) = ⊤)
    (hsplit : ∀ n : ℕ, ((iteratedPreimagePoly 2 (X ^ 2 + 1 : K[X]) 1 n t).map
      (algebraMap L E)).Splits)
    (hgen : IntermediateField.adjoin L
      (⋃ n : ℕ, (iteratedPreimagePoly 2 (X ^ 2 + 1 : K[X]) 1 n t).rootSet E) = ⊤)
    (e₁ : Fin 2 ≃ (iteratedPreimagePoly 2 (X ^ 2 + 1 : K[X]) 1 1 t).rootSet E) :
    let h : IsRationalMapPair 2 (X ^ 2 + 1 : K[X]) 1 :=
      ⟨Or.inr one_ne_zero, by simp, isCoprime_one_right⟩
    let F_const : Set E :=
      {x : E | x ∈ IntermediateField.adjoin L
          ((iteratedPreimagePoly 2 (X ^ 2 + 1 : K[X]) 1 1 t).rootSet E) ∧ IsAlgebraic K x}
    let Ft : IntermediateField L E := IntermediateField.adjoin L F_const
    let hle : Ft ≤ IntermediateField.adjoin L
        ((iteratedPreimagePoly 2 (X ^ 2 + 1 : K[X]) 1 1 t).rootSet E) :=
      IntermediateField.adjoin_le_iff.mpr fun _ hx ↦ hx.1
    let L1' := IntermediateField.extendScalars hle
    ∃ (T : PreimageTreeLabeling h ht E) (Q : Subgroup (Equiv.Perm (Fin 2))),
      (∀ i : Fin 2, T.levelEquiv 1 ⟨[i], List.length_singleton⟩ = e₁ i) ∧
      Nonempty ((L1' ≃ₐ[Ft] L1') ≃* Q) ∧
      Ft.fixingSubgroup.map (arborealGalHom T) = TreeAut.iteratedWreathSubgroup (Fin 2) Q ∧
      Nonempty ((E ≃ₐ[Ft] E) ≃* TreeAut.iteratedWreathSubgroup (Fin 2) Q) := by
  have hp_deg : (X ^ 2 + 1 : K[X]).natDegree = 2 := by compute_degree!
  exact exists_wreath_of_adjoin_eq_top_one_right_of_disjoint_affineCritOrbits le_rfl hp_deg
    (Nat.cast_ne_zero.mpr (by decide)) disjoint_affineCritOrbits_X_sq_add_one_charZero ht htop
    hsplit hgen e₁

/-- **Positive witness ($X^2 + 1$ over any $L = \mathbb{Q}(t)$)**:
`X ^ 2 + 1 : ℚ[X]` satisfies the full Juul–Tucker iterated wreath isomorphism
$\mathrm{Aut}_{F(t)}(E) \simeq W_{\mathcal{Q}}$ over any purely transcendental extension
$L = \mathbb{Q}(t)$. -/
theorem exists_X_sq_add_one_rat_wreath {L E : Type*} [Field L] [Algebra ℚ L] [Field E] [Algebra ℚ E]
    [Algebra L E] [IsScalarTower ℚ L E] {t : L} (ht : Transcendental ℚ t)
    (htop : IntermediateField.adjoin ℚ ({t} : Set L) = ⊤)
    (hsplit : ∀ n : ℕ, ((iteratedPreimagePoly 2 (X ^ 2 + 1 : ℚ[X]) 1 n t).map
      (algebraMap L E)).Splits)
    (hgen : IntermediateField.adjoin L
      (⋃ n : ℕ, (iteratedPreimagePoly 2 (X ^ 2 + 1 : ℚ[X]) 1 n t).rootSet E) = ⊤)
    (e₁ : Fin 2 ≃ (iteratedPreimagePoly 2 (X ^ 2 + 1 : ℚ[X]) 1 1 t).rootSet E) :
    let h : IsRationalMapPair 2 (X ^ 2 + 1 : ℚ[X]) 1 :=
      ⟨Or.inr one_ne_zero, by simp, isCoprime_one_right⟩
    let F_const : Set E :=
      {x : E | x ∈ IntermediateField.adjoin L
          ((iteratedPreimagePoly 2 (X ^ 2 + 1 : ℚ[X]) 1 1 t).rootSet E) ∧ IsAlgebraic ℚ x}
    let Ft : IntermediateField L E := IntermediateField.adjoin L F_const
    let hle : Ft ≤ IntermediateField.adjoin L
        ((iteratedPreimagePoly 2 (X ^ 2 + 1 : ℚ[X]) 1 1 t).rootSet E) :=
      IntermediateField.adjoin_le_iff.mpr fun _ hx ↦ hx.1
    let L1' := IntermediateField.extendScalars hle
    ∃ (T : PreimageTreeLabeling h ht E) (Q : Subgroup (Equiv.Perm (Fin 2))),
      (∀ i : Fin 2, T.levelEquiv 1 ⟨[i], List.length_singleton⟩ = e₁ i) ∧
      Nonempty ((L1' ≃ₐ[Ft] L1') ≃* Q) ∧
      Ft.fixingSubgroup.map (arborealGalHom T) = TreeAut.iteratedWreathSubgroup (Fin 2) Q ∧
      Nonempty ((E ≃ₐ[Ft] E) ≃* TreeAut.iteratedWreathSubgroup (Fin 2) Q) :=
  exists_X_sq_add_one_charZero_wreath ht htop hsplit hgen e₁

/-- **`iteratedPreimageField` positive witness ($X^2 + 1$ in characteristic zero)**:
for any field $K$ of characteristic zero, the infinite preimage field
$E = \mathrm{iteratedPreimageField}\,2\,(X^2 + 1)\,1\,t$ realizes
$\mathrm{Aut}_{F(t)}(E) \simeq W_{\mathcal{Q}}$ with $\mathcal{Q} \simeq \mathrm{Gal}(L_1 / F(t))$.
-/
theorem exists_iteratedPreimageField_X_sq_add_one_charZero_wreath (K : Type*) [Field K]
    [CharZero K] :
    let p : K[X] := X ^ 2 + 1
    let h : IsRationalMapPair 2 p 1 :=
      ⟨Or.inr one_ne_zero, by simp [p], isCoprime_one_right⟩
    let E : IntermediateField (RatFunc K) (AlgebraicClosure (RatFunc K)) :=
      iteratedPreimageField 2 p 1 (RatFunc.X : RatFunc K)
    let Ft := preimageConstFunctionField 2 p 1 E
    let L1' :=
      IntermediateField.extendScalars (preimageConstFunctionField_le_adjoin_rootSet_one 2 p 1 E)
    ∃ (T : PreimageTreeLabeling h (RatFunc.transcendental_X (K := K)) E)
      (Q : Subgroup (Equiv.Perm (Fin 2))),
      Nonempty ((L1' ≃ₐ[Ft] L1') ≃* Q) ∧
      Ft.fixingSubgroup.map (arborealGalHom T) = TreeAut.iteratedWreathSubgroup (Fin 2) Q ∧
      Nonempty ((E ≃ₐ[Ft] E) ≃* TreeAut.iteratedWreathSubgroup (Fin 2) Q) := by
  have hp_deg : (X ^ 2 + 1 : K[X]).natDegree = 2 := by compute_degree!
  exact exists_iteratedPreimageField_one_right_wreath_of_disjoint_affineCritOrbits le_rfl hp_deg
    (Nat.cast_ne_zero.mpr (by decide)) disjoint_affineCritOrbits_X_sq_add_one_charZero

/-- **Concrete `iteratedPreimageField` positive witness ($X^2 + 1$ over $\mathbb{Q}$)**:
instantiates `exists_iteratedPreimageField_X_sq_add_one_charZero_wreath` at $K = \mathbb{Q}$. -/
theorem exists_iteratedPreimageField_X_sq_add_one_rat_wreath :
    let p : ℚ[X] := X ^ 2 + 1
    let h : IsRationalMapPair 2 p 1 :=
      ⟨Or.inr one_ne_zero, by simp [p], isCoprime_one_right⟩
    ∃ (L E : Type) (_ : Field L) (_ : Algebra ℚ L) (_ : Field E) (_ : Algebra ℚ E)
      (_ : Algebra L E) (_ : IsScalarTower ℚ L E) (t : L) (ht : Transcendental ℚ t),
      IntermediateField.adjoin ℚ ({t} : Set L) = ⊤ ∧
      (∀ n : ℕ, ((iteratedPreimagePoly 2 p 1 n t).map (algebraMap L E)).Splits) ∧
      IntermediateField.adjoin L (⋃ n : ℕ, (iteratedPreimagePoly 2 p 1 n t).rootSet E) = ⊤ ∧
      ∃ (T : PreimageTreeLabeling h ht E) (Q : Subgroup (Equiv.Perm (Fin 2))),
        let F_const : Set E :=
          {x : E | x ∈ IntermediateField.adjoin L
              ((iteratedPreimagePoly 2 p 1 1 t).rootSet E) ∧ IsAlgebraic ℚ x}
        let Ft : IntermediateField L E := IntermediateField.adjoin L F_const
        let hle : Ft ≤ IntermediateField.adjoin L
            ((iteratedPreimagePoly 2 p 1 1 t).rootSet E) :=
          IntermediateField.adjoin_le_iff.mpr fun _ hx ↦ hx.1
        let L1' := IntermediateField.extendScalars hle
        Nonempty ((L1' ≃ₐ[Ft] L1') ≃* Q) ∧
        Ft.fixingSubgroup.map (arborealGalHom T) = TreeAut.iteratedWreathSubgroup (Fin 2) Q ∧
        Nonempty ((E ≃ₐ[Ft] E) ≃* TreeAut.iteratedWreathSubgroup (Fin 2) Q) := by
  classical
  intro p h
  let EIF := iteratedPreimageField 2 p 1 (RatFunc.X : RatFunc ℚ)
  have hst : @IsScalarTower ℚ (RatFunc ℚ) ↥EIF
      DivisionRing.toRatAlgebra.toSMul (inferInstance : Algebra (RatFunc ℚ) ↥EIF).toSMul
      (inferInstance : Algebra ℚ ↥EIF).toSMul := by
    let _ : Algebra ℚ (RatFunc ℚ) := DivisionRing.toRatAlgebra
    refine IsScalarTower.of_algebraMap_eq fun c ↦ ?_
    rw [RingHom.algebraMap_toAlgebra]; simp
  have hsplit : ∀ n : ℕ, ((iteratedPreimagePoly 2 p 1 n (RatFunc.X : RatFunc ℚ)).map
      (algebraMap (RatFunc ℚ) ↥EIF)).Splits :=
    splits_iteratedPreimagePoly_iteratedPreimageField 2 p 1 (RatFunc.X : RatFunc ℚ)
  have hgen : IntermediateField.adjoin (RatFunc ℚ)
      (⋃ n : ℕ, (iteratedPreimagePoly 2 p 1 n (RatFunc.X : RatFunc ℚ)).rootSet ↥EIF) = ⊤ :=
    adjoin_iUnion_rootSet_iteratedPreimageField_eq_top 2 p 1 (RatFunc.X : RatFunc ℚ)
  have hp_deg : p.natDegree = 2 := by dsimp only [p]; compute_degree!
  have hW : wronskian p 1 ≠ 0 := wronskian_one_right_ne_zero le_rfl hp_deg (by norm_num)
  have hsep1 := separable_iteratedPreimagePoly_of_wronskian_ne_zero (by omega) h hW 1
    transcendental_ratFunc_X_rat
  have hcard : Nat.card ((iteratedPreimagePoly 2 p 1 1 (RatFunc.X : RatFunc ℚ)).rootSet ↥EIF) =
      2 := by
    rw [card_rootSet_iteratedPreimagePoly h 1 transcendental_ratFunc_X_rat hsep1 (hsplit 1),
      pow_one]
  let _ : Fintype ((iteratedPreimagePoly 2 p 1 1 (RatFunc.X : RatFunc ℚ)).rootSet ↥EIF) :=
    Polynomial.rootSetFintype _ ↥EIF
  let e₁ : Fin 2 ≃ (iteratedPreimagePoly 2 p 1 1 (RatFunc.X : RatFunc ℚ)).rootSet ↥EIF :=
    (Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, hcard])).symm
  have htop : IntermediateField.adjoin ℚ ({(RatFunc.X : RatFunc ℚ)} : Set (RatFunc ℚ)) = ⊤ := by
    rw [← SetLike.coe_set_eq]
    have hrat_eq :
        (DivisionRing.toRatAlgebra : Algebra ℚ (RatFunc ℚ)) =
          RatFunc.instAlgebraOfPolynomial ℚ ℚ :=
      Algebra.algebra_ext _ _ fun _ ↦ congrFun (congrArg DFunLike.coe (Subsingleton.elim _ _)) _
    have h1 : ((@IntermediateField.adjoin ℚ _ (RatFunc ℚ) _
        (RatFunc.instAlgebraOfPolynomial ℚ ℚ) {RatFunc.X} : Set (RatFunc ℚ)) = Set.univ) :=
      congrArg SetLike.coe (RatFunc.adjoin_X (K := ℚ))
    exact (congrArg (fun a : Algebra ℚ (RatFunc ℚ) ↦
      ((@IntermediateField.adjoin ℚ _ (RatFunc ℚ) _ a {RatFunc.X} : Set (RatFunc ℚ)) =
        Set.univ)) hrat_eq).mpr h1
  let _ := hst
  obtain ⟨T, Q, _, hQeq, hrange, heq⟩ :=
    exists_X_sq_add_one_rat_wreath transcendental_ratFunc_X_rat htop hsplit hgen e₁
  exact ⟨RatFunc ℚ, ↥EIF, inferInstance, DivisionRing.toRatAlgebra, inferInstance, inferInstance,
    inferInstance, hst, RatFunc.X, transcendental_ratFunc_X_rat, htop, hsplit, hgen,
    T, Q, hQeq, hrange, heq⟩

private local instance instFactPrimeTwoWitnesses : Fact (Nat.Prime 2) := ⟨by decide⟩

private lemma not_metabelian_treeAut_fin2 :
    ∃ a b₁ b₂ : TreeAut (Fin 2), ⁅⁅a, b₁⁆, ⁅a, b₂⁆⁆ ≠ 1 := by
  let s : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let a : TreeAut (Fin 2) := TreeAut.wreathMk s (fun _ ↦ 1)
  let b₁ : TreeAut (Fin 2) := TreeAut.wreathMk 1 (fun x ↦ if x = 0 then a else 1)
  let b₂ : TreeAut (Fin 2) := TreeAut.wreathMk 1 (fun x ↦ if x = 0 then b₁ else 1)
  have hs0 : s 0 = 1 := by decide
  have hs1 : s 1 = 0 := by decide
  have ha0 : ∀ w, a (0 :: w) = 1 :: w := fun w ↦ by simp [a, hs0]
  have ha1 : ∀ w, a (1 :: w) = 0 :: w := fun w ↦ by simp [a, hs1]
  have haa : ∀ w, a (a w) = w := fun w ↦ by
    cases w with
    | nil => simp
    | cons x u => fin_cases x <;> dsimp <;> [rw [ha0, ha1]; rw [ha1, ha0]]
  have ha_inv : a⁻¹ = a := by
    rw [inv_eq_iff_mul_eq_one]
    exact TreeAut.ext fun w ↦ haa w
  have hb1_0 : ∀ w, b₁ (0 :: w) = 0 :: a w := fun w ↦ by simp [b₁]
  have hb1_1 : ∀ w, b₁ (1 :: w) = 1 :: w := fun w ↦ by simp [b₁]
  have hb11 : ∀ w, b₁ (b₁ w) = w := fun w ↦ by
    cases w with
    | nil => simp
    | cons x u =>
      fin_cases x <;> dsimp
      · rw [hb1_0, hb1_0, haa]
      · rw [hb1_1, hb1_1]
  have hb1_inv : b₁⁻¹ = b₁ := by
    rw [inv_eq_iff_mul_eq_one]
    exact TreeAut.ext fun w ↦ hb11 w
  have hb2_0 : ∀ w, b₂ (0 :: w) = 0 :: b₁ w := fun w ↦ by simp [b₂]
  have hb2_1 : ∀ w, b₂ (1 :: w) = 1 :: w := fun w ↦ by simp [b₂]
  have hb22 : ∀ w, b₂ (b₂ w) = w := fun w ↦ by
    cases w with
    | nil => simp
    | cons x u =>
      fin_cases x <;> dsimp
      · rw [hb2_0, hb2_0, hb11]
      · rw [hb2_1, hb2_1]
  have hb2_inv : b₂⁻¹ = b₂ := by
    rw [inv_eq_iff_mul_eq_one]
    exact TreeAut.ext fun w ↦ hb22 w
  let c₁ : TreeAut (Fin 2) := ⁅a, b₁⁆
  let c₂ : TreeAut (Fin 2) := ⁅a, b₂⁆
  have hc1_0 : ∀ w, c₁ (0 :: w) = 0 :: a w := fun w ↦ by
    change (a * b₁ * a⁻¹ * b₁⁻¹) (0 :: w) = 0 :: a w
    rw [ha_inv, hb1_inv]
    change a (b₁ (a (b₁ (0 :: w)))) = 0 :: a w
    rw [hb1_0, ha0, hb1_1, ha1]
  have hc1_1 : ∀ w, c₁ (1 :: w) = 1 :: a w := fun w ↦ by
    change (a * b₁ * a⁻¹ * b₁⁻¹) (1 :: w) = 1 :: a w
    rw [ha_inv, hb1_inv]
    change a (b₁ (a (b₁ (1 :: w)))) = 1 :: a w
    rw [hb1_1, ha1, hb1_0, ha0]
  have hc1_inv : c₁⁻¹ = c₁ := by
    rw [inv_eq_iff_mul_eq_one]
    refine TreeAut.ext fun w ↦ ?_
    cases w with
    | nil => simp
    | cons x u =>
      fin_cases x
      · change c₁ (c₁ (0 :: u)) = 0 :: u; rw [hc1_0, hc1_0, haa]
      · change c₁ (c₁ (1 :: u)) = 1 :: u; rw [hc1_1, hc1_1, haa]
  have hc2_0 : ∀ w, c₂ (0 :: w) = 0 :: b₁ w := fun w ↦ by
    change (a * b₂ * a⁻¹ * b₂⁻¹) (0 :: w) = 0 :: b₁ w
    rw [ha_inv, hb2_inv]
    change a (b₂ (a (b₂ (0 :: w)))) = 0 :: b₁ w
    rw [hb2_0, ha0, hb2_1, ha1]
  have hc2_1 : ∀ w, c₂ (1 :: w) = 1 :: b₁ w := fun w ↦ by
    change (a * b₂ * a⁻¹ * b₂⁻¹) (1 :: w) = 1 :: b₁ w
    rw [ha_inv, hb2_inv]
    change a (b₂ (a (b₂ (1 :: w)))) = 1 :: b₁ w
    rw [hb2_1, ha1, hb2_0, ha0]
  have hc2_inv : c₂⁻¹ = c₂ := by
    rw [inv_eq_iff_mul_eq_one]
    refine TreeAut.ext fun w ↦ ?_
    cases w with
    | nil => simp
    | cons x u =>
      fin_cases x
      · change c₂ (c₂ (0 :: u)) = 0 :: u; rw [hc2_0, hc2_0, hb11]
      · change c₂ (c₂ (1 :: u)) = 1 :: u; rw [hc2_1, hc2_1, hb11]
  refine ⟨a, b₁, b₂, fun h1 ↦ ?_⟩
  have heval := congrArg (fun g : TreeAut (Fin 2) ↦ g [0, 0, 0]) h1
  change (c₁ * c₂ * c₁⁻¹ * c₂⁻¹) [0, 0, 0] = (1 : TreeAut (Fin 2)) [0, 0, 0] at heval
  rw [hc1_inv, hc2_inv, TreeAut.one_apply] at heval
  change c₁ (c₂ (c₁ (c₂ [0, 0, 0]))) = [0, 0, 0] at heval
  rw [hc2_0, hb1_0, ha0, hc1_0, ha0, hc2_0, hb1_1, hc1_0, ha1] at heval
  exact absurd heval (by decide)

private lemma derivative_X_sq_add_X_add_one {K : Type*} [Field K] [CharP K 2] :
    (X ^ 2 + X + 1 : K[X]).derivative = 1 := by
  have h2K : (2 : K) = 0 := CharP.cast_eq_zero K 2
  rw [derivative_add, derivative_add, derivative_X_pow, derivative_X, derivative_one,
    Nat.cast_ofNat, h2K, map_zero, zero_mul, zero_add, add_zero]

private lemma firstLevelGalSubgroup_X_sq_add_X_add_one_eq_top
    {K E : Type*} [Field K] [CharP K 2] [Field E] [Algebra K E] [Algebra (RatFunc K) E]
    [IsScalarTower K (RatFunc K) E]
    (hsplit1 : ((iteratedPreimagePoly 2 (X ^ 2 + X + 1 : K[X]) 1 1 (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) E)).Splits)
    (hnorm : Normal (RatFunc K) E)
    (e₁ : Fin 2 ≃ (iteratedPreimagePoly 2 (X ^ 2 + X + 1 : K[X]) 1 1
      (RatFunc.X : RatFunc K)).rootSet E) :
    preimageFirstLevelGalSubgroup 2 (X ^ 2 + X + 1 : K[X]) 1 e₁ = ⊤ := by
  classical
  let p : K[X] := X ^ 2 + X + 1
  let Ft := preimageConstFunctionField 2 p 1 E
  let F1 := iteratedPreimagePoly 2 p 1 1 (RatFunc.X : RatFunc K)
  let L1 := IntermediateField.adjoin (RatFunc K) (F1.rootSet E)
  have h2K : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have h2E : (2 : E) = 0 := by rw [← map_ofNat (algebraMap K E) 2, h2K, map_zero]
  have hp_deg : p.natDegree = 2 := by dsimp only [p]; compute_degree!
  have hpair_p : IsRationalMapPair 2 p 1 :=
    ⟨Or.inr one_ne_zero, by simp [hp_deg], isCoprime_one_right⟩
  have hp_deriv : p.derivative = 1 := derivative_X_sq_add_X_add_one
  have hW_p : wronskian p 1 ≠ 0 := by
    rw [show (1 : K[X]) = C 1 from C_1.symm, wronskian_C_right, C_1, one_mul, neg_ne_zero,
      hp_deriv]
    exact one_ne_zero
  have hirr1 : Irreducible F1 := irreducible_iteratedPreimagePoly_ratFunc hpair_p (by decide)
  have hsep1 : F1.Separable :=
    separable_iteratedPreimagePoly_of_wronskian_ne_zero (by decide) hpair_p hW_p 1
      (RatFunc.transcendental_X (K := K))
  have hcard1 : Nat.card (F1.rootSet E) = 2 := by
    rw [card_rootSet_iteratedPreimagePoly hpair_p 1 RatFunc.transcendental_X hsep1 hsplit1, pow_one]
  obtain ⟨⟨α, hα⟩⟩ := (Nat.card_pos_iff.mp (by rw [hcard1]; decide)).1
  have hF1_eq : F1 = p.map (algebraMap K (RatFunc K)) - C (RatFunc.X : RatFunc K) := by
    dsimp only [F1]
    rw [iteratedPreimagePoly_one hpair_p.natDegree_left_le hpair_p.natDegree_right_le,
      Polynomial.map_one, mul_one]
  have hα0 : α ^ 2 + α + 1 = algebraMap (RatFunc K) E RatFunc.X := by
    have h0 := aeval_eq_zero_of_mem_rootSet hα
    rw [hF1_eq, map_sub, aeval_map_algebraMap, aeval_C, sub_eq_zero] at h0
    simpa [p, add_assoc] using h0
  have hα_tr : Transcendental K α :=
    transcendental_of_mem_rootSet_iteratedPreimagePoly hpair_p 1 RatFunc.transcendental_X hα
  have hα1_root : α + 1 ∈ F1.rootSet E := by
    rw [mem_rootSet_of_ne (iteratedPreimagePoly_ne_zero hpair_p 1 RatFunc.transcendental_X)]
    change aeval (α + 1) F1 = 0
    rw [hF1_eq, map_sub, aeval_map_algebraMap, aeval_C, sub_eq_zero]
    have htwo : (α + 1) ^ 2 + (α + 1) + 1 = (α ^ 2 + α + 1) + 2 * (α + 1) := by ring
    rw [show aeval (α + 1) p = (α + 1) ^ 2 + (α + 1) + 1 by simp [p, add_assoc],
      htwo, h2E, zero_mul, add_zero, hα0]
  have hroots_eq : F1.rootSet E = {α, α + 1} := by
    let _ : Fintype (F1.rootSet E) := Polynomial.rootSetFintype F1 E
    have hne : α ≠ α + 1 := fun heq ↦ one_ne_zero (by linear_combination -heq)
    have hsub2 : ({⟨α, hα⟩, ⟨α + 1, hα1_root⟩} : Finset (F1.rootSet E)) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_pair (fun h0 ↦ hne (congrArg Subtype.val h0)),
        ← Nat.card_eq_fintype_card, hcard1]
    ext y
    constructor
    · intro hy
      have hy_fin : (⟨y, hy⟩ : F1.rootSet E) ∈
          ({⟨α, hα⟩, ⟨α + 1, hα1_root⟩} : Finset (F1.rootSet E)) :=
        hsub2 ▸ Finset.mem_univ _
      simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hy_fin
      exact hy_fin
    · rintro (rfl | rfl)
      · exact hα
      · exact hα1_root
  let Kα := IntermediateField.adjoin K ({α} : Set E)
  have hL1_le_Kα : (L1 : Set E) ⊆ (Kα : Set E) := by
    have hX_mem : algebraMap (RatFunc K) E RatFunc.X ∈ Kα := by
      rw [← hα0]
      exact add_mem (add_mem (pow_mem (IntermediateField.subset_adjoin K _ (Set.mem_singleton _)) 2)
        (IntermediateField.subset_adjoin K _ (Set.mem_singleton _))) (one_mem _)
    have hRF_le : ∀ r : RatFunc K, algebraMap (RatFunc K) E r ∈ Kα := fun r ↦ by
      have hr : r ∈ (IntermediateField.adjoin K {(RatFunc.X : RatFunc K)} :
          IntermediateField K (RatFunc K)) := by
        rw [RatFunc.adjoin_X]; exact IntermediateField.mem_top
      have hsub : IntermediateField.adjoin K {(RatFunc.X : RatFunc K)} ≤
          Kα.comap (IsScalarTower.toAlgHom K (RatFunc K) E) := by
        rw [IntermediateField.adjoin_le_iff]
        rintro y hy
        obtain rfl := Set.mem_singleton_iff.mp hy
        exact hX_mem
      exact hsub hr
    let M : IntermediateField (RatFunc K) E :=
      { carrier := (Kα : Set E)
        add_mem' := fun ha hb ↦ Kα.add_mem ha hb
        zero_mem' := Kα.zero_mem
        mul_mem' := fun ha hb ↦ Kα.mul_mem ha hb
        one_mem' := Kα.one_mem
        inv_mem' := fun {_} h0 ↦ Kα.inv_mem h0
        algebraMap_mem' := hRF_le }
    have hL1_le_M : L1 ≤ M := IntermediateField.adjoin_le_iff.mpr fun y hy ↦ by
      rw [hroots_eq] at hy
      rcases hy with hy0 | hy1
      · rw [hy0]
        exact IntermediateField.subset_adjoin K ({α} : Set E) (Set.mem_singleton _)
      · rw [hy1]
        exact add_mem (IntermediateField.subset_adjoin K ({α} : Set E) (Set.mem_singleton _))
          (one_mem _)
    exact hL1_le_M
  have hk0_bot : preimageConstField 2 p 1 E = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hx_Kα : x ∈ Kα := hL1_le_Kα hx.1
    have hx_alg : IsAlgebraic K (⟨x, hx_Kα⟩ : Kα) :=
      (isAlgebraic_algebraMap_iff Kα.val.injective).mp hx.2
    obtain ⟨c, hc⟩ := hα_tr.isIntegrallyClosedIn_adjoin.isIntegral_iff.mp hx_alg.isIntegral
    rw [IntermediateField.mem_bot]
    exact ⟨c, congrArg Subtype.val hc⟩
  have hFt_bot : Ft = ⊥ := by
    rw [eq_bot_iff, show Ft = preimageConstFunctionField 2 p 1 E from rfl,
      preimageConstFunctionField_def, IntermediateField.adjoin_le_iff]
    intro x hx
    have hx_bot : x ∈ (⊥ : IntermediateField K E) := hk0_bot ▸ hx
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hx_bot
    rw [IsScalarTower.algebraMap_apply K (RatFunc K) E c]
    exact IntermediateField.algebraMap_mem _ _
  have hL1_eq_adjoin : L1 = IntermediateField.adjoin (RatFunc K) ({α} : Set E) := by
    apply le_antisymm
    · refine IntermediateField.adjoin_le_iff.mpr fun y hy ↦ ?_
      rw [hroots_eq] at hy
      rcases hy with hy0 | hy1
      · rw [hy0]
        exact IntermediateField.subset_adjoin (RatFunc K) ({α} : Set E) (Set.mem_singleton _)
      · rw [hy1]
        exact add_mem (IntermediateField.subset_adjoin (RatFunc K) ({α} : Set E)
          (Set.mem_singleton _)) (one_mem _)
    · exact IntermediateField.adjoin_le_iff.mpr fun y hy ↦ by
        obtain rfl := Set.mem_singleton_iff.mp hy
        exact IntermediateField.subset_adjoin (RatFunc K) _ hα
  have hα_int : IsIntegral (RatFunc K) α :=
    isAlgebraic_iff_isIntegral.mp ⟨F1, hirr1.ne_zero, aeval_eq_zero_of_mem_rootSet hα⟩
  have hF1_monic : F1.Monic := by
    rw [hF1_eq]
    have hmon_p : p.Monic := by
      dsimp only [p]
      rw [add_assoc]
      exact (monic_X_pow 2).add_of_left (by compute_degree!)
    have hdeg_lt : (C (RatFunc.X : RatFunc K)).degree <
        (p.map (algebraMap K (RatFunc K))).degree := by
      refine Polynomial.degree_lt_degree ?_
      rw [natDegree_C, natDegree_map_eq_of_injective (RingHom.injective (algebraMap K (RatFunc K))),
        hp_deg]
      decide
    exact (hmon_p.map (algebraMap K (RatFunc K))).sub_of_left hdeg_lt
  have hmin_eq : minpoly (RatFunc K) α = F1 :=
    (minpoly.eq_of_irreducible_of_monic hirr1 (aeval_eq_zero_of_mem_rootSet hα) hF1_monic).symm
  have hfrL1 : Module.finrank (RatFunc K) L1 = 2 := by
    rw [hL1_eq_adjoin]
    rw [IntermediateField.adjoin.finrank hα_int, hmin_eq,
      natDegree_iteratedPreimagePoly hpair_p 1 (RatFunc.transcendental_X (K := K)), pow_one]
  have hfrFt : Module.finrank (RatFunc K) Ft = 1 :=
    (IntermediateField.equivOfEq hFt_bot).toLinearEquiv.finrank_eq.trans
      IntermediateField.finrank_bot
  let L1' := IntermediateField.extendScalars
    (preimageConstFunctionField_le_adjoin_rootSet_one 2 p 1 E)
  let eExt : L1' ≃ₐ[RatFunc K] L1 :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  have _ : Module.Free (RatFunc K) Ft := Module.Free.of_divisionRing _ _
  have _ : Module.Free Ft L1' := Module.Free.of_divisionRing _ _
  have hmul := Module.finrank_mul_finrank (RatFunc K) Ft L1'
  rw [hfrFt, one_mul, eExt.toLinearEquiv.finrank_eq, hfrL1] at hmul
  have hQ_card : Nat.card (preimageFirstLevelGalSubgroup 2 p 1 e₁) = 2 := by
    rw [card_preimageFirstLevelGalSubgroup (by decide) hpair_p hW_p hsplit1 e₁, hmul]
  refine Subgroup.eq_top_of_card_eq _ ?_
  change Nat.card (preimageFirstLevelGalSubgroup 2 p 1 e₁) = Nat.card (Equiv.Perm (Fin 2))
  rw [hQ_card, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  decide

private lemma metabelian_gal_X_sq_add_X_add_one
    {K E : Type*} [Field K] [CharP K 2] [Field E] [Algebra K E] [Algebra (RatFunc K) E]
    [IsScalarTower K (RatFunc K) E]
    (hgen : IntermediateField.adjoin (RatFunc K)
      (⋃ n : ℕ, (iteratedPreimagePoly 2 (X ^ 2 + X + 1 : K[X]) 1 n
        (RatFunc.X : RatFunc K)).rootSet E) = ⊤) :
    let p : K[X] := X ^ 2 + X + 1
    let Ft := preimageConstFunctionField 2 p 1 E
    ∀ g₁ g₂ g₃ g₄ : E ≃ₐ[Ft] E, ⁅⁅g₁, g₂⁆, ⁅g₃, g₄⁆⁆ = 1 := by
  classical
  intro p Ft g₁ g₂ g₃ g₄
  have h2K : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have h2E : (2 : E) = 0 := by rw [← map_ofNat (algebraMap K E) 2, h2K, map_zero]
  have hp_deg : p.natDegree = 2 := by dsimp only [p]; compute_degree!
  have hpair_p : IsRationalMapPair 2 p 1 :=
    ⟨Or.inr one_ne_zero, by simp [hp_deg], isCoprime_one_right⟩
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  let _ : Algebra (ZMod 2) E := ((algebraMap K E).comp (algebraMap (ZMod 2) K)).toAlgebra
  have _ : IsScalarTower (ZMod 2) K E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let f0 : (ZMod 2)[X] := X ^ 2 + X
  let P : ℕ → (ZMod 2)[X] := Nat.rec X (fun _ acc ↦ f0.comp acc)
  have hP_deg : ∀ n : ℕ, (P n).natDegree = 2 ^ n := fun n ↦ by
    induction n with
    | zero => simp [P]
    | succ n ih =>
      change (f0.comp (P n)).natDegree = 2 ^ (n + 1)
      have hf0_deg : f0.natDegree = 2 := by dsimp only [f0]; compute_degree!
      rw [Polynomial.natDegree_comp, hf0_deg, ih, pow_succ']
  have hP_ne : ∀ n : ℕ, P n ≠ 0 := fun n ↦
    ne_zero_of_natDegree_gt (by rw [hP_deg n]; positivity)
  have hP_eval : ∀ (n : ℕ) (x : E), aeval x (P n) = (fun u : E ↦ u ^ 2 + u)^[n] x := by
    intro n x
    induction n with
    | zero => simp [P]
    | succ n ih =>
      change aeval x (f0.comp (P n)) = _
      rw [Polynomial.aeval_comp, Function.iterate_succ_apply', ← ih]
      simp [f0]
  have hdiff : ∀ (n : ℕ) (x y : E),
      aeval x (p.polyIterate n) - aeval y (p.polyIterate n) =
        (fun u : E ↦ u ^ 2 + u)^[n] (x - y) := by
    intro n x y
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Polynomial.polyIterate_succ, Polynomial.aeval_comp, Polynomial.aeval_comp,
        Function.iterate_succ_apply', ← ih]
      set A := aeval x (p.polyIterate n)
      set B := aeval y (p.polyIterate n)
      have hpA : aeval A p = A ^ 2 + A + 1 := by simp [p, add_assoc]
      have hpB : aeval B p = B ^ 2 + B + 1 := by simp [p, add_assoc]
      calc aeval A p - aeval B p
          = (A - B) ^ 2 + (A - B) + 2 * (A * B - B ^ 2) := by rw [hpA, hpB]; ring
        _ = (A - B) ^ 2 + (A - B) := by rw [h2E, zero_mul, add_zero]
  have hcomm_fn : ∀ (n : ℕ) (z : E),
      z ∈ (iteratedPreimagePoly 2 p 1 n (RatFunc.X : RatFunc K)).rootSet E →
      ⁅⁅g₁, g₂⁆, ⁅g₃, g₄⁆⁆ z = z := by
    intro n z hz
    let M := IntermediateField.adjoin (ZMod 2) ((P n).rootSet E)
    let S := (P n).rootSet E
    have hS : Finite S := Fintype.finite (Polynomial.rootSetFintype (P n) E)
    have _ : FiniteDimensional (ZMod 2) M :=
      @IntermediateField.finiteDimensional_adjoin (ZMod 2) _ E _ _ S hS fun y hy ↦
        (isAlgebraic_iff_isIntegral.mp ⟨P n, hP_ne n, aeval_eq_zero_of_mem_rootSet hy⟩)
    have _ : Finite M := Module.finite_of_finite (ZMod 2)
    let fixesK : ∀ (g : E ≃ₐ[Ft] E) (c : K), g (algebraMap K E c) = algebraMap K E c :=
      fun g c ↦ by
        rw [IsScalarTower.algebraMap_apply K (RatFunc K) E c]
        exact g.commutes (algebraMap (RatFunc K) Ft (algebraMap K (RatFunc K) c))
    let res_mem : ∀ (g : E ≃ₐ[Ft] E), ∀ u ∈ M, g u ∈ M := fun g u hu ↦ by
      let M' : IntermediateField (ZMod 2) E :=
        { carrier := {x : E | g x ∈ M}
          add_mem' := fun hx hy ↦ by simpa [map_add] using M.add_mem hx hy
          zero_mem' := by simp [M.zero_mem]
          mul_mem' := fun hx hy ↦ by simpa [map_mul] using M.mul_mem hx hy
          one_mem' := by simp [M.one_mem]
          inv_mem' := fun {_} hx ↦ by simpa [map_inv₀] using M.inv_mem hx
          algebraMap_mem' := fun c ↦ by
            change g (algebraMap K E (algebraMap (ZMod 2) K c)) ∈ M
            rw [fixesK g]
            exact M.algebraMap_mem c }
      refine (IntermediateField.adjoin_le_iff.mpr fun y hy ↦ ?_ : M ≤ M') hu
      change g y ∈ M
      refine IntermediateField.subset_adjoin (ZMod 2) _ ?_
      rw [mem_rootSet_of_ne (hP_ne n), hP_eval n (g y)]
      have hg_pow : ∀ k : ℕ,
          (fun u : E ↦ u ^ 2 + u)^[k] (g y) = g ((fun u : E ↦ u ^ 2 + u)^[k] y) := by
        intro k
        induction k with
        | zero => simp
        | succ m ihm =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihm, map_add, map_pow]
      rw [hg_pow n, ← hP_eval n y, aeval_eq_zero_of_mem_rootSet hy, map_zero]
    let toM : (E ≃ₐ[Ft] E) →* (M ≃ₐ[ZMod 2] M) :=
      { toFun := fun g ↦
          { toFun := fun u ↦ ⟨g u.1, res_mem g u.1 u.2⟩
            invFun := fun u ↦ ⟨g⁻¹ u.1, res_mem g⁻¹ u.1 u.2⟩
            left_inv := fun u ↦ Subtype.ext (g.symm_apply_apply u.1)
            right_inv := fun u ↦ Subtype.ext (g.apply_symm_apply u.1)
            map_mul' := fun _ _ ↦ Subtype.ext (map_mul g _ _)
            map_add' := fun _ _ ↦ Subtype.ext (map_add g _ _)
            commutes' := fun c ↦ Subtype.ext (fixesK g _) }
        map_one' := AlgEquiv.ext fun _ ↦ Subtype.ext rfl
        map_mul' := fun _ _ ↦ AlgEquiv.ext fun _ ↦ Subtype.ext rfl }
    have hM_comm : ∀ g h : E ≃ₐ[Ft] E, ∀ u ∈ M, ⁅g, h⁆ u = u := fun g h u hu ↦ by
      obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := M ≃ₐ[ZMod 2] M)
      obtain ⟨i, hi⟩ := hγ (toM g)
      obtain ⟨j, hj⟩ := hγ (toM h)
      have h1 : toM ⁅g, h⁆ = 1 := by
        rw [map_commutatorElement, ← hi, ← hj, commutatorElement_def, ← zpow_add, ← zpow_neg,
          ← zpow_neg, ← zpow_add, ← zpow_add, show (i + j + -i + -j : ℤ) = 0 by ring, zpow_zero]
      exact congrArg (fun τ : M ≃ₐ[ZMod 2] M ↦ (τ ⟨u, hu⟩ : E)) h1
    let a := ⁅g₁, g₂⁆
    let b := ⁅g₃, g₄⁆
    have hpoly_map : ∀ (g : E ≃ₐ[Ft] E) (w : E),
        aeval (g w) (p.polyIterate n) = g (aeval w (p.polyIterate n)) := fun g w ↦ by
      induction (p.polyIterate n) using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
      | monomial k c => simp [map_mul, map_pow, fixesK g c]
    have hroot_mem_M : ∀ (g : E ≃ₐ[Ft] E) (w : E),
        w ∈ (iteratedPreimagePoly 2 p 1 n (RatFunc.X : RatFunc K)).rootSet E →
        g w - w ∈ M := fun g w hw ↦ by
      refine IntermediateField.subset_adjoin (ZMod 2) _ ?_
      rw [mem_rootSet_of_ne (hP_ne n), hP_eval n (g w - w), ← hdiff n (g w) w]
      have hwa : aeval w (p.polyIterate n) = algebraMap (RatFunc K) E RatFunc.X := by
        have h0 := aeval_eq_zero_of_mem_rootSet hw
        rw [iteratedPreimagePoly_one_right hpair_p.natDegree_left_le, map_sub,
          aeval_map_algebraMap, aeval_C, sub_eq_zero] at h0
        exact h0
      have hga : aeval (g w) (p.polyIterate n) = algebraMap (RatFunc K) E RatFunc.X := by
        rw [hpoly_map g w, hwa]
        exact g.commutes (algebraMap (RatFunc K) Ft RatFunc.X)
      rw [hga, hwa, sub_self]
    have hroot_pres : ∀ (g : E ≃ₐ[Ft] E) (w : E),
        w ∈ (iteratedPreimagePoly 2 p 1 n (RatFunc.X : RatFunc K)).rootSet E →
        g w ∈ (iteratedPreimagePoly 2 p 1 n (RatFunc.X : RatFunc K)).rootSet E := fun g w hw ↦ by
      rw [mem_rootSet_of_ne (iteratedPreimagePoly_ne_zero hpair_p n RatFunc.transcendental_X),
        iteratedPreimagePoly_one_right hpair_p.natDegree_left_le, map_sub,
        aeval_map_algebraMap, aeval_C, sub_eq_zero]
      have hwa : aeval w (p.polyIterate n) = algebraMap (RatFunc K) E RatFunc.X := by
        have h0 := aeval_eq_zero_of_mem_rootSet hw
        rw [iteratedPreimagePoly_one_right hpair_p.natDegree_left_le, map_sub,
          aeval_map_algebraMap, aeval_C, sub_eq_zero] at h0
        exact h0
      rw [hpoly_map g w, hwa]
      exact g.commutes (algebraMap (RatFunc K) Ft RatFunc.X)
    let w := (a⁻¹ * b⁻¹) z
    have hw_root : w ∈ (iteratedPreimagePoly 2 p 1 n (RatFunc.X : RatFunc K)).rootSet E :=
      hroot_pres a⁻¹ _ (hroot_pres b⁻¹ z hz)
    have hba : a (b w) = b (a w) := by
      have haw : a w - w ∈ M := hroot_mem_M a w hw_root
      have hbw : b w - w ∈ M := hroot_mem_M b w hw_root
      have h1 : a (b w) = a w + (b w - w) := by
        calc a (b w) = a (w + (b w - w)) := by congr 1; ring
          _ = a w + a (b w - w) := map_add a _ _
          _ = a w + (b w - w) := by rw [hM_comm g₁ g₂ _ hbw]
      have h2 : b (a w) = b w + (a w - w) := by
        calc b (a w) = b (w + (a w - w)) := by congr 1; ring
          _ = b w + b (a w - w) := map_add b _ _
          _ = b w + (a w - w) := by rw [hM_comm g₃ g₄ _ haw]
      rw [h1, h2]; ring
    change a (b ((a⁻¹ * b⁻¹) z)) = z
    change a (b w) = z
    rw [hba]
    change (b * (a * a⁻¹) * b⁻¹) z = z
    rw [mul_inv_cancel, mul_one, mul_inv_cancel, AlgEquiv.one_apply]
  set τ := ⁅⁅g₁, g₂⁆, ⁅g₃, g₄⁆⁆
  refine AlgEquiv.ext fun x ↦ ?_
  let eqF : IntermediateField (RatFunc K) E :=
    { carrier := {y : E | τ y = y}
      add_mem' := fun ha hb ↦ by change τ (_ + _) = _; rw [map_add]; exact congrArg₂ (· + ·) ha hb
      zero_mem' := by change τ 0 = 0; simp
      mul_mem' := fun ha hb ↦ by change τ (_ * _) = _; rw [map_mul]; exact congrArg₂ (· * ·) ha hb
      one_mem' := by change τ 1 = 1; simp
      inv_mem' := fun {_} ha ↦ by change τ _ = _; rw [map_inv₀]; exact congrArg Inv.inv ha
      algebraMap_mem' := fun r ↦ τ.commutes (algebraMap (RatFunc K) Ft r) }
  have hle : IntermediateField.adjoin (RatFunc K)
      (⋃ n : ℕ, (iteratedPreimagePoly 2 p 1 n (RatFunc.X : RatFunc K)).rootSet E) ≤ eqF :=
    IntermediateField.adjoin_le_iff.mpr fun y hy ↦ by
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
      exact hcomm_fn n y hn
  rw [hgen] at hle
  exact hle (IntermediateField.mem_top : x ∈ (⊤ : IntermediateField (RatFunc K) E))

/-- **Sharpness counterexample (`char K ∣ d` breaks the affine-polynomial wreath theorem)**:
for $K = \mathbb{F}_4$ (`GaloisField 2 2`) and $p(X) = X^2 + X + 1 \in K[X]$, we have
$p' = 1 \ne 0$, the affine critical locus $\{a \in \overline{K} : p'(a) = 0\}$ is empty (hence
vacuously disjoint and injective), and $\mathcal{Q} = \mathrm{Sym}(\mathrm{Fin}\,2)$ so
$W_{\mathcal{Q}} = \mathrm{Aut}((\mathrm{Fin}\,2)^*)$, yet $(2 : \mathbb{F}_4) = 0$ makes
$\mathrm{Aut}_{F(t)}(E)$ metabelian while $W_{\mathcal{Q}}$ is non-metabelian, giving
`IsEmpty ((E ≃ₐ[Ft] E) ≃* W_Q)`. -/
theorem not_wreath_iso_X_sq_add_X_add_one_gf4 :
    let K := GaloisField 2 2
    let p : K[X] := X ^ 2 + X + 1
    let E := iteratedPreimageField 2 p 1 (RatFunc.X : RatFunc K)
    let Ft := preimageConstFunctionField 2 p 1 E
    p.natDegree = 2 ∧
      (2 : K) = 0 ∧
      (∀ a : AlgebraicClosure K, aeval a p.derivative ≠ 0) ∧
      (∀ e₁ : Fin 2 ≃ (iteratedPreimagePoly 2 p 1 1 (RatFunc.X : RatFunc K)).rootSet E,
        IsEmpty ((E ≃ₐ[Ft] E) ≃*
          TreeAut.iteratedWreathSubgroup (Fin 2) (preimageFirstLevelGalSubgroup 2 p 1 e₁))) := by
  classical
  intro K p E Ft
  have hp_deg : p.natDegree = 2 := by dsimp only [p]; compute_degree!
  have h2K : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hp_deriv : p.derivative = 1 := derivative_X_sq_add_X_add_one
  have hno_crit : ∀ a : AlgebraicClosure K, aeval a p.derivative ≠ 0 := fun a ↦ by
    rw [hp_deriv, map_one]; exact one_ne_zero
  refine ⟨hp_deg, h2K, hno_crit, fun e₁ ↦ ⟨fun φ ↦ ?_⟩⟩
  have hsplit : ∀ n : ℕ, ((iteratedPreimagePoly 2 p 1 n (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) E)).Splits :=
    splits_iteratedPreimagePoly_iteratedPreimageField 2 p 1 (RatFunc.X : RatFunc K)
  have hgen : IntermediateField.adjoin (RatFunc K)
      (⋃ n : ℕ, (iteratedPreimagePoly 2 p 1 n (RatFunc.X : RatFunc K)).rootSet E) = ⊤ :=
    adjoin_iUnion_rootSet_iteratedPreimageField_eq_top 2 p 1 (RatFunc.X : RatFunc K)
  have hnorm : Normal (RatFunc K) E :=
    normal_of_adjoin_iUnion_iteratedPreimagePoly_eq_top p 1 RatFunc.X hsplit hgen
  have hQ_top := firstLevelGalSubgroup_X_sq_add_X_add_one_eq_top (hsplit 1) hnorm e₁
  have hWQ_top : TreeAut.iteratedWreathSubgroup (Fin 2)
      (preimageFirstLevelGalSubgroup 2 p 1 e₁) = ⊤ := by
    rw [hQ_top]
    ext g
    simp [TreeAut.mem_iteratedWreathSubgroup_iff]
  obtain ⟨ta, tb₁, tb₂, hneq⟩ := not_metabelian_treeAut_fin2
  have ha_mem : ta ∈ TreeAut.iteratedWreathSubgroup (Fin 2)
      (preimageFirstLevelGalSubgroup 2 p 1 e₁) := by rw [hWQ_top]; trivial
  have hb1_mem : tb₁ ∈ TreeAut.iteratedWreathSubgroup (Fin 2)
      (preimageFirstLevelGalSubgroup 2 p 1 e₁) := by rw [hWQ_top]; trivial
  have hb2_mem : tb₂ ∈ TreeAut.iteratedWreathSubgroup (Fin 2)
      (preimageFirstLevelGalSubgroup 2 p 1 e₁) := by rw [hWQ_top]; trivial
  have h1 := metabelian_gal_X_sq_add_X_add_one hgen (φ.symm ⟨ta, ha_mem⟩)
    (φ.symm ⟨tb₁, hb1_mem⟩) (φ.symm ⟨ta, ha_mem⟩) (φ.symm ⟨tb₂, hb2_mem⟩)
  have h2 := congrArg (fun g : TreeAut.iteratedWreathSubgroup (Fin 2)
      (preimageFirstLevelGalSubgroup 2 p 1 e₁) ↦ (g : TreeAut (Fin 2)))
    (congrArg φ h1)
  simp only [map_commutatorElement, MulEquiv.apply_symm_apply, map_one] at h2
  exact hneq h2

end Witnesses

end Polynomial
