/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SymmetricFunction.DyckChromatic
public import PaperLib.Combinatorics.SymmetricFunction.UnitIntervalIndep

import PaperLib.Combinatorics.SymmetricFunction.Jack.ThomaBase
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Symmetry and Plethystic Relationship for Unicellular LLT Polynomials

Over any commutative semiring $R$, this module proves the symmetry of the unicellular LLT
polynomial $L_G(x_0, \dots, x_{M-1}; q)$ on every finite natural unit-interval graph $G$ via an
elementary self-contained proof over $\mathbb{Q}(q)$, constructs the corresponding stable
symmetric function `SimpleGraph.IsNaturalUnitInterval.unicellularLLTSymFun` in
`TauCeti.SymmetricFunction R`, and establishes the Carlsson--Mellit / Guay-Paquet plethystic
relation
\[
  L_G[(q - 1)X; q] = (q - 1)^{|V|} X_G(X; q).
\]
Every proof relies strictly on standard Lean axioms.

## Main declarations

- `SimpleGraph.IsNaturalUnitInterval.unicellularLLTPoly_isSymmetric`: symmetry of
  $L_G(x_0, \dots, x_{M-1}; q)$ over any commutative semiring $R$.
- `SimpleGraph.IsNaturalUnitInterval.unicellularLLTStable`,
  `SimpleGraph.IsNaturalUnitInterval.unicellularLLTSymFun`,
  `SimpleGraph.IsNaturalUnitInterval.specialization_unicellularLLTSymFun`: the stable symmetric
  function $L_G(X; q)$ and its variable specializations.
- `SimpleGraph.IsNaturalUnitInterval.unicellularLLTSymFun_comap_orderIso`,
  `SimpleGraph.IsNaturalUnitInterval.unicellularLLTSymFun_split`,
  `SimpleGraph.IsNaturalUnitInterval.mapSymFun_chromaticSymFun`,
  `SimpleGraph.IsNaturalUnitInterval.mapSymFun_unicellularLLTSymFun`: order-isomorphism
  invariance, vertex-partition multiplicativity, and coefficient base change.
- `SimpleGraph.IsNaturalUnitInterval.qSubOnePlethysm_unicellularLLTSymFun`: the Carlsson--Mellit
  plethystic identity $L_G[(q - 1)X; q] = (q - 1)^{|V|} X_G(X; q)$.
-/

public section

namespace SimpleGraph

open DirectSum Finset MvPolynomial TauCeti

/-! ### 1. Coloring ascent and filter helpers -/

section Helpers

private theorem coloringAscents_eq_filter {V α : Type*} [Fintype V] [Preorder V] [Preorder α]
    (G : SimpleGraph V) (κ : V → α)
    [DecidablePred fun p : V × V ↦ p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ κ p.1 < κ p.2] :
    G.coloringAscents κ =
      ((Finset.univ ×ˢ Finset.univ).filter
        fun p : V × V ↦ p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ κ p.1 < κ p.2).card := by
  rw [coloringAscents_def]
  congr 1
  ext p
  simp only [Finset.mem_filter]

private theorem chromaticQuasisymPoly_eq_filter {V : Type*} [Fintype V] [Preorder V]
    (R : Type*) [CommSemiring R] (q : R) (G : SimpleGraph V) (M : ℕ) [Fintype (V → Fin M)]
    [DecidablePred fun κ : V → Fin M ↦ ∀ ⦃u v : V⦄, G.Adj u v → κ u ≠ κ v] :
    G.chromaticQuasisymPoly R q M =
      ∑ κ ∈ (Finset.univ : Finset (V → Fin M)).filter
          (fun κ : V → Fin M ↦ ∀ ⦃u v : V⦄, G.Adj u v → κ u ≠ κ v),
        (q ^ G.coloringAscents κ) • coloringMonomial R κ := by
  rw [chromaticQuasisymPoly_def]
  congr 1
  ext κ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private theorem unicellularLLTPoly_eq_sum {V : Type*} [Fintype V] [Preorder V]
    (R : Type*) [CommSemiring R] (q : R) (G : SimpleGraph V) (M : ℕ) [Fintype (V → Fin M)] :
    G.unicellularLLTPoly R q M =
      ∑ κ ∈ (Finset.univ : Finset (V → Fin M)),
        (q ^ G.coloringAscents κ) • coloringMonomial R κ := by
  rw [unicellularLLTPoly_def]
  congr 1
  ext κ
  simp only [Finset.mem_univ]

private theorem poly_finset_sum_coeff {A ι : Type*} [Semiring A] (s : Finset ι)
    (f : ι → Polynomial A) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [ha]

private theorem poly_eval_finset_sum {A ι : Type*} [CommSemiring A] (s : Finset ι)
    (f : ι → Polynomial A) (x : A) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

end Helpers

/-! ### 2. Rational-function plethysm, principal specialization, and symmetry -/

section RatFuncSymmetry

private abbrev QRat : Type := RatFunc ℚ

private noncomputable def qX : QRat := RatFunc.X

private theorem qX_eq : qX = algebraMap (Polynomial ℚ) QRat Polynomial.X :=
  RatFunc.algebraMap_X.symm

private theorem qX_ne_zero : qX ≠ 0 := RatFunc.X_ne_zero

private theorem qX_pow_injective : Function.Injective (fun n : ℕ ↦ qX ^ n) := by
  intro a b hab
  dsimp only at hab
  rw [qX_eq, ← map_pow, ← map_pow] at hab
  have hpoly := IsFractionRing.injective (Polynomial ℚ) QRat hab
  simpa using congrArg Polynomial.natDegree hpoly

private theorem qX_pow_ne_one {k : ℕ} (hk : k ≠ 0) : qX ^ k ≠ 1 := fun h ↦
  hk (qX_pow_injective (by simpa using h))

private theorem one_sub_qX_pow_ne_zero {k : ℕ} (hk : k ≠ 0) : 1 - qX ^ k ≠ 0 :=
  sub_ne_zero.mpr (qX_pow_ne_one hk).symm

private noncomputable def invQPoly : Polynomial ℚ →+* QRat :=
  Polynomial.eval₂RingHom RatFunc.C qX⁻¹

private theorem invQPoly_injective : Function.Injective invQPoly := by
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro p hp
  by_contra hne
  let qrev : Polynomial ℚ :=
    ∑ i ∈ p.support, Polynomial.C (p.coeff i) * Polynomial.X ^ (p.natDegree - i)
  have hrev_map : algebraMap (Polynomial ℚ) QRat qrev = qX ^ p.natDegree * invQPoly p := by
    rw [invQPoly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
      Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ p.natDegree := Polynomial.le_natDegree_of_mem_supp _ hi
    have hpow : qX ^ (p.natDegree - i) = qX ^ p.natDegree * (qX ^ i)⁻¹ :=
      (eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ qX_ne_zero)).mpr
        (by rw [← pow_add, Nat.sub_add_cancel hi_le])
    rw [map_mul, map_pow, ← qX_eq, ← RatFunc.algebraMap_C, inv_pow, hpow]
    ring
  rw [hp, mul_zero] at hrev_map
  have hqrev_zero : qrev = 0 :=
    IsFractionRing.injective (Polynomial ℚ) QRat (hrev_map.trans (map_zero _).symm)
  have hcoeff0 : qrev.coeff 0 = p.leadingCoeff := by
    dsimp only [qrev]
    rw [poly_finset_sum_coeff]
    rw [Finset.sum_eq_single p.natDegree]
    · simp
    · intro i hi hne_i
      have hi_le : i ≤ p.natDegree := Polynomial.le_natDegree_of_mem_supp _ hi
      have hsub_ne : p.natDegree - i ≠ 0 := by omega
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs with h
      · exact absurd h.symm hsub_ne
      · simp
    · intro hnot
      exact False.elim (hnot (Polynomial.natDegree_mem_support_of_ne_zero hne))
  rw [hqrev_zero, Polynomial.coeff_zero] at hcoeff0
  exact hne (Polynomial.leadingCoeff_eq_zero.mp hcoeff0.symm)

private noncomputable def invQHom : QRat →+* QRat :=
  RatFunc.liftRingHom invQPoly
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ invQPoly_injective)

private theorem invQHom_C (r : ℚ) : invQHom (RatFunc.C r) = RatFunc.C r := by
  rw [invQHom, RatFunc.liftRingHom_C]
  simp [invQPoly]

@[simp]
private theorem invQHom_qX : invQHom qX = qX⁻¹ := by
  rw [invQHom, qX_eq, RatFunc.liftRingHom_algebraMap]
  simp [invQPoly]; rfl

@[simp]
private theorem invQHom_invQHom (x : QRat) : invQHom (invQHom x) = x := by
  have hpoly : ∀ p : Polynomial ℚ,
      invQHom (invQHom (algebraMap (Polynomial ℚ) QRat p)) =
        algebraMap (Polynomial ℚ) QRat p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
        ← qX_eq, map_mul, map_pow, invQHom_C, invQHom_qX, map_mul, map_pow, invQHom_C,
        map_inv₀, invQHom_qX, inv_inv]
  rw [← RatFunc.num_div_denom x, map_div₀, map_div₀, hpoly, hpoly]

private theorem polynomial_eq_zero_of_eval_injective {A : Type*} [CommRing A] [IsDomain A]
    (P : Polynomial A) (f : ℕ → A) (hf : Function.Injective f)
    (hP : ∀ n : ℕ, P.eval (f n) = 0) : P = 0 := by
  classical
  by_contra hne
  let S : Finset A := (Finset.range (P.natDegree + 1)).image f
  have hsub : ∀ a ∈ S, a ∈ P.roots := fun a ha ↦ by
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp ha
    exact (Polynomial.mem_roots hne).mpr (hP n)
  have hle : S.card ≤ P.roots.card :=
    (Finset.card_le_card fun a ha ↦ Multiset.mem_toFinset.mpr (hsub a ha)).trans
      (Multiset.toFinset_card_le P.roots)
  have hS : S.card = P.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_range]
  have hdeg := Polynomial.card_roots' P
  omega

private theorem specialization_stablePsum (R : Type*) [CommRing R] (M : ℕ) {k : ℕ} (hk : k ≠ 0) :
    TauCeti.SymmetricFunction.specialization R M (DirectSum.of _ k (stablePsum R hk)) =
      MvPolynomial.psum (Fin M) R k := by
  rw [TauCeti.SymmetricFunction.specialization_of, coe_stableSymmetricProj_stablePsum]

private noncomputable def invOneSubQPlethysm :
    TauCeti.SymmetricFunction QRat →ₐ[QRat] TauCeti.SymmetricFunction QRat :=
  PaperLib.SymmetricFunction.psumLift fun k ↦
    if hk : k = 0 then 0 else (1 - qX ^ k)⁻¹ • DirectSum.of _ k (stablePsum QRat hk)

private theorem invOneSubQPlethysm_of_stablePsum {k : ℕ} (hk : k ≠ 0) :
    invOneSubQPlethysm (DirectSum.of _ k (stablePsum QRat hk)) =
      (1 - qX ^ k)⁻¹ • DirectSum.of _ k (stablePsum QRat hk) := by
  rw [invOneSubQPlethysm, PaperLib.SymmetricFunction.psumLift_of_stablePsum]
  simp [hk]

private noncomputable def evalPowerPoly :
    TauCeti.SymmetricFunction QRat →ₐ[QRat] Polynomial QRat :=
  PaperLib.SymmetricFunction.psumLift fun k ↦
    (1 - Polynomial.X ^ k) * Polynomial.C ((1 - qX ^ k)⁻¹)

private theorem eval_qX_pow_evalPowerPoly (N : ℕ) (f : TauCeti.SymmetricFunction QRat) :
    (evalPowerPoly f).eval (qX ^ N) =
      MvPolynomial.aeval (fun j : Fin N ↦ qX ^ j.1)
        (TauCeti.SymmetricFunction.specialization QRat N f) := by
  have halg : (Polynomial.aeval (qX ^ N)).comp evalPowerPoly =
      (MvPolynomial.aeval (fun j : Fin N ↦ qX ^ j.1)).comp
        (TauCeti.SymmetricFunction.specialization QRat N) := by
    rw [PaperLib.SymmetricFunction.algHom_ext_psum]
    intro k hk
    simp only [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval, evalPowerPoly,
      PaperLib.SymmetricFunction.psumLift_of_stablePsum, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      specialization_stablePsum, MvPolynomial.psum, map_sum, map_pow, MvPolynomial.aeval_X]
    have hgeom : (∑ j ∈ Finset.range N, (qX ^ k) ^ j) * (1 - qX ^ k) = 1 - (qX ^ k) ^ N :=
      geom_sum_mul_neg (qX ^ k) N
    have hsum : ∑ j : Fin N, (qX ^ j.1) ^ k = ∑ j ∈ Finset.range N, (qX ^ k) ^ j := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [hsum]
    apply mul_right_cancel₀ (one_sub_qX_pow_ne_zero hk)
    calc ((1 - (qX ^ N) ^ k) * (1 - qX ^ k)⁻¹) * (1 - qX ^ k)
        = 1 - (qX ^ N) ^ k := by
          rw [mul_assoc, inv_mul_cancel₀ (one_sub_qX_pow_ne_zero hk), mul_one]
      _ = 1 - (qX ^ k) ^ N := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ = (∑ j ∈ Finset.range N, (qX ^ k) ^ j) * (1 - qX ^ k) := hgeom.symm
  simpa [Polynomial.coe_aeval_eq_eval] using AlgHom.congr_fun halg f

private noncomputable def princSpec {W : Type*} [Fintype W] [LinearOrder W] (H : SimpleGraph W)
    (N : ℕ) : QRat :=
  MvPolynomial.aeval (fun j : Fin N ↦ qX ^ j.1) (H.chromaticQuasisymPoly QRat qX⁻¹ N)

private theorem princSpec_zero {W : Type*} [Fintype W] [LinearOrder W] (H : SimpleGraph W) :
    princSpec H 0 = if Fintype.card W = 0 then 1 else 0 := by
  rw [princSpec, chromaticQuasisymPoly_zero_vars]
  split_ifs <;> simp

private theorem princSpec_succ {W : Type*} [Fintype W] [LinearOrder W] {H : SimpleGraph W}
    (hH : H.IsNaturalUnitInterval) (N : ℕ) :
    (1 - qX) ^ Fintype.card W * princSpec H (N + 1) =
      ∑ S ∈ H.indepFinsets,
        (1 - qX) ^ S.card * qX ^ (Fintype.card W - S.card - H.crossAsc S) *
          ((1 - qX) ^ (Sᶜ : Finset W).card *
            princSpec (H.induce ((Sᶜ : Finset W) : Set W)) N) := by
  classical
  rw [princSpec, chromaticQuasisymPoly_eq_filter QRat qX⁻¹ H (N + 1), map_sum]
  let propFilter : Finset (W → Fin (N + 1)) :=
    (Finset.univ : Finset (W → Fin (N + 1))).filter
      fun κ ↦ ∀ ⦃u v : W⦄, H.Adj u v → κ u ≠ κ v
  let zeroFiber (κ : W → Fin (N + 1)) : Finset W := Finset.univ.filter fun w ↦ κ w = 0
  have hfiber :
      (∑ κ ∈ propFilter, MvPolynomial.aeval (fun j : Fin (N + 1) ↦ qX ^ j.1)
          ((qX⁻¹ ^ H.coloringAscents κ) • coloringMonomial QRat κ)) =
        ∑ S ∈ H.indepFinsets, ∑ κ ∈ propFilter.filter (fun κ ↦ zeroFiber κ = S),
          MvPolynomial.aeval (fun j : Fin (N + 1) ↦ qX ^ j.1)
            ((qX⁻¹ ^ H.coloringAscents κ) • coloringMonomial QRat κ) := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (s := propFilter) (t := H.indepFinsets)
      (g := zeroFiber) (f := fun κ ↦ MvPolynomial.aeval (fun j : Fin (N + 1) ↦ qX ^ j.1)
        ((qX⁻¹ ^ H.coloringAscents κ) • coloringMonomial QRat κ)) ?_
    intro κ hκ
    rw [H.mem_indepFinsets]
    intro u hu v hv _ hadj
    exact (Finset.mem_filter.mp hκ).2 hadj
      ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
  rw [hfiber, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hS_ind : ∀ u ∈ S, ∀ v ∈ S, ¬ H.Adj u v := fun u hu v hv hadj ↦
    (H.mem_indepFinsets S).mp hS (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv)
      (H.ne_of_adj hadj) hadj
  have hcard_compl : Fintype.card W = S.card + (Sᶜ : Finset W).card := by
    rw [Finset.card_compl, Nat.add_sub_cancel' (Finset.card_le_univ S)]
  have hpow_split : (1 - qX) ^ Fintype.card W =
      (1 - qX) ^ S.card * (1 - qX) ^ (Sᶜ : Finset W).card := by
    rw [hcard_compl, pow_add]
  rw [hpow_split, princSpec, chromaticQuasisymPoly_eq_filter QRat qX⁻¹ _ N, map_sum]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_bij
    (fun (κ : W → Fin (N + 1)) (hκ : κ ∈ propFilter.filter (fun κ ↦ zeroFiber κ = S)) ↦
      (fun w : ↥((Sᶜ : Finset W) : Set W) ↦ (⟨(κ w.1).1 - 1, by
        have hne0 : κ w.1 ≠ 0 := by
          intro h0
          have hwS : w.1 ∈ S :=
            (Finset.ext_iff.mp (Finset.mem_filter.mp hκ).2 w.1).mp
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
          exact Finset.mem_compl.mp w.2 hwS
        omega⟩ : Fin N))) ?_ ?_ ?_ ?_
  · intro κ hκ
    rw [Finset.mem_filter] at hκ
    have hprop := (Finset.mem_filter.mp hκ.1).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun u v huv heq ↦ @hprop u.1 v.1 huv ?_⟩
    have hu0 : κ u.1 ≠ 0 := fun h0 ↦ Finset.mem_compl.mp u.2
      ((Finset.ext_iff.mp hκ.2 u.1).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩))
    have hv0 : κ v.1 ≠ 0 := fun h0 ↦ Finset.mem_compl.mp v.2
      ((Finset.ext_iff.mp hκ.2 v.1).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩))
    have hval : (κ u.1).1 - 1 = (κ v.1).1 - 1 := by
      dsimp only at heq
      exact congrArg Fin.val heq
    have hu0' : 0 < (κ u.1).1 := Fin.pos_of_ne_zero hu0
    have hv0' : 0 < (κ v.1).1 := Fin.pos_of_ne_zero hv0
    exact Fin.ext (by omega)
  · intro κ₁ hκ₁ κ₂ hκ₂ heq
    rw [Finset.mem_filter] at hκ₁ hκ₂
    funext w
    by_cases hw : w ∈ S
    · have hw1 : w ∈ zeroFiber κ₁ := by rw [hκ₁.2]; exact hw
      have hw2 : w ∈ zeroFiber κ₂ := by rw [hκ₂.2]; exact hw
      have h1 : κ₁ w = 0 := (Finset.mem_filter.mp hw1).2
      have h2 : κ₂ w = 0 := (Finset.mem_filter.mp hw2).2
      exact h1.trans h2.symm
    · have hval : (κ₁ w).1 - 1 = (κ₂ w).1 - 1 :=
        congrArg Fin.val (congrFun heq ⟨w, Finset.mem_compl.mpr hw⟩)
      have h1 : κ₁ w ≠ 0 := fun h0 ↦
        hw ((Finset.ext_iff.mp hκ₁.2 w).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩))
      have h2 : κ₂ w ≠ 0 := fun h0 ↦
        hw ((Finset.ext_iff.mp hκ₂.2 w).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩))
      have h1' : 0 < (κ₁ w).1 := Fin.pos_of_ne_zero h1
      have h2' : 0 < (κ₂ w).1 := Fin.pos_of_ne_zero h2
      exact Fin.ext (by omega)
  · intro κ' hκ'
    rw [Finset.mem_filter] at hκ'
    let κ : W → Fin (N + 1) := fun w ↦
      if hw : w ∈ S then 0 else (κ' ⟨w, Finset.mem_compl.mpr hw⟩).succ
    have hzero : zeroFiber κ = S := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, zeroFiber, κ]
      split_ifs with hw
      · exact ⟨fun _ ↦ hw, fun _ ↦ rfl⟩
      · exact ⟨fun h ↦ absurd h (Fin.succ_ne_zero _), fun hw' ↦ absurd hw' hw⟩
    have hprop : ∀ ⦃u v : W⦄, H.Adj u v → κ u ≠ κ v := fun u v huv ↦ by
      dsimp only [κ]
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
      · exact (hS_ind u hu v hv huv).elim
      · simp only [hu, hv, ↓reduceDIte]
        exact (Fin.succ_ne_zero _).symm
      · simp only [hu, hv, ↓reduceDIte]
        exact Fin.succ_ne_zero _
      · simp only [hu, hv, ↓reduceDIte]
        exact fun h ↦ @hκ'.2 ⟨u, Finset.mem_compl.mpr hu⟩ ⟨v, Finset.mem_compl.mpr hv⟩ huv
          (Fin.succ_inj.mp h)
    refine ⟨κ, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprop⟩, hzero⟩,
      ?_⟩
    ext ⟨w, hw⟩
    simp [κ, Finset.mem_compl.mp hw]
  · intro κ hκ
    rw [Finset.mem_filter] at hκ
    have hS_eq : zeroFiber κ = S := hκ.2
    let κ' : ↥((Sᶜ : Finset W) : Set W) → Fin N := fun w ↦ ⟨(κ w.1).1 - 1, by
      have hne0 : κ w.1 ≠ 0 := fun h0 ↦ Finset.mem_compl.mp w.2
        ((Finset.ext_iff.mp hS_eq w.1).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩))
      omega⟩
    have hnotS_ne0 : ∀ {w : W}, w ∉ S → κ w ≠ 0 := fun hw h0 ↦
      hw ((Finset.ext_iff.mp hS_eq _).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩))
    have hS_eq0 : ∀ {w : W}, w ∈ S → κ w = 0 := fun hw ↦
      (Finset.mem_filter.mp ((Finset.ext_iff.mp hS_eq _).mpr hw)).2
    have hasc : H.coloringAscents κ =
        H.crossAsc S + (H.induce ((Sᶜ : Finset W) : Set W)).coloringAscents κ' := by
      let A := (Finset.univ ×ˢ Finset.univ).filter
        fun p : W × W ↦ p.1 < p.2 ∧ H.Adj p.1 p.2 ∧ κ p.1 < κ p.2
      have hpart : A = A.filter (fun p ↦ p.1 ∈ S) ∪ A.filter (fun p ↦ p.1 ∉ S) := by
        ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint (A.filter fun p ↦ p.1 ∈ S) (A.filter fun p ↦ p.1 ∉ S) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [coloringAscents_eq_filter, show ((Finset.univ ×ˢ Finset.univ).filter
          fun p : W × W ↦ p.1 < p.2 ∧ H.Adj p.1 p.2 ∧ κ p.1 < κ p.2) = A from rfl,
        hpart, Finset.card_union_of_disjoint hdisj, crossAsc_def, coloringAscents_eq_filter]
      congr 1
      · refine Finset.card_bij (fun p _ ↦ p) ?_ (fun _ _ _ _ h ↦ h) ?_
        · intro p hp
          have hp1 := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
          have hpS := (Finset.mem_filter.mp hp).2
          have hv_notS : p.2 ∉ S := fun hvS ↦ by
            have hlt := hp1.2.2.2
            rw [hS_eq0 hpS, hS_eq0 hvS] at hlt
            exact lt_irrefl 0 hlt
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hp1.2.1, hp1.2.2.1, hpS, hv_notS⟩
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          have hlt : κ p.1 < κ p.2 := by
            rw [hS_eq0 hp.2.2.1]; exact Fin.pos_iff_ne_zero.mpr (hnotS_ne0 hp.2.2.2)
          refine ⟨p, ?_, rfl⟩
          rw [Finset.mem_filter, Finset.mem_filter]
          exact ⟨⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
            hp.1, hp.2.1, hlt⟩, hp.2.2.1⟩
      · refine Finset.card_bij (fun p hp ↦ (⟨p.1, Finset.mem_compl.mpr (Finset.mem_filter.mp hp).2⟩,
          ⟨p.2, Finset.mem_compl.mpr fun hvS ↦ by
            have hp1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
            have hlt := hp1.2.2
            rw [hS_eq0 hvS] at hlt
            exact Fin.not_lt_zero _ hlt⟩)) ?_ ?_ ?_
        · intro p hp
          have hp1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          have hu0 := hnotS_ne0 (Finset.mem_filter.mp hp).2
          have hv0 : κ p.2 ≠ 0 := fun hvS ↦ by
            have hlt := hp1.2.2; rw [hvS] at hlt; exact Fin.not_lt_zero _ hlt
          have hu0' : 0 < (κ p.1).1 := Fin.pos_of_ne_zero hu0
          have hv0' : 0 < (κ p.2).1 := Fin.pos_of_ne_zero hv0
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
            hp1.1, hp1.2.1, Fin.mk_lt_mk.mpr ?_⟩
          have hlt : (κ p.1).1 < (κ p.2).1 := hp1.2.2
          change (κ p.1).1 - 1 < (κ p.2).1 - 1
          omega
        · intro _ _ _ _ h
          exact Prod.ext (congrArg Subtype.val (congrArg Prod.fst h))
            (congrArg Subtype.val (congrArg Prod.snd h))
        · intro ⟨u, v⟩ huv
          rw [Finset.mem_filter] at huv
          have hu0 := hnotS_ne0 (Finset.mem_compl.mp u.2)
          have hv0 := hnotS_ne0 (Finset.mem_compl.mp v.2)
          have hu0' : 0 < (κ u.1).1 := Fin.pos_of_ne_zero hu0
          have hv0' : 0 < (κ v.1).1 := Fin.pos_of_ne_zero hv0
          have h1 : (κ u.1).1 - 1 < (κ v.1).1 - 1 := huv.2.2.2
          have hlt : κ u.1 < κ v.1 := Fin.mk_lt_mk.mpr (by omega)
          refine ⟨(u.1, v.1), ?_, rfl⟩
          rw [Finset.mem_filter, Finset.mem_filter]
          exact ⟨⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
            huv.2.1, huv.2.2.1, hlt⟩, Finset.mem_compl.mp u.2⟩
    have hmon : MvPolynomial.aeval (fun j : Fin (N + 1) ↦ qX ^ j.1) (coloringMonomial QRat κ) =
        qX ^ (Sᶜ : Finset W).card *
          MvPolynomial.aeval (fun j : Fin N ↦ qX ^ j.1) (coloringMonomial QRat κ') := by
      simp only [coloringMonomial_def, map_prod, MvPolynomial.aeval_X]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S)]
      have hS_prod : ∏ w ∈ Finset.univ.filter (· ∈ S), qX ^ (κ w).1 = 1 :=
        Finset.prod_eq_one fun w hw ↦ by simp [hS_eq0 (Finset.mem_filter.mp hw).2]
      rw [hS_prod, one_mul]
      symm
      calc qX ^ (Sᶜ : Finset W).card * ∏ w : ↥((Sᶜ : Finset W) : Set W), qX ^ (κ' w).1
          = (∏ _w : ↥((Sᶜ : Finset W) : Set W), qX) *
              ∏ w : ↥((Sᶜ : Finset W) : Set W), qX ^ (κ' w).1 := by
            have hcard_sc : (Sᶜ : Finset W).card =
                Fintype.card ↥((Sᶜ : Finset W) : Set W) := by
              rw [← Fintype.card_coe (Sᶜ)]
              exact Fintype.card_congr ⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.1, x.2⟩,
                fun _ ↦ rfl, fun _ ↦ rfl⟩
            rw [Finset.prod_const, Finset.card_univ, hcard_sc]
        _ = ∏ w : ↥((Sᶜ : Finset W) : Set W), qX ^ ((κ' w).1 + 1) := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun w _ ↦ (pow_succ' _ _).symm
        _ = ∏ w ∈ Finset.univ.filter (· ∉ S), qX ^ (κ w).1 :=
            Finset.prod_bij (fun w _ ↦ w.1)
              (fun w _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mp w.2⟩)
              (fun _ _ _ _ h ↦ Subtype.ext h)
              (fun w hw ↦ ⟨⟨w, Finset.mem_compl.mpr (Finset.mem_filter.mp hw).2⟩,
                Finset.mem_univ _, rfl⟩)
              fun w _ ↦ by
                have hw0 := hnotS_ne0 (Finset.mem_compl.mp w.2)
                have hw0' : 0 < (κ w.1).1 := Fin.pos_of_ne_zero hw0
                dsimp only [κ']; congr 1; omega
    have hcle := hH.crossAsc_le_card_compl hS
    have hSc_card : (Sᶜ : Finset W).card = Fintype.card W - S.card := Finset.card_compl S
    simp only [Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply]
    rw [hasc, hmon, pow_add, inv_pow]
    have hdiv : qX ^ (Sᶜ : Finset W).card * (qX ^ H.crossAsc S)⁻¹ =
        qX ^ (Fintype.card W - S.card - H.crossAsc S) := by
      rw [mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ qX_ne_zero),
        ← pow_add, ← hSc_card, Nat.sub_add_cancel (hSc_card ▸ hcle)]
    calc (1 - qX) ^ S.card * (1 - qX) ^ (Sᶜ : Finset W).card *
            ((qX ^ H.crossAsc S)⁻¹ *
              (qX⁻¹ ^ (H.induce ((Sᶜ : Finset W) : Set W)).coloringAscents κ') *
              (qX ^ (Sᶜ : Finset W).card *
                (MvPolynomial.aeval fun j : Fin N ↦ qX ^ j.1) (coloringMonomial QRat κ')))
        = (1 - qX) ^ S.card * (qX ^ (Sᶜ : Finset W).card * (qX ^ H.crossAsc S)⁻¹) *
            ((1 - qX) ^ (Sᶜ : Finset W).card *
              (qX⁻¹ ^ (H.induce ((Sᶜ : Finset W) : Set W)).coloringAscents κ' *
                (MvPolynomial.aeval fun j : Fin N ↦ qX ^ j.1) (coloringMonomial QRat κ'))) := by
          ring
      _ = _ := by rw [hdiv]

private theorem crossAsc_empty {V : Type*} [Fintype V] [Preorder V] (G : SimpleGraph V) :
    G.crossAsc ∅ = 0 := by
  classical
  rw [crossAsc_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  exact Finset.notMem_empty _ (Finset.mem_filter.mp hp).2.2.2.1

private theorem eval_zero_evalPowerPoly_chromaticSymFun :
    ∀ (n : ℕ) {W : Type*} [Fintype W] [LinearOrder W], Fintype.card W = n →
      ∀ {H : SimpleGraph W} (hH : H.IsNaturalUnitInterval),
        ((1 - qX) ^ n • evalPowerPoly (hH.chromaticSymFun QRat qX⁻¹)).eval 0 = 1
  | 0, W, _, _, hn, H, hH => by
    have hE : IsEmpty W := Fintype.card_eq_zero_iff.mp hn
    have hsym : hH.chromaticSymFun QRat qX⁻¹ = 1 := by
      classical
      refine TauCeti.SymmetricFunction.ext_specialization fun M ↦ ?_
      rw [IsNaturalUnitInterval.specialization_chromaticSymFun, map_one,
        chromaticQuasisymPoly_eq_filter]
      let : Unique (W → Fin M) :=
        ⟨⟨fun w ↦ isEmptyElim w⟩, fun _ ↦ funext fun w ↦ isEmptyElim w⟩
      have hfilter : (Finset.univ : Finset (W → Fin M)).filter
          (fun κ ↦ ∀ ⦃u v : W⦄, H.Adj u v → κ u ≠ κ v) = Finset.univ := by
        ext κ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact fun u _ _ ↦ isEmptyElim u
      rw [hfilter, Finset.univ_unique (α := W → Fin M), Finset.sum_singleton]
      have hasc0 : H.coloringAscents (default : W → Fin M) = 0 := by
        rw [coloringAscents_eq_filter, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        exact fun p _ ↦ isEmptyElim p.1
      have hmon1 : coloringMonomial QRat (default : W → Fin M) = 1 := by
        rw [coloringMonomial_def, Finset.prod_eq_one fun w _ ↦ isEmptyElim w]
      rw [hasc0, pow_zero, one_smul, hmon1]
    simp [hsym]
  | n + 1, W, _, _, hn, H, hH => by
    let Q := (1 - qX) ^ (n + 1) • evalPowerPoly (hH.chromaticSymFun QRat qX⁻¹)
    let Rhs : Polynomial QRat :=
      ∑ S ∈ H.indepFinsets,
        Polynomial.C ((1 - qX) ^ S.card * qX ^ (Fintype.card W - S.card - H.crossAsc S)) *
          ((1 - qX) ^ (Sᶜ : Finset W).card •
            evalPowerPoly ((hH.induce ((Sᶜ : Finset W) : Set W)).chromaticSymFun QRat qX⁻¹)).comp
              (Polynomial.C qX⁻¹ * Polynomial.X)
    have hdiff_eval : ∀ M : ℕ, (Q - Rhs).eval (qX ^ (M + 1)) = 0 := fun M ↦ by
      rw [Polynomial.eval_sub, sub_eq_zero]
      have hlhs : Q.eval (qX ^ (M + 1)) = (1 - qX) ^ Fintype.card W * princSpec H (M + 1) := by
        dsimp only [Q]
        rw [Polynomial.eval_smul, smul_eq_mul, eval_qX_pow_evalPowerPoly,
          IsNaturalUnitInterval.specialization_chromaticSymFun, hn, princSpec]
      rw [hlhs, princSpec_succ hH M]
      dsimp only [Rhs]
      rw [poly_eval_finset_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_smul, smul_eq_mul, princSpec]
      have hmul : qX⁻¹ * qX ^ (M + 1) = qX ^ M := by
        rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ qX_ne_zero, one_mul]
      rw [hmul, eval_qX_pow_evalPowerPoly, IsNaturalUnitInterval.specialization_chromaticSymFun]
    have hpoly : Q = Rhs :=
      sub_eq_zero.mp (polynomial_eq_zero_of_eval_injective (Q - Rhs) (fun M ↦ qX ^ (M + 1))
        (fun _ _ h ↦ by have := qX_pow_injective h; omega) hdiff_eval)
    have hev0 : Q.eval 0 = Rhs.eval 0 := congrArg (Polynomial.eval 0) hpoly
    rw [poly_eval_finset_sum] at hev0
    have h0_mem : (∅ : Finset W) ∈ H.indepFinsets := H.empty_mem_indepFinsets
    rw [← Finset.add_sum_erase _ _ h0_mem] at hev0
    have hcd0 : H.crossAsc ∅ = 0 := crossAsc_empty H
    have h0_term :
        (Polynomial.C ((1 - qX) ^ (∅ : Finset W).card *
            qX ^ (Fintype.card W - (∅ : Finset W).card - H.crossAsc ∅)) *
          ((1 - qX) ^ ((∅ᶜ : Finset W).card) •
            evalPowerPoly ((hH.induce ((∅ᶜ : Finset W) : Set W)).chromaticSymFun QRat qX⁻¹)).comp
              (Polynomial.C qX⁻¹ * Polynomial.X)).eval 0 = qX ^ (n + 1) * Q.eval 0 := by
      have hcard_c : (∅ᶜ : Finset W).card = n + 1 := by simp [hn]
      have hiso : (hH.induce ((∅ᶜ : Finset W) : Set W)).chromaticSymFun QRat qX⁻¹ =
          hH.chromaticSymFun QRat qX⁻¹ := by
        let e : ↥((∅ᶜ : Finset W) : Set W) ≃o W :=
          { toFun := Subtype.val
            invFun := fun w ↦ ⟨w, by simp⟩
            left_inv := fun ⟨_, _⟩ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_rel_iff' := Iff.rfl }
        exact IsNaturalUnitInterval.chromaticSymFun_comap_orderIso QRat qX⁻¹ hH e
      simp only [Finset.card_empty, pow_zero, one_mul, Nat.sub_zero, hcd0, hn, hcard_c, hiso,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X, mul_zero]
      rfl
    have hne0_sum :
        ∑ S ∈ H.indepFinsets.erase ∅,
          (Polynomial.C ((1 - qX) ^ S.card * qX ^ (Fintype.card W - S.card - H.crossAsc S)) *
            ((1 - qX) ^ (Sᶜ : Finset W).card •
              evalPowerPoly
                ((hH.induce ((Sᶜ : Finset W) : Set W)).chromaticSymFun QRat qX⁻¹)).comp
                (Polynomial.C qX⁻¹ * Polynomial.X)).eval 0 = 1 - qX ^ (n + 1) := by
      have hterm : ∀ S ∈ H.indepFinsets.erase ∅,
          (Polynomial.C ((1 - qX) ^ S.card * qX ^ (Fintype.card W - S.card - H.crossAsc S)) *
            ((1 - qX) ^ (Sᶜ : Finset W).card •
              evalPowerPoly
                ((hH.induce ((Sᶜ : Finset W) : Set W)).chromaticSymFun QRat qX⁻¹)).comp
                (Polynomial.C qX⁻¹ * Polynomial.X)).eval 0 =
            (1 - qX) ^ S.card * qX ^ (Fintype.card W - S.card - H.crossAsc S) := fun S hS ↦ by
        have hSne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
        have hSpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSne)
        have hcard_lt : (Sᶜ : Finset W).card < n + 1 := by
          rw [Finset.card_compl, hn]; omega
        have ih := eval_zero_evalPowerPoly_chromaticSymFun (Sᶜ : Finset W).card
          (W := ↥(Sᶜ : Finset W)) (Fintype.card_coe (Sᶜ : Finset W))
          (hH.induce ((Sᶜ : Finset W) : Set W))
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X,
          mul_zero]
        rw [ih, mul_one]
      rw [Finset.sum_congr rfl hterm]
      have hid := hH.sum_indepFinsets_crossAsc QRat qX
      rw [← Finset.add_sum_erase _ _ h0_mem] at hid
      have h0_val : (1 - qX) ^ (∅ : Finset W).card *
          qX ^ (Fintype.card W - (∅ : Finset W).card - H.crossAsc ∅) = qX ^ (n + 1) := by
        simp [hn, hcd0]
      rw [h0_val] at hid
      exact eq_sub_of_add_eq' hid
    rw [h0_term, hne0_sum] at hev0
    have hfac : (1 - qX ^ (n + 1)) * Q.eval 0 = 1 - qX ^ (n + 1) := by
      calc (1 - qX ^ (n + 1)) * Q.eval 0
          = Q.eval 0 - qX ^ (n + 1) * Q.eval 0 := by ring
        _ = 1 - qX ^ (n + 1) := sub_eq_iff_eq_add'.mpr hev0
    change Q.eval 0 = 1
    exact mul_left_cancel₀ (one_sub_qX_pow_ne_zero (Nat.succ_ne_zero n)) (by simpa using hfac)

private noncomputable def splitPowerPoly (M : ℕ) :
    TauCeti.SymmetricFunction QRat →ₐ[QRat] Polynomial (MvPolynomial (Fin M) QRat) :=
  PaperLib.SymmetricFunction.psumLift fun k ↦
    (1 - Polynomial.X ^ k) *
      Polynomial.C ((1 - qX ^ k)⁻¹ • MvPolynomial.psum (Fin M) QRat k)

private theorem eval_zero_splitPowerPoly (M : ℕ) (f : TauCeti.SymmetricFunction QRat) :
    (splitPowerPoly M f).eval 0 =
      TauCeti.SymmetricFunction.specialization QRat M (invOneSubQPlethysm f) := by
  let ev0 : Polynomial (MvPolynomial (Fin M) QRat) →ₐ[QRat] MvPolynomial (Fin M) QRat :=
    (Polynomial.aeval (0 : MvPolynomial (Fin M) QRat)).restrictScalars QRat
  have hcomp : ev0.comp (splitPowerPoly M) =
      (TauCeti.SymmetricFunction.specialization QRat M).comp invOneSubQPlethysm := by
    rw [PaperLib.SymmetricFunction.algHom_ext_psum]
    intro k hk
    simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars', Polynomial.coe_aeval_eq_eval,
      ev0, splitPowerPoly, PaperLib.SymmetricFunction.psumLift_of_stablePsum,
      invOneSubQPlethysm_of_stablePsum hk, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      zero_pow hk, sub_zero, one_mul, map_smul, specialization_stablePsum QRat M hk]
  exact AlgHom.congr_fun hcomp f

private theorem eval_qX_pow_splitPowerPoly (M N : ℕ) (f : TauCeti.SymmetricFunction QRat) :
    (splitPowerPoly M f).eval (MvPolynomial.C (qX ^ N)) =
      MvPolynomial.aeval (fun i : Fin (M * N) ↦
          let p := finProdFinEquiv.symm i
          qX ^ p.2.1 • MvPolynomial.X p.1)
        (TauCeti.SymmetricFunction.specialization QRat (M * N) f) := by
  let evN : Polynomial (MvPolynomial (Fin M) QRat) →ₐ[QRat] MvPolynomial (Fin M) QRat :=
    (Polynomial.aeval (MvPolynomial.C (qX ^ N))).restrictScalars QRat
  have hcomp : evN.comp (splitPowerPoly M) =
      (MvPolynomial.aeval (fun i : Fin (M * N) ↦
          let p := finProdFinEquiv.symm i
          qX ^ p.2.1 • MvPolynomial.X p.1)).comp
        (TauCeti.SymmetricFunction.specialization QRat (M * N)) := by
    rw [PaperLib.SymmetricFunction.algHom_ext_psum]
    intro k hk
    simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars', Polynomial.coe_aeval_eq_eval,
      evN, splitPowerPoly, PaperLib.SymmetricFunction.psumLift_of_stablePsum,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, specialization_stablePsum QRat (M * N) hk,
      MvPolynomial.psum, map_sum, map_pow, MvPolynomial.aeval_X]
    conv_rhs =>
      rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun p : Fin M × Fin N ↦
        (qX ^ p.2.1 • (MvPolynomial.X p.1 : MvPolynomial (Fin M) QRat)) ^ k) fun _ ↦ rfl]
    rw [Fintype.sum_prod_type]
    have hsum_j : ∀ c : Fin M,
        (∑ j : Fin N, (qX ^ j.1 • (MvPolynomial.X c : MvPolynomial (Fin M) QRat)) ^ k) =
          (∑ j ∈ Finset.range N, (qX ^ k) ^ j) •
            (MvPolynomial.X c : MvPolynomial (Fin M) QRat) ^ k :=
      fun c ↦ by
        rw [← Fin.sum_univ_eq_sum_range, Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_pow, ← pow_mul, ← pow_mul, mul_comm j.1 k]
    simp_rw [hsum_j, ← Finset.smul_sum]
    have hgeom : (1 - (qX ^ N) ^ k) * (1 - qX ^ k)⁻¹ = ∑ j ∈ Finset.range N, (qX ^ k) ^ j := by
      apply mul_right_cancel₀ (one_sub_qX_pow_ne_zero hk)
      rw [mul_assoc, inv_mul_cancel₀ (one_sub_qX_pow_ne_zero hk), mul_one,
        geom_sum_mul_neg (qX ^ k) N, ← pow_mul, ← pow_mul, mul_comm]
    rw [← hgeom, Algebra.smul_def, Algebra.smul_def, MvPolynomial.algebraMap_eq,
      MvPolynomial.C_mul, MvPolynomial.C_sub, MvPolynomial.C_1, MvPolynomial.C_pow,
      MvPolynomial.C_pow]
    ring
  exact AlgHom.congr_fun hcomp f

private theorem finProdFinEquiv_lt_iff {M N : ℕ} (p₁ p₂ : Fin M × Fin N) :
    finProdFinEquiv p₁ < finProdFinEquiv p₂ ↔ p₁.1 < p₂.1 ∨ (p₁.1 = p₂.1 ∧ p₁.2 < p₂.2) := by
  rcases p₁ with ⟨a₁, b₁⟩
  rcases p₂ with ⟨a₂, b₂⟩
  rw [Fin.lt_def]
  change b₁.1 + N * a₁.1 < b₂.1 + N * a₂.1 ↔ a₁ < a₂ ∨ (a₁ = a₂ ∧ b₁ < b₂)
  rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
  · constructor
    · intro _; exact Or.inl hlt
    · intro _
      have h1 : a₁.1 + 1 ≤ a₂.1 := hlt
      calc b₁.1 + N * a₁.1 < N + N * a₁.1 := Nat.add_lt_add_right b₁.2 _
        _ = N * (a₁.1 + 1) := by ring
        _ ≤ N * a₂.1 := Nat.mul_le_mul_left N h1
        _ ≤ b₂.1 + N * a₂.1 := Nat.le_add_left _ _
  · rw [Nat.add_lt_add_iff_right]
    simp only [lt_self_iff_false, true_and, false_or]
    exact Fin.lt_def.symm
  · constructor
    · intro h
      exfalso
      have h1 : a₂.1 + 1 ≤ a₁.1 := hgt
      have hle : b₂.1 + N * a₂.1 < b₁.1 + N * a₁.1 := by
        calc b₂.1 + N * a₂.1 < N + N * a₂.1 := Nat.add_lt_add_right b₂.2 _
          _ = N * (a₂.1 + 1) := by ring
          _ ≤ N * a₁.1 := Nat.mul_le_mul_left N h1
          _ ≤ b₁.1 + N * a₁.1 := Nat.le_add_left _ _
      exact lt_asymm h hle
    · rintro (h | ⟨h, _⟩)
      · exact absurd h (lt_asymm hgt)
      · exact absurd h (ne_of_gt hgt)

private theorem aeval_chromaticQuasisymPoly_prod {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} (_hG : G.IsNaturalUnitInterval) (M N : ℕ) :
    (1 - qX) ^ Fintype.card V •
        MvPolynomial.aeval (fun i : Fin (M * N) ↦
            let p := finProdFinEquiv.symm i
            qX ^ p.2.1 • (MvPolynomial.X p.1 : MvPolynomial (Fin M) QRat))
          (G.chromaticQuasisymPoly QRat qX⁻¹ (M * N)) =
      ∑ κ : V → Fin M,
        ((qX⁻¹ ^ G.coloringAscents κ) • coloringMonomial QRat κ) *
          MvPolynomial.C (∏ c : Fin M,
            ((1 - qX) ^ (Finset.univ.filter (fun v ↦ κ v = c)).card *
              princSpec (G.induce (Finset.univ.filter (fun v ↦ κ v = c) : Set V)) N)) := by
  classical
  rw [chromaticQuasisymPoly_eq_filter QRat qX⁻¹ G (M * N), map_sum, Finset.smul_sum]
  let eProd : (V → Fin (M * N)) ≃ (V → Fin M) × (V → Fin N) :=
    { toFun := fun φ ↦
        (fun v ↦ (finProdFinEquiv.symm (φ v)).1, fun v ↦ (finProdFinEquiv.symm (φ v)).2)
      invFun := fun p v ↦ finProdFinEquiv (p.1 v, p.2 v)
      left_inv := fun φ ↦ funext fun v ↦ by
        change finProdFinEquiv (finProdFinEquiv.symm (φ v)) = φ v
        exact finProdFinEquiv.apply_symm_apply (φ v)
      right_inv := fun p ↦ Prod.ext
        (funext fun v ↦ congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (p.1 v, p.2 v)))
        (funext fun v ↦ congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (p.1 v, p.2 v))) }
  let propFilter : Finset (V → Fin (M * N)) :=
    (Finset.univ : Finset (V → Fin (M * N))).filter
      fun φ ↦ ∀ ⦃u v : V⦄, G.Adj u v → φ u ≠ φ v
  have hfiber :
      (∑ φ ∈ propFilter, (1 - qX) ^ Fintype.card V •
          MvPolynomial.aeval (fun i : Fin (M * N) ↦
              let p := finProdFinEquiv.symm i
              qX ^ p.2.1 • (MvPolynomial.X p.1 : MvPolynomial (Fin M) QRat))
            ((qX⁻¹ ^ G.coloringAscents φ) • coloringMonomial QRat φ)) =
        ∑ κ : V → Fin M, ∑ φ ∈ propFilter.filter (fun φ ↦ (eProd φ).1 = κ),
          (1 - qX) ^ Fintype.card V •
            MvPolynomial.aeval (fun i : Fin (M * N) ↦
                let p := finProdFinEquiv.symm i
                qX ^ p.2.1 • (MvPolynomial.X p.1 : MvPolynomial (Fin M) QRat))
              ((qX⁻¹ ^ G.coloringAscents φ) • coloringMonomial QRat φ) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (s := propFilter) (t := Finset.univ)
      (g := fun φ ↦ (eProd φ).1) (f := fun φ ↦ (1 - qX) ^ Fintype.card V •
        MvPolynomial.aeval (fun i : Fin (M * N) ↦
            let p := finProdFinEquiv.symm i
            qX ^ p.2.1 • (MvPolynomial.X p.1 : MvPolynomial (Fin M) QRat))
          ((qX⁻¹ ^ G.coloringAscents φ) • coloringMonomial QRat φ))
      (fun _ _ ↦ Finset.mem_univ _)
  rw [hfiber]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  let S (c : Fin M) : Finset V := Finset.univ.filter (fun v ↦ κ v = c)
  have hfib_sum : Fintype.card V = ∑ c : Fin M, (S c).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _
  let Pf (c : Fin M) : Finset (↥(S c : Set V) → Fin N) :=
    (Finset.univ : Finset (↥(S c : Set V) → Fin N)).filter
      fun j ↦ ∀ ⦃u v : ↥(S c : Set V)⦄, (G.induce (S c : Set V)).Adj u v → j u ≠ j v
  have hRHS_prod :
      ((qX⁻¹ ^ G.coloringAscents κ) • coloringMonomial QRat κ) *
          MvPolynomial.C (∏ c : Fin M, ((1 - qX) ^ (S c).card *
            princSpec (G.induce (S c : Set V)) N)) =
        ((qX⁻¹ ^ G.coloringAscents κ) • coloringMonomial QRat κ) *
          MvPolynomial.C ((1 - qX) ^ Fintype.card V *
            ∏ c : Fin M, ∑ j ∈ Pf c,
              (qX⁻¹ ^ (G.induce (S c : Set V)).coloringAscents j) *
                ∏ v : ↥(S c : Set V), qX ^ (j v).1) := by
    congr 2
    rw [hfib_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    congr 1
    rw [princSpec, chromaticQuasisymPoly_eq_filter QRat qX⁻¹ _ N, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C,
      coloringMonomial_def, map_prod]
    simp only [MvPolynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply]
  rw [hRHS_prod, Finset.prod_univ_sum, Finset.mul_sum, map_sum]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_bij (fun φ _ c u ↦ (eProd φ).2 u.1) ?_ ?_ ?_ ?_
  · intro φ hφ
    rw [Finset.mem_filter] at hφ
    have hprop := (Finset.mem_filter.mp hφ.1).2
    refine Fintype.mem_piFinset.mpr fun c ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun u v huv h ↦ hprop huv ?_⟩
    have hc1 : (eProd φ).1 u.1 = c := by rw [hφ.2]; exact (Finset.mem_filter.mp u.2).2
    have hc2 : (eProd φ).1 v.1 = c := by rw [hφ.2]; exact (Finset.mem_filter.mp v.2).2
    apply finProdFinEquiv.symm.injective
    exact Prod.ext (hc1.trans hc2.symm) h
  · intro φ₁ hφ₁ φ₂ hφ₂ heq
    rw [Finset.mem_filter] at hφ₁ hφ₂
    apply eProd.injective
    refine Prod.ext (hφ₁.2.trans hφ₂.2.symm) (funext fun v ↦ ?_)
    exact congrFun (congrFun heq (κ v)) ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  · intro f hf
    let ψ : V → Fin N := fun v ↦ f (κ v) ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    let φ : V → Fin (M * N) := eProd.symm (κ, ψ)
    have hprop : ∀ ⦃u v : V⦄, G.Adj u v → φ u ≠ φ v := fun u v huv h ↦ by
      have h1 := congrArg (fun i ↦ (finProdFinEquiv.symm i).1) h
      have h2 := congrArg (fun i ↦ (finProdFinEquiv.symm i).2) h
      simp only [φ, eProd, Equiv.coe_fn_symm_mk, finProdFinEquiv.symm_apply_apply] at h1 h2
      have hfκ := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf (κ u))).2
      have hfv : f (κ v) ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩ =
          f (κ u) ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.symm⟩⟩ :=
        (fun {c : Fin M} (hc : κ v = c) ↦ by cases hc; rfl :
          ∀ {c : Fin M} (hc : κ v = c),
            f (κ v) ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩ =
              f c ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩) h1.symm
      exact @hfκ ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.symm⟩⟩ huv
        (h2.trans hfv)
    refine ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprop⟩,
      funext fun v ↦ congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (κ v, ψ v))⟩, ?_⟩
    funext c ⟨v, hv⟩
    have hc : κ v = c := (Finset.mem_filter.mp hv).2
    subst hc
    exact congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (κ v, ψ v))
  · intro φ hφ
    rw [Finset.mem_filter] at hφ
    let ψ : V → Fin N := (eProd φ).2
    have hφ_eq : φ = eProd.symm (κ, ψ) := by
      rw [← hφ.2]; exact (eProd.left_inv φ).symm
    have hasc_split :
        G.coloringAscents φ = G.coloringAscents κ +
          ∑ c : Fin M, (G.induce (S c : Set V)).coloringAscents (fun v ↦ ψ v.1) := by
      let A := (Finset.univ ×ˢ Finset.univ).filter
        fun p : V × V ↦ p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ φ p.1 < φ p.2
      have hpart : A = A.filter (fun p ↦ κ p.1 < κ p.2) ∪
          A.filter (fun p ↦ κ p.1 = κ p.2) := by
        ext p
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and, A]
        constructor
        · rintro ⟨h1, h2, h3⟩
          have hφ : φ p.1 < φ p.2 ↔
              κ p.1 < κ p.2 ∨ (κ p.1 = κ p.2 ∧ ψ p.1 < ψ p.2) := by
            rw [hφ_eq]
            exact finProdFinEquiv_lt_iff (κ p.1, ψ p.1) (κ p.2, ψ p.2)
          rcases hφ.mp h3 with hlt | ⟨heq, _⟩
          · exact Or.inl ⟨⟨h1, h2, h3⟩, hlt⟩
          · exact Or.inr ⟨⟨h1, h2, h3⟩, heq⟩
        · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      have hdisj : Disjoint (A.filter fun p ↦ κ p.1 < κ p.2)
          (A.filter fun p ↦ κ p.1 = κ p.2) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        exact (Finset.mem_filter.mp h1).2.ne (Finset.mem_filter.mp h2).2
      rw [coloringAscents_eq_filter, show ((Finset.univ ×ˢ Finset.univ).filter
          fun p : V × V ↦ p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ φ p.1 < φ p.2) = A from rfl,
        hpart, Finset.card_union_of_disjoint hdisj]
      congr 1
      · rw [coloringAscents_eq_filter]
        congr 1
        ext p
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, A]
        constructor
        · rintro ⟨⟨h1, h2, _⟩, hlt⟩; exact ⟨h1, h2, hlt⟩
        · rintro ⟨h1, h2, hlt⟩
          have h3 : φ p.1 < φ p.2 := by
            rw [hφ_eq]; exact (finProdFinEquiv_lt_iff _ _).mpr (Or.inl hlt)
          exact ⟨⟨h1, h2, h3⟩, hlt⟩
      · have hbi : A.filter (fun p ↦ κ p.1 = κ p.2) =
            Finset.univ.biUnion (fun c : Fin M ↦
              (A.filter fun p ↦ κ p.1 = κ p.2).filter fun p ↦ κ p.1 = c) := by
          ext p; simp
        rw [hbi, Finset.card_biUnion (fun c₁ _ c₂ _ hne ↦ by
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro p h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [coloringAscents_eq_filter]
        refine Finset.card_bij (fun p hp ↦
            (⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩⟩,
              ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.symm.trans
                  (Finset.mem_filter.mp hp).2⟩⟩)) ?_ ?_ ?_
        · intro p hp
          have hc1 : κ p.1 = c := (Finset.mem_filter.mp hp).2
          have hc2 : κ p.2 = c :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.symm.trans hc1
          have hpA := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
          have hlt : ψ p.1 < ψ p.2 := by
            have h3 : φ p.1 < φ p.2 := hpA.2.2.2
            rw [hφ_eq] at h3
            rcases (finProdFinEquiv_lt_iff _ _).mp h3 with hlt | ⟨_, hlt⟩
            · exact absurd (hc1.trans hc2.symm) (ne_of_lt hlt)
            · exact hlt
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
              hpA.2.1, hpA.2.2.1, hlt⟩
        · intro _ _ _ _ h
          exact Prod.ext (congrArg Subtype.val (congrArg Prod.fst h))
            (congrArg Subtype.val (congrArg Prod.snd h))
        · intro ⟨u, v⟩ huv
          rw [Finset.mem_filter] at huv
          have hc1 : κ u.1 = c := (Finset.mem_filter.mp u.2).2
          have hc2 : κ v.1 = c := (Finset.mem_filter.mp v.2).2
          have h3 : φ u.1 < φ v.1 := by
            rw [hφ_eq]
            exact (finProdFinEquiv_lt_iff _ _).mpr (Or.inr ⟨hc1.trans hc2.symm, huv.2.2.2⟩)
          exact ⟨(u.1, v.1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
              huv.2.1, huv.2.2.1, h3⟩, hc1.trans hc2.symm⟩, hc1⟩, rfl⟩
    have hmon_split :
        MvPolynomial.aeval (fun i : Fin (M * N) ↦
            let p := finProdFinEquiv.symm i
            qX ^ p.2.1 • (MvPolynomial.X p.1 : MvPolynomial (Fin M) QRat))
          (coloringMonomial QRat φ) =
          (∏ c : Fin M, ∏ v : ↥(S c : Set V), qX ^ (ψ v.1).1) •
            coloringMonomial QRat κ := by
      simp only [coloringMonomial_def, map_prod, MvPolynomial.aeval_X]
      have hterm : ∀ v : V,
          (let p := finProdFinEquiv.symm (φ v)
           qX ^ p.2.1 • (MvPolynomial.X p.1 : MvPolynomial (Fin M) QRat)) =
            qX ^ (ψ v).1 • (MvPolynomial.X (κ v) : MvPolynomial (Fin M) QRat) := fun v ↦ by
        rw [hφ_eq]
        change (let p := finProdFinEquiv.symm (finProdFinEquiv (κ v, ψ v))
          qX ^ p.2.1 • (MvPolynomial.X p.1 : MvPolynomial (Fin M) QRat)) = _
        rw [finProdFinEquiv.symm_apply_apply]
      simp_rw [hterm, Algebra.smul_def, MvPolynomial.algebraMap_eq, Finset.prod_mul_distrib]
      congr 1
      rw [← map_prod MvPolynomial.C]
      congr 1
      rw [← Finset.prod_fiberwise_of_maps_to (g := κ) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun c _ ↦ ?_
      exact Finset.prod_bij (fun (v : V) (hv : v ∈ S c) ↦ (⟨v, hv⟩ : ↥(S c : Set V)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun v _ ↦ ⟨v.1, v.2, rfl⟩)
        fun _ _ ↦ rfl
    have hprod_fib :
        (∏ c : Fin M, qX⁻¹ ^ (G.induce (S c : Set V)).coloringAscents (fun v ↦ ψ v.1) *
            ∏ v : ↥(S c : Set V), qX ^ (ψ v.1).1) =
          (∏ c : Fin M, qX⁻¹ ^ (G.induce (S c : Set V)).coloringAscents (fun v ↦ ψ v.1)) *
            (∏ c : Fin M, ∏ v : ↥(S c : Set V), qX ^ (ψ v.1).1) :=
      Finset.prod_mul_distrib
    have hLHS :
        (1 - qX) ^ Fintype.card V • MvPolynomial.aeval (fun i : Fin (M * N) ↦
            let p := finProdFinEquiv.symm i
            qX ^ p.2.1 • (MvPolynomial.X p.1 : MvPolynomial (Fin M) QRat))
          ((qX⁻¹ ^ G.coloringAscents φ) • coloringMonomial QRat φ) =
        MvPolynomial.C ((1 - qX) ^ Fintype.card V * qX⁻¹ ^ G.coloringAscents κ *
          ∏ c : Fin M, qX⁻¹ ^ (G.induce (S c : Set V)).coloringAscents (fun v ↦ ψ v.1) *
            ∏ v : ↥(S c : Set V), qX ^ (ψ v.1).1) * coloringMonomial QRat κ := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq,
        MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C, hmon_split, hasc_split, pow_add,
        ← Finset.prod_pow_eq_pow_sum, MvPolynomial.algebraMap_eq, Algebra.smul_def,
        MvPolynomial.algebraMap_eq, ← mul_assoc, ← MvPolynomial.C_mul,
        ← mul_assoc, ← MvPolynomial.C_mul]
      congr 2
      rw [hprod_fib]
      ring
    rw [hLHS, Algebra.smul_def, MvPolynomial.algebraMap_eq,
      mul_right_comm (MvPolynomial.C (qX⁻¹ ^ G.coloringAscents κ)) (coloringMonomial QRat κ),
      ← MvPolynomial.C_mul]
    congr 2
    dsimp only [ψ]
    ring

private theorem unicellularLLTPoly_ratFunc_inv {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} (hG : G.IsNaturalUnitInterval) (M : ℕ) :
    G.unicellularLLTPoly QRat qX⁻¹ M =
      TauCeti.SymmetricFunction.specialization QRat M
        ((1 - qX) ^ Fintype.card V • invOneSubQPlethysm (hG.chromaticSymFun QRat qX⁻¹)) := by
  let A := MvPolynomial (Fin M) QRat
  let S (κ : V → Fin M) (c : Fin M) : Finset V := Finset.univ.filter (fun v ↦ κ v = c)
  let LHS : Polynomial A :=
    (1 - qX) ^ Fintype.card V • splitPowerPoly M (hG.chromaticSymFun QRat qX⁻¹)
  let RHS : Polynomial A :=
    ∑ κ : V → Fin M,
      Polynomial.C ((qX⁻¹ ^ G.coloringAscents κ) • coloringMonomial QRat κ) *
        ∏ c : Fin M, Polynomial.map (MvPolynomial.C : QRat →+* A)
          ((1 - qX) ^ (S κ c).card •
            evalPowerPoly ((hG.induce (S κ c : Set V)).chromaticSymFun QRat qX⁻¹))
  have hdiff : ∀ N : ℕ, (LHS - RHS).eval (MvPolynomial.C (qX ^ N)) = 0 := fun N ↦ by
    rw [Polynomial.eval_sub, sub_eq_zero]
    have hlhs : LHS.eval (MvPolynomial.C (qX ^ N)) =
        (1 - qX) ^ Fintype.card V •
          MvPolynomial.aeval (fun i : Fin (M * N) ↦
              let p := finProdFinEquiv.symm i
              qX ^ p.2.1 • (MvPolynomial.X p.1 : A))
            (G.chromaticQuasisymPoly QRat qX⁻¹ (M * N)) := by
      dsimp only [LHS]
      rw [Polynomial.eval_smul, eval_qX_pow_splitPowerPoly,
        IsNaturalUnitInterval.specialization_chromaticSymFun]
    have hrhs : RHS.eval (MvPolynomial.C (qX ^ N)) =
        ∑ κ : V → Fin M,
          ((qX⁻¹ ^ G.coloringAscents κ) • coloringMonomial QRat κ) *
            MvPolynomial.C (∏ c : Fin M,
              ((1 - qX) ^ (S κ c).card *
                princSpec (G.induce (S κ c : Set V)) N)) := by
      dsimp only [RHS]
      rw [poly_eval_finset_sum]
      refine Finset.sum_congr rfl fun κ _ ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      congr 1
      rw [map_prod (MvPolynomial.C : QRat →+* A)]
      refine Finset.prod_congr rfl fun c _ ↦ ?_
      rw [Polynomial.eval_map_apply]
      congr 1
      rw [Polynomial.eval_smul, smul_eq_mul, eval_qX_pow_evalPowerPoly,
        IsNaturalUnitInterval.specialization_chromaticSymFun, princSpec]
    rw [hlhs, hrhs, aeval_chromaticQuasisymPoly_prod hG M N]
  have hpoly : LHS = RHS :=
    sub_eq_zero.mp (polynomial_eq_zero_of_eval_injective (LHS - RHS)
      (fun N ↦ MvPolynomial.C (qX ^ N))
      (fun _ _ h ↦ qX_pow_injective (MvPolynomial.C_injective _ _ h)) hdiff)
  have hev0 := congrArg (Polynomial.eval 0) hpoly
  have hlhs0 : LHS.eval 0 =
      TauCeti.SymmetricFunction.specialization QRat M
        ((1 - qX) ^ Fintype.card V • invOneSubQPlethysm (hG.chromaticSymFun QRat qX⁻¹)) := by
    dsimp only [LHS]
    rw [Polynomial.eval_smul, eval_zero_splitPowerPoly, map_smul]
  have hrhs0 : RHS.eval 0 = G.unicellularLLTPoly QRat qX⁻¹ M := by
    dsimp only [RHS]
    rw [poly_eval_finset_sum, unicellularLLTPoly_eq_sum]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    have hprod1 : ∏ c : Fin M, (Polynomial.map (MvPolynomial.C : QRat →+* A)
        ((1 - qX) ^ (S κ c).card •
          evalPowerPoly ((hG.induce (S κ c : Set V)).chromaticSymFun QRat qX⁻¹))).eval 0 = 1 := by
      refine Finset.prod_eq_one fun c _ ↦ ?_
      rw [Polynomial.eval_zero_map, eval_zero_evalPowerPoly_chromaticSymFun (S κ c).card
        (W := ↥(S κ c)) (Fintype.card_coe (S κ c)) (hG.induce (S κ c : Set V)), map_one]
    rw [hprod1, mul_one]
  exact hrhs0.symm.trans (hev0.symm.trans hlhs0)

private theorem specialization_isSymmetric (R : Type*) [CommRing R] (M : ℕ)
    (f : TauCeti.SymmetricFunction R) :
    (TauCeti.SymmetricFunction.specialization R M f).IsSymmetric := by
  induction f using DirectSum.induction_on with
  | zero => simp [MvPolynomial.IsSymmetric.zero]
  | of n g =>
    rw [TauCeti.SymmetricFunction.specialization_of]
    exact (TauCeti.mem_symmetricHomogeneousSubmodule.mp
      (TauCeti.stableSymmetricProj R n M g).2).1
  | add x y hx hy => rw [map_add]; exact hx.add hy

/-- On a finite natural unit-interval graph $G$, the unicellular LLT polynomial
$L_G(x_0, \dots, x_{M-1}; q)$ is symmetric in $x_0, \dots, x_{M-1}$ over any commutative
semiring $R$. -/
theorem IsNaturalUnitInterval.unicellularLLTPoly_isSymmetric {V : Type*} [Fintype V]
    [LinearOrder V] (R : Type*) [CommSemiring R] (q : R) {G : SimpleGraph V}
    (hG : G.IsNaturalUnitInterval) (M : ℕ) :
    (G.unicellularLLTPoly R q M).IsSymmetric := by
  have hsym_inv : (G.unicellularLLTPoly QRat qX⁻¹ M).IsSymmetric := by
    rw [unicellularLLTPoly_ratFunc_inv hG M]
    exact specialization_isSymmetric QRat M _
  have hsym_qX : (G.unicellularLLTPoly QRat qX M).IsSymmetric := by
    have hmap : MvPolynomial.map invQHom (G.unicellularLLTPoly QRat qX⁻¹ M) =
        G.unicellularLLTPoly QRat qX M := by
      rw [map_unicellularLLTPoly, map_inv₀, invQHom_qX, inv_inv]
    rw [← hmap]
    exact hsym_inv.map invQHom
  let emb : Polynomial ℕ →+* QRat :=
    (algebraMap (Polynomial ℚ) QRat).comp (Polynomial.mapRingHom (Nat.castRingHom ℚ))
  have hemb_inj : Function.Injective emb :=
    (IsFractionRing.injective (Polynomial ℚ) QRat).comp
      (Polynomial.map_injective _ Nat.cast_injective)
  have hemb_X : emb Polynomial.X = qX := by
    simp [emb]; rfl
  have hsym_nat : (G.unicellularLLTPoly (Polynomial ℕ) Polynomial.X M).IsSymmetric := by
    intro σ
    apply MvPolynomial.map_injective _ hemb_inj
    rw [MvPolynomial.map_rename, map_unicellularLLTPoly, hemb_X]
    exact hsym_qX σ
  let ev : Polynomial ℕ →+* R := Polynomial.eval₂RingHom (Nat.castRingHom R) q
  have hev_X : ev Polynomial.X = q := Polynomial.eval₂_X _ _
  have hmap_ev : MvPolynomial.map ev (G.unicellularLLTPoly (Polynomial ℕ) Polynomial.X M) =
      G.unicellularLLTPoly R q M := by
    rw [map_unicellularLLTPoly, hev_X]
  rw [← hmap_ev]
  exact hsym_nat.map ev

end RatFuncSymmetry

/-! ### 3. Stable unicellular LLT symmetric function and Carlsson--Mellit plethysm -/

section UnicellularLLTSymFun

/-- The degree-$|V|$ compatible symmetric family $(L_G(x_0, \dots, x_{M-1}; q))_{M \ge 0}$ of a
finite natural unit-interval graph. -/
noncomputable def IsNaturalUnitInterval.unicellularLLTStable {V : Type*} [Fintype V]
    [LinearOrder V] (R : Type*) [CommSemiring R] (q : R) {G : SimpleGraph V}
    (hG : G.IsNaturalUnitInterval) : TauCeti.stableSymmetricSubmodule R (Fintype.card V) :=
  ⟨fun M ↦ ⟨G.unicellularLLTPoly R q M, TauCeti.mem_symmetricHomogeneousSubmodule.mpr
      ⟨hG.unicellularLLTPoly_isSymmetric R q M, G.unicellularLLTPoly_isHomogeneous R q M⟩⟩,
    TauCeti.mem_stableSymmetricSubmodule.mpr fun M ↦
      G.aeval_snoc_zero_unicellularLLTPoly R q M⟩

/-- Definitional expansion of `SimpleGraph.IsNaturalUnitInterval.unicellularLLTStable`. -/
theorem IsNaturalUnitInterval.unicellularLLTStable_def {V : Type*} [Fintype V] [LinearOrder V]
    (R : Type*) [CommSemiring R] (q : R) {G : SimpleGraph V} (hG : G.IsNaturalUnitInterval) :
    hG.unicellularLLTStable R q =
      ⟨fun M ↦ ⟨G.unicellularLLTPoly R q M, TauCeti.mem_symmetricHomogeneousSubmodule.mpr
          ⟨hG.unicellularLLTPoly_isSymmetric R q M,
            G.unicellularLLTPoly_isHomogeneous R q M⟩⟩,
        TauCeti.mem_stableSymmetricSubmodule.mpr fun M ↦
          G.aeval_snoc_zero_unicellularLLTPoly R q M⟩ :=
  (rfl)

@[simp, grind =]
theorem IsNaturalUnitInterval.coe_stableSymmetricProj_unicellularLLTStable {V : Type*}
    [Fintype V] [LinearOrder V] (R : Type*) [CommSemiring R] (q : R) {G : SimpleGraph V}
    (hG : G.IsNaturalUnitInterval) (M : ℕ) :
    (TauCeti.stableSymmetricProj R (Fintype.card V) M (hG.unicellularLLTStable R q) :
        MvPolynomial (Fin M) R) = G.unicellularLLTPoly R q M := by
  rw [unicellularLLTStable_def, TauCeti.stableSymmetricProj_mk]

/-- The **unicellular LLT symmetric function** $L_G(X; q) \in \Lambda_R$ of a finite natural
unit-interval graph $G$. -/
noncomputable def IsNaturalUnitInterval.unicellularLLTSymFun {V : Type*} [Fintype V]
    [LinearOrder V] (R : Type*) [CommSemiring R] (q : R) {G : SimpleGraph V}
    (hG : G.IsNaturalUnitInterval) : TauCeti.SymmetricFunction R :=
  DirectSum.of _ (Fintype.card V) (hG.unicellularLLTStable R q)

/-- Definitional expansion of `SimpleGraph.IsNaturalUnitInterval.unicellularLLTSymFun`. -/
theorem IsNaturalUnitInterval.unicellularLLTSymFun_def {V : Type*} [Fintype V] [LinearOrder V]
    (R : Type*) [CommSemiring R] (q : R) {G : SimpleGraph V} (hG : G.IsNaturalUnitInterval) :
    hG.unicellularLLTSymFun R q =
      DirectSum.of _ (Fintype.card V) (hG.unicellularLLTStable R q) :=
  (rfl)

@[simp, grind =]
theorem IsNaturalUnitInterval.specialization_unicellularLLTSymFun {V : Type*} [Fintype V]
    [LinearOrder V] (R : Type*) [CommSemiring R] (q : R) {G : SimpleGraph V}
    (hG : G.IsNaturalUnitInterval) (M : ℕ) :
    TauCeti.SymmetricFunction.specialization R M (hG.unicellularLLTSymFun R q) =
      G.unicellularLLTPoly R q M := by
  rw [unicellularLLTSymFun_def, TauCeti.SymmetricFunction.specialization_of,
    coe_stableSymmetricProj_unicellularLLTStable]

/-- Pulling back a natural unit-interval graph along an order isomorphism preserves
`unicellularLLTSymFun`. -/
theorem IsNaturalUnitInterval.unicellularLLTSymFun_comap_orderIso {V W : Type*} [Fintype V]
    [Fintype W] [LinearOrder V] [LinearOrder W] (R : Type*) [CommRing R] (q : R)
    {G : SimpleGraph W} (hG : G.IsNaturalUnitInterval) (e : V ≃o W) :
    (hG.comap e.strictMono).unicellularLLTSymFun R q = hG.unicellularLLTSymFun R q :=
  TauCeti.SymmetricFunction.ext_specialization fun M ↦ by
    simp [unicellularLLTPoly_comap_orderIso]

/-- Separable vertex-partition multiplicativity for `unicellularLLTSymFun`. -/
theorem IsNaturalUnitInterval.unicellularLLTSymFun_split {V : Type*} [Fintype V] [DecidableEq V]
    [LinearOrder V] (R : Type*) [CommRing R] (q : R) {G : SimpleGraph V}
    (hG : G.IsNaturalUnitInterval) (s : Finset V) (hs : ∀ u ∈ s, ∀ v ∉ s, ¬ G.Adj u v) :
    hG.unicellularLLTSymFun R q =
      (hG.induce (s : Set V)).unicellularLLTSymFun R q *
        (hG.induce ((sᶜ : Finset V) : Set V)).unicellularLLTSymFun R q := by
  classical
  refine TauCeti.SymmetricFunction.ext_specialization fun M ↦ ?_
  rw [specialization_unicellularLLTSymFun, map_mul, specialization_unicellularLLTSymFun,
    specialization_unicellularLLTSymFun]
  exact G.unicellularLLTPoly_split R q s hs M

/-- Coefficient base change `mapSymFun f` commutes with `chromaticSymFun`. -/
@[simp, grind =]
theorem IsNaturalUnitInterval.mapSymFun_chromaticSymFun {V : Type*} [Fintype V] [LinearOrder V]
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (q : R) {G : SimpleGraph V}
    (hG : G.IsNaturalUnitInterval) :
    TauCeti.SymmetricFunction.mapSymFun f (hG.chromaticSymFun R q) =
      hG.chromaticSymFun S (f q) :=
  TauCeti.SymmetricFunction.ext_specialization fun M ↦ by
    simp [map_chromaticQuasisymPoly]

/-- Coefficient base change `mapSymFun f` commutes with `unicellularLLTSymFun`. -/
@[simp, grind =]
theorem IsNaturalUnitInterval.mapSymFun_unicellularLLTSymFun {V : Type*} [Fintype V]
    [LinearOrder V] {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (q : R)
    {G : SimpleGraph V} (hG : G.IsNaturalUnitInterval) :
    TauCeti.SymmetricFunction.mapSymFun f (hG.unicellularLLTSymFun R q) =
      hG.unicellularLLTSymFun S (f q) :=
  TauCeti.SymmetricFunction.ext_specialization fun M ↦ by
    simp [map_unicellularLLTPoly]

private theorem mapSymFun_invOneSubQPlethysm (x : TauCeti.SymmetricFunction QRat) :
    TauCeti.SymmetricFunction.qSubOnePlethysm QRat qX
        (TauCeti.SymmetricFunction.mapSymFun invQHom (invOneSubQPlethysm x)) =
      TauCeti.SymmetricFunction.scaleAlgEnd QRat qX
        (TauCeti.SymmetricFunction.mapSymFun invQHom x) := by
  obtain ⟨p, rfl⟩ := (PaperLib.SymmetricFunction.psumAlgEquiv QRat).surjective x
  have hC : ∀ c : QRat, TauCeti.SymmetricFunction.mapSymFun invQHom (algebraMap QRat _ c) =
      algebraMap QRat _ (invQHom c) := fun c ↦
    TauCeti.SymmetricFunction.ext_specialization fun d ↦ by
      rw [TauCeti.SymmetricFunction.specialization_mapSymFun, AlgHom.commutes, AlgHom.commutes,
        MvPolynomial.algebraMap_eq, MvPolynomial.map_C]
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, (PaperLib.SymmetricFunction.psumAlgEquiv QRat).commutes c,
      AlgHom.commutes, hC, AlgHom.commutes, AlgHom.commutes]
  | add p₁ p₂ hp₁ hp₂ =>
    rw [map_add, map_add, map_add, map_add, map_add, map_add, hp₁, hp₂]
  | mul_X p r hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp, map_mul, map_mul]
    congr 1
    rw [PaperLib.SymmetricFunction.psumAlgEquiv_apply, PaperLib.SymmetricFunction.psumAlgHom_X]
    have hmap_psum : ∀ (k : ℕ) (hk : k ≠ 0),
        TauCeti.SymmetricFunction.mapSymFun invQHom (DirectSum.of _ k (stablePsum QRat hk)) =
          DirectSum.of _ k (stablePsum QRat hk) := fun k hk ↦
      TauCeti.SymmetricFunction.ext_specialization fun d ↦ by
        rw [TauCeti.SymmetricFunction.specialization_mapSymFun, specialization_stablePsum]
        simp [MvPolynomial.psum]
    rw [invOneSubQPlethysm_of_stablePsum (Nat.succ_ne_zero r), Algebra.smul_def, map_mul,
      hC, hmap_psum _ (Nat.succ_ne_zero r), ← Algebra.smul_def, map_smul,
      TauCeti.SymmetricFunction.qSubOnePlethysm_of_stablePsum,
      TauCeti.SymmetricFunction.scaleAlgEnd_of, smul_smul]
    congr 1
    simp only [map_inv₀, map_sub, map_one, map_pow, invQHom_qX]
    have hinv_ne : 1 - qX⁻¹ ^ (r + 1) ≠ 0 := by
      intro h
      have h1 : qX ^ (r + 1) = 1 := by
        have := congrArg (· * qX ^ (r + 1)) h
        rw [sub_mul, one_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ qX_ne_zero),
          zero_mul, sub_eq_zero] at this
        exact this
      exact qX_pow_ne_one (Nat.succ_ne_zero r) h1
    apply mul_right_cancel₀ hinv_ne
    rw [mul_comm (1 - qX⁻¹ ^ (r + 1))⁻¹]
    calc (qX ^ (r + 1) - 1) * (1 - qX⁻¹ ^ (r + 1))⁻¹ * (1 - qX⁻¹ ^ (r + 1))
        = qX ^ (r + 1) - 1 := by rw [mul_assoc, inv_mul_cancel₀ hinv_ne, mul_one]
      _ = qX ^ (r + 1) * (1 - qX⁻¹ ^ (r + 1)) := by
          rw [mul_sub, mul_one, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ qX_ne_zero)]

/-- **Carlsson--Mellit / Guay-Paquet plethystic identity**: for every natural unit-interval graph
$G$ on $V$ over a commutative ring $R$,
\[
  L_G[(q - 1)X; q] = (q - 1)^{|V|} X_G(X; q).
\] -/
theorem IsNaturalUnitInterval.qSubOnePlethysm_unicellularLLTSymFun {V : Type*} [Fintype V]
    [LinearOrder V] (R : Type*) [CommRing R] (q : R) {G : SimpleGraph V}
    (hG : G.IsNaturalUnitInterval) :
    TauCeti.SymmetricFunction.qSubOnePlethysm R q (hG.unicellularLLTSymFun R q) =
      (q - 1) ^ Fintype.card V • hG.chromaticSymFun R q := by
  have hQRat :
      TauCeti.SymmetricFunction.qSubOnePlethysm QRat qX (hG.unicellularLLTSymFun QRat qX) =
        (qX - 1) ^ Fintype.card V • hG.chromaticSymFun QRat qX := by
    have hinv : hG.unicellularLLTSymFun QRat qX⁻¹ =
        (1 - qX) ^ Fintype.card V • invOneSubQPlethysm (hG.chromaticSymFun QRat qX⁻¹) :=
      TauCeti.SymmetricFunction.ext_specialization fun M ↦ by
        rw [specialization_unicellularLLTSymFun, unicellularLLTPoly_ratFunc_inv hG M]
    have hmap := congrArg (TauCeti.SymmetricFunction.mapSymFun invQHom) hinv
    rw [IsNaturalUnitInterval.mapSymFun_unicellularLLTSymFun, map_inv₀, invQHom_qX, inv_inv] at hmap
    have hmap_smul : TauCeti.SymmetricFunction.mapSymFun invQHom
        ((1 - qX) ^ Fintype.card V • invOneSubQPlethysm (hG.chromaticSymFun QRat qX⁻¹)) =
        (1 - qX⁻¹) ^ Fintype.card V •
          TauCeti.SymmetricFunction.mapSymFun invQHom
            (invOneSubQPlethysm (hG.chromaticSymFun QRat qX⁻¹)) := by
      rw [Algebra.smul_def, map_mul]
      have hC : TauCeti.SymmetricFunction.mapSymFun invQHom
            (algebraMap QRat _ ((1 - qX) ^ Fintype.card V)) =
          algebraMap QRat _ ((1 - qX⁻¹) ^ Fintype.card V) :=
        TauCeti.SymmetricFunction.ext_specialization fun d ↦ by
          rw [TauCeti.SymmetricFunction.specialization_mapSymFun, AlgHom.commutes,
            AlgHom.commutes, MvPolynomial.algebraMap_eq, MvPolynomial.map_C]
          simp
      rw [hC, ← Algebra.smul_def]
    rw [hmap_smul] at hmap
    have hq := congrArg (TauCeti.SymmetricFunction.qSubOnePlethysm QRat qX) hmap
    rw [map_smul, mapSymFun_invOneSubQPlethysm, IsNaturalUnitInterval.mapSymFun_chromaticSymFun,
      map_inv₀, invQHom_qX, inv_inv] at hq
    have hdeg : TauCeti.SymmetricFunction.scaleAlgEnd QRat qX (hG.chromaticSymFun QRat qX) =
        qX ^ Fintype.card V • hG.chromaticSymFun QRat qX := by
      rw [IsNaturalUnitInterval.chromaticSymFun_def,
        TauCeti.SymmetricFunction.scaleAlgEnd_of]
    rw [hdeg, smul_smul, ← mul_pow] at hq
    have hmul : (1 - qX⁻¹) * qX = qX - 1 := by
      rw [sub_mul, one_mul, inv_mul_cancel₀ qX_ne_zero]
    rwa [hmul] at hq
  let emb : Polynomial ℤ →+* QRat :=
    (algebraMap (Polynomial ℚ) QRat).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))
  have hemb_inj : Function.Injective emb :=
    (IsFractionRing.injective (Polynomial ℚ) QRat).comp
      (Polynomial.map_injective _ Int.cast_injective)
  have hemb_X : emb Polynomial.X = qX := by simp [emb]; rfl
  have hInt :
      TauCeti.SymmetricFunction.qSubOnePlethysm (Polynomial ℤ) Polynomial.X
          (hG.unicellularLLTSymFun (Polynomial ℤ) Polynomial.X) =
        (Polynomial.X - 1 : Polynomial ℤ) ^ Fintype.card V •
          hG.chromaticSymFun (Polynomial ℤ) Polynomial.X := by
    apply TauCeti.SymmetricFunction.mapSymFun_injective hemb_inj
    rw [TauCeti.SymmetricFunction.mapSymFun_qSubOnePlethysm,
      IsNaturalUnitInterval.mapSymFun_unicellularLLTSymFun, hemb_X, hQRat, Algebra.smul_def,
      Algebra.smul_def, map_mul]
    have hC : TauCeti.SymmetricFunction.mapSymFun emb
          (algebraMap (Polynomial ℤ) _
            ((Polynomial.X - 1 : Polynomial ℤ) ^ Fintype.card V)) =
        algebraMap QRat _ ((qX - 1) ^ Fintype.card V) :=
      TauCeti.SymmetricFunction.ext_specialization fun d ↦ by
        rw [TauCeti.SymmetricFunction.specialization_mapSymFun, AlgHom.commutes, AlgHom.commutes,
          MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq, MvPolynomial.map_C]
        simp [hemb_X]
    rw [hC, IsNaturalUnitInterval.mapSymFun_chromaticSymFun, hemb_X, ← Algebra.smul_def]
  let ev : Polynomial ℤ →+* R := Polynomial.eval₂RingHom (Int.castRingHom R) q
  have hev_X : ev Polynomial.X = q := Polynomial.eval₂_X _ _
  have hmap := congrArg (TauCeti.SymmetricFunction.mapSymFun ev) hInt
  rw [TauCeti.SymmetricFunction.mapSymFun_qSubOnePlethysm,
    IsNaturalUnitInterval.mapSymFun_unicellularLLTSymFun, hev_X, Algebra.smul_def, map_mul] at hmap
  have hC : TauCeti.SymmetricFunction.mapSymFun ev
        (algebraMap (Polynomial ℤ) _ ((Polynomial.X - 1 : Polynomial ℤ) ^ Fintype.card V)) =
      algebraMap R _ ((q - 1) ^ Fintype.card V) :=
    TauCeti.SymmetricFunction.ext_specialization fun d ↦ by
      rw [TauCeti.SymmetricFunction.specialization_mapSymFun, AlgHom.commutes, AlgHom.commutes,
        MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq, MvPolynomial.map_C]
      simp [hev_X]
  rw [hC, IsNaturalUnitInterval.mapSymFun_chromaticSymFun, hev_X, ← Algebra.smul_def] at hmap
  exact hmap

end UnicellularLLTSymFun

end SimpleGraph

