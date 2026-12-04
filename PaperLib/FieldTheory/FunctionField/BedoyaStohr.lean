/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.FunctionField.FrobeniusTower

import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.Derivative

/-!
# The Bedoya–Stöhr Recurrence for Geometric Singularity Degrees

Let `F / K` be a regular algebraic function field of one variable over a field `K` of prime
characteristic `p`, and let `P : Place K F` be a place of `F / K`. Writing `F_m = K · F^{p^m}`
for the `m`-th Frobenius pullback, `P_m = P|_{F_m}` for the restricted place, and `δ(P)` for the
geometric singularity degree, this module proves the Bedoya–Stöhr recurrence unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* If `P_m` is separable with separating uniformizer `t ∈ F_m` and `w ∈ 𝒪_P \ F_1` is a local
  Frobenius generator at `P`, then
  `2 · δ(P) = 2 p · δ(P_1) + (p - 1) · deg(P_m) · ord_{P_m}(d(w^{p^m}) / dt)`.
* In characteristic `2`, when `P_m` is rational (`deg(P_m) = 1`) with separating uniformizer `t`,
  this simplifies to `2 · δ(P) = 4 · δ(P_1) + ord_{P_m}(d(w^{2^m}) / dt)`.

## Main results

* `TauCeti.Place.two_mul_geomSingularityDegree_eq_of_isSeparable`: the general characteristic-`p`
  Bedoya–Stöhr recurrence.
* `TauCeti.Place.geomSingularityDegree_charTwo_eq`: the characteristic-`2` rational-prime
  specialization.

## References

* H. Bedoya and K.-O. Stöhr, *An algorithm to calculate discrete invariants of singular primes in
  function fields*, J. Number Theory **27** (1987), 310–323, `doi:10.1016/0022-314x(87)90070-9`.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics,
  vol. 254, Springer, 2009, `doi:10.1007/978-3-540-76878-4`.

## Tags

function field, singular prime, singularity degree, Frobenius pullback, Bedoya–Stöhr recurrence
-/

public section

noncomputable section

open Module TauCeti
open scoped IntermediateField

namespace TauCeti.Place

open FunctionField

/-! ### Private transport helpers for Frobenius pullbacks and derivations -/

section FrobEquivs

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (p : ℕ) [Fact p.Prime] [CharP F p]

private theorem pow_mem_frobeniusPullback_one (y : F) :
    y ^ p ∈ frobeniusPullback K F p 1 := by
  simpa only [pow_one] using pow_mem_frobeniusPullback K F p 1 y

private noncomputable def frobeniusPullbackZeroEquiv : frobeniusPullback K F p 0 ≃ₐ[K] F where
  toFun := Subtype.val
  invFun z := ⟨z, by rw [frobeniusPullback_zero]; trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private theorem map_restrictFrob_zero (P : Place K F) :
    (P.restrictFrob p 0).map (frobeniusPullbackZeroEquiv p) = P :=
  integers_injective <| by
    ext z; rw [mem_integers_map_iff, restrictFrob_def, mem_integers_restrict_iff]; rfl

private noncomputable def frobeniusPullbackSuccAddEquiv (m : ℕ) :
    frobeniusPullback K (frobeniusPullback K F p 1) p m ≃ₐ[K] frobeniusPullback K F p (m + 1) :=
  (frobeniusPullbackAddEquiv K F p 1 m).trans (IntermediateField.equivOfEq (by rw [Nat.add_comm]))

private theorem coe_frobeniusPullbackSuccAddEquiv (m : ℕ)
    (y : frobeniusPullback K (frobeniusPullback K F p 1) p m) :
    ((frobeniusPullbackSuccAddEquiv (K := K) (F := F) p m y :
        frobeniusPullback K F p (m + 1)) : F) =
      ((y : frobeniusPullback K F p 1) : F) := by
  change ((frobeniusPullbackAddEquiv K F p 1 m y : frobeniusPullback K F p (1 + m)) : F) = _
  exact coe_frobeniusPullbackAddEquiv K F p 1 m y

private theorem frobeniusPullbackSuccAddEquiv_pow (m : ℕ) (y : F) :
    frobeniusPullbackSuccAddEquiv (K := K) (F := F) p m
        ⟨(⟨y ^ p, pow_mem_frobeniusPullback_one p y⟩ : frobeniusPullback K F p 1) ^ p ^ m,
          pow_mem_frobeniusPullback K (frobeniusPullback K F p 1) p m _⟩ =
      ⟨y ^ p ^ (m + 1), pow_mem_frobeniusPullback K F p (m + 1) y⟩ :=
  Subtype.ext <| by
    rw [coe_frobeniusPullbackSuccAddEquiv]
    change (y ^ p) ^ p ^ m = y ^ p ^ (m + 1)
    rw [← pow_mul, pow_succ']

private theorem map_restrictFrob_succ_add (P : Place K F) (m : ℕ) :
    ((P.restrictFrob p 1).restrictFrob p m).map
        (frobeniusPullbackSuccAddEquiv (K := K) (F := F) p m) =
      P.restrictFrob p (m + 1) :=
  integers_injective <| by
    ext z
    simp only [mem_integers_map_iff, restrictFrob_def, mem_integers_restrict_iff,
      IntermediateField.algebraMap_apply]
    let e := frobeniusPullbackSuccAddEquiv (K := K) (F := F) p m
    have hz := coe_frobeniusPullbackSuccAddEquiv p m (e.symm z)
    rw [e.apply_symm_apply] at hz
    change ((e.symm z : frobeniusPullback K F p 1) : F) ∈ P.integers ↔ (z : F) ∈ P.integers
    rw [hz]

private theorem isScalarTower_residueField_restrictFrob_one (P : Place K F) :
    IsScalarTower K (P.restrictFrob p 1).ResidueField P.ResidueField := by
  have _ : IsScalarTower K (P.restrictFrob p 1).integers P.integers :=
    .of_algebraMap_eq fun _ ↦ Subtype.ext rfl
  exact .of_algebraMap_eq fun c ↦ by
    rw [algebraMap_residueField (R := K), algebraMap_residueField (R := K),
      IsLocalRing.ResidueField.algebraMap_residue]
    rfl

end FrobEquivs

section AlgEquivHelpers

private theorem transcendental_algEquiv {K E₁ E₂ : Type*} [Field K] [Field E₁] [Field E₂]
    [Algebra K E₁] [Algebra K E₂] (e : E₁ ≃ₐ[K] E₂) {t : E₁} (ht : Transcendental K t) :
    Transcendental K (e t) := by
  intro ⟨q, hq0, hq⟩; apply ht; refine ⟨q, hq0, e.injective ?_⟩
  rw [map_zero, ← hq]; exact (Polynomial.aeval_algHom_apply e.toAlgHom t q).symm

private noncomputable def adjoinSimpleAlgEquiv {K E₁ E₂ : Type*} [Field K] [Field E₁] [Field E₂]
    [Algebra K E₁] [Algebra K E₂] (e : E₁ ≃ₐ[K] E₂) (t : E₁) : K⟮t⟯ ≃ₐ[K] K⟮e t⟯ where
  toFun x := ⟨e x.1, by
    have hle : K⟮t⟯ ≤ K⟮e t⟯.comap e.toAlgHom := IntermediateField.adjoin_le_iff.mpr fun _ hx ↦
      (Set.mem_singleton_iff.mp hx).symm ▸ IntermediateField.mem_adjoin_simple_self K (e t)
    exact hle x.2⟩
  invFun y := ⟨e.symm y.1, by
    have hle : K⟮e t⟯ ≤ K⟮t⟯.comap e.symm.toAlgHom :=
      IntermediateField.adjoin_le_iff.mpr fun _ hy ↦ by
        rw [Set.mem_singleton_iff.mp hy]
        change e.symm (e t) ∈ K⟮t⟯
        rw [e.symm_apply_apply]; exact IntermediateField.mem_adjoin_simple_self K t
    exact hle y.2⟩
  left_inv _ := Subtype.ext (e.symm_apply_apply _)
  right_inv _ := Subtype.ext (e.apply_symm_apply _)
  map_mul' _ _ := Subtype.ext (e.map_mul _ _)
  map_add' _ _ := Subtype.ext (e.map_add _ _)
  commutes' _ := Subtype.ext (e.commutes _)

private theorem isSeparable_adjoin_algEquiv {K E₁ E₂ : Type*} [Field K] [Field E₁] [Field E₂]
    [Algebra K E₁] [Algebra K E₂] (e : E₁ ≃ₐ[K] E₂) (t : E₁) [Algebra.IsSeparable K⟮t⟯ E₁] :
    Algebra.IsSeparable K⟮e t⟯ E₂ := by
  let f := adjoinSimpleAlgEquiv e t
  refine ⟨fun y ↦ ?_⟩
  let x := e.symm y
  have hx_sep : _root_.IsSeparable K⟮t⟯ x := Algebra.IsSeparable.isSeparable K⟮t⟯ x
  let q := minpoly K⟮t⟯ x
  have hq'_sep : (q.map f.toRingHom).Separable :=
    Polynomial.Separable.map (f := f.toRingHom) hx_sep
  have hcomm : (algebraMap K⟮e t⟯ E₂).comp f.toRingHom =
      e.toRingHom.comp (algebraMap K⟮t⟯ E₁) := RingHom.ext fun _ ↦ rfl
  have hq'_eval : Polynomial.aeval y (q.map f.toRingHom) = 0 := by
    rw [show y = e x from (e.apply_symm_apply y).symm, Polynomial.aeval_def, Polynomial.eval₂_map,
      hcomm]
    change Polynomial.eval₂ (e.toRingHom.comp (algebraMap K⟮t⟯ E₁)) (e.toRingHom x) q = 0
    rw [← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
  exact hq'_sep.of_dvd (minpoly.dvd K⟮e t⟯ y hq'_eval)

private theorem derivativeOfSeparating_algEquiv {K E₁ E₂ : Type*} [Field K] [Field E₁] [Field E₂]
    [Algebra K E₁] [Algebra K E₂] (e : E₁ ≃ₐ[K] E₂) {t : E₁} (ht : Transcendental K t)
    [Algebra.IsSeparable K⟮t⟯ E₁] (ht' : Transcendental K (e t))
    [Algebra.IsSeparable K⟮e t⟯ E₂] (z : E₁) :
    derivativeOfSeparating ht' (e z) = e (derivativeOfSeparating ht z) := by
  let δ : Derivation K E₁ E₁ :=
    { toFun := fun y ↦ e.symm (derivativeOfSeparating ht' (e y))
      map_add' := fun a b ↦ by simp, map_smul' := fun c y ↦ by simp [Algebra.smul_def]
      map_one_eq_zero' := by simp, leibniz' := fun a b ↦ by simp [smul_eq_mul] }
  have h1 : δ t = 1 := by change e.symm (derivativeOfSeparating ht' (e t)) = 1; simp
  have hδ := δ.apply_eq_derivativeOfSeparating_smul ht z
  rw [h1, smul_eq_mul, mul_one] at hδ
  have h := congrArg e hδ
  change e (e.symm (derivativeOfSeparating ht' (e z))) = e (derivativeOfSeparating ht z) at h
  rwa [e.apply_symm_apply] at h

end AlgEquivHelpers

section BedoyaStohrHelpers

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

private theorem notMem_frobeniusPullback_one_of_algEquiv {E₁ E₂ : Type*} [Field E₁] [Field E₂]
    [Algebra K E₁] [Algebra K E₂] (p : ℕ) [ExpChar E₁ p] [ExpChar E₂ p]
    (e : E₁ ≃ₐ[K] E₂) {w : E₁} (hw : e w ∉ frobeniusPullback K E₂ p 1) :
    w ∉ frobeniusPullback K E₁ p 1 := by
  intro hw1; apply hw
  have hle : frobeniusPullback K E₁ p 1 ≤ (frobeniusPullback K E₂ p 1).comap e.toAlgHom := by
    rw [frobeniusPullback_def, IntermediateField.adjoin_le_iff]
    rintro _ ⟨y, rfl⟩
    change e (y ^ p ^ 1) ∈ frobeniusPullback K E₂ p 1
    rw [map_pow, pow_one]
    simpa only [pow_one] using pow_mem_frobeniusPullback K E₂ p 1 (e y)
  exact hle hw1

variable (p : ℕ) [Fact p.Prime] [CharP F p]

private theorem pow_notMem_frobeniusPullback_iter_one [Algebra.IsGeometricallyReduced K F]
    (hF : IsFunctionField K F) (m : ℕ) {w : F} (hw : w ∉ frobeniusPullback K F p 1) :
    (⟨w ^ p ^ m, pow_mem_frobeniusPullback K F p m w⟩ : frobeniusPullback K F p m) ∉
      frobeniusPullback K (frobeniusPullback K F p m) p 1 := by
  intro hmem
  have hmemF :
      w ^ p ^ m ∈ (frobeniusPullback K (frobeniusPullback K F p m) p 1).map
        (frobeniusPullback K F p m).val :=
    ⟨⟨w ^ p ^ m, pow_mem_frobeniusPullback K F p m w⟩, hmem, rfl⟩
  rw [map_val_frobeniusPullback p m 1] at hmemF
  exact pow_notMem_frobeniusPullback_succ p hF hw m hmemF

private theorem pow_notMem_frobeniusPullback_one_one [Algebra.IsGeometricallyReduced K F]
    (hF : IsFunctionField K F) {w : F} (hw : w ∉ frobeniusPullback K F p 1) :
    (⟨w ^ p, pow_mem_frobeniusPullback_one p w⟩ : frobeniusPullback K F p 1) ∉
      frobeniusPullback K (frobeniusPullback K F p 1) p 1 := by
  intro hmem
  have hmemF :
      w ^ p ∈ (frobeniusPullback K (frobeniusPullback K F p 1) p 1).map
        (frobeniusPullback K F p 1).val :=
    ⟨⟨w ^ p, pow_mem_frobeniusPullback_one p w⟩, hmem, rfl⟩
  rw [map_val_frobeniusPullback p 1 1] at hmemF
  exact pow_notMem_frobeniusPullback_two p hF hw hmemF

private theorem derivation_eq_zero_of_mem_frobeniusPullback_one' (δ : Derivation K F F)
    {y : F} (hy : y ∈ frobeniusPullback K F p 1) : δ y = 0 := by
  let Z : Subfield F :=
    { carrier := {z : F | δ z = 0}
      zero_mem' := map_zero δ
      one_mem' := δ.map_one_eq_zero
      add_mem' := fun {a b} ha hb ↦ by
        change δ (a + b) = 0
        rw [map_add, ha, hb, add_zero]
      neg_mem' := fun {a} ha ↦ by
        change δ (-a) = 0
        rw [map_neg, ha, neg_zero]
      mul_mem' := fun {a b} ha hb ↦ by
        change δ (a * b) = 0
        rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
      inv_mem' := fun {a} ha ↦ by
        change δ a⁻¹ = 0
        rw [Derivation.leibniz_inv, ha, smul_zero] }
  have hle : frobeniusPullback K F p 1 ≤ Z.toIntermediateField fun c ↦ δ.map_algebraMap c := by
    rw [frobeniusPullback_def, IntermediateField.adjoin_le_iff]
    rintro _ ⟨z, rfl⟩; change δ (z ^ p ^ 1) = 0
    rw [pow_one, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero, zero_smul]
  exact hle hy

private theorem deg_mul_ord_eq_restrictFrob_one_deg_mul_ord_pow [Algebra.IsGeometricallyReduced K F]
    (hF : IsFunctionField K F) (P : Place K F) (y : F) :
    (P.degree : ℤ) * P.ord y =
      ((P.restrictFrob p 1).degree : ℤ) *
        (P.restrictFrob p 1).ord ⟨y ^ p, pow_mem_frobeniusPullback_one p y⟩ := by
  by_cases hy : y = 0
  · subst hy
    have h0 : (⟨(0 : F) ^ p, pow_mem_frobeniusPullback_one p (0 : F)⟩ :
        frobeniusPullback K F p 1) = 0 := Subtype.ext (zero_pow (Fact.out : p.Prime).ne_zero)
    rw [P.ord_zero, mul_zero, h0, Place.ord_zero, mul_zero]
  · let F₁ := frobeniusPullback K F p 1
    let P₁ := P.restrictFrob p 1
    have _ : FiniteDimensional F₁ F := finiteDimensional_frobeniusPullback p hF 1
    have hfund := ramificationIdx_mul_relativeDegree_eq_finrank_of_isPurelyInseparable K F₁
      (isFunctionField_frobeniusPullback p hF 1) P
    rw [finrank_frobeniusPullback_one p hF] at hfund
    have hdeg := degree_eq_degree_restrict_mul_relativeDegree K F₁ P
    rw [← restrictFrob_def] at hdeg
    have he_pos : (0 : ℤ) < ramificationIdx F₁ P := by exact_mod_cast ramificationIdx_pos F₁ P
    refine Int.eq_of_mul_eq_mul_left he_pos.ne' ?_
    have hord_pow := P.ord_algebraMap_restrict K F₁ ⟨y ^ p, pow_mem_frobeniusPullback_one p y⟩
    change P.ord (y ^ p) = (ramificationIdx F₁ P : ℤ) * P₁.ord
      ⟨y ^ p, pow_mem_frobeniusPullback_one p y⟩ at hord_pow
    have hfund_z : (ramificationIdx F₁ P : ℤ) * (relativeDegree K F₁ P : ℤ) = (p : ℤ) := by
      exact_mod_cast hfund
    have hdeg_z : (P.degree : ℤ) = (P₁.degree : ℤ) * (relativeDegree K F₁ P : ℤ) := by
      exact_mod_cast hdeg
    calc (ramificationIdx F₁ P : ℤ) * ((P.degree : ℤ) * P.ord y)
        = (ramificationIdx F₁ P : ℤ) * (relativeDegree K F₁ P : ℤ) * (P₁.degree : ℤ) * P.ord y := by
            rw [hdeg_z]; ring
      _ = (p : ℤ) * (P₁.degree : ℤ) * P.ord y := by rw [hfund_z]
      _ = (P₁.degree : ℤ) * ((p : ℤ) * P.ord y) := by ring
      _ = (P₁.degree : ℤ) * P.ord (y ^ p) := by rw [← P.ord_pow]
      _ = (ramificationIdx F₁ P : ℤ) * ((P₁.degree : ℤ) * P₁.ord
            ⟨y ^ p, pow_mem_frobeniusPullback_one p y⟩) := by
            rw [hord_pow]; ring

private theorem deg_mul_ord_eq_restrictFrob_deg_mul_ord_pow [Algebra.IsGeometricallyReduced K F]
    (hF : IsFunctionField K F) (P : Place K F) (m : ℕ) (y : F) :
    (P.degree : ℤ) * P.ord y =
      ((P.restrictFrob p m).degree : ℤ) *
        (P.restrictFrob p m).ord ⟨y ^ p ^ m, pow_mem_frobeniusPullback K F p m y⟩ := by
  induction m generalizing F P y with
  | zero =>
    let e0 := frobeniusPullbackZeroEquiv (K := K) (F := F) p
    have hmap0 := map_restrictFrob_zero p P
    have hdeg0 : (P.restrictFrob p 0).degree = P.degree := by
      rw [← (P.restrictFrob p 0).degree_map e0, hmap0]
    have harg : (⟨y ^ p ^ 0, pow_mem_frobeniusPullback K F p 0 y⟩ : frobeniusPullback K F p 0) =
        e0.symm y := Subtype.ext (by change y ^ p ^ 0 = y; rw [pow_zero, pow_one])
    have hord0 : (P.restrictFrob p 0).ord ⟨y ^ p ^ 0, pow_mem_frobeniusPullback K F p 0 y⟩ =
        P.ord y := by
      have h := (P.restrictFrob p 0).ord_map_apply e0 (e0.symm y)
      rw [e0.apply_symm_apply, hmap0] at h
      rw [harg, h]
    rw [hdeg0, hord0]
  | succ m ih =>
    let F₁ := frobeniusPullback K F p 1
    let P₁ := P.restrictFrob p 1
    have h1 := deg_mul_ord_eq_restrictFrob_one_deg_mul_ord_pow p hF P y
    let y₁ : F₁ := ⟨y ^ p, pow_mem_frobeniusPullback_one p y⟩
    have h2 := ih (isFunctionField_frobeniusPullback p hF 1) P₁ y₁
    let e := frobeniusPullbackSuccAddEquiv (K := K) (F := F) p m
    have hmap := map_restrictFrob_succ_add p P m
    have hdeg_m : (P₁.restrictFrob p m).degree = (P.restrictFrob p (m + 1)).degree := by
      rw [← (P₁.restrictFrob p m).degree_map e, hmap]
    let ym : frobeniusPullback K F₁ p m := ⟨y₁ ^ p ^ m, pow_mem_frobeniusPullback K F₁ p m y₁⟩
    have hy_pow : e ym = ⟨y ^ p ^ (m + 1), pow_mem_frobeniusPullback K F p (m + 1) y⟩ :=
      frobeniusPullbackSuccAddEquiv_pow p m y
    have hord_m : (P₁.restrictFrob p m).ord ym =
        (P.restrictFrob p (m + 1)).ord
          ⟨y ^ p ^ (m + 1), pow_mem_frobeniusPullback K F p (m + 1) y⟩ := by
      rw [← (P₁.restrictFrob p m).ord_map_apply e ym, hmap, hy_pow]
    rw [h1, h2, hdeg_m, hord_m]

private theorem frobeniusDerivation_algEquiv {E₁ E₂ : Type*} [Field E₁] [Field E₂] [Algebra K E₁]
    [Algebra K E₂] [CharP E₁ p] [CharP E₂ p] [Algebra.IsGeometricallyReduced K E₁]
    [Algebra.IsGeometricallyReduced K E₂] (hE₁ : IsFunctionField K E₁) (hE₂ : IsFunctionField K E₂)
    (e : E₁ ≃ₐ[K] E₂) {w : E₁} (hw : w ∉ frobeniusPullback K E₁ p 1)
    (hew : e w ∉ frobeniusPullback K E₂ p 1) (z : E₁) :
    e (frobeniusDerivation p hE₁ hw z) = frobeniusDerivation p hE₂ hew (e z) := by
  have hw_sep := transcendental_and_isSeparable_adjoin_of_notMem_frobeniusPullback_one p hE₁ hw
  have _ := hw_sep.2
  have hew_tr := transcendental_algEquiv e hw_sep.1
  have _ := isSeparable_adjoin_algEquiv e w
  rw [frobeniusDerivation_apply_eq_derivativeOfSeparating p hE₁ hw hw_sep.1 z,
    frobeniusDerivation_apply_eq_derivativeOfSeparating p hE₂ hew hew_tr (e z)]
  exact (derivativeOfSeparating_algEquiv e hw_sep.1 hew_tr z).symm

private theorem frobeniusDerivation_congr [Algebra.IsGeometricallyReduced K F]
    (hF : IsFunctionField K F) {w₁ w₂ : F} (h : w₁ = w₂)
    (hw₁ : w₁ ∉ frobeniusPullback K F p 1) (hw₂ : w₂ ∉ frobeniusPullback K F p 1) (z : F) :
    frobeniusDerivation p hF hw₁ z = frobeniusDerivation p hF hw₂ z := by
  subst h; rfl

private theorem coe_frobeniusDerivation_pow_iter [Algebra.IsGeometricallyReduced K F]
    (hF : IsFunctionField K F) (m : ℕ) {w : F} (hw : w ∉ frobeniusPullback K F p 1)
    (hwm : (⟨w ^ p ^ m, pow_mem_frobeniusPullback K F p m w⟩ : frobeniusPullback K F p m) ∉
      frobeniusPullback K (frobeniusPullback K F p m) p 1) (z : F) :
    ((frobeniusDerivation p (isFunctionField_frobeniusPullback p hF m) hwm
        ⟨z ^ p ^ m, pow_mem_frobeniusPullback K F p m z⟩ : frobeniusPullback K F p m) : F) =
      (frobeniusDerivation p hF hw z) ^ p ^ m := by
  induction m generalizing F w z with
  | zero =>
    let e0 := frobeniusPullbackZeroEquiv (K := K) (F := F) p
    let w0 : frobeniusPullback K F p 0 := ⟨w ^ p ^ 0, pow_mem_frobeniusPullback K F p 0 w⟩
    let z0 : frobeniusPullback K F p 0 := ⟨z ^ p ^ 0, pow_mem_frobeniusPullback K F p 0 z⟩
    have hw0 : e0 w0 = w := by change w ^ p ^ 0 = w; rw [pow_zero, pow_one]
    have hz0 : e0 z0 = z := by change z ^ p ^ 0 = z; rw [pow_zero, pow_one]
    have hew : e0 w0 ∉ frobeniusPullback K F p 1 := by rwa [hw0]
    have heq := frobeniusDerivation_algEquiv p
      (isFunctionField_frobeniusPullback p hF 0) hF e0 hwm hew z0
    change ((frobeniusDerivation p (isFunctionField_frobeniusPullback p hF 0) hwm z0 :
      frobeniusPullback K F p 0) : F) = _
    rw [show ((frobeniusDerivation p (isFunctionField_frobeniusPullback p hF 0) hwm z0 :
      frobeniusPullback K F p 0) : F) = e0 (frobeniusDerivation p _ hwm z0) from rfl,
      heq, hz0, frobeniusDerivation_congr p hF hw0 hew hw z, pow_zero, pow_one]
  | succ m ih =>
    let F₁ := frobeniusPullback K F p 1
    have hF₁ := isFunctionField_frobeniusPullback p hF 1
    let wp : F₁ := ⟨w ^ p, pow_mem_frobeniusPullback_one p w⟩
    have hwp : wp ∉ frobeniusPullback K F₁ p 1 := pow_notMem_frobeniusPullback_one_one p hF hw
    let e := frobeniusPullbackSuccAddEquiv (K := K) (F := F) p m
    let wpm : frobeniusPullback K F₁ p m := ⟨wp ^ p ^ m, pow_mem_frobeniusPullback K F₁ p m wp⟩
    have hwpm_eq : e wpm = ⟨w ^ p ^ (m + 1), pow_mem_frobeniusPullback K F p (m + 1) w⟩ :=
      frobeniusPullbackSuccAddEquiv_pow p m w
    have hewm : e wpm ∉ frobeniusPullback K (frobeniusPullback K F p (m + 1)) p 1 := by
      rwa [hwpm_eq]
    have hwpm : wpm ∉ frobeniusPullback K (frobeniusPullback K F₁ p m) p 1 :=
      notMem_frobeniusPullback_one_of_algEquiv p e hewm
    let zp : F₁ := ⟨z ^ p, pow_mem_frobeniusPullback_one p z⟩
    let zpm : frobeniusPullback K F₁ p m := ⟨zp ^ p ^ m, pow_mem_frobeniusPullback K F₁ p m zp⟩
    have hzpm_eq : e zpm = ⟨z ^ p ^ (m + 1), pow_mem_frobeniusPullback K F p (m + 1) z⟩ :=
      frobeniusPullbackSuccAddEquiv_pow p m z
    have heq := frobeniusDerivation_algEquiv p
      (isFunctionField_frobeniusPullback p hF₁ m)
      (isFunctionField_frobeniusPullback p hF (m + 1)) e hwpm hewm zpm
    have he_val := congrArg (fun x : frobeniusPullback K F p (m + 1) ↦ (x : F)) heq
    rw [coe_frobeniusPullbackSuccAddEquiv] at he_val
    have hcongr := congrArg (fun x : frobeniusPullback K F p (m + 1) ↦ (x : F))
      (frobeniusDerivation_congr p (isFunctionField_frobeniusPullback p hF (m + 1))
        hwpm_eq hewm hwm (e zpm))
    rw [hzpm_eq] at hcongr
    have hrec := ih hF₁ hwp hwpm zp
    have hstep := coe_frobeniusDerivation_pow_eq_pow p hF hw hwp z
    rw [← hcongr, ← hzpm_eq, ← he_val, hrec]
    change ((frobeniusDerivation p hF₁ hwp zp : F₁) : F) ^ p ^ m =
      (frobeniusDerivation p hF hw z) ^ p ^ (m + 1)
    rw [hstep, ← pow_mul, ← pow_succ']

private theorem ord_sub_eq_one_of_isSeparable [Algebra.IsGeometricallyReduced K F]
    (hF : IsFunctionField K F) {P : Place K F} (hdeg : P.degree = (P.restrictFrob p 1).degree)
    {w : F} (hw : P.IsLocalFrobeniusGenerator p w)
    {a : frobeniusPullback K F p 1} (ha₁ : a ∈ (P.restrictFrob p 1).integers)
    (hu_pos : 0 < P.ord (w - (a : F))) {t : F} (ht_ord : P.ord t = 1) :
    P.ord (w - (a : F)) = 1 := by
  let F₁ := frobeniusPullback K F p 1
  let P₁ := P.restrictFrob p 1
  let u : F := w - (a : F)
  have hu_ne : u ≠ 0 := fun h0 ↦ hw.notMem p ((sub_eq_zero.mp h0).symm ▸ a.2)
  have ht_ne : t ≠ 0 := fun h0 ↦ by rw [h0, P.ord_zero] at ht_ord; omega
  by_contra hne1
  change P.ord u ≠ 1 at hne1
  change 0 < P.ord u at hu_pos
  have hu_ge2 : 2 ≤ P.ord u := by omega
  -- Step 1: Expand `t` in the `𝒪_{P₁}`-basis `{1, w, ..., w^{p-1}}` and peel off powers of `u`.
  obtain ⟨b, hb₁, hw_sum⟩ :=
    hw.exists_repr p ((P.mem_integers_iff_ord_nonneg).mpr (by omega : 0 ≤ P.ord t))
  have hpow_decomp (j : ℕ) : ∃ q : F, q ∈ P.integers ∧ w ^ j = (a : F) ^ j + u * q := by
    induction j with
    | zero => exact ⟨0, P.integers.zero_mem, by simp⟩
    | succ j ih =>
      obtain ⟨q, hq, hqj⟩ := ih
      have haP : (a : F) ∈ P.integers := (P.mem_integers_restrict_iff K F₁ a).mp ha₁
      refine ⟨(a : F) ^ j + w * q, add_mem (pow_mem haP j) (mul_mem hw.mem_integers hq), ?_⟩
      rw [pow_succ', hqj]
      have hwa : w = (a : F) + u := by simp [u]
      conv_lhs => rw [hwa]
      calc ((a : F) + u) * ((a : F) ^ j + u * q)
          = (a : F) ^ (j + 1) + u * ((a : F) ^ j + ((a : F) + u) * q) := by ring
        _ = (a : F) ^ (j + 1) + u * ((a : F) ^ j + w * q) := by rw [← hwa]
  choose q hq hqp using hpow_decomp
  let c₀ : F₁ := ∑ j : Fin p, b j * a ^ (j : ℕ)
  let r : F := ∑ j : Fin p, (b j : F) * q (j : ℕ)
  have hrP : r ∈ P.integers := sum_mem fun j _ ↦
    mul_mem ((P.mem_integers_restrict_iff K F₁ (b j)).mp (hb₁ j)) (hq (j : ℕ))
  have ht_eq : t = (c₀ : F) + u * r := by
    rw [hw_sum]
    have hterm (j : Fin p) : (b j : F) * w ^ (j : ℕ) =
        (b j : F) * (a : F) ^ (j : ℕ) + u * ((b j : F) * q (j : ℕ)) := by
      rw [hqp (j : ℕ)]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1; push_cast [c₀]; rfl
  have hr_ord_ge : r = 0 ∨ 2 ≤ P.ord (u * r) := by
    by_cases hr0 : r = 0
    · exact Or.inl hr0
    · right; rw [P.ord_mul hu_ne hr0]
      have hr_nn : 0 ≤ P.ord r := (P.mem_integers_iff_ord_nonneg).mp hrP; omega
  -- Step 2: Equal degrees force `e(P | P₁) = p`, so `ord_P(c₀)` is a multiple of `p ≥ 2`.
  have _ : FiniteDimensional F₁ F := finiteDimensional_frobeniusPullback p hF 1
  have hfund := ramificationIdx_mul_relativeDegree_eq_finrank_of_isPurelyInseparable K F₁
    (isFunctionField_frobeniusPullback p hF 1) P
  rw [finrank_frobeniusPullback_one p hF] at hfund
  have hdeg_rel := degree_eq_degree_restrict_mul_relativeDegree K F₁ P
  rw [← restrictFrob_def, ← hdeg] at hdeg_rel
  have hdeg_pos : 0 < P.degree := P.one_le_degree_of_isFunctionField hF
  have hrel1 : relativeDegree K F₁ P = 1 := by nlinarith
  have he : ramificationIdx F₁ P = p := by nlinarith
  have hord_c₀ := P.ord_algebraMap_restrict K F₁ c₀
  rw [← restrictFrob_def, he] at hord_c₀
  change P.ord (c₀ : F) = (p : ℤ) * P₁.ord c₀ at hord_c₀
  have hc₀_ne : c₀ ≠ 0 := fun hc0 ↦ by
    have ht0 : t = u * r := by rw [ht_eq, hc0]; simp
    have hr_ne : r ≠ 0 := right_ne_zero_of_mul (ht0 ▸ ht_ne)
    rw [ht0, P.ord_mul hu_ne hr_ne] at ht_ord
    have hr_nn : 0 ≤ P.ord r := (P.mem_integers_iff_ord_nonneg).mp hrP; omega
  have hc₀_ge2 : 2 ≤ P.ord (c₀ : F) := by
    have hc₀F_ne : (c₀ : F) ≠ 0 := fun h0 ↦ hc₀_ne (Subtype.ext h0)
    have hc₀F_pos : 0 < P.ord (c₀ : F) := by
      have hc₀_F : (c₀ : F) = t + -(u * r) := by rw [ht_eq]; ring
      rcases hr_ord_ge with hr0 | hur
      · rw [hr0, mul_zero, neg_zero, add_zero] at hc₀_F; rw [hc₀_F, ht_ord]; omega
      · have hmin := P.min_ord_le_ord_add (hc₀_F ▸ hc₀F_ne)
        rw [← hc₀_F, P.ord_neg, ht_ord] at hmin; omega
    have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    have hP1 : 0 < P₁.ord c₀ := pos_of_mul_pos_right (hord_c₀ ▸ hc₀F_pos) (by omega)
    nlinarith
  -- Step 3: Both summands of `t = c₀ + u * r` have order `≥ 2`, contradicting `ord_P(t) = 1`.
  rcases hr_ord_ge with hr0 | hur
  · rw [hr0, mul_zero, add_zero] at ht_eq; rw [ht_eq] at ht_ord; omega
  · have hmin := P.min_ord_le_ord_add (ht_eq ▸ ht_ne)
    rw [← ht_eq, ht_ord] at hmin; omega

end BedoyaStohrHelpers

/-! ### 1. Bedoya–Stöhr recurrence in arbitrary prime characteristic -/

section BedoyaStohrRecurrence

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable (p : ℕ) [Fact p.Prime] [CharP K p] [CharP F p]

private theorem ord_derivativeOfSeparating_eq_zero_of_isSeparable
    [Algebra.IsGeometricallyReduced K F] (hF : IsFunctionField K F) (hex : IsIntegrallyClosedIn K F)
    {P : Place K F} (hsep : P.IsSeparable) {w : F} (hw : P.IsLocalFrobeniusGenerator p w)
    {t : F} (ht : Transcendental K t) [Algebra.IsSeparable K⟮t⟯ F] (ht_ord : P.ord t = 1) :
    P.ord (derivativeOfSeparating ht w) = 0 := by
  let F₁ := frobeniusPullback K F p 1
  let P₁ := P.restrictFrob p 1
  have hdeg := ((isSeparable_iff_frobSingularityDegree_eq_zero_and_degree_eq p hF hex P).mp hsep).2
  have _ := P.finiteDimensional_residueField hF
  have _ := P₁.finiteDimensional_residueField (isFunctionField_frobeniusPullback p hF 1)
  have _ : IsScalarTower K P₁.ResidueField P.ResidueField :=
    isScalarTower_residueField_restrictFrob_one p P
  let ι : P₁.ResidueField →ₗ[K] P.ResidueField :=
    (IsScalarTower.toAlgHom K P₁.ResidueField P.ResidueField).toLinearMap
  have hfr_eq : Module.finrank K P₁.ResidueField = Module.finrank K P.ResidueField := by
    rw [← degree_eq_finrank, ← degree_eq_finrank, hdeg]
  have hι_surj : Function.Surjective ι :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr_eq).mp
      (IsScalarTower.toAlgHom K P₁.ResidueField P.ResidueField).injective
  obtain ⟨ξ, hξ⟩ := hι_surj (IsLocalRing.residue P.integers ⟨w, hw.mem_integers⟩)
  obtain ⟨⟨a, ha₁⟩, rfl⟩ := IsLocalRing.residue_surjective ξ
  let u : F := w - (a : F)
  have hu_ne : u ≠ 0 := fun h0 ↦ hw.notMem p ((sub_eq_zero.mp h0).symm ▸ a.2)
  have hu_pos : 0 < P.ord u := by
    have haP : (a : F) ∈ P.integers := (P.mem_integers_restrict_iff K F₁ a).mp ha₁
    have hua : u ∈ P.integers := sub_mem hw.mem_integers haP
    have hres_eq : IsLocalRing.residue P.integers ⟨u, hua⟩ = 0 := by
      have hsub : (⟨u, hua⟩ : P.integers) = ⟨w, hw.mem_integers⟩ -
          algebraMap P₁.integers P.integers ⟨a, ha₁⟩ := Subtype.ext rfl
      rw [hsub, map_sub, ← IsLocalRing.ResidueField.algebraMap_residue,
        show algebraMap P₁.ResidueField P.ResidueField (IsLocalRing.residue P₁.integers ⟨a, ha₁⟩) =
          ι (IsLocalRing.residue P₁.integers ⟨a, ha₁⟩) from rfl, hξ, sub_self]
    exact (P.residue_eq_zero_iff_ord_pos hu_ne).mp hres_eq
  have ht_ne : t ≠ 0 := fun h0 ↦ by rw [h0, P.ord_zero] at ht_ord; omega
  have hu_ord : P.ord u = 1 := ord_sub_eq_one_of_isSeparable p hF hdeg hw ha₁ hu_pos ht_ord
  let v : F := u / t
  have hv_ord : P.ord v = 0 := by rw [P.ord_div hu_ne ht_ne, hu_ord, ht_ord, sub_self]
  have hvP : v ∈ P.integers := (P.mem_integers_iff_ord_nonneg).mpr hv_ord.ge
  have ha0 : derivativeOfSeparating ht (a : F) = 0 :=
    derivation_eq_zero_of_mem_frobeniusPullback_one' p (derivativeOfSeparating ht) a.2
  have hdw : derivativeOfSeparating ht w = v + t * derivativeOfSeparating ht v := by
    have hwu : w = u + (a : F) := by simp [u]
    have huv : u = t * v := (mul_div_cancel₀ u ht_ne).symm
    rw [hwu, map_add, ha0, add_zero, huv, (derivativeOfSeparating ht).leibniz,
      derivativeOfSeparating_self, smul_eq_mul, smul_eq_mul, mul_one, add_comm]
  have _ : Algebra.IsSeparable K P.ResidueField := (P.isSeparable_iff).mp hsep
  have hdvP : derivativeOfSeparating ht v ∈ P.integers :=
    P.derivativeOfSeparating_mem_integers ht_ord ht hvP
  rw [hdw]
  by_cases htd0 : t * derivativeOfSeparating ht v = 0
  · rw [htd0, add_zero, hv_ord]
  · have htd_pos : 1 ≤ P.ord (t * derivativeOfSeparating ht v) := by
      rw [P.ord_mul ht_ne (right_ne_zero_of_mul htd0), ht_ord]
      have hdv_nn : 0 ≤ P.ord (derivativeOfSeparating ht v) :=
        (P.mem_integers_iff_ord_nonneg).mp hdvP
      omega
    have hv_ne : v ≠ 0 := div_ne_zero hu_ne ht_ne
    rw [P.ord_add_eq_min_of_ord_ne hv_ne htd0 (by omega), hv_ord]; omega

/-- **Bedoya–Stöhr recurrence** (`[BedSt87, Thm. 2.3]`): if `P_m` is separable with separating
uniformizer `t` and `w` is a local Frobenius generator at `P`, then
`2 * δ(P) = 2 * p * δ(P_1) + (p - 1) * deg(P_m) * ord_{P_m}(d(w^{p^m}) / dt)`. -/
theorem two_mul_geomSingularityDegree_eq_of_isSeparable
    [Algebra.IsGeometricallyReduced K F] (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) {P : Place K F} {m : ℕ}
    (hsep : (P.restrictFrob p m).IsSeparable)
    {w : F} (hw : P.IsLocalFrobeniusGenerator p w)
    {t : frobeniusPullback K F p m} (ht : Transcendental K t)
    [Algebra.IsSeparable K⟮t⟯ (frobeniusPullback K F p m)]
    (ht_ord : (P.restrictFrob p m).ord t = 1) :
    2 * (P.geomSingularityDegree : ℤ) =
      2 * (p : ℤ) * ((P.restrictFrob p 1).geomSingularityDegree : ℤ) +
        ((p : ℤ) - 1) * ((P.restrictFrob p m).degree : ℤ) *
          (P.restrictFrob p m).ord
            (derivativeOfSeparating ht ⟨w ^ p ^ m, pow_mem_frobeniusPullback K F p m w⟩) := by
  induction m generalizing F P w with
  | zero =>
    -- Base case `m = 0`: `P` and `P₁` are separable (`δ = 0`), and `ord_P(dw/dt) = 0`.
    let e0 := frobeniusPullbackZeroEquiv (K := K) (F := F) p
    have hmap0 := map_restrictFrob_zero p P
    have hsep0 : P.IsSeparable := by
      rw [P.isSeparable_iff]
      have _ : Algebra.IsSeparable K (P.restrictFrob p 0).ResidueField :=
        ((P.restrictFrob p 0).isSeparable_iff).mp hsep
      have heq := residueFieldEquivMap e0 (P.restrictFrob p 0)
      rw [hmap0] at heq
      exact AlgEquiv.Algebra.isSeparable heq
    have _ : IsScalarTower K (P.restrictFrob p 1).ResidueField P.ResidueField :=
      isScalarTower_residueField_restrictFrob_one p P
    have _ : Algebra.IsSeparable K P.ResidueField := (P.isSeparable_iff).mp hsep0
    have hsep1 : (P.restrictFrob p 1).IsSeparable :=
      ((P.restrictFrob p 1).isSeparable_iff).mpr
        (Algebra.isSeparable_tower_bot_of_isSeparable K
          (P.restrictFrob p 1).ResidueField P.ResidueField)
    have hδ0 := geomSingularityDegree_eq_zero_of_isSeparable hF hex P hsep0
    have hδ1 := geomSingularityDegree_eq_zero_of_isSeparable
      (isFunctionField_frobeniusPullback p hF 1) (isIntegrallyClosedIn_frobeniusPullback p hex 1)
      (P.restrictFrob p 1) hsep1
    have htr0 : Transcendental K (e0 t) := transcendental_algEquiv e0 ht
    have _ : Algebra.IsSeparable K⟮e0 t⟯ F := isSeparable_adjoin_algEquiv e0 t
    have hord_t0 : P.ord (e0 t) = 1 := by
      have := (P.restrictFrob p 0).ord_map_apply e0 t
      rwa [hmap0, ht_ord] at this
    have hord_d0 := ord_derivativeOfSeparating_eq_zero_of_isSeparable p hF hex hsep0 hw htr0 hord_t0
    let w0 : frobeniusPullback K F p 0 := ⟨w ^ p ^ 0, pow_mem_frobeniusPullback K F p 0 w⟩
    have hw0 : e0 w0 = w := by change w ^ p ^ 0 = w; rw [pow_zero, pow_one]
    have hdeq : e0 (derivativeOfSeparating ht w0) = derivativeOfSeparating htr0 w := by
      rw [← hw0]; exact (derivativeOfSeparating_algEquiv e0 ht htr0 w0).symm
    have hord_m : (P.restrictFrob p 0).ord (derivativeOfSeparating ht w0) = 0 := by
      have := (P.restrictFrob p 0).ord_map_apply e0 (derivativeOfSeparating ht w0)
      rw [hmap0, hdeq, hord_d0] at this; exact this.symm
    rw [hδ0, hδ1, hord_m]; simp
  | succ m ih =>
    -- Step 1: Transport `t` across `(F₁)_m ≃ F_{m+1}` and apply the induction hypothesis to `P₁`.
    let F₁ := frobeniusPullback K F p 1
    let P₁ := P.restrictFrob p 1
    have hF₁ := isFunctionField_frobeniusPullback p hF 1
    have hex₁ := isIntegrallyClosedIn_frobeniusPullback p hex 1
    obtain ⟨w₁, hw₁⟩ := exists_isLocalFrobeniusGenerator p hF₁ P₁
    let e := frobeniusPullbackSuccAddEquiv (K := K) (F := F) p m
    have hmap := map_restrictFrob_succ_add p P m
    let t' : frobeniusPullback K F₁ p m := e.symm t
    have ht' : Transcendental K t' := transcendental_algEquiv e.symm ht
    have _ : Algebra.IsSeparable K⟮t'⟯ (frobeniusPullback K F₁ p m) :=
      isSeparable_adjoin_algEquiv e.symm t
    have ht'_ord : (P₁.restrictFrob p m).ord t' = 1 := by
      have h := (P₁.restrictFrob p m).ord_map_apply e t'
      rw [e.apply_symm_apply, hmap, ht_ord] at h
      exact h.symm
    have hsep' : (P₁.restrictFrob p m).IsSeparable := by
      rw [Place.isSeparable_iff]
      have _ : Algebra.IsSeparable K (P.restrictFrob p (m + 1)).ResidueField :=
        ((P.restrictFrob p (m + 1)).isSeparable_iff).mp hsep
      have heq := residueFieldEquivMap e (P₁.restrictFrob p m)
      rw [hmap] at heq
      exact AlgEquiv.Algebra.isSeparable heq.symm
    have hih := ih hF₁ hex₁ hsep' hw₁ ht' ht'_ord
    -- Step 2: Combine Stöhr's local recurrence with the shift identity `δ(P) = Δ(P) + δ(P₁)`.
    have hδ_z : (P.geomSingularityDegree : ℤ) =
        (P.frobSingularityDegree p : ℤ) + (P₁.geomSingularityDegree : ℤ) := by
      exact_mod_cast geomSingularityDegree_eq_frobSingularityDegree_add p hF hex P
    have hδ₁_z : (P₁.geomSingularityDegree : ℤ) =
        (P₁.frobSingularityDegree p : ℤ) + ((P₁.restrictFrob p 1).geomSingularityDegree : ℤ) := by
      exact_mod_cast geomSingularityDegree_eq_frobSingularityDegree_add p hF₁ hex₁ P₁
    have hrec := two_mul_frobSingularityDegree_eq p hF hex hw hw₁
    let wp : F₁ := ⟨w ^ p, pow_mem_frobeniusPullback_one p w⟩
    let c : F₁ := frobeniusDerivation p hF₁ hw₁.notMem wp
    have hwp_not : wp ∉ frobeniusPullback K F₁ p 1 :=
      pow_notMem_frobeniusPullback_one_one p hF hw.notMem
    have hdeg_c := deg_mul_ord_eq_restrictFrob_deg_mul_ord_pow p hF₁ P₁ m c
    have hdeg_m : (P₁.restrictFrob p m).degree = (P.restrictFrob p (m + 1)).degree := by
      rw [← (P₁.restrictFrob p m).degree_map e, hmap]
    -- Step 3: Pull `c` back to `(F₁)_m`, apply iterated Frobenius equivariance and the chain rule.
    let E₁ := frobeniusPullback K F₁ p m
    let u₁ : E₁ := ⟨w₁ ^ p ^ m, pow_mem_frobeniusPullback K F₁ p m w₁⟩
    let z₁ : E₁ := ⟨wp ^ p ^ m, pow_mem_frobeniusPullback K F₁ p m wp⟩
    have hu₁_not : u₁ ∉ frobeniusPullback K E₁ p 1 :=
      pow_notMem_frobeniusPullback_iter_one p hF₁ m hw₁.notMem
    have hz₁_not : z₁ ∉ frobeniusPullback K E₁ p 1 :=
      pow_notMem_frobeniusPullback_iter_one p hF₁ m hwp_not
    have hDu₁_z₁ := coe_frobeniusDerivation_pow_iter p hF₁ m hw₁.notMem hu₁_not wp
    have hc_pow : (⟨c ^ p ^ m, pow_mem_frobeniusPullback K F₁ p m c⟩ : E₁) =
        frobeniusDerivation p (isFunctionField_frobeniusPullback p hF₁ m) hu₁_not z₁ :=
      Subtype.ext hDu₁_z₁.symm
    have hchain_z := frobeniusDerivation_apply_eq_mul_derivativeOfSeparating p
      (isFunctionField_frobeniusPullback p hF₁ m) hu₁_not ht' z₁
    have hchain_u := frobeniusDerivation_apply_eq_mul_derivativeOfSeparating p
      (isFunctionField_frobeniusPullback p hF₁ m) hu₁_not ht' u₁
    rw [frobeniusDerivation_self] at hchain_u
    have hprod_der :
        frobeniusDerivation p (isFunctionField_frobeniusPullback p hF₁ m) hu₁_not z₁ *
          derivativeOfSeparating ht' u₁ = derivativeOfSeparating ht' z₁ := by
      rw [hchain_z, mul_right_comm, ← hchain_u, one_mul]
    have hD_ne :
        frobeniusDerivation p (isFunctionField_frobeniusPullback p hF₁ m) hu₁_not z₁ ≠ 0 :=
      frobeniusDerivation_ne_zero p (isFunctionField_frobeniusPullback p hF₁ m) hu₁_not hz₁_not
    have hdu_ne : derivativeOfSeparating ht' u₁ ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hchain_u; exact one_ne_zero hchain_u
    have hord_sum : (P₁.restrictFrob p m).ord
        ⟨c ^ p ^ m, pow_mem_frobeniusPullback K F₁ p m c⟩ +
        (P₁.restrictFrob p m).ord (derivativeOfSeparating ht' u₁) =
        (P₁.restrictFrob p m).ord (derivativeOfSeparating ht' z₁) := by
      rw [hc_pow, ← (P₁.restrictFrob p m).ord_mul hD_ne hdu_ne, hprod_der]
    -- Step 4: Transport the combined differential order across `e : (F₁)_m ≃ F_{m+1}` and conclude.
    let z₂ : frobeniusPullback K F p (m + 1) :=
      ⟨w ^ p ^ (m + 1), pow_mem_frobeniusPullback K F p (m + 1) w⟩
    have hz₁_e : e z₁ = z₂ := frobeniusPullbackSuccAddEquiv_pow p m w
    have hord_tr : (P₁.restrictFrob p m).ord (derivativeOfSeparating ht' z₁) =
        (P.restrictFrob p (m + 1)).ord (derivativeOfSeparating ht z₂) := by
      have hde := derivativeOfSeparating_algEquiv e.symm ht ht' z₂
      have hde' : e (derivativeOfSeparating ht' z₁) = derivativeOfSeparating ht z₂ := by
        have h1 : e.symm z₂ = z₁ := by rw [← hz₁_e, e.symm_apply_apply]
        rw [h1] at hde
        exact (congrArg e hde).trans (e.apply_symm_apply _)
      have hmap_ord := (P₁.restrictFrob p m).ord_map_apply e (derivativeOfSeparating ht' z₁)
      rw [hmap, hde'] at hmap_ord
      exact hmap_ord.symm
    have hih' : 2 * (P₁.geomSingularityDegree : ℤ) -
          2 * (p : ℤ) * ((P₁.restrictFrob p 1).geomSingularityDegree : ℤ) =
        ((p : ℤ) - 1) * ((P₁.restrictFrob p m).degree : ℤ) *
          (P₁.restrictFrob p m).ord (derivativeOfSeparating ht' u₁) := by
      rw [hih]; ring
    calc 2 * (P.geomSingularityDegree : ℤ)
        = 2 * (P.frobSingularityDegree p : ℤ) + 2 * (P₁.geomSingularityDegree : ℤ) := by
            rw [hδ_z]; ring
      _ = 2 * (p : ℤ) * ((P₁.geomSingularityDegree : ℤ) -
            ((P₁.restrictFrob p 1).geomSingularityDegree : ℤ)) +
          ((p : ℤ) - 1) * ((P₁.degree : ℤ) * P₁.ord c) + 2 * (P₁.geomSingularityDegree : ℤ) := by
            rw [hrec, hδ₁_z]; ring
      _ = 2 * (p : ℤ) * (P₁.geomSingularityDegree : ℤ) +
          (2 * (P₁.geomSingularityDegree : ℤ) -
            2 * (p : ℤ) * ((P₁.restrictFrob p 1).geomSingularityDegree : ℤ)) +
          ((p : ℤ) - 1) * ((P₁.degree : ℤ) * P₁.ord c) := by ring
      _ = 2 * (p : ℤ) * (P₁.geomSingularityDegree : ℤ) +
          ((p : ℤ) - 1) * ((P₁.restrictFrob p m).degree : ℤ) *
            ((P₁.restrictFrob p m).ord ⟨c ^ p ^ m, pow_mem_frobeniusPullback K F₁ p m c⟩ +
              (P₁.restrictFrob p m).ord (derivativeOfSeparating ht' u₁)) := by
            rw [hih', hdeg_c]; ring
      _ = 2 * (p : ℤ) * ((P.restrictFrob p 1).geomSingularityDegree : ℤ) +
          ((p : ℤ) - 1) * ((P.restrictFrob p (m + 1)).degree : ℤ) *
            (P.restrictFrob p (m + 1)).ord (derivativeOfSeparating ht z₂) := by
            rw [hord_sum, hord_tr, hdeg_m]

end BedoyaStohrRecurrence

/-! ### 2. Characteristic-2 rational-prime specialization -/

section CharTwo

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [CharP K 2] [CharP F 2]

/-- **Characteristic-`2` Bedoya–Stöhr formula**: when `P_m` is rational (`deg(P_m) = 1`) with
separating uniformizer `t` and `w` is a local Frobenius generator at `P`,
`2 * δ(P) = 4 * δ(P_1) + ord_{P_m}(d(w^{2^m}) / dt)`. -/
theorem geomSingularityDegree_charTwo_eq [Algebra.IsGeometricallyReduced K F]
    (hF : IsFunctionField K F) (hex : IsIntegrallyClosedIn K F) {P : Place K F} {m : ℕ}
    (hdeg : (P.restrictFrob 2 m).degree = 1) {w : F} (hw : P.IsLocalFrobeniusGenerator 2 w)
    {t : frobeniusPullback K F 2 m} (ht : Transcendental K t)
    [Algebra.IsSeparable K⟮t⟯ (frobeniusPullback K F 2 m)]
    (ht_ord : (P.restrictFrob 2 m).ord t = 1) :
    2 * (P.geomSingularityDegree : ℤ) =
      4 * ((P.restrictFrob 2 1).geomSingularityDegree : ℤ) +
        (P.restrictFrob 2 m).ord
          (derivativeOfSeparating ht ⟨w ^ 2 ^ m, pow_mem_frobeniusPullback K F 2 m w⟩) := by
  have _ : Algebra.IsSeparable K (P.restrictFrob 2 m).ResidueField :=
    (P.restrictFrob 2 m).isSeparable_residueField_of_degree_eq_one hdeg
  have hsep : (P.restrictFrob 2 m).IsSeparable :=
    ((P.restrictFrob 2 m).isSeparable_iff).mpr inferInstance
  have hrec := two_mul_geomSingularityDegree_eq_of_isSeparable 2 hF hex hsep hw ht ht_ord
  rw [hdeg] at hrec; norm_num at hrec ⊢; exact hrec

end CharTwo

end TauCeti.Place
