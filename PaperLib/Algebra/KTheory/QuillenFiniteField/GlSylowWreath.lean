/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlBlockWreath
public import PaperLib.GroupTheory.WreathProduct.SylowSymmetric
public import PaperLib.RepresentationTheory.Homological.CupProduct.Ring

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction

/-!
# Digit-Product Sylow Block-Wreath Subgroups and All-Rank Detection

Building on `GlBlockWreath` and `SylowSymmetric`, this module packages the base-`ℓ` digit-product
iterated wreath group `SylowBlockWreath H₀ ℓ m` attached to any finite base matrix group
`H₀ →* GL (Fin d) R` carrying a central `ℓ`-th root of unity scalar subgroup:

1. **Cardinality & Faithfulness**:
   - `card_iterBlockWreath`, `card_sylowBlockWreath`:
     `|SylowBlockWreath H₀ ℓ m| = |H₀|^m * ℓ^{v_ℓ(m!)}`.
   - `iterBlockWreathMatHom_injective`, `sylowBlockWreathMatHom_injective`: injectivity of the
     block-matrix embedding into `GL (Fin (m * d)) R` whenever `ι₀ : H₀ →* GL (Fin d) R` is
     injective.
2. **All-Rank Block-Wreath Detection (`sylowBlockWreath_detection`)**:
   For ANY commuting embeddings `emb : GL (Fin (m * d)) R →* Γ` and `embRem : E_rem →* Γ`, any
   class in `CohomologyRing (ZMod ℓ) Γ` whose restriction to `(Fin m → H₀) × E_rem` vanishes
   automatically vanishes on `SylowBlockWreath H₀ ℓ m × E_rem`.
3. **Coprime-Index Restriction Injectivity (`cohomologyRingMap_subtype_injective_of_coprime`)**:
   If `P ≤ Γ` has `[Γ : P]` coprime to `ℓ`, then `res_P^Γ` is injective on
   `CohomologyRing (ZMod ℓ)`. Together with `sylowBlockWreath_detection`, this yields all-rank
   torus/block detection across all three regimes of Quillen (1972).

## References

* D. Quillen, *On the cohomology and $K$-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, §§4–7.
* M. Nakaoka, *Homology of the infinite symmetric group*, Ann. of Math. (2) **73** (1961),
  229–257.
-/

public noncomputable section

open CategoryTheory TauCeti.PermutationWreathProduct PaperLib.PermutationWreathProduct
open scoped BigOperators

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

/-! ### 1. Coprime-Index Restriction Injectivity and Cardinality of `iterBlockWreath` -/

section CoprimeAndCard

/-- **Coprime-Index Subgroup Detection on `CohomologyRing (ZMod ℓ)`**:
for any finite group `Γ`, prime `ℓ`, and subgroup `P ≤ Γ` with `Nat.Coprime P.index ℓ`, the
restriction algebra homomorphism `CohomologyRing (ZMod ℓ) Γ →ₐ CohomologyRing (ZMod ℓ) P` is
injective. -/
theorem cohomologyRingMap_subtype_injective_of_coprime {Γ : Type} [Group Γ] [Finite Γ]
    (ℓ : ℕ) [Fact ℓ.Prime] (P : Subgroup Γ) (hcop : Nat.Coprime P.index ℓ) :
    Function.Injective (groupCohomology.cohomologyRingMap (k := ZMod ℓ) P.subtype) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  ext n
  have hyn : groupCohomology.map P.subtype (𝟙 (Rep.trivial (ZMod ℓ) P (ZMod ℓ))) n (y n) = 0 := by
    have h := congrArg (fun z : groupCohomology.CohomologyRing (ZMod ℓ) P ↦ z n) hy
    have hmap : ∀ z : groupCohomology.CohomologyRing (ZMod ℓ) Γ,
        (groupCohomology.cohomologyRingMap (k := ZMod ℓ) P.subtype z) n =
          groupCohomology.map P.subtype (𝟙 (Rep.trivial (ZMod ℓ) P (ZMod ℓ))) n (z n) := by
      intro z
      refine DirectSum.induction_on z ?_ (fun d c ↦ ?_) (fun a b ha hb ↦ ?_)
      · rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero]
      · rw [groupCohomology.cohomologyRingMap_of]
        by_cases hdn : d = n
        · subst hdn; rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
        · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hdn),
            DirectSum.of_eq_of_ne _ _ _ (Ne.symm hdn), map_zero]
      · rw [map_add, DirectSum.add_apply, DirectSum.add_apply, map_add, ha, hb]
    rw [hmap] at h
    exact h
  have hcor := ConcreteCategory.congr_hom
    (TauCeti.groupCohomology.map_subtype_id_comp_corestriction P
      (Rep.trivial (ZMod ℓ) Γ (ZMod ℓ)) n) (y n)
  rw [ConcreteCategory.comp_apply,
    show groupCohomology.map P.subtype (𝟙 (Rep.res P.subtype (Rep.trivial (ZMod ℓ) Γ (ZMod ℓ)))) n
      (y n) = 0 from hyn, map_zero] at hcor
  have hu : (P.index : ZMod ℓ) ≠ 0 :=
    ((ZMod.isUnit_iff_coprime P.index ℓ).mpr hcop).ne_zero
  have hsmul : (P.index : ZMod ℓ) • y n = 0 := by
    simp only [ModuleCat.hom_nsmul, ModuleCat.hom_id, LinearMap.smul_apply,
      LinearMap.id_apply] at hcor
    rw [← Nat.cast_smul_eq_nsmul (ZMod ℓ)] at hcor
    exact hcor.symm
  exact (smul_eq_zero.mp hsmul).resolve_left hu

/-- **Coprime-Index Criterion from Exact `ℓ`-Adic Valuation**: if `P ≤ Γ` is a subgroup of a
finite group `Γ` with `Nat.card P = ℓ ^ multiplicity ℓ (Nat.card Γ)`, then
`Nat.Coprime P.index ℓ`. -/
theorem coprime_index_of_card_eq_prime_pow_padicValNat {Γ : Type} [Group Γ] [Finite Γ]
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (P : Subgroup Γ)
    (hcard : Nat.card P = ℓ ^ multiplicity ℓ (Nat.card Γ)) :
    Nat.Coprime P.index ℓ := by
  rw [Nat.coprime_comm, hℓ.out.coprime_iff_not_dvd]
  intro hdvd
  have hmul : Nat.card P * P.index = Nat.card Γ := Subgroup.card_mul_index P
  have hposG : 0 < Nat.card Γ := Nat.card_pos
  have hposI : 0 < P.index := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hmul; omega
  have hval := congrArg (multiplicity ℓ) hmul
  rw [hcard, Nat.multiplicity_mul (pow_ne_zero _ hℓ.out.ne_zero) hposI.ne',
    Nat.multiplicity_pow, Nat.multiplicity_self hℓ.out.one_lt, mul_one] at hval
  have hge1 : 1 ≤ multiplicity ℓ P.index := one_le_multiplicity_of_dvd hposI.ne' hdvd
  omega

/-- Exact cardinality of `iterBlockWreath H₀ ℓ s`:
`Nat.card (iterBlockWreath H₀ ℓ s) = Nat.card H₀ ^ (ℓ ^ s) * ℓ ^ (∑ k ∈ Finset.range s, ℓ ^ k)`. -/
theorem card_iterBlockWreath (H₀ : Type) [Group H₀] [Finite H₀] (ℓ : ℕ) [NeZero ℓ] :
    ∀ s : ℕ,
      Nat.card (iterBlockWreath H₀ ℓ s) =
        Nat.card H₀ ^ (ℓ ^ s) * ℓ ^ (∑ k ∈ Finset.range s, ℓ ^ k)
  | 0 => by simp [iterBlockWreath_zero]
  | s + 1 => by
    have hcard : Nat.card (iterBlockWreath H₀ ℓ (s + 1)) =
        Nat.card (iterBlockWreath H₀ ℓ s) ^ ℓ * ℓ := by
      let e : iterBlockWreath H₀ ℓ (s + 1) ≃ (ZMod ℓ → iterBlockWreath H₀ ℓ s) × CyclicGrp ℓ :=
        { toFun := fun w ↦ (w.left, w.right)
          invFun := fun p ↦ ⟨p.1, p.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr e, Nat.card_prod, Nat.card_fun, Nat.card_zmod,
        Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    have hsum : (∑ k ∈ Finset.range s, ℓ ^ k) * ℓ + 1 = ∑ k ∈ Finset.range (s + 1), ℓ ^ k := by
      rw [Finset.sum_range_succ' _ s, Finset.sum_mul]
      simp only [pow_succ, pow_zero]
    rw [hcard, card_iterBlockWreath H₀ ℓ s, mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_succ,
      ← pow_succ, hsum]

theorem cyclicWreathMatHom_injective {R : Type*} [CommRing R] [Nontrivial R]
    {H : Type} [Group H] (ℓ d : ℕ) [NeZero ℓ] (hd : 0 < d)
    {ι : H →* Matrix.GeneralLinearGroup (Fin d) R} (hι : Function.Injective ι) :
    Function.Injective (cyclicWreathMatHom ℓ d ι) := by
  intro w₁ w₂ heq
  have hval : (cyclicWreathMatHom ℓ d ι w₁).1 = (cyclicWreathMatHom ℓ d ι w₂).1 :=
    congrArg Units.val heq
  have hright : w₁.right = w₂.right := by
    by_contra hne
    have hadd : Multiplicative.toAdd w₁.right ≠ Multiplicative.toAdd w₂.right := fun h ↦
      hne (Multiplicative.toAdd.injective h)
    let a := Multiplicative.toAdd w₁.right
    have hnz : ∃ i j : Fin d, (ι (w₁.left a)).1 i j ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : (ι (w₁.left a)).1 = 0 := Matrix.ext hall
      have h1 : (1 : Matrix (Fin d) (Fin d) R) = 0 := by
        have hm := congrArg Units.val (mul_inv_cancel (ι (w₁.left a)))
        rw [Units.val_mul, h0, Matrix.zero_mul, Units.val_one] at hm
        exact hm.symm
      have h00 := congrArg (fun M : Matrix (Fin d) (Fin d) R ↦ M ⟨0, hd⟩ ⟨0, hd⟩) h1
      simp only [Matrix.one_apply, ↓reduceIte, Matrix.zero_apply] at h00
      exact one_ne_zero h00
    rcases hnz with ⟨i, j, hij⟩
    have hent := congrArg (fun M : Matrix (ZMod ℓ × Fin d) _ R ↦ M (a, i) (0, j)) hval
    rw [cyclicWreathMatHom_val_apply, cyclicWreathMatHom_val_apply,
      zero_add, zero_add, ite_eq_left rfl, ite_eq_right hadd] at hent
    exact hij hent
  refine SemidirectProduct.ext (funext fun a ↦ hι (Units.ext (Matrix.ext fun i j ↦ ?_))) hright
  have hent := congrArg
    (fun M : Matrix (ZMod ℓ × Fin d) _ R ↦ M (a, i) (a - Multiplicative.toAdd w₁.right, j)) hval
  rw [cyclicWreathMatHom_val_apply, cyclicWreathMatHom_val_apply,
    hright, sub_add_cancel, ite_eq_left rfl, ite_eq_left rfl] at hent
  exact hent

theorem iterBlockWreathMatHom_injective {R : Type*} [CommRing R] [Nontrivial R]
    {H₀ : Type} [Group H₀] (ℓ d : ℕ) [NeZero ℓ] (hd : 0 < d)
    {ι₀ : H₀ →* Matrix.GeneralLinearGroup (Fin d) R} (hι₀ : Function.Injective ι₀) :
    ∀ s : ℕ, Function.Injective (iterBlockWreathMatHom ℓ d ι₀ s)
  | 0 => fun _ _ h ↦ by
      rw [iterBlockWreathMatHom_zero, iterBlockWreathMatHom_zero] at h
      exact hι₀ ((glCongr (finCongr (one_mul d).symm)).injective h)
  | s + 1 => fun _ _ h ↦ by
      rw [iterBlockWreathMatHom_succ, iterBlockWreathMatHom_succ] at h
      exact cyclicWreathMatHom_injective ℓ (ℓ ^ s * d)
        (Nat.mul_pos (Nat.pow_pos (NeZero.pos ℓ)) hd)
        (iterBlockWreathMatHom_injective ℓ d hd hι₀ s)
        ((glCongr (blockStepEquiv ℓ d s)).injective h)

end CoprimeAndCard

/-! ### 2. Digit-Product `SylowBlockWreath`, Matrix Embedding, and All-Rank Detection -/

section DigitProductSylow

/-- Block index type for the base-`ℓ` digit decomposition of `m`: a pair `(r, i)` where `r` is the
digit position (block size `ℓ ^ r.1`) and `i < (Nat.digits ℓ m)[r.1]`. -/
abbrev DigitBlockIdx (ℓ m : ℕ) : Type :=
  Σ r : Fin (Nat.digits ℓ m).length, Fin (Nat.digits ℓ m)[r.1]

/-- Base-`ℓ` digit-product Sylow block-wreath group `∏_{(r, i)} iterBlockWreath H₀ ℓ r.1`. -/
abbrev SylowBlockWreath (H₀ : Type) [Group H₀] (ℓ : ℕ) [NeZero ℓ] (m : ℕ) : Type :=
  ∀ b : DigitBlockIdx ℓ m, iterBlockWreath H₀ ℓ b.1.1

/-- Canonical bijection `(Σ b : DigitBlockIdx ℓ m, Fin (ℓ ^ b.1.1 * d)) ≃ Fin (m * d)`. -/
def digitBlockMatEquiv (ℓ m d : ℕ) :
    (Σ b : DigitBlockIdx ℓ m, Fin (ℓ ^ b.1.1 * d)) ≃ Fin (m * d) where
  toFun x :=
    let p := finProdFinEquiv.symm x.2
    finProdFinEquiv (digitsBlockEquiv ℓ m ⟨x.1.1, x.1.2, p.1⟩, p.2)
  invFun y :=
    let p := finProdFinEquiv.symm y
    let q := (digitsBlockEquiv ℓ m).symm p.1
    ⟨⟨q.1, q.2.1⟩, finProdFinEquiv (q.2.2, p.2)⟩
  left_inv x := by
    rcases x with ⟨⟨r, i⟩, z⟩
    dsimp only
    rw [finProdFinEquiv.symm_apply_apply]
    have hq : (digitsBlockEquiv ℓ m).symm
        (digitsBlockEquiv ℓ m ⟨r, i, (finProdFinEquiv.symm z).1⟩) =
        ⟨r, i, (finProdFinEquiv.symm z).1⟩ := (digitsBlockEquiv ℓ m).symm_apply_apply _
    rw [hq]
    exact Sigma.ext rfl (heq_of_eq (finProdFinEquiv.apply_symm_apply z))
  right_inv y := by
    dsimp only
    rw [finProdFinEquiv.symm_apply_apply]
    have hq : digitsBlockEquiv ℓ m ⟨((digitsBlockEquiv ℓ m).symm (finProdFinEquiv.symm y).1).1,
        ((digitsBlockEquiv ℓ m).symm (finProdFinEquiv.symm y).1).2.1,
        ((digitsBlockEquiv ℓ m).symm (finProdFinEquiv.symm y).1).2.2⟩ =
        (finProdFinEquiv.symm y).1 := (digitsBlockEquiv ℓ m).apply_symm_apply _
    rw [hq, finProdFinEquiv.apply_symm_apply]

private lemma sum_digits_mul_geom_eq_multiplicity_factorial (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (d : ℕ) :
    ∑ r : Fin (Nat.digits ℓ d).length,
      (Nat.digits ℓ d)[r.1] * ((ℓ ^ r.1 - 1) / (ℓ - 1)) = multiplicity ℓ d.factorial := by
  have hℓ2 : 2 ≤ ℓ := hℓ.out.two_le
  have hpos : 0 < ℓ - 1 := Nat.sub_pos_of_lt hℓ2
  apply Nat.eq_of_mul_eq_mul_left hpos
  rw [hℓ.out.sub_one_mul_multiplicity_factorial, Finset.mul_sum]
  have hterm : ∀ r : Fin (Nat.digits ℓ d).length,
      (ℓ - 1) * ((Nat.digits ℓ d)[r.1] * ((ℓ ^ r.1 - 1) / (ℓ - 1))) =
        (Nat.digits ℓ d)[r.1] * (ℓ ^ r.1 - 1) := fun r ↦ by
    have hdvd : ∀ k : ℕ, ℓ - 1 ∣ ℓ ^ k - 1 := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rcases ih with ⟨t, ht⟩
        refine ⟨ℓ * t + 1, ?_⟩
        have h1 : 1 ≤ ℓ ^ k := Nat.one_le_pow k ℓ (by omega)
        have h2 : ℓ ^ (k + 1) - 1 = ℓ * (ℓ ^ k - 1) + (ℓ - 1) := by
          rw [pow_succ']
          zify [h1, show 1 ≤ ℓ by omega, show 1 ≤ ℓ * ℓ ^ k by nlinarith]
          ring
        rw [h2, ht]; ring
    rw [mul_left_comm, Nat.mul_div_cancel' (hdvd r.1)]
  rw [Finset.sum_congr rfl fun r _ ↦ hterm r]
  have hsum_d :
      ∑ r : Fin (Nat.digits ℓ d).length, (Nat.digits ℓ d)[r.1] = (Nat.digits ℓ d).sum := by
    rw [← List.sum_ofFn (f := fun r : Fin (Nat.digits ℓ d).length ↦ (Nat.digits ℓ d)[r.1])]
    congr 1
    exact List.ofFn_getElem
  have hadd : (∑ r : Fin (Nat.digits ℓ d).length, (Nat.digits ℓ d)[r.1] * (ℓ ^ r.1 - 1)) +
      (Nat.digits ℓ d).sum = d := by
    rw [← hsum_d, ← Finset.sum_add_distrib]
    have h1 : ∀ r : Fin (Nat.digits ℓ d).length,
        (Nat.digits ℓ d)[r.1] * (ℓ ^ r.1 - 1) + (Nat.digits ℓ d)[r.1] =
          (Nat.digits ℓ d)[r.1] * ℓ ^ r.1 := fun r ↦ by
      have hp : 1 ≤ ℓ ^ r.1 := Nat.one_le_pow r.1 ℓ (by omega)
      calc (Nat.digits ℓ d)[r.1] * (ℓ ^ r.1 - 1) + (Nat.digits ℓ d)[r.1]
          = (Nat.digits ℓ d)[r.1] * (ℓ ^ r.1 - 1 + 1) := by ring
        _ = (Nat.digits ℓ d)[r.1] * ℓ ^ r.1 := by rw [Nat.sub_add_cancel hp]
    rw [Finset.sum_congr rfl fun r _ ↦ h1 r]
    exact sum_digits_mul_pow_eq ℓ d
  omega

/-- Exact cardinality of `SylowBlockWreath H₀ ℓ m`:
`|H₀|^m * ℓ^{multiplicity ℓ m!}` for any prime `ℓ`. -/
theorem card_sylowBlockWreath (H₀ : Type) [Group H₀] [Finite H₀] (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    (m : ℕ) :
    Nat.card (SylowBlockWreath H₀ ℓ m) =
      Nat.card H₀ ^ m * ℓ ^ multiplicity ℓ m.factorial := by
  have _ : Fintype H₀ := Fintype.ofFinite H₀
  have _ : ∀ s, Fintype (iterBlockWreath H₀ ℓ s) := fun s ↦ Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_pi]
  have hfac : ∀ b : DigitBlockIdx ℓ m,
      Fintype.card (iterBlockWreath H₀ ℓ b.1.1) =
        Nat.card H₀ ^ (ℓ ^ b.1.1) * ℓ ^ ((ℓ ^ b.1.1 - 1) / (ℓ - 1)) := fun b ↦ by
    rw [← Nat.card_eq_fintype_card, card_iterBlockWreath H₀ ℓ b.1.1,
      geom_sum_eq_pow_sub_one_div hℓ.out.two_le b.1.1]
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have h1 : (∑ b : DigitBlockIdx ℓ m, ℓ ^ b.1.1) = m := by
    rw [Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact sum_digits_mul_pow_eq ℓ m
  have h2 : (∑ b : DigitBlockIdx ℓ m, (ℓ ^ b.1.1 - 1) / (ℓ - 1)) = multiplicity ℓ m.factorial := by
    rw [Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact sum_digits_mul_geom_eq_multiplicity_factorial ℓ m
  rw [h1, h2]

/-- Block-diagonal matrix embedding of a single digit block `b : DigitBlockIdx ℓ m` into
`GL (Fin (m * d)) R`. -/
def digitBlockSingleMatHom {R : Type*} [CommRing R] (ℓ m d : ℕ) (b : DigitBlockIdx ℓ m) :
    Matrix.GeneralLinearGroup (Fin (ℓ ^ b.1.1 * d)) R →*
      Matrix.GeneralLinearGroup (Fin (m * d)) R :=
  (glCongr (digitBlockMatEquiv ℓ m d)).toMonoidHom.comp
    { toFun := fun M ↦
        { val := Matrix.of fun p q ↦ if h : p.1 = q.1 then
            if hp : p.1 = b then M.1 (hp ▸ p.2) ((h.symm.trans hp) ▸ q.2)
            else if h ▸ p.2 = q.2 then 1 else 0
            else 0
          inv := Matrix.of fun p q ↦ if h : p.1 = q.1 then
            if hp : p.1 = b then M⁻¹.1 (hp ▸ p.2) ((h.symm.trans hp) ▸ q.2)
            else if h ▸ p.2 = q.2 then 1 else 0
            else 0
          val_inv := by
            ext ⟨b₁, i⟩ ⟨b₂, j⟩
            rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sigma, Finset.sum_eq_single b₁]
            · by_cases h12 : b₁ = b₂
              · subst h12
                by_cases hb1 : b₁ = b
                · subst hb1
                  simp only [Matrix.of_apply, ↓reduceDIte, Sigma.mk.injEq, heq_eq_eq, true_and]
                  have hm := congrArg (fun X : Matrix _ _ R ↦ X i j)
                    (congrArg Units.val (mul_inv_cancel M))
                  rw [Units.val_mul, Units.val_one] at hm
                  simpa [Matrix.mul_apply, Matrix.one_apply] using hm
                · simp only [Matrix.of_apply, ↓reduceDIte, hb1, Sigma.mk.injEq, heq_eq_eq, true_and]
                  rw [Finset.sum_eq_single i]
                  · simp
                  · intro k _ hki; simp [Ne.symm hki]
                  · intro h; exact absurd (Finset.mem_univ i) h
              · rw [ite_eq_right (fun h ↦ h12 (congrArg Sigma.fst h))]
                exact Finset.sum_eq_zero fun k _ ↦ by simp [Matrix.of_apply, h12]
            · intro b₃ _ hb₃
              exact Finset.sum_eq_zero fun k _ ↦ by simp [Matrix.of_apply, Ne.symm hb₃]
            · intro h; exact absurd (Finset.mem_univ _) h
          inv_val := by
            ext ⟨b₁, i⟩ ⟨b₂, j⟩
            rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sigma, Finset.sum_eq_single b₁]
            · by_cases h12 : b₁ = b₂
              · subst h12
                by_cases hb1 : b₁ = b
                · subst hb1
                  simp only [Matrix.of_apply, ↓reduceDIte, Sigma.mk.injEq, heq_eq_eq, true_and]
                  have hm := congrArg (fun X : Matrix _ _ R ↦ X i j)
                    (congrArg Units.val (inv_mul_cancel M))
                  rw [Units.val_mul, Units.val_one] at hm
                  simpa [Matrix.mul_apply, Matrix.one_apply] using hm
                · simp only [Matrix.of_apply, ↓reduceDIte, hb1, Sigma.mk.injEq, heq_eq_eq, true_and]
                  rw [Finset.sum_eq_single i]
                  · simp
                  · intro k _ hki; simp [Ne.symm hki]
                  · intro h; exact absurd (Finset.mem_univ i) h
              · rw [ite_eq_right (fun h ↦ h12 (congrArg Sigma.fst h))]
                exact Finset.sum_eq_zero fun k _ ↦ by simp [Matrix.of_apply, h12]
            · intro b₃ _ hb₃
              exact Finset.sum_eq_zero fun k _ ↦ by simp [Matrix.of_apply, Ne.symm hb₃]
            · intro h; exact absurd (Finset.mem_univ _) h }
      map_one' := by
        apply Units.ext; ext ⟨b₁, i⟩ ⟨b₂, j⟩
        simp only [Units.val_one, Matrix.of_apply, Matrix.one_apply]
        by_cases h12 : b₁ = b₂
        · subst h12; by_cases hb1 : b₁ = b
          · subst hb1; simp
          · simp [hb1]
        · simp [h12]
      map_mul' := fun M₁ M₂ ↦ by
        apply Units.ext; ext ⟨b₁, i⟩ ⟨b₂, j⟩
        let Idx := Σ b : DigitBlockIdx ℓ m, Fin (ℓ ^ b.1.1 * d)
        let A₁ : Matrix Idx Idx R :=
          Matrix.of fun p q ↦ if h : p.1 = q.1 then
            if hp : p.1 = b then M₁.1 (hp ▸ p.2) ((h.symm.trans hp) ▸ q.2)
            else if h ▸ p.2 = q.2 then 1 else 0 else 0
        let A₂ : Matrix Idx Idx R :=
          Matrix.of fun p q ↦ if h : p.1 = q.1 then
            if hp : p.1 = b then M₂.1 (hp ▸ p.2) ((h.symm.trans hp) ▸ q.2)
            else if h ▸ p.2 = q.2 then 1 else 0 else 0
        change (if h : b₁ = b₂ then
            if hp : b₁ = b then (M₁ * M₂).1 (hp ▸ i) ((h.symm.trans hp) ▸ j)
            else if h ▸ i = j then 1 else 0 else 0) = (A₁ * A₂) ⟨b₁, i⟩ ⟨b₂, j⟩
        rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single b₁]
        · by_cases h12 : b₁ = b₂
          · subst h12
            by_cases hb1 : b₁ = b
            · subst hb1; simp [A₁, A₂, Matrix.mul_apply]
            · simp only [A₁, A₂, Matrix.of_apply, ↓reduceDIte, hb1]
              rw [Finset.sum_eq_single i]
              · simp
              · intro k _ hki; simp [Ne.symm hki]
              · intro h; exact absurd (Finset.mem_univ i) h
          · simp only [A₁, A₂, Matrix.of_apply, h12, ↓reduceDIte]
            exact (Finset.sum_eq_zero fun k _ ↦ by simp).symm
        · intro b₃ _ hb₃
          exact Finset.sum_eq_zero fun k _ ↦ by simp [A₁, Matrix.of_apply, Ne.symm hb₃]
        · intro h; exact absurd (Finset.mem_univ _) h }

/-- Full block-diagonal matrix embedding
`sylowBlockWreathMatHom : SylowBlockWreath H₀ ℓ m →* GL (Fin (m * d)) R`. -/
def sylowBlockWreathMatHom {R : Type*} [CommRing R] {H₀ : Type} [Group H₀] (ℓ m d : ℕ) [NeZero ℓ]
    (ι₀ : H₀ →* Matrix.GeneralLinearGroup (Fin d) R) :
    SylowBlockWreath H₀ ℓ m →* Matrix.GeneralLinearGroup (Fin (m * d)) R :=
  (glCongr (digitBlockMatEquiv ℓ m d)).toMonoidHom.comp
    { toFun := fun w ↦
        { val := Matrix.of fun p q ↦ if h : p.1 = q.1 then
            (iterBlockWreathMatHom ℓ d ι₀ p.1.1.1 (w p.1)).1 p.2 (h.symm ▸ q.2) else 0
          inv := Matrix.of fun p q ↦ if h : p.1 = q.1 then
            (iterBlockWreathMatHom ℓ d ι₀ p.1.1.1 (w p.1))⁻¹.1 p.2 (h.symm ▸ q.2) else 0
          val_inv := by
            ext ⟨b₁, i⟩ ⟨b₂, j⟩
            rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sigma, Finset.sum_eq_single b₁]
            · by_cases h12 : b₁ = b₂
              · subst h12
                simp only [Matrix.of_apply, ↓reduceDIte, Sigma.mk.injEq, heq_eq_eq, true_and]
                have hm := congrArg (fun X : Matrix _ _ R ↦ X i j)
                  (congrArg Units.val (mul_inv_cancel (iterBlockWreathMatHom ℓ d ι₀ b₁.1.1 (w b₁))))
                rw [Units.val_mul, Units.val_one] at hm
                simpa [Matrix.mul_apply, Matrix.one_apply] using hm
              · rw [ite_eq_right (fun h ↦ h12 (congrArg Sigma.fst h))]
                exact Finset.sum_eq_zero fun k _ ↦ by simp [Matrix.of_apply, h12]
            · intro b₃ _ hb₃
              exact Finset.sum_eq_zero fun k _ ↦ by simp [Matrix.of_apply, Ne.symm hb₃]
            · intro h; exact absurd (Finset.mem_univ _) h
          inv_val := by
            ext ⟨b₁, i⟩ ⟨b₂, j⟩
            rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sigma, Finset.sum_eq_single b₁]
            · by_cases h12 : b₁ = b₂
              · subst h12
                simp only [Matrix.of_apply, ↓reduceDIte, Sigma.mk.injEq, heq_eq_eq, true_and]
                have hm := congrArg (fun X : Matrix _ _ R ↦ X i j)
                  (congrArg Units.val (inv_mul_cancel (iterBlockWreathMatHom ℓ d ι₀ b₁.1.1 (w b₁))))
                rw [Units.val_mul, Units.val_one] at hm
                simpa [Matrix.mul_apply, Matrix.one_apply] using hm
              · rw [ite_eq_right (fun h ↦ h12 (congrArg Sigma.fst h))]
                exact Finset.sum_eq_zero fun k _ ↦ by simp [Matrix.of_apply, h12]
            · intro b₃ _ hb₃
              exact Finset.sum_eq_zero fun k _ ↦ by simp [Matrix.of_apply, Ne.symm hb₃]
            · intro h; exact absurd (Finset.mem_univ _) h }
      map_one' := by
        apply Units.ext; ext ⟨b₁, i⟩ ⟨b₂, j⟩
        simp only [Units.val_one, Matrix.of_apply, Matrix.one_apply]
        by_cases h12 : b₁ = b₂
        · subst h12; simp [Matrix.one_apply]
        · simp [h12]
      map_mul' := fun w₁ w₂ ↦ by
        apply Units.ext; ext ⟨b₁, i⟩ ⟨b₂, j⟩
        rw [Units.val_mul, Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single b₁]
        · by_cases h12 : b₁ = b₂
          · subst h12; simp [Matrix.of_apply, Matrix.mul_apply]
          · simp only [Matrix.of_apply, h12, ↓reduceDIte]
            exact (Finset.sum_eq_zero fun k _ ↦ by simp).symm
        · intro b₃ _ hb₃; exact Finset.sum_eq_zero fun k _ ↦ by simp [Matrix.of_apply, Ne.symm hb₃]
        · intro h; exact absurd (Finset.mem_univ _) h }

@[simp]
theorem sylowBlockWreathMatHom_val_apply {R : Type*} [CommRing R] {H₀ : Type} [Group H₀]
    (ℓ m d : ℕ) [NeZero ℓ] (ι₀ : H₀ →* Matrix.GeneralLinearGroup (Fin d) R)
    (w : SylowBlockWreath H₀ ℓ m) (i j : Fin (m * d)) :
    let e := digitBlockMatEquiv ℓ m d
    (sylowBlockWreathMatHom ℓ m d ι₀ w).1 i j =
      if h : (e.symm i).1 = (e.symm j).1 then
        (iterBlockWreathMatHom ℓ d ι₀ (e.symm i).1.1.1 (w (e.symm i).1)).1
          (e.symm i).2 (h.symm ▸ (e.symm j).2)
      else 0 := by
  intro e
  exact glCongr_val_apply e _ i j

private lemma sylowBlockWreathMatHom_comm_single {R : Type*} [CommRing R] {H₀ : Type} [Group H₀]
    (ℓ m d : ℕ) [NeZero ℓ] (ι₀ : H₀ →* Matrix.GeneralLinearGroup (Fin d) R)
    (b₀ : DigitBlockIdx ℓ m) (w : SylowBlockWreath H₀ ℓ m)
    (M : Matrix.GeneralLinearGroup (Fin (ℓ ^ b₀.1.1 * d)) R) (hw0 : w b₀ = 1) :
    sylowBlockWreathMatHom ℓ m d ι₀ w * digitBlockSingleMatHom ℓ m d b₀ M =
      digitBlockSingleMatHom ℓ m d b₀ M * sylowBlockWreathMatHom ℓ m d ι₀ w := by
  dsimp only [sylowBlockWreathMatHom, digitBlockSingleMatHom, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom]
  rw [← map_mul, ← map_mul]
  congr 1
  apply Units.ext; ext ⟨b₁, i⟩ ⟨b₂, j⟩
  rw [Units.val_mul, Units.val_mul]
  dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
  conv_lhs => rw [Matrix.mul_apply, Fintype.sum_sigma]
  conv_rhs => rw [Matrix.mul_apply, Fintype.sum_sigma]
  rw [Finset.sum_eq_single b₁, Finset.sum_eq_single b₁]
  · by_cases h12 : b₁ = b₂
    · subst h12
      by_cases hb1 : b₁ = b₀
      · subst hb1
        simp only [Matrix.of_apply, ↓reduceDIte, hw0, map_one, Units.val_one]
        simp [Matrix.one_apply]
      · simp only [Matrix.of_apply, ↓reduceDIte, hb1]
        rw [Finset.sum_eq_single j, Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [Ne.symm hki]
        · intro h; exact absurd (Finset.mem_univ i) h
        · intro k _ hkj; simp [hkj]
        · intro h; exact absurd (Finset.mem_univ j) h
    · simp only [Matrix.of_apply, h12, ↓reduceDIte]
      rw [Finset.sum_eq_zero (fun k _ ↦ by simp), Finset.sum_eq_zero (fun k _ ↦ by simp)]
  · intro b₃ _ hb₃; exact Finset.sum_eq_zero fun k _ ↦ by simp [Matrix.of_apply, Ne.symm hb₃]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro b₃ _ hb₃; exact Finset.sum_eq_zero fun k _ ↦ by simp [Matrix.of_apply, Ne.symm hb₃]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sylowBlockWreathMatHom_eq_update_mul_single {R : Type*} [CommRing R] {H₀ : Type}
    [Group H₀] (ℓ m d : ℕ) [NeZero ℓ] (ι₀ : H₀ →* Matrix.GeneralLinearGroup (Fin d) R)
    (b₀ : DigitBlockIdx ℓ m) (w : SylowBlockWreath H₀ ℓ m) :
    sylowBlockWreathMatHom ℓ m d ι₀ w =
      sylowBlockWreathMatHom ℓ m d ι₀ (Function.update w b₀ 1) *
        digitBlockSingleMatHom ℓ m d b₀ (iterBlockWreathMatHom ℓ d ι₀ b₀.1.1 (w b₀)) := by
  dsimp only [sylowBlockWreathMatHom, digitBlockSingleMatHom, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom]
  rw [← map_mul]
  congr 1
  apply Units.ext; ext ⟨b₁, i⟩ ⟨b₂, j⟩
  rw [Units.val_mul]
  dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single b₁]
  · by_cases h12 : b₁ = b₂
    · subst h12
      by_cases hb1 : b₁ = b₀
      · subst hb1
        simp only [Matrix.of_apply, ↓reduceDIte, Function.update_self, map_one, Units.val_one]
        rw [← Matrix.mul_apply, Matrix.one_mul]
      · simp only [Matrix.of_apply, ↓reduceDIte, hb1, Function.update_of_ne hb1]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [hkj]
        · intro h; exact absurd (Finset.mem_univ j) h
    · simp only [Matrix.of_apply, h12, ↓reduceDIte]
      exact (Finset.sum_eq_zero fun k _ ↦ by simp).symm
  · intro b₃ _ hb₃; exact Finset.sum_eq_zero fun k _ ↦ by simp [Matrix.of_apply, Ne.symm hb₃]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem sylowBlockWreathMatHom_injective {R : Type*} [CommRing R] [Nontrivial R]
    {H₀ : Type} [Group H₀] (ℓ m d : ℕ) [NeZero ℓ] (hd : 0 < d)
    {ι₀ : H₀ →* Matrix.GeneralLinearGroup (Fin d) R} (hι₀ : Function.Injective ι₀) :
    Function.Injective (sylowBlockWreathMatHom ℓ m d ι₀) := by
  intro w₁ w₂ heq
  have h' := (glCongr (digitBlockMatEquiv ℓ m d)).injective heq
  have hval := congrArg Units.val h'
  funext b
  refine iterBlockWreathMatHom_injective ℓ d hd hι₀ b.1.1 (Units.ext (Matrix.ext fun i j ↦ ?_))
  have hent := congrArg (fun M : Matrix _ _ R ↦ M ⟨b, i⟩ ⟨b, j⟩) hval
  simpa using hent

/-- Base diagonal inclusion `(Fin m → H₀) →* SylowBlockWreath H₀ ℓ m`. -/
def sylowBlockWreathBaseIncl (H₀ : Type) [Group H₀] (ℓ : ℕ) [NeZero ℓ] (m : ℕ) :
    (Fin m → H₀) →* SylowBlockWreath H₀ ℓ m :=
  MonoidHom.pi fun b : DigitBlockIdx ℓ m ↦
    (iterBlockWreathBaseIncl H₀ ℓ b.1.1).comp
      (MonoidHom.pi fun j : Fin (ℓ ^ b.1.1) ↦
        Pi.evalMonoidHom (fun _ : Fin m ↦ H₀) (digitsBlockEquiv ℓ m ⟨b.1, b.2, j⟩))

@[simp]
theorem sylowBlockWreathBaseIncl_apply (H₀ : Type) [Group H₀] (ℓ : ℕ) [NeZero ℓ] (m : ℕ)
    (t : Fin m → H₀) (b : DigitBlockIdx ℓ m) :
    sylowBlockWreathBaseIncl H₀ ℓ m t b =
      iterBlockWreathBaseIncl H₀ ℓ b.1.1 (fun j ↦ t (digitsBlockEquiv ℓ m ⟨b.1, b.2, j⟩)) := by
  rfl

/-- Block-diagonal matrix embedding `(Fin m → H₀) →* GL (Fin (m * d)) R`, sending `t` to
`blockDiag(ι₀ (t 0), …, ι₀ (t (m - 1)))`. -/
def blockDiagMatHom {R : Type*} [CommRing R] {H₀ : Type} [Group H₀] (m d : ℕ)
    (ι₀ : H₀ →* Matrix.GeneralLinearGroup (Fin d) R) :
    (Fin m → H₀) →* Matrix.GeneralLinearGroup (Fin (m * d)) R :=
  (glCongr finProdFinEquiv).toMonoidHom.comp
    { toFun := fun t ↦
        { val := Matrix.of fun p q ↦ if p.1 = q.1 then (ι₀ (t p.1)).1 p.2 q.2 else 0
          inv := Matrix.of fun p q ↦ if p.1 = q.1 then (ι₀ (t p.1))⁻¹.1 p.2 q.2 else 0
          val_inv := by
            ext ⟨i₁, r₁⟩ ⟨i₂, r₂⟩
            rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, Finset.sum_eq_single i₁]
            · by_cases h12 : i₁ = i₂
              · subst h12
                simp only [Matrix.of_apply, ↓reduceIte, Prod.mk.injEq, true_and]
                have hm := congrArg (fun X : Matrix _ _ R ↦ X r₁ r₂)
                  (congrArg Units.val (mul_inv_cancel (ι₀ (t i₁))))
                rw [Units.val_mul, Units.val_one] at hm
                simpa [Matrix.mul_apply, Matrix.one_apply] using hm
              · rw [ite_eq_right (fun h ↦ h12 (congrArg Prod.fst h))]
                exact Finset.sum_eq_zero fun k _ ↦ by simp [Matrix.of_apply, h12]
            · intro i₃ _ hi₃
              exact Finset.sum_eq_zero fun k _ ↦ by simp [Matrix.of_apply, Ne.symm hi₃]
            · intro h; exact absurd (Finset.mem_univ _) h
          inv_val := by
            ext ⟨i₁, r₁⟩ ⟨i₂, r₂⟩
            rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, Finset.sum_eq_single i₁]
            · by_cases h12 : i₁ = i₂
              · subst h12
                simp only [Matrix.of_apply, ↓reduceIte, Prod.mk.injEq, true_and]
                have hm := congrArg (fun X : Matrix _ _ R ↦ X r₁ r₂)
                  (congrArg Units.val (inv_mul_cancel (ι₀ (t i₁))))
                rw [Units.val_mul, Units.val_one] at hm
                simpa [Matrix.mul_apply, Matrix.one_apply] using hm
              · rw [ite_eq_right (fun h ↦ h12 (congrArg Prod.fst h))]
                exact Finset.sum_eq_zero fun k _ ↦ by simp [Matrix.of_apply, h12]
            · intro i₃ _ hi₃
              exact Finset.sum_eq_zero fun k _ ↦ by simp [Matrix.of_apply, Ne.symm hi₃]
            · intro h; exact absurd (Finset.mem_univ _) h }
      map_one' := by
        apply Units.ext; ext ⟨i₁, r₁⟩ ⟨i₂, r₂⟩
        simp only [Units.val_one, Matrix.of_apply, Matrix.one_apply]
        by_cases h12 : i₁ = i₂
        · subst h12; simp [Matrix.one_apply]
        · simp [h12]
      map_mul' := fun t₁ t₂ ↦ by
        apply Units.ext; ext ⟨i₁, r₁⟩ ⟨i₂, r₂⟩
        rw [Units.val_mul, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i₁]
        · by_cases h12 : i₁ = i₂
          · subst h12; simp [Matrix.of_apply, Matrix.mul_apply]
          · simp only [Matrix.of_apply, h12, ↓reduceIte]
            exact (Finset.sum_eq_zero fun k _ ↦ by simp).symm
        · intro i₃ _ hi₃; exact Finset.sum_eq_zero fun k _ ↦ by simp [Matrix.of_apply, Ne.symm hi₃]
        · intro h; exact absurd (Finset.mem_univ _) h }

@[simp]
theorem blockDiagMatHom_val_apply {R : Type*} [CommRing R] {H₀ : Type} [Group H₀] (m d : ℕ)
    (ι₀ : H₀ →* Matrix.GeneralLinearGroup (Fin d) R) (t : Fin m → H₀) (i j : Fin (m * d)) :
    (blockDiagMatHom m d ι₀ t).1 i j =
      if (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 then
        (ι₀ (t (finProdFinEquiv.symm i).1)).1 (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
      else 0 :=
  glCongr_val_apply finProdFinEquiv _ i j

private lemma iterBlockWreathMatHom_baseIncl {R : Type*} [CommRing R] {H₀ : Type} [Group H₀]
    (ℓ d : ℕ) [NeZero ℓ] (ι₀ : H₀ →* Matrix.GeneralLinearGroup (Fin d) R) :
    ∀ (s : ℕ) (t : Fin (ℓ ^ s) → H₀),
      iterBlockWreathMatHom ℓ d ι₀ s (iterBlockWreathBaseIncl H₀ ℓ s t) =
        blockDiagMatHom (ℓ ^ s) d ι₀ t
  | 0, t => by
    apply Units.ext; ext i j
    rw [iterBlockWreathMatHom_zero, iterBlockWreathBaseIncl_zero, blockDiagMatHom_val_apply]
    let i' : Fin (1 * d) := i
    let j' : Fin (1 * d) := j
    have hl := glCongr_val_apply (finCongr (one_mul d).symm) (ι₀ (t 0)) i' j'
    change (glCongr (finCongr (one_mul d).symm) (ι₀ (t 0))).1 i' j' = _
    rw [hl]
    have h1 : (finProdFinEquiv.symm i).1 = 0 :=
      Fin.ext (by
        have hlt : (finProdFinEquiv.symm i).1.val < 1 := by
          have := (finProdFinEquiv.symm i).1.isLt; simp only [pow_zero] at this; exact this
        change _ = 0; omega)
    have h2 : (finProdFinEquiv.symm j).1 = 0 :=
      Fin.ext (by
        have hlt : (finProdFinEquiv.symm j).1.val < 1 := by
          have := (finProdFinEquiv.symm j).1.isLt; simp only [pow_zero] at this; exact this
        change _ = 0; omega)
    rw [h1, h2, ite_eq_left rfl]
    have hi_lt : i.val < d := by have := i.isLt; simpa [pow_zero] using this
    have hj_lt : j.val < d := by have := j.isLt; simpa [pow_zero] using this
    exact congrArg₂ (fun a b ↦ (ι₀ (t 0)).1 a b)
      (Fin.ext (by
        rw [finCongr_symm, finCongr_apply, Fin.val_cast, finProdFinEquiv_symm_apply]
        exact (Nat.mod_eq_of_lt hi_lt).symm))
      (Fin.ext (by
        rw [finCongr_symm, finCongr_apply, Fin.val_cast, finProdFinEquiv_symm_apply]
        exact (Nat.mod_eq_of_lt hj_lt).symm))
  | s + 1, t => by
    apply Units.ext; ext i j
    let e := blockStepEquiv ℓ d s
    rw [iterBlockWreathMatHom_succ, glCongr_val_apply, blockDiagMatHom_val_apply,
      iterBlockWreathBaseIncl_succ, cyclicWreathMatHom_val_apply]
    change (if (e.symm i).1 = (e.symm j).1 + 0 then
        (iterBlockWreathMatHom ℓ d ι₀ s (iterBlockWreathBaseIncl H₀ ℓ s
          (fun k ↦ t (zmodProdFinPowEquiv ℓ s ((e.symm i).1, k))))).1
          (e.symm i).2 (e.symm j).2 else 0) = _
    rw [add_zero, iterBlockWreathMatHom_baseIncl ℓ d ι₀ s, blockDiagMatHom_val_apply]
    have hrel : ∀ x : Fin (ℓ ^ (s + 1) * d),
        zmodProdFinPowEquiv ℓ s ((e.symm x).1, (finProdFinEquiv.symm (e.symm x).2).1) =
          (finProdFinEquiv.symm x).1 ∧
        (finProdFinEquiv.symm (e.symm x).2).2 = (finProdFinEquiv.symm x).2 := fun x ↦ by
      set p := finProdFinEquiv.symm x
      have hx : x = finProdFinEquiv (p.1, p.2) := (finProdFinEquiv.apply_symm_apply x).symm
      set q := (zmodProdFinPowEquiv ℓ s).symm p.1
      have hp1 : p.1 = zmodProdFinPowEquiv ℓ s q :=
        ((zmodProdFinPowEquiv ℓ s).apply_symm_apply p.1).symm
      have he : e (q.1, finProdFinEquiv (q.2, p.2)) = x := by
        rw [hx, hp1]; exact blockStepEquiv_finProdFin ℓ d s q p.2
      have he_symm : e.symm x = (q.1, finProdFinEquiv (q.2, p.2)) := by
        rw [← he, e.symm_apply_apply]
      rw [he_symm]
      simp [finProdFinEquiv.symm_apply_apply, hp1]
    rcases hrel i with ⟨hi1, hi2⟩
    rcases hrel j with ⟨hj1, hj2⟩
    rw [hi1, hi2, hj2]
    have hiff : ((e.symm i).1 = (e.symm j).1 ∧
        (finProdFinEquiv.symm (e.symm i).2).1 = (finProdFinEquiv.symm (e.symm j).2).1) ↔
        (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 := by
      rw [← hi1, ← hj1, (zmodProdFinPowEquiv ℓ s).injective.eq_iff, Prod.mk.injEq]
    by_cases h1 : (e.symm i).1 = (e.symm j).1
    · by_cases h2 : (finProdFinEquiv.symm (e.symm i).2).1 = (finProdFinEquiv.symm (e.symm j).2).1
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (hiff.mp ⟨h1, h2⟩)]
      · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right fun h ↦ h2 (hiff.mpr h).2]
    · rw [ite_eq_right h1, ite_eq_right fun h ↦ h1 (hiff.mpr h).1]

theorem sylowBlockWreathMatHom_comp_baseIncl {R : Type*} [CommRing R] {H₀ : Type} [Group H₀]
    (ℓ m d : ℕ) [NeZero ℓ] (ι₀ : H₀ →* Matrix.GeneralLinearGroup (Fin d) R) :
    (sylowBlockWreathMatHom ℓ m d ι₀).comp (sylowBlockWreathBaseIncl H₀ ℓ m) =
      blockDiagMatHom m d ι₀ := by
  ext t i j
  let e := digitBlockMatEquiv ℓ m d
  change (sylowBlockWreathMatHom ℓ m d ι₀ (sylowBlockWreathBaseIncl H₀ ℓ m t)).1 i j =
    (blockDiagMatHom m d ι₀ t).1 i j
  rw [sylowBlockWreathMatHom_val_apply, blockDiagMatHom_val_apply]
  have hrel : ∀ x : Fin (m * d),
      digitsBlockEquiv ℓ m ⟨(e.symm x).1.1, (e.symm x).1.2,
        (finProdFinEquiv.symm (e.symm x).2).1⟩ = (finProdFinEquiv.symm x).1 ∧
      (finProdFinEquiv.symm (e.symm x).2).2 = (finProdFinEquiv.symm x).2 := fun x ↦ by
    have h2 : finProdFinEquiv.symm (e.symm x).2 =
        (((digitsBlockEquiv ℓ m).symm (finProdFinEquiv.symm x).1).2.2,
          (finProdFinEquiv.symm x).2) :=
      finProdFinEquiv.symm_apply_apply _
    rw [h2]
    exact ⟨(digitsBlockEquiv ℓ m).apply_symm_apply _, rfl⟩
  rcases hrel i with ⟨hi1, hi2⟩
  rcases hrel j with ⟨hj1, hj2⟩
  by_cases h : (e.symm i).1 = (e.symm j).1
  · rw [dite_eq_left h]
    change (iterBlockWreathMatHom ℓ d ι₀ (e.symm i).1.1.1
        (iterBlockWreathBaseIncl H₀ ℓ (e.symm i).1.1.1
          (fun k ↦ t (digitsBlockEquiv ℓ m ⟨(e.symm i).1.1, (e.symm i).1.2, k⟩)))).1
        (e.symm i).2 (h.symm ▸ (e.symm j).2) = _
    rw [iterBlockWreathMatHom_baseIncl, blockDiagMatHom_val_apply]
    have hcast : ∀ (b₁ b₂ : DigitBlockIdx ℓ m) (hb : b₁ = b₂) (u : Fin (ℓ ^ b₂.1.1 * d)),
        (finProdFinEquiv.symm (hb.symm ▸ u : Fin (ℓ ^ b₁.1.1 * d))).1.val =
          (finProdFinEquiv.symm u).1.val ∧
        (finProdFinEquiv.symm (hb.symm ▸ u : Fin (ℓ ^ b₁.1.1 * d))).2 =
          (finProdFinEquiv.symm u).2 := by
      rintro _ _ rfl _; exact ⟨rfl, rfl⟩
    rcases hcast _ _ h (e.symm j).2 with ⟨hc1, hc2⟩
    rw [hi1, hi2, hc2, hj2]
    have hiff : (finProdFinEquiv.symm (e.symm i).2).1 =
        (finProdFinEquiv.symm (h.symm ▸ (e.symm j).2)).1 ↔
        (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 := by
      rw [← hi1, ← hj1, (digitsBlockEquiv ℓ m).injective.eq_iff]
      have hb : (e.symm i).1 = (e.symm j).1 := h
      have hfst : ∀ (b₁ b₂ : DigitBlockIdx ℓ m) (_hb : b₁ = b₂)
          (u₁ : Fin (ℓ ^ b₁.1.1)) (u₂ : Fin (ℓ ^ b₂.1.1)),
          (⟨b₁.1, b₁.2, u₁⟩ : Σ r : Fin (Nat.digits ℓ m).length,
            Fin (Nat.digits ℓ m)[r.1] × Fin (ℓ ^ r.1)) =
          ⟨b₂.1, b₂.2, u₂⟩ ↔ u₁.val = u₂.val := by
        rintro _ _ rfl u₁ u₂
        simp [Fin.ext_iff]
      rw [hfst _ _ hb, Fin.ext_iff, hc1]
    by_cases h2 : (finProdFinEquiv.symm (e.symm i).2).1 =
        (finProdFinEquiv.symm (h.symm ▸ (e.symm j).2)).1
    · rw [ite_eq_left h2, ite_eq_left (hiff.mp h2)]
    · rw [ite_eq_right h2, ite_eq_right (mt hiff.mpr h2)]
  · rw [dite_eq_right h, ite_eq_right]
    intro heq
    apply h
    have h' := (digitsBlockEquiv ℓ m).injective (hi1.trans (heq.trans hj1.symm))
    rcases hi : e.symm i with ⟨⟨r₁, i₁⟩, u₁⟩
    rcases hj : e.symm j with ⟨⟨r₂, i₂⟩, u₂⟩
    rw [hi, hj] at h'
    dsimp only at h' ⊢
    obtain rfl : r₁ = r₂ := congrArg Sigma.fst h'
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and, Prod.mk.injEq] at h'
    exact Sigma.ext rfl (heq_of_eq h'.1)

/-- **Universal All-Rank Sylow Block-Wreath Detection Theorem**:
given a base finite group `H₀` embedded via `ι₀ : H₀ →* GL (Fin d) R` with a central `ℓ`-th root
of unity scalar subgroup `z₀ : C_ℓ →* H₀`, and ANY commuting embeddings
`emb : GL (Fin (m * d)) R →* Γ` and `embRem : E_rem →* Γ`, any class
`y ∈ CohomologyRing (ZMod ℓ) Γ` vanishing on `(Fin m → H₀) × E_rem` vanishes on the entire
digit-product Sylow wreath group `SylowBlockWreath H₀ ℓ m × E_rem`! -/
theorem sylowBlockWreath_detection {R : Type*} [CommRing R] {H₀ E_rem Γ : Type}
    [Group H₀] [Finite H₀] [Group E_rem] [Finite E_rem] [Group Γ]
    (ℓ m d : ℕ) [Fact ℓ.Prime]
    (ι₀ : H₀ →* Matrix.GeneralLinearGroup (Fin d) R)
    (ζ : Rˣ) (hζ_pow : ζ ^ ℓ = 1) (hℓ_unit : IsUnit (ℓ : R))
    (hsum : ∀ a : ZMod ℓ, a ≠ 0 → ∑ b : ZMod ℓ, (ζ : R) ^ (a.val * b.val) = 0)
    (z₀ : CyclicGrp ℓ →* H₀) (hz₀_comm : ∀ c h, z₀ c * h = h * z₀ c)
    (hz₀_mat : ∀ c : CyclicGrp ℓ, (ι₀ (z₀ c)).1 = (ζ : R) ^ (Multiplicative.toAdd c).val • 1)
    (emb : Matrix.GeneralLinearGroup (Fin (m * d)) R →* Γ)
    (embRem : E_rem →* Γ)
    (hcomm : ∀ M e, emb M * embRem e = embRem e * emb M)
    (y : groupCohomology.CohomologyRing (ZMod ℓ) Γ)
    (hBase : groupCohomology.cohomologyRingMap (k := ZMod ℓ)
      (prodCommHom (emb.comp (blockDiagMatHom m d ι₀)) embRem (fun _ e ↦ hcomm _ e)) y = 0) :
    groupCohomology.cohomologyRingMap (k := ZMod ℓ)
      (prodCommHom (emb.comp (sylowBlockWreathMatHom ℓ m d ι₀)) embRem
        (fun _ e ↦ hcomm _ e)) y = 0 := by
  let B := DigitBlockIdx ℓ m
  let K := Fintype.card B
  let eB : Fin K ≃ B := (Fintype.equivFin B).symm
  let Φ_full : E_rem × SylowBlockWreath H₀ ℓ m →* Γ :=
    prodCommHom embRem (emb.comp (sylowBlockWreathMatHom ℓ m d ι₀)) (fun e _ ↦ (hcomm _ e).symm)
  suffices hswap : groupCohomology.cohomologyRingMap (k := ZMod ℓ) Φ_full y = 0 by
    let sw : SylowBlockWreath H₀ ℓ m × E_rem →* E_rem × SylowBlockWreath H₀ ℓ m :=
      (MulEquiv.prodComm (M := SylowBlockWreath H₀ ℓ m) (N := E_rem)).toMonoidHom
    have hfac : prodCommHom (emb.comp (sylowBlockWreathMatHom ℓ m d ι₀)) embRem
          (fun _ e ↦ hcomm _ e) = Φ_full.comp sw := by
      ext ⟨w, e⟩
      simp [Φ_full, sw, hcomm]
    rw [hfac, groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply, hswap, map_zero]
  -- Non-dependent hybrid product indexed by `{b : B // ...}` (zero dependent casts!):
  let P_k (k : ℕ) : Type :=
    (∀ b : {b : B // (eB.symm b).val < k}, Fin (ℓ ^ b.1.1.1) → H₀) ×
    (∀ b : {b : B // k ≤ (eB.symm b).val}, iterBlockWreath H₀ ℓ b.1.1.1)
  let toW (k : ℕ) : P_k k →* SylowBlockWreath H₀ ℓ m :=
    { toFun := fun p b ↦
        if h : (eB.symm b).val < k then iterBlockWreathBaseIncl H₀ ℓ b.1.1 (p.1 ⟨b, h⟩)
        else p.2 ⟨b, Nat.le_of_not_lt h⟩
      map_one' := by
        funext b; split_ifs with h
        · exact map_one _
        · rfl
      map_mul' := fun p q ↦ by
        funext b; simp only [Pi.mul_apply]; split_ifs with h
        · exact map_mul _ _ _
        · rfl }
  have hstep_k : ∀ t : ℕ, t ≤ K →
      groupCohomology.cohomologyRingMap (k := ZMod ℓ)
        (Φ_full.comp ((MonoidHom.id E_rem).prodMap (toW (K - t)))) y = 0 := by
    intro t
    induction t with
    | zero =>
      intro _
      let toBase : E_rem × P_k (K - 0) →* (Fin m → H₀) × E_rem :=
        { toFun := fun p ↦
            (fun idx ↦
              let q := (digitsBlockEquiv ℓ m).symm idx
              let b : B := ⟨q.1, q.2.1⟩
              p.2.1 ⟨b, by simp⟩ q.2.2,
             p.1)
          map_one' := by
            apply Prod.ext
            · funext idx; rfl
            · rfl
          map_mul' := fun _ _ ↦ by
            apply Prod.ext
            · funext idx; rfl
            · rfl }
      have hfac : Φ_full.comp ((MonoidHom.id E_rem).prodMap (toW (K - 0))) =
          (prodCommHom (emb.comp (blockDiagMatHom m d ι₀)) embRem
            (fun _ e ↦ hcomm _ e)).comp toBase := by
        ext ⟨e, f, g⟩
        simp only [Φ_full, toBase, MonoidHom.comp_apply, prodCommHom_apply,
          MonoidHom.prodMap, MonoidHom.prod_apply, MonoidHom.coe_fst, MonoidHom.coe_snd,
          MonoidHom.id_apply, MonoidHom.coe_mk, OneHom.coe_mk]
        rw [hcomm, ← sylowBlockWreathMatHom_comp_baseIncl ℓ m d ι₀, MonoidHom.comp_apply]
        congr 3
        funext b
        have hi : (eB.symm b).val < K - 0 := by simp
        change (if h : (eB.symm b).val < K - 0 then iterBlockWreathBaseIncl H₀ ℓ b.1.1 (f ⟨b, h⟩)
          else g ⟨b, Nat.le_of_not_lt h⟩) =
          iterBlockWreathBaseIncl H₀ ℓ b.1.1 (fun j ↦
            let q := (digitsBlockEquiv ℓ m).symm (digitsBlockEquiv ℓ m ⟨b.1, b.2, j⟩)
            f ⟨⟨q.1, q.2.1⟩, _⟩ q.2.2)
        rw [dite_eq_left hi]
        congr 1; funext j
        have hinv : (digitsBlockEquiv ℓ m).symm (digitsBlockEquiv ℓ m ⟨b.1, b.2, j⟩) =
            ⟨b.1, b.2, j⟩ := (digitsBlockEquiv ℓ m).symm_apply_apply _
        generalize hq : (digitsBlockEquiv ℓ m).symm (digitsBlockEquiv ℓ m ⟨b.1, b.2, j⟩) = q
        obtain rfl : q = ⟨b.1, b.2, j⟩ := hq.symm.trans hinv
        rfl
      rw [hfac, groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply, hBase, map_zero]
    | succ t ih =>
      intro htle
      have hih := ih (by omega)
      set k₀ := K - (t + 1)
      have hk₀_lt : k₀ < K := by omega
      have hk₁ : k₀ + 1 = K - t := by omega
      let i₀ : Fin K := ⟨k₀, hk₀_lt⟩
      let b₀ : B := eB i₀
      have hb₀_val : (eB.symm b₀).val = k₀ := by
        change (eB.symm (eB i₀)).val = k₀; rw [eB.symm_apply_apply]
      let W₀ := iterBlockWreath H₀ ℓ b₀.1.1
      let P_rest : Type :=
        (∀ b : {b : B // (eB.symm b).val < k₀}, Fin (ℓ ^ b.1.1.1) → H₀) ×
        (∀ b : {b : B // k₀ + 1 ≤ (eB.symm b).val}, iterBlockWreath H₀ ℓ b.1.1.1)
      let splitRest : P_k k₀ →* P_rest × W₀ :=
        { toFun := fun p ↦
            ((p.1, fun b ↦ p.2 ⟨b.1, by omega⟩), p.2 ⟨b₀, by omega⟩)
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl }
      let joinRest : P_rest × W₀ →* P_k k₀ :=
        { toFun := fun q ↦
            (q.1.1, fun b ↦ if hb : b.1 = b₀ then hb ▸ q.2
              else q.1.2 ⟨b.1, by
                have hne : (eB.symm b.1).val ≠ k₀ := fun h ↦ hb (by
                  have : eB.symm b.1 = i₀ := Fin.ext h
                  rw [← eB.apply_symm_apply b.1, this])
                have := b.2; omega⟩)
          map_one' := by
            apply Prod.ext
            · rfl
            · funext ⟨b, hb'⟩; dsimp only; split_ifs with hb
              · subst hb; rfl
              · rfl
          map_mul' := fun x y ↦ by
            apply Prod.ext
            · rfl
            · funext ⟨b, hb'⟩
              dsimp only [P_k, P_rest]
              simp only [Prod.snd_mul, Pi.mul_apply]
              split_ifs with hb
              · subst hb; rfl
              · rfl }
      let liftRest : P_rest × (Fin (ℓ ^ b₀.1.1) → H₀) →* P_k (K - t) :=
        { toFun := fun q ↦
            (fun b ↦ if hb : b.1 = b₀ then hb ▸ q.2
              else q.1.1 ⟨b.1, by
                have hne : (eB.symm b.1).val ≠ k₀ := fun h ↦ hb (by
                  have : eB.symm b.1 = i₀ := Fin.ext h
                  rw [← eB.apply_symm_apply b.1, this])
                have := b.2; omega⟩,
             fun b ↦ q.1.2 ⟨b.1, by have := b.2; omega⟩)
          map_one' := by
            apply Prod.ext
            · funext ⟨b, hb'⟩; dsimp only; split_ifs with hb
              · subst hb; rfl
              · rfl
            · rfl
          map_mul' := fun x y ↦ by
            apply Prod.ext
            · funext ⟨b, hb'⟩
              dsimp only [P_k, P_rest]
              simp only [Prod.fst_mul, Pi.mul_apply]
              split_ifs with hb
              · subst hb; rfl
              · rfl
            · rfl }
      let embRest : E_rem × P_rest →* Γ :=
        Φ_full.comp ((MonoidHom.id E_rem).prodMap
          ((toW k₀).comp (joinRest.comp (MonoidHom.inl P_rest W₀))))
      let embM₀ : Matrix.GeneralLinearGroup (Fin (ℓ ^ b₀.1.1 * d)) R →* Γ :=
        emb.comp (digitBlockSingleMatHom ℓ m d b₀)
      have hsplit_mat := sylowBlockWreathMatHom_comm_single ℓ m d ι₀ b₀
      have hupd_prod := sylowBlockWreathMatHom_eq_update_mul_single ℓ m d ι₀ b₀
      have hcomm_rest : ∀ (ep : E_rem × P_rest)
          (M : Matrix.GeneralLinearGroup (Fin (ℓ ^ b₀.1.1 * d)) R),
          embRest ep * embM₀ M = embM₀ M * embRest ep := by
        rintro ⟨e, r⟩ M
        have hw0 : toW k₀ (joinRest (r, 1)) b₀ = 1 := by
          change (if h : (eB.symm b₀).val < k₀ then _ else if hb : b₀ = b₀ then _ else _) = 1
          rw [dite_eq_right (by omega), dite_eq_left rfl]
        simp only [embRest, embM₀, Φ_full, MonoidHom.comp_apply, MonoidHom.prodMap,
          MonoidHom.prod_apply, MonoidHom.coe_fst, MonoidHom.coe_snd,
          MonoidHom.id_apply, MonoidHom.inl_apply, prodCommHom_apply]
        let W := sylowBlockWreathMatHom ℓ m d ι₀ (toW k₀ (joinRest (r, 1)))
        let D := digitBlockSingleMatHom ℓ m d b₀ M
        change (embRem e * emb W) * emb D = emb D * (embRem e * emb W)
        calc (embRem e * emb W) * emb D
            = embRem e * emb (W * D) := by rw [mul_assoc, ← map_mul]
          _ = embRem e * emb (D * W) := by rw [hsplit_mat _ M hw0]
          _ = (embRem e * emb D) * emb W := by rw [map_mul, ← mul_assoc]
          _ = emb D * (embRem e * emb W) := by rw [← hcomm D e, mul_assoc]
      let Φ' : (E_rem × P_rest) × W₀ →* Γ :=
        prodCommHom embRest (embM₀.comp (iterBlockWreathMatHom ℓ d ι₀ b₀.1.1))
          (fun ep _ ↦ hcomm_rest ep _)
      have hΦ'_base : groupCohomology.cohomologyRingMap (k := ZMod ℓ)
          (Φ'.comp ((MonoidHom.id (E_rem × P_rest)).prodMap
            (iterBlockWreathBaseIncl H₀ ℓ b₀.1.1))) y = 0 := by
        let mapUp : (E_rem × P_rest) × (Fin (ℓ ^ b₀.1.1) → H₀) →* E_rem × P_k (K - t) :=
          { toFun := fun x ↦ (x.1.1, liftRest (x.1.2, x.2))
            map_one' := by
              apply Prod.ext
              · rfl
              · exact liftRest.map_one
            map_mul' := fun x₁ x₂ ↦ by
              apply Prod.ext
              · rfl
              · exact liftRest.map_mul (x₁.1.2, x₁.2) (x₂.1.2, x₂.2) }
        have hfac : Φ'.comp ((MonoidHom.id (E_rem × P_rest)).prodMap
              (iterBlockWreathBaseIncl H₀ ℓ b₀.1.1)) =
            (Φ_full.comp ((MonoidHom.id E_rem).prodMap (toW (K - t)))).comp mapUp := by
          ext ⟨⟨e, r⟩, f⟩
          simp only [Φ', mapUp, embRest, embM₀, Φ_full, MonoidHom.comp_apply,
            prodCommHom_apply, MonoidHom.prodMap, MonoidHom.prod_apply, MonoidHom.coe_fst,
            MonoidHom.coe_snd, MonoidHom.id_apply, MonoidHom.inl_apply,
            MonoidHom.coe_mk, OneHom.coe_mk]
          rw [mul_assoc, ← map_mul]; congr 2
          rw [hupd_prod (toW (K - t) (liftRest (r, f)))]
          have hb0_val : toW (K - t) (liftRest (r, f)) b₀ =
              iterBlockWreathBaseIncl H₀ ℓ b₀.1.1 f := by
            change (if h : (eB.symm b₀).val < K - t then
              iterBlockWreathBaseIncl H₀ ℓ b₀.1.1 (if hb : b₀ = b₀ then hb ▸ f else _) else _) = _
            rw [dite_eq_left (by omega), dite_eq_left rfl]
          have hupd_eq : Function.update (toW (K - t) (liftRest (r, f))) b₀ 1 =
              toW k₀ (joinRest (r, 1)) := by
            funext b
            by_cases hb : b = b₀
            · subst hb
              rw [Function.update_self]
              change 1 = if h : (eB.symm b₀).val < k₀ then _ else if hb' : b₀ = b₀ then _ else _
              rw [dite_eq_right (by omega), dite_eq_left rfl]
            · have hne : (eB.symm b).val ≠ k₀ := fun h ↦ hb (by
                have : eB.symm b = i₀ := Fin.ext h
                rw [← eB.apply_symm_apply b, this])
              rw [Function.update_of_ne hb]
              dsimp only [toW, liftRest, joinRest, MonoidHom.coe_mk, OneHom.coe_mk]
              by_cases hlt : (eB.symm b).val < k₀
              · rw [dite_eq_left (by omega : (eB.symm b).val < K - t),
                  dite_eq_right hb, dite_eq_left hlt]
              · rw [dite_eq_right (by omega : ¬ (eB.symm b).val < K - t),
                  dite_eq_right hlt, dite_eq_right hb]
          rw [hb0_val, hupd_eq]
        rw [hfac, groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply, hih, map_zero]
      have hΦ'_zero : groupCohomology.cohomologyRingMap (k := ZMod ℓ) Φ' y = 0 :=
        iterBlockWreath_prod_detection ℓ d ι₀ ζ hζ_pow hℓ_unit hsum z₀ hz₀_comm hz₀_mat
          b₀.1.1 embRest embM₀ hcomm_rest y hΦ'_base
      let iso : E_rem × P_k k₀ →* (E_rem × P_rest) × W₀ :=
        { toFun := fun x ↦ ((x.1, (splitRest x.2).1), (splitRest x.2).2)
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl }
      have hfac2 : Φ_full.comp ((MonoidHom.id E_rem).prodMap (toW k₀)) = Φ'.comp iso := by
        ext ⟨e, f⟩
        simp only [Φ', iso, embRest, embM₀, Φ_full, MonoidHom.comp_apply, prodCommHom_apply,
          MonoidHom.prodMap, MonoidHom.prod_apply, MonoidHom.coe_fst, MonoidHom.coe_snd,
          MonoidHom.id_apply, MonoidHom.inl_apply, MonoidHom.coe_mk, OneHom.coe_mk]
        rw [mul_assoc, ← map_mul]; congr 2
        rw [hupd_prod (toW k₀ f)]
        have hb0_val : toW k₀ f b₀ = (splitRest f).2 := by
          dsimp only [toW, splitRest, MonoidHom.coe_mk, OneHom.coe_mk]
          rw [dite_eq_right (by omega)]
        have hupd_eq : Function.update (toW k₀ f) b₀ 1 =
            toW k₀ (joinRest ((splitRest f).1, 1)) := by
          funext b
          by_cases hb : b = b₀
          · subst hb
            rw [Function.update_self]
            change 1 = if h : (eB.symm b₀).val < k₀ then _ else if hb' : b₀ = b₀ then _ else _
            rw [dite_eq_right (by omega), dite_eq_left rfl]
          · rw [Function.update_of_ne hb]
            dsimp only [toW, joinRest, splitRest, MonoidHom.coe_mk, OneHom.coe_mk]
            by_cases hlt : (eB.symm b).val < k₀
            · rw [dite_eq_left hlt, dite_eq_left hlt]
            · rw [dite_eq_right hlt, dite_eq_right hlt, dite_eq_right hb]
        rw [hb0_val, hupd_eq]
      rw [hfac2, groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply, hΦ'_zero, map_zero]
  have h0 := hstep_k K le_rfl
  let e0 : SylowBlockWreath H₀ ℓ m →* P_k (K - K) :=
    { toFun := fun w ↦ (fun b ↦ absurd (by have := b.2; omega : False) id, fun b ↦ w b.1)
      map_one' := by
        apply Prod.ext
        · funext b; exact absurd (by have := b.2; omega : False) id
        · rfl
      map_mul' := fun _ _ ↦ by
        apply Prod.ext
        · funext b; exact absurd (by have := b.2; omega : False) id
        · rfl }
  have hfac0 : Φ_full = (Φ_full.comp ((MonoidHom.id E_rem).prodMap (toW (K - K)))).comp
      ((MonoidHom.id E_rem).prodMap e0) := by
    ext ⟨e, w⟩
    simp only [Φ_full, MonoidHom.comp_apply, prodCommHom_apply, MonoidHom.prodMap,
      MonoidHom.prod_apply, MonoidHom.coe_fst, MonoidHom.coe_snd, MonoidHom.id_apply]
    congr 3; funext b
    change w b = if h : (eB.symm b).val < K - K then _ else w b
    rw [dite_eq_right (by omega : ¬ (eB.symm b).val < K - K)]
  rw [hfac0, groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply, h0, map_zero]

end DigitProductSylow

end PaperLib.Algebra.KTheory.QuillenFiniteField
