/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.Chebotarev.TwistedGaussian
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import TauCeti.NumberTheory.LFunctions.Hecke.Primitive
public import TauCeti.NumberTheory.LFunctions.Theta.Decay
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.TraceDual
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Finite
public import TauCeti.NumberTheory.NumberField.NarrowClassGroup.CoprimeRepresentative

/-!
# Primitive ray class characters, Gauss sums, and twisted theta series

For a primitive ray class character `ψ : PrimitiveRayClassCharacter K` of conductor
`𝔪 = (𝔣₀, S)` over a number field `K`, this file constructs:

1. **Finite and infinite components** (`finiteChar ψ`, `finiteCharExt ψ`, `archSign S`):
   primitivity at `S` forces the archimedean sign character to be `∏ w ∈ S, sign_w`, and exactness
   of the ray class sequence gives unit compatibility `finiteCharExt ψ u * archSign S u = 1` for
   all `u : (𝓞 K)ˣ`.
2. **Primitive Gauss sums and root number** (`rayClassGaussSum`, `primitiveGaussSum`,
   `rootNumber ψ`): for any complementary triple `(𝔟, 𝔠, δ)` with `δ` totally positive and
   `(δ) = 𝔟 * 𝔣₀ * 𝔇_K * 𝔠`, the Gauss sum factors as
   `rayClassGaussSum ψ 𝔟 𝔠 δ c = finiteCharExt ψ⁻¹ c * primitiveGaussSum ψ 𝔟 𝔠 δ`
   (vanishing at non-units by primitivity of `ψ`), satisfies the Parseval identity
   `‖primitiveGaussSum ψ 𝔟 𝔠 δ‖ = √(Ideal.absNorm 𝔣₀)`, and yields a canonical root number
   `rootNumber ψ` independent of `(𝔟, 𝔠, δ)` with `‖rootNumber ψ‖ = 1`,
   `rootNumber ψ * rootNumber ψ⁻¹ = 1`, and `rootNumber 1 = 1`.
3. **Twisted theta series** (`twistedTheta ψ 𝔟 y`): unit-invariant, continuous, dominated by
   `archGaussian ((1/2 : ℝ) • y)`, and satisfying the exact Poisson inversion formula
   `twistedTheta_inv` into `twistedTheta ψ⁻¹ 𝔠`.
-/

public section

noncomputable section

open Complex MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  TauCeti.GlobalNumberFields TauCeti.NumberField.mixedEmbedding
open scoped ComplexConjugate nonZeroDivisors NumberField

namespace TauCeti.LFunctions

variable {K : Type*} [Field K] [NumberField K]

/-! ### 1. Finite and infinite components of a primitive ray class character -/

/-- Product of real signs of `x : K` at the real places in `S`. -/
def archSign (S : Finset {w : InfinitePlace K // w.IsReal}) (x : K) : ℝ :=
  ∏ w ∈ S, Real.sign (embedding_of_isReal w.2 x)

omit [NumberField K] in
theorem archSign_def (S : Finset {w : InfinitePlace K // w.IsReal}) (x : K) :
    archSign S x = ∏ w ∈ S, Real.sign (embedding_of_isReal w.2 x) := by rfl

omit [NumberField K] in
@[simp]
theorem archSign_one (S : Finset {w : InfinitePlace K // w.IsReal}) :
    archSign S (1 : K) = 1 := by
  simp [archSign_def]

private theorem real_sign_mul (a b : ℝ) : Real.sign (a * b) = Real.sign a * Real.sign b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [Real.sign_of_neg ha, Real.sign_of_neg hb, Real.sign_of_pos (mul_pos_of_neg_of_neg ha hb)]
    norm_num
  · simp
  · rw [Real.sign_of_neg ha, Real.sign_of_pos hb, Real.sign_of_neg (mul_neg_of_neg_of_pos ha hb)]
    norm_num
  · simp
  · simp
  · simp
  · rw [Real.sign_of_pos ha, Real.sign_of_neg hb, Real.sign_of_neg (mul_neg_of_pos_of_neg ha hb)]
    norm_num
  · simp
  · rw [Real.sign_of_pos ha, Real.sign_of_pos hb, Real.sign_of_pos (mul_pos ha hb)]
    norm_num

omit [NumberField K] in
theorem archSign_mul (S : Finset {w : InfinitePlace K // w.IsReal}) (x y : K) :
    archSign S (x * y) = archSign S x * archSign S y := by
  simp only [archSign_def, map_mul, real_sign_mul, Finset.prod_mul_distrib]

omit [NumberField K] in
theorem archSign_of_isTotallyPositive (S : Finset {w : InfinitePlace K // w.IsReal})
    {x : K} (hx : IsTotallyPositive x) : archSign S x = 1 := by
  rw [archSign_def]
  refine Finset.prod_eq_one fun w _ ↦ ?_
  exact Real.sign_of_pos (isTotallyPositive_iff.mp hx w.1 w.2)

omit [NumberField K] in
theorem archSign_sq_eq_one (S : Finset {w : InfinitePlace K // w.IsReal})
    {x : K} (hx : x ≠ 0) : archSign S x * archSign S x = 1 := by
  rw [← archSign_mul, archSign_def]
  refine Finset.prod_eq_one fun w _ ↦ ?_
  rw [map_mul]
  exact Real.sign_of_pos (mul_self_pos.mpr ((map_ne_zero _).mpr hx))

omit [NumberField K] in
theorem archSign_inv (S : Finset {w : InfinitePlace K // w.IsReal}) {x : K} (hx : x ≠ 0) :
    archSign S x⁻¹ = archSign S x := by
  have h1 : archSign S x⁻¹ * archSign S x = 1 := by
    rw [← archSign_mul, inv_mul_cancel₀ hx, archSign_one]
  have h2 := archSign_sq_eq_one S hx
  have hx0 : archSign S x ≠ 0 := fun h ↦ by simp [h] at h2
  exact mul_right_cancel₀ hx0 (h1.trans h2.symm)

omit [NumberField K] in
theorem archSign_neg_one (S : Finset {w : InfinitePlace K // w.IsReal}) :
    archSign S (-1 : K) = (-1 : ℝ) ^ S.card := by
  simp [archSign_def, Real.sign_neg]

omit [NumberField K] in
private theorem signHom_cast_eq_real_sign (x : Kˣ) (w : {w : InfinitePlace K // w.IsReal}) :
    (((signHom x w : ℤˣ) : ℤ) : ℝ) = Real.sign (embedding_of_isReal w.2 (x : K)) := by
  have hne : embedding_of_isReal w.2 (x : K) ≠ 0 := (map_ne_zero _).mpr x.ne_zero
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hs : signHom x w = -1 := (signHom_apply_eq_neg_one_iff x w).mpr hneg
    rw [hs, Real.sign_of_neg hneg]
    simp
  · have hs : signHom x w = 1 := (signHom_apply_eq_one_iff x w).mpr hpos
    rw [hs, Real.sign_of_pos hpos]
    simp

/-- The finite-part character `(𝓞 K ⧸ 𝔣₀)ˣ →* ℂˣ` of a primitive ray class character `ψ`. -/
def finiteChar (ψ : PrimitiveRayClassCharacter K) :
    (𝓞 K ⧸ ψ.conductor.finitePart)ˣ →* ℂˣ :=
  ψ.character.comp ((residueSignRayClass ψ.conductor).comp (MonoidHom.inl _ _))

theorem finiteChar_apply (ψ : PrimitiveRayClassCharacter K)
    (u : (𝓞 K ⧸ ψ.conductor.finitePart)ˣ) :
    finiteChar ψ u = ψ.character (residueSignRayClass ψ.conductor (u, 1)) := by rfl

theorem finiteChar_inv (ψ : PrimitiveRayClassCharacter K)
    (u : (𝓞 K ⧸ ψ.conductor.finitePart)ˣ) :
    finiteChar ψ⁻¹ u = (finiteChar ψ u)⁻¹ := by
  rfl

/-- Values of any ray class character lie on the unit circle. -/
theorem norm_rayClassCharacter_eq_one {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪)
    (c : RayClassGroup 𝔪) : ‖(χ c : ℂ)‖ = 1 := by
  have hcard : 0 < Nat.card (RayClassGroup 𝔪) := Nat.card_pos
  have hpow : (χ c : ℂ) ^ Nat.card (RayClassGroup 𝔪) = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]
  have hn : ‖(χ c : ℂ)‖ ^ Nat.card (RayClassGroup 𝔪) = 1 := by
    rw [← norm_pow, hpow, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hcard.ne').mp hn

theorem conj_rayClassCharacter_eq_inv {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪)
    (c : RayClassGroup 𝔪) : conj (χ c : ℂ) = ((χ c)⁻¹ : ℂˣ) := by
  have hnorm := norm_rayClassCharacter_eq_one χ c
  have hmul : (χ c : ℂ) * conj (χ c : ℂ) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  have hinv : (χ c : ℂ) * (((χ c)⁻¹ : ℂˣ) : ℂ) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  exact mul_left_cancel₀ (Units.ne_zero (χ c)) (hmul.trans hinv.symm)

theorem norm_finiteChar_eq_one (ψ : PrimitiveRayClassCharacter K)
    (u : (𝓞 K ⧸ ψ.conductor.finitePart)ˣ) : ‖(finiteChar ψ u : ℂ)‖ = 1 :=
  norm_rayClassCharacter_eq_one ψ.character _

theorem conj_finiteChar_eq_inv (ψ : PrimitiveRayClassCharacter K)
    (u : (𝓞 K ⧸ ψ.conductor.finitePart)ˣ) :
    conj (finiteChar ψ u : ℂ) = (finiteChar ψ⁻¹ u : ℂ) :=
  conj_rayClassCharacter_eq_inv ψ.character _

/-- Extension of `finiteChar ψ` to `𝓞 K` by zero on non-units modulo `𝔣₀`. -/
def finiteCharExt (ψ : PrimitiveRayClassCharacter K) (a : 𝓞 K) : ℂ :=
  @dite _ (IsUnit (Ideal.Quotient.mk ψ.conductor.finitePart a)) (Classical.propDecidable _)
    (fun hu ↦ (finiteChar ψ hu.unit : ℂ)) (fun _ ↦ 0)

theorem finiteCharExt_of_isUnit (ψ : PrimitiveRayClassCharacter K) {a : 𝓞 K}
    {u : (𝓞 K ⧸ ψ.conductor.finitePart)ˣ}
    (hu : Ideal.Quotient.mk ψ.conductor.finitePart a = u) :
    finiteCharExt ψ a = (finiteChar ψ u : ℂ) := by
  have h : IsUnit (Ideal.Quotient.mk ψ.conductor.finitePart a) := hu ▸ u.isUnit
  simp only [finiteCharExt, h, ↓reduceDIte]
  congr 2
  exact Units.ext (by rw [IsUnit.unit_spec, hu])

theorem finiteCharExt_of_not_isUnit (ψ : PrimitiveRayClassCharacter K) {a : 𝓞 K}
    (h : ¬ IsUnit (Ideal.Quotient.mk ψ.conductor.finitePart a)) :
    finiteCharExt ψ a = 0 := by
  simp only [finiteCharExt, h, ↓reduceDIte]

theorem finiteCharExt_eq_of_mk_eq (ψ : PrimitiveRayClassCharacter K) {a b : 𝓞 K}
    (h : Ideal.Quotient.mk ψ.conductor.finitePart a = Ideal.Quotient.mk ψ.conductor.finitePart b) :
    finiteCharExt ψ a = finiteCharExt ψ b := by
  by_cases ha : IsUnit (Ideal.Quotient.mk ψ.conductor.finitePart a)
  · obtain ⟨u, hu⟩ := ha
    rw [finiteCharExt_of_isUnit ψ hu.symm, finiteCharExt_of_isUnit ψ (h.symm.trans hu.symm)]
  · rw [finiteCharExt_of_not_isUnit ψ ha, finiteCharExt_of_not_isUnit ψ (h ▸ ha)]

theorem finiteCharExt_mul (ψ : PrimitiveRayClassCharacter K) (a b : 𝓞 K) :
    finiteCharExt ψ (a * b) = finiteCharExt ψ a * finiteCharExt ψ b := by
  by_cases hab : IsUnit (Ideal.Quotient.mk ψ.conductor.finitePart (a * b))
  · rw [map_mul, IsUnit.mul_iff] at hab
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := hab
    have hmul : Ideal.Quotient.mk ψ.conductor.finitePart (a * b) = (u * v : _ˣ) := by
      rw [map_mul, ← hu, ← hv, Units.val_mul]
    rw [finiteCharExt_of_isUnit ψ hmul, finiteCharExt_of_isUnit ψ hu.symm,
      finiteCharExt_of_isUnit ψ hv.symm, map_mul, Units.val_mul]
  · rw [finiteCharExt_of_not_isUnit ψ hab]
    rw [map_mul, IsUnit.mul_iff, not_and_or] at hab
    rcases hab with ha | hb
    · rw [finiteCharExt_of_not_isUnit ψ ha, zero_mul]
    · rw [finiteCharExt_of_not_isUnit ψ hb, mul_zero]

theorem finiteCharExt_one (ψ : PrimitiveRayClassCharacter K) :
    finiteCharExt ψ 1 = 1 := by
  rw [finiteCharExt_of_isUnit ψ (u := 1) (by simp), map_one, Units.val_one]

theorem finiteCharExt_zero_of_ne_top (ψ : PrimitiveRayClassCharacter K)
    (h : ψ.conductor.finitePart ≠ ⊤) : finiteCharExt ψ 0 = 0 := by
  refine finiteCharExt_of_not_isUnit ψ ?_
  rw [map_zero]
  have : Nontrivial (𝓞 K ⧸ ψ.conductor.finitePart) := Ideal.Quotient.nontrivial_iff.mpr h
  exact not_isUnit_zero

theorem finiteCharExt_zero_of_eq_top (ψ : PrimitiveRayClassCharacter K)
    (h : ψ.conductor.finitePart = ⊤) : finiteCharExt ψ 0 = 1 := by
  have : Subsingleton (𝓞 K ⧸ ψ.conductor.finitePart) := Ideal.Quotient.subsingleton_iff.mpr h
  have hmk : Ideal.Quotient.mk ψ.conductor.finitePart 0 = (1 : (𝓞 K ⧸ ψ.conductor.finitePart)ˣ) :=
    Subsingleton.elim _ _
  rw [finiteCharExt_of_isUnit ψ hmk, map_one, Units.val_one]

theorem norm_finiteCharExt_le_one (ψ : PrimitiveRayClassCharacter K) (a : 𝓞 K) :
    ‖finiteCharExt ψ a‖ ≤ 1 := by
  by_cases ha : IsUnit (Ideal.Quotient.mk ψ.conductor.finitePart a)
  · obtain ⟨u, hu⟩ := ha
    rw [finiteCharExt_of_isUnit ψ hu.symm, norm_finiteChar_eq_one]
  · rw [finiteCharExt_of_not_isUnit ψ ha, norm_zero]
    exact zero_le_one

theorem conj_finiteCharExt (ψ : PrimitiveRayClassCharacter K) (a : 𝓞 K) :
    conj (finiteCharExt ψ a) = finiteCharExt ψ⁻¹ a := by
  by_cases ha : IsUnit (Ideal.Quotient.mk ψ.conductor.finitePart a)
  · obtain ⟨u, hu⟩ := ha
    rw [finiteCharExt_of_isUnit ψ hu.symm, conj_finiteChar_eq_inv,
      finiteCharExt_of_isUnit ψ⁻¹ hu.symm]
  · rw [finiteCharExt_of_not_isUnit ψ ha, map_zero, finiteCharExt_of_not_isUnit ψ⁻¹ ha]

theorem finiteCharExt_one_char (a : 𝓞 K) :
    finiteCharExt (1 : PrimitiveRayClassCharacter K) a = 1 := by
  have htop : (1 : PrimitiveRayClassCharacter K).conductor.finitePart = ⊤ := by
    rw [PrimitiveRayClassCharacter.conductor_one, Modulus.one_finitePart]
  have : Subsingleton (𝓞 K ⧸ (1 : PrimitiveRayClassCharacter K).conductor.finitePart) :=
    Ideal.Quotient.subsingleton_iff.mpr htop
  rw [finiteCharExt_of_isUnit (1 : PrimitiveRayClassCharacter K) (u := 1) (Subsingleton.elim _ _),
    map_one, Units.val_one]

/-- Primitivity at the infinite places: `ψ.character` evaluates on sign patterns `s` by
`∏ w ∈ S, s w`. -/
theorem character_residueSignRayClass_one_snd (ψ : PrimitiveRayClassCharacter K)
    (s : ψ.conductor.infinitePart → ℤˣ) :
    (ψ.character (residueSignRayClass ψ.conductor (1, s)) : ℂ) =
      ∏ w : ψ.conductor.infinitePart, ((s w : ℤ) : ℂ) := by
  classical
  let 𝔪 := ψ.conductor
  let S := 𝔪.infinitePart
  let δ : S → (S → ℤˣ) := fun w₀ w ↦ if w = w₀ then -1 else 1
  have hδ_val (w₀ : S) : (ψ.character (residueSignRayClass 𝔪 (1, δ w₀)) : ℂ) = -1 := by
    have hsq : residueSignRayClass 𝔪 (1, δ w₀) ^ 2 = 1 := by
      rw [← map_pow, sq, Prod.mk_mul_mk, one_mul]
      have h1 : δ w₀ * δ w₀ = 1 := funext fun w ↦ by
        simp only [Pi.mul_apply, Pi.one_apply, δ]
        split_ifs <;> decide
      rw [h1, ← Prod.one_eq_mk, map_one]
    have hc2 : (ψ.character (residueSignRayClass 𝔪 (1, δ w₀)) : ℂ) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, hsq, map_one, Units.val_one]
    rcases sq_eq_one_iff.mp hc2 with h1 | hm1
    · exfalso
      let 𝔫 : Modulus K := ⟨𝔪.finitePart, 𝔪.finitePart_ne_bot, S.erase w₀.1⟩
      have hdvd : 𝔫 ∣ 𝔪 := Modulus.dvd_iff.mpr ⟨dvd_refl _, Finset.erase_subset _ _⟩
      have hfin : 𝔫.finitePart = 𝔪.finitePart := rfl
      have hind : ∃ φ : RayClassCharacter 𝔫, φ.induced hdvd = ψ.character := by
        refine (RayClassCharacter.exists_induced_eq_iff_of_finitePart_eq hdvd hfin _).mpr ?_
        intro t ht
        have hcase : t = 1 ∨ t = δ w₀ := by
          rcases Int.units_eq_one_or (t w₀) with hw | hw
          · left
            funext w
            by_cases hww : w = w₀
            · subst hww; exact hw
            · exact ht w (Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hww, w.2⟩)
          · right
            funext w
            by_cases hww : w = w₀
            · subst hww; simp [δ, hw]
            · simp [δ, hww, ht w (Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hww, w.2⟩)]
        rcases hcase with rfl | rfl
        · rw [← Prod.one_eq_mk, map_one, map_one]
        · exact Units.ext h1
      obtain ⟨φ, hφ⟩ := hind
      have heq : 𝔫 = 𝔪 :=
        (RayClassCharacter.isPrimitive_iff ψ.character).mp ψ.isPrimitive 𝔫 hdvd φ hφ
      have hmem : w₀.1 ∈ 𝔫.infinitePart := heq ▸ w₀.2
      exact (Finset.notMem_erase w₀.1 S) hmem
    · exact hm1
  let T : Finset S := Finset.univ.filter fun w ↦ s w = -1
  have hs_eq : s = ∏ w ∈ T, δ w := by
    funext w
    rw [Finset.prod_apply]
    have hprod : ∏ v ∈ T, δ v w = if w ∈ T then -1 else 1 := by
      by_cases hw : w ∈ T
      · simp only [hw, ↓reduceIte]
        rw [← Finset.mul_prod_erase _ _ hw]
        have hrest : ∏ v ∈ T.erase w, δ v w = 1 := Finset.prod_eq_one fun v hv ↦ by
          have hne : w ≠ v := (Finset.mem_erase.mp hv).1.symm
          simp [δ, hne]
        rw [hrest, mul_one]
        simp [δ]
      · simp only [hw, ↓reduceIte]
        refine Finset.prod_eq_one fun v hv ↦ ?_
        have hne : w ≠ v := fun h ↦ hw (h ▸ hv)
        simp [δ, hne]
    rw [hprod]
    rcases Int.units_eq_one_or (s w) with h1 | hm1
    · have hnot : w ∉ T := by simp [T, h1]
      simp only [hnot, ↓reduceIte, h1]
    · have hmem : w ∈ T := by simp [T, hm1]
      simp only [hmem, ↓reduceIte, hm1]
  have hr' : residueSignRayClass 𝔪 (1, s) = ∏ w ∈ T, residueSignRayClass 𝔪 (1, δ w) := by
    rw [← map_prod]
    congr 1
    exact Prod.ext (by simp [Prod.fst_prod]) (by simp [Prod.snd_prod, hs_eq])
  rw [hr', map_prod, ← Units.coeHom_apply, map_prod]
  calc ∏ w ∈ T, (ψ.character (residueSignRayClass 𝔪 (1, δ w)) : ℂ)
      = ∏ w ∈ T, (-1 : ℂ) := Finset.prod_congr rfl fun w _ ↦ hδ_val w
    _ = ∏ w : S, ((s w : ℤ) : ℂ) := by
        rw [← Finset.prod_subset (Finset.subset_univ T)]
        · refine Finset.prod_congr rfl fun w hw ↦ ?_
          have hm1 : s w = -1 := (Finset.mem_filter.mp hw).2
          simp [hm1]
        · intro w _ hnot
          have hne : s w ≠ -1 := fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have h1 : s w = 1 := (Int.units_eq_one_or (s w)).resolve_right hne
          simp [h1]

/-- Evaluation of `ψ.character` on a principal ray class factors into finite residue character
times archimedean sign character. -/
theorem character_principalRayClass (ψ : PrimitiveRayClassCharacter K)
    (x : primeToSubgroup ψ.conductor) :
    (ψ.character (principalRayClass ψ.conductor x) : ℂ) =
      (finiteChar ψ (residueHom ψ.conductor x) : ℂ) *
        (archSign ψ.conductor.infinitePart ((x : Kˣ) : K) : ℂ) := by
  rw [← residueSignRayClass_residueSignHom,
    show residueSignHom ψ.conductor x = (residueHom ψ.conductor x, 1) *
      (1, modulusSignHom ψ.conductor (x : Kˣ)) by
        ext <;> simp,
    map_mul, map_mul, Units.val_mul, ← finiteChar_apply, character_residueSignRayClass_one_snd]
  congr 1
  rw [archSign_def, Complex.ofReal_prod]
  rw [← Finset.prod_coe_sort (s := ψ.conductor.infinitePart)
    (f := fun w ↦ (Real.sign (embedding_of_isReal w.2 ((x : Kˣ) : K)) : ℂ))]
  refine Finset.prod_congr rfl fun (w : ψ.conductor.infinitePart) _ ↦ ?_
  rw [modulusSignHom_apply, ← signHom_cast_eq_real_sign]
  norm_cast

/-- Unit compatibility: for every global unit `u : (𝓞 K)ˣ`,
`finiteCharExt ψ u * archSign S u = 1`. -/
theorem finiteCharExt_mul_archSign_unit (ψ : PrimitiveRayClassCharacter K) (u : (𝓞 K)ˣ) :
    finiteCharExt ψ (u : 𝓞 K) * (archSign ψ.conductor.infinitePart (u : K) : ℂ) = 1 := by
  let x : primeToSubgroup ψ.conductor := unitsToPrimeToSubgroup ψ.conductor u
  have hx_val : ((x : Kˣ) : K) = ((u : 𝓞 K) : K) := by
    simp [x, coe_unitsToPrimeToSubgroup]
  have hprinc : principalRayClass ψ.conductor x = 1 := by
    rw [← residueSignRayClass_residueSignHom]
    have hmem : residueSignHom ψ.conductor x ∈ (residueSignRayClass ψ.conductor).ker := by
      rw [ker_residueSignRayClass]
      exact ⟨u, unitsResidueSignHom_apply ψ.conductor u⟩
    exact hmem
  have hres : Ideal.Quotient.mk ψ.conductor.finitePart (u : 𝓞 K) =
      (residueHom ψ.conductor x : 𝓞 K ⧸ ψ.conductor.finitePart) := by
    rw [coe_residueHom]
    exact (residue_eq x (a := (u : 𝓞 K)) (b := 1) (by simp) (by simp [hx_val])).symm
  have h1 := character_principalRayClass ψ x
  rw [hprinc, map_one, Units.val_one, hx_val, ← finiteCharExt_of_isUnit ψ hres] at h1
  exact h1.symm

omit [NumberField K] in
/-- For `a : 𝓞 K`, `Ideal.Quotient.mk I a` is a unit iff `Ideal.span {a} ⊔ I = ⊤`. -/
theorem isUnit_quotientMk_iff_sup_eq_top (I : Ideal (𝓞 K)) (a : 𝓞 K) :
    IsUnit (Ideal.Quotient.mk I a) ↔ Ideal.span {a} ⊔ I = ⊤ := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective ((u⁻¹ : (𝓞 K ⧸ I)ˣ) : 𝓞 K ⧸ I)
    have h1 : Ideal.Quotient.mk I (a * b - 1) = 0 := by
      rw [map_sub, map_mul, map_one, ← hu, hb, Units.mul_inv, sub_self]
    have hmem : a * b - 1 ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp h1
    rw [Ideal.eq_top_iff_one]
    have heq : (1 : 𝓞 K) = b * a + (-(a * b - 1)) := by ring
    rw [heq]
    exact Submodule.add_mem_sup (Ideal.mem_span_singleton.mpr ⟨b, mul_comm b a⟩) (I.neg_mem hmem)
  · intro htop
    obtain ⟨x, hx, f, hf, hxf⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : (1 : 𝓞 K) ∈ _)
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hx
    have hmk : Ideal.Quotient.mk I a * Ideal.Quotient.mk I b = 1 := by
      have := congrArg (Ideal.Quotient.mk I) hxf
      rw [map_add, map_mul, map_one, Ideal.Quotient.eq_zero_iff_mem.mpr hf, add_zero] at this
      exact this
    exact isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk I b, hmk⟩

/-- Fundamental factorization of `ψ.character.toMultiplicativeIdealWeight` on `𝔞` with
`Ideal.span {a} = 𝔟 * 𝔞`. -/
theorem toMultiplicativeIdealWeight_of_span_eq_mul (ψ : PrimitiveRayClassCharacter K)
    (𝔟 : integralIdealsPrimeTo ψ.conductor) {a : 𝓞 K} (ha : a ≠ 0) {𝔞 : Ideal (𝓞 K)}
    (hspan : Ideal.span {a} = (𝔟 : Ideal (𝓞 K)) * 𝔞) :
    ψ.character.toMultiplicativeIdealWeight 𝔞 =
      ((ψ.character.onIdeals 𝔟 : ℂˣ) : ℂ)⁻¹ * finiteCharExt ψ a *
        (archSign ψ.conductor.infinitePart (a : K) : ℂ) := by
  have h𝔟cop : (𝔟 : Ideal (𝓞 K)) ⊔ ψ.conductor.finitePart = ⊤ :=
    (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp 𝔟.2)).2
  have h𝔞bot : 𝔞 ≠ ⊥ := by
    intro h0
    rw [h0, Ideal.mul_bot] at hspan
    exact ha (Ideal.span_singleton_eq_bot.mp hspan)
  by_cases h𝔞prime : Ideal.IsPrimeTo 𝔞 ψ.conductor.support
  · have h𝔞cop : 𝔞 ⊔ ψ.conductor.finitePart = ⊤ :=
      (Modulus.isCoprimeTo_iff_sup_eq_top.mp
        (Modulus.isCoprimeTo_iff.mpr (Ideal.isPrimeTo_iff.mp h𝔞prime))).2
    have hacop : Ideal.span {a} ⊔ ψ.conductor.finitePart = ⊤ := by
      rw [hspan]
      exact (IsCoprime.mul_left (Ideal.isCoprime_iff_sup_eq.mpr h𝔟cop)
        (Ideal.isCoprime_iff_sup_eq.mpr h𝔞cop)).sup_eq
    have haI : Ideal.span {a} ∈ integralIdealsPrimeTo ψ.conductor :=
      Modulus.mem_integralIdealsPrimeTo.mpr
        (Modulus.isCoprimeTo_iff_sup_eq_top.mpr ⟨Ideal.span_singleton_eq_bot.not.mpr ha, hacop⟩)
    have h𝔞I : 𝔞 ∈ integralIdealsPrimeTo ψ.conductor :=
      NumberFieldArithmetic.mem_integralIdealsAway_iff.mpr (Ideal.isPrimeTo_iff.mp h𝔞prime)
    obtain ⟨x, hxval, hxclass⟩ := exists_idealClass_eq_principalRayClass
      (J := ⟨Ideal.span {a}, haI⟩) rfl
    have hprod : (⟨Ideal.span {a}, haI⟩ : integralIdealsPrimeTo ψ.conductor) =
        𝔟 * ⟨𝔞, h𝔞I⟩ := Subtype.ext hspan
    have hres : Ideal.Quotient.mk ψ.conductor.finitePart a =
        (residueHom ψ.conductor x : 𝓞 K ⧸ ψ.conductor.finitePart) := by
      rw [coe_residueHom]
      exact (residue_eq x (a := a) (b := 1) (by simp) (by simp [hxval])).symm
    rw [hprod, map_mul] at hxclass
    have hval := congrArg (fun c ↦ (ψ.character c : ℂ)) hxclass
    rw [map_mul, Units.val_mul, character_principalRayClass, hxval,
      ← finiteCharExt_of_isUnit ψ hres] at hval
    rw [RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo _ h𝔞prime,
      RayClassCharacter.onIdeals_apply]
    have h𝔟0 : ((ψ.character.onIdeals 𝔟 : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
    rw [RayClassCharacter.onIdeals_apply] at h𝔟0 ⊢
    rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ h𝔟0]
    exact hval
  · rw [RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo _ h𝔞prime]
    have hnot : ¬ IsUnit (Ideal.Quotient.mk ψ.conductor.finitePart a) := by
      intro hu
      have hacop := (isUnit_quotientMk_iff_sup_eq_top _ a).mp hu
      have h𝔞cop : 𝔞 ⊔ ψ.conductor.finitePart = ⊤ := by
        rw [eq_top_iff, ← hacop]
        exact sup_le_sup_right (hspan ▸ Ideal.mul_le_right) _
      exact h𝔞prime (Ideal.isPrimeTo_iff.mpr (Modulus.isCoprimeTo_iff.mp
        (Modulus.isCoprimeTo_iff_sup_eq_top.mpr ⟨h𝔞bot, h𝔞cop⟩)))
    rw [finiteCharExt_of_not_isUnit ψ hnot, mul_zero, zero_mul]

/-! ### 2. Coset splitting and primitive Gauss sums -/

omit [NumberField K] in
/-- If `I ⊔ J = ⊤` in a commutative ring, then `I ⊓ J = I * J`. -/
theorem ideal_inf_eq_mul_of_sup_eq_top {I J : Ideal (𝓞 K)} (h : I ⊔ J = ⊤) :
    I ⊓ J = I * J := by
  refine le_antisymm ?_ (le_inf Ideal.mul_le_left Ideal.mul_le_right)
  intro x ⟨hxI, hxJ⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (h ▸ Submodule.mem_top : (1 : 𝓞 K) ∈ I ⊔ J)
  have heq : x = a * x + x * b := by
    calc x = (a + b) * x := by rw [hab, one_mul]
      _ = a * x + x * b := by ring
  rw [heq]
  exact (I * J).add_mem (Ideal.mul_mem_mul ha hxJ) (Ideal.mul_mem_mul hxI hb)

omit [NumberField K] in
/-- Every residue class modulo `J` has a lift in `I` when `I ⊔ J = ⊤`. -/
theorem exists_mem_and_quotientMk_eq {I J : Ideal (𝓞 K)} (h : I ⊔ J = ⊤)
    (q : 𝓞 K ⧸ J) : ∃ a : 𝓞 K, a ∈ I ∧ Ideal.Quotient.mk J a = q := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨b, hb, f, hf, hbf⟩ := Submodule.mem_sup.mp (h ▸ Submodule.mem_top : (1 : 𝓞 K) ∈ I ⊔ J)
  refine ⟨x * b, I.mul_mem_left x hb, ?_⟩
  rw [Ideal.Quotient.eq]
  have hsub : x * b - x = -(x * f) := by
    calc x * b - x = x * (b - 1) := by ring
      _ = x * (-f) := by rw [← hbf]; ring
      _ = -(x * f) := by ring
  rw [hsub]
  exact J.neg_mem (J.mul_mem_left x hf)

/-- Chosen lift of `q : 𝓞 K ⧸ J` into `I` when `I ⊔ J = ⊤`. -/
def coprimeLift {I J : Ideal (𝓞 K)} (h : I ⊔ J = ⊤) (q : 𝓞 K ⧸ J) : I :=
  ⟨(exists_mem_and_quotientMk_eq h q).choose, (exists_mem_and_quotientMk_eq h q).choose_spec.1⟩

omit [NumberField K] in
theorem quotientMk_coprimeLift {I J : Ideal (𝓞 K)} (h : I ⊔ J = ⊤) (q : 𝓞 K ⧸ J) :
    Ideal.Quotient.mk J (coprimeLift h q : 𝓞 K) = q :=
  (exists_mem_and_quotientMk_eq h q).choose_spec.2

/-- Coset decomposition `(𝓞 K ⧸ J) × (I * J) ≃ I` when `I ⊔ J = ⊤`. -/
def coprimeCosetEquiv {I J : Ideal (𝓞 K)} (h : I ⊔ J = ⊤) :
    (𝓞 K ⧸ J) × ↥(I * J) ≃ ↥I where
  toFun p := ⟨(coprimeLift h p.1 : 𝓞 K) + (p.2 : 𝓞 K),
    I.add_mem (coprimeLift h p.1).2 (Ideal.mul_le_left p.2.2)⟩
  invFun a :=
    (Ideal.Quotient.mk J a.1,
      ⟨a.1 - (coprimeLift h (Ideal.Quotient.mk J a.1) : 𝓞 K), by
        rw [← ideal_inf_eq_mul_of_sup_eq_top h]
        refine ⟨I.sub_mem a.2 (coprimeLift h _).2, ?_⟩
        exact Ideal.Quotient.eq.mp (quotientMk_coprimeLift h _).symm⟩)
  left_inv p := by
    have hmk : Ideal.Quotient.mk J ((coprimeLift h p.1 : 𝓞 K) + (p.2 : 𝓞 K)) = p.1 := by
      rw [map_add, quotientMk_coprimeLift,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_le_right p.2.2), add_zero]
    ext
    · exact hmk
    · simp only [hmk, add_sub_cancel_left]
  right_inv a := by
    ext
    simp

omit [NumberField K] in
theorem coprimeCosetEquiv_apply {I J : Ideal (𝓞 K)} (h : I ⊔ J = ⊤)
    (p : (𝓞 K ⧸ J) × ↥(I * J)) :
    (coprimeCosetEquiv h p : 𝓞 K) = (coprimeLift h p.1 : 𝓞 K) + (p.2 : 𝓞 K) := (rfl)

/-- If `x ∈ (differentIdeal ℤ (𝓞 K))⁻¹` as a fractional ideal, then `Tr_{K/ℚ}(x) ∈ ℤ`. -/
theorem exists_int_eq_trace_of_mem_inv_different {x : K}
    (hx : x ∈ (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) : Set K)) :
    ∃ n : ℤ, (n : ℚ) = Algebra.trace ℚ K x := by
  have h1 : (1 : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := one_ne_zero
  obtain ⟨n, hn⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) h1).mp hx 1 (by simp)
  exact ⟨n, by simpa [Algebra.traceForm_apply] using hn⟩

/-- If `a ∈ J` and `(δ) = J * 𝔇_K`, then `Tr_{K/ℚ}(a / δ) ∈ ℤ`. -/
theorem exists_int_eq_trace_div_of_span_eq {J : Ideal (𝓞 K)} {δ : 𝓞 K} (hδ : δ ≠ 0)
    (hspan : Ideal.span {δ} = J * differentIdeal ℤ (𝓞 K)) {a : 𝓞 K} (ha : a ∈ J) :
    ∃ n : ℤ, (n : ℚ) = Algebra.trace ℚ K ((a : K) / (δ : K)) := by
  refine exists_int_eq_trace_of_mem_inv_different ?_
  have hδK : (δ : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hδ
  have hdiff : ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) =
      (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K))⁻¹ :=
    coeIdeal_differentIdeal ℤ ℚ K (𝓞 K)
  have hdual_ne : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
    FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero
  have hfrac : FractionalIdeal.spanSingleton (𝓞 K)⁰ (δ : K) =
      (J : FractionalIdeal (𝓞 K)⁰ K) *
        (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K))⁻¹ := by
    rw [← hdiff, ← FractionalIdeal.coeIdeal_mul, ← hspan, FractionalIdeal.coeIdeal_span_singleton]
  have hJ_le : (J : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (δ : K) *
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [hfrac, mul_assoc, inv_mul_cancel₀ hdual_ne, mul_one]
  have ha_mem : (a : K) ∈ (FractionalIdeal.spanSingleton (𝓞 K)⁰ (δ : K) *
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [← hJ_le]
    exact FractionalIdeal.mem_coeIdeal_of_mem (𝓞 K)⁰ ha
  have hdiv_mem : ((δ : K)⁻¹) * (a : K) ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
    have hmul := FractionalIdeal.mul_mem_mul
      (FractionalIdeal.mem_spanSingleton_self (𝓞 K)⁰ ((δ : K)⁻¹)) ha_mem
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hδK, map_one, one_mul] at hmul
  simpa [div_eq_inv_mul] using hdiv_mem

theorem cexp_two_pi_I_trace_eq_of_sub_mem {J : Ideal (𝓞 K)} {δ : 𝓞 K} (hδ : δ ≠ 0)
    (hspan : Ideal.span {δ} = J * differentIdeal ℤ (𝓞 K)) {a b : 𝓞 K} (hab : a - b ∈ J) :
    cexp (2 * Real.pi * I * (Algebra.trace ℚ K ((a : K) / (δ : K)) : ℝ)) =
      cexp (2 * Real.pi * I * (Algebra.trace ℚ K ((b : K) / (δ : K)) : ℝ)) := by
  obtain ⟨n, hn⟩ := exists_int_eq_trace_div_of_span_eq hδ hspan hab
  have hdiff : (Algebra.trace ℚ K ((a : K) / (δ : K)) : ℝ) =
      (Algebra.trace ℚ K ((b : K) / (δ : K)) : ℝ) + (n : ℝ) := by
    have hq : Algebra.trace ℚ K ((a : K) / (δ : K)) =
        Algebra.trace ℚ K ((b : K) / (δ : K)) + (n : ℚ) := by
      rw [hn, ← map_add, ← add_div]
      congr 2
      push_cast
      ring
    exact_mod_cast hq
  rw [hdiff]
  push_cast
  rw [mul_add, Complex.exp_add]
  have h1 : cexp (2 * Real.pi * I * (n : ℂ)) = 1 := by
    have heq : (2 : ℂ) * Real.pi * I * (n : ℂ) = (n : ℂ) * (2 * Real.pi * I) := by ring
    rw [heq, Complex.exp_int_mul_two_pi_mul_I]
  rw [h1, mul_one]

/-- A complementary triple `(𝔟, 𝔠, δ)` for a modulus `𝔪`: `𝔟, 𝔠` are nonzero integral ideals
prime to `𝔪`, `δ ∈ 𝓞 K` is nonzero and totally positive, and
`Ideal.span {δ} = 𝔟 * 𝔪.finitePart * differentIdeal ℤ (𝓞 K) * 𝔠`. -/
@[expose]
def IsComplementaryTriple (𝔪 : Modulus K) (𝔟 𝔠 : integralIdealsPrimeTo 𝔪) (δ : 𝓞 K) : Prop :=
  δ ≠ 0 ∧ IsTotallyPositive (δ : K) ∧
    Ideal.span {δ} = (𝔟 : Ideal (𝓞 K)) * 𝔪.finitePart * differentIdeal ℤ (𝓞 K) * (𝔠 : Ideal (𝓞 K))

/-- Every ideal `𝔟 ∈ integralIdealsPrimeTo 𝔪` admits a complementary triple `(𝔟, 𝔠, δ)`. -/
theorem exists_isComplementaryTriple (𝔪 : Modulus K) (𝔟 : integralIdealsPrimeTo 𝔪) :
    ∃ (𝔠 : integralIdealsPrimeTo 𝔪) (δ : 𝓞 K), IsComplementaryTriple 𝔪 𝔟 𝔠 δ := by
  have h𝔟0 : (𝔟 : Ideal (𝓞 K)) ≠ ⊥ :=
    (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp 𝔟.2)).1
  have hI0 : (𝔟 : Ideal (𝓞 K)) * 𝔪.finitePart * differentIdeal ℤ (𝓞 K) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · rwa [← Ideal.zero_eq_bot] at h𝔟0
    · exact 𝔪.finitePart_ne_bot
    · exact differentIdeal_ne_bot
  let I : (Ideal (𝓞 K))⁰ := ⟨_, mem_nonZeroDivisors_iff_ne_zero.mpr hI0⟩
  let M : (Ideal (𝓞 K))⁰ := ⟨𝔪.finitePart, mem_nonZeroDivisors_iff_ne_zero.mpr 𝔪.finitePart_ne_bot⟩
  obtain ⟨δ, 𝔠₀, hδ0, hδpos, hspan, hcop⟩ := exists_isTotallyPositive_span_eq_mul_isCoprime I M
  have h𝔠mem : (𝔠₀ : Ideal (𝓞 K)) ∈ integralIdealsPrimeTo 𝔪 := by
    rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top]
    exact ⟨mem_nonZeroDivisors_iff_ne_zero.mp 𝔠₀.2, Ideal.isCoprime_iff_sup_eq.mp hcop⟩
  exact ⟨⟨𝔠₀, h𝔠mem⟩, δ, hδ0, hδpos, hspan⟩

/-- The general Gauss sum attached to a primitive character `ψ`, a complementary triple
`(𝔟, 𝔠, δ)`, and an element `c ∈ 𝔠`. -/
def rayClassGaussSum (ψ : PrimitiveRayClassCharacter K)
    {𝔟 𝔠 : integralIdealsPrimeTo ψ.conductor} {δ : 𝓞 K}
    (_hT : IsComplementaryTriple ψ.conductor 𝔟 𝔠 δ) (c : 𝓞 K) : ℂ :=
  ∑' u : (𝓞 K ⧸ ψ.conductor.finitePart)ˣ,
    (finiteChar ψ u : ℂ) *
      cexp (2 * Real.pi * I *
        (Algebra.trace ℚ K
          (((coprimeLift
            (Modulus.isCoprimeTo_iff_sup_eq_top.mp
              (Modulus.mem_integralIdealsPrimeTo.mp 𝔟.2)).2 (u : 𝓞 K ⧸ ψ.conductor.finitePart) :
              𝓞 K) : K) * (c : K) / (δ : K)) : ℝ))

theorem rayClassGaussSum_def (ψ : PrimitiveRayClassCharacter K)
    {𝔟 𝔠 : integralIdealsPrimeTo ψ.conductor} {δ : 𝓞 K}
    (hT : IsComplementaryTriple ψ.conductor 𝔟 𝔠 δ) (c : 𝓞 K) :
    rayClassGaussSum ψ hT c =
      ∑' u : (𝓞 K ⧸ ψ.conductor.finitePart)ˣ,
        (finiteChar ψ u : ℂ) *
          cexp (2 * Real.pi * I *
            (Algebra.trace ℚ K
              (((coprimeLift
                (Modulus.isCoprimeTo_iff_sup_eq_top.mp
                  (Modulus.mem_integralIdealsPrimeTo.mp 𝔟.2)).2
                  (u : 𝓞 K ⧸ ψ.conductor.finitePart) : 𝓞 K) : K) * (c : K) / (δ : K)) : ℝ)) :=
  (rfl)

/-- `rayClassGaussSum` is independent of the choice of lifts `r : (𝓞 K ⧸ 𝔣₀)ˣ → 𝔟`. -/
theorem rayClassGaussSum_eq_sum_of_lifts (ψ : PrimitiveRayClassCharacter K)
    {𝔟 𝔠 : integralIdealsPrimeTo ψ.conductor} {δ : 𝓞 K}
    (hT : IsComplementaryTriple ψ.conductor 𝔟 𝔠 δ) {c : 𝓞 K} (hc : c ∈ (𝔠 : Ideal (𝓞 K)))
    (r : (𝓞 K ⧸ ψ.conductor.finitePart)ˣ → 𝓞 K)
    (hr_mem : ∀ u, r u ∈ (𝔟 : Ideal (𝓞 K)))
    (hr_mk : ∀ u, Ideal.Quotient.mk ψ.conductor.finitePart (r u) = u) :
    rayClassGaussSum ψ hT c =
      ∑' u : (𝓞 K ⧸ ψ.conductor.finitePart)ˣ,
        (finiteChar ψ u : ℂ) *
          cexp (2 * Real.pi * I * (Algebra.trace ℚ K ((r u : K) * (c : K) / (δ : K)) : ℝ)) := by
  have h𝔟cop : (𝔟 : Ideal (𝓞 K)) ⊔ ψ.conductor.finitePart = ⊤ :=
    (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp 𝔟.2)).2
  have hspan' : Ideal.span {δ} =
      ((𝔟 : Ideal (𝓞 K)) * ψ.conductor.finitePart * (𝔠 : Ideal (𝓞 K))) *
        differentIdeal ℤ (𝓞 K) := by
    rw [hT.2.2]
    ring
  refine tsum_congr fun u ↦ ?_
  congr 1
  have hsub : (coprimeLift h𝔟cop (u : 𝓞 K ⧸ ψ.conductor.finitePart) : 𝓞 K) - r u ∈
      (𝔟 : Ideal (𝓞 K)) * ψ.conductor.finitePart := by
    rw [← ideal_inf_eq_mul_of_sup_eq_top h𝔟cop]
    refine ⟨(𝔟 : Ideal (𝓞 K)).sub_mem (coprimeLift h𝔟cop _).2 (hr_mem u), ?_⟩
    exact Ideal.Quotient.eq.mp (by rw [quotientMk_coprimeLift, hr_mk u])
  have hmul : (coprimeLift h𝔟cop (u : 𝓞 K ⧸ ψ.conductor.finitePart) : 𝓞 K) * c - r u * c ∈
      (𝔟 : Ideal (𝓞 K)) * ψ.conductor.finitePart * (𝔠 : Ideal (𝓞 K)) := by
    rw [← sub_mul]
    exact Ideal.mul_mem_mul hsub hc
  have := cexp_two_pi_I_trace_eq_of_sub_mem hT.1 hspan' hmul
  simpa [map_mul] using this

/-- The canonical primitive Gauss sum `τ(ψ, 𝔟, 𝔠, δ)` evaluated at a lift of `1 mod 𝔣₀` in `𝔠`. -/
def primitiveGaussSum (ψ : PrimitiveRayClassCharacter K)
    {𝔟 𝔠 : integralIdealsPrimeTo ψ.conductor} {δ : 𝓞 K}
    (hT : IsComplementaryTriple ψ.conductor 𝔟 𝔠 δ) : ℂ :=
  rayClassGaussSum ψ hT
    (coprimeLift
      (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp 𝔠.2)).2 1 :
        𝓞 K)

theorem primitiveGaussSum_def (ψ : PrimitiveRayClassCharacter K)
    {𝔟 𝔠 : integralIdealsPrimeTo ψ.conductor} {δ : 𝓞 K}
    (hT : IsComplementaryTriple ψ.conductor 𝔟 𝔠 δ) :
    primitiveGaussSum ψ hT =
      rayClassGaussSum ψ hT
        (coprimeLift
          (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp 𝔠.2)).2 1 :
            𝓞 K) :=
  (rfl)

/-- `rayClassGaussSum` depends on `c ∈ 𝔠` only modulo `𝔣₀`. -/
theorem rayClassGaussSum_eq_of_mk_eq (ψ : PrimitiveRayClassCharacter K)
    {𝔟 𝔠 : integralIdealsPrimeTo ψ.conductor} {δ : 𝓞 K}
    (hT : IsComplementaryTriple ψ.conductor 𝔟 𝔠 δ) {c₁ c₂ : 𝓞 K}
    (hc₁ : c₁ ∈ (𝔠 : Ideal (𝓞 K))) (hc₂ : c₂ ∈ (𝔠 : Ideal (𝓞 K)))
    (hmk : Ideal.Quotient.mk ψ.conductor.finitePart c₁ =
      Ideal.Quotient.mk ψ.conductor.finitePart c₂) :
    rayClassGaussSum ψ hT c₁ = rayClassGaussSum ψ hT c₂ := by
  have h𝔟cop := (Modulus.isCoprimeTo_iff_sup_eq_top.mp
    (Modulus.mem_integralIdealsPrimeTo.mp 𝔟.2)).2
  have h𝔠cop := (Modulus.isCoprimeTo_iff_sup_eq_top.mp
    (Modulus.mem_integralIdealsPrimeTo.mp 𝔠.2)).2
  have hspan' : Ideal.span {δ} =
      ((𝔟 : Ideal (𝓞 K)) * ((𝔠 : Ideal (𝓞 K)) * ψ.conductor.finitePart)) *
        differentIdeal ℤ (𝓞 K) := by
    rw [hT.2.2]
    ring
  refine tsum_congr fun u ↦ ?_
  congr 1
  have hsub : c₁ - c₂ ∈ (𝔠 : Ideal (𝓞 K)) * ψ.conductor.finitePart := by
    rw [← ideal_inf_eq_mul_of_sup_eq_top h𝔠cop]
    exact ⟨(𝔠 : Ideal (𝓞 K)).sub_mem hc₁ hc₂, Ideal.Quotient.eq.mp hmk⟩
  have hmul : (coprimeLift h𝔟cop (u : 𝓞 K ⧸ ψ.conductor.finitePart) : 𝓞 K) * c₁ -
      (coprimeLift h𝔟cop (u : 𝓞 K ⧸ ψ.conductor.finitePart) : 𝓞 K) * c₂ ∈
      (𝔟 : Ideal (𝓞 K)) * ((𝔠 : Ideal (𝓞 K)) * ψ.conductor.finitePart) := by
    rw [← mul_sub]
    exact Ideal.mul_mem_mul (coprimeLift h𝔟cop _).2 hsub
  have := cexp_two_pi_I_trace_eq_of_sub_mem hT.1 hspan' hmul
  simpa [map_mul] using this

/-- **Primitivity of `finiteChar ψ`**: for any strict divisor `𝔣₁ ∣ 𝔣₀`, `finiteChar ψ` is
nontrivial on `ker (finiteUnitsMap (𝔣₁ ∣ 𝔣₀))`. -/
private theorem exists_finiteChar_ne_one_of_strict_dvd (ψ : PrimitiveRayClassCharacter K)
    {𝔣₁ : Ideal (𝓞 K)} (hdvd : 𝔣₁ ∣ ψ.conductor.finitePart) (hne : 𝔣₁ ≠ ψ.conductor.finitePart) :
    ∃ h : (𝓞 K ⧸ ψ.conductor.finitePart)ˣ,
      finiteUnitsMap (𝔪 := ⟨𝔣₁, fun h0 ↦ ψ.conductor.finitePart_ne_bot
          (by rw [h0, ← Ideal.zero_eq_bot, zero_dvd_iff] at hdvd; exact hdvd),
            ψ.conductor.infinitePart⟩)
        (𝔫 := ψ.conductor) hdvd h = 1 ∧
      finiteChar ψ h ≠ 1 := by
  have h𝔣₁0 : 𝔣₁ ≠ ⊥ := fun h0 ↦
    ψ.conductor.finitePart_ne_bot
      (by rw [h0, ← Ideal.zero_eq_bot, zero_dvd_iff] at hdvd; exact hdvd)
  let 𝔫 : Modulus K := ⟨𝔣₁, h𝔣₁0, ψ.conductor.infinitePart⟩
  have h𝔫m : 𝔫 ∣ ψ.conductor := Modulus.dvd_iff.mpr ⟨hdvd, Finset.Subset.refl _⟩
  by_contra hall
  push Not at hall
  have hker : (classMap h𝔫m).ker ≤ ψ.character.ker := by
    intro d hd
    rw [MonoidHom.mem_ker] at hd ⊢
    have hcl : rayClassToClassGroup ψ.conductor d = 1 := by
      have hcomp : classMap (Modulus.one_dvd ψ.conductor) d =
          classMap (Modulus.one_dvd 𝔫) (classMap h𝔫m d) := by
        have h := congrArg (fun f : RayClassGroup ψ.conductor →* _ ↦ f d)
          (classMap_comp_classMap (Modulus.one_dvd 𝔫) h𝔫m)
        exact h.symm
      rw [rayClassToClassGroup_eq_oneEquivClassGroup_comp_classMap, MonoidHom.comp_apply,
        hcomp, hd, map_one, map_one]
    have hmem_range : d ∈ (residueSignRayClass ψ.conductor).range := by
      rw [range_residueSignRayClass]
      exact hcl
    obtain ⟨⟨u, s⟩, rfl⟩ := hmem_range
    rw [classMap_residueSignRayClass] at hd
    have hmem_ker : (finiteUnitsMap (𝔪 := 𝔫) (𝔫 := ψ.conductor) hdvd u, s) ∈
        (residueSignRayClass 𝔫).ker := by
      rw [MonoidHom.mem_ker]
      exact hd
    rw [ker_residueSignRayClass] at hmem_ker
    obtain ⟨ε, hε⟩ := hmem_ker
    let u₀ : (𝓞 K ⧸ ψ.conductor.finitePart)ˣ := (unitsResidueSignHom ψ.conductor ε).1
    have hs_eq : (unitsResidueSignHom ψ.conductor ε).2 = s := by
      have h2 := congrArg Prod.snd hε
      rw [unitsResidueSignHom_apply, residueSignHom_snd] at h2 ⊢
      funext w
      simpa [modulusSignHom_apply, coe_unitsToPrimeToSubgroup] using congrFun h2 w
    have hu_eq : finiteUnitsMap (𝔪 := 𝔫) (𝔫 := ψ.conductor) hdvd u₀ =
        finiteUnitsMap (𝔪 := 𝔫) (𝔫 := ψ.conductor) hdvd u := by
      have h1 := congrArg Prod.fst hε
      have h2 : finiteUnitsMap (𝔪 := 𝔫) (𝔫 := ψ.conductor) hdvd u₀ =
          (unitsResidueSignHom 𝔫 ε).1 := by
        simp only [u₀, unitsResidueSignHom_apply, residueSignHom_fst]
        have hinc : Subgroup.inclusion (primeToSubgroup_le_of_dvd (𝔪 := 𝔫) (𝔫 := ψ.conductor) hdvd)
            (unitsToPrimeToSubgroup ψ.conductor ε) = unitsToPrimeToSubgroup 𝔫 ε :=
          Subtype.ext
            ((coe_unitsToPrimeToSubgroup ψ.conductor ε).trans
              (coe_unitsToPrimeToSubgroup 𝔫 ε).symm)
        rw [finiteUnitsMap_residueHom (𝔪 := 𝔫) (𝔫 := ψ.conductor) hdvd, hinc]
      rw [h2, h1]
    have hquot_ker : finiteUnitsMap (𝔪 := 𝔫) (𝔫 := ψ.conductor) hdvd (u * u₀⁻¹) = 1 := by
      rw [map_mul, map_inv, hu_eq, mul_inv_cancel]
    have hε_one : residueSignRayClass ψ.conductor (u₀, s) = 1 := by
      rw [← hs_eq]
      have hmem' : (u₀, (unitsResidueSignHom ψ.conductor ε).2) ∈
          (residueSignRayClass ψ.conductor).ker := by
        rw [ker_residueSignRayClass]
        exact ⟨ε, (Prod.eta _).symm⟩
      exact hmem'
    have hd_eq : residueSignRayClass ψ.conductor (u, s) =
        residueSignRayClass ψ.conductor (u * u₀⁻¹, 1) := by
      rw [show (u, s) = (u * u₀⁻¹, 1) * (u₀, s) by ext <;> simp, map_mul, hε_one, mul_one]
    rw [hd_eq, ← finiteChar_apply]
    exact hall (u * u₀⁻¹) hquot_ker
  let φ : RayClassCharacter 𝔫 :=
    MonoidHom.liftOfSurjective (classMap h𝔫m) (classMap_surjective h𝔫m) ⟨ψ.character, hker⟩
  have hφ : φ.induced h𝔫m = ψ.character := MonoidHom.ext fun c ↦ by
    simp [RayClassCharacter.induced_apply, φ]
  have heq : 𝔫 = ψ.conductor :=
    (RayClassCharacter.isPrimitive_iff ψ.character).mp ψ.isPrimitive 𝔫 h𝔫m φ hφ
  exact hne (congrArg Modulus.finitePart heq)

/-- **Exact factorization of `rayClassGaussSum`**: for every `c ∈ 𝔠`,
`rayClassGaussSum ψ hT c = finiteCharExt ψ⁻¹ c * primitiveGaussSum ψ hT`. -/
theorem rayClassGaussSum_eq_mul_primitiveGaussSum (ψ : PrimitiveRayClassCharacter K)
    {𝔟 𝔠 : integralIdealsPrimeTo ψ.conductor} {δ : 𝓞 K}
    (hT : IsComplementaryTriple ψ.conductor 𝔟 𝔠 δ) {c : 𝓞 K} (hc : c ∈ (𝔠 : Ideal (𝓞 K))) :
    rayClassGaussSum ψ hT c = finiteCharExt ψ⁻¹ c * primitiveGaussSum ψ hT := by
  classical
  set 𝔣₀ := ψ.conductor.finitePart
  have h𝔟cop : (𝔟 : Ideal (𝓞 K)) ⊔ 𝔣₀ = ⊤ :=
    (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp 𝔟.2)).2
  have h𝔠cop : (𝔠 : Ideal (𝓞 K)) ⊔ 𝔣₀ = ⊤ :=
    (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp 𝔠.2)).2
  have h𝔟𝔠cop : ((𝔟 : Ideal (𝓞 K)) * (𝔠 : Ideal (𝓞 K))) ⊔ 𝔣₀ = ⊤ :=
    (IsCoprime.mul_left (Ideal.isCoprime_iff_sup_eq.mpr h𝔟cop)
      (Ideal.isCoprime_iff_sup_eq.mpr h𝔠cop)).sup_eq
  have hspan' : Ideal.span {δ} =
      (((𝔟 : Ideal (𝓞 K)) * (𝔠 : Ideal (𝓞 K))) * 𝔣₀) * differentIdeal ℤ (𝓞 K) := by
    rw [hT.2.2]
    ring
  by_cases hcu : IsUnit (Ideal.Quotient.mk 𝔣₀ c)
  · obtain ⟨v, hv⟩ := hcu
    rw [finiteCharExt_of_isUnit ψ⁻¹ hv.symm, primitiveGaussSum, rayClassGaussSum, rayClassGaussSum]
    set c₁ : 𝓞 K := (coprimeLift h𝔠cop 1 : 𝓞 K)
    have hc₁_mem : c₁ ∈ (𝔠 : Ideal (𝓞 K)) := (coprimeLift h𝔠cop 1).2
    have hc₁_mk : Ideal.Quotient.mk 𝔣₀ c₁ = 1 := quotientMk_coprimeLift h𝔠cop 1
    have hreidx : ∑' u : (𝓞 K ⧸ 𝔣₀)ˣ,
          (finiteChar ψ u : ℂ) *
            cexp (2 * Real.pi * I *
              (Algebra.trace ℚ K
                (((coprimeLift h𝔟cop (u : 𝓞 K ⧸ 𝔣₀) : 𝓞 K) : K) * (c : K) / (δ : K)) : ℝ)) =
        ∑' u : (𝓞 K ⧸ 𝔣₀)ˣ,
          (finiteChar ψ u : ℂ) *
            cexp (2 * Real.pi * I *
              (Algebra.trace ℚ K
                (((coprimeLift h𝔟cop ((u * v : _ˣ) : 𝓞 K ⧸ 𝔣₀) : 𝓞 K) : K) *
                  (c₁ : K) / (δ : K)) : ℝ)) := by
      refine tsum_congr fun u ↦ ?_
      congr 1
      have hsub : (coprimeLift h𝔟cop (u : 𝓞 K ⧸ 𝔣₀) : 𝓞 K) * c -
          (coprimeLift h𝔟cop ((u * v : _ˣ) : 𝓞 K ⧸ 𝔣₀) : 𝓞 K) * c₁ ∈
          ((𝔟 : Ideal (𝓞 K)) * (𝔠 : Ideal (𝓞 K))) * 𝔣₀ := by
        rw [← ideal_inf_eq_mul_of_sup_eq_top h𝔟𝔠cop]
        refine ⟨((𝔟 : Ideal (𝓞 K)) * (𝔠 : Ideal (𝓞 K))).sub_mem
          (Ideal.mul_mem_mul (coprimeLift h𝔟cop _).2 hc)
          (Ideal.mul_mem_mul (coprimeLift h𝔟cop _).2 hc₁_mem), ?_⟩
        exact Ideal.Quotient.eq.mp (by
          rw [map_mul, map_mul, quotientMk_coprimeLift, quotientMk_coprimeLift,
            ← hv, hc₁_mk, mul_one, Units.val_mul])
      have := cexp_two_pi_I_trace_eq_of_sub_mem hT.1 hspan' hsub
      simpa [map_mul] using this
    rw [hreidx]
    have hshift := (Equiv.mulRight v).tsum_eq fun w : (𝓞 K ⧸ 𝔣₀)ˣ ↦
      (finiteChar ψ (w * v⁻¹) : ℂ) *
        cexp (2 * Real.pi * I *
          (Algebra.trace ℚ K
            (((coprimeLift h𝔟cop (w : 𝓞 K ⧸ 𝔣₀) : 𝓞 K) : K) * (c₁ : K) / (δ : K)) : ℝ))
    simp only [Equiv.coe_mulRight, mul_inv_cancel_right] at hshift
    rw [hshift, ← tsum_mul_left]
    refine tsum_congr fun w ↦ ?_
    rw [map_mul, map_inv, Units.val_mul, finiteChar_inv]
    ring
  · rw [finiteCharExt_of_not_isUnit ψ⁻¹ hcu, zero_mul]
    have hsup_ne : Ideal.span {c} ⊔ 𝔣₀ ≠ ⊤ :=
      mt (isUnit_quotientMk_iff_sup_eq_top 𝔣₀ c).mpr hcu
    obtain ⟨𝔭, h𝔭max, hle⟩ := Ideal.exists_le_maximal _ hsup_ne
    have h𝔭_ne_bot : 𝔭 ≠ ⊥ := fun h0 ↦
      ψ.conductor.finitePart_ne_bot (le_bot_iff.mp (h0 ▸ le_sup_right.trans hle))
    have hc_mem_𝔭 : c ∈ 𝔭 := (Ideal.span_singleton_le_iff_mem 𝔭).mp (le_sup_left.trans hle)
    have h𝔭_dvd : 𝔭 ∣ 𝔣₀ := Ideal.dvd_iff_le.mpr (le_sup_right.trans hle)
    obtain ⟨𝔣₁, h𝔣₀_eq⟩ := h𝔭_dvd
    have h𝔣₁_dvd : 𝔣₁ ∣ 𝔣₀ := ⟨𝔭, by rw [h𝔣₀_eq, mul_comm]⟩
    have h𝔣₁_ne : 𝔣₁ ≠ 𝔣₀ := by
      intro heq
      have h1 : 𝔣₀ * ⊤ = 𝔣₀ * 𝔭 := by
        calc 𝔣₀ * ⊤ = 𝔣₀ := Ideal.mul_top 𝔣₀
          _ = 𝔭 * 𝔣₁ := h𝔣₀_eq
          _ = 𝔭 * 𝔣₀ := by rw [heq]
          _ = 𝔣₀ * 𝔭 := mul_comm _ _
      have htop : ⊤ = 𝔭 := mul_left_cancel₀ ψ.conductor.finitePart_ne_bot h1
      exact h𝔭max.ne_top htop.symm
    obtain ⟨h, hh_ker, hh_ne⟩ := exists_finiteChar_ne_one_of_strict_dvd ψ h𝔣₁_dvd h𝔣₁_ne
    have h𝔟𝔣₁ : (𝔟 : Ideal (𝓞 K)) ⊔ 𝔣₁ = ⊤ := by
      rw [eq_top_iff, ← h𝔟cop]
      exact sup_le_sup_left (Ideal.le_of_dvd h𝔣₁_dvd) _
    have h𝔠𝔭 : (𝔠 : Ideal (𝓞 K)) ⊔ 𝔭 = ⊤ := by
      rw [eq_top_iff, ← h𝔠cop]
      exact sup_le_sup_left (Ideal.le_of_dvd ⟨𝔣₁, h𝔣₀_eq⟩) _
    have hmul_eq : (finiteChar ψ h : ℂ) * rayClassGaussSum ψ hT c =
        rayClassGaussSum ψ hT c := by
      rw [rayClassGaussSum, ← tsum_mul_left]
      have hshift := (Equiv.mulLeft h).tsum_eq fun u : (𝓞 K ⧸ 𝔣₀)ˣ ↦
        (finiteChar ψ u : ℂ) *
          cexp (2 * Real.pi * I *
            (Algebra.trace ℚ K
              (((coprimeLift h𝔟cop (u : 𝓞 K ⧸ 𝔣₀) : 𝓞 K) : K) * (c : K) / (δ : K)) : ℝ))
      rw [← hshift]
      refine tsum_congr fun u ↦ ?_
      have hdiff_mem_𝔣₁ :
          (coprimeLift h𝔟cop ((h * u : _ˣ) : 𝓞 K ⧸ 𝔣₀) : 𝓞 K) -
            (coprimeLift h𝔟cop (u : 𝓞 K ⧸ 𝔣₀) : 𝓞 K) ∈ 𝔣₁ := by
        rw [← Ideal.Quotient.eq]
        have hfac : ∀ x : 𝓞 K, Ideal.Quotient.mk 𝔣₁ x =
            Ideal.Quotient.factor (Ideal.le_of_dvd h𝔣₁_dvd) (Ideal.Quotient.mk 𝔣₀ x) :=
          fun x ↦ rfl
        rw [hfac, hfac, quotientMk_coprimeLift, quotientMk_coprimeLift, Units.val_mul, map_mul]
        have hh1 : Ideal.Quotient.factor (Ideal.le_of_dvd h𝔣₁_dvd) (h : 𝓞 K ⧸ 𝔣₀) = 1 := by
          have hval := congrArg Units.val hh_ker
          rw [coe_finiteUnitsMap] at hval
          exact hval
        rw [hh1, one_mul]
      have hdiff_mem_𝔟𝔣₁ :
          (coprimeLift h𝔟cop ((h * u : _ˣ) : 𝓞 K ⧸ 𝔣₀) : 𝓞 K) -
            (coprimeLift h𝔟cop (u : 𝓞 K ⧸ 𝔣₀) : 𝓞 K) ∈ (𝔟 : Ideal (𝓞 K)) * 𝔣₁ := by
        rw [← ideal_inf_eq_mul_of_sup_eq_top h𝔟𝔣₁]
        exact ⟨(𝔟 : Ideal (𝓞 K)).sub_mem (coprimeLift h𝔟cop _).2 (coprimeLift h𝔟cop _).2,
          hdiff_mem_𝔣₁⟩
      have hc_mem_𝔠𝔭 : c ∈ (𝔠 : Ideal (𝓞 K)) * 𝔭 := by
        rw [← ideal_inf_eq_mul_of_sup_eq_top h𝔠𝔭]
        exact ⟨hc, hc_mem_𝔭⟩
      have hprod_mem :
          (coprimeLift h𝔟cop ((h * u : _ˣ) : 𝓞 K ⧸ 𝔣₀) : 𝓞 K) * c -
            (coprimeLift h𝔟cop (u : 𝓞 K ⧸ 𝔣₀) : 𝓞 K) * c ∈
          ((𝔟 : Ideal (𝓞 K)) * (𝔠 : Ideal (𝓞 K))) * 𝔣₀ := by
        rw [← sub_mul, show ((𝔟 : Ideal (𝓞 K)) * (𝔠 : Ideal (𝓞 K))) * 𝔣₀ =
            ((𝔟 : Ideal (𝓞 K)) * 𝔣₁) * ((𝔠 : Ideal (𝓞 K)) * 𝔭) by rw [h𝔣₀_eq]; ring]
        exact Ideal.mul_mem_mul hdiff_mem_𝔟𝔣₁ hc_mem_𝔠𝔭
      have hexp := (cexp_two_pi_I_trace_eq_of_sub_mem hT.1 hspan' hprod_mem).symm
      simp only [map_mul, Units.val_mul] at hexp
      simp only [Equiv.coe_mulLeft, map_mul, Units.val_mul]
      rw [hexp]
      ring
    have hsub0 : ((finiteChar ψ h : ℂ) - 1) * rayClassGaussSum ψ hT c = 0 := by
      rw [sub_mul, one_mul, hmul_eq, sub_self]
    have hne0 : (finiteChar ψ h : ℂ) - 1 ≠ 0 := by
      intro h0
      exact hh_ne (Units.ext (sub_eq_zero.mp h0))
    exact (mul_eq_zero.mp hsub0).resolve_left hne0

/-- **Parseval identity for primitive Gauss sums**:
`‖primitiveGaussSum ψ hT‖ = √(Ideal.absNorm ψ.conductor.finitePart)`. -/
theorem norm_primitiveGaussSum (ψ : PrimitiveRayClassCharacter K)
    {𝔟 𝔠 : integralIdealsPrimeTo ψ.conductor} {δ : 𝓞 K}
    (hT : IsComplementaryTriple ψ.conductor 𝔟 𝔠 δ) :
    ‖primitiveGaussSum ψ hT‖ = √(Ideal.absNorm ψ.conductor.finitePart : ℝ) := by
  classical
  set 𝔣₀ := ψ.conductor.finitePart
  have h𝔟cop : (𝔟 : Ideal (𝓞 K)) ⊔ 𝔣₀ = ⊤ :=
    (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp 𝔟.2)).2
  have h𝔠cop : (𝔠 : Ideal (𝓞 K)) ⊔ 𝔣₀ = ⊤ :=
    (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp 𝔠.2)).2
  have : Finite (𝓞 K ⧸ 𝔣₀) := Ideal.finiteQuotientOfFreeOfNeBot 𝔣₀ ψ.conductor.finitePart_ne_bot
  cases nonempty_fintype (𝓞 K ⧸ 𝔣₀)
  cases nonempty_fintype (𝓞 K ⧸ 𝔣₀)ˣ
  -- Evaluate `∑ q : 𝓞 K ⧸ 𝔣₀, ‖rayClassGaussSum ψ hT (coprimeLift h𝔠cop q)‖^2` in two ways.
  have hway1 : ∑ q : 𝓞 K ⧸ 𝔣₀, (‖rayClassGaussSum ψ hT (coprimeLift h𝔠cop q : 𝓞 K)‖ ^ 2 : ℂ) =
      (Fintype.card (𝓞 K ⧸ 𝔣₀)ˣ : ℂ) * (‖primitiveGaussSum ψ hT‖ ^ 2 : ℂ) := by
    have hterm (q : 𝓞 K ⧸ 𝔣₀) :
        (‖rayClassGaussSum ψ hT (coprimeLift h𝔠cop q : 𝓞 K)‖ ^ 2 : ℂ) =
          if IsUnit q then (‖primitiveGaussSum ψ hT‖ ^ 2 : ℂ) else 0 := by
      rw [rayClassGaussSum_eq_mul_primitiveGaussSum ψ hT (coprimeLift h𝔠cop q).2, norm_mul]
      by_cases hq : IsUnit q
      · obtain ⟨v, hv⟩ := hq
        have hmk : Ideal.Quotient.mk 𝔣₀ (coprimeLift h𝔠cop q : 𝓞 K) = v := by
          rw [quotientMk_coprimeLift, hv]
        simp only [show IsUnit q from ⟨v, hv⟩, ↓reduceIte]
        rw [finiteCharExt_of_isUnit ψ⁻¹ hmk, norm_finiteChar_eq_one, one_mul]
      · have hmk : ¬ IsUnit (Ideal.Quotient.mk 𝔣₀ (coprimeLift h𝔠cop q : 𝓞 K)) := by
          rwa [quotientMk_coprimeLift]
        simp only [hq, ↓reduceIte]
        rw [finiteCharExt_of_not_isUnit ψ⁻¹ hmk, norm_zero, zero_mul]
        norm_num
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : (Finset.univ.filter (fun q : 𝓞 K ⧸ 𝔣₀ ↦ IsUnit q)).card =
        Fintype.card (𝓞 K ⧸ 𝔣₀)ˣ := by
      refine Finset.card_bij (fun q hq ↦ (Finset.mem_filter.mp hq).2.unit)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro q₁ hq₁ q₂ hq₂ heq
        have h1 := congrArg Units.val heq
        simpa [IsUnit.unit_spec] using h1
      · intro u _
        exact ⟨(u : 𝓞 K ⧸ 𝔣₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩,
          Units.ext (IsUnit.unit_spec u.isUnit)⟩
    exact_mod_cast hcard
  have hway2 : ∑ q : 𝓞 K ⧸ 𝔣₀, (‖rayClassGaussSum ψ hT (coprimeLift h𝔠cop q : 𝓞 K)‖ ^ 2 : ℂ) =
      (Fintype.card (𝓞 K ⧸ 𝔣₀)ˣ : ℂ) * (Fintype.card (𝓞 K ⧸ 𝔣₀) : ℂ) := by
    let e (u : (𝓞 K ⧸ 𝔣₀)ˣ) (q : 𝓞 K ⧸ 𝔣₀) : ℂ :=
      cexp (2 * Real.pi * I *
        (Algebra.trace ℚ K
          (((coprimeLift h𝔟cop (u : 𝓞 K ⧸ 𝔣₀) : 𝓞 K) : K) *
            ((coprimeLift h𝔠cop q : 𝓞 K) : K) / (δ : K)) : ℝ))
    have hspan' : Ideal.span {δ} =
        ((𝔟 : Ideal (𝓞 K)) * (𝔠 : Ideal (𝓞 K)) * 𝔣₀) * differentIdeal ℤ (𝓞 K) := by
      rw [hT.2.2]
      ring
    have hexpand (q : 𝓞 K ⧸ 𝔣₀) :
        (‖rayClassGaussSum ψ hT (coprimeLift h𝔠cop q : 𝓞 K)‖ ^ 2 : ℂ) =
          ∑ u : (𝓞 K ⧸ 𝔣₀)ˣ, ∑ v : (𝓞 K ⧸ 𝔣₀)ˣ,
            (finiteChar ψ u : ℂ) * conj (finiteChar ψ v : ℂ) * (e u q * conj (e v q)) := by
      have hnsq : (‖rayClassGaussSum ψ hT (coprimeLift h𝔠cop q : 𝓞 K)‖ ^ 2 : ℂ) =
          rayClassGaussSum ψ hT (coprimeLift h𝔠cop q : 𝓞 K) *
            conj (rayClassGaussSum ψ hT (coprimeLift h𝔠cop q : 𝓞 K)) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        norm_cast
      rw [hnsq, rayClassGaussSum, tsum_fintype, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [map_mul]
      dsimp only [e]
      ring
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    have hswap : (∑ u : (𝓞 K ⧸ 𝔣₀)ˣ, ∑ q : 𝓞 K ⧸ 𝔣₀, ∑ v : (𝓞 K ⧸ 𝔣₀)ˣ,
          (finiteChar ψ u : ℂ) * conj (finiteChar ψ v : ℂ) * (e u q * conj (e v q))) =
        ∑ u : (𝓞 K ⧸ 𝔣₀)ˣ, ∑ v : (𝓞 K ⧸ 𝔣₀)ˣ,
          (finiteChar ψ u : ℂ) * conj (finiteChar ψ v : ℂ) *
            ∑ q : 𝓞 K ⧸ 𝔣₀, e u q * conj (e v q) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hswap]
    -- Show `∑ q, e u q * conj (e v q)` equals `card (𝓞 K ⧸ 𝔣₀)` if `u = v` else `0`.
    have horth (u v : (𝓞 K ⧸ 𝔣₀)ˣ) :
        ∑ q : 𝓞 K ⧸ 𝔣₀, e u q * conj (e v q) =
          if u = v then (Fintype.card (𝓞 K ⧸ 𝔣₀) : ℂ) else 0 := by
      let φ : (𝓞 K ⧸ 𝔣₀) → ℂ := fun q ↦ e u q * conj (e v q)
      have hφ_eq (q : 𝓞 K ⧸ 𝔣₀) : φ q =
          cexp (2 * Real.pi * I *
            (Algebra.trace ℚ K
              ((((coprimeLift h𝔟cop (u : 𝓞 K ⧸ 𝔣₀) : 𝓞 K) -
                (coprimeLift h𝔟cop (v : 𝓞 K ⧸ 𝔣₀) : 𝓞 K) : 𝓞 K) : K) *
                ((coprimeLift h𝔠cop q : 𝓞 K) : K) / (δ : K)) : ℝ)) := by
        dsimp only [φ, e]
        rw [← Complex.exp_conj, ← Complex.exp_add]
        congr 1
        simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
        set t₁ : ℚ := Algebra.trace ℚ K
          (((coprimeLift h𝔟cop (u : 𝓞 K ⧸ 𝔣₀) : 𝓞 K) : K) *
            ((coprimeLift h𝔠cop q : 𝓞 K) : K) / (δ : K))
        set t₂ : ℚ := Algebra.trace ℚ K
          (((coprimeLift h𝔟cop (v : 𝓞 K ⧸ 𝔣₀) : 𝓞 K) : K) *
            ((coprimeLift h𝔠cop q : 𝓞 K) : K) / (δ : K))
        have hsub : t₁ - t₂ = Algebra.trace ℚ K
            ((((coprimeLift h𝔟cop (u : 𝓞 K ⧸ 𝔣₀) : 𝓞 K) -
              (coprimeLift h𝔟cop (v : 𝓞 K ⧸ 𝔣₀) : 𝓞 K) : 𝓞 K) : K) *
              ((coprimeLift h𝔠cop q : 𝓞 K) : K) / (δ : K)) := by
          dsimp only [t₁, t₂]
          rw [← map_sub]
          congr 1
          push_cast
          ring
        have hsubC : ((t₁ : ℝ) : ℂ) - ((t₂ : ℝ) : ℂ) =
            ((Algebra.trace ℚ K
              ((((coprimeLift h𝔟cop (u : 𝓞 K ⧸ 𝔣₀) : 𝓞 K) -
                (coprimeLift h𝔟cop (v : 𝓞 K ⧸ 𝔣₀) : 𝓞 K) : 𝓞 K) : K) *
                ((coprimeLift h𝔠cop q : 𝓞 K) : K) / (δ : K)) : ℝ) : ℂ) := by
          exact_mod_cast hsub
        calc 2 * Real.pi * I * ((t₁ : ℝ) : ℂ) + 2 * Real.pi * (-I) * ((t₂ : ℝ) : ℂ)
            = 2 * Real.pi * I * (((t₁ : ℝ) : ℂ) - ((t₂ : ℝ) : ℂ)) := by ring
          _ = _ := by rw [hsubC]
      have hφ_add (q₁ q₂ : 𝓞 K ⧸ 𝔣₀) : φ (q₁ + q₂) = φ q₁ * φ q₂ := by
        rw [hφ_eq, hφ_eq, hφ_eq, ← Complex.exp_add]
        have hsub : (coprimeLift h𝔠cop (q₁ + q₂) : 𝓞 K) -
            ((coprimeLift h𝔠cop q₁ : 𝓞 K) + (coprimeLift h𝔠cop q₂ : 𝓞 K)) ∈
            (𝔠 : Ideal (𝓞 K)) * 𝔣₀ := by
          rw [← ideal_inf_eq_mul_of_sup_eq_top h𝔠cop]
          refine ⟨(𝔠 : Ideal (𝓞 K)).sub_mem (coprimeLift h𝔠cop _).2
            ((𝔠 : Ideal (𝓞 K)).add_mem (coprimeLift h𝔠cop _).2 (coprimeLift h𝔠cop _).2), ?_⟩
          exact Ideal.Quotient.eq.mp (by
            rw [map_add, quotientMk_coprimeLift, quotientMk_coprimeLift, quotientMk_coprimeLift])
        set d : 𝓞 K := (coprimeLift h𝔟cop (u : 𝓞 K ⧸ 𝔣₀) : 𝓞 K) -
          (coprimeLift h𝔟cop (v : 𝓞 K ⧸ 𝔣₀) : 𝓞 K)
        have hd_mem : d ∈ (𝔟 : Ideal (𝓞 K)) :=
          (𝔟 : Ideal (𝓞 K)).sub_mem (coprimeLift h𝔟cop _).2 (coprimeLift h𝔟cop _).2
        have hmul_sub : d * (coprimeLift h𝔠cop (q₁ + q₂) : 𝓞 K) -
            d * ((coprimeLift h𝔠cop q₁ : 𝓞 K) + (coprimeLift h𝔠cop q₂ : 𝓞 K)) ∈
            (𝔟 : Ideal (𝓞 K)) * (𝔠 : Ideal (𝓞 K)) * 𝔣₀ := by
          rw [← mul_sub, mul_assoc]
          exact Ideal.mul_mem_mul hd_mem hsub
        have hcexp := cexp_two_pi_I_trace_eq_of_sub_mem hT.1 hspan' hmul_sub
        rw [show ((d : K) * ((coprimeLift h𝔠cop (q₁ + q₂) : 𝓞 K) : K) / (δ : K)) =
            ((d * (coprimeLift h𝔠cop (q₁ + q₂) : 𝓞 K) : 𝓞 K) : K) / (δ : K) by push_cast; rfl,
          hcexp]
        congr 1
        have hadd : Algebra.trace ℚ K
            (((d * ((coprimeLift h𝔠cop q₁ : 𝓞 K) + (coprimeLift h𝔠cop q₂ : 𝓞 K)) : 𝓞 K) : K) /
              (δ : K)) =
            Algebra.trace ℚ K ((d : K) * ((coprimeLift h𝔠cop q₁ : 𝓞 K) : K) / (δ : K)) +
            Algebra.trace ℚ K ((d : K) * ((coprimeLift h𝔠cop q₂ : 𝓞 K) : K) / (δ : K)) := by
          rw [← map_add]
          congr 1
          push_cast
          ring
        have haddC :
            ((Algebra.trace ℚ K
              (((d * ((coprimeLift h𝔠cop q₁ : 𝓞 K) + (coprimeLift h𝔠cop q₂ : 𝓞 K)) : 𝓞 K) : K) /
                (δ : K)) : ℝ) : ℂ) =
            ((Algebra.trace ℚ K
                ((d : K) * ((coprimeLift h𝔠cop q₁ : 𝓞 K) : K) / (δ : K)) : ℝ) : ℂ) +
            ((Algebra.trace ℚ K
                ((d : K) * ((coprimeLift h𝔠cop q₂ : 𝓞 K) : K) / (δ : K)) : ℝ) : ℂ) := by
          exact_mod_cast hadd
        rw [haddC, mul_add]
      by_cases huv : u = v
      · subst huv
        simp only [↓reduceIte]
        have hall1 (q : 𝓞 K ⧸ 𝔣₀) : φ q = 1 := by
          rw [hφ_eq]
          simp
        simp_rw [show ∀ q, e u q * conj (e u q) = φ q from fun _ ↦ rfl, hall1]
        simp
      · simp only [huv, ↓reduceIte]
        -- Show `∃ q₀, φ q₀ ≠ 1`.
        have hex : ∃ q₀ : 𝓞 K ⧸ 𝔣₀, φ q₀ ≠ 1 := by
          by_contra hall1
          push Not at hall1
          set d : 𝓞 K := (coprimeLift h𝔟cop (u : 𝓞 K ⧸ 𝔣₀) : 𝓞 K) -
            (coprimeLift h𝔟cop (v : 𝓞 K ⧸ 𝔣₀) : 𝓞 K)
          have htrace_int (c : 𝓞 K) (hc : c ∈ (𝔠 : Ideal (𝓞 K))) :
              ∃ n : ℤ, (n : ℚ) = Algebra.trace ℚ K ((d : K) * (c : K) / (δ : K)) := by
            let q := Ideal.Quotient.mk 𝔣₀ c
            have hsub : c - (coprimeLift h𝔠cop q : 𝓞 K) ∈ (𝔠 : Ideal (𝓞 K)) * 𝔣₀ := by
              rw [← ideal_inf_eq_mul_of_sup_eq_top h𝔠cop]
              exact ⟨(𝔠 : Ideal (𝓞 K)).sub_mem hc (coprimeLift h𝔠cop q).2,
                Ideal.Quotient.eq.mp (quotientMk_coprimeLift h𝔠cop q).symm⟩
            have hd_mem : d ∈ (𝔟 : Ideal (𝓞 K)) :=
              (𝔟 : Ideal (𝓞 K)).sub_mem (coprimeLift h𝔟cop _).2 (coprimeLift h𝔟cop _).2
            have hmul_sub : d * c - d * (coprimeLift h𝔠cop q : 𝓞 K) ∈
                (𝔟 : Ideal (𝓞 K)) * (𝔠 : Ideal (𝓞 K)) * 𝔣₀ := by
              rw [← mul_sub, mul_assoc]
              exact Ideal.mul_mem_mul hd_mem hsub
            have hcexp := cexp_two_pi_I_trace_eq_of_sub_mem hT.1 hspan' hmul_sub
            have h1 : cexp (2 * Real.pi * I *
                (Algebra.trace ℚ K ((d : K) * (c : K) / (δ : K)) : ℝ)) = 1 := by
              have hq1 := hall1 q
              rw [hφ_eq] at hq1
              simpa [d, map_mul] using hcexp.trans hq1
            rw [Complex.exp_eq_one_iff] at h1
            obtain ⟨n, hn⟩ := h1
            have hnR : (Algebra.trace ℚ K ((d : K) * (c : K) / (δ : K)) : ℝ) = (n : ℝ) := by
              have h2piI : (2 : ℂ) * Real.pi * I ≠ 0 := by
                simp [Real.pi_ne_zero, Complex.I_ne_zero]
              have hC : ((Algebra.trace ℚ K ((d : K) * (c : K) / (δ : K)) : ℝ) : ℂ) = (n : ℂ) := by
                apply mul_left_cancel₀ h2piI
                calc (2 : ℂ) * Real.pi * I * _ = (n : ℂ) * (2 * Real.pi * I) := hn
                  _ = (2 : ℂ) * Real.pi * I * (n : ℂ) := by ring
              exact_mod_cast hC
            exact ⟨n, by exact_mod_cast hnR.symm⟩
          -- Hence `d / δ ∈ FractionalIdeal.dual ℤ ℚ 𝔠 = (𝔠 * 𝔇_K)⁻¹`, so `d ∈ 𝔟 * 𝔣₀ ≤ 𝔣₀`!
          have h𝔠0 : ((𝔠 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
            rw [ne_eq, FractionalIdeal.coeIdeal_eq_zero]
            exact (Modulus.isCoprimeTo_iff_sup_eq_top.mp
              (Modulus.mem_integralIdealsPrimeTo.mp 𝔠.2)).1
          have hdual_mem : (d : K) / (δ : K) ∈
              FractionalIdeal.dual ℤ ℚ ((𝔠 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
            rw [FractionalIdeal.mem_dual h𝔠0]
            intro y hy
            obtain ⟨c, hc, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hy
            obtain ⟨n, hn⟩ := htrace_int c hc
            refine ⟨n, ?_⟩
            have hmul : (d : K) / (δ : K) * algebraMap (𝓞 K) K c =
                (d : K) * (c : K) / (δ : K) := by
              change (d : K) / (δ : K) * (c : K) = (d : K) * (c : K) / (δ : K)
              ring
            simpa [Algebra.traceForm_apply, hmul] using hn
          have hdual_eq : FractionalIdeal.dual ℤ ℚ ((𝔠 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) =
              (((𝔠 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
                ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))⁻¹ := by
            rw [FractionalIdeal.dual_eq_mul_inv, coeIdeal_differentIdeal ℤ ℚ K (𝓞 K), mul_inv,
              mul_comm, inv_inv]
          rw [hdual_eq] at hdual_mem
          have hδK : (δ : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hT.1
          have hspanF : FractionalIdeal.spanSingleton (𝓞 K)⁰ (δ : K) =
              ((𝔟 : Ideal (𝓞 K)) * 𝔣₀ : FractionalIdeal (𝓞 K)⁰ K) *
                (((𝔠 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
                  ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)) := by
            rw [← FractionalIdeal.coeIdeal_span_singleton, hT.2.2]
            simp only [FractionalIdeal.coeIdeal_mul]
            ring
          have hcd0 : ((𝔠 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
              ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
            mul_ne_zero h𝔠0 (by
              rw [ne_eq, FractionalIdeal.coeIdeal_eq_zero]
              exact differentIdeal_ne_bot)
          have hd_frac : (d : K) ∈ (((𝔟 : Ideal (𝓞 K)) * 𝔣₀ : Ideal (𝓞 K)) :
              FractionalIdeal (𝓞 K)⁰ K) := by
            have hmul := FractionalIdeal.mul_mem_mul
              (FractionalIdeal.mem_spanSingleton_self (𝓞 K)⁰ (δ : K)) hdual_mem
            rw [hspanF, mul_assoc, mul_inv_cancel₀ hcd0, mul_one, mul_div_cancel₀ _ hδK] at hmul
            simpa [FractionalIdeal.coeIdeal_mul] using hmul
          have hd_in : d ∈ (𝔟 : Ideal (𝓞 K)) * 𝔣₀ := by
            obtain ⟨d', hd', hdd'⟩ := (FractionalIdeal.mem_coeIdeal _).mp hd_frac
            have heq : d' = d := Subtype.ext hdd'
            exact heq ▸ hd'
          have hd_𝔣₀ : d ∈ 𝔣₀ := Ideal.mul_le_right hd_in
          have hmk_eq : (u : 𝓞 K ⧸ 𝔣₀) = (v : 𝓞 K ⧸ 𝔣₀) := by
            have h0 := Ideal.Quotient.eq.mpr hd_𝔣₀
            rwa [quotientMk_coprimeLift, quotientMk_coprimeLift] at h0
          exact huv (Units.ext hmk_eq)
        obtain ⟨q₀, hq₀⟩ := hex
        have hsum_eq : φ q₀ * ∑ q : 𝓞 K ⧸ 𝔣₀, φ q = ∑ q : 𝓞 K ⧸ 𝔣₀, φ q := by
          rw [Finset.mul_sum]
          have h1 : ∑ q : 𝓞 K ⧸ 𝔣₀, φ q₀ * φ q = ∑ q : 𝓞 K ⧸ 𝔣₀, φ (q₀ + q) :=
            Finset.sum_congr rfl fun q _ ↦ (hφ_add q₀ q).symm
          rw [h1]
          exact Equiv.sum_comp (Equiv.addLeft q₀) φ
        have h0 : (φ q₀ - 1) * ∑ q : 𝓞 K ⧸ 𝔣₀, φ q = 0 := by
          rw [sub_mul, one_mul, hsum_eq, sub_self]
        exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hq₀)
    simp_rw [horth]
    have hdiag : (∑ u : (𝓞 K ⧸ 𝔣₀)ˣ, ∑ v : (𝓞 K ⧸ 𝔣₀)ˣ,
        (finiteChar ψ u : ℂ) * conj (finiteChar ψ v : ℂ) *
          if u = v then (Fintype.card (𝓞 K ⧸ 𝔣₀) : ℂ) else 0) =
        ∑ u : (𝓞 K ⧸ 𝔣₀)ˣ, (Fintype.card (𝓞 K ⧸ 𝔣₀) : ℂ) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_finiteChar_eq_one]
      norm_num
    rw [hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard_pos : 0 < Fintype.card (𝓞 K ⧸ 𝔣₀)ˣ := Fintype.card_pos_iff.mpr ⟨1⟩
  have hcard_ne : (Fintype.card (𝓞 K ⧸ 𝔣₀)ˣ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  have hsqC : (‖primitiveGaussSum ψ hT‖ ^ 2 : ℂ) = (Fintype.card (𝓞 K ⧸ 𝔣₀) : ℂ) :=
    mul_left_cancel₀ hcard_ne (hway1.symm.trans hway2)
  have hsqR : ‖primitiveGaussSum ψ hT‖ ^ 2 = (Ideal.absNorm 𝔣₀ : ℝ) := by
    have h1 : ‖primitiveGaussSum ψ hT‖ ^ 2 = (Fintype.card (𝓞 K ⧸ 𝔣₀) : ℝ) := by
      exact_mod_cast hsqC
    rw [h1, Ideal.absNorm_eq_natCard, Nat.card_eq_fintype_card]
  rw [← Real.sqrt_sq (norm_nonneg _), hsqR]

end TauCeti.LFunctions
