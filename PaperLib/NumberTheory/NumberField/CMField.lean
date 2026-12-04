module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import TauCeti.RingTheory.DedekindDomain.PrimesAbove

/-!
# CM-Fields, Unit-Circle Generators, and Quadratic Unit Quotients

This module develops foundational theory for CM number fields and quadratic number-field
extensions:

1. **Archimedean unit-circle subgroup** (`NumberField.unitCircleSubgroup`): units of norm `1` at
   all complex embeddings / infinite places, Kronecker integrality criterion, and subfield
   invariance.
2. **Shimura's characterization** (`NumberField.isCMField_iff_exists_aut_isConj`,
   `NumberField.isCMField_iff_exists_aut_conj`): existence of a nontrivial `ℚ`-automorphism
   intertwining every complex embedding with complex conjugation.
3. **Composita of CM-fields** (`NumberField.IsCMField.sup`, `NumberField.IsCMField.finset_sup`):
   closure of CM subfields under binary and nonempty finite joins.
4. **Blanksby–Loxton theorem** (`NumberField.isCMField_iff_exists_adjoin_mem_unitCircleSubgroup`):
   for `[K : ℚ] > 1`, `IsCMField K` iff `K = ℚ(α)` for some `α ∈ unitCircleSubgroup K`.
5. **Brandis's theorem** (`NumberField.exists_prime_split_not_mem_of_isQuadraticExtension`,
   `NumberField.not_fg_units_quot_of_isQuadraticExtension`,
   `NumberField.not_subgroup_fg_top_units_quot_of_isQuadraticExtension`): infinitely many primes
   split nontrivially in a quadratic extension `K / k`, so `Kˣ / kˣ` is not finitely generated.
6. **Witnesses** (`NumberField.IsCMField.of_cyclotomicField`,
   `NumberField.cyclotomicField_four_cm_witness`, `NumberField.not_isCMField_rat`,
   `NumberField.mem_unitCircleSubgroup_rat_iff`).

## Main declarations

- `NumberField.unitCircleSubgroup`, `NumberField.unitCircleSubgroup_def`,
  `NumberField.mem_unitCircleSubgroup_iff_complexEmbedding`,
  `NumberField.mem_unitCircleSubgroup_iff_infinitePlace`,
  `NumberField.neg_one_mem_unitCircleSubgroup`,
  `NumberField.mem_unitCircleSubgroup_of_isOfFinOrder`,
  `NumberField.mem_unitCircleSubgroup_and_isIntegral_iff_isOfFinOrder`,
  `NumberField.mem_unitCircleSubgroup_algebraMap_iff`,
  `NumberField.mem_unitCircleSubgroup_subfield_iff`
- `NumberField.isCMField_iff_exists_aut_isConj`, `NumberField.isCMField_iff_exists_aut_conj`
- `NumberField.IsCMField.sup`, `NumberField.IsCMField.finset_sup`
- `NumberField.isCMField_iff_exists_adjoin_mem_unitCircleSubgroup`
- `NumberField.exists_prime_split_not_mem_of_isQuadraticExtension`,
  `NumberField.not_fg_units_quot_of_isQuadraticExtension`,
  `NumberField.not_subgroup_fg_top_units_quot_of_isQuadraticExtension`
- `NumberField.IsCMField.of_cyclotomicField`, `NumberField.cyclotomicField_four_cm_witness`,
  `NumberField.not_isCMField_rat`, `NumberField.mem_unitCircleSubgroup_rat_iff`
-/

@[expose] public section

open scoped IntermediateField NumberField nonZeroDivisors

open Algebra IsDedekindDomain NumberField

namespace NumberField

/-! ### 1. Archimedean unit-circle subgroup (`NumberField.unitCircleSubgroup`) -/

section UnitCircleSubgroup

/-- The subgroup of `Kˣ` consisting of nonzero elements of norm `1` under every complex
embedding `φ : K →+* ℂ`. -/
def unitCircleSubgroup (K : Type*) [Field K] : Subgroup Kˣ where
  carrier := {α : Kˣ | ∀ φ : K →+* ℂ, ‖φ (α : K)‖ = 1}
  one_mem' φ := by simp
  mul_mem' {α β} hα hβ φ := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, map_mul, norm_mul] at hα hβ ⊢
    rw [hα φ, hβ φ, mul_one]
  inv_mem' {α} hα φ := by
    simp only [Set.mem_ofPred_eq, Units.val_inv_eq_inv_val, map_inv₀, _root_.norm_inv] at hα ⊢
    rw [hα φ, inv_one]

/-- Definitional unfolding of `NumberField.unitCircleSubgroup` as a set of units. -/
theorem unitCircleSubgroup_def (K : Type*) [Field K] :
    (unitCircleSubgroup K : Set Kˣ) = {α : Kˣ | ∀ φ : K →+* ℂ, ‖φ (α : K)‖ = 1} := rfl

section

variable {K : Type*} [Field K]

/-- Membership in `unitCircleSubgroup K` in terms of complex embeddings. -/
@[simp, grind =]
theorem mem_unitCircleSubgroup_iff_complexEmbedding {α : Kˣ} :
    α ∈ unitCircleSubgroup K ↔ ∀ φ : K →+* ℂ, ‖φ (α : K)‖ = 1 := Iff.rfl

/-- `-1` belongs to `unitCircleSubgroup K`. -/
theorem neg_one_mem_unitCircleSubgroup : (-1 : Kˣ) ∈ unitCircleSubgroup K := by simp

/-- Membership in `unitCircleSubgroup K` in terms of infinite places. -/
theorem mem_unitCircleSubgroup_iff_infinitePlace {α : Kˣ} :
    α ∈ unitCircleSubgroup K ↔ ∀ v : InfinitePlace K, v (α : K) = 1 :=
  (InfinitePlace.eq_iff_eq (α : K) 1).symm

/-- Every element of finite order in `Kˣ` lies in `unitCircleSubgroup K`. -/
theorem mem_unitCircleSubgroup_of_isOfFinOrder {α : Kˣ} (hα : IsOfFinOrder α) :
    α ∈ unitCircleSubgroup K := by
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hα
  intro φ
  have hnorm : ‖φ (α : K)‖ ^ n = 1 := by
    rw [← norm_pow, ← map_pow, ← Units.val_pow_eq_pow_val, hpow, Units.val_one, map_one, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp hnorm

end

variable {K : Type*} [Field K] [NumberField K]

/-- Kronecker characterization: a unit `α : Kˣ` lies in `unitCircleSubgroup K` and is integral
over `ℤ` if and only if `α` has finite order. -/
theorem mem_unitCircleSubgroup_and_isIntegral_iff_isOfFinOrder {α : Kˣ} :
    α ∈ unitCircleSubgroup K ∧ IsIntegral ℤ (α : K) ↔ IsOfFinOrder α := by
  refine ⟨fun ⟨hmem, hint⟩ ↦ ?_, fun hfin ↦ ⟨mem_unitCircleSubgroup_of_isOfFinOrder hfin, ?_⟩⟩
  · obtain ⟨n, hn, hpow⟩ := Embeddings.pow_eq_one_of_norm_eq_one K ℂ hint hmem
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, Units.ext (by simpa using hpow)⟩
  · obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    refine ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C 1 hn.ne', ?_⟩
    simp [show (α : K) ^ n = 1 by simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hpow]

/-- Invariance of `unitCircleSubgroup` under arbitrary field extensions of number fields. -/
theorem mem_unitCircleSubgroup_algebraMap_iff {L : Type*} [Field L] [NumberField L]
    [Algebra L K] {α : Lˣ} :
    Units.map (algebraMap L K).toMonoidHom α ∈ unitCircleSubgroup K ↔ α ∈ unitCircleSubgroup L := by
  refine ⟨fun h ψ ↦ ?_, fun h φ ↦ ?_⟩
  · have : Algebra.IsAlgebraic L K := Algebra.IsAlgebraic.of_finite L K
    simpa [ComplexEmbedding.lift_algebraMap_apply] using h (ComplexEmbedding.lift K ψ)
  · simpa using h (φ.comp (algebraMap L K))

/-- Invariance of `unitCircleSubgroup` under restriction to an intermediate field
`L : IntermediateField ℚ K`. -/
theorem mem_unitCircleSubgroup_subfield_iff {L : IntermediateField ℚ K} {α : Lˣ} :
    α ∈ unitCircleSubgroup L ↔ Units.map L.val.toMonoidHom α ∈ unitCircleSubgroup K :=
  (mem_unitCircleSubgroup_algebraMap_iff (K := K) (L := L)).symm

end UnitCircleSubgroup

/-! ### 2. Shimura's characterization of CM-fields -/

section Shimura

private lemma isCMField_of_exists_aut_isConj {K : Type*} [Field K] [NumberField K]
    (h : ∃ τ : K ≃ₐ[ℚ] K, τ ≠ 1 ∧ ∀ σ : K →+* ℂ, ComplexEmbedding.IsConj σ τ) :
    IsCMField K := by
  obtain ⟨τ, hτne, hτconj⟩ := h
  let σ₀ : K →+* ℂ := Classical.arbitrary (K →+* ℂ)
  let H : Subgroup (K ≃ₐ[ℚ] K) := Subgroup.zpowers τ
  have hcard : Nat.card H = 2 := by
    rw [Nat.card_zpowers, ComplexEmbedding.orderOf_isConj_two_of_ne_one (hτconj σ₀) hτne]
  let F : IntermediateField ℚ K := IntermediateField.fixedField H
  have hquad : IsQuadraticExtension F K :=
    ⟨by rw [IntermediateField.finrank_fixedField_eq_card, hcard]⟩
  have htr : IsTotallyReal F := ⟨fun w ↦ by
    have : Algebra.IsAlgebraic F K := Algebra.IsAlgebraic.of_finite F K
    obtain ⟨W, rfl⟩ := InfinitePlace.comap_surjective (K := K) w
    dsimp only
    rw [← W.mk_embedding, InfinitePlace.comap_mk, InfinitePlace.isReal_mk_iff,
      ComplexEmbedding.isReal_iff]
    ext x
    have hxfix : τ (x : K) = x :=
      (IntermediateField.mem_fixedField_iff H (x : K)).mp x.prop τ (Subgroup.mem_zpowers τ)
    have hconj := (hτconj W.embedding).eq (x : K)
    rw [hxfix] at hconj
    simpa [ComplexEmbedding.conjugate_coe_eq] using hconj.symm⟩
  have htc : IsTotallyComplex K := ⟨fun w ↦ by
    rw [← InfinitePlace.not_isReal_iff_isComplex, InfinitePlace.isReal_iff]
    exact (ComplexEmbedding.isConj_ne_one_iff (hτconj w.embedding)).mp hτne⟩
  exact IsCMField.ofCMExtension F K

/-- **Shimura's characterization of CM-fields**: a number field `K` is a CM-field if and only if
there exists a nontrivial `ℚ`-automorphism `τ : K ≃ₐ[ℚ] K` such that `ComplexEmbedding.IsConj σ τ`
for every complex embedding `σ : K →+* ℂ`. -/
theorem isCMField_iff_exists_aut_isConj (K : Type*) [Field K] [NumberField K] :
    IsCMField K ↔ ∃ τ : K ≃ₐ[ℚ] K, τ ≠ 1 ∧ ∀ σ : K →+* ℂ, ComplexEmbedding.IsConj σ τ := by
  refine ⟨fun hcm ↦ ?_, isCMField_of_exists_aut_isConj⟩
  refine ⟨(IsCMField.complexConj K).restrictScalars ℚ, fun heq ↦ ?_, fun σ ↦ ?_⟩
  · exact IsCMField.complexConj_ne_one K (AlgEquiv.ext fun x ↦ DFunLike.congr_fun heq x)
  · exact RingHom.ext fun x ↦ (IsCMField.complexEmbedding_complexConj K σ x).symm

/-- **Shimura's characterization of CM-fields (explicit conjugation form)**: a number field `K`
is a CM-field if and only if there exists a nontrivial `ℚ`-automorphism `τ : K ≃ₐ[ℚ] K` such that
`σ (τ x) = star (σ x)` for every `σ : K →+* ℂ` and `x : K`. -/
theorem isCMField_iff_exists_aut_conj (K : Type*) [Field K] [NumberField K] :
    IsCMField K ↔
      ∃ τ : K ≃ₐ[ℚ] K, τ ≠ 1 ∧ ∀ σ : K →+* ℂ, ∀ x : K, σ (τ x) = star (σ x) := by
  rw [isCMField_iff_exists_aut_isConj]
  refine exists_congr fun τ ↦ and_congr_right fun _ ↦ forall_congr' fun σ ↦ ?_
  exact ⟨fun h x ↦ h.eq x, fun h ↦ RingHom.ext fun x ↦ (h x).symm⟩

end Shimura

/-! ### 3. Compositum of CM-fields -/

section Compositum

namespace IsCMField

/-- The compositum `L₁ ⊔ L₂` of two CM subfields inside an ambient number field `K` is a
CM-field. -/
theorem sup {K : Type*} [Field K] [NumberField K] (L₁ L₂ : IntermediateField ℚ K)
    [IsCMField L₁] [IsCMField L₂] : IsCMField ↥(L₁ ⊔ L₂) := by
  let L : IntermediateField ℚ K := L₁ ⊔ L₂
  let σ₀ : K →+* ℂ := Classical.arbitrary (K →+* ℂ)
  let M : IntermediateField ℚ K :=
    { carrier := {x : K | x ∈ L ∧ ∃ y ∈ L, star (σ₀ x) = σ₀ y}
      zero_mem' := ⟨L.zero_mem, 0, L.zero_mem, by simp⟩
      one_mem' := ⟨L.one_mem, 1, L.one_mem, by simp⟩
      add_mem' := fun {x₁ x₂} ⟨hx₁, y₁, hy₁, h₁⟩ ⟨hx₂, y₂, hy₂, h₂⟩ ↦
        ⟨L.add_mem hx₁ hx₂, y₁ + y₂, L.add_mem hy₁ hy₂,
          by rw [map_add, star_add, h₁, h₂, map_add]⟩
      mul_mem' := fun {x₁ x₂} ⟨hx₁, y₁, hy₁, h₁⟩ ⟨hx₂, y₂, hy₂, h₂⟩ ↦
        ⟨L.mul_mem hx₁ hx₂, y₁ * y₂, L.mul_mem hy₁ hy₂,
          by rw [map_mul, star_mul, h₁, h₂, mul_comm, map_mul]⟩
      inv_mem' := fun {x} ⟨hx, y, hy, h⟩ ↦
        ⟨L.inv_mem hx, y⁻¹, L.inv_mem hy, by rw [map_inv₀, star_inv₀, h, map_inv₀]⟩
      algebraMap_mem' := fun q ↦
        ⟨L.algebraMap_mem q, algebraMap ℚ K q, L.algebraMap_mem q, by simp⟩ }
  have hLM : L ≤ M := sup_le
    (fun x hx ↦ ⟨(le_sup_left : L₁ ≤ L) hx, ((complexConj L₁ ⟨x, hx⟩ : L₁) : K),
      (le_sup_left : L₁ ≤ L) (complexConj L₁ ⟨x, hx⟩).prop, by
      rw [RCLike.star_def]
      exact (complexEmbedding_complexConj L₁ (σ₀.comp L₁.val.toRingHom) ⟨x, hx⟩).symm⟩)
    (fun x hx ↦ ⟨(le_sup_right : L₂ ≤ L) hx, ((complexConj L₂ ⟨x, hx⟩ : L₂) : K),
      (le_sup_right : L₂ ≤ L) (complexConj L₂ ⟨x, hx⟩).prop, by
      rw [RCLike.star_def]
      exact (complexEmbedding_complexConj L₂ (σ₀.comp L₂.val.toRingHom) ⟨x, hx⟩).symm⟩)
  have hex : ∀ x : L, ∃ y : L, σ₀ (y : K) = star (σ₀ (x : K)) := fun x ↦ by
    obtain ⟨_, y, hy, hxy⟩ := hLM x.prop; exact ⟨⟨y, hy⟩, hxy.symm⟩
  choose f hf using hex
  have hf_inj : ∀ {x y : L}, σ₀ (x : K) = σ₀ (y : K) → x = y := fun h ↦ Subtype.ext (σ₀.injective h)
  have hf_inv : Function.Involutive f := fun x ↦ hf_inj (by rw [hf, hf, star_star])
  let τ : L ≃ₐ[ℚ] L :=
    { toFun := f, invFun := f, left_inv := hf_inv, right_inv := hf_inv
      map_mul' := fun x y ↦ hf_inj (by
        have hc : ((x * y : L) : K) = (x : K) * (y : K) := rfl
        have hc' : ((f x * f y : L) : K) = (f x : K) * (f y : K) := rfl
        rw [hf, hc, map_mul, star_mul, mul_comm, hc', map_mul, hf, hf])
      map_add' := fun x y ↦ hf_inj (by
        have hc : ((x + y : L) : K) = (x : K) + (y : K) := rfl
        have hc' : ((f x + f y : L) : K) = (f x : K) + (f y : K) := rfl
        rw [hf, hc, map_add, star_add, hc', map_add, hf, hf])
      commutes' := fun q ↦ hf_inj (by
        rw [hf, show ((algebraMap ℚ L q : L) : K) = algebraMap ℚ K q from rfl]; simp) }
  have hτ₁ : ∀ x : L₁, (τ ⟨x.1, (le_sup_left : L₁ ≤ L) x.2⟩ : K) = (complexConj L₁ x : K) :=
    fun x ↦ σ₀.injective (by
      change σ₀ (f ⟨x.1, (le_sup_left : L₁ ≤ L) x.2⟩ : K) = σ₀ (complexConj L₁ x : K)
      rw [hf, RCLike.star_def]
      exact (complexEmbedding_complexConj L₁ (σ₀.comp L₁.val.toRingHom) x).symm)
  have hτ₂ : ∀ x : L₂, (τ ⟨x.1, (le_sup_right : L₂ ≤ L) x.2⟩ : K) = (complexConj L₂ x : K) :=
    fun x ↦ σ₀.injective (by
      change σ₀ (f ⟨x.1, (le_sup_right : L₂ ≤ L) x.2⟩ : K) = σ₀ (complexConj L₂ x : K)
      rw [hf, RCLike.star_def]
      exact (complexEmbedding_complexConj L₂ (σ₀.comp L₂.val.toRingHom) x).symm)
  refine (isCMField_iff_exists_aut_conj L).mpr ⟨τ, fun heq ↦ ?_, fun σ x ↦ ?_⟩
  · apply complexConj_ne_one L₁; ext x
    have h := congrArg (fun a : L ↦ (a : K))
      (DFunLike.congr_fun heq ⟨x.1, (le_sup_left : L₁ ≤ L) x.2⟩)
    rwa [AlgEquiv.one_apply, hτ₁] at h
  · let Mσ : IntermediateField ℚ K :=
      { carrier := {z : K | ∃ hz : z ∈ L, σ (τ ⟨z, hz⟩) = star (σ ⟨z, hz⟩)}
        zero_mem' := ⟨L.zero_mem, by change σ (τ 0) = star (σ 0); simp⟩
        one_mem' := ⟨L.one_mem, by change σ (τ 1) = star (σ 1); simp⟩
        add_mem' := fun {z₁ z₂} ⟨hz₁, h₁⟩ ⟨hz₂, h₂⟩ ↦ ⟨L.add_mem hz₁ hz₂, by
          have hs : (⟨z₁ + z₂, L.add_mem hz₁ hz₂⟩ : L) = ⟨z₁, hz₁⟩ + ⟨z₂, hz₂⟩ := rfl
          rw [hs, map_add, map_add, map_add, star_add, h₁, h₂]⟩
        mul_mem' := fun {z₁ z₂} ⟨hz₁, h₁⟩ ⟨hz₂, h₂⟩ ↦ ⟨L.mul_mem hz₁ hz₂, by
          have hm : (⟨z₁ * z₂, L.mul_mem hz₁ hz₂⟩ : L) = ⟨z₁, hz₁⟩ * ⟨z₂, hz₂⟩ := rfl
          rw [hm, map_mul, map_mul, map_mul, star_mul, h₁, h₂, mul_comm]⟩
        inv_mem' := fun {z} ⟨hz, h⟩ ↦ ⟨L.inv_mem hz, by
          have hi : (⟨z⁻¹, L.inv_mem hz⟩ : L) = (⟨z, hz⟩)⁻¹ := rfl
          rw [hi, map_inv₀, map_inv₀, map_inv₀, star_inv₀, h]⟩
        algebraMap_mem' := fun q ↦ ⟨L.algebraMap_mem q, by
          have ha : (⟨algebraMap ℚ K q, L.algebraMap_mem q⟩ : L) = algebraMap ℚ L q := rfl
          rw [ha, τ.commutes]; simp⟩ }
    have hLMσ : L ≤ Mσ := sup_le
      (fun z hz ↦ ⟨(le_sup_left : L₁ ≤ L) hz, by
        have hτeq : τ ⟨z, (le_sup_left : L₁ ≤ L) hz⟩ =
            IntermediateField.inclusion (le_sup_left : L₁ ≤ L) (complexConj L₁ ⟨z, hz⟩) :=
          Subtype.ext (hτ₁ ⟨z, hz⟩)
        rw [hτeq, RCLike.star_def]
        exact complexEmbedding_complexConj L₁
          (σ.comp (IntermediateField.inclusion (le_sup_left : L₁ ≤ L)).toRingHom) ⟨z, hz⟩⟩)
      (fun z hz ↦ ⟨(le_sup_right : L₂ ≤ L) hz, by
        have hτeq : τ ⟨z, (le_sup_right : L₂ ≤ L) hz⟩ =
            IntermediateField.inclusion (le_sup_right : L₂ ≤ L) (complexConj L₂ ⟨z, hz⟩) :=
          Subtype.ext (hτ₂ ⟨z, hz⟩)
        rw [hτeq, RCLike.star_def]
        exact complexEmbedding_complexConj L₂
          (σ.comp (IntermediateField.inclusion (le_sup_right : L₂ ≤ L)).toRingHom) ⟨z, hz⟩⟩)
    exact (hLMσ x.prop).2

/-- The compositum `s.sup id` of any nonempty finite family `s` of CM subfields inside an ambient
number field `K` is a CM-field. -/
theorem finset_sup {K : Type*} [Field K] [NumberField K]
    {s : Finset (IntermediateField ℚ K)} (hs : s.Nonempty)
    (hcm : ∀ L ∈ s, IsCMField L) : IsCMField ↥(s.sup id) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert L s hLs ih =>
    by_cases hs_empty : s = ∅
    · subst hs_empty
      rw [Finset.sup_insert, Finset.sup_empty, id_eq, sup_bot_eq]
      exact hcm L (Finset.mem_insert_self L ∅)
    · have hs_ne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs_empty
      have hL : IsCMField ↥L := hcm L (Finset.mem_insert_self L s)
      have hs_cm : IsCMField ↥(s.sup id) :=
        ih hs_ne fun M hM ↦ hcm M (Finset.mem_insert_of_mem hM)
      rw [Finset.sup_insert]
      exact IsCMField.sup L (s.sup id)

end IsCMField

end Compositum

/-! ### 4. Blanksby–Loxton theorem -/

section BlanksbyLoxton

private lemma minpoly_inv_eq_of_mem_unitCircleSubgroup {K : Type*} [Field K] [NumberField K]
    {α : Kˣ} (hα : α ∈ unitCircleSubgroup K) :
    minpoly ℚ ((α : K)⁻¹) = minpoly ℚ (α : K) := by
  have hα_int : IsIntegral ℚ (α : K) := Algebra.IsIntegral.isIntegral _
  let σ₀ : K →+* ℂ := Classical.arbitrary (K →+* ℂ)
  have hstar : σ₀ ((α : K)⁻¹) = star (σ₀ (α : K)) := by
    have hmul : σ₀ (α : K) * star (σ₀ (α : K)) = 1 := by
      rw [RCLike.star_def, Complex.mul_conj', hα σ₀]; norm_num
    rw [map_inv₀]; exact (eq_inv_of_mul_eq_one_right hmul).symm
  have haeval : Polynomial.aeval ((α : K)⁻¹) (minpoly ℚ (α : K)) = 0 := by
    apply σ₀.injective
    rw [map_zero]
    change σ₀.toRatAlgHom (Polynomial.aeval ((α : K)⁻¹) (minpoly ℚ (α : K))) = 0
    rw [← Polynomial.aeval_algHom_apply]
    change Polynomial.aeval (σ₀ ((α : K)⁻¹)) (minpoly ℚ (α : K)) = 0
    rw [hstar]
    let conjAlg : ℂ →ₐ[ℚ] ℂ := { starRingEnd ℂ with commutes' := fun q ↦ by simp }
    have hconj : Polynomial.aeval (conjAlg (σ₀ (α : K))) (minpoly ℚ (α : K)) =
        conjAlg (Polynomial.aeval (σ₀ (α : K)) (minpoly ℚ (α : K))) :=
      Polynomial.aeval_algHom_apply conjAlg (σ₀ (α : K)) (minpoly ℚ (α : K))
    have hzero : Polynomial.aeval (σ₀ (α : K)) (minpoly ℚ (α : K)) = 0 := by
      change Polynomial.aeval (σ₀.toRatAlgHom (α : K)) (minpoly ℚ (α : K)) = 0
      rw [Polynomial.aeval_algHom_apply]; simp
    change Polynomial.aeval (conjAlg (σ₀ (α : K))) (minpoly ℚ (α : K)) = 0
    rw [hconj, hzero, map_zero]
  exact (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hα_int) haeval
    (minpoly.monic hα_int)).symm

private lemma adjoin_inv_eq_top {K : Type*} [Field K] [Algebra ℚ K] {α : Kˣ}
    (hgen : ℚ⟮(α : K)⟯ = ⊤) : ℚ⟮(α : K)⁻¹⟯ = ⊤ := by
  rw [_root_.eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
  rintro x rfl
  simpa only [SetLike.mem_coe, inv_inv] using
    inv_mem (IntermediateField.mem_adjoin_simple_self ℚ (α : K)⁻¹)

private lemma not_mem_bot_of_adjoin_eq_top {K : Type*} [Field K] [NumberField K]
    (hd : 1 < Module.finrank ℚ K) {x : K} (hgen : ℚ⟮x⟯ = ⊤) :
    x ∉ (⊥ : IntermediateField ℚ K) := fun hx ↦ by
  have hle : (⊤ : IntermediateField ℚ K) ≤ ⊥ := by
    rw [← hgen, IntermediateField.adjoin_le_iff]; rintro _ rfl; exact hx
  have hfin : Module.finrank ℚ K = 1 := by
    rw [← IntermediateField.topEquiv.toLinearEquiv.finrank_eq, le_antisymm hle bot_le,
      IntermediateField.finrank_bot]
  omega

private lemma blanksbyLoxton_mp {K : Type*} [Field K] [NumberField K]
    (hd : 1 < Module.finrank ℚ K) [IsCMField K] :
    ∃ α : Kˣ, α ∈ unitCircleSubgroup K ∧ IntermediateField.adjoin ℚ {(α : K)} = ⊤ := by
  obtain ⟨β, hβ⟩ := Field.exists_primitive_element ℚ K
  let τ : K ≃ₐ[ℚ] K := (IsCMField.complexConj K).restrictScalars ℚ
  have hβne : β ≠ τ β := fun heq ↦ by
    have hle : ℚ⟮β⟯ ≤ FixedBy.intermediateField ℚ K τ :=
      IntermediateField.adjoin_le_iff.mpr fun x hx ↦ by rcases hx with rfl; exact heq.symm
    exact IsCMField.complexConj_ne_one K (AlgEquiv.ext fun x ↦ hle (hβ ▸ IntermediateField.mem_top))
  have hβ_not_rat : ∀ q : ℚ, β + algebraMap ℚ K q ≠ 0 := fun q hq ↦
    not_mem_bot_of_adjoin_eq_top hd hβ <| IntermediateField.mem_bot.mpr
      ⟨-q, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left hq).symm⟩
  have hτ_ne : ∀ q : ℚ, τ β + algebraMap ℚ K q ≠ 0 := fun q hq ↦
    hβ_not_rat q (τ.injective (by simpa [τ.commutes] using hq))
  let α : ℚ → Kˣ := fun q ↦
    Units.mk0 ((β + algebraMap ℚ K q) / (τ β + algebraMap ℚ K q))
      (div_ne_zero (hβ_not_rat q) (hτ_ne q))
  have hα_mem : ∀ q : ℚ, α q ∈ unitCircleSubgroup K := fun q φ ↦ by
    have hnum : φ (τ β + algebraMap ℚ K q) = star (φ (β + algebraMap ℚ K q)) := by
      rw [map_add, map_add, star_add, show φ (τ β) = star (φ β) by simp [τ],
        show star (φ (algebraMap ℚ K q)) = φ (algebraMap ℚ K q) by simp]
    simp only [α, Units.val_mk0, map_div₀, norm_div, hnum, norm_star]
    exact div_self (norm_ne_zero_iff.mpr ((map_ne_zero φ).mpr (hβ_not_rat q)))
  have hfin : Finite (IntermediateField ℚ K) :=
    Field.finite_intermediateField_of_exists_primitive_element ℚ K ⟨β, hβ⟩
  obtain ⟨q₁, q₂, hqne, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun q : ℚ ↦ ℚ⟮((α q : Kˣ) : K)⟯)
  refine ⟨α q₁, hα_mem q₁, ?_⟩
  have ha₂' : ((α q₂ : Kˣ) : K) ∈ ℚ⟮((α q₁ : Kˣ) : K)⟯ := by
    rw [heq]; exact IntermediateField.mem_adjoin_simple_self ℚ _
  set E := ℚ⟮((α q₁ : Kˣ) : K)⟯
  have ha₁ : ((α q₁ : Kˣ) : K) ∈ E := IntermediateField.mem_adjoin_simple_self ℚ _
  have ha₂ : ((α q₂ : Kˣ) : K) ∈ E := ha₂'
  set a₁ : K := ((α q₁ : Kˣ) : K)
  set a₂ : K := ((α q₂ : Kˣ) : K)
  have hrel₁ : a₁ * (τ β + algebraMap ℚ K q₁) = β + algebraMap ℚ K q₁ := by
    simpa [a₁, α] using div_mul_cancel₀ (β + algebraMap ℚ K q₁) (hτ_ne q₁)
  have hrel₂ : a₂ * (τ β + algebraMap ℚ K q₂) = β + algebraMap ℚ K q₂ := by
    simpa [a₂, α] using div_mul_cancel₀ (β + algebraMap ℚ K q₂) (hτ_ne q₂)
  have ha_ne : a₁ ≠ a₂ := fun h ↦ by
    have hcross : (β + algebraMap ℚ K q₁) * (τ β + algebraMap ℚ K q₂) =
        (β + algebraMap ℚ K q₂) * (τ β + algebraMap ℚ K q₁) := by
      simpa [a₁, a₂, α] using (div_eq_div_iff (hτ_ne q₁) (hτ_ne q₂)).mp h
    have hfac : (algebraMap ℚ K q₂ - algebraMap ℚ K q₁) * (β - τ β) = 0 := by
      linear_combination hcross
    rcases mul_eq_zero.mp hfac with hq | hb
    · exact hqne ((algebraMap ℚ K).injective (sub_eq_zero.mp hq).symm)
    · exact hβne (sub_eq_zero.mp hb)
  have hτβ_mem : τ β ∈ E := by
    have hdiff : (a₁ - a₂) * τ β =
        algebraMap ℚ K q₁ * (1 - a₁) - algebraMap ℚ K q₂ * (1 - a₂) := by
      linear_combination hrel₁ - hrel₂
    have hsol : τ β =
        (algebraMap ℚ K q₁ * (1 - a₁) - algebraMap ℚ K q₂ * (1 - a₂)) / (a₁ - a₂) :=
      (eq_div_iff (sub_ne_zero.mpr ha_ne)).mpr (by rw [mul_comm]; exact hdiff)
    rw [hsol]
    exact E.div_mem (E.sub_mem (E.mul_mem (E.algebraMap_mem q₁) (E.sub_mem E.one_mem ha₁))
      (E.mul_mem (E.algebraMap_mem q₂) (E.sub_mem E.one_mem ha₂))) (E.sub_mem ha₁ ha₂)
  have hβ_mem : β ∈ E := by
    rw [show β = a₁ * (τ β + algebraMap ℚ K q₁) - algebraMap ℚ K q₁ by linear_combination -hrel₁]
    exact E.sub_mem (E.mul_mem ha₁ (E.add_mem hτβ_mem (E.algebraMap_mem q₁))) (E.algebraMap_mem q₁)
  rw [_root_.eq_top_iff, ← hβ, IntermediateField.adjoin_le_iff]; rintro x rfl; exact hβ_mem

private lemma blanksbyLoxton_mpr {K : Type*} [Field K] [NumberField K]
    (hd : 1 < Module.finrank ℚ K)
    (h : ∃ α : Kˣ, α ∈ unitCircleSubgroup K ∧ IntermediateField.adjoin ℚ {(α : K)} = ⊤) :
    IsCMField K := by
  obtain ⟨α, hα, hgen⟩ := h
  let pb₁ := PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsIntegral.isIntegral (R := ℚ) (α : K)) hgen
  let pb₂ := PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsIntegral.isIntegral (R := ℚ) (α : K)⁻¹)
    (adjoin_inv_eq_top hgen)
  have hmin : minpoly ℚ pb₁.gen = minpoly ℚ pb₂.gen := by
    rw [PowerBasis.ofAdjoinSimpleEqTop_gen, PowerBasis.ofAdjoinSimpleEqTop_gen]
    exact (minpoly_inv_eq_of_mem_unitCircleSubgroup hα).symm
  let τ : K ≃ₐ[ℚ] K := pb₁.equivOfMinpoly pb₂ hmin
  have hτα : τ (α : K) = (α : K)⁻¹ := by
    simpa [τ, pb₁, pb₂] using pb₁.equivOfMinpoly_gen pb₂ hmin
  refine (isCMField_iff_exists_aut_conj K).mpr ⟨τ, fun hτ1 ↦ ?_, fun σ x ↦ ?_⟩
  · have h1 : (α : K)⁻¹ = (α : K) := by rw [← hτα, hτ1, AlgEquiv.one_apply]
    have hsq : (α : K) ^ 2 = 1 := by
      calc (α : K) ^ 2 = (α : K) * (α : K) := sq _
        _ = (α : K) * (α : K)⁻¹ := by rw [h1]
        _ = 1 := mul_inv_cancel₀ α.ne_zero
    have hbot : (α : K) ∈ (⊥ : IntermediateField ℚ K) := by
      rcases sq_eq_one_iff.mp hsq with h | h <;> rw [h]
      · exact IntermediateField.one_mem _
      · exact IntermediateField.neg_mem _ (IntermediateField.one_mem _)
    exact not_mem_bot_of_adjoin_eq_top hd hgen hbot
  · let M : IntermediateField ℚ K :=
      { carrier := {y : K | σ (τ y) = star (σ y)}
        zero_mem' := by simp, one_mem' := by simp
        add_mem' := fun {y₁ y₂} hy₁ hy₂ ↦ by
          rw [Set.mem_ofPred_eq] at hy₁ hy₂ ⊢; rw [map_add, map_add, map_add, star_add, hy₁, hy₂]
        mul_mem' := fun {y₁ y₂} hy₁ hy₂ ↦ by
          rw [Set.mem_ofPred_eq] at hy₁ hy₂ ⊢
          rw [map_mul, map_mul, map_mul, star_mul, hy₁, hy₂, mul_comm]
        inv_mem' := fun {y} hy ↦ by
          rw [Set.mem_ofPred_eq] at hy ⊢; rw [map_inv₀, map_inv₀, map_inv₀, star_inv₀, hy]
        algebraMap_mem' := fun q ↦ by rw [Set.mem_ofPred_eq, τ.commutes]; simp }
    have hαM : (α : K) ∈ M := by
      change σ (τ (α : K)) = star (σ (α : K))
      rw [hτα, map_inv₀]
      have hmul : σ (α : K) * star (σ (α : K)) = 1 := by
        rw [RCLike.star_def, Complex.mul_conj', hα σ]; norm_num
      exact (eq_inv_of_mul_eq_one_right hmul).symm
    exact (IntermediateField.adjoin_le_iff.mpr fun y hy ↦ by rcases hy with rfl; exact hαM)
      (hgen ▸ IntermediateField.mem_top)

/-- **Blanksby–Loxton theorem**: a number field `K` of degree `[K : ℚ] > 1` is a CM-field if and
only if it is generated over `ℚ` by a single unit `α ∈ unitCircleSubgroup K`. -/
theorem isCMField_iff_exists_adjoin_mem_unitCircleSubgroup (K : Type*) [Field K] [NumberField K]
    (hd : 1 < Module.finrank ℚ K) :
    IsCMField K ↔
      ∃ α : Kˣ, α ∈ unitCircleSubgroup K ∧ IntermediateField.adjoin ℚ {(α : K)} = ⊤ :=
  ⟨fun _ ↦ blanksbyLoxton_mp hd, blanksbyLoxton_mpr hd⟩

end BlanksbyLoxton

/-! ### 5. Brandis's theorem for quadratic extensions of number fields -/

section Brandis

private lemma valuation_mapAlgEquiv_apply {k K : Type*} [Field k]
    [Field K] [NumberField K] [Algebra k K] (τ : K ≃ₐ[k] K)
    (P : HeightOneSpectrum (𝓞 K)) (x : K) :
    (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapAlgEquiv τ).toRingEquiv P).valuation K
        (τ x) =
      P.valuation K x := by
  let e : 𝓞 K ≃+* 𝓞 K := (RingOfIntegers.mapAlgEquiv τ).toRingEquiv
  let P' := HeightOneSpectrum.equivOfRingEquiv e P
  have hP'_map : P'.asIdeal = P.asIdeal.map e.toRingHom := by
    ext z
    have hcomap : P'.asIdeal = P.asIdeal.comap e.symm.toRingHom := rfl
    rw [hcomap, Ideal.mem_comap, Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
    exact ⟨fun hz ↦ ⟨e.symm z, hz, e.apply_symm_apply z⟩, fun ⟨y, hy, hyz⟩ ↦ by
      simpa [← hyz] using hy⟩
  have hmem_map : ∀ (I : Ideal (𝓞 K)) (z : 𝓞 K), e z ∈ I.map e.toRingHom ↔ z ∈ I :=
    fun I z ↦ ⟨fun hz ↦ by
      obtain ⟨y, hy, hyz⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp hz
      exact (e.injective hyz) ▸ hy, fun hz ↦ Ideal.mem_map_of_mem _ hz⟩
  have hint_eq : ∀ r : 𝓞 K, P'.intValuation (e r) = P.intValuation r := fun r ↦ by
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    have her : e r ≠ 0 := by simpa using (EquivLike.injective e).ne hr
    have hle_iff : ∀ n : ℕ, P'.intValuation (e r) ≤ WithZero.exp (-(n : ℤ)) ↔
        P.intValuation r ≤ WithZero.exp (-(n : ℤ)) := fun n ↦ by
      rw [HeightOneSpectrum.intValuation_le_pow_iff_mem,
        HeightOneSpectrum.intValuation_le_pow_iff_mem, hP'_map, ← Ideal.map_pow, hmem_map]
    let na := multiplicity P'.asIdeal (Ideal.span {e r})
    let nb := multiplicity P.asIdeal (Ideal.span {r})
    have ha' := P'.intValuation_eq_exp_neg_multiplicity her
    have hb' := P.intValuation_eq_exp_neg_multiplicity hr
    have h1 := (hle_iff na).mp (le_of_eq ha')
    have h2 := (hle_iff nb).mpr (le_of_eq hb')
    rw [hb', WithZero.exp_le_exp, neg_le_neg_iff, Int.ofNat_le] at h1
    rw [ha', WithZero.exp_le_exp, neg_le_neg_iff, Int.ofNat_le] at h2
    rw [ha', hb']
    exact congrArg (fun n : ℕ ↦ WithZero.exp (-(n : ℤ))) (Nat.le_antisymm h1 h2)
  obtain ⟨r, s, _, rfl⟩ := IsFractionRing.div_surjective (𝓞 K) x
  have hτ_coe : ∀ z : 𝓞 K, τ (algebraMap (𝓞 K) K z) = algebraMap (𝓞 K) K (e z) := fun _ ↦ rfl
  rw [map_div₀, hτ_coe r, hτ_coe s, map_div₀, map_div₀,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    hint_eq r, hint_eq s]

private lemma isGalois_of_isQuadraticExtension {k K : Type*} [Field k] [NumberField k]
    [Field K] [NumberField K] [Algebra k K] [IsQuadraticExtension k K] : IsGalois k K := by
  have : Algebra.IsAlgebraic k K := Algebra.IsAlgebraic.of_finite k K
  have : Algebra.IsSeparable k K := inferInstance
  exact IsQuadraticExtension.isGalois k K

private lemma exists_anti_inv_integer_of_isQuadraticExtension {k K : Type*} [Field k]
    [NumberField k] [Field K] [NumberField K] [Algebra k K] [IsQuadraticExtension k K]
    {τ : K ≃ₐ[k] K} (hτ : τ ≠ 1) :
    ∃ (η : 𝓞 K) (d : 𝓞 k), η ≠ 0 ∧ d ≠ 0 ∧
      RingOfIntegers.mapAlgEquiv τ η = -η ∧ algebraMap (𝓞 k) (𝓞 K) d = η ^ 2 := by
  have := isGalois_of_isQuadraticExtension (k := k) (K := K)
  have hcard : Nat.card (K ≃ₐ[k] K) = 2 := by
    rw [IsGalois.card_aut_eq_finrank k K, IsQuadraticExtension.finrank_eq_two k K]
  have hτ2 : ∀ z : K, τ (τ z) = z := fun z ↦ by
    have hpow : τ ^ 2 = 1 := by rw [← hcard, Nat.card_eq_fintype_card]; exact pow_card_eq_one
    exact DFunLike.congr_fun (by simpa [sq] using hpow) z
  obtain ⟨x, hx⟩ : ∃ x : K, τ x ≠ x := by by_contra! hall; exact hτ (AlgEquiv.ext hall)
  let y : K := x - τ x
  have hy0 : y ≠ 0 := sub_ne_zero.mpr hx.symm
  have hτy : τ y = -y := by simp only [y, map_sub, hτ2 x]; ring
  obtain ⟨⟨η, s, c, hc, hsc⟩, hy_eq⟩ :=
    IsLocalization.surj (Algebra.algebraMapSubmonoid (𝓞 K) ℤ⁰) y
  have hc0 : c ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hc
  have hη_coe : (η : K) = y * algebraMap ℤ K c := by
    have h1 : (η : K) = y * ((s : 𝓞 K) : K) := hy_eq.symm
    rw [h1, ← hsc, IsScalarTower.algebraMap_apply ℤ (𝓞 K) K]
  have hη0 : η ≠ 0 := fun h0 ↦ by
    have h0' : (0 : K) = y * algebraMap ℤ K c := by simpa [h0] using hη_coe
    rcases mul_eq_zero.mp h0'.symm with h | h
    · exact hy0 h
    · exact hc0 (by simpa using h)
  have hτη : RingOfIntegers.mapAlgEquiv τ η = -η := RingOfIntegers.ext <| by
    change τ (η : K) = -(η : K)
    rw [hη_coe, map_mul, hτy, show algebraMap ℤ K c = algebraMap k K (c : k) by simp, τ.commutes]
    ring
  have hη2_fix : ∀ σ : K ≃ₐ[k] K, σ ((η : K) ^ 2) = (η : K) ^ 2 := by
    obtain ⟨σ₀, -, huniq⟩ := (Nat.card_eq_two_iff' (1 : K ≃ₐ[k] K)).mp hcard
    have hτeq : τ = σ₀ := huniq τ hτ
    intro σ
    by_cases hσ : σ = 1
    · rw [hσ, AlgEquiv.one_apply]
    · rw [huniq σ hσ, ← hτeq, map_pow]
      have hτcoe : τ (η : K) = -(η : K) := congrArg RingOfIntegers.val hτη
      rw [hτcoe, neg_sq]
  have hfix : (η : K) ^ 2 ∈ IntermediateField.fixedField (⊤ : Subgroup (K ≃ₐ[k] K)) :=
    (IntermediateField.mem_fixedField_iff _ _).mpr fun σ _ ↦ hη2_fix σ
  rw [IsGalois.fixedField_top, IntermediateField.mem_bot] at hfix
  obtain ⟨d₀, hd₀⟩ := hfix
  have hd₀_int : IsIntegral ℤ d₀ := by
    rw [← isIntegral_algebraMap_iff (R := ℤ) (A := k) (B := K), hd₀]; exact (η ^ 2).isIntegral_coe
  let d : 𝓞 k := ⟨d₀, hd₀_int⟩
  have hd_eq : algebraMap (𝓞 k) (𝓞 K) d = η ^ 2 := RingOfIntegers.ext hd₀
  have hd0 : d ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hd_eq; exact pow_ne_zero 2 hη0 hd_eq.symm
  exact ⟨η, d, hη0, hd0, hτη, hd_eq⟩

private lemma exists_prime_dvd_one_sub_mul_sq {k : Type*} [Field k] [NumberField k]
    {d : 𝓞 k} (hd0 : d ≠ 0) {M : ℕ} (hM : 0 < M) :
    ∃ (m : ℕ) (p : HeightOneSpectrum (𝓞 k)), 1 - d * ((M * m : ℕ) : 𝓞 k) ^ 2 ∈ p.asIdeal := by
  let c : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun σ : k →+* ℂ ↦ ‖σ (d : k)‖)
  have hc : 0 < c := (Finset.lt_inf'_iff _).mpr fun σ _ ↦
    norm_pos_iff.mpr ((map_ne_zero σ).mpr (RingOfIntegers.coe_ne_zero_iff.mpr hd0))
  let m : ℕ := Nat.ceil (3 / c) + 1
  have hm_real : 3 / c ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  let α : 𝓞 k := 1 - d * ((M * m : ℕ) : 𝓞 k) ^ 2
  have hbound : ∀ σ : k →+* ℂ, (2 : ℝ) ≤ ‖σ (α : k)‖ := fun σ ↦ by
    have hMm1 : (1 : ℝ) ≤ (M * m : ℕ) := by exact_mod_cast Nat.mul_pos hM (by omega)
    have hm_le : (m : ℝ) ≤ ((M * m : ℕ) : ℝ) ^ 2 :=
      (by exact_mod_cast Nat.le_mul_of_pos_left m hM : (m : ℝ) ≤ (M * m : ℕ)).trans
        (le_self_pow₀ hMm1 two_ne_zero)
    have hprod_ge : 3 ≤ ‖σ (d : k) * (((M * m : ℕ) : ℂ) ^ 2)‖ := by
      rw [norm_mul, norm_pow, Complex.norm_natCast]
      have hc_le : c ≤ ‖σ (d : k)‖ := Finset.inf'_le _ (Finset.mem_univ σ)
      calc (3 : ℝ) = c * (3 / c) := by field_simp [hc.ne']
        _ ≤ c * (m : ℝ) := mul_le_mul_of_nonneg_left hm_real hc.le
        _ ≤ c * ((M * m : ℕ) : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hm_le hc.le
        _ ≤ ‖σ (d : k)‖ * ((M * m : ℕ) : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hc_le (by positivity)
    have hsub : ‖σ (d : k) * (((M * m : ℕ) : ℂ) ^ 2)‖ - 1 ≤
        ‖1 - σ (d : k) * (((M * m : ℕ) : ℂ) ^ 2)‖ := by
      rw [norm_sub_rev]
      linarith [norm_sub_norm_le (σ (d : k) * (((M * m : ℕ) : ℂ) ^ 2)) 1, norm_one (α := ℂ)]
    have hσ_eq : σ (α : k) = 1 - σ (d : k) * (((M * m : ℕ) : ℂ) ^ 2) := by
      simp [α, RingOfIntegers.coe_eq_algebraMap]
    rw [hσ_eq]; linarith
  have hnorm_ge : (2 : ℝ) ≤ |(Algebra.norm ℤ α : ℝ)| := by
    rw [← Rat.cast_intCast, Algebra.coe_norm_int]
    have hnorm_prod : |(Algebra.norm ℚ (α : k) : ℝ)| = ∏ σ : k →+* ℂ, ‖σ (α : k)‖ := by
      have h1 := congrArg norm (Algebra.norm_eq_prod_embeddings ℚ ℂ (α : k))
      rw [norm_prod, ← Fintype.prod_equiv (RingHom.equivRatAlgHom k ℂ)
        (fun σ : k →+* ℂ ↦ ‖σ (α : k)‖) _ fun _ ↦ rfl] at h1
      simpa [Real.norm_eq_abs, Complex.norm_ratCast] using h1
    rw [hnorm_prod]
    calc (2 : ℝ) ≤ ∏ _σ : k →+* ℂ, (2 : ℝ) := by
          rw [Finset.prod_const, Finset.card_univ]
          exact le_self_pow₀ (by norm_num) Fintype.card_ne_zero
      _ ≤ ∏ σ : k →+* ℂ, ‖σ (α : k)‖ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) (fun σ _ ↦ hbound σ)
  have hspan_ne_top : Ideal.span ({α} : Set (𝓞 k)) ≠ ⊤ := fun htop ↦ by
    have habs : (Algebra.norm ℤ α).natAbs = 1 := by
      rw [← Ideal.absNorm_span_singleton, htop, Ideal.absNorm_top]
    have habs_real : |(Algebra.norm ℤ α : ℝ)| = 1 := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, habs]; simp
    linarith
  obtain ⟨p, hp⟩ :=
    (HeightOneSpectrum.ideal_ne_top_iff_exists (RingOfIntegers.not_isField k) _).mp hspan_ne_top
  exact ⟨m, p, hp (Ideal.subset_span (Set.mem_singleton α))⟩

/-- **Splitting primes avoiding a finite bad set**: for any quadratic extension `K / k` of
number fields, any nontrivial `k`-automorphism `τ : K ≃ₐ[k] K`, and any finite set `S` of
height-one primes of `𝓞 K`, there exists a height-one prime `P` of `𝓞 K` such that `P ∉ S`,
`τ(P) ∉ S`, and `τ(P) ≠ P`. -/
theorem exists_prime_split_not_mem_of_isQuadraticExtension {k K : Type*} [Field k] [NumberField k]
    [Field K] [NumberField K] [Algebra k K] [IsQuadraticExtension k K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) {τ : K ≃ₐ[k] K} (hτ : τ ≠ 1) :
    ∃ P : HeightOneSpectrum (𝓞 K),
      P ∉ S ∧
      HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapAlgEquiv τ).toRingEquiv P ∉ S ∧
      HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapAlgEquiv τ).toRingEquiv P ≠ P := by
  obtain ⟨η, d, -, hd0, hτη, hd_eq⟩ := exists_anti_inv_integer_of_isQuadraticExtension hτ
  let M : ℕ := 2 * (Algebra.norm ℤ d).natAbs * ∏ Q ∈ S, Ideal.absNorm Q.asIdeal
  have hnd0 : (Algebra.norm ℤ d).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr fun h0 ↦
    RingOfIntegers.coe_ne_zero_iff.mpr hd0
      (Algebra.norm_eq_zero_iff.mp (by rw [← Algebra.coe_norm_int, h0, Int.cast_zero]))
  have hprod0 : ∏ Q ∈ S, Ideal.absNorm Q.asIdeal ≠ 0 := Finset.prod_ne_zero_iff.mpr fun Q _ ↦ by
    rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact Q.ne_bot
  have hM : 0 < M :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero hnd0)) (Nat.pos_of_ne_zero hprod0)
  obtain ⟨m, p, hp⟩ := exists_prime_dvd_one_sub_mul_sq hd0 hM
  have hpM : ((M : ℕ) : 𝓞 k) ∉ p.asIdeal := fun hMp ↦ by
    have hterm : d * ((M * m : ℕ) : 𝓞 k) ^ 2 ∈ p.asIdeal := by
      rw [Nat.cast_mul, mul_pow, sq]
      exact Ideal.mul_mem_left p.asIdeal _
        (Ideal.mul_mem_right _ p.asIdeal (Ideal.mul_mem_left p.asIdeal _ hMp))
    exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (by simpa using p.asIdeal.add_mem hp hterm)
      isUnit_one)
  obtain ⟨P, hPu⟩ := HeightOneSpectrum.under_surjective (𝓞 k) (𝓞 K) p
  let e : 𝓞 K ≃+* 𝓞 K := (RingOfIntegers.mapAlgEquiv τ).toRingEquiv
  let P' := HeightOneSpectrum.equivOfRingEquiv e P
  have hP_M : ((M : ℕ) : 𝓞 K) ∉ P.asIdeal := fun hMP ↦ hpM <| by
    rw [← hPu, HeightOneSpectrum.under_asIdeal, Ideal.mem_comap]; simpa using hMP
  have hP'_M : ((M : ℕ) : 𝓞 K) ∉ P'.asIdeal := fun hMP' ↦ hP_M <| by
    have hcomap : P'.asIdeal = P.asIdeal.comap e.symm.toRingHom := rfl
    rw [hcomap, Ideal.mem_comap] at hMP'; simpa using hMP'
  have h_dvd_not_mem : ∀ (Q : Ideal (𝓞 K)), ((M : ℕ) : 𝓞 K) ∉ Q → ∀ {a : ℕ},
      a ∣ 2 * (Algebra.norm ℤ d).natAbs * ∏ R ∈ S, Ideal.absNorm R.asIdeal → (a : 𝓞 K) ∉ Q :=
    fun Q hQM {a} ⟨c, hc⟩ haQ ↦ hQM <| by
      change ((2 * (Algebra.norm ℤ d).natAbs * ∏ R ∈ S, Ideal.absNorm R.asIdeal : ℕ) : 𝓞 K) ∈ Q
      rw [hc, Nat.cast_mul]; exact Ideal.mul_mem_right _ Q haQ
  have hP_not_mem : P ∉ S := fun hPS ↦ h_dvd_not_mem P.asIdeal hP_M
    (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hPS) _) (Ideal.absNorm_mem P.asIdeal)
  have hP'_not_mem : P' ∉ S := fun hP'S ↦ h_dvd_not_mem P'.asIdeal hP'_M
    (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hP'S) _) (Ideal.absNorm_mem P'.asIdeal)
  have hP2 : (2 : 𝓞 K) ∉ P.asIdeal := fun h2 ↦ h_dvd_not_mem P.asIdeal hP_M
    (dvd_mul_of_dvd_left (dvd_mul_right 2 _) _) (by simpa using h2)
  have hP_ne : P' ≠ P := fun heq ↦ by
    have hprod_mem : (η * ((M * m : ℕ) : 𝓞 K) - 1) * (η * ((M * m : ℕ) : 𝓞 K) + 1) ∈
        P.asIdeal := by
      have hid : (η * ((M * m : ℕ) : 𝓞 K) - 1) * (η * ((M * m : ℕ) : 𝓞 K) + 1) =
          -algebraMap (𝓞 k) (𝓞 K) (1 - d * ((M * m : ℕ) : 𝓞 k) ^ 2) := by
        rw [map_sub, map_one, map_mul, hd_eq, map_pow]; simp only [map_natCast]; ring
      rw [hid]; exact P.asIdeal.neg_mem (by simpa [← hPu] using hp)
    have hmap_inv : ∀ z ∈ P.asIdeal, e.symm z ∈ P.asIdeal := fun z hz ↦ by
      have hz' : z ∈ P'.asIdeal := heq ▸ hz
      have hcomap : P'.asIdeal = P.asIdeal.comap e.symm.toRingHom := rfl
      rwa [hcomap, Ideal.mem_comap] at hz'
    have heη : e η = -η := by simpa [e] using hτη
    have hshift : ∀ c : ℤ, η * ((M * m : ℕ) : 𝓞 K) + (c : 𝓞 K) ∈ P.asIdeal →
        η * ((M * m : ℕ) : 𝓞 K) - (c : 𝓞 K) ∈ P.asIdeal := fun c hc ↦ by
      have he1 := hmap_inv _ hc
      have he_eq : e.symm (η * ((M * m : ℕ) : 𝓞 K) + (c : 𝓞 K)) =
          -(η * ((M * m : ℕ) : 𝓞 K) - (c : 𝓞 K)) := e.injective (by simp [heη]; ring)
      rw [he_eq] at he1; simpa using P.asIdeal.neg_mem he1
    rcases P.isPrime.mem_or_mem hprod_mem with h1 | h2
    · have h1' : η * ((M * m : ℕ) : 𝓞 K) + ((-1 : ℤ) : 𝓞 K) ∈ P.asIdeal := by
        simpa [sub_eq_add_neg] using h1
      have h2' := hshift (-1) h1'
      exact hP2 (by convert P.asIdeal.sub_mem h2' h1' using 1; push_cast; ring)
    · have h2' : η * ((M * m : ℕ) : 𝓞 K) + ((1 : ℤ) : 𝓞 K) ∈ P.asIdeal := by simpa using h2
      have h1' := hshift 1 h2'
      exact hP2 (by convert P.asIdeal.sub_mem h2' h1' using 1; push_cast; ring)
  exact ⟨P, hP_not_mem, hP'_not_mem, hP_ne⟩

private lemma finite_valuation_ne_one {K : Type*} [Field K] [NumberField K] (u : Kˣ) :
    {P : HeightOneSpectrum (𝓞 K) | P.valuation K (u : K) ≠ 1}.Finite := by
  obtain ⟨a, b, hb, hu⟩ := IsFractionRing.div_surjective (𝓞 K) (u : K)
  have ha0 : a ≠ 0 := fun h0 ↦ u.ne_zero (by rw [h0, map_zero, zero_div] at hu; exact hu.symm)
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have ha_fin : {P : HeightOneSpectrum (𝓞 K) | P.asIdeal ∣ Ideal.span {a}}.Finite :=
    Ideal.finite_factors (by simpa [Ideal.span_singleton_eq_bot] using ha0)
  have hb_fin : {P : HeightOneSpectrum (𝓞 K) | P.asIdeal ∣ Ideal.span {b}}.Finite :=
    Ideal.finite_factors (by simpa [Ideal.span_singleton_eq_bot] using hb0)
  refine (ha_fin.union hb_fin).subset fun P hP ↦ ?_
  rw [Set.mem_ofPred_eq, ← hu, map_div₀] at hP
  by_contra hnot
  rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_or,
    Ideal.dvd_span_singleton, Ideal.dvd_span_singleton] at hnot
  have hva : P.valuation K (algebraMap (𝓞 K) K a) = 1 := by
    rw [HeightOneSpectrum.valuation_eq_one_iff_notMem]; exact hnot.1
  have hvb : P.valuation K (algebraMap (𝓞 K) K b) = 1 := by
    rw [HeightOneSpectrum.valuation_eq_one_iff_notMem]; exact hnot.2
  rw [hva, hvb, div_one] at hP
  exact hP rfl

/-- **Brandis's theorem (subgroup form)**: for any quadratic extension `K / k` of number fields,
the top subgroup of `Kˣ / kˣ` is not finitely generated. -/
theorem not_subgroup_fg_top_units_quot_of_isQuadraticExtension (k K : Type*) [Field k]
    [NumberField k] [Field K] [NumberField K] [Algebra k K] [IsQuadraticExtension k K] :
    ¬ Subgroup.FG (⊤ : Subgroup (Kˣ ⧸ (Units.map (algebraMap k K).toMonoidHom).range)) := by
  classical
  rw [← Group.fg_def, Group.fg_iff']
  rintro ⟨n, T, -, hT⟩
  let H : Subgroup Kˣ := (Units.map (algebraMap k K).toMonoidHom).range
  let G₀ : Finset Kˣ := T.image Quotient.out
  let S : Finset (HeightOneSpectrum (𝓞 K)) :=
    G₀.biUnion fun u ↦ (finite_valuation_ne_one u).toFinset
  have := isGalois_of_isQuadraticExtension (k := k) (K := K)
  have hcard : Nat.card (K ≃ₐ[k] K) = 2 := by
    rw [IsGalois.card_aut_eq_finrank k K, IsQuadraticExtension.finrank_eq_two k K]
  obtain ⟨τ, hτ, -⟩ := (Nat.card_eq_two_iff' (1 : K ≃ₐ[k] K)).mp hcard
  obtain ⟨P, hPS, hP'S, hPne⟩ := exists_prime_split_not_mem_of_isQuadraticExtension S hτ
  let e : 𝓞 K ≃+* 𝓞 K := (RingOfIntegers.mapAlgEquiv τ).toRingEquiv
  let P' := HeightOneSpectrum.equivOfRingEquiv e P
  let h : ℕ := classNumber K
  have hh_pos : 0 < h := classNumber_pos K
  have hP0 : P.asIdeal ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_of_ne_zero P.ne_bot
  have hPow0 : P.asIdeal ^ h ∈ (Ideal (𝓞 K))⁰ := pow_mem hP0 h
  have hcls : ClassGroup.mk0 ⟨P.asIdeal ^ h, hPow0⟩ = 1 := by
    have hpow_mk : (⟨P.asIdeal ^ h, hPow0⟩ : (Ideal (𝓞 K))⁰) = ⟨P.asIdeal, hP0⟩ ^ h := rfl
    rw [hpow_mk, map_pow]; exact pow_card_eq_one
  obtain ⟨π, hπ_princ⟩ := (ClassGroup.mk0_eq_one_iff hPow0).mp hcls
  have hπ0 : π ≠ 0 := fun h0 ↦
    (pow_ne_zero h P.ne_bot) (by simpa [h0, Submodule.span_zero_singleton] using hπ_princ)
  let uπ : Kˣ := Units.mk0 (π : K) (RingOfIntegers.coe_ne_zero_iff.mpr hπ0)
  have huπ_mem : QuotientGroup.mk (s := H) uπ ∈ Subgroup.closure (T : Set (Kˣ ⧸ H)) := by
    rw [hT]; exact Subgroup.mem_top _
  have hquot_closure : Subgroup.closure (T : Set (Kˣ ⧸ H)) =
      (Subgroup.closure (G₀ : Set Kˣ)).map (QuotientGroup.mk' H) := by
    rw [MonoidHom.map_closure, ← Set.image_image]
    congr 1; ext x
    simp only [G₀, Finset.coe_image, Set.mem_image, Finset.mem_coe, exists_exists_and_eq_and]
    exact ⟨fun hx ↦ ⟨x, hx, Quotient.out_eq' x⟩, fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy⟩
  rw [hquot_closure] at huπ_mem
  have hval_g : ∀ g ∈ Subgroup.closure (G₀ : Set Kˣ),
      ∀ Q : HeightOneSpectrum (𝓞 K), Q ∉ S → Q.valuation K (g : K) = 1 := fun g hg Q hQS ↦ by
    induction hg using Subgroup.closure_induction with
    | mem u hu =>
      by_contra hne
      exact hQS (Finset.mem_biUnion.mpr ⟨u, hu, (Set.Finite.mem_toFinset _).mpr hne⟩)
    | one => simp
    | mul x y _ _ hx hy => rw [Units.val_mul, map_mul, hx, hy, mul_one]
    | inv x _ hx => rw [Units.val_inv_eq_inv_val, map_inv₀, hx, inv_one]
  obtain ⟨g, hg_mem, hgu⟩ := huπ_mem
  obtain ⟨c₀, hc₀⟩ := (QuotientGroup.eq.mp hgu : g⁻¹ * uπ ∈ H)
  have hπ_lt : P.valuation K (π : K) < 1 := by
    rw [RingOfIntegers.coe_eq_algebraMap, HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact Ideal.pow_le_self hh_pos.ne' (hπ_princ ▸ Ideal.subset_span (Set.mem_singleton π))
  have hπ_eq_one : P'.valuation K (π : K) = 1 := by
    rw [RingOfIntegers.coe_eq_algebraMap, HeightOneSpectrum.valuation_eq_one_iff_notMem]
    intro hmem
    have hle : P.asIdeal ^ h ≤ P'.asIdeal := by
      rw [hπ_princ, Ideal.span_singleton_le_iff_mem]; exact hmem
    exact hPne (HeightOneSpectrum.ext
      (P.isMaximal.eq_of_le P'.isPrime.ne_top ((P'.isPrime.pow_le_iff hh_pos.ne').mp hle)).symm)
  have hc_eq : (g : K) * algebraMap k K (c₀ : k) = (π : K) := by
    have h1 := congrArg Units.val hc₀
    simp only [Units.coe_map, Units.val_mul, Units.val_inv_eq_inv_val] at h1
    change algebraMap k K (c₀ : k) = (g : K)⁻¹ * (uπ : K) at h1
    calc (g : K) * algebraMap k K (c₀ : k) = (g : K) * ((g : K)⁻¹ * (uπ : K)) := by rw [h1]
      _ = (π : K) := by simp [uπ]
  have hcomm : P'.valuation K (algebraMap k K (c₀ : k)) =
      P.valuation K (algebraMap k K (c₀ : k)) := by
    conv_lhs => rw [← τ.commutes (c₀ : k)]
    exact valuation_mapAlgEquiv_apply τ P (algebraMap k K (c₀ : k))
  have hP_val : P.valuation K (π : K) = P.valuation K (algebraMap k K (c₀ : k)) := by
    rw [← hc_eq, map_mul, hval_g g hg_mem P hPS, one_mul]
  have hP'_val : P'.valuation K (π : K) = P'.valuation K (algebraMap k K (c₀ : k)) := by
    rw [← hc_eq, map_mul, hval_g g hg_mem P' hP'S, one_mul]
  have hlt : P'.valuation K (π : K) < 1 := by rwa [hP'_val, hcomm, ← hP_val]
  rw [hπ_eq_one] at hlt; exact lt_irrefl 1 hlt

/-- **Brandis's theorem**: for any quadratic extension `K / k` of number fields, the quotient
`Kˣ / kˣ` is not finitely generated. -/
theorem not_fg_units_quot_of_isQuadraticExtension (k K : Type*) [Field k] [NumberField k]
    [Field K] [NumberField K] [Algebra k K] [IsQuadraticExtension k K] :
    ¬ Group.FG (Kˣ ⧸ (Units.map (algebraMap k K).toMonoidHom).range) := by
  rw [Group.fg_def]; exact not_subgroup_fg_top_units_quot_of_isQuadraticExtension k K

end Brandis

/-! ### 6. Concrete and sharpness witnesses -/

section Witnesses

/-- Every cyclotomic field `CyclotomicField n ℚ` with `2 < n` is a CM-field. -/
theorem IsCMField.of_cyclotomicField (n : ℕ) (hn : 2 < n) : IsCMField (CyclotomicField n ℚ) := by
  have : NeZero n := ⟨by omega⟩
  have hcyc : IsCyclotomicExtension ({n} : Set ℕ) ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  exact IsCyclotomicExtension.Rat.isCMField (CyclotomicField n ℚ) (S := {n}) ⟨n, rfl, hn⟩

/-- **Concrete nontrivial witness on `ℚ(i) = CyclotomicField 4 ℚ`**: `CyclotomicField 4 ℚ` is a
CM-field, its primitive fourth root of unity lies in `unitCircleSubgroup (CyclotomicField 4 ℚ)`
and generates `CyclotomicField 4 ℚ` over `ℚ`, and `(CyclotomicField 4 ℚ)ˣ / ℚˣ` is not finitely
generated. -/
theorem cyclotomicField_four_cm_witness :
    let F := CyclotomicField 4 ℚ
    IsCMField F ∧
      (∃ α : Fˣ, α ∈ unitCircleSubgroup F ∧ IsOfFinOrder α ∧
        IntermediateField.adjoin ℚ {(α : F)} = ⊤) ∧
      ¬ Group.FG (Fˣ ⧸ (Units.map (algebraMap ℚ F).toMonoidHom).range) := by
  let F := CyclotomicField 4 ℚ
  have hcyc : IsCyclotomicExtension ({4} : Set ℕ) ℚ F := CyclotomicField.isCyclotomicExtension 4 ℚ
  have hquad : IsQuadraticExtension ℚ F := ⟨by
    rw [IsCyclotomicExtension.finrank (n := 4) F
      (Polynomial.cyclotomic.irreducible_rat (by decide))]
    decide⟩
  let ζ : F := IsCyclotomicExtension.zeta 4 ℚ F
  have hζ : IsPrimitiveRoot ζ 4 := IsCyclotomicExtension.zeta_spec 4 ℚ F
  let α : Fˣ := Units.mk0 ζ (hζ.ne_zero (by decide))
  have hfin_ord : IsOfFinOrder α := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨4, by decide, Units.ext (by simpa [α, Units.val_pow_eq_pow_val] using hζ.pow_eq_one)⟩
  have hgen : IntermediateField.adjoin ℚ {(α : F)} = ⊤ := by
    rw [_root_.eq_top_iff]; intro x _
    have hx : x ∈ Algebra.adjoin ℚ ({ζ} : Set F) := by
      rw [IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ]; exact Algebra.mem_top
    exact (Algebra.adjoin_le fun y hy ↦ by
      rw [Set.mem_singleton_iff] at hy; rw [hy]
      exact IntermediateField.mem_adjoin_simple_self ℚ (α : F) :
      Algebra.adjoin ℚ ({ζ} : Set F) ≤ (IntermediateField.adjoin ℚ {(α : F)}).toSubalgebra) hx
  exact ⟨IsCMField.of_cyclotomicField 4 (by decide),
    ⟨α, mem_unitCircleSubgroup_of_isOfFinOrder hfin_ord, hfin_ord, hgen⟩,
    not_fg_units_quot_of_isQuadraticExtension ℚ F⟩

/-- The rational field `ℚ` is not a CM-field (witnessing the necessity of `1 < [K : ℚ]` in
Blanksby–Loxton, since `1 ∈ unitCircleSubgroup ℚ` generates `ℚ`). -/
theorem not_isCMField_rat : ¬ IsCMField ℚ := by
  rw [isCMField_iff_exists_aut_isConj]; rintro ⟨τ, hτ, -⟩; exact hτ (Subsingleton.elim τ 1)

/-- The unit-circle subgroup of `ℚ` consists solely of `±1`. -/
theorem mem_unitCircleSubgroup_rat_iff (α : ℚˣ) : α ∈ unitCircleSubgroup ℚ ↔ α = 1 ∨ α = -1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have habs : |(α : ℚ)| = 1 := by
      exact_mod_cast (by simpa [Complex.norm_ratCast] using h (algebraMap ℚ ℂ) :
        ‖((α : ℚ) : ℂ)‖ = 1)
    rcases (abs_eq zero_le_one).mp habs with h1 | h1 <;> [left; right] <;> exact Units.ext h1
  · rcases h with rfl | rfl; exacts [Subgroup.one_mem _, neg_one_mem_unitCircleSubgroup]

end Witnesses

end NumberField
