/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex
public import PaperLib.Algebra.KTheory.VoronoiTorsion.CongruenceThreeFree
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-!
# Dirichlet Scalar Unit Augmentation of Arithmetic Special Linear Groups

Establishes under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `0` megatheorems)
the central Dirichlet fundamental-unit augmentation of `SL_N(𝓞 F₀)` inside `GL_N(𝓞 F₀)` (`2 ≤ N`)
together with split-retract injectivity on inhomogeneous degree-two bar homology:

1. **Free Dirichlet Scalar Augmentation (`AugSL`, `augToGL`,
   `augToGL_injective_and_quotient_le`)**:
   adjoins the torsion-free Dirichlet fundamental unit lattice
   `Multiplicative (Fin (Units.rank F₀) → ℤ)` by central scalar matrices to `SL_N(𝓞 F₀)`, embedding
   `AugSL F₀ N` injectively as a normal finite-index subgroup of `GL_N(𝓞 F₀)` with quotient bounded
   by `Real.exp (12 * ([F₀ : ℚ] * N) ^ 6 * Real.log (2 * |D_{F₀}|))`.
2. **Split-Retract Degree-Two Bar Homology Injectivity (`barHomMap_injective_of_retract`)**:
   proves that any group homomorphism `i : G₁ →* G₂` admitting a left inverse `p : G₂ →* G₁`
   induces an injective homomorphism `barHomMap i : BarHomGroup G₁ →+ BarHomGroup G₂`.
-/

public noncomputable section

open Finset Function Matrix Module NumberField
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex
open PaperLib.Algebra.KTheory.VoronoiTorsion.CongruenceThreeFree
open scoped BigOperators Matrix NumberField

namespace PaperLib.Algebra.KTheory.BassMilnorSerre.ScalarUnitAugment

/-! ### 1. Dirichlet Scalar Augmentation `AugSL F₀ N ↪ GL_N(𝓞 F₀)` and Finite-Index Cap -/

/-- Direct product `SL_N(𝓞 F₀) × Multiplicative (Fin (Units.rank F₀) → ℤ)` augmenting
`SL_N(𝓞 F₀)` by the torsion-free Dirichlet fundamental unit lattice (`\label{def:bms-sua-aug}`). -/
@[expose]
def AugSL (F₀ : Type) [Field F₀] [NumberField F₀] (N : ℕ) : Type :=
  Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀) ×
    Multiplicative (Fin (NumberField.Units.rank F₀) → ℤ)

/-- Canonical direct-product group structure on `AugSL F₀ N` (`\label{def:bms-sua-aug}`). -/
instance instGroupAugSL (F₀ : Type) [Field F₀] [NumberField F₀] (N : ℕ) :
    Group (AugSL F₀ N) :=
  inferInstanceAs
    (Group
      (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀) ×
        Multiplicative (Fin (NumberField.Units.rank F₀) → ℤ)))

/-- Group homomorphism `AugSL F₀ N →* GL_N(𝓞 F₀)` multiplying `s.toGL` by the central scalar
matrix of the fundamental-unit product `∏ i, (fundSystem F₀ i) ^ (e i)`
(`\label{def:bms-sua-aug}`). -/
@[expose]
def augToGL (F₀ : Type) [Field F₀] [NumberField F₀] (N : ℕ) :
    AugSL F₀ N →* GL (Fin N) (𝓞 F₀) where
  toFun p :=
    let u : (𝓞 F₀)ˣ :=
      ∏ i : Fin (NumberField.Units.rank F₀),
        (NumberField.Units.fundSystem F₀ i) ^ (Multiplicative.toAdd p.2 i)
    let sc : GL (Fin N) (𝓞 F₀) :=
      { val := (u : 𝓞 F₀) • (1 : Matrix (Fin N) (Fin N) (𝓞 F₀))
        inv := ((u⁻¹ : (𝓞 F₀)ˣ) : 𝓞 F₀) • (1 : Matrix (Fin N) (Fin N) (𝓞 F₀))
        val_inv := by simp [smul_smul]
        inv_val := by simp [smul_smul] }
    p.1.toGL * sc
  map_one' := by
    apply Units.ext
    change (1 : Matrix (Fin N) (Fin N) (𝓞 F₀)) *
      ((((∏ i : Fin (NumberField.Units.rank F₀),
        (NumberField.Units.fundSystem F₀ i) ^ (0 : ℤ) : (𝓞 F₀)ˣ) : 𝓞 F₀)) •
        (1 : Matrix (Fin N) (Fin N) (𝓞 F₀))) = 1
    simp
  map_mul' := by
    rintro ⟨s₁, e₁⟩ ⟨s₂, e₂⟩
    apply Units.ext
    have hu :
        (∏ i : Fin (NumberField.Units.rank F₀),
          (NumberField.Units.fundSystem F₀ i) ^ (Multiplicative.toAdd (e₁ * e₂) i)) =
        (∏ i, (NumberField.Units.fundSystem F₀ i) ^ (Multiplicative.toAdd e₁ i)) *
          (∏ i, (NumberField.Units.fundSystem F₀ i) ^ (Multiplicative.toAdd e₂ i)) := by
      change (∏ i, (NumberField.Units.fundSystem F₀ i) ^
          (Multiplicative.toAdd e₁ i + Multiplicative.toAdd e₂ i)) = _
      simp_rw [_root_.zpow_add]
      exact Finset.prod_mul_distrib
    change (s₁.1 * s₂.1) *
        ((((∏ i, (NumberField.Units.fundSystem F₀ i) ^
          (Multiplicative.toAdd (e₁ * e₂) i) : (𝓞 F₀)ˣ) : 𝓞 F₀)) •
          (1 : Matrix (Fin N) (Fin N) (𝓞 F₀))) =
      (s₁.1 *
        ((((∏ i, (NumberField.Units.fundSystem F₀ i) ^
          (Multiplicative.toAdd e₁ i) : (𝓞 F₀)ˣ) : 𝓞 F₀)) • 1)) *
      (s₂.1 *
        ((((∏ i, (NumberField.Units.fundSystem F₀ i) ^
          (Multiplicative.toAdd e₂ i) : (𝓞 F₀)ˣ) : 𝓞 F₀)) • 1))
    rw [hu, Units.val_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]
    rw [mul_comm]

private def freeUnitHom (F₀ : Type) [Field F₀] [NumberField F₀] :
    Multiplicative (Fin (NumberField.Units.rank F₀) → ℤ) →* (𝓞 F₀)ˣ where
  toFun e :=
    ∏ i : Fin (NumberField.Units.rank F₀),
      (NumberField.Units.fundSystem F₀ i) ^ (Multiplicative.toAdd e i)
  map_one' := by simp
  map_mul' a b := by
    change (∏ i, (NumberField.Units.fundSystem F₀ i) ^
        (Multiplicative.toAdd a i + Multiplicative.toAdd b i)) = _
    simp_rw [_root_.zpow_add]
    exact Finset.prod_mul_distrib

private theorem freeUnitHom_injective (F₀ : Type) [Field F₀] [NumberField F₀] :
    Function.Injective (freeUnitHom F₀) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro e he
  rw [MonoidHom.mem_ker] at he
  have h1 : (1 : (𝓞 F₀)ˣ) =
      ((1 : NumberField.Units.torsion F₀) : (𝓞 F₀)ˣ) *
        ∏ i, (NumberField.Units.fundSystem F₀ i) ^ (Multiplicative.toAdd e i) := by
    rw [Subgroup.coe_one, one_mul]
    exact he.symm
  have hrepr := NumberField.Units.fun_eq_repr F₀ (Subgroup.one_mem _) h1
  rw [QuotientGroup.mk_one, ofMul_one, map_zero] at hrepr
  rw [Subgroup.mem_bot]
  exact Multiplicative.toAdd.injective hrepr

private theorem det_augToGL (F₀ : Type) [Field F₀] [NumberField F₀] (N : ℕ)
    (p : AugSL F₀ N) :
    GeneralLinearGroup.det (augToGL F₀ N p) = (freeUnitHom F₀ p.2) ^ N := by
  let u : (𝓞 F₀)ˣ := freeUnitHom F₀ p.2
  let sc : GL (Fin N) (𝓞 F₀) :=
    { val := (u : 𝓞 F₀) • (1 : Matrix (Fin N) (Fin N) (𝓞 F₀))
      inv := ((u⁻¹ : (𝓞 F₀)ˣ) : 𝓞 F₀) • (1 : Matrix (Fin N) (Fin N) (𝓞 F₀))
      val_inv := by simp [smul_smul]
      inv_val := by simp [smul_smul] }
  have heq : augToGL F₀ N p = p.1.toGL * sc := rfl
  rw [heq, map_mul, Matrix.SpecialLinearGroup.coeToGL_det, one_mul]
  apply Units.ext
  change ((u : 𝓞 F₀) • (1 : Matrix (Fin N) (Fin N) (𝓞 F₀))).det = ((u ^ N : (𝓞 F₀)ˣ) : 𝓞 F₀)
  rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one, Units.val_pow_eq_pow_val]

private theorem mem_range_augToGL_iff (F₀ : Type) [Field F₀] [NumberField F₀] (N : ℕ)
    (g : GL (Fin N) (𝓞 F₀)) :
    g ∈ (augToGL F₀ N).range ↔
      ∃ e : Multiplicative (Fin (NumberField.Units.rank F₀) → ℤ),
        GeneralLinearGroup.det g = (freeUnitHom F₀ e) ^ N := by
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨p.2, by rw [← hp, det_augToGL]⟩, fun ⟨e, hdet⟩ ↦ ?_⟩
  let u : (𝓞 F₀)ˣ := freeUnitHom F₀ e
  let sc : GL (Fin N) (𝓞 F₀) :=
    { val := (u : 𝓞 F₀) • (1 : Matrix (Fin N) (Fin N) (𝓞 F₀))
      inv := ((u⁻¹ : (𝓞 F₀)ˣ) : 𝓞 F₀) • (1 : Matrix (Fin N) (Fin N) (𝓞 F₀))
      val_inv := by simp [smul_smul]
      inv_val := by simp [smul_smul] }
  have hsc_det : GeneralLinearGroup.det sc = u ^ N := by
    apply Units.ext
    change ((u : 𝓞 F₀) • (1 : Matrix (Fin N) (Fin N) (𝓞 F₀))).det = ((u ^ N : (𝓞 F₀)ˣ) : 𝓞 F₀)
    rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one, Units.val_pow_eq_pow_val]
  let sGL : GL (Fin N) (𝓞 F₀) := g * sc⁻¹
  have hs_det : sGL.1.det = 1 := by
    have hd : GeneralLinearGroup.det sGL = 1 := by
      rw [map_mul, map_inv, hdet, hsc_det, mul_inv_cancel]
    exact congrArg Units.val hd
  let s : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀) := ⟨sGL.1, hs_det⟩
  refine ⟨(s, e), ?_⟩
  apply Units.ext
  change (sGL * sc).1 = g.1
  rw [show sGL * sc = g by dsimp only [sGL]; group]

private theorem torsion_card_le_three_pow
    (F₀ : Type) [Field F₀] [NumberField F₀] :
    Nat.card (NumberField.Units.torsion F₀) ≤ 3 ^ (Module.finrank ℚ F₀ * 4) := by
  let torsToSL2 : NumberField.Units.torsion F₀ →* Matrix.SpecialLinearGroup (Fin 2) (𝓞 F₀) :=
    { toFun := fun ζ ↦
        ⟨Matrix.diagonal ![((ζ.1 : (𝓞 F₀)ˣ) : 𝓞 F₀), (((ζ.1)⁻¹ : (𝓞 F₀)ˣ) : 𝓞 F₀)], by
          rw [Matrix.det_fin_two]
          simp [Units.mul_inv]⟩
      map_one' := by
        apply Subtype.ext
        ext i j
        fin_cases i
        · fin_cases j
          · simp
          · simp
        · fin_cases j
          · simp
          · simp
      map_mul' := fun a b ↦ by
        apply Subtype.ext
        change Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
        rw [Matrix.diagonal_mul_diagonal]
        ext i j
        fin_cases i
        · fin_cases j
          · simp
          · simp
        · fin_cases j
          · simp
          · simp [mul_comm] }
  let qMap := (QuotientGroup.mk' (prinCongSubgroup (𝓞 F₀) 2 3)).comp torsToSL2
  have hinj : Function.Injective qMap := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro ζ hζ
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff] at hζ
    have hpow_ζ : ζ ^ NumberField.Units.torsionOrder F₀ = 1 :=
      Subtype.ext (NumberField.Units.pow_torsionOrder_eq_one F₀ ζ.2)
    have hpow_sl : (torsToSL2 ζ) ^ NumberField.Units.torsionOrder F₀ = 1 := by
      rw [← map_pow, hpow_ζ, map_one]
    have h1 := prinCongSubgroup_three_torsion_free F₀ hζ
      (NumberField.Units.torsionOrder_pos F₀) hpow_sl
    have h00 : (torsToSL2 ζ).1 0 0 = 1 := by
      rw [h1]
      rfl
    change ((ζ.1 : (𝓞 F₀)ˣ) : 𝓞 F₀) = 1 at h00
    rw [Subgroup.mem_bot]
    exact Subtype.ext (Units.ext h00)
  obtain ⟨_, _, hFinIdx, hIdxLe⟩ := prinCongSubgroup_index_le_pow F₀ 2 3
  have hIdxLe' : (prinCongSubgroup (𝓞 F₀) 2 3).index ≤ 3 ^ (Module.finrank ℚ F₀ * 4) := by
    simpa using hIdxLe
  have hFinQuot :
      Finite (Matrix.SpecialLinearGroup (Fin 2) (𝓞 F₀) ⧸ prinCongSubgroup (𝓞 F₀) 2 3) :=
    @Subgroup.finite_quotient_of_finiteIndex _ _ (prinCongSubgroup (𝓞 F₀) 2 3) hFinIdx
  let _ := hFinQuot
  exact (Nat.card_le_card_of_injective qMap hinj).trans hIdxLe'

/-- **Injectivity, Normality, and Finite-Index Bound of `augToGL F₀ N` (`2 ≤ N`)**:
establishes injectivity of `augToGL F₀ N`, normality of its image inside `GL_N(𝓞 F₀)`, finiteness
of the coset quotient `GL_N(𝓞 F₀) ⧸ (augToGL F₀ N).range`, and the explicit single-exponential
discriminant bound on its cardinality (`\label{thm:bms-sua-index}`). -/
theorem augToGL_injective_and_quotient_le
    (F₀ : Type) [Field F₀] [NumberField F₀] {N : ℕ} (hN2 : 2 ≤ N) :
    Function.Injective (augToGL F₀ N) ∧
      (augToGL F₀ N).range.Normal ∧
      Finite (GL (Fin N) (𝓞 F₀) ⧸ (augToGL F₀ N).range) ∧
      (Nat.card (GL (Fin N) (𝓞 F₀) ⧸ (augToGL F₀ N).range) : ℝ) ≤
        Real.exp (12 * ((Module.finrank ℚ F₀ * N : ℕ) : ℝ) ^ 6 *
          Real.log (2 * ((NumberField.discr F₀).natAbs : ℝ))) := by
  have hN1 : 1 ≤ N := by omega
  have hinj : Function.Injective (augToGL F₀ N) := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro p hp
    rw [MonoidHom.mem_ker] at hp
    rcases p with ⟨s, e⟩
    have hdet : (freeUnitHom F₀ e) ^ N = 1 := by
      rw [← det_augToGL F₀ N (s, e), hp, map_one]
    rw [← map_pow] at hdet
    have heN : e ^ N = 1 := freeUnitHom_injective F₀ (hdet.trans (map_one _).symm)
    have he1 : e = 1 := by
      apply Multiplicative.toAdd.injective
      ext i
      have hi : (N : ℤ) * Multiplicative.toAdd e i = 0 := by
        simpa [toAdd_pow, nsmul_eq_mul] using congrFun (congrArg Multiplicative.toAdd heN) i
      exact (mul_eq_zero.mp hi).resolve_left (by omega)
    subst he1
    have hsl : s.toGL = 1 := by
      apply Units.ext
      have hval : (augToGL F₀ N (s, 1)).1 = 1 := congrArg Units.val hp
      change s.1 *
        ((((∏ i : Fin (NumberField.Units.rank F₀),
          (NumberField.Units.fundSystem F₀ i) ^ (0 : ℤ) : (𝓞 F₀)ˣ) : 𝓞 F₀)) •
          (1 : Matrix (Fin N) (Fin N) (𝓞 F₀))) = 1 at hval
      simpa using hval
    have hs1 : s = 1 := Matrix.SpecialLinearGroup.toGL_injective (hsl.trans (map_one _).symm)
    subst hs1
    exact Subgroup.one_mem ⊥
  let powHom : Multiplicative (Fin (NumberField.Units.rank F₀) → ℤ) →* (𝓞 F₀)ˣ :=
    (powMonoidHom N).comp (freeUnitHom F₀)
  let powSub : Subgroup (𝓞 F₀)ˣ := powHom.range
  have hRangeEq : (augToGL F₀ N).range = powSub.comap GeneralLinearGroup.det := by
    ext g
    rw [mem_range_augToGL_iff, Subgroup.mem_comap]
    exact ⟨fun ⟨e, h⟩ ↦ ⟨e, h.symm⟩, fun ⟨e, h⟩ ↦ ⟨e, h.symm⟩⟩
  have hNorm : (augToGL F₀ N).range.Normal :=
    ⟨fun g hg x ↦ by
      rw [hRangeEq, Subgroup.mem_comap] at hg ⊢
      have hdet_conj : GeneralLinearGroup.det (x * g * x⁻¹) = GeneralLinearGroup.det g := by
        rw [map_mul, map_mul, map_inv, mul_comm (GeneralLinearGroup.det x), mul_assoc,
          mul_inv_cancel, mul_one]
      rwa [hdet_conj]⟩
  have _ : (augToGL F₀ N).range.Normal := hNorm
  let _ : NeZero N := ⟨by omega⟩
  let Cover := NumberField.Units.torsion F₀ × (Fin (NumberField.Units.rank F₀) → Fin N)
  let repUnit : Cover → (𝓞 F₀)ˣ ⧸ powSub := fun ⟨ζ, r⟩ ↦
    QuotientGroup.mk' powSub
      ((ζ.1 : (𝓞 F₀)ˣ) *
        ∏ i : Fin (NumberField.Units.rank F₀),
          (NumberField.Units.fundSystem F₀ i) ^ ((r i : ℕ) : ℤ))
  have hSurjUnit : Function.Surjective repUnit := fun q ↦ by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective powSub q
    obtain ⟨⟨ζ, f⟩, hu_eq, _⟩ := NumberField.Units.exist_unique_eq_mul_prod F₀ u
    dsimp only at hu_eq
    let qVec : Fin (NumberField.Units.rank F₀) → ℤ := fun i ↦ f i / (N : ℤ)
    let rVec : Fin (NumberField.Units.rank F₀) → Fin N := fun i ↦
      ⟨(f i % (N : ℤ)).toNat, by
        have hlt : f i % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos (f i) (by omega)
        have hnn : 0 ≤ f i % (N : ℤ) := Int.emod_nonneg (f i) (by omega)
        omega⟩
    refine ⟨(ζ, rVec), ?_⟩
    change QuotientGroup.mk' powSub _ = QuotientGroup.mk' powSub u
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
    refine ⟨Multiplicative.ofAdd qVec, ?_⟩
    change (∏ i, (NumberField.Units.fundSystem F₀ i) ^ (qVec i)) ^ N =
      ((ζ.1 : (𝓞 F₀)ˣ) * ∏ i, (NumberField.Units.fundSystem F₀ i) ^ ((rVec i : ℕ) : ℤ))⁻¹ * u
    rw [hu_eq, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left, ← Finset.prod_inv_distrib,
      ← Finset.prod_mul_distrib, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_neg, ← _root_.zpow_add]
    refine congrArg ((NumberField.Units.fundSystem F₀ i) ^ ·) ?_
    have hr_cast : ((rVec i : ℕ) : ℤ) = f i % (N : ℤ) := by
      dsimp only [rVec]
      have hnn : 0 ≤ f i % (N : ℤ) := Int.emod_nonneg (f i) (by omega)
      omega
    dsimp only [qVec]
    rw [hr_cast]
    have hdiv := Int.mul_ediv_add_emod (f i) (N : ℤ)
    linear_combination hdiv
  have hFinUnitQuot : Finite ((𝓞 F₀)ˣ ⧸ powSub) := Finite.of_surjective repUnit hSurjUnit
  let _ := hFinUnitQuot
  let detToQuot : GL (Fin N) (𝓞 F₀) ⧸ (augToGL F₀ N).range →* ((𝓞 F₀)ˣ ⧸ powSub) :=
    QuotientGroup.lift (augToGL F₀ N).range
      ((QuotientGroup.mk' powSub).comp GeneralLinearGroup.det) (by
        intro g hg
        rw [hRangeEq, Subgroup.mem_comap] at hg
        rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
          QuotientGroup.eq_one_iff]
        exact hg)
  have hinjDet : Function.Injective detToQuot := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro q hq
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (augToGL F₀ N).range q
    rw [MonoidHom.mem_ker] at hq
    change QuotientGroup.mk' powSub (GeneralLinearGroup.det g) = 1 at hq
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hq
    rw [Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, hRangeEq]
    exact hq
  have hFinGLQuot : Finite (GL (Fin N) (𝓞 F₀) ⧸ (augToGL F₀ N).range) :=
    Finite.of_injective detToQuot hinjDet
  let _ := hFinGLQuot
  let d := Module.finrank ℚ F₀
  have hinj_emb : Function.Injective (InfinitePlace.embedding (K := F₀)) := fun a b h ↦ by
    rw [← InfinitePlace.mk_embedding a, ← InfinitePlace.mk_embedding b, h]
  have hcard_inf : Fintype.card (InfinitePlace F₀) ≤ d :=
    (Fintype.card_le_of_injective _ hinj_emb).trans_eq (Embeddings.card F₀ ℂ)
  have hrank_le : NumberField.Units.rank F₀ ≤ d :=
    (Nat.sub_le (Fintype.card (InfinitePlace F₀)) 1).trans hcard_inf
  have hCardCover : Nat.card Cover =
      Nat.card (NumberField.Units.torsion F₀) * N ^ (NumberField.Units.rank F₀) := by
    rw [Nat.card_prod]
    congr 1
    let _ : Fintype (Fin (NumberField.Units.rank F₀) → Fin N) := inferInstance
    rw [Nat.card_eq_fintype_card, Fintype.card_pi, prod_const, card_univ, Fintype.card_fin,
      Fintype.card_fin]
  have hCardGL :
      Nat.card (GL (Fin N) (𝓞 F₀) ⧸ (augToGL F₀ N).range) ≤
        3 ^ (d * N ^ 2) * 3 ^ (d * N ^ 2) := by
    have h1 : Nat.card (GL (Fin N) (𝓞 F₀) ⧸ (augToGL F₀ N).range) ≤ Nat.card Cover :=
      (Nat.card_le_card_of_injective detToQuot hinjDet).trans
        (Nat.card_le_card_of_surjective repUnit hSurjUnit)
    rw [hCardCover] at h1
    have htors : Nat.card (NumberField.Units.torsion F₀) ≤ 3 ^ (d * N ^ 2) :=
      (torsion_card_le_three_pow F₀).trans
        (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left d (by nlinarith)))
    have hpowN : N ^ (NumberField.Units.rank F₀) ≤ 3 ^ (d * N ^ 2) :=
      calc N ^ (NumberField.Units.rank F₀)
          ≤ N ^ d := Nat.pow_le_pow_right hN1 hrank_le
        _ ≤ (3 ^ N) ^ d :=
            Nat.pow_le_pow_left (Nat.lt_pow_self (by norm_num : 1 < 3)).le d
        _ = 3 ^ (d * N) := by rw [← pow_mul, mul_comm]
        _ ≤ 3 ^ (d * N ^ 2) :=
            Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left d (by nlinarith))
    exact h1.trans (Nat.mul_le_mul htors hpowN)
  have hm1 : (1 : ℝ) ≤ ((d * N : ℕ) : ℝ) :=
    Nat.one_le_cast.mpr (Nat.mul_pos Module.finrank_pos hN1)
  have hp36 : ((d * N : ℕ) : ℝ) ^ 3 ≤ ((d * N : ℕ) : ℝ) ^ 6 :=
    pow_le_pow_right₀ hm1 (by omega : 3 ≤ 6)
  have hEnv3 :
      ((3 ^ (d * N ^ 2) : ℕ) : ℝ) ≤
        Real.exp (6 * ((d * N : ℕ) : ℝ) ^ 6 *
          Real.log (2 * ((NumberField.discr F₀).natAbs : ℝ))) :=
    (three_pow_le_exp_discr F₀ hN1).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp36 (by norm_num)) (log_two_discr_nonneg F₀)))
  have hEnvTot :
      (Nat.card (GL (Fin N) (𝓞 F₀) ⧸ (augToGL F₀ N).range) : ℝ) ≤
        Real.exp (12 * ((d * N : ℕ) : ℝ) ^ 6 *
          Real.log (2 * ((NumberField.discr F₀).natAbs : ℝ))) := by
    calc (Nat.card (GL (Fin N) (𝓞 F₀) ⧸ (augToGL F₀ N).range) : ℝ)
        ≤ ((3 ^ (d * N ^ 2) : ℕ) : ℝ) * ((3 ^ (d * N ^ 2) : ℕ) : ℝ) := by
          exact_mod_cast hCardGL
      _ ≤ Real.exp (6 * ((d * N : ℕ) : ℝ) ^ 6 *
            Real.log (2 * ((NumberField.discr F₀).natAbs : ℝ))) *
          Real.exp (6 * ((d * N : ℕ) : ℝ) ^ 6 *
            Real.log (2 * ((NumberField.discr F₀).natAbs : ℝ))) :=
          mul_le_mul hEnv3 hEnv3 (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (12 * ((d * N : ℕ) : ℝ) ^ 6 *
            Real.log (2 * ((NumberField.discr F₀).natAbs : ℝ))) := by
          rw [← Real.exp_add]
          exact congrArg Real.exp (by ring)
  exact ⟨hinj, hNorm, hFinGLQuot, hEnvTot⟩

/-! ### 2. Split-Retract Injectivity on Degree-Two Bar Homology -/

/-- **Split-Retract Injectivity on Degree-Two Bar Homology**:
any group homomorphism `i : G₁ →* G₂` admitting a left inverse `p : G₂ →* G₁` (`∀ x, p (i x) = x`)
induces an injective homomorphism `barHomMap i : BarHomGroup G₁ →+ BarHomGroup G₂`
(`\label{thm:bms-sua-retract}`). -/
theorem barHomMap_injective_of_retract {G₁ G₂ : Type} [Group G₁] [Group G₂]
    (i : G₁ →* G₂) (p : G₂ →* G₁) (hsec : ∀ x : G₁, p (i x) = x) :
    Function.Injective (barHomMap i) := by
  have hpair : (barPairMap p).comp (barPairMap i) = AddMonoidHom.id ((G₁ × G₁) →₀ ℤ) := by
    refine Finsupp.addHom_ext' fun q ↦ AddMonoidHom.ext_int ?_
    change
      (Finsupp.linearCombination ℤ fun r : G₂ × G₂ ↦
        Finsupp.single (p r.1, p r.2) (1 : ℤ))
        ((Finsupp.linearCombination ℤ fun s : G₁ × G₁ ↦
          Finsupp.single (i s.1, i s.2) (1 : ℤ)) (Finsupp.single q (1 : ℤ))) =
      Finsupp.single q 1
    simp only [Finsupp.linearCombination_single, one_smul, hsec q.1, hsec q.2]
  have hret : ∀ c : BarHomGroup G₁, barHomMap p (barHomMap i c) = c := fun c ↦ by
    refine QuotientAddGroup.induction_on c fun z ↦ ?_
    change QuotientAddGroup.mk' _ ⟨barPairMap p (barPairMap i z.1), _⟩ =
      QuotientAddGroup.mk' _ z
    refine congrArg (QuotientAddGroup.mk' _) (Subtype.ext ?_)
    exact DFunLike.congr_fun hpair z.1
  exact Function.LeftInverse.injective hret

/-! ### 3. Concrete Ground Producers over `ℚ` and `PUnit` -/

/-- Closed `0`-binder ground witness exercising `AugSL ℚ 2`, `augToGL ℚ 2`, and
`barHomMap_injective_of_retract` (`\label{prop:bms-sua-ground}`). -/
theorem ground_scalarUnit_augment :
    (1 : AugSL ℚ 2) * 1 = 1 ∧
      augToGL ℚ 2 1 = 1 ∧
      Function.Injective (barHomMap (MonoidHom.id PUnit.{1})) := by
  exact ⟨mul_one 1, map_one _,
    barHomMap_injective_of_retract (MonoidHom.id PUnit.{1}) (MonoidHom.id PUnit.{1}) fun _ ↦ rfl⟩

end PaperLib.Algebra.KTheory.BassMilnorSerre.ScalarUnitAugment

end
