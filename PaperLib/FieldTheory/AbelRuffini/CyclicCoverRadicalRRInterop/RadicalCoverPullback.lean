/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.FieldTheory.AbelRuffini.RadicalSolvability.RadicalGaloisQuintic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.FieldTheory.FunctionField.Divisor.Conorm
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.SectionRing

import Mathlib.NumberTheory.Real.Irrational
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Automorphism
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Conorm
import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.FieldTheory.Kummer.Cyclic
import TauCeti.FieldTheory.RatFunc.PowerTower

/-!
# Radical Function-Field Covers and Riemann–Roch Pullback Bridge

This module bridges radical tower solvability theory with Kummer cyclic extensions and the
Riemann–Roch / section-ring formalism for algebraic function fields.

## Main definitions

* `PaperLib.FieldTheory.AbelRuffini.riemannRochPullbackLinearMap`: the injective `k`-linear
  pullback map `L(D) →ₗ[k] L(Con D)` along a finite extension `F' / F` of function fields.
* `PaperLib.FieldTheory.AbelRuffini.sectionRingPullbackAlgHom`: the injective graded `k`-algebra
  pullback homomorphism `R(D) →ₐ[k] R(Con D)`.
* `PaperLib.FieldTheory.AbelRuffini.kummerEigenspaceDivisor`: the `j`-th Kummer eigenspace
  divisor `⌊(j / m) · div(f)⌋` on `F / k`.
* `PaperLib.FieldTheory.AbelRuffini.kummerRadicalCoverRiemannRochEquivPi`: the `k`-linear
  Kummer–Fourier decomposition of `L(Con D)` into `∏ j, L(D + ⌊(j / m) · div(f)⌋)`.

## Main results

1. **Simple radical step degree divisibility and Kummer structure**:
   * `PaperLib.FieldTheory.AbelRuffini.isSimpleRadicalStep_finrank_dvd`
   * `PaperLib.FieldTheory.AbelRuffini.isSimpleRadicalStep_finrank_le_mul`
   * `PaperLib.FieldTheory.AbelRuffini.simpleRadicalStep_degDivisibility`
   * `PaperLib.FieldTheory.AbelRuffini.simpleRadicalStep_isGalois_isCyclic`
2. **Radical tower concatenation, solvability, and function-field preservation**:
   * `PaperLib.FieldTheory.AbelRuffini.radicalTower_concat_solvableLength`
   * `PaperLib.FieldTheory.AbelRuffini.radicalTower_step_finrank_dvd`
   * `PaperLib.FieldTheory.AbelRuffini.radicalTower_concat_splits_isSolvable_gal`
   * `PaperLib.FieldTheory.AbelRuffini.radicalTower_top_isFunctionField`
3. **Functorial pullback along simple radical covers**:
   * `PaperLib.FieldTheory.AbelRuffini.kummerRadicalCover_riemannRochPullback`
4. **Kummer eigenspace pole-order bounds and exact Fourier decomposition**:
   * `PaperLib.FieldTheory.AbelRuffini.mem_riemannRochSpace_conorm_mul_pow_iff`
   * `PaperLib.FieldTheory.AbelRuffini.kummerRadicalCover_finrank_mul_dim_le`
   * `PaperLib.FieldTheory.AbelRuffini.kummerRadicalCoverRiemannRochEquivPi_sum_mul_pow`
   * `PaperLib.FieldTheory.AbelRuffini.kummerRadicalCover_dim_conorm_eq_sum`

All proofs use only standard Lean axioms.

## References

* [M. Rosen, *Number Theory in Function Fields*][rosen2002] (2002), Springer-Verlag New York, Ch. 5,
  Ch. 7, ISBN 978-0-387-95335-9.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. VI,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
-/

public section

namespace PaperLib.FieldTheory.AbelRuffini

open Polynomial
open scoped IntermediateField
open FieldTheory.KummerKrullRadical

universe u v w

/-! ### Section 1: Simple Radical Step Degree Divisibility & Kummer Structure -/

private def supAdjoinGen {K : Type u} {E : Type v} [Field K] [Field E] [Algebra K E]
    {M₁ M₂ : IntermediateField K E} {α : E}
    (hM₂ : M₂ = M₁ ⊔ IntermediateField.adjoin K {α}) : M₂ :=
  ⟨α, hM₂ ▸ (le_sup_right : IntermediateField.adjoin K {α} ≤
    M₁ ⊔ IntermediateField.adjoin K {α})
    (IntermediateField.mem_adjoin_simple_self K α)⟩

private theorem adjoin_supAdjoinGen_eq_top {K : Type u} {E : Type v}
    [Field K] [Field E] [Algebra K E]
    {M₁ M₂ : IntermediateField K E} {α : E}
    (hM₂ : M₂ = M₁ ⊔ IntermediateField.adjoin K {α}) :
    let _ : Algebra M₁ M₂ := (IntermediateField.inclusion (hM₂ ▸ le_sup_left)).toRingHom.toAlgebra
    IntermediateField.adjoin M₁ ({supAdjoinGen hM₂} : Set M₂) = ⊤ := by
  let _ : Algebra M₁ M₂ := (IntermediateField.inclusion (hM₂ ▸ le_sup_left)).toRingHom.toAlgebra
  have _ : IsScalarTower K M₁ M₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let s : M₂ := supAdjoinGen hM₂
  rw [eq_top_iff]
  intro x _
  have hx : (x : E) ∈ M₁ ⊔ IntermediateField.adjoin K {α} := hM₂ ▸ x.2
  have hle : M₁ ⊔ IntermediateField.adjoin K {α} ≤
      ((IntermediateField.adjoin M₁ ({s} : Set M₂)).restrictScalars K).map M₂.val := by
    refine sup_le ?_ ?_
    · intro y hy
      refine ⟨algebraMap M₁ M₂ (⟨y, hy⟩ : M₁), ?_, rfl⟩
      exact IntermediateField.algebraMap_mem _ (⟨y, hy⟩ : M₁)
    · rw [IntermediateField.adjoin_le_iff]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨s, IntermediateField.mem_adjoin_simple_self M₁ s, rfl⟩
  obtain ⟨z, hz, hzx⟩ := hle hx
  have hzeq : z = x := Subtype.ext hzx
  rwa [← hzeq]

private theorem finrank_le_of_pow_eq_of_adjoin_eq_top {F : Type u} {F' : Type v}
    [Field F] [Field F'] [Algebra F F']
    {m : ℕ} (hm : 0 < m) {f : F} {y : F'}
    (hy : y ^ m = algebraMap F F' f) (hgen : F⟮y⟯ = ⊤) :
    FiniteDimensional F F' ∧ Module.finrank F F' ≤ m := by
  have hint : IsIntegral F y := IsIntegral.of_pow hm (hy ▸ isIntegral_algebraMap)
  have _ : FiniteDimensional F F⟮y⟯ := IntermediateField.adjoin.finiteDimensional hint
  have heq : F⟮y⟯ ≃ₐ[F] F' :=
    (IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv
  exact ⟨Module.Finite.equiv heq.toLinearEquiv,
    TauCeti.IntermediateField.finrank_le_of_adjoin_simple_eq_top_of_pow_mem
      hgen hm.ne' ⟨f, hy.symm⟩⟩

/-- In a simple radical step `M₁ ≤ M₂` over a field `K` with `M₁` finite-dimensional over `K`,
the degree `[M₁ : K]` divides `[M₂ : K]`. -/
theorem isSimpleRadicalStep_finrank_dvd
    {K : Type u} {E : Type v} [Field K] [Field E] [Algebra K E]
    {M₁ M₂ : IntermediateField K E} [FiniteDimensional K M₁]
    (hstep : IsSimpleRadicalStep M₁ M₂) :
    Module.finrank K M₁ ∣ Module.finrank K M₂ := by
  have hle : M₁ ≤ M₂ := hstep.le
  have _ : FiniteDimensional K M₂ := hstep.finiteDimensional
  let _ : Algebra M₁ M₂ := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have _ : IsScalarTower K M₁ M₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : FiniteDimensional M₁ M₂ := Module.Finite.of_restrictScalars_finite K M₁ M₂
  exact ⟨Module.finrank M₁ M₂, (Module.finrank_mul_finrank K M₁ M₂).symm⟩

/-- Adjoining an `n`-th root `α` of an element of `M₁` multiplies the `K`-degree of `M₁` by at
most `n`. -/
theorem isSimpleRadicalStep_finrank_le_mul
    {K : Type u} {E : Type v} [Field K] [Field E] [Algebra K E]
    {M₁ M₂ : IntermediateField K E} [FiniteDimensional K M₁]
    {α : E} {n : ℕ} (hn : 0 < n) (hα : α ^ n ∈ M₁)
    (hM₂ : M₂ = M₁ ⊔ IntermediateField.adjoin K {α}) :
    Module.finrank K M₂ ≤ Module.finrank K M₁ * n := by
  let _ : Algebra M₁ M₂ := (IntermediateField.inclusion (hM₂ ▸ le_sup_left)).toRingHom.toAlgebra
  have _ : IsScalarTower K M₁ M₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hs : (supAdjoinGen hM₂) ^ n = algebraMap M₁ M₂ ⟨α ^ n, hα⟩ := Subtype.ext rfl
  have hgen : M₁⟮supAdjoinGen hM₂⟯ = ⊤ := adjoin_supAdjoinGen_eq_top hM₂
  obtain ⟨_, hdeg⟩ := finrank_le_of_pow_eq_of_adjoin_eq_top hn hs hgen
  rw [← Module.finrank_mul_finrank K M₁ M₂]
  exact Nat.mul_le_mul_left _ hdeg

/-- **Kummer degree divisibility for a simple radical step**: when `M₁` contains a primitive
`n`-th root of unity `ζ`, adjoining an `n`-th root `α` of an element of `M₁` satisfies both
`[M₁ : K] ∣ [M₂ : K]` and `[M₂ : K] ∣ [M₁ : K] * n`. -/
theorem simpleRadicalStep_degDivisibility
    {K : Type u} {E : Type v} [Field K] [Field E] [Algebra K E]
    {M₁ M₂ : IntermediateField K E} [FiniteDimensional K M₁]
    {α : E} {n : ℕ} (hn : 0 < n) (hα : α ^ n ∈ M₁)
    (hM₂ : M₂ = M₁ ⊔ IntermediateField.adjoin K {α})
    {ζ : M₁} (hζ : IsPrimitiveRoot ζ n) :
    Module.finrank K M₁ ∣ Module.finrank K M₂ ∧
      Module.finrank K M₂ ∣ Module.finrank K M₁ * n := by
  let _ : Algebra M₁ M₂ := (IntermediateField.inclusion (hM₂ ▸ le_sup_left)).toRingHom.toAlgebra
  have _ : IsScalarTower K M₁ M₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hs : (supAdjoinGen hM₂) ^ n = algebraMap M₁ M₂ ⟨α ^ n, hα⟩ := Subtype.ext rfl
  have hgen : M₁⟮supAdjoinGen hM₂⟯ = ⊤ := adjoin_supAdjoinGen_eq_top hM₂
  have _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨_, -⟩ := finrank_le_of_pow_eq_of_adjoin_eq_top hn hs hgen
  obtain ⟨_, _, hdvd, _⟩ := TauCeti.exists_forall_mem_zpowers_apply_eq hζ hs hgen
  rw [← Module.finrank_mul_finrank K M₁ M₂]
  exact ⟨dvd_mul_right _ _, mul_dvd_mul_left _ hdvd⟩

/-- When `M₁` contains a primitive `n`-th root of unity `ζ`, a simple radical step
`M₂ = M₁(α)` with `α ^ n ∈ M₁` is Galois over `M₁` with cyclic Galois group. -/
theorem simpleRadicalStep_isGalois_isCyclic
    {K : Type u} {E : Type v} [Field K] [Field E] [Algebra K E]
    {M₁ M₂ : IntermediateField K E}
    {α : E} {n : ℕ} (hn : 0 < n) (hα : α ^ n ∈ M₁)
    (hM₂ : M₂ = M₁ ⊔ IntermediateField.adjoin K {α})
    {ζ : M₁} (hζ : IsPrimitiveRoot ζ n) :
    let _ : Algebra M₁ M₂ := (IntermediateField.inclusion (hM₂ ▸ le_sup_left)).toRingHom.toAlgebra
    IsGalois M₁ M₂ ∧ IsCyclic (M₂ ≃ₐ[M₁] M₂) := by
  let _ : Algebra M₁ M₂ := (IntermediateField.inclusion (hM₂ ▸ le_sup_left)).toRingHom.toAlgebra
  have hs : (supAdjoinGen hM₂) ^ n = algebraMap M₁ M₂ ⟨α ^ n, hα⟩ := Subtype.ext rfl
  have hgen : M₁⟮supAdjoinGen hM₂⟯ = ⊤ := adjoin_supAdjoinGen_eq_top hM₂
  have _ : NeZero n := ⟨hn.ne'⟩
  exact ⟨TauCeti.isGalois_of_pow_eq_of_adjoin_eq_top hζ hs hgen,
    TauCeti.isCyclic_of_pow_eq_of_adjoin_eq_top hζ hs hgen⟩

/-! ### Section 2: Radical Tower Concatenation, Solvability & Function-Field Preservation -/

/-- Concatenating two radical towers `T₁` and `T₂` adds their lengths, forms the compositum of
their top fields, and remains inside `solvableByRad K E`. -/
theorem radicalTower_concat_solvableLength
    {K : Type u} {E : Type v} [Field K] [Field E] [Algebra K E]
    (T₁ T₂ : RadicalTower K E) :
    (T₁.append T₂).length = T₁.length + T₂.length ∧
      (T₁.append T₂).top = T₁.top ⊔ T₂.top ∧
      (T₁.append T₂).top ≤ solvableByRad K E := by
  refine ⟨T₁.length_append T₂, T₁.top_append T₂, ?_⟩
  exact IsRadicalExtension.le_solvableByRad (isRadicalExtension_iff.mpr ⟨T₁.append T₂, rfl⟩)

/-- Appending on the left with the trivial tower preserves length. -/
theorem radicalTower_append_trivial_left_length
    {K : Type u} {E : Type v} [Field K] [Field E] [Algebra K E]
    (T : RadicalTower K E) :
    ((RadicalTower.trivial K E).append T).length = T.length := by
  rw [RadicalTower.length_append, RadicalTower.length_trivial, zero_add]

/-- Appending on the right with the trivial tower preserves length. -/
theorem radicalTower_append_trivial_right_length
    {K : Type u} {E : Type v} [Field K] [Field E] [Algebra K E]
    (T : RadicalTower K E) :
    (T.append (RadicalTower.trivial K E)).length = T.length := by
  rw [RadicalTower.length_append, RadicalTower.length_trivial, add_zero]

/-- Appending on the left with the trivial tower preserves the top intermediate field. -/
theorem radicalTower_append_trivial_left_top
    {K : Type u} {E : Type v} [Field K] [Field E] [Algebra K E]
    (T : RadicalTower K E) :
    ((RadicalTower.trivial K E).append T).top = T.top := by
  rw [RadicalTower.top_append, RadicalTower.top_trivial, bot_sup_eq]

/-- Appending on the right with the trivial tower preserves the top intermediate field. -/
theorem radicalTower_append_trivial_right_top
    {K : Type u} {E : Type v} [Field K] [Field E] [Algebra K E]
    (T : RadicalTower K E) :
    (T.append (RadicalTower.trivial K E)).top = T.top := by
  rw [RadicalTower.top_append, RadicalTower.top_trivial, sup_bot_eq]

private theorem radicalTower_step_finiteDimensional
    {K : Type u} {E : Type v} [Field K] [Field E] [Algebra K E]
    (T : RadicalTower K E) (i : Fin (T.length + 1)) :
    FiniteDimensional K (T.step i) := by
  refine Fin.induction ?_ ?_ i
  · rw [T.bot_eq]
    exact inferInstance
  · intro j ih
    have _ := ih
    exact (T.step_isRadical j).finiteDimensional

/-- Along any radical tower `T`, the `K`-degree of step `i` divides the `K`-degree of step `j`
whenever `i ≤ j`. -/
theorem radicalTower_step_finrank_dvd
    {K : Type u} {E : Type v} [Field K] [Field E] [Algebra K E]
    (T : RadicalTower K E) {i j : Fin (T.length + 1)} (hij : i ≤ j) :
    Module.finrank K (T.step i) ∣ Module.finrank K (T.step j) := by
  have hle : T.step i ≤ T.step j := T.step_mono hij
  have _ : FiniteDimensional K (T.step i) := radicalTower_step_finiteDimensional T i
  have _ : FiniteDimensional K (T.step j) := radicalTower_step_finiteDimensional T j
  let _ : Algebra (T.step i) (T.step j) := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have _ : IsScalarTower K (T.step i) (T.step j) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : FiniteDimensional (T.step i) (T.step j) :=
    Module.Finite.of_restrictScalars_finite K (T.step i) (T.step j)
  exact ⟨Module.finrank (T.step i) (T.step j),
    (Module.finrank_mul_finrank K (T.step i) (T.step j)).symm⟩

/-- If `p` splits over `T₁.top` and `q` splits over `T₂.top` for radical towers `T₁` and `T₂`, then
their product `p * q` is solvable by radicals and has solvable Galois group. -/
theorem radicalTower_concat_splits_isSolvable_gal
    {K : Type u} {E : Type v} [Field K] [Field E] [Algebra K E]
    (T₁ T₂ : RadicalTower K E) {p q : K[X]}
    (hp : (p.map (algebraMap K T₁.top)).Splits)
    (hq : (q.map (algebraMap K T₂.top)).Splits) :
    IsSolvableByRadicals (p * q) ∧ Group.IsSolvable (p * q).Gal := by
  have hp_solv : IsSolvableByRadicals p := isSolvableByRadicals_of_radicalTower T₁ hp
  have hq_solv : IsSolvableByRadicals q := isSolvableByRadicals_of_radicalTower T₂ hq
  have hpq : IsSolvableByRadicals (p * q) := isSolvableByRadicals_mul hp_solv hq_solv
  exact ⟨hpq, isSolvable_gal_of_isSolvableByRadicals hpq⟩

/-- The top field of any radical tower over an algebraic function field `F / k` is again an
algebraic function field over `k`. -/
theorem radicalTower_top_isFunctionField
    {k : Type u} {F : Type v} {E : Type w}
    [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
    [IsScalarTower k F E]
    (hF : TauCeti.IsFunctionField k F)
    (T : RadicalTower F E) :
    TauCeti.IsFunctionField k T.top := by
  have _ : FiniteDimensional F T.top :=
    IsRadicalExtension.finiteDimensional (isRadicalExtension_iff.mpr ⟨T, rfl⟩)
  exact hF.finite_extension

/-! ### Section 3: Functorial Pullback of Riemann–Roch Spaces & Section Rings -/

/-- A field extension `F' / F` generated by a single radical element `y` with `y ^ m ∈ F` (`m > 0`)
realizes `⊥ → ⊤` as a simple radical step in `IntermediateField F F'`. -/
theorem isSimpleRadicalStep_bot_top_of_pow_eq
    {F : Type u} {F' : Type v} [Field F] [Field F'] [Algebra F F']
    {m : ℕ} (hm : 0 < m) {f : F} {y : F'}
    (hy : y ^ m = algebraMap F F' f) (hgen : F⟮y⟯ = ⊤) :
    IsSimpleRadicalStep (⊥ : IntermediateField F F') ⊤ := by
  rw [isSimpleRadicalStep_iff]
  refine ⟨y, m, hm, ?_, ?_⟩
  · rw [hy]
    exact IntermediateField.algebraMap_mem _ f
  · rw [bot_sup_eq, hgen]

/-- A simple radical cover `F' = F(y)` with `y ^ m ∈ F` (`m > 0`) is finite-dimensional over `F`. -/
theorem finiteDimensional_of_pow_eq_of_adjoin_eq_top
    {F : Type u} {F' : Type v} [Field F] [Field F'] [Algebra F F']
    {m : ℕ} (hm : 0 < m) {f : F} {y : F'}
    (hy : y ^ m = algebraMap F F' f) (hgen : F⟮y⟯ = ⊤) :
    FiniteDimensional F F' :=
  (finrank_le_of_pow_eq_of_adjoin_eq_top hm hy hgen).1

/-- A simple radical cover `F' = F(y)` of an algebraic function field `F / k` is again an algebraic
function field over `k`. -/
theorem isFunctionField_of_pow_eq_of_adjoin_eq_top
    {k : Type u} {F : Type v} {F' : Type w}
    [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [Algebra F F']
    [IsScalarTower k F F']
    (hF : TauCeti.IsFunctionField k F)
    {m : ℕ} (hm : 0 < m) {f : F} {y : F'}
    (hy : y ^ m = algebraMap F F' f) (hgen : F⟮y⟯ = ⊤) :
    TauCeti.IsFunctionField k F' := by
  have _ : FiniteDimensional F F' := finiteDimensional_of_pow_eq_of_adjoin_eq_top hm hy hgen
  exact hF.finite_extension

/-- The `k`-linear pullback map `L(D) →ₗ[k] L(Con D)` induced by `algebraMap F F'` on a finite
extension `F' / F` of function fields over `k`. -/
noncomputable def riemannRochPullbackLinearMap
    {k : Type u} {F : Type v} {F' : Type w}
    [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [Algebra F F']
    [IsScalarTower k F F'] [FiniteDimensional F F']
    (hF' : TauCeti.IsFunctionField k F') (D : TauCeti.Divisor k F) :
    TauCeti.riemannRochSpace D →ₗ[k]
      TauCeti.riemannRochSpace (TauCeti.Divisor.conorm k F' D) where
  toFun g := ⟨algebraMap F F' (g : F), (TauCeti.mem_riemannRochSpace_conorm_iff hF' D g).mpr g.2⟩
  map_add' g₁ g₂ := Subtype.ext (map_add (algebraMap F F') (g₁ : F) (g₂ : F))
  map_smul' c g := Subtype.ext <| by
    simp only [Submodule.coe_smul, RingHom.id_apply, Algebra.smul_def, map_mul,
      IsScalarTower.algebraMap_apply k F F']

/-- Evaluation of the Riemann–Roch pullback map `L(D) →ₗ[k] L(Con D)` coerces to `algebraMap F F'`.
-/
@[simp]
theorem riemannRochPullbackLinearMap_apply
    {k : Type u} {F : Type v} {F' : Type w}
    [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [Algebra F F']
    [IsScalarTower k F F'] [FiniteDimensional F F']
    (hF' : TauCeti.IsFunctionField k F') (D : TauCeti.Divisor k F)
    (g : TauCeti.riemannRochSpace D) :
    (riemannRochPullbackLinearMap hF' D g : F') = algebraMap F F' (g : F) := by
  rfl

/-- The pullback `L(D) →ₗ[k] L(Con D)` is injective. -/
theorem riemannRochPullbackLinearMap_injective
    {k : Type u} {F : Type v} {F' : Type w}
    [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [Algebra F F']
    [IsScalarTower k F F'] [FiniteDimensional F F']
    (hF' : TauCeti.IsFunctionField k F') (D : TauCeti.Divisor k F) :
    Function.Injective (riemannRochPullbackLinearMap hF' D) := by
  intro g₁ g₂ h
  apply Subtype.ext
  apply (algebraMap F F').injective
  exact congrArg Subtype.val h

/-- Pullback does not decrease Riemann–Roch dimension: `ℓ(D) ≤ ℓ(Con D)`. -/
theorem dim_le_dim_conorm
    {k : Type u} {F : Type v} {F' : Type w}
    [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [Algebra F F']
    [IsScalarTower k F F'] [FiniteDimensional F F']
    (hF' : TauCeti.IsFunctionField k F') (D : TauCeti.Divisor k F) :
    TauCeti.Divisor.dim D ≤ TauCeti.Divisor.dim (TauCeti.Divisor.conorm k F' D) := by
  have _ : FiniteDimensional k (TauCeti.riemannRochSpace (TauCeti.Divisor.conorm k F' D)) :=
    TauCeti.finiteDimensional_riemannRochSpace hF' (TauCeti.Divisor.conorm k F' D)
  rw [TauCeti.Divisor.dim_def, TauCeti.Divisor.dim_def]
  exact LinearMap.finrank_le_finrank_of_injective (riemannRochPullbackLinearMap_injective hF' D)

/-- The `k`-algebra pullback homomorphism between section rings
`R(D) →ₐ[k] R(Con D)` sending a polynomial `p ∈ F[X]` to `p.map (algebraMap F F') ∈ F'[X]`. -/
noncomputable def sectionRingPullbackAlgHom
    {k : Type u} {F : Type v} {F' : Type w}
    [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [Algebra F F']
    [IsScalarTower k F F'] [FiniteDimensional F F']
    (hF' : TauCeti.IsFunctionField k F') (D : TauCeti.Divisor k F) :
    TauCeti.Divisor.sectionRing D →ₐ[k]
      TauCeti.Divisor.sectionRing (TauCeti.Divisor.conorm k F' D) where
  toFun p := ⟨(p : F[X]).map (algebraMap F F'), by
    rw [TauCeti.mem_coeffSubalgebra_iff]
    intro n
    rw [Polynomial.coeff_map, ← map_nsmul, TauCeti.mem_riemannRochSpace_conorm_iff hF']
    exact TauCeti.mem_coeffSubalgebra_iff.mp p.2 n⟩
  map_one' := Subtype.ext (Polynomial.map_one (algebraMap F F'))
  map_mul' p q := Subtype.ext (Polynomial.map_mul (algebraMap F F'))
  map_zero' := Subtype.ext (Polynomial.map_zero (algebraMap F F'))
  map_add' p q := Subtype.ext (Polynomial.map_add (algebraMap F F'))
  commutes' c := Subtype.ext <| by
    change (Polynomial.C (algebraMap k F c)).map (algebraMap F F') =
      Polynomial.C (algebraMap k F' c)
    rw [Polynomial.map_C, IsScalarTower.algebraMap_apply k F F']

/-- The polynomial value of `sectionRingPullbackAlgHom` maps coefficients by `algebraMap F F'`. -/
@[simp]
theorem coe_sectionRingPullbackAlgHom_apply
    {k : Type u} {F : Type v} {F' : Type w}
    [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [Algebra F F']
    [IsScalarTower k F F'] [FiniteDimensional F F']
    (hF' : TauCeti.IsFunctionField k F') (D : TauCeti.Divisor k F)
    (p : TauCeti.Divisor.sectionRing D) :
    (sectionRingPullbackAlgHom hF' D p : F'[X]) = (p : F[X]).map (algebraMap F F') := by
  rfl

/-- The section-ring pullback homomorphism `R(D) →ₐ[k] R(Con D)` is injective. -/
theorem sectionRingPullbackAlgHom_injective
    {k : Type u} {F : Type v} {F' : Type w}
    [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [Algebra F F']
    [IsScalarTower k F F'] [FiniteDimensional F F']
    (hF' : TauCeti.IsFunctionField k F') (D : TauCeti.Divisor k F) :
    Function.Injective (sectionRingPullbackAlgHom hF' D) := by
  intro p q h
  apply Subtype.ext
  exact Polynomial.map_injective (algebraMap F F') (algebraMap F F').injective
    (congrArg Subtype.val h)

/-- Section-ring pullback preserves homogeneous degree `n`. -/
theorem sectionRingPullbackAlgHom_mem_grade
    {k : Type u} {F : Type v} {F' : Type w}
    [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [Algebra F F']
    [IsScalarTower k F F'] [FiniteDimensional F F']
    (hF' : TauCeti.IsFunctionField k F') (D : TauCeti.Divisor k F)
    {n : ℕ} {p : TauCeti.Divisor.sectionRing D}
    (hp : p ∈ TauCeti.Divisor.sectionRingGrade D n) :
    sectionRingPullbackAlgHom hF' D p ∈
      TauCeti.Divisor.sectionRingGrade (TauCeti.Divisor.conorm k F' D) n := by
  rw [TauCeti.coeffSubalgebra.mem_grade_iff] at hp ⊢
  obtain ⟨b, hb, hpb⟩ := hp
  refine ⟨algebraMap F F' b, ?_, ?_⟩
  · rw [← map_nsmul, TauCeti.mem_riemannRochSpace_conorm_iff hF']
    exact hb
  · rw [coe_sectionRingPullbackAlgHom_apply, ← hpb, Polynomial.map_monomial]

/-- Section-ring pullback maps the degree-one monomial `s X` to `(algebraMap F F' s) X`. -/
@[simp]
theorem sectionRingPullbackAlgHom_monomialDegreeOne
    {k : Type u} {F : Type v} {F' : Type w}
    [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [Algebra F F']
    [IsScalarTower k F F'] [FiniteDimensional F F']
    (hF' : TauCeti.IsFunctionField k F') (D : TauCeti.Divisor k F)
    {s : F} (hs : s ∈ TauCeti.riemannRochSpace D) :
    sectionRingPullbackAlgHom hF' D (TauCeti.Divisor.monomialDegreeOne hs) =
      TauCeti.Divisor.monomialDegreeOne
        (riemannRochPullbackLinearMap hF' D ⟨s, hs⟩).2 := by
  apply Subtype.ext
  rw [coe_sectionRingPullbackAlgHom_apply, TauCeti.Divisor.coe_monomialDegreeOne,
    TauCeti.Divisor.coe_monomialDegreeOne, Polynomial.map_monomial]
  rfl

/-- **Main pullback bridge for a simple radical function-field cover**: if `F' = F(y)` with
`y ^ m = f` (`m > 0`) over a function field `F / k`, then `F' / k` is a function field, `L(Con D)`
contracts to `L(D)`, the section ring `R(D)` maps into `R(Con D)`, and `ℓ(D) ≤ ℓ(Con D)`.
For an arbitrary finite extension `[FiniteDimensional F F']`, the component pullback results are
available directly via `riemannRochPullbackLinearMap`, `sectionRingPullbackAlgHom`, and
`dim_le_dim_conorm`. -/
theorem kummerRadicalCover_riemannRochPullback
    {k : Type u} {F : Type v} {F' : Type w}
    [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [Algebra F F']
    [IsScalarTower k F F'] [FiniteDimensional F F']
    (hF : TauCeti.IsFunctionField k F) {m : ℕ} (hm : 0 < m)
    {f : F} {y : F'} (hy : y ^ m = algebraMap F F' f) (hgen : F⟮y⟯ = ⊤)
    (D : TauCeti.Divisor k F) :
    TauCeti.IsFunctionField k F' ∧
    (∀ g : F, algebraMap F F' g ∈ TauCeti.riemannRochSpace (TauCeti.Divisor.conorm k F' D) ↔
      g ∈ TauCeti.riemannRochSpace D) ∧
    (∀ p : F[X], p ∈ TauCeti.Divisor.sectionRing D →
      p.map (algebraMap F F') ∈
        TauCeti.Divisor.sectionRing (TauCeti.Divisor.conorm k F' D)) ∧
    TauCeti.Divisor.dim D ≤ TauCeti.Divisor.dim (TauCeti.Divisor.conorm k F' D) := by
  have hF' : TauCeti.IsFunctionField k F' :=
    isFunctionField_of_pow_eq_of_adjoin_eq_top hF hm hy hgen
  refine ⟨hF', fun g ↦ TauCeti.mem_riemannRochSpace_conorm_iff hF' D g, ?_,
    dim_le_dim_conorm hF' D⟩
  intro p hp
  exact (sectionRingPullbackAlgHom hF' D ⟨p, hp⟩).2

/-! ### Section 4: Kummer Eigenspace Divisors, Pole Bounds & Fourier Decomposition -/

/-- The `j`-th Kummer eigenspace divisor `⌊(j / m) · div(f)⌋` on a function field `F / k`, whose
coefficient at each place `P` is the Euclidean floor quotient `((j : ℤ) * P.ord f) / m`. -/
noncomputable def kummerEigenspaceDivisor
    {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (f : Fˣ) (j m : ℕ) :
    TauCeti.Divisor k F :=
  Finsupp.ofSupportFinite
    (fun P : TauCeti.Place k F ↦ ((j : ℤ) * P.ord (f : F)) / (m : ℤ))
    (by
      refine ((TauCeti.Divisor.principal hF f).support.finite_toSet).subset ?_
      intro P hP
      simp only [Function.mem_support, ne_eq] at hP
      rw [Finset.mem_coe, TauCeti.Divisor.mem_support_principal_iff]
      intro h0
      exact hP (by simp [h0]))

/-- The coefficient of `kummerEigenspaceDivisor hF f j m` at `P` is `((j : ℤ) * P.ord f) / m`. -/
@[simp]
theorem coeff_kummerEigenspaceDivisor
    {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (f : Fˣ) (j m : ℕ) (P : TauCeti.Place k F) :
    (kummerEigenspaceDivisor hF f j m).coeff P = ((j : ℤ) * P.ord (f : F)) / (m : ℤ) := by
  rfl

/-- At index `j = 0`, the Kummer eigenspace divisor vanishes identically. -/
@[simp]
theorem kummerEigenspaceDivisor_zero_index
    {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (f : Fˣ) (m : ℕ) :
    kummerEigenspaceDivisor hF f 0 m = 0 := by
  ext P
  rw [coeff_kummerEigenspaceDivisor]
  simp

private theorem ord_mul_eq_ramificationIdx_mul_ord_of_pow_eq
    {k : Type u} {F : Type v} {F' : Type w}
    [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [Algebra F F']
    [IsScalarTower k F F'] [FiniteDimensional F F']
    {m : ℕ} {f : F} {y : F'} (hy : y ^ m = algebraMap F F' f) (P' : TauCeti.Place k F') :
    (m : ℤ) * P'.ord y =
      (TauCeti.Place.ramificationIdx F P' : ℤ) * (P'.restrict k F).ord f := by
  have h1 : P'.ord (y ^ m) = (m : ℤ) * P'.ord y := by simp [TauCeti.Place.ord_pow P' y m]
  rw [← h1, hy, TauCeti.Place.ord_algebraMap_restrict (k := k) (F := F) (P' := P')]

/-- Exact characterization of when `g · y^j` lies in `L(Con D)` for a radical element `y` with
`y ^ m = f` (`f ∈ Fˣ`, `m > 0`): it holds iff `g ∈ L(D + ⌊(j / m) · div(f)⌋)`. -/
theorem mem_riemannRochSpace_conorm_mul_pow_iff
    {k : Type u} {F : Type v} {F' : Type w}
    [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [Algebra F F']
    [IsScalarTower k F F'] [FiniteDimensional F F']
    (hF : TauCeti.IsFunctionField k F) {m : ℕ} (hm : 0 < m)
    (f : Fˣ) {y : F'} (hy : y ^ m = algebraMap F F' (f : F))
    (D : TauCeti.Divisor k F) (j : ℕ) (g : F) :
    algebraMap F F' g * y ^ j ∈ TauCeti.riemannRochSpace (TauCeti.Divisor.conorm k F' D) ↔
      g ∈ TauCeti.riemannRochSpace (D + kummerEigenspaceDivisor hF f j m) := by
  -- Step 1: reduce to the non-zero case `g ≠ 0` and rewrite membership via order inequalities.
  rcases eq_or_ne g 0 with rfl | hg0
  · simp
  have hy0 : y ≠ 0 := by
    intro h0
    have hf0 : (f : F) = 0 := by
      apply (algebraMap F F').injective
      rw [map_zero, ← hy, h0, zero_pow hm.ne']
    exact f.ne_zero hf0
  have hgy0 : algebraMap F F' g * y ^ j ≠ 0 :=
    mul_ne_zero (map_ne_zero_iff (algebraMap F F') (algebraMap F F').injective |>.mpr hg0)
      (pow_ne_zero j hy0)
  have hF' : TauCeti.IsFunctionField k F' := hF.finite_extension
  have hm_pos : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm
  rw [TauCeti.mem_riemannRochSpace_iff_neg_le_ord hgy0,
    TauCeti.mem_riemannRochSpace_iff_neg_le_ord hg0]
  -- Step 2: prove the valuation bound pointwise at any place `P'` lying over `P`.
  have hpoint : ∀ P' : TauCeti.Place k F',
      -(TauCeti.Divisor.conorm k F' D).coeff P' ≤ P'.ord (algebraMap F F' g * y ^ j) ↔
        -(D + kummerEigenspaceDivisor hF f j m).coeff (P'.restrict k F) ≤
          (P'.restrict k F).ord g := by
    intro P'
    set P := P'.restrict k F
    set e : ℕ := TauCeti.Place.ramificationIdx F P'
    have he_pos : (0 : ℤ) < (e : ℤ) := Nat.cast_pos.mpr (TauCeti.Place.ramificationIdx_pos F P')
    have hcon : (TauCeti.Divisor.conorm k F' D).coeff P' = (e : ℤ) * D.coeff P :=
      TauCeti.Divisor.coeff_conorm k F' D P'
    have hord_gy : P'.ord (algebraMap F F' g * y ^ j) =
        (e : ℤ) * P.ord g + (j : ℤ) * P'.ord y :=
      TauCeti.Place.ord_algebraMap_mul_pow (k := k) (F := F) (P' := P') hy0 hg0 j
    have hord_ym : (m : ℤ) * P'.ord y = (e : ℤ) * P.ord (f : F) :=
      ord_mul_eq_ramificationIdx_mul_ord_of_pow_eq hy P'
    have hmul : -((e : ℤ) * D.coeff P) ≤ (e : ℤ) * P.ord g + (j : ℤ) * P'.ord y ↔
        -((e : ℤ) * ((m : ℤ) * D.coeff P)) ≤
          (e : ℤ) * ((m : ℤ) * P.ord g + (j : ℤ) * P.ord (f : F)) := by
      have hscaled : -((e : ℤ) * D.coeff P) ≤ (e : ℤ) * P.ord g + (j : ℤ) * P'.ord y ↔
          (m : ℤ) * (-((e : ℤ) * D.coeff P)) ≤
            (m : ℤ) * ((e : ℤ) * P.ord g + (j : ℤ) * P'.ord y) :=
        (mul_le_mul_iff_right₀ hm_pos).symm
      rw [hscaled]
      have hlhs : (m : ℤ) * (-((e : ℤ) * D.coeff P)) = -((e : ℤ) * ((m : ℤ) * D.coeff P)) := by
        ring
      have hrhs : (m : ℤ) * ((e : ℤ) * P.ord g + (j : ℤ) * P'.ord y) =
          (e : ℤ) * ((m : ℤ) * P.ord g + (j : ℤ) * P.ord (f : F)) := by
        calc
          (m : ℤ) * ((e : ℤ) * P.ord g + (j : ℤ) * P'.ord y)
              = (e : ℤ) * ((m : ℤ) * P.ord g) + (j : ℤ) * ((m : ℤ) * P'.ord y) := by ring
          _ = (e : ℤ) * ((m : ℤ) * P.ord g) + (j : ℤ) * ((e : ℤ) * P.ord (f : F)) := by
                rw [hord_ym]
          _ = (e : ℤ) * ((m : ℤ) * P.ord g + (j : ℤ) * P.ord (f : F)) := by ring
      rw [hlhs, hrhs]
    have hdiv_e : -((e : ℤ) * ((m : ℤ) * D.coeff P)) ≤
        (e : ℤ) * ((m : ℤ) * P.ord g + (j : ℤ) * P.ord (f : F)) ↔
        -(D.coeff P + P.ord g) * (m : ℤ) ≤ (j : ℤ) * P.ord (f : F) := by
      have hneg : -((e : ℤ) * ((m : ℤ) * D.coeff P)) = (e : ℤ) * (-((m : ℤ) * D.coeff P)) := by
        ring
      rw [hneg, mul_le_mul_iff_right₀ he_pos]
      constructor <;> intro h <;> linarith
    have hcoeff : (D + kummerEigenspaceDivisor hF f j m).coeff P =
        D.coeff P + ((j : ℤ) * P.ord (f : F)) / (m : ℤ) := by
      simp [TauCeti.AlgebraicGeometry.WeilDivisor.coeff_add]
    rw [hcon, hord_gy, hmul, hdiv_e, ← Int.le_ediv_iff_mul_le hm_pos, hcoeff]
    constructor <;> intro h <;> linarith
  -- Step 3: conclude via surjectivity of place restriction from `F'` to `F`.
  constructor
  · intro h P
    obtain ⟨P', rfl⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional hF hF' P
    exact (hpoint P').mp (h P')
  · intro h P'
    exact (hpoint P').mpr (h (P'.restrict k F))

/-- Pole-order bound for radical powers: if `0 ≤ A`, `f ∈ L(A)`, `y ^ m = f` (`0 < m`), and
`j ≤ m`, then `y ^ j ∈ L(Con A)`. -/
theorem pow_mem_riemannRochSpace_conorm_of_le
    {k : Type u} {F : Type v} {F' : Type w}
    [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [Algebra F F']
    [IsScalarTower k F F'] [FiniteDimensional F F']
    {A : TauCeti.Divisor k F} (hA : 0 ≤ A)
    {m j : ℕ} (hm : 0 < m) (hjm : j ≤ m)
    {f : F} (hf : f ∈ TauCeti.riemannRochSpace A)
    {y : F'} (hy : y ^ m = algebraMap F F' f) :
    y ^ j ∈ TauCeti.riemannRochSpace (TauCeti.Divisor.conorm k F' A) := by
  -- Step 1: handle `f = 0` directly and verify `y ≠ 0` when `f ≠ 0`.
  rcases eq_or_ne f 0 with rfl | hf0
  · have hy0 : y = 0 := by
      have : y ^ m = 0 := by simpa using hy
      exact eq_zero_of_pow_eq_zero this
    rcases eq_or_ne j 0 with rfl | hj0
    · rw [pow_zero, TauCeti.one_mem_riemannRochSpace_iff]
      exact TauCeti.Divisor.conorm_nonneg k F' hA
    · rw [hy0, zero_pow hj0]
      exact Submodule.zero_mem _
  · have hy0 : y ≠ 0 := by
      intro h0
      have : algebraMap F F' f = 0 := by rw [← hy, h0, zero_pow hm.ne']
      exact hf0 ((algebraMap F F').injective (by simpa using this))
    -- Step 2: check `- (Con A).coeff P' ≤ P'.ord (y ^ j)` after scaling by `m > 0`.
    have hyj0 : y ^ j ≠ 0 := pow_ne_zero j hy0
    rw [TauCeti.mem_riemannRochSpace_iff_neg_le_ord hyj0]
    intro P'
    set P := P'.restrict k F
    set e : ℕ := TauCeti.Place.ramificationIdx F P'
    have hf_ord : -A.coeff P ≤ P.ord f :=
      (TauCeti.mem_riemannRochSpace_iff_neg_le_ord hf0).mp hf P
    have hA_nonneg : 0 ≤ A.coeff P := hA P
    have he_nonneg : (0 : ℤ) ≤ (e : ℤ) := Nat.cast_nonneg e
    have hord_ym : (m : ℤ) * P'.ord y = (e : ℤ) * P.ord f :=
      ord_mul_eq_ramificationIdx_mul_ord_of_pow_eq hy P'
    have hord_yj : P'.ord (y ^ j) = (j : ℤ) * P'.ord y := by
      simp [TauCeti.Place.ord_pow P' y j]
    rw [TauCeti.Divisor.coeff_conorm, hord_yj]
    have hm_pos : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm
    have hjm_z : (j : ℤ) ≤ (m : ℤ) := Nat.cast_le.mpr hjm
    have hj_nonneg : (0 : ℤ) ≤ (j : ℤ) := Nat.cast_nonneg j
    have hprod_nonneg : 0 ≤ (e : ℤ) * A.coeff P := mul_nonneg he_nonneg hA_nonneg
    have hscaled : (m : ℤ) * (-((e : ℤ) * A.coeff P)) ≤ (m : ℤ) * ((j : ℤ) * P'.ord y) := by
      have h1 : (m : ℤ) * ((j : ℤ) * P'.ord y) = (j : ℤ) * ((e : ℤ) * P.ord f) := by
        calc
          (m : ℤ) * ((j : ℤ) * P'.ord y) = (j : ℤ) * ((m : ℤ) * P'.ord y) := by ring
          _ = (j : ℤ) * ((e : ℤ) * P.ord f) := by rw [hord_ym]
      rw [h1]
      have h2 : -((e : ℤ) * A.coeff P) ≤ (e : ℤ) * P.ord f := by nlinarith
      have h3 : (j : ℤ) * (-((e : ℤ) * A.coeff P)) ≤ (j : ℤ) * ((e : ℤ) * P.ord f) :=
        mul_le_mul_of_nonneg_left h2 hj_nonneg
      have h4 : (m : ℤ) * (-((e : ℤ) * A.coeff P)) ≤ (j : ℤ) * (-((e : ℤ) * A.coeff P)) := by
        nlinarith
      exact h4.trans h3
    exact (mul_le_mul_iff_right₀ hm_pos).mp hscaled

/-- Under the hypotheses of `pow_mem_riemannRochSpace_conorm_of_le`, multiplying any `g ∈ L(D)` by
`y ^ j` (`j ≤ m`) lands in `L(Con (D + A))`. -/
theorem mul_pow_mem_riemannRochSpace_conorm_add
    {k : Type u} {F : Type v} {F' : Type w}
    [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [Algebra F F']
    [IsScalarTower k F F'] [FiniteDimensional F F']
    (hF' : TauCeti.IsFunctionField k F')
    {D A : TauCeti.Divisor k F} (hA : 0 ≤ A)
    {m j : ℕ} (hm : 0 < m) (hjm : j ≤ m)
    {f : F} (hf : f ∈ TauCeti.riemannRochSpace A)
    {y : F'} (hy : y ^ m = algebraMap F F' f)
    {g : F} (hg : g ∈ TauCeti.riemannRochSpace D) :
    algebraMap F F' g * y ^ j ∈
      TauCeti.riemannRochSpace (TauCeti.Divisor.conorm k F' (D + A)) := by
  rw [map_add]
  exact TauCeti.mul_mem_riemannRochSpace_add
    ((TauCeti.mem_riemannRochSpace_conorm_iff hF' D g).mpr hg)
    (pow_mem_riemannRochSpace_conorm_of_le hA hm hjm hf hy)

/-- **Kummer eigenspace dimension lower bound**: for a simple radical cover `F' = F(y)` with
`y ^ m = f ∈ L(A)` (`0 ≤ A`, `0 < m`), the dimension of `L(Con (D + A))` is at least
`[F' : F] · ℓ(D)`. -/
theorem kummerRadicalCover_finrank_mul_dim_le
    {k : Type u} {F : Type v} {F' : Type w}
    [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [Algebra F F']
    [IsScalarTower k F F'] [FiniteDimensional F F']
    (hF : TauCeti.IsFunctionField k F)
    {A : TauCeti.Divisor k F} (hA : 0 ≤ A)
    {m : ℕ} (hm : 0 < m)
    {f : F} (hf : f ∈ TauCeti.riemannRochSpace A)
    {y : F'} (hy : y ^ m = algebraMap F F' f) (hgen : F⟮y⟯ = ⊤)
    (D : TauCeti.Divisor k F) :
    Module.finrank F F' * TauCeti.Divisor.dim D ≤
      TauCeti.Divisor.dim (TauCeti.Divisor.conorm k F' (D + A)) := by
  have hF' : TauCeti.IsFunctionField k F' := hF.finite_extension
  have hint : IsIntegral F y := IsIntegral.of_pow hm (hy ▸ isIntegral_algebraMap)
  obtain ⟨-, hdeg_le⟩ := finrank_le_of_pow_eq_of_adjoin_eq_top hm hy hgen
  let heq : F⟮y⟯ ≃ₐ[F] F' :=
    (IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv
  let pb : PowerBasis F F' := (IntermediateField.adjoin.powerBasis hint).map heq
  have hpb_gen : pb.gen = y := rfl
  have hpb_dim : pb.dim = Module.finrank F F' := pb.finrank.symm
  have hli : LinearIndependent F (fun i : Fin pb.dim ↦ y ^ (i : ℕ)) := by
    simpa [hpb_gen, PowerBasis.coe_basis] using pb.basis.linearIndependent
  have hmem : ∀ i : Fin pb.dim,
      y ^ (i : ℕ) ∈ TauCeti.riemannRochSpace (TauCeti.Divisor.conorm k F' A) := by
    intro i
    have hi : (i : ℕ) ≤ m := le_trans (Nat.le_of_lt (hpb_dim ▸ i.2)) hdeg_le
    exact pow_mem_riemannRochSpace_conorm_of_le hA hm hi hf hy
  have hcard := TauCeti.Divisor.card_mul_dim_le_finrank_mul_dim_conorm_add
    (k := k) (k' := k) hF' hli hmem D
  rw [Fintype.card_fin, hpb_dim, Module.finrank_self, one_mul, ← map_add] at hcard
  exact hcard

private theorem algEquiv_mem_riemannRochSpace_conorm
    {k : Type u} {F : Type v} {F' : Type w}
    [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [Algebra F F']
    [IsScalarTower k F F'] [FiniteDimensional F F']
    (τ : F' ≃ₐ[F] F') (D : TauCeti.Divisor k F) {x : F'}
    (hx : x ∈ TauCeti.riemannRochSpace (TauCeti.Divisor.conorm k F' D)) :
    τ x ∈ TauCeti.riemannRochSpace (TauCeti.Divisor.conorm k F' D) := by
  have _ : Algebra.IsIntegral F F' := Algebra.IsIntegral.of_finite F F'
  have hcon : τ • TauCeti.Divisor.conorm k F' D = TauCeti.Divisor.conorm k F' D := by
    ext P'
    rw [TauCeti.AlgebraicGeometry.WeilDivisor.coeff_smul, TauCeti.Divisor.coeff_conorm,
      TauCeti.Divisor.coeff_conorm, TauCeti.Place.ramificationIdx_smul,
      TauCeti.Place.restrict_smul]
  have hmem := (TauCeti.mem_riemannRochSpace_smul_iff
    (σ := τ) (D := TauCeti.Divisor.conorm k F' D)).mpr hx
  rwa [hcon] at hmem

private theorem sum_geom_primitiveRoot_eq
    {k : Type u} [Field k] {m : ℕ} (hm : 0 < m)
    {ζ : k} (hζ : IsPrimitiveRoot ζ m) (i j : Fin m) :
    (∑ r : Fin m, ζ⁻¹ ^ ((j : ℕ) * (r : ℕ)) * ζ ^ ((i : ℕ) * (r : ℕ))) =
      if i = j then (m : k) else 0 := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hm.ne'
  have hterm : ∀ r : Fin m,
      ζ⁻¹ ^ ((j : ℕ) * (r : ℕ)) * ζ ^ ((i : ℕ) * (r : ℕ)) =
        (ζ⁻¹ ^ (j : ℕ) * ζ ^ (i : ℕ)) ^ (r : ℕ) := by
    intro r
    rw [mul_pow, ← pow_mul, ← pow_mul]
  simp_rw [hterm]
  split_ifs with hij
  · subst hij
    have h1 : ζ⁻¹ ^ (i : ℕ) * ζ ^ (i : ℕ) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hζ0, one_pow]
    simp_rw [h1, one_pow]
    simp
  · set w : k := ζ⁻¹ ^ (j : ℕ) * ζ ^ (i : ℕ) with hw_def
    have hw_ne : w ≠ 1 := by
      intro hw1
      have hpow_eq : ζ ^ (i : ℕ) = ζ ^ (j : ℕ) := by
        calc
          ζ ^ (i : ℕ) = ζ ^ (j : ℕ) * (ζ⁻¹ ^ (j : ℕ) * ζ ^ (i : ℕ)) := by
            rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hζ0, one_pow, one_mul]
          _ = ζ ^ (j : ℕ) * w := rfl
          _ = ζ ^ (j : ℕ) * 1 := by rw [hw1]
          _ = ζ ^ (j : ℕ) := mul_one _
      have hij_nat : (i : ℕ) = (j : ℕ) :=
        hζ.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr i.2))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr j.2)) hpow_eq
      exact hij (Fin.ext hij_nat)
    have hwm : w ^ m = 1 := by
      calc
        w ^ m = (ζ⁻¹ ^ (j : ℕ)) ^ m * (ζ ^ (i : ℕ)) ^ m := mul_pow _ _ _
        _ = ((ζ ^ m)⁻¹) ^ (j : ℕ) * (ζ ^ m) ^ (i : ℕ) := by
            rw [← pow_mul, mul_comm (j : ℕ) m, pow_mul, inv_pow, ← pow_mul,
              mul_comm (i : ℕ) m, pow_mul]
        _ = 1 := by rw [hζ.pow_eq_one, inv_one, one_pow, one_pow, mul_one]
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ w ^ r), geom_sum_eq hw_ne, hwm, sub_self, zero_div]

private theorem kummer_powerBasis_repr_mem
    {k : Type u} {F : Type v} {F' : Type w}
    [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [Algebra F F']
    [IsScalarTower k F F'] [FiniteDimensional F F']
    (hF : TauCeti.IsFunctionField k F) {m : ℕ} (hm : 0 < m)
    {ζ : k} (hζ : IsPrimitiveRoot ζ m)
    (f : Fˣ) {y : F'} (hy : y ^ m = algebraMap F F' (f : F)) (hgen : F⟮y⟯ = ⊤)
    (hdeg : Module.finrank F F' = m) (D : TauCeti.Divisor k F)
    (c : Fin m → F)
    (hx : (∑ i : Fin m, algebraMap F F' (c i) * y ^ (i : ℕ)) ∈
      TauCeti.riemannRochSpace (TauCeti.Divisor.conorm k F' D))
    (j : Fin m) :
    c j ∈ TauCeti.riemannRochSpace (D + kummerEigenspaceDivisor hF f (j : ℕ) m) := by
  -- Step 1: extract the Kummer automorphism `σ` with `σ y = ζ • y` and its iterates on `y ^ i`.
  have _ : NeZero m := ⟨hm.ne'⟩
  have hm_ne_k : (m : k) ≠ 0 := hζ.neZero'.out
  have hζF : IsPrimitiveRoot (algebraMap k F ζ) m :=
    hζ.map_of_injective (algebraMap k F).injective
  obtain ⟨σ, -, -, hσy⟩ := TauCeti.exists_forall_mem_zpowers_apply_eq hζF hy hgen
  have hσ_smul : ∀ (a : k) (z : F'), σ (a • z) = a • σ z := fun a z ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply k F F',
      AlgEquiv.commutes]
  have hσy' : σ y = ζ • y := by
    rw [hdeg, Nat.div_self hm, pow_one, ← IsScalarTower.algebraMap_apply k F F',
      ← Algebra.smul_def] at hσy
    exact hσy
  have hσpow_y : ∀ r : ℕ, (σ ^ r) y = (ζ ^ r) • y := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, hσ_smul, hσy', smul_smul, pow_succ, mul_comm]
  have hσpow_ypow : ∀ (i r : ℕ), (σ ^ r) (y ^ i) = (ζ ^ (i * r)) • y ^ i := by
    intro i r
    rw [map_pow, hσpow_y r, smul_pow, ← pow_mul, mul_comm r i]
  -- Step 2: form the `j`-th Fourier projector of `x` in `L(Con D)` and equate it to `c j * y ^ j`.
  set x : F' := ∑ i : Fin m, algebraMap F F' (c i) * y ^ (i : ℕ)
  have hproj_mem :
      (m : k)⁻¹ • (∑ r : Fin m, (ζ⁻¹ ^ ((j : ℕ) * (r : ℕ))) • (σ ^ (r : ℕ)) x) ∈
        TauCeti.riemannRochSpace (TauCeti.Divisor.conorm k F' D) := by
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ ?_)
    exact algEquiv_mem_riemannRochSpace_conorm (σ ^ (r : ℕ)) D hx
  have hproj_eq :
      (m : k)⁻¹ • (∑ r : Fin m, (ζ⁻¹ ^ ((j : ℕ) * (r : ℕ))) • (σ ^ (r : ℕ)) x) =
        algebraMap F F' (c j) * y ^ (j : ℕ) := by
    have hσx : ∀ r : Fin m,
        (σ ^ (r : ℕ)) x =
          ∑ i : Fin m, (ζ ^ ((i : ℕ) * (r : ℕ))) • (algebraMap F F' (c i) * y ^ (i : ℕ)) := by
      intro r
      simp only [x, map_sum, map_mul, AlgEquiv.commutes, hσpow_ypow, mul_smul_comm]
    have hsum_inner :
        (∑ r : Fin m, (ζ⁻¹ ^ ((j : ℕ) * (r : ℕ))) • (σ ^ (r : ℕ)) x) =
          (m : k) • (algebraMap F F' (c j) * y ^ (j : ℕ)) := by
      simp_rw [hσx, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have hinner : ∀ i : Fin m,
          (∑ r : Fin m,
            (ζ⁻¹ ^ ((j : ℕ) * (r : ℕ)) * ζ ^ ((i : ℕ) * (r : ℕ))) •
              (algebraMap F F' (c i) * y ^ (i : ℕ))) =
            (if i = j then (m : k) else 0) • (algebraMap F F' (c i) * y ^ (i : ℕ)) := by
        intro i
        rw [← Finset.sum_smul, sum_geom_primitiveRoot_eq hm hζ i j]
      rw [Finset.sum_congr rfl fun i _ ↦ hinner i, Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [hij]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    rw [hsum_inner, smul_smul, inv_mul_cancel₀ hm_ne_k, one_smul]
  rw [hproj_eq] at hproj_mem
  exact (mem_riemannRochSpace_conorm_mul_pow_iff hF hm f hy D (j : ℕ) (c j)).mp hproj_mem

private lemma kummerPowerBasis_sum_repr
    {F : Type v} {F' : Type w} [Field F] [Field F'] [Algebra F F']
    {m : ℕ} {y : F'} (hint : IsIntegral F y)
    (hgen : F⟮y⟯ = ⊤) (hdeg : Module.finrank F F' = m) (x : F') :
    let heq : F⟮y⟯ ≃ₐ[F] F' := (IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv
    let pb : PowerBasis F F' := (IntermediateField.adjoin.powerBasis hint).map heq
    let finEquiv : Fin m ≃ Fin pb.dim := finCongr (pb.finrank.symm.trans hdeg).symm
    (∑ i : Fin m, algebraMap F F' (pb.basis.repr x (finEquiv i)) * y ^ (i : ℕ)) = x := by
  intro heq pb finEquiv
  have hsum := pb.basis.sum_repr x
  rw [← Equiv.sum_comp finEquiv] at hsum
  have hterm : ∀ i : Fin m,
      pb.basis.repr x (finEquiv i) • pb.basis (finEquiv i) =
        algebraMap F F' (pb.basis.repr x (finEquiv i)) * y ^ (i : ℕ) := by
    intro i
    rw [Algebra.smul_def, PowerBasis.coe_basis]
    rfl
  simp_rw [hterm] at hsum
  exact hsum

/-- **Exact Kummer eigenspace decomposition of `L(Con D)`**: when `k` contains a primitive `m`-th
root of unity `ζ` and `F' = F(y)` is a degree-`m` Kummer cover with `y ^ m = f ∈ Fˣ`, the
Riemann–Roch space `L(Con D)` decomposes `k`-linearly as the direct product of the eigenspaces
`L(D + ⌊(j / m) · div(f)⌋)` for `j : Fin m`. -/
noncomputable def kummerRadicalCoverRiemannRochEquivPi
    {k : Type u} {F : Type v} {F' : Type w}
    [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [Algebra F F']
    [IsScalarTower k F F'] [FiniteDimensional F F']
    (hF : TauCeti.IsFunctionField k F) {m : ℕ} (hm : 0 < m)
    {ζ : k} (hζ : IsPrimitiveRoot ζ m)
    (f : Fˣ) {y : F'} (hy : y ^ m = algebraMap F F' (f : F)) (hgen : F⟮y⟯ = ⊤)
    (hdeg : Module.finrank F F' = m) (D : TauCeti.Divisor k F) :
    TauCeti.riemannRochSpace (TauCeti.Divisor.conorm k F' D) ≃ₗ[k]
      ∀ j : Fin m, TauCeti.riemannRochSpace (D + kummerEigenspaceDivisor hF f (j : ℕ) m) :=
  let hint : IsIntegral F y := IsIntegral.of_pow hm (hy ▸ isIntegral_algebraMap)
  let heq : F⟮y⟯ ≃ₐ[F] F' :=
    (IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv
  let pb : PowerBasis F F' := (IntermediateField.adjoin.powerBasis hint).map heq
  have hpb_dim : pb.dim = m := pb.finrank.symm.trans hdeg
  have hpb_gen : pb.gen = y := rfl
  let finEquiv : Fin m ≃ Fin pb.dim := finCongr hpb_dim.symm
  { toFun := fun x j ↦
      ⟨pb.basis.repr (x : F') (finEquiv j), by
        have hrepr := kummerPowerBasis_sum_repr hint hgen hdeg (x : F')
        exact kummer_powerBasis_repr_mem hF hm hζ f hy hgen hdeg D
          (fun i ↦ pb.basis.repr (x : F') (finEquiv i)) (hrepr.symm ▸ x.2) j⟩
    invFun := fun g ↦
      ⟨∑ j : Fin m, algebraMap F F' (g j : F) * y ^ (j : ℕ),
        Submodule.sum_mem _ fun j _ ↦
          (mem_riemannRochSpace_conorm_mul_pow_iff hF hm f hy D (j : ℕ) (g j : F)).mpr (g j).2⟩
    left_inv := fun x ↦ Subtype.ext <| kummerPowerBasis_sum_repr hint hgen hdeg (x : F')
    right_inv := fun g ↦ by
      funext j
      apply Subtype.ext
      change pb.basis.repr (∑ i : Fin m, algebraMap F F' (g i : F) * y ^ (i : ℕ)) (finEquiv j) =
        (g j : F)
      have hterm : ∀ i : Fin m,
          algebraMap F F' (g i : F) * y ^ (i : ℕ) = (g i : F) • pb.basis (finEquiv i) := by
        intro i
        rw [Algebra.smul_def, PowerBasis.coe_basis, hpb_gen]
        rfl
      simp_rw [hterm, map_sum, map_smul, pb.basis.repr_self]
      rw [← Finsupp.applyAddHom_apply, map_sum, Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        have : finEquiv i ≠ finEquiv j := fun h ↦ hij (finEquiv.injective h)
        simp [Finsupp.single_eq_of_ne this.symm]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    map_add' := fun x₁ x₂ ↦ by
      funext j
      apply Subtype.ext
      change pb.basis.repr ((x₁ : F') + (x₂ : F')) (finEquiv j) =
        pb.basis.repr (x₁ : F') (finEquiv j) + pb.basis.repr (x₂ : F') (finEquiv j)
      rw [map_add, Finsupp.add_apply]
    map_smul' := fun c x ↦ by
      funext j
      apply Subtype.ext
      change pb.basis.repr (c • (x : F')) (finEquiv j) = c • pb.basis.repr (x : F') (finEquiv j)
      have hsmul : c • (x : F') = (algebraMap k F c) • (x : F') := by
        rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply k F F']
      rw [hsmul, map_smul, Finsupp.smul_apply, smul_eq_mul, Algebra.smul_def] }

/-- Evaluating the inverse of `kummerRadicalCoverRiemannRochEquivPi` sums the eigenspace
components weighted by powers `y ^ j`. -/
@[simp]
theorem kummerRadicalCoverRiemannRochEquivPi_symm_apply
    {k : Type u} {F : Type v} {F' : Type w}
    [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [Algebra F F']
    [IsScalarTower k F F'] [FiniteDimensional F F']
    (hF : TauCeti.IsFunctionField k F) {m : ℕ} (hm : 0 < m)
    {ζ : k} (hζ : IsPrimitiveRoot ζ m)
    (f : Fˣ) {y : F'} (hy : y ^ m = algebraMap F F' (f : F)) (hgen : F⟮y⟯ = ⊤)
    (hdeg : Module.finrank F F' = m) (D : TauCeti.Divisor k F)
    (g : ∀ j : Fin m, TauCeti.riemannRochSpace (D + kummerEigenspaceDivisor hF f (j : ℕ) m)) :
    ((kummerRadicalCoverRiemannRochEquivPi hF hm hζ f hy hgen hdeg D).symm g : F') =
      ∑ j : Fin m, algebraMap F F' (g j : F) * y ^ (j : ℕ) := by
  rfl

/-- Reconstructing an element of `L(Con D)` from its components under
`kummerRadicalCoverRiemannRochEquivPi` recovers the `F'`-value as a linear combination over
the Kummer power basis `1, y, …, y^(m - 1)`. -/
theorem kummerRadicalCoverRiemannRochEquivPi_sum_mul_pow
    {k : Type u} {F : Type v} {F' : Type w}
    [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [Algebra F F']
    [IsScalarTower k F F'] [FiniteDimensional F F']
    (hF : TauCeti.IsFunctionField k F) {m : ℕ} (hm : 0 < m)
    {ζ : k} (hζ : IsPrimitiveRoot ζ m)
    (f : Fˣ) {y : F'} (hy : y ^ m = algebraMap F F' (f : F)) (hgen : F⟮y⟯ = ⊤)
    (hdeg : Module.finrank F F' = m) (D : TauCeti.Divisor k F)
    (x : TauCeti.riemannRochSpace (TauCeti.Divisor.conorm k F' D)) :
    ∑ j : Fin m,
        algebraMap F F'
          (kummerRadicalCoverRiemannRochEquivPi hF hm hζ f hy hgen hdeg D x j : F) *
        y ^ (j : ℕ) = (x : F') := by
  rw [← kummerRadicalCoverRiemannRochEquivPi_symm_apply hF hm hζ f hy hgen hdeg D]
  exact congrArg Subtype.val
    ((kummerRadicalCoverRiemannRochEquivPi hF hm hζ f hy hgen hdeg D).symm_apply_apply x)

/-- **Exact Kummer eigenspace dimension sum formula**:
`ℓ(Con D) = ∑_{j=0}^{m-1} ℓ(D + ⌊(j / m) · div(f)⌋)`. -/
theorem kummerRadicalCover_dim_conorm_eq_sum
    {k : Type u} {F : Type v} {F' : Type w}
    [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [Algebra F F']
    [IsScalarTower k F F'] [FiniteDimensional F F']
    (hF : TauCeti.IsFunctionField k F) {m : ℕ} (hm : 0 < m)
    {ζ : k} (hζ : IsPrimitiveRoot ζ m)
    (f : Fˣ) {y : F'} (hy : y ^ m = algebraMap F F' (f : F)) (hgen : F⟮y⟯ = ⊤)
    (hdeg : Module.finrank F F' = m) (D : TauCeti.Divisor k F) :
    TauCeti.Divisor.dim (TauCeti.Divisor.conorm k F' D) =
      ∑ j : Fin m, TauCeti.Divisor.dim (D + kummerEigenspaceDivisor hF f (j : ℕ) m) := by
  have hfin : ∀ j : Fin m,
      FiniteDimensional k (TauCeti.riemannRochSpace (D + kummerEigenspaceDivisor hF f (j : ℕ) m)) :=
    fun j ↦ TauCeti.finiteDimensional_riemannRochSpace hF _
  rw [TauCeti.Divisor.dim_def,
    LinearEquiv.finrank_eq (kummerRadicalCoverRiemannRochEquivPi hF hm hζ f hy hgen hdeg D),
    Module.finrank_pi_fintype]
  simp_rw [TauCeti.Divisor.dim_def]

/-! ### Section 5: Concrete Non-Vacuity Examples -/

example :
    let M₁ : IntermediateField ℚ ℝ := ⊥
    let M₂ : IntermediateField ℚ ℝ := ⊥ ⊔ IntermediateField.adjoin ℚ {Real.sqrt 2}
    Module.finrank ℚ M₁ = 1 ∧ Module.finrank ℚ M₂ = 2 ∧
      (Module.finrank ℚ M₁ ∣ Module.finrank ℚ M₂ ∧
        Module.finrank ℚ M₂ ∣ Module.finrank ℚ M₁ * 2) := by
  dsimp only
  have hsq : Real.sqrt 2 ^ 2 ∈ (⊥ : IntermediateField ℚ ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact IntermediateField.algebraMap_mem ⊥ (2 : ℚ)
  have hζ : IsPrimitiveRoot (-1 : (⊥ : IntermediateField ℚ ℝ)) 2 :=
    IsPrimitiveRoot.neg_one 0 (by norm_num)
  have hdiv := simpleRadicalStep_degDivisibility (K := ℚ) (E := ℝ)
    (M₁ := ⊥) (M₂ := ⊥ ⊔ IntermediateField.adjoin ℚ {Real.sqrt 2})
    (α := Real.sqrt 2) (n := 2) (by norm_num) hsq rfl hζ
  have hbot : Module.finrank ℚ (⊥ : IntermediateField ℚ ℝ) = 1 :=
    IntermediateField.finrank_bot
  have hne_one : Module.finrank ℚ (⊥ ⊔ IntermediateField.adjoin ℚ {Real.sqrt 2} :
      IntermediateField ℚ ℝ) ≠ 1 := by
    intro h1
    have htop_bot : (⊥ ⊔ IntermediateField.adjoin ℚ {Real.sqrt 2} : IntermediateField ℚ ℝ) = ⊥ := by
      have _ : FiniteDimensional ℚ
          (⊥ ⊔ IntermediateField.adjoin ℚ {Real.sqrt 2} : IntermediateField ℚ ℝ) :=
        (isSimpleRadicalStep_iff.mpr ⟨Real.sqrt 2, 2, by norm_num, hsq, rfl⟩).finiteDimensional
      exact (IntermediateField.finrank_eq_one_iff).mp h1
    have hmem : Real.sqrt 2 ∈ (⊥ : IntermediateField ℚ ℝ) := by
      rw [← htop_bot]
      exact (le_sup_right : IntermediateField.adjoin ℚ {Real.sqrt 2} ≤
        ⊥ ⊔ IntermediateField.adjoin ℚ {Real.sqrt 2})
        (IntermediateField.mem_adjoin_simple_self ℚ (Real.sqrt 2))
    rw [IntermediateField.mem_bot] at hmem
    obtain ⟨q, hq⟩ := hmem
    exact irrational_sqrt_two ⟨q, hq⟩
  have htwo : Module.finrank ℚ (⊥ ⊔ IntermediateField.adjoin ℚ {Real.sqrt 2} :
      IntermediateField ℚ ℝ) = 2 := by
    have hdvd2 : Module.finrank ℚ
        (⊥ ⊔ IntermediateField.adjoin ℚ {Real.sqrt 2} : IntermediateField ℚ ℝ) ∣ 2 := by
      simpa [hbot] using hdiv.2
    have hpos : 0 < Module.finrank ℚ
        (⊥ ⊔ IntermediateField.adjoin ℚ {Real.sqrt 2} : IntermediateField ℚ ℝ) := by
      have _ : FiniteDimensional ℚ
          (⊥ ⊔ IntermediateField.adjoin ℚ {Real.sqrt 2} : IntermediateField ℚ ℝ) :=
        (isSimpleRadicalStep_iff.mpr ⟨Real.sqrt 2, 2, by norm_num, hsq, rfl⟩).finiteDimensional
      exact Module.finrank_pos
    have hle2 : Module.finrank ℚ
        (⊥ ⊔ IntermediateField.adjoin ℚ {Real.sqrt 2} : IntermediateField ℚ ℝ) ≤ 2 :=
      Nat.le_of_dvd (by norm_num) hdvd2
    omega
  exact ⟨hbot, htwo, hdiv⟩

example :
    ∃ T₁ T₂ : RadicalTower ℚ ℝ,
      T₁.length = 1 ∧ T₂.length = 1 ∧
      T₁.top ≠ ⊥ ∧ T₂.top ≠ ⊥ ∧
      (T₁.append T₂).length = 2 ∧
      (T₁.append T₂).top = T₁.top ⊔ T₂.top ∧
      (T₁.append T₂).top ≤ solvableByRad ℚ ℝ := by
  have hsq2 : Real.sqrt 2 ^ 2 ∈ (⊥ : IntermediateField ℚ ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact IntermediateField.algebraMap_mem ⊥ (2 : ℚ)
  have hsq3 : Real.sqrt 3 ^ 2 ∈ (⊥ : IntermediateField ℚ ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    exact IntermediateField.algebraMap_mem ⊥ (3 : ℚ)
  have hstep2 : IsSimpleRadicalStep (RadicalTower.trivial ℚ ℝ).top
      (⊥ ⊔ IntermediateField.adjoin ℚ {Real.sqrt 2}) := by
    rw [RadicalTower.top_trivial, isSimpleRadicalStep_iff]
    exact ⟨Real.sqrt 2, 2, by norm_num, hsq2, rfl⟩
  have hstep3 : IsSimpleRadicalStep (RadicalTower.trivial ℚ ℝ).top
      (⊥ ⊔ IntermediateField.adjoin ℚ {Real.sqrt 3}) := by
    rw [RadicalTower.top_trivial, isSimpleRadicalStep_iff]
    exact ⟨Real.sqrt 3, 2, by norm_num, hsq3, rfl⟩
  let T₁ : RadicalTower ℚ ℝ := (RadicalTower.trivial ℚ ℝ).snoc hstep2
  let T₂ : RadicalTower ℚ ℝ := (RadicalTower.trivial ℚ ℝ).snoc hstep3
  have hlen1 : T₁.length = 1 := by
    rw [RadicalTower.length_snoc, RadicalTower.length_trivial]
  have hlen2 : T₂.length = 1 := by
    rw [RadicalTower.length_snoc, RadicalTower.length_trivial]
  have hne1 : T₁.top ≠ ⊥ := by
    intro h
    have hmem : Real.sqrt 2 ∈ (⊥ : IntermediateField ℚ ℝ) := by
      rw [← h, RadicalTower.top_snoc]
      exact (le_sup_right : IntermediateField.adjoin ℚ {Real.sqrt 2} ≤
        ⊥ ⊔ IntermediateField.adjoin ℚ {Real.sqrt 2})
        (IntermediateField.mem_adjoin_simple_self ℚ (Real.sqrt 2))
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hmem
    exact irrational_sqrt_two ⟨q, hq⟩
  have hne2 : T₂.top ≠ ⊥ := by
    intro h
    have hmem : Real.sqrt 3 ∈ (⊥ : IntermediateField ℚ ℝ) := by
      rw [← h, RadicalTower.top_snoc]
      exact (le_sup_right : IntermediateField.adjoin ℚ {Real.sqrt 3} ≤
        ⊥ ⊔ IntermediateField.adjoin ℚ {Real.sqrt 3})
        (IntermediateField.mem_adjoin_simple_self ℚ (Real.sqrt 3))
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hmem
    exact (Nat.prime_three.irrational_sqrt) ⟨q, by simpa using hq⟩
  obtain ⟨hlen_app, htop_app, hsolv_app⟩ := radicalTower_concat_solvableLength T₁ T₂
  exact ⟨T₁, T₂, hlen1, hlen2, hne1, hne2, by rw [hlen_app, hlen1, hlen2], htop_app, hsolv_app⟩

example :
    let F : Type := IntermediateField.adjoin ℝ {(RatFunc.X : RatFunc ℝ) ^ 2}
    ∃ (_ : FiniteDimensional F (RatFunc ℝ)) (_ : Algebra.IsIntegral F (RatFunc ℝ))
      (hF : TauCeti.IsFunctionField ℝ F) (f : Fˣ) (D : TauCeti.Divisor ℝ F),
      Module.finrank F (RatFunc ℝ) = 2 ∧
      TauCeti.Divisor.dim (TauCeti.Divisor.conorm ℝ (RatFunc ℝ) D) = 3 ∧
      TauCeti.Divisor.dim (TauCeti.Divisor.conorm ℝ (RatFunc ℝ) D) =
        ∑ j : Fin 2, TauCeti.Divisor.dim (D + kummerEigenspaceDivisor hF f (j : ℕ) 2) ∧
      TauCeti.Divisor.dim D ≤ TauCeti.Divisor.dim (TauCeti.Divisor.conorm ℝ (RatFunc ℝ) D) := by
  let F : IntermediateField ℝ (RatFunc ℝ) :=
    IntermediateField.adjoin ℝ {(RatFunc.X : RatFunc ℝ) ^ 2}
  have hdeg : Module.finrank F (RatFunc ℝ) = 2 := TauCeti.RatFunc.finrank_adjoin_X_pow ℝ 2
  have hfin : FiniteDimensional F (RatFunc ℝ) :=
    Module.finite_of_finrank_pos (by rw [hdeg]; norm_num)
  have hint : Algebra.IsIntegral F (RatFunc ℝ) := Algebra.IsIntegral.of_finite F (RatFunc ℝ)
  have hF' : TauCeti.IsFunctionField ℝ (RatFunc ℝ) := TauCeti.IsFunctionField.ratFunc ℝ
  have hF : TauCeti.IsFunctionField ℝ F := hF'.of_isAlgebraic_top
  have hx2_ne : ((⟨(RatFunc.X : RatFunc ℝ) ^ 2,
      IntermediateField.mem_adjoin_simple_self ℝ _⟩ : F)) ≠ 0 := by
    intro h
    have hval : (RatFunc.X : RatFunc ℝ) ^ 2 = 0 := congrArg Subtype.val h
    exact RatFunc.X_ne_zero (eq_zero_of_pow_eq_zero hval)
  let f : Fˣ := Units.mk0
    ⟨(RatFunc.X : RatFunc ℝ) ^ 2, IntermediateField.mem_adjoin_simple_self ℝ _⟩ hx2_ne
  let D : TauCeti.Divisor ℝ F := TauCeti.Divisor.poles hF f
  have hy : (RatFunc.X : RatFunc ℝ) ^ 2 = algebraMap F (RatFunc ℝ) (f : F) := rfl
  have hgen : F⟮(RatFunc.X : RatFunc ℝ)⟯ = ⊤ := RatFunc.IntermediateField.adjoin_X F
  have hζ : IsPrimitiveRoot (-1 : ℝ) 2 := IsPrimitiveRoot.neg_one 0 (by norm_num)
  have hsum := kummerRadicalCover_dim_conorm_eq_sum (k := ℝ) (F := F) (F' := RatFunc ℝ)
    hF (by norm_num) hζ f hy hgen hdeg D
  have hpull := (kummerRadicalCover_riemannRochPullback (k := ℝ) (F := F) (F' := RatFunc ℝ)
    hF (by norm_num) hy hgen D).2.2.2
  have hcon_eq : TauCeti.Divisor.conorm ℝ (RatFunc ℝ) D =
      2 • TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint (TauCeti.Place.infty ℝ) := by
    dsimp only [D]
    rw [TauCeti.Divisor.conorm_poles ℝ (RatFunc ℝ) hF hF' f]
    have hmap : Units.map (algebraMap F (RatFunc ℝ) : F →* RatFunc ℝ) f =
        (Units.mk0 (RatFunc.X : RatFunc ℝ) RatFunc.X_ne_zero) ^ 2 := by
      ext
      rfl
    rw [hmap, TauCeti.Divisor.poles_pow, TauCeti.Divisor.poles_X]
  have hdim_con : TauCeti.Divisor.dim (TauCeti.Divisor.conorm ℝ (RatFunc ℝ) D) = 3 := by
    rw [hcon_eq, TauCeti.Divisor.dim_ratFunc, map_nsmul,
      TauCeti.Divisor.degree_ofPoint, TauCeti.Place.degree_infty]
    norm_num
  exact ⟨hfin, hint, hF, f, D, hdeg, hdim_con, hsum, hpull⟩

end PaperLib.FieldTheory.AbelRuffini
