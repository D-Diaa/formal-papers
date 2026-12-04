/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.DegenerationsUnobstructedFano.SmoothFano
public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.UniformTwistVanishing
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Hironaka
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver

import PaperLib.AlgebraicGeometry.Cohomology.KodairaAkizukiNakano
import PaperLib.AlgebraicGeometry.IdealSheaf.FiniteType
import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.SpreadingOut
import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.StratifiedLefschetz
import PaperLib.Meta.Megatheorem
import TauCeti.AlgebraicGeometry.Modules.Differentials.Canonical
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import Mathlib.Tactic.Ring

/-!
# Kodaira Vanishing, Uniform Globally Generated Twists, and Hironaka Anti-Exceptional Bridges

This module consolidates the canonical characteristic-zero **Kodaira Vanishing Theorem**
(`PaperLib.AlgebraicGeometry.kodaira_vanishing`) for smooth proper schemes over a field of
characteristic zero with respect to the canonical Picard class
`canonicalClass K X = [det Ω¹_{X/K}]`, together with its projective dual and tensor-product forms
(`subsingleton_cohomology_dual_ample_char_zero`, `kodaira_vanishing_char_zero`,
`kodaira_vanishing_char_zero_tensorProduct`), uniform globally generated twist vanishing, smooth
Fano structure-sheaf vanishing, syzygy cohomology descent, `@[megatheorem_corollary]` Hironaka
resolution and anti-exceptional ample polarization bridges, unconditional blowup-tower
anti-exceptional ampleness and residual multidegree arithmetic, base-case witnesses (`Spec K`,
`ℙ¹_K`, and smooth proper curves), and hypothesis-sharpness counterexamples (degree `q = 0`,
non-ample nef twists, shifted canonical class, and non-proper punctured affine plane
`𝔸²_ℚ \ {0}`).

## Main definitions

* `PaperLib.AlgebraicGeometry.residualMultidegree`: explicit residual multidegree
  `i ↦ a i - c * a₀` for Koszul and complete-intersection twist decompositions.

## Main results

* Blowup-tower anti-exceptional twist ampleness and residual multidegree arithmetic (under standard
  Lean axioms):
  * `PaperLib.AlgebraicGeometry.exists_forall_ge_mul_pullback_pow_isAmple_of_exists`
  * `PaperLib.AlgebraicGeometry.IsBlowupTower.exists_antiExceptional_isAmple`
  * `PaperLib.AlgebraicGeometry.IsBlowupTower.exists_isAmple`
  * `PaperLib.AlgebraicGeometry.residualMultidegree_apply`,
    `PaperLib.AlgebraicGeometry.eq_mul_add_residualMultidegree`,
    `PaperLib.AlgebraicGeometry.pow_eq_pow_mul_pow_residualMultidegree`,
    `PaperLib.AlgebraicGeometry.prod_pow_eq_pow_mul_prod_pow_residualMultidegree_commMonoid`,
    `PaperLib.AlgebraicGeometry.prod_pow_eq_pow_mul_prod_pow_residualMultidegree`
* Characteristic-zero Kodaira vanishing and consequences (under standard Lean axioms):
  * `PaperLib.AlgebraicGeometry.kodaira_vanishing`
  * `PaperLib.AlgebraicGeometry.subsingleton_cohomology_dual_ample_char_zero`
  * `PaperLib.AlgebraicGeometry.kodaira_vanishing_char_zero`
  * `PaperLib.AlgebraicGeometry.kodaira_vanishing_char_zero_tensorProduct`
  * `PaperLib.AlgebraicGeometry.subsingleton_cohomology_of_inv_canonicalClass_mul_isAmple`
  * `PaperLib.AlgebraicGeometry.subsingleton_cohomology_canonical_mul_ample`
  * `PaperLib.AlgebraicGeometry.subsingleton_cohomology_of_mk_eq_canonicalClass_mul_isAmple`
  * `PaperLib.AlgebraicGeometry.finrank_cohomology_canonical_mul_ample_eq_zero`
  * `PaperLib.AlgebraicGeometry.subsingleton_cohomology_trivial_of_isSmoothFanoOver`
  * `PaperLib.AlgebraicGeometry.hasUniformTwistVanishing_of_smooth_proper_charZero`
  * `PaperLib.AlgebraicGeometry.exists_forall_ge_subsingleton_cohomology_globallyGenerated_twist`
  * `exists_forall_ge_finrank_cohomology_globallyGenerated_twist_eq_zero`
  * `PaperLib.AlgebraicGeometry.exists_forall_ge_subsingleton_cohomology_prod_pow_globallyGenerated`
  * `exists_forall_ge_subsingleton_of_syzygyStep_of_smooth_proper_charZero`
  * `PaperLib.AlgebraicGeometry.exists_forall_ge_finrank_le_of_syzygyStep_of_smooth_proper_charZero`
* `@[megatheorem_corollary]` bridges combining `kodaira_vanishing` with
  `hironaka_strongResolution`:
  * `PaperLib.AlgebraicGeometry.exists_smooth_proper_strongResolution_kodaira_of_charZero`
  * `exists_strongResolution_antiExceptional_isAmple_kodaira_of_charZero`
  * `exists_strongResolution_antiExceptional_uniformVanishing_of_charZero`
* Base-case witnesses and hypothesis-sharpness counterexamples (under standard Lean axioms):
  * `PaperLib.AlgebraicGeometry.smoothOfRelativeDimension_zero_spec`,
    `PaperLib.AlgebraicGeometry.smooth_spec_self`,
    `PaperLib.AlgebraicGeometry.canonicalClass_spec_field`,
    `PaperLib.AlgebraicGeometry.satisfiesKodairaVanishing_canonicalClass_spec_field`,
    `PaperLib.AlgebraicGeometry.hasUniformTwistVanishing_spec_field`
  * `PaperLib.AlgebraicGeometry.satisfiesKodairaVanishing_canonicalClass_projectiveLine`,
    `PaperLib.AlgebraicGeometry.hasUniformTwistVanishing_projectiveLine`
  * `PaperLib.AlgebraicGeometry.satisfiesKodairaVanishing_canonicalClass_of_smooth_curve`,
    `PaperLib.AlgebraicGeometry.hasUniformTwistVanishing_of_smooth_curve`
  * `PaperLib.AlgebraicGeometry.exists_blowupTower_antiExceptional_isAmple_projectiveLine_rat`
  * `not_subsingleton_cohomology_zero_canonical_mul_trivial_spec_field`,
    `not_subsingleton_cohomology_zero_canonical_mul_ample_projectiveLine`,
    `PaperLib.AlgebraicGeometry.not_exists_uniform_cohomology_zero_vanishing_projectiveLine`
  * `PaperLib.AlgebraicGeometry.not_subsingleton_cohomology_one_canonicalSheaf_projectiveLine`,
    `not_subsingleton_cohomology_one_canonical_mul_trivial_projectiveLine`,
    `not_satisfiesKodairaVanishing_canonicalClass_mul_inv_one_projectiveLine`
  * `PaperLib.AlgebraicGeometry.exists_not_satisfiesKodairaVanishing_puncturedPlane_rat`

## References

* K. Kodaira, *On a differential-geometric method in the theory of analytic stacks*,
  Proc. Nat. Acad. Sci. U.S.A. **39** (1953), 1268–1273, DOI `10.1073/pnas.39.12.1268`.
* Y. Akizuki and S. Nakano, *Note on Kodaira–Spencer's proof of Lefschetz theorems*,
  Proc. Japan Acad. **30** (1954), 266–272, DOI `10.3792/pja/1195526105`.
* P. Deligne and L. Illusie, *Relèvements modulo $p^2$ et décomposition du complexe de de Rham*,
  Invent. Math. **89** (1987), 247–270, DOI `10.1007/BF01389078`.
* H. Esnault and E. Viehweg, *Lectures on Vanishing Theorems*, DMV Seminar, vol. 20,
  Birkhäuser, Basel, 1992, DOI `10.1007/978-3-0348-8600-0`.
* R. Lazarsfeld, *Positivity in Algebraic Geometry I*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete, vol. 48, Springer, Berlin, 2004, DOI `10.1007/978-3-642-18808-4`.
* O. Debarre, *Higher-Dimensional Algebraic Geometry*, Universitext, Springer, New York, 2001,
  DOI `10.1007/978-1-4757-5406-3`.
* H. Hironaka, *Resolution of singularities of an algebraic variety over a field of characteristic
  zero*, Ann. of Math. (2) **79** (1964), 109–326, DOI `10.2307/1970486`.
-/

public section

open CategoryTheory MonoidalCategory _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry
open Module (finrank)

universe u

namespace PaperLib.AlgebraicGeometry

/-! ### 1. Blowup-Tower Anti-Exceptional Twist Ampleness and Residual Multidegree -/

section AntiExceptionalBlowupTower

/-- If a single twist `e * (f^* b) ^ a₁` along an arbitrary morphism `f : Y ⟶ X` is ample on `Y`
and `b` is ample on `X`, then asymptotic global generation of `b ^ r` on `X` upgrades this to a
uniform threshold `a₀ ≥ 1` such that `e * (f^* b) ^ a` is ample on `Y` for all `a ≥ a₀`. -/
theorem exists_forall_ge_mul_pullback_pow_isAmple_of_exists {Y X : Scheme.{u}} (f : Y ⟶ X)
    {b : LineBundleClass X} (hb : b.IsAmple) {e : LineBundleClass Y} {a₁ : ℕ}
    (hamp : (e * (LineBundleClass.pullback f b) ^ a₁).IsAmple) :
    ∃ a₀ : ℕ, 1 ≤ a₀ ∧
      ∀ ⦃a : ℕ⦄, a₀ ≤ a → (e * (LineBundleClass.pullback f b) ^ a).IsAmple := by
  obtain ⟨N, -, hgen⟩ := hb.exists_forall_ge_isGloballyGenerated (InvertibleSheaf.trivial X)
  refine ⟨max 1 (a₁ + N), le_max_left _ _, fun {a} ha ↦ ?_⟩
  have ha_ge : a₁ + N ≤ a := (le_max_right _ _).trans ha
  have hggX : (b ^ (a - a₁)).IsGloballyGenerated := by
    obtain ⟨M, hM⟩ := LineBundleClass.mk_surjective (b ^ (a - a₁))
    have hM' : LineBundleClass.mk M =
        b ^ (a - a₁) * LineBundleClass.mk (InvertibleSheaf.trivial X) := by
      rw [LineBundleClass.mk_trivial, mul_one, hM]
    exact hM ▸ LineBundleClass.isGloballyGenerated_mk_iff.mpr (hgen (a - a₁) (by omega) M hM').1
  have hggY : ((LineBundleClass.pullback f b) ^ (a - a₁)).IsGloballyGenerated := by
    have hpb : LineBundleClass.pullback f (b ^ (a - a₁)) =
        (LineBundleClass.pullback f b) ^ (a - a₁) := by
      rw [← LineBundleClass.pullbackHom_apply, map_pow, LineBundleClass.pullbackHom_apply]
    exact hpb ▸ hggX.pullback f
  have hfac : (e * (LineBundleClass.pullback f b) ^ a₁) *
      (LineBundleClass.pullback f b) ^ (a - a₁) = e * (LineBundleClass.pullback f b) ^ a := by
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]
  exact hfac ▸ hamp.mul_isGloballyGenerated hggY

private lemma exists_single_antiExceptional_isAmple {n : ℕ} {Y X : Scheme.{u}}
    {f : Y ⟶ X} (hf : IsBlowupTower n f) :
    ∀ [IsLocallyNoetherian X] {b : LineBundleClass X}, b.IsAmple →
      ∃ (e : LineBundleClass Y) (a₁ : ℕ),
        (e * (LineBundleClass.pullback f b) ^ a₁).IsAmple := by
  induction hf with
  | zero f =>
    intro _ b hb
    refine ⟨1, 1, ?_⟩
    rw [one_mul, pow_one]
    exact hb.pullback_of_isAffineHom f
  | succ C g _ ih =>
    intro _ b hb
    have : LocallyOfFiniteType C.blowupToBase :=
      (inferInstance : IsProper C.blowupToBase).toLocallyOfFiniteType
    have : IsLocallyNoetherian C.blowup := LocallyOfFiniteType.isLocallyNoetherian C.blowupToBase
    obtain ⟨a₁, -, ha₁⟩ := C.exists_forall_ge_blowup_twist_isAmple hb
    let m₁ : LineBundleClass C.blowup :=
      LineBundleClass.mk ⟨C.reesAlgebra.obj.relativeProjTwistingSheaf 1, inferInstance⟩
    obtain ⟨e₂, a₂, he₂⟩ := ih (ha₁ le_rfl)
    refine ⟨e₂ * (LineBundleClass.pullback g m₁) ^ a₂, a₁ * a₂, ?_⟩
    have hpb :
        LineBundleClass.pullback g (m₁ * (LineBundleClass.pullback C.blowupToBase b) ^ a₁) =
        LineBundleClass.pullback g m₁ *
          (LineBundleClass.pullback (g ≫ C.blowupToBase) b) ^ a₁ := by
      rw [← LineBundleClass.pullbackHom_apply, map_mul, map_pow,
        LineBundleClass.pullbackHom_apply, LineBundleClass.pullbackHom_apply,
        LineBundleClass.pullback_comp]
    have hfac : e₂ * (LineBundleClass.pullback g
        (m₁ * (LineBundleClass.pullback C.blowupToBase b) ^ a₁)) ^ a₂ =
        (e₂ * (LineBundleClass.pullback g m₁) ^ a₂) *
          (LineBundleClass.pullback (g ≫ C.blowupToBase) b) ^ (a₁ * a₂) := by
      rw [hpb, mul_pow, ← pow_mul, mul_assoc]
    exact hfac ▸ he₂

/-- **Anti-exceptional twist ampleness along finite blowup towers.** For any locally Noetherian
scheme `X` carrying an ample Picard class `b ∈ Pic(X)` and any `n`-step modification blowup tower
`f : Y ⟶ X`, there exist an anti-exceptional class `e ∈ Pic(Y)` and a threshold `a₀ ≥ 1` such
that `e * (f^* b) ^ a` is ample on `Y` for every `a ≥ a₀`. -/
theorem IsBlowupTower.exists_antiExceptional_isAmple {n : ℕ} {Y X : Scheme.{u}}
    [IsLocallyNoetherian X] {f : Y ⟶ X} (hf : IsBlowupTower n f) {b : LineBundleClass X}
    (hb : b.IsAmple) :
    ∃ (e : LineBundleClass Y) (a₀ : ℕ), 1 ≤ a₀ ∧
      ∀ ⦃a : ℕ⦄, a₀ ≤ a → (e * (LineBundleClass.pullback f b) ^ a).IsAmple := by
  obtain ⟨e, a₁, hamp⟩ := exists_single_antiExceptional_isAmple hf hb
  obtain ⟨a₀, ha₀, h⟩ := exists_forall_ge_mul_pullback_pow_isAmple_of_exists f hb hamp
  exact ⟨e, a₀, ha₀, h⟩

/-- Every `n`-step modification blowup tower over a locally Noetherian scheme carrying an ample
Picard class admits an ample Picard class on its source. -/
theorem IsBlowupTower.exists_isAmple {n : ℕ} {Y X : Scheme.{u}} [IsLocallyNoetherian X]
    {f : Y ⟶ X} (hf : IsBlowupTower n f) {b : LineBundleClass X} (hb : b.IsAmple) :
    ∃ a : LineBundleClass Y, a.IsAmple := by
  obtain ⟨e, a₀, -, h⟩ := IsBlowupTower.exists_antiExceptional_isAmple hf hb
  exact ⟨e * (LineBundleClass.pullback f b) ^ a₀, h le_rfl⟩

end AntiExceptionalBlowupTower

section ResidualMultidegree

/-- Explicit residual multidegree `g_i := a_i - c * a₀` obtained by subtracting `c * a₀` from
each component of a multidegree `a : Fin h → ℕ` in Koszul and complete-intersection twist
decompositions. -/
def residualMultidegree {h : ℕ} (a₀ c : ℕ) (a : Fin h → ℕ) (i : Fin h) : ℕ :=
  a i - c * a₀

/-- Componentwise evaluation of `PaperLib.AlgebraicGeometry.residualMultidegree`. -/
@[grind =]
theorem residualMultidegree_apply {h : ℕ} (a₀ c : ℕ) (a : Fin h → ℕ) (i : Fin h) :
    residualMultidegree a₀ c a i = a i - c * a₀ := by
  rfl

/-- When `c * a₀ ≤ a i` for every `i`, `a i = c * a₀ + residualMultidegree a₀ c a i`. -/
theorem eq_mul_add_residualMultidegree {h : ℕ} (a₀ c : ℕ) (a : Fin h → ℕ)
    (ha : ∀ i : Fin h, c * a₀ ≤ a i) (i : Fin h) :
    a i = c * a₀ + residualMultidegree a₀ c a i :=
  (Nat.add_sub_of_le (ha i)).symm

/-- Power-level residual multidegree factorization in `Pic(X)`: when `c * a₀ ≤ a i`,
`b ^ a i = (b ^ a₀) ^ c * b ^ (residualMultidegree a₀ c a i)`. -/
theorem pow_eq_pow_mul_pow_residualMultidegree {X : Scheme.{u}} (b : LineBundleClass X)
    {h : ℕ} (a₀ c : ℕ) (a : Fin h → ℕ) (ha : ∀ i : Fin h, c * a₀ ≤ a i)
    (i : Fin h) :
    b ^ a i = (b ^ a₀) ^ c * b ^ residualMultidegree a₀ c a i := by
  rw [← pow_mul, mul_comm a₀ c, ← pow_add, ← eq_mul_add_residualMultidegree a₀ c a ha i]

/-- In any commutative monoid `M`, a finite product of powers `∏ i ∈ s, x i ^ a i` factors out
`(∏ i ∈ s, x i) ^ (c * a₀)` whenever `c * a₀ ≤ a i` for all `i`. -/
theorem prod_pow_eq_pow_mul_prod_pow_residualMultidegree_commMonoid
    {M : Type*} [CommMonoid M] {h : ℕ} (s : Finset (Fin h)) (a₀ c : ℕ) (a : Fin h → ℕ)
    (ha : ∀ i : Fin h, c * a₀ ≤ a i) (x : Fin h → M) :
    ∏ i ∈ s, x i ^ a i =
      (∏ i ∈ s, x i) ^ (c * a₀) * ∏ i ∈ s, x i ^ residualMultidegree a₀ c a i := by
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← pow_add, ← eq_mul_add_residualMultidegree a₀ c a ha i]

/-- Finite-product residual multidegree factorization in `Pic(X)`: over any `s : Finset (Fin h)`,
if `c * a₀ ≤ a i` for all `i`, then
`∏ i ∈ s, b ^ a i = (b ^ a₀) ^ (s.card * c) * ∏ i ∈ s, b ^ residualMultidegree a₀ c a i`. -/
theorem prod_pow_eq_pow_mul_prod_pow_residualMultidegree {X : Scheme.{u}} (b : LineBundleClass X)
    {h : ℕ} (s : Finset (Fin h)) (a₀ c : ℕ) (a : Fin h → ℕ)
    (ha : ∀ i : Fin h, c * a₀ ≤ a i) :
    ∏ i ∈ s, b ^ a i =
      (b ^ a₀) ^ (s.card * c) * ∏ i ∈ s, b ^ residualMultidegree a₀ c a i := by
  rw [prod_pow_eq_pow_mul_prod_pow_residualMultidegree_commMonoid s a₀ c a ha (fun _ ↦ b),
    Finset.prod_const, ← pow_mul, ← pow_mul,
    show s.card * (c * a₀) = a₀ * (s.card * c) by ring]

end ResidualMultidegree

/-! ### 2. Canonical Characteristic-Zero Kodaira Vanishing Theorems -/

section KodairaMain

/-- **Kodaira Vanishing Theorem** (Kodaira 1953; Akizuki–Nakano 1954; Deligne–Illusie 1987):
over a field `K` of characteristic zero, every smooth proper scheme `X` over `Spec K` satisfies
Kodaira canonical vanishing with respect to its canonical Picard class
`canonicalClass K X = [det Ω¹_{X/K}]`, i.e., `Hⁱ(X, L) = 0` for every invertible `𝒪_X`-module `L`
with `(canonicalClass K X)⁻¹ * [L]` ample and every degree `i > 0`. -/
theorem kodaira_vanishing (K : Type u) [Field K] [CharZero K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] [IsProper (X ↘ Spec (.of K))] :
    Scheme.SatisfiesKodairaVanishing X (canonicalClass K X) :=
  NoriConnectivityLefschetz.kodaira_vanishing_of_smooth_proper K X

/-- **Dual Ample / Akizuki–Nakano Vanishing in Characteristic Zero**: for a smooth projective
scheme `X` of relative dimension `n` over a characteristic-zero field `K`, an ample invertible
sheaf `A` on `X`, and `m < n`, `H^m(X, A^∨) = 0`. -/
theorem subsingleton_cohomology_dual_ample_char_zero
    {K : Type u} [Field K] [CharZero K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [X.IsProjectiveOver K]
    (n : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of K))]
    (A : InvertibleSheaf X) (hA : A.IsAmple) (m : ℕ) (hm : m < n) :
    Subsingleton (Scheme.Modules.Cohomology A.dual.obj m) :=
  _root_.AlgebraicGeometry.kodaira_vanishing_dual K X n A hA hm

/-- **Kodaira Vanishing Theorem in Characteristic Zero**: for a smooth projective scheme `X` of
relative dimension `n` over a characteristic-zero field `K`, an ample invertible sheaf `A` on `X`,
and any `q > 0`, `H^q(X, ω_{X/K} ⊗ A) = 0`. -/
theorem kodaira_vanishing_char_zero
    {K : Type u} [Field K] [CharZero K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [X.IsProjectiveOver K]
    (n : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of K))]
    (A : InvertibleSheaf X) (hA : A.IsAmple) (q : ℕ) (hq : 0 < q) :
    let +zeta _ := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of K))
    Subsingleton (Scheme.Modules.Cohomology ((canonicalSheaf K X).obj ⊗ A.obj) q) :=
  _root_.AlgebraicGeometry.kodaira_vanishing_ample K X n A hA hq

/-- **Kodaira Vanishing Theorem in Characteristic Zero (`InvertibleSheaf.tensorProduct` form)**. -/
theorem kodaira_vanishing_char_zero_tensorProduct
    {K : Type u} [Field K] [CharZero K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [X.IsProjectiveOver K]
    (n : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of K))]
    (A : InvertibleSheaf X) (hA : A.IsAmple) (q : ℕ) (hq : 0 < q) :
    let +zeta _ := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of K))
    Subsingleton (Scheme.Modules.Cohomology ((canonicalSheaf K X).tensorProduct A).obj q) := by
  let _ := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of K))
  have _ := kodaira_vanishing_char_zero (K := K) n A hA q hq
  exact (Scheme.Modules.cohomologyBaseLinearEquivOfIso K
    (InvertibleSheaf.tensorProductObjIso (canonicalSheaf K X) A) q).toEquiv.subsingleton

end KodairaMain

/-! ### 3. Standard Corollaries of Kodaira Vanishing -/

section KodairaCorollaries

variable (K : Type u) [Field K] [CharZero K] (X : Scheme.{u})
  [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] [IsProper (X ↘ Spec (.of K))]

/-- Direct vanishing form of `kodaira_vanishing`: if `(canonicalClass K X)⁻¹ * [L]` is ample and
`0 < q`, then `H^q(X, L)` is a subsingleton. -/
theorem subsingleton_cohomology_of_inv_canonicalClass_mul_isAmple (L : InvertibleSheaf X)
    (hL : ((canonicalClass K X)⁻¹ * LineBundleClass.mk L).IsAmple) {q : ℕ} (hq : 0 < q) :
    Subsingleton (Scheme.Modules.Cohomology L.obj q) :=
  Scheme.satisfiesKodairaVanishing_iff.mp (kodaira_vanishing K X) L hL hq

/-- **Adjoint Kodaira Vanishing (`H^q(X, ω_X ⊗ L) = 0` for `L` ample and `1 ≤ q`).** -/
theorem subsingleton_cohomology_canonical_mul_ample (L : InvertibleSheaf X) (hL : L.IsAmple)
    {q : ℕ} (hq : 1 ≤ q) :
    Subsingleton
      (Scheme.Modules.Cohomology (InvertibleSheaf.tensorProduct (canonicalSheaf K X) L).obj q) := by
  refine Scheme.satisfiesKodairaVanishing_iff.mp (kodaira_vanishing K X)
    (InvertibleSheaf.tensorProduct (canonicalSheaf K X) L) ?_ hq
  rw [LineBundleClass.mk_tensorProduct, mk_canonicalSheaf, inv_mul_cancel_left]
  exact InvertibleSheaf.isAmple_iff.mp hL

/-- Representative-independent adjoint Kodaira vanishing: for any ample class `a ∈ Pic(X)`, any
invertible representative `L` of `canonicalClass K X * a`, and any `1 ≤ q`, `H^q(X, L) = 0`. -/
theorem subsingleton_cohomology_of_mk_eq_canonicalClass_mul_isAmple {a : LineBundleClass X}
    (ha : a.IsAmple) (L : InvertibleSheaf X) (hL : LineBundleClass.mk L = canonicalClass K X * a)
    {q : ℕ} (hq : 1 ≤ q) :
    Subsingleton (Scheme.Modules.Cohomology L.obj q) :=
  (Scheme.satisfiesKodairaVanishing_iff_forall_isAmple.mp (kodaira_vanishing K X)) ha L hL hq

/-- Dimension-zero form of Kodaira vanishing: `dim_K H^q(X, ω_X ⊗ L) = 0` for ample `L` and
`1 ≤ q`. -/
theorem finrank_cohomology_canonical_mul_ample_eq_zero (L : InvertibleSheaf X) (hL : L.IsAmple)
    {q : ℕ} (hq : 1 ≤ q) :
    finrank K
      (Scheme.Modules.Cohomology (InvertibleSheaf.tensorProduct (canonicalSheaf K X) L).obj q) =
      0 := by
  have _ := subsingleton_cohomology_canonical_mul_ample K X L hL hq
  exact Module.finrank_zero_of_subsingleton

/-- **Smooth Fano structure-sheaf cohomology vanishing in characteristic zero:** on any smooth
Fano scheme `X` over a field `K` of characteristic zero, `H^q(X, 𝒪_X) = 0` for all `1 ≤ q`. -/
theorem subsingleton_cohomology_trivial_of_isSmoothFanoOver [hF : X.IsSmoothFanoOver K]
    {q : ℕ} (hq : 1 ≤ q) :
    Subsingleton (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj q) := by
  refine Scheme.satisfiesKodairaVanishing_iff.mp (kodaira_vanishing K X)
    (InvertibleSheaf.trivial X) ?_ hq
  rw [LineBundleClass.mk_trivial, mul_one, ← anticanonicalClass_eq_inv_canonicalClass]
  exact hF.isAmple_anticanonicalClass

include K in
/-- Every smooth proper scheme `X` over a field `K` of characteristic zero has uniform globally
generated twist vanishing. -/
theorem hasUniformTwistVanishing_of_smooth_proper_charZero :
    Scheme.HasUniformTwistVanishing X :=
  (kodaira_vanishing K X).hasUniformTwistVanishing

include K in
/-- **Uniform globally generated twist vanishing on smooth proper char-0 schemes:** for every ample
class `a ∈ Pic(X)` and fixed class `d ∈ Pic(X)`, there exists `n₀ ≥ 1` (independent of `g`)
such that `H^q(X, L) = 0` for every globally generated `g ∈ Pic(X)`, every `n ≥ n₀`, every
invertible sheaf `L` of class `d * a ^ n * g`, and every `1 ≤ q`. -/
theorem exists_forall_ge_subsingleton_cohomology_globallyGenerated_twist {a : LineBundleClass X}
    (ha : a.IsAmple) (d : LineBundleClass X) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ {g : LineBundleClass X}, g.IsGloballyGenerated →
      ∀ ⦃n : ℕ⦄, n₀ ≤ n → ∀ (L : InvertibleSheaf X),
        LineBundleClass.mk L = d * a ^ n * g →
          ∀ ⦃q : ℕ⦄, 1 ≤ q → Subsingleton (Scheme.Modules.Cohomology L.obj q) :=
  Scheme.hasUniformTwistVanishing_iff.mp (hasUniformTwistVanishing_of_smooth_proper_charZero K X)
    ha d

/-- Dimension-zero form of uniform globally generated twist vanishing on smooth proper char-0
schemes: above a uniform threshold `n₀ ≥ 1`, `H^q(X, L)` is a subsingleton of `K`-rank `0` for
every globally generated `g ∈ Pic(X)`, `n ≥ n₀`, `[L] = d * a ^ n * g`, and `1 ≤ q`. -/
theorem exists_forall_ge_finrank_cohomology_globallyGenerated_twist_eq_zero {a : LineBundleClass X}
    (ha : a.IsAmple) (d : LineBundleClass X) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ {g : LineBundleClass X}, g.IsGloballyGenerated →
      ∀ ⦃n : ℕ⦄, n₀ ≤ n → ∀ (L : InvertibleSheaf X),
        LineBundleClass.mk L = d * a ^ n * g → ∀ ⦃q : ℕ⦄, 1 ≤ q →
          Subsingleton (Scheme.Modules.Cohomology L.obj q) ∧
            finrank K (Scheme.Modules.Cohomology L.obj q) = 0 :=
  (kodaira_vanishing K X).exists_forall_ge_finrank_cohomology_eq_zero K ha d

include K in
/-- **Uniform multidegree product-of-powers vanishing on smooth proper char-0 schemes:** a single
threshold `n₀ ≥ 1` simultaneously eliminates `H^q(X, L)` (`1 ≤ q`) for all finite products
`∏ r ∈ s, (g r) ^ (b r)` of nonnegative powers of globally generated Picard classes. -/
theorem exists_forall_ge_subsingleton_cohomology_prod_pow_globallyGenerated
    {a : LineBundleClass X} (ha : a.IsAmple) (d : LineBundleClass X) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ {ι : Type*} (s : Finset ι) (g : ι → LineBundleClass X),
      (∀ r ∈ s, (g r).IsGloballyGenerated) → ∀ (b : ι → ℕ),
        ∀ ⦃n : ℕ⦄, n₀ ≤ n → ∀ (L : InvertibleSheaf X),
          LineBundleClass.mk L = d * a ^ n * (∏ r ∈ s, g r ^ b r) →
            ∀ ⦃q : ℕ⦄, 1 ≤ q → Subsingleton (Scheme.Modules.Cohomology L.obj q) :=
  (hasUniformTwistVanishing_of_smooth_proper_charZero K X).exists_forall_ge_subsingleton_prod_pow
    ha d

include K in
/-- **Syzygy cohomology vanishing descent over smooth proper char-0 schemes:** uniform `H^{q+1}`
vanishing on `R (a ^ n * g)` descends along a finite line-bundle syzygy step to uniform `H^q`
vanishing on `M (a ^ n * g)` across all globally generated `g ∈ Pic(X)`. -/
theorem exists_forall_ge_subsingleton_of_syzygyStep_of_smooth_proper_charZero
    {a : LineBundleClass X} (ha : a.IsAmple) {q : ℕ} (hq : 1 ≤ q) {s : ℕ}
    (d : Fin s → LineBundleClass X) (M R : LineBundleClass X → X.Modules)
    (hstep : ∀ ℓ : LineBundleClass X,
      (∀ r : Fin s, ∀ E : InvertibleSheaf X, LineBundleClass.mk E = d r * ℓ →
        Subsingleton (Scheme.Modules.Cohomology E.obj q)) →
      Subsingleton (Scheme.Modules.Cohomology (R ℓ) (q + 1)) →
      Subsingleton (Scheme.Modules.Cohomology (M ℓ) q))
    {n₁ : ℕ}
    (hR : ∀ {g : LineBundleClass X}, g.IsGloballyGenerated → ∀ ⦃n : ℕ⦄, n₁ ≤ n →
      Subsingleton (Scheme.Modules.Cohomology (R (a ^ n * g)) (q + 1))) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ {g : LineBundleClass X}, g.IsGloballyGenerated →
      ∀ ⦃n : ℕ⦄, n₀ ≤ n →
        Subsingleton (Scheme.Modules.Cohomology (M (a ^ n * g)) q) :=
  (hasUniformTwistVanishing_of_smooth_proper_charZero K
    X).exists_forall_ge_subsingleton_of_syzygyStep ha hq d M R hstep hR

/-- **Syzygy cohomology dimension descent over smooth proper char-0 schemes:** above a uniform
threshold `n₀ ≥ 1`, all line-bundle summand contributions vanish and
`dim_K H^q(X, M (a ^ n * g)) ≤ dim_K H^{q+1}(X, R (a ^ n * g))` for all globally generated `g`. -/
theorem exists_forall_ge_finrank_le_of_syzygyStep_of_smooth_proper_charZero
    {a : LineBundleClass X} (ha : a.IsAmple) {q : ℕ} (hq : 1 ≤ q) {s : ℕ}
    (d : Fin s → LineBundleClass X) (M R : LineBundleClass X → X.Modules)
    (E : LineBundleClass X → Fin s → InvertibleSheaf X)
    (hE : ∀ (ℓ : LineBundleClass X) (r : Fin s), LineBundleClass.mk (E ℓ r) = d r * ℓ)
    (hstep : ∀ ℓ : LineBundleClass X,
      finrank K (Scheme.Modules.Cohomology (M ℓ) q) ≤
        (∑ r : Fin s, finrank K (Scheme.Modules.Cohomology (E ℓ r).obj q)) +
          finrank K (Scheme.Modules.Cohomology (R ℓ) (q + 1))) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ {g : LineBundleClass X}, g.IsGloballyGenerated →
      ∀ ⦃n : ℕ⦄, n₀ ≤ n →
        finrank K (Scheme.Modules.Cohomology (M (a ^ n * g)) q) ≤
          finrank K (Scheme.Modules.Cohomology (R (a ^ n * g)) (q + 1)) :=
  (hasUniformTwistVanishing_of_smooth_proper_charZero K X).exists_forall_ge_finrank_le_of_syzygyStep
    K ha hq d M R E hE hstep

end KodairaCorollaries

/-! ### 4. Hironaka Resolution + Anti-Exceptional Twist + Kodaira Vanishing Bridge -/

section HironakaKodairaBridge

/-- **Hironaka–Kodaira Strong Resolution Bridge in Characteristic Zero:** every reduced proper
scheme `X` over a field `K` of characteristic zero admits a strong resolution `f : Y ⟶ X` realized
as a finite modification blowup tower with normal crossings exceptional ideal sheaf `E` supported
on `f.exceptionalLocus` such that `Y` is smooth and proper over `K`, satisfies Kodaira canonical
vanishing with respect to `canonicalClass K Y`, and has uniform globally generated twist
vanishing. -/
@[megatheorem_corollary]
theorem exists_smooth_proper_strongResolution_kodaira_of_charZero (K : Type u) [Field K]
    [CharZero K] (X : Scheme.{u}) [X.Over (Spec (.of K))] [IsReduced X]
    [IsProper (X ↘ Spec (.of K))] :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of K))) (f : Y ⟶ X) (_ : f.IsOver (Spec (.of K)))
      (n : ℕ) (E : Y.IdealSheafData) (_ : Smooth (Y ↘ Spec (.of K))),
      IsStrongResolution f ∧ IsBlowupTower n f ∧ E.IsNormalCrossings K ∧
        (E.support : Set Y) = f.exceptionalLocus ∧ IsProper (Y ↘ Spec (.of K)) ∧
        Scheme.SatisfiesKodairaVanishing Y (canonicalClass K Y) ∧
        Scheme.HasUniformTwistVanishing Y := by
  have : IsSeparated (X ↘ Spec (.of K)) := inferInstance
  have : QuasiCompact (X ↘ Spec (.of K)) := inferInstance
  have : LocallyOfFiniteType (X ↘ Spec (.of K)) := inferInstance
  obtain ⟨Y, _, f, _, n, E, hf, htower, hEnc, hEsupp⟩ := hironaka_strongResolution K X
  have _ : Smooth (Y ↘ Spec (.of K)) := hEnc.smooth_over
  have _ : IsProper (Y ↘ Spec (.of K)) := by
    rw [← CategoryTheory.comp_over (f := f)]
    infer_instance
  exact ⟨Y, inferInstance, f, inferInstance, n, E, inferInstance, hf, htower, hEnc, hEsupp,
    inferInstance, kodaira_vanishing K Y, hasUniformTwistVanishing_of_smooth_proper_charZero K Y⟩

/-- **Hironaka–Anti-Exceptional–Kodaira Bridge:** every reduced proper scheme `X` over a char-0
field `K` equipped with an ample Picard class `b ∈ Pic(X)` admits a smooth proper strong
resolution `f : Y ⟶ X` carrying an anti-exceptional class `e ∈ Pic(Y)` and a threshold `a₀ ≥ 1`
such that `e * (f^* b) ^ a` is ample on `Y` for every `a ≥ a₀`, while `Y` satisfies Kodaira
canonical vanishing and uniform globally generated twist vanishing. -/
@[megatheorem_corollary]
theorem exists_strongResolution_antiExceptional_isAmple_kodaira_of_charZero (K : Type u) [Field K]
    [CharZero K] (X : Scheme.{u}) [X.Over (Spec (.of K))] [IsReduced X]
    [IsProper (X ↘ Spec (.of K))] {b : LineBundleClass X} (hb : b.IsAmple) :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of K))) (f : Y ⟶ X) (_ : f.IsOver (Spec (.of K)))
      (_ : Smooth (Y ↘ Spec (.of K))) (e : LineBundleClass Y) (a₀ : ℕ),
      1 ≤ a₀ ∧ IsStrongResolution f ∧ IsProper (Y ↘ Spec (.of K)) ∧
        Scheme.SatisfiesKodairaVanishing Y (canonicalClass K Y) ∧
        Scheme.HasUniformTwistVanishing Y ∧
        ∀ ⦃a : ℕ⦄, a₀ ≤ a → (e * (LineBundleClass.pullback f b) ^ a).IsAmple := by
  have : LocallyOfFiniteType (X ↘ Spec (.of K)) := inferInstance
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  obtain ⟨Y, _, f, _, _, _, _, hf, htower, -, -, hprop, hKod, hUnif⟩ :=
    exists_smooth_proper_strongResolution_kodaira_of_charZero K X
  obtain ⟨e, a₀, ha₀, hamp⟩ := IsBlowupTower.exists_antiExceptional_isAmple htower hb
  exact ⟨Y, inferInstance, f, inferInstance, inferInstance, e, a₀, ha₀, hf, hprop, hKod,
    hUnif, hamp⟩

/-- **Anti-Exceptional Uniform Vanishing on a Hironaka Resolution:** under the hypotheses of
`exists_strongResolution_antiExceptional_isAmple_kodaira_of_charZero`, for every `a ≥ a₀` the
anti-exceptional ample polarization `a_Y := e * (f^* b) ^ a` on the smooth proper resolution `Y`
satisfies uniform higher cohomology vanishing over all globally generated twists `g ∈ Pic(Y)`. -/
@[megatheorem_corollary]
theorem exists_strongResolution_antiExceptional_uniformVanishing_of_charZero (K : Type u) [Field K]
    [CharZero K] (X : Scheme.{u}) [X.Over (Spec (.of K))] [IsReduced X]
    [IsProper (X ↘ Spec (.of K))] {b : LineBundleClass X} (hb : b.IsAmple) :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of K))) (f : Y ⟶ X) (_ : f.IsOver (Spec (.of K)))
      (e : LineBundleClass Y) (a₀ : ℕ),
      1 ≤ a₀ ∧ IsStrongResolution f ∧ Smooth (Y ↘ Spec (.of K)) ∧
        IsProper (Y ↘ Spec (.of K)) ∧
        ∀ ⦃a : ℕ⦄, a₀ ≤ a → ∀ (d : LineBundleClass Y),
          ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ {g : LineBundleClass Y}, g.IsGloballyGenerated →
            ∀ ⦃n : ℕ⦄, n₀ ≤ n → ∀ (L : InvertibleSheaf Y),
              LineBundleClass.mk L = d * (e * (LineBundleClass.pullback f b) ^ a) ^ n * g →
                ∀ ⦃q : ℕ⦄, 1 ≤ q →
                  Subsingleton (Scheme.Modules.Cohomology L.obj q) := by
  obtain ⟨Y, _, f, _, _, e, a₀, ha₀, hf, hprop, -, hUnif, hamp⟩ :=
    exists_strongResolution_antiExceptional_isAmple_kodaira_of_charZero K X hb
  exact ⟨Y, inferInstance, f, inferInstance, e, a₀, ha₀, hf, inferInstance, hprop,
    fun {a} ha d ↦ Scheme.hasUniformTwistVanishing_iff.mp hUnif (hamp ha) d⟩

end HironakaKodairaBridge

/-! ### 5. Base-Case Witnesses and Hypothesis-Sharpness Counterexamples (Standard Lean Axioms) -/

section StandardAxiomsWitnesses

/-! #### Base-Case Witness 1: `Spec K` -/

/-- Over any field `K`, `Spec K ↘ Spec K` is smooth of relative dimension `0`. -/
theorem smoothOfRelativeDimension_zero_spec (K : Type u) [Field K] :
    SmoothOfRelativeDimension 0 (Spec (.of K) ↘ Spec (.of K)) := by
  have h : Spec (.of K) ↘ Spec (.of K) = 𝟙 (Spec (.of K)) := by
    change Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 (Spec (.of K))
    rw [show CommRingCat.ofHom (algebraMap K K) = 𝟙 (CommRingCat.of K) from rfl, Spec.map_id]
  rw [h]
  infer_instance

/-- Over any field `K`, `Spec K` is smooth over `Spec K`. -/
theorem smooth_spec_self (K : Type u) [Field K] :
    Smooth (Spec (.of K) ↘ Spec (.of K)) :=
  have _ := smoothOfRelativeDimension_zero_spec K
  SmoothOfRelativeDimension.smooth 0 (Spec (.of K) ↘ Spec (.of K))

/-- Canonical class of `Spec K`: `canonicalClass K (Spec K) = 1`. -/
theorem canonicalClass_spec_field (K : Type u) [Field K] :
    let +zeta _ := smooth_spec_self K
    canonicalClass K (Spec (.of K)) = 1 := by
  have _ := smoothOfRelativeDimension_zero_spec K
  exact canonicalClass_eq_one_of_smoothOfRelativeDimension_zero K (Spec (.of K))

/-- **Base-Case Witness 1 (`Spec K`):** for any field `K`, `Spec K` satisfies Kodaira canonical
vanishing with respect to `canonicalClass K (Spec K)` without invoking `kodaira_vanishing`. -/
theorem satisfiesKodairaVanishing_canonicalClass_spec_field (K : Type u) [Field K] :
    let +zeta _ := smooth_spec_self K
    Scheme.SatisfiesKodairaVanishing (Spec (.of K)) (canonicalClass K (Spec (.of K))) := by
  let _ := smooth_spec_self K
  rw [canonicalClass_spec_field K]
  exact Scheme.satisfiesKodairaVanishing_spec_field K

/-- Uniform globally generated twist vanishing on `Spec K` over any field `K`. -/
theorem hasUniformTwistVanishing_spec_field (K : Type u) [Field K] :
    Scheme.HasUniformTwistVanishing (Spec (.of K)) :=
  Scheme.hasUniformTwistVanishing_spec_field K

/-! #### Base-Case Witness 2: Projective Line `ℙ¹_K` -/

/-- **Base-Case Witness 2 (`ℙ¹_K`):** for any field `K`, `projectiveLine K` satisfies Kodaira
canonical vanishing with respect to `canonicalClass K (projectiveLine K)` without invoking
`kodaira_vanishing`. -/
theorem satisfiesKodairaVanishing_canonicalClass_projectiveLine (K : Type u) [Field K] :
    Scheme.SatisfiesKodairaVanishing (projectiveLine K) (canonicalClass K (projectiveLine K)) := by
  rw [canonicalClass_projectiveLine K]
  exact projectiveLine.satisfiesKodairaVanishing K

/-- Uniform globally generated twist vanishing on `ℙ¹_K` over any field `K`. -/
theorem hasUniformTwistVanishing_projectiveLine (K : Type u) [Field K] :
    Scheme.HasUniformTwistVanishing (projectiveLine K) :=
  projectiveLine.hasUniformTwistVanishing K

/-! #### Base-Case Witness 3: Arbitrary Smooth Proper Integral Curves -/

/-- **Base-Case Witness 3 (Smooth Proper Integral Curves):** for any field `K` and any smooth
proper integral curve `C` over `K` with `K` integrally closed in `K(C)`, `C` satisfies Kodaira
canonical vanishing with respect to `canonicalClass K C` without invoking `kodaira_vanishing`. -/
theorem satisfiesKodairaVanishing_canonicalClass_of_smooth_curve (K : Type u) [Field K]
    (C : Scheme.{u}) [C.Over (Spec (.of K))] [IsIntegral C] [IsProper (C ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))]
    (hk : let _ := Scheme.functionFieldBaseAlgebra K C; IsIntegrallyClosedIn K C.functionField) :
    let +zeta _ := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of K))
    Scheme.SatisfiesKodairaVanishing C (canonicalClass K C) := by
  let _ := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of K))
  let _ := Scheme.functionFieldBaseAlgebra K C
  have _ : C.IsCurveOver K := Scheme.IsCurveOver.of_smooth K C
  have _ : IsNoetherian C := Scheme.IsCurveOver.isNoetherian K C
  have _ : C.IsSeparated := Scheme.IsSeparated.of_isSeparated (C ↘ Spec (.of K))
  have _ : ∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C)) :=
    isDiscreteValuationRing_stalk_of_smooth (X := C) K
  have _ : SheafOfModules.isInvertible C (C.relativeDifferentials K) :=
    isInvertible_relativeDifferentials K
  let hex := Scheme.IsCurveOver.valuativeCriterion_existence K C
  let hdim := Scheme.IsCurveOver.coheight_le_one (X := C) (k := K)
  let hF := Scheme.IsCurveOver.isFunctionField (X := C) (k := K)
  obtain ⟨eCan⟩ := nonempty_iso_relativeDifferentials_canonicalBundle (X := C) hF hk hdim hex
  have hmk : canonicalClass K C =
      LineBundleClass.mk (InvertibleSheaf.canonicalBundle hex hdim hF hk) :=
    LineBundleClass.mk_eq_mk_iff.mpr
      ⟨(SheafOfModules.isInvertible C).ι.mapIso
        (canonicalSheafIsoRelativeDifferentials K C) ≪≫
        eqToIso (InvertibleSheaf.relativeDifferentials_obj K C) ≪≫ eCan⟩
  rw [hmk]
  exact Scheme.satisfiesKodairaVanishing_of_curve hk (eulerDegree_pos_of_isAmple_curve K C)

/-- Uniform globally generated twist vanishing on any smooth proper integral curve `C` over `K`
with `K` integrally closed in `K(C)`. -/
theorem hasUniformTwistVanishing_of_smooth_curve (K : Type u) [Field K] (C : Scheme.{u})
    [C.Over (Spec (.of K))] [IsIntegral C] [IsProper (C ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))]
    (hk : let _ := Scheme.functionFieldBaseAlgebra K C; IsIntegrallyClosedIn K C.functionField) :
    Scheme.HasUniformTwistVanishing C :=
  (satisfiesKodairaVanishing_canonicalClass_of_smooth_curve K C hk).hasUniformTwistVanishing

/-- `[Nontrivial]` witness for `IsBlowupTower.exists_antiExceptional_isAmple` on `ℙ¹_ℚ`. -/
theorem exists_blowupTower_antiExceptional_isAmple_projectiveLine_rat :
    ∃ (X : Scheme.{0}) (_ : Nontrivial X) (f : X ⟶ X) (b : LineBundleClass X),
      IsBlowupTower 0 f ∧ b.IsAmple ∧
        ∃ (e : LineBundleClass X) (a₀ : ℕ), 1 ≤ a₀ ∧
          ∀ ⦃a : ℕ⦄, a₀ ≤ a → (e * (LineBundleClass.pullback f b) ^ a).IsAmple := by
  have _ : IsLocallyNoetherian (projectiveLine ℚ) :=
    LocallyOfFiniteType.isLocallyNoetherian (projectiveLine ℚ ↘ Spec (.of ℚ))
  let b : LineBundleClass (projectiveLine ℚ) :=
    LineBundleClass.mk
      ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)) 1,
        inferInstance⟩
  have hb : b.IsAmple := projectiveLine.isAmple_twistingSheaf_one ℚ
  have htower : IsBlowupTower 0 (𝟙 (projectiveLine ℚ)) := IsBlowupTower.id (projectiveLine ℚ)
  exact ⟨projectiveLine ℚ, inferInstance, 𝟙 (projectiveLine ℚ), b, htower, hb,
    IsBlowupTower.exists_antiExceptional_isAmple htower hb⟩

/-! #### Sharpness Counterexample 1: Degree `q = 0` Necessity -/

/-- **Degree-`0` sharpness on `Spec K`:** although `𝒪_{Spec K}` is ample on `Spec K`,
`H⁰(Spec K, ω_{Spec K} ⊗ 𝒪_{Spec K}) ≅ K` is not a subsingleton, so `1 ≤ q` cannot be
relaxed to `0 ≤ q`. -/
theorem not_subsingleton_cohomology_zero_canonical_mul_trivial_spec_field (K : Type u) [Field K] :
    let +zeta _ := smooth_spec_self K
    ¬ Subsingleton
      (Scheme.Modules.Cohomology
        (InvertibleSheaf.tensorProduct (canonicalSheaf K (Spec (.of K)))
          (InvertibleSheaf.trivial (Spec (.of K)))).obj 0) := by
  let _ := smooth_spec_self K
  have hmk : LineBundleClass.mk
      (InvertibleSheaf.tensorProduct (canonicalSheaf K (Spec (.of K)))
        (InvertibleSheaf.trivial (Spec (.of K)))) =
      LineBundleClass.mk (InvertibleSheaf.trivial (Spec (.of K))) := by
    rw [LineBundleClass.mk_tensorProduct, mk_canonicalSheaf, canonicalClass_spec_field K, one_mul]
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  intro _
  exact Scheme.not_subsingleton_cohomology_zero_trivial_spec_field K
    (Scheme.Modules.cohomologyBaseLinearEquivOfIso K e 0).symm.toEquiv.subsingleton

section ProjectiveLineSharpness

variable (K : Type u) [Field K]

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)

private lemma projectiveLine_picard_eq_of_deg_eq {x y : LineBundleClass (projectiveLine K)}
    (h : projectiveLine.picardDegreeEquiv K (Additive.ofMul x) =
      projectiveLine.picardDegreeEquiv K (Additive.ofMul y)) : x = y :=
  Additive.ofMul.injective ((projectiveLine.picardDegreeEquiv K).injective h)

private lemma projectiveLine_canonicalClass_mul_twistingSheaf (d : ℤ) :
    canonicalClass K (projectiveLine K) *
      LineBundleClass.mk ⟨Proj.twistingSheaf 𝒜 d, inferInstance⟩ =
      LineBundleClass.mk ⟨Proj.twistingSheaf 𝒜 (d - 2), inferInstance⟩ := by
  refine projectiveLine_picard_eq_of_deg_eq K ?_
  rw [canonicalClass_projectiveLine K, ofMul_mul, map_add,
    projectiveLine.picardDegreeEquiv_apply, projectiveLine.picardDegreeEquiv_apply,
    projectiveLine.picardDegreeEquiv_apply]
  simp only [toMul_ofMul, LineBundleClass.eulerDegree_mk,
    projectiveLine.eulerDegree_twistingSheaf]
  omega

/-- **Degree-`0` sharpness on `ℙ¹_K`:** for every `n : ℕ`, the sheaf `𝒪(n + 2)` is ample on
`ℙ¹_K`, yet `H⁰(ℙ¹_K, ω_{ℙ¹_K} ⊗ 𝒪(n + 2)) ≅ H⁰(ℙ¹_K, 𝒪(n))` is nonzero. -/
theorem not_subsingleton_cohomology_zero_canonical_mul_ample_projectiveLine (n : ℕ) :
    let A : InvertibleSheaf (projectiveLine K) :=
      ⟨Proj.twistingSheaf 𝒜 (n + 2 : ℤ), inferInstance⟩
    A.IsAmple ∧
      ¬ Subsingleton
        (Scheme.Modules.Cohomology
          (InvertibleSheaf.tensorProduct (canonicalSheaf K (projectiveLine K)) A).obj 0) := by
  intro A
  have hA : A.IsAmple := InvertibleSheaf.isAmple_iff.mpr
    (projectiveLine.isAmple_twistingSheaf_of_pos K (d := (n + 2 : ℤ)) (by omega))
  refine ⟨hA, fun _ ↦ ?_⟩
  have hmk : LineBundleClass.mk
      (InvertibleSheaf.tensorProduct (canonicalSheaf K (projectiveLine K)) A) =
      LineBundleClass.mk
        (⟨Proj.twistingSheaf 𝒜 (n : ℤ), inferInstance⟩ :
          InvertibleSheaf (projectiveLine K)) := by
    rw [LineBundleClass.mk_tensorProduct, mk_canonicalSheaf,
      projectiveLine_canonicalClass_mul_twistingSheaf K (n + 2 : ℤ),
      show (n + 2 : ℤ) - 2 = (n : ℤ) by omega]
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  exact projectiveLine.not_subsingleton_cohomology_zero_twistingSheaf_nat K n
    (Scheme.Modules.cohomologyBaseLinearEquivOfIso K e 0).symm.toEquiv.subsingleton

/-- **Degree-`0` uniform-vanishing sharpness on `ℙ¹_K`:** no threshold `n₀ : ℕ` makes
`H⁰(ℙ¹_K, L)` vanish for invertible sheaves `L` of class `[𝒪(1)] ^ n` (`n ≥ n₀`). -/
theorem not_exists_uniform_cohomology_zero_vanishing_projectiveLine :
    let a : LineBundleClass (projectiveLine K) :=
      LineBundleClass.mk ⟨Proj.twistingSheaf 𝒜 1, inferInstance⟩
    ¬ ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n →
      ∀ (L : InvertibleSheaf (projectiveLine K)), LineBundleClass.mk L = a ^ n →
        Subsingleton (Scheme.Modules.Cohomology L.obj 0) := by
  intro a
  rintro ⟨n₀, hn₀⟩
  let L : InvertibleSheaf (projectiveLine K) :=
    ⟨Proj.twistingSheaf 𝒜 (n₀ : ℤ), inferInstance⟩
  have hmk : LineBundleClass.mk L = a ^ n₀ := by
    refine projectiveLine_picard_eq_of_deg_eq K ?_
    have _ : ∀ y : CodimensionOnePoint (projectiveLine K),
        IsDiscreteValuationRing ((projectiveLine K).presheaf.stalk (y : projectiveLine K)) :=
      isDiscreteValuationRing_stalk_of_smooth (X := projectiveLine K) K
    have _ : Fact (∀ y : projectiveLine K, Order.coheight y ≤ 1) :=
      ⟨Scheme.IsCurveOver.coheight_le_one (k := K)⟩
    simp only [L, a, projectiveLine.picardDegreeEquiv_apply, toMul_ofMul, ← zpow_natCast,
      LineBundleClass.eulerDegree_zpow, LineBundleClass.eulerDegree_mk,
      projectiveLine.eulerDegree_twistingSheaf, mul_one]
  exact projectiveLine.not_subsingleton_cohomology_zero_twistingSheaf_nat K n₀
    (hn₀ le_rfl L hmk)

/-! #### Sharpness Counterexample 2: Ampleness and Canonical-Class Necessity on `ℙ¹_K` -/

/-- **Non-vanishing of `H¹(ℙ¹_K, ω_{ℙ¹_K})`:** the canonical sheaf `canonicalSheaf K (ℙ¹_K)`
has nonzero first cohomology. -/
theorem not_subsingleton_cohomology_one_canonicalSheaf_projectiveLine :
    ¬ Subsingleton (Scheme.Modules.Cohomology (canonicalSheaf K (projectiveLine K)).obj 1) := by
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp (canonicalClass_projectiveLine K)
  intro _
  exact projectiveLine.not_subsingleton_cohomology_one_twistingSheaf_neg_two K
    (Scheme.Modules.cohomologyBaseLinearEquivOfIso K e 1).symm.toEquiv.subsingleton

/-- **Ampleness necessity sharpness on `ℙ¹_K`:** the trivial invertible sheaf `𝒪_{ℙ¹_K}` is
globally generated (nef), yet `H¹(ℙ¹_K, ω_{ℙ¹_K} ⊗ 𝒪_{ℙ¹_K}) ≠ 0`, showing ampleness of `L`
in Kodaira vanishing cannot be weakened to global generation / nefness. -/
theorem not_subsingleton_cohomology_one_canonical_mul_trivial_projectiveLine :
    (InvertibleSheaf.trivial (projectiveLine K)).IsGloballyGenerated ∧
      ¬ (InvertibleSheaf.trivial (projectiveLine K)).IsAmple ∧
      ¬ Subsingleton
        (Scheme.Modules.Cohomology
          (InvertibleSheaf.tensorProduct (canonicalSheaf K (projectiveLine K))
            (InvertibleSheaf.trivial (projectiveLine K))).obj 1) := by
  refine ⟨InvertibleSheaf.isGloballyGenerated_trivial (projectiveLine K), ?_, fun _ ↦ ?_⟩
  · rw [InvertibleSheaf.isAmple_iff, LineBundleClass.mk_trivial]
    exact projectiveLine.not_isAmple_one K
  · have hmk : LineBundleClass.mk
        (InvertibleSheaf.tensorProduct (canonicalSheaf K (projectiveLine K))
          (InvertibleSheaf.trivial (projectiveLine K))) =
        LineBundleClass.mk (canonicalSheaf K (projectiveLine K)) := by
      rw [LineBundleClass.mk_tensorProduct, LineBundleClass.mk_trivial, mul_one]
    obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
    exact not_subsingleton_cohomology_one_canonicalSheaf_projectiveLine K
      (Scheme.Modules.cohomologyBaseLinearEquivOfIso K e 1).symm.toEquiv.subsingleton

/-- **Canonical-class sharpness on `ℙ¹_K`:** shifting `canonicalClass K (ℙ¹_K)` by
`[𝒪(1)]⁻¹` (to `[𝒪(-3)]`) violates `SatisfiesKodairaVanishing`. -/
theorem not_satisfiesKodairaVanishing_canonicalClass_mul_inv_one_projectiveLine :
    ¬ Scheme.SatisfiesKodairaVanishing (projectiveLine K)
      (canonicalClass K (projectiveLine K) *
        (LineBundleClass.mk ⟨Proj.twistingSheaf 𝒜 1, inferInstance⟩)⁻¹) := by
  have hshift : canonicalClass K (projectiveLine K) *
      (LineBundleClass.mk ⟨Proj.twistingSheaf 𝒜 1, inferInstance⟩)⁻¹ =
      LineBundleClass.mk ⟨Proj.twistingSheaf 𝒜 (-3), inferInstance⟩ := by
    refine projectiveLine_picard_eq_of_deg_eq K ?_
    rw [canonicalClass_projectiveLine K, ofMul_mul, map_add, ofMul_inv, map_neg,
      projectiveLine.picardDegreeEquiv_apply, projectiveLine.picardDegreeEquiv_apply,
      projectiveLine.picardDegreeEquiv_apply]
    simp only [toMul_ofMul, LineBundleClass.eulerDegree_mk,
      projectiveLine.eulerDegree_twistingSheaf]
    omega
  rw [hshift]
  exact projectiveLine.not_satisfiesKodairaVanishing_neg_three K

end ProjectiveLineSharpness

/-! #### Sharpness Counterexample 3: Properness Necessity on `𝔸²_ℚ \ {0}` -/

/-- **Properness necessity sharpness (`𝔸²_ℚ \ {0}`):** the punctured affine plane `𝔸²_ℚ \ {0}`
is nontrivial and carries an ample trivial class `1 ∈ Pic(X)`, yet fails
`SatisfiesKodairaVanishing` for *every* class `ω ∈ Pic(X)` and fails `HasUniformTwistVanishing`,
showing properness cannot be dropped from Kodaira vanishing. -/
theorem exists_not_satisfiesKodairaVanishing_puncturedPlane_rat :
    ∃ X : Scheme.{0}, Nontrivial X ∧ (1 : LineBundleClass X).IsAmple ∧
      (∀ ω : LineBundleClass X, ¬ Scheme.SatisfiesKodairaVanishing X ω) ∧
      ¬ Scheme.HasUniformTwistVanishing X := by
  obtain ⟨X, hnt, ha, hnot⟩ := Scheme.exists_not_hasUniformTwistVanishing_puncturedPlane_rat
  exact ⟨X, hnt, ha, fun ω hK ↦ hnot hK.hasUniformTwistVanishing, hnot⟩

end StandardAxiomsWitnesses

end PaperLib.AlgebraicGeometry

end
