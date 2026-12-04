module

public import PaperLib.AlgebraicGeometry.Divisor.Pullback.Cartier
public import PaperLib.AlgebraicGeometry.Divisor.Pullback.RatCartier
public import PaperLib.AlgebraicGeometry.Divisor.Pullback.RatWeil
public import PaperLib.AlgebraicGeometry.Divisor.WeilCartier.Comparison
public import PaperLib.AlgebraicGeometry.Divisor.WeilCartier.Localization
public import PaperLib.AlgebraicGeometry.MinimalModelProgram.LogPair.Divisors
public import PaperLib.AlgebraicGeometry.Divisor.VarietyDivisor.Varieties
public import PaperLib.AlgebraicGeometry.WeilDivisor.FinitePushforward
public import PaperLib.AlgebraicGeometry.WeilDivisor.QuadricCone
public import PaperLib.AlgebraicGeometry.WeilDivisor.RamifiedPullback

import PaperLib.AlgebraicGeometry.WeilDivisor.RegularPicard
import Mathlib.Algebra.Module.LocalizedModule.Int
import Mathlib.GroupTheory.OrderOfElement
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.LinearEquivalence

/-!
# $\mathbb{Q}$-Cartier Divisors, Cartier Index, Push-Pull Calculus, and $\mathbb{Q}$-Factoriality

Develops unconditional scheme-theoretic $\mathbb{Q}$-Cartier and $\mathbb{Q}$-factoriality theory,
$\mathbb{Q}$- and $\mathbb{R}$-divisor push-pull calculus, and a singular $\mathbb{Q}$-factorial
variety example under standard Lean axioms:

1. **$\mathbb{Q}$-Cartier characterization and Cartier index**: clearing-denominator criteria for
   `SchemeRatWeilDivisor.IsQCartier`, `cartierIndex` via `Nat.find` (default `0`), additive order
   in $\mathrm{Div}(X)/\mathrm{Div}_{\mathrm{lp}}(X)$, divisibility, linear-equivalence
   invariance, and the $\mathrm{lcm}$ bound.
2. **$\mathbb{Q}$-Cartier pullback, $\mathbb{Q}$/$\mathbb{R}$-pushforward, and projection
   formula**: dominant `pullbackQCartier`, compatibility with `pullbackRCartier` and flat
   `ramifiedPullback`, preservation of $\mathbb{Q}$/$\mathbb{R}$-linear equivalence,
   `pushforwardRat`/`pushforwardReal`, and the finite flat projection formula
   $f_* f^* D = \deg(f) \cdot D$.
3. **$\mathbb{Q}$-factoriality characterizations and functoriality**: characterizations via
   `cartierIndex`, torsion of $\mathrm{Cl}(X)/\mathrm{CaCl}(X)$ and
   $\mathrm{Cl}(X)/\mathrm{Pic}(X)$, regular/smooth $\mathbb{Q}$-factoriality
   (Auslander–Buchsbaum), linear pullbacks
   `pullbackRatOfIsQFactorial`/`pullbackRealOfIsQFactorial`, and open-subscheme permanence.
4. **Singular $\mathbb{Q}$-factorial variety**: the normal $\mathbb{Q}$-factorial
   affine quadric cone over any field of characteristic $\neq 2$ whose ruling divisor is
   non-Cartier with exact Cartier index `2`.

## Main definitions

* `PaperLib.AlgebraicGeometry.WeilQCartier.cartierIndex`, `pullbackQCartier`,
  `ramifiedPullbackRat`, `ramifiedPullbackReal`, `pushforwardRat`, `pushforwardReal`,
  `pullbackRatOfIsQFactorial`, and `pullbackRealOfIsQFactorial`.

## Main results

* `PaperLib.AlgebraicGeometry.WeilQCartier.isQCartier_iff_exists_pos_nsmul_cartier`,
  `cartierIndex_eq_addOrderOf`, and `cartierIndex_eq_one_iff`.
* `PaperLib.AlgebraicGeometry.WeilQCartier.isQFactorial_quadricConeScheme` and
  `cartierIndex_rulingDivisor`.

## References

* R. Lazarsfeld, *Positivity in Algebraic Geometry I*, Springer, 2004,
  doi:10.1007/978-3-642-18808-4.
* W. Fulton, *Intersection Theory*, Springer, 1998, doi:10.1007/978-1-4612-1700-8.
* J. Kollár and S. Mori, *Birational Geometry of Algebraic Varieties*, Cambridge University Press,
  1998, doi:10.1017/cbo9780511662560.
* M. Reid, *Young person's guide to canonical singularities*, Proc. Sympos. Pure Math. **46**
  (1987), 345–414, doi:10.1090/pspum/046.1/927963.
* F. Sakai, *Weil divisors on normal surfaces*, Duke Math. J. **51** (1984), no. 4, 877–887,
  doi:10.1215/s0012-7094-84-05138-x.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite Order TopologicalSpace
open TauCeti.AlgebraicGeometry
open scoped TensorProduct Polynomial nonZeroDivisors

namespace PaperLib.AlgebraicGeometry.WeilQCartier

universe u

noncomputable section

/-! ### Section 1: $\mathbb{Q}$-Cartier Characterization and Cartier Index -/

section QCartierCharacterization

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]

/-- A $\mathbb{Q}$-Weil divisor $D$ is $\mathbb{Q}$-Cartier iff a positive integer multiple of $D$
comes from an integral Cartier divisor. -/
theorem isQCartier_iff_exists_pos_nsmul_cartier (D : SchemeRatWeilDivisor X) :
    SchemeRatWeilDivisor.IsQCartier D ↔
      ∃ (m : ℕ), 0 < m ∧ ∃ E : Scheme.CartierDivisor X,
        (m : ℚ) • D = WeilDivisor.toRatWeilDivisor E.toWeilDivisor := by
  constructor
  · rintro ⟨C, rfl⟩
    obtain ⟨s, E₀, hsE⟩ := IsLocalizedModule.exists_integer_multiple (ℤ⁰)
      (TensorProduct.mk ℤ ℚ (Scheme.CartierDivisor X) 1) C
    have hs0 : (s : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s.2
    refine ⟨(s : ℤ).natAbs, Int.natAbs_pos.mpr hs0, ?_⟩
    rcases le_or_gt 0 (s : ℤ) with hs | hs
    · exact ⟨E₀, by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hs, Int.cast_smul_eq_zsmul ℚ, ← map_zsmul,
          ← hsE, TensorProduct.mk_apply, Scheme.RatCartierDivisor.toSchemeRatWeilDivisor_tmul,
          one_smul]⟩
    · refine ⟨-E₀, ?_⟩
      have hnat : ((s : ℤ).natAbs : ℤ) = -(s : ℤ) := by omega
      have hneg : (-(s : ℤ)) • C = (1 : ℚ) ⊗ₜ[ℤ] (-E₀) := by
        rw [neg_smul, ← hsE, TensorProduct.mk_apply, TensorProduct.tmul_neg]
      rw [← Int.cast_natCast, hnat, Int.cast_smul_eq_zsmul ℚ, ← map_zsmul, hneg,
        Scheme.RatCartierDivisor.toSchemeRatWeilDivisor_tmul, one_smul]
  · rintro ⟨m, hm, E, hE⟩
    exact ⟨(m : ℚ)⁻¹ ⊗ₜ[ℤ] E, by
      rw [Scheme.RatCartierDivisor.toSchemeRatWeilDivisor_tmul, ← hE,
        inv_smul_smul₀ (Nat.cast_ne_zero.mpr hm.ne')]⟩

/-- On a normal Noetherian integral scheme, an integral Weil divisor $D$ is $\mathbb{Q}$-Cartier
iff some positive integer multiple $m \cdot D$ is locally principal. -/
theorem isQCartier_toRatWeilDivisor_iff [IsNormalScheme X] (D : SchemeWeilDivisor X) :
    SchemeRatWeilDivisor.IsQCartier (WeilDivisor.toRatWeilDivisor D) ↔
      ∃ m : ℕ, 0 < m ∧ SchemeWeilDivisor.IsLocallyPrincipal (m • D) := by
  rw [isQCartier_iff_exists_pos_nsmul_cartier]
  refine exists_congr fun m ↦ and_congr_right fun _ ↦ ?_
  rw [Nat.cast_smul_eq_nsmul, ← map_nsmul]
  exact ⟨fun ⟨E, hE⟩ ↦ WeilDivisor.toRatWeilDivisor_injective hE ▸
      Scheme.CartierDivisor.isLocallyPrincipal_toWeilDivisor E,
    fun hlp ↦ ⟨hlp.cartierDivisorOfIsNormalScheme,
      by rw [SchemeWeilDivisor.toWeilDivisor_cartierDivisorOfIsNormalScheme]⟩⟩

/-- Every $\mathbb{Q}$-Weil divisor in `SchemeRatWeilDivisor.principalSpan` is
$\mathbb{Q}$-Cartier. -/
theorem isQCartier_of_mem_principalSpan {D : SchemeRatWeilDivisor X}
    (hD : D ∈ SchemeRatWeilDivisor.principalSpan (X := X)) :
    SchemeRatWeilDivisor.IsQCartier D := by
  refine Submodule.span_induction (p := fun z _ ↦ SchemeRatWeilDivisor.IsQCartier z)
    ?_ SchemeRatWeilDivisor.isQCartier_zero (fun _ _ _ _ hx hy ↦ hx.add hy)
    (fun q _ _ hx ↦ hx.smul q) hD
  rintro _ ⟨g, rfl⟩
  change SchemeRatWeilDivisor.IsQCartier (WeilDivisor.toRatWeilDivisor
    ((WeilDivisor.OrderSystem.ofScheme X).principalDivisor g))
  rw [← Scheme.CartierDivisor.toWeilDivisor_principalCartierDivisor g]
  exact SchemeRatWeilDivisor.isQCartier_toRatWeilDivisor_toWeilDivisor _

/-- $\mathbb{Q}$-linearly equivalent $\mathbb{Q}$-Weil divisors are $\mathbb{Q}$-Cartier
simultaneously. -/
theorem isQCartier_iff_of_isQLinearEquiv {D₁ D₂ : SchemeRatWeilDivisor X}
    (h : SchemeRatWeilDivisor.IsQLinearEquiv D₁ D₂) :
    SchemeRatWeilDivisor.IsQCartier D₁ ↔ SchemeRatWeilDivisor.IsQCartier D₂ :=
  ⟨fun h₁ ↦ sub_sub_cancel D₁ D₂ ▸ Submodule.sub_mem _ h₁ (isQCartier_of_mem_principalSpan h),
   fun h₂ ↦ sub_add_cancel D₁ D₂ ▸ (isQCartier_of_mem_principalSpan h).add h₂⟩

end QCartierCharacterization

section CartierIndex

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

/-- The **Cartier index** of a Weil divisor $D$: the least positive integer $m$ with $m \cdot D$
locally principal, defaulting to `0` when no positive multiple is locally principal. -/
def cartierIndex (D : SchemeWeilDivisor X) : ℕ :=
  @dite ℕ (∃ m : ℕ, 0 < m ∧ SchemeWeilDivisor.IsLocallyPrincipal (m • D))
    (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (fun _ ↦ Classical.propDecidable _) h) (fun _ ↦ 0)

/-- Definitional unfolding of `cartierIndex`. -/
theorem cartierIndex_def (D : SchemeWeilDivisor X) :
    cartierIndex D =
      @dite ℕ (∃ m : ℕ, 0 < m ∧ SchemeWeilDivisor.IsLocallyPrincipal (m • D))
        (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (fun _ ↦ Classical.propDecidable _) h) (fun _ ↦ 0) := by rfl

/-- `cartierIndex D` is strictly positive iff some positive multiple of `D` is locally principal. -/
theorem cartierIndex_pos_iff (D : SchemeWeilDivisor X) :
    0 < cartierIndex D ↔ ∃ m : ℕ, 0 < m ∧ SchemeWeilDivisor.IsLocallyPrincipal (m • D) := by
  rw [cartierIndex_def]
  by_cases h : ∃ m : ℕ, 0 < m ∧ SchemeWeilDivisor.IsLocallyPrincipal (m • D)
  · rw [dite_eq_left h]
    exact ⟨fun _ ↦ h, fun _ ↦ (@Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) h).1⟩
  · rw [dite_eq_right h]; exact ⟨fun h0 ↦ (lt_irrefl 0 h0).elim, fun h' ↦ (h h').elim⟩

/-- `cartierIndex D = 0` iff no positive multiple of `D` is locally principal. -/
theorem cartierIndex_eq_zero_iff (D : SchemeWeilDivisor X) :
    cartierIndex D = 0 ↔ ∀ m : ℕ, 0 < m → ¬ SchemeWeilDivisor.IsLocallyPrincipal (m • D) := by
  rw [← not_iff_not, ← ne_eq, ← Nat.pos_iff_ne_zero, cartierIndex_pos_iff]; push Not; rfl

/-- Multiplying `D` by `cartierIndex D` always yields a locally principal Weil divisor. -/
theorem isLocallyPrincipal_cartierIndex_nsmul (D : SchemeWeilDivisor X) :
    SchemeWeilDivisor.IsLocallyPrincipal (cartierIndex D • D) := by
  rw [cartierIndex_def]
  by_cases h : ∃ m : ℕ, 0 < m ∧ SchemeWeilDivisor.IsLocallyPrincipal (m • D)
  · rw [dite_eq_left h]; exact (@Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) h).2
  · rw [dite_eq_right h]; simp

/-- `cartierIndex D` equals the additive order of `D` in
$\mathrm{Div}(X) / \mathrm{Div}_{\mathrm{lp}}(X)$. -/
theorem cartierIndex_eq_addOrderOf (D : SchemeWeilDivisor X) :
    cartierIndex D =
      addOrderOf (QuotientAddGroup.mk' (SchemeWeilDivisor.locallyPrincipalSubgroup X) D) := by
  let S := SchemeWeilDivisor.locallyPrincipalSubgroup X
  let q := QuotientAddGroup.mk' S
  have hmem : ∀ m : ℕ, m • q D = 0 ↔ SchemeWeilDivisor.IsLocallyPrincipal (m • D) := fun m ↦ by
    rw [← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff (N := S) (m • D)).trans
      SchemeWeilDivisor.mem_locallyPrincipalSubgroup
  by_cases h : ∃ m : ℕ, 0 < m ∧ SchemeWeilDivisor.IsLocallyPrincipal (m • D)
  · have hfin : IsOfFinAddOrder (q D) := isOfFinAddOrder_iff_nsmul_eq_zero.mpr <|
      let ⟨m, hm, hml⟩ := h; ⟨m, hm, (hmem m).mpr hml⟩
    have hle₁ : addOrderOf (q D) ≤ cartierIndex D :=
      Nat.le_of_dvd ((cartierIndex_pos_iff D).mpr h) <|
        addOrderOf_dvd_of_nsmul_eq_zero ((hmem _).mpr (isLocallyPrincipal_cartierIndex_nsmul D))
    have hle₂ : cartierIndex D ≤ addOrderOf (q D) := by
      rw [cartierIndex_def, dite_eq_left h]
      exact @Nat.find_min' _ (fun _ ↦ Classical.propDecidable _) h _
        ⟨hfin.addOrderOf_pos, (hmem _).mp (addOrderOf_nsmul_eq_zero (q D))⟩
    exact le_antisymm hle₂ hle₁
  · have hinf : ¬ IsOfFinAddOrder (q D) := fun hfin ↦
      let ⟨m, hm, hmq⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin; h ⟨m, hm, (hmem m).mp hmq⟩
    rw [cartierIndex_def, dite_eq_right h, addOrderOf_eq_zero hinf]

/-- If `m • D` is locally principal, then `cartierIndex D` divides `m`. -/
theorem cartierIndex_dvd_of_isLocallyPrincipal {D : SchemeWeilDivisor X} {m : ℕ}
    (hm : SchemeWeilDivisor.IsLocallyPrincipal (m • D)) : cartierIndex D ∣ m := by
  rw [cartierIndex_eq_addOrderOf]
  refine addOrderOf_dvd_of_nsmul_eq_zero ?_
  rw [← map_nsmul]
  exact (QuotientAddGroup.eq_zero_iff (N := SchemeWeilDivisor.locallyPrincipalSubgroup X)
    (m • D)).mpr (SchemeWeilDivisor.mem_locallyPrincipalSubgroup.mpr hm)

/-- A natural number `m` is a multiple of `cartierIndex D` iff `m • D` is locally principal. -/
@[grind =]
theorem cartierIndex_dvd_iff {D : SchemeWeilDivisor X} {m : ℕ} :
    cartierIndex D ∣ m ↔ SchemeWeilDivisor.IsLocallyPrincipal (m • D) := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, cartierIndex_dvd_of_isLocallyPrincipal⟩
  rw [hk, mul_nsmul]
  exact SchemeWeilDivisor.mem_locallyPrincipalSubgroup.mp
    ((SchemeWeilDivisor.locallyPrincipalSubgroup X).nsmul_mem
      (SchemeWeilDivisor.mem_locallyPrincipalSubgroup.mpr
        (isLocallyPrincipal_cartierIndex_nsmul D)) k)

/-- `cartierIndex D = 1` iff `D` is locally principal. -/
@[grind =]
theorem cartierIndex_eq_one_iff (D : SchemeWeilDivisor X) :
    cartierIndex D = 1 ↔ SchemeWeilDivisor.IsLocallyPrincipal D :=
  ⟨fun h1 ↦ by simpa only [h1, one_nsmul] using isLocallyPrincipal_cartierIndex_nsmul D,
   fun hD ↦ Nat.dvd_one.mp (cartierIndex_dvd_of_isLocallyPrincipal (m := 1) (by simpa using hD))⟩

/-- The zero Weil divisor has Cartier index `1`. -/
@[simp, grind =]
theorem cartierIndex_zero : cartierIndex (0 : SchemeWeilDivisor X) = 1 :=
  (cartierIndex_eq_one_iff 0).mpr SchemeWeilDivisor.isLocallyPrincipal_zero

/-- Negation preserves the Cartier index of a Weil divisor. -/
@[simp, grind =]
theorem cartierIndex_neg (D : SchemeWeilDivisor X) : cartierIndex (-D) = cartierIndex D := by
  rw [cartierIndex_eq_addOrderOf, cartierIndex_eq_addOrderOf, map_neg, addOrderOf_neg]

/-- The Cartier index of a sum divides the $\mathrm{lcm}$ of the summands' Cartier indices. -/
theorem cartierIndex_add_dvd_lcm (D₁ D₂ : SchemeWeilDivisor X) :
    cartierIndex (D₁ + D₂) ∣ Nat.lcm (cartierIndex D₁) (cartierIndex D₂) :=
  cartierIndex_dvd_of_isLocallyPrincipal <| by
    rw [smul_add]
    exact (cartierIndex_dvd_iff.mp (Nat.dvd_lcm_left _ _)).add
      (cartierIndex_dvd_iff.mp (Nat.dvd_lcm_right _ _))

end CartierIndex

section NoetherianCartierIndex

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]

/-- Every principal Weil divisor has Cartier index `1`. -/
@[simp, grind =]
theorem cartierIndex_principalDivisor (g : Additive X.functionFieldˣ) :
    cartierIndex ((WeilDivisor.OrderSystem.ofScheme X).principalDivisor g) = 1 :=
  (cartierIndex_eq_one_iff _).mpr (SchemeWeilDivisor.isLocallyPrincipal_principalDivisor g)

/-- Linearly equivalent Weil divisors have equal Cartier indices. -/
theorem cartierIndex_of_linearlyEquivalent {D E : SchemeWeilDivisor X}
    (hDE : (WeilDivisor.OrderSystem.ofScheme X).LinearlyEquivalent D E) :
    cartierIndex D = cartierIndex E := by
  have hiff : ∀ m : ℕ, SchemeWeilDivisor.IsLocallyPrincipal (m • D) ↔
      SchemeWeilDivisor.IsLocallyPrincipal (m • E) := fun m ↦
    WeilDivisor.OrderSystem.LinearlyEquivalent.isLocallyPrincipal_iff <| by
      rw [← (WeilDivisor.OrderSystem.ofScheme X).divisorClass_eq_iff, map_nsmul, map_nsmul,
        ((WeilDivisor.OrderSystem.ofScheme X).divisorClass_eq_iff).mpr hDE]
  exact Nat.dvd_antisymm
    (cartierIndex_dvd_of_isLocallyPrincipal
      ((hiff _).mpr (isLocallyPrincipal_cartierIndex_nsmul E)))
    (cartierIndex_dvd_of_isLocallyPrincipal
      ((hiff _).mp (isLocallyPrincipal_cartierIndex_nsmul D)))

/-- Every integral Cartier divisor defines a Weil divisor of Cartier index `1`. -/
@[simp, grind =]
theorem cartierIndex_toWeilDivisor (E : Scheme.CartierDivisor X) :
    cartierIndex E.toWeilDivisor = 1 :=
  (cartierIndex_eq_one_iff _).mpr (Scheme.CartierDivisor.isLocallyPrincipal_toWeilDivisor E)

/-- On a normal Noetherian integral scheme, `0 < cartierIndex D` iff `D` is $\mathbb{Q}$-Cartier. -/
theorem cartierIndex_pos_iff_isQCartier [IsNormalScheme X] (D : SchemeWeilDivisor X) :
    0 < cartierIndex D ↔ SchemeRatWeilDivisor.IsQCartier (WeilDivisor.toRatWeilDivisor D) :=
  (cartierIndex_pos_iff D).trans (isQCartier_toRatWeilDivisor_iff D).symm

/-- On a normal Noetherian integral scheme, `cartierIndex D = 0` iff `D` is not
$\mathbb{Q}$-Cartier. -/
theorem cartierIndex_eq_zero_iff_not_isQCartier [IsNormalScheme X] (D : SchemeWeilDivisor X) :
    cartierIndex D = 0 ↔ ¬ SchemeRatWeilDivisor.IsQCartier (WeilDivisor.toRatWeilDivisor D) := by
  rw [← not_iff_not, ← ne_eq, ← Nat.pos_iff_ne_zero, not_not]
  exact cartierIndex_pos_iff_isQCartier D

end NoetherianCartierIndex

/-! ### Section 2: Pullback, Pushforward, and Projection Formula -/

private lemma toRealWeilDivisor_single {X : Scheme.{u}} (x : CodimensionOnePoint X) (n : ℤ) :
    WeilDivisor.toRealWeilDivisor (Finsupp.single x n) = Finsupp.single x (n : ℝ) := by
  rw [WeilDivisor.toRealWeilDivisor_def, AddMonoidHom.comp_apply,
    WeilDivisor.toRatWeilDivisor_single, LinearMap.toAddMonoidHom_coe,
    RatWeilDivisor.toRealWeilDivisor_single, Rat.cast_intCast]

private lemma toRealWeilDivisor_ofPoint {X : Scheme.{u}} (x : CodimensionOnePoint X) :
    WeilDivisor.toRealWeilDivisor (WeilDivisor.ofPoint x) = Finsupp.single x (1 : ℝ) := by
  rw [WeilDivisor.toRealWeilDivisor_def, AddMonoidHom.comp_apply,
    WeilDivisor.toRatWeilDivisor_ofPoint, LinearMap.toAddMonoidHom_coe,
    RatWeilDivisor.toRealWeilDivisor_single, Rat.cast_one]

section PullbackQCartier

variable {X Y Z : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [IsIntegral Y] [IsNoetherian Y]
  {D D₁ D₂ : SchemeRatWeilDivisor X}

/-- Dominant pullback of a $\mathbb{Q}$-Cartier divisor along $f : Y \to X$. -/
def pullbackQCartier (f : Y ⟶ X) [IsDominant f] (D : SchemeRatWeilDivisor X)
    (hD : SchemeRatWeilDivisor.IsQCartier D) : SchemeRatWeilDivisor Y :=
  Scheme.RatCartierDivisor.toSchemeRatWeilDivisor (Scheme.RatCartierDivisor.pullback f hD.choose)

/-- Definitional unfolding of `pullbackQCartier`. -/
theorem pullbackQCartier_def (f : Y ⟶ X) [IsDominant f] (D : SchemeRatWeilDivisor X)
    (hD : SchemeRatWeilDivisor.IsQCartier D) :
    pullbackQCartier f D hD =
      Scheme.RatCartierDivisor.toSchemeRatWeilDivisor
        (Scheme.RatCartierDivisor.pullback f hD.choose) := by rfl

/-- The dominant pullback of a $\mathbb{Q}$-Cartier divisor is $\mathbb{Q}$-Cartier. -/
theorem isQCartier_pullbackQCartier (f : Y ⟶ X) [IsDominant f] (D : SchemeRatWeilDivisor X)
    (hD : SchemeRatWeilDivisor.IsQCartier D) :
    SchemeRatWeilDivisor.IsQCartier (pullbackQCartier f D hD) := ⟨_, rfl⟩

/-- On a normal scheme, `pullbackQCartier` is independent of the chosen representative. -/
theorem pullbackQCartier_eq_of_eq [IsNormalScheme X] (f : Y ⟶ X) [IsDominant f]
    (hD : SchemeRatWeilDivisor.IsQCartier D) {C : Scheme.RatCartierDivisor X}
    (hC : Scheme.RatCartierDivisor.toSchemeRatWeilDivisor C = D) :
    pullbackQCartier f D hD =
      Scheme.RatCartierDivisor.toSchemeRatWeilDivisor (Scheme.RatCartierDivisor.pullback f C) := by
  rw [pullbackQCartier_def,
    Scheme.RatCartierDivisor.toSchemeRatWeilDivisor_injective (hD.choose_spec.trans hC.symm)]

/-- Pulling back a $\mathbb{Q}$-Cartier divisor along the identity morphism is the identity. -/
@[simp, grind =]
theorem pullbackQCartier_id (D : SchemeRatWeilDivisor X)
    (hD : SchemeRatWeilDivisor.IsQCartier D) : pullbackQCartier (𝟙 X) D hD = D := by
  rw [pullbackQCartier_def, Scheme.RatCartierDivisor.pullback_id, LinearMap.id_apply,
    hD.choose_spec]

/-- Contravariant functoriality of `pullbackQCartier` along composable dominant morphisms. -/
theorem pullbackQCartier_comp [IsNormalScheme Y] [IsIntegral Z] [IsNoetherian Z]
    (g : Z ⟶ Y) (f : Y ⟶ X) [IsDominant g] [IsDominant f] (D : SchemeRatWeilDivisor X)
    (hD : SchemeRatWeilDivisor.IsQCartier D) :
    pullbackQCartier (g ≫ f) D hD =
      pullbackQCartier g (pullbackQCartier f D hD) (isQCartier_pullbackQCartier f D hD) := by
  rw [pullbackQCartier_eq_of_eq g (isQCartier_pullbackQCartier f D hD)
    (C := Scheme.RatCartierDivisor.pullback f hD.choose) rfl, pullbackQCartier_def,
    Scheme.RatCartierDivisor.pullback_comp, LinearMap.comp_apply]

/-- Pulling back the zero $\mathbb{Q}$-Cartier divisor yields `0`. -/
@[simp, grind =]
theorem pullbackQCartier_zero [IsNormalScheme X] (f : Y ⟶ X) [IsDominant f] :
    pullbackQCartier f 0 SchemeRatWeilDivisor.isQCartier_zero = 0 := by
  rw [pullbackQCartier_eq_of_eq f SchemeRatWeilDivisor.isQCartier_zero (C := 0) (map_zero _),
    map_zero, map_zero]

/-- Dominant $\mathbb{Q}$-Cartier pullback is additive on normal schemes. -/
theorem pullbackQCartier_add [IsNormalScheme X] (f : Y ⟶ X) [IsDominant f]
    (h₁ : SchemeRatWeilDivisor.IsQCartier D₁) (h₂ : SchemeRatWeilDivisor.IsQCartier D₂) :
    pullbackQCartier f (D₁ + D₂) (h₁.add h₂) =
      pullbackQCartier f D₁ h₁ + pullbackQCartier f D₂ h₂ := by
  rw [pullbackQCartier_eq_of_eq f (h₁.add h₂) (C := h₁.choose + h₂.choose)
    (by rw [map_add, h₁.choose_spec, h₂.choose_spec]), map_add, map_add]; rfl

/-- Dominant $\mathbb{Q}$-Cartier pullback preserves negation on normal schemes. -/
theorem pullbackQCartier_neg [IsNormalScheme X] (f : Y ⟶ X) [IsDominant f]
    (hD : SchemeRatWeilDivisor.IsQCartier D) :
    pullbackQCartier f (-D) hD.neg = -pullbackQCartier f D hD := by
  rw [pullbackQCartier_eq_of_eq f hD.neg (C := -hD.choose) (by rw [map_neg, hD.choose_spec]),
    map_neg, map_neg]; rfl

/-- Dominant $\mathbb{Q}$-Cartier pullback preserves rational scalar multiplication. -/
theorem pullbackQCartier_smul [IsNormalScheme X] (f : Y ⟶ X) [IsDominant f] (q : ℚ)
    (hD : SchemeRatWeilDivisor.IsQCartier D) :
    pullbackQCartier f (q • D) (hD.smul q) = q • pullbackQCartier f D hD := by
  rw [pullbackQCartier_eq_of_eq f (hD.smul q) (C := q • hD.choose)
    (by rw [map_smul, hD.choose_spec]), map_smul, map_smul]; rfl

/-- On an integral Cartier divisor $E$, `pullbackQCartier f` recovers the Cartier pullback. -/
@[simp, grind =]
theorem pullbackQCartier_toRatWeilDivisor_toWeilDivisor [IsNormalScheme X] (f : Y ⟶ X)
    [IsDominant f] (E : Scheme.CartierDivisor X) :
    pullbackQCartier f (WeilDivisor.toRatWeilDivisor E.toWeilDivisor)
        (SchemeRatWeilDivisor.isQCartier_toRatWeilDivisor_toWeilDivisor E) =
      WeilDivisor.toRatWeilDivisor (Scheme.CartierDivisor.pullback f E).toWeilDivisor := by
  rw [pullbackQCartier_eq_of_eq f _ (C := (1 : ℚ) ⊗ₜ[ℤ] E) (by simp),
    Scheme.RatCartierDivisor.pullback_tmul,
    Scheme.RatCartierDivisor.toSchemeRatWeilDivisor_tmul, one_smul]

omit [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y] in
private lemma toRealCartierDivisor_pullback (f : Y ⟶ X) [IsDominant f]
    (C : Scheme.RatCartierDivisor X) :
    Scheme.RatCartierDivisor.toRealCartierDivisor (Scheme.RatCartierDivisor.pullback f C) =
      Scheme.RealCartierDivisor.pullback f (Scheme.RatCartierDivisor.toRealCartierDivisor C) := by
  induction C using TensorProduct.inductionOn with
  | tmul q E => simp
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]

/-- Scalar extension $\mathbb{Q} \to \mathbb{R}$ intertwines `pullbackQCartier` and
`SchemeRealWeilDivisor.pullbackRCartier`. -/
theorem toReal_pullbackQCartier [IsNormalScheme X] (f : Y ⟶ X) [IsDominant f]
    (D : SchemeRatWeilDivisor X) (hD : SchemeRatWeilDivisor.IsQCartier D) :
    RatWeilDivisor.toRealWeilDivisor (pullbackQCartier f D hD) =
      SchemeRealWeilDivisor.pullbackRCartier f
        (RatWeilDivisor.toRealWeilDivisor D) hD.toReal_isRCartier := by
  rw [pullbackQCartier_def,
    ← Scheme.RealCartierDivisor.toSchemeRealWeilDivisor_toRealCartierDivisor,
    toRealCartierDivisor_pullback]
  exact (SchemeRealWeilDivisor.pullbackRCartier_eq_of_eq f hD.toReal_isRCartier
    (C := Scheme.RatCartierDivisor.toRealCartierDivisor hD.choose)
    (by rw [Scheme.RealCartierDivisor.toSchemeRealWeilDivisor_toRealCartierDivisor,
      hD.choose_spec])).symm

/-- Dominant pullback preserves $\mathbb{Q}$-linear equivalence of $\mathbb{Q}$-Cartier divisors. -/
theorem isQLinearEquiv_pullbackQCartier [IsNormalScheme X] (f : Y ⟶ X) [IsDominant f]
    (h₁ : SchemeRatWeilDivisor.IsQCartier D₁) (h₂ : SchemeRatWeilDivisor.IsQCartier D₂)
    (heq : SchemeRatWeilDivisor.IsQLinearEquiv D₁ D₂) :
    SchemeRatWeilDivisor.IsQLinearEquiv (pullbackQCartier f D₁ h₁) (pullbackQCartier f D₂ h₂) := by
  have hmem : ∀ E ∈ SchemeRatWeilDivisor.principalSpan (X := X),
      ∀ hE : SchemeRatWeilDivisor.IsQCartier E,
        pullbackQCartier f E hE ∈ SchemeRatWeilDivisor.principalSpan (X := Y) := by
    intro E hEs
    refine Submodule.span_induction
      (p := fun z _ ↦ ∀ hz, pullbackQCartier f z hz ∈ SchemeRatWeilDivisor.principalSpan (X := Y))
      ?_ (fun hz ↦ by
        rw [show pullbackQCartier f 0 hz = pullbackQCartier f 0
          SchemeRatWeilDivisor.isQCartier_zero from rfl, pullbackQCartier_zero]
        exact Submodule.zero_mem _)
      (fun u v hu hv ihu ihv huv ↦ by
        have hu' := isQCartier_of_mem_principalSpan hu
        have hv' := isQCartier_of_mem_principalSpan hv
        rw [show pullbackQCartier f (u + v) huv = pullbackQCartier f (u + v) (hu'.add hv') from rfl,
          pullbackQCartier_add f hu' hv']
        exact Submodule.add_mem _ (ihu hu') (ihv hv'))
      (fun q u hu ihu hqu ↦ by
        have hu' := isQCartier_of_mem_principalSpan hu
        rw [show pullbackQCartier f (q • u) hqu = pullbackQCartier f (q • u) (hu'.smul q) from rfl,
          pullbackQCartier_smul f q hu']
        exact Submodule.smul_mem _ q (ihu hu')) hEs
    rintro _ ⟨g, rfl⟩ hz
    let gY : Additive Y.functionFieldˣ :=
      Additive.ofMul (Units.map f.functionFieldMap.hom.toMonoidHom (Additive.toMul g))
    have hgY : Additive.toMul gY =
        Units.map f.functionFieldMap.hom.toMonoidHom (Additive.toMul g) := rfl
    rw [pullbackQCartier_eq_of_eq f hz
      (C := (1 : ℚ) ⊗ₜ[ℤ] Scheme.principalCartierDivisor X (Additive.toMul g))
      (by rw [Scheme.RatCartierDivisor.toSchemeRatWeilDivisor_tmul, one_smul,
        Scheme.CartierDivisor.toWeilDivisor_principalCartierDivisor]),
      Scheme.RatCartierDivisor.pullback_tmul,
      Scheme.CartierDivisor.pullback_principalCartierDivisor,
      ← hgY, Scheme.RatCartierDivisor.toSchemeRatWeilDivisor_tmul, one_smul,
      Scheme.CartierDivisor.toWeilDivisor_principalCartierDivisor gY]
    exact Submodule.subset_span ⟨gY, rfl⟩
  have hsubQ : SchemeRatWeilDivisor.IsQCartier (D₁ - D₂) := sub_eq_add_neg D₁ D₂ ▸ h₁.add h₂.neg
  rw [SchemeRatWeilDivisor.isQLinearEquiv_iff]
  have hsub : pullbackQCartier f D₁ h₁ - pullbackQCartier f D₂ h₂ =
      pullbackQCartier f (D₁ - D₂) hsubQ := by
    rw [sub_eq_add_neg, ← pullbackQCartier_neg f h₂, ← pullbackQCartier_add f h₁ h₂.neg]
    congr 1; exact (sub_eq_add_neg D₁ D₂).symm
  rw [hsub]; exact hmem _ heq hsubQ

/-- Dominant pullback preserves $\mathbb{R}$-linear equivalence of $\mathbb{R}$-Cartier divisors. -/
theorem isRLinearEquiv_pullbackRCartier [IsNormalScheme X] (f : Y ⟶ X) [IsDominant f]
    {E₁ E₂ : SchemeRealWeilDivisor X}
    (h₁ : SchemeRealWeilDivisor.IsRCartier E₁) (h₂ : SchemeRealWeilDivisor.IsRCartier E₂)
    (heq : SchemeRealWeilDivisor.IsRLinearEquiv E₁ E₂) :
    SchemeRealWeilDivisor.IsRLinearEquiv
      (SchemeRealWeilDivisor.pullbackRCartier f E₁ h₁)
      (SchemeRealWeilDivisor.pullbackRCartier f E₂ h₂) := by
  have hmem : ∀ E ∈ SchemeRealWeilDivisor.principalSpan (X := X),
      ∀ hE : SchemeRealWeilDivisor.IsRCartier E,
        SchemeRealWeilDivisor.pullbackRCartier f E hE ∈
          SchemeRealWeilDivisor.principalSpan (X := Y) := by
    intro E hEs
    refine Submodule.span_induction
      (p := fun z _ ↦ ∀ hz, SchemeRealWeilDivisor.pullbackRCartier f z hz ∈
        SchemeRealWeilDivisor.principalSpan (X := Y))
      ?_ (fun hz ↦ by
        rw [show SchemeRealWeilDivisor.pullbackRCartier f 0 hz =
          SchemeRealWeilDivisor.pullbackRCartier f 0 SchemeRealWeilDivisor.isRCartier_zero from rfl,
          SchemeRealWeilDivisor.pullbackRCartier_zero]
        exact Submodule.zero_mem _)
      (fun u v hu hv ihu ihv huv ↦ by
        have hu' := SchemeRealWeilDivisor.isRCartier_of_mem_principalSpan hu
        have hv' := SchemeRealWeilDivisor.isRCartier_of_mem_principalSpan hv
        rw [show SchemeRealWeilDivisor.pullbackRCartier f (u + v) huv =
          SchemeRealWeilDivisor.pullbackRCartier f (u + v) (hu'.add hv') from rfl,
          SchemeRealWeilDivisor.pullbackRCartier_add f hu' hv']
        exact Submodule.add_mem _ (ihu hu') (ihv hv'))
      (fun r u hu ihu hru ↦ by
        have hu' := SchemeRealWeilDivisor.isRCartier_of_mem_principalSpan hu
        rw [show SchemeRealWeilDivisor.pullbackRCartier f (r • u) hru =
          SchemeRealWeilDivisor.pullbackRCartier f (r • u) (hu'.smul r) from rfl,
          SchemeRealWeilDivisor.pullbackRCartier_smul f r hu']
        exact Submodule.smul_mem _ r (ihu hu')) hEs
    rintro _ ⟨g, rfl⟩ hz
    let gY : Additive Y.functionFieldˣ :=
      Additive.ofMul (Units.map f.functionFieldMap.hom.toMonoidHom (Additive.toMul g))
    have hgY : Additive.toMul gY =
        Units.map f.functionFieldMap.hom.toMonoidHom (Additive.toMul g) := rfl
    rw [SchemeRealWeilDivisor.pullbackRCartier_eq_of_eq f hz
      (C := (1 : ℝ) ⊗ₜ[ℤ] Scheme.principalCartierDivisor X (Additive.toMul g))
      (by rw [Scheme.RealCartierDivisor.toSchemeRealWeilDivisor_tmul, one_smul,
        Scheme.CartierDivisor.toWeilDivisor_principalCartierDivisor]),
      Scheme.RealCartierDivisor.pullback_tmul,
      Scheme.CartierDivisor.pullback_principalCartierDivisor,
      ← hgY, Scheme.RealCartierDivisor.toSchemeRealWeilDivisor_tmul, one_smul,
      Scheme.CartierDivisor.toWeilDivisor_principalCartierDivisor gY]
    exact Submodule.subset_span ⟨gY, rfl⟩
  have hneg : SchemeRealWeilDivisor.pullbackRCartier f (-E₂) h₂.neg =
      -SchemeRealWeilDivisor.pullbackRCartier f E₂ h₂ := by
    rw [SchemeRealWeilDivisor.pullbackRCartier_eq_of_eq f h₂.neg (C := -h₂.choose)
      (by rw [map_neg, h₂.choose_spec]), map_neg, map_neg]; rfl
  have hsubR : SchemeRealWeilDivisor.IsRCartier (E₁ - E₂) := sub_eq_add_neg E₁ E₂ ▸ h₁.add h₂.neg
  rw [SchemeRealWeilDivisor.isRLinearEquiv_iff]
  have hsub : SchemeRealWeilDivisor.pullbackRCartier f E₁ h₁ -
      SchemeRealWeilDivisor.pullbackRCartier f E₂ h₂ =
      SchemeRealWeilDivisor.pullbackRCartier f (E₁ - E₂) hsubR := by
    rw [sub_eq_add_neg, ← hneg, ← SchemeRealWeilDivisor.pullbackRCartier_add f h₁ h₂.neg]
    congr 1; exact (sub_eq_add_neg E₁ E₂).symm
  rw [hsub]; exact hmem _ heq hsubR

end PullbackQCartier

section RamifiedPullbackRatReal

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsNoetherian Y]

/-- $\mathbb{Q}$-linear extension of `SchemeWeilDivisor.ramifiedPullback`. -/
def ramifiedPullbackRat (f : Y ⟶ X) [IsDominant f] :
    SchemeRatWeilDivisor X →ₗ[ℚ] SchemeRatWeilDivisor Y :=
  Finsupp.linearCombination ℚ fun x : CodimensionOnePoint X ↦
    WeilDivisor.toRatWeilDivisor (SchemeWeilDivisor.ramifiedPullbackPrime f x)

/-- Definitional unfolding of `ramifiedPullbackRat`. -/
theorem ramifiedPullbackRat_def (f : Y ⟶ X) [IsDominant f] :
    ramifiedPullbackRat f = Finsupp.linearCombination ℚ fun x : CodimensionOnePoint X ↦
      WeilDivisor.toRatWeilDivisor (SchemeWeilDivisor.ramifiedPullbackPrime f x) := by rfl

/-- Evaluation of `ramifiedPullbackRat f` on a single-point $\mathbb{Q}$-Weil divisor. -/
@[simp, grind =]
theorem ramifiedPullbackRat_single (f : Y ⟶ X) [IsDominant f]
    (x : CodimensionOnePoint X) (q : ℚ) :
    ramifiedPullbackRat f (Finsupp.single x q) =
      q • WeilDivisor.toRatWeilDivisor (SchemeWeilDivisor.ramifiedPullbackPrime f x) :=
  Finsupp.linearCombination_single _ _ _

/-- `ramifiedPullbackRat f` extends `SchemeWeilDivisor.ramifiedPullback f`. -/
@[simp, grind =]
theorem ramifiedPullbackRat_toRatWeilDivisor (f : Y ⟶ X) [IsDominant f]
    (D : SchemeWeilDivisor X) :
    ramifiedPullbackRat f (WeilDivisor.toRatWeilDivisor D) =
      WeilDivisor.toRatWeilDivisor (SchemeWeilDivisor.ramifiedPullback f D) := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  | single x n =>
    rw [WeilDivisor.toRatWeilDivisor_single, ramifiedPullbackRat_single,
      WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, map_zsmul,
      SchemeWeilDivisor.ramifiedPullback_ofPoint, ← Int.cast_smul_eq_zsmul ℚ]; rfl

/-- $\mathbb{R}$-linear extension of `SchemeWeilDivisor.ramifiedPullback`. -/
def ramifiedPullbackReal (f : Y ⟶ X) [IsDominant f] :
    SchemeRealWeilDivisor X →ₗ[ℝ] SchemeRealWeilDivisor Y :=
  Finsupp.linearCombination ℝ fun x : CodimensionOnePoint X ↦
    WeilDivisor.toRealWeilDivisor (SchemeWeilDivisor.ramifiedPullbackPrime f x)

/-- Definitional unfolding of `ramifiedPullbackReal`. -/
theorem ramifiedPullbackReal_def (f : Y ⟶ X) [IsDominant f] :
    ramifiedPullbackReal f = Finsupp.linearCombination ℝ fun x : CodimensionOnePoint X ↦
      WeilDivisor.toRealWeilDivisor (SchemeWeilDivisor.ramifiedPullbackPrime f x) := by rfl

/-- Evaluation of `ramifiedPullbackReal f` on a single-point $\mathbb{R}$-Weil divisor. -/
@[simp, grind =]
theorem ramifiedPullbackReal_single (f : Y ⟶ X) [IsDominant f]
    (x : CodimensionOnePoint X) (r : ℝ) :
    ramifiedPullbackReal f (Finsupp.single x r) =
      r • WeilDivisor.toRealWeilDivisor (SchemeWeilDivisor.ramifiedPullbackPrime f x) :=
  Finsupp.linearCombination_single _ _ _

/-- `ramifiedPullbackReal f` extends `SchemeWeilDivisor.ramifiedPullback f`. -/
@[simp, grind =]
theorem ramifiedPullbackReal_toRealWeilDivisor (f : Y ⟶ X) [IsDominant f]
    (D : SchemeWeilDivisor X) :
    ramifiedPullbackReal f (WeilDivisor.toRealWeilDivisor D) =
      WeilDivisor.toRealWeilDivisor (SchemeWeilDivisor.ramifiedPullback f D) := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  | single x n =>
    rw [toRealWeilDivisor_single, ramifiedPullbackReal_single,
      WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, map_zsmul,
      SchemeWeilDivisor.ramifiedPullback_ofPoint, ← Int.cast_smul_eq_zsmul ℝ]; rfl

/-- Along a flat morphism between normal Noetherian integral schemes, `pullbackQCartier` agrees
with `ramifiedPullbackRat`. -/
theorem pullbackQCartier_eq_ramifiedPullbackRat [IsNoetherian X] [IsNormalScheme X]
    [IsNormalScheme Y] (f : Y ⟶ X) [Flat f] (D : SchemeRatWeilDivisor X)
    (hD : SchemeRatWeilDivisor.IsQCartier D) :
    pullbackQCartier f D hD = ramifiedPullbackRat f D := by
  obtain ⟨C, rfl⟩ := hD
  rw [pullbackQCartier_eq_of_eq f ⟨C, rfl⟩ rfl]
  induction C using TensorProduct.inductionOn with
  | tmul q E =>
    rw [Scheme.RatCartierDivisor.pullback_tmul,
      Scheme.RatCartierDivisor.toSchemeRatWeilDivisor_tmul,
      Scheme.RatCartierDivisor.toSchemeRatWeilDivisor_tmul, map_smul,
      ramifiedPullbackRat_toRatWeilDivisor]
    congr 2
    simpa only [Scheme.CartierDivisor.toWeilDivisorHom_apply] using
      SchemeWeilDivisor.toWeilDivisor_pullback_eq_ramifiedPullback f E
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]

/-- Along a flat morphism, `pullbackQCartier` on an integral $\mathbb{Q}$-Cartier divisor agrees
with `SchemeWeilDivisor.ramifiedPullback`. -/
theorem pullbackQCartier_toRatWeilDivisor_eq_ramifiedPullback [IsNoetherian X] [IsNormalScheme X]
    [IsNormalScheme Y] (f : Y ⟶ X) [Flat f] (D : SchemeWeilDivisor X)
    (hD : SchemeRatWeilDivisor.IsQCartier (WeilDivisor.toRatWeilDivisor D)) :
    pullbackQCartier f (WeilDivisor.toRatWeilDivisor D) hD =
      WeilDivisor.toRatWeilDivisor (SchemeWeilDivisor.ramifiedPullback f D) :=
  (pullbackQCartier_eq_ramifiedPullbackRat f _ hD).trans (ramifiedPullbackRat_toRatWeilDivisor f D)

/-- Along a flat morphism between normal Noetherian integral schemes, `pullbackRCartier` agrees
with `ramifiedPullbackReal`. -/
theorem pullbackRCartier_eq_ramifiedPullbackReal [IsNoetherian X] [IsNormalScheme X]
    [IsNormalScheme Y] (f : Y ⟶ X) [Flat f] (D : SchemeRealWeilDivisor X)
    (hD : SchemeRealWeilDivisor.IsRCartier D) :
    SchemeRealWeilDivisor.pullbackRCartier f D hD = ramifiedPullbackReal f D := by
  obtain ⟨C, rfl⟩ := hD
  rw [SchemeRealWeilDivisor.pullbackRCartier_eq_of_eq f ⟨C, rfl⟩ rfl]
  induction C using TensorProduct.inductionOn with
  | tmul r E =>
    rw [Scheme.RealCartierDivisor.pullback_tmul,
      Scheme.RealCartierDivisor.toSchemeRealWeilDivisor_tmul,
      Scheme.RealCartierDivisor.toSchemeRealWeilDivisor_tmul, map_smul,
      ramifiedPullbackReal_toRealWeilDivisor]
    congr 2
    simpa only [Scheme.CartierDivisor.toWeilDivisorHom_apply] using
      SchemeWeilDivisor.toWeilDivisor_pullback_eq_ramifiedPullback f E
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]

end RamifiedPullbackRatReal

section PushforwardRatReal

variable {X Y Z : Scheme.{u}}

private def pushforwardOver (R : Type*) [CommRing R] (f : X ⟶ Y)
    (hf : ∀ x : X, coheight x = 1 → coheight (f x) = 1) :
    (CodimensionOnePoint X →₀ R) →ₗ[R] (CodimensionOnePoint Y →₀ R) :=
  Finsupp.linearCombination R fun x : CodimensionOnePoint X ↦
    (f.residueDegree x.1 : R) • Finsupp.single (f.codimensionOneMap hf x) (1 : R)

private lemma pushforwardOver_single (R : Type*) [CommRing R] (f : X ⟶ Y)
    (hf : ∀ x : X, coheight x = 1 → coheight (f x) = 1) (x : CodimensionOnePoint X) (r : R) :
    pushforwardOver R f hf (Finsupp.single x r) =
      Finsupp.single ⟨f x.1, hf x.1 x.2⟩ (r * (f.residueDegree x.1 : R)) := by
  have hpt : f.codimensionOneMap hf x = ⟨f x.1, hf x.1 x.2⟩ :=
    Subtype.ext (f.codimensionOneMap_apply hf x)
  rw [pushforwardOver, Finsupp.linearCombination_single, hpt, Finsupp.smul_single,
    Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one]

private lemma pushforwardOver_id (R : Type*) [CommRing R] :
    pushforwardOver (X := X) R (𝟙 X) (fun _ hx ↦ by simpa using hx) = LinearMap.id := by
  refine LinearMap.ext fun D ↦ ?_
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  | single x r =>
    rw [pushforwardOver_single, Scheme.Hom.residueDegree_id, Nat.cast_one, mul_one,
      LinearMap.id_apply]; rfl

private lemma pushforwardOver_comp (R : Type*) [CommRing R] (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : ∀ x : X, coheight x = 1 → coheight (f x) = 1)
    (hg : ∀ y : Y, coheight y = 1 → coheight (g y) = 1) :
    pushforwardOver R (f ≫ g) (fun x hx ↦ by simpa using hg (f x) (hf x hx)) =
      (pushforwardOver R g hg).comp (pushforwardOver R f hf) := by
  refine LinearMap.ext fun D ↦ ?_
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  | single x r =>
    rw [pushforwardOver_single, LinearMap.comp_apply, pushforwardOver_single,
      pushforwardOver_single, Scheme.Hom.residueDegree_comp, Nat.cast_mul]
    congr 1; ring

private lemma pushforwardOver_nonneg (R : Type*) [CommRing R] [PartialOrder R]
    [IsStrictOrderedRing R] (f : X ⟶ Y) (hf : ∀ x : X, coheight x = 1 → coheight (f x) = 1)
    {D : CodimensionOnePoint X →₀ R} (hD : 0 ≤ D) : 0 ≤ pushforwardOver R f hf D := by
  classical
  rw [← Finsupp.sum_single D, Finsupp.sum, map_sum]
  refine Finset.sum_nonneg fun x _ y ↦ ?_
  rw [pushforwardOver_single, Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_apply]
  split_ifs
  · exact mul_nonneg (hD x) (Nat.cast_nonneg _)
  · exact le_rfl

/-- Residue-weighted $\mathbb{Q}$-linear pushforward $\mathrm{Div}_{\mathbb{Q}}(X) \to
\mathrm{Div}_{\mathbb{Q}}(Y)$. -/
def pushforwardRat (f : X ⟶ Y) (hf : ∀ x : X, coheight x = 1 → coheight (f x) = 1) :
    SchemeRatWeilDivisor X →ₗ[ℚ] SchemeRatWeilDivisor Y :=
  Finsupp.linearCombination ℚ fun x : CodimensionOnePoint X ↦
    (f.residueDegree x.1 : ℚ) • Finsupp.single (f.codimensionOneMap hf x) (1 : ℚ)

/-- Definitional unfolding of `pushforwardRat`. -/
theorem pushforwardRat_def (f : X ⟶ Y) (hf : ∀ x : X, coheight x = 1 → coheight (f x) = 1) :
    pushforwardRat f hf = Finsupp.linearCombination ℚ fun x : CodimensionOnePoint X ↦
      (f.residueDegree x.1 : ℚ) • Finsupp.single (f.codimensionOneMap hf x) (1 : ℚ) := by rfl

/-- Evaluation of `pushforwardRat f hf` on a single-point $\mathbb{Q}$-Weil divisor. -/
@[simp, grind =]
theorem pushforwardRat_single (f : X ⟶ Y) (hf : ∀ x : X, coheight x = 1 → coheight (f x) = 1)
    (x : CodimensionOnePoint X) (q : ℚ) :
    pushforwardRat f hf (Finsupp.single x q) =
      Finsupp.single ⟨f x.1, hf x.1 x.2⟩ (q * (f.residueDegree x.1 : ℚ)) :=
  pushforwardOver_single ℚ f hf x q

/-- `pushforwardRat f hf` extends `SchemeWeilDivisor.pushforward f hf`. -/
@[simp, grind =]
theorem pushforwardRat_toRatWeilDivisor (f : X ⟶ Y)
    (hf : ∀ x : X, coheight x = 1 → coheight (f x) = 1) (D : SchemeWeilDivisor X) :
    pushforwardRat f hf (WeilDivisor.toRatWeilDivisor D) =
      WeilDivisor.toRatWeilDivisor (SchemeWeilDivisor.pushforward f hf D) := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  | single x n =>
    rw [WeilDivisor.toRatWeilDivisor_single, pushforwardRat_single,
      WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, SchemeWeilDivisor.pushforward_ofPoint,
      map_zsmul, map_zsmul, WeilDivisor.toRatWeilDivisor_ofPoint, Finsupp.smul_single,
      Finsupp.smul_single, zsmul_eq_mul, zsmul_eq_mul, Int.cast_natCast, mul_one]

/-- Identity functoriality of `pushforwardRat`. -/
@[simp, grind =]
theorem pushforwardRat_id :
    pushforwardRat (𝟙 X) (fun _ hx ↦ by simpa using hx) = LinearMap.id := pushforwardOver_id ℚ

/-- Composition functoriality $(g \circ f)_* = g_* \circ f_*$ of `pushforwardRat`. -/
@[simp, grind =]
theorem pushforwardRat_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : ∀ x : X, coheight x = 1 → coheight (f x) = 1)
    (hg : ∀ y : Y, coheight y = 1 → coheight (g y) = 1) :
    pushforwardRat (f ≫ g) (fun x hx ↦ by simpa using hg (f x) (hf x hx)) =
      (pushforwardRat g hg).comp (pushforwardRat f hf) := pushforwardOver_comp ℚ f g hf hg

/-- Effectivity preservation for `pushforwardRat`. -/
theorem pushforwardRat_nonneg (f : X ⟶ Y) (hf : ∀ x : X, coheight x = 1 → coheight (f x) = 1)
    {D : SchemeRatWeilDivisor X} (hD : 0 ≤ D) : 0 ≤ pushforwardRat f hf D :=
  pushforwardOver_nonneg ℚ f hf hD

/-- Monotonicity of `pushforwardRat`. -/
@[gcongr]
theorem pushforwardRat_mono (f : X ⟶ Y) (hf : ∀ x : X, coheight x = 1 → coheight (f x) = 1)
    {D₁ D₂ : SchemeRatWeilDivisor X} (h : D₁ ≤ D₂) :
    pushforwardRat f hf D₁ ≤ pushforwardRat f hf D₂ := by
  have h0 := pushforwardRat_nonneg f hf (sub_nonneg.mpr h); rwa [map_sub, sub_nonneg] at h0

/-- Residue-weighted $\mathbb{R}$-linear pushforward $\mathrm{Div}_{\mathbb{R}}(X) \to
\mathrm{Div}_{\mathbb{R}}(Y)$. -/
def pushforwardReal (f : X ⟶ Y) (hf : ∀ x : X, coheight x = 1 → coheight (f x) = 1) :
    SchemeRealWeilDivisor X →ₗ[ℝ] SchemeRealWeilDivisor Y :=
  Finsupp.linearCombination ℝ fun x : CodimensionOnePoint X ↦
    (f.residueDegree x.1 : ℝ) • Finsupp.single (f.codimensionOneMap hf x) (1 : ℝ)

/-- Definitional unfolding of `pushforwardReal`. -/
theorem pushforwardReal_def (f : X ⟶ Y) (hf : ∀ x : X, coheight x = 1 → coheight (f x) = 1) :
    pushforwardReal f hf = Finsupp.linearCombination ℝ fun x : CodimensionOnePoint X ↦
      (f.residueDegree x.1 : ℝ) • Finsupp.single (f.codimensionOneMap hf x) (1 : ℝ) := by rfl

/-- Evaluation of `pushforwardReal f hf` on a single-point $\mathbb{R}$-Weil divisor. -/
@[simp, grind =]
theorem pushforwardReal_single (f : X ⟶ Y) (hf : ∀ x : X, coheight x = 1 → coheight (f x) = 1)
    (x : CodimensionOnePoint X) (r : ℝ) :
    pushforwardReal f hf (Finsupp.single x r) =
      Finsupp.single ⟨f x.1, hf x.1 x.2⟩ (r * (f.residueDegree x.1 : ℝ)) :=
  pushforwardOver_single ℝ f hf x r

/-- `pushforwardReal f hf` extends `SchemeWeilDivisor.pushforward f hf`. -/
@[simp, grind =]
theorem pushforwardReal_toRealWeilDivisor (f : X ⟶ Y)
    (hf : ∀ x : X, coheight x = 1 → coheight (f x) = 1) (D : SchemeWeilDivisor X) :
    pushforwardReal f hf (WeilDivisor.toRealWeilDivisor D) =
      WeilDivisor.toRealWeilDivisor (SchemeWeilDivisor.pushforward f hf D) := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  | single x n =>
    rw [toRealWeilDivisor_single, pushforwardReal_single, WeilDivisor.single_eq_zsmul_ofPoint,
      map_zsmul, SchemeWeilDivisor.pushforward_ofPoint, map_zsmul, map_zsmul,
      toRealWeilDivisor_ofPoint, Finsupp.smul_single, Finsupp.smul_single, zsmul_eq_mul,
      zsmul_eq_mul, Int.cast_natCast, mul_one]

/-- Identity functoriality of `pushforwardReal`. -/
@[simp, grind =]
theorem pushforwardReal_id :
    pushforwardReal (𝟙 X) (fun _ hx ↦ by simpa using hx) = LinearMap.id := pushforwardOver_id ℝ

/-- Composition functoriality $(g \circ f)_* = g_* \circ f_*$ of `pushforwardReal`. -/
@[simp, grind =]
theorem pushforwardReal_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : ∀ x : X, coheight x = 1 → coheight (f x) = 1)
    (hg : ∀ y : Y, coheight y = 1 → coheight (g y) = 1) :
    pushforwardReal (f ≫ g) (fun x hx ↦ by simpa using hg (f x) (hf x hx)) =
      (pushforwardReal g hg).comp (pushforwardReal f hf) := pushforwardOver_comp ℝ f g hf hg

/-- Effectivity preservation for `pushforwardReal`. -/
theorem pushforwardReal_nonneg (f : X ⟶ Y) (hf : ∀ x : X, coheight x = 1 → coheight (f x) = 1)
    {D : SchemeRealWeilDivisor X} (hD : 0 ≤ D) : 0 ≤ pushforwardReal f hf D :=
  pushforwardOver_nonneg ℝ f hf hD

/-- Monotonicity of `pushforwardReal`. -/
@[gcongr]
theorem pushforwardReal_mono (f : X ⟶ Y) (hf : ∀ x : X, coheight x = 1 → coheight (f x) = 1)
    {D₁ D₂ : SchemeRealWeilDivisor X} (h : D₁ ≤ D₂) :
    pushforwardReal f hf D₁ ≤ pushforwardReal f hf D₂ := by
  have h0 := pushforwardReal_nonneg f hf (sub_nonneg.mpr h); rwa [map_sub, sub_nonneg] at h0

/-- Scalar extension $\mathbb{Q} \to \mathbb{R}$ commutes with Weil divisor pushforward. -/
theorem toReal_pushforwardRat (f : X ⟶ Y) (hf : ∀ x : X, coheight x = 1 → coheight (f x) = 1)
    (D : SchemeRatWeilDivisor X) :
    RatWeilDivisor.toRealWeilDivisor (pushforwardRat f hf D) =
      pushforwardReal f hf (RatWeilDivisor.toRealWeilDivisor D) := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  | single x q =>
    rw [pushforwardRat_single, RatWeilDivisor.toRealWeilDivisor_single,
      RatWeilDivisor.toRealWeilDivisor_single, pushforwardReal_single, Rat.cast_mul,
      Rat.cast_natCast]

section PushforwardLinearEquiv

variable (κ : Type u) [Field κ] [IsIntegral X] [IsIntegral Y] [IsNoetherian X] [IsNoetherian Y]
  [Scheme.Over X (Spec (.of κ))] [Scheme.Over Y (Spec (.of κ))]
  [LocallyOfFiniteType (X ↘ Spec (.of κ))] [LocallyOfFiniteType (Y ↘ Spec (.of κ))]

/-- Finite surjective pushforward over a field preserves $\mathbb{Q}$-linear equivalence. -/
theorem isQLinearEquiv_pushforwardRat (f : X ⟶ Y) [f.IsOver (Spec (.of κ))] [IsFinite f]
    [Surjective f] {D₁ D₂ : SchemeRatWeilDivisor X}
    (heq : SchemeRatWeilDivisor.IsQLinearEquiv D₁ D₂) :
    SchemeRatWeilDivisor.IsQLinearEquiv
      (pushforwardRat f (SchemeWeilDivisor.coheight_map_eq_one κ f) D₁)
      (pushforwardRat f (SchemeWeilDivisor.coheight_map_eq_one κ f) D₂) := by
  rw [SchemeRatWeilDivisor.isQLinearEquiv_iff, ← map_sub]
  refine Submodule.span_induction
    (p := fun z _ ↦ pushforwardRat f (SchemeWeilDivisor.coheight_map_eq_one κ f) z ∈
      SchemeRatWeilDivisor.principalSpan (X := Y))
    ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun q _ _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ q hx) heq
  rintro _ ⟨g, rfl⟩
  rw [pushforwardRat_toRatWeilDivisor,
    SchemeWeilDivisor.pushforward_principalDivisor_additive κ f g]
  exact Submodule.subset_span ⟨Additive.ofMul (f.functionFieldNorm (Additive.toMul g)), rfl⟩

/-- Finite surjective pushforward over a field preserves $\mathbb{R}$-linear equivalence. -/
theorem isRLinearEquiv_pushforwardReal (f : X ⟶ Y) [f.IsOver (Spec (.of κ))] [IsFinite f]
    [Surjective f] {D₁ D₂ : SchemeRealWeilDivisor X}
    (heq : SchemeRealWeilDivisor.IsRLinearEquiv D₁ D₂) :
    SchemeRealWeilDivisor.IsRLinearEquiv
      (pushforwardReal f (SchemeWeilDivisor.coheight_map_eq_one κ f) D₁)
      (pushforwardReal f (SchemeWeilDivisor.coheight_map_eq_one κ f) D₂) := by
  rw [SchemeRealWeilDivisor.isRLinearEquiv_iff, ← map_sub]
  refine Submodule.span_induction
    (p := fun z _ ↦ pushforwardReal f (SchemeWeilDivisor.coheight_map_eq_one κ f) z ∈
      SchemeRealWeilDivisor.principalSpan (X := Y))
    ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun r _ _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hx) heq
  rintro _ ⟨g, rfl⟩
  rw [pushforwardReal_toRealWeilDivisor,
    SchemeWeilDivisor.pushforward_principalDivisor_additive κ f g]
  exact Submodule.subset_span ⟨Additive.ofMul (f.functionFieldNorm (Additive.toMul g)), rfl⟩

end PushforwardLinearEquiv

section ProjectionFormula

variable [IsIntegral X] [IsIntegral Y] [IsNoetherian X]

/-- **Finite flat push-pull formula for $\mathbb{Q}$-Weil divisors:**
$f_* (f^* D) = [K(X) : f^* K(Y)] \cdot D$. -/
theorem pushforwardRat_ramifiedPullbackRat (f : X ⟶ Y) [IsFinite f] [Flat f]
    (hf : ∀ x : X, coheight x = 1 → coheight (f x) = 1) (D : SchemeRatWeilDivisor Y) :
    pushforwardRat f hf (ramifiedPullbackRat f D) =
      (SchemeWeilDivisor.functionFieldDegree f : ℚ) • D := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [map_add, smul_add, h₁, h₂]
  | single y q =>
    have hq : Finsupp.single y q = q • WeilDivisor.toRatWeilDivisor (WeilDivisor.ofPoint y) := by
      rw [WeilDivisor.toRatWeilDivisor_ofPoint, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hq, map_smul, map_smul, ramifiedPullbackRat_toRatWeilDivisor,
      pushforwardRat_toRatWeilDivisor, SchemeWeilDivisor.pushforward_ramifiedPullback f hf,
      map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_comm]

/-- **Finite flat push-pull formula for $\mathbb{R}$-Weil divisors:**
$f_* (f^* D) = [K(X) : f^* K(Y)] \cdot D$. -/
theorem pushforwardReal_ramifiedPullbackReal (f : X ⟶ Y) [IsFinite f] [Flat f]
    (hf : ∀ x : X, coheight x = 1 → coheight (f x) = 1) (D : SchemeRealWeilDivisor Y) :
    pushforwardReal f hf (ramifiedPullbackReal f D) =
      (SchemeWeilDivisor.functionFieldDegree f : ℝ) • D := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [map_add, smul_add, h₁, h₂]
  | single y r =>
    have hr : Finsupp.single y r = r • WeilDivisor.toRealWeilDivisor (WeilDivisor.ofPoint y) := by
      rw [toRealWeilDivisor_ofPoint, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hr, map_smul, map_smul, ramifiedPullbackReal_toRealWeilDivisor,
      pushforwardReal_toRealWeilDivisor, SchemeWeilDivisor.pushforward_ramifiedPullback f hf,
      map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_comm]

/-- **Projection formula for $\mathbb{Q}$-Cartier divisors** along a finite flat morphism between
normal Noetherian integral schemes: $f_*(f^* D) = [K(X) : f^* K(Y)] \cdot D$. -/
theorem pushforwardRat_pullbackQCartier [IsNoetherian Y] [IsNormalScheme X] [IsNormalScheme Y]
    (f : X ⟶ Y) [IsFinite f] [Flat f] (hf : ∀ x : X, coheight x = 1 → coheight (f x) = 1)
    (D : SchemeRatWeilDivisor Y) (hD : SchemeRatWeilDivisor.IsQCartier D) :
    pushforwardRat f hf (pullbackQCartier f D hD) =
      (SchemeWeilDivisor.functionFieldDegree f : ℚ) • D := by
  rw [pullbackQCartier_eq_ramifiedPullbackRat f D hD, pushforwardRat_ramifiedPullbackRat f hf D]

/-- **Projection formula for $\mathbb{R}$-Cartier divisors** along a finite flat morphism between
normal Noetherian integral schemes: $f_*(f^* D) = [K(X) : f^* K(Y)] \cdot D$. -/
theorem pushforwardReal_pullbackRCartier [IsNoetherian Y] [IsNormalScheme X] [IsNormalScheme Y]
    (f : X ⟶ Y) [IsFinite f] [Flat f] (hf : ∀ x : X, coheight x = 1 → coheight (f x) = 1)
    (D : SchemeRealWeilDivisor Y) (hD : SchemeRealWeilDivisor.IsRCartier D) :
    pushforwardReal f hf (SchemeRealWeilDivisor.pullbackRCartier f D hD) =
      (SchemeWeilDivisor.functionFieldDegree f : ℝ) • D := by
  rw [pullbackRCartier_eq_ramifiedPullbackReal f D hD, pushforwardReal_ramifiedPullbackReal f hf D]

end ProjectionFormula

end PushforwardRatReal

/-! ### Section 3: $\mathbb{Q}$-Factoriality Characterizations and Functoriality -/

section QFactorial

variable {X Y Z : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [IsNormalScheme X]

omit [IsNormalScheme X] in
/-- A normal Noetherian integral scheme is $\mathbb{Q}$-factorial iff every $\mathbb{Q}$-Weil
divisor is $\mathbb{Q}$-Cartier. -/
theorem isQFactorial_iff_forall_isQCartier :
    Scheme.IsQFactorial X ↔ ∀ D : SchemeRatWeilDivisor X, SchemeRatWeilDivisor.IsQCartier D := by
  refine ⟨fun hX D ↦ ?_, fun h D ↦ h (WeilDivisor.toRatWeilDivisor D)⟩
  induction D using Finsupp.induction_linear with
  | zero => exact SchemeRatWeilDivisor.isQCartier_zero
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | single x q =>
    have h1 := hX (Finsupp.single x (1 : ℤ))
    rw [WeilDivisor.toRatWeilDivisor_single, Int.cast_one] at h1
    simpa [Finsupp.smul_single] using h1.smul q

omit [IsNormalScheme X] in
/-- On a $\mathbb{Q}$-factorial scheme, every $\mathbb{Q}$-Weil divisor is $\mathbb{Q}$-Cartier. -/
theorem isQCartier_of_isQFactorial (hX : Scheme.IsQFactorial X) (D : SchemeRatWeilDivisor X) :
    SchemeRatWeilDivisor.IsQCartier D := isQFactorial_iff_forall_isQCartier.mp hX D

/-- A normal Noetherian integral scheme is $\mathbb{Q}$-factorial iff every Weil divisor has a
positive locally principal multiple. -/
theorem isQFactorial_iff_forall_exists_pos_nsmul_isLocallyPrincipal :
    Scheme.IsQFactorial X ↔
      ∀ D : SchemeWeilDivisor X, ∃ m : ℕ, 0 < m ∧ SchemeWeilDivisor.IsLocallyPrincipal (m • D) :=
  (Scheme.isQFactorial_iff (X := X)).trans
    (forall_congr' fun D ↦ isQCartier_toRatWeilDivisor_iff D)

/-- A normal Noetherian integral scheme is $\mathbb{Q}$-factorial iff every Weil divisor has
strictly positive Cartier index. -/
theorem isQFactorial_iff_forall_cartierIndex_pos :
    Scheme.IsQFactorial X ↔ ∀ D : SchemeWeilDivisor X, 0 < cartierIndex D :=
  isQFactorial_iff_forall_exists_pos_nsmul_isLocallyPrincipal.trans
    (forall_congr' fun D ↦ (cartierIndex_pos_iff D).symm)

/-- A normal Noetherian integral scheme is $\mathbb{Q}$-factorial iff $\mathrm{Cl}(X) /
\mathrm{CaCl}(X)$ is torsion. -/
theorem isQFactorial_iff_classGroup_quotient_torsion :
    Scheme.IsQFactorial X ↔
      ∀ c : (WeilDivisor.OrderSystem.ofScheme X).ClassGroup,
        ∃ m : ℕ, 0 < m ∧
          m • c ∈ (Scheme.CartierDivisor.classGroupToWeilClassGroupHom (Y := X)).range := by
  rw [isQFactorial_iff_forall_exists_pos_nsmul_isLocallyPrincipal]
  refine ⟨fun hX c ↦ ?_, fun h D ↦ ?_⟩
  · obtain ⟨D, rfl⟩ := (WeilDivisor.OrderSystem.ofScheme X).divisorClass_surjective c
    obtain ⟨m, hm, hlp⟩ := hX D
    exact ⟨m, hm, Scheme.CartierDivisor.divisorClass hlp.cartierDivisorOfIsNormalScheme, by
      rw [Scheme.CartierDivisor.classGroupToWeilClassGroupHom_divisorClass,
        SchemeWeilDivisor.toWeilDivisor_cartierDivisorOfIsNormalScheme, map_nsmul]⟩
  · obtain ⟨m, hm, c', hc'⟩ := h ((WeilDivisor.OrderSystem.ofScheme X).divisorClass D)
    obtain ⟨E, rfl⟩ := Scheme.CartierDivisor.divisorClass_surjective c'
    rw [Scheme.CartierDivisor.classGroupToWeilClassGroupHom_divisorClass, ← map_nsmul,
      WeilDivisor.OrderSystem.divisorClass_eq_iff] at hc'
    exact ⟨m, hm,
      (Scheme.CartierDivisor.isLocallyPrincipal_toWeilDivisor E).of_linearlyEquivalent hc'⟩

/-- A normal Noetherian integral scheme is $\mathbb{Q}$-factorial iff $\mathrm{Cl}(X) /
\mathrm{Pic}(X)$ is torsion. -/
theorem isQFactorial_iff_picard_quotient_torsion :
    Scheme.IsQFactorial X ↔
      ∀ c : (WeilDivisor.OrderSystem.ofScheme X).ClassGroup,
        ∃ m : ℕ, 0 < m ∧
          m • c ∈ (Scheme.CartierDivisor.lineBundleClassToWeilClassGroupHom (Y := X)).range := by
  rw [isQFactorial_iff_classGroup_quotient_torsion]
  refine forall_congr' fun c ↦ exists_congr fun m ↦ and_congr_right fun _ ↦
    ⟨fun ⟨a, ha⟩ ↦ ⟨Scheme.CartierDivisor.classGroupAddEquivLineBundleClass X a, by
      rw [Scheme.CartierDivisor.lineBundleClassToWeilClassGroupHom_def,
        AddEquiv.symm_apply_apply, ha]⟩,
     fun ⟨L, hL⟩ ↦ ⟨(Scheme.CartierDivisor.classGroupAddEquivLineBundleClass X).symm L, hL⟩⟩

/-- **Every regular Noetherian integral scheme (of arbitrary dimension) is $\mathbb{Q}$-factorial**,
by Auslander–Buchsbaum stalk factoriality. -/
theorem isQFactorial_of_isRegular {W : Scheme.{u}} [IsIntegral W] [IsNoetherian W] [IsRegular W] :
    Scheme.IsQFactorial W :=
  have := IsRegular.uniqueFactorizationMonoid_stalk_of_isRegular W
  Scheme.IsQFactorial.of_locallyFactorial

/-- **Every smooth variety over a field $K$ is $\mathbb{Q}$-factorial.** -/
theorem isQFactorial_of_isSmoothVarietyOver (K : Type u) [Field K] {W : Scheme.{u}}
    [W.Over (Spec (.of K))] [hW : W.IsSmoothVarietyOver K] :
    have : IsIntegral W := hW.toIsIntegral
    have : IsNormalScheme W :=
      (inferInstance :
        PaperLib.AlgebraicGeometry.Scheme.IsNormalVarietyOver (X := W) K).toIsNormalScheme
    have : IsNoetherian W := hW.toIsVarietyOver.isNoetherian
    Scheme.IsQFactorial W := by
  have : IsIntegral W := hW.toIsIntegral
  have : IsNoetherian W := hW.toIsVarietyOver.isNoetherian
  have : IsRegular W := hW.isRegular
  exact isQFactorial_of_isRegular

section QFactorialPullback

variable [IsIntegral Y] [IsNoetherian Y]

/-- $\mathbb{Q}$-linear dominant pullback $\mathrm{Div}_{\mathbb{Q}}(X) \to
\mathrm{Div}_{\mathbb{Q}}(Y)$ when the target $X$ is $\mathbb{Q}$-factorial. -/
def pullbackRatOfIsQFactorial (hX : Scheme.IsQFactorial X) (f : Y ⟶ X) [IsDominant f] :
    SchemeRatWeilDivisor X →ₗ[ℚ] SchemeRatWeilDivisor Y where
  toFun D := pullbackQCartier f D (isQCartier_of_isQFactorial hX D)
  map_add' D₁ D₂ := pullbackQCartier_add f (isQCartier_of_isQFactorial hX D₁)
    (isQCartier_of_isQFactorial hX D₂)
  map_smul' q D := pullbackQCartier_smul f q (isQCartier_of_isQFactorial hX D)

/-- Definitional unfolding of `pullbackRatOfIsQFactorial`. -/
theorem pullbackRatOfIsQFactorial_def (hX : Scheme.IsQFactorial X) (f : Y ⟶ X) [IsDominant f]
    (D : SchemeRatWeilDivisor X) :
    pullbackRatOfIsQFactorial hX f D = pullbackQCartier f D (isQCartier_of_isQFactorial hX D) := by
  rfl

/-- Identity functoriality of `pullbackRatOfIsQFactorial`. -/
@[simp, grind =]
theorem pullbackRatOfIsQFactorial_id (hX : Scheme.IsQFactorial X) :
    pullbackRatOfIsQFactorial hX (𝟙 X) = LinearMap.id :=
  LinearMap.ext fun D ↦ pullbackQCartier_id D (isQCartier_of_isQFactorial hX D)

/-- Composition functoriality of `pullbackRatOfIsQFactorial`. -/
theorem pullbackRatOfIsQFactorial_comp [IsNormalScheme Y] [IsIntegral Z] [IsNoetherian Z]
    (hX : Scheme.IsQFactorial X) (hY : Scheme.IsQFactorial Y)
    (g : Z ⟶ Y) (f : Y ⟶ X) [IsDominant g] [IsDominant f] :
    pullbackRatOfIsQFactorial hX (g ≫ f) =
      (pullbackRatOfIsQFactorial hY g).comp (pullbackRatOfIsQFactorial hX f) :=
  LinearMap.ext fun D ↦ pullbackQCartier_comp g f D (isQCartier_of_isQFactorial hX D)

/-- `pullbackRatOfIsQFactorial` preserves $\mathbb{Q}$-linear equivalence. -/
theorem isQLinearEquiv_pullbackRatOfIsQFactorial (hX : Scheme.IsQFactorial X)
    (f : Y ⟶ X) [IsDominant f] {D₁ D₂ : SchemeRatWeilDivisor X}
    (heq : SchemeRatWeilDivisor.IsQLinearEquiv D₁ D₂) :
    SchemeRatWeilDivisor.IsQLinearEquiv
      (pullbackRatOfIsQFactorial hX f D₁) (pullbackRatOfIsQFactorial hX f D₂) :=
  isQLinearEquiv_pullbackQCartier f (isQCartier_of_isQFactorial hX D₁)
    (isQCartier_of_isQFactorial hX D₂) heq

/-- $\mathbb{R}$-linear dominant pullback $\mathrm{Div}_{\mathbb{R}}(X) \to
\mathrm{Div}_{\mathbb{R}}(Y)$ when the target $X$ is $\mathbb{Q}$-factorial. -/
def pullbackRealOfIsQFactorial (hX : Scheme.IsQFactorial X) (f : Y ⟶ X) [IsDominant f] :
    SchemeRealWeilDivisor X →ₗ[ℝ] SchemeRealWeilDivisor Y where
  toFun D := SchemeRealWeilDivisor.pullbackRCartier f D (hX.isRCartier D)
  map_add' D₁ D₂ := SchemeRealWeilDivisor.pullbackRCartier_add f (hX.isRCartier D₁)
    (hX.isRCartier D₂)
  map_smul' r D := SchemeRealWeilDivisor.pullbackRCartier_smul f r (hX.isRCartier D)

/-- Definitional unfolding of `pullbackRealOfIsQFactorial`. -/
theorem pullbackRealOfIsQFactorial_def (hX : Scheme.IsQFactorial X) (f : Y ⟶ X) [IsDominant f]
    (D : SchemeRealWeilDivisor X) :
    pullbackRealOfIsQFactorial hX f D =
      SchemeRealWeilDivisor.pullbackRCartier f D (hX.isRCartier D) := by rfl

/-- Identity functoriality of `pullbackRealOfIsQFactorial`. -/
@[simp, grind =]
theorem pullbackRealOfIsQFactorial_id (hX : Scheme.IsQFactorial X) :
    pullbackRealOfIsQFactorial hX (𝟙 X) = LinearMap.id :=
  LinearMap.ext fun D ↦ SchemeRealWeilDivisor.pullbackRCartier_id D (hX.isRCartier D)

/-- Composition functoriality of `pullbackRealOfIsQFactorial`. -/
theorem pullbackRealOfIsQFactorial_comp [IsNormalScheme Y] [IsIntegral Z] [IsNoetherian Z]
    (hX : Scheme.IsQFactorial X) (hY : Scheme.IsQFactorial Y)
    (g : Z ⟶ Y) (f : Y ⟶ X) [IsDominant g] [IsDominant f] :
    pullbackRealOfIsQFactorial hX (g ≫ f) =
      (pullbackRealOfIsQFactorial hY g).comp (pullbackRealOfIsQFactorial hX f) :=
  LinearMap.ext fun D ↦ SchemeRealWeilDivisor.pullbackRCartier_comp g f D (hX.isRCartier D)

/-- Scalar extension $\mathbb{Q} \to \mathbb{R}$ intertwines `pullbackRatOfIsQFactorial` and
`pullbackRealOfIsQFactorial`. -/
theorem toReal_pullbackRatOfIsQFactorial (hX : Scheme.IsQFactorial X) (f : Y ⟶ X) [IsDominant f]
    (D : SchemeRatWeilDivisor X) :
    RatWeilDivisor.toRealWeilDivisor (pullbackRatOfIsQFactorial hX f D) =
      pullbackRealOfIsQFactorial hX f (RatWeilDivisor.toRealWeilDivisor D) :=
  toReal_pullbackQCartier f D (isQCartier_of_isQFactorial hX D)

/-- `pullbackRealOfIsQFactorial` preserves $\mathbb{R}$-linear equivalence. -/
theorem isRLinearEquiv_pullbackRealOfIsQFactorial (hX : Scheme.IsQFactorial X)
    (f : Y ⟶ X) [IsDominant f] {D₁ D₂ : SchemeRealWeilDivisor X}
    (heq : SchemeRealWeilDivisor.IsRLinearEquiv D₁ D₂) :
    SchemeRealWeilDivisor.IsRLinearEquiv
      (pullbackRealOfIsQFactorial hX f D₁) (pullbackRealOfIsQFactorial hX f D₂) :=
  isRLinearEquiv_pullbackRCartier f (hX.isRCartier D₁) (hX.isRCartier D₂) heq

end QFactorialPullback

section OpenPermanence

/-- Open restriction of a locally principal Weil divisor is locally principal on every nonempty
open subscheme. -/
theorem isLocallyPrincipal_restrictOpen (U : X.Opens) [Nonempty U] {D : SchemeWeilDivisor X}
    (hD : SchemeWeilDivisor.IsLocallyPrincipal D) :
    SchemeWeilDivisor.IsLocallyPrincipal (SchemeWeilDivisor.restrictOpen U D) := by
  rw [← SchemeWeilDivisor.toWeilDivisor_cartierDivisorOfIsNormalScheme hD,
    SchemeWeilDivisor.restrictOpen_toWeilDivisor]
  exact Scheme.CartierDivisor.isLocallyPrincipal_toWeilDivisor _

/-- Restricting a Weil divisor to a nonempty open subscheme divides its Cartier index. -/
theorem cartierIndex_restrictOpen_dvd (U : X.Opens) [Nonempty U] (D : SchemeWeilDivisor X) :
    cartierIndex (SchemeWeilDivisor.restrictOpen U D) ∣ cartierIndex D :=
  cartierIndex_dvd_of_isLocallyPrincipal <| by
    rw [← map_nsmul]
    exact isLocallyPrincipal_restrictOpen U (isLocallyPrincipal_cartierIndex_nsmul D)

/-- **Open-subscheme permanence of $\mathbb{Q}$-factoriality:** every nonempty open subscheme of a
$\mathbb{Q}$-factorial normal Noetherian integral scheme is $\mathbb{Q}$-factorial. -/
theorem isQFactorial_opens (hX : Scheme.IsQFactorial X) (U : X.Opens) [Nonempty U] :
    Scheme.IsQFactorial U.toScheme := by
  rw [isQFactorial_iff_forall_exists_pos_nsmul_isLocallyPrincipal]
  intro D
  obtain ⟨m, hm, hlp⟩ := isQFactorial_iff_forall_exists_pos_nsmul_isLocallyPrincipal.mp hX
    (SchemeWeilDivisor.extendByZeroOpen U D)
  refine ⟨m, hm, ?_⟩
  have hres := isLocallyPrincipal_restrictOpen U hlp
  rwa [map_nsmul, SchemeWeilDivisor.restrictOpen_extendByZeroOpen] at hres

end OpenPermanence

end QFactorial

/-! ### Section 4: Singular $\mathbb{Q}$-Factorial Quadric Cone Witness -/

section QuadricConeQFactorial

variable (K : Type u) [Field K] [NeZero (2 : K)]

/-- Every Weil divisor on the normal affine quadric cone `quadricConeScheme K` (`char(K) ≠ 2`)
has Cartier index dividing `2`. -/
theorem cartierIndex_dvd_two_quadricConeScheme (D : SchemeWeilDivisor (quadricConeScheme K)) :
    cartierIndex D ∣ 2 := by
  refine cartierIndex_dvd_of_isLocallyPrincipal ?_
  have h2 : (2 : ℕ) • (WeilDivisor.OrderSystem.ofScheme (quadricConeScheme K)).divisorClass D =
      0 := by
    apply (quadricConeClassGroupEquivZModTwo K).injective
    rw [map_nsmul, map_zero, ← Nat.cast_smul_eq_nsmul (ZMod 2), smul_eq_mul,
      (CharP.cast_eq_zero_iff (ZMod 2) 2 2).mpr dvd_rfl, zero_mul]
  rw [← map_nsmul, WeilDivisor.OrderSystem.divisorClass_eq_zero_iff,
    WeilDivisor.OrderSystem.mem_principalSubgroup] at h2
  obtain ⟨g, hg⟩ := h2
  rw [← hg]; exact SchemeWeilDivisor.isLocallyPrincipal_principalDivisor g

/-- **The normal affine quadric cone `quadricConeScheme K` (`char(K) ≠ 2`) is
$\mathbb{Q}$-factorial.** -/
theorem isQFactorial_quadricConeScheme : Scheme.IsQFactorial (quadricConeScheme K) := by
  rw [isQFactorial_iff_forall_exists_pos_nsmul_isLocallyPrincipal]
  exact fun D ↦ ⟨2, Nat.two_pos,
    cartierIndex_dvd_iff.mp (cartierIndex_dvd_two_quadricConeScheme K D)⟩

/-- The ruling divisor `[p_rul]` on `quadricConeScheme K` is $\mathbb{Q}$-Cartier. -/
theorem isQCartier_rulingDivisor :
    SchemeRatWeilDivisor.IsQCartier
      (WeilDivisor.toRatWeilDivisor (WeilDivisor.ofPoint (rulingCodimOnePoint K))) :=
  isQFactorial_quadricConeScheme K (WeilDivisor.ofPoint (rulingCodimOnePoint K))

/-- **Exact Cartier index of the ruling divisor on the quadric cone:**
`cartierIndex [p_rul] = 2`. -/
theorem cartierIndex_rulingDivisor :
    cartierIndex (WeilDivisor.ofPoint (rulingCodimOnePoint K)) = 2 := by
  have hne1 : cartierIndex (WeilDivisor.ofPoint (rulingCodimOnePoint K)) ≠ 1 := by
    rw [ne_eq, cartierIndex_eq_one_iff]; exact not_isLocallyPrincipal_rulingDivisor K
  rcases (Nat.dvd_prime Nat.prime_two).mp (cartierIndex_dvd_two_quadricConeScheme K _) with h1 | h2
  · exact (hne1 h1).elim
  · exact h2

end QuadricConeQFactorial

/-- **Separating singular $\mathbb{Q}$-factorial witness (`quadricConeScheme ℚ`):** the affine
quadric cone over `ℚ` is a singular normal variety that is $\mathbb{Q}$-factorial, and its ruling
divisor is $\mathbb{Q}$-Cartier, not locally principal, and has exact Cartier index `2`. -/
private theorem quadricConeRat_qFactorial_index_two_witness :
    PaperLib.AlgebraicGeometry.Scheme.IsNormalVarietyOver (X := quadricConeScheme ℚ) ℚ ∧
      ¬ (quadricConeScheme ℚ).IsSmoothVarietyOver ℚ ∧
      Scheme.IsQFactorial (quadricConeScheme ℚ) ∧
      SchemeRatWeilDivisor.IsQCartier
        (WeilDivisor.toRatWeilDivisor (WeilDivisor.ofPoint (rulingCodimOnePoint ℚ))) ∧
      ¬ SchemeWeilDivisor.IsLocallyPrincipal (WeilDivisor.ofPoint (rulingCodimOnePoint ℚ)) ∧
      cartierIndex (WeilDivisor.ofPoint (rulingCodimOnePoint ℚ)) = 2 :=
  ⟨PaperLib.AlgebraicGeometry.Scheme.quadricCone_normal_singular_witness_rat.1,
    PaperLib.AlgebraicGeometry.Scheme.quadricCone_normal_singular_witness_rat.2.2,
    isQFactorial_quadricConeScheme ℚ,
    isQCartier_rulingDivisor ℚ,
    not_isLocallyPrincipal_rulingDivisor ℚ,
    cartierIndex_rulingDivisor ℚ⟩

end

end PaperLib.AlgebraicGeometry.WeilQCartier
