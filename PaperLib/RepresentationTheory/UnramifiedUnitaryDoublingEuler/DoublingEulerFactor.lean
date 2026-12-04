module

public import PaperLib.RepresentationTheory.ConjugateSelfDualBaseChange.GlobalBaseChange
public import PaperLib.RepresentationTheory.UnramifiedUnitaryDoublingEuler.DoublingLocalZeta

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.LocalField.InertiaDegree
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.LocalField.Unramified.Basic

/-!
# Unramified Unitary Doubling Euler Factor and Base-Change $L$-Factor Matching

This module connects the local Piatetski-Shapiro–Rallis doubling zeta integrals of
`DoublingLocalZeta` to the global/local conjugate self-dual base-change inverse
$L$-polynomials `ConjugateSelfDualBaseChange.localGLInvLPoly` of `GlobalBaseChange`, proving
unconditionally from standard Lean axioms:

1. **Doubling normalizing factors $d_n(s, \chi_0)$ and nonvanishing**: defines
   `UnitaryDoubling.splitU1NormalizingFactor` ($1 - \alpha_1 \alpha_2 q_F^{-(2s+1)}$) and
   `UnitaryDoubling.inertU11NormalizingFactor`
   ($(1 + \chi_0 q_F^{-(2s+1)})(1 - \chi_0 q_F^{-(2s+2)})$)
   and proves automatic nonvanishing in the convergence region.
2. **Residue-field degree and base-change $L$-polynomial matching**: proves $q_E = q_F^2$ and
   $q_E^{-(s+1/2)} = q_F^{-(2s+1)}$ for unramified quadratic extensions $E/F$, and evaluates
   `localGLInvLPoly` on the split and inert base-changed Satake parameters.
3. **Exact local doubling Euler-factor identities**: proves both cleared-denominator and
   Euler-factor identities for split $\mathrm{GL}_1(F) \simeq U(H_1^{\mathrm{split}})$ and inert
   $U(1, 1)(E/F)$, together with unified global place-splitting matching against
   `globalUnramifiedBaseChange`.
4. **Non-vacuous dyadic $p = 2$ witnesses**: exhibits explicit split $\mathbb{Q}_2$ and inert
   $\mathbb{Q}_2(\sqrt{5})/\mathbb{Q}_2$ instances whose normalized doubling Euler factor equals
   $4$.
-/

public section

open Polynomial MeasureTheory Representation ValuativeRel IsNonarchimedeanLocalField
open Matrix.GeneralLinearGroup UnitarySimilitude PaperLib.UnitarySiegelEisenstein
open ConjugateSelfDualBaseChange
open scoped BigOperators Pointwise Topology ENNReal Matrix
open scoped ConjugateSelfDualBaseChange HeckeCosetModule

namespace UnitaryDoubling

/-! ### Section 1: Doubling Normalizing Factors $d_n(s, \chi_0)$ and Nonvanishing -/

section NormalizingFactors

/-- The doubling normalizing factor $d_1(s, \alpha_1, \alpha_2) = 1 - \alpha_1 \alpha_2
q_F^{-(2s+1)}$ for split $U(H_1^{\mathrm{split}}) \simeq \mathrm{GL}_1(F)$. -/
noncomputable def splitU1NormalizingFactor (q : ℂ) (α₁ α₂ : ℂˣ) (s : ℂ) : ℂ :=
  1 - (α₁ : ℂ) * (α₂ : ℂ) * q ^ (-(2 * s + 1))

@[simp, grind =] theorem splitU1NormalizingFactor_def (q : ℂ) (α₁ α₂ : ℂˣ) (s : ℂ) :
    splitU1NormalizingFactor q α₁ α₂ s =
      1 - (α₁ : ℂ) * (α₂ : ℂ) * q ^ (-(2 * s + 1)) := by rfl

/-- The doubling normalizing factor
$d_2(s, \chi_0) = (1 + \chi_0 q_F^{-(2s+1)})(1 - \chi_0 q_F^{-(2s+2)})$ for inert
$U(1, 1)(E/F)$. -/
noncomputable def inertU11NormalizingFactor (q : ℂ) (χ₀ : ℂˣ) (s : ℂ) : ℂ :=
  (1 + (χ₀ : ℂ) * q ^ (-(2 * s + 1))) * (1 - (χ₀ : ℂ) * q ^ (-(2 * s + 2)))

@[simp, grind =] theorem inertU11NormalizingFactor_def (q : ℂ) (χ₀ : ℂˣ) (s : ℂ) :
    inertU11NormalizingFactor q χ₀ s =
      (1 + (χ₀ : ℂ) * q ^ (-(2 * s + 1))) * (1 - (χ₀ : ℂ) * q ^ (-(2 * s + 2))) := by rfl

/-- Automatic nonvanishing of `splitU1NormalizingFactor` whenever `q ≠ 0` and both Satake
Euler factors converge (`‖α₁ β q^(-(s+1/2))‖ < 1` and `‖α₂ β⁻¹ q^(-(s+1/2))‖ < 1`). -/
theorem splitU1NormalizingFactor_ne_zero {q : ℂ} (hq : q ≠ 0) (α₁ α₂ β : ℂˣ) (s : ℂ)
    (hA : ‖(α₁ : ℂ) * (β : ℂ) * q ^ (-(s + 1 / 2))‖ < 1)
    (hB : ‖(α₂ : ℂ) * (β : ℂ)⁻¹ * q ^ (-(s + 1 / 2))‖ < 1) :
    splitU1NormalizingFactor q α₁ α₂ s ≠ 0 := by
  rw [splitU1NormalizingFactor_def]
  have hprod : (α₁ : ℂ) * (α₂ : ℂ) * q ^ (-(2 * s + 1)) =
      ((α₁ : ℂ) * (β : ℂ) * q ^ (-(s + 1 / 2))) *
        ((α₂ : ℂ) * (β : ℂ)⁻¹ * q ^ (-(s + 1 / 2))) := by
    have hqq : q ^ (-(s + 1 / 2)) * q ^ (-(s + 1 / 2)) = q ^ (-(2 * s + 1)) := by
      rw [← Complex.cpow_add _ _ hq]; congr 1; ring
    have hβ : (β : ℂ) * (β : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (Units.ne_zero β)
    calc (α₁ : ℂ) * (α₂ : ℂ) * q ^ (-(2 * s + 1))
        = (α₁ : ℂ) * (α₂ : ℂ) * ((β : ℂ) * (β : ℂ)⁻¹) *
            (q ^ (-(s + 1 / 2)) * q ^ (-(s + 1 / 2))) := by rw [hβ, mul_one, hqq]
      _ = ((α₁ : ℂ) * (β : ℂ) * q ^ (-(s + 1 / 2))) *
            ((α₂ : ℂ) * (β : ℂ)⁻¹ * q ^ (-(s + 1 / 2))) := by ring
  have hnorm : ‖(α₁ : ℂ) * (α₂ : ℂ) * q ^ (-(2 * s + 1))‖ < 1 := by
    calc ‖(α₁ : ℂ) * (α₂ : ℂ) * q ^ (-(2 * s + 1))‖
        = ‖(α₁ : ℂ) * (β : ℂ) * q ^ (-(s + 1 / 2))‖ *
            ‖(α₂ : ℂ) * (β : ℂ)⁻¹ * q ^ (-(s + 1 / 2))‖ := by rw [hprod, norm_mul]
      _ < 1 * 1 := mul_lt_mul'' hA hB (norm_nonneg _) (norm_nonneg _)
      _ = 1 := one_mul 1
  exact sub_ne_zero.mpr fun h ↦ by
    have hn : ‖(α₁ : ℂ) * (α₂ : ℂ) * q ^ (-(2 * s + 1))‖ = 1 := by rw [← h, norm_one]
    linarith

/-- Automatic nonvanishing of `inertU11NormalizingFactor` whenever `1 < ‖q‖` and both Satake
Euler factors converge (`‖χ₀ α q^(-(2s+1))‖ < 1` and `‖χ₀ α⁻¹ q^(-(2s+1))‖ < 1`). -/
theorem inertU11NormalizingFactor_ne_zero {q : ℂ} (hq : 1 < ‖q‖) (χ₀ α : ℂˣ) (s : ℂ)
    (hX_pos : ‖(χ₀ : ℂ) * (α : ℂ) * q ^ (-(2 * s + 1))‖ < 1)
    (hX_neg : ‖(χ₀ : ℂ) * (α : ℂ)⁻¹ * q ^ (-(2 * s + 1))‖ < 1) :
    inertU11NormalizingFactor q χ₀ s ≠ 0 := by
  rw [inertU11NormalizingFactor_def]
  have hq0 : q ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hq)
  set X : ℂ := (χ₀ : ℂ) * q ^ (-(2 * s + 1))
  have hX_norm : ‖X‖ < 1 := by
    have hsq : ‖X‖ ^ 2 < 1 := by
      have hprod : ((χ₀ : ℂ) * (α : ℂ) * q ^ (-(2 * s + 1))) *
          ((χ₀ : ℂ) * (α : ℂ)⁻¹ * q ^ (-(2 * s + 1))) = X ^ 2 := by
        have hα : (α : ℂ) * (α : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (Units.ne_zero α)
        calc ((χ₀ : ℂ) * (α : ℂ) * q ^ (-(2 * s + 1))) *
              ((χ₀ : ℂ) * (α : ℂ)⁻¹ * q ^ (-(2 * s + 1)))
            = ((χ₀ : ℂ) * q ^ (-(2 * s + 1))) ^ 2 * ((α : ℂ) * (α : ℂ)⁻¹) := by ring
          _ = X ^ 2 := by rw [hα, mul_one]
      calc ‖X‖ ^ 2 = ‖X ^ 2‖ := (norm_pow X 2).symm
        _ = ‖(χ₀ : ℂ) * (α : ℂ) * q ^ (-(2 * s + 1))‖ *
              ‖(χ₀ : ℂ) * (α : ℂ)⁻¹ * q ^ (-(2 * s + 1))‖ := by rw [← hprod, norm_mul]
        _ < 1 * 1 := mul_lt_mul'' hX_pos hX_neg (norm_nonneg _) (norm_nonneg _)
        _ = 1 := one_mul 1
    nlinarith [norm_nonneg X]
  have h1 : 1 + X ≠ 0 := fun h ↦ by
    have hXeq : X = -1 := eq_neg_of_add_eq_zero_right h
    have hn : ‖X‖ = 1 := by rw [hXeq, norm_neg, norm_one]
    linarith
  have hq2 : q ^ (-(2 * s + 2)) = q⁻¹ * q ^ (-(2 * s + 1)) := by
    rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hq0]
    congr 1; ring
  have hX2_norm : ‖(χ₀ : ℂ) * q ^ (-(2 * s + 2))‖ < 1 := by
    have hmul : (χ₀ : ℂ) * q ^ (-(2 * s + 2)) = X * q⁻¹ := by
      rw [hq2]; dsimp [X]; ring
    have hqinv : ‖q‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
    calc ‖(χ₀ : ℂ) * q ^ (-(2 * s + 2))‖ = ‖X‖ * ‖q‖⁻¹ := by rw [hmul, norm_mul, norm_inv]
      _ < 1 * 1 := mul_lt_mul'' hX_norm hqinv (norm_nonneg _) (inv_nonneg.mpr (norm_nonneg _))
      _ = 1 := one_mul 1
  have h2 : 1 - (χ₀ : ℂ) * q ^ (-(2 * s + 2)) ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hn : ‖(χ₀ : ℂ) * q ^ (-(2 * s + 2))‖ = 1 := by rw [← h, norm_one]
    linarith
  exact mul_ne_zero h1 h2

end NormalizingFactors

/-! ### Section 2: Residue-Field Cardinality ($q_E = q_F^2$) and Base-Change $L$-Polynomials -/

section ResidueAndLPolys

/-- For an unramified quadratic extension $E/F$ of non-Archimedean local fields, the residue
field cardinalities satisfy $q_E = q_F^2$. -/
theorem natCard_residueField_inert_sq (F E : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
    [Algebra.IsQuadraticExtension F E] [TauCeti.IsUnramified F E] :
    Nat.card 𝓀[E] = Nat.card 𝓀[F] ^ 2 := by
  rw [TauCeti.natCard_residueField (K := F) (L := E),
    TauCeti.IsUnramified.inertiaDegree_eq_finrank (K := F) (L := E),
    Algebra.IsQuadraticExtension.finrank_eq_two F E]

/-- Consequently $q_E^{-(s + 1/2)} = q_F^{-(2s + 1)}$ in $\mathbb{C}$. -/
theorem inert_residue_cpow_eq (F E : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
    [Algebra.IsQuadraticExtension F E] [TauCeti.IsUnramified F E] (s : ℂ) :
    (Nat.card 𝓀[E] : ℂ) ^ (-(s + 1 / 2)) = (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 1)) := by
  rw [natCard_residueField_inert_sq F E, Nat.cast_pow]
  have hsq : ((Nat.card 𝓀[F] : ℂ) ^ 2) = (((((Nat.card 𝓀[F] : ℕ) : ℝ) ^ (2 : ℝ)) : ℝ) : ℂ) := by
    rw [Real.rpow_two, Complex.ofReal_pow, Complex.ofReal_natCast]
  rw [hsq, ← Complex.cpow_mul_ofReal_nonneg (Nat.cast_nonneg _) 2 (-(s + 1 / 2))]
  rw [Complex.ofReal_natCast]
  congr 1
  push_cast
  ring

/-- Evaluation of the twisted split base-change inverse $L$-polynomial attached to a rank-$1$
Satake parameter `β : kˣ` and twist `(α₁, α₂) : kˣ × kˣ`. -/
theorem eval_localGLInvLPoly_splitBaseChange {k : Type*} [CommRing k] (α₁ α₂ β : kˣ) (X : k) :
    (localGLInvLPoly .split
        (localBaseChange 1 1 .split (SatakeOrbit.mk (W := Equiv.Perm (Fin 1)) (charOfTuple ![β])))
        (α₁, α₂)).eval X =
      (1 - (α₁ : k) * (β : k) * X) * (1 - (α₂ : k) * ((β⁻¹ : kˣ) : k) * X) := by
  rw [localGLInvLPoly_localBaseChange, localUnitaryBaseChangeInvLPoly_split, glSatakeDual_mk,
    glSatakeTwist_mk, glSatakeTwist_mk, glSatakeInvLPoly_mk, glSatakeInvLPoly_mk,
    satakeInvLPoly_def, satakeInvLPoly_def]
  simp only [Fin.prod_univ_one, charOfTuple_stdCoweight, MonoidHom.inv_apply,
    Matrix.cons_val_fin_one, Units.val_mul]
  simp only [eval_mul, eval_sub, eval_one, eval_C, eval_X]

/-- Evaluation of the twisted inert base-change inverse $L$-polynomial attached to a $U(1, 1)$
Satake parameter `α : kˣ` and twist `χ₀ : kˣ`. -/
theorem eval_localGLInvLPoly_inertBaseChange {k : Type*} [CommRing k] (χ₀ α : kˣ) (X : k) :
    (localGLInvLPoly .inert
        (localBaseChange 2 1 .inert
          (SatakeOrbit.mk (W := SignedPerm (2 / 2)) (charOfTuple ![α])))
        χ₀).eval X =
      (1 - (χ₀ : k) * (α : k) * X) * (1 - (χ₀ : k) * ((α⁻¹ : kˣ) : k) * X) := by
  rw [localBaseChange_inert, localGLInvLPoly_inert, glSatakeTwist_inertBaseChangeSatake, mul_one,
    inertBaseChangeSatake_mk, glSatakeInvLPoly_mk, satakeInvLPoly_def, Fin.prod_univ_two]
  rw [inertBaseChangeChar_stdCoweight_lt (n := 2) χ₀ _ (0 : Fin 2) (by decide)]
  rw [inertBaseChangeChar_stdCoweight_gt (n := 2) χ₀ _ (1 : Fin 2) (by decide)]
  have h00 : (⟨(0 : Fin 2).1, by decide⟩ : Fin (2 / 2)) = (0 : Fin (2 / 2)) := rfl
  have h10 : (⟨2 - 1 - (1 : Fin 2).1, by decide⟩ : Fin (2 / 2)) = (0 : Fin (2 / 2)) := rfl
  rw [h00, h10, charOfTuple_stdCoweight]
  simp only [Matrix.cons_val_fin_one, Units.val_mul, eval_mul, eval_sub, eval_one, eval_C, eval_X]

end ResidueAndLPolys

/-! ### Section 3: Exact Local Doubling Euler Factor and Global Base-Change Matching -/

section DoublingEulerFactor

private lemma one_lt_norm_natCard_residueField (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    1 < ‖(Nat.card 𝓀[F] : ℂ)‖ := by
  have hcard : 1 < Nat.card 𝓀[F] := Finite.one_lt_card
  have hreal : (1 : ℝ) < (Nat.card 𝓀[F] : ℝ) := by exact_mod_cast hcard
  rwa [Complex.norm_natCast]

/-- Normalized split $\mathrm{GL}_1(F) \simeq U(H_1^{\mathrm{split}})$ local doubling zeta integrand
$g \mapsto f_s^0(\iota_1(g, 1)) \cdot \varphi(\rho(g) v)$. -/
noncomputable def splitGL1DoublingIntegrand {F V : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (U (splitUnitaryForm 1 F).val) V)
    (v : invariants ((ρ.comp (splitUnitaryEquivGL 1 F).symm.toMonoidHom).comp
      (integralOpenSubgroup F 1).toSubgroup.subtype))
    (φ : invariants ((Representation.smoothDual
      (ρ.comp (splitUnitaryEquivGL 1 F).symm.toMonoidHom)).comp
      (integralOpenSubgroup F 1).toSubgroup.subtype))
    (α₁ α₂ : ℂˣ) (s : ℂ) (g : GL (Fin 1) F) : ℂ :=
  let f₀ := sphericalSiegelSection (unitaryGroupNN 1 (SwapProd F))
    (siegelParabolic 1 (SwapProd F)) (splitSiegelCompact 1 F) exists_split_siegel_iwasawa
    (splitSiegelChar 1 F α₁ α₂) (splitSiegelModulus 1 F) 1 s (splitSiegelPK_trivial α₁ α₂ s)
  let ι₁ (x : U (splitUnitaryForm 1 F).val) :=
    cayleyDoublingEmbed (splitUnitaryForm 1 F) (conjTranspose_splitUnitaryForm 1 F)
      (splitTraceOne F) (splitTraceOne_add_star F) (x, 1)
  f₀ (ι₁ ((splitUnitaryEquivGL 1 F).symm g)) *
    (φ.1 : Module.Dual ℂ V) (ρ ((splitUnitaryEquivGL 1 F).symm g) v.1)

@[simp, grind =] theorem splitGL1DoublingIntegrand_def {F V : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (U (splitUnitaryForm 1 F).val) V)
    (v : invariants ((ρ.comp (splitUnitaryEquivGL 1 F).symm.toMonoidHom).comp
      (integralOpenSubgroup F 1).toSubgroup.subtype))
    (φ : invariants ((Representation.smoothDual
      (ρ.comp (splitUnitaryEquivGL 1 F).symm.toMonoidHom)).comp
      (integralOpenSubgroup F 1).toSubgroup.subtype))
    (α₁ α₂ : ℂˣ) (s : ℂ) (g : GL (Fin 1) F) :
    splitGL1DoublingIntegrand ρ v φ α₁ α₂ s g =
      sphericalSiegelSection (unitaryGroupNN 1 (SwapProd F))
        (siegelParabolic 1 (SwapProd F)) (splitSiegelCompact 1 F) exists_split_siegel_iwasawa
        (splitSiegelChar 1 F α₁ α₂) (splitSiegelModulus 1 F) 1 s (splitSiegelPK_trivial α₁ α₂ s)
        (cayleyDoublingEmbed (splitUnitaryForm 1 F) (conjTranspose_splitUnitaryForm 1 F)
          (splitTraceOne F) (splitTraceOne_add_star F) ((splitUnitaryEquivGL 1 F).symm g, 1)) *
        (φ.1 : Module.Dual ℂ V) (ρ ((splitUnitaryEquivGL 1 F).symm g) v.1) := by rfl

/-- **Cleared-denominator split local doubling Euler-factor identity**: for unramified
$\mathrm{GL}_1(F) \simeq U(H_1^{\mathrm{split}})$ with Satake parameter $\beta \in
\mathbb{C}^\times$,
$$L^{-1}(q_F^{-(s+1/2)}, \mathrm{BC}^{\mathrm{split}}(\pi_\beta) \otimes (\alpha_1, \alpha_2))
\cdot Z_{\mathrm{split}}(s, f_s^0, \Phi_\pi) = \mu(K_1) \, d_1(s, \alpha_1, \alpha_2).$$ -/
theorem splitGL1_localZeta_mul_invLPoly {F V : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [AddCommGroup V] [Module ℂ V]
    [MeasurableSpace (GL (Fin 1) F)] [BorelSpace (GL (Fin 1) F)]
    (μ : Measure (GL (Fin 1) F)) [μ.IsMulLeftInvariant]
    (hμK : μ (integralOpenSubgroup F 1 : Set (GL (Fin 1) F)) ≠ ∞)
    (ρ : Representation ℂ (U (splitUnitaryForm 1 F).val) V)
    (v : invariants ((ρ.comp (splitUnitaryEquivGL 1 F).symm.toMonoidHom).comp
      (integralOpenSubgroup F 1).toSubgroup.subtype))
    (φ : invariants ((Representation.smoothDual
      (ρ.comp (splitUnitaryEquivGL 1 F).symm.toMonoidHom)).comp
      (integralOpenSubgroup F 1).toSubgroup.subtype))
    (hφ1 : (φ.1 : Module.Dual ℂ V) v.1 = 1) {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π)
    (β : ℂˣ)
    (heig :
      let K₁ := integralOpenSubgroup F 1
      let _ : IsHeckeTriple (⊤ : Submonoid (GL (Fin 1) F)) K₁.toSubgroup K₁.toSubgroup :=
        OpenSubgroup.isHeckeTriple_top K₁ (isCompact_integralOpenSubgroup F 1)
      let π₁ : GL (Fin 1) F :=
        Matrix.GeneralLinearGroup.cartanDiag π (Multiplicative.ofAdd ![1])
      HeckeCosetModule.single ℂ
        (HeckeCoset.mk K₁.toSubgroup K₁.toSubgroup ⟨π₁, Submonoid.mem_top π₁⟩) 1 • v =
          (β : ℂ) • v)
    (α₁ α₂ : ℂˣ) (s : ℂ)
    (hA : ‖(α₁ : ℂ) * (β : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-(s + 1 / 2))‖ < 1)
    (hB : ‖(α₂ : ℂ) * (β : ℂ)⁻¹ * (Nat.card 𝓀[F] : ℂ) ^ (-(s + 1 / 2))‖ < 1) :
    let Z := splitGL1DoublingIntegrand ρ v φ α₁ α₂ s
    let s_sat : LocalUnitarySatake 1 ℂ .split :=
      SatakeOrbit.mk (W := Equiv.Perm (Fin 1)) (charOfTuple ![β])
    let π_bc := localBaseChange 1 1 .split s_sat
    let X_F : ℂ := (Nat.card 𝓀[F] : ℂ) ^ (-(s + 1 / 2))
    Integrable Z μ ∧
      (localGLInvLPoly .split π_bc (α₁, α₂)).eval X_F * ∫ g : GL (Fin 1) F, Z g ∂μ =
        (μ.real (integralOpenSubgroup F 1 : Set (GL (Fin 1) F)) : ℂ) *
          splitU1NormalizingFactor (Nat.card 𝓀[F] : ℂ) α₁ α₂ s := by
  intro Z s_sat π_bc X_F
  have heval := splitGL1_localZeta_eval μ hμK ρ v φ hφ1 hπ β heig α₁ α₂ s hA hB
  have hZ : Z = fun g ↦
      sphericalSiegelSection (unitaryGroupNN 1 (SwapProd F))
        (siegelParabolic 1 (SwapProd F)) (splitSiegelCompact 1 F) exists_split_siegel_iwasawa
        (splitSiegelChar 1 F α₁ α₂) (splitSiegelModulus 1 F) 1 s (splitSiegelPK_trivial α₁ α₂ s)
        (cayleyDoublingEmbed (splitUnitaryForm 1 F) (conjTranspose_splitUnitaryForm 1 F)
          (splitTraceOne F) (splitTraceOne_add_star F) ((splitUnitaryEquivGL 1 F).symm g, 1)) *
        (φ.1 : Module.Dual ℂ V) (ρ ((splitUnitaryEquivGL 1 F).symm g) v.1) :=
    funext fun g ↦ splitGL1DoublingIntegrand_def ρ v φ α₁ α₂ s g
  refine ⟨hZ ▸ heval.1, ?_⟩
  rw [hZ, heval.2, splitU1NormalizingFactor_def]
  have hL : (localGLInvLPoly .split π_bc (α₁, α₂)).eval X_F =
      (1 - (α₁ : ℂ) * (β : ℂ) * X_F) * (1 - (α₂ : ℂ) * (β : ℂ)⁻¹ * X_F) := by
    rw [eval_localGLInvLPoly_splitBaseChange, Units.val_inv_eq_inv_val]
  have h1 : 1 - (α₁ : ℂ) * (β : ℂ) * X_F ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hn : ‖(α₁ : ℂ) * (β : ℂ) * X_F‖ = 1 := by rw [← h, norm_one]
    linarith
  have h2 : 1 - (α₂ : ℂ) * (β : ℂ)⁻¹ * X_F ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hn : ‖(α₂ : ℂ) * (β : ℂ)⁻¹ * X_F‖ = 1 := by rw [← h, norm_one]
    linarith
  rw [hL]
  dsimp only [X_F]
  rw [mul_left_comm, mul_div_cancel₀ _ (mul_ne_zero h1 h2)]

/-- **Exact split doubling Euler-factor identity**:
$$Z_{\mathrm{split}}(s, f_s^0, \Phi_\pi) = \mu(K_1) \cdot
d_1(s, \alpha_1, \alpha_2) \cdot
L(s + \tfrac{1}{2}, \mathrm{BC}^{\mathrm{split}}(\pi_\beta) \otimes (\alpha_1, \alpha_2)).$$ -/
theorem splitGL1_localZeta_eq_eulerFactor {F V : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [AddCommGroup V] [Module ℂ V]
    [MeasurableSpace (GL (Fin 1) F)] [BorelSpace (GL (Fin 1) F)]
    (μ : Measure (GL (Fin 1) F)) [μ.IsMulLeftInvariant]
    (hμK : μ (integralOpenSubgroup F 1 : Set (GL (Fin 1) F)) ≠ ∞)
    (ρ : Representation ℂ (U (splitUnitaryForm 1 F).val) V)
    (v : invariants ((ρ.comp (splitUnitaryEquivGL 1 F).symm.toMonoidHom).comp
      (integralOpenSubgroup F 1).toSubgroup.subtype))
    (φ : invariants ((Representation.smoothDual
      (ρ.comp (splitUnitaryEquivGL 1 F).symm.toMonoidHom)).comp
      (integralOpenSubgroup F 1).toSubgroup.subtype))
    (hφ1 : (φ.1 : Module.Dual ℂ V) v.1 = 1) {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π)
    (β : ℂˣ)
    (heig :
      let K₁ := integralOpenSubgroup F 1
      let _ : IsHeckeTriple (⊤ : Submonoid (GL (Fin 1) F)) K₁.toSubgroup K₁.toSubgroup :=
        OpenSubgroup.isHeckeTriple_top K₁ (isCompact_integralOpenSubgroup F 1)
      let π₁ : GL (Fin 1) F :=
        Matrix.GeneralLinearGroup.cartanDiag π (Multiplicative.ofAdd ![1])
      HeckeCosetModule.single ℂ
        (HeckeCoset.mk K₁.toSubgroup K₁.toSubgroup ⟨π₁, Submonoid.mem_top π₁⟩) 1 • v =
          (β : ℂ) • v)
    (α₁ α₂ : ℂˣ) (s : ℂ)
    (hA : ‖(α₁ : ℂ) * (β : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-(s + 1 / 2))‖ < 1)
    (hB : ‖(α₂ : ℂ) * (β : ℂ)⁻¹ * (Nat.card 𝓀[F] : ℂ) ^ (-(s + 1 / 2))‖ < 1) :
    let Z := splitGL1DoublingIntegrand ρ v φ α₁ α₂ s
    let s_sat : LocalUnitarySatake 1 ℂ .split :=
      SatakeOrbit.mk (W := Equiv.Perm (Fin 1)) (charOfTuple ![β])
    let π_bc := localBaseChange 1 1 .split s_sat
    let X_F : ℂ := (Nat.card 𝓀[F] : ℂ) ^ (-(s + 1 / 2))
    Integrable Z μ ∧
      (localGLInvLPoly .split π_bc (α₁, α₂)).eval X_F ≠ 0 ∧
      splitU1NormalizingFactor (Nat.card 𝓀[F] : ℂ) α₁ α₂ s ≠ 0 ∧
      ∫ g : GL (Fin 1) F, Z g ∂μ =
        (μ.real (integralOpenSubgroup F 1 : Set (GL (Fin 1) F)) : ℂ) *
          (splitU1NormalizingFactor (Nat.card 𝓀[F] : ℂ) α₁ α₂ s /
            (localGLInvLPoly .split π_bc (α₁, α₂)).eval X_F) := by
  intro Z s_sat π_bc X_F
  have hmul := splitGL1_localZeta_mul_invLPoly μ hμK ρ v φ hφ1 hπ β heig α₁ α₂ s hA hB
  have hq : (Nat.card 𝓀[F] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := 𝓀[F])).ne'
  have hL_ne : (localGLInvLPoly .split π_bc (α₁, α₂)).eval X_F ≠ 0 := by
    rw [eval_localGLInvLPoly_splitBaseChange, Units.val_inv_eq_inv_val]
    have h1 : 1 - (α₁ : ℂ) * (β : ℂ) * X_F ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have hn : ‖(α₁ : ℂ) * (β : ℂ) * X_F‖ = 1 := by rw [← h, norm_one]
      linarith
    have h2 : 1 - (α₂ : ℂ) * (β : ℂ)⁻¹ * X_F ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have hn : ‖(α₂ : ℂ) * (β : ℂ)⁻¹ * X_F‖ = 1 := by rw [← h, norm_one]
      linarith
    exact mul_ne_zero h1 h2
  have hd_ne : splitU1NormalizingFactor (Nat.card 𝓀[F] : ℂ) α₁ α₂ s ≠ 0 :=
    splitU1NormalizingFactor_ne_zero hq α₁ α₂ β s hA hB
  refine ⟨hmul.1, hL_ne, hd_ne, ?_⟩
  rw [mul_div_assoc', eq_div_iff hL_ne, mul_comm _ ((localGLInvLPoly .split π_bc (α₁,
    α₂)).eval X_F)]
  exact hmul.2

private lemma inertSkewForm_conjTranspose (E : Type*) [Field E] [StarRing E] :
    (canonicalInertSkewForm 2 E 1).valᴴ = -(canonicalInertSkewForm 2 E 1).val :=
  canonicalInertSkewForm_even_conjTranspose (by decide) 1

/-- Normalized inert $U(1, 1)(E/F)$ local doubling zeta integrand
$g \mapsto f_s^0(\iota_2(g, 1)) \cdot \varphi(\rho(g) f_\alpha^0)$. -/
noncomputable def inertU11DoublingIntegrand {F E : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
    [Algebra.IsQuadraticExtension F E] [TauCeti.IsUnramified F E] [StarRing E]
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1) (hstar : ∀ z : E, star z = σ z) (α : ℂˣ)
    (φ : invariants
      ((parabolicInd (inertU11Borel E) (inertU11BorelDiagHom E)
          (inertU11BorelModulus F E) (charRep (inertU11BorelChar E α))).smoothRep.smoothDual.comp
        (inertU11OpenCompact E).toSubgroup.subtype))
    (χ₀ : ℂˣ) (s : ℂ) (δ : 𝒪[E]) (hδ : (δ : E) + star (δ : E) = 1)
    (g : U (canonicalInertSkewForm 2 E 1).val) : ℂ :=
  let hH := inertSkewForm_conjTranspose E
  let f₀ := sphericalSiegelSection (unitaryGroupNN 2 E) (siegelParabolic 2 E)
    (inertSiegelCompact 2 E) (exists_inert_siegel_iwasawa σ hσ hstar 2)
    (inertSiegelChar 2 E χ₀) (inertSiegelModulus 2 E) 2 s (inertSiegelPK_trivial χ₀ s)
  let ι₂ (x : U (canonicalInertSkewForm 2 E 1).val) :=
    cayleyDoublingEmbed (canonicalInertSkewForm 2 E 1) hH (δ : E) hδ (x, 1)
  f₀ (ι₂ g) * (φ.1 : Module.Dual ℂ _)
    ((parabolicInd (inertU11Borel E) (inertU11BorelDiagHom E)
      (inertU11BorelModulus F E) (charRep (inertU11BorelChar E α))).smoothRep g
      (inertU11SmoothSphericalVec σ hσ hstar α).1)

@[simp, grind =] theorem inertU11DoublingIntegrand_def {F E : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
    [Algebra.IsQuadraticExtension F E] [TauCeti.IsUnramified F E] [StarRing E]
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1) (hstar : ∀ z : E, star z = σ z) (α : ℂˣ)
    (φ : invariants
      ((parabolicInd (inertU11Borel E) (inertU11BorelDiagHom E)
          (inertU11BorelModulus F E) (charRep (inertU11BorelChar E α))).smoothRep.smoothDual.comp
        (inertU11OpenCompact E).toSubgroup.subtype))
    (χ₀ : ℂˣ) (s : ℂ) (δ : 𝒪[E]) (hδ : (δ : E) + star (δ : E) = 1)
    (g : U (canonicalInertSkewForm 2 E 1).val) :
    inertU11DoublingIntegrand σ hσ hstar α φ χ₀ s δ hδ g =
      sphericalSiegelSection (unitaryGroupNN 2 E) (siegelParabolic 2 E)
        (inertSiegelCompact 2 E) (exists_inert_siegel_iwasawa σ hσ hstar 2)
        (inertSiegelChar 2 E χ₀) (inertSiegelModulus 2 E) 2 s (inertSiegelPK_trivial χ₀ s)
        (cayleyDoublingEmbed (canonicalInertSkewForm 2 E 1)
          (canonicalInertSkewForm_even_conjTranspose (by decide) 1) (δ : E) hδ (g, 1)) *
      (φ.1 : Module.Dual ℂ _)
        ((parabolicInd (inertU11Borel E) (inertU11BorelDiagHom E)
          (inertU11BorelModulus F E) (charRep (inertU11BorelChar E α))).smoothRep g
          (inertU11SmoothSphericalVec σ hσ hstar α).1) := by rfl

/-- **Cleared-denominator inert $U(1, 1)(E/F)$ local doubling Euler-factor identity**:
$$L^{-1}(q_E^{-(s+1/2)}, \mathrm{BC}^{\mathrm{inert}}(\pi_\alpha) \otimes \chi_0)
\cdot Z_{\mathrm{inert}}(s, f_s^0, \Phi) = \mu(K_2) \, d_2(s, \chi_0).$$ -/
theorem inertU11_localZeta_mul_invLPoly {F E : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
    [Algebra.IsQuadraticExtension F E] [TauCeti.IsUnramified F E] [StarRing E]
    [MeasurableSpace (U (canonicalInertSkewForm 2 E 1).val)]
    [BorelSpace (U (canonicalInertSkewForm 2 E 1).val)]
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1) (hstar : ∀ z : E, star z = σ z)
    (μ : Measure (U (canonicalInertSkewForm 2 E 1).val)) [μ.IsMulLeftInvariant]
    (hμK : μ (inertU11OpenCompact E : Set (U (canonicalInertSkewForm 2 E 1).val)) ≠ ∞)
    (α : ℂˣ)
    (φ : invariants
      ((parabolicInd (inertU11Borel E) (inertU11BorelDiagHom E)
          (inertU11BorelModulus F E) (charRep (inertU11BorelChar E α))).smoothRep.smoothDual.comp
        (inertU11OpenCompact E).toSubgroup.subtype))
    (hφ1 : (φ.1 : Module.Dual ℂ _) (inertU11SmoothSphericalVec σ hσ hstar α).1 = 1)
    {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π) (χ₀ : ℂˣ) (s : ℂ)
    (hX_pos : ‖(χ₀ : ℂ) * (α : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 1))‖ < 1)
    (hX_neg : ‖(χ₀ : ℂ) * (α : ℂ)⁻¹ * (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 1))‖ < 1)
    (δ : 𝒪[E]) (hδ : (δ : E) + star (δ : E) = 1) :
    let Z := inertU11DoublingIntegrand σ hσ hstar α φ χ₀ s δ hδ
    let s_sat : LocalUnitarySatake 2 ℂ .inert :=
      SatakeOrbit.mk (W := SignedPerm (2 / 2)) (charOfTuple ![α])
    let π_bc := localBaseChange 2 1 .inert s_sat
    let X_E : ℂ := (Nat.card 𝓀[E] : ℂ) ^ (-(s + 1 / 2))
    Integrable Z μ ∧
      (localGLInvLPoly .inert π_bc χ₀).eval X_E *
          ∫ g : U (canonicalInertSkewForm 2 E 1).val, Z g ∂μ =
        (μ.real (inertU11OpenCompact E : Set (U (canonicalInertSkewForm 2 E 1).val)) : ℂ) *
          inertU11NormalizingFactor (Nat.card 𝓀[F] : ℂ) χ₀ s := by
  intro Z s_sat π_bc X_E
  have heval := inertU11_localZeta_eval σ hσ hstar μ hμK α φ hφ1 hπ χ₀ s hX_pos hX_neg δ hδ
  have hZ : Z = fun g ↦
      sphericalSiegelSection (unitaryGroupNN 2 E) (siegelParabolic 2 E)
        (inertSiegelCompact 2 E) (exists_inert_siegel_iwasawa σ hσ hstar 2)
        (inertSiegelChar 2 E χ₀) (inertSiegelModulus 2 E) 2 s (inertSiegelPK_trivial χ₀ s)
        (cayleyDoublingEmbed (canonicalInertSkewForm 2 E 1)
          (canonicalInertSkewForm_even_conjTranspose (by decide) 1) (δ : E) hδ (g, 1)) *
      (φ.1 : Module.Dual ℂ _)
        ((parabolicInd (inertU11Borel E) (inertU11BorelDiagHom E)
          (inertU11BorelModulus F E) (charRep (inertU11BorelChar E α))).smoothRep g
          (inertU11SmoothSphericalVec σ hσ hstar α).1) :=
    funext fun g ↦ inertU11DoublingIntegrand_def σ hσ hstar α φ χ₀ s δ hδ g
  refine ⟨hZ ▸ heval.1, ?_⟩
  rw [hZ, heval.2, inertU11NormalizingFactor_def]
  have hXE : X_E = (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 1)) := inert_residue_cpow_eq F E s
  have hL : (localGLInvLPoly .inert π_bc χ₀).eval X_E =
      (1 - (χ₀ : ℂ) * (α : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 1))) *
        (1 - (χ₀ : ℂ) * (α : ℂ)⁻¹ * (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 1))) := by
    rw [eval_localGLInvLPoly_inertBaseChange, Units.val_inv_eq_inv_val, hXE]
  have h1 : 1 - (χ₀ : ℂ) * (α : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 1)) ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ by
      have hn : ‖(χ₀ : ℂ) * (α : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 1))‖ = 1 := by
        rw [← h, norm_one]
      linarith
  have h2 : 1 - (χ₀ : ℂ) * (α : ℂ)⁻¹ * (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 1)) ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ by
      have hn : ‖(χ₀ : ℂ) * (α : ℂ)⁻¹ * (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 1))‖ = 1 := by
        rw [← h, norm_one]
      linarith
  rw [hL, mul_left_comm, mul_div_cancel₀ _ (mul_ne_zero h1 h2)]

/-- **Exact inert $U(1, 1)(E/F)$ doubling Euler-factor identity**:
$$Z_{\mathrm{inert}}(s, f_s^0, \Phi) = \mu(K_2) \cdot d_2(s, \chi_0) \cdot
L(s + \tfrac{1}{2}, \mathrm{BC}^{\mathrm{inert}}(\pi_\alpha) \otimes \chi_0).$$ -/
theorem inertU11_localZeta_eq_eulerFactor {F E : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
    [Algebra.IsQuadraticExtension F E] [TauCeti.IsUnramified F E] [StarRing E]
    [MeasurableSpace (U (canonicalInertSkewForm 2 E 1).val)]
    [BorelSpace (U (canonicalInertSkewForm 2 E 1).val)]
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1) (hstar : ∀ z : E, star z = σ z)
    (μ : Measure (U (canonicalInertSkewForm 2 E 1).val)) [μ.IsMulLeftInvariant]
    (hμK : μ (inertU11OpenCompact E : Set (U (canonicalInertSkewForm 2 E 1).val)) ≠ ∞)
    (α : ℂˣ)
    (φ : invariants
      ((parabolicInd (inertU11Borel E) (inertU11BorelDiagHom E)
          (inertU11BorelModulus F E) (charRep (inertU11BorelChar E α))).smoothRep.smoothDual.comp
        (inertU11OpenCompact E).toSubgroup.subtype))
    (hφ1 : (φ.1 : Module.Dual ℂ _) (inertU11SmoothSphericalVec σ hσ hstar α).1 = 1)
    {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π) (χ₀ : ℂˣ) (s : ℂ)
    (hX_pos : ‖(χ₀ : ℂ) * (α : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 1))‖ < 1)
    (hX_neg : ‖(χ₀ : ℂ) * (α : ℂ)⁻¹ * (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 1))‖ < 1)
    (δ : 𝒪[E]) (hδ : (δ : E) + star (δ : E) = 1) :
    let Z := inertU11DoublingIntegrand σ hσ hstar α φ χ₀ s δ hδ
    let s_sat : LocalUnitarySatake 2 ℂ .inert :=
      SatakeOrbit.mk (W := SignedPerm (2 / 2)) (charOfTuple ![α])
    let π_bc := localBaseChange 2 1 .inert s_sat
    let X_E : ℂ := (Nat.card 𝓀[E] : ℂ) ^ (-(s + 1 / 2))
    Integrable Z μ ∧
      (localGLInvLPoly .inert π_bc χ₀).eval X_E ≠ 0 ∧
      inertU11NormalizingFactor (Nat.card 𝓀[F] : ℂ) χ₀ s ≠ 0 ∧
      ∫ g : U (canonicalInertSkewForm 2 E 1).val, Z g ∂μ =
        (μ.real (inertU11OpenCompact E : Set (U (canonicalInertSkewForm 2 E 1).val)) : ℂ) *
          (inertU11NormalizingFactor (Nat.card 𝓀[F] : ℂ) χ₀ s /
            (localGLInvLPoly .inert π_bc χ₀).eval X_E) := by
  intro Z s_sat π_bc X_E
  have hmul := inertU11_localZeta_mul_invLPoly σ hσ hstar μ hμK α φ hφ1 hπ χ₀ s hX_pos hX_neg δ hδ
  have hXE : X_E = (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 1)) := inert_residue_cpow_eq F E s
  have hL_ne : (localGLInvLPoly .inert π_bc χ₀).eval X_E ≠ 0 := by
    rw [eval_localGLInvLPoly_inertBaseChange, Units.val_inv_eq_inv_val, hXE]
    have h1 : 1 - (χ₀ : ℂ) * (α : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 1)) ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ by
        have hn : ‖(χ₀ : ℂ) * (α : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 1))‖ = 1 := by
          rw [← h, norm_one]
        linarith
    have h2 : 1 - (χ₀ : ℂ) * (α : ℂ)⁻¹ * (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 1)) ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ by
        have hn : ‖(χ₀ : ℂ) * (α : ℂ)⁻¹ * (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 1))‖ = 1 := by
          rw [← h, norm_one]
        linarith
    exact mul_ne_zero h1 h2
  have hd_ne : inertU11NormalizingFactor (Nat.card 𝓀[F] : ℂ) χ₀ s ≠ 0 :=
    inertU11NormalizingFactor_ne_zero (one_lt_norm_natCard_residueField F) χ₀ α s hX_pos hX_neg
  refine ⟨hmul.1, hL_ne, hd_ne, ?_⟩
  rw [mul_div_assoc', eq_div_iff hL_ne, mul_comm _ ((localGLInvLPoly .inert π_bc χ₀).eval X_E)]
  exact hmul.2

/-- Formulation of `inertU11_localZeta_eq_eulerFactor` directly at `q_F ^ (-(2 * s + 1))`. -/
theorem inertU11_localZeta_eq_eulerFactor_qF {F E : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
    [Algebra.IsQuadraticExtension F E] [TauCeti.IsUnramified F E] [StarRing E]
    [MeasurableSpace (U (canonicalInertSkewForm 2 E 1).val)]
    [BorelSpace (U (canonicalInertSkewForm 2 E 1).val)]
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1) (hstar : ∀ z : E, star z = σ z)
    (μ : Measure (U (canonicalInertSkewForm 2 E 1).val)) [μ.IsMulLeftInvariant]
    (hμK : μ (inertU11OpenCompact E : Set (U (canonicalInertSkewForm 2 E 1).val)) ≠ ∞)
    (α : ℂˣ)
    (φ : invariants
      ((parabolicInd (inertU11Borel E) (inertU11BorelDiagHom E)
          (inertU11BorelModulus F E) (charRep (inertU11BorelChar E α))).smoothRep.smoothDual.comp
        (inertU11OpenCompact E).toSubgroup.subtype))
    (hφ1 : (φ.1 : Module.Dual ℂ _) (inertU11SmoothSphericalVec σ hσ hstar α).1 = 1)
    {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π) (χ₀ : ℂˣ) (s : ℂ)
    (hX_pos : ‖(χ₀ : ℂ) * (α : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 1))‖ < 1)
    (hX_neg : ‖(χ₀ : ℂ) * (α : ℂ)⁻¹ * (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 1))‖ < 1)
    (δ : 𝒪[E]) (hδ : (δ : E) + star (δ : E) = 1) :
    let Z := inertU11DoublingIntegrand σ hσ hstar α φ χ₀ s δ hδ
    let s_sat : LocalUnitarySatake 2 ℂ .inert :=
      SatakeOrbit.mk (W := SignedPerm (2 / 2)) (charOfTuple ![α])
    let π_bc := localBaseChange 2 1 .inert s_sat
    let X_F2 : ℂ := (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 1))
    Integrable Z μ ∧
      (localGLInvLPoly .inert π_bc χ₀).eval X_F2 ≠ 0 ∧
      inertU11NormalizingFactor (Nat.card 𝓀[F] : ℂ) χ₀ s ≠ 0 ∧
      ∫ g : U (canonicalInertSkewForm 2 E 1).val, Z g ∂μ =
        (μ.real (inertU11OpenCompact E : Set (U (canonicalInertSkewForm 2 E 1).val)) : ℂ) *
          (inertU11NormalizingFactor (Nat.card 𝓀[F] : ℂ) χ₀ s /
            (localGLInvLPoly .inert π_bc χ₀).eval X_F2) := by
  have heq := inertU11_localZeta_eq_eulerFactor σ hσ hstar μ hμK α φ hφ1 hπ χ₀ s hX_pos hX_neg δ hδ
  simpa only [inert_residue_cpow_eq F E s] using heq

private lemma cast_localBaseChange_eq {S : Type*} [CommMonoid S] {n : ℕ} {η : Sˣ}
    {t₁ t₂ : PlaceSplitting} (h : t₁ = t₂) (x : LocalUnitarySatake n S t₁) :
    h ▸ localBaseChange n η t₁ x = localBaseChange n η t₂ (h ▸ x) := by
  cases h
  rfl

/-- **Global split-place matching**: at any split place `v` of a global place system
`splitting : Place → PlaceSplitting`, evaluating `localGLInvLPoly` on
`globalUnramifiedBaseChange splitting 1 1 s_fam v` recovers the exact split doubling Euler
factor. -/
theorem splitGL1_localZeta_globalBaseChange_eulerFactor {Place F V : Type*}
    (splitting : Place → PlaceSplitting) (v_place : Place) (hv : splitting v_place = .split)
    (s_fam : UnitarySatakeFamily splitting 1 ℂ)
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [AddCommGroup V] [Module ℂ V]
    [MeasurableSpace (GL (Fin 1) F)] [BorelSpace (GL (Fin 1) F)]
    (μ : Measure (GL (Fin 1) F)) [μ.IsMulLeftInvariant]
    (hμK : μ (integralOpenSubgroup F 1 : Set (GL (Fin 1) F)) ≠ ∞)
    (ρ : Representation ℂ (U (splitUnitaryForm 1 F).val) V)
    (v : invariants ((ρ.comp (splitUnitaryEquivGL 1 F).symm.toMonoidHom).comp
      (integralOpenSubgroup F 1).toSubgroup.subtype))
    (φ : invariants ((Representation.smoothDual
      (ρ.comp (splitUnitaryEquivGL 1 F).symm.toMonoidHom)).comp
      (integralOpenSubgroup F 1).toSubgroup.subtype))
    (hφ1 : (φ.1 : Module.Dual ℂ V) v.1 = 1) {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π)
    (β : ℂˣ)
    (hs_v : (hv ▸ s_fam v_place : LocalUnitarySatake 1 ℂ .split) =
      SatakeOrbit.mk (W := Equiv.Perm (Fin 1)) (charOfTuple ![β]))
    (heig :
      let K₁ := integralOpenSubgroup F 1
      let _ : IsHeckeTriple (⊤ : Submonoid (GL (Fin 1) F)) K₁.toSubgroup K₁.toSubgroup :=
        OpenSubgroup.isHeckeTriple_top K₁ (isCompact_integralOpenSubgroup F 1)
      let π₁ : GL (Fin 1) F :=
        Matrix.GeneralLinearGroup.cartanDiag π (Multiplicative.ofAdd ![1])
      HeckeCosetModule.single ℂ
        (HeckeCoset.mk K₁.toSubgroup K₁.toSubgroup ⟨π₁, Submonoid.mem_top π₁⟩) 1 • v =
          (β : ℂ) • v)
    (α₁ α₂ : ℂˣ) (s : ℂ)
    (hA : ‖(α₁ : ℂ) * (β : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-(s + 1 / 2))‖ < 1)
    (hB : ‖(α₂ : ℂ) * (β : ℂ)⁻¹ * (Nat.card 𝓀[F] : ℂ) ^ (-(s + 1 / 2))‖ < 1) :
    let Z := splitGL1DoublingIntegrand ρ v φ α₁ α₂ s
    let π_v := hv ▸ globalUnramifiedBaseChange splitting 1 1 s_fam v_place
    let X_F : ℂ := (Nat.card 𝓀[F] : ℂ) ^ (-(s + 1 / 2))
    Integrable Z μ ∧
      (localGLInvLPoly .split π_v (α₁, α₂)).eval X_F ≠ 0 ∧
      splitU1NormalizingFactor (Nat.card 𝓀[F] : ℂ) α₁ α₂ s ≠ 0 ∧
      ∫ g : GL (Fin 1) F, Z g ∂μ =
        (μ.real (integralOpenSubgroup F 1 : Set (GL (Fin 1) F)) : ℂ) *
          (splitU1NormalizingFactor (Nat.card 𝓀[F] : ℂ) α₁ α₂ s /
            (localGLInvLPoly .split π_v (α₁, α₂)).eval X_F) := by
  intro Z π_v X_F
  have hpi : π_v = localBaseChange 1 1 .split
      (SatakeOrbit.mk (W := Equiv.Perm (Fin 1)) (charOfTuple ![β])) := by
    dsimp only [π_v]
    rw [globalUnramifiedBaseChange_apply, cast_localBaseChange_eq hv, hs_v]
  rw [hpi]
  exact splitGL1_localZeta_eq_eulerFactor μ hμK ρ v φ hφ1 hπ β heig α₁ α₂ s hA hB

/-- **Global inert-place matching**: at any inert place `v` of a global place system
`splitting : Place → PlaceSplitting`, evaluating `localGLInvLPoly` on
`globalUnramifiedBaseChange splitting 2 1 s_fam v` recovers the exact inert $U(1, 1)$ doubling
Euler factor. -/
theorem inertU11_localZeta_globalBaseChange_eulerFactor {Place F E : Type*}
    (splitting : Place → PlaceSplitting) (v_place : Place) (hv : splitting v_place = .inert)
    (s_fam : UnitarySatakeFamily splitting 2 ℂ)
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Algebra.IsQuadraticExtension F E]
    [TauCeti.IsUnramified F E] [StarRing E]
    [MeasurableSpace (U (canonicalInertSkewForm 2 E 1).val)]
    [BorelSpace (U (canonicalInertSkewForm 2 E 1).val)]
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1) (hstar : ∀ z : E, star z = σ z)
    (μ : Measure (U (canonicalInertSkewForm 2 E 1).val)) [μ.IsMulLeftInvariant]
    (hμK : μ (inertU11OpenCompact E : Set (U (canonicalInertSkewForm 2 E 1).val)) ≠ ∞)
    (α : ℂˣ)
    (hs_v : (hv ▸ s_fam v_place : LocalUnitarySatake 2 ℂ .inert) =
      SatakeOrbit.mk (W := SignedPerm (2 / 2)) (charOfTuple ![α]))
    (φ : invariants
      ((parabolicInd (inertU11Borel E) (inertU11BorelDiagHom E)
          (inertU11BorelModulus F E) (charRep (inertU11BorelChar E α))).smoothRep.smoothDual.comp
        (inertU11OpenCompact E).toSubgroup.subtype))
    (hφ1 : (φ.1 : Module.Dual ℂ _) (inertU11SmoothSphericalVec σ hσ hstar α).1 = 1)
    {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π) (χ₀ : ℂˣ) (s : ℂ)
    (hX_pos : ‖(χ₀ : ℂ) * (α : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 1))‖ < 1)
    (hX_neg : ‖(χ₀ : ℂ) * (α : ℂ)⁻¹ * (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 1))‖ < 1)
    (δ : 𝒪[E]) (hδ : (δ : E) + star (δ : E) = 1) :
    let Z := inertU11DoublingIntegrand σ hσ hstar α φ χ₀ s δ hδ
    let π_v := hv ▸ globalUnramifiedBaseChange splitting 2 1 s_fam v_place
    let X_E : ℂ := (Nat.card 𝓀[E] : ℂ) ^ (-(s + 1 / 2))
    Integrable Z μ ∧
      (localGLInvLPoly .inert π_v χ₀).eval X_E ≠ 0 ∧
      inertU11NormalizingFactor (Nat.card 𝓀[F] : ℂ) χ₀ s ≠ 0 ∧
      ∫ g : U (canonicalInertSkewForm 2 E 1).val, Z g ∂μ =
        (μ.real (inertU11OpenCompact E : Set (U (canonicalInertSkewForm 2 E 1).val)) : ℂ) *
          (inertU11NormalizingFactor (Nat.card 𝓀[F] : ℂ) χ₀ s /
            (localGLInvLPoly .inert π_v χ₀).eval X_E) := by
  intro Z π_v X_E
  have hpi : π_v = localBaseChange 2 1 .inert
      (SatakeOrbit.mk (W := SignedPerm (2 / 2)) (charOfTuple ![α])) := by
    dsimp only [π_v]
    rw [globalUnramifiedBaseChange_apply, cast_localBaseChange_eq hv, hs_v]
  rw [hpi]
  exact inertU11_localZeta_eq_eulerFactor σ hσ hstar μ hμK α φ hφ1 hπ χ₀ s
    hX_pos hX_neg δ hδ

/-- **Unified global place-splitting doubling Euler-factor theorem**: for any indexed family of
unramified places `splitting : Place → PlaceSplitting` with global unitary Satake families `s₁`
(for split $U_1 \simeq \mathrm{GL}_1$) and `s₂` (for inert $U(1, 1)$), every place `v_place : Place`
satisfies exact doubling Euler-factor matching against `globalUnramifiedBaseChange` in both the
split and inert cases. -/
theorem doubling_localZeta_globalBaseChange_eulerFactor {Place : Type*}
    (splitting : Place → PlaceSplitting)
    (s₁ : UnitarySatakeFamily splitting 1 ℂ) (s₂ : UnitarySatakeFamily splitting 2 ℂ)
    (v_place : Place) :
    (∀ (hv : splitting v_place = .split) (F V : Type*) [Field F] [ValuativeRel F]
      [TopologicalSpace F] [IsNonarchimedeanLocalField F] [AddCommGroup V] [Module ℂ V]
      [MeasurableSpace (GL (Fin 1) F)] [BorelSpace (GL (Fin 1) F)]
      (μ : Measure (GL (Fin 1) F)) [μ.IsMulLeftInvariant]
      (_hμK : μ (integralOpenSubgroup F 1 : Set (GL (Fin 1) F)) ≠ ∞)
      (ρ : Representation ℂ (U (splitUnitaryForm 1 F).val) V)
      (v : invariants ((ρ.comp (splitUnitaryEquivGL 1 F).symm.toMonoidHom).comp
        (integralOpenSubgroup F 1).toSubgroup.subtype))
      (φ : invariants ((Representation.smoothDual
        (ρ.comp (splitUnitaryEquivGL 1 F).symm.toMonoidHom)).comp
        (integralOpenSubgroup F 1).toSubgroup.subtype))
      (_hφ1 : (φ.1 : Module.Dual ℂ V) v.1 = 1) {π : Fˣ} (_hπ : TauCeti.IsUniformizer (K := F) π)
      (β : ℂˣ)
      (_hs_v : (hv ▸ s₁ v_place : LocalUnitarySatake 1 ℂ .split) =
        SatakeOrbit.mk (W := Equiv.Perm (Fin 1)) (charOfTuple ![β]))
      (_heig :
        let K₁ := integralOpenSubgroup F 1
        let _ : IsHeckeTriple (⊤ : Submonoid (GL (Fin 1) F)) K₁.toSubgroup K₁.toSubgroup :=
          OpenSubgroup.isHeckeTriple_top K₁ (isCompact_integralOpenSubgroup F 1)
        let π₁ : GL (Fin 1) F :=
          Matrix.GeneralLinearGroup.cartanDiag π (Multiplicative.ofAdd ![1])
        HeckeCosetModule.single ℂ
          (HeckeCoset.mk K₁.toSubgroup K₁.toSubgroup ⟨π₁, Submonoid.mem_top π₁⟩) 1 • v =
            (β : ℂ) • v)
      (α₁ α₂ : ℂˣ) (s : ℂ)
      (_hA : ‖(α₁ : ℂ) * (β : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-(s + 1 / 2))‖ < 1)
      (_hB : ‖(α₂ : ℂ) * (β : ℂ)⁻¹ * (Nat.card 𝓀[F] : ℂ) ^ (-(s + 1 / 2))‖ < 1),
      let Z := splitGL1DoublingIntegrand ρ v φ α₁ α₂ s
      let π_v := hv ▸ globalUnramifiedBaseChange splitting 1 1 s₁ v_place
      let X_F : ℂ := (Nat.card 𝓀[F] : ℂ) ^ (-(s + 1 / 2))
      Integrable Z μ ∧
        (localGLInvLPoly .split π_v (α₁, α₂)).eval X_F ≠ 0 ∧
        splitU1NormalizingFactor (Nat.card 𝓀[F] : ℂ) α₁ α₂ s ≠ 0 ∧
        ∫ g : GL (Fin 1) F, Z g ∂μ =
          (μ.real (integralOpenSubgroup F 1 : Set (GL (Fin 1) F)) : ℂ) *
            (splitU1NormalizingFactor (Nat.card 𝓀[F] : ℂ) α₁ α₂ s /
              (localGLInvLPoly .split π_v (α₁, α₂)).eval X_F)) ∧
    (∀ (hv : splitting v_place = .inert) (F E : Type*) [Field F] [ValuativeRel F]
      [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E]
      [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
      [Algebra.IsQuadraticExtension F E] [TauCeti.IsUnramified F E] [StarRing E]
      [MeasurableSpace (U (canonicalInertSkewForm 2 E 1).val)]
      [BorelSpace (U (canonicalInertSkewForm 2 E 1).val)]
      (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1) (hstar : ∀ z : E, star z = σ z)
      (μ : Measure (U (canonicalInertSkewForm 2 E 1).val)) [μ.IsMulLeftInvariant]
      (_hμK : μ (inertU11OpenCompact E : Set (U (canonicalInertSkewForm 2 E 1).val)) ≠ ∞)
      (α : ℂˣ)
      (_hs_v : (hv ▸ s₂ v_place : LocalUnitarySatake 2 ℂ .inert) =
        SatakeOrbit.mk (W := SignedPerm (2 / 2)) (charOfTuple ![α]))
      (φ : invariants
        ((parabolicInd (inertU11Borel E) (inertU11BorelDiagHom E)
            (inertU11BorelModulus F E) (charRep (inertU11BorelChar E α))).smoothRep.smoothDual.comp
          (inertU11OpenCompact E).toSubgroup.subtype))
      (_hφ1 : (φ.1 : Module.Dual ℂ _) (inertU11SmoothSphericalVec σ hσ hstar α).1 = 1)
      {π : Fˣ} (_hπ : TauCeti.IsUniformizer (K := F) π) (χ₀ : ℂˣ) (s : ℂ)
      (_hX_pos : ‖(χ₀ : ℂ) * (α : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 1))‖ < 1)
      (_hX_neg : ‖(χ₀ : ℂ) * (α : ℂ)⁻¹ * (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 1))‖ < 1)
      (δ : 𝒪[E]) (hδ : (δ : E) + star (δ : E) = 1),
      let Z := inertU11DoublingIntegrand σ hσ hstar α φ χ₀ s δ hδ
      let π_v := hv ▸ globalUnramifiedBaseChange splitting 2 1 s₂ v_place
      let X_E : ℂ := (Nat.card 𝓀[E] : ℂ) ^ (-(s + 1 / 2))
      Integrable Z μ ∧
        (localGLInvLPoly .inert π_v χ₀).eval X_E ≠ 0 ∧
        inertU11NormalizingFactor (Nat.card 𝓀[F] : ℂ) χ₀ s ≠ 0 ∧
        ∫ g : U (canonicalInertSkewForm 2 E 1).val, Z g ∂μ =
          (μ.real (inertU11OpenCompact E : Set (U (canonicalInertSkewForm 2 E 1).val)) : ℂ) *
            (inertU11NormalizingFactor (Nat.card 𝓀[F] : ℂ) χ₀ s /
              (localGLInvLPoly .inert π_v χ₀).eval X_E)) := by
  refine ⟨?_, ?_⟩
  · intro hv F V _ _ _ _ _ _ _ _ μ _ hμK ρ v φ hφ1 π hπ β hs_v heig α₁ α₂ s hA hB
    exact splitGL1_localZeta_globalBaseChange_eulerFactor splitting v_place hv s₁ μ hμK ρ v φ
      hφ1 hπ β hs_v heig α₁ α₂ s hA hB
  · intro hv F E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ σ hσ hstar μ _ hμK α hs_v φ hφ1 π hπ χ₀ s
      hX_pos hX_neg δ hδ
    exact inertU11_localZeta_globalBaseChange_eulerFactor splitting v_place hv s₂ σ hσ hstar μ
      hμK α hs_v φ hφ1 hπ χ₀ s hX_pos hX_neg δ hδ

end DoublingEulerFactor

/-! ### Section 4: Non-Vacuous Dyadic $p = 2$ Euler-Factor Witnesses -/

section Witnesses

/-- Non-degenerate $p = 2$ split $\mathrm{GL}_1(\mathbb{Q}_2)$ Euler-factor witness at
$\beta = 1$, $\alpha_1 = \alpha_2 = 1$, $s = 1/2$: the normalized doubling zeta integral equals the
exact base-change Euler factor $L(1, \mathrm{BC}^{\mathrm{split}}(1)) = 4$. -/
theorem witness_splitGL1_eulerFactor_padic :
    let _ : MeasurableSpace (GL (Fin 1) ℚ_[2]) := borel _
    let π_bc := localBaseChange 1 1 .split
      (SatakeOrbit.mk (W := Equiv.Perm (Fin 1)) (charOfTuple ![(1 : ℂˣ)]))
    let X_F : ℂ := (Nat.card 𝓀[ℚ_[2]] : ℂ) ^ (-((1 / 2 : ℂ) + 1 / 2))
    ∃ (μ : Measure (GL (Fin 1) ℚ_[2])),
      μ.IsMulLeftInvariant ∧
      μ.real (integralOpenSubgroup ℚ_[2] 1 : Set (GL (Fin 1) ℚ_[2])) = 1 ∧
      let ρ := Representation.trivial ℂ (U (splitUnitaryForm 1 ℚ_[2]).val) ℂ
      let v : invariants ((ρ.comp (splitUnitaryEquivGL 1 ℚ_[2]).symm.toMonoidHom).comp
          (integralOpenSubgroup ℚ_[2] 1).toSubgroup.subtype) :=
        ⟨(1 : ℂ), (Representation.mem_invariants _ _).mpr fun _ ↦ rfl⟩
      ∃ (φ : invariants ((Representation.smoothDual
          (ρ.comp (splitUnitaryEquivGL 1 ℚ_[2]).symm.toMonoidHom)).comp
          (integralOpenSubgroup ℚ_[2] 1).toSubgroup.subtype)),
        (φ.1 : Module.Dual ℂ ℂ) v.1 = 1 ∧
        let I := ∫ g : GL (Fin 1) ℚ_[2],
          (sphericalSiegelSection (unitaryGroupNN 1 (SwapProd ℚ_[2]))
              (siegelParabolic 1 (SwapProd ℚ_[2])) (splitSiegelCompact 1 ℚ_[2])
              exists_split_siegel_iwasawa (splitSiegelChar 1 ℚ_[2] 1 1)
              (splitSiegelModulus 1 ℚ_[2]) 1 (1 / 2 : ℂ) (splitSiegelPK_trivial 1 1 (1 / 2 : ℂ)))
            (cayleyDoublingEmbed (splitUnitaryForm 1 ℚ_[2])
              (conjTranspose_splitUnitaryForm 1 ℚ_[2])
              (splitTraceOne ℚ_[2]) (splitTraceOne_add_star ℚ_[2])
              ((splitUnitaryEquivGL 1 ℚ_[2]).symm g, 1)) *
          (φ.1 : Module.Dual ℂ ℂ) (ρ ((splitUnitaryEquivGL 1 ℚ_[2]).symm g) v.1) ∂μ
        I = (μ.real (integralOpenSubgroup ℚ_[2] 1 : Set (GL (Fin 1) ℚ_[2])) : ℂ) *
              (splitU1NormalizingFactor (Nat.card 𝓀[ℚ_[2]] : ℂ) 1 1 (1 / 2 : ℂ) /
                (localGLInvLPoly .split π_bc (1, 1)).eval X_F) ∧
          I / ((μ.real (integralOpenSubgroup ℚ_[2] 1 : Set (GL (Fin 1) ℚ_[2])) : ℂ) *
              splitU1NormalizingFactor (Nat.card 𝓀[ℚ_[2]] : ℂ) 1 1 (1 / 2 : ℂ)) = 4 ∧
          ((localGLInvLPoly .split π_bc (1, 1)).eval X_F)⁻¹ = 4 := by
  let _ : MeasurableSpace (GL (Fin 1) ℚ_[2]) := borel _
  rcases witness_splitGL1_localZeta_padic with ⟨μ, hμ_inv, hμ_real, φ, hφ1, hint⟩
  refine ⟨μ, hμ_inv, hμ_real, φ, hφ1, ?_⟩
  have hq : (Nat.card 𝓀[ℚ_[2]] : ℂ) = 2 := by
    rw [Padic.natCard_residueField]; norm_num
  have hXF : (Nat.card 𝓀[ℚ_[2]] : ℂ) ^ (-((1 / 2 : ℂ) + 1 / 2)) = 1 / 2 := by
    rw [hq, show -((1 / 2 : ℂ) + 1 / 2) = ((-1 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast]
    norm_num
  have hL : (localGLInvLPoly .split
      (localBaseChange 1 1 .split (SatakeOrbit.mk (W := Equiv.Perm (Fin 1)) (charOfTuple ![1])))
      (1, 1)).eval ((Nat.card 𝓀[ℚ_[2]] : ℂ) ^ (-((1 / 2 : ℂ) + 1 / 2))) = 1 / 4 := by
    rw [eval_localGLInvLPoly_splitBaseChange, Units.val_inv_eq_inv_val, hXF]
    norm_num
  have hd : splitU1NormalizingFactor (Nat.card 𝓀[ℚ_[2]] : ℂ) 1 1 (1 / 2 : ℂ) = 3 / 4 := by
    rw [splitU1NormalizingFactor_def, hq,
      show -(2 * (1 / 2 : ℂ) + 1) = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [hint, hμ_real, hd, hL]; norm_num
  · rw [hint, hμ_real, hd]; norm_num
  · rw [hL]; norm_num

/-- Non-degenerate dyadic ($p = 2$, residue characteristic $2$) inert
$U(1, 1)(\mathbb{Q}_2(\sqrt{5})/\mathbb{Q}_2)$ Euler-factor witness at $\alpha = 1$, $\chi_0 = 1$,
$s = 0$: the normalized doubling zeta integral equals the exact base-change Euler factor
$L(1/2, \mathrm{BC}^{\mathrm{inert}}(1)) = 4$. -/
theorem witness_inertU11_eulerFactor_dyadic :
    let π_bc := localBaseChange 2 1 .inert
      (SatakeOrbit.mk (W := SignedPerm (2 / 2)) (charOfTuple ![(1 : ℂˣ)]))
    let X_E : ℂ := (Nat.card 𝓀[TauCeti.DyadicSqrtFive] : ℂ) ^ (-((0 : ℂ) + 1 / 2))
    ∃ (starE : StarRing TauCeti.DyadicSqrtFive)
      (hstar : ∀ x : TauCeti.DyadicSqrtFive, @Star.star _ starE.toStar x =
        TauCeti.frobeniusAlgEquiv (K := ℚ_[2]) (L := TauCeti.DyadicSqrtFive) x),
      let _ := starE
      let _ : MeasurableSpace (U (canonicalInertSkewForm 2 TauCeti.DyadicSqrtFive 1).val) :=
        borel _
      ∃ (μ : Measure (U (canonicalInertSkewForm 2 TauCeti.DyadicSqrtFive 1).val))
        (_hμ : μ.IsMulLeftInvariant)
        (hH : (canonicalInertSkewForm 2 TauCeti.DyadicSqrtFive 1).valᴴ =
          -(canonicalInertSkewForm 2 TauCeti.DyadicSqrtFive 1).val)
        (δ : 𝒪[TauCeti.DyadicSqrtFive]) (hδ : (δ : TauCeti.DyadicSqrtFive) +
          star (δ : TauCeti.DyadicSqrtFive) = 1),
        let σ := TauCeti.frobeniusAlgEquiv (K := ℚ_[2]) (L := TauCeti.DyadicSqrtFive)
        μ.real (inertU11OpenCompact TauCeti.DyadicSqrtFive :
          Set (U (canonicalInertSkewForm 2 TauCeti.DyadicSqrtFive 1).val)) = 1 ∧
        ∃ φ : invariants
            ((parabolicInd (inertU11Borel TauCeti.DyadicSqrtFive)
                (inertU11BorelDiagHom TauCeti.DyadicSqrtFive)
                (inertU11BorelModulus ℚ_[2] TauCeti.DyadicSqrtFive)
                (charRep (inertU11BorelChar TauCeti.DyadicSqrtFive 1))).smoothRep.smoothDual.comp
              (inertU11OpenCompact TauCeti.DyadicSqrtFive).toSubgroup.subtype),
          (φ.1 : Module.Dual ℂ _)
            (inertU11SmoothSphericalVec σ dyadic_frobenius_ne_one hstar 1).1 = 1 ∧
          let I := ∫ g : U (canonicalInertSkewForm 2 TauCeti.DyadicSqrtFive 1).val,
            (sphericalSiegelSection (unitaryGroupNN 2 TauCeti.DyadicSqrtFive)
                (siegelParabolic 2 TauCeti.DyadicSqrtFive)
                (inertSiegelCompact 2 TauCeti.DyadicSqrtFive)
                (exists_inert_siegel_iwasawa σ dyadic_frobenius_ne_one hstar 2)
                (inertSiegelChar 2 TauCeti.DyadicSqrtFive 1)
                (inertSiegelModulus 2 TauCeti.DyadicSqrtFive) 2 0
                (inertSiegelPK_trivial 1 0))
              (cayleyDoublingEmbed (canonicalInertSkewForm 2 TauCeti.DyadicSqrtFive 1) hH
                (δ : _) hδ (g, 1)) *
            (φ.1 : Module.Dual ℂ _)
              ((parabolicInd (inertU11Borel TauCeti.DyadicSqrtFive)
                (inertU11BorelDiagHom TauCeti.DyadicSqrtFive)
                (inertU11BorelModulus ℚ_[2] TauCeti.DyadicSqrtFive)
                (charRep (inertU11BorelChar TauCeti.DyadicSqrtFive 1))).smoothRep g
                (inertU11SmoothSphericalVec σ dyadic_frobenius_ne_one hstar 1).1) ∂μ
          I = (μ.real (inertU11OpenCompact TauCeti.DyadicSqrtFive :
                  Set (U (canonicalInertSkewForm 2 TauCeti.DyadicSqrtFive 1).val)) : ℂ) *
                (inertU11NormalizingFactor (Nat.card 𝓀[ℚ_[2]] : ℂ) 1 0 /
                  (localGLInvLPoly .inert π_bc 1).eval X_E) ∧
            I / ((μ.real (inertU11OpenCompact TauCeti.DyadicSqrtFive :
                    Set (U (canonicalInertSkewForm 2 TauCeti.DyadicSqrtFive 1).val)) : ℂ) *
                inertU11NormalizingFactor (Nat.card 𝓀[ℚ_[2]] : ℂ) 1 0) = 4 ∧
            ((localGLInvLPoly .inert π_bc 1).eval X_E)⁻¹ = 4 := by
  have hw := witness_inertU11_localZeta_dyadic
  let starE := hw.choose
  have hw1 := hw.choose_spec
  let hstar := hw1.choose
  let _ := starE
  let _ : MeasurableSpace (U (canonicalInertSkewForm 2 TauCeti.DyadicSqrtFive 1).val) := borel _
  have hw2 := hw1.choose_spec
  dsimp only at hw2
  let μ := hw2.choose
  have hw3 := hw2.choose_spec
  let hμ := hw3.choose
  have hw4 := hw3.choose_spec
  let hH := hw4.choose
  have hw5 := hw4.choose_spec
  let δ := hw5.choose
  have hw6 := hw5.choose_spec
  let hδ := hw6.choose
  have hw7 := hw6.choose_spec
  have hμ_real := hw7.1
  have hw8 := hw7.2
  let φ := hw8.choose
  have hw9 := hw8.choose_spec
  have hφ1 := hw9.1
  have hint := hw9.2
  refine ⟨starE, hstar, μ, hμ, hH, δ, hδ, hμ_real, φ, hφ1, ?_⟩
  have hq : (Nat.card 𝓀[ℚ_[2]] : ℂ) = 2 := by
    rw [Padic.natCard_residueField]; norm_num
  have hXE : (Nat.card 𝓀[TauCeti.DyadicSqrtFive] : ℂ) ^ (-((0 : ℂ) + 1 / 2)) = 1 / 2 := by
    rw [inert_residue_cpow_eq ℚ_[2] TauCeti.DyadicSqrtFive 0, hq,
      show -(2 * (0 : ℂ) + 1) = ((-1 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast]
    norm_num
  have hL : (localGLInvLPoly .inert
      (localBaseChange 2 1 .inert
        (SatakeOrbit.mk (W := SignedPerm (2 / 2)) (charOfTuple ![1])))
      1).eval ((Nat.card 𝓀[TauCeti.DyadicSqrtFive] : ℂ) ^ (-((0 : ℂ) + 1 / 2))) = 1 / 4 := by
    rw [eval_localGLInvLPoly_inertBaseChange, Units.val_inv_eq_inv_val, hXE]
    norm_num
  have hd : inertU11NormalizingFactor (Nat.card 𝓀[ℚ_[2]] : ℂ) 1 0 = 9 / 8 := by
    rw [inertU11NormalizingFactor_def, hq,
      show -(2 * (0 : ℂ) + 1) = ((-1 : ℤ) : ℂ) by norm_num,
      show -(2 * (0 : ℂ) + 2) = ((-2 : ℤ) : ℂ) by norm_num,
      Complex.cpow_intCast, Complex.cpow_intCast]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [hint, hμ_real, hd, hL]; norm_num
  · rw [hint, hμ_real, hd]; norm_num
  · rw [hL]; norm_num

end Witnesses

end UnitaryDoubling
