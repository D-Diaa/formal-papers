module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.RingTheory.FormalGroup.Height.Ideal
public import TauCeti.RingTheory.FormalGroup.LazardRing.Basic
public import TauCeti.RingTheory.FormalGroup.Logarithm.Basic
public import TauCeti.RingTheory.FormalGroup.ZSMul

import TauCeti.RingTheory.FormalGroup.Logarithm.InfiniteHeight
import TauCeti.RingTheory.FormalGroup.Logarithm.Naturality

/-!
# Interoperability Bridge: Formal Logarithms, the Lazard Ring, and Height Stratification

This module develops an interoperability bridge connecting the three pillars of one-dimensional
formal group theory over commutative rings and fields:

1. **Invariant Differential Pullback & Logarithm Naturality**:
   - Over an arbitrary commutative ring `R` (with no characteristic or torsion assumptions), any
     homomorphism `f : TauCeti.FormalGroupHom F G` pulls back the normalized invariant differential
     `ω_G = P_G(T) dT` to `f'(0) · ω_F`, i.e.
     `PowerSeries.subst f.toPowerSeries G.invariantDifferential *`
     `PowerSeries.derivative f.toPowerSeries =`
     `PowerSeries.coeff 1 f.toPowerSeries • F.invariantDifferential`
     (`formalGroupHom_invariantDifferential_pullback`).
   - Over any `ℚ`-algebra `R`, integrating this pullback identity yields naturality of the formal
     logarithm
     `PowerSeries.subst f.toPowerSeries G.log = PowerSeries.coeff 1 f.toPowerSeries • F.log`
     (`formalGroupHom_log_comp_eq`), exponential conjugation
     `f.toPowerSeries = PowerSeries.subst (PowerSeries.coeff 1 f.toPowerSeries • F.log) G.exp`,
     injectivity and bijectivity of `PowerSeries.coeff 1` (`formalGroupHom_coeff_one_injective`
     and `formalGroupHomEquivCoeffOne`), and Honda's theorem that every formal group law over a
     `ℚ`-algebra admits a unique strict isomorphism to `𝔾ₐ`
     (`hondaLogarithm_iso_additiveOverQAlgebra`), inducing a canonical strict isomorphism
     `strictIsoOverRatAlgebra F G` between any two formal group laws over `R`.

2. **Lazard Universal Ring Specialization & Height-Ideal Stratification**:
   - Over any commutative ring `R`, every commutative formal group law `F` is classified by a
     unique ring homomorphism `lazardLift F : TauCeti.LazardRing →+* R`
     (`lazardUniversal_classify_oneDimLaw`), with explicit generator evaluations on `𝔾ₐ` and `𝔾ₘ`
     (`lazardLift_additive_mk_X`, `lazardLift_multiplicative_mk_X`) and full specialization
     compatibility for `invariantDifferential`, `log`, `nsmulSeries`, `zsmulSeries`, and
     `heightIdeal`.
   - The `n`-th height ideal `F.heightIdeal p n` vanishes if and only if the universal `n`-th
     height ideal lies in `RingHom.ker (lazardLift F)` (`heightIdeal_map_eq_bot_iff_le_ker`). Over
     a field `K` of prime characteristic `p`, this gives a complete kernel stratification of the
     height: `(n : ℕ∞) ≤ F.height p`, `F.height p = h`, and `F.height p = ⊤` are characterized by
     containment of the universal height ideals in `RingHom.ker (lazardLift F)`.

3. **Height Invariance, Additive/Multiplicative Dichotomy, and Witnesses**:
   - Height is invariant under formal group isomorphisms (`height_invariant_of_formalGroupIso`),
     nonzero homomorphisms (`height_invariant_of_formalGroupHom_ne_zero`), coordinate changes
     (`height_invariant_of_coordinateChange`), and field extensions
     (`height_invariant_of_fieldMap`), while strict isomorphisms preserve the leading `p`-series
     coefficient `coeff (p ^ h) (F.nsmulSeries p)` (`strictIso_coeff_nsmulSeries_eq`).
   - Over any field `K` of prime characteristic `p`, `𝔾ₘ` has height `1`
     (`multiplicativeFormalGroup_height_one`) and `𝔾ₐ` has height `⊤`, so `𝔾ₘ` and `𝔾ₐ` are
     never isomorphic (`isEmpty_formalGroupIso_multiplicative_additive`), whereas a commutative
     formal group law has height `⊤` if and only if it is strictly isomorphic to `𝔾ₐ`.
   - Concrete witnesses over `ℚ` (`witness_rat_logIso_and_lazard`) and over `ZMod p`
     (`witness_zmod_height_dichotomy`).

All results are proved under standard Lean axioms.
-/

public section

namespace RingTheory.FormalGroupInterop

open MvPowerSeries

/-! ## Section 1: Invariant Differential Pullback & Logarithm Naturality -/

private theorem subst_zero_X_pderiv {R : Type*} [CommRing R] (G : FormalGroup R)
    {g : PowerSeries R} (hg : PowerSeries.HasSubst g) :
    PowerSeries.subst g G.invariantDifferential *
        MvPowerSeries.subst ![0, g] (MvPowerSeries.pderiv 0 G.toPowerSeries) =
      1 := by
  have h1 := congrArg (PowerSeries.subst g) G.invariantDifferential_mul_subst_pderiv
  rw [PowerSeries.subst_mul hg, PowerSeries.subst_one] at h1
  have ha : MvPowerSeries.HasSubst (![0, PowerSeries.X] : Fin 2 → PowerSeries R) :=
    MvPowerSeries.HasSubst.zero_X
  have hsub :
      PowerSeries.subst g
          (MvPowerSeries.subst (![0, PowerSeries.X] : Fin 2 → PowerSeries R)
            (MvPowerSeries.pderiv 0 G.toPowerSeries)) =
        MvPowerSeries.subst ![0, g] (MvPowerSeries.pderiv 0 G.toPowerSeries) := by
    rw [PowerSeries.subst_def, MvPowerSeries.subst_comp_subst_apply ha hg.const]
    congr 1
    funext s
    fin_cases s
    · simpa using map_zero (MvPowerSeries.substAlgHom (R := R) hg.const)
    · simp [← PowerSeries.subst_def, PowerSeries.subst_X hg]
  rwa [hsub] at h1

/-- **Pullback of the normalized invariant differential** over an arbitrary commutative ring `R`:
for any formal group homomorphism `f : TauCeti.FormalGroupHom F G`,
`ω_G(f(T)) · f'(T) = f'(0) · ω_F(T)`. -/
theorem formalGroupHom_invariantDifferential_pullback {R : Type*} [CommRing R]
    {F G : FormalGroup R} (f : TauCeti.FormalGroupHom F G) :
    PowerSeries.subst f.toPowerSeries G.invariantDifferential *
        PowerSeries.derivative f.toPowerSeries =
      PowerSeries.coeff 1 f.toPowerSeries • F.invariantDifferential := by
  have hF : PowerSeries.HasSubst F.toPowerSeries :=
    .of_constantCoeff_zero F.zero_constantCoeff
  set u : Fin 2 → MvPowerSeries (Fin 2) R := fun i ↦ f.toPowerSeries.toMvPowerSeries i
  have hu : MvPowerSeries.HasSubst u :=
    MvPowerSeries.HasSubst.toMvPowerSeries f.zero_constantCoeff
  have hd := congrArg (MvPowerSeries.pderiv (R := R) 0) f.hom
  rw [PowerSeries.pderiv_subst hF f.toPowerSeries 0,
    MvPowerSeries.pderiv_subst hu G.toPowerSeries 0, Fin.sum_univ_two] at hd
  have hu0 : MvPowerSeries.pderiv 0 (u 0) =
      PowerSeries.subst (MvPowerSeries.X 0) (PowerSeries.derivative f.toPowerSeries) := by
    dsimp only [u]
    rw [PowerSeries.toMvPowerSeries_eq_subst,
      PowerSeries.pderiv_subst (PowerSeries.HasSubst.X 0), MvPowerSeries.pderiv_X_self, mul_one]
  have hu1 : MvPowerSeries.pderiv 0 (u 1) = 0 := by
    dsimp only [u]
    rw [PowerSeries.toMvPowerSeries_eq_subst,
      PowerSeries.pderiv_subst (PowerSeries.HasSubst.X 1),
      MvPowerSeries.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero]
  rw [hu0, hu1, mul_zero, add_zero] at hd
  set a : Fin 2 → PowerSeries R := ![0, PowerSeries.X]
  have ha : MvPowerSeries.HasSubst a := MvPowerSeries.HasSubst.zero_X
  have hs := congrArg (MvPowerSeries.subst a) hd
  rw [MvPowerSeries.subst_mul ha, MvPowerSeries.subst_mul ha,
    MvPowerSeries.subst_powerSeriesSubst ha hF, F.zero_add PowerSeries.HasSubst.X',
    PowerSeries.X_subst, MvPowerSeries.subst_comp_subst_apply hu ha,
    MvPowerSeries.subst_powerSeriesSubst ha (PowerSeries.HasSubst.X 0),
    MvPowerSeries.subst_X ha] at hs
  have hua : (fun i ↦ MvPowerSeries.subst a (u i)) = ![0, f.toPowerSeries] := by
    funext i
    fin_cases i
    · change MvPowerSeries.subst a (f.toPowerSeries.toMvPowerSeries 0) = 0
      rw [PowerSeries.toMvPowerSeries_eq_subst,
        MvPowerSeries.subst_powerSeriesSubst ha (PowerSeries.HasSubst.X 0),
        MvPowerSeries.subst_X ha]
      simp [a, f.zero_constantCoeff]
    · change MvPowerSeries.subst a (f.toPowerSeries.toMvPowerSeries 1) = f.toPowerSeries
      rw [PowerSeries.toMvPowerSeries_eq_subst,
        MvPowerSeries.subst_powerSeriesSubst ha (PowerSeries.HasSubst.X 1),
        MvPowerSeries.subst_X ha]
      simp [a, PowerSeries.X_subst]
  have hf1 : PowerSeries.subst (0 : PowerSeries R) (PowerSeries.derivative f.toPowerSeries) =
      PowerSeries.C (PowerSeries.coeff 1 f.toPowerSeries) := by
    rw [PowerSeries.subst_zero_eq_C_constantCoeff,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative]
    simp
    rfl
  have ha0 : a 0 = 0 := rfl
  rw [hua, ha0, hf1] at hs
  have hG := subst_zero_X_pderiv G f.hasSubst
  have hF' := F.invariantDifferential_mul_subst_pderiv
  calc PowerSeries.subst f.toPowerSeries G.invariantDifferential *
        PowerSeries.derivative f.toPowerSeries
      = PowerSeries.subst f.toPowerSeries G.invariantDifferential *
          (PowerSeries.derivative f.toPowerSeries *
            MvPowerSeries.subst ![0, PowerSeries.X] (MvPowerSeries.pderiv 0 F.toPowerSeries)) *
          F.invariantDifferential := by
        rw [mul_assoc, mul_assoc, mul_comm _ F.invariantDifferential, hF', mul_one]
    _ = (PowerSeries.subst f.toPowerSeries G.invariantDifferential *
          MvPowerSeries.subst ![0, f.toPowerSeries] (MvPowerSeries.pderiv 0 G.toPowerSeries)) *
          PowerSeries.C (PowerSeries.coeff 1 f.toPowerSeries) * F.invariantDifferential := by
        rw [hs]
        ring
    _ = PowerSeries.coeff 1 f.toPowerSeries • F.invariantDifferential := by
        rw [hG, one_mul, PowerSeries.smul_eq_C_mul]

/-- **Logarithm composition along formal group homomorphisms**: for any `ℚ`-algebra `R` and any
homomorphism `f : TauCeti.FormalGroupHom F G`,
`PowerSeries.subst f.toPowerSeries G.log = PowerSeries.coeff 1 f.toPowerSeries • F.log`. -/
theorem formalGroupHom_log_comp_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    {F G : FormalGroup R} (f : TauCeti.FormalGroupHom F G) :
    PowerSeries.subst f.toPowerSeries G.log =
      PowerSeries.coeff 1 f.toPowerSeries • F.log :=
  f.subst_log

/-- Differentiating `log_G(f(T))` recovers the invariant-differential pullback
`f'(0) · ω_F(T)`. -/
theorem derivative_subst_log_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    {F G : FormalGroup R} (f : TauCeti.FormalGroupHom F G) :
    PowerSeries.derivative (PowerSeries.subst f.toPowerSeries G.log) =
      PowerSeries.coeff 1 f.toPowerSeries • F.invariantDifferential := by
  rw [PowerSeries.derivative_subst f.hasSubst, G.derivative_log]
  exact formalGroupHom_invariantDifferential_pullback f

/-- Composition with the logarithm homomorphism `G.logHom` on the left scales `F.logHom` by
`PowerSeries.coeff 1 f.toPowerSeries`. -/
theorem logHom_comp_toPowerSeries {R : Type*} [CommRing R] [Algebra ℚ R]
    {F G : FormalGroup R} (f : TauCeti.FormalGroupHom F G) :
    (G.logHom.comp f).toPowerSeries =
      PowerSeries.coeff 1 f.toPowerSeries • F.logHom.toPowerSeries := by
  simpa using formalGroupHom_log_comp_eq f

/-- **Exponential conjugation for homomorphisms**: over any `ℚ`-algebra `R`, every formal group
homomorphism `f : TauCeti.FormalGroupHom F G` satisfies
`f.toPowerSeries = PowerSeries.subst (PowerSeries.coeff 1 f.toPowerSeries • F.log) G.exp`. -/
theorem formalGroupHom_toPowerSeries_eq_subst_exp {R : Type*} [CommRing R] [Algebra ℚ R]
    {F G : FormalGroup R} (f : TauCeti.FormalGroupHom F G) :
    f.toPowerSeries =
      PowerSeries.subst (PowerSeries.coeff 1 f.toPowerSeries • F.log) G.exp :=
  f.toPowerSeries_eq_subst_exp

/-- **Exponential naturality**: over any `ℚ`-algebra `R`, a formal group homomorphism
`f : TauCeti.FormalGroupHom F G` satisfies `f(exp_F(T)) = exp_G(f'(0) · T)`. -/
theorem subst_exp_formalGroupHom {R : Type*} [CommRing R] [Algebra ℚ R]
    {F G : FormalGroup R} (f : TauCeti.FormalGroupHom F G) :
    PowerSeries.subst F.exp f.toPowerSeries =
      PowerSeries.subst (PowerSeries.coeff 1 f.toPowerSeries • PowerSeries.X) G.exp :=
  f.subst_exp_toPowerSeries

/-- Over a `ℚ`-algebra `R`, a homomorphism of formal group laws is uniquely determined by its
linear coefficient `PowerSeries.coeff 1 f.toPowerSeries`. -/
theorem formalGroupHom_coeff_one_injective {R : Type*} [CommRing R] [Algebra ℚ R]
    (F G : FormalGroup R) :
    Function.Injective
      (fun f : TauCeti.FormalGroupHom F G ↦ PowerSeries.coeff 1 f.toPowerSeries) :=
  TauCeti.FormalGroupHom.coeff_one_injective

/-- Over a `ℚ`-algebra `R`, formal group homomorphisms `TauCeti.FormalGroupHom F G` are in
canonical bijection with their linear coefficients in `R`. -/
@[expose]
noncomputable def formalGroupHomEquivCoeffOne {R : Type*} [CommRing R] [Algebra ℚ R]
    (F G : FormalGroup R) : TauCeti.FormalGroupHom F G ≃ R where
  toFun f := PowerSeries.coeff 1 f.toPowerSeries
  invFun c := G.expHom.comp
    { toPowerSeries := c • F.log
      zero_constantCoeff := by simp
      hom := TauCeti.FormalGroupHom.hom_additive_iff.mpr
        (F.subst_toPowerSeries_eq_add_iff.mpr ⟨c, rfl⟩) }
  left_inv f := by
    ext1
    have h := (G.logHom.comp f).toPowerSeries_eq_coeff_one_smul_log
    rw [TauCeti.FormalGroupHom.coeff_one_comp, FormalGroup.logHom_toPowerSeries,
      FormalGroup.coeff_one_log, one_mul] at h
    simp only [TauCeti.FormalGroupHom.comp_toPowerSeries, FormalGroup.logHom_toPowerSeries] at h
    have h2 := congrArg (fun s ↦ PowerSeries.subst s G.exp) h
    rw [G.subst_subst_log_exp f.hasSubst] at h2
    simpa [TauCeti.FormalGroupHom.comp_toPowerSeries, FormalGroup.expHom_toPowerSeries] using
      h2.symm
  right_inv c := by
    simp only [TauCeti.FormalGroupHom.comp_toPowerSeries, FormalGroup.expHom_toPowerSeries]
    rw [PowerSeries.coeff_one_subst (by simp)]
    simp

/-- The forward map of `formalGroupHomEquivCoeffOne` extracts `PowerSeries.coeff 1`. -/
@[simp]
theorem formalGroupHomEquivCoeffOne_apply {R : Type*} [CommRing R] [Algebra ℚ R]
    (F G : FormalGroup R) (f : TauCeti.FormalGroupHom F G) :
    formalGroupHomEquivCoeffOne F G f = PowerSeries.coeff 1 f.toPowerSeries :=
  rfl

/-- The inverse of `formalGroupHomEquivCoeffOne` sends `c : R` to the homomorphism with
underlying series `PowerSeries.subst (c • F.log) G.exp`. -/
@[simp]
theorem formalGroupHomEquivCoeffOne_symm_toPowerSeries {R : Type*} [CommRing R] [Algebra ℚ R]
    (F G : FormalGroup R) (c : R) :
    ((formalGroupHomEquivCoeffOne F G).symm c).toPowerSeries =
      PowerSeries.subst (c • F.log) G.exp := by
  simp [formalGroupHomEquivCoeffOne]

/-- **Honda's logarithm isomorphism over a `ℚ`-algebra**: over any `ℚ`-algebra `R` and for any
formal group law `F : FormalGroup R`, there exists a unique strict isomorphism from `F` to the
additive formal group law `FormalGroup.𝔾ₐ`, realized by `F.logIso`. -/
theorem hondaLogarithm_iso_additiveOverQAlgebra {R : Type*} [CommRing R] [Algebra ℚ R]
    (F : FormalGroup R) :
    ∃! e : TauCeti.FormalGroupIso F (FormalGroup.𝔾ₐ (R := R)), e.IsStrict :=
  ⟨F.logIso, inferInstance, fun e he ↦ @FormalGroup.eq_logIso _ _ F _ e he⟩

/-- Any strict isomorphism from `F` to `FormalGroup.𝔾ₐ` over a `ℚ`-algebra equals `F.logIso`. -/
theorem eq_logIso_of_isStrict {R : Type*} [CommRing R] [Algebra ℚ R]
    (F : FormalGroup R) (e : TauCeti.FormalGroupIso F (FormalGroup.𝔾ₐ (R := R)))
    [e.IsStrict] : e = F.logIso :=
  F.eq_logIso e

/-- The forward series of `F.logIso` is `F.log`. -/
theorem logIso_toHom_toPowerSeries {R : Type*} [CommRing R] [Algebra ℚ R]
    (F : FormalGroup R) : F.logIso.toHom.toPowerSeries = F.log := by
  simp

/-- The inverse series of `F.logIso` is `F.exp`. -/
theorem logIso_invHom_toPowerSeries {R : Type*} [CommRing R] [Algebra ℚ R]
    (F : FormalGroup R) : F.logIso.invHom.toPowerSeries = F.exp := by
  simp

/-- The canonical strict isomorphism `F ≅ G` between any two formal group laws over a
`ℚ`-algebra `R`, defined by `F.logIso.trans G.logIso.symm` (`exp_G ∘ log_F`). -/
@[expose]
noncomputable def strictIsoOverRatAlgebra {R : Type*} [CommRing R] [Algebra ℚ R]
    (F G : FormalGroup R) : TauCeti.FormalGroupIso F G :=
  F.logIso.trans G.logIso.symm

/-- The forward homomorphism of `strictIsoOverRatAlgebra F G` is `G.expHom.comp F.logHom`. -/
@[simp]
theorem strictIsoOverRatAlgebra_toHom {R : Type*} [CommRing R] [Algebra ℚ R]
    (F G : FormalGroup R) :
    (strictIsoOverRatAlgebra F G).toHom = G.expHom.comp F.logHom := by
  simp [strictIsoOverRatAlgebra]

/-- The inverse homomorphism of `strictIsoOverRatAlgebra F G` is `F.expHom.comp G.logHom`. -/
@[simp]
theorem strictIsoOverRatAlgebra_invHom {R : Type*} [CommRing R] [Algebra ℚ R]
    (F G : FormalGroup R) :
    (strictIsoOverRatAlgebra F G).invHom = F.expHom.comp G.logHom := by
  simp [strictIsoOverRatAlgebra]

/-- The forward power series of `strictIsoOverRatAlgebra F G` is
`PowerSeries.subst F.log G.exp`. -/
theorem strictIsoOverRatAlgebra_toPowerSeries {R : Type*} [CommRing R] [Algebra ℚ R]
    (F G : FormalGroup R) :
    (strictIsoOverRatAlgebra F G).toHom.toPowerSeries = PowerSeries.subst F.log G.exp := by
  simp

/-- The inverse power series of `strictIsoOverRatAlgebra F G` is
`PowerSeries.subst G.log F.exp`. -/
theorem strictIsoOverRatAlgebra_invHom_toPowerSeries {R : Type*} [CommRing R] [Algebra ℚ R]
    (F G : FormalGroup R) :
    (strictIsoOverRatAlgebra F G).invHom.toPowerSeries = PowerSeries.subst G.log F.exp := by
  simp

/-- `strictIsoOverRatAlgebra F G` is a strict isomorphism of formal group laws. -/
instance instIsStrictStrictIsoOverRatAlgebra {R : Type*} [CommRing R] [Algebra ℚ R]
    (F G : FormalGroup R) : (strictIsoOverRatAlgebra F G).IsStrict := by
  unfold strictIsoOverRatAlgebra
  infer_instance

/-- The linear coefficient of `strictIsoOverRatAlgebra F G` is `1`. -/
theorem strictIsoOverRatAlgebra_coeff_one {R : Type*} [CommRing R] [Algebra ℚ R]
    (F G : FormalGroup R) :
    PowerSeries.coeff 1 (strictIsoOverRatAlgebra F G).toHom.toPowerSeries = 1 :=
  TauCeti.FormalGroupIso.IsStrict.coeff_one

/-- Over a `ℚ`-algebra `R`, `strictIsoOverRatAlgebra F G` is the unique strict isomorphism between
`F` and `G`. -/
theorem eq_strictIsoOverRatAlgebra {R : Type*} [CommRing R] [Algebra ℚ R]
    {F G : FormalGroup R} (e : TauCeti.FormalGroupIso F G) [e.IsStrict] :
    e = strictIsoOverRatAlgebra F G := by
  have h : e.trans G.logIso = F.logIso := F.eq_logIso (e.trans G.logIso)
  calc e = (e.trans G.logIso).trans G.logIso.symm := by
        rw [TauCeti.FormalGroupIso.trans_assoc, TauCeti.FormalGroupIso.self_trans_symm,
          TauCeti.FormalGroupIso.trans_refl]
    _ = strictIsoOverRatAlgebra F G := by rw [h]; rfl

/-- Over a `ℚ`-algebra `R`, any two formal group laws `F` and `G` admit a unique strict
isomorphism `e : TauCeti.FormalGroupIso F G`. -/
theorem existsUnique_strictIsoOverRatAlgebra {R : Type*} [CommRing R] [Algebra ℚ R]
    (F G : FormalGroup R) :
    ∃! e : TauCeti.FormalGroupIso F G, e.IsStrict :=
  ⟨strictIsoOverRatAlgebra F G, inferInstance,
    fun e he ↦ @eq_strictIsoOverRatAlgebra R _ _ F G e he⟩

/-- `strictIsoOverRatAlgebra F F` is the identity isomorphism `TauCeti.FormalGroupIso.refl F`. -/
@[simp]
theorem strictIsoOverRatAlgebra_refl {R : Type*} [CommRing R] [Algebra ℚ R]
    (F : FormalGroup R) :
    strictIsoOverRatAlgebra F F = TauCeti.FormalGroupIso.refl F := by
  simp [strictIsoOverRatAlgebra]

/-- Reversing `strictIsoOverRatAlgebra F G` yields `strictIsoOverRatAlgebra G F`. -/
@[simp]
theorem strictIsoOverRatAlgebra_symm {R : Type*} [CommRing R] [Algebra ℚ R]
    (F G : FormalGroup R) :
    (strictIsoOverRatAlgebra F G).symm = strictIsoOverRatAlgebra G F :=
  eq_strictIsoOverRatAlgebra (strictIsoOverRatAlgebra F G).symm

/-- Composing `strictIsoOverRatAlgebra F G` with `strictIsoOverRatAlgebra G H` yields
`strictIsoOverRatAlgebra F H`. -/
@[simp]
theorem strictIsoOverRatAlgebra_trans {R : Type*} [CommRing R] [Algebra ℚ R]
    (F G H : FormalGroup R) :
    (strictIsoOverRatAlgebra F G).trans (strictIsoOverRatAlgebra G H) =
      strictIsoOverRatAlgebra F H :=
  eq_strictIsoOverRatAlgebra
    ((strictIsoOverRatAlgebra F G).trans (strictIsoOverRatAlgebra G H))

/-- Base change along a `ℚ`-algebra homomorphism commutes with `strictIsoOverRatAlgebra`. -/
@[simp]
theorem strictIsoOverRatAlgebra_map {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℚ R] [Algebra ℚ S] (φ : R →+* S) (F G : FormalGroup R) :
    (strictIsoOverRatAlgebra F G).map φ = strictIsoOverRatAlgebra (F.map φ) (G.map φ) :=
  eq_strictIsoOverRatAlgebra ((strictIsoOverRatAlgebra F G).map φ)

/-- The normalized invariant differential of `FormalGroup.𝔾ₐ` is `1`. -/
theorem additive_invariantDifferential (R : Type*) [CommRing R] :
    (FormalGroup.𝔾ₐ (R := R)).invariantDifferential = 1 :=
  FormalGroup.invariantDifferential_𝔾ₐ

/-- The formal logarithm of `FormalGroup.𝔾ₐ` over a `ℚ`-algebra is `PowerSeries.X`. -/
theorem additive_log (R : Type*) [CommRing R] [Algebra ℚ R] :
    (FormalGroup.𝔾ₐ (R := R)).log = PowerSeries.X :=
  FormalGroup.log_𝔾ₐ

/-- The formal exponential of `FormalGroup.𝔾ₐ` over a `ℚ`-algebra is `PowerSeries.X`. -/
theorem additive_exp (R : Type*) [CommRing R] [Algebra ℚ R] :
    (FormalGroup.𝔾ₐ (R := R)).exp = PowerSeries.X :=
  FormalGroup.exp_𝔾ₐ

/-- The normalized invariant differential of `FormalGroup.𝔾ₘ` is `∑ n, (-1) ^ n T ^ n`. -/
theorem multiplicative_invariantDifferential (R : Type*) [CommRing R] :
    (FormalGroup.𝔾ₘ (R := R)).invariantDifferential = PowerSeries.mk fun n ↦ (-1 : R) ^ n :=
  FormalGroup.invariantDifferential_𝔾ₘ

/-- The formal logarithm of `FormalGroup.𝔾ₘ` over a `ℚ`-algebra is `PowerSeries.log R`. -/
theorem multiplicative_log (R : Type*) [CommRing R] [Algebra ℚ R] :
    (FormalGroup.𝔾ₘ (R := R)).log = PowerSeries.log R :=
  FormalGroup.log_𝔾ₘ

/-- The formal exponential of `FormalGroup.𝔾ₘ` over a `ℚ`-algebra is `PowerSeries.exp R - 1`. -/
theorem multiplicative_exp (R : Type*) [CommRing R] [Algebra ℚ R] :
    (FormalGroup.𝔾ₘ (R := R)).exp = PowerSeries.exp R - 1 :=
  FormalGroup.exp_𝔾ₘ

/-- The canonical strict isomorphism `𝔾ₘ ≅ 𝔾ₐ` over a `ℚ`-algebra has forward series
`PowerSeries.log R`. -/
theorem strictIsoOverRatAlgebra_multiplicative_additive_toPowerSeries
    (R : Type*) [CommRing R] [Algebra ℚ R] :
    (strictIsoOverRatAlgebra (FormalGroup.𝔾ₘ (R := R)) FormalGroup.𝔾ₐ).toHom.toPowerSeries =
      PowerSeries.log R := by
  simp [PowerSeries.subst_X PowerSeries.HasSubst.log]

/-- The canonical strict isomorphism `𝔾ₘ ≅ 𝔾ₐ` over a `ℚ`-algebra has inverse series
`PowerSeries.exp R - 1`. -/
theorem strictIsoOverRatAlgebra_multiplicative_additive_invHom_toPowerSeries
    (R : Type*) [CommRing R] [Algebra ℚ R] :
    (strictIsoOverRatAlgebra (FormalGroup.𝔾ₘ (R := R)) FormalGroup.𝔾ₐ).invHom.toPowerSeries =
      PowerSeries.exp R - 1 := by
  simp

/-- **Logarithm linearization of integer multiplication**: `log_F([n]_F(T)) = n · log_F(T)` for
every `n : ℤ`. -/
theorem subst_zsmulSeries_log {R : Type*} [CommRing R] [Algebra ℚ R]
    (F : FormalGroup R) (n : ℤ) :
    PowerSeries.subst (F.zsmulSeries n) F.log = n • F.log :=
  F.subst_zsmulSeries_log n

/-- **Logarithm linearization of natural-number multiplication**:
`log_F([n]_F(T)) = n · log_F(T)` for every `n : ℕ`. -/
theorem subst_nsmulSeries_log {R : Type*} [CommRing R] [Algebra ℚ R]
    (F : FormalGroup R) (n : ℕ) :
    PowerSeries.subst (F.nsmulSeries n) F.log = n • F.log :=
  F.subst_nsmulSeries_log n

/-- Exponential formula for integer multiplication over a `ℚ`-algebra:
`[n]_F(T) = exp_F(n · log_F(T))`. -/
theorem zsmulSeries_eq_subst_exp {R : Type*} [CommRing R] [Algebra ℚ R]
    (F : FormalGroup R) (n : ℤ) :
    F.zsmulSeries n = PowerSeries.subst (n • F.log) F.exp :=
  F.zsmulSeries_eq_subst_exp n

/-- Exponential formula for natural-number multiplication over a `ℚ`-algebra:
`[n]_F(T) = exp_F(n · log_F(T))`. -/
theorem nsmulSeries_eq_subst_exp {R : Type*} [CommRing R] [Algebra ℚ R]
    (F : FormalGroup R) (n : ℕ) :
    F.nsmulSeries n = PowerSeries.subst (n • F.log) F.exp :=
  F.nsmulSeries_eq_subst_exp n

/-! ## Section 2: Lazard Universal Ring Specialization & Height-Ideal Stratification -/

/-- The canonical classifying ring homomorphism `TauCeti.LazardRing →+* R` attached to a
commutative formal group law `F` over a commutative ring `R`. -/
@[expose]
noncomputable def lazardLift {R : Type*} [CommRing R] (F : FormalGroup R) [F.IsComm] :
    TauCeti.LazardRing →+* R :=
  TauCeti.LazardRing.lift ⟨F, inferInstance⟩

/-- Unfolding definition of `lazardLift`. -/
theorem lazardLift_def {R : Type*} [CommRing R] (F : FormalGroup R) [F.IsComm] :
    lazardLift F = TauCeti.LazardRing.lift ⟨F, inferInstance⟩ :=
  rfl

/-- Base-changing the universal formal group law along `lazardLift F` recovers `F`. -/
@[simp]
theorem map_lazardLift {R : Type*} [CommRing R] (F : FormalGroup R) [F.IsComm] :
    TauCeti.LazardRing.formalGroup.map (lazardLift F) = F :=
  TauCeti.LazardRing.map_lift ⟨F, inferInstance⟩

/-- Uniqueness of the Lazard classifying homomorphism for a commutative formal group law. -/
theorem lazardLift_unique {R : Type*} [CommRing R] (F : FormalGroup R) [F.IsComm]
    {φ : TauCeti.LazardRing →+* R} (hφ : TauCeti.LazardRing.formalGroup.map φ = F) :
    φ = lazardLift F :=
  TauCeti.LazardRing.hom_ext (hφ.trans (map_lazardLift F).symm)

/-- **Lazard's universal classification theorem**: for any commutative ring `R` and any
commutative formal group law `F : FormalGroup R`, there exists a unique ring homomorphism
`φ : TauCeti.LazardRing →+* R` such that `TauCeti.LazardRing.formalGroup.map φ = F`. -/
theorem lazardUniversal_classify_oneDimLaw {R : Type*} [CommRing R]
    (F : FormalGroup R) [F.IsComm] :
    ∃! φ : TauCeti.LazardRing →+* R, TauCeti.LazardRing.formalGroup.map φ = F :=
  ⟨lazardLift F, map_lazardLift F, fun _ hφ ↦ lazardLift_unique F hφ⟩

/-- Naturality of the Lazard classifying homomorphism under coefficient ring homomorphisms:
`lazardLift (F.map g) = g.comp (lazardLift F)`. -/
theorem lazardLift_map {R S : Type*} [CommRing R] [CommRing S] (F : FormalGroup R)
    [F.IsComm] (g : R →+* S) :
    lazardLift (F.map g) = g.comp (lazardLift F) :=
  TauCeti.LazardRing.lift_map F g

/-- On the generator `a_{i, j}` of `TauCeti.LazardRing`, `lazardLift F` evaluates to the
coefficient of `X^i Y^j` in `F`. -/
@[simp]
theorem lazardLift_mk_X {R : Type*} [CommRing R] (F : FormalGroup R) [F.IsComm]
    (i j : ℕ+) :
    lazardLift F (TauCeti.LazardRing.mk (MvPolynomial.X (i, j))) =
      MvPowerSeries.coeff (Finsupp.single 0 (i : ℕ) + Finsupp.single 1 (j : ℕ))
        F.toPowerSeries :=
  TauCeti.LazardRing.lift_mk_X ⟨F, inferInstance⟩ (i, j)

/-- For the additive formal group law `𝔾ₐ`, `lazardLift 𝔾ₐ` annihilates every generator
`a_{i, j}` (`i, j ≥ 1`). -/
theorem lazardLift_additive_mk_X (R : Type*) [CommRing R] (i j : ℕ+) :
    lazardLift (FormalGroup.𝔾ₐ (R := R)) (TauCeti.LazardRing.mk (MvPolynomial.X (i, j))) =
      0 := by
  rw [lazardLift_mk_X, FormalGroup.𝔾ₐ_toPowerSeries, map_add]
  have h0 : Finsupp.single (0 : Fin 2) (i : ℕ) + Finsupp.single 1 (j : ℕ) ≠
      Finsupp.single 0 1 := by
    intro h
    have h1 := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 1) h
    simp [j.ne_zero] at h1
  have h1 : Finsupp.single (0 : Fin 2) (i : ℕ) + Finsupp.single 1 (j : ℕ) ≠
      Finsupp.single 1 1 := by
    intro h
    have h0' := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) h
    simp [i.ne_zero] at h0'
  simp [MvPowerSeries.coeff_X, h0, h1]

/-- For the multiplicative formal group law `𝔾ₘ`, `lazardLift 𝔾ₘ` sends `a_{1, 1}` to `1` and
every other generator `a_{i, j}` to `0`. -/
theorem lazardLift_multiplicative_mk_X (R : Type*) [CommRing R] (i j : ℕ+) :
    lazardLift (FormalGroup.𝔾ₘ (R := R)) (TauCeti.LazardRing.mk (MvPolynomial.X (i, j))) =
      if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then 1 else 0 := by
  rw [lazardLift_mk_X, FormalGroup.𝔾ₘ_toPowerSeries, map_add, map_add]
  have h0 : Finsupp.single (0 : Fin 2) (i : ℕ) + Finsupp.single 1 (j : ℕ) ≠
      Finsupp.single 0 1 := by
    intro h
    have h1 := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 1) h
    simp [j.ne_zero] at h1
  have h1 : Finsupp.single (0 : Fin 2) (i : ℕ) + Finsupp.single 1 (j : ℕ) ≠
      Finsupp.single 1 1 := by
    intro h
    have h0' := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) h
    simp [i.ne_zero] at h0'
  have hmul :
      (MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2) :
          MvPowerSeries (Fin 2) R) =
        MvPowerSeries.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    rw [MvPowerSeries.X, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, one_mul]
  simp only [MvPowerSeries.coeff_X, h0, ↓reduceIte, h1, zero_add, hmul,
    MvPowerSeries.coeff_monomial]
  congr 1
  refine propext ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hi, hj⟩ ↦ by rw [hi, hj]⟩
  · have := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) h
    simpa using this
  · have := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 1) h
    simpa using this

/-- Over any nontrivial commutative ring `R`, the Lazard classifying homomorphisms of `𝔾ₐ` and
`𝔾ₘ` are distinct (separated by `a_{1, 1}`). -/
theorem lazardLift_additive_ne_multiplicative (R : Type*) [CommRing R] [Nontrivial R] :
    lazardLift (FormalGroup.𝔾ₐ (R := R)) ≠ lazardLift (FormalGroup.𝔾ₘ (R := R)) := by
  intro h
  have h11 := congrArg (fun φ ↦ φ (TauCeti.LazardRing.mk (MvPolynomial.X (1, 1)))) h
  rw [lazardLift_additive_mk_X, lazardLift_multiplicative_mk_X] at h11
  simp at h11

/-- Specialization of the universal invariant differential along `lazardLift F` recovers
`F.invariantDifferential`. -/
theorem lazardLift_invariantDifferential {R : Type*} [CommRing R]
    (F : FormalGroup R) [F.IsComm] :
    PowerSeries.map (lazardLift F) TauCeti.LazardRing.formalGroup.invariantDifferential =
      F.invariantDifferential := by
  rw [FormalGroup.map_invariantDifferential, map_lazardLift]

/-- Specialization of the universal `n`-multiplication series along `lazardLift F` recovers
`F.nsmulSeries n`. -/
theorem lazardLift_nsmulSeries {R : Type*} [CommRing R]
    (F : FormalGroup R) [F.IsComm] (n : ℕ) :
    PowerSeries.map (lazardLift F) (TauCeti.LazardRing.formalGroup.nsmulSeries n) =
      F.nsmulSeries n := by
  rw [FormalGroup.map_nsmulSeries, map_lazardLift]

/-- Specialization of the universal integer multiplication series along `lazardLift F` recovers
`F.zsmulSeries n`. -/
theorem lazardLift_zsmulSeries {R : Type*} [CommRing R]
    (F : FormalGroup R) [F.IsComm] (n : ℤ) :
    PowerSeries.map (lazardLift F) (TauCeti.LazardRing.formalGroup.zsmulSeries n) =
      F.zsmulSeries n := by
  rw [FormalGroup.map_zsmulSeries, map_lazardLift]

/-- Specialization of the universal `n`-th height ideal along `lazardLift F` generates
`F.heightIdeal p n`. -/
theorem lazardLift_heightIdeal {R : Type*} [CommRing R]
    (F : FormalGroup R) [F.IsComm] (p n : ℕ) :
    (TauCeti.LazardRing.formalGroup.heightIdeal p n).map (lazardLift F) =
      F.heightIdeal p n := by
  rw [FormalGroup.map_heightIdeal, map_lazardLift]

/-- Integrality of `n · coeff n F.log` relative to the Lazard classifying map: for any
`ℚ`-algebra `R` and any commutative formal group law `F : FormalGroup R`,
`n * PowerSeries.coeff n F.log` lies in `Set.range (lazardLift F)`. -/
theorem natCast_mul_coeff_log_mem_range_lazardLift {R : Type*} [CommRing R] [Algebra ℚ R]
    (F : FormalGroup R) [F.IsComm] (n : ℕ) :
    (n : R) * PowerSeries.coeff n F.log ∈ Set.range (lazardLift F) := by
  simpa [map_lazardLift] using
    TauCeti.LazardRing.formalGroup.natCast_mul_coeff_log_mem_range (lazardLift F) n

/-- Explicit formula for `n * PowerSeries.coeff n F.log` (`n ≠ 0`) as the specialization of the
`(n - 1)`-st coefficient of the universal invariant differential along `lazardLift F`. -/
theorem natCast_mul_coeff_log_eq_lazardLift {R : Type*} [CommRing R] [Algebra ℚ R]
    (F : FormalGroup R) [F.IsComm] {n : ℕ} (hn : n ≠ 0) :
    (n : R) * PowerSeries.coeff n F.log =
      lazardLift F
        (PowerSeries.coeff (n - 1) TauCeti.LazardRing.formalGroup.invariantDifferential) := by
  have h := congrArg (PowerSeries.coeff (n - 1)) F.derivative_log
  rw [PowerSeries.coeff_derivative, ← Nat.cast_add_one,
    Nat.sub_add_cancel (Nat.pos_of_ne_zero hn), mul_comm] at h
  rw [h, ← lazardLift_invariantDifferential F, PowerSeries.coeff_map]

/-- Compatibility of formal logarithms with base change along `ℚ`-algebra homomorphisms. -/
theorem map_log_baseChange {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℚ R] [Algebra ℚ S] (F : FormalGroup R) (g : R →+* S) :
    F.log.map g = (F.map g).log :=
  F.map_log g

/-- **Lazard height-ideal kernel characterization over arbitrary rings**: for any commutative
ring `R` and commutative `F : FormalGroup R`, `F.heightIdeal p n = ⊥` if and only if
`TauCeti.LazardRing.formalGroup.heightIdeal p n` lies in
`RingHom.ker (TauCeti.LazardRing.lift ⟨F, inferInstance⟩)`. -/
theorem heightIdeal_map_eq_bot_iff_le_ker {R : Type*} [CommRing R]
    (F : FormalGroup R) [F.IsComm] (p n : ℕ) :
    F.heightIdeal p n = ⊥ ↔
      TauCeti.LazardRing.formalGroup.heightIdeal p n ≤
        RingHom.ker (TauCeti.LazardRing.lift ⟨F, inferInstance⟩) := by
  rw [FormalGroup.heightIdeal_eq_bot_iff, FormalGroup.heightIdeal_le_ker_iff,
    TauCeti.LazardRing.map_lift]

/-- **Lazard height-ideal lower bound**: over a field `K` of characteristic `p`, a commutative
formal group law `F` has height at least `n` if and only if the `n`-th universal height ideal
lies in the kernel of `F`'s Lazard classifying homomorphism. -/
theorem le_height_iff_lazardHeightIdeal_le_ker {K : Type*} [Field K]
    (F : FormalGroup K) [F.IsComm] {p : ℕ} [Fact p.Prime] [CharP K p] (n : ℕ) :
    (n : ℕ∞) ≤ F.height p ↔
      TauCeti.LazardRing.formalGroup.heightIdeal p n ≤
        RingHom.ker (TauCeti.LazardRing.lift ⟨F, inferInstance⟩) := by
  rw [← F.heightIdeal_eq_bot_iff_le_height, heightIdeal_map_eq_bot_iff_le_ker]

/-- **Lazard height-ideal exact finite-height stratification**: over a field `K` of
characteristic `p`, a commutative formal group law `F` has height `h : ℕ` if and only if the
`h`-th universal height ideal lies in `ker φ` while the `(h + 1)`-st does not, where
`φ = TauCeti.LazardRing.lift ⟨F, inferInstance⟩`. -/
theorem height_eq_natCast_iff_lazardHeightIdeal_ker {K : Type*} [Field K]
    (F : FormalGroup K) [F.IsComm] {p : ℕ} [Fact p.Prime] [CharP K p] (h : ℕ) :
    F.height p = h ↔
      TauCeti.LazardRing.formalGroup.heightIdeal p h ≤
          RingHom.ker (TauCeti.LazardRing.lift ⟨F, inferInstance⟩) ∧
        ¬ TauCeti.LazardRing.formalGroup.heightIdeal p (h + 1) ≤
          RingHom.ker (TauCeti.LazardRing.lift ⟨F, inferInstance⟩) := by
  rw [← le_height_iff_lazardHeightIdeal_le_ker, ← le_height_iff_lazardHeightIdeal_le_ker]
  have hlt : (h : ℕ∞) < ((h + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self h
  constructor
  · intro hh
    rw [hh]
    exact ⟨le_rfl, not_le_of_gt hlt⟩
  · rintro ⟨hle, hnot⟩
    have hsucc : ((h + 1 : ℕ) : ℕ∞) = (h : ℕ∞) + 1 := Nat.cast_succ h
    rw [hsucc] at hnot
    exact le_antisymm (Order.le_of_lt_add_one (not_le.mp hnot)) hle

/-- **Lazard height-ideal infinite-height stratification**: over a field `K` of characteristic `p`,
a commutative formal group law `F` has height `⊤` if and only if every universal height ideal
`I_n` lies in the kernel of `F`'s Lazard classifying homomorphism. -/
theorem height_eq_top_iff_forall_lazardHeightIdeal_le_ker {K : Type*} [Field K]
    (F : FormalGroup K) [F.IsComm] {p : ℕ} [Fact p.Prime] [CharP K p] :
    F.height p = ⊤ ↔
      ∀ n : ℕ, TauCeti.LazardRing.formalGroup.heightIdeal p n ≤
        RingHom.ker (TauCeti.LazardRing.lift ⟨F, inferInstance⟩) := by
  rw [← top_le_iff, ← ENat.forall_natCast_le_iff_le]
  simp only [le_top, forall_true_left, le_height_iff_lazardHeightIdeal_le_ker]

/-- Over a field `K` of characteristic `p`, `F.height p < n` if and only if the `n`-th universal
height ideal is not contained in `RingHom.ker (TauCeti.LazardRing.lift ⟨F, inferInstance⟩)`. -/
theorem height_lt_iff_not_lazardHeightIdeal_le_ker {K : Type*} [Field K]
    (F : FormalGroup K) [F.IsComm] {p : ℕ} [Fact p.Prime] [CharP K p] (n : ℕ) :
    F.height p < n ↔
      ¬ TauCeti.LazardRing.formalGroup.heightIdeal p n ≤
        RingHom.ker (TauCeti.LazardRing.lift ⟨F, inferInstance⟩) := by
  rw [← not_le, le_height_iff_lazardHeightIdeal_le_ker]

/-- Two commutative formal group laws over fields of characteristic `p` have the same height
whenever their Lazard classifying homomorphisms have the same universal height-ideal kernel
filtration. -/
theorem height_eq_of_lazardHeightIdeal_ker_iff {K L : Type*} [Field K] [Field L]
    (F : FormalGroup K) [F.IsComm] (G : FormalGroup L) [G.IsComm]
    {p : ℕ} [Fact p.Prime] [CharP K p] [CharP L p]
    (hker : ∀ n : ℕ,
      TauCeti.LazardRing.formalGroup.heightIdeal p n ≤
          RingHom.ker (TauCeti.LazardRing.lift ⟨F, inferInstance⟩) ↔
        TauCeti.LazardRing.formalGroup.heightIdeal p n ≤
          RingHom.ker (TauCeti.LazardRing.lift ⟨G, inferInstance⟩)) :
    F.height p = G.height p := by
  apply le_antisymm <;> refine ENat.forall_natCast_le_iff_le.mp fun n hn ↦ ?_
  · exact (le_height_iff_lazardHeightIdeal_le_ker G n).mpr
      ((hker n).mp ((le_height_iff_lazardHeightIdeal_le_ker F n).mp hn))
  · exact (le_height_iff_lazardHeightIdeal_le_ker F n).mpr
      ((hker n).mpr ((le_height_iff_lazardHeightIdeal_le_ker G n).mp hn))

/-! ## Section 3: Height Invariance, Additive/Multiplicative Dichotomy, and Witnesses -/

/-- **Isomorphism invariance of height**: any isomorphism `e : TauCeti.FormalGroupIso F G` over a
field `K` preserves height, `F.height p = G.height p`. -/
theorem height_invariant_of_formalGroupIso {K : Type*} [Field K]
    {F G : FormalGroup K} (e : TauCeti.FormalGroupIso F G) (p : ℕ) :
    F.height p = G.height p :=
  e.height_eq p

/-- **Nonzero homomorphism invariance of height**: any nonzero homomorphism
`f : TauCeti.FormalGroupHom F G` over a field `K` preserves height. -/
theorem height_invariant_of_formalGroupHom_ne_zero {K : Type*} [Field K]
    {F G : FormalGroup K} (f : TauCeti.FormalGroupHom F G)
    (hf : f.toPowerSeries ≠ 0) (p : ℕ) :
    F.height p = G.height p :=
  f.height_eq hf p

/-- **Coordinate-change invariance of height**: transporting `F` along any formal coordinate
`φ : TauCeti.FormalCoordinate K` preserves height. -/
theorem height_invariant_of_coordinateChange {K : Type*} [Field K]
    (φ : TauCeti.FormalCoordinate K) (F : FormalGroup K) (p : ℕ) :
    (φ • F).height p = F.height p :=
  F.height_smul φ p

/-- **Field-extension invariance of height**: base-changing `F` along any field homomorphism
`φ : K →+* L` preserves height. -/
theorem height_invariant_of_fieldMap {K L : Type*} [Field K] [Field L]
    (F : FormalGroup K) (φ : K →+* L) (p : ℕ) :
    (F.map φ).height p = F.height p :=
  F.height_map φ p

/-- **Isomorphism invariance of height ideals**: over any commutative ring `R`, isomorphic formal
group laws have identical `n`-th height ideals `F.heightIdeal p n = G.heightIdeal p n`. -/
theorem heightIdeal_invariant_of_formalGroupIso {R : Type*} [CommRing R]
    {F G : FormalGroup R} (e : TauCeti.FormalGroupIso F G) (p n : ℕ) :
    F.heightIdeal p n = G.heightIdeal p n :=
  e.heightIdeal_eq p n

/-- **Strict isomorphisms preserve the leading `p`-series coefficient**: if `F` has finite height
`h` over a field `K` of characteristic `p` and `e : TauCeti.FormalGroupIso F G` is strict, then
`PowerSeries.coeff (p ^ h) (G.nsmulSeries p) = PowerSeries.coeff (p ^ h) (F.nsmulSeries p)`. -/
theorem strictIso_coeff_nsmulSeries_eq {K : Type*} [Field K]
    {F G : FormalGroup K} {p : ℕ} [CharP K p] [F.IsComm]
    (e : TauCeti.FormalGroupIso F G) [e.IsStrict] {h : ℕ} (hF : F.height p = h) :
    PowerSeries.coeff (p ^ h) (G.nsmulSeries p) =
      PowerSeries.coeff (p ^ h) (F.nsmulSeries p) :=
  e.coeff_nsmulSeries_eq_of_isStrict hF

/-- **Height of the multiplicative formal group law**: over any field `K` of prime
characteristic `p`, `(FormalGroup.𝔾ₘ : FormalGroup K).height p = 1`. -/
theorem multiplicativeFormalGroup_height_one {K : Type*} [Field K]
    {p : ℕ} [Fact p.Prime] [CharP K p] :
    (FormalGroup.𝔾ₘ : FormalGroup K).height p = 1 :=
  FormalGroup.height_𝔾ₘ

/-- **Height of the additive formal group law**: over any field `K` of characteristic `p`,
`(FormalGroup.𝔾ₐ : FormalGroup K).height p = ⊤`. -/
theorem additiveFormalGroup_height_top {K : Type*} [Field K]
    (p : ℕ) [CharP K p] :
    (FormalGroup.𝔾ₐ : FormalGroup K).height p = ⊤ :=
  FormalGroup.height_𝔾ₐ

/-- Over a field `K` of prime characteristic `p`, a commutative formal group law `F` has height
`⊤` if and only if `TauCeti.FormalGroupIso F FormalGroup.𝔾ₐ` is nonempty. -/
theorem height_eq_top_iff_nonempty_iso_additive {K : Type*} [Field K]
    {p : ℕ} [Fact p.Prime] [CharP K p] (F : FormalGroup K) [F.IsComm] :
    F.height p = ⊤ ↔ Nonempty (TauCeti.FormalGroupIso F FormalGroup.𝔾ₐ) :=
  F.height_eq_top_iff_nonempty_formalGroupIso_𝔾ₐ

/-- Over a field `K` and for any prime `p`, any commutative formal group law `F` of height `⊤`
admits a strict isomorphism to `FormalGroup.𝔾ₐ`. -/
theorem exists_strict_iso_additive_of_height_top {K : Type*} [Field K]
    {p : ℕ} [Fact p.Prime] (F : FormalGroup K) [F.IsComm] (hF : F.height p = ⊤) :
    ∃ e : TauCeti.FormalGroupIso F FormalGroup.𝔾ₐ, e.IsStrict :=
  F.exists_isStrict_formalGroupIso_𝔾ₐ Fact.out (F.height_eq_top_iff.mp hF)

/-- **Non-isomorphism of `𝔾ₘ` and `𝔾ₐ` in prime characteristic**: over any field `K` of prime
characteristic `p`, there is no formal group isomorphism between `FormalGroup.𝔾ₘ` and
`FormalGroup.𝔾ₐ`. -/
theorem isEmpty_formalGroupIso_multiplicative_additive {K : Type*} [Field K]
    {p : ℕ} [Fact p.Prime] [CharP K p] :
    IsEmpty (TauCeti.FormalGroupIso (FormalGroup.𝔾ₘ : FormalGroup K) FormalGroup.𝔾ₐ) :=
  ⟨fun e ↦ by
    have h := height_invariant_of_formalGroupIso e p
    rw [multiplicativeFormalGroup_height_one, additiveFormalGroup_height_top] at h
    exact ENat.top_ne_natCast 1 h.symm⟩

/-- Over a field `K` of prime characteristic `p`, every formal group homomorphism from
`FormalGroup.𝔾ₘ` to `FormalGroup.𝔾ₐ` is the zero power series. -/
theorem formalGroupHom_multiplicative_additive_eq_zero {K : Type*} [Field K]
    {p : ℕ} [Fact p.Prime] [CharP K p]
    (f : TauCeti.FormalGroupHom (FormalGroup.𝔾ₘ : FormalGroup K) FormalGroup.𝔾ₐ) :
    f.toPowerSeries = 0 := by
  by_contra hf
  have h := height_invariant_of_formalGroupHom_ne_zero f hf p
  rw [multiplicativeFormalGroup_height_one, additiveFormalGroup_height_top] at h
  exact ENat.top_ne_natCast 1 h.symm

/-! ### Concrete Non-Vacuity & Contrast Witnesses -/

/-- Positive witness over `ℚ`: `(FormalGroup.𝔾ₘ : FormalGroup ℚ)` and `FormalGroup.𝔾ₐ` admit a
unique strict isomorphism. -/
theorem rat_multiplicative_additive_unique_strictIso :
    ∃! e : TauCeti.FormalGroupIso (FormalGroup.𝔾ₘ : FormalGroup ℚ) FormalGroup.𝔾ₐ,
      e.IsStrict :=
  hondaLogarithm_iso_additiveOverQAlgebra (FormalGroup.𝔾ₘ : FormalGroup ℚ)

/-- Positive witness over `ℚ`: `(FormalGroup.𝔾ₘ : FormalGroup ℚ).logIso` has forward series
`PowerSeries.log ℚ` and inverse series `PowerSeries.exp ℚ - 1`. -/
theorem rat_multiplicative_logIso_series :
    (FormalGroup.𝔾ₘ : FormalGroup ℚ).logIso.toHom.toPowerSeries = PowerSeries.log ℚ ∧
      (FormalGroup.𝔾ₘ : FormalGroup ℚ).logIso.invHom.toPowerSeries =
        PowerSeries.exp ℚ - 1 :=
  ⟨by simp, by simp⟩

/-- Combined witness over `ℚ`: `𝔾ₘ` and `𝔾ₐ` admit a unique strict isomorphism `e` with
`e.toHom.toPowerSeries = PowerSeries.log ℚ`, `e.invHom.toPowerSeries = PowerSeries.exp ℚ - 1`,
and distinct Lazard classifying homomorphisms. -/
theorem witness_rat_logIso_and_lazard :
    (∃! e : TauCeti.FormalGroupIso (FormalGroup.𝔾ₘ : FormalGroup ℚ) FormalGroup.𝔾ₐ,
        e.IsStrict) ∧
      (FormalGroup.𝔾ₘ : FormalGroup ℚ).logIso.toHom.toPowerSeries = PowerSeries.log ℚ ∧
      (FormalGroup.𝔾ₘ : FormalGroup ℚ).logIso.invHom.toPowerSeries =
        PowerSeries.exp ℚ - 1 ∧
      lazardLift (FormalGroup.𝔾ₐ : FormalGroup ℚ) ≠
        lazardLift (FormalGroup.𝔾ₘ : FormalGroup ℚ) :=
  ⟨rat_multiplicative_additive_unique_strictIso,
    rat_multiplicative_logIso_series.1,
    rat_multiplicative_logIso_series.2,
    lazardLift_additive_ne_multiplicative ℚ⟩

/-- Over `ZMod p` for any prime `p`, `FormalGroup.𝔾ₘ` has height `1`. -/
theorem zmod_multiplicative_height_one (p : ℕ) [Fact p.Prime] :
    (FormalGroup.𝔾ₘ : FormalGroup (ZMod p)).height p = 1 :=
  multiplicativeFormalGroup_height_one

/-- Over `ZMod p` for any prime `p`, `FormalGroup.𝔾ₐ` has height `⊤`. -/
theorem zmod_additive_height_top (p : ℕ) [Fact p.Prime] :
    (FormalGroup.𝔾ₐ : FormalGroup (ZMod p)).height p = ⊤ :=
  additiveFormalGroup_height_top p

/-- Over `ZMod p` for any prime `p`, there is no isomorphism between `FormalGroup.𝔾ₘ` and
`FormalGroup.𝔾ₐ`. -/
theorem zmod_isEmpty_iso_multiplicative_additive (p : ℕ) [Fact p.Prime] :
    IsEmpty (TauCeti.FormalGroupIso (FormalGroup.𝔾ₘ : FormalGroup (ZMod p)) FormalGroup.𝔾ₐ) :=
  isEmpty_formalGroupIso_multiplicative_additive

/-- Combined positive/contrast witness over `ZMod p` for any prime `p`: `𝔾ₘ` has height `1`,
`𝔾ₐ` has height `⊤`, `IsEmpty (TauCeti.FormalGroupIso 𝔾ₘ 𝔾ₐ)`, and their Lazard classifying
homomorphisms are distinct. -/
theorem witness_zmod_height_dichotomy (p : ℕ) [Fact p.Prime] :
    (FormalGroup.𝔾ₘ : FormalGroup (ZMod p)).height p = 1 ∧
      (FormalGroup.𝔾ₐ : FormalGroup (ZMod p)).height p = ⊤ ∧
      IsEmpty
        (TauCeti.FormalGroupIso (FormalGroup.𝔾ₘ : FormalGroup (ZMod p)) FormalGroup.𝔾ₐ) ∧
      lazardLift (FormalGroup.𝔾ₐ : FormalGroup (ZMod p)) ≠
        lazardLift (FormalGroup.𝔾ₘ : FormalGroup (ZMod p)) :=
  ⟨zmod_multiplicative_height_one p,
    zmod_additive_height_top p,
    zmod_isEmpty_iso_multiplicative_additive p,
    lazardLift_additive_ne_multiplicative (ZMod p)⟩

end RingTheory.FormalGroupInterop
