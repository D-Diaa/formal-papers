module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.ModularForms.MockModular
public import PaperLib.NumberTheory.ModularForms.UniformizerDescent
public import PaperLib.NumberTheory.ModularForms.WeierstrassZeta
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.RingTheory.Algebraic.Defs
public import TauCeti.NumberTheory.ModularForms.EichlerIntegral.Integral
public import TauCeti.NumberTheory.ModularForms.LevelOne.FunctionField
public import TauCeti.NumberTheory.ModularForms.Newforms.Fields

import TauCeti.Analysis.Complex.Fuchsian.Arithmetic
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Meromorphic
import TauCeti.Analysis.Complex.Fuchsian.Cusp.Growth
import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Fuchsian

/-!
# Scalar Weierstrass Mock Modular Forms and Pole-Canceling Modular Functions

This module develops the modular-curve cusp-growth theory and pole-cancellation obstruction
criterion for scalar Weierstrass forms on modular curves `X₀(N)` under standard Lean axioms, and
registers the Guerzhoy / Alfes–Griffin–Ono–Rolen existence theorem for the canonical
algebraic-coefficient pole-canceling modular function `M_f` attached to a weight-`2` rational
newform on `Γ₀(N)` as a `PaperLib` megatheorem.

## Main declarations

- **Under standard Lean axioms**:
  - `PaperLib.ModularForm.hasLinearExponentialGrowthAtCusps_of_forall_SL2Z`: reducing linear
    exponential cusp growth for a finite-index subgroup `Γ ≤ SL(2, ℤ)` to `SL(2, ℤ)`-translates at
    `i∞`.
  - `PaperLib.ModularForm.hasLinearExponentialGrowthAtCusps_finitePart`: any meromorphic function
    on the compactified modular curve `X(Γ)` pulls back on `ℍ` (via `.finitePart`) to a function
    with at most linear exponential growth at all cusps of `Γ`.
  - `PaperLib.ModularForm.exists_meromorphic_weierstrass_correction_of_notMem_lattice`:
    unconditional base case of pole-canceling correction (`M = 0`) when the Eichler integral avoids
    `L.lattice` on `ℍ`.
  - `PaperLib.ModularForm.compactifiedQuotientComap_jMeromorphicFunction_mem_coeffSubfield`:
    unconditional non-constant algebraic-coefficient (`ℚ`) modular function witness on `X₀(N)` for
    every `N ≥ 1` obtained by pulling back `jMeromorphicFunction`.
  - `PaperLib.ModularForm.not_exists_meromorphic_weierstrass_correction_of_period_obstruction`:
    sharpness theorem showing that when period invariance fails at a lattice point (`E(τ₀) ∈ L`,
    `E(γ τ₀) ∉ L`), no modular pole-canceling correction `(M, H_hol)` can exist.
  - `PaperLib.ModularForm.not_exists_meromorphic_weierstrass_correction_discriminant`: concrete
    witness on `CuspForm.discriminant` (`k = 12`, `Γ₀(1)`) refuting existence when the weight-`2`
    period invariance condition is violated.
- **Canonical megatheorem and corollary**:
  - `PaperLib.ModularForm.exists_meromorphic_weierstrass_correction`: Guerzhoy (2015, Thm. 1) /
    Alfes–Griffin–Ono–Rolen (2015, Thm. 1.1) existence of an algebraic-coefficient meromorphic
    modular function `M` on `X₀(N)` canceling all poles of `ζ_L(ℰ_f(τ)) - S(L) ℰ_f(τ)` on `ℍ`.
  - `PaperLib.ModularForm.exists_meromorphic_weierstrass_correction_mem_coeffSubfield`:
    `@[megatheorem_corollary]` consequence packaging `M` into the algebraic-coefficient subfield of
    `X₀(N)` together with holomorphicity of `H_hol` and cusp growth of `M.finitePart`.
-/

public section

noncomputable section

open Asymptotics Complex Filter Matrix Matrix.SpecialLinearGroup MeasureTheory OnePoint
  PeriodPair Set Subgroup Topology
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm Real Topology UpperHalfPlane

open ModularForm

namespace PaperLib.ModularForm

/-! ### 1. Cusp growth of pulled-back meromorphic modular functions (standard Lean axioms) -/

private lemma norm_sigma_apply (g : GL (Fin 2) ℝ) (z : ℂ) :
    ‖UpperHalfPlane.σ g z‖ = ‖z‖ := by
  simp only [UpperHalfPlane.σ]; split_ifs <;> simp

/-- For a finite-index subgroup `Γ ≤ SL(2, ℤ)`, linear exponential growth of `F` at every cusp of
`Γ` follows from linear exponential growth of `F ∣[k] σ` at `i∞` for all `σ : SL(2, ℤ)`. -/
theorem hasLinearExponentialGrowthAtCusps_of_forall_SL2Z {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    {k : ℤ} {F : ℍ → ℂ}
    (hSL : ∀ σ : SL(2, ℤ), HasLinearExponentialGrowthAtImInfty (F ∣[k] σ)) :
    HasLinearExponentialGrowthAtCusps Γ k F := by
  rw [hasLinearExponentialGrowthAtCusps_iff]
  intro c hc g hg
  have hcSL : IsCusp c 𝒮ℒ :=
    (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (Γ.map (mapGL ℝ))).mp hc
  obtain ⟨σ, hσ⟩ := isCusp_SL2Z_iff'.mp hcSL
  let u : GL (Fin 2) ℝ := (mapGL ℝ σ)⁻¹ * g
  have hu_fix : u • (OnePoint.infty : OnePoint ℝ) = OnePoint.infty := by
    simp only [u, mul_smul, hg, hσ, inv_smul_smul]
  have hu10 : u 1 0 = 0 := OnePoint.smul_infty_eq_self_iff.mp hu_fix
  have hu11 : u 1 1 ≠ 0 := fun h0 ↦
    u.det_ne_zero (by rw [Matrix.det_fin_two, hu10, h0]; ring)
  have hgu : g = mapGL ℝ σ * u := by simp [u]
  obtain ⟨C₀, hC₀⟩ := (hasLinearExponentialGrowthAtImInfty_iff _).mp (hSL σ)
  obtain ⟨M, A, hMA⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp hC₀
  let α : ℝ := |u.det.val| / (u 1 1) ^ 2
  have hα_pos : 0 < α := div_pos (abs_pos.mpr u.det_ne_zero) (sq_pos_of_ne_zero hu11)
  rw [hasLinearExponentialGrowthAtImInfty_iff]
  refine ⟨α * C₀, UpperHalfPlane.isBoundedAtImInfty_iff.mpr
    ⟨M * ‖((|u.det.val| : ℝ) : ℂ) ^ (k - 1) * (u 1 1 : ℂ) ^ (-k)‖,
      max (A / α) 1, fun τ hτ ↦ ?_⟩⟩
  have hden : UpperHalfPlane.denom u τ = (u 1 1 : ℂ) := by simp [UpperHalfPlane.denom, hu10]
  have him_u : (u • τ).im = α * τ.im := by
    rw [UpperHalfPlane.im_smul_eq_div_normSq, hden, Complex.normSq_ofReal]
    dsimp only [α]; ring
  have hτ_u : A ≤ (u • τ).im := by
    rw [him_u]; exact (div_le_iff₀' hα_pos).mp (le_trans (le_max_left _ _) hτ)
  have hslash : (F ∣[k] g) τ = UpperHalfPlane.σ u ((F ∣[k] σ) (u • τ)) *
      (((|u.det.val| : ℝ) : ℂ) ^ (k - 1) * (u 1 1 : ℂ) ^ (-k)) := by
    rw [hgu, SlashAction.slash_mul, ModularForm.slash_apply, SL_slash,
      Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, hden]; ring
  have hbound := hMA (u • τ) hτ_u
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at hbound ⊢
  rw [hslash, norm_mul, norm_sigma_apply, ← mul_assoc,
    show -(α * C₀) * τ.im = -C₀ * (u • τ).im by rw [him_u]; ring]
  simpa only [norm_mul] using mul_le_mul_of_nonneg_right hbound
    (norm_nonneg (((|u.det.val| : ℝ) : ℂ) ^ (k - 1) * (u 1 1 : ℂ) ^ (-k)))

/-- Every meromorphic function `M` on the compactified modular curve `X(Γ)` of a finite-index
subgroup `Γ ≤ SL(2, ℤ)` pulls back via `M.finitePart (.ofQuotient ⟦τ⟧)` to a function on `ℍ`
with at most linear exponential growth at all cusps of `Γ` in weight `0`. -/
theorem hasLinearExponentialGrowthAtCusps_finitePart {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (M : TauCeti.RiemannSurface.MeromorphicFunction
      (Γ.map (mapGL ℝ)).detOnePSLImage.CompactifiedQuotient) :
    HasLinearExponentialGrowthAtCusps Γ 0
      (fun τ : ℍ ↦ M.finitePart (.ofQuotient (Quotient.mk _ τ))) := by
  let ΓG := Γ.map (mapGL ℝ)
  let ΓP := ΓG.detOnePSLImage
  let f : ℍ → ℂ := fun τ ↦ M.finitePart (.ofQuotient (Quotient.mk _ τ))
  refine hasLinearExponentialGrowthAtCusps_of_forall_SL2Z fun σ ↦ ?_
  have hc_psl : (Γ.map sl2zToPSL2R).IsCuspPoint (sl2zToPSL2R σ • (∞ : OnePoint ℝ)) :=
    Subgroup.isCuspPoint_map_sl2zToPSL2R_smul_infty (H := Γ) σ
  have hc : ΓP.IsCuspPoint (sl2zToPSL2R σ • (∞ : OnePoint ℝ)) := by
    simpa only [ΓP, ΓG, Subgroup.detOnePSLImage_map_mapGL] using hc_psl
  have hsc : sl2zToPSL2R σ⁻¹ • (sl2zToPSL2R σ • (∞ : OnePoint ℝ)) = ∞ := by
    rw [map_inv, inv_smul_smul]
  obtain ⟨D, -, hDσ⟩ := hc.exists_cuspDatum hsc
  have hf_inv : ∀ (g : MulAction.stabilizer ΓP D.cusp) (z : ℍ), f (g • z) = f z := fun g z ↦
    congrArg (fun p ↦ M.finitePart (.ofQuotient p))
      (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g.1, rfl⟩))
  have hmero_cusp : MeromorphicAt (TauCeti.Subgroup.CuspDatum.cuspExtension D f) 0 := by
    rw [← Subgroup.CompactifiedQuotient.meromorphicAt_ofCusp_iff D (F := M.finitePart)
      (fun _ ↦ rfl)]
    exact M.meromorphicAt_finitePart _
  obtain ⟨-, K, hKD⟩ :=
    (TauCeti.Subgroup.CuspDatum.meromorphicAt_cuspExtension_zero_iff D f hf_inv).mp hmero_cusp
  let C : ℝ := 2 * Real.pi * K / D.width
  obtain ⟨B, hB⟩ := hKD.bound
  rw [hasLinearExponentialGrowthAtImInfty_iff]
  refine ⟨C, UpperHalfPlane.isBoundedAtImInfty_iff.mpr ?_⟩
  obtain ⟨A, hA⟩ := Filter.eventually_atTop.mp (Filter.eventually_comap.mp hB)
  refine ⟨max B 0, A, fun τ hτ ↦ ?_⟩
  have hBτ := hA τ.im hτ τ rfl
  have hinv_smul : D.scaling⁻¹ • τ = σ • τ := by
    rw [hDσ, map_inv, inv_inv, UpperHalfPlane.sl2zToPSL2R_smul]
  have hslash : (f ∣[(0 : ℤ)] σ) τ = f (D.scaling⁻¹ • τ) := by
    rw [SL_slash_apply, neg_zero, zpow_zero, mul_one, hinv_smul]
  have hnorm_exp : ‖Real.exp (2 * Real.pi * (K : ℝ) * τ.im / D.width)‖ = Real.exp (C * τ.im) := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    congr 1; dsimp only [C]; ring
  rw [hnorm_exp] at hBτ
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, hslash]
  have hcancel : Real.exp (-C * τ.im) * Real.exp (C * τ.im) = 1 := by
    rw [← Real.exp_add, show -C * τ.im + C * τ.im = 0 by ring, Real.exp_zero]
  calc Real.exp (-C * τ.im) * ‖f (D.scaling⁻¹ • τ)‖
      ≤ Real.exp (-C * τ.im) * (B * Real.exp (C * τ.im)) := by
        gcongr
    _ = B * (Real.exp (-C * τ.im) * Real.exp (C * τ.im)) := by ring
    _ = B := by rw [hcancel, mul_one]
    _ ≤ max B 0 := le_max_left _ _

/-! ### 2. Base cases and hypothesis-sharpness counterexamples (standard Lean axioms) -/

/-- **Unconditional base case (`M = 0`)**: whenever the Eichler integral of a rational weight-`2`
newform `f` avoids `L.lattice` everywhere on `ℍ`, `M = 0` satisfies the algebraic-coefficient and
holomorphic-cancellation conclusions unconditionally under standard Lean axioms. -/
theorem exists_meromorphic_weierstrass_correction_of_notMem_lattice {N : ℕ} [NeZero N]
    (f : HeckeRing.GL2.Newform N 2) (L : PeriodPair)
    (havoid : ∀ τ : ℍ, TauCeti.eichlerIntegral 1 1 f.toCuspForm τ ∉ L.lattice) :
    ∃ M : TauCeti.RiemannSurface.MeromorphicFunction
        ((CongruenceSubgroup.Gamma0 N).map (mapGL ℝ)).detOnePSLImage.CompactifiedQuotient,
      (∀ n : ℤ, IsAlgebraic ℚ
        ((Subgroup.CompactifiedQuotient.laurentQExpansion
          (Subgroup.cuspDatumInftyDetOnePSLImage
            ((CongruenceSubgroup.Gamma0 N).map (mapGL ℝ))
            (CongruenceSubgroup.periods_Gamma0 N)) M).coeff n)) ∧
      (∃ H_hol : ℍ → ℂ, ModularForm.IsHolomorphicOnUpperHalfPlane H_hol ∧
        ∀ τ : ℍ, TauCeti.eichlerIntegral 1 1 f.toCuspForm τ ∉ L.lattice →
          M (.ofQuotient (Quotient.mk _ τ)) ≠ ∞ ∧
          H_hol τ = L.weierstrassZeta (TauCeti.eichlerIntegral 1 1 f.toCuspForm τ) -
            L.eisensteinS * TauCeti.eichlerIntegral 1 1 f.toCuspForm τ -
            M.finitePart (.ofQuotient (Quotient.mk _ τ))) := by
  refine ⟨0, fun n ↦ ?_, fun τ ↦
      L.weierstrassZeta (TauCeti.eichlerIntegral 1 1 f.toCuspForm τ) -
        L.eisensteinS * TauCeti.eichlerIntegral 1 1 f.toCuspForm τ,
      ?_, fun τ _ ↦ ?_⟩
  · simp [isAlgebraic_zero]
  · rw [isHolomorphicOnUpperHalfPlane_iff]
    intro τ
    have h1 := TauCeti.one_mem_strictPeriods_Gamma1_map N
    have : Fact (IsCusp OnePoint.infty ((CongruenceSubgroup.Gamma1 N).map (mapGL ℝ))) :=
      ⟨((CongruenceSubgroup.Gamma1 N).map (mapGL ℝ)).isCusp_of_mem_strictPeriods one_pos h1⟩
    have hE_diff : DifferentiableOn ℂ
        (fun w : ℂ ↦ TauCeti.eichlerIntegral 1 1 f.toCuspForm (ofComplex w))
        {w : ℂ | 0 < w.im} := by
      change DifferentiableOn ℂ ((TauCeti.eichlerIntegral 1 1 f.toCuspForm) ∘ ofComplex)
        {w : ℂ | 0 < w.im}
      rw [← UpperHalfPlane.mdifferentiable_iff]
      exact TauCeti.mdifferentiable_eichlerIntegral one_pos
        (SlashInvariantFormClass.periodic_comp_ofComplex f.toCuspForm h1)
        (ModularFormClass.holo f.toCuspForm)
        (ModularFormClass.bdd_at_infty f.toCuspForm) 1
    have hE_an : AnalyticAt ℂ (fun w : ℂ ↦ TauCeti.eichlerIntegral 1 1 f.toCuspForm (ofComplex w))
        (τ : ℂ) :=
      (hE_diff.analyticOnNhd UpperHalfPlane.isOpen_upperHalfPlaneSet) (τ : ℂ) τ.im_pos
    have hζ_an : AnalyticAt ℂ L.weierstrassZeta
        (TauCeti.eichlerIntegral 1 1 f.toCuspForm (ofComplex (τ : ℂ))) := by
      rw [UpperHalfPlane.ofComplex_apply]
      exact L.analyticAt_weierstrassZeta_of_notMem_lattice (havoid τ)
    have hcomp : AnalyticAt ℂ
        (L.weierstrassZeta ∘ fun w : ℂ ↦ TauCeti.eichlerIntegral 1 1 f.toCuspForm (ofComplex w))
        (τ : ℂ) :=
      AnalyticAt.comp (f := fun w : ℂ ↦ TauCeti.eichlerIntegral 1 1 f.toCuspForm (ofComplex w))
        hζ_an hE_an
    have hdiff : DifferentiableAt ℂ (fun w : ℂ ↦
        L.weierstrassZeta (TauCeti.eichlerIntegral 1 1 f.toCuspForm (ofComplex w)) -
          L.eisensteinS * TauCeti.eichlerIntegral 1 1 f.toCuspForm (ofComplex w)) (τ : ℂ) :=
      (hcomp.sub (analyticAt_const.mul hE_an)).differentiableAt
    exact UpperHalfPlane.mdifferentiableAt_iff.mpr hdiff
  · refine ⟨by simp [TauCeti.RiemannSurface.MeromorphicFunction.coe_zero], ?_⟩
    simp [TauCeti.RiemannSurface.MeromorphicFunction.finitePart_zero]

/-- **Unconditional non-vacuity and algebraic-coefficient witness on `X₀(N)`**: for every `N ≥ 1`,
pulling back `jMeromorphicFunction` along `X₀(N) → X(1)` yields a non-constant meromorphic modular
function on `X₀(N)` whose Laurent `q`-expansion at `∞` has rational (`IsAlgebraic ℚ`)
coefficients. -/
theorem compactifiedQuotientComap_jMeromorphicFunction_mem_coeffSubfield (N : ℕ) [NeZero N] :
    let ΓP := ((CongruenceSubgroup.Gamma0 N).map (mapGL ℝ)).detOnePSLImage
    let hle : ΓP ≤ psl2zToPSL2R.range := by
      dsimp only [ΓP]
      rw [Subgroup.detOnePSLImage_map_mapGL]
      exact Subgroup.map_sl2zToPSL2R_le_range_psl2zToPSL2R (CongruenceSubgroup.Gamma0 N)
    let jN := Subgroup.compactifiedQuotientComap hle TauCeti.ModularGroup.jMeromorphicFunction
    (∀ n : ℤ, IsAlgebraic ℚ
      ((Subgroup.CompactifiedQuotient.laurentQExpansion
        (Subgroup.cuspDatumInftyDetOnePSLImage
          ((CongruenceSubgroup.Gamma0 N).map (mapGL ℝ))
          (CongruenceSubgroup.periods_Gamma0 N)) jN).coeff n)) ∧
      jN (.ofQuotient (Quotient.mk _ UpperHalfPlane.I)) =
        (((1728 : ℂ) : OnePoint ℂ)) ∧
      jN (.ofQuotient (Quotient.mk _ UpperHalfPlane.I)) ≠
        jN (.ofCusp (Subgroup.cuspDatumInftyDetOnePSLImage
          ((CongruenceSubgroup.Gamma0 N).map (mapGL ℝ))
          (CongruenceSubgroup.periods_Gamma0 N)).cuspOrbit) := by
  intro ΓP hle jN
  let D := Subgroup.cuspDatumInftyDetOnePSLImage
    ((CongruenceSubgroup.Gamma0 N).map (mapGL ℝ)) (CongruenceSubgroup.periods_Gamma0 N)
  have hmem : jN ∈ Subgroup.CompactifiedQuotient.coeffSubfield D ⊥ :=
    (Subgroup.CompactifiedQuotient.compactifiedQuotientComap_mem_coeffSubfield_iff hle
      (D := D) (E := TauCeti.ModularGroup.cuspDatumInfty) (by simp [D])).mpr
      (TauCeti.ModularGroup.jMeromorphicFunction_mem_coeffSubfield ⊥)
  have hmem_alg : jN ∈ Subgroup.CompactifiedQuotient.coeffSubfield D
      (algebraicClosure ℚ ℂ).toSubfield :=
    (Subgroup.CompactifiedQuotient.coeffSubfield_mono D bot_le) hmem
  have hcoeff : ∀ n : ℤ, IsAlgebraic ℚ
      ((Subgroup.CompactifiedQuotient.laurentQExpansion D jN).coeff n) := fun n ↦
    mem_algebraicClosure_iff.mp ((Subgroup.CompactifiedQuotient.mem_coeffSubfield D).mp hmem_alg n)
  have hI : jN (.ofQuotient (Quotient.mk _ UpperHalfPlane.I)) = ((1728 : ℂ) : OnePoint ℂ) := by
    simp [jN, TauCeti.ModularGroup.coe_jMeromorphicFunction,
      TauCeti.ModularGroup.jSphere_ofQuotient, TauCeti.ModularForm.j_I]
  have hinf : jN (.ofCusp D.cuspOrbit) = ∞ := by
    have hcusp : Subgroup.cuspOrbitMap hle D.cuspOrbit = TauCeti.ModularGroup.cuspOrbitInfty :=
      Subsingleton.elim _ _
    simp [jN, hcusp, TauCeti.ModularGroup.coe_jMeromorphicFunction]
  exact ⟨hcoeff, hI, by rw [hI, hinf]; exact OnePoint.coe_ne_infty _⟩

private lemma not_eventuallyConst_tauCeti_eichlerIntegral {Γ : Subgroup SL(2, ℤ)}
    {k : ℤ} (f : CuspForm (Γ.map (mapGL ℝ)) k)
    (h1 : (1 : ℝ) ∈ (Γ.map (mapGL ℝ)).strictPeriods) (hf_ne : (f : ℍ → ℂ) ≠ 0) (τ : ℍ) :
    ¬ EventuallyConst (fun w : ℂ ↦ TauCeti.eichlerIntegral 1 1 f (ofComplex w)) (𝓝 (τ : ℂ)) := by
  intro hconst
  obtain ⟨c, hc⟩ := eventuallyConst_iff_exists_eventuallyEq.mp hconst
  have hderiv :
      deriv (fun w : ℂ ↦ TauCeti.eichlerIntegral 1 1 f (ofComplex w)) =ᶠ[𝓝 (τ : ℂ)] 0 := by
    filter_upwards [hc.eventually_nhds] with w hw
    have hw' : (fun z : ℂ ↦ TauCeti.eichlerIntegral 1 1 f (ofComplex z)) =ᶠ[𝓝 w] fun _ ↦ c := hw
    exact hw'.deriv_eq.trans (by simp)
  have : Fact (IsCusp OnePoint.infty (Γ.map (mapGL ℝ))) :=
    ⟨(Γ.map (mapGL ℝ)).isCusp_of_mem_strictPeriods one_pos h1⟩
  have hD : Derivative.normalizedDerivOfComplex (TauCeti.eichlerIntegral 1 1 f) =
      fun z : ℍ ↦ f z := by
    have h0 := TauCeti.normalizedDerivOfComplex_eichlerIntegral_one one_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex f h1) (ModularFormClass.holo f)
      (ModularFormClass.bdd_at_infty f)
    simpa [CuspFormClass.qExpansion_coeff_zero f one_pos h1] using h0
  have hf_loc : ((f : ℍ → ℂ) ∘ ofComplex) =ᶠ[𝓝 (τ : ℂ)] 0 := by
    filter_upwards [hderiv, isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hdw hwin
    have hw_coe : (ofComplex w : ℂ) = w :=
      congrArg UpperHalfPlane.coe (ofComplex_apply_of_im_pos hwin)
    have hdw' : f (ofComplex w) =
        (2 * π * I)⁻¹ * deriv (fun z : ℂ ↦ TauCeti.eichlerIntegral 1 1 f (ofComplex z)) w := by
      have this := congrFun hD (ofComplex w)
      rw [Derivative.normalizedDerivOfComplex] at this
      change (2 * π * I)⁻¹ *
          deriv (fun z : ℂ ↦ TauCeti.eichlerIntegral 1 1 f (ofComplex z))
            ((ofComplex w : ℍ) : ℂ) = f (ofComplex w) at this
      simpa [hw_coe] using this.symm
    simp only [Function.comp_apply, Pi.zero_apply]
    rw [hdw', hdw, Pi.zero_apply, mul_zero]
  have hf_an : AnalyticOnNhd ℂ ((f : ℍ → ℂ) ∘ ofComplex) upperHalfPlaneSet :=
    (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo f)).analyticOnNhd
      isOpen_upperHalfPlaneSet
  have hf_zero_on : EqOn ((f : ℍ → ℂ) ∘ ofComplex) 0 upperHalfPlaneSet :=
    hf_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_halfSpace_im_gt 0).isPreconnected τ.im_pos hf_loc
  apply hf_ne
  ext z
  simpa [ofComplex_apply] using hf_zero_on z.im_pos

/-- **Hypothesis-sharpness obstruction**: if the period-invariance hypothesis fails at a point
`τ₀ ∈ ℍ` (so that `ℰ_f(τ₀) ∈ L` while `ℰ_f(γ τ₀) ∉ L` for some `γ ∈ Γ`), then no modular
pole-canceling pair `(M, H_hol)` can exist on `X(Γ)` (under standard Lean axioms). -/
theorem not_exists_meromorphic_weierstrass_correction_of_period_obstruction
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] (h1 : (1 : ℝ) ∈ (Γ.map (mapGL ℝ)).strictPeriods)
    {k : ℤ} (f : CuspForm (Γ.map (mapGL ℝ)) k) (L : PeriodPair)
    (hobs : ∃ γ ∈ Γ, ∃ τ₀ : ℍ,
      TauCeti.eichlerIntegral 1 1 f τ₀ ∈ L.lattice ∧
      TauCeti.eichlerIntegral 1 1 f (γ • τ₀) ∉ L.lattice) :
    ¬ ∃ M : TauCeti.RiemannSurface.MeromorphicFunction
        (Γ.map (mapGL ℝ)).detOnePSLImage.CompactifiedQuotient,
      ∃ H_hol : ℍ → ℂ, ModularForm.IsHolomorphicOnUpperHalfPlane H_hol ∧
        ∀ τ : ℍ, TauCeti.eichlerIntegral 1 1 f τ ∉ L.lattice →
          M (.ofQuotient (Quotient.mk _ τ)) ≠ ∞ ∧
          H_hol τ = L.weierstrassZeta (TauCeti.eichlerIntegral 1 1 f τ) -
            L.eisensteinS * TauCeti.eichlerIntegral 1 1 f τ -
            M.finitePart (.ofQuotient (Quotient.mk _ τ)) := by
  rintro ⟨M, H_hol, hH, hrel⟩
  obtain ⟨γ, hγ, τ₀, hmem, hnot⟩ := hobs
  have hf_ne : (f : ℍ → ℂ) ≠ 0 := by
    intro h0
    have hE0 : TauCeti.eichlerIntegral 1 1 (f : ℍ → ℂ) (γ • τ₀) = 0 := by
      simp [h0]
    exact hnot (hE0 ▸ L.lattice.zero_mem)
  have : Fact (IsCusp OnePoint.infty (Γ.map (mapGL ℝ))) :=
    ⟨(Γ.map (mapGL ℝ)).isCusp_of_mem_strictPeriods one_pos h1⟩
  let E : ℂ → ℂ := fun w ↦ TauCeti.eichlerIntegral 1 1 f (ofComplex w)
  have hE_diff : DifferentiableOn ℂ E {w : ℂ | 0 < w.im} := by
    change DifferentiableOn ℂ ((TauCeti.eichlerIntegral 1 1 f) ∘ ofComplex) {w : ℂ | 0 < w.im}
    rw [← UpperHalfPlane.mdifferentiable_iff]
    exact TauCeti.mdifferentiable_eichlerIntegral one_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex f h1)
      (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f) 1
  have hE_an : AnalyticAt ℂ E (τ₀ : ℂ) :=
    (hE_diff.analyticOnNhd isOpen_upperHalfPlaneSet) (τ₀ : ℂ) τ₀.im_pos
  have hE_nc : ¬ EventuallyConst E (𝓝 (τ₀ : ℂ)) :=
    not_eventuallyConst_tauCeti_eichlerIntegral f h1 hf_ne τ₀
  have hE_val : E (τ₀ : ℂ) = TauCeti.eichlerIntegral 1 1 f τ₀ := by simp [E]
  -- Compute negative meromorphic order of `Z_+` at `τ₀`.
  have hζ_mero : MeromorphicAt (L.weierstrassZeta ∘ E) (τ₀ : ℂ) :=
    (L.meromorphicAt_weierstrassZeta _).comp_analyticAt hE_an
  have hlin_an : AnalyticAt ℂ (fun z : ℂ ↦ -(L.eisensteinS * E z)) (τ₀ : ℂ) :=
    (analyticAt_const.mul hE_an).neg
  have hord_E_ne_top : analyticOrderAt (fun w ↦ E w - E (τ₀ : ℂ)) (τ₀ : ℂ) ≠ ⊤ :=
    (not_iff_not.mpr eventuallyConst_iff_analyticOrderAt_sub_eq_top).mp hE_nc
  have hord_E_pos : 0 < analyticOrderAt (fun w ↦ E w - E (τ₀ : ℂ)) (τ₀ : ℂ) := by
    rw [pos_iff_ne_zero, ne_eq, (hE_an.fun_sub analyticAt_const).analyticOrderAt_eq_zero]; simp
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hord_E_ne_top
  have hm_pos : 0 < m := by exact_mod_cast (hm.symm ▸ hord_E_pos : (0 : ℕ∞) < m)
  have hord_neg : meromorphicOrderAt (L.weierstrassZeta ∘ E) (τ₀ : ℂ) = ↑(-(m : ℤ)) := by
    rw [(L.meromorphicAt_weierstrassZeta (E (τ₀ : ℂ))).meromorphicOrderAt_comp hE_an hE_nc,
      L.meromorphicOrderAt_weierstrassZeta_of_mem_lattice (hE_val ▸ hmem), ← hm,
      ENat.map_natCast, show (-1 : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) from rfl,
      ← WithTop.coe_mul]
    congr 1; ring
  let Zplus : ℂ → ℂ := fun z ↦ L.weierstrassZeta (E z) - L.eisensteinS * E z
  have hZ_mero : MeromorphicAt Zplus (τ₀ : ℂ) :=
    hζ_mero.sub (analyticAt_const.mul hE_an).meromorphicAt
  have hZ_ord : meromorphicOrderAt Zplus (τ₀ : ℂ) = ↑(-(m : ℤ)) := by
    have hlt : meromorphicOrderAt (L.weierstrassZeta ∘ E) (τ₀ : ℂ) <
        meromorphicOrderAt (fun z : ℂ ↦ -(L.eisensteinS * E z)) (τ₀ : ℂ) := by
      refine lt_of_lt_of_le ?_ hlin_an.meromorphicOrderAt_nonneg
      rw [hord_neg]; exact WithTop.coe_lt_coe.mpr (by omega)
    have hadd_eq : Zplus = (L.weierstrassZeta ∘ E) + fun z : ℂ ↦ -(L.eisensteinS * E z) := by
      ext z; simp [Zplus, sub_eq_add_neg]
    rw [hadd_eq, meromorphicOrderAt_add_of_ne hζ_mero hlin_an.meromorphicAt hlt.ne,
      min_eq_left hlt.le, hord_neg]
  obtain ⟨g, hg_an, hg_ne, hZg⟩ := (meromorphicOrderAt_eq_int_iff hZ_mero).mp hZ_ord
  -- Near `τ₀`, `E w ∉ L.lattice` on a punctured neighborhood, so `Zplus` agrees with `H_hol + M`.
  obtain ⟨r, hr_pos, hr⟩ := L.exists_pos_norm_le_of_ne_zero
  have hE_ne_ev : ∀ᶠ w in 𝓝[≠] (τ₀ : ℂ), E w ≠ E (τ₀ : ℂ) := by
    by_contra hnot_ev
    have hfreq : ∃ᶠ w in 𝓝[≠] (τ₀ : ℂ), (fun z ↦ E z - E (τ₀ : ℂ)) w = 0 := by
      simpa [Filter.not_eventually, sub_eq_zero] using hnot_ev
    have hev0 := (hE_an.fun_sub analyticAt_const).frequently_zero_iff_eventually_zero.mp hfreq
    exact hE_nc (eventuallyConst_iff_exists_eventuallyEq.mpr
      ⟨E (τ₀ : ℂ), hev0.mono fun w hw ↦ sub_eq_zero.mp hw⟩)
  have hE_ball_nhds : ∀ᶠ w in 𝓝 (τ₀ : ℂ), ‖E w - E (τ₀ : ℂ)‖ < r := by
    simpa [dist_eq_norm] using hE_an.continuousAt.tendsto.eventually
      (Metric.ball_mem_nhds (E (τ₀ : ℂ)) hr_pos)
  have hE_ball_ev : ∀ᶠ w in 𝓝[≠] (τ₀ : ℂ), ‖E w - E (τ₀ : ℂ)‖ < r :=
    nhdsWithin_le_nhds hE_ball_nhds
  have him_ev : ∀ᶠ w in 𝓝[≠] (τ₀ : ℂ), 0 < w.im :=
    nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds τ₀.im_pos)
  let G : ℂ → ℂ :=
    fun w ↦ H_hol (ofComplex w) + M.finitePart (.ofQuotient (Quotient.mk _ (ofComplex w)))
  have hZG_ev : Zplus =ᶠ[𝓝[≠] (τ₀ : ℂ)] G := by
    filter_upwards [hE_ne_ev, hE_ball_ev, him_ev] with w hne hball hwin
    have hw_notMem : TauCeti.eichlerIntegral 1 1 f (ofComplex w) ∉ L.lattice := by
      intro hwm
      have hsub_mem : E w - E (τ₀ : ℂ) ∈ L.lattice :=
        L.lattice.sub_mem (by simpa [E] using hwm) (hE_val ▸ hmem)
      have hsub_ne : E w - E (τ₀ : ℂ) ≠ 0 := sub_ne_zero.mpr hne
      exact not_lt_of_ge (hr ⟨_, hsub_mem⟩ hsub_ne) hball
    have hrelw := (hrel (ofComplex w) hw_notMem).2
    have heqE : E w = TauCeti.eichlerIntegral 1 1 f (ofComplex w) := rfl
    dsimp only [Zplus, G]
    rw [heqE, hrelw]
    ring
  -- `G` is continuous at `(τ₀ : ℂ)` because `γ • τ₀` avoids poles of `M`.
  let ΓP := (Γ.map (mapGL ℝ)).detOnePSLImage
  have hM_eq_γ :
      M (.ofQuotient (Quotient.mk _ (γ • τ₀))) = M (.ofQuotient (Quotient.mk _ τ₀)) := by
    refine congrArg (fun p ↦ M (.ofQuotient p)) (Quotient.sound (MulAction.orbitRel_apply.mpr ?_))
    refine ⟨⟨glPosToPSL2R ⟨mapGL ℝ γ, Subgroup.HasDetOne.le_glPos _
      (Subgroup.mem_map_of_mem _ hγ)⟩, Subgroup.mem_detOnePSLImage_iff.mpr
      ⟨mapGL ℝ γ, Subgroup.mem_map_of_mem _ hγ, rfl⟩⟩, ?_⟩
    change glPosToPSL2R ⟨mapGL ℝ γ, _⟩ • τ₀ = γ • τ₀
    rw [UpperHalfPlane.glPosToPSL2R_smul]
    rfl
  have hM_ne_inf : M (.ofQuotient (Quotient.mk _ (ofComplex (τ₀ : ℂ)))) ≠ ∞ := by
    simpa [← hM_eq_γ] using (hrel (γ • τ₀) hnot).1
  have hG_cont : ContinuousAt G (τ₀ : ℂ) := by
    have hH_cont : ContinuousAt (fun w : ℂ ↦ H_hol (ofComplex w)) (τ₀ : ℂ) :=
      ((UpperHalfPlane.mdifferentiable_iff.mp
        ((isHolomorphicOnUpperHalfPlane_iff _).mp hH)).continuousOn
        (τ₀ : ℂ) τ₀.im_pos).continuousAt (isOpen_upperHalfPlaneSet.mem_nhds τ₀.im_pos)
    have hquot_cont : ContinuousAt
        (fun w : ℂ ↦ (Subgroup.CompactifiedQuotient.ofQuotient
          (Quotient.mk (MulAction.orbitRel ΓP ℍ) (ofComplex w)))) (τ₀ : ℂ) :=
      (Subgroup.CompactifiedQuotient.continuous_ofQuotient.continuousAt.comp
        continuous_quotient_mk'.continuousAt).comp
          (UpperHalfPlane.mdifferentiableAt_ofComplex τ₀.im_pos).continuousAt
    have hM_cont : ContinuousAt
        (fun w : ℂ ↦ M.finitePart (.ofQuotient (Quotient.mk _ (ofComplex w)))) (τ₀ : ℂ) :=
      ContinuousAt.comp (x := (τ₀ : ℂ))
        (TauCeti.RiemannSurface.MeromorphicFunction.continuousAt_finitePart hM_ne_inf)
        hquot_cont
    exact hH_cont.add hM_cont
  -- Multiplying `Zplus` by `(w - τ₀)^m` yields both `0` and `g τ₀ ≠ 0`.
  have hlim1 : Tendsto (fun w : ℂ ↦ (w - (τ₀ : ℂ)) ^ m * Zplus w) (𝓝[≠] (τ₀ : ℂ)) (𝓝 0) := by
    have hcont0 : ContinuousAt (fun w : ℂ ↦ (w - (τ₀ : ℂ)) ^ m * G w) (τ₀ : ℂ) :=
      ((continuousAt_id.sub continuousAt_const).pow m).mul hG_cont
    have hval0 : (fun w : ℂ ↦ (w - (τ₀ : ℂ)) ^ m * G w) (τ₀ : ℂ) = 0 := by
      simp [hm_pos.ne']
    have hlimG : Tendsto (fun w : ℂ ↦ (w - (τ₀ : ℂ)) ^ m * G w) (𝓝[≠] (τ₀ : ℂ)) (𝓝 0) :=
      hval0 ▸ hcont0.tendsto.mono_left nhdsWithin_le_nhds
    exact hlimG.congr' (hZG_ev.mono fun w hw ↦ by simp [hw])
  have hlim2 : Tendsto (fun w : ℂ ↦ (w - (τ₀ : ℂ)) ^ m * Zplus w)
      (𝓝[≠] (τ₀ : ℂ)) (𝓝 (g (τ₀ : ℂ))) := by
    have hg_lim : Tendsto g (𝓝[≠] (τ₀ : ℂ)) (𝓝 (g (τ₀ : ℂ))) :=
      hg_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine hg_lim.congr' ?_
    filter_upwards [hZg, self_mem_nhdsWithin] with w hwg hne
    have hsub : w - (τ₀ : ℂ) ≠ 0 := sub_ne_zero.mpr hne
    rw [hwg, smul_eq_mul, _root_.zpow_neg, zpow_natCast]
    field_simp [hsub]
  exact hg_ne (tendsto_nhds_unique hlim2 hlim1)

private lemma discriminant_imagAxis_pos {y : ℝ} (hy : 0 < y) :
    ∃ d : ℝ, 0 < d ∧ ModularForm.discriminant (ofComplex (I * (y : ℂ))) = (d : ℂ) := by
  let z : ℍ := ofComplex (I * (y : ℂ))
  have him : 0 < (I * (y : ℂ)).im := by simp [hy]
  have hz : (z : ℂ) = I * (y : ℂ) := congrArg UpperHalfPlane.coe (ofComplex_apply_of_im_pos him)
  let r : ℝ := Real.exp (-2 * Real.pi * y)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hq : Function.Periodic.qParam 1 (z : ℂ) = (r : ℂ) := by
    rw [Function.Periodic.qParam, hz, Complex.ofReal_one, div_one]
    dsimp only [r]; rw [Complex.ofReal_exp]; congr 1; push_cast; ring_nf; rw [I_sq]; ring
  have hsum_r : Summable fun n : ℕ ↦ ‖(-r ^ (n + 1) : ℝ)‖ := by
    simp_rw [norm_neg, Real.norm_of_nonneg (pow_nonneg hr_pos.le _), pow_succ']
    exact (summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left r
  have hsum_c : Summable fun n : ℕ ↦ ‖(-(r : ℂ) ^ (n + 1))‖ := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hr_pos.le] using hsum_r
  let P : ℝ := ∑' s : Finset ℕ, ∏ i ∈ s, (-r ^ (i + 1))
  have htprod : (∏' n : ℕ, (1 - Function.Periodic.qParam 1 (z : ℂ) ^ (n + 1))) = (P : ℂ) := by
    have heta (n : ℕ) :
        1 - Function.Periodic.qParam 1 (z : ℂ) ^ (n + 1) = 1 + (-(r : ℂ) ^ (n + 1)) := by
      rw [hq, sub_eq_add_neg]
    simp_rw [heta]
    rw [tprod_one_add (summable_finsetProd_of_summable_norm hsum_c)]
    dsimp only [P]; rw [Complex.ofReal_tsum]
    exact tsum_congr fun s ↦ by push_cast; rfl
  have hmult : Multipliable fun n : ℕ ↦ 1 - Function.Periodic.qParam 1 (z : ℂ) ^ (n + 1) :=
    ModularForm.multipliable_one_sub_pow
      (by rw [hq, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; exact hr_lt)
  have hΔ : ModularForm.discriminant z = ((r * (P ^ 12) ^ 2 : ℝ) : ℂ) := by
    rw [ModularForm.discriminant_eq_q_prod, hq]
    change (r : ℂ) * ∏' n : ℕ, (1 - Function.Periodic.qParam 1 (z : ℂ) ^ (n + 1)) ^ 24 = _
    rw [hmult.tprod_pow 24, htprod]; push_cast; ring
  have hd_ne : r * (P ^ 12) ^ 2 ≠ 0 := fun h0 ↦
    ModularForm.discriminant_ne_zero z (by rw [hΔ, h0, Complex.ofReal_zero])
  exact ⟨r * (P ^ 12) ^ 2,
    lt_of_le_of_ne (mul_nonneg hr_pos.le (sq_nonneg _)) hd_ne.symm, hΔ⟩

/-- **Concrete counterexample without weight-`2` period invariance**: for `CuspForm.discriminant`
(`k = 12`, `Γ₀(1)`), choosing the lattice `L` generated by `ℰ_Δ(i/2) * ⟨i, 1⟩` produces
`ℰ_Δ(i/2) ∈ L` while `0 < ℰ_Δ(2i) < ℰ_Δ(i/2)` forces `ℰ_Δ(S • (i/2)) ∉ L`, refuting the
existence of any modular pole-canceling correction `(M, H_hol)`. -/
theorem not_exists_meromorphic_weierstrass_correction_discriminant :
    let Δ₁ : CuspForm ((CongruenceSubgroup.Gamma0 1).map (mapGL ℝ)) 12 :=
      CuspForm.restrict ((CongruenceSubgroup.Gamma0 1).map_le_range (mapGL ℝ)) CuspForm.discriminant
    ∃ (L : PeriodPair), 0 < L.orientedArea ∧
      ¬ ∃ M : TauCeti.RiemannSurface.MeromorphicFunction
          ((CongruenceSubgroup.Gamma0 1).map (mapGL ℝ)).detOnePSLImage.CompactifiedQuotient,
        ∃ H_hol : ℍ → ℂ, ModularForm.IsHolomorphicOnUpperHalfPlane H_hol ∧
          ∀ τ : ℍ, TauCeti.eichlerIntegral 1 1 Δ₁ τ ∉ L.lattice →
            M (.ofQuotient (Quotient.mk _ τ)) ≠ ∞ ∧
            H_hol τ = L.weierstrassZeta (TauCeti.eichlerIntegral 1 1 Δ₁ τ) -
              L.eisensteinS * TauCeti.eichlerIntegral 1 1 Δ₁ τ -
              M.finitePart (.ofQuotient (Quotient.mk _ τ)) := by
  intro Δ₁
  have h1 : (1 : ℝ) ∈ ((CongruenceSubgroup.Gamma0 1).map (mapGL ℝ)).strictPeriods :=
    CongruenceSubgroup.strictPeriods_Gamma0 1 ▸ AddSubgroup.mem_zmultiples 1
  have hE_disc (τ : ℍ) :
      TauCeti.eichlerIntegral 1 1 Δ₁ τ = TauCeti.eichlerIntegral 1 1 CuspForm.discriminant τ :=
    rfl
  let τ₀ : ℍ := ofComplex (I * ((1 / 2 : ℝ) : ℂ))
  have hτ₀_coe : (τ₀ : ℂ) = I * ((1 / 2 : ℝ) : ℂ) :=
    congrArg UpperHalfPlane.coe (ofComplex_apply_of_im_pos (by simp))
  have hSτ₀ : ModularGroup.S • τ₀ = ofComplex (I * (2 : ℂ)) := by
    apply UpperHalfPlane.ext
    have hS_coe : ((ModularGroup.S • τ₀ : ℍ) : ℂ) = (-((τ₀ : ℂ)))⁻¹ := by
      rw [UpperHalfPlane.modular_S_smul]
    rw [hS_coe, hτ₀_coe,
      congrArg UpperHalfPlane.coe (ofComplex_apply_of_im_pos (by simp))]
    field_simp [I_ne_zero]
    rw [I_sq]; norm_num
  have hE_eq (y : ℝ) (hy : 0 < y) :
      ∃ v : ℝ, 0 < v ∧
        TauCeti.eichlerIntegral 1 1 Δ₁ (ofComplex (I * (y : ℂ))) =
          (2 * Real.pi * v : ℝ) ∧
        (v = ∫ t in Ioi (0 : ℝ),
          (ModularForm.discriminant (ofComplex (I * ((y + t : ℝ) : ℂ)))).re) ∧
        IntegrableOn (fun t : ℝ ↦
          (ModularForm.discriminant (ofComplex (I * ((y + t : ℝ) : ℂ)))).re) (Ioi 0) := by
    have him : 0 < (I * (y : ℂ)).im := by simp [hy]
    let τy : ℍ := ofComplex (I * (y : ℂ))
    have hτy : (τy : ℂ) = I * (y : ℂ) :=
      congrArg UpperHalfPlane.coe (ofComplex_apply_of_im_pos him)
    have hint_c := TauCeti.CuspFormClass.integrableOn_eichlerIntegrand
      CuspForm.discriminant one_pos one_mem_strictPeriods_SL 0 τy
    simp only [pow_zero, mul_one, CuspForm.coe_discriminant] at hint_c
    let d : ℝ → ℝ := fun t ↦
      (ModularForm.discriminant (ofComplex (I * ((y + t : ℝ) : ℂ)))).re
    have hd_spec (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
        0 < d t ∧ ModularForm.discriminant (ofComplex ((τy : ℂ) + (t : ℂ) * I)) = (d t : ℂ) := by
      have hyt : 0 < y + t := add_pos hy (mem_Ioi.mp ht)
      have harg : (τy : ℂ) + (t : ℂ) * I = I * ((y + t : ℝ) : ℂ) := by
        rw [hτy]; push_cast; ring
      obtain ⟨w, hw_pos, hw⟩ := discriminant_imagAxis_pos hyt
      have hdw : d t = w := by dsimp only [d]; rw [hw, Complex.ofReal_re]
      exact ⟨hdw ▸ hw_pos, by rw [hdw, harg, hw]⟩
    have hint_re : IntegrableOn (fun t : ℝ ↦ (d t : ℂ)) (Ioi 0) :=
      IntegrableOn.congr_fun (hint_c.mul_const (-I)) (fun t ht ↦ by
        rw [(hd_spec t ht).2]; ring_nf; rw [I_sq]; ring) measurableSet_Ioi
    have hd_int : IntegrableOn d (Ioi 0) :=
      IntegrableOn.congr_fun (Complex.reCLM.integrable_comp hint_re)
        (fun _ _ ↦ by simp) measurableSet_Ioi
    have hint_pos : 0 < ∫ t in Ioi (0 : ℝ), d t := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ (hd_spec t ht).1.le) hd_int]
      have hsupp : Function.support d ∩ Ioi 0 = Ioi (0 : ℝ) :=
        inter_eq_right.mpr fun t ht ↦ (hd_spec t ht).1.ne'
      rw [hsupp, Real.volume_Ioi]
      exact ENNReal.zero_lt_top
    have hE_int := TauCeti.CuspFormClass.eichlerIntegral_eq_integral
      CuspForm.discriminant one_pos one_mem_strictPeriods_SL 0 τy
    simp only [zero_add, pow_one, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one,
      CuspForm.coe_discriminant] at hE_int
    have hcongr :
        EqOn (fun t : ℝ ↦ ModularForm.discriminant (ofComplex ((τy : ℂ) + (t : ℂ) * I)) * I)
          (fun t : ℝ ↦ (d t : ℂ) * I) (Ioi 0) := fun t ht ↦ by
      dsimp only; rw [(hd_spec t ht).2]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_mul_const,
      integral_complex_ofReal] at hE_int
    refine ⟨∫ t in Ioi (0 : ℝ), d t, hint_pos, ?_, rfl, hd_int⟩
    rw [hE_disc, show (CuspForm.discriminant : ℍ → ℂ) = ModularForm.discriminant from
      CuspForm.coe_discriminant, show ofComplex (I * (y : ℂ)) = τy from rfl, hE_int]
    calc (-2 * Real.pi * I) * (((∫ t in Ioi (0 : ℝ), d t : ℝ) : ℂ) * I)
        = -(2 * Real.pi * ((∫ t in Ioi (0 : ℝ), d t : ℝ) : ℂ)) * (I * I) := by ring
      _ = ((2 * Real.pi * ∫ t in Ioi (0 : ℝ), d t : ℝ) : ℂ) := by rw [I_mul_I]; push_cast; ring
  obtain ⟨v₀, hv₀_pos, hE₀, hv₀_int, hd₀_int⟩ := hE_eq (1 / 2) (by norm_num)
  obtain ⟨v₁, hv₁_pos, hE₁, hv₁_int, -⟩ := hE_eq 2 (by norm_num)
  let a : ℝ := 2 * Real.pi * v₀
  let b : ℝ := 2 * Real.pi * v₁
  have ha_pos : 0 < a := mul_pos Real.two_pi_pos hv₀_pos
  have hb_pos : 0 < b := mul_pos Real.two_pi_pos hv₁_pos
  have hv₁_lt_v₀ : v₁ < v₀ := by
    let d₀ : ℝ → ℝ := fun t ↦
      (ModularForm.discriminant (ofComplex (I * ((1 / 2 + t : ℝ) : ℂ)))).re
    have hshift : v₁ = ∫ t in Ioi (3 / 2 : ℝ), d₀ t := by
      rw [hv₁_int]
      symm
      calc ∫ t in Ioi (3 / 2 : ℝ), d₀ t
          = ∫ t : ℝ, (Ioi (3 / 2 : ℝ)).indicator d₀ t :=
            (integral_indicator measurableSet_Ioi).symm
        _ = ∫ t : ℝ, (Ioi (3 / 2 : ℝ)).indicator d₀ (3 / 2 + t) :=
            (integral_add_left_eq_self ((Ioi (3 / 2 : ℝ)).indicator d₀) (3 / 2)).symm
        _ = ∫ t : ℝ, (Ioi (0 : ℝ)).indicator
              (fun t ↦ (ModularForm.discriminant (ofComplex (I * ((2 + t : ℝ) : ℂ)))).re) t := by
            congr 1; ext t
            simp only [Set.indicator_apply, Set.mem_Ioi]
            split_ifs with h1 h2 h2
            · simp only [d₀, show 1 / 2 + (3 / 2 + t) = 2 + t by ring]
            · exfalso; linarith
            · exfalso; linarith
            · rfl
        _ = ∫ t in Ioi (0 : ℝ),
              (ModularForm.discriminant (ofComplex (I * ((2 + t : ℝ) : ℂ)))).re :=
            integral_indicator measurableSet_Ioi
    have hsplit : v₀ = (∫ t in Ioc (0 : ℝ) (3 / 2), d₀ t) + ∫ t in Ioi (3 / 2 : ℝ), d₀ t := by
      rw [hv₀_int]
      have hunion : Ioc (0 : ℝ) (3 / 2) ∪ Ioi (3 / 2) = Ioi (0 : ℝ) :=
        Set.Ioc_union_Ioi_eq_Ioi (by norm_num)
      rw [← hunion, setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
        (hd₀_int.mono_set (Set.Ioc_subset_Ioi_self))
        (hd₀_int.mono_set (Set.Ioi_subset_Ioi (by norm_num)))]
    have hIoc_pos : 0 < ∫ t in Ioc (0 : ℝ) (3 / 2), d₀ t := by
      have hd₀_pos : ∀ t ∈ Ioc (0 : ℝ) (3 / 2), 0 < d₀ t := fun t ht ↦ by
        obtain ⟨w, hw_pos, hw⟩ := discriminant_imagAxis_pos (by linarith [ht.1] : 0 < 1 / 2 + t)
        have hw' : d₀ t = w := by dsimp only [d₀]; simpa using congrArg Complex.re hw
        exact hw'.symm ▸ hw_pos
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ (hd₀_pos t ht).le)
        (hd₀_int.mono_set Set.Ioc_subset_Ioi_self)]
      have hsupp : Function.support d₀ ∩ Ioc (0 : ℝ) (3 / 2) = Ioc (0 : ℝ) (3 / 2) :=
        inter_eq_right.mpr fun t ht ↦ (hd₀_pos t ht).ne'
      rw [hsupp, Real.volume_Ioc]
      simp [ENNReal.ofReal_pos]
    linarith
  have hb_lt_a : b < a := mul_lt_mul_of_pos_left hv₁_lt_v₀ Real.two_pi_pos
  let c : ℂˣ := Units.mk0 (a : ℂ) (Complex.ofReal_ne_zero.mpr ha_pos.ne')
  let L : PeriodPair := c • UpperHalfPlane.I.periodPair
  have hL_area : 0 < L.orientedArea := by
    rw [PeriodPair.orientedArea_def, PeriodPair.smul_ω₁, PeriodPair.smul_ω₂]
    have hc_eq : (c : ℂ) = (a : ℂ) := rfl
    rw [hc_eq, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂]
    simp only [UpperHalfPlane.coe_I, mul_one, Complex.star_def, Complex.conj_ofReal]
    calc ((a : ℂ) * ((a : ℂ) * I)).im = a ^ 2 := by simp [sq]
      _ > 0 := sq_pos_of_pos ha_pos
  have hmem : TauCeti.eichlerIntegral 1 1 Δ₁ τ₀ ∈ L.lattice := by
    have h1_mem : (1 : ℂ) ∈ UpperHalfPlane.I.periodPair.lattice :=
      UpperHalfPlane.I.one_mem_lattice_periodPair
    have hsmul : (c : ℂ) * 1 ∈ L.lattice :=
      (UpperHalfPlane.I.periodPair.mul_mem_lattice_smul_iff c).mpr h1_mem
    have ha_eq : ((c : ℂ) * 1 : ℂ) = TauCeti.eichlerIntegral 1 1 Δ₁ τ₀ := by
      simpa [c, a, τ₀] using hE₀.symm
    exact ha_eq ▸ hsmul
  have hnot : TauCeti.eichlerIntegral 1 1 Δ₁ (ModularGroup.S • τ₀) ∉ L.lattice := by
    intro hbm
    rw [hSτ₀, ← Complex.ofReal_ofNat, hE₁] at hbm
    have hb_div : ((b / a : ℝ) : ℂ) ∈ UpperHalfPlane.I.periodPair.lattice := by
      refine (UpperHalfPlane.I.periodPair.mul_mem_lattice_smul_iff c).mp ?_
      convert hbm using 1
      change (a : ℂ) * ((b / a : ℝ) : ℂ) = (b : ℂ)
      push_cast; field_simp [ha_pos.ne']
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hb_div
    rw [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, UpperHalfPlane.coe_I,
      mul_one] at hmn
    have hre := congrArg Complex.re hmn
    simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, zero_add,
      Complex.ofReal_re] at hre
    have hpos : (0 : ℝ) < b / a := div_pos hb_pos ha_pos
    have hlt1 : b / a < 1 := (div_lt_one ha_pos).mpr hb_lt_a
    have hzero_lt_n : (0 : ℤ) < n := by exact_mod_cast (hre ▸ hpos : (0 : ℝ) < n)
    have hn_lt_one : n < (1 : ℤ) := by exact_mod_cast (hre ▸ hlt1 : (n : ℝ) < 1)
    omega
  refine ⟨L, hL_area, not_exists_meromorphic_weierstrass_correction_of_period_obstruction h1 Δ₁ L
    ⟨ModularGroup.S, by simp, τ₀, hmem, hnot⟩⟩

/-! ### 3. Canonical megatheorem: pole-canceling algebraic modular function `M_f` -/

/-- **Existence of the canonical pole-canceling modular function `M_f`** (Guerzhoy 2015,
*Ramanujan J.* **36**, Theorem 1; Alfes–Griffin–Ono–Rolen 2015, *Res. Number Theory* **1**,
Paper No. 24, Theorem 1.1): for every `N ≥ 1`, every normalized weight-`2` newform
`f ∈ S₂(Γ₀(N))` with trivial nebentypus (`f.χ = 1`) and rational Fourier coefficients
(`CoefficientField f = ⊥`), and every positively oriented period lattice `L ⊂ ℂ` containing the
closed-loop Eichler periods of `f`, there exists a meromorphic modular function `M` on `X₀(N)`
whose Laurent `q`-expansion at `∞` has algebraic coefficients and such that `Z_f^+ - M` extends
holomorphically to all of `ℍ`. -/
megatheorem exists_meromorphic_weierstrass_correction {N : ℕ} [NeZero N]
    (f : HeckeRing.GL2.Newform N 2) (hχ : f.χ = 1) (hcoeff : TauCeti.CoefficientField f = ⊥)
    (L : PeriodPair) (hL : 0 < L.orientedArea)
    (hper : ∀ γ ∈ CongruenceSubgroup.Gamma0 N, ∀ τ : ℍ,
      TauCeti.eichlerIntegral 1 1 f.toCuspForm (γ • τ) -
        TauCeti.eichlerIntegral 1 1 f.toCuspForm τ ∈ L.lattice) :
    ∃ M : TauCeti.RiemannSurface.MeromorphicFunction
        ((CongruenceSubgroup.Gamma0 N).map (mapGL ℝ)).detOnePSLImage.CompactifiedQuotient,
      (∀ n : ℤ, IsAlgebraic ℚ
        ((Subgroup.CompactifiedQuotient.laurentQExpansion
          (Subgroup.cuspDatumInftyDetOnePSLImage
            ((CongruenceSubgroup.Gamma0 N).map (mapGL ℝ))
            (CongruenceSubgroup.periods_Gamma0 N)) M).coeff n)) ∧
      (∃ H_hol : ℍ → ℂ, ModularForm.IsHolomorphicOnUpperHalfPlane H_hol ∧
        ∀ τ : ℍ, TauCeti.eichlerIntegral 1 1 f.toCuspForm τ ∉ L.lattice →
          M (.ofQuotient (Quotient.mk _ τ)) ≠ ∞ ∧
          H_hol τ = L.weierstrassZeta (TauCeti.eichlerIntegral 1 1 f.toCuspForm τ) -
            L.eisensteinS * TauCeti.eichlerIntegral 1 1 f.toCuspForm τ -
            M.finitePart (.ofQuotient (Quotient.mk _ τ)))

/-- Packaging the pole-canceling modular function `M` in `coeffSubfield` over `algebraicClosure ℚ ℂ`
together with linear exponential cusp growth of its finite part on `ℍ`. -/
@[megatheorem_corollary]
theorem exists_meromorphic_weierstrass_correction_mem_coeffSubfield {N : ℕ} [NeZero N]
    (f : HeckeRing.GL2.Newform N 2) (hχ : f.χ = 1) (hcoeff : TauCeti.CoefficientField f = ⊥)
    (L : PeriodPair) (hL : 0 < L.orientedArea)
    (hper : ∀ γ ∈ CongruenceSubgroup.Gamma0 N, ∀ τ : ℍ,
      TauCeti.eichlerIntegral 1 1 f.toCuspForm (γ • τ) -
        TauCeti.eichlerIntegral 1 1 f.toCuspForm τ ∈ L.lattice) :
    ∃ M : TauCeti.RiemannSurface.MeromorphicFunction
        ((CongruenceSubgroup.Gamma0 N).map (mapGL ℝ)).detOnePSLImage.CompactifiedQuotient,
      M ∈ Subgroup.CompactifiedQuotient.coeffSubfield
          (Subgroup.cuspDatumInftyDetOnePSLImage
            ((CongruenceSubgroup.Gamma0 N).map (mapGL ℝ))
            (CongruenceSubgroup.periods_Gamma0 N))
          (algebraicClosure ℚ ℂ).toSubfield ∧
      HasLinearExponentialGrowthAtCusps (CongruenceSubgroup.Gamma0 N) 0
          (fun τ : ℍ ↦ M.finitePart (.ofQuotient (Quotient.mk _ τ))) ∧
      (∃ H_hol : ℍ → ℂ, ModularForm.IsHolomorphicOnUpperHalfPlane H_hol ∧
        ∀ τ : ℍ, TauCeti.eichlerIntegral 1 1 f.toCuspForm τ ∉ L.lattice →
          M (.ofQuotient (Quotient.mk _ τ)) ≠ ∞ ∧
          H_hol τ = L.weierstrassZeta (TauCeti.eichlerIntegral 1 1 f.toCuspForm τ) -
            L.eisensteinS * TauCeti.eichlerIntegral 1 1 f.toCuspForm τ -
            M.finitePart (.ofQuotient (Quotient.mk _ τ))) := by
  obtain ⟨M, halg, H_hol, hhol, hrel⟩ :=
    exists_meromorphic_weierstrass_correction f hχ hcoeff L hL hper
  refine ⟨M, (Subgroup.CompactifiedQuotient.mem_coeffSubfield _).mpr fun n ↦ ?_,
    hasLinearExponentialGrowthAtCusps_finitePart M, H_hol, hhol, hrel⟩
  exact mem_algebraicClosure_iff.mpr (halg n)

end PaperLib.ModularForm

end
