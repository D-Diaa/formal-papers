module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CastelnuovoSemisimplicity
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularDifferentialRegular
public import TauCeti.FieldTheory.FunctionField.Differential.Automorphism
public import TauCeti.FieldTheory.FunctionField.Differential.Cotrace

import Mathlib.FieldTheory.Fixed
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.ModularForms.NormTrace
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Degree
import TauCeti.Analysis.Complex.Fuchsian.Compactification.RiemannHurwitz
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Signature
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Generator
import TauCeti.FieldTheory.FunctionField.Different.Divisor
import TauCeti.FieldTheory.FunctionField.Differential.Pullback
import TauCeti.FieldTheory.Galois.Trace
import TauCeti.NumberTheory.HeckeRing.GLn.Diagonal.Basic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Degree
import TauCeti.NumberTheory.ModularForms.DiamondOperators
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Trace
import TauCeti.RingTheory.LaurentSeries.KaehlerDifferential.Expansion

/-!
# Hecke and Diamond Pullback Linearity on Kodaira–Spencer Regular Differentials

This module establishes the compatibility of the Kodaira–Spencer embedding
`cuspFormToRegularDiff : S₂(Γ₁(M)) →ₗ[ℂ] Ω(ℳ(X₁(M)) / ℂ)` (`M ≥ 5`) with diamond operators,
Hecke correspondences `T_n` (`n ≥ 1`), and the integral prime-to-`M ℓ` Hecke algebra
`primeToLevelEllHeckeAlgebraInt M ℓ`, under standard Lean axioms:

1. **Intrinsic Weil differential trace (`weilDifferentialTrace`)**: for any finite separable
   extension `F' / F` of algebraic function fields over `k`, pulling back along repartition
   inclusion defines `Tr_{F'/F} : Ω_{F'} →ₗ[k] Ω_F` preserving everywhere-regular differentials
   (`weilDifferentialTrace_mem_weilDifferentialFiltration_zero`) and satisfying the projection
   formula `Tr_{F'/F}(h • Cotr_{F'/F}(ω)) = (Tr_{F'/F} h) • ω`
   (`weilDifferentialTrace_weilDifferentialSpaceMul_cotrace`).
2. **Diamond operator equivariance (`diamondDiffOp_cuspFormToRegularDiff`)**: for every
   `u ∈ (ZMod M)ˣ`, the automorphism `diamondAlgEquivX1 M u` of `ℳ(X₁(M))` fixes `jFuncX1 M`
   and acts on regular differentials via `diamondDiffOp hM u` so that
   `⟨u⟩^* ω_F = ω_{⟨u⟩ F}`.
3. **Hecke correspondence equivariance (`cotrace_cuspFormToRegularDiff`)**: for every `n ≥ 1`
   (in particular every prime `q ∤ M`), the correspondence `X_Δ → X₁(M) × X₁(M)` attached to
   `Γ₁(M) ∩ α_n⁻¹ Γ₁(M) α_n` (`α_n = diag(1, n)`) induces `heckeDiffOp hM n := Tr_{π₁} ∘ Cotr_{π₂}`
   preserving regular differentials and satisfying `T_n^* ω_F = ω_{T_n F}`.
4. **Ring-level Hecke linearity (`heckeAlgebraInt_cuspFormToRegularDiff`)**: every element
   `E₁ ∈ primeToLevelEllHeckeAlgebraInt M ℓ` lifts to a `ℤ`-algebra combination of
   `{heckeDiffOp hM q}_{q ∤ M ℓ}` and `{diamondDiffOp hM u}` intertwining `cuspFormToRegularDiff`;
   in particular, `E₁(f_M) = N₁ • f_M` implies `E₁^*(ω_{f_M}) = N₁ • ω_{f_M}`.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, GTM **228**, Springer (2005),
  Ch. 5 and Ch. 7.
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton Univ.
  Press (1971), Ch. 3 and Ch. 6.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM **254**, Springer (2009),
  Ch. 3 and Ch. 4.
-/

public section

noncomputable section

open CongruenceSubgroup Filter Function Matrix Matrix.SpecialLinearGroup MulAction MulOpposite
  Subgroup Subgroup.CompactifiedQuotient TauCeti TauCeti.ModularGroup TauCeti.UpperHalfPlane
  UpperHalfPlane
open OnePoint hiding map_smul
open PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoSemisimplicity
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveModel
open scoped IntermediateField LaurentSeries Manifold MatrixGroups ModularForm Pointwise
  Topology WithZero

namespace PaperLib.GaloisRepresentation.ModularNewform.ModularDifferential

/-! ### 1. Intrinsic Trace on Weil Differentials & Automorphism Invariance of Cotrace -/

section WeilDifferentialTrace

attribute [local instance 10] Place.algebraIntegersExtension Place.isScalarTowerIntegersExtension

variable {k F F' : Type*} [Field k] [Field F] [Field F']
  [Algebra k F] [Algebra k F'] [Algebra F F'] [IsScalarTower k F F']

/-- Embedding a repartition `a ∈ A_F` into the relative repartition space `A_{F'/F}` via
`algebraMap F F'`. -/
def repartitionToRelative (a : ↥(repartitionSpace k F)) :
    ↥(relativeRepartitionSpace k F F') :=
  ⟨fun P ↦ algebraMap F F' ((a : Place k F → F) P),
    mem_relativeRepartitionSpace_iff.mpr <|
      (mem_repartitionSpace_iff_integers.mp a.2).mono fun P hP ↦
        isIntegral_algebraMap (R := P.integers) (A := F') (x := ⟨(a : Place k F → F) P, hP⟩)⟩

/-- **Pullback of repartitions** along a finite extension `F' / F` of function fields over `k`:
`a ↦ (P' ↦ algebraMap F F' (a (P'.restrict k F)))`. -/
def repartitionPullback [FiniteDimensional F F'] :
    ↥(repartitionSpace k F) →ₗ[k] ↥(repartitionSpace k F') where
  toFun a := relativeRepartitionPullback k k F F' (repartitionToRelative a)
  map_add' a b := Subtype.ext <| funext fun P' ↦ by
    simp [relativeRepartitionPullback_apply, repartitionToRelative]
  map_smul' c a := Subtype.ext <| funext fun P' ↦ by
    simp [relativeRepartitionPullback_apply, repartitionToRelative, Algebra.smul_def,
      IsScalarTower.algebraMap_apply k F F']

@[simp]
theorem repartitionPullback_apply [FiniteDimensional F F']
    (a : ↥(repartitionSpace k F)) (P' : Place k F') :
    ((repartitionPullback (k := k) (F := F) (F' := F') a : ↥(repartitionSpace k F')) :
        Place k F' → F') P' =
      algebraMap F F' ((a : Place k F → F) (P'.restrict k F)) := by
  simp [repartitionPullback, relativeRepartitionPullback_apply, repartitionToRelative]

private theorem repartitionPullback_mem_adeleFiltration [FiniteDimensional F F']
    (D : Divisor k F) {a : ↥(repartitionSpace k F)}
    (ha : (a : Place k F → F) ∈ adeleFiltration D) :
    ((repartitionPullback (k := k) (F := F) (F' := F') a : ↥(repartitionSpace k F')) :
        Place k F' → F') ∈ adeleFiltration (Divisor.conorm k F' D) := by
  refine mem_adeleFiltration_iff.mpr fun P' ↦ ?_
  rw [repartitionPullback_apply, Divisor.coeff_conorm]
  have hbase := mem_adeleFiltration_iff.mp ha (P'.restrict k F)
  rcases eq_or_ne ((a : Place k F → F) (P'.restrict k F)) 0 with h0 | hne
  · simp [h0]
  · have hne' : algebraMap F F' ((a : Place k F → F) (P'.restrict k F)) ≠ 0 :=
      (map_ne_zero (algebraMap F F')).mpr hne
    rw [(P'.restrict k F).valuation_eq_exp_neg_ord hne, WithZero.exp_le_exp] at hbase
    rw [P'.valuation_eq_exp_neg_ord hne', WithZero.exp_le_exp,
      Place.ord_algebraMap_restrict k F P']
    have _he : (0 : ℤ) ≤ (Place.ramificationIdx F P' : ℤ) := Nat.cast_nonneg _
    nlinarith

private theorem exists_conorm_le [FiniteDimensional F F'] (D' : Divisor k F') :
    ∃ D : Divisor k F, Divisor.conorm k F' D ≤ D' := by
  classical
  let s : Finset (Place k F) := D'.support.image (fun P' : Place k F' ↦ P'.restrict k F)
  let c : Place k F → ℤ := fun P ↦
    if hP : P ∈ s then min 0 (D'.support.inf'
      (let ⟨P', hP', _⟩ := Finset.mem_image.mp hP; ⟨P', hP'⟩) fun P' ↦ D'.coeff P')
    else 0
  let D : Divisor k F :=
    Finsupp.onFinset s c fun P hP ↦ by
      by_contra hns; exact hP (by simp [c, hns])
  have hD_apply (P : Place k F) : D.coeff P = c P := Finsupp.onFinset_apply
  refine ⟨D, AlgebraicGeometry.WeilDivisor.le_iff.mpr fun P' ↦ ?_⟩
  rw [Divisor.coeff_conorm, hD_apply]
  have he1 : (1 : ℤ) ≤ (Place.ramificationIdx F P' : ℤ) :=
    Nat.one_le_cast.mpr (Place.ramificationIdx_pos F P')
  by_cases hP' : P' ∈ D'.support
  · have hmem : P'.restrict k F ∈ s := Finset.mem_image_of_mem _ hP'
    have hc_le0 : c (P'.restrict k F) ≤ 0 := by simp [c, hmem]
    have hc_le : c (P'.restrict k F) ≤ D'.coeff P' := by
      simp only [c, hmem, ↓reduceDIte]
      exact (min_le_right _ _).trans (Finset.inf'_le _ hP')
    nlinarith
  · have hD'0 : D'.coeff P' = 0 := by
      by_contra hne; exact hP' (AlgebraicGeometry.WeilDivisor.mem_support_iff.mpr hne)
    have hc_le0 : c (P'.restrict k F) ≤ 0 := by
      by_cases hm : P'.restrict k F ∈ s <;> simp [c, hm]
    rw [hD'0]; nlinarith

private theorem dual_comp_repartitionPullback_mem_filtration [FiniteDimensional F F']
    {D : Divisor k F} {D' : Divisor k F'} (hDD' : Divisor.conorm k F' D ≤ D')
    {ω' : Module.Dual k ↥(repartitionSpace k F')}
    (hω' : ω' ∈ weilDifferentialFiltration D') :
    ω' ∘ₗ repartitionPullback (k := k) (F := F) (F' := F') ∈ weilDifferentialFiltration D := by
  refine mem_weilDifferentialFiltration_of_apply_eq_zero (fun a ha ↦ ?_) (fun a ha ↦ ?_)
  · rw [LinearMap.comp_apply]
    refine weilDifferentialFiltration_apply_eq_zero_of_mem_adeleFiltration hω' _ ?_
    exact adeleFiltration_mono hDD' (repartitionPullback_mem_adeleFiltration D ha)
  · rw [LinearMap.comp_apply]
    obtain ⟨x, hx⟩ := mem_diagonalRepartitions_iff.mp ha
    refine weilDifferentialFiltration_apply_eq_zero_of_mem_diagonalRepartitions hω' _
      (mem_diagonalRepartitions_iff.mpr ⟨algebraMap F F' x, funext fun P' ↦ ?_⟩)
    rw [repartitionPullback_apply, ← hx]; rfl

/-- **Intrinsic trace of Weil differentials** `Tr_{F'/F} : Ω_{F'} →ₗ[k] Ω_F`, defined dual to
`repartitionPullback`: `(Tr_{F'/F} ω')(a) = ω'(repartitionPullback a)`. -/
def weilDifferentialTrace [FiniteDimensional F F'] :
    ↥(weilDifferentialSpace k F') →ₗ[k] ↥(weilDifferentialSpace k F) where
  toFun ω' :=
    ⟨(ω' : Module.Dual k ↥(repartitionSpace k F')) ∘ₗ
        repartitionPullback (k := k) (F := F) (F' := F'), by
      obtain ⟨D', hD'⟩ := mem_weilDifferentialSpace_iff.mp ω'.2
      obtain ⟨D, hDD'⟩ := exists_conorm_le (k := k) (F := F) (F' := F') D'
      exact mem_weilDifferentialSpace_iff.mpr
        ⟨D, dual_comp_repartitionPullback_mem_filtration hDD' hD'⟩⟩
  map_add' _ _ := Subtype.ext <| LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := Subtype.ext <| LinearMap.ext fun _ ↦ rfl

@[simp]
theorem coe_weilDifferentialTrace_apply [FiniteDimensional F F']
    (ω' : ↥(weilDifferentialSpace k F')) (a : ↥(repartitionSpace k F)) :
    (weilDifferentialTrace (k := k) (F := F) (F' := F') ω' :
        Module.Dual k ↥(repartitionSpace k F)) a =
      (ω' : Module.Dual k ↥(repartitionSpace k F')) (repartitionPullback a) := by
  rfl

/-- **Regularity preservation of `weilDifferentialTrace`**: the trace of an everywhere-regular
Weil differential is everywhere regular. -/
theorem weilDifferentialTrace_mem_weilDifferentialFiltration_zero [FiniteDimensional F F']
    {ω' : ↥(weilDifferentialSpace k F')}
    (hω' : (ω' : Module.Dual k ↥(repartitionSpace k F')) ∈
      weilDifferentialFiltration (0 : Divisor k F')) :
    (weilDifferentialTrace (k := k) (F := F) (F' := F') ω' :
        Module.Dual k ↥(repartitionSpace k F)) ∈
      weilDifferentialFiltration (0 : Divisor k F) :=
  dual_comp_repartitionPullback_mem_filtration (by rw [map_zero]) hω'

/-- **Regularity preservation of `weilDifferentialCotrace`**: since `Diff(F'/F) ≥ 0`, the cotrace
of an everywhere-regular Weil differential is everywhere regular. -/
theorem weilDifferentialCotrace_mem_weilDifferentialFiltration_zero [FiniteDimensional F F']
    [Algebra.IsSeparable F F'] (hF : IsFunctionField k F) (hF' : IsFunctionField k F')
    {ω : ↥(weilDifferentialSpace k F)}
    (hω : (ω : Module.Dual k ↥(repartitionSpace k F)) ∈
      weilDifferentialFiltration (0 : Divisor k F)) :
    (weilDifferentialCotrace k F' hF hF' ω : Module.Dual k ↥(repartitionSpace k F')) ∈
      weilDifferentialFiltration (0 : Divisor k F') := by
  have hmem := weilDifferentialCotrace_mem_weilDifferentialFiltration (k' := k) (F' := F')
    hF hF' ω hω
  rw [map_zero, zero_add] at hmem
  exact weilDifferentialFiltration_antitone (Divisor.different_nonneg (k' := k) (F' := F') hF) hmem

/-- **Projection formula for `weilDifferentialTrace` and `weilDifferentialCotrace`**:
`Tr_{F'/F}(h • Cotr_{F'/F}(ω)) = (Tr_{F'/F} h) • ω`. -/
theorem weilDifferentialTrace_weilDifferentialSpaceMul_cotrace [FiniteDimensional F F']
    [Algebra.IsSeparable F F'] (hF : IsFunctionField k F) (hF' : IsFunctionField k F')
    (h : F') (ω : ↥(weilDifferentialSpace k F)) :
    weilDifferentialTrace (k := k) (F := F) (F' := F')
        (weilDifferentialSpaceMul hF' h (weilDifferentialCotrace k F' hF hF' ω)) =
      weilDifferentialSpaceMul hF (Algebra.trace F F' h) ω := by
  apply Subtype.ext; apply LinearMap.ext; intro a
  rw [coe_weilDifferentialTrace_apply, coe_weilDifferentialSpaceMul_apply,
    coe_weilDifferentialSpaceMul_apply, repartitionDualMul_apply_apply,
    repartitionDualMul_apply_apply]
  have hβ_mem : (fun P : Place k F ↦ h * algebraMap F F' ((a : Place k F → F) P)) ∈
      relativeRepartitionSpace k F F' := by
    have hh :=
      mem_relativeRepartitionSpace_iff.mp (const_mem_relativeRepartitionSpace (k := k) hF h)
    have ha := mem_repartitionSpace_iff_integers.mp a.2
    exact mem_relativeRepartitionSpace_iff.mpr <| (hh.and ha).mono fun P hP ↦
      hP.1.mul (isIntegral_algebraMap (x := (⟨_, hP.2⟩ : P.integers)))
  let β : ↥(relativeRepartitionSpace k F F') := ⟨_, hβ_mem⟩
  have hpull : repartitionMul hF' h (repartitionPullback (k := k) (F := F) (F' := F') a) =
      relativeRepartitionPullback k k F F' β :=
    Subtype.ext <| funext fun P' ↦ by
      simp [coe_repartitionMul_apply, repartitionPullback_apply,
        relativeRepartitionPullback_apply, β]
  have htr : repartitionTrace k F F' hF β = repartitionMul hF (Algebra.trace F F' h) a :=
    Subtype.ext <| funext fun P ↦ by
      rw [repartitionTrace_apply, coe_repartitionMul_apply, Pi.smul_apply, smul_eq_mul]
      change Algebra.trace F F' (h * algebraMap F F' ((a : Place k F → F) P)) = _
      rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  rw [hpull]
  have hcotr := trace_weilDifferentialCotrace_apply (k' := k) (F' := F') hF hF' ω β
  rw [Algebra.trace_self_apply] at hcotr
  rw [hcotr, htr]

/-- `Tr_{F'/F} ∘ Cotr_{F'/F} = [F' : F] • id` on Weil differentials. -/
theorem weilDifferentialTrace_weilDifferentialCotrace [FiniteDimensional F F']
    [Algebra.IsSeparable F F'] (hF : IsFunctionField k F) (hF' : IsFunctionField k F')
    (ω : ↥(weilDifferentialSpace k F)) :
    weilDifferentialTrace (k := k) (F := F) (F' := F') (weilDifferentialCotrace k F' hF hF' ω) =
      (Module.finrank F F' : ℕ) • ω := by
  have h1 : weilDifferentialCotrace k F' hF hF' ω =
      weilDifferentialSpaceMul hF' 1 (weilDifferentialCotrace k F' hF hF' ω) := by
    rw [map_one]; rfl
  have htr1 : Algebra.trace F F' (1 : F') = (Module.finrank F F' : F) := by
    rw [Algebra.trace_apply, map_one, LinearMap.trace_one]
  rw [h1, weilDifferentialTrace_weilDifferentialSpaceMul_cotrace hF hF' 1 ω,
    htr1, ← Nat.cast_smul_eq_nsmul k]
  apply Subtype.ext; apply LinearMap.ext; intro a
  rw [coe_weilDifferentialSpaceMul_apply, Submodule.coe_smul, LinearMap.smul_apply,
    repartitionDualMul_apply_apply]
  have hsmul : repartitionMul hF (Module.finrank F F' : F) a =
      (Module.finrank F F' : k) • a := Subtype.ext <| funext fun P ↦ by
    simp [Algebra.smul_def]
  rw [hsmul, map_smul]

/-- **Automorphism invariance of cotrace**: any `k`-automorphism `σ` of `F'` fixing a base
function field `E` fixes `Cotr_{F'/E}(ω)` for every Weil differential `ω` of `E / k`. -/
theorem weilDifferentialRepresentation_cotrace_eq_self {E : Type*} [Field E] [Algebra k E]
    [Algebra E F'] [IsScalarTower k E F'] [FiniteDimensional E F'] [Algebra.IsSeparable E F']
    (hE : IsFunctionField k E) (hF' : IsFunctionField k F')
    (σ : F' ≃ₐ[k] F') (hσ : ∀ r : E, σ (algebraMap E F' r) = algebraMap E F' r)
    (ω : ↥(weilDifferentialSpace k E)) :
    weilDifferentialRepresentation k k F' σ (weilDifferentialCotrace k F' hE hF' ω) =
      weilDifferentialCotrace k F' hE hF' ω := by
  apply Subtype.ext
  refine eq_weilDifferentialCotrace (k := k) (k' := k) (F := E) (F' := F') hE hF' ω
    (Submodule.coe_mem _) fun β ↦ ?_
  rw [Algebra.trace_self_apply, coe_weilDifferentialRepresentation_apply,
    Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply]
  refine weilDifferentialCotrace_apply_eq_repartitionTrace hE hF' σ hσ ω β _ fun P ↦ ?_
  rw [coe_repartitionRepresentation_apply, placeFamilyRepresentation_apply,
    relativeRepartitionPullback_apply, inv_inv, AlgEquiv.aut_inv]
  rfl

end WeilDifferentialTrace

/-! ### 2. Helper Lemmas on `ℳ(X₁(M))` and Diamond Operator Equivariance -/

section DiamondPullback

/-- Two meromorphic functions on a compactified quotient that agree on `{z : ℍ | B < z.im}` are
equal everywhere. -/
theorem meromorphicFunction_eq_of_eventually_atImInfty {Γ : Subgroup PSL(2, ℝ)}
    [DiscreteTopology Γ] (D : Γ.CuspDatum) (hDσ : D.scaling = 1)
    {f₁ f₂ : RiemannSurface.MeromorphicFunction Γ.CompactifiedQuotient}
    (hev : ∀ᶠ z : ℍ in atImInfty,
      f₁ (.ofQuotient (Quotient.mk _ z)) = f₂ (.ofQuotient (Quotient.mk _ z))) :
    f₁ = f₂ := by
  apply Subgroup.CompactifiedQuotient.laurentQExpansion_injective D
  rw [Subgroup.CompactifiedQuotient.laurentQExpansion_apply,
    Subgroup.CompactifiedQuotient.laurentQExpansion_apply]
  refine TauCeti.UpperHalfPlane.laurentQExpansion_congr ?_
  obtain ⟨B, -, hB⟩ := (atImInfty_basis.eventually_iff).mp hev
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ)
      (Real.exp_pos (-2 * Real.pi * max B 1 / D.width)))] with q hq0 hqb
  have hlt_exp : ‖q‖ < Real.exp (-2 * Real.pi * max B 1 / D.width) := mem_ball_zero_iff.mp hqb
  have hlt1 : ‖q‖ < 1 := lt_of_lt_of_le hlt_exp (Real.exp_le_one_iff.mpr (by
    have _h1 : (0 : ℝ) ≤ max B 1 := le_trans zero_le_one (le_max_right B 1)
    have h2 : (0 : ℝ) ≤ 2 * Real.pi * max B 1 / D.width := by
      have := D.width_pos; positivity
    have h3 : -2 * Real.pi * max B 1 / D.width = -(2 * Real.pi * max B 1 / D.width) := by ring
    linarith))
  let τ : ℍ := ⟨Function.Periodic.invQParam D.width q,
    Function.Periodic.im_invQParam_pos_of_norm_lt_one D.width_pos hlt1 hq0⟩
  have hqτ : Function.Periodic.qParam D.width (τ : ℂ) = q :=
    Function.Periodic.qParam_right_inv D.width_pos.ne' hq0
  rw [← hqτ, norm_qParam_eq_exp D.width τ, Real.exp_lt_exp] at hlt_exp
  have hB_le : B ≤ τ.im := by
    have := (div_lt_div_iff_of_pos_right D.width_pos).mp hlt_exp
    exact le_of_lt (lt_of_le_of_lt (le_max_left B 1) (by nlinarith [Real.pi_pos]))
  have hof : (ofComplex (Function.Periodic.invQParam D.width q) : ℍ) = τ :=
    ofComplex_apply_of_im_pos τ.im_pos
  rw [UpperHalfPlane.cuspFunction, UpperHalfPlane.cuspFunction,
    Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hq0,
    Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hq0]
  simp only [Function.comp_apply, hof, hDσ, inv_one, one_smul]
  rw [RiemannSurface.MeromorphicFunction.finitePart_def,
    RiemannSurface.MeromorphicFunction.finitePart_def, hB hB_le]

lemma conjAct_sl2zToPSL2R_smul_Gamma1 {M : ℕ} (g : ↥(Gamma0 M)) :
    ConjAct.toConjAct (sl2zToPSL2R (g : SL(2, ℤ))) • ((Gamma1 M).map sl2zToPSL2R) =
      (Gamma1 M).map sl2zToPSL2R := by
  ext p
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, ConjAct.toConjAct_smul]
  simp only [Subgroup.mem_map]
  constructor
  · rintro ⟨γ, hγ, hpg⟩
    refine ⟨(g : SL(2, ℤ)) * γ * (g : SL(2, ℤ))⁻¹, Gamma0_normalizes_Gamma1 g γ hγ, ?_⟩
    rw [map_mul, map_mul, map_inv, hpg]; group
  · rintro ⟨γ, hγ, rfl⟩
    refine ⟨(g : SL(2, ℤ))⁻¹ * γ * (g : SL(2, ℤ)), by
        have := Gamma0_normalizes_Gamma1 g⁻¹ γ hγ; simpa [inv_inv] using this, ?_⟩
    rw [map_mul, map_mul, map_inv, inv_inv]

/-- **Diamond automorphism** `⟨u⟩^*` on the modular function field `ℳ(X₁(M))`, pulling back along
any `g ∈ Γ₀(M)` with lower-right entry `u ∈ (ZMod M)ˣ`. -/
def diamondAlgEquivX1 (M : ℕ) (u : (ZMod M)ˣ) :
    RiemannSurface.MeromorphicFunction (X1 M) ≃ₐ[ℂ] RiemannSurface.MeromorphicFunction (X1 M) :=
  Subgroup.compactifiedQuotientConjComap
    (conjAct_sl2zToPSL2R_smul_Gamma1 (Gamma0Map_toHomUnits_surjective (N := M) u).choose)

/-- Pointwise evaluation of `diamondAlgEquivX1 M u` using any representative `g ∈ Γ₀(M)` with
`(Gamma0Map M).toHomUnits g = u`. -/
theorem diamondAlgEquivX1_apply_ofQuotient (M : ℕ) (u : (ZMod M)ˣ)
    (g : ↥(Gamma0 M)) (hg : (Gamma0Map M).toHomUnits g = u)
    (f : RiemannSurface.MeromorphicFunction (X1 M)) (z : ℍ) :
    diamondAlgEquivX1 M u f (.ofQuotient (Quotient.mk _ z)) =
      f (.ofQuotient (Quotient.mk _ ((g : SL(2, ℤ)) • z))) := by
  let g₀ := (Gamma0Map_toHomUnits_surjective (N := M) u).choose
  have hg₀ : (Gamma0Map M).toHomUnits g₀ = u :=
    (Gamma0Map_toHomUnits_surjective (N := M) u).choose_spec
  have hmem : (g₀ : SL(2, ℤ)) * (g : SL(2, ℤ))⁻¹ ∈ Gamma1 M :=
    mul_inv_mem_Gamma1_of_Gamma0Map_eq g₀ g (congrArg Units.val (hg₀.trans hg.symm))
  rw [diamondAlgEquivX1, Subgroup.compactifiedQuotientConjComap_apply,
    Subgroup.compactifiedQuotientConj_ofQuotient, Subgroup.quotientConjHomeomorph_mk,
    UpperHalfPlane.sl2zToPSL2R_smul]
  refine congrArg (f ∘ CompactifiedQuotient.ofQuotient) (Quotient.sound (orbitRel_apply.mpr ?_))
  refine ⟨⟨sl2zToPSL2R ((g₀ : SL(2, ℤ)) * (g : SL(2, ℤ))⁻¹),
    Subgroup.mem_map_of_mem _ hmem⟩, ?_⟩
  change sl2zToPSL2R ((g₀ : SL(2, ℤ)) * (g : SL(2, ℤ))⁻¹) • ((g : SL(2, ℤ)) • z) =
    (g₀ : SL(2, ℤ)) • z
  rw [UpperHalfPlane.sl2zToPSL2R_smul, mul_smul, inv_smul_smul]

/-- The diamond automorphism `diamondAlgEquivX1 M u` fixes `jFuncX1 M`. -/
theorem diamondAlgEquivX1_jFuncX1 (M : ℕ) [NeZero M] (u : (ZMod M)ˣ) :
    diamondAlgEquivX1 M u (jFuncX1 M) = jFuncX1 M := by
  obtain ⟨g, hg⟩ := Gamma0Map_toHomUnits_surjective (N := M) u
  refine Subgroup.CompactifiedQuotient.meromorphicFunction_ext fun z ↦ ?_
  rw [diamondAlgEquivX1_apply_ofQuotient M u g hg, jFuncX1_apply, jFuncX1_apply,
    jGamma1_ofQuotient_mk, jGamma1_ofQuotient_mk, TauCeti.ModularForm.j_smul_SL2Z]

/-- The diamond automorphism `diamondAlgEquivX1 M u` fixes every element of `RatFunc ℂ` pulled
back via `jFuncX1 M`. -/
theorem diamondAlgEquivX1_ratFunc (M : ℕ) [NeZero M] (u : (ZMod M)ˣ) (r : RatFunc ℂ) :
    let _ := ModularCurveModel.instAlgebraRatFuncMeromorphicFunctionX1 M
    diamondAlgEquivX1 M u
        (algebraMap (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1 M)) r) =
      algebraMap (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1 M)) r := by
  dsimp only
  let _ := ModularCurveModel.instAlgebraRatFuncMeromorphicFunctionX1 M
  let _ := ModularCurveModel.instIsScalarTowerComplexRatFuncMeromorphicFunctionX1 M
  have hpoly (p : Polynomial ℂ) :
      diamondAlgEquivX1 M u (algebraMap (RatFunc ℂ) _ (algebraMap (Polynomial ℂ) (RatFunc ℂ) p)) =
        algebraMap (RatFunc ℂ) _ (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) := by
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_mul, map_pow, map_pow,
        map_pow, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ),
        ← IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ), AlgEquiv.commutes,
        RatFunc.algebraMap_X, ← jFuncX1_eq_algebraMap_X M, diamondAlgEquivX1_jFuncX1]
  induction r using RatFunc.induction_on with
  | f p q _ =>
    rw [div_eq_mul_inv, map_mul, map_mul, map_inv₀, map_inv₀, hpoly p, hpoly q]

lemma sl2z_levelOne_smul_apply {k : ℤ} {F : Type*} [FunLike F ℍ ℂ]
    [SlashInvariantFormClass F 𝒮ℒ k] (f : F) (a : SL(2, ℤ)) (τ : ℍ) :
    f (a • τ) = denom (Matrix.SpecialLinearGroup.mapGL ℝ a) τ ^ k * f τ := by
  let gₐ : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ a
  have hdet_gₐ : 0 < (gₐ.det : ℝ) := by simp [gₐ]
  have hs := congrFun (SlashInvariantFormClass.slash_action_eq f gₐ ⟨a, rfl⟩) τ
  rw [ModularForm.slash_apply_of_det_pos k hdet_gₐ] at hs
  have hdet1 : (gₐ.det : ℝ) = 1 := by simp [gₐ]
  simp only [hdet1, abs_one, Complex.ofReal_one, _root_.one_zpow] at hs
  rw [mul_one] at hs
  change f (gₐ • τ) = denom gₐ τ ^ k * f τ
  rw [← hs, mul_comm, mul_assoc, ← zpow_add₀ (denom_ne_zero gₐ τ)]; simp

/-- **Diamond equivariance of `cuspFormQuotientJ`**:
`diamondAlgEquivX1 M u (cuspFormQuotientJ M F) = cuspFormQuotientJ M (diamondOpCusp 2 u F)`. -/
theorem diamondAlgEquivX1_cuspFormQuotientJ (M : ℕ) [NeZero M] (u : (ZMod M)ˣ)
    (F : CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    diamondAlgEquivX1 M u (cuspFormQuotientJ M F) =
      cuspFormQuotientJ M (diamondOpCusp 2 u F) := by
  obtain ⟨g, hg⟩ := Gamma0Map_toHomUnits_surjective (N := M) u
  have hE46_ev : ∀ᶠ z : ℍ in atImInfty, ModularForm.E₄ z ≠ 0 ∧ ModularForm.E₆ z ≠ 0 :=
    ((EisensteinSeries.tendsto_E_atImInfty (k := 4)).eventually_ne one_ne_zero).and
      ((EisensteinSeries.tendsto_E_atImInfty (k := 6)).eventually_ne one_ne_zero)
  refine meromorphicFunction_eq_of_eventually_atImInfty (cuspDatumInftyX1 M)
    (cuspDatumInftyX1_scaling M) (hE46_ev.mono fun z ⟨h4, h6⟩ ↦ ?_)
  rw [diamondAlgEquivX1_apply_ofQuotient M u g hg]
  let gR : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ (g : SL(2, ℤ))
  have hdne : denom gR z ≠ 0 := denom_ne_zero gR z
  have hE4g := sl2z_levelOne_smul_apply ModularForm.E₄ (g : SL(2, ℤ)) z
  have hE6g := sl2z_levelOne_smul_apply ModularForm.E₆ (g : SL(2, ℤ)) z
  have hΔg : ModularForm.discriminant ((g : SL(2, ℤ)) • z) =
      denom gR z ^ (12 : ℤ) * ModularForm.discriminant z := by
    simpa [CuspForm.coe_discriminant, gR] using
      sl2z_levelOne_smul_apply CuspForm.discriminant (g : SL(2, ℤ)) z
  have h4g : ModularForm.E₄ ((g : SL(2, ℤ)) • z) ≠ 0 := by
    rw [hE4g]; exact mul_ne_zero (zpow_ne_zero _ hdne) h4
  have h6g : ModularForm.E₆ ((g : SL(2, ℤ)) • z) ≠ 0 := by
    rw [hE6g]; exact mul_ne_zero (zpow_ne_zero _ hdne) h6
  rw [cuspFormQuotientJ_apply_ofQuotient_mk_of_ne_zero M F _ h4g h6g,
    cuspFormQuotientJ_apply_ofQuotient_mk_of_ne_zero M (diamondOpCusp 2 u F) z h4 h6]
  congr 1
  have hFd : (diamondOpCusp 2 u F) z = F ((g : SL(2, ℤ)) • z) * denom gR z ^ (-2 : ℤ) := by
    have hcoe := congrFun (coe_diamondOpCusp (N := M) 2 u g hg F) z
    have hdet : 0 < (gR.det : ℝ) := by simp [gR]
    have hdet1 : (gR.det : ℝ) = 1 := by simp [gR]
    rw [hcoe, ModularForm.slash_apply_of_det_pos 2 hdet]
    simp only [hdet1, abs_one, Complex.ofReal_one, _root_.one_zpow, mul_one]; rfl
  rw [hE4g, hE6g, hΔg, hFd]
  have h1 : (denom gR z ^ (4 : ℤ) * ModularForm.E₄ z) ^ 2 *
      (denom gR z ^ (6 : ℤ) * ModularForm.E₆ z) =
      denom gR z ^ (14 : ℤ) * (ModularForm.E₄ z ^ 2 * ModularForm.E₆ z) := by
    rw [mul_pow, ← zpow_natCast (denom gR z ^ (4 : ℤ)) 2, ← _root_.zpow_mul]
    calc denom gR z ^ ((4 : ℤ) * (2 : ℕ)) * ModularForm.E₄ z ^ 2 *
          (denom gR z ^ (6 : ℤ) * ModularForm.E₆ z)
        = (denom gR z ^ ((4 : ℤ) * (2 : ℕ)) * denom gR z ^ (6 : ℤ)) *
            (ModularForm.E₄ z ^ 2 * ModularForm.E₆ z) := by ring
      _ = denom gR z ^ (14 : ℤ) * (ModularForm.E₄ z ^ 2 * ModularForm.E₆ z) := by
          rw [← zpow_add₀ hdne]; norm_num
  have h2 : denom gR z ^ (12 : ℤ) = denom gR z ^ (14 : ℤ) * denom gR z ^ (-2 : ℤ) := by
    rw [← zpow_add₀ hdne]; norm_num
  rw [h1, h2]; field_simp [hdne, h4, h6]

/-- **Diamond operator on Weil differentials** `⟨u⟩^*` on `Ω(ℳ(X₁(M)) / ℂ)`. -/
def diamondDiffOp (M : ℕ) (u : (ZMod M)ˣ) :
    Module.End ℂ ↥(weilDifferentialSpace ℂ (RiemannSurface.MeromorphicFunction (X1 M))) :=
  weilDifferentialRepresentation ℂ ℂ (RiemannSurface.MeromorphicFunction (X1 M))
    (diamondAlgEquivX1 M u)

theorem diamondDiffOp_apply (M : ℕ) (u : (ZMod M)ˣ)
    (ω : ↥(weilDifferentialSpace ℂ (RiemannSurface.MeromorphicFunction (X1 M)))) :
    diamondDiffOp M u ω =
      weilDifferentialRepresentation ℂ ℂ (RiemannSurface.MeromorphicFunction (X1 M))
        (diamondAlgEquivX1 M u) ω := by
  rfl

private lemma weilDifferentialRepresentation_mem_regular
    {k F : Type*} [Field k] [Field F] [Algebra k F] (σ : F ≃ₐ[k] F)
    {ω : ↥(weilDifferentialSpace k F)}
    (hω : (ω : Module.Dual k _) ∈ weilDifferentialFiltration (0 : Divisor k F)) :
    (weilDifferentialRepresentation k k F σ ω : Module.Dual k _) ∈
      weilDifferentialFiltration (0 : Divisor k F) := by
  have hsm := (repartitionRepresentation_dual_mem_weilDifferentialFiltration_smul_iff
    σ (D := 0)).mpr hω
  rw [smul_zero] at hsm
  rw [coe_weilDifferentialRepresentation_apply]
  exact hsm

/-- `diamondDiffOp M u` preserves everywhere-regular Weil differentials. -/
theorem diamondDiffOp_mem_regular (M : ℕ) (u : (ZMod M)ˣ)
    {ω : ↥(weilDifferentialSpace ℂ (RiemannSurface.MeromorphicFunction (X1 M)))}
    (hω : (ω : Module.Dual ℂ _) ∈
      weilDifferentialFiltration (0 : Divisor ℂ (RiemannSurface.MeromorphicFunction (X1 M)))) :
    (diamondDiffOp M u ω : Module.Dual ℂ _) ∈
      weilDifferentialFiltration (0 : Divisor ℂ (RiemannSurface.MeromorphicFunction (X1 M))) :=
  weilDifferentialRepresentation_mem_regular (diamondAlgEquivX1 M u) hω

private lemma weilDifferentialRepresentation_mul_ofSeparating
    {k F : Type*} [Field k] [Field F] [Algebra k F] (hF : IsFunctionField k F)
    {x : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F] (σ : F ≃ₐ[k] F)
    (hσ : ∀ r : RatFunc k,
      let _ := ratFuncAlgebraOfTranscendental hx
      σ (algebraMap (RatFunc k) F r) = algebraMap (RatFunc k) F r)
    (g : F) :
    weilDifferentialRepresentation k k F σ
        (weilDifferentialSpaceMul hF g (weilDifferentialOfSeparating hF hx)) =
      weilDifferentialSpaceMul hF (σ g) (weilDifferentialOfSeparating hF hx) := by
  rw [weilDifferentialRepresentation_weilDifferentialSpaceMul]
  congr 1
  let _ := ratFuncAlgebraOfTranscendental hx
  let _ := isScalarTower_ratFuncAlgebraOfTranscendental hx
  let _ := isFunctionField_iff_functionField.mp hF
  let _ := isSeparable_ratFuncAlgebraOfTranscendental hx
  rw [weilDifferentialOfSeparating_def hF hx]
  exact weilDifferentialRepresentation_cotrace_eq_self (IsFunctionField.ratFunc k) hF σ hσ _

/-- **Diamond equivariance of `cuspFormToRegularDiff`**:
`diamondDiffOp M u (cuspFormToRegularDiff hM F)` equals
`cuspFormToRegularDiff hM (diamondOpCusp 2 u F)`. -/
theorem diamondDiffOp_cuspFormToRegularDiff {M : ℕ} (hM : 5 ≤ M) (u : (ZMod M)ˣ)
    (F : CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    diamondDiffOp M u (cuspFormToRegularDiff hM F) =
      cuspFormToRegularDiff hM (diamondOpCusp 2 u F) := by
  have _ : NeZero M := ⟨by omega⟩
  have hσ : ∀ r : RatFunc ℂ,
      let _ := ratFuncAlgebraOfTranscendental (transcendental_jFuncX1 M)
      diamondAlgEquivX1 M u
          (algebraMap (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1 M)) r) =
        algebraMap (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1 M)) r := fun r ↦ by
    dsimp only
    have halg : (@Algebra.algebraMap (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1 M)) _ _
        (ratFuncAlgebraOfTranscendental (transcendental_jFuncX1 M))) =
        (@Algebra.algebraMap (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1 M)) _ _
        (ModularCurveModel.instAlgebraRatFuncMeromorphicFunctionX1 M)) :=
      congrArg (fun A : Algebra (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1 M)) ↦
        @Algebra.algebraMap _ _ _ _ A) (ratFuncAlgebraOfTranscendental_jFuncX1_eq M)
    rw [halg]
    exact diamondAlgEquivX1_ratFunc M u r
  have h1 : diamondDiffOp M u (cuspFormToRegularDiff hM F) =
      weilDifferentialRepresentation ℂ ℂ (RiemannSurface.MeromorphicFunction (X1 M))
        (diamondAlgEquivX1 M u)
        (weilDifferentialSpaceMul (isFunctionField_X1 hM) (cuspFormQuotientJ M F)
          (weilDifferentialOfSeparating (isFunctionField_X1 hM) (transcendental_jFuncX1 M))) :=
    (diamondDiffOp_apply M u (cuspFormToRegularDiff hM F)).trans
      (congrArg (weilDifferentialRepresentation ℂ ℂ (RiemannSurface.MeromorphicFunction (X1 M))
        (diamondAlgEquivX1 M u)) (cuspFormToRegularDiff_apply hM F))
  have h2 := weilDifferentialRepresentation_mul_ofSeparating (isFunctionField_X1 hM)
    (transcendental_jFuncX1 M) (diamondAlgEquivX1 M u) hσ (cuspFormQuotientJ M F)
  have h3 := congrArg (fun g ↦ weilDifferentialSpaceMul (isFunctionField_X1 hM) g
    (weilDifferentialOfSeparating (isFunctionField_X1 hM) (transcendental_jFuncX1 M)))
    (diamondAlgEquivX1_cuspFormQuotientJ M u F)
  exact ((h1.trans h2).trans h3).trans (cuspFormToRegularDiff_apply hM (diamondOpCusp 2 u F)).symm

end DiamondPullback

/-! ### 3. Hecke Correspondence `X_Δ → X₁(M) × X₁(M)` and Pullback Equivariance -/

section HeckeCorrespondence

/-- The congruence subgroup `Γ₁(M) ∩ Γ⁰(n)` of matrices `γ ∈ Γ₁(M)` with `n ∣ γ 0 1`, equal to
`Γ₁(M) ∩ α_n⁻¹ Γ₁(M) α_n` for `α_n = diag(1, n)`. -/
def gamma1InterUpper (M n : ℕ) : Subgroup SL(2, ℤ) where
  carrier := {γ : SL(2, ℤ) | γ ∈ Gamma1 M ∧ (n : ℤ) ∣ γ 0 1}
  mul_mem' {a b} ha hb := by
    refine ⟨(Gamma1 M).mul_mem ha.1 hb.1, ?_⟩
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact dvd_add (dvd_mul_of_dvd_right hb.2 _) (dvd_mul_of_dvd_left ha.2 _)
  one_mem' := ⟨(Gamma1 M).one_mem, by simp⟩
  inv_mem' {a} ha := by
    refine ⟨(Gamma1 M).inv_mem ha.1, ?_⟩
    have h01 : (a⁻¹ : SL(2, ℤ)) 0 1 = -(a 0 1) := by
      simp [Matrix.SpecialLinearGroup.SL2_inv_expl]
    rw [h01]; exact dvd_neg.mpr ha.2

theorem mem_gamma1InterUpper_iff {M n : ℕ} {γ : SL(2, ℤ)} :
    γ ∈ gamma1InterUpper M n ↔ γ ∈ Gamma1 M ∧ (n : ℤ) ∣ γ 0 1 :=
  Iff.rfl

theorem gamma1InterUpper_le_Gamma1 (M n : ℕ) : gamma1InterUpper M n ≤ Gamma1 M :=
  fun _ h ↦ h.1

theorem Gamma_mul_le_gamma1InterUpper (M n : ℕ) : Gamma (M * n) ≤ gamma1InterUpper M n := by
  intro γ hγ
  refine ⟨Gamma1_le_Gamma1_of_dvd (dvd_mul_right M n) (Gamma_le_Gamma1 (M * n) hγ), ?_⟩
  have h01 := ((Gamma_mem (N := M * n) (γ := γ)).mp hγ).2.1
  have hzero : ((γ 0 1 : ℤ) : ZMod (M * n)) = 0 := h01
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_mul] at hzero
  exact dvd_of_mul_left_dvd hzero

instance instFiniteIndexGamma1InterUpper (M n : ℕ) [NeZero M] [NeZero n] :
    (gamma1InterUpper M n).FiniteIndex :=
  have _ : NeZero (M * n) := ⟨mul_ne_zero (NeZero.ne M) (NeZero.ne n)⟩
  Subgroup.finiteIndex_of_le (Gamma_mul_le_gamma1InterUpper M n)

/-- The compactified Hecke correspondence curve `X_Δ` for `Δ = Γ₁(M) ∩ α_n⁻¹ Γ₁(M) α_n`. -/
abbrev X1Cor (M n : ℕ) : Type := ((gamma1InterUpper M n).map sl2zToPSL2R).CompactifiedQuotient

instance instCompactSpaceX1Cor (M n : ℕ) [NeZero M] [NeZero n] : CompactSpace (X1Cor M n) :=
  (gamma1InterUpper M n).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- Scaling matrix `α_n = diag(1, n) ∈ GL₂⁺(ℝ)`. -/
def corScaleGL (n : ℕ) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (HeckeRing.GLn.natDiagGL 2 ![1, n])

lemma corScaleGL_coe (n : ℕ) [NeZero n] :
    (corScaleGL n : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![1, (n : ℝ)] := by
  have hpos : ∀ i : Fin 2, 0 < (![1, n] : Fin 2 → ℕ) i := fun i ↦ by
    fin_cases i
    · exact Nat.zero_lt_one
    · exact NeZero.pos n
  ext i j
  have hnat := congrFun (congrFun (HeckeRing.GLn.natDiagGL_coe 2 ![1, n] hpos) i) j
  simp only [corScaleGL, Matrix.GeneralLinearGroup.map_apply, hnat]
  fin_cases i <;> fin_cases j <;> simp

lemma corScaleGL_det (n : ℕ) [NeZero n] : ((corScaleGL n).det : ℝ) = (n : ℝ) := by
  change ((corScaleGL n : Matrix (Fin 2) (Fin 2) ℝ)).det = (n : ℝ)
  rw [corScaleGL_coe n, Matrix.det_diagonal]; simp

lemma corScaleGL_det_pos (n : ℕ) [NeZero n] : 0 < ((corScaleGL n).det : ℝ) := by
  rw [corScaleGL_det n]; exact Nat.cast_pos.mpr (NeZero.pos n)

/-- The scaling element `α_n = diag(1, n)` in `PSL(2, ℝ)`, acting as `z ↦ z / n`. -/
def corScalePSL (n : ℕ) [NeZero n] : PSL(2, ℝ) :=
  glPosToPSL2R ⟨corScaleGL n, corScaleGL_det_pos n⟩

lemma corScaleGL_smul (n : ℕ) [NeZero n] (z : ℍ) :
    ((corScaleGL n • z : ℍ) : ℂ) = (z : ℂ) / (n : ℂ) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (corScaleGL_det_pos n)]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, corScaleGL_coe n]

lemma corScalePSL_smul (n : ℕ) [NeZero n] (z : ℍ) :
    corScalePSL n • z = corScaleGL n • z :=
  UpperHalfPlane.glPosToPSL2R_smul ⟨corScaleGL n, corScaleGL_det_pos n⟩ z

lemma corScaleGL_conj_mem_Gamma1 {M n : ℕ} [NeZero n] {γ : SL(2, ℤ)}
    (hγ : γ ∈ gamma1InterUpper M n) :
    ∃ δ : SL(2, ℤ), δ ∈ Gamma1 M ∧
      corScaleGL n * Matrix.SpecialLinearGroup.mapGL ℝ γ * (corScaleGL n)⁻¹ =
        Matrix.SpecialLinearGroup.mapGL ℝ δ := by
  obtain ⟨hγ1, ⟨q, hq⟩⟩ := mem_gamma1InterUpper_iff.mp hγ
  let δM : Matrix (Fin 2) (Fin 2) ℤ := !![γ 0 0, q; (n : ℤ) * γ 1 0, γ 1 1]
  have hdet : δM.det = 1 := by
    have hdetγ := γ.prop
    rw [Matrix.det_fin_two] at hdetγ ⊢
    simp only [δM, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linear_combination hdetγ + γ 1 0 * hq
  let δ : SL(2, ℤ) := ⟨δM, hdet⟩
  have hδ1 : δ ∈ Gamma1 M := by
    rw [mem_Gamma1_iff_dvd_lowerRow] at hγ1 ⊢
    refine ⟨dvd_mul_of_dvd_right hγ1.1 _, ?_⟩
    simpa [δ, δM] using hγ1.2
  refine ⟨δ, hδ1, ?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  have hmap (a : SL(2, ℤ)) (r s : Fin 2) :
      (Matrix.SpecialLinearGroup.mapGL ℝ a : Matrix (Fin 2) (Fin 2) ℝ) r s = (a r s : ℝ) := by
    simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix]
  apply Units.ext; ext i j
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, corScaleGL_coe n, hmap]
  fin_cases i <;> fin_cases j <;> simp [δ, δM, hq] <;> ring

lemma conjAct_corScalePSL_smul_gamma1InterUpper_le (M n : ℕ) [NeZero n] :
    ConjAct.toConjAct (corScalePSL n) • ((gamma1InterUpper M n).map sl2zToPSL2R) ≤
      (Gamma1 M).map sl2zToPSL2R := by
  rintro _ ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
  obtain ⟨δ, hδ, hconj⟩ := corScaleGL_conj_mem_Gamma1 hγ
  refine Subgroup.mem_map.mpr ⟨δ, hδ, ?_⟩
  refine eq_of_smul_eq_smul (α := ℍ) fun z ↦ ?_
  symm
  change (corScalePSL n * sl2zToPSL2R γ * (corScalePSL n)⁻¹) • z = sl2zToPSL2R δ • z
  have hgl : (corScaleGL n * Matrix.SpecialLinearGroup.mapGL ℝ γ * (corScaleGL n)⁻¹) • z =
      (Matrix.SpecialLinearGroup.mapGL ℝ δ) • z := by rw [hconj]
  rw [mul_smul, mul_smul, corScalePSL_smul, UpperHalfPlane.sl2zToPSL2R_smul,
    UpperHalfPlane.sl2zToPSL2R_smul]
  have hinv : (corScalePSL n)⁻¹ • z = (corScaleGL n)⁻¹ • z := by
    apply (MulAction.injective (corScalePSL n))
    dsimp only
    rw [smul_inv_smul, corScalePSL_smul, smul_inv_smul]
  rw [hinv]
  have hact (a : SL(2, ℤ)) (u : ℍ) : Matrix.SpecialLinearGroup.mapGL ℝ a • u = a • u := rfl
  simp only [mul_smul, hact] at hgl
  exact hgl

/-- Left projection pullback `π₁^* : ℳ(X₁(M)) →ₐ[ℂ] ℳ(X_Δ)` (`f ↦ (z ↦ f(z))`). -/
def corComapLeft (M n : ℕ) :
    RiemannSurface.MeromorphicFunction (X1 M) →ₐ[ℂ]
      RiemannSurface.MeromorphicFunction (X1Cor M n) :=
  Subgroup.compactifiedQuotientComap (Subgroup.map_mono (gamma1InterUpper_le_Gamma1 M n))

/-- Right projection pullback `π₂^* : ℳ(X₁(M)) →ₐ[ℂ] ℳ(X_Δ)` (`f ↦ (z ↦ f(z / n))`). -/
def corComapRight (M n : ℕ) [NeZero n] :
    RiemannSurface.MeromorphicFunction (X1 M) →ₐ[ℂ]
      RiemannSurface.MeromorphicFunction (X1Cor M n) :=
  let Δ := (gamma1InterUpper M n).map sl2zToPSL2R
  let Δ' := ConjAct.toConjAct (corScalePSL n) • Δ
  have _ : DiscreteTopology Δ' :=
    DiscreteTopology.of_subset
      (inferInstance : DiscreteTopology ↥((Gamma1 M).map sl2zToPSL2R))
      (conjAct_corScalePSL_smul_gamma1InterUpper_le M n)
  (Subgroup.compactifiedQuotientConjComap
      (rfl : ConjAct.toConjAct (corScalePSL n) • Δ = Δ')).toAlgHom.comp
    (Subgroup.compactifiedQuotientComap (conjAct_corScalePSL_smul_gamma1InterUpper_le M n))

theorem corComapLeft_eq_compactifiedQuotientComap (M n : ℕ) :
    corComapLeft M n =
      Subgroup.compactifiedQuotientComap (Subgroup.map_mono (gamma1InterUpper_le_Gamma1 M n)) := by
  rfl

@[simp]
theorem corComapLeft_apply (M n : ℕ)
    (f : RiemannSurface.MeromorphicFunction (X1 M)) (x : X1Cor M n) :
    corComapLeft M n f x =
      f (Subgroup.compactifiedQuotientMap (Subgroup.map_mono (gamma1InterUpper_le_Gamma1 M n)) x) :=
  Subgroup.compactifiedQuotientComap_apply _ f x

theorem corComapLeft_apply_ofQuotient (M n : ℕ)
    (f : RiemannSurface.MeromorphicFunction (X1 M)) (z : ℍ) :
    corComapLeft M n f (.ofQuotient (Quotient.mk _ z)) = f (.ofQuotient (Quotient.mk _ z)) := by
  simp [corComapLeft, Subgroup.compactifiedQuotientMap_ofQuotient, TauCeti.Setoid.map_of_le_mk]

@[simp]
theorem corComapRight_apply_ofQuotient (M n : ℕ) [NeZero n]
    (f : RiemannSurface.MeromorphicFunction (X1 M)) (z : ℍ) :
    corComapRight M n f (.ofQuotient (Quotient.mk _ z)) =
      f (.ofQuotient (Quotient.mk _ (corScaleGL n • z))) := by
  simp [corComapRight, Subgroup.compactifiedQuotientConj_ofQuotient,
    Subgroup.quotientConjHomeomorph_mk, Subgroup.compactifiedQuotientMap_ofQuotient,
    TauCeti.Setoid.map_of_le_mk, corScalePSL_smul]

/-- Finite holomorphic `j`-covering `X_Δ → ℙ¹(ℂ)`. -/
def jX1Cor (M n : ℕ) [NeZero M] [NeZero n] :
    RiemannSurface.FiniteHolomorphicMap (X1Cor M n) (OnePoint ℂ) :=
  jFiniteHolomorphicMap.comp
    (TauCeti.Fuchsian.compactifiedQuotientFiniteHolomorphicMap
      (gamma1InterUpper M n).map_sl2zToPSL2R_le_range_psl2zToPSL2R)

theorem coe_jX1Cor (M n : ℕ) [NeZero M] [NeZero n] :
    ⇑(jX1Cor M n) = jSphere ∘ Subgroup.compactifiedQuotientMap
      (gamma1InterUpper M n).map_sl2zToPSL2R_le_range_psl2zToPSL2R := by
  simp [jX1Cor, RiemannSurface.FiniteHolomorphicMap.coe_comp, coe_jFiniteHolomorphicMap]

/-- `RatFunc ℂ →ₐ[ℂ] ℳ(X_Δ)` factoring `corComapLeft M n` after `ratFuncHomX1 M`. -/
def ratFuncHomX1Cor (M n : ℕ) [NeZero M] [NeZero n] :
    RatFunc ℂ →ₐ[ℂ] RiemannSurface.MeromorphicFunction (X1Cor M n) :=
  (RiemannSurface.MeromorphicFunction.comapₐ (jX1Cor M n) (jX1Cor M n).holomorphic
    (jX1Cor M n).nonconstant).comp RiemannSurface.MeromorphicFunction.ratFuncEquiv.toAlgHom

theorem ratFuncHomX1Cor_eq_comp (M n : ℕ) [NeZero M] [NeZero n] :
    ratFuncHomX1Cor M n = (corComapLeft M n).comp (ratFuncHomX1 M) := by
  apply AlgHom.ext; intro r
  refine Subgroup.CompactifiedQuotient.meromorphicFunction_ext
    (Γ := (gamma1InterUpper M n).map sl2zToPSL2R) fun z ↦ ?_
  rw [AlgHom.comp_apply, corComapLeft_apply_ofQuotient, ratFuncHomX1_apply, jGamma1_ofQuotient_mk]
  simp only [ratFuncHomX1Cor, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    RiemannSurface.MeromorphicFunction.comapₐ_apply,
    RiemannSurface.MeromorphicFunction.comap_apply, coe_jX1Cor, Function.comp_apply,
    Subgroup.compactifiedQuotientMap_ofQuotient, TauCeti.Setoid.map_of_le_mk, jSphere_ofQuotient,
    jQuotient_mk]

/-- Pointwise separation on a generic unbranched `j`-fiber of `X_Δ` (`M ≥ 5`), giving
`[ℳ(X_Δ) : ℂ(j)] = degree (jX1Cor M n)`. -/
theorem finrank_ratFunc_meromorphicFunction_X1Cor {M : ℕ} (hM : 5 ≤ M) (n : ℕ) [NeZero n] :
    have _ : NeZero M := ⟨by omega⟩
    let _ : Algebra (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1Cor M n)) :=
      (ratFuncHomX1Cor M n).toRingHom.toAlgebra
    Module.finrank (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1Cor M n)) =
      RiemannSurface.degree (jX1Cor M n) := by
  have _ : NeZero M := ⟨by omega⟩
  let _ : Algebra (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1Cor M n)) :=
    (ratFuncHomX1Cor M n).toRingHom.toAlgebra
  have hSL_count : Countable SL(2, ℤ) :=
    Function.Injective.countable (f := fun A : SL(2, ℤ) ↦ fun i j ↦ (A : Matrix _ _ ℤ) i j)
      fun A B h ↦ Subtype.ext (Matrix.ext fun i j ↦ congrFun (congrFun h i) j)
  -- Avoid elliptic fixed points of `SL(2, ℤ)` and `SL(2, ℤ)`-translates of fixed points of
  -- `g = a⁻¹ α_n⁻¹ p₂⁻¹ α_n p₁ a`
  let badFixed : Set ℍ :=
    (⋃ γ : SL(2, ℤ), {γ • UpperHalfPlane.I}) ∪ (⋃ γ : SL(2, ℤ), {γ • UpperHalfPlane.ρ}) ∪
      ⋃ p : SL(2, ℤ) × SL(2, ℤ) × SL(2, ℤ),
        {z : ℍ | (corScaleGL n • (p.1 • (p.2.2 • z)) = p.2.1 • (corScaleGL n • (p.2.2 • z))) ∧
          ∃ w : ℍ, corScaleGL n • (p.1 • w) ≠ p.2.1 • (corScaleGL n • w)}
  have hbad_count : badFixed.Countable := by
    refine ((Set.countable_iUnion fun _ ↦ Set.countable_singleton _).union
      (Set.countable_iUnion fun _ ↦ Set.countable_singleton _)).union
      (Set.countable_iUnion fun p ↦ ?_)
    let g : GL (Fin 2) ℝ :=
      Matrix.SpecialLinearGroup.mapGL ℝ p.2.2⁻¹ * (corScaleGL n)⁻¹ *
        Matrix.SpecialLinearGroup.mapGL ℝ p.2.1⁻¹ * corScaleGL n *
        Matrix.SpecialLinearGroup.mapGL ℝ p.1 * Matrix.SpecialLinearGroup.mapGL ℝ p.2.2
    have hdet : 0 < (g.det : ℝ) := by
      have hmap_det (γ : SL(2, ℤ)) : ((Matrix.SpecialLinearGroup.mapGL ℝ γ).det : ℝ) = 1 := by simp
      have hinv_det : (((corScaleGL n)⁻¹).det : ℝ) = ((corScaleGL n).det : ℝ)⁻¹ := by simp
      simp only [g, map_mul, Units.val_mul, hmap_det, hinv_det, corScaleGL_det n]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      simp [inv_mul_cancel₀ hn0]
    let Q : Polynomial ℂ :=
      Polynomial.C ((g 1 0 : ℝ) : ℂ) * Polynomial.X ^ 2 +
      Polynomial.C (((g 1 1 - g 0 0 : ℝ) : ℂ)) * Polynomial.X -
      Polynomial.C ((g 0 1 : ℝ) : ℂ)
    by_cases hQ0 : Q = 0
    · refine Set.countable_empty.mono fun z hz ↦ ?_
      exfalso; obtain ⟨_, w, hw⟩ := hz
      apply hw
      have hgz (u : ℍ) : g • u = u := by
        have hc2 := congrArg (fun r : Polynomial ℂ ↦ r.coeff 2) hQ0
        have hc1 := congrArg (fun r : Polynomial ℂ ↦ r.coeff 1) hQ0
        have hc0 := congrArg (fun r : Polynomial ℂ ↦ r.coeff 0) hQ0
        simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
          Polynomial.coeff_zero] at hc2 hc1 hc0
        have h10 : g 1 0 = 0 := by exact_mod_cast (by simpa using hc2 : ((g 1 0 : ℝ) : ℂ) = 0)
        have h01 : g 0 1 = 0 := neg_eq_zero.mp (by
          exact_mod_cast (by simpa using hc0 : -((g 0 1 : ℝ) : ℂ) = 0))
        have h11 : g 1 1 = g 0 0 := sub_eq_zero.mp (by
          exact_mod_cast (by simpa using hc1 : (((g 1 1 - g 0 0 : ℝ) : ℂ)) = 0))
        have h00 : g 0 0 ≠ 0 := fun h0 ↦ by
          have hd := hdet.ne'
          change (g : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 at hd
          rw [Matrix.det_fin_two, h0, h10, h01] at hd; simp at hd
        apply UpperHalfPlane.ext
        rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
        simp only [UpperHalfPlane.num, UpperHalfPlane.denom, h10, h01, h11, Complex.ofReal_zero]
        field_simp [Complex.ofReal_ne_zero.mpr h00]; ring
      have hgw := hgz (p.2.2⁻¹ • w)
      have h1 := congrArg (fun u : ℍ ↦
        p.2.1 • (corScaleGL n • (p.2.2 • u))) hgw
      have hstep : g • (p.2.2⁻¹ • w) =
          p.2.2⁻¹ • ((corScaleGL n)⁻¹ • (p.2.1⁻¹ • (corScaleGL n • (p.1 • w)))) := by
        change (Matrix.SpecialLinearGroup.mapGL ℝ p.2.2⁻¹ * (corScaleGL n)⁻¹ *
          Matrix.SpecialLinearGroup.mapGL ℝ p.2.1⁻¹ * corScaleGL n *
          Matrix.SpecialLinearGroup.mapGL ℝ p.1 * Matrix.SpecialLinearGroup.mapGL ℝ p.2.2) •
            (p.2.2⁻¹ • w) = _
        rw [mul_smul, mul_smul, mul_smul, mul_smul, mul_smul]
        change p.2.2⁻¹ • ((corScaleGL n)⁻¹ • (p.2.1⁻¹ • (corScaleGL n •
          (p.1 • (p.2.2 • (p.2.2⁻¹ • w)))))) = _
        rw [smul_inv_smul]
      rw [hstep, smul_inv_smul, smul_inv_smul, smul_inv_smul, smul_inv_smul] at h1
      exact h1
    · have hfin : ((fun z : ℍ ↦ (z : ℂ)) ⁻¹' (Q.roots.toFinset : Set ℂ)).Finite :=
        Q.roots.toFinset.finite_toSet.preimage fun _ _ _ _ h ↦ UpperHalfPlane.ext h
      refine hfin.countable.mono fun z hz ↦ ?_
      refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ0).mpr ?_)
      have hgz : g • z = z := by
        have h1 : corScaleGL n • (p.1 • (p.2.2 • z)) = p.2.1 • (corScaleGL n • (p.2.2 • z)) :=
          hz.1
        change (Matrix.SpecialLinearGroup.mapGL ℝ p.2.2⁻¹ * (corScaleGL n)⁻¹ *
          Matrix.SpecialLinearGroup.mapGL ℝ p.2.1⁻¹ * corScaleGL n *
          Matrix.SpecialLinearGroup.mapGL ℝ p.1 * Matrix.SpecialLinearGroup.mapGL ℝ p.2.2) • z = z
        rw [mul_smul, mul_smul, mul_smul, mul_smul, mul_smul]
        change p.2.2⁻¹ • ((corScaleGL n)⁻¹ • (p.2.1⁻¹ • (corScaleGL n • (p.1 • (p.2.2 • z))))) = z
        rw [h1, inv_smul_smul, inv_smul_smul, inv_smul_smul]
      have hval := congrArg (fun z : ℍ ↦ (z : ℂ)) hgz
      rw [UpperHalfPlane.coe_smul_of_det_pos hdet] at hval
      have hdne := denom_ne_zero g z
      have hmul := (div_eq_iff hdne).mp hval
      simp only [Polynomial.IsRoot.def, Q, Polynomial.eval_sub, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        Complex.ofReal_sub]
      simp only [UpperHalfPlane.num, UpperHalfPlane.denom] at hmul
      linear_combination -hmul
  obtain ⟨t, ht⟩ : ((Set.univ : Set ℝ) \ ((fun z : ℍ ↦ (z : ℂ).re) '' badFixed)).Nonempty :=
    Set.nonempty_iff_ne_empty.2 fun h ↦
      Set.not_countable_univ ((hbad_count.image _).mono (Set.sdiff_eq_empty.1 h))
  let z₀ : ℍ := ⟨t + Complex.I, by simp⟩
  have hz₀ : z₀ ∉ badFixed := fun hz ↦ ht.2 ⟨z₀, hz, by simp [z₀]⟩
  let y₀ : OnePoint ℂ := (TauCeti.ModularForm.j z₀ : OnePoint ℂ)
  have hy₀ : y₀ ∉ (jX1Cor M n).branchValues := by
    intro hy; unfold jX1Cor at hy
    rw [RiemannSurface.FiniteHolomorphicMap.branchValues_comp] at hy
    have hjbr : jFiniteHolomorphicMap.branchValues = ∅ := by
      ext w
      simp only [Set.mem_empty_iff_false, iff_false,
        RiemannSurface.FiniteHolomorphicMap.mem_branchValues_iff]
      rintro ⟨u, -, hlt⟩
      have hle := RiemannSurface.localMultiplicity_le_degree jFiniteHolomorphicMap u
      have hdeg : RiemannSurface.degree jFiniteHolomorphicMap = 1 := by
        rw [show RiemannSurface.degree jFiniteHolomorphicMap = RiemannSurface.degree jSphere from
          congrArg RiemannSurface.degree coe_jFiniteHolomorphicMap, degree_jSphere]
      omega
    rw [hjbr, Set.union_empty] at hy; rcases hy with ⟨u, hu, hu_eq⟩
    rw [coe_jFiniteHolomorphicMap] at hu_eq
    rcases TauCeti.Fuchsian.branchValues_subset_ellipticOrbits_union_cusps
      (gamma1InterUpper M n).map_sl2zToPSL2R_le_range_psl2zToPSL2R hu with
        ⟨q, hq, rfl⟩ | ⟨C, rfl⟩
    · rw [ellipticOrbits_psl2zToPSL2RRange] at hq; rcases hq with rfl | rfl
      · obtain ⟨γ, hγ⟩ := j_eq_j_iff.mp
          ((OnePoint.coe_injective (hu_eq.symm.trans (coe_jBiholomorph ▸ jBiholomorph_ρ))).trans
            TauCeti.ModularForm.j_ρ.symm).symm
        exact hz₀ (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨γ, hγ.symm⟩)))
      · obtain ⟨γ, hγ⟩ := j_eq_j_iff.mp
          ((OnePoint.coe_injective (hu_eq.symm.trans (coe_jBiholomorph ▸ jBiholomorph_I))).trans
            TauCeti.ModularForm.j_I.symm).symm
        exact hz₀ (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨γ, hγ.symm⟩)))
    · exact OnePoint.coe_ne_infty _ (hu_eq.symm.trans (jSphere_ofCusp C))
  refine RiemannSurface.MeromorphicFunction.finrank_ratFunc_eq_degree_of_pairwise_separated_fiber
    (jX1Cor M n) rfl hy₀ fun x₁ hx₁ x₂ hx₂ hne ↦ ?_
  have hget (x : X1Cor M n) (hx : x ∈ (jX1Cor M n) ⁻¹' {y₀}) :
      ∃ z : ℍ, x = .ofQuotient (Quotient.mk _ z) ∧
        TauCeti.ModularForm.j z = TauCeti.ModularForm.j z₀ := by
    cases x with
    | ofCusp C =>
      rw [Set.mem_preimage, Set.mem_singleton_iff, coe_jX1Cor, Function.comp_apply,
        Subgroup.compactifiedQuotientMap_ofCusp, jSphere_ofCusp] at hx
      exact (OnePoint.coe_ne_infty _ hx.symm).elim
    | ofQuotient p =>
      induction p using Quotient.inductionOn with
      | h z =>
        rw [Set.mem_preimage, Set.mem_singleton_iff, coe_jX1Cor, Function.comp_apply,
          Subgroup.compactifiedQuotientMap_ofQuotient, TauCeti.Setoid.map_of_le_mk,
          jSphere_ofQuotient, jQuotient_mk] at hx
        exact ⟨z, rfl, OnePoint.coe_injective hx⟩
  obtain ⟨z₁, rfl, hj₁⟩ := hget x₁ hx₁
  obtain ⟨z₂, rfl, _hj₂⟩ := hget x₂ hx₂
  by_contra! hall
  have ha1 := hall (corComapLeft M n (tateA M))
  have hb1 := hall (corComapLeft M n (tateB M))
  have ha2 := hall (corComapRight M n (tateA M))
  have hb2 := hall (corComapRight M n (tateB M))
  simp only [corComapLeft_apply_ofQuotient, corComapRight_apply_ofQuotient] at ha1 hb1 ha2 hb2
  have heq1 : (.ofQuotient (Quotient.mk'' z₁) : X1 M) = .ofQuotient (Quotient.mk'' z₂) :=
    (tateA_eq_and_tateB_eq_iff_ofQuotient_eq (by omega) z₁ z₂).mp ⟨ha1, hb1⟩
  have heq2 : (.ofQuotient (Quotient.mk'' (corScaleGL n • z₁)) : X1 M) =
      .ofQuotient (Quotient.mk'' (corScaleGL n • z₂)) :=
    (tateA_eq_and_tateB_eq_iff_ofQuotient_eq (by omega) _ _).mp ⟨ha2, hb2⟩
  have horb (u v : ℍ) (h : (.ofQuotient (Quotient.mk'' u) : X1 M) = .ofQuotient (Quotient.mk'' v)) :
      ∃ γ : SL(2, ℤ), γ ∈ Gamma1 M ∧ γ • u = v := by
    rw [CompactifiedQuotient.ofQuotient.injEq, Quotient.eq'', orbitRel_apply, mem_orbit_iff] at h
    obtain ⟨⟨_, ⟨γ, hγ, rfl⟩⟩, hgu⟩ := h
    refine ⟨γ⁻¹, (Gamma1 M).inv_mem hγ, ?_⟩
    change sl2zToPSL2R γ • v = u at hgu
    rw [UpperHalfPlane.sl2zToPSL2R_smul] at hgu; rw [← hgu, inv_smul_smul]
  obtain ⟨γ₁, hγ₁, hγ₁z⟩ := horb z₁ z₂ heq1
  obtain ⟨γ₂, hγ₂, hγ₂z⟩ := horb (corScaleGL n • z₁) (corScaleGL n • z₂) heq2
  obtain ⟨a₁, ha₁z⟩ := j_eq_j_iff.mp hj₁.symm
  have hact_z₀ : corScaleGL n • (γ₁ • (a₁ • z₀)) = γ₂ • (corScaleGL n • (a₁ • z₀)) := by
    rw [ha₁z, hγ₁z, hγ₂z]
  have hall_w : ∀ w : ℍ, corScaleGL n • (γ₁ • w) = γ₂ • (corScaleGL n • w) := by
    by_contra! hne_w
    exact hz₀ (Or.inr (Set.mem_iUnion.mpr ⟨(γ₁, γ₂, a₁), hact_z₀, hne_w⟩))
  -- From `α_n γ₁ α_n⁻¹ = ± γ₂` in `SL(2, ℝ)` and `M ≥ 5`, deduce `n ∣ γ₁ 0 1`
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hinv_coe : ((corScaleGL n)⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.diagonal ![1, (n : ℝ)⁻¹] := by
    have hmul : (corScaleGL n : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal ![1, (n : ℝ)⁻¹] = 1 :=
      by
        rw [corScaleGL_coe n, Matrix.diagonal_mul_diagonal]
        ext a b; fin_cases a <;> fin_cases b <;> simp [mul_inv_cancel₀ hn0]
    have hmul_inv : ((corScaleGL n)⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *
        (corScaleGL n : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
      exact_mod_cast (corScaleGL n).inv_mul
    have h := congrArg (((corScaleGL n)⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) * ·) hmul
    rw [← Matrix.mul_assoc, hmul_inv, Matrix.one_mul, Matrix.mul_one] at h
    exact h.symm
  have hmat_det1 : (((corScaleGL n : Matrix (Fin 2) (Fin 2) ℝ) *
      (Matrix.SpecialLinearGroup.mapGL ℝ γ₁ : Matrix (Fin 2) (Fin 2) ℝ) *
      ((corScaleGL n)⁻¹ : Matrix (Fin 2) (Fin 2) ℝ))).det = 1 := by
    rw [Matrix.det_mul, Matrix.det_mul, hinv_coe, corScaleGL_coe n, Matrix.det_diagonal,
      Matrix.det_diagonal, Matrix.SpecialLinearGroup.mapGL_coe_matrix,
      (Matrix.SpecialLinearGroup.map (algebraMap ℤ ℝ) γ₁).prop]
    simp [mul_inv_cancel₀ hn0]
  let A : SL(2, ℝ) :=
    ⟨(corScaleGL n : Matrix (Fin 2) (Fin 2) ℝ) *
      (Matrix.SpecialLinearGroup.mapGL ℝ γ₁ : Matrix (Fin 2) (Fin 2) ℝ) *
      ((corScaleGL n)⁻¹ : Matrix (Fin 2) (Fin 2) ℝ), hmat_det1⟩
  let B : SL(2, ℝ) := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ₂
  have hAB : (A : PSL(2, ℝ)) = (B : PSL(2, ℝ)) := by
    refine eq_of_smul_eq_smul (α := ℍ) fun w ↦ ?_
    rw [UpperHalfPlane.pslMk_smul, UpperHalfPlane.pslMk_smul]
    have hA_gl : Matrix.SpecialLinearGroup.mapGL ℝ A =
        corScaleGL n * Matrix.SpecialLinearGroup.mapGL ℝ γ₁ * (corScaleGL n)⁻¹ := by
      have hinv_mat : (corScaleGL n : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
          (((corScaleGL n)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) :=
        Matrix.inv_eq_right_inv (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
      apply Units.ext; ext i j
      rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix, Units.val_mul, Units.val_mul]
      change ((corScaleGL n : Matrix (Fin 2) (Fin 2) ℝ) *
        (Matrix.SpecialLinearGroup.mapGL ℝ γ₁ : Matrix (Fin 2) (Fin 2) ℝ) *
        (corScaleGL n : Matrix (Fin 2) (Fin 2) ℝ)⁻¹) i j = _
      rw [hinv_mat]
    have h1 : A • w =
        (corScaleGL n * Matrix.SpecialLinearGroup.mapGL ℝ γ₁ * (corScaleGL n)⁻¹) • w := by
      rw [← hA_gl]; rfl
    rw [h1, mul_smul, mul_smul]
    change corScaleGL n • (γ₁ • ((corScaleGL n)⁻¹ • w)) = γ₂ • w
    rw [hall_w, smul_inv_smul]
  have hsign : A = B ∨ A = -B := by
    have hmem : A / B ∈ Subgroup.center SL(2, ℝ) := QuotientGroup.eq_iff_div_mem.mp hAB
    rw [Matrix.SpecialLinearGroup.mem_center_iff] at hmem
    obtain ⟨r, hr_pow, hr_sc⟩ := hmem
    have hr2 : r ^ 2 = 1 := by simpa [Fintype.card_fin] using hr_pow
    rcases sq_eq_one_iff.mp hr2 with rfl | rfl
    · left
      have h1 : A / B = 1 := Subtype.ext (by simpa using hr_sc.symm)
      exact div_eq_one.mp h1
    · right
      have h1 : A / B = -1 := Subtype.ext (by
        ext i j; have hij := congrFun (congrFun hr_sc.symm i) j
        fin_cases i <;> fin_cases j <;> simpa using hij)
      simpa [div_eq_mul_inv] using congrArg (· * B) h1
  have hA_entries (i j : Fin 2) :
      A i j = (if i = 0 then (1 : ℝ) else (n : ℝ)) * (γ₁ i j : ℝ) *
        (if j = 0 then (1 : ℝ) else (n : ℝ)⁻¹) := by
    change ((corScaleGL n : Matrix (Fin 2) (Fin 2) ℝ) *
      (Matrix.SpecialLinearGroup.mapGL ℝ γ₁ : Matrix (Fin 2) (Fin 2) ℝ) *
      ((corScaleGL n)⁻¹ : Matrix (Fin 2) (Fin 2) ℝ)) i j = _
    rw [hinv_coe, corScaleGL_coe n]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
  have hdvd : (n : ℤ) ∣ γ₁ 0 1 := by
    rcases hsign with hpos | hneg
    · have h01 := congrArg (fun M : SL(2, ℝ) ↦ M 0 1) hpos
      rw [hA_entries 0 1] at h01
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [↓reduceIte, one_mul, h10, B, Matrix.SpecialLinearGroup.map_apply_coe,
        Matrix.map_apply, Int.coe_castRingHom] at h01
      have hmul := congrArg (· * (n : ℝ)) h01
      rw [mul_assoc, inv_mul_cancel₀ hn0, mul_one] at hmul
      refine ⟨γ₂ 0 1, ?_⟩
      exact_mod_cast (by linarith : (γ₁ 0 1 : ℝ) = (n : ℝ) * (γ₂ 0 1 : ℝ))
    · exfalso
      have h00 := congrArg (fun M : SL(2, ℝ) ↦ M 0 0) hneg
      rw [hA_entries 0 0] at h00
      simp only [↓reduceIte, one_mul, mul_one, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply,
        B, Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply, Int.coe_castRingHom] at h00
      have hint : γ₁ 0 0 = -γ₂ 0 0 := by exact_mod_cast h00
      have h1 := ((Gamma1_mem M γ₁).mp hγ₁).1
      have h2 := ((Gamma1_mem M γ₂).mp hγ₂).1
      have hmod : ((1 : ℤ) : ZMod M) = ((-1 : ℤ) : ZMod M) := by
        have hc := congrArg (Int.cast : ℤ → ZMod M) hint
        simp only [Int.cast_neg] at hc
        rw [show (γ₁ 0 0 : ZMod M) = 1 from h1, show (γ₂ 0 0 : ZMod M) = 1 from h2] at hc
        simpa using hc
      have h2zero : ((2 : ℤ) : ZMod M) = 0 := by
        have := congrArg (· + (1 : ZMod M)) hmod
        norm_num at this; exact_mod_cast this
      have hM2 : (M : ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 M).mp h2zero
      have : M ≤ 2 := by exact_mod_cast Int.le_of_dvd (by norm_num) hM2
      omega
  apply hne
  rw [CompactifiedQuotient.ofQuotient.injEq, Quotient.eq'', orbitRel_apply, mem_orbit_iff]
  refine ⟨⟨sl2zToPSL2R γ₁⁻¹, Subgroup.mem_map_of_mem _
    ((gamma1InterUpper M n).inv_mem (mem_gamma1InterUpper_iff.mpr ⟨hγ₁, hdvd⟩))⟩, ?_⟩
  change sl2zToPSL2R γ₁⁻¹ • z₂ = z₁
  rw [UpperHalfPlane.sl2zToPSL2R_smul, ← hγ₁z, inv_smul_smul]

/-- `ℳ(X_Δ)` is an algebraic function field over `ℂ` for `M ≥ 5`, `n ≥ 1`. -/
theorem isFunctionField_X1Cor {M : ℕ} (hM : 5 ≤ M) (n : ℕ) [NeZero n] :
    IsFunctionField ℂ (RiemannSurface.MeromorphicFunction (X1Cor M n)) := by
  have _ : NeZero M := ⟨by omega⟩
  let _ : Algebra (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1Cor M n)) :=
    (ratFuncHomX1Cor M n).toRingHom.toAlgebra
  let _ : IsScalarTower ℂ (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1Cor M n)) :=
    IsScalarTower.of_algebraMap_eq' (ratFuncHomX1Cor M n).comp_algebraMap.symm
  have hfin : Module.finrank (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1Cor M n)) =
      RiemannSurface.degree (jX1Cor M n) := finrank_ratFunc_meromorphicFunction_X1Cor hM n
  have hpos : 0 < RiemannSurface.degree (jX1Cor M n) := RiemannSurface.degree_pos (jX1Cor M n)
  have _ : FiniteDimensional (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1Cor M n)) :=
    Module.finite_of_finrank_pos (hfin ▸ hpos)
  exact IsFunctionField.finite_extension (IsFunctionField.ratFunc ℂ)

/-- `ℳ(X_Δ)` is finite-dimensional over `ℳ(X₁(M))` via `corComapLeft M n`. -/
theorem finiteDimensional_corComapLeft {M : ℕ} (hM : 5 ≤ M) (n : ℕ) [NeZero n] :
    have _ : NeZero M := ⟨by omega⟩
    let _ : Algebra (RiemannSurface.MeromorphicFunction (X1 M))
        (RiemannSurface.MeromorphicFunction (X1Cor M n)) :=
      (corComapLeft M n).toRingHom.toAlgebra
    FiniteDimensional (RiemannSurface.MeromorphicFunction (X1 M))
      (RiemannSurface.MeromorphicFunction (X1Cor M n)) := by
  have _ : NeZero M := ⟨by omega⟩
  let _ := ModularCurveModel.instAlgebraRatFuncMeromorphicFunctionX1 M
  let _ : Algebra (RiemannSurface.MeromorphicFunction (X1 M))
      (RiemannSurface.MeromorphicFunction (X1Cor M n)) :=
    (corComapLeft M n).toRingHom.toAlgebra
  let _ : Algebra (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1Cor M n)) :=
    (ratFuncHomX1Cor M n).toRingHom.toAlgebra
  let _ : IsScalarTower (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1 M))
      (RiemannSurface.MeromorphicFunction (X1Cor M n)) :=
    IsScalarTower.of_algebraMap_eq' (congrArg AlgHom.toRingHom (ratFuncHomX1Cor_eq_comp M n))
  have hfin : Module.finrank (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1Cor M n)) =
      RiemannSurface.degree (jX1Cor M n) := finrank_ratFunc_meromorphicFunction_X1Cor hM n
  have hpos : 0 < RiemannSurface.degree (jX1Cor M n) := RiemannSurface.degree_pos (jX1Cor M n)
  have _ : FiniteDimensional (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1Cor M n)) :=
    Module.finite_of_finrank_pos (hfin ▸ hpos)
  exact Module.Finite.of_restrictScalars_finite (RatFunc ℂ) _ _

/-- `ℳ(X_Δ)` is finite-dimensional over `ℳ(X₁(M))` via `corComapRight M n`. -/
theorem finiteDimensional_corComapRight {M : ℕ} (hM : 5 ≤ M) (n : ℕ) [NeZero n] :
    have _ : NeZero M := ⟨by omega⟩
    let _ : Algebra (RiemannSurface.MeromorphicFunction (X1 M))
        (RiemannSurface.MeromorphicFunction (X1Cor M n)) :=
      (corComapRight M n).toRingHom.toAlgebra
    FiniteDimensional (RiemannSurface.MeromorphicFunction (X1 M))
      (RiemannSurface.MeromorphicFunction (X1Cor M n)) := by
  have _ : NeZero M := ⟨by omega⟩
  let _ : Algebra (RiemannSurface.MeromorphicFunction (X1 M))
      (RiemannSurface.MeromorphicFunction (X1Cor M n)) :=
    (corComapRight M n).toRingHom.toAlgebra
  let _ : IsScalarTower ℂ (RiemannSurface.MeromorphicFunction (X1 M))
      (RiemannSurface.MeromorphicFunction (X1Cor M n)) :=
    IsScalarTower.of_algebraMap_eq' (corComapRight M n).comp_algebraMap.symm
  let _ := ratFuncAlgebraOfTranscendental (transcendental_jFuncX1 M)
  let _ := isScalarTower_ratFuncAlgebraOfTranscendental (transcendental_jFuncX1 M)
  have htr : Transcendental ℂ (corComapRight M n (jFuncX1 M)) :=
    (transcendental_algebraMap_iff (corComapRight M n).injective).mpr (transcendental_jFuncX1 M)
  let _ := ratFuncAlgebraOfTranscendental htr
  let _ := isScalarTower_ratFuncAlgebraOfTranscendental htr
  let _ := isScalarTower_ratFuncAlgebraOfTranscendental_algebraMap
    (F' := RiemannSurface.MeromorphicFunction (X1Cor M n)) (transcendental_jFuncX1 M)
  have _ : FiniteDimensional (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1Cor M n)) :=
    isFunctionField_iff_functionField.mp (isFunctionField_X1Cor hM n)
  exact Module.Finite.of_restrictScalars_finite (RatFunc ℂ) _ _

end HeckeCorrespondence

end PaperLib.GaloisRepresentation.ModularNewform.ModularDifferential
