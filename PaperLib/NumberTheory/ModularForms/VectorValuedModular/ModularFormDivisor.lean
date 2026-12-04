/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.VectorValuedModular.FunctionFieldBridge
public import PaperLib.NumberTheory.ModularForms.VectorValuedModular.GammaThree
public import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule
public import TauCeti.AlgebraicGeometry.WeilDivisor.Basic
public import TauCeti.FieldTheory.FunctionField.Divisor.Basic
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic
public import TauCeti.NumberTheory.ModularForms.Order.AtCusp
public import TauCeti.NumberTheory.ModularForms.Order.OfVanishing
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.NumberTheory.ModularForms.Discriminant
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Meromorphic
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Order
import TauCeti.FieldTheory.FunctionField.Divisor.Principal

/-!
# Divisors of Modular Forms, Algebraic Valence Formula, and Riemann–Roch Spaces

For every finite-index subgroup `Γ ≤ CongruenceSubgroup.Gamma 3`, weight `k ≥ 0`, and nonzero
reference modular form `e ∈ M_k(Γ)`, this module constructs:
1. The meromorphic quotient `quotMeromorphic hΓ f e` on `X(Γ)` with exact interior and cusp orders.
2. The effective Weil divisor `divisorOfModularForm hΓ hk e he` and cusp divisor `cuspDivisor Γ`.
3. The algebraic valence formula `twelve_mul_degree_divisorOfModularForm`:
   `12 * deg(D_e) = k * Γ.withCenter.index`, proved via `e ^ 12 / Δ ^ k` and
   `Divisor.degree_principal`.
4. Explicit `ℂ`-linear equivalences `modularFormEquivRiemannRochSpace` identifying `M_k(Γ)` with
   `L(D_e)` and `cuspFormEquivRiemannRochSpace` identifying `S_k(Γ)` with `L(D_e - cuspDivisor Γ)`.
-/

public noncomputable section

open scoped MatrixGroups ModularForm Topology Manifold Real
open Matrix Matrix.SpecialLinearGroup Matrix.ProjectiveSpecialLinearGroup OnePoint UpperHalfPlane
open Filter Set Subgroup Subgroup.CompactifiedQuotient
open TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface TauCeti.Fuchsian
open TauCeti.Subgroup.CuspDatum

open ModularForm

namespace PaperLib.VectorValuedModular

private instance compactSpace_compactifiedQuotient_div
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] :
    CompactSpace (Γ.map sl2zToPSL2R).CompactifiedQuotient :=
  Γ.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

private instance fintype_cuspOrbit (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] :
    Fintype (Γ.map sl2zToPSL2R).CuspOrbit :=
  Fintype.ofFinite _

private lemma ofCusp_injective_div {Γ : Subgroup PSL(2, ℝ)} :
    Function.Injective (ofCusp (Γ := Γ)) :=
  fun _ _ h ↦ by cases h; rfl

private lemma ofQuotient_ne_ofCusp_div {Γ : Subgroup PSL(2, ℝ)}
    {p : MulAction.orbitRel.Quotient Γ ℍ} {C : Γ.CuspOrbit} :
    (ofQuotient (Γ := Γ) p : Γ.CompactifiedQuotient) ≠ ofCusp C :=
  fun h ↦ by cases h

/-! ### 1. Quotient Meromorphic Functions `f / e` and Exact Orders -/

private lemma cuspExtension_div_eventuallyEq {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    {k : ℤ} (f e : ModularForm (Γ.map (mapGL ℝ)) k)
    (g : SL(2, ℤ)) (D : (Γ.map sl2zToPSL2R).CuspDatum)
    (hDscal : D.scaling = (sl2zToPSL2R g)⁻¹)
    (hDw : D.width = (cuspWidth Γ (Γ.cuspOrbitOfSL2Z g) : ℝ)) :
    cuspExtension D (fun z : ℍ ↦ f z / e z) =ᶠ[𝓝[≠] 0]
      fun q ↦
        UpperHalfPlane.cuspFunction (cuspWidth Γ (Γ.cuspOrbitOfSL2Z g) : ℝ)
            ((f : ℍ → ℂ) ∣[k] g) q /
          UpperHalfPlane.cuspFunction (cuspWidth Γ (Γ.cuspOrbitOfSL2Z g) : ℝ)
            ((e : ℍ → ℂ) ∣[k] g) q := by
  filter_upwards [self_mem_nhdsWithin] with q hq0
  have hscal : ∀ z : ℍ, D.scaling⁻¹ • z = g • z := fun z ↦ by
    rw [hDscal, inv_inv, UpperHalfPlane.sl2zToPSL2R_smul]
  have hrat : ∀ z : ℍ, f (g • z) / e (g • z) =
      ((f : ℍ → ℂ) ∣[k] g) z / ((e : ℍ → ℂ) ∣[k] g) z := fun z ↦ by
    simp only [ModularForm.SL_slash_apply]
    have hden : (UpperHalfPlane.denom g z) ^ (-k) ≠ 0 :=
      zpow_ne_zero _ (UpperHalfPlane.denom_ne_zero g z)
    rw [mul_div_mul_right _ _ hden]
  rw [cuspExtension_def, UpperHalfPlane.cuspFunction, UpperHalfPlane.cuspFunction,
    UpperHalfPlane.cuspFunction, Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hq0,
    Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hq0,
    Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hq0]
  simp only [Function.comp_apply, hDw, hscal, hrat]

private lemma meromorphicAt_ratio_on_H {Γ : Subgroup SL(2, ℤ)} {k : ℤ}
    (f e : ModularForm (Γ.map (mapGL ℝ)) k) (z : ℍ) :
    RiemannSurface.MeromorphicAt (fun w : ℍ ↦ f w / e w) z := by
  change RiemannSurface.MeromorphicAt ((fun w : ℍ ↦ f w) * (fun w : ℍ ↦ e w)⁻¹) z
  exact (meromorphicAt_of_eventually_mdifferentiableAt (.of_forall f.holo')).mul
    (meromorphicAt_of_eventually_mdifferentiableAt (.of_forall e.holo')).inv

private lemma ratio_invariant {Γ : Subgroup SL(2, ℤ)} {k : ℤ}
    (f e : ModularForm (Γ.map (mapGL ℝ)) k) (γ : Γ.map sl2zToPSL2R) (z : ℍ) :
    f (γ • z) / e (γ • z) = f z / e z := by
  rcases γ.2 with ⟨g, hg, hg_eq⟩
  have hsmul : (γ : PSL(2, ℝ)) • z = g • z := by
    rw [← hg_eq, UpperHalfPlane.sl2zToPSL2R_smul]
  have hf := congrFun (f.slash_action_eq' (mapGL ℝ g) ⟨g, hg, rfl⟩) z
  have he := congrFun (e.slash_action_eq' (mapGL ℝ g) ⟨g, hg, rfl⟩) z
  have hf' : f (g • z) * (UpperHalfPlane.denom g z) ^ (-k) = f z := by
    change ((f : ℍ → ℂ) ∣[k] g) z = f z at hf
    rwa [ModularForm.SL_slash_apply] at hf
  have he' : e (g • z) * (UpperHalfPlane.denom g z) ^ (-k) = e z := by
    change ((e : ℍ → ℂ) ∣[k] g) z = e z at he
    rwa [ModularForm.SL_slash_apply] at he
  have hden : (UpperHalfPlane.denom g z) ^ (-k) ≠ 0 :=
    zpow_ne_zero _ (UpperHalfPlane.denom_ne_zero g z)
  change f ((γ : PSL(2, ℝ)) • z) / e ((γ : PSL(2, ℝ)) • z) = f z / e z
  rw [hsmul, ← hf', ← he', mul_div_mul_right _ _ hden]

private lemma exists_descended_ratio {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) {k : ℤ}
    (f e : ModularForm (Γ.map (mapGL ℝ)) k) :
    ∃ F : (Γ.map sl2zToPSL2R).CompactifiedQuotient → ℂ,
      (∀ x, RiemannSurface.MeromorphicAt F x) ∧
      ∀ z : ℍ, F (ofQuotient (Quotient.mk _ z)) = f z / e z := by
  let h : ℍ → ℂ := fun z ↦ f z / e z
  obtain ⟨descended, ⟨_, hpull⟩, _⟩ :=
    (Γ.map sl2zToPSL2R).existsUnique_meromorphicAt_quotientMk h
      (ratio_invariant f e) (meromorphicAt_ratio_on_H f e)
  let F : (Γ.map sl2zToPSL2R).CompactifiedQuotient → ℂ :=
    fun x ↦ Sum.elim descended 0 (equivSum (Γ.map sl2zToPSL2R) x)
  have hF : ∀ z : ℍ, F (ofQuotient (Quotient.mk _ z)) = h z := fun z ↦ by
    simpa only [F, equivSum_ofQuotient, Sum.elim_inl, Function.comp_apply] using congrFun hpull z
  refine ⟨F, fun x ↦ ?_, hF⟩
  cases x with
  | ofQuotient p =>
    induction p using Quotient.inductionOn with
    | h z =>
      have hcomp : F ∘ ofQuotient ∘ Quotient.mk _ = h := funext hF
      rw [meromorphicAt_ofQuotient_mk_iff, hcomp]
      exact meromorphicAt_ratio_on_H f e z
  | ofCusp C =>
    obtain ⟨g, rfl⟩ := Γ.cuspOrbitOfSL2Z_surjective C
    obtain ⟨D, -, hDscal, hDorb, hDw, -⟩ := exists_cuspDatum_of_sl2z hΓ g
    rw [← hDorb, meromorphicAt_ofCusp_iff D hF]
    have hcongr := cuspExtension_div_eventuallyEq f e g D hDscal hDw
    exact (_root_.MeromorphicAt.meromorphicAt_congr hcongr.symm).mp
      ((analyticAt_cuspFunction_slash hΓ f g).meromorphicAt.div
        (analyticAt_cuspFunction_slash hΓ e g).meromorphicAt)

/-- The meromorphic function on `X(Γ)` obtained by descending the ratio `f / e` of two modular
forms of the same weight `k` on `Γ ≤ Γ(3)`. -/
def quotMeromorphic {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) {k : ℤ}
    (f e : ModularForm (Γ.map (mapGL ℝ)) k) :
    MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient :=
  MeromorphicFunction.ofMeromorphic (Classical.choose_spec (exists_descended_ratio hΓ f e)).1

private lemma meromorphicOrderAt_upperHalfPlane_eq_orderOfVanishingAt
    {f : ℍ → ℂ} (hf_holo : MDiff f) (hf_ne : f ≠ 0) (z : ℍ) :
    RiemannSurface.meromorphicOrderAt f z = (TauCeti.orderOfVanishingAt f z : WithTop ℤ) := by
  have hdiff : DifferentiableOn ℂ (f ∘ ofComplex) upperHalfPlaneSet :=
    UpperHalfPlane.mdifferentiable_iff.mp hf_holo
  have hana : AnalyticAt ℂ (f ∘ ofComplex) (z : ℂ) :=
    (hdiff.analyticOnNhd isOpen_upperHalfPlaneSet) (z : ℂ) z.im_pos
  have hcomp : f ∘ (chartAt ℂ z).symm =ᶠ[𝓝[≠] (z : ℂ)] f ∘ ofComplex := by
    have hnhds : f ∘ (chartAt ℂ z).symm =ᶠ[𝓝 (z : ℂ)] f ∘ ofComplex := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w _
      rfl
    exact hnhds.filter_mono nhdsWithin_le_nhds
  rw [RiemannSurface.meromorphicOrderAt_def]
  have hcz : chartAt ℂ z z = (z : ℂ) := rfl
  rw [hcz, _root_.meromorphicOrderAt_congr hcomp]
  have hne_top : analyticOrderAt (f ∘ ofComplex) (z : ℂ) ≠ ⊤ := by
    intro htop
    have hev := (analyticOrderAt_eq_top (f := f ∘ ofComplex) (z₀ := (z : ℂ))).mp htop
    have hEq :=
      (hdiff.analyticOnNhd isOpen_upperHalfPlaneSet).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (Convex.isPreconnected (convex_halfSpace_im_gt 0)) z.im_pos hev
    apply hf_ne
    funext w
    have := hEq w.im_pos
    simpa [Function.comp_apply, ofComplex_apply_of_im_pos w.im_pos] using this
  rw [hana.meromorphicOrderAt_eq, TauCeti.orderOfVanishingAt_def]
  cases hord : analyticOrderAt (f ∘ ofComplex) (z : ℂ) with
  | top => exact (hne_top hord).elim
  | coe n =>
    rw [hana.meromorphicOrderAt_eq, hord]
    rfl

/-- Exact interior order of `quotMeromorphic hΓ f e` at `ofQuotient ⟦z⟧` when `f ≠ 0` and
`e ≠ 0`. -/
theorem order_quotMeromorphic_ofQuotient {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) {k : ℤ}
    {f e : ModularForm (Γ.map (mapGL ℝ)) k} (hf : f ≠ 0) (he : e ≠ 0) (z : ℍ) :
    MeromorphicFunction.order (ofQuotient (Quotient.mk _ z)) (quotMeromorphic hΓ f e) =
      ((TauCeti.orderOfVanishingAt (f : ℍ → ℂ) z -
        TauCeti.orderOfVanishingAt (e : ℍ → ℂ) z : ℤ) : WithTop ℤ) := by
  set F := Classical.choose (exists_descended_ratio hΓ f e)
  have hspec := Classical.choose_spec (exists_descended_ratio hΓ f e)
  rw [quotMeromorphic, MeromorphicFunction.order_apply,
    RiemannSurface.meromorphicOrderAt_congr
      (MeromorphicFunction.finitePart_ofMeromorphic_eventuallyEq hspec.1 _)]
  have h1 := Subgroup.CompactifiedQuotient.meromorphicOrderAt_comp_ofQuotient_mk F z
  rw [natCard_stabilizer_map_sl2zToPSL2R_eq_one hΓ z, Nat.cast_one, one_mul] at h1
  rw [← h1]
  have hpull : F ∘ ofQuotient ∘ Quotient.mk (MulAction.orbitRel (Γ.map sl2zToPSL2R) ℍ) =
      fun w : ℍ ↦ f w / e w := funext hspec.2
  rw [hpull]
  have hf_holo : MDiff (f : ℍ → ℂ) := f.holo'
  have he_holo : MDiff (e : ℍ → ℂ) := e.holo'
  have hdiv : RiemannSurface.meromorphicOrderAt (fun w : ℍ ↦ f w / e w) z =
      RiemannSurface.meromorphicOrderAt (f : ℍ → ℂ) z -
        RiemannSurface.meromorphicOrderAt (e : ℍ → ℂ) z := by
    rw [RiemannSurface.meromorphicOrderAt_def, RiemannSurface.meromorphicOrderAt_def,
      RiemannSurface.meromorphicOrderAt_def]
    have hf_m : _root_.MeromorphicAt ((f : ℍ → ℂ) ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) :=
      (RiemannSurface.meromorphicAt_def (f := (f : ℍ → ℂ)) (x := z)).mp
        (meromorphicAt_of_eventually_mdifferentiableAt (.of_forall hf_holo))
    have he_m : _root_.MeromorphicAt ((e : ℍ → ℂ) ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) :=
      (RiemannSurface.meromorphicAt_def (f := (e : ℍ → ℂ)) (x := z)).mp
        (meromorphicAt_of_eventually_mdifferentiableAt (.of_forall he_holo))
    exact meromorphicOrderAt_div hf_m he_m
  rw [hdiv, meromorphicOrderAt_upperHalfPlane_eq_orderOfVanishingAt hf_holo
      (fun h ↦ hf (DFunLike.ext' h)) z,
    meromorphicOrderAt_upperHalfPlane_eq_orderOfVanishingAt he_holo
      (fun h ↦ he (DFunLike.ext' h)) z]
  rfl

/-- Exact cusp order of `quotMeromorphic hΓ f e` at `ofCusp (Γ.cuspOrbitOfSL2Z g)` when `f ≠ 0`
and `e ≠ 0`. -/
theorem order_quotMeromorphic_ofCusp {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) {k : ℤ}
    {f e : ModularForm (Γ.map (mapGL ℝ)) k} (hf : f ≠ 0) (he : e ≠ 0) (g : SL(2, ℤ)) :
    MeromorphicFunction.order (ofCusp (Γ.cuspOrbitOfSL2Z g)) (quotMeromorphic hΓ f e) =
      (((TauCeti.qExpansionOrderAtCusp (cuspWidth Γ (Γ.cuspOrbitOfSL2Z g) : ℝ)
            ((f : ℍ → ℂ) ∣[k] g) : ℤ) -
          (TauCeti.qExpansionOrderAtCusp (cuspWidth Γ (Γ.cuspOrbitOfSL2Z g) : ℝ)
            ((e : ℍ → ℂ) ∣[k] g) : ℤ) : ℤ) : WithTop ℤ) := by
  set F := Classical.choose (exists_descended_ratio hΓ f e)
  have hspec := Classical.choose_spec (exists_descended_ratio hΓ f e)
  obtain ⟨D, -, hDscal, hDorb, hDw, -⟩ := exists_cuspDatum_of_sl2z hΓ g
  rw [quotMeromorphic, MeromorphicFunction.order_apply,
    RiemannSurface.meromorphicOrderAt_congr
      (MeromorphicFunction.finitePart_ofMeromorphic_eventuallyEq hspec.1 _),
    ← hDorb, Subgroup.CompactifiedQuotient.meromorphicOrderAt_ofCusp D hspec.2,
    _root_.meromorphicOrderAt_congr (cuspExtension_div_eventuallyEq f e g D hDscal hDw)]
  have hfa := analyticAt_cuspFunction_slash hΓ f g
  have hea := analyticAt_cuspFunction_slash hΓ e g
  have hdiv : _root_.meromorphicOrderAt (fun q ↦
      UpperHalfPlane.cuspFunction (cuspWidth Γ (Γ.cuspOrbitOfSL2Z g) : ℝ)
          ((f : ℍ → ℂ) ∣[k] g) q /
        UpperHalfPlane.cuspFunction (cuspWidth Γ (Γ.cuspOrbitOfSL2Z g) : ℝ)
          ((e : ℍ → ℂ) ∣[k] g) q) 0 =
      _root_.meromorphicOrderAt (UpperHalfPlane.cuspFunction
          (cuspWidth Γ (Γ.cuspOrbitOfSL2Z g) : ℝ) ((f : ℍ → ℂ) ∣[k] g)) 0 -
        _root_.meromorphicOrderAt (UpperHalfPlane.cuspFunction
          (cuspWidth Γ (Γ.cuspOrbitOfSL2Z g) : ℝ) ((e : ℍ → ℂ) ∣[k] g)) 0 :=
    meromorphicOrderAt_div hfa.meromorphicAt hea.meromorphicAt
  rw [hdiv, hfa.meromorphicOrderAt_eq, hea.meromorphicOrderAt_eq]
  have hf_nt := analyticOrderAt_cuspFunction_slash_ne_top hΓ hf g
  have he_nt := analyticOrderAt_cuspFunction_slash_ne_top hΓ he g
  rw [hDorb, TauCeti.qExpansionOrderAtCusp_eq_analyticOrderAt hfa,
    TauCeti.qExpansionOrderAtCusp_eq_analyticOrderAt hea]
  cases hfo : analyticOrderAt (UpperHalfPlane.cuspFunction
      (cuspWidth Γ (Γ.cuspOrbitOfSL2Z g) : ℝ) ((f : ℍ → ℂ) ∣[k] g)) 0 with
  | top => exact (hf_nt hfo).elim
  | coe nf =>
    cases heo : analyticOrderAt (UpperHalfPlane.cuspFunction
        (cuspWidth Γ (Γ.cuspOrbitOfSL2Z g) : ℝ) ((e : ℍ → ℂ) ∣[k] g)) 0 with
    | top => exact (he_nt heo).elim
    | coe ne =>
      simp [ENat.toNat_natCast]

/-- `quotMeromorphic` agrees with `f / e` at interior points where `e z ≠ 0`. -/
theorem quotMeromorphic_ofQuotient_of_ne_zero {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) {k : ℤ}
    (f e : ModularForm (Γ.map (mapGL ℝ)) k) {z : ℍ} (hez : e z ≠ 0) :
    quotMeromorphic hΓ f e (ofQuotient (Quotient.mk _ z)) = ((f z / e z : ℂ) : OnePoint ℂ) := by
  set F := Classical.choose (exists_descended_ratio hΓ f e)
  have hspec := Classical.choose_spec (exists_descended_ratio hΓ f e)
  have hF_eq : ∀ w : ℍ, F (ofQuotient (Quotient.mk _ w)) = f w / e w := hspec.2
  have hcont : ContinuousAt F (ofQuotient (Quotient.mk _ z)) := by
    have hcont_H : ContinuousAt (fun w : ℍ ↦ f w / e w) z :=
      ((f.holo' z).div (e.holo' z) hez).continuousAt
    have hopen_proj :
        IsOpenMap (ofQuotient ∘ Quotient.mk (MulAction.orbitRel (Γ.map sl2zToPSL2R) ℍ)) :=
      isOpenMap_ofQuotient.comp MulAction.isOpenQuotientMap_quotientMk.isOpenMap
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hpre : ∀ᶠ w in 𝓝 z, dist (F (ofQuotient (Quotient.mk _ w))) (f z / e z) < ε := by
      have h1 := Metric.tendsto_nhds.mp hcont_H ε hε
      filter_upwards [h1] with w hw
      rw [hF_eq w]
      exact hw
    obtain ⟨U, hU_sub, hU_open, hzU⟩ := eventually_nhds_iff.mp hpre
    have hmem : (ofQuotient ∘ Quotient.mk _) '' U ∈ 𝓝 (ofQuotient (Quotient.mk _ z)) :=
      (hopen_proj U hU_open).mem_nhds ⟨z, hzU, rfl⟩
    filter_upwards [hmem] with x hx
    rcases hx with ⟨w, hw, rfl⟩
    rw [hF_eq z]
    exact hU_sub w hw
  rw [quotMeromorphic, MeromorphicFunction.ofMeromorphic_apply_of_continuousAt hspec.1 hcont]
  exact congrArg ((↑) : ℂ → OnePoint ℂ) (hF_eq z)

private lemma dense_setOf_ne_zero {Γ : Subgroup SL(2, ℤ)} {k : ℤ}
    {e : ModularForm (Γ.map (mapGL ℝ)) k} (he : e ≠ 0) :
    Dense {z : ℍ | e z ≠ 0} := by
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro z
  by_contra hnot
  have hU : {w : ℍ | e w ≠ 0}ᶜ ∈ 𝓝 z :=
    Filter.mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hnot)
      (compl_subset_compl.mpr subset_closure)
  have hzero : (e : ℍ → ℂ) =ᶠ[𝓝 z] 0 := by
    filter_upwards [hU] with w hw
    simpa using hw
  have hdiff := UpperHalfPlane.mdifferentiable_iff.mp e.holo'
  have hana := hdiff.analyticOnNhd isOpen_upperHalfPlaneSet
  have hevC : ((e : ℍ → ℂ) ∘ ofComplex) =ᶠ[𝓝 (z : ℂ)] 0 := by
    obtain ⟨V, hVsub, hVopen, hzV⟩ := eventually_nhds_iff.mp hzero
    have hV_im : ((↑) : ℍ → ℂ) '' V ∈ 𝓝 (z : ℂ) :=
      (UpperHalfPlane.isOpenEmbedding_coe.isOpenMap V hVopen).mem_nhds ⟨z, hzV, rfl⟩
    filter_upwards [hV_im] with w hw
    rcases hw with ⟨u, huV, rfl⟩
    have hu_eq : ofComplex (u : ℂ) = u := ofComplex_apply_of_im_pos u.im_pos
    simpa [Function.comp_apply, hu_eq] using hVsub u huV
  have hEq := hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (Convex.isPreconnected (convex_halfSpace_im_gt 0)) z.im_pos hevC
  apply he
  ext w
  simpa [Function.comp_apply, ofComplex_apply_of_im_pos w.im_pos] using hEq w.im_pos

private lemma eq_of_quotMeromorphic_eq_ofQuotient {Γ : Subgroup SL(2, ℤ)}
    {k : ℤ} {e : ModularForm (Γ.map (mapGL ℝ)) k} (he : e ≠ 0)
    {φ ψ : MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient}
    (h : ∀ z : ℍ, e z ≠ 0 → φ (ofQuotient (Quotient.mk _ z)) = ψ (ofQuotient (Quotient.mk _ z))) :
    φ = ψ := by
  have hdense_X : Dense ((ofQuotient ∘ Quotient.mk (MulAction.orbitRel (Γ.map sl2zToPSL2R) ℍ)) ''
      {z : ℍ | e z ≠ 0}) := by
    have h1 : DenseRange (ofQuotient (Γ := Γ.map sl2zToPSL2R)) :=
      dense_range_ofQuotient (Γ := Γ.map sl2zToPSL2R)
    have hsurj : Function.Surjective (Quotient.mk (MulAction.orbitRel (Γ.map sl2zToPSL2R) ℍ)) :=
      Quotient.mk_surjective
    have hdense_q : Dense (Quotient.mk (MulAction.orbitRel (Γ.map sl2zToPSL2R) ℍ) ''
        {z : ℍ | e z ≠ 0}) :=
      hsurj.denseRange.dense_image continuous_quotient_mk' (dense_setOf_ne_zero he)
    have hEq_im : (ofQuotient ∘ Quotient.mk (MulAction.orbitRel (Γ.map sl2zToPSL2R) ℍ)) ''
        {z : ℍ | e z ≠ 0} = ofQuotient '' (Quotient.mk _ '' {z : ℍ | e z ≠ 0}) :=
      Set.image_comp _ _ _
    rw [hEq_im]
    exact h1.dense_image continuous_ofQuotient hdense_q
  apply MeromorphicFunction.ext
  have hEqOn : Set.EqOn φ ψ ((ofQuotient ∘ Quotient.mk _) '' {z : ℍ | e z ≠ 0}) := by
    rintro _ ⟨z, hz, rfl⟩
    exact h z hz
  exact congrFun (Continuous.ext_on hdense_X φ.continuous ψ.continuous hEqOn)

theorem quotMeromorphic_zero {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) {k : ℤ}
    {e : ModularForm (Γ.map (mapGL ℝ)) k} (he : e ≠ 0) :
    quotMeromorphic hΓ 0 e = 0 := by
  apply eq_of_quotMeromorphic_eq_ofQuotient he
  intro z hez
  rw [quotMeromorphic_ofQuotient_of_ne_zero hΓ 0 e hez, MeromorphicFunction.coe_zero]
  simp

theorem quotMeromorphic_add {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) {k : ℤ}
    (f₁ f₂ : ModularForm (Γ.map (mapGL ℝ)) k)
    {e : ModularForm (Γ.map (mapGL ℝ)) k} (he : e ≠ 0) :
    quotMeromorphic hΓ (f₁ + f₂) e = quotMeromorphic hΓ f₁ e + quotMeromorphic hΓ f₂ e := by
  apply eq_of_quotMeromorphic_eq_ofQuotient he
  intro z hez
  rw [quotMeromorphic_ofQuotient_of_ne_zero hΓ (f₁ + f₂) e hez,
    MeromorphicFunction.add_apply_of_eq_coe
      (quotMeromorphic_ofQuotient_of_ne_zero hΓ f₁ e hez)
      (quotMeromorphic_ofQuotient_of_ne_zero hΓ f₂ e hez)]
  simp [add_div]

theorem quotMeromorphic_smul {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) {k : ℤ}
    (c : ℂ) (f : ModularForm (Γ.map (mapGL ℝ)) k)
    {e : ModularForm (Γ.map (mapGL ℝ)) k} (he : e ≠ 0) :
    quotMeromorphic hΓ (c • f) e = c • quotMeromorphic hΓ f e := by
  apply eq_of_quotMeromorphic_eq_ofQuotient he
  intro z hez
  have hc : (algebraMap ℂ (MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient) c)
      (ofQuotient (Quotient.mk _ z)) = (c : OnePoint ℂ) := by
    simp [MeromorphicFunction.coe_algebraMap]
  rw [quotMeromorphic_ofQuotient_of_ne_zero hΓ (c • f) e hez, Algebra.smul_def,
    MeromorphicFunction.mul_apply_of_eq_coe hc (quotMeromorphic_ofQuotient_of_ne_zero hΓ f e hez)]
  exact congrArg (fun x : ℂ ↦ (x : OnePoint ℂ)) (by
    change (c * f z) / e z = c * (f z / e z)
    rw [mul_div_assoc])

theorem quotMeromorphic_eq_zero_iff {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) {k : ℤ}
    {f e : ModularForm (Γ.map (mapGL ℝ)) k} (he : e ≠ 0) :
    quotMeromorphic hΓ f e = 0 ↔ f = 0 := by
  constructor
  · intro h0
    by_contra hf
    obtain ⟨z, hfz⟩ : ∃ z : ℍ, f z ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hf (DFunLike.ext _ _ hall)
    have hord := order_quotMeromorphic_ofQuotient hΓ hf he z
    rw [h0, AddValuation.map_zero] at hord
    exact WithTop.top_ne_coe hord
  · rintro rfl; exact quotMeromorphic_zero hΓ he

/-! ### 2. Divisor of a Modular Form and Algebraic Valence Formula -/

/-- The cusp divisor `C_Γ = ∑_{C cusp} [P_C]` on `M(X(Γ))`. -/
def cuspDivisor (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] :
    Divisor ℂ (MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient) :=
  ∑ C : (Γ.map sl2zToPSL2R).CuspOrbit, WeilDivisor.ofPoint (pointPlaceEquiv Γ (ofCusp C))

theorem coeff_cuspDivisor_ofQuotient (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (p : MulAction.orbitRel.Quotient (Γ.map sl2zToPSL2R) ℍ) :
    (cuspDivisor Γ).coeff (pointPlaceEquiv Γ (ofQuotient p)) = 0 := by
  change (Finsupp.applyAddHom (pointPlaceEquiv Γ (ofQuotient p)))
    (∑ C : (Γ.map sl2zToPSL2R).CuspOrbit,
      WeilDivisor.ofPoint (pointPlaceEquiv Γ (ofCusp C))) = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun C _ ↦ ?_
  apply WeilDivisor.coeff_ofPoint_of_ne
  intro h
  exact ofQuotient_ne_ofCusp_div ((pointPlaceEquiv Γ).injective h)

theorem coeff_cuspDivisor_ofCusp (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (C : (Γ.map sl2zToPSL2R).CuspOrbit) :
    (cuspDivisor Γ).coeff (pointPlaceEquiv Γ (ofCusp C)) = 1 := by
  change (Finsupp.applyAddHom (pointPlaceEquiv Γ (ofCusp C)))
    (∑ C' : (Γ.map sl2zToPSL2R).CuspOrbit,
      WeilDivisor.ofPoint (pointPlaceEquiv Γ (ofCusp C'))) = 1
  rw [map_sum, Finset.sum_eq_single C]
  · exact WeilDivisor.coeff_ofPoint_self _
  · intro C' _ hne
    apply WeilDivisor.coeff_ofPoint_of_ne
    intro h
    exact hne (ofCusp_injective_div ((pointPlaceEquiv Γ).injective h.symm))
  · intro h; exact (h (Finset.mem_univ C)).elim

/-- Restriction of the modular discriminant `Δ` to `Γ.map (mapGL ℝ)`. -/
private def discriminantOn (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] :
    ModularForm (Γ.map (mapGL ℝ)) 12 :=
  modularFormRestrict (le_top : Γ ≤ ⊤)
    { toFun := ModularForm.discriminant
      slash_action_eq' := fun γ hγ ↦ by
        rcases hγ with ⟨g, -, rfl⟩
        exact CuspForm.discriminant.slash_action_eq' (mapGL ℝ g) ⟨g, rfl⟩
      holo' := CuspForm.discriminant.holo'
      bdd_at_cusps' := fun {c} hc ↦ by
        have hSL : IsCusp c 𝒮ℒ :=
          (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z
            ((⊤ : Subgroup SL(2, ℤ)).map (mapGL ℝ))).mp hc
        exact fun g hg ↦ (CuspForm.discriminant.zero_at_cusps' hSL g hg).isBoundedAtImInfty }

private lemma discriminantOn_apply (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (z : ℍ) :
    discriminantOn Γ z = ModularForm.discriminant z := rfl

private lemma discriminantOn_ne_zero (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] :
    discriminantOn Γ ≠ 0 := by
  intro h0
  have hI : discriminantOn Γ ⟨Complex.I, by simp⟩ = 0 := by
    rw [h0]; rfl
  rw [discriminantOn_apply] at hI
  exact ModularForm.discriminant_ne_zero ⟨Complex.I, by simp⟩ hI

private lemma qExpansionOrderAtCusp_discriminant (w : ℕ) :
    TauCeti.qExpansionOrderAtCusp (w : ℝ) ModularForm.discriminant = w := by
  have hper1 : Function.Periodic (ModularForm.discriminant ∘ ofComplex) (1 : ℝ) := by
    have hT := ModularForm.discriminant_T_invariant
    intro z
    by_cases hz : 0 < z.im
    · have hzw : 0 < (z + 1).im := by simp [hz]
      have hev := congrFun hT ⟨z, hz⟩
      have hdenT : UpperHalfPlane.denom ModularGroup.T (⟨z, hz⟩ : ℍ) = 1 := by
        rw [UpperHalfPlane.denom]
        change (((ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ℂ) * z +
          (((ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ℂ) = 1
        simp [ModularGroup.coe_T]
      rw [ModularForm.SL_slash_apply, UpperHalfPlane.modular_T_smul,
        hdenT, _root_.one_zpow, mul_one] at hev
      have hvadd : (1 : ℝ) +ᵥ (⟨z, hz⟩ : ℍ) = ⟨z + 1, hzw⟩ := by
        apply UpperHalfPlane.ext
        simp [UpperHalfPlane.coe_vadd, add_comm]
      rw [hvadd] at hev
      change ModularForm.discriminant (ofComplex (z + 1)) =
        ModularForm.discriminant (ofComplex z)
      rw [ofComplex_apply_of_im_pos hzw, ofComplex_apply_of_im_pos hz]
      exact hev
    · have hzw : ¬ 0 < (z + 1).im := by simpa using hz
      change ModularForm.discriminant (ofComplex (z + 1)) =
        ModularForm.discriminant (ofComplex z)
      rw [ofComplex_apply_of_im_nonpos (le_of_not_gt hzw),
        ofComplex_apply_of_im_nonpos (le_of_not_gt hz)]
  have h1 : TauCeti.qExpansionOrderAtCusp 1 ModularForm.discriminant = 1 := by
    have hana : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 ModularForm.discriminant) 0 :=
      UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hper1
        CuspForm.discriminant.holo'
        ModularForm.discriminant_isZeroAtImInfty.isBoundedAtImInfty
    rw [TauCeti.qExpansionOrderAtCusp_eq_analyticOrderAt hana]
    have h0 : UpperHalfPlane.cuspFunction 1 ModularForm.discriminant 0 = 0 :=
      ModularForm.discriminant_isZeroAtImInfty.cuspFunction_apply_zero one_pos
    have hd1 : deriv (UpperHalfPlane.cuspFunction 1 ModularForm.discriminant) 0 = 1 := by
      have hq := ModularForm.discriminant_qExpansion_coeff_one
      simpa [UpperHalfPlane.qExpansion_coeff] using hq
    have hord : analyticOrderAt (UpperHalfPlane.cuspFunction 1 ModularForm.discriminant) 0 = 1 :=
      hana.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h0 (by rw [hd1]; exact one_ne_zero)
    simp [hord]
  have hmul := TauCeti.qExpansionOrderAtCusp_nat_mul (m := w) (h := 1)
    (g := ModularForm.discriminant) one_pos hper1
    ModularForm.discriminant_isZeroAtImInfty.isBoundedAtImInfty CuspForm.discriminant.holo'
  simpa [h1] using hmul

/-- For `k ≥ 0` and nonzero `e : ModularForm (Γ.map (mapGL ℝ)) k` (`Γ ≤ Γ(3)`), the meromorphic
function `e ^ 12 / Δ ^ k` on `X(Γ)` is nonzero and encodes `12 * D_e - k * ∑ w_C [C]`. -/
private def twelfthPowerOverDelta {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) {k : ℤ} (hk : 0 ≤ k)
    (e : ModularForm (Γ.map (mapGL ℝ)) k) :
    MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient :=
  have hkeq : (k.toNat : ℤ) * 12 = (12 : ℕ) * k := by omega
  quotMeromorphic hΓ (modularFormPow e 12) (hkeq ▸ modularFormPow (discriminantOn Γ) k.toNat)

private lemma deltaPow_cast_ne_zero (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] {k : ℤ}
    (hkeq : (k.toNat : ℤ) * 12 = (12 : ℕ) * k) :
    (hkeq ▸ modularFormPow (discriminantOn Γ) k.toNat :
      ModularForm (Γ.map (mapGL ℝ)) ((12 : ℕ) * k)) ≠ 0 := by
  have h1 := modularFormPow_ne_zero (discriminantOn_ne_zero Γ) k.toNat
  intro h0; apply h1
  have : ∀ (k' : ℤ) (h : k' = (12 : ℕ) * k) (f : ModularForm (Γ.map (mapGL ℝ)) k'),
      (h ▸ f : ModularForm (Γ.map (mapGL ℝ)) ((12 : ℕ) * k)) = 0 → f = 0 := by
    rintro _ rfl f hf; exact hf
  exact this _ hkeq _ h0

private lemma twelfthPowerOverDelta_ne_zero {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) {k : ℤ} (hk : 0 ≤ k)
    {e : ModularForm (Γ.map (mapGL ℝ)) k} (he : e ≠ 0) :
    twelfthPowerOverDelta hΓ hk e ≠ 0 := by
  have hkeq : (k.toNat : ℤ) * 12 = (12 : ℕ) * k := by omega
  have hΔ_ne := deltaPow_cast_ne_zero Γ hkeq
  rw [twelfthPowerOverDelta, ne_eq, quotMeromorphic_eq_zero_iff hΓ hΔ_ne]
  exact modularFormPow_ne_zero he 12

private lemma ord_twelfthPowerOverDelta_ofQuotient {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) {k : ℤ} (hk : 0 ≤ k)
    {e : ModularForm (Γ.map (mapGL ℝ)) k} (he : e ≠ 0) (z : ℍ) :
    (pointPlaceEquiv Γ (ofQuotient (Quotient.mk _ z))).ord (twelfthPowerOverDelta hΓ hk e) =
      12 * TauCeti.orderOfVanishingAt (e : ℍ → ℂ) z := by
  have hkeq : (k.toNat : ℤ) * 12 = (12 : ℕ) * k := by omega
  have hΔ_ne := deltaPow_cast_ne_zero Γ hkeq
  have hord := pointPlaceEquiv_ord Γ (ofQuotient (Quotient.mk _ z))
    (twelfthPowerOverDelta_ne_zero hΓ hk he)
  rw [twelfthPowerOverDelta, order_quotMeromorphic_ofQuotient hΓ (modularFormPow_ne_zero he 12)
    hΔ_ne z] at hord
  have hint := WithTop.coe_injective hord
  have he12_ord : TauCeti.orderOfVanishingAt ((modularFormPow e 12 : ModularForm _ _) : ℍ → ℂ) z =
      12 * TauCeti.orderOfVanishingAt (e : ℍ → ℂ) z := by
    change TauCeti.orderOfVanishingAt ((e : ℍ → ℂ) ^ 12) z = _
    simpa using TauCeti.orderOfVanishingAt_pow e.holo' 12 z
  have hΔ_ord : TauCeti.orderOfVanishingAt
      ((hkeq ▸ modularFormPow (discriminantOn Γ) k.toNat :
        ModularForm (Γ.map (mapGL ℝ)) ((12 : ℕ) * k)) : ℍ → ℂ) z = 0 := by
    have hcoe : ((hkeq ▸ modularFormPow (discriminantOn Γ) k.toNat :
        ModularForm (Γ.map (mapGL ℝ)) ((12 : ℕ) * k)) : ℍ → ℂ) =
        (ModularForm.discriminant : ℍ → ℂ) ^ k.toNat := by
      have : ∀ (k' : ℤ) (h : k' = (12 : ℕ) * k) (f : ModularForm (Γ.map (mapGL ℝ)) k'),
          ((h ▸ f : ModularForm (Γ.map (mapGL ℝ)) ((12 : ℕ) * k)) : ℍ → ℂ) = (f : ℍ → ℂ) := by
        rintro _ rfl f; rfl
      exact this _ hkeq _
    rw [hcoe]
    have hΔ_holo : MDiff ((ModularForm.discriminant : ℍ → ℂ) ^ k.toNat) :=
      CuspForm.discriminant.holo'.pow k.toNat
    exact (TauCeti.orderOfVanishingAt_eq_zero_iff hΔ_holo
      (fun h ↦ pow_ne_zero k.toNat (ModularForm.discriminant_ne_zero z) (congrFun h z))).mpr
      (pow_ne_zero k.toNat (ModularForm.discriminant_ne_zero z))
  rw [he12_ord, hΔ_ord, sub_zero] at hint
  exact hint

private lemma ord_twelfthPowerOverDelta_ofCusp {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) {k : ℤ} (hk : 0 ≤ k)
    {e : ModularForm (Γ.map (mapGL ℝ)) k} (he : e ≠ 0) (g : SL(2, ℤ)) :
    (pointPlaceEquiv Γ (ofCusp (Γ.cuspOrbitOfSL2Z g))).ord (twelfthPowerOverDelta hΓ hk e) =
      12 * (TauCeti.qExpansionOrderAtCusp (cuspWidth Γ (Γ.cuspOrbitOfSL2Z g) : ℝ)
          ((e : ℍ → ℂ) ∣[k] g) : ℤ) -
        k * (cuspWidth Γ (Γ.cuspOrbitOfSL2Z g) : ℤ) := by
  have hkeq : (k.toNat : ℤ) * 12 = (12 : ℕ) * k := by omega
  have hΔ_ne := deltaPow_cast_ne_zero Γ hkeq
  have hord := pointPlaceEquiv_ord Γ (ofCusp (Γ.cuspOrbitOfSL2Z g))
    (twelfthPowerOverDelta_ne_zero hΓ hk he)
  rw [twelfthPowerOverDelta, order_quotMeromorphic_ofCusp hΓ (modularFormPow_ne_zero he 12)
    hΔ_ne g] at hord
  have hint := WithTop.coe_injective hord
  let w := cuspWidth Γ (Γ.cuspOrbitOfSL2Z g)
  have he12_slash : ((modularFormPow e 12 : ModularForm _ _) : ℍ → ℂ) ∣[((12 : ℕ) * k)] g =
      ((e : ℍ → ℂ) ∣[k] g) ^ 12 := by
    funext τ
    simp only [modularFormPow_apply, ModularForm.SL_slash_apply, Pi.pow_apply]
    have hneg : (UpperHalfPlane.denom g τ) ^ (-((12 : ℕ) * k)) =
        ((UpperHalfPlane.denom g τ) ^ (-k)) ^ 12 := by
      rw [← zpow_natCast, ← _root_.zpow_mul]; congr 1; ring
    rw [hneg, ← mul_pow]
  have he12_ord : TauCeti.qExpansionOrderAtCusp (w : ℝ)
      (((modularFormPow e 12 : ModularForm _ _) : ℍ → ℂ) ∣[((12 : ℕ) * k)] g) =
      12 * TauCeti.qExpansionOrderAtCusp (w : ℝ) ((e : ℍ → ℂ) ∣[k] g) := by
    rw [he12_slash]
    exact TauCeti.qExpansionOrderAtCusp_pow 12 (analyticAt_cuspFunction_slash hΓ e g)
  have hΔ_slash : (((hkeq ▸ modularFormPow (discriminantOn Γ) k.toNat :
        ModularForm (Γ.map (mapGL ℝ)) ((12 : ℕ) * k)) : ℍ → ℂ) ∣[((12 : ℕ) * k)] g) =
      (ModularForm.discriminant : ℍ → ℂ) ^ k.toNat := by
    have hcoe : ((hkeq ▸ modularFormPow (discriminantOn Γ) k.toNat :
        ModularForm (Γ.map (mapGL ℝ)) ((12 : ℕ) * k)) : ℍ → ℂ) =
        fun τ ↦ (ModularForm.discriminant τ) ^ k.toNat := by
      have : ∀ (k' : ℤ) (h : k' = (12 : ℕ) * k) (f : ModularForm (Γ.map (mapGL ℝ)) k'),
          ((h ▸ f : ModularForm (Γ.map (mapGL ℝ)) ((12 : ℕ) * k)) : ℍ → ℂ) = (f : ℍ → ℂ) := by
        rintro _ rfl f; rfl
      exact this _ hkeq _
    funext τ
    rw [hcoe, ModularForm.SL_slash_apply, Pi.pow_apply]
    have hΔg := congrFun (CuspForm.discriminant.slash_action_eq' (mapGL ℝ g) ⟨g, rfl⟩) τ
    have hΔg' : ModularForm.discriminant (g • τ) * (UpperHalfPlane.denom g τ) ^ (-12 : ℤ) =
        ModularForm.discriminant τ := by
      change (ModularForm.discriminant ∣[(12 : ℤ)] g) τ = ModularForm.discriminant τ at hΔg
      rwa [ModularForm.SL_slash_apply] at hΔg
    have hneg : (UpperHalfPlane.denom g τ) ^ (-((12 : ℕ) * k)) =
        ((UpperHalfPlane.denom g τ) ^ (-12 : ℤ)) ^ k.toNat := by
      rw [← zpow_natCast, ← _root_.zpow_mul]; congr 1; omega
    rw [hneg, ← mul_pow, hΔg']
  have hΔ_ord : TauCeti.qExpansionOrderAtCusp (w : ℝ)
      (((hkeq ▸ modularFormPow (discriminantOn Γ) k.toNat :
        ModularForm (Γ.map (mapGL ℝ)) ((12 : ℕ) * k)) : ℍ → ℂ) ∣[((12 : ℕ) * k)] g) =
      k.toNat * w := by
    rw [hΔ_slash]
    have hΔ_ana :
        AnalyticAt ℂ (UpperHalfPlane.cuspFunction (w : ℝ) ModularForm.discriminant) 0 := by
      have h1 := analyticAt_cuspFunction_slash hΓ (discriminantOn Γ) g
      have hslash_eq : ((discriminantOn Γ : ℍ → ℂ) ∣[(12 : ℤ)] g) = ModularForm.discriminant := by
        rw [ModularForm.SL_slash]
        exact CuspForm.discriminant.slash_action_eq' (mapGL ℝ g) ⟨g, rfl⟩
      simpa [hslash_eq] using h1
    rw [TauCeti.qExpansionOrderAtCusp_pow k.toNat hΔ_ana,
      qExpansionOrderAtCusp_discriminant w]
  rw [he12_ord, hΔ_ord] at hint
  have hk_nat : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
  dsimp only [twelfthPowerOverDelta]
  rw [hint, hk_nat]

private lemma coeff_cuspWidthSum_ofQuotient (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (k : ℤ)
    (z : ℍ) :
    (∑ C : (Γ.map sl2zToPSL2R).CuspOrbit,
        (k * (cuspWidth Γ C : ℤ)) • WeilDivisor.ofPoint (pointPlaceEquiv Γ (ofCusp C))).coeff
      (pointPlaceEquiv Γ (ofQuotient (Quotient.mk _ z))) = 0 := by
  change (Finsupp.applyAddHom (pointPlaceEquiv Γ (ofQuotient (Quotient.mk _ z))))
    (∑ C : (Γ.map sl2zToPSL2R).CuspOrbit,
      (k * (cuspWidth Γ C : ℤ)) • WeilDivisor.ofPoint (pointPlaceEquiv Γ (ofCusp C))) = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun C _ ↦ ?_
  change ((k * (cuspWidth Γ C : ℤ)) • WeilDivisor.ofPoint (pointPlaceEquiv Γ (ofCusp C))).coeff
      (pointPlaceEquiv Γ (ofQuotient (Quotient.mk _ z))) = 0
  rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne]
  · simp
  · intro h; exact ofQuotient_ne_ofCusp_div ((pointPlaceEquiv Γ).injective h)

private lemma coeff_cuspWidthSum_ofCusp (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (k : ℤ)
    (g : SL(2, ℤ)) :
    (∑ C' : (Γ.map sl2zToPSL2R).CuspOrbit,
        (k * (cuspWidth Γ C' : ℤ)) • WeilDivisor.ofPoint (pointPlaceEquiv Γ (ofCusp C'))).coeff
      (pointPlaceEquiv Γ (ofCusp (Γ.cuspOrbitOfSL2Z g))) =
      k * (cuspWidth Γ (Γ.cuspOrbitOfSL2Z g) : ℤ) := by
  change (Finsupp.applyAddHom (pointPlaceEquiv Γ (ofCusp (Γ.cuspOrbitOfSL2Z g))))
    (∑ C' : (Γ.map sl2zToPSL2R).CuspOrbit,
      (k * (cuspWidth Γ C' : ℤ)) • WeilDivisor.ofPoint (pointPlaceEquiv Γ (ofCusp C'))) = _
  rw [map_sum, Finset.sum_eq_single (Γ.cuspOrbitOfSL2Z g)]
  · change ((k * (cuspWidth Γ (Γ.cuspOrbitOfSL2Z g) : ℤ)) •
      WeilDivisor.ofPoint (pointPlaceEquiv Γ (ofCusp (Γ.cuspOrbitOfSL2Z g)))).coeff
        (pointPlaceEquiv Γ (ofCusp (Γ.cuspOrbitOfSL2Z g))) = _
    rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one]
  · intro C' _ hne
    change ((k * (cuspWidth Γ C' : ℤ)) •
      WeilDivisor.ofPoint (pointPlaceEquiv Γ (ofCusp C'))).coeff
        (pointPlaceEquiv Γ (ofCusp (Γ.cuspOrbitOfSL2Z g))) = 0
    rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne]
    · simp
    · intro h; exact hne (ofCusp_injective_div ((pointPlaceEquiv Γ).injective h.symm))
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- The effective Weil divisor `D_e` attached to a nonzero modular form `e ∈ M_k(Γ)` (`k ≥ 0`,
`Γ ≤ Γ(3)`): its coefficient at an interior place `P_[z]` is `orderOfVanishingAt e z`, and its
coefficient at a cusp place `P_C` is `qExpansionOrderAtCusp w_C (e ∣[k] g)`. -/
def divisorOfModularForm {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) {k : ℤ} (hk : 0 ≤ k)
    (e : ModularForm (Γ.map (mapGL ℝ)) k) (he : e ≠ 0) :
    Divisor ℂ (MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient) :=
  let F₁₂ := twelfthPowerOverDelta hΓ hk e
  let hF₁₂ := twelfthPowerOverDelta_ne_zero hΓ hk he
  let D₁₂ : Divisor ℂ (MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient) :=
    Divisor.principal (isFunctionField_meromorphicFunction Γ) (Units.mk0 F₁₂ hF₁₂) +
      ∑ C : (Γ.map sl2zToPSL2R).CuspOrbit,
        (k * (cuspWidth Γ C : ℤ)) • WeilDivisor.ofPoint (pointPlaceEquiv Γ (ofCusp C))
  Finsupp.onFinset D₁₂.support (fun P ↦ D₁₂.coeff P / 12) (by
    intro P hP
    rw [Finsupp.mem_support_iff]
    intro h0
    apply hP
    change D₁₂ P / 12 = 0
    rw [h0, Int.zero_ediv])

private theorem twelve_smul_divisorOfModularForm {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) {k : ℤ} (hk : 0 ≤ k)
    (e : ModularForm (Γ.map (mapGL ℝ)) k) (he : e ≠ 0) :
    (12 : ℤ) • divisorOfModularForm hΓ hk e he =
      Divisor.principal (isFunctionField_meromorphicFunction Γ)
          (Units.mk0 (twelfthPowerOverDelta hΓ hk e)
            (twelfthPowerOverDelta_ne_zero hΓ hk he)) +
        ∑ C : (Γ.map sl2zToPSL2R).CuspOrbit,
          (k * (cuspWidth Γ C : ℤ)) • WeilDivisor.ofPoint (pointPlaceEquiv Γ (ofCusp C)) := by
  set F₁₂ := twelfthPowerOverDelta hΓ hk e
  set hF₁₂ := twelfthPowerOverDelta_ne_zero hΓ hk he
  set D₁₂ : Divisor ℂ (MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient) :=
    Divisor.principal (isFunctionField_meromorphicFunction Γ) (Units.mk0 F₁₂ hF₁₂) +
      ∑ C : (Γ.map sl2zToPSL2R).CuspOrbit,
        (k * (cuspWidth Γ C : ℤ)) • WeilDivisor.ofPoint (pointPlaceEquiv Γ (ofCusp C))
  have hdvd : ∀ P, (12 : ℤ) ∣ D₁₂.coeff P := fun P ↦ by
    obtain ⟨x, rfl⟩ := (pointPlaceEquiv Γ).surjective P
    cases x with
    | ofQuotient p =>
      induction p using Quotient.inductionOn with
      | h z =>
        rw [WeilDivisor.coeff_add, coeff_cuspWidthSum_ofQuotient, add_zero,
          Divisor.coeff_principal, Units.val_mk0, ord_twelfthPowerOverDelta_ofQuotient hΓ hk he z]
        exact dvd_mul_right 12 _
    | ofCusp C =>
      obtain ⟨g, rfl⟩ := Γ.cuspOrbitOfSL2Z_surjective C
      rw [WeilDivisor.coeff_add, coeff_cuspWidthSum_ofCusp, Divisor.coeff_principal, Units.val_mk0,
        ord_twelfthPowerOverDelta_ofCusp hΓ hk he g]
      refine ⟨TauCeti.qExpansionOrderAtCusp (cuspWidth Γ (Γ.cuspOrbitOfSL2Z g) : ℝ)
        ((e : ℍ → ℂ) ∣[k] g), ?_⟩
      ring
  ext P
  change (12 : ℤ) * ((divisorOfModularForm hΓ hk e he).coeff P) = D₁₂.coeff P
  have hval : (divisorOfModularForm hΓ hk e he).coeff P = D₁₂.coeff P / 12 := rfl
  rw [hval]
  exact Int.mul_ediv_cancel' (hdvd P)

/-- Coefficient of `divisorOfModularForm` at an interior place `P_[z]`. -/
theorem coeff_divisorOfModularForm_ofQuotient {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) {k : ℤ} (hk : 0 ≤ k)
    (e : ModularForm (Γ.map (mapGL ℝ)) k) (he : e ≠ 0) (z : ℍ) :
    (divisorOfModularForm hΓ hk e he).coeff (pointPlaceEquiv Γ (ofQuotient (Quotient.mk _ z))) =
      TauCeti.orderOfVanishingAt (e : ℍ → ℂ) z := by
  have h12 := congrArg (fun D ↦ WeilDivisor.coeff D
      (pointPlaceEquiv Γ (ofQuotient (Quotient.mk _ z))))
    (twelve_smul_divisorOfModularForm hΓ hk e he)
  rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_add, coeff_cuspWidthSum_ofQuotient,
    add_zero, Divisor.coeff_principal, Units.val_mk0,
    ord_twelfthPowerOverDelta_ofQuotient hΓ hk he z] at h12
  omega

/-- Coefficient of `divisorOfModularForm` at a cusp place `P_C` represented by `g ∈ SL(2, ℤ)`. -/
theorem coeff_divisorOfModularForm_ofCusp {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) {k : ℤ} (hk : 0 ≤ k)
    (e : ModularForm (Γ.map (mapGL ℝ)) k) (he : e ≠ 0) (g : SL(2, ℤ)) :
    (divisorOfModularForm hΓ hk e he).coeff (pointPlaceEquiv Γ (ofCusp (Γ.cuspOrbitOfSL2Z g))) =
      (TauCeti.qExpansionOrderAtCusp (cuspWidth Γ (Γ.cuspOrbitOfSL2Z g) : ℝ)
        ((e : ℍ → ℂ) ∣[k] g) : ℤ) := by
  have h12 := congrArg (fun D ↦ WeilDivisor.coeff D
      (pointPlaceEquiv Γ (ofCusp (Γ.cuspOrbitOfSL2Z g))))
    (twelve_smul_divisorOfModularForm hΓ hk e he)
  rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_add, coeff_cuspWidthSum_ofCusp,
    Divisor.coeff_principal, Units.val_mk0,
    ord_twelfthPowerOverDelta_ofCusp hΓ hk he g] at h12
  omega

/-- **Algebraic Valence Formula**: for any finite-index `Γ ≤ Γ(3)`, weight `k ≥ 0`, and nonzero
`e ∈ M_k(Γ)`, `12 * deg(D_e) = k * Γ.withCenter.index`. -/
theorem twelve_mul_degree_divisorOfModularForm {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) {k : ℤ} (hk : 0 ≤ k)
    (e : ModularForm (Γ.map (mapGL ℝ)) k) (he : e ≠ 0) :
    12 * (divisorOfModularForm hΓ hk e he).degree = k * (Γ.withCenter.index : ℤ) := by
  have h12 := congrArg Divisor.degree (twelve_smul_divisorOfModularForm hΓ hk e he)
  rw [Divisor.degree_zsmul, Divisor.degree_add,
    Divisor.degree_principal (isFunctionField_meromorphicFunction Γ), zero_add,
    map_sum] at h12
  have hsum : (∑ C : (Γ.map sl2zToPSL2R).CuspOrbit,
      Divisor.degree ((k * (cuspWidth Γ C : ℤ)) •
        WeilDivisor.ofPoint (pointPlaceEquiv Γ (ofCusp C)))) =
      k * (Γ.withCenter.index : ℤ) := by
    have hdeg1 : ∀ C : (Γ.map sl2zToPSL2R).CuspOrbit,
        (pointPlaceEquiv Γ (ofCusp C)).degree = 1 := fun C ↦
      (pointPlaceEquiv Γ (ofCusp C)).degree_eq_one_of_isAlgClosed_of_isFunctionField
        (isFunctionField_meromorphicFunction Γ)
    simp only [Divisor.degree_zsmul, Divisor.degree_ofPoint, hdeg1, Nat.cast_one, mul_one,
      ← Finset.mul_sum]
    rw [← Nat.cast_sum, sum_cuspWidth_eq_index_withCenter Γ]
  rw [h12, hsum]

/-! ### 3. Riemann–Roch Space Equivalences for `M_k(Γ)` and `S_k(Γ)` -/

private lemma quotMeromorphic_mem_riemannRochSpace {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) {k : ℤ} (hk : 0 ≤ k)
    (f : ModularForm (Γ.map (mapGL ℝ)) k) {e : ModularForm (Γ.map (mapGL ℝ)) k} (he : e ≠ 0) :
    quotMeromorphic hΓ f e ∈ riemannRochSpace (divisorOfModularForm hΓ hk e he) := by
  by_cases hf : f = 0
  · subst hf; rw [quotMeromorphic_zero hΓ he]; exact zero_mem _
  have hq_ne : quotMeromorphic hΓ f e ≠ 0 := (quotMeromorphic_eq_zero_iff hΓ he).not.mpr hf
  rw [mem_riemannRochSpace_iff_neg_le_ord hq_ne]
  intro P
  obtain ⟨x, rfl⟩ := (pointPlaceEquiv Γ).surjective P
  cases x with
  | ofQuotient p =>
    induction p using Quotient.inductionOn with
    | h z =>
      have hord := pointPlaceEquiv_ord Γ (ofQuotient (Quotient.mk _ z)) hq_ne
      rw [order_quotMeromorphic_ofQuotient hΓ hf he z] at hord
      have hint := WithTop.coe_injective hord
      rw [hint, coeff_divisorOfModularForm_ofQuotient hΓ hk e he z]
      have hnonneg : 0 ≤ TauCeti.orderOfVanishingAt (f : ℍ → ℂ) z :=
        TauCeti.orderOfVanishingAt_nonneg f.holo' z
      omega
  | ofCusp C =>
    obtain ⟨g, rfl⟩ := Γ.cuspOrbitOfSL2Z_surjective C
    have hord := pointPlaceEquiv_ord Γ (ofCusp (Γ.cuspOrbitOfSL2Z g)) hq_ne
    rw [order_quotMeromorphic_ofCusp hΓ hf he g] at hord
    have hint := WithTop.coe_injective hord
    rw [hint, coeff_divisorOfModularForm_ofCusp hΓ hk e he g]
    have hnonneg : 0 ≤ TauCeti.qExpansionOrderAtCusp (cuspWidth Γ (Γ.cuspOrbitOfSL2Z g) : ℝ)
        ((f : ℍ → ℂ) ∣[k] g) := by
      rw [TauCeti.qExpansionOrderAtCusp_eq_analyticOrderAt (analyticAt_cuspFunction_slash hΓ f g)]
      exact Nat.cast_nonneg _
    omega

private lemma quotMeromorphic_mem_riemannRochSpace_cusp {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) {k : ℤ} (hk : 0 ≤ k)
    (f : CuspForm (Γ.map (mapGL ℝ)) k) {e : ModularForm (Γ.map (mapGL ℝ)) k} (he : e ≠ 0) :
    quotMeromorphic hΓ (CuspForm.toModularFormₗ f) e ∈
      riemannRochSpace (divisorOfModularForm hΓ hk e he - cuspDivisor Γ) := by
  by_cases hf : CuspForm.toModularFormₗ f = 0
  · rw [hf, quotMeromorphic_zero hΓ he]; exact zero_mem _
  have hq_ne : quotMeromorphic hΓ (CuspForm.toModularFormₗ f) e ≠ 0 :=
    (quotMeromorphic_eq_zero_iff hΓ he).not.mpr hf
  rw [mem_riemannRochSpace_iff_neg_le_ord hq_ne]
  intro P
  obtain ⟨x, rfl⟩ := (pointPlaceEquiv Γ).surjective P
  cases x with
  | ofQuotient p =>
    induction p using Quotient.inductionOn with
    | h z =>
      rw [WeilDivisor.coeff_sub, coeff_cuspDivisor_ofQuotient, sub_zero]
      exact (mem_riemannRochSpace_iff_neg_le_ord hq_ne).mp
        (quotMeromorphic_mem_riemannRochSpace hΓ hk (CuspForm.toModularFormₗ f) he)
        (pointPlaceEquiv Γ (ofQuotient (Quotient.mk _ z)))
  | ofCusp C =>
    obtain ⟨g, rfl⟩ := Γ.cuspOrbitOfSL2Z_surjective C
    rw [WeilDivisor.coeff_sub, coeff_cuspDivisor_ofCusp,
      coeff_divisorOfModularForm_ofCusp hΓ hk e he g]
    have hord := pointPlaceEquiv_ord Γ (ofCusp (Γ.cuspOrbitOfSL2Z g)) hq_ne
    rw [order_quotMeromorphic_ofCusp hΓ hf he g] at hord
    have hint := WithTop.coe_injective hord
    rw [hint]
    have hSL : IsCusp (mapGL ℝ g • (∞ : OnePoint ℝ)) 𝒮ℒ :=
      (isCusp_SL2Z_iff').mpr ⟨g, rfl⟩
    have hcusp : IsCusp (mapGL ℝ g • (∞ : OnePoint ℝ)) (Γ.map (mapGL ℝ)) :=
      (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (Γ.map (mapGL ℝ))).mpr hSL
    have hz_inf : UpperHalfPlane.IsZeroAtImInfty ((CuspForm.toModularFormₗ f : ℍ → ℂ) ∣[k] g) :=
      (OnePoint.isZeroAt_iff (g := mapGL ℝ g) rfl).mp (f.zero_at_cusps' hcusp)
    have hpos : 0 < TauCeti.qExpansionOrderAtCusp (cuspWidth Γ (Γ.cuspOrbitOfSL2Z g) : ℝ)
        ((CuspForm.toModularFormₗ f : ℍ → ℂ) ∣[k] g) := by
      have hana := analyticAt_cuspFunction_slash hΓ (CuspForm.toModularFormₗ f) g
      have h0 : UpperHalfPlane.cuspFunction (cuspWidth Γ (Γ.cuspOrbitOfSL2Z g) : ℝ)
          ((CuspForm.toModularFormₗ f : ℍ → ℂ) ∣[k] g) 0 = 0 :=
        hz_inf.cuspFunction_apply_zero (Nat.cast_pos.mpr (cuspWidth_pos Γ _))
      have hne_top := analyticOrderAt_cuspFunction_slash_ne_top hΓ hf g
      rw [TauCeti.qExpansionOrderAtCusp_eq_analyticOrderAt hana]
      have hne0 := hana.analyticOrderAt_ne_zero.mpr h0
      cases hord' : analyticOrderAt (UpperHalfPlane.cuspFunction
          (cuspWidth Γ (Γ.cuspOrbitOfSL2Z g) : ℝ)
          ((CuspForm.toModularFormₗ f : ℍ → ℂ) ∣[k] g)) 0 with
      | top => exact (hne_top hord').elim
      | coe n =>
        rw [hord'] at hne0
        simp only [ENat.toNat_natCast]
        exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by simpa using hne0))
    omega

/-- Given `φ ∈ L(D_e)`, recover the unique holomorphic modular form `f ∈ M_k(Γ)` with `f / e = φ`,
and verify it is a cusp form whenever `φ ∈ L(D_e - cuspDivisor Γ)`. -/
private lemma exists_modularForm_of_mem_riemannRochSpace {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) {k : ℤ} (hk : 0 ≤ k)
    {e : ModularForm (Γ.map (mapGL ℝ)) k} (he : e ≠ 0)
    {φ : MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient}
    (hφ : φ ∈ riemannRochSpace (divisorOfModularForm hΓ hk e he)) :
    ∃ f : ModularForm (Γ.map (mapGL ℝ)) k,
      quotMeromorphic hΓ f e = φ ∧
      (φ ∈ riemannRochSpace (divisorOfModularForm hΓ hk e he - cuspDivisor Γ) →
        ∀ {c : OnePoint ℝ}, IsCusp c (Γ.map (mapGL ℝ)) → c.IsZeroAt f k) := by
  by_cases hφ0 : φ = 0
  · subst hφ0
    refine ⟨0, quotMeromorphic_zero hΓ he, fun _ {c} hc ↦ ?_⟩
    exact (CuspForm.zero_at_cusps' (0 : CuspForm (Γ.map (mapGL ℝ)) k) hc)
  let F₀ : ℍ → ℂ :=
    φ.finitePart ∘ ofQuotient ∘ Quotient.mk (MulAction.orbitRel (Γ.map sl2zToPSL2R) ℍ)
  let h₀ : ℍ → ℂ := fun w ↦ F₀ w * e w
  have hF₀_mero : ∀ z : ℍ, _root_.MeromorphicAt (F₀ ∘ ofComplex) (z : ℂ) := fun z ↦ by
    have hm := (meromorphicAt_ofQuotient_mk_iff (F := φ.finitePart) (z := z)).mp
      (φ.meromorphicAt_finitePart (ofQuotient (Quotient.mk _ z)))
    have hcomp : F₀ ∘ (chartAt ℂ z).symm =ᶠ[𝓝[≠] (z : ℂ)] F₀ ∘ ofComplex := by
      have hnhds : F₀ ∘ (chartAt ℂ z).symm =ᶠ[𝓝 (z : ℂ)] F₀ ∘ ofComplex := by
        filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w _
        rfl
      exact hnhds.filter_mono nhdsWithin_le_nhds
    exact (_root_.MeromorphicAt.meromorphicAt_congr hcomp).mp
      ((RiemannSurface.meromorphicAt_def (f := F₀) (x := z)).mp hm)
  have he_ana : ∀ z : ℍ, AnalyticAt ℂ ((e : ℍ → ℂ) ∘ ofComplex) (z : ℂ) := fun z ↦
    ((UpperHalfPlane.mdifferentiable_iff.mp e.holo').analyticOnNhd isOpen_upperHalfPlaneSet)
      (z : ℂ) z.im_pos
  have hh₀_mero : ∀ z : ℍ, _root_.MeromorphicAt (h₀ ∘ ofComplex) (z : ℂ) := fun z ↦
    (hF₀_mero z).mul (he_ana z).meromorphicAt
  have hh₀_ord_nonneg : ∀ z : ℍ, 0 ≤ _root_.meromorphicOrderAt (h₀ ∘ ofComplex) (z : ℂ) :=
    fun z ↦ by
      have hmul : _root_.meromorphicOrderAt (h₀ ∘ ofComplex) (z : ℂ) =
          _root_.meromorphicOrderAt (F₀ ∘ ofComplex) (z : ℂ) +
            _root_.meromorphicOrderAt ((e : ℍ → ℂ) ∘ ofComplex) (z : ℂ) :=
        meromorphicOrderAt_mul (hF₀_mero z) (he_ana z).meromorphicAt
      have hcompF : F₀ ∘ (chartAt ℂ z).symm =ᶠ[𝓝[≠] (z : ℂ)] F₀ ∘ ofComplex := by
        have hnhds : F₀ ∘ (chartAt ℂ z).symm =ᶠ[𝓝 (z : ℂ)] F₀ ∘ ofComplex := by
          filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w _
          rfl
        exact hnhds.filter_mono nhdsWithin_le_nhds
      have hordF : _root_.meromorphicOrderAt (F₀ ∘ ofComplex) (z : ℂ) =
          (((pointPlaceEquiv Γ (ofQuotient (Quotient.mk _ z))).ord φ : ℤ) : WithTop ℤ) := by
        rw [pointPlaceEquiv_ord Γ _ hφ0, MeromorphicFunction.order_apply]
        have h1 := Subgroup.CompactifiedQuotient.meromorphicOrderAt_comp_ofQuotient_mk
          φ.finitePart z
        rw [natCard_stabilizer_map_sl2zToPSL2R_eq_one hΓ z, Nat.cast_one, one_mul] at h1
        rw [← h1, RiemannSurface.meromorphicOrderAt_def]
        exact (_root_.meromorphicOrderAt_congr hcompF).symm
      have horde : _root_.meromorphicOrderAt ((e : ℍ → ℂ) ∘ ofComplex) (z : ℂ) =
          (TauCeti.orderOfVanishingAt (e : ℍ → ℂ) z : WithTop ℤ) := by
        have h1 := meromorphicOrderAt_upperHalfPlane_eq_orderOfVanishingAt (f := (e : ℍ → ℂ))
          e.holo' (fun h ↦ he (DFunLike.ext' h)) z
        have hcompe :
            (e : ℍ → ℂ) ∘ (chartAt ℂ z).symm =ᶠ[𝓝[≠] (z : ℂ)] (e : ℍ → ℂ) ∘ ofComplex := by
          have hnhds :
              (e : ℍ → ℂ) ∘ (chartAt ℂ z).symm =ᶠ[𝓝 (z : ℂ)] (e : ℍ → ℂ) ∘ ofComplex := by
            filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w _
            rfl
          exact hnhds.filter_mono nhdsWithin_le_nhds
        rw [RiemannSurface.meromorphicOrderAt_def] at h1
        exact (_root_.meromorphicOrderAt_congr hcompe).symm.trans h1
      rw [hmul, hordF, horde, ← WithTop.coe_add]
      have hmem := (mem_riemannRochSpace_iff_neg_le_ord hφ0).mp hφ
        (pointPlaceEquiv Γ (ofQuotient (Quotient.mk _ z)))
      rw [coeff_divisorOfModularForm_ofQuotient hΓ hk e he z] at hmem
      exact_mod_cast (by omega : (0 : ℤ) ≤
        (pointPlaceEquiv Γ (ofQuotient (Quotient.mk _ z))).ord φ +
          TauCeti.orderOfVanishingAt (e : ℍ → ℂ) z)
  have hφ_ne_infty_of_e_ne : ∀ z : ℍ, e z ≠ 0 → φ (ofQuotient (Quotient.mk _ z)) ≠ ∞ := by
    intro z hez
    rw [← MeromorphicFunction.order_nonneg_iff, ← pointPlaceEquiv_ord Γ _ hφ0]
    have hmem := (mem_riemannRochSpace_iff_neg_le_ord hφ0).mp hφ
      (pointPlaceEquiv Γ (ofQuotient (Quotient.mk _ z)))
    rw [coeff_divisorOfModularForm_ofQuotient hΓ hk e he z,
      (TauCeti.orderOfVanishingAt_eq_zero_iff (f := (e : ℍ → ℂ)) e.holo'
        (fun h ↦ he (DFunLike.ext' h))).mpr hez] at hmem
    exact_mod_cast (by omega : (0 : ℤ) ≤ _)
  let fFun : ℍ → ℂ := fun z ↦ toMeromorphicNFAt (h₀ ∘ ofComplex) (z : ℂ) (z : ℂ)
  have hf_eq_nf : ∀ z : ℍ, (fFun ∘ ofComplex) =ᶠ[𝓝 (z : ℂ)]
      toMeromorphicNFAt (h₀ ∘ ofComplex) (z : ℂ) := fun z ↦ by
    have hana_z : AnalyticAt ℂ (toMeromorphicNFAt (h₀ ∘ ofComplex) (z : ℂ)) (z : ℂ) :=
      (hh₀_mero z).meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp (hh₀_ord_nonneg z)
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos,
      hana_z.eventually_analyticAt] with w hw hana_w
    let wH : ℍ := ⟨w, hw⟩
    have hana_nf_w : AnalyticAt ℂ (toMeromorphicNFAt (h₀ ∘ ofComplex) w) w :=
      (hh₀_mero wH).meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp
        (hh₀_ord_nonneg wH)
    have hev_eq : toMeromorphicNFAt (h₀ ∘ ofComplex) w =ᶠ[𝓝[≠] w]
        toMeromorphicNFAt (h₀ ∘ ofComplex) (z : ℂ) := by
      have h1 := (hh₀_mero wH).eq_nhdsNE_toMeromorphicNFAt.symm
      by_cases hwz : w = (z : ℂ)
      · subst hwz; exact Filter.EventuallyEq.rfl
      · have h2 : (h₀ ∘ ofComplex) =ᶠ[𝓝 w] toMeromorphicNFAt (h₀ ∘ ofComplex) (z : ℂ) := by
          filter_upwards [isOpen_ne.mem_nhds hwz] with u hu
          exact (hh₀_mero z).eqOn_compl_singleton_toMeromorphicNFAt hu
        exact h1.trans (h2.filter_mono nhdsWithin_le_nhds)
    have heq_at_w := (hana_nf_w.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      hana_w.continuousAt).mp hev_eq
    simpa only [Function.comp_apply, ofComplex_apply_of_im_pos hw, fFun] using heq_at_w.self_of_nhds
  have hf_holo : MDiff fFun := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    intro z hz
    let zH : ℍ := ⟨z, hz⟩
    have hana_z : AnalyticAt ℂ (toMeromorphicNFAt (h₀ ∘ ofComplex) z) z :=
      (hh₀_mero zH).meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp
        (hh₀_ord_nonneg zH)
    exact ((analyticAt_congr (hf_eq_nf zH)).mpr hana_z).differentiableAt.differentiableWithinAt
  have hf_eq_of_ne_infty : ∀ z : ℍ, φ (ofQuotient (Quotient.mk _ z)) ≠ ∞ → fFun z = h₀ z := by
    intro z hne
    have hF₀_mdiff : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F₀ z :=
      (φ.mdifferentiableAt_finitePart hne).comp z
        ((mdifferentiable_ofQuotient _).comp z
          (Subgroup.mdifferentiable_quotientMk (Γ.map sl2zToPSL2R) z))
    have hh₀_diff : DifferentiableAt ℂ (h₀ ∘ ofComplex) (z : ℂ) :=
      UpperHalfPlane.mdifferentiableAt_iff.mp (hF₀_mdiff.mul (e.holo' z))
    have hana_z : AnalyticAt ℂ (toMeromorphicNFAt (h₀ ∘ ofComplex) (z : ℂ)) (z : ℂ) :=
      (hh₀_mero z).meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp (hh₀_ord_nonneg z)
    have heq := (hana_z.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      hh₀_diff.continuousAt).mp (hh₀_mero z).eq_nhdsNE_toMeromorphicNFAt.symm
    simpa [fFun, ofComplex_apply_of_im_pos z.im_pos] using heq.self_of_nhds
  have hf_slash : ∀ γ ∈ Γ.map (mapGL ℝ), (fFun ∣[k] γ) = fFun := by
    rintro _ ⟨g, hg, rfl⟩
    funext z
    have hcont1 : ContinuousAt (fFun ∣[k] mapGL ℝ g) z :=
      ((hf_holo.slash k (mapGL ℝ g)) z).continuousAt
    have hcont2 : ContinuousAt fFun z := (hf_holo z).continuousAt
    have hne : ∀ᶠ w in 𝓝[≠] z, fFun (g • w) * (UpperHalfPlane.denom g w) ^ (-k) = fFun w := by
      have he_ev : ∀ᶠ w in 𝓝[≠] z, e w ≠ 0 := by
        have hm := meromorphicAt_of_eventually_mdifferentiableAt (.of_forall e.holo') (x := z)
        have hnt : RiemannSurface.meromorphicOrderAt (e : ℍ → ℂ) z ≠ ⊤ := by
          rw [meromorphicOrderAt_upperHalfPlane_eq_orderOfVanishingAt (f := (e : ℍ → ℂ)) e.holo'
            (fun h ↦ he (DFunLike.ext' h)) z]
          exact WithTop.coe_ne_top
        exact hm.eventually_ne_zero hnt
      filter_upwards [he_ev] with w hwe
      have hw : φ (ofQuotient (Quotient.mk _ w)) ≠ ∞ := hφ_ne_infty_of_e_ne w hwe
      have hgw_orb :
          (ofQuotient (Quotient.mk (MulAction.orbitRel (Γ.map sl2zToPSL2R) ℍ) (g • w)) :
            (Γ.map sl2zToPSL2R).CompactifiedQuotient) = ofQuotient (Quotient.mk _ w) := by
        apply congrArg ofQuotient
        apply Quotient.sound
        change MulAction.orbitRel (Γ.map sl2zToPSL2R) ℍ (g • w) w
        rw [MulAction.orbitRel_apply]
        exact ⟨⟨sl2zToPSL2R g, g, hg, rfl⟩, UpperHalfPlane.sl2zToPSL2R_smul g w⟩
      have hgw_ne : φ (ofQuotient (Quotient.mk _ (g • w))) ≠ ∞ := by rwa [hgw_orb]
      rw [hf_eq_of_ne_infty (g • w) hgw_ne, hf_eq_of_ne_infty w hw]
      have hF0_eq : F₀ (g • w) = F₀ w := by
        change φ.finitePart (ofQuotient (Quotient.mk _ (g • w))) =
          φ.finitePart (ofQuotient (Quotient.mk _ w))
        rw [hgw_orb]
      have he_eq : e (g • w) * (UpperHalfPlane.denom g w) ^ (-k) = e w := by
        have he1 := congrFun (e.slash_action_eq' (mapGL ℝ g) ⟨g, hg, rfl⟩) w
        change ((e : ℍ → ℂ) ∣[k] g) w = e w at he1
        rwa [ModularForm.SL_slash_apply] at he1
      simp only [h₀, hF0_eq, mul_assoc, he_eq]
    have hEq_nhds := (hcont1.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hcont2).mp (by
      filter_upwards [hne] with w hw
      change (fFun ∣[k] g) w = fFun w
      rw [ModularForm.SL_slash_apply]
      exact hw)
    exact hEq_nhds.self_of_nhds
  have hf_cusp : ∀ (g : SL(2, ℤ)),
      UpperHalfPlane.IsBoundedAtImInfty (fFun ∣[k] g) ∧
      (φ ∈ riemannRochSpace (divisorOfModularForm hΓ hk e he - cuspDivisor Γ) →
        UpperHalfPlane.IsZeroAtImInfty (fFun ∣[k] g)) := by
    intro g
    obtain ⟨D, -, hDscal, hDorb, hDw, -⟩ := exists_cuspDatum_of_sl2z hΓ g
    let w := cuspWidth Γ (Γ.cuspOrbitOfSL2Z g)
    have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (cuspWidth_pos Γ _)
    have hDscal_smul : ∀ z : ℍ, D.scaling • (g • z) = z := fun z ↦ by
      rw [hDscal, ← UpperHalfPlane.sl2zToPSL2R_smul, inv_smul_smul]
    have hcoord_eq : ∀ z : ℍ, coordinate D (g • z) = Function.Periodic.qParam (w : ℝ) (z : ℂ) :=
      fun z ↦ by rw [coordinate_apply, hDscal_smul, hDw]
    have hev_high : ∀ᶠ z in atImInfty,
        (fFun ∣[k] g) z = F₀ (g • z) * ((e : ℍ → ℂ) ∣[k] g) z := by
      have hpull : ∀ᶠ q in 𝓝[≠] (0 : ℂ), φ ((cuspChart D le_rfl).symm q) ≠ ∞ :=
        (tendsto_cuspChart_symm_nhdsNE D le_rfl).eventually
          (φ.eventually_ne_infty (ofCusp D.cuspOrbit))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hpull
      obtain ⟨r, hr, hball⟩ := hpull
      let A : ℝ := max D.width (-(D.width / (2 * π)) * Real.log (r / 2))
      have hA_sub : ∀ z : ℍ, A < z.im → φ (ofQuotient (Quotient.mk _ (g • z))) ≠ ∞ := by
        intro z hz
        have hz_horo : g • z ∈ horodisc D D.width := by
          rw [mem_horodisc, hDscal_smul]
          exact (le_max_left _ _).trans_lt hz
        have hq0 : coordinate D (g • z) ≠ 0 := by
          rw [hcoord_eq]; exact Complex.exp_ne_zero _
        have hq_norm : ‖coordinate D (g • z)‖ = Real.exp (-2 * π * z.im / D.width) := by
          rw [hcoord_eq, ← hDw]
          simp only [Function.Periodic.qParam, Complex.norm_exp]
          congr 1
          rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re]
          simp [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, UpperHalfPlane.coe_im]
          ring
        have hq_lt : ‖coordinate D (g • z)‖ < r := by
          rw [hq_norm]
          have h1 : -(D.width / (2 * π)) * Real.log (r / 2) < z.im :=
            (le_max_right _ _).trans_lt hz
          have h2 : -2 * π * z.im / D.width < Real.log (r / 2) := by
            have hpi : 0 < 2 * π := by positivity
            have hmul := mul_lt_mul_of_pos_left h1 hpi
            have hsimpl : 2 * π * (-(D.width / (2 * π)) * Real.log (r / 2)) =
                -D.width * Real.log (r / 2) := by field_simp
            rw [hsimpl] at hmul
            rw [div_lt_iff₀ D.width_pos]
            linarith
          calc Real.exp (-2 * π * z.im / D.width)
              < Real.exp (Real.log (r / 2)) := Real.exp_lt_exp.mpr h2
            _ = r / 2 := Real.exp_log (half_pos hr)
            _ < r := half_lt_self hr
        have hball_q : φ ((cuspChart D le_rfl).symm (coordinate D (g • z))) ≠ ∞ :=
          hball (by rw [dist_zero_right]; exact hq_lt) hq0
        rwa [cuspChart_symm_coordinate D le_rfl hz_horo] at hball_q
      have hev_ne : ∀ᶠ z in atImInfty, φ (ofQuotient (Quotient.mk _ (g • z))) ≠ ∞ :=
        (UpperHalfPlane.atImInfty_mem {z : ℍ | φ (ofQuotient (Quotient.mk _ (g • z))) ≠ ∞}).mpr
          ⟨A + 1, fun z hz ↦ hA_sub z (by linarith)⟩
      filter_upwards [hev_ne] with z hz
      rw [ModularForm.SL_slash_apply, ModularForm.SL_slash_apply, hf_eq_of_ne_infty (g • z) hz]
      simp only [h₀, mul_assoc]
    let ψ_q : ℂ → ℂ := fun q ↦ cuspExtension D F₀ q *
      UpperHalfPlane.cuspFunction (w : ℝ) ((e : ℍ → ℂ) ∣[k] g) q
    have hψ_mero : _root_.MeromorphicAt ψ_q 0 :=
      ((meromorphicAt_ofCusp_iff D (fun _ ↦ rfl)).mp
        (φ.meromorphicAt_finitePart (ofCusp D.cuspOrbit))).mul
        (analyticAt_cuspFunction_slash hΓ e g).meromorphicAt
    have hψ_ord : _root_.meromorphicOrderAt ψ_q 0 =
        (((pointPlaceEquiv Γ (ofCusp (Γ.cuspOrbitOfSL2Z g))).ord φ +
          (TauCeti.qExpansionOrderAtCusp (w : ℝ) ((e : ℍ → ℂ) ∣[k] g) : ℤ) : ℤ) : WithTop ℤ) := by
      have hmul_ord : _root_.meromorphicOrderAt ψ_q 0 =
          _root_.meromorphicOrderAt (cuspExtension D F₀) 0 +
            _root_.meromorphicOrderAt
              (UpperHalfPlane.cuspFunction (w : ℝ) ((e : ℍ → ℂ) ∣[k] g)) 0 :=
        meromorphicOrderAt_mul
          ((meromorphicAt_ofCusp_iff D (fun _ ↦ rfl)).mp
            (φ.meromorphicAt_finitePart (ofCusp D.cuspOrbit)))
          (analyticAt_cuspFunction_slash hΓ e g).meromorphicAt
      rw [hmul_ord]
      have h1 : _root_.meromorphicOrderAt (cuspExtension D F₀) 0 =
          (((pointPlaceEquiv Γ (ofCusp (Γ.cuspOrbitOfSL2Z g))).ord φ : ℤ) : WithTop ℤ) := by
        rw [pointPlaceEquiv_ord Γ _ hφ0, MeromorphicFunction.order_apply, ← hDorb,
          Subgroup.CompactifiedQuotient.meromorphicOrderAt_ofCusp D (fun _ ↦ rfl)]
        rfl
      have h2 : _root_.meromorphicOrderAt
          (UpperHalfPlane.cuspFunction (w : ℝ) ((e : ℍ → ℂ) ∣[k] g)) 0 =
          ((TauCeti.qExpansionOrderAtCusp (w : ℝ) ((e : ℍ → ℂ) ∣[k] g) : ℤ) : WithTop ℤ) := by
        have hea := analyticAt_cuspFunction_slash hΓ e g
        have hnt := analyticOrderAt_cuspFunction_slash_ne_top hΓ he g
        rw [hea.meromorphicOrderAt_eq, TauCeti.qExpansionOrderAtCusp_eq_analyticOrderAt hea]
        cases h : analyticOrderAt (UpperHalfPlane.cuspFunction (w : ℝ) ((e : ℍ → ℂ) ∣[k] g)) 0 with
        | top => exact (hnt h).elim
        | coe n =>
          simp [ENat.toNat_natCast]
      rw [h1, h2]
      rfl
    have hψ_nonneg : 0 ≤ _root_.meromorphicOrderAt ψ_q 0 := by
      rw [hψ_ord]
      have hmem := (mem_riemannRochSpace_iff_neg_le_ord hφ0).mp hφ
        (pointPlaceEquiv Γ (ofCusp (Γ.cuspOrbitOfSL2Z g)))
      rw [coeff_divisorOfModularForm_ofCusp hΓ hk e he g] at hmem
      dsimp only [w]
      exact_mod_cast (by omega : (0 : ℤ) ≤ _)
    have htend_q : Tendsto (fun z : ℍ ↦ Function.Periodic.qParam (w : ℝ) (z : ℂ))
        atImInfty (𝓝[≠] (0 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall fun z ↦ Complex.exp_ne_zero _⟩
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : (fun z : ℍ ↦ ‖Function.Periodic.qParam (w : ℝ) (z : ℂ)‖) =
          fun z : ℍ ↦ Real.exp (-2 * π * z.im / (w : ℝ)) := by
        funext z
        simp only [Function.Periodic.qParam, Complex.norm_exp]
        congr 1
        rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re]
        simp [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, UpperHalfPlane.coe_im]
        ring
      rw [hnorm]
      have hlin : Tendsto (fun z : ℍ ↦ -2 * π * z.im / (w : ℝ)) atImInfty atBot := by
        have hpos_c : 0 < 2 * π / (w : ℝ) := by positivity
        have hneg : (-2 * π / (w : ℝ)) < 0 := by
          have : -2 * π / (w : ℝ) = -(2 * π / (w : ℝ)) := by ring
          linarith
        have heq : (fun z : ℍ ↦ -2 * π * z.im / (w : ℝ)) =
            fun z : ℍ ↦ (-2 * π / (w : ℝ)) * z.im := by funext z; ring
        rw [heq]
        exact Tendsto.const_mul_atTop_of_neg hneg Filter.tendsto_comap
      exact Real.tendsto_exp_atBot.comp hlin
    have hF₀_inv : ∀ (γ : MulAction.stabilizer (Γ.map sl2zToPSL2R) D.cusp) (z : ℍ),
        F₀ (γ • z) = F₀ z := fun γ z ↦ by
      change φ.finitePart (ofQuotient (Quotient.mk _ ((γ : Γ.map sl2zToPSL2R) • z))) =
        φ.finitePart (ofQuotient (Quotient.mk _ z))
      congr 2
      exact Quotient.sound (MulAction.orbitRel_apply.mpr ⟨γ.1, rfl⟩)
    have hψ_at_q : ∀ z : ℍ, ψ_q (Function.Periodic.qParam (w : ℝ) (z : ℂ)) =
        F₀ (g • z) * ((e : ℍ → ℂ) ∣[k] g) z := fun z ↦ by
      have h1 := UpperHalfPlane.eq_cuspFunction z hw_pos.ne' (periodic_slash_cuspWidth hΓ e g)
      have h2 : cuspExtension D F₀ (Function.Periodic.qParam (w : ℝ) (z : ℂ)) = F₀ (g • z) := by
        rw [← hcoord_eq z]
        exact cuspExtension_coordinate D F₀ hF₀_inv (g • z)
      simp only [ψ_q, h1, h2]
    constructor
    · obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hψ_mero hψ_nonneg
      have hlim : Tendsto (fFun ∣[k] g) atImInfty (𝓝 c) :=
        (hc.comp htend_q).congr' (by
          filter_upwards [hev_high] with z hz
          rw [Function.comp_apply, hψ_at_q, hz])
      rw [UpperHalfPlane.isBoundedAtImInfty_iff]
      obtain ⟨A, hA⟩ := UpperHalfPlane.atImInfty_basis.mem_iff.mp
        (hlim.norm.eventually (gt_mem_nhds (lt_add_one ‖c‖)))
      exact ⟨‖c‖ + 1, A, fun z hz ↦ (hA.2 hz).le⟩
    · intro hφ_cusp
      have hψ_pos : 0 < _root_.meromorphicOrderAt ψ_q 0 := by
        rw [hψ_ord]
        have hmem := (mem_riemannRochSpace_iff_neg_le_ord hφ0).mp hφ_cusp
          (pointPlaceEquiv Γ (ofCusp (Γ.cuspOrbitOfSL2Z g)))
        rw [WeilDivisor.coeff_sub, coeff_divisorOfModularForm_ofCusp hΓ hk e he g,
          coeff_cuspDivisor_ofCusp] at hmem
        dsimp only [w]
        exact_mod_cast (by omega : (0 : ℤ) < _)
      have hc0 := tendsto_zero_of_meromorphicOrderAt_pos hψ_pos
      exact (hc0.comp htend_q).congr' (by
        filter_upwards [hev_high] with z hz
        rw [Function.comp_apply, hψ_at_q, hz])
  let f : ModularForm (Γ.map (mapGL ℝ)) k :=
    { toFun := fFun
      slash_action_eq' := hf_slash
      holo' := hf_holo
      bdd_at_cusps' := fun {c} hc ↦ by
        have hSL : IsCusp c 𝒮ℒ :=
          (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (Γ.map (mapGL ℝ))).mp hc
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hSL]
        intro g _
        exact (hf_cusp g).1 }
  refine ⟨f, ?_, fun hφ_cusp {c} hc ↦ ?_⟩
  · apply eq_of_quotMeromorphic_eq_ofQuotient he
    intro z hez
    have hne : φ (ofQuotient (Quotient.mk _ z)) ≠ ∞ := hφ_ne_infty_of_e_ne z hez
    rw [quotMeromorphic_ofQuotient_of_ne_zero hΓ f e hez]
    change ((fFun z / e z : ℂ) : OnePoint ℂ) = φ (ofQuotient (Quotient.mk _ z))
    rw [hf_eq_of_ne_infty z hne]
    simp only [h₀, mul_div_cancel_right₀ _ hez]
    exact φ.coe_finitePart hne
  · have hSL : IsCusp c 𝒮ℒ :=
      (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (Γ.map (mapGL ℝ))).mp hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hSL]
    intro g _
    exact (hf_cusp g).2 hφ_cusp

/-- **Riemann–Roch Identification for `M_k(Γ)`**: for finite-index `Γ ≤ Γ(3)`, `k ≥ 0`, and
nonzero `e ∈ M_k(Γ)`, the map `f ↦ f / e` defines a `ℂ`-linear equivalence
`ModularForm (Γ.map (mapGL ℝ)) k ≃ₗ[ℂ] riemannRochSpace (divisorOfModularForm hΓ hk e he)`. -/
def modularFormEquivRiemannRochSpace {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) {k : ℤ} (hk : 0 ≤ k)
    (e : ModularForm (Γ.map (mapGL ℝ)) k) (he : e ≠ 0) :
    ModularForm (Γ.map (mapGL ℝ)) k ≃ₗ[ℂ]
      riemannRochSpace (divisorOfModularForm hΓ hk e he) :=
  LinearEquiv.ofBijective
    { toFun := fun f ↦ ⟨quotMeromorphic hΓ f e, quotMeromorphic_mem_riemannRochSpace hΓ hk f he⟩
      map_add' := fun f₁ f₂ ↦ Subtype.ext (quotMeromorphic_add hΓ f₁ f₂ he)
      map_smul' := fun c f ↦ Subtype.ext (quotMeromorphic_smul hΓ c f he) }
    ⟨fun f₁ f₂ h ↦ by
      have h' : quotMeromorphic hΓ f₁ e = quotMeromorphic hΓ f₂ e := congrArg Subtype.val h
      have h0 : quotMeromorphic hΓ (f₁ - f₂) e = 0 := by
        have hsub : f₁ - f₂ = f₁ + (-1 : ℂ) • f₂ := by ext τ; simp [sub_eq_add_neg]
        rw [hsub, quotMeromorphic_add hΓ _ _ he, quotMeromorphic_smul hΓ _ _ he, h']
        simp
      exact sub_eq_zero.mp ((quotMeromorphic_eq_zero_iff hΓ he).mp h0),
     fun ⟨φ, hφ⟩ ↦ by
      obtain ⟨f, hf, -⟩ := exists_modularForm_of_mem_riemannRochSpace hΓ hk he hφ
      exact ⟨f, Subtype.ext hf⟩⟩

/-- **Riemann–Roch Identification for `S_k(Γ)`**: for finite-index `Γ ≤ Γ(3)`, `k ≥ 0`, and
nonzero `e ∈ M_k(Γ)`, the map `f ↦ f / e` defines a `ℂ`-linear equivalence
`CuspForm (Γ.map (mapGL ℝ)) k ≃ₗ[ℂ]
  riemannRochSpace (divisorOfModularForm hΓ hk e he - cuspDivisor Γ)`. -/
def cuspFormEquivRiemannRochSpace {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) {k : ℤ} (hk : 0 ≤ k)
    (e : ModularForm (Γ.map (mapGL ℝ)) k) (he : e ≠ 0) :
    CuspForm (Γ.map (mapGL ℝ)) k ≃ₗ[ℂ]
      riemannRochSpace (divisorOfModularForm hΓ hk e he - cuspDivisor Γ) :=
  LinearEquiv.ofBijective
    { toFun := fun f ↦ ⟨quotMeromorphic hΓ (CuspForm.toModularFormₗ f) e,
        quotMeromorphic_mem_riemannRochSpace_cusp hΓ hk f he⟩
      map_add' := fun f₁ f₂ ↦
        Subtype.ext (by
          change quotMeromorphic hΓ (CuspForm.toModularFormₗ (f₁ + f₂)) e =
            quotMeromorphic hΓ (CuspForm.toModularFormₗ f₁) e +
              quotMeromorphic hΓ (CuspForm.toModularFormₗ f₂) e
          rw [map_add, quotMeromorphic_add hΓ _ _ he])
      map_smul' := fun c f ↦
        Subtype.ext (by
          change quotMeromorphic hΓ (CuspForm.toModularFormₗ (c • f)) e =
            c • quotMeromorphic hΓ (CuspForm.toModularFormₗ f) e
          rw [_root_.map_smul, quotMeromorphic_smul hΓ _ _ he]) }
    ⟨fun f₁ f₂ h ↦ by
      have h' : quotMeromorphic hΓ (CuspForm.toModularFormₗ f₁) e =
          quotMeromorphic hΓ (CuspForm.toModularFormₗ f₂) e := congrArg Subtype.val h
      have h0 : quotMeromorphic hΓ (CuspForm.toModularFormₗ f₁ - CuspForm.toModularFormₗ f₂) e =
          0 := by
        have hsub : CuspForm.toModularFormₗ f₁ - CuspForm.toModularFormₗ f₂ =
            CuspForm.toModularFormₗ f₁ + (-1 : ℂ) • CuspForm.toModularFormₗ f₂ := by
          ext τ; simp [sub_eq_add_neg]
        rw [hsub, quotMeromorphic_add hΓ _ _ he, quotMeromorphic_smul hΓ _ _ he, h']
        simp
      exact CuspForm.toModularFormₗ_injective
        (sub_eq_zero.mp ((quotMeromorphic_eq_zero_iff hΓ he).mp h0)),
     fun ⟨φ, hφ_cusp⟩ ↦ by
      have hφ : φ ∈ riemannRochSpace (divisorOfModularForm hΓ hk e he) :=
        riemannRochSpace_mono (sub_le_self _ (by
          change 0 ≤ ∑ C : (Γ.map sl2zToPSL2R).CuspOrbit,
            WeilDivisor.ofPoint (pointPlaceEquiv Γ (ofCusp C))
          exact Finset.sum_nonneg fun C _ ↦ WeilDivisor.ofPoint_nonneg _)) hφ_cusp
      obtain ⟨f, hf, hzero⟩ := exists_modularForm_of_mem_riemannRochSpace hΓ hk he hφ
      exact ⟨{ toFun := f
               slash_action_eq' := f.slash_action_eq'
               holo' := f.holo'
               zero_at_cusps' := hzero hφ_cusp }, Subtype.ext hf⟩⟩

@[simp]
theorem modularFormEquivRiemannRochSpace_apply {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) {k : ℤ} (hk : 0 ≤ k)
    (e : ModularForm (Γ.map (mapGL ℝ)) k) (he : e ≠ 0)
    (f : ModularForm (Γ.map (mapGL ℝ)) k) :
    ((modularFormEquivRiemannRochSpace hΓ hk e he f :
      riemannRochSpace (divisorOfModularForm hΓ hk e he)) :
      MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient) =
      quotMeromorphic hΓ f e := by rfl

@[simp]
theorem cuspFormEquivRiemannRochSpace_apply {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) {k : ℤ} (hk : 0 ≤ k)
    (e : ModularForm (Γ.map (mapGL ℝ)) k) (he : e ≠ 0)
    (f : CuspForm (Γ.map (mapGL ℝ)) k) :
    ((cuspFormEquivRiemannRochSpace hΓ hk e he f :
      riemannRochSpace (divisorOfModularForm hΓ hk e he - cuspDivisor Γ)) :
      MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient) =
      quotMeromorphic hΓ (CuspForm.toModularFormₗ f) e := by rfl

end PaperLib.VectorValuedModular
