module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_1P3.WeakAlgBidual
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import PaperLib.Analysis.LocallyConvex.Bornological
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.LocallyConvex.Bounded
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.LocallyConvex.Bipolar

/-!
# Strong, Directional, and Weak Differentiability into Locally Convex Spaces

This module develops Fréchet, directional (Gâteaux), and weak differentiability for maps
`f : V → E` from a normed space `V` over `k ∈ {ℝ, ℂ}` into a Hausdorff locally convex topological
vector space `E` over `𝕜 ∈ {ℝ, ℂ}` (with `[NormedAlgebra k 𝕜]`, covering `(ℝ, ℝ)`, `(ℝ, ℂ)`, and
`(ℂ, ℂ)` simultaneously).

## Main declarations

- `LocallyConvex.HasLcsFDerivAt`, `LocallyConvex.LcsDifferentiableAt`,
  `LocallyConvex.LcsDifferentiableOn`, `LocallyConvex.LcsContDiffOn`: strong Fréchet
  differentiability and continuous differentiability in the given locally convex topology of `E`,
  matching Mathlib's `HasFDerivAt` on normed spaces
  (`LocallyConvex.hasLcsFDerivAt_iff_hasFDerivAt`).
- `LocallyConvex.HasLcsLineDerivAt`, `LocallyConvex.HasWeakLineDerivAt`,
  `LocallyConvex.WeaklyDiffInDirAt`, `LocallyConvex.WeaklyDiffInDirOn`,
  `LocallyConvex.weakLineDeriv`, `LocallyConvex.GateauxDiffWithinAlgBidualOn`,
  `LocallyConvex.GateauxDiffOn`: strong and weak directional derivatives and Gâteaux
  differentiability within `(E')*` and in `E`.
- `LocallyConvex.WeaklyDiffAt`, `LocallyConvex.WeaklyDiffOn`, `LocallyConvex.weakFDeriv`,
  `LocallyConvex.WeaklyContDiffOn`, `LocallyConvex.weaklyContDiffOn_iff_forall_contDiffOn`:
  weak Fréchet differentiability and weak `C¹` regularity.
- `LocallyConvex.WeaklyDiffAt.continuousAt`, `LocallyConvex.WeaklyDiffOn.continuousOn`:
  every weakly differentiable function into a Hausdorff locally convex space is continuous in the
  original topology of `E` (via Mackey's dual boundedness theorem).
- `LocallyConvex.hasLcsFDerivAt_of_weaklyDiffOn_continuousOn`,
  `LocallyConvex.lcsContDiffOn_iff_weaklyDiffOn_continuousOn_evalAlgBidual`:
  a map on an open set of a finite-dimensional normed space is strongly continuously differentiable
  if and only if it is weakly differentiable with `E`-valued continuous weak differential (via the
  bipolar theorem and mean value inequality).
-/

@[expose] public section

open Bornology Filter Set Topology
open scoped ComplexOrder Pointwise

namespace LocallyConvex

/-! ### Strong Fréchet differentiability in locally convex spaces -/

section StrongDiffDefs

variable {k V E : Type*} [NontriviallyNormedField k]
  [NormedAddCommGroup V] [NormedSpace k V]
  [AddCommGroup E] [Module ℝ E] [Module k E] [TopologicalSpace E]

variable (k) in
/-- `f : V → E` has strong Fréchet derivative `L : V →L[k] E` at `ξ` in the topology of `E` if
`‖h‖⁻¹ • (f (ξ + h) - f ξ - L h) → 0` in `E` as `h → 0`, `h ≠ 0`. -/
def HasLcsFDerivAt (f : V → E) (L : V →L[k] E) (ξ : V) : Prop :=
  Tendsto (fun h : V ↦ (‖h‖⁻¹ : ℝ) • (f (ξ + h) - f ξ - L h)) (𝓝[≠] 0) (𝓝 0)

variable (k) in
/-- `f : V → E` is strongly differentiable at `ξ` in the topology of `E`. -/
def LcsDifferentiableAt (f : V → E) (ξ : V) : Prop :=
  ∃ L : V →L[k] E, HasLcsFDerivAt k f L ξ

variable (k) in
/-- `f : V → E` is strongly differentiable at every point of `Ω`. -/
def LcsDifferentiableOn (f : V → E) (Ω : Set V) : Prop :=
  ∀ ξ ∈ Ω, LcsDifferentiableAt k f ξ

variable (k) in
/-- `f : V → E` is strongly continuously differentiable over `Ω` in the topology of `E` if there
exists `D : V → V →L[k] E` giving the strong Fréchet derivative at every `ξ ∈ Ω` such that
`(ξ₁, ξ₂) ↦ D ξ₁ ξ₂` is jointly continuous on `Ω ×ˢ Set.univ`. -/
def LcsContDiffOn (f : V → E) (Ω : Set V) : Prop :=
  ∃ D : V → V →L[k] E,
    (∀ ξ ∈ Ω, HasLcsFDerivAt k f (D ξ) ξ) ∧
      ContinuousOn (fun p : V × V ↦ D p.1 p.2) (Ω ×ˢ Set.univ)

/-- Definitional characterization of `HasLcsFDerivAt`. -/
theorem hasLcsFDerivAt_iff {f : V → E} {L : V →L[k] E} {ξ : V} :
    HasLcsFDerivAt k f L ξ ↔
      Tendsto (fun h : V ↦ (‖h‖⁻¹ : ℝ) • (f (ξ + h) - f ξ - L h)) (𝓝[≠] 0) (𝓝 0) :=
  Iff.rfl

/-- Definitional characterization of `LcsContDiffOn`. -/
theorem lcsContDiffOn_iff {f : V → E} {Ω : Set V} :
    LcsContDiffOn k f Ω ↔
      ∃ D : V → V →L[k] E,
        (∀ ξ ∈ Ω, HasLcsFDerivAt k f (D ξ) ξ) ∧
          ContinuousOn (fun p : V × V ↦ D p.1 p.2) (Ω ×ˢ Set.univ) :=
  Iff.rfl

/-- `LcsContDiffOn` implies `LcsDifferentiableOn`. -/
theorem LcsContDiffOn.lcsDifferentiableOn {f : V → E} {Ω : Set V} (hf : LcsContDiffOn k f Ω) :
    LcsDifferentiableOn k f Ω :=
  let ⟨D, hD, _⟩ := hf
  fun ξ hξ ↦ ⟨D ξ, hD ξ hξ⟩

/-- `LcsContDiffOn` is monotone with respect to subset inclusion. -/
theorem LcsContDiffOn.mono {f : V → E} {Ω₁ Ω₂ : Set V} (hf : LcsContDiffOn k f Ω₂)
    (hsub : Ω₁ ⊆ Ω₂) : LcsContDiffOn k f Ω₁ :=
  let ⟨D, hD, hcont⟩ := hf
  ⟨D, fun ξ hξ ↦ hD ξ (hsub hξ), hcont.mono (Set.prod_mono_left hsub)⟩

/-- Local congruence for `HasLcsFDerivAt`. -/
theorem HasLcsFDerivAt.congr_of_eventuallyEq {f g : V → E} {L : V →L[k] E} {ξ : V}
    (hf : HasLcsFDerivAt k f L ξ) (heq : f =ᶠ[𝓝 ξ] g) : HasLcsFDerivAt k g L ξ := by
  have h0 : f ξ = g ξ := heq.self_of_nhds
  have hshift : ∀ᶠ h : V in 𝓝[≠] 0, f (ξ + h) = g (ξ + h) := by
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    have hadd : Tendsto (fun h : V ↦ ξ + h) (𝓝 0) (𝓝 ξ) := by
      have h1 : Tendsto (fun h : V ↦ ξ + h) (𝓝 0) (𝓝 (ξ + 0)) :=
        (tendsto_const_nhds (x := ξ)).add tendsto_id
      simpa using h1
    exact hadd.eventually heq
  refine Tendsto.congr' ?_ hf
  filter_upwards [hshift] with h hh
  rw [hh, h0]

variable (k) in
/-- Strong directional differentiability in `E`: `h⁻¹ • (f (ξ₁ + h • ξ₂) - f ξ₁) → v` in the given
topology of `E` as `h → 0`, `h ∈ k \ {0}`. -/
def HasLcsLineDerivAt (f : V → E) (v : E) (ξ₁ ξ₂ : V) : Prop :=
  Tendsto (fun h : k ↦ h⁻¹ • (f (ξ₁ + h • ξ₂) - f ξ₁)) (𝓝[≠] 0) (𝓝 v)

end StrongDiffDefs

section StrongDiffProps

variable {k V E : Type*} [RCLike k]
  [NormedAddCommGroup V] [NormedSpace k V]
  [AddCommGroup E] [Module ℝ E] [Module k E] [TopologicalSpace E]

/-- Strong Fréchet differentiability in `E` agrees with Mathlib's `HasFDerivAt` whenever `E` is
a normed space. -/
theorem hasLcsFDerivAt_iff_hasFDerivAt {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedSpace k E'] {f : V → E'} {L : V →L[k] E'} {ξ : V} :
    HasLcsFDerivAt k f L ξ ↔ HasFDerivAt f L ξ := by
  rw [HasLcsFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  constructor
  · intro h c hc
    rw [Metric.tendsto_nhds] at h
    have h' := eventually_nhdsWithin_iff.mp (h c hc)
    filter_upwards [h'] with y hy
    by_cases hy0 : y = 0
    · simp [hy0]
    · have hlt := hy hy0
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hy0),
        inv_mul_lt_iff₀ (norm_pos_iff.mpr hy0)] at hlt
      exact hlt.le.trans_eq (mul_comm _ _)
  · intro h
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h' := (h (half_pos hε)).filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))
    filter_upwards [h', self_mem_nhdsWithin] with y hy hy0
    have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hypos]
    calc ‖y‖⁻¹ * ‖f (ξ + y) - f ξ - L y‖
        ≤ ‖y‖⁻¹ * (ε / 2 * ‖y‖) := mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hypos.le)
      _ = ε / 2 := by field_simp [hypos.ne']
      _ < ε := half_lt_self hε

/-- A strong Fréchet derivative gives the strong directional derivative along every direction. -/
theorem HasLcsFDerivAt.hasLcsLineDerivAt [IsTopologicalAddGroup E] [ContinuousSMul k E]
    [IsScalarTower ℝ k E] {f : V → E} {L : V →L[k] E} {ξ₁ : V}
    (hf : HasLcsFDerivAt k f L ξ₁) (ξ₂ : V) :
    HasLcsLineDerivAt k f (L ξ₂) ξ₁ ξ₂ := by
  by_cases hξ₂ : ξ₂ = 0
  · subst hξ₂
    simp only [HasLcsLineDerivAt, smul_zero, add_zero, sub_self, map_zero]
    exact tendsto_const_nhds
  · have hpos : 0 < ‖ξ₂‖ := norm_pos_iff.mpr hξ₂
    have hmap : Tendsto (fun h : k ↦ h • ξ₂) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hcont : Tendsto (fun h : k ↦ h • ξ₂) (𝓝 0) (𝓝 ((0 : k) • ξ₂)) :=
          (continuous_id.smul continuous_const).continuousAt
        simpa using hcont.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with h hh
        exact smul_ne_zero hh hξ₂
    have hcomp : Tendsto (fun h : k ↦ (‖h • ξ₂‖⁻¹ : ℝ) • (f (ξ₁ + h • ξ₂) - f ξ₁ - L (h • ξ₂)))
        (𝓝[≠] 0) (𝓝 0) := hf.comp hmap
    have hzero : Tendsto (fun h : k ↦
        (if h = 0 then (0 : k) else ((‖h‖ * ‖ξ₂‖ : ℝ) : k) * h⁻¹) •
          ((‖h • ξ₂‖⁻¹ : ℝ) • (f (ξ₁ + h • ξ₂) - f ξ₁ - L (h • ξ₂)))) (𝓝[≠] 0) (𝓝 0) := by
      rw [HasBasis.tendsto_right_iff (nhds_basis_balanced k E)]
      rintro U ⟨hU_nhds, hU_bal⟩
      have hU_mem : ∀ᶠ h : k in 𝓝[≠] 0,
          (‖h • ξ₂‖⁻¹ : ℝ) • (f (ξ₁ + h • ξ₂) - f ξ₁ - L (h • ξ₂)) ∈
            ((‖ξ₂‖⁻¹ : ℝ) : k) • U := by
        have hsmul_nhds : (((‖ξ₂‖⁻¹ : ℝ) : k) • U) ∈ 𝓝 (0 : E) := by
          have hne : ((‖ξ₂‖⁻¹ : ℝ) : k) ≠ 0 := by
            exact_mod_cast (inv_ne_zero hpos.ne')
          exact set_smul_mem_nhds_zero_iff hne |>.mpr hU_nhds
        exact hcomp hsmul_nhds
      filter_upwards [hU_mem, self_mem_nhdsWithin] with h hh hh0
      have hh0' : h ≠ 0 := hh0
      rcases hh with ⟨u, huU, hu_eq⟩
      simp only [hh0', ↓reduceIte]
      rw [← hu_eq, ← smul_assoc]
      have hnorm : ‖(((‖h‖ * ‖ξ₂‖ : ℝ) : k) * h⁻¹) * ((‖ξ₂‖⁻¹ : ℝ) : k)‖ ≤ 1 := by
        rw [norm_mul, norm_mul, RCLike.norm_ofReal, norm_inv, RCLike.norm_ofReal,
          abs_of_pos (mul_pos (norm_pos_iff.mpr hh0') hpos), abs_of_pos (inv_pos.mpr hpos)]
        field_simp [norm_ne_zero_iff.mpr hh0', hpos.ne']
        exact le_rfl
      exact hU_bal _ hnorm (Set.smul_mem_smul_set huU)
    have hsub : Tendsto (fun h : k ↦ h⁻¹ • (f (ξ₁ + h • ξ₂) - f ξ₁) - L ξ₂) (𝓝[≠] 0) (𝓝 0) := by
      refine hzero.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hh' : h ≠ 0 := hh
      simp only [hh', ↓reduceIte, norm_smul, map_smul]
      rw [RCLike.real_smul_eq_coe_smul (K := k), ← smul_assoc, smul_eq_mul,
        mul_assoc, mul_comm h⁻¹, ← mul_assoc, ← RCLike.ofReal_mul,
        mul_inv_cancel₀ (mul_ne_zero (norm_ne_zero_iff.mpr hh') hpos.ne'),
        RCLike.ofReal_one, one_mul, smul_sub, ← smul_assoc, smul_eq_mul,
        inv_mul_cancel₀ hh', one_smul]
    rw [HasLcsLineDerivAt]
    simpa using hsub.add (tendsto_const_nhds (x := L ξ₂))

/-- Strong Fréchet derivatives are unique in any Hausdorff topological vector space. -/
theorem HasLcsFDerivAt.unique [IsTopologicalAddGroup E] [ContinuousSMul k E]
    [IsScalarTower ℝ k E] [T2Space E] {f : V → E} {L₁ L₂ : V →L[k] E} {ξ : V}
    (h₁ : HasLcsFDerivAt k f L₁ ξ) (h₂ : HasLcsFDerivAt k f L₂ ξ) : L₁ = L₂ := by
  ext v
  exact tendsto_nhds_unique (h₁.hasLcsLineDerivAt v) (h₂.hasLcsLineDerivAt v)

/-- Post-composition of a strongly Fréchet differentiable map with a continuous `k`-linear map. -/
theorem HasLcsFDerivAt.comp_continuousLinearMap {F : Type*} [AddCommGroup F] [Module ℝ F]
    [Module k F] [IsScalarTower ℝ k F] [IsScalarTower ℝ k E] [TopologicalSpace F]
    {f : V → E} {L : V →L[k] E} {ξ : V} (hf : HasLcsFDerivAt k f L ξ) (T : E →L[k] F) :
    HasLcsFDerivAt k (T ∘ f) (T.comp L) ξ := by
  have hT0 : Tendsto T (𝓝 0) (𝓝 0) := by
    simpa using (T.continuous.continuousAt (x := (0 : E))).tendsto
  refine (hT0.comp hf).congr fun h ↦ ?_
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply]
  rw [RCLike.real_smul_eq_coe_smul (K := k), map_smul, map_sub, map_sub,
    ← RCLike.real_smul_eq_coe_smul (K := k)]

/-- Strong Fréchet differentiability at `ξ` implies continuity at `ξ` in `E`. -/
theorem HasLcsFDerivAt.continuousAt [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {f : V → E} {L : V →L[k] E} {ξ : V} (hf : HasLcsFDerivAt k f L ξ) :
    ContinuousAt f ξ := by
  have hrem_ne : Tendsto (fun h : V ↦ f (ξ + h) - f ξ - L h) (𝓝[≠] 0) (𝓝 0) := by
    have hmul : Tendsto (fun h : V ↦ ‖h‖ • ((‖h‖⁻¹ : ℝ) • (f (ξ + h) - f ξ - L h)))
        (𝓝[≠] 0) (𝓝 0) := by
      simpa using (continuous_norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).smul hf
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [← smul_assoc, smul_eq_mul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hh), one_smul]
  have hrem : Tendsto (fun h : V ↦ f (ξ + h) - f ξ - L h) (𝓝 0) (𝓝 0) := by
    rw [Filter.tendsto_def]
    intro U hU
    have hU_ne : (fun h : V ↦ f (ξ + h) - f ξ - L h) ⁻¹' U ∈ 𝓝[≠] 0 := hrem_ne hU
    rw [mem_nhdsWithin] at hU_ne
    rcases hU_ne with ⟨A, hA_open, h0A, hAU⟩
    refine Filter.mem_of_superset (hA_open.mem_nhds h0A) fun h hh ↦ ?_
    by_cases hh0 : h = 0
    · subst hh0
      simpa using mem_of_mem_nhds hU
    · exact hAU ⟨hh, hh0⟩
  have hL : Tendsto (fun h : V ↦ L h) (𝓝 0) (𝓝 0) := by
    simpa using (L.continuous.continuousAt (x := (0 : V))).tendsto
  have hdiff : Tendsto (fun h : V ↦ f (ξ + h) - f ξ) (𝓝 0) (𝓝 0) := by
    simpa using hrem.add hL
  have hadd : Tendsto (fun h : V ↦ f (ξ + h)) (𝓝 0) (𝓝 (f ξ)) := by
    simpa using hdiff.add (tendsto_const_nhds (x := f ξ))
  have hsub : Tendsto (fun y : V ↦ y - ξ) (𝓝 ξ) (𝓝 0) := by
    have h1 : Tendsto (fun y : V ↦ y - ξ) (𝓝 ξ) (𝓝 (ξ - ξ)) :=
      tendsto_id.sub (tendsto_const_nhds (x := ξ))
    simpa using h1
  simpa [ContinuousAt] using (hadd.comp hsub).congr fun y ↦ by simp

/-- Constant maps have zero strong Fréchet derivative. -/
theorem hasLcsFDerivAt_const (c : E) (ξ : V) :
    HasLcsFDerivAt k (fun _ : V ↦ c) (0 : V →L[k] E) ξ :=
  tendsto_const_nhds.congr fun h ↦ by simp

/-- Addition of strongly Fréchet differentiable maps. -/
theorem HasLcsFDerivAt.add [IsTopologicalAddGroup E] {f g : V → E} {Lf Lg : V →L[k] E} {ξ : V}
    (hf : HasLcsFDerivAt k f Lf ξ) (hg : HasLcsFDerivAt k g Lg ξ) :
    HasLcsFDerivAt k (fun x ↦ f x + g x) (Lf + Lg) ξ := by
  have h := Tendsto.add hf hg
  rw [add_zero] at h
  refine h.congr fun y ↦ ?_
  rw [← smul_add]
  congr 1
  change (f (ξ + y) - f ξ - Lf y) + (g (ξ + y) - g ξ - Lg y) =
    f (ξ + y) + g (ξ + y) - (f ξ + g ξ) - (Lf y + Lg y)
  abel

/-- Negation of a strongly Fréchet differentiable map. -/
theorem HasLcsFDerivAt.neg [IsTopologicalAddGroup E] {f : V → E} {L : V →L[k] E} {ξ : V}
    (hf : HasLcsFDerivAt k f L ξ) :
    HasLcsFDerivAt k (fun x ↦ -f x) (-L) ξ := by
  have h := Tendsto.neg hf
  rw [neg_zero] at h
  refine h.congr fun y ↦ ?_
  rw [← smul_neg]
  congr 1
  change -(f (ξ + y) - f ξ - L y) = -f (ξ + y) - -f ξ - -(L y)
  abel

/-- Subtraction of strongly Fréchet differentiable maps. -/
theorem HasLcsFDerivAt.sub [IsTopologicalAddGroup E] {f g : V → E} {Lf Lg : V →L[k] E} {ξ : V}
    (hf : HasLcsFDerivAt k f Lf ξ) (hg : HasLcsFDerivAt k g Lg ξ) :
    HasLcsFDerivAt k (fun x ↦ f x - g x) (Lf - Lg) ξ := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Constant scalar multiple of a strongly Fréchet differentiable map. -/
theorem HasLcsFDerivAt.const_smul {𝕜 : Type*} [CommRing 𝕜] [Module 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    [SMulCommClass k 𝕜 E] [ContinuousConstSMul 𝕜 E] {f : V → E} {L : V →L[k] E} {ξ : V} (c : 𝕜)
    (hf : HasLcsFDerivAt k f L ξ) :
    HasLcsFDerivAt k (fun x ↦ c • f x) (c • L) ξ := by
  have h := Tendsto.const_smul hf c
  rw [smul_zero] at h
  refine h.congr fun y ↦ ?_
  rw [← smul_comm]
  congr 1
  change c • (f (ξ + y) - f ξ - L y) = c • f (ξ + y) - c • f ξ - c • L y
  simp only [smul_sub]

end StrongDiffProps

/-! ### Weak directional, Gâteaux, and weak Fréchet differentiability -/

section WeakDiffDefs

variable {k 𝕜 V E : Type*} [RCLike k] [RCLike 𝕜] [NormedAlgebra k 𝕜]
  [NormedAddCommGroup V] [NormedSpace k V]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

variable (k 𝕜) in
/-- `f : V → E` has weak directional derivative `L : WeakAlgBidual 𝕜 E` at `ξ₁` along `ξ₂` if the
difference quotients `h⁻¹ • evalAlgBidual 𝕜 E (f (ξ₁ + h • ξ₂) - f ξ₁)` converge to `L` in
`((E')*, σ((E')*, E'))` as `h → 0`, `h ∈ k \ {0}`. -/
def HasWeakLineDerivAt (f : V → E) (L : WeakAlgBidual 𝕜 E) (ξ₁ ξ₂ : V) : Prop :=
  Tendsto (fun h : k ↦ h⁻¹ • evalAlgBidual 𝕜 E (f (ξ₁ + h • ξ₂) - f ξ₁)) (𝓝[≠] 0) (𝓝 L)

variable (k 𝕜) in
/-- `f : V → E` is weakly differentiable at `ξ₁` in the direction `ξ₂` (within `(E')*`). -/
def WeaklyDiffInDirAt (f : V → E) (ξ₁ ξ₂ : V) : Prop :=
  ∃ L : WeakAlgBidual 𝕜 E, HasWeakLineDerivAt k 𝕜 f L ξ₁ ξ₂

variable (k 𝕜) in
/-- `f : V → E` is weakly differentiable in the direction `ξ₂` over `Ω`. -/
def WeaklyDiffInDirOn (f : V → E) (Ω : Set V) (ξ₂ : V) : Prop :=
  ∀ ξ₁ ∈ Ω, WeaklyDiffInDirAt k 𝕜 f ξ₁ ξ₂

variable (k 𝕜) in
/-- The weak directional derivative of `f` at `ξ₁` along `ξ₂` as an element of `(E')*`
(`0` if it does not exist). -/
noncomputable def weakLineDeriv (f : V → E) (ξ₁ ξ₂ : V) : WeakAlgBidual 𝕜 E := by
  classical
  exact if h : WeaklyDiffInDirAt k 𝕜 f ξ₁ ξ₂ then Classical.choose h else 0

variable (k 𝕜) in
/-- `f : V → E` is Gâteaux-differentiable over `Ω` within `(E')*` if every directional difference
quotient converges in `((E')*, σ((E')*, E'))` at every point of `Ω`. -/
def GateauxDiffWithinAlgBidualOn (f : V → E) (Ω : Set V) : Prop :=
  ∀ ξ₁ ∈ Ω, ∀ ξ₂ : V, WeaklyDiffInDirAt k 𝕜 f ξ₁ ξ₂

variable (k) in
/-- `f : V → E` is Gâteaux-differentiable over `Ω` in `E` if every directional difference quotient
converges in the given topology of `E` at every point of `Ω`. -/
def GateauxDiffOn [Module k E] (f : V → E) (Ω : Set V) : Prop :=
  ∀ ξ₁ ∈ Ω, ∀ ξ₂ : V, ∃ v : E, HasLcsLineDerivAt k f v ξ₁ ξ₂

variable (k 𝕜) in
/-- `f : V → E` is weakly differentiable at `ξ₁` if `φ ∘ f : V → 𝕜` is `k`-Fréchet differentiable
at `ξ₁` for every continuous linear functional `φ : StrongDual 𝕜 E`. -/
def WeaklyDiffAt (f : V → E) (ξ₁ : V) : Prop :=
  ∀ φ : StrongDual 𝕜 E, DifferentiableAt k (fun ξ ↦ φ (f ξ)) ξ₁

variable (k 𝕜) in
/-- `f : V → E` is weakly differentiable over `Ω` if it is weakly differentiable at every point
of `Ω`. -/
def WeaklyDiffOn (f : V → E) (Ω : Set V) : Prop :=
  ∀ ξ₁ ∈ Ω, WeaklyDiffAt k 𝕜 f ξ₁

/-- Evaluation characterization of `HasWeakLineDerivAt`: convergence of directional difference
quotients in `((E')*, σ((E')*, E'))` is equivalent to scalar differentiability of
`h ↦ φ (f (ξ₁ + h • ξ₂))` at `0` with derivative `L φ` for every `φ : StrongDual 𝕜 E`. -/
theorem hasWeakLineDerivAt_iff_forall_hasDerivAt {f : V → E} {L : WeakAlgBidual 𝕜 E} {ξ₁ ξ₂ : V} :
    HasWeakLineDerivAt k 𝕜 f L ξ₁ ξ₂ ↔
      ∀ φ : StrongDual 𝕜 E, HasDerivAt (fun h : k ↦ φ (f (ξ₁ + h • ξ₂))) (L φ) 0 := by
  rw [HasWeakLineDerivAt, WeakAlgBidual.tendsto_iff]
  refine forall_congr' fun φ ↦ ?_
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine tendsto_congr fun h ↦ ?_
  simp only [WeakAlgBidual.smul_apply, map_sub, WeakAlgBidual.sub_apply, evalAlgBidual_apply,
    zero_add, zero_smul, add_zero]

/-- Uniqueness of weak directional derivatives in `WeakAlgBidual 𝕜 E`. -/
theorem HasWeakLineDerivAt.unique {f : V → E} {L₁ L₂ : WeakAlgBidual 𝕜 E} {ξ₁ ξ₂ : V}
    (h₁ : HasWeakLineDerivAt k 𝕜 f L₁ ξ₁ ξ₂) (h₂ : HasWeakLineDerivAt k 𝕜 f L₂ ξ₁ ξ₂) :
    L₁ = L₂ :=
  tendsto_nhds_unique h₁ h₂

/-- When `WeaklyDiffInDirAt k 𝕜 f ξ₁ ξ₂` holds, `weakLineDeriv k 𝕜 f ξ₁ ξ₂` is the weak
directional derivative. -/
theorem WeaklyDiffInDirAt.hasWeakLineDerivAt_weakLineDeriv {f : V → E} {ξ₁ ξ₂ : V}
    (h : WeaklyDiffInDirAt k 𝕜 f ξ₁ ξ₂) :
    HasWeakLineDerivAt k 𝕜 f (weakLineDeriv k 𝕜 f ξ₁ ξ₂) ξ₁ ξ₂ := by
  classical
  simpa [weakLineDeriv, dite_eq_left h] using Classical.choose_spec h

/-- Any weak directional derivative equals `weakLineDeriv`. -/
theorem HasWeakLineDerivAt.weakLineDeriv_eq {f : V → E} {L : WeakAlgBidual 𝕜 E} {ξ₁ ξ₂ : V}
    (h : HasWeakLineDerivAt k 𝕜 f L ξ₁ ξ₂) :
    weakLineDeriv k 𝕜 f ξ₁ ξ₂ = L :=
  (WeaklyDiffInDirAt.hasWeakLineDerivAt_weakLineDeriv ⟨L, h⟩).unique h

/-- Strong directional differentiability in `E` implies weak directional differentiability in
`(E')*` with limit `evalAlgBidual 𝕜 E v`. -/
theorem HasLcsLineDerivAt.hasWeakLineDerivAt [Module k E] [IsScalarTower k 𝕜 E]
    {f : V → E} {v : E} {ξ₁ ξ₂ : V} (h : HasLcsLineDerivAt k f v ξ₁ ξ₂) :
    HasWeakLineDerivAt k 𝕜 f (evalAlgBidual 𝕜 E v) ξ₁ ξ₂ := by
  have hc := ((evalAlgBidual 𝕜 E).continuous.continuousAt (x := v)).tendsto.comp h
  refine hc.congr fun t ↦ ?_
  ext φ
  simp [Function.comp_apply]

/-- Existence of a weak directional derivative in `(E')*` is equivalent to scalar differentiability
of `h ↦ φ (f (ξ₁ + h • ξ₂))` at `0` for every `φ : StrongDual 𝕜 E`. -/
theorem weaklyDiffInDirAt_iff_forall_differentiableAt {f : V → E} {ξ₁ ξ₂ : V} :
    WeaklyDiffInDirAt k 𝕜 f ξ₁ ξ₂ ↔
      ∀ φ : StrongDual 𝕜 E, DifferentiableAt k (fun h : k ↦ φ (f (ξ₁ + h • ξ₂))) 0 := by
  constructor
  · rintro ⟨L, hL⟩ φ
    exact ((hasWeakLineDerivAt_iff_forall_hasDerivAt.mp hL) φ).differentiableAt
  · intro h
    let L : WeakAlgBidual 𝕜 E := WeakAlgBidual.ofDual
      { toFun := fun φ ↦ deriv (fun t : k ↦ φ (f (ξ₁ + t • ξ₂))) 0
        map_add' := fun φ ψ ↦ ((h φ).hasDerivAt.fun_add (h ψ).hasDerivAt).deriv
        map_smul' := fun c φ ↦ ((h φ).hasDerivAt.const_smul c).deriv }
    refine ⟨L, hasWeakLineDerivAt_iff_forall_hasDerivAt.mpr fun φ ↦ ?_⟩
    exact (h φ).hasDerivAt

/-- Evaluation formula for `weakLineDeriv` under `WeaklyDiffInDirAt`. -/
theorem WeaklyDiffInDirAt.weakLineDeriv_apply {f : V → E} {ξ₁ ξ₂ : V}
    (h : WeaklyDiffInDirAt k 𝕜 f ξ₁ ξ₂) (φ : StrongDual 𝕜 E) :
    weakLineDeriv k 𝕜 f ξ₁ ξ₂ φ = deriv (fun t : k ↦ φ (f (ξ₁ + t • ξ₂))) 0 :=
  ((hasWeakLineDerivAt_iff_forall_hasDerivAt.mp h.hasWeakLineDerivAt_weakLineDeriv) φ).deriv.symm

variable (k 𝕜) in
/-- The weak Fréchet differential `Df(ξ₁, ξ₂) ∈ (E')*` of a weakly differentiable function `f`
(`0` if `f` is not weakly differentiable at `ξ₁`). -/
noncomputable def weakFDeriv (f : V → E) (ξ₁ ξ₂ : V) : WeakAlgBidual 𝕜 E := by
  classical
  exact if h : WeaklyDiffAt k 𝕜 f ξ₁ then
    WeakAlgBidual.ofDual
      { toFun := fun φ ↦ fderiv k (fun ξ ↦ φ (f ξ)) ξ₁ ξ₂
        map_add' := fun φ ψ ↦ by
          have hsum := ((h φ).hasFDerivAt.fun_add (h ψ).hasFDerivAt).fderiv
          have happ := congrArg (fun T : V →L[k] 𝕜 ↦ T ξ₂) hsum
          simpa using happ
        map_smul' := fun c φ ↦ by
          have hsmul : HasFDerivAt (fun ξ ↦ c • φ (f ξ))
              (c • fderiv k (fun ξ ↦ φ (f ξ)) ξ₁) ξ₁ :=
            (h φ).hasFDerivAt.const_smul c
          have happ := congrArg (fun T : V →L[k] 𝕜 ↦ T ξ₂) hsmul.fderiv
          simpa using happ }
  else 0

/-- Evaluation formula for `weakFDeriv` at a point of weak differentiability. -/
theorem WeaklyDiffAt.weakFDeriv_apply {f : V → E} {ξ₁ : V} (h : WeaklyDiffAt k 𝕜 f ξ₁)
    (ξ₂ : V) (φ : StrongDual 𝕜 E) :
    weakFDeriv k 𝕜 f ξ₁ ξ₂ φ = fderiv k (fun ξ ↦ φ (f ξ)) ξ₁ ξ₂ := by
  classical
  simp [weakFDeriv, dite_eq_left h]

/-- `weakFDeriv k 𝕜 f ξ₁` is additive in the direction argument `ξ₂`. -/
theorem weakFDeriv_add_dir {f : V → E} (ξ₁ v w : V) :
    weakFDeriv k 𝕜 f ξ₁ (v + w) = weakFDeriv k 𝕜 f ξ₁ v + weakFDeriv k 𝕜 f ξ₁ w := by
  classical
  by_cases h : WeaklyDiffAt k 𝕜 f ξ₁
  · ext φ
    simp [h.weakFDeriv_apply, map_add]
  · simp [weakFDeriv, dite_eq_right h]

/-- `weakFDeriv k 𝕜 f ξ₁` is `k`-homogeneous in the direction argument `ξ₂`. -/
theorem weakFDeriv_smul_dir {f : V → E} (ξ₁ : V) (c : k) (v : V) :
    weakFDeriv k 𝕜 f ξ₁ (c • v) = c • weakFDeriv k 𝕜 f ξ₁ v := by
  classical
  by_cases h : WeaklyDiffAt k 𝕜 f ξ₁
  · ext φ
    simp [h.weakFDeriv_apply, map_smul]
  · simp [weakFDeriv, dite_eq_right h]

/-- `weakFDeriv k 𝕜 f ξ₁` vanishes at direction `0`. -/
@[simp, grind =]
theorem weakFDeriv_zero_dir {f : V → E} (ξ₁ : V) :
    weakFDeriv k 𝕜 f ξ₁ 0 = 0 := by
  classical
  by_cases h : WeaklyDiffAt k 𝕜 f ξ₁
  · ext φ
    simp [h.weakFDeriv_apply]
  · simp [weakFDeriv, dite_eq_right h]

/-- `weakFDeriv k 𝕜 f ξ₁` distributes over finite sums in the direction argument. -/
theorem weakFDeriv_sum_dir {ι : Type*} (s : Finset ι) {f : V → E} (ξ₁ : V) (v : ι → V) :
    weakFDeriv k 𝕜 f ξ₁ (∑ i ∈ s, v i) = ∑ i ∈ s, weakFDeriv k 𝕜 f ξ₁ (v i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, weakFDeriv_add_dir, Finset.sum_insert ha, ih]

/-- Weak Fréchet differentiability at `ξ₁` implies weak directional differentiability along every
direction `ξ₂`, with `weakLineDeriv = weakFDeriv`. -/
theorem WeaklyDiffAt.hasWeakLineDerivAt {f : V → E} {ξ₁ : V} (hf : WeaklyDiffAt k 𝕜 f ξ₁)
    (ξ₂ : V) :
    HasWeakLineDerivAt k 𝕜 f (weakFDeriv k 𝕜 f ξ₁ ξ₂) ξ₁ ξ₂ := by
  rw [hasWeakLineDerivAt_iff_forall_hasDerivAt]
  intro φ
  have hline : HasDerivAt (fun t : k ↦ ξ₁ + t • ξ₂) ξ₂ 0 := by
    have h1 := (hasDerivAt_const (0 : k) ξ₁).fun_add ((hasDerivAt_id (0 : k)).smul_const ξ₂)
    simpa using h1
  have hcomp : HasDerivAt (fun t : k ↦ φ (f (ξ₁ + t • ξ₂)))
      (fderiv k (fun ξ ↦ φ (f ξ)) ξ₁ ξ₂) 0 := by
    have h0 : ξ₁ + (0 : k) • ξ₂ = ξ₁ := by simp
    have hf0 : HasFDerivAt (fun ξ ↦ φ (f ξ)) (fderiv k (fun ξ ↦ φ (f ξ)) ξ₁)
        (ξ₁ + (0 : k) • ξ₂) := by
      simpa [h0] using (hf φ).hasFDerivAt
    exact hf0.comp_hasDerivAt (0 : k) hline
  simpa [hf.weakFDeriv_apply] using hcomp

/-- At a point of weak Fréchet differentiability, `weakLineDeriv` coincides with `weakFDeriv`. -/
theorem WeaklyDiffAt.weakLineDeriv_eq_weakFDeriv {f : V → E} {ξ₁ : V} (hf : WeaklyDiffAt k 𝕜 f ξ₁)
    (ξ₂ : V) :
    weakLineDeriv k 𝕜 f ξ₁ ξ₂ = weakFDeriv k 𝕜 f ξ₁ ξ₂ :=
  (hf.hasWeakLineDerivAt ξ₂).weakLineDeriv_eq

/-- Weak differentiability on an open set `Ω` is equivalent to `DifferentiableOn k (φ ∘ f) Ω` for
every `φ : StrongDual 𝕜 E`. -/
theorem weaklyDiffOn_iff_forall_differentiableOn {f : V → E} {Ω : Set V} (hΩ : IsOpen Ω) :
    WeaklyDiffOn k 𝕜 f Ω ↔ ∀ φ : StrongDual 𝕜 E, DifferentiableOn k (fun ξ ↦ φ (f ξ)) Ω := by
  constructor
  · intro hf φ ξ hξ
    exact (hf ξ hξ φ).differentiableWithinAt
  · intro hf ξ hξ φ
    exact (hf φ).differentiableAt (hΩ.mem_nhds hξ)

variable (k 𝕜) in
/-- `f : V → E` is weakly continuously differentiable over `Ω` if it is weakly differentiable over
`Ω` and its weak differential `weakFDeriv k 𝕜 f : Ω × V → ((E')*, σ((E')*, E'))` is jointly
continuous on `Ω ×ˢ Set.univ`. -/
def WeaklyContDiffOn (f : V → E) (Ω : Set V) : Prop :=
  WeaklyDiffOn k 𝕜 f Ω ∧
    ContinuousOn (fun p : V × V ↦ weakFDeriv k 𝕜 f p.1 p.2) (Ω ×ˢ Set.univ)

/-- On an open set of a finite-dimensional normed space `V`, weak continuous differentiability of
`f` is equivalent to `ContDiffOn k 1 (φ ∘ f) Ω` for every `φ : StrongDual 𝕜 E`. -/
theorem weaklyContDiffOn_iff_forall_contDiffOn [FiniteDimensional k V]
    {f : V → E} {Ω : Set V} (hΩ : IsOpen Ω) :
    WeaklyContDiffOn k 𝕜 f Ω ↔ ∀ φ : StrongDual 𝕜 E, ContDiffOn k 1 (fun ξ ↦ φ (f ξ)) Ω := by
  constructor
  · rintro ⟨hdiff, hcont⟩ φ
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
    refine ⟨fun ξ hξ ↦ (hdiff ξ hξ φ).differentiableWithinAt, by simp, ?_⟩
    change ContDiffOn k 0 (fderiv k (fun ξ ↦ φ (f ξ))) Ω
    rw [contDiffOn_clm_apply (n := 0)]
    intro v
    rw [contDiffOn_zero]
    have hcont_φ := (WeakAlgBidual.continuousOn_iff.mp hcont) φ
    have hslice : ContinuousOn (fun ξ : V ↦ weakFDeriv k 𝕜 f ξ v φ) Ω :=
      hcont_φ.comp (continuousOn_id.prodMk continuousOn_const) fun ξ hξ ↦ ⟨hξ, mem_univ v⟩
    refine hslice.congr fun ξ hξ ↦ ?_
    exact ((hdiff ξ hξ).weakFDeriv_apply v φ).symm
  · intro hC1
    have hdiff : WeaklyDiffOn k 𝕜 f Ω := fun ξ hξ φ ↦
      ((hC1 φ).differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hξ)
    refine ⟨hdiff, WeakAlgBidual.continuousOn_iff.mpr fun φ ↦ ?_⟩
    have hfderiv_cont : ContinuousOn (fderiv k (fun ξ ↦ φ (f ξ))) Ω := by
      have h := ((contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hΩ).mp (hC1 φ)).2.2
      rwa [contDiffOn_zero] at h
    have hfst : ContinuousOn (fun p : V × V ↦ fderiv k (fun ξ ↦ φ (f ξ)) p.1) (Ω ×ˢ Set.univ) :=
      hfderiv_cont.comp continuousOn_fst (fun _ hp ↦ hp.1)
    have heval : ContinuousOn (fun p : V × V ↦ fderiv k (fun ξ ↦ φ (f ξ)) p.1 p.2)
        (Ω ×ˢ Set.univ) :=
      hfst.clm_apply continuousOn_snd
    refine heval.congr fun p hp ↦ ?_
    exact (hdiff p.1 hp.1).weakFDeriv_apply p.2 φ

/-- Strong Fréchet differentiability implies weak Fréchet differentiability with
`weakFDeriv k 𝕜 f ξ₁ ξ₂ = evalAlgBidual 𝕜 E (L ξ₂)`. -/
theorem HasLcsFDerivAt.weaklyDiffAt [Module ℝ E] [Module k E] [IsScalarTower k 𝕜 E]
    [IsScalarTower ℝ k E] {f : V → E} {L : V →L[k] E} {ξ₁ : V} (hf : HasLcsFDerivAt k f L ξ₁) :
    WeaklyDiffAt k 𝕜 f ξ₁ ∧
      ∀ ξ₂ : V, weakFDeriv k 𝕜 f ξ₁ ξ₂ = evalAlgBidual 𝕜 E (L ξ₂) := by
  have hφ : ∀ φ : StrongDual 𝕜 E,
      HasFDerivAt (fun ξ ↦ φ (f ξ)) ((φ.restrictScalars k).comp L) ξ₁ := fun φ ↦
    hasLcsFDerivAt_iff_hasFDerivAt.mp (hf.comp_continuousLinearMap (φ.restrictScalars k))
  have hw : WeaklyDiffAt k 𝕜 f ξ₁ := fun φ ↦ (hφ φ).differentiableAt
  refine ⟨hw, fun ξ₂ ↦ ?_⟩
  ext φ
  rw [hw.weakFDeriv_apply, (hφ φ).fderiv]
  rfl

end WeakDiffDefs

/-! ### Weak-to-strong continuity and continuous differentiability -/

section WeakToStrong

variable {k 𝕜 V E : Type*} [RCLike k] [RCLike 𝕜] [NormedAlgebra k 𝕜]
  [NormedAddCommGroup V] [NormedSpace k V]
  [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E]

/-- **Weak differentiability implies strong continuity (at a point):** if `f : V → E` is weakly
differentiable at `ξ₀`, then `f` is continuous at `ξ₀` with respect to the original locally convex
topology on `E`. Proved via Mackey's dual boundedness theorem. -/
theorem WeaklyDiffAt.continuousAt {f : V → E} {ξ₀ : V} (hf : WeaklyDiffAt k 𝕜 f ξ₀) :
    ContinuousAt f ξ₀ := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  rw [ContinuousAt, tendsto_iff_seq_tendsto]
  intro u hu
  classical
  let q : ℕ → E := fun n ↦
    if u n = ξ₀ then 0 else (‖u n - ξ₀‖⁻¹ : ℝ) • (f (u n) - f ξ₀)
  have hq_bdd : IsVonNBounded 𝕜 (Set.range q) := by
    rw [Bornology.isVonNBounded_iff_forall_strongDual_isBounded]
    intro φ
    rw [isBounded_iff_forall_norm_le]
    have hdiff := (hf φ).hasFDerivAt
    have hlim := hasFDerivAt_iff_isLittleO_nhds_zero.mp hdiff
    rw [Asymptotics.isLittleO_iff] at hlim
    have hsub_tendsto : Tendsto (fun n ↦ u n - ξ₀) atTop (𝓝 0) := by
      simpa using hu.sub (tendsto_const_nhds (x := ξ₀))
    have hev := hsub_tendsto.eventually (hlim zero_lt_one)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    let L := fderiv k (fun ξ ↦ φ (f ξ)) ξ₀
    let B : ℝ := max (‖L‖ + 1)
      ((Finset.range (N + 1)).sup' ⟨0, by simp⟩ fun n ↦ ‖φ (q n)‖)
    refine ⟨B, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    by_cases hn : N ≤ n
    · have htail : ‖φ (q n)‖ ≤ ‖L‖ + 1 := by
        by_cases hu0 : u n = ξ₀
        · simp only [q, hu0, ↓reduceIte, map_zero, norm_zero]
          positivity
        · have hpos : 0 < ‖u n - ξ₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu0)
          have h1 := hN n hn
          rw [add_sub_cancel] at h1
          have h2 : ‖φ (f (u n)) - φ (f ξ₀)‖ ≤ (‖L‖ + 1) * ‖u n - ξ₀‖ := by
            calc ‖φ (f (u n)) - φ (f ξ₀)‖
                = ‖(φ (f (u n)) - φ (f ξ₀) - L (u n - ξ₀)) + L (u n - ξ₀)‖ := by ring_nf
              _ ≤ ‖φ (f (u n)) - φ (f ξ₀) - L (u n - ξ₀)‖ + ‖L (u n - ξ₀)‖ := norm_add_le _ _
              _ ≤ 1 * ‖u n - ξ₀‖ + ‖L‖ * ‖u n - ξ₀‖ := add_le_add h1 (L.le_opNorm _)
              _ = (‖L‖ + 1) * ‖u n - ξ₀‖ := by ring
          simp only [q, hu0, ↓reduceIte]
          rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul, map_sub, norm_smul,
            RCLike.norm_ofReal, abs_inv, abs_of_pos hpos, inv_mul_le_iff₀ hpos]
          linarith
      exact htail.trans (le_max_left _ _)
    · push Not at hn
      have hmem : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_lt hn)
      have hsup := Finset.le_sup' (f := fun m ↦ ‖φ (q m)‖) hmem
      exact hsup.trans (le_max_right _ _)
  have hq_real : IsVonNBounded ℝ (Set.range q) :=
    Bornology.isVonNBounded_iff_real.mp hq_bdd
  have hnorm_tendsto : Tendsto (fun n ↦ ‖u n - ξ₀‖) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n ↦ u n - ξ₀) atTop (𝓝 0) := by
      simpa using hu.sub (tendsto_const_nhds (x := ξ₀))
    simpa using hsub.norm
  have hsmul := hq_real.smul_tendsto_zero (Eventually.of_forall Set.mem_range_self) hnorm_tendsto
  have hdiff_tendsto : Tendsto (fun n ↦ f (u n) - f ξ₀) atTop (𝓝 0) := by
    refine hsmul.congr fun n ↦ ?_
    change ‖u n - ξ₀‖ • q n = f (u n) - f ξ₀
    by_cases hu0 : u n = ξ₀
    · simp [q, hu0]
    · simp only [q, hu0, ↓reduceIte]
      rw [← smul_assoc, smul_eq_mul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hu0)),
        one_smul]
  simpa [Function.comp_def] using hdiff_tendsto.add (tendsto_const_nhds (x := f ξ₀))

/-- **Weak differentiability implies strong continuity (on a set):** a weakly differentiable map
`f : V → E` on `Ω` is continuous on `Ω` with respect to the original topology of `E`. -/
theorem WeaklyDiffOn.continuousOn {f : V → E} {Ω : Set V} (hf : WeaklyDiffOn k 𝕜 f Ω) :
    ContinuousOn f Ω :=
  fun ξ hξ ↦ (hf ξ hξ).continuousAt.continuousWithinAt

/-- Every zero neighborhood in a locally convex space over `[RCLike 𝕜]` contains a closed
`𝕜`-absolutely convex neighborhood of `0`. -/
private lemma exists_isClosed_absConvex_mem_nhds {U : Set E} (hU : U ∈ 𝓝 (0 : E)) :
    ∃ W ∈ 𝓝 (0 : E), IsClosed W ∧ AbsConvex 𝕜 W ∧ W ⊆ U := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have : LocallyConvexSpace 𝕜 E := LocallyConvexSpace.of_real
  obtain ⟨K, hK_nhds, hK_closed, hKU⟩ := exists_mem_nhds_isClosed_subset hU
  obtain ⟨V₀, ⟨h0V₀, hV₀_open, hV₀_abs⟩, hV₀K⟩ :=
    (nhds_hasBasis_absConvex_open 𝕜 E).mem_iff.mp hK_nhds
  refine ⟨closure V₀, mem_of_superset (hV₀_open.mem_nhds h0V₀) subset_closure, isClosed_closure,
    ?_, (closure_minimal hV₀K hK_closed).trans hKU⟩
  refine ⟨hV₀_abs.1.closure, ?_⟩
  exact convex_RCLike_iff_convex_real.mpr (hV₀_abs.2.lift ℝ).closure

/-- **Weak-to-strong Fréchet differentiability upgrade:** if `f : V → E` is weakly differentiable on
an open subset `Ω` of a finite-dimensional normed space `V`, and its weak differential is realized
by `D : V → V →L[k] E` such that `(ξ, v) ↦ D ξ v` is jointly continuous on `Ω ×ˢ Set.univ`, then
`f` is strongly Fréchet differentiable at every `ξ₁ ∈ Ω` with derivative `D ξ₁`. -/
theorem hasLcsFDerivAt_of_weaklyDiffOn_continuousOn [FiniteDimensional k V]
    [Module k E] [IsScalarTower k 𝕜 E]
    {f : V → E} {Ω : Set V} (hΩ : IsOpen Ω) (hf : WeaklyDiffOn k 𝕜 f Ω)
    {D : V → V →L[k] E}
    (hD_eq : ∀ ξ ∈ Ω, ∀ v : V, evalAlgBidual 𝕜 E (D ξ v) = weakFDeriv k 𝕜 f ξ v)
    (hD_cont : ContinuousOn (fun p : V × V ↦ D p.1 p.2) (Ω ×ˢ Set.univ))
    {ξ₁ : V} (hξ₁ : ξ₁ ∈ Ω) :
    HasLcsFDerivAt k f (D ξ₁) ξ₁ := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have : ProperSpace V := FiniteDimensional.proper k V
  rw [HasLcsFDerivAt, Filter.tendsto_def]
  intro U hU
  obtain ⟨W, hW_nhds, hW_closed, hW_abs, hWU⟩ := exists_isClosed_absConvex_mem_nhds (𝕜 := 𝕜) hU
  let G : V × V → E := fun p ↦ D p.1 p.2 - D ξ₁ p.2
  have hG_cont : ContinuousOn G (Ω ×ˢ Set.univ) :=
    hD_cont.sub (hD_cont.comp (continuousOn_const.prodMk continuousOn_snd)
      fun p _ ↦ ⟨hξ₁, mem_univ p.2⟩)
  have hW_int : interior W ∈ 𝓝 (0 : E) := interior_mem_nhds.mpr hW_nhds
  have htube : ∀ u : V, ∃ r > 0, ∀ z ∈ Metric.ball ξ₁ r, ∀ v ∈ Metric.ball u r,
      z ∈ Ω ∧ G (z, v) ∈ W := by
    intro u
    have hGu : ContinuousAt G (ξ₁, u) :=
      hG_cont.continuousAt ((hΩ.prod isOpen_univ).mem_nhds ⟨hξ₁, mem_univ u⟩)
    have hpre : G ⁻¹' interior W ∈ 𝓝 (ξ₁, u) :=
      hGu.preimage_mem_nhds (by simpa [G] using hW_int)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
    rcases hpre with ⟨A, hA, B, hB, hAB⟩
    obtain ⟨r₁, hr₁, hA'⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hΩ.mem_nhds hξ₁) hA)
    obtain ⟨r₂, hr₂, hB'⟩ := Metric.mem_nhds_iff.mp hB
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun z hz v hv ↦ ?_⟩
    have hz1 := hA' (Metric.ball_subset_ball (min_le_left _ _) hz)
    have hv1 := hB' (Metric.ball_subset_ball (min_le_right _ _) hv)
    exact ⟨hz1.1, interior_subset (hAB (mk_mem_prod hz1.2 hv1))⟩
  choose r hr_pos hr_spec using htube
  obtain ⟨t, _, ht_fin, htcov⟩ := (isCompact_closedBall (0 : V) 1).elim_finite_subcover_image
    (fun u _ ↦ Metric.isOpen_ball)
    (fun u hu ↦ Set.mem_biUnion hu (Metric.mem_ball_self (hr_pos u)))
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hξ₁)
  let tFin : Finset V := ht_fin.toFinset
  have ht_ne : tFin.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0mem : (0 : V) ∈ Metric.closedBall (0 : V) 1 := by simp
    have hmem := htcov h0mem
    simp only [Set.mem_iUnion, exists_prop] at hmem
    rcases hmem with ⟨u₀, hu₀t, _⟩
    have : u₀ ∈ tFin := ht_fin.mem_toFinset.mpr hu₀t
    simp [h] at this
  let δ : ℝ := min δ₀ (tFin.inf' ht_ne r)
  have hδ_pos : 0 < δ := by
    refine lt_min hδ₀_pos ?_
    rw [Finset.lt_inf'_iff]
    intro u _
    exact hr_pos u
  have hδ_spec : ∀ z ∈ Metric.ball ξ₁ δ, z ∈ Ω ∧
      ∀ u ∈ Metric.closedBall (0 : V) 1, D z u - D ξ₁ u ∈ W := by
    intro z hz
    refine ⟨hδ₀ (Metric.ball_subset_ball (min_le_left _ _) hz), fun u hu ↦ ?_⟩
    have hmem := htcov hu
    simp only [Set.mem_iUnion, exists_prop] at hmem
    rcases hmem with ⟨u₀, hu₀t, hu_ball⟩
    have hle : δ ≤ r u₀ :=
      (min_le_right _ _).trans (Finset.inf'_le r (ht_fin.mem_toFinset.mpr hu₀t))
    exact (hr_spec u₀ z (Metric.ball_subset_ball hle hz) u hu_ball).2
  have hball_mem : Metric.ball (0 : V) δ \ {0} ∈ 𝓝[≠] (0 : V) :=
    Filter.inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ_pos)) self_mem_nhdsWithin
  refine Filter.mem_of_superset hball_mem fun h hh ↦ ?_
  have hh0 : h ≠ 0 := hh.2
  have hh_lt : ‖h‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hh.1
  have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
  let w : E := (‖h‖⁻¹ : ℝ) • (f (ξ₁ + h) - f ξ₁ - D ξ₁ h)
  suffices hw : w ∈ W from hWU hw
  have hW_ne : W.Nonempty := ⟨0, mem_of_mem_nhds hW_nhds⟩
  rw [← hW_closed.closure_eq, ← hW_abs.bipolar_eq_closure hW_ne]
  intro φ hφ
  let u : V := (((‖h‖⁻¹ : ℝ) : k)) • h
  have hu_mem : u ∈ Metric.closedBall (0 : V) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, RCLike.norm_ofReal, abs_inv,
      abs_of_pos hh_pos, inv_mul_cancel₀ hh_pos.ne']
  have hhu : ((‖h‖ : ℝ) : k) • u = h := by
    dsimp only [u]
    rw [← smul_assoc, smul_eq_mul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hh_pos.ne',
      RCLike.ofReal_one, one_smul]
  let g : ℝ → 𝕜 := fun s ↦ φ (f (ξ₁ + (s : k) • h)) - (s : 𝕜) * φ (D ξ₁ h)
  have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt g (φ (D (ξ₁ + (s : k) • h) h) - φ (D ξ₁ h)) s := by
    intro s hs
    have hzs : ξ₁ + (s : k) • h ∈ Metric.ball ξ₁ δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, RCLike.norm_ofReal,
        abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left hh_pos.le hs.2).trans_lt hh_lt
    have hzsΩ : ξ₁ + (s : k) • h ∈ Ω := (hδ_spec _ hzs).1
    let : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ k V
    have : IsScalarTower ℝ k V := IsScalarTower.restrictScalars ℝ k V
    have hcurve : HasDerivAt (fun t : ℝ ↦ ξ₁ + (t : k) • h) h s := by
      have hofReal : HasDerivAt (fun t : ℝ ↦ (t : k)) (1 : k) s := by
        simpa using (RCLike.ofRealCLM (K := k)).hasFDerivAt.hasDerivAt
      simpa using (hasDerivAt_const s ξ₁).fun_add (hofReal.smul_const h)
    have hcomp_k : HasFDerivAt (fun z ↦ φ (f z))
        (fderiv k (fun z ↦ φ (f z)) (ξ₁ + (s : k) • h)) (ξ₁ + (s : k) • h) :=
      (hf _ hzsΩ φ).hasFDerivAt
    have hcomp_r := hcomp_k.restrictScalars ℝ
    have h1 := hcomp_r.comp_hasDerivAt s hcurve
    have h1_val : fderiv k (fun z ↦ φ (f z)) (ξ₁ + (s : k) • h) h =
        φ (D (ξ₁ + (s : k) • h) h) := by
      have htmp := congrArg (fun Λ : WeakAlgBidual 𝕜 E ↦ Λ φ) (hD_eq _ hzsΩ h)
      rw [← (hf _ hzsΩ).weakFDeriv_apply h φ]
      exact htmp.symm
    change HasDerivAt (fun t : ℝ ↦ φ (f (ξ₁ + (t : k) • h)))
      (fderiv k (fun z ↦ φ (f z)) (ξ₁ + (s : k) • h) h) s at h1
    rw [h1_val] at h1
    have h2 : HasDerivAt (fun t : ℝ ↦ (t : 𝕜) * φ (D ξ₁ h)) (φ (D ξ₁ h)) s := by
      have hofReal : HasDerivAt (fun t : ℝ ↦ (t : 𝕜)) (1 : 𝕜) s := by
        simpa using (RCLike.ofRealCLM (K := 𝕜)).hasFDerivAt.hasDerivAt
      simpa using hofReal.mul_const (φ (D ξ₁ h))
    exact h1.sub h2
  have hg_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖φ (D (ξ₁ + (s : k) • h) h) - φ (D ξ₁ h)‖ ≤ ‖h‖ := by
    intro s hs
    have hzs : ξ₁ + (s : k) • h ∈ Metric.ball ξ₁ δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, RCLike.norm_ofReal,
        abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left hh_pos.le hs.2).trans_lt hh_lt
    have hmemW : D (ξ₁ + (s : k) • h) u - D ξ₁ u ∈ W := (hδ_spec _ hzs).2 u hu_mem
    have hle1 : ‖φ (D (ξ₁ + (s : k) • h) u - D ξ₁ u)‖ ≤ 1 := hφ _ hmemW
    have hD1 : D (ξ₁ + (s : k) • h) h = ((‖h‖ : ℝ) : k) • D (ξ₁ + (s : k) • h) u := by
      rw [← map_smul, hhu]
    have hD2 : D ξ₁ h = ((‖h‖ : ℝ) : k) • D ξ₁ u := by
      rw [← map_smul, hhu]
    have hrewrite : φ (D (ξ₁ + (s : k) • h) h) - φ (D ξ₁ h) =
        ((‖h‖ : ℝ) : 𝕜) * φ (D (ξ₁ + (s : k) • h) u - D ξ₁ u) := by
      have hsc : ∀ x : E, (((‖h‖ : ℝ) : k)) • x = ((‖h‖ : ℝ) : 𝕜) • x := by
        intro x
        rw [← algebraMap_smul 𝕜 (((‖h‖ : ℝ) : k)) x, ← RCLike.algebraMap_eq_ofReal (K := k),
          ← IsScalarTower.algebraMap_apply ℝ k 𝕜, RCLike.algebraMap_eq_ofReal]
      rw [hD1, hD2, ← map_sub, ← smul_sub, hsc, map_smul, smul_eq_mul]
    rw [hrewrite, norm_mul, RCLike.norm_ofReal, abs_of_pos hh_pos]
    exact mul_le_of_le_one_right hh_pos.le hle1
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hg_deriv s hs).hasDerivWithinAt) hg_bound (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one)
  have hg_diff : g 1 - g 0 = φ (f (ξ₁ + h) - f ξ₁ - D ξ₁ h) := by
    simp only [g, RCLike.ofReal_one, one_smul, one_mul, RCLike.ofReal_zero, zero_smul, add_zero,
      zero_mul, sub_zero, map_sub]
    abel
  rw [hg_diff, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmvt
  change ‖φ w‖ ≤ 1
  dsimp only [w]
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul, norm_smul, RCLike.norm_ofReal,
    abs_inv, abs_of_pos hh_pos, inv_mul_le_iff₀ hh_pos, mul_one]
  exact hmvt

/-- **Characterization of strong continuous differentiability via weak differential:** on an open
subset `Ω` of a finite-dimensional normed space `V`, `f : V → E` is strongly continuously
differentiable over `Ω` if and only if `f` is weakly differentiable over `Ω` and its weak
differential is realized by a map `D : V → V →L[k] E` jointly continuous on `Ω ×ˢ Set.univ`. -/
theorem lcsContDiffOn_iff_weaklyDiffOn_continuousOn_evalAlgBidual [FiniteDimensional k V]
    [Module k E] [IsScalarTower k 𝕜 E] [IsScalarTower ℝ k E]
    {f : V → E} {Ω : Set V} (hΩ : IsOpen Ω) :
    LcsContDiffOn k f Ω ↔
      WeaklyDiffOn k 𝕜 f Ω ∧
        ∃ D : V → V →L[k] E,
          (∀ ξ ∈ Ω, ∀ v : V, evalAlgBidual 𝕜 E (D ξ v) = weakFDeriv k 𝕜 f ξ v) ∧
            ContinuousOn (fun p : V × V ↦ D p.1 p.2) (Ω ×ˢ Set.univ) := by
  constructor
  · rintro ⟨D, hD, hD_cont⟩
    have hw : WeaklyDiffOn k 𝕜 f Ω := fun ξ hξ ↦ (hD ξ hξ).weaklyDiffAt.1
    refine ⟨hw, D, fun ξ hξ v ↦ ((hD ξ hξ).weaklyDiffAt.2 v).symm, hD_cont⟩
  · rintro ⟨hw, D, hD_eq, hD_cont⟩
    exact ⟨D, fun ξ hξ ↦ hasLcsFDerivAt_of_weaklyDiffOn_continuousOn hΩ hw hD_eq hD_cont hξ,
      hD_cont⟩

end WeakToStrong

end LocallyConvex
