/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MicrolocalRadialPropagation.CollarInner

import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import PaperLib.Analysis.MicrolocalRadialPropagation.CoordDiffOp
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Sobolev.BesselPotential.Rellich

/-!
# Weighted $\mathrm{b}$-Sobolev Spaces and Melrose $\mathrm{b}$-Rellich Compactness

Constructs Melrose's constant-order weighted $\mathrm{b}$-Sobolev Hilbert spaces
$H_{\mathrm{b}}^{r, \ell}(X)$ on a compact smooth $(n + 1)$-dimensional manifold with boundary
$(X, \rho)$ equipped with a product collar metric and a finite `BChartAtlas c`:

1. **Compact-support density and nonvanishing multiplier injectivity**: density of compactly
   supported Schwartz functions in $H^r(\mathbb{R}^d, \mathbb{C})$ and injectivity of
   `smulBoundedCLM r g` for every nowhere-vanishing smooth function $g$ with globally bounded
   derivatives.
2. **Constant-order weighted $\mathrm{b}$-Sobolev spaces (`ConstBSobolevSpace`)**: universe-lifted
   closed Hilbert subspace of the finite $\ell^2$-product over interior and log-collar charts,
   with dense injective embedding `embedDotSmoothConst` of $\dot{C}^\infty(X; \mathbb{C})$.
3. **Weighted $\mathrm{b}$-Sobolev inclusions and Melrose $\mathrm{b}$-Rellich compactness**:
   injective continuous inclusions `bSobolevInclConst` and compactness
   `isCompactOperator_bSobolevInclConst` for $r_1 < r_2$ and $\ell_1 < \ell_2$ via
   `isCompactOperator_inclusion_comp_expRadial_tail`.
4. **Order-minimum functional on ${}^{\mathrm{b}}S^* X$ (`sMin`)**: global minimum
   $\min_{q \in {}^{\mathrm{b}}S^* X} s(q)$ of a smooth real order function on
   `UnitTangentBundle n X`, with monotonicity and constant-shift identities (genuine microlocally
   variable-order spaces $H_{\mathrm{b}}^{s, \ell}(X)$ require variable-order elliptic
   $\mathrm{b}$-pseudodifferential operators and are not constructed here).
-/

public section

open scoped ContDiff InnerProductSpace Manifold Topology SchwartzMap BesselPotentialSpace
open Bundle MeasureTheory Set Filter

noncomputable section

open Microlocal

namespace PaperLib.Microlocal

universe u

/-! ### Section 1: Compact-Support Density and Nonvanishing Multiplier Injectivity -/

section CompactSupportDensity

/-- Compactly supported Schwartz functions have dense image in $H^s(\mathbb{R}^d, \mathbb{C})$. -/
lemma denseRange_compactSupport_toBessel {d : ℕ} (s : ℝ) :
    DenseRange (fun w : {f : 𝓢(TauCeti.CoordinateSpace d, ℂ) //
        HasCompactSupport (f : TauCeti.CoordinateSpace d → ℂ)} ↦
      SchwartzMap.toBesselPotentialSpaceCLM s 2 w.1) := by
  have hsub : DenseRange (Subtype.val :
      {f : 𝓢(TauCeti.CoordinateSpace d, ℂ) //
        HasCompactSupport (f : TauCeti.CoordinateSpace d → ℂ)} →
      𝓢(TauCeti.CoordinateSpace d, ℂ)) := by
    rw [DenseRange, Subtype.range_coe_subtype]
    exact SchwartzMap.dense_hasCompactSupport
  exact (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (p := 2) s
    ENNReal.ofNat_ne_top).comp hsub (SchwartzMap.toBesselPotentialSpaceCLM s 2).continuous

/-- Multiplication on $H^r(\mathbb{R}^d, \mathbb{C})$ by a nowhere-vanishing smooth function with
globally bounded derivatives is injective. -/
theorem smulBoundedCLM_injective_of_ne_zero {d : ℕ} (r : ℝ)
    {g : TauCeti.CoordinateSpace d → ℂ} (hg : ContDiff ℝ ∞ g)
    (hbd : ∀ m : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ m g x‖ ≤ C)
    (hne : ∀ x, g x ≠ 0) :
    Function.Injective (smulBoundedCLM r g) := by
  have htg := hasTemperateGrowth_of_bounded_derivs hg hbd
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hpair_cs : ∀ w : {f : 𝓢(TauCeti.CoordinateSpace d, ℂ) //
      HasCompactSupport (f : TauCeti.CoordinateSpace d → ℂ)},
      besselPairing r (SchwartzMap.toBesselPotentialSpaceCLM (-r) 2 w.1) v = 0 := by
    rintro ⟨w, hw⟩
    let ψFun : TauCeti.CoordinateSpace d → ℂ := fun x ↦ w x * (starRingEnd ℂ (g x))⁻¹
    have hψ_sm : ContDiff ℝ ∞ ψFun :=
      w.smooth'.mul ((Complex.conjCLE.contDiff.comp hg).inv fun x ↦ star_ne_zero.mpr (hne x))
    have hψ_cs : HasCompactSupport ψFun := hw.mul_right
    let ψ : 𝓢(TauCeti.CoordinateSpace d, ℂ) := hψ_cs.toSchwartzMap hψ_sm
    have hEq : besselPairing r (SchwartzMap.toBesselPotentialSpaceCLM (-r) 2 w) v =
        besselPairing r (SchwartzMap.toBesselPotentialSpaceCLM (-r) 2 ψ)
          (smulBoundedCLM r g v) := by
      have hc1 := continuous_besselPairing_right r (SchwartzMap.toBesselPotentialSpaceCLM (-r) 2 w)
      have hc2 := (continuous_besselPairing_right r
        (SchwartzMap.toBesselPotentialSpaceCLM (-r) 2 ψ)).comp (smulBoundedCLM r g).continuous
      refine congrFun ((SchwartzMap.denseRange_toBesselPotentialSpaceCLM (p := 2) r
        ENNReal.ofNat_ne_top).equalizer hc1 hc2 (funext fun u ↦ ?_)) v
      dsimp only [Function.comp_apply]
      rw [smulBoundedCLM_toBessel r hg hbd u, besselPairing_toBessel, besselPairing_toBessel]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      change starRingEnd ℂ (w x) * u x =
        starRingEnd ℂ (w x * (starRingEnd ℂ (g x))⁻¹) *
          (SchwartzMap.smulLeftCLM ℂ g u x)
      rw [SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul, map_mul, map_inv₀,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
      have hinv : (g x)⁻¹ * g x = 1 := inv_mul_cancel₀ (hne x)
      calc starRingEnd ℂ (w x) * u x
          = starRingEnd ℂ (w x) * ((g x)⁻¹ * g x) * u x := by rw [hinv, mul_one]
        _ = starRingEnd ℂ (w x) * (g x)⁻¹ * (g x * u x) := by ring
    rw [hEq, hv, ← inner_besselRieszEquiv, inner_zero_right]
  have hpair_all : ∀ z : H^{-r}(TauCeti.CoordinateSpace d, ℂ), besselPairing r z v = 0 := fun z ↦
    congrFun ((denseRange_compactSupport_toBessel (-r)).equalizer
      (continuous_besselPairing_left r v) continuous_const (funext hpair_cs)) z
  have hinner : ⟪v, v⟫_ℂ = 0 := by
    have h0 := hpair_all ((besselRieszEquiv r).symm v)
    rwa [← inner_besselRieszEquiv, LinearIsometryEquiv.apply_symm_apply] at h0
  exact inner_self_eq_zero.mp hinner

end CompactSupportDensity

/-! ### Section 2: Constant-Order Weighted $\mathrm{b}$-Sobolev Spaces -/

section ConstBSobolev

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [RiemannianBundle (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}

/-- Finite index type for the interior and log-collar charts of a `BChartAtlas c`. -/
abbrev BChartIdx {c : RhoCollar ρ} (atlas : BChartAtlas c) : Type :=
  Fin atlas.intCount ⊕ Fin atlas.bdryCov.count

/-- Ambient $\ell^2$-product Hilbert space over all interior and log-collar charts. -/
abbrev BAmbient {c : RhoCollar ρ} (atlas : BChartAtlas c) (r : ℝ) : Type :=
  PiLp 2 (fun _ : BChartIdx atlas ↦ H^{r}(TauCeti.CoordinateSpace (n + 1), ℂ))

lemma sum_piLpSingleCLM_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E F : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
    (T : ∀ i : ι, E i →L[ℂ] F i) (v : PiLp 2 E) :
    (∑ i : ι, piLpSingleCLM F i ∘L T i ∘L PiLp.proj (𝕜 := ℂ) 2 E i) v =
      WithLp.toLp 2 fun i ↦ T i (v i) := by
  refine PiLp.ext fun j ↦ ?_
  simp only [FunLike.coe_sum, Finset.sum_apply, WithLp.ofLp_sum, ContinuousLinearMap.comp_apply,
    PiLp.proj_apply, piLpSingleCLM_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij.symm]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- Combined interior / log-collar Schwartz localization indexed by `BChartIdx atlas`. -/
@[expose] def bChartLocSchwartz (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (ℓ : ℝ) :
    BChartIdx atlas →
      (vanishingToInfiniteOrder ρ →ₗ[ℂ] 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ))
  | .inl a => bIntLocSchwartz hρ atlas a
  | .inr i => bCollarLocSchwartz hρ atlas i ℓ

lemma bChartLocSchwartz_inl (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (ℓ : ℝ) (a : Fin atlas.intCount) :
    bChartLocSchwartz hρ atlas ℓ (.inl a) = bIntLocSchwartz hρ atlas a := rfl

lemma bChartLocSchwartz_inr (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (ℓ : ℝ) (i : Fin atlas.bdryCov.count) :
    bChartLocSchwartz hρ atlas ℓ (.inr i) = bCollarLocSchwartz hρ atlas i ℓ := rfl

/-- Ambient $\mathrm{b}$-Sobolev localization map
$\dot{C}^\infty(X; \mathbb{C}) \to \bigoplus_k H^r(\mathbb{R}^{n+1}, \mathbb{C})$. -/
@[expose] def bLocAmbient (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (r ℓ : ℝ) :
    vanishingToInfiniteOrder ρ →ₗ[ℂ] BAmbient atlas r where
  toFun u := WithLp.toLp 2 fun k ↦
    SchwartzMap.toBesselPotentialSpaceCLM r 2 (bChartLocSchwartz hρ atlas ℓ k u)
  map_add' u v := by ext k; simp [map_add]
  map_smul' a u := by ext k; simp [map_smul]

/-- Closed Hilbert subspace of `BAmbient atlas r` generated by $\dot{C}^\infty(X; \mathbb{C})$ at
weight $\ell$. -/
@[expose] def bSobolevSubmodule (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (r ℓ : ℝ) : Submodule ℂ (BAmbient atlas r) :=
  (LinearMap.range (bLocAmbient hρ atlas r ℓ)).topologicalClosure

@[expose] instance instCompleteSpace_bSobolevSubmodule (hρ : IsSmoothBoundaryDefFun ρ)
    {c : RhoCollar ρ} (atlas : BChartAtlas c) (r ℓ : ℝ) :
    CompleteSpace ↥(bSobolevSubmodule hρ atlas r ℓ) :=
  (Submodule.isClosed_topologicalClosure
    (LinearMap.range (bLocAmbient hρ atlas r ℓ))).completeSpace_coe

/-- Constant-order weighted $\mathrm{b}$-Sobolev Hilbert space $H_{\mathrm{b}}^{r, \ell}(X)$ in
universe `u`. -/
abbrev ConstBSobolevSpace (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (r ℓ : ℝ) : Type u :=
  ULiftHilbert.{u} ↥(bSobolevSubmodule hρ atlas r ℓ)

/-- Dense injective embedding $\dot{C}^\infty(X; \mathbb{C}) \hookrightarrow
H_{\mathrm{b}}^{r, \ell}(X)$. -/
@[expose] def embedDotSmoothConst (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (r ℓ : ℝ) :
    vanishingToInfiniteOrder ρ →ₗ[ℂ] ConstBSobolevSpace hρ atlas r ℓ where
  toFun u := ULiftHilbert.of ⟨bLocAmbient hρ atlas r ℓ u,
    subset_closure ⟨u, rfl⟩⟩
  map_add' u v := ULiftHilbert.ext (Subtype.ext (map_add (bLocAmbient hρ atlas r ℓ) u v))
  map_smul' a u := ULiftHilbert.ext (Subtype.ext (map_smul (bLocAmbient hρ atlas r ℓ) a u))

lemma embedDotSmoothConst_val_apply (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (r ℓ : ℝ) (u : vanishingToInfiniteOrder ρ) (k : BChartIdx atlas) :
    (embedDotSmoothConst hρ atlas r ℓ u).val.1 k =
      SchwartzMap.toBesselPotentialSpaceCLM r 2 (bChartLocSchwartz hρ atlas ℓ k u) := rfl

lemma embedDotSmoothConst_injective (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (r ℓ : ℝ) :
    Function.Injective (embedDotSmoothConst hρ atlas r ℓ) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have hloc : ∀ k : BChartIdx atlas, bChartLocSchwartz hρ atlas ℓ k u = 0 := fun k ↦ by
    have hk : SchwartzMap.toBesselPotentialSpaceCLM r 2 (bChartLocSchwartz hρ atlas ℓ k u) = 0 :=
      congrArg (fun v : ConstBSobolevSpace hρ atlas r ℓ ↦ v.val.1 k) hu
    exact toBesselPotentialSpaceCLM_injective r (by rw [hk, map_zero])
  exact eq_zero_of_bLoc_eq_zero hρ atlas ℓ u (fun a ↦ hloc (.inl a)) (fun i ↦ hloc (.inr i))

lemma denseRange_embedDotSmoothConst (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (r ℓ : ℝ) :
    DenseRange (embedDotSmoothConst hρ atlas r ℓ) := by
  intro x
  have hsub : DenseRange (fun u : vanishingToInfiniteOrder ρ ↦
      (⟨bLocAmbient hρ atlas r ℓ u, subset_closure ⟨u, rfl⟩⟩ :
        ↥(bSobolevSubmodule hρ atlas r ℓ))) := by
    intro y
    rw [mem_closure_iff_nhds]
    intro U hU
    rw [nhds_induced] at hU
    rcases hU with ⟨V, hV, hVU⟩
    have hy : y.1 ∈ closure (LinearMap.range (bLocAmbient hρ atlas r ℓ) : Set (BAmbient atlas r)) :=
      y.2
    rcases mem_closure_iff_nhds.mp hy V hV with ⟨z, hzV, u, rfl⟩
    exact ⟨⟨bLocAmbient hρ atlas r ℓ u, subset_closure ⟨u, rfl⟩⟩, hVU hzV, ⟨u, rfl⟩⟩
  have hcomp : DenseRange (fun u : vanishingToInfiniteOrder ρ ↦
      (uliftHilbertEquiv.{u} ↥(bSobolevSubmodule hρ atlas r ℓ)).symm
        ⟨bLocAmbient hρ atlas r ℓ u, subset_closure ⟨u, rfl⟩⟩) :=
    (uliftHilbertEquiv.{u} _).symm.toHomeomorph.surjective.denseRange.comp hsub
      (uliftHilbertEquiv.{u} _).symm.continuous
  exact hcomp x

lemma constBSobolev_clm_ext (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) {r ℓ : ℝ}
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {T₁ T₂ : ConstBSobolevSpace hρ atlas r ℓ →L[ℂ] G}
    (h : ∀ u : vanishingToInfiniteOrder ρ,
      T₁ (embedDotSmoothConst hρ atlas r ℓ u) = T₂ (embedDotSmoothConst hρ atlas r ℓ u)) :
    T₁ = T₂ :=
  ContinuousLinearMap.ext fun v ↦
    congrFun ((denseRange_embedDotSmoothConst hρ atlas r ℓ).equalizer
      T₁.continuous T₂.continuous (funext h)) v

/-- Isometric cast between `ConstBSobolevSpace` spaces with equal order parameters. -/
@[expose] def constBSobolevCast (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) {r₁ r₂ ℓ : ℝ} (h : r₁ = r₂) :
    ConstBSobolevSpace hρ atlas r₁ ℓ ≃ₗᵢ[ℂ] ConstBSobolevSpace hρ atlas r₂ ℓ :=
  h ▸ LinearIsometryEquiv.refl ℂ (ConstBSobolevSpace hρ atlas r₁ ℓ)

lemma constBSobolevCast_embedDotSmooth (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) {r₁ r₂ ℓ : ℝ} (h : r₁ = r₂) (u : vanishingToInfiniteOrder ρ) :
    constBSobolevCast hρ atlas h (embedDotSmoothConst hρ atlas r₁ ℓ u) =
      embedDotSmoothConst hρ atlas r₂ ℓ u := by
  subst h
  rfl

omit [CompactSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [RiemannianBundle (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
/-- Compactly supported Schwartz tuples are dense in `BAmbient atlas r`. -/
lemma denseRange_compactSchwartzTuple {c : RhoCollar ρ} (atlas : BChartAtlas c) (r : ℝ) :
    DenseRange (fun w : BChartIdx atlas →
        {f : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) //
          HasCompactSupport (f : TauCeti.CoordinateSpace (n + 1) → ℂ)} ↦
      (WithLp.toLp 2 fun k ↦ SchwartzMap.toBesselPotentialSpaceCLM r 2 (w k).1 :
        BAmbient atlas r)) := by
  have hpi : DenseRange (fun w : BChartIdx atlas →
        {f : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) //
          HasCompactSupport (f : TauCeti.CoordinateSpace (n + 1) → ℂ)} ↦
      fun k ↦ SchwartzMap.toBesselPotentialSpaceCLM r 2 (w k).1) :=
    DenseRange.piMap (fun _ ↦ denseRange_compactSupport_toBessel r)
  exact (PiLp.homeomorph 2 (fun _ : BChartIdx atlas ↦
    H^{r}(TauCeti.CoordinateSpace (n + 1), ℂ))).symm.surjective.denseRange.comp hpi
    (PiLp.homeomorph 2 _).symm.continuous

end ConstBSobolev

/-! ### Section 3: Weight-Shift Multipliers, Inclusions, and Weighted $\mathrm{b}$-Rellich -/

section WeightedInclusions

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}

private def weightShiftFun (c : RhoCollar ρ) (δ : ℝ) (x : ℝ) : ℂ :=
  ((Real.exp (δ * x) * (1 - Real.smoothTransition (x - Real.log (c.eps / 4))) +
    Real.smoothTransition (x - Real.log (c.eps / 4)) : ℝ) : ℂ)

private lemma contDiff_weightShiftFun (c : RhoCollar ρ) (δ : ℝ) :
    ContDiff ℝ ∞ (weightShiftFun c δ) :=
  Complex.ofRealCLM.contDiff.comp
    (((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul
      (contDiff_const.sub (Real.smoothTransition.contDiff.comp
        (contDiff_id.sub contDiff_const)))).add
      (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))

private lemma weightShiftFun_ne_zero (c : RhoCollar ρ) (δ x : ℝ) : weightShiftFun c δ x ≠ 0 := by
  refine Complex.ofReal_ne_zero.mpr (ne_of_gt ?_)
  have hexp : 0 < Real.exp (δ * x) := Real.exp_pos _
  have ht0 : 0 ≤ Real.smoothTransition (x - Real.log (c.eps / 4)) :=
    Real.smoothTransition.nonneg _
  have ht1 : Real.smoothTransition (x - Real.log (c.eps / 4)) ≤ 1 :=
    Real.smoothTransition.le_one _
  rcases eq_or_lt_of_le ht0 with h0 | hpos
  · rw [← h0]; linarith
  · nlinarith

private lemma weightShiftFun_eq_exp_of_le (c : RhoCollar ρ) (δ : ℝ) {x : ℝ}
    (hx : x ≤ Real.log (c.eps / 4)) :
    weightShiftFun c δ x = (Real.exp (δ * x) : ℂ) := by
  simp [weightShiftFun, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx)]

private lemma bounded_derivs_weightShiftFun (c : RhoCollar ρ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ m : ℕ, ∃ C, ∀ x : ℝ, ‖iteratedFDeriv ℝ m (weightShiftFun c δ) x‖ ≤ C := fun m ↦ by
  let b : ℝ := Real.log (c.eps / 4)
  have hcont : Continuous (fun x : ℝ ↦ ‖iteratedFDeriv ℝ m (weightShiftFun c δ) x‖) :=
    ((contDiff_weightShiftFun c δ).continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc b (b + 1)) hcont.continuousOn
  let M : ℝ := max (|δ| ^ m * Real.exp (δ * b)) (max (max C₁ 0) 1)
  refine ⟨M, fun x ↦ ?_⟩
  rcases lt_or_ge x b with hxb | hxb
  · have hev : weightShiftFun c δ =ᶠ[𝓝 x] fun y : ℝ ↦ ((Real.exp (δ * y) : ℝ) : ℂ) := by
      filter_upwards [Iio_mem_nhds hxb] with y hy
      exact weightShiftFun_eq_exp_of_le c δ (Set.mem_Iio.mp hy).le
    rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hcomp : (fun y : ℝ ↦ ((Real.exp (δ * y) : ℝ) : ℂ)) =
        Complex.ofRealLI ∘ (fun y : ℝ ↦ Real.exp (δ * y)) := rfl
    have hexp_cd : ContDiffAt ℝ ∞ (fun y : ℝ ↦ Real.exp (δ * y)) x :=
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt
    have h1 : ‖iteratedDeriv m (fun y : ℝ ↦ ((Real.exp (δ * y) : ℝ) : ℂ)) x‖ =
        ‖iteratedDeriv m (fun y : ℝ ↦ Real.exp (δ * y)) x‖ := by
      rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
        hcomp, Complex.ofRealLI.norm_iteratedFDeriv_comp_left hexp_cd (by exact_mod_cast le_top)]
    rw [h1, iteratedDeriv_exp_const_mul, norm_mul, norm_pow, Real.norm_eq_abs,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have hexp : Real.exp (δ * x) ≤ Real.exp (δ * b) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxb.le hδ)
    exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans (le_max_left _ _)
  · rcases le_or_gt x (b + 1) with hx1 | hx1
    · have hbx := hC₁ x ⟨hxb, hx1⟩
      rw [Real.norm_of_nonneg (norm_nonneg _)] at hbx
      exact hbx.trans (((le_max_left C₁ 0).trans (le_max_left _ 1)).trans (le_max_right _ _))
    · have hev : weightShiftFun c δ =ᶠ[𝓝 x] fun _ : ℝ ↦ (1 : ℂ) := by
        filter_upwards [Ioi_mem_nhds hx1] with y hy
        have hy1 : (1 : ℝ) ≤ y - Real.log (c.eps / 4) := by
          dsimp only [b] at hy; linarith [Set.mem_Ioi.mp hy]
        simp [weightShiftFun, Real.smoothTransition.one_of_one_le hy1]
      rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds]
      have hconst_le : ‖iteratedFDeriv ℝ m (fun _ : ℝ ↦ (1 : ℂ)) x‖ ≤ 1 := by
        cases m with
        | zero => simp
        | succ k => simp [iteratedFDeriv_const_of_ne]
      exact hconst_le.trans ((le_max_right _ 1).trans (le_max_right _ _))

variable [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]

private def bAmbientIncl {c : RhoCollar ρ} (atlas : BChartAtlas c) {r₁ r₂ ℓ₁ ℓ₂ : ℝ}
    (hr : r₁ ≤ r₂) (_hℓ : ℓ₁ ≤ ℓ₂) : BAmbient atlas r₂ →L[ℂ] BAmbient atlas r₁ :=
  ∑ k : BChartIdx atlas,
    piLpSingleCLM (fun _ : BChartIdx atlas ↦ H^{r₁}(TauCeti.CoordinateSpace (n + 1), ℂ)) k ∘L
      (match k with
        | .inl _ => BesselPotentialSpace.inclusion hr
        | .inr _ => BesselPotentialSpace.inclusion hr ∘L
            smulBoundedCLM r₂ (fun p : TauCeti.CoordinateSpace (n + 1) ↦
              weightShiftFun c (ℓ₂ - ℓ₁) (p 0))) ∘L
      PiLp.proj (𝕜 := ℂ) 2
        (fun _ : BChartIdx atlas ↦ H^{r₂}(TauCeti.CoordinateSpace (n + 1), ℂ)) k

private lemma bAmbientIncl_apply_inl {c : RhoCollar ρ} (atlas : BChartAtlas c) {r₁ r₂ ℓ₁ ℓ₂ : ℝ}
    (hr : r₁ ≤ r₂) (hℓ : ℓ₁ ≤ ℓ₂) (v : BAmbient atlas r₂) (a : Fin atlas.intCount) :
    bAmbientIncl (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) atlas hr hℓ v (.inl a) =
      BesselPotentialSpace.inclusion hr (v (.inl a)) := by
  let F₁ : BChartIdx atlas → Type := fun _ ↦ H^{r₁}(TauCeti.CoordinateSpace (n + 1), ℂ)
  let F₂ : BChartIdx atlas → Type := fun _ ↦ H^{r₂}(TauCeti.CoordinateSpace (n + 1), ℂ)
  have h := sum_piLpSingleCLM_apply (E := F₂) (F := F₁)
    (T := fun k : BChartIdx atlas ↦
      match k with
      | .inl _ =>
          BesselPotentialSpace.inclusion
            (E := TauCeti.CoordinateSpace (n + 1)) (G := ℂ) (p := 2) hr
      | .inr _ => BesselPotentialSpace.inclusion hr ∘L
          smulBoundedCLM r₂ (fun p : TauCeti.CoordinateSpace (n + 1) ↦
            weightShiftFun c (ℓ₂ - ℓ₁) (p 0))) v
  exact congrArg (fun w : BAmbient atlas r₁ ↦ w (.inl a)) h

private lemma bAmbientIncl_apply_inr {c : RhoCollar ρ} (atlas : BChartAtlas c) {r₁ r₂ ℓ₁ ℓ₂ : ℝ}
    (hr : r₁ ≤ r₂) (hℓ : ℓ₁ ≤ ℓ₂) (v : BAmbient atlas r₂) (i : Fin atlas.bdryCov.count) :
    bAmbientIncl (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) atlas hr hℓ v (.inr i) =
      BesselPotentialSpace.inclusion hr
        (smulBoundedCLM r₂ (fun p : TauCeti.CoordinateSpace (n + 1) ↦
          weightShiftFun c (ℓ₂ - ℓ₁) (p 0)) (v (.inr i))) := by
  let F₁ : BChartIdx atlas → Type := fun _ ↦ H^{r₁}(TauCeti.CoordinateSpace (n + 1), ℂ)
  let F₂ : BChartIdx atlas → Type := fun _ ↦ H^{r₂}(TauCeti.CoordinateSpace (n + 1), ℂ)
  have h := sum_piLpSingleCLM_apply (E := F₂) (F := F₁)
    (T := fun k : BChartIdx atlas ↦
      match k with
      | .inl _ =>
          BesselPotentialSpace.inclusion
            (E := TauCeti.CoordinateSpace (n + 1)) (G := ℂ) (p := 2) hr
      | .inr _ => BesselPotentialSpace.inclusion hr ∘L
          smulBoundedCLM r₂ (fun p : TauCeti.CoordinateSpace (n + 1) ↦
            weightShiftFun c (ℓ₂ - ℓ₁) (p 0))) v
  exact congrArg (fun w : BAmbient atlas r₁ ↦ w (.inr i)) h

private lemma bAmbientIncl_injective {c : RhoCollar ρ} (atlas : BChartAtlas c) {r₁ r₂ ℓ₁ ℓ₂ : ℝ}
    (hr : r₁ ≤ r₂) (hℓ : ℓ₁ ≤ ℓ₂) :
    Function.Injective (bAmbientIncl (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) atlas hr hℓ) := by
  obtain ⟨hg_sm, hg_bd⟩ := bounded_derivs_comp_head (n := n)
    (contDiff_weightShiftFun c (ℓ₂ - ℓ₁))
    (bounded_derivs_weightShiftFun c (sub_nonneg.mpr hℓ))
  have hg_inj : Function.Injective (smulBoundedCLM r₂
      (fun p : TauCeti.CoordinateSpace (n + 1) ↦ weightShiftFun c (ℓ₂ - ℓ₁) (p 0))) :=
    smulBoundedCLM_injective_of_ne_zero r₂ hg_sm hg_bd fun p ↦ weightShiftFun_ne_zero c _ _
  have hincl_inj : Function.Injective
      (BesselPotentialSpace.inclusion
        (E := TauCeti.CoordinateSpace (n + 1)) (G := ℂ) (p := 2) hr) :=
    BesselPotentialSpace.inclusion_injective hr
  intro v₁ v₂ hv
  refine PiLp.ext fun k ↦ ?_
  cases k with
  | inl a =>
    have ha := congrArg (fun w : BAmbient atlas r₁ ↦ w (.inl a)) hv
    rw [bAmbientIncl_apply_inl, bAmbientIncl_apply_inl] at ha
    exact hincl_inj ha
  | inr i =>
    have hi := congrArg (fun w : BAmbient atlas r₁ ↦ w (.inr i)) hv
    rw [bAmbientIncl_apply_inr, bAmbientIncl_apply_inr] at hi
    exact hg_inj (hincl_inj hi)

variable [CompactSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [RiemannianBundle (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]

private lemma bAmbientIncl_bLocAmbient (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) {r₁ r₂ ℓ₁ ℓ₂ : ℝ} (hr : r₁ ≤ r₂) (hℓ : ℓ₁ ≤ ℓ₂)
    (u : vanishingToInfiniteOrder ρ) :
    bAmbientIncl (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) atlas hr hℓ (bLocAmbient hρ atlas r₂ ℓ₂ u) =
      bLocAmbient hρ atlas r₁ ℓ₁ u := by
  obtain ⟨hg_sm, hg_bd⟩ := bounded_derivs_comp_head (n := n)
    (contDiff_weightShiftFun c (ℓ₂ - ℓ₁))
    (bounded_derivs_weightShiftFun c (sub_nonneg.mpr hℓ))
  have htg := hasTemperateGrowth_of_bounded_derivs hg_sm hg_bd
  refine PiLp.ext fun k ↦ ?_
  cases k with
  | inl a =>
    rw [bAmbientIncl_apply_inl]
    exact BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM hr _
  | inr i =>
    rw [bAmbientIncl_apply_inr]
    change BesselPotentialSpace.inclusion hr
      (smulBoundedCLM r₂ _ (SchwartzMap.toBesselPotentialSpaceCLM r₂ 2
        (bCollarLocSchwartz hρ atlas i ℓ₂ u))) =
      SchwartzMap.toBesselPotentialSpaceCLM r₁ 2 (bCollarLocSchwartz hρ atlas i ℓ₁ u)
    rw [smulBoundedCLM_toBessel r₂ hg_sm hg_bd,
      BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM hr]
    congr 1
    ext p
    rw [SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul,
      bCollarLocSchwartz_apply, bCollarLocSchwartz_apply]
    by_cases hp : p 0 ≤ Real.log (c.eps / 4)
    · rw [weightShiftFun_eq_exp_of_le c (ℓ₂ - ℓ₁) hp]
      by_cases hmem : p ∈ collarLogOpen c atlas i
      · rw [bCollarLocFun_apply_of_mem atlas i ℓ₂ u hmem,
          bCollarLocFun_apply_of_mem atlas i ℓ₁ u hmem, ← mul_assoc, ← Complex.ofReal_mul]
        congr 2
        have hexp : Real.exp ((ℓ₂ - ℓ₁) * p 0) * Real.exp (-ℓ₂ * p 0) = Real.exp (-ℓ₁ * p 0) := by
          rw [← Real.exp_add]; congr 1; ring
        calc Real.exp ((ℓ₂ - ℓ₁) * p 0) * (Real.exp (-ℓ₂ * p 0) * radCutVal0 c (Real.exp (p 0)) *
              atlas.bdryCov.cutoff i
                ((chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).symm
                  (tailCoord p)) *
              √(closedChartDensity atlas.bdryCov i (tailCoord p)))
            = (Real.exp ((ℓ₂ - ℓ₁) * p 0) * Real.exp (-ℓ₂ * p 0)) *
                (radCutVal0 c (Real.exp (p 0)) *
                atlas.bdryCov.cutoff i
                  ((chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).symm
                    (tailCoord p)) *
                √(closedChartDensity atlas.bdryCov i (tailCoord p))) := by ring
          _ = Real.exp (-ℓ₁ * p 0) * radCutVal0 c (Real.exp (p 0)) *
                atlas.bdryCov.cutoff i
                  ((chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).symm
                    (tailCoord p)) *
                √(closedChartDensity atlas.bdryCov i (tailCoord p)) := by rw [hexp]; ring
      · rw [bCollarLocFun_apply_of_notMem atlas i ℓ₂ u hmem,
          bCollarLocFun_apply_of_notMem atlas i ℓ₁ u hmem, mul_zero]
    · have hge : Real.log (c.eps / 5) ≤ p 0 := by
        have hlt : Real.log (c.eps / 5) < Real.log (c.eps / 4) :=
          Real.log_lt_log (by linarith [c.eps_pos]) (by linarith [c.eps_pos])
        linarith
      rw [bCollarLocFun_eq_zero_of_ge atlas i ℓ₂ u hge,
        bCollarLocFun_eq_zero_of_ge atlas i ℓ₁ u hge, mul_zero]

/-- Continuous injective weighted $\mathrm{b}$-Sobolev inclusion
$H_{\mathrm{b}}^{r_2, \ell_2}(X) \hookrightarrow H_{\mathrm{b}}^{r_1, \ell_1}(X)$ for
$r_1 \le r_2$ and $\ell_1 \le \ell_2$. -/
def bSobolevInclConst (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) {r₁ r₂ ℓ₁ ℓ₂ : ℝ} (hr : r₁ ≤ r₂) (hℓ : ℓ₁ ≤ ℓ₂) :
    ConstBSobolevSpace hρ atlas r₂ ℓ₂ →L[ℂ] ConstBSobolevSpace hρ atlas r₁ ℓ₁ :=
  (uliftHilbertEquiv.{u} _).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    ((bAmbientIncl (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) atlas hr hℓ ∘L
      (bSobolevSubmodule hρ atlas r₂ ℓ₂).subtypeL).codRestrict
      (bSobolevSubmodule hρ atlas r₁ ℓ₁) fun v ↦ by
        have hcl : bAmbientIncl (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) atlas hr hℓ ''
            (LinearMap.range (bLocAmbient hρ atlas r₂ ℓ₂) : Set (BAmbient atlas r₂)) ⊆
            (bSobolevSubmodule hρ atlas r₁ ℓ₁ : Set (BAmbient atlas r₁)) := by
          rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
          rw [bAmbientIncl_bLocAmbient hρ atlas hr hℓ u]
          exact subset_closure ⟨u, rfl⟩
        exact closure_minimal hcl
          (Submodule.isClosed_topologicalClosure (LinearMap.range (bLocAmbient hρ atlas r₁ ℓ₁)))
          (image_closure_subset_closure_image
            (bAmbientIncl atlas hr hℓ).continuous ⟨v.1, v.2, rfl⟩))
      ∘L (uliftHilbertEquiv.{u} _).toContinuousLinearEquiv.toContinuousLinearMap

lemma bSobolevInclConst_embedDotSmooth (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) {r₁ r₂ ℓ₁ ℓ₂ : ℝ} (hr : r₁ ≤ r₂) (hℓ : ℓ₁ ≤ ℓ₂)
    (u : vanishingToInfiniteOrder ρ) :
    bSobolevInclConst hρ atlas hr hℓ (embedDotSmoothConst hρ atlas r₂ ℓ₂ u) =
      embedDotSmoothConst hρ atlas r₁ ℓ₁ u :=
  ULiftHilbert.ext (Subtype.ext (bAmbientIncl_bLocAmbient hρ atlas hr hℓ u))

lemma bSobolevInclConst_injective (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) {r₁ r₂ ℓ₁ ℓ₂ : ℝ} (hr : r₁ ≤ r₂) (hℓ : ℓ₁ ≤ ℓ₂) :
    Function.Injective (bSobolevInclConst hρ atlas hr hℓ) := by
  intro u₁ u₂ hu
  have hval : bAmbientIncl (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) atlas hr hℓ u₁.val.1 =
      bAmbientIncl (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) atlas hr hℓ u₂.val.1 :=
    congrArg (fun w : ConstBSobolevSpace hρ atlas r₁ ℓ₁ ↦ w.val.1) hu
  exact ULiftHilbert.ext (Subtype.ext (bAmbientIncl_injective atlas hr hℓ hval))

private def leftTailCutoff (b : ℝ) (x : ℝ) : ℂ :=
  ((1 - Real.smoothTransition (x - b) : ℝ) : ℂ)

private lemma contDiff_leftTailCutoff (b : ℝ) : ContDiff ℝ ∞ (leftTailCutoff b) :=
  Complex.ofRealCLM.contDiff.comp
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))

private lemma bounded_derivs_leftTailCutoff (b : ℝ) :
    ∀ m : ℕ, ∃ C, ∀ x : ℝ, ‖iteratedFDeriv ℝ m (leftTailCutoff b) x‖ ≤ C := fun m ↦ by
  have hcont : Continuous (fun x : ℝ ↦ ‖iteratedFDeriv ℝ m (leftTailCutoff b) x‖) :=
    ((contDiff_leftTailCutoff b).continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc b (b + 1)) hcont.continuousOn
  refine ⟨max (max C₁ 0) 1, fun x ↦ ?_⟩
  rcases lt_or_ge x b with hxb | hxb
  · have hev : leftTailCutoff b =ᶠ[𝓝 x] fun _ : ℝ ↦ (1 : ℂ) := by
      filter_upwards [Iio_mem_nhds hxb] with y hy
      simp [leftTailCutoff,
        Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (Set.mem_Iio.mp hy).le)]
    rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds]
    have h1 : ‖iteratedFDeriv ℝ m (fun _ : ℝ ↦ (1 : ℂ)) x‖ ≤ 1 := by
      cases m with
      | zero => simp
      | succ k => simp [iteratedFDeriv_const_of_ne]
    exact h1.trans (le_max_right _ 1)
  · rcases le_or_gt x (b + 1) with hx1 | hx1
    · have hbx := hC₁ x ⟨hxb, hx1⟩
      rw [Real.norm_of_nonneg (norm_nonneg _)] at hbx
      exact hbx.trans ((le_max_left C₁ 0).trans (le_max_left _ 1))
    · have hev : leftTailCutoff b =ᶠ[𝓝 x] fun _ : ℝ ↦ (0 : ℂ) := by
        filter_upwards [Ioi_mem_nhds hx1] with y hy
        have hy1 : (1 : ℝ) ≤ y - b := by linarith [Set.mem_Ioi.mp hy]
        simp [leftTailCutoff, Real.smoothTransition.one_of_one_le hy1]
      rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_fun_zero]
      simp only [Pi.zero_apply, norm_zero]
      exact (le_max_right C₁ 0).trans (le_max_left _ 1)

/-- **Melrose weighted $\mathrm{b}$-Rellich compactness** on constant-order spaces:
$H_{\mathrm{b}}^{r_2, \ell_2}(X) \hookrightarrow H_{\mathrm{b}}^{r_1, \ell_1}(X)$ is compact
whenever $r_1 < r_2$ and $\ell_1 < \ell_2$. -/
theorem isCompactOperator_bSobolevInclConst (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) {r₁ r₂ ℓ₁ ℓ₂ : ℝ} (hr : r₁ < r₂) (hℓ : ℓ₁ < ℓ₂) :
    IsCompactOperator (bSobolevInclConst hρ atlas hr.le hℓ.le) := by
  let F₁ : BChartIdx atlas → Type := fun _ ↦ H^{r₁}(TauCeti.CoordinateSpace (n + 1), ℂ)
  let F₂ : BChartIdx atlas → Type := fun _ ↦ H^{r₂}(TauCeti.CoordinateSpace (n + 1), ℂ)
  let emb₂ : ConstBSobolevSpace hρ atlas r₂ ℓ₂ →L[ℂ] BAmbient atlas r₂ :=
    (bSobolevSubmodule hρ atlas r₂ ℓ₂).subtypeL ∘L
      (uliftHilbertEquiv.{u} _).toContinuousLinearEquiv.toContinuousLinearMap
  let emb₁ : ConstBSobolevSpace hρ atlas r₁ ℓ₁ →L[ℂ] BAmbient atlas r₁ :=
    (bSobolevSubmodule hρ atlas r₁ ℓ₁).subtypeL ∘L
      (uliftHilbertEquiv.{u} _).toContinuousLinearEquiv.toContinuousLinearMap
  let δ : ℝ := ℓ₂ - ℓ₁
  have hδ : 0 < δ := sub_pos.mpr hℓ
  let b : ℝ := Real.log (c.eps / 4)
  have hchart_cpt : ∀ k : BChartIdx atlas,
      ∃ K : ConstBSobolevSpace hρ atlas r₂ ℓ₂ →L[ℂ] H^{r₁}(TauCeti.CoordinateSpace (n + 1), ℂ),
        IsCompactOperator K ∧ ∀ v : ConstBSobolevSpace hρ atlas r₂ ℓ₂,
          K v = (bSobolevInclConst hρ atlas hr.le hℓ.le v).val.1 k := by
    intro k
    cases k with
    | inl a =>
      obtain ⟨η, -, -, hη1⟩ := exists_complex_schwartz_cutoff_between
        (isCompact_intChartCompact atlas a) isOpen_univ (subset_univ _)
      let K := (BesselPotentialSpace.inclusion hr.le ∘L BesselPotentialSpace.smulLeftCLM r₂ η) ∘L
        (PiLp.proj (𝕜 := ℂ) 2 F₂ (.inl a) ∘L emb₂)
      refine ⟨K, (BesselPotentialSpace.isCompactOperator_inclusion_comp_smulLeftCLM (F := ℂ)
        η hr).comp_clm _, fun v ↦ ?_⟩
      have heq : K = PiLp.proj (𝕜 := ℂ) 2 F₁ (.inl a) ∘L emb₁ ∘L
          bSobolevInclConst hρ atlas hr.le hℓ.le := constBSobolev_clm_ext hρ atlas fun u ↦ by
        dsimp only [K, emb₁, emb₂]
        simp only [ContinuousLinearMap.comp_apply, bSobolevInclConst_embedDotSmooth,
          ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
          uliftHilbertEquiv_apply, Submodule.coe_subtypeL, Submodule.subtype_apply,
          PiLp.proj_apply, embedDotSmoothConst_val_apply, bChartLocSchwartz_inl]
        rw [← smulBoundedCLM_eq_smulLeftCLM]
        obtain ⟨hη_sm, hη_bd⟩ := bounded_derivs_schwartz η
        rw [smulBoundedCLM_toBessel r₂ hη_sm hη_bd,
          BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM hr.le]
        congr 1
        ext z
        rw [SchwartzMap.smulLeftCLM_apply_apply η.hasTemperateGrowth, smul_eq_mul]
        by_cases hz : z ∈ intChartCompact atlas a
        · rw [hη1.self_of_nhdsSet z hz, one_mul]
        · rw [bIntLocSchwartz_apply, bIntLocFun_eq_zero_of_notMem atlas a u hz, mul_zero]
      exact congrArg (fun T ↦ T v) heq
    | inr i =>
      have _ : CompactSpace ↥((𝓡∂ (n + 1)).boundary X) := compactSpace_boundary hρ
      obtain ⟨η, hη_cs, -, hη1⟩ := exists_complex_schwartz_cutoff_between
        (isCompact_closedChartCompact atlas.bdryCov i) isOpen_univ (subset_univ _)
      let χ : ℝ → ℂ := leftTailCutoff b
      have hχ_supp : ∀ x : ℝ, b + 1 ≤ x → χ x = 0 := fun x hx ↦ by
        simp [χ, leftTailCutoff,
          Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ x - b by linarith)]
      let gComp : TauCeti.CoordinateSpace (n + 1) → ℂ := fun p ↦
        ((Real.exp (δ * p 0) : ℝ) : ℂ) * χ (p 0) * η (tailCoord p)
      let K := (BesselPotentialSpace.inclusion hr.le ∘L smulBoundedCLM r₂ gComp) ∘L
        (PiLp.proj (𝕜 := ℂ) 2 F₂ (.inr i) ∘L emb₂)
      have hK_cpt : IsCompactOperator K :=
        (isCompactOperator_inclusion_comp_expRadial_tail hr hδ (contDiff_leftTailCutoff b)
          (bounded_derivs_leftTailCutoff b) hχ_supp η hη_cs).comp_clm _
      refine ⟨K, hK_cpt, fun v ↦ ?_⟩
      obtain ⟨hexpχ_sm, hexpχ_bd⟩ := bounded_derivs_exp_mul_of_supp_le hδ
        (contDiff_leftTailCutoff b) (bounded_derivs_leftTailCutoff b) hχ_supp
      obtain ⟨hexpχ_hd_sm, hexpχ_hd_bd⟩ := bounded_derivs_comp_head (n := n) hexpχ_sm hexpχ_bd
      obtain ⟨hη_sm, hη_bd⟩ := bounded_derivs_schwartz η
      obtain ⟨hη_tl_sm, hη_tl_bd⟩ := bounded_derivs_comp_tail hη_sm hη_bd
      obtain ⟨hgComp_sm, hgComp_bd⟩ :=
        bounded_derivs_mul hexpχ_hd_sm hη_tl_sm hexpχ_hd_bd hη_tl_bd
      have htgComp := hasTemperateGrowth_of_bounded_derivs hgComp_sm hgComp_bd
      have heq : K = PiLp.proj (𝕜 := ℂ) 2 F₁ (.inr i) ∘L emb₁ ∘L
          bSobolevInclConst hρ atlas hr.le hℓ.le := constBSobolev_clm_ext hρ atlas fun u ↦ by
        dsimp only [K, emb₁, emb₂]
        simp only [ContinuousLinearMap.comp_apply, bSobolevInclConst_embedDotSmooth,
          ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
          uliftHilbertEquiv_apply, Submodule.coe_subtypeL, Submodule.subtype_apply,
          PiLp.proj_apply, embedDotSmoothConst_val_apply, bChartLocSchwartz_inr]
        rw [smulBoundedCLM_toBessel r₂ hgComp_sm hgComp_bd,
          BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM hr.le]
        congr 1
        ext p
        rw [SchwartzMap.smulLeftCLM_apply_apply htgComp, smul_eq_mul,
          bCollarLocSchwartz_apply, bCollarLocSchwartz_apply]
        by_cases hpb : p 0 ≤ b
        · by_cases htail : tailCoord p ∈ closedChartCompact atlas.bdryCov i
          · have hχ1 : leftTailCutoff b (p 0) = 1 := by
              simp [leftTailCutoff, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hpb)]
            have hηp : η (tailCoord p) = 1 := hη1.self_of_nhdsSet _ htail
            simp only [hχ1, hηp, mul_one]
            by_cases hmem : p ∈ collarLogOpen c atlas i
            · rw [bCollarLocFun_apply_of_mem atlas i ℓ₂ u hmem,
                bCollarLocFun_apply_of_mem atlas i ℓ₁ u hmem, ← mul_assoc, ← Complex.ofReal_mul]
              congr 2
              have hexp : Real.exp (δ * p 0) * Real.exp (-ℓ₂ * p 0) = Real.exp (-ℓ₁ * p 0) := by
                rw [← Real.exp_add]; congr 1; simp only [δ]; ring
              calc Real.exp (δ * p 0) * (Real.exp (-ℓ₂ * p 0) * radCutVal0 c (Real.exp (p 0)) *
                    atlas.bdryCov.cutoff i
                      ((chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).symm
                        (tailCoord p)) *
                    √(closedChartDensity atlas.bdryCov i (tailCoord p)))
                  = (Real.exp (δ * p 0) * Real.exp (-ℓ₂ * p 0)) *
                      (radCutVal0 c (Real.exp (p 0)) *
                      atlas.bdryCov.cutoff i
                        ((chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).symm
                          (tailCoord p)) *
                      √(closedChartDensity atlas.bdryCov i (tailCoord p))) := by ring
                _ = Real.exp (-ℓ₁ * p 0) * radCutVal0 c (Real.exp (p 0)) *
                      atlas.bdryCov.cutoff i
                        ((chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).symm
                          (tailCoord p)) *
                      √(closedChartDensity atlas.bdryCov i (tailCoord p)) := by rw [hexp]; ring
            · rw [bCollarLocFun_apply_of_notMem atlas i ℓ₂ u hmem,
                bCollarLocFun_apply_of_notMem atlas i ℓ₁ u hmem, mul_zero]
          · rw [bCollarLocFun_eq_zero_of_tail_notMem atlas i ℓ₂ u htail,
              bCollarLocFun_eq_zero_of_tail_notMem atlas i ℓ₁ u htail, mul_zero]
        · have hge : Real.log (c.eps / 5) ≤ p 0 := by
            have hlt : Real.log (c.eps / 5) < b :=
              Real.log_lt_log (by linarith [c.eps_pos]) (by linarith [c.eps_pos])
            linarith
          rw [bCollarLocFun_eq_zero_of_ge atlas i ℓ₂ u hge,
            bCollarLocFun_eq_zero_of_ge atlas i ℓ₁ u hge, mul_zero]
      exact congrArg (fun T ↦ T v) heq
  choose K hK_cpt hK_eq using hchart_cpt
  let term : BChartIdx atlas → (ConstBSobolevSpace hρ atlas r₂ ℓ₂ →L[ℂ] BAmbient atlas r₁) :=
    fun k ↦ piLpSingleCLM F₁ k ∘L K k
  have hsum_cpt : ∀ s : Finset (BChartIdx atlas), IsCompactOperator (⇑(∑ k ∈ s, term k)) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simpa using isCompactOperator_zero
    | cons a s ha ih =>
      rw [Finset.sum_cons, FunLike.coe_add]
      exact ((hK_cpt a).clm_comp (piLpSingleCLM F₁ a)).add ih
  have htot_eq : emb₁ ∘L bSobolevInclConst hρ atlas hr.le hℓ.le =
      ∑ k : BChartIdx atlas, term k := by
    refine ContinuousLinearMap.ext fun v ↦ PiLp.ext fun j ↦ ?_
    rw [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply, WithLp.ofLp_sum,
      Finset.sum_apply, Finset.sum_eq_single j]
    · change (bSobolevInclConst hρ atlas hr.le hℓ.le v).val.1 j = piLpSingleCLM F₁ j (K j v) j
      rw [piLpSingleCLM_apply]
      simp only [↓reduceDIte, hK_eq j v]
    · intro k _ hkj
      change piLpSingleCLM F₁ k (K k v) j = 0
      rw [piLpSingleCLM_apply]
      simp only [hkj.symm, ↓reduceDIte]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  have htot_cpt : IsCompactOperator (emb₁ ∘L bSobolevInclConst hρ atlas hr.le hℓ.le) := by
    rw [htot_eq]
    exact hsum_cpt Finset.univ
  have hsub_cpt : IsCompactOperator
      ((uliftHilbertEquiv.{u}
          ↥(bSobolevSubmodule hρ atlas r₁ ℓ₁)).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        bSobolevInclConst hρ atlas hr.le hℓ.le) :=
    htot_cpt.codRestrict (V := bSobolevSubmodule hρ atlas r₁ ℓ₁)
      (fun v ↦ (bSobolevInclConst hρ atlas hr.le hℓ.le v).val.2)
      (Submodule.isClosed_topologicalClosure (LinearMap.range (bLocAmbient hρ atlas r₁ ℓ₁)))
  have heq_incl : ⇑(bSobolevInclConst hρ atlas hr.le hℓ.le) =
      ⇑((uliftHilbertEquiv.{u}
          ↥(bSobolevSubmodule hρ atlas r₁ ℓ₁)).symm.toContinuousLinearEquiv.toContinuousLinearMap) ∘
        ⇑((uliftHilbertEquiv.{u}
            ↥(bSobolevSubmodule hρ atlas r₁ ℓ₁)).toContinuousLinearEquiv.toContinuousLinearMap ∘L
          bSobolevInclConst hρ atlas hr.le hℓ.le) := by
    ext v; rfl
  rw [heq_incl]
  exact hsub_cpt.clm_comp _

end WeightedInclusions

/-! ### Section 4: Minimum of a Smooth Order Function on ${}^{\mathrm{b}}S^* X$ -/

section OrderMinimum

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X]
  [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [RiemannianBundle (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]

/-- Minimum value $\min_{q \in {}^{\mathrm{b}}S^* X} s(q)$ of a smooth real order function on
`UnitTangentBundle n X`. -/
@[expose] def sMin (s : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; ℝ⟯) : ℝ :=
  sInf (Set.range s)

omit [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]
  [RiemannianBundle (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
lemma nonempty_unitTangentBundle [Nonempty X] : Nonempty (UnitTangentBundle n X) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨q, _⟩ := UnitTangentBundle.baseProj_surjective (n := n) (X := X) x
  exact ⟨q⟩

omit [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]
  [RiemannianBundle (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
lemma exists_sMin_eq [Nonempty X] (s : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; ℝ⟯) :
    ∃ q₀ : UnitTangentBundle n X, s q₀ = sMin s ∧ ∀ q : UnitTangentBundle n X, s q₀ ≤ s q := by
  have _ : Nonempty (UnitTangentBundle n X) := nonempty_unitTangentBundle
  obtain ⟨q₀, -, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    s.contMDiff.continuous.continuousOn
  have hall : ∀ q : UnitTangentBundle n X, s q₀ ≤ s q := fun q ↦ hmin (Set.mem_univ q)
  refine ⟨q₀, le_antisymm ?_ ?_, hall⟩
  · exact le_csInf (Set.range_nonempty s) (by rintro _ ⟨q, rfl⟩; exact hall q)
  · exact csInf_le ⟨s q₀, by rintro _ ⟨q, rfl⟩; exact hall q⟩ ⟨q₀, rfl⟩

omit [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]
  [RiemannianBundle (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
@[simp] lemma sMin_const [Nonempty X] (m : ℝ) :
    sMin (ContMDiffMap.const (I := 𝓡∂ (2 * n + 1)) (M := UnitTangentBundle n X) m) = m := by
  obtain ⟨q₀, hq₀, -⟩ :=
    exists_sMin_eq (ContMDiffMap.const (I := 𝓡∂ (2 * n + 1)) (M := UnitTangentBundle n X) m)
  exact hq₀.symm

omit [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]
  [RiemannianBundle (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
lemma sMin_sub_const [Nonempty X] (s : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; ℝ⟯) (m : ℝ) :
    sMin (s - ContMDiffMap.const m) = sMin s - m := by
  let s' : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; ℝ⟯ := s - ContMDiffMap.const m
  obtain ⟨q₀, hq₀, hle⟩ := exists_sMin_eq s
  obtain ⟨q₁, hq₁, hle₁⟩ := exists_sMin_eq s'
  have h1 : s' q₁ ≤ s' q₀ := hle₁ q₀
  have h2 : s q₀ ≤ s q₁ := hle q₁
  change s q₁ - m ≤ s q₀ - m at h1
  change sMin s' = sMin s - m
  rw [← hq₁, ← hq₀]
  change s q₁ - m = s q₀ - m
  linarith

omit [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]
  [RiemannianBundle (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
lemma sMin_mono [Nonempty X] {s₁ s₂ : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; ℝ⟯}
    (hs : ∀ q : UnitTangentBundle n X, s₁ q ≤ s₂ q) : sMin s₁ ≤ sMin s₂ := by
  obtain ⟨q₁, hq₁, hle₁⟩ := exists_sMin_eq s₁
  obtain ⟨q₂, hq₂, -⟩ := exists_sMin_eq s₂
  rw [← hq₁, ← hq₂]
  exact (hle₁ q₂).trans (hs q₂)

omit [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]
  [RiemannianBundle (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
lemma sMin_strictMono [Nonempty X] {s₁ s₂ : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; ℝ⟯}
    (hs : ∀ q : UnitTangentBundle n X, s₁ q < s₂ q) : sMin s₁ < sMin s₂ := by
  obtain ⟨q₁, hq₁, hle₁⟩ := exists_sMin_eq s₁
  obtain ⟨q₂, hq₂, -⟩ := exists_sMin_eq s₂
  rw [← hq₁, ← hq₂]
  exact lt_of_le_of_lt (hle₁ q₂) (hs q₂)

end OrderMinimum

end PaperLib.Microlocal
