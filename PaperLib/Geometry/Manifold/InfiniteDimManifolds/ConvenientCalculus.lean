/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Calculus.BastianiCalculus
public import PaperLib.Geometry.Lie.FrechetManifold
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Kriegl–Michor Convenient Calculus

Universe-polymorphic Kriegl–Michor convenient calculus ($c^\infty$-topology, Special Curve Lemma,
Fréchet $c^\infty$-topology coincidence theorem, $c^\infty$-smooth maps, directional
derivatives, and open-cover gluing for Bastiani $C^m$ maps) on real locally convex spaces, proved
under standard Lean axioms.

## Main declarations

- `ConvenientCalculus.IsSmoothCurve`, `ConvenientCalculus.cInftyTopology`,
  `ConvenientCalculus.WithCInftyTopology`, `ConvenientCalculus.toCInfty`,
  `ConvenientCalculus.ofCInfty`, `ConvenientCalculus.toCInftyHomeomorph`: smooth curves and the
  Kriegl–Michor $c^\infty$-topology.
- `ConvenientCalculus.specialCurveLemma`, `ConvenientCalculus.cInftyTopology_eq_of_isFrechetSpace`:
  the Kriegl–Michor Special Curve Lemma and coincidence of the $c^\infty$-topology with the
  ambient topology on real Fréchet spaces.
- `ConvenientCalculus.IsConvenientSmoothOn`, `ConvenientCalculus.IsConvenientSmooth`,
  `ConvenientCalculus.convenientDeriv`,
  `ConvenientCalculus.bastiani_contDiffOnNat_of_open_cover_general`: $c^\infty$-smooth maps,
  directional derivatives, and open-cover gluing for Bastiani $C^m$ maps.
-/

public section

open Filter Set Topology
open scoped ContDiff

namespace ConvenientCalculus

/-! ### Smooth curves and the Kriegl–Michor $c^\infty$-topology -/

section SmoothCurvesAndTopology

section CurveBasic

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]

/-- A curve `c : ℝ → E` is smooth (`IsSmoothCurve c`) if it is Michal–Bastiani $C^\infty$ on `ℝ`. -/
def IsSmoothCurve (c : ℝ → E) : Prop := BastianiDiff.ContDiff ⊤ c

/-- Definitional characterization of `IsSmoothCurve`. -/
theorem isSmoothCurve_def (c : ℝ → E) : IsSmoothCurve c = BastianiDiff.ContDiff ⊤ c :=
  propext Iff.rfl

/-- Equivalence characterization of `IsSmoothCurve`. -/
@[simp, grind =]
theorem isSmoothCurve_iff {c : ℝ → E} : IsSmoothCurve c ↔ BastianiDiff.ContDiff ⊤ c := Iff.rfl

private theorem isSmoothCurve_iff_contDiffOn {c : ℝ → E} :
    IsSmoothCurve c ↔ BastianiDiff.ContDiffOn ⊤ c Set.univ := by
  rw [isSmoothCurve_iff, BastianiDiff.contDiff_iff_contDiffOn_univ]

/-- Every smooth curve is continuous in the ambient topology of `E`. -/
theorem IsSmoothCurve.continuous {c : ℝ → E} (hc : IsSmoothCurve c) : Continuous c :=
  BastianiDiff.ContDiff.continuous (isSmoothCurve_iff.mp hc)

private theorem contDiffOnNat_const_general (m : ℕ) :
    ∀ {E₀ : Type*} [AddCommGroup E₀] [Module ℝ E₀] [TopologicalSpace E₀]
      (x : E) (s : Set E₀), BastianiDiff.ContDiffOnNat m (fun _ : E₀ ↦ x) s := by
  induction m with
  | zero => intro E₀ _ _ _ x s; rw [BastianiDiff.contDiffOnNat_zero]; exact continuousOn_const
  | succ m ih =>
    intro E₀ _ _ _ x s; rw [BastianiDiff.contDiffOnNat_succ]
    refine ⟨continuousOn_const, fun _ ↦ 0, fun _ _ ↦ ?_, by simpa using ih 0 (s ×ˢ Set.univ)⟩
    rw [BastianiDiff.hasDirectionalDerivAt_iff]; intro v
    rw [hasDerivAt_iff_hasFDerivAt]; simpa using hasFDerivAt_const x (0 : ℝ)

/-- Every constant curve is smooth. -/
theorem IsSmoothCurve.const (x : E) : IsSmoothCurve (fun _ : ℝ ↦ x) := by
  rw [isSmoothCurve_iff_contDiffOn, BastianiDiff.contDiffOn_top_iff]
  exact fun m ↦ contDiffOnNat_const_general m x Set.univ

end CurveBasic

section CurveAlgebra

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]

/-- Sum of two smooth curves is smooth. -/
theorem IsSmoothCurve.add {c₁ c₂ : ℝ → E} (hc₁ : IsSmoothCurve c₁) (hc₂ : IsSmoothCurve c₂) :
    IsSmoothCurve (fun t ↦ c₁ t + c₂ t) := by
  rw [isSmoothCurve_iff_contDiffOn] at hc₁ hc₂ ⊢; exact hc₁.add hc₂

/-- Negation of a smooth curve is smooth. -/
theorem IsSmoothCurve.neg {c : ℝ → E} (hc : IsSmoothCurve c) : IsSmoothCurve (fun t ↦ -c t) := by
  rw [isSmoothCurve_iff_contDiffOn] at hc ⊢; exact hc.neg

/-- Difference of two smooth curves is smooth. -/
theorem IsSmoothCurve.sub {c₁ c₂ : ℝ → E} (hc₁ : IsSmoothCurve c₁) (hc₂ : IsSmoothCurve c₂) :
    IsSmoothCurve (fun t ↦ c₁ t - c₂ t) := by
  rw [isSmoothCurve_iff_contDiffOn] at hc₁ hc₂ ⊢; exact hc₁.sub hc₂

/-- Scalar product of a smooth real function and a smooth curve is smooth. -/
theorem IsSmoothCurve.smul {r : ℝ → ℝ} {c : ℝ → E} (hr : IsSmoothCurve r)
    (hc : IsSmoothCurve c) : IsSmoothCurve (fun t ↦ r t • c t) := by
  rw [isSmoothCurve_iff] at hr hc ⊢; exact hr.smul hc

/-- Constant scalar multiple of a smooth curve is smooth. -/
theorem IsSmoothCurve.const_smul (r : ℝ) {c : ℝ → E} (hc : IsSmoothCurve c) :
    IsSmoothCurve (fun t ↦ r • c t) := by
  rw [isSmoothCurve_iff_contDiffOn] at hc ⊢; exact hc.const_smul r

/-- Postcomposition of a smooth curve with a continuous linear map is smooth. -/
theorem IsSmoothCurve.clm_comp (L : E →L[ℝ] F) {c : ℝ → E} (hc : IsSmoothCurve c) :
    IsSmoothCurve (fun t ↦ L (c t)) := by
  rw [isSmoothCurve_iff_contDiffOn] at hc ⊢; exact hc.clm_comp L

/-- Pairing two smooth curves into `E × F` produces a smooth curve. -/
theorem IsSmoothCurve.prodMk {c₁ : ℝ → E} {c₂ : ℝ → F} (hc₁ : IsSmoothCurve c₁)
    (hc₂ : IsSmoothCurve c₂) : IsSmoothCurve (fun t ↦ (c₁ t, c₂ t)) := by
  rw [isSmoothCurve_iff_contDiffOn] at hc₁ hc₂ ⊢; exact hc₁.prodMk hc₂

/-- First coordinate of a smooth curve in `E × F` is smooth. -/
theorem IsSmoothCurve.fst {c : ℝ → E × F} (hc : IsSmoothCurve c) :
    IsSmoothCurve (fun t ↦ (c t).1) := hc.clm_comp (ContinuousLinearMap.fst ℝ E F)

/-- Second coordinate of a smooth curve in `E × F` is smooth. -/
theorem IsSmoothCurve.snd {c : ℝ → E × F} (hc : IsSmoothCurve c) :
    IsSmoothCurve (fun t ↦ (c t).2) := hc.clm_comp (ContinuousLinearMap.snd ℝ E F)

private theorem contDiffOnNat_comp_add_clm {G : Type*} [AddCommGroup G] [Module ℝ G]
    [TopologicalSpace G] [ContinuousSMul ℝ G] {m : ℕ} :
    ∀ {E₀ E₁ : Type} [AddCommGroup E₀] [Module ℝ E₀] [TopologicalSpace E₀]
      [AddCommGroup E₁] [Module ℝ E₁] [TopologicalSpace E₁] [ContinuousAdd E₁]
      (A : E₀ →L[ℝ] E₁) (b : E₁) {H : E₁ → G} {s₀ : Set E₀} {s₁ : Set E₁},
      BastianiDiff.ContDiffOnNat m H s₁ → MapsTo (fun x ↦ A x + b) s₀ s₁ →
        BastianiDiff.ContDiffOnNat m (fun x ↦ H (A x + b)) s₀ := by
  induction m with
  | zero =>
    intro E₀ E₁ _ _ _ _ _ _ _ A b H s₀ s₁ hH hmaps
    rw [BastianiDiff.contDiffOnNat_zero] at hH ⊢
    exact hH.comp (A.continuous.add continuous_const).continuousOn hmaps
  | succ m ih =>
    intro E₀ E₁ _ _ _ _ _ _ _ A b H s₀ s₁ hH hmaps
    rw [BastianiDiff.contDiffOnNat_succ] at hH ⊢
    obtain ⟨hHc, dH, hdH_deriv, hdH_smooth⟩ := hH
    refine ⟨hHc.comp (A.continuous.add continuous_const).continuousOn hmaps,
      fun x ↦ (dH (A x + b)).comp A, fun x hx ↦ ?_, ?_⟩
    · rw [BastianiDiff.hasDirectionalDerivAt_iff]; intro v
      have hd := (BastianiDiff.hasDirectionalDerivAt_iff.mp
        (hdH_deriv (A x + b) (hmaps hx))) (A v)
      rw [show (fun t : ℝ ↦ H (A (x + t • v) + b)) = fun t : ℝ ↦ H ((A x + b) + t • A v) by
        ext t; simp [map_add, map_smul, add_assoc, add_comm b]]
      simpa only [ContinuousLinearMap.comp_apply] using hd
    · let A₂ : E₀ × E₀ →L[ℝ] E₁ × E₁ :=
        (A.comp (ContinuousLinearMap.fst ℝ E₀ E₀)).prod
          (A.comp (ContinuousLinearMap.snd ℝ E₀ E₀))
      simpa [A₂] using ih A₂ (b, 0) (H := fun q : E₁ × E₁ ↦ dH q.1 q.2) hdH_smooth
        fun (p : E₀ × E₀) (hp : p ∈ s₀ ×ˢ Set.univ) ↦ ⟨hmaps hp.1, trivial⟩

private theorem contDiffOnNat_comp_normed_real {G : Type*} [AddCommGroup G] [Module ℝ G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] {m : ℕ} :
    ∀ {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
      {g : ℝ → G} {ψ : E₀ → ℝ} {V : Set E₀} {W : Set ℝ},
      IsOpen V → IsOpen W → BastianiDiff.ContDiffOnNat m g W →
        _root_.ContDiff ℝ ∞ ψ → MapsTo ψ V W → BastianiDiff.ContDiffOnNat m (g ∘ ψ) V := by
  induction m with
  | zero =>
    intro E₀ _ _ g ψ V W _ _ hg hψ hmaps
    rw [BastianiDiff.contDiffOnNat_zero] at hg ⊢
    exact hg.comp hψ.continuous.continuousOn hmaps
  | succ m ih =>
    intro E₀ _ _ g ψ V W hV hW hg hψ hmaps
    rw [BastianiDiff.contDiffOnNat_succ] at hg ⊢
    obtain ⟨hgc, dg, hdg_deriv, hdg_smooth⟩ := hg
    let g₁ : ℝ → G := fun y ↦ dg y 1
    have hg₁_smooth : BastianiDiff.ContDiffOnNat m g₁ W := by
      simpa [g₁] using contDiffOnNat_comp_add_clm (ContinuousLinearMap.inl ℝ ℝ ℝ)
        (0, (1 : ℝ)) (H := fun q : ℝ × ℝ ↦ dg q.1 q.2) hdg_smooth
        fun y hy ↦ ⟨by simpa using hy, trivial⟩
    refine ⟨hgc.comp hψ.continuous.continuousOn hmaps,
      fun x ↦ (fderiv ℝ ψ x).smulRight (g₁ (ψ x)), fun x hx ↦ ?_, ?_⟩
    · rw [BastianiDiff.hasDirectionalDerivAt_iff_tendsto]; intro w
      let y : ℝ := ψ x; have hy : y ∈ W := hmaps hx; classical
      let Q : ℝ → G := fun δ ↦ if δ = 0 then dg y 1 else δ⁻¹ • (g (y + δ) - g y)
      have hQ0 : Q 0 = dg y 1 := ite_eq_left_iff.mpr (by simp)
      have hQ_lim : Tendsto (fun δ : ℝ ↦ δ⁻¹ • (g (y + δ) - g y)) (𝓝[≠] 0) (𝓝 (dg y 1)) := by
        simpa [y] using BastianiDiff.hasDirectionalDerivAt_iff_tendsto.mp (hdg_deriv y hy) 1
      have hQ_cont : ContinuousAt Q 0 := by
        rw [ContinuousAt, hQ0, ← tendsto_inf_principal_nhds_iff_of_forall_eq (s := ({0} : Set ℝ)ᶜ)
          fun δ hδ ↦ by simp [Q, show δ = 0 by simpa using hδ]]
        exact hQ_lim.congr' (by
          filter_upwards [self_mem_nhdsWithin] with δ (hδ : δ ≠ 0); simp [Q, hδ])
      have hQ_eq : ∀ δ : ℝ, g (y + δ) - g y = δ • Q δ := fun δ ↦ by
        by_cases hδ : δ = 0 <;> simp [Q, hδ, smul_inv_smul₀]
      let δ : ℝ → ℝ := fun h ↦ ψ (x + h • w) - ψ x
      have hψ_fderiv : HasFDerivAt ψ (fderiv ℝ ψ x) (x + (0 : ℝ) • w) := by
        simpa using (hψ.differentiable (by simp) x).hasFDerivAt
      have hline_deriv : HasDerivAt (fun h : ℝ ↦ x + h • w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
      have hψ_deriv : HasDerivAt (fun h : ℝ ↦ ψ (x + h • w)) (fderiv ℝ ψ x w) 0 :=
        hψ_fderiv.comp_hasDerivAt 0 hline_deriv
      have hδ_slope : Tendsto (fun h : ℝ ↦ h⁻¹ * δ h) (𝓝[≠] 0) (𝓝 (fderiv ℝ ψ x w)) :=
        (hasDerivAt_iff_tendsto_slope.mp hψ_deriv).congr' (by
          filter_upwards [self_mem_nhdsWithin] with h _; simp [δ, slope_def_field, div_eq_inv_mul])
      have hδ_zero : Tendsto δ (𝓝[≠] 0) (𝓝 0) :=
        Tendsto.mono_left
          ((hψ_deriv.continuousAt.sub continuousAt_const).tendsto.trans (by simp))
          nhdsWithin_le_nhds
      refine (by simpa [hQ0] using hδ_slope.smul (hQ_cont.tendsto.comp hδ_zero) :
        Tendsto (fun h : ℝ ↦ (h⁻¹ * δ h) • Q (δ h)) (𝓝[≠] 0)
          (𝓝 ((fderiv ℝ ψ x w) • dg y 1))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h _
      change (h⁻¹ * δ h) • Q (δ h) = h⁻¹ • (g (ψ (x + h • w)) - g y)
      rw [show ψ (x + h • w) = y + δ h by simp [y, δ], hQ_eq (δ h), smul_smul]
    · have hfderiv_b : BastianiDiff.ContDiffOnNat m
          (fun p : E₀ × E₀ ↦ fderiv ℝ ψ p.1 p.2) (V ×ˢ Set.univ) :=
        BastianiDiff.contDiffOn_top_iff.mp ((BastianiDiff.ContDiff.of_normed
          (((hψ.fderiv_right (by simp)).comp contDiff_fst).clm_apply contDiff_snd)).contDiffOn) m
      have hg₁_comp : BastianiDiff.ContDiffOnNat m
          (fun p : E₀ × E₀ ↦ g₁ (ψ p.1)) (V ×ˢ Set.univ) :=
        ih (hV.prod isOpen_univ) hW hg₁_smooth (hψ.comp contDiff_fst) fun p hp ↦ hmaps hp.1
      exact BastianiDiff.contDiffOn_nat_iff.mp
        ((BastianiDiff.contDiffOn_nat_iff.mpr hfderiv_b).smul
          (BastianiDiff.contDiffOn_nat_iff.mpr hg₁_comp))

private theorem contDiffOn_comp_real {G : Type*} [AddCommGroup G] [Module ℝ G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousSMul ℝ G]
    {g : ℝ → G} {ψ : ℝ → ℝ} {V W : Set ℝ} (hg : BastianiDiff.ContDiffOn ⊤ g W)
    (hψ : _root_.ContDiff ℝ ∞ ψ) (hV : IsOpen V) (hW : IsOpen W) (hmaps : MapsTo ψ V W) :
    BastianiDiff.ContDiffOn ⊤ (g ∘ ψ) V :=
  BastianiDiff.contDiffOn_top_iff.mpr fun m ↦
    contDiffOnNat_comp_normed_real hV hW (BastianiDiff.contDiffOn_top_iff.mp hg m) hψ hmaps

/-- Precomposition of a smooth curve `c : ℝ → E` with a $C^\infty$ map `φ : ℝ → ℝ` is smooth. -/
theorem IsSmoothCurve.comp_real {c : ℝ → E} {φ : ℝ → ℝ} (hc : IsSmoothCurve c)
    (hφ : _root_.ContDiff ℝ ∞ φ) : IsSmoothCurve (c ∘ φ) := by
  rw [isSmoothCurve_iff_contDiffOn] at hc ⊢
  exact contDiffOn_comp_real hc hφ isOpen_univ isOpen_univ (mapsTo_univ φ Set.univ)

private theorem contDiff_nat_of_bastiani {m : ℕ} :
    ∀ {g : ℝ → ℝ}, BastianiDiff.ContDiffOnNat m g Set.univ → _root_.ContDiff ℝ (m : ℕ∞ω) g := by
  induction m with
  | zero =>
    intro g hg; rw [BastianiDiff.contDiffOnNat_zero] at hg
    exact contDiff_zero.mpr (continuousOn_univ.mp hg)
  | succ m ih =>
    intro g hg; rw [BastianiDiff.contDiffOnNat_succ] at hg
    obtain ⟨_, dg, hdg_deriv, hdg_smooth⟩ := hg
    have hg₁ : BastianiDiff.ContDiffOnNat m (fun x : ℝ ↦ dg x 1) Set.univ := by
      simpa using contDiffOnNat_comp_add_clm (ContinuousLinearMap.inl ℝ ℝ ℝ)
        (0, (1 : ℝ)) (H := fun q : ℝ × ℝ ↦ dg q.1 q.2) hdg_smooth
        fun _ _ ↦ ⟨trivial, trivial⟩
    rw [show ((m + 1 : ℕ) : ℕ∞ω) = (m : ℕ∞ω) + 1 by simp, contDiff_succ_iff_hasFDerivAt]
    refine ⟨fun x ↦ ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (dg x 1),
      (contDiff_const (c := ContinuousLinearMap.id ℝ ℝ)).smulRight (ih hg₁), fun x ↦ ?_⟩
    rw [hasFDerivAt_iff_hasDerivAt]
    have hd1 : HasDerivAt (fun t : ℝ ↦ g (x + t)) ((dg x) 1) (x - x) := by
      simpa using BastianiDiff.hasDirectionalDerivAt_iff.mp (hdg_deriv x trivial) 1
    have hsub_deriv : HasDerivAt (fun y : ℝ ↦ y - x) 1 x := by
      simpa using (hasDerivAt_id x).sub_const x
    have hcomp := HasDerivAt.comp (h₂ := fun t : ℝ ↦ g (x + t)) (h := fun y : ℝ ↦ y - x) x
      hd1 hsub_deriv
    simpa [Function.comp_def, add_sub_cancel] using hcomp

/-- Every smooth curve `c : ℝ → E` is weakly $C^\infty$ against every continuous linear
functional `ℓ : StrongDual ℝ E`. -/
theorem IsSmoothCurve.isWeaklySmoothCurve {c : ℝ → E} (hc : IsSmoothCurve c)
    (ℓ : StrongDual ℝ E) : _root_.ContDiff ℝ ∞ (ℓ ∘ c) := by
  rw [contDiff_infty]; intro m
  exact contDiff_nat_of_bastiani
    (BastianiDiff.contDiffOn_top_iff.mp (isSmoothCurve_iff_contDiffOn.mp (hc.clm_comp ℓ)) m)

end CurveAlgebra

section CInftyTopologyDef

variable (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]

/-- The Kriegl–Michor **$c^\infty$-topology** on a real topological vector space `E`, defined as
the final topology induced by all smooth curves `c : ℝ → E`. -/
@[instance_reducible]
def cInftyTopology : TopologicalSpace E :=
  ⨆ (c : {c : ℝ → E // IsSmoothCurve c}), TopologicalSpace.coinduced c.1 inferInstance

/-- Characterization of open sets in `cInftyTopology E`: a set `U` is $c^\infty$-open iff its
preimage under every smooth curve `c : ℝ → E` is open in `ℝ`. -/
theorem isOpen_cInftyTopology_iff {U : Set E} :
    @IsOpen E (cInftyTopology E) U ↔ ∀ c : ℝ → E, IsSmoothCurve c → IsOpen (c ⁻¹' U) := by
  change @IsOpen E (⨆ (c : {c : ℝ → E // IsSmoothCurve c}),
    TopologicalSpace.coinduced c.1 inferInstance) U ↔ _
  rw [isOpen_iSup_iff]; simp only [isOpen_coinduced, Subtype.forall]

/-- The $c^\infty$-topology is finer than (or equal to) the ambient topology on `E`. -/
theorem cInftyTopology_le : cInftyTopology E ≤ ‹TopologicalSpace E› :=
  iSup_le fun c ↦ continuous_iff_coinduced_le.mp c.2.continuous

end CInftyTopologyDef

section WithCInftySynonym

/-- Type synonym for `E` carrying the Kriegl–Michor $c^\infty$-topology `cInftyTopology E`. -/
@[ext]
structure WithCInftyTopology (E : Type*) where
  /-- Coerce an element of `E` into `WithCInftyTopology E`. -/
  mk ::
  /-- Extract the underlying element of `E`. -/
  val : E

/-- Canonical bijection `E ≃ WithCInftyTopology E`. -/
@[expose] def toCInfty {E : Type*} : E ≃ WithCInftyTopology E :=
  ⟨WithCInftyTopology.mk, WithCInftyTopology.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Canonical bijection `WithCInftyTopology E ≃ E`. -/
@[expose] def ofCInfty {E : Type*} : WithCInftyTopology E ≃ E := toCInfty.symm

@[simp] theorem toCInfty_symm {E : Type*} : (toCInfty (E := E)).symm = ofCInfty := rfl

@[simp] theorem ofCInfty_symm {E : Type*} : (ofCInfty (E := E)).symm = toCInfty := rfl

@[simp] theorem ofCInfty_toCInfty {E : Type*} (x : E) : ofCInfty (toCInfty x) = x := rfl

@[simp] theorem toCInfty_ofCInfty {E : Type*} (x : WithCInftyTopology E) :
    toCInfty (ofCInfty x) = x := rfl

section WithCInftyTopologyProps

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]

/-- Topological space structure on `WithCInftyTopology E` induced by the canonical bijection
to `E` endowed with the $c^\infty$-topology. -/
instance instTopologicalSpaceWithCInftyTopology : TopologicalSpace (WithCInftyTopology E) :=
  TopologicalSpace.induced ofCInfty (cInftyTopology E)

/-- Open sets in `WithCInftyTopology E` are preimages under `toCInfty` of $c^\infty$-open sets. -/
@[simp]
theorem isOpen_withCInftyTopology_iff {U : Set (WithCInftyTopology E)} :
    IsOpen U ↔ @IsOpen E (cInftyTopology E) (toCInfty ⁻¹' U) := by
  change @IsOpen (WithCInftyTopology E) (TopologicalSpace.induced ofCInfty (cInftyTopology E)) U ↔ _
  rw [@isOpen_induced_iff (WithCInftyTopology E) E (cInftyTopology E) U ofCInfty]
  exact ⟨by rintro ⟨V, hV, rfl⟩; exact hV, fun hU ↦ ⟨toCInfty ⁻¹' U, hU, by ext x; simp⟩⟩

/-- The identity map `ofCInfty : WithCInftyTopology E → E` into the ambient topology is
continuous. -/
theorem continuous_ofCInfty : Continuous (ofCInfty : WithCInftyTopology E → E) := by
  rw [continuous_def]; intro U hU; rw [isOpen_withCInftyTopology_iff]
  exact cInftyTopology_le E U hU

/-- Every smooth curve `c : ℝ → E` is continuous when viewed as a map into
`WithCInftyTopology E`. -/
theorem continuous_toCInfty_of_isSmoothCurve {c : ℝ → E} (hc : IsSmoothCurve c) :
    Continuous (toCInfty ∘ c) := by
  rw [continuous_def]; intro U hU
  rw [isOpen_withCInftyTopology_iff, isOpen_cInftyTopology_iff] at hU; exact hU c hc

end WithCInftyTopologyProps

section WithCInftyProd

variable {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁] [TopologicalSpace E₁]
  [IsTopologicalAddGroup E₁] [ContinuousSMul ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
  [TopologicalSpace E₂] [IsTopologicalAddGroup E₂] [ContinuousSMul ℝ E₂]

/-- The Cartesian product of two $c^\infty$-open sets is $c^\infty$-open in `E₁ × E₂`. -/
theorem isOpen_cInftyTopology_prod_of_isOpen {U₁ : Set E₁} {U₂ : Set E₂}
    (hU₁ : @IsOpen E₁ (cInftyTopology E₁) U₁) (hU₂ : @IsOpen E₂ (cInftyTopology E₂) U₂) :
    @IsOpen (E₁ × E₂) (cInftyTopology (E₁ × E₂)) (U₁ ×ˢ U₂) := by
  rw [isOpen_cInftyTopology_iff] at hU₁ hU₂ ⊢; intro c hc
  rw [show c ⁻¹' (U₁ ×ˢ U₂) = ((fun t ↦ (c t).1) ⁻¹' U₁) ∩ ((fun t ↦ (c t).2) ⁻¹' U₂) by
    ext t; simp]
  exact (hU₁ _ hc.fst).inter (hU₂ _ hc.snd)

/-- First projection `WithCInftyTopology (E₁ × E₂) → WithCInftyTopology E₁` is continuous. -/
theorem continuous_toCInfty_fst :
    Continuous (fun p : WithCInftyTopology (E₁ × E₂) ↦ toCInfty (ofCInfty p).1) := by
  rw [continuous_def]; intro U hU; rw [isOpen_withCInftyTopology_iff] at hU ⊢
  rw [show toCInfty ⁻¹' ((fun p : WithCInftyTopology (E₁ × E₂) ↦
      toCInfty (ofCInfty p).1) ⁻¹' U) = (toCInfty ⁻¹' U) ×ˢ Set.univ by ext ⟨x, y⟩; simp]
  exact isOpen_cInftyTopology_prod_of_isOpen hU
    ((isOpen_cInftyTopology_iff E₂).mpr fun _ _ ↦ isOpen_univ)

/-- Second projection `WithCInftyTopology (E₁ × E₂) → WithCInftyTopology E₂` is continuous. -/
theorem continuous_toCInfty_snd :
    Continuous (fun p : WithCInftyTopology (E₁ × E₂) ↦ toCInfty (ofCInfty p).2) := by
  rw [continuous_def]; intro U hU; rw [isOpen_withCInftyTopology_iff] at hU ⊢
  rw [show toCInfty ⁻¹' ((fun p : WithCInftyTopology (E₁ × E₂) ↦
      toCInfty (ofCInfty p).2) ⁻¹' U) = Set.univ ×ˢ (toCInfty ⁻¹' U) by ext ⟨x, y⟩; simp]
  exact isOpen_cInftyTopology_prod_of_isOpen
    ((isOpen_cInftyTopology_iff E₁).mpr fun _ _ ↦ isOpen_univ) hU

end WithCInftyProd

/-- Local smooth curve extension of a Bastiani $C^\infty$ map `g : ℝ → G` on an open set `W ⊆ ℝ`
near a point `t₀ ∈ W`. -/
theorem exists_isSmoothCurve_eventuallyEq_of_contDiffOn {G : Type*}
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [ContinuousSMul ℝ G] {g : ℝ → G} {W : Set ℝ} (hW : IsOpen W)
    (hg : BastianiDiff.ContDiffOn ⊤ g W) {t₀ : ℝ} (ht₀ : t₀ ∈ W) :
    ∃ (gExt : ℝ → G) (δ : ℝ), 0 < δ ∧ Metric.ball t₀ δ ⊆ W ∧
      IsSmoothCurve gExt ∧ ∀ t ∈ Metric.ball t₀ δ, gExt t = g t := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW t₀ ht₀
  let b : ContDiffBump (0 : ℝ) :=
    { rIn := r / 4, rOut := r / 2, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  let ψ : ℝ → ℝ := fun t ↦ t₀ + b (t - t₀) * (t - t₀)
  have hψ_maps : MapsTo ψ Set.univ W := by
    intro t _; refine hball ?_; rw [Metric.mem_ball, Real.dist_eq]
    rw [show ψ t - t₀ = b (t - t₀) * (t - t₀) by simp [ψ], abs_mul, abs_of_nonneg b.nonneg]
    by_cases ht : |t - t₀| < r / 2
    · exact (mul_le_mul_of_nonneg_right b.le_one (abs_nonneg _)).trans_lt (by linarith)
    · simp [b.zero_of_le_dist (by simpa [b, Real.dist_eq] using not_lt.mp ht), hr]
  refine ⟨g ∘ ψ, r / 4, by positivity, (Metric.ball_subset_ball (by linarith)).trans hball, ?_, ?_⟩
  · rw [isSmoothCurve_iff_contDiffOn]
    exact contDiffOn_comp_real hg (contDiff_const.add ((b.contDiff.comp
      (contDiff_id.sub contDiff_const)).mul (contDiff_id.sub contDiff_const)))
      isOpen_univ hW hψ_maps
  · intro t ht
    have hmem : t - t₀ ∈ Metric.closedBall (0 : ℝ) b.rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      rw [Metric.mem_ball, Real.dist_eq] at ht; exact ht.le
    simp [Function.comp_apply, ψ, b.one_of_mem_closedBall hmem]

end WithCInftySynonym

end SmoothCurvesAndTopology

/-! ### Special Curve Lemma and Fréchet $c^\infty$-topology coincidence theorem -/

section SpecialCurveAndFrechetCoincidence

private noncomputable def specialBump : ContDiffBump (0 : ℝ) :=
  { rIn := 1 / 2, rOut := 1, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }

private noncomputable def specialTime (k : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ (k + 1)

private noncomputable def specialRadius (k : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ (k + 3)

private noncomputable def specialBumpTerm (k : ℕ) (s : ℝ) : ℝ :=
  specialBump ((specialRadius k)⁻¹ * (s - specialTime k))

private theorem specialBall_disjoint {j k : ℕ} (hjk : j ≠ k) :
    Disjoint (Metric.ball (specialTime j) (specialRadius j))
      (Metric.ball (specialTime k) (specialRadius k)) := by
  wlog hlt : j < k generalizing j k
  · exact (this hjk.symm (lt_of_le_of_ne (not_lt.mp hlt) hjk.symm)).symm
  rw [Set.disjoint_left]; intro s hsj hsk
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hsj hsk
  have hle : specialTime k ≤ specialTime (j + 1) := by
    unfold specialTime
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_right hlt 1)
  have htj : 0 < specialTime j := by unfold specialTime; positivity
  have hrj : specialRadius j = (4 : ℝ)⁻¹ * specialTime j := by
    unfold specialRadius specialTime; ring
  have hrk : specialRadius k = (4 : ℝ)⁻¹ * specialTime k := by
    unfold specialRadius specialTime; ring
  have htk1 : specialTime (j + 1) = (2 : ℝ)⁻¹ * specialTime j := by
    unfold specialTime; ring
  linarith

private theorem specialBumpTerm_eq_zero_of_notMem {k : ℕ} {s : ℝ}
    (hs : s ∉ Metric.ball (specialTime k) (specialRadius k)) : specialBumpTerm k s = 0 := by
  unfold specialBumpTerm; refine specialBump.zero_of_le_dist ?_
  have hr : 0 < specialRadius k := by unfold specialRadius; positivity
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr hr)]
  rw [Metric.mem_ball, Real.dist_eq, not_lt] at hs
  calc specialBump.rOut = (specialRadius k)⁻¹ * specialRadius k := (inv_mul_cancel₀ hr.ne').symm
    _ ≤ (specialRadius k)⁻¹ * |s - specialTime k| :=
      mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hr.le)

private theorem exists_bound_iteratedFDeriv_specialBump (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, ‖iteratedFDeriv ℝ m specialBump u‖ ≤ C := by
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : ℝ) specialBump.rOut).exists_bound_of_continuousOn
    (specialBump.contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm.continuousOn
  refine ⟨max C₀ 0, le_max_right _ _, fun u ↦ ?_⟩
  by_cases hu : u ∈ Metric.closedBall (0 : ℝ) specialBump.rOut
  · exact (by simpa using hC₀ u hu : ‖iteratedFDeriv ℝ m (specialBump : ℝ → ℝ) u‖ ≤ C₀).trans
      (le_max_left _ _)
  · rw [Metric.mem_closedBall, not_le] at hu
    have hev : (specialBump : ℝ → ℝ) =ᶠ[𝓝 u] 0 := by
      filter_upwards [(isOpen_lt continuous_const
        (continuous_id.dist continuous_const)).mem_nhds hu] with v
        (hv : specialBump.rOut < dist v 0)
      exact specialBump.zero_of_le_dist hv.le
    rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds]; simp

private theorem norm_iteratedFDeriv_specialBumpTerm_le (k m : ℕ) (C : ℝ)
    (hC : ∀ u : ℝ, ‖iteratedFDeriv ℝ m specialBump u‖ ≤ C) (s : ℝ) :
    ‖iteratedFDeriv ℝ m (specialBumpTerm k) s‖ ≤ ((specialRadius k)⁻¹) ^ m * C := by
  have hr : 0 < specialRadius k := by unfold specialRadius; positivity
  let g : ℝ → ℝ := fun z ↦ specialBump ((specialRadius k)⁻¹ • z)
  rw [show specialBumpTerm k = fun z ↦ g (z - specialTime k) by
    ext z; simp [specialBumpTerm, g, smul_eq_mul], iteratedFDeriv_comp_sub m (specialTime k) s]
  have hid := congrFun (iteratedFDeriv_comp_const_smul (𝕜 := ℝ) (i := m) (f := specialBump)
    (specialRadius k)⁻¹ (specialBump.contDiff.of_le (by exact_mod_cast le_top)))
    (s - specialTime k)
  change ‖iteratedFDeriv ℝ m (fun z ↦ specialBump ((specialRadius k)⁻¹ • z))
    (s - specialTime k)‖ ≤ _
  rw [hid, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hr.le) m)]
  exact mul_le_mul_of_nonneg_left (hC _) (pow_nonneg (inv_nonneg.mpr hr.le) m)

private theorem summable_specialCurve_bound (m : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    Summable (fun k : ℕ ↦ ((specialRadius k)⁻¹) ^ m * C * (4 : ℝ)⁻¹ ^ (k ^ 2)) := by
  have hgeom : Summable (fun k : ℕ ↦ (8 : ℝ) ^ m * C * (2 : ℝ)⁻¹ ^ k) := by
    simpa [smul_eq_mul] using summable_geometric_two.const_smul ((8 : ℝ) ^ m * C)
  rw [← summable_nat_add_iff (m + 1)] at hgeom ⊢
  refine Summable.of_nonneg_of_le (fun k ↦ by
    have hr : 0 ≤ specialRadius (k + (m + 1)) := by unfold specialRadius; positivity
    positivity) (fun k ↦ ?_) hgeom
  set n := k + (m + 1)
  have hr_inv : (specialRadius n)⁻¹ = (8 : ℝ) * (2 : ℝ) ^ n := by
    unfold specialRadius; rw [inv_pow, inv_inv, pow_add]; ring
  have hpow4 : (4 : ℝ)⁻¹ ^ (n ^ 2) = (2 : ℝ)⁻¹ ^ (2 * n ^ 2) := by
    rw [show (4 : ℝ)⁻¹ = (2 : ℝ)⁻¹ ^ 2 by norm_num, ← pow_mul]
  have hexp_le : n ≤ 2 * n ^ 2 - m * n := by
    have h1 : m * n + n ≤ n ^ 2 :=
      calc m * n + n = (m + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n (by omega)
        _ = n ^ 2 := (sq n).symm
    have h2 : n ^ 2 ≤ 2 * n ^ 2 := by omega
    omega
  have hm_le : m * n ≤ 2 * n ^ 2 := by
    have : m * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
    have : n * n ≤ 2 * n ^ 2 := by rw [← sq]; omega
    omega
  calc ((specialRadius n)⁻¹) ^ m * C * (4 : ℝ)⁻¹ ^ (n ^ 2)
      = (8 : ℝ) ^ m * C * ((2 : ℝ) ^ (m * n) * (2 : ℝ)⁻¹ ^ (2 * n ^ 2)) := by
          rw [hr_inv, mul_pow, ← pow_mul, mul_comm n m, hpow4]; ring
    _ = (8 : ℝ) ^ m * C * (2 : ℝ)⁻¹ ^ (2 * n ^ 2 - m * n) := by
          rw [mul_comm ((2 : ℝ) ^ (m * n)),
            show (2 : ℝ) ^ (m * n) = ((2 : ℝ)⁻¹ ^ (m * n))⁻¹ by simp,
            ← pow_sub₀ (2 : ℝ)⁻¹ (by norm_num) hm_le]
    _ ≤ (8 : ℝ) ^ m * C * (2 : ℝ)⁻¹ ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp_le)
            (by positivity)

/-- **Kriegl–Michor Special Curve Lemma (KM 2.8)**: in a real Fréchet space `E` with a monotone
defining sequence of seminorms `p : ℕ → Seminorm ℝ E`, any rapidly decaying sequence `x : ℕ → E`
satisfying `p k (x k) ≤ 4⁻¹ ^ (k ^ 2)` is interpolated by a smooth curve `c : ℝ → E` at
`t k = 2⁻¹ ^ (k + 1) → 0` with `c 0 = 0`. -/
theorem specialCurveLemma {E : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [hE : IsFrechetSpace ℝ E] {p : ℕ → Seminorm ℝ E} (hp_mono : Monotone p)
    (hp_ws : WithSeminorms p) {x : ℕ → E}
    (hx : ∀ k : ℕ, p k (x k) ≤ (4 : ℝ)⁻¹ ^ (k ^ 2)) :
    ∃ (c : ℝ → E) (t : ℕ → ℝ), IsSmoothCurve c ∧ (∀ k, 0 < t k) ∧
      Tendsto t atTop (𝓝 0) ∧ c 0 = 0 ∧ ∀ k, c (t k) = x k := by
  have := hE.isUniformAddGroup; have := hE.t2Space; have := hE.completeSpace
  have := hE.polynormableSpace; have := PolynormableSpace.continuousSMul ℝ E
  let c : ℝ → E := fun s ↦ ∑' k : ℕ, specialBumpTerm k s • x k
  have hsupp_fin : ∀ s : ℝ, (Function.support fun k : ℕ ↦ specialBumpTerm k s • x k).Finite := by
    intro s; refine Set.Subsingleton.finite fun j hj k hk ↦ ?_; by_contra hjk
    have hsj : s ∈ Metric.ball (specialTime j) (specialRadius j) := by
      by_contra hnot; exact hj (by simp [specialBumpTerm_eq_zero_of_notMem hnot])
    have hsk : s ∈ Metric.ball (specialTime k) (specialRadius k) := by
      by_contra hnot; exact hk (by simp [specialBumpTerm_eq_zero_of_notMem hnot])
    exact Set.disjoint_left.mp (specialBall_disjoint hjk) hsj hsk
  have hsum : ∀ s : ℝ, Summable (fun k : ℕ ↦ specialBumpTerm k s • x k) := fun s ↦
    summable_of_ne_finset_zero (s := (hsupp_fin s).toFinset) fun k hk ↦ by
      rw [(hsupp_fin s).mem_toFinset, Function.mem_support, not_not] at hk; exact hk
  have ht_pos : ∀ k, 0 < specialTime k := fun k ↦ by unfold specialTime; positivity
  refine ⟨c, specialTime, ?_, ht_pos,
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1), ?_, ?_⟩
  · rw [isSmoothCurve_iff_contDiffOn,
      BastianiDiff.contDiffOn_iff_toLocalCompletion hp_ws isOpen_univ]
    intro i
    let L : E →L[ℝ] (p i).LocalCompletion :=
      ⟨(p i).toLocalCompletion, (p i).continuous_toLocalCompletion (hp_ws.continuous_seminorm i)⟩
    rw [show (fun s : ℝ ↦ (p i).toLocalCompletion (c s)) =
        fun s : ℝ ↦ ∑' k : ℕ, specialBumpTerm k s • (p i).toLocalCompletion (x k) by
      ext s; change L (∑' k : ℕ, specialBumpTerm k s • x k) = _
      rw [L.map_tsum (hsum s)]; exact tsum_congr fun k ↦ L.map_smul (specialBumpTerm k s) (x k),
      ← BastianiDiff.contDiff_iff_contDiffOn_univ]
    refine BastianiDiff.ContDiff.of_normed ?_
    choose C hC0 hC using exists_bound_iteratedFDeriv_specialBump
    let v : ℕ → ℕ → ℝ := fun m k ↦
      if k < i then ((specialRadius k)⁻¹) ^ m * C m * ‖(p i).toLocalCompletion (x k)‖
      else ((specialRadius k)⁻¹) ^ m * C m * (4 : ℝ)⁻¹ ^ (k ^ 2)
    have hterm_cd : ∀ k : ℕ, _root_.ContDiff ℝ (⊤ : ℕ∞)
        (fun s : ℝ ↦ specialBumpTerm k s • (p i).toLocalCompletion (x k)) := fun k ↦
      (specialBump.contDiff.comp (ContDiff.mul
        (f := fun _ : ℝ ↦ (specialRadius k)⁻¹) (g := fun x : ℝ ↦ x - specialTime k)
        contDiff_const (contDiff_id.sub contDiff_const))).smul contDiff_const
    refine contDiff_tsum (v := v) (N := (⊤ : ℕ∞)) hterm_cd (fun m _ ↦ ?_) (fun m k s _ ↦ ?_)
    · rw [← summable_nat_add_iff i, show (fun k : ℕ ↦ v m (k + i)) = fun k : ℕ ↦
          ((specialRadius (k + i))⁻¹) ^ m * C m * (4 : ℝ)⁻¹ ^ ((k + i) ^ 2) by
        ext k; simp [v, show ¬ (k + i < i) by omega]]
      exact (summable_nat_add_iff i).mpr (summable_specialCurve_bound m (C m) (hC0 m))
    · let S : ℝ →L[ℝ] (p i).LocalCompletion :=
        ContinuousLinearMap.toSpanSingleton ℝ ((p i).toLocalCompletion (x k))
      rw [show (fun z : ℝ ↦ specialBumpTerm k z • (p i).toLocalCompletion (x k)) =
        S ∘ specialBumpTerm k by ext z; simp [S]]
      have hterm_k : _root_.ContDiff ℝ (⊤ : ℕ∞) (specialBumpTerm k) :=
        specialBump.contDiff.comp (ContDiff.mul
          (f := fun _ : ℝ ↦ (specialRadius k)⁻¹) (g := fun x : ℝ ↦ x - specialTime k)
          contDiff_const (contDiff_id.sub contDiff_const))
      have h1 := S.norm_iteratedFDeriv_comp_left (x := s)
        (hterm_k.contDiffAt (x := s)) (n := m) (N := ∞) (by exact_mod_cast le_top)
      have hS_norm : ‖S‖ ≤ ‖(p i).toLocalCompletion (x k)‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun r ↦ by
          simp [S, norm_smul, mul_comm]
      have h2 : ‖S‖ * ‖iteratedFDeriv ℝ m (specialBumpTerm k) s‖ ≤
          ((specialRadius k)⁻¹) ^ m * C m * ‖(p i).toLocalCompletion (x k)‖ :=
        calc ‖S‖ * ‖iteratedFDeriv ℝ m (specialBumpTerm k) s‖
              ≤ ‖(p i).toLocalCompletion (x k)‖ * (((specialRadius k)⁻¹) ^ m * C m) :=
                mul_le_mul hS_norm (norm_iteratedFDeriv_specialBumpTerm_le k m (C m) (hC m) s)
                  (norm_nonneg _) (norm_nonneg _)
          _ = ((specialRadius k)⁻¹) ^ m * C m * ‖(p i).toLocalCompletion (x k)‖ := by ring
      refine h1.trans (h2.trans ?_)
      by_cases hki : k < i
      · simp [v, hki]
      · simp only [v, hki, ↓reduceIte]
        have hr_pos : 0 < specialRadius k := by unfold specialRadius; positivity
        refine mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (pow_nonneg (inv_nonneg.mpr hr_pos.le) m) (hC0 m))
        rw [Seminorm.norm_toLocalCompletion]
        exact (hp_mono (not_lt.mp hki) (x k)).trans (hx k)
  · have h0 : ∀ k, specialBumpTerm k 0 = 0 := fun k ↦ specialBumpTerm_eq_zero_of_notMem (by
      rw [Metric.mem_ball, Real.dist_eq, zero_sub, abs_neg, abs_of_pos (ht_pos k),
        show specialRadius k = (4 : ℝ)⁻¹ * specialTime k by unfold specialRadius specialTime; ring]
      linarith [ht_pos k])
    simp [c, h0]
  · intro k
    have hne : ∀ j ≠ k, specialBumpTerm j (specialTime k) = 0 := fun j hj ↦
      specialBumpTerm_eq_zero_of_notMem (Set.disjoint_left.mp (specialBall_disjoint hj.symm)
        (Metric.mem_ball_self (by unfold specialRadius; positivity)))
    have hself : specialBumpTerm k (specialTime k) = 1 := by
      unfold specialBumpTerm; rw [sub_self, mul_zero]
      exact specialBump.one_of_mem_closedBall (Metric.mem_closedBall_self specialBump.rIn_pos.le)
    change (∑' j : ℕ, specialBumpTerm j (specialTime k) • x j) = x k
    rw [tsum_eq_single k (fun j hj ↦ by rw [hne j hj, zero_smul]), hself, one_smul]

/-- **Fréchet $c^\infty$-Topology Coincidence Theorem (KM Theorem 4.11(1))**: on every real Fréchet
space `E`, the Kriegl–Michor $c^\infty$-topology coincides with the ambient Fréchet topology. -/
theorem cInftyTopology_eq_of_isFrechetSpace (E : Type*) [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [hE : IsFrechetSpace ℝ E] :
    cInftyTopology E = UniformSpace.toTopologicalSpace := by
  have := hE.isUniformAddGroup; have := hE.polynormableSpace
  have := PolynormableSpace.continuousSMul ℝ E
  apply le_antisymm (cInftyTopology_le E)
  intro U hU; rw [isOpen_iff_mem_nhds]; intro x₀ hx₀; by_contra hnot
  obtain ⟨p, hp_mono, hp_ws⟩ := IsFrechetSpace.exists_monotone_nat (𝕜 := ℝ) (E := E)
  have hex : ∀ k : ℕ, ∃ y : E, p k (y - x₀) < (4 : ℝ)⁻¹ ^ (k ^ 2) ∧ y ∉ U := fun k ↦ by
    have hV_open : IsOpen {y : E | p k (y - x₀) < (4 : ℝ)⁻¹ ^ (k ^ 2)} :=
      isOpen_lt ((hp_ws.continuous_seminorm k).comp (continuous_id.sub continuous_const))
        continuous_const
    have hx₀V : x₀ ∈ {y : E | p k (y - x₀) < (4 : ℝ)⁻¹ ^ (k ^ 2)} := by
      simp only [mem_ofPred_eq, sub_self, map_zero]; positivity
    by_contra hno; push Not at hno
    exact hnot (mem_of_superset (hV_open.mem_nhds hx₀V) hno)
  choose y hy_lt hy_notU using hex
  obtain ⟨c, t, hc, _, ht_lim, hc0, hct⟩ :=
    specialCurveLemma hp_mono hp_ws (x := fun k ↦ y k - x₀) fun k ↦ (hy_lt k).le
  have hpre_open : IsOpen ((fun s ↦ x₀ + c s) ⁻¹' U) :=
    (isOpen_cInftyTopology_iff E).mp hU _ ((IsSmoothCurve.const x₀).add hc)
  obtain ⟨k, hk⟩ := (ht_lim.eventually
    (hpre_open.mem_nhds (by simpa [hc0] using hx₀ : (0 : ℝ) ∈ (fun s ↦ x₀ + c s) ⁻¹' U))).exists
  exact hy_notU k (by simpa [hct k] using hk)

end SpecialCurveAndFrechetCoincidence

/-! ### Kriegl–Michor convenient smooth maps ($c^\infty$-smoothness) -/

section ConvenientSmoothMaps

section SmoothMapDefs

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousSMul ℝ F]

/-- A map `f : E → F` is **conveniently smooth ($c^\infty$-smooth) on `U`**
(`IsConvenientSmoothOn f U`) if `U` is $c^\infty$-open in `E` and `f ∘ c` is Bastiani $C^\infty$
on `V` for every open `V ⊆ ℝ` and every Bastiani $C^\infty$ curve `c : ℝ → E` mapping `V` into `U`.
-/
def IsConvenientSmoothOn (f : E → F) (U : Set E) : Prop :=
  @IsOpen E (cInftyTopology E) U ∧
    ∀ (c : ℝ → E) (V : Set ℝ), IsOpen V → BastianiDiff.ContDiffOn ⊤ c V →
      MapsTo c V U → BastianiDiff.ContDiffOn ⊤ (f ∘ c) V

/-- A map `f : E → F` is **globally conveniently smooth** (`IsConvenientSmooth f`) if
`IsConvenientSmoothOn f Set.univ`. -/
def IsConvenientSmooth (f : E → F) : Prop := IsConvenientSmoothOn f Set.univ

/-- Definitional characterization of `IsConvenientSmoothOn`. -/
theorem isConvenientSmoothOn_def (f : E → F) (U : Set E) :
    IsConvenientSmoothOn f U = (@IsOpen E (cInftyTopology E) U ∧
      ∀ (c : ℝ → E) (V : Set ℝ), IsOpen V → BastianiDiff.ContDiffOn ⊤ c V →
        MapsTo c V U → BastianiDiff.ContDiffOn ⊤ (f ∘ c) V) := propext Iff.rfl

/-- Equivalence characterization of `IsConvenientSmoothOn`. -/
@[simp, grind =]
theorem isConvenientSmoothOn_iff {f : E → F} {U : Set E} :
    IsConvenientSmoothOn f U ↔ @IsOpen E (cInftyTopology E) U ∧
      ∀ (c : ℝ → E) (V : Set ℝ), IsOpen V → BastianiDiff.ContDiffOn ⊤ c V →
        MapsTo c V U → BastianiDiff.ContDiffOn ⊤ (f ∘ c) V := Iff.rfl

/-- Definitional characterization of `IsConvenientSmooth`. -/
theorem isConvenientSmooth_def (f : E → F) :
    IsConvenientSmooth f = IsConvenientSmoothOn f Set.univ := propext Iff.rfl

/-- Equivalence characterization of `IsConvenientSmooth`. -/
@[simp, grind =]
theorem isConvenientSmooth_iff {f : E → F} :
    IsConvenientSmooth f ↔ ∀ (c : ℝ → E) (V : Set ℝ), IsOpen V →
      BastianiDiff.ContDiffOn ⊤ c V → BastianiDiff.ContDiffOn ⊤ (f ∘ c) V := by
  have huniv : @IsOpen E (cInftyTopology E) Set.univ :=
    (isOpen_cInftyTopology_iff E).mpr fun _ _ ↦ isOpen_univ
  simp only [IsConvenientSmooth, isConvenientSmoothOn_iff, huniv, mapsTo_univ, true_and,
    forall_true_left]

/-- The identity map is $c^\infty$-smooth on any $c^\infty$-open set `U`. -/
theorem isConvenientSmoothOn_id {U : Set E} (hU : @IsOpen E (cInftyTopology E) U) :
    IsConvenientSmoothOn (id : E → E) U := ⟨hU, fun _ _ _ hc _ ↦ hc⟩

/-- The identity map is globally $c^\infty$-smooth. -/
theorem isConvenientSmooth_id : IsConvenientSmooth (id : E → E) :=
  isConvenientSmooth_iff.mpr fun _ _ _ hc ↦ hc

/-- A constant map is $c^\infty$-smooth on any $c^\infty$-open set `U`. -/
theorem isConvenientSmoothOn_const (y : F) {U : Set E}
    (hU : @IsOpen E (cInftyTopology E) U) : IsConvenientSmoothOn (fun _ : E ↦ y) U := by
  refine ⟨hU, fun _ V _ _ _ ↦ ?_⟩
  rw [BastianiDiff.contDiffOn_def]; exact fun m _ ↦ contDiffOnNat_const_general m y V

/-- A constant map is globally $c^\infty$-smooth. -/
theorem isConvenientSmooth_const (y : F) : IsConvenientSmooth (fun _ : E ↦ y) :=
  isConvenientSmoothOn_const y ((isOpen_cInftyTopology_iff E).mpr fun _ _ ↦ isOpen_univ)

/-- Domain restriction for `IsConvenientSmoothOn`. -/
theorem IsConvenientSmoothOn.mono {f : E → F} {U V : Set E} (hf : IsConvenientSmoothOn f U)
    (hV : @IsOpen E (cInftyTopology E) V) (hVU : V ⊆ U) : IsConvenientSmoothOn f V :=
  ⟨hV, fun c W hW hc hWV ↦ hf.2 c W hW hc (hWV.mono_right hVU)⟩

/-- Local congruence on `U` for `IsConvenientSmoothOn`. -/
theorem IsConvenientSmoothOn.congr [IsTopologicalAddGroup F] {f f₁ : E → F} {U : Set E}
    (hf : IsConvenientSmoothOn f U) (hfg : ∀ x ∈ U, f₁ x = f x) :
    IsConvenientSmoothOn f₁ U :=
  ⟨hf.1, fun c V hV hc hVU ↦ (hf.2 c V hV hc hVU).congr hV fun t ht ↦ hfg (c t) (hVU ht)⟩

end SmoothMapDefs

section SmoothMapCategoryAndAlgebra

variable {E F G : Type*}
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousSMul ℝ F]
  [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [ContinuousSMul ℝ G]

/-- **Chain rule for $c^\infty$-smooth maps**: composition of $c^\infty$-smooth maps is
$c^\infty$-smooth. -/
theorem IsConvenientSmoothOn.comp {f : E → F} {g : F → G} {U : Set E} {W : Set F}
    (hg : IsConvenientSmoothOn g W) (hf : IsConvenientSmoothOn f U) (hUW : MapsTo f U W) :
    IsConvenientSmoothOn (g ∘ f) U :=
  ⟨hf.1, fun c V hV hc hVU ↦ hg.2 (f ∘ c) V hV (hf.2 c V hV hc hVU) (hUW.comp hVU)⟩

/-- Global chain rule for `IsConvenientSmooth`. -/
theorem IsConvenientSmooth.comp {f : E → F} {g : F → G}
    (hg : IsConvenientSmooth g) (hf : IsConvenientSmooth f) : IsConvenientSmooth (g ∘ f) :=
  IsConvenientSmoothOn.comp hg hf (mapsTo_univ f Set.univ)

section SmoothAlgebraOps

variable [IsTopologicalAddGroup F]

/-- Every continuous linear map `L : E →L[ℝ] F` is $c^\infty$-smooth on any $c^\infty$-open set. -/
theorem isConvenientSmoothOn_clm [IsTopologicalAddGroup E] (L : E →L[ℝ] F) {U : Set E}
    (hU : @IsOpen E (cInftyTopology E) U) : IsConvenientSmoothOn L U :=
  ⟨hU, fun _ _ _ hc _ ↦ hc.clm_comp L⟩

/-- Every continuous linear map `L : E →L[ℝ] F` is globally $c^\infty$-smooth. -/
theorem isConvenientSmooth_clm [IsTopologicalAddGroup E] (L : E →L[ℝ] F) :
    IsConvenientSmooth L :=
  isConvenientSmoothOn_clm L ((isOpen_cInftyTopology_iff E).mpr fun _ _ ↦ isOpen_univ)

/-- Sum of two $c^\infty$-smooth maps on `U` is $c^\infty$-smooth on `U`. -/
theorem IsConvenientSmoothOn.add {f g : E → F} {U : Set E} (hf : IsConvenientSmoothOn f U)
    (hg : IsConvenientSmoothOn g U) : IsConvenientSmoothOn (fun x ↦ f x + g x) U :=
  ⟨hf.1, fun c V hV hc hVU ↦ (hf.2 c V hV hc hVU).add (hg.2 c V hV hc hVU)⟩

/-- Global sum of two $c^\infty$-smooth maps is $c^\infty$-smooth. -/
theorem IsConvenientSmooth.add {f g : E → F} (hf : IsConvenientSmooth f)
    (hg : IsConvenientSmooth g) : IsConvenientSmooth (fun x ↦ f x + g x) :=
  IsConvenientSmoothOn.add hf hg

/-- Negation of a $c^\infty$-smooth map on `U` is $c^\infty$-smooth on `U`. -/
theorem IsConvenientSmoothOn.neg {f : E → F} {U : Set E} (hf : IsConvenientSmoothOn f U) :
    IsConvenientSmoothOn (fun x ↦ -f x) U :=
  ⟨hf.1, fun c V hV hc hVU ↦ (hf.2 c V hV hc hVU).neg⟩

/-- Global negation of a $c^\infty$-smooth map is $c^\infty$-smooth. -/
theorem IsConvenientSmooth.neg {f : E → F} (hf : IsConvenientSmooth f) :
    IsConvenientSmooth (fun x ↦ -f x) :=
  IsConvenientSmoothOn.neg hf

/-- Difference of two $c^\infty$-smooth maps on `U` is $c^\infty$-smooth on `U`. -/
theorem IsConvenientSmoothOn.sub {f g : E → F} {U : Set E} (hf : IsConvenientSmoothOn f U)
    (hg : IsConvenientSmoothOn g U) : IsConvenientSmoothOn (fun x ↦ f x - g x) U :=
  ⟨hf.1, fun c V hV hc hVU ↦ (hf.2 c V hV hc hVU).sub (hg.2 c V hV hc hVU)⟩

/-- Global difference of two $c^\infty$-smooth maps is $c^\infty$-smooth. -/
theorem IsConvenientSmooth.sub {f g : E → F} (hf : IsConvenientSmooth f)
    (hg : IsConvenientSmooth g) : IsConvenientSmooth (fun x ↦ f x - g x) :=
  IsConvenientSmoothOn.sub hf hg

/-- Scalar product of a $c^\infty$-smooth scalar function and vector map is $c^\infty$-smooth. -/
theorem IsConvenientSmoothOn.smul {r : E → ℝ} {f : E → F} {U : Set E}
    (hr : IsConvenientSmoothOn r U) (hf : IsConvenientSmoothOn f U) :
    IsConvenientSmoothOn (fun x ↦ r x • f x) U :=
  ⟨hf.1, fun c V hV hc hVU ↦ (hr.2 c V hV hc hVU).smul (hf.2 c V hV hc hVU)⟩

/-- Constant scalar multiple of a $c^\infty$-smooth map is $c^\infty$-smooth. -/
theorem IsConvenientSmoothOn.const_smul (r : ℝ) {f : E → F} {U : Set E}
    (hf : IsConvenientSmoothOn f U) : IsConvenientSmoothOn (fun x ↦ r • f x) U :=
  ⟨hf.1, fun c V hV hc hVU ↦ (hf.2 c V hV hc hVU).const_smul r⟩

/-- Pairing `x ↦ (f x, g x)` of two $c^\infty$-smooth maps is $c^\infty$-smooth. -/
theorem IsConvenientSmoothOn.prodMk [IsTopologicalAddGroup G] {f : E → F} {g : E → G} {U : Set E}
    (hf : IsConvenientSmoothOn f U) (hg : IsConvenientSmoothOn g U) :
    IsConvenientSmoothOn (fun x ↦ (f x, g x)) U :=
  ⟨hf.1, fun c V hV hc hVU ↦ (hf.2 c V hV hc hVU).prodMk (hg.2 c V hV hc hVU)⟩

/-- Global pairing `x ↦ (f x, g x)` of two $c^\infty$-smooth maps is $c^\infty$-smooth. -/
theorem IsConvenientSmooth.prodMk [IsTopologicalAddGroup G] {f : E → F} {g : E → G}
    (hf : IsConvenientSmooth f) (hg : IsConvenientSmooth g) :
    IsConvenientSmooth (fun x ↦ (f x, g x)) :=
  IsConvenientSmoothOn.prodMk hf hg

end SmoothAlgebraOps

variable [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]

/-- First coordinate projection `Prod.fst : E × F → E` is $c^\infty$-smooth on $c^\infty$-open sets.
-/
theorem isConvenientSmoothOn_fst {U : Set (E × F)}
    (hU : @IsOpen (E × F) (cInftyTopology (E × F)) U) :
    IsConvenientSmoothOn (Prod.fst : E × F → E) U :=
  isConvenientSmoothOn_clm (ContinuousLinearMap.fst ℝ E F) hU

/-- First coordinate projection `Prod.fst : E × F → E` is globally $c^\infty$-smooth. -/
theorem isConvenientSmooth_fst : IsConvenientSmooth (Prod.fst : E × F → E) :=
  isConvenientSmooth_clm (ContinuousLinearMap.fst ℝ E F)

/-- Second coordinate projection `Prod.snd : E × F → F` is $c^\infty$-smooth on $c^\infty$-open
sets. -/
theorem isConvenientSmoothOn_snd {U : Set (E × F)}
    (hU : @IsOpen (E × F) (cInftyTopology (E × F)) U) :
    IsConvenientSmoothOn (Prod.snd : E × F → F) U :=
  isConvenientSmoothOn_clm (ContinuousLinearMap.snd ℝ E F) hU

/-- Second coordinate projection `Prod.snd : E × F → F` is globally $c^\infty$-smooth. -/
theorem isConvenientSmooth_snd : IsConvenientSmooth (Prod.snd : E × F → F) :=
  isConvenientSmooth_clm (ContinuousLinearMap.snd ℝ E F)

end SmoothMapCategoryAndAlgebra

section SmoothMapContinuityAndBridges

/-- Every $c^\infty$-smooth map `f : E → F` on `U` is continuous with respect to the
$c^\infty$-topologies on `E` and `F`. -/
theorem IsConvenientSmoothOn.continuousOn_cInfty {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] {f : E → F} {U : Set E} (hf : IsConvenientSmoothOn f U) :
    ContinuousOn (toCInfty ∘ f ∘ ofCInfty) (toCInfty '' U) := by
  have hs_open : IsOpen (toCInfty '' U) := isOpen_withCInftyTopology_iff.mpr
    (by simpa [Set.preimage_image_eq _ toCInfty.injective] using hf.1)
  rw [continuousOn_open_iff hs_open]; intro t ht_open
  rw [isOpen_withCInftyTopology_iff] at ht_open ⊢
  rw [show toCInfty ⁻¹' ((toCInfty '' U) ∩ (toCInfty ∘ f ∘ ofCInfty) ⁻¹' t) =
    U ∩ f ⁻¹' (toCInfty ⁻¹' t) by ext x; simp, isOpen_cInftyTopology_iff]
  intro c hc
  have hW_open : IsOpen (c ⁻¹' U) := (isOpen_cInftyTopology_iff E).mp hf.1 c hc
  have hfc : BastianiDiff.ContDiffOn ⊤ (f ∘ c) (c ⁻¹' U) :=
    hf.2 c (c ⁻¹' U) hW_open ((isSmoothCurve_iff_contDiffOn.mp hc).mono (subset_univ _))
      (mapsTo_preimage c U)
  rw [isOpen_iff_mem_nhds]; intro t₀ ht₀
  obtain ⟨gExt, δ, hδ, hball, hgExt, heq⟩ :=
    exists_isSmoothCurve_eventuallyEq_of_contDiffOn hW_open hfc ht₀.1
  have hg_open : IsOpen (gExt ⁻¹' (toCInfty ⁻¹' t)) :=
    (isOpen_cInftyTopology_iff F).mp ht_open gExt hgExt
  refine mem_of_superset ((Metric.isOpen_ball.inter hg_open).mem_nhds
    ⟨Metric.mem_ball_self hδ, by simpa [heq t₀ (Metric.mem_ball_self hδ)] using ht₀.2⟩)
    fun s hs ↦ ⟨hball hs.1, by simpa [heq s hs.1] using hs.2⟩

/-- Every globally $c^\infty$-smooth map is continuous between the $c^\infty$-topologies. -/
theorem IsConvenientSmooth.continuous_cInfty {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] {f : E → F} (hf : IsConvenientSmooth f) :
    Continuous (toCInfty ∘ f ∘ ofCInfty) := by
  rw [← continuousOn_univ]; simpa using hf.continuousOn_cInfty

/-- Canonical homeomorphism `E ≃ₜ WithCInftyTopology E` for a real Fréchet space `E`. -/
@[expose]
def toCInftyHomeomorph (E : Type*) [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [IsFrechetSpace ℝ E] : E ≃ₜ WithCInftyTopology E where
  toEquiv := toCInfty
  continuous_toFun := by
    rw [continuous_def]; intro U hU
    rw [isOpen_withCInftyTopology_iff, cInftyTopology_eq_of_isFrechetSpace E] at hU; exact hU
  continuous_invFun := continuous_ofCInfty

@[simp] theorem toCInftyHomeomorph_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [IsFrechetSpace ℝ E] (x : E) : toCInftyHomeomorph E x = toCInfty x := rfl

@[simp] theorem toCInftyHomeomorph_symm_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [IsFrechetSpace ℝ E] (x : WithCInftyTopology E) :
    (toCInftyHomeomorph E).symm x = ofCInfty x := rfl

/-- On real Fréchet spaces, every $c^\infty$-smooth map on `U` has open domain `U` and is
continuous on `U` in the Fréchet topologies. -/
theorem IsConvenientSmoothOn.continuousOn_of_isFrechetSpace {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [UniformSpace E] [hE : IsFrechetSpace ℝ E]
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [hF : IsFrechetSpace ℝ F]
    {f : E → F} {U : Set E} (hf : IsConvenientSmoothOn f U) :
    IsOpen U ∧ ContinuousOn f U := by
  have := hF.isUniformAddGroup
  have hU : IsOpen U := by have h := hf.1; rwa [cInftyTopology_eq_of_isFrechetSpace E] at h
  have hcont : ContinuousOn f U := by
    simpa [Function.comp_def] using
      (toCInftyHomeomorph F).symm.continuous.comp_continuousOn
        (hf.continuousOn_cInfty.comp (toCInftyHomeomorph E).continuous.continuousOn
          (mapsTo_image toCInfty U))
  exact ⟨hU, hcont⟩

end SmoothMapContinuityAndBridges

end ConvenientSmoothMaps

end ConvenientCalculus

namespace BastianiDiff

open ConvenientCalculus in
/-- **Bastiani-to-Convenient Bridge**: every Michal–Bastiani $C^\infty$ map on an open set `U`
into a polynormable space is $c^\infty$-smooth on `U`. -/
theorem ContDiffOn.isConvenientSmoothOn {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [PolynormableSpace ℝ F] {f : E → F} {U : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ⊤ f U) :
    IsConvenientSmoothOn f U := by
  have := PolynormableSpace.isTopologicalAddGroup ℝ F
  have := PolynormableSpace.continuousSMul ℝ F
  exact ⟨cInftyTopology_le E U hU, fun c V hV hc hmaps ↦ hf.comp hc hV hU hmaps⟩

open ConvenientCalculus in
/-- Every globally Michal–Bastiani $C^\infty$ map into a polynormable space is globally
$c^\infty$-smooth. -/
theorem ContDiff.isConvenientSmooth {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [PolynormableSpace ℝ F] {f : E → F} (hf : ContDiff ⊤ f) :
    IsConvenientSmooth f :=
  ContDiffOn.isConvenientSmoothOn isOpen_univ hf.contDiffOn

end BastianiDiff

namespace ConvenientCalculus

section ConvenientSmoothMaps

section SmoothMapContinuityAndBridges

/-- On 1-dimensional domain `ℝ`, `IsConvenientSmoothOn f U` is equivalent to `IsOpen U` together
with Michal–Bastiani $C^\infty$ smoothness on `U`. -/
theorem isConvenientSmoothOn_real_iff_bastiani {F : Type*}
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [PolynormableSpace ℝ F]
    {f : ℝ → F} {U : Set ℝ} :
    IsConvenientSmoothOn f U ↔ IsOpen U ∧ BastianiDiff.ContDiffOn ⊤ f U := by
  have : IsFrechetSpace ℝ ℝ := IsFrechetSpace.of_normed
  have := PolynormableSpace.isTopologicalAddGroup ℝ F
  have := PolynormableSpace.continuousSMul ℝ F
  refine ⟨fun hf ↦ ?_, fun ⟨hU, hf⟩ ↦ hf.isConvenientSmoothOn hU⟩
  have hU : IsOpen U := by have h := hf.1; rwa [cInftyTopology_eq_of_isFrechetSpace ℝ] at h
  exact ⟨hU, hf.2 id U hU BastianiDiff.ContDiff.id.contDiffOn (mapsTo_id U)⟩

/-- On 1-dimensional domain `ℝ`, global `IsConvenientSmooth f` is equivalent to
`BastianiDiff.ContDiff ⊤ f`. -/
theorem isConvenientSmooth_real_iff_bastiani {F : Type*}
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [PolynormableSpace ℝ F]
    {f : ℝ → F} : IsConvenientSmooth f ↔ BastianiDiff.ContDiff ⊤ f := by
  rw [IsConvenientSmooth, isConvenientSmoothOn_real_iff_bastiani,
    BastianiDiff.contDiff_iff_contDiffOn_univ]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨isOpen_univ, h⟩⟩

/-- Directional derivative of `f : E → F` at `x : E` along `v : E` along straight lines
`t ↦ f (x + t • v)`. -/
noncomputable def convenientDeriv {E F : Type*}
    [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousSMul ℝ F]
    (f : E → F) (x v : E) : F := by
  classical
  exact if h : ∃ y : F, HasDerivAt (fun t : ℝ ↦ f (x + t • v)) y 0 then h.choose else 0

/-- Definitional characterization of `convenientDeriv`. -/
theorem convenientDeriv_def {E F : Type*}
    [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousSMul ℝ F]
    (f : E → F) (x v : E) :
    convenientDeriv f x v = by
      classical
      exact if h : ∃ y : F, HasDerivAt (fun t : ℝ ↦ f (x + t • v)) y 0 then h.choose else 0 := by
  rw [convenientDeriv]

/-- Along any line `t ↦ x + t • v`, a $c^\infty$-smooth map on `U` restricts to a Bastiani
$C^\infty$ map on the open preimage `(fun t ↦ x + t • v) ⁻¹' U`. -/
theorem IsConvenientSmoothOn.contDiffOn_line {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [ContinuousSMul ℝ F] {f : E → F} {U : Set E} (hf : IsConvenientSmoothOn f U) (x v : E) :
    IsOpen ((fun t : ℝ ↦ x + t • v) ⁻¹' U) ∧
      BastianiDiff.ContDiffOn ⊤ (fun t : ℝ ↦ f (x + t • v)) ((fun t : ℝ ↦ x + t • v) ⁻¹' U) := by
  let γ : ℝ → E := fun t ↦ x + t • v
  have hγ : IsSmoothCurve γ := (IsSmoothCurve.const x).add
    ((isSmoothCurve_iff.mpr (BastianiDiff.ContDiff.id (F := ℝ))).smul (IsSmoothCurve.const v))
  have hW : IsOpen (γ ⁻¹' U) := (isOpen_cInftyTopology_iff E).mp hf.1 γ hγ
  exact ⟨hW, hf.2 γ (γ ⁻¹' U) hW ((isSmoothCurve_iff_contDiffOn.mp hγ).mono (subset_univ _))
    (mapsTo_preimage γ U)⟩

/-- At every `x ∈ U` and direction `v : E`, a $c^\infty$-smooth map `f` on `U` is differentiable
along `t ↦ x + t • v` at `t = 0` with derivative `convenientDeriv f x v`. -/
theorem hasDerivAt_convenientDeriv {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [ContinuousSMul ℝ F]
    {f : E → F} {U : Set E} (hf : IsConvenientSmoothOn f U) {x : E} (hx : x ∈ U) (v : E) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (convenientDeriv f x v) 0 := by
  obtain ⟨_, hline⟩ := hf.contDiffOn_line x v
  obtain ⟨_, dg, hdg, _⟩ := BastianiDiff.contDiffOn_one_iff.mp (hline.of_le le_top)
  have hd0 : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (dg 0 1) 0 := by
    simpa using BastianiDiff.hasDirectionalDerivAt_iff.mp (hdg 0 (by simpa using hx)) 1
  have hex : ∃ y : F, HasDerivAt (fun t : ℝ ↦ f (x + t • v)) y 0 := ⟨dg 0 1, hd0⟩
  rw [convenientDeriv_def]
  split_ifs
  exact hex.choose_spec

private theorem hasDerivAt_comp_mul_const {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] {g : ℝ → F} {y : F}
    (hg : HasDerivAt g y 0) (r : ℝ) : HasDerivAt (fun t : ℝ ↦ g (r * t)) (r • y) 0 := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have hcomp := (by simpa using hg.hasFDerivAt : HasFDerivAt g
    (ContinuousLinearMap.toSpanSingleton ℝ y) (r * 0)).comp (0 : ℝ)
    (by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul r).hasFDerivAt :
      HasFDerivAt (fun t : ℝ ↦ r * t) (ContinuousLinearMap.toSpanSingleton ℝ r) 0)
  have hclm : (ContinuousLinearMap.toSpanSingleton ℝ y).comp
      (ContinuousLinearMap.toSpanSingleton ℝ r) =
      ContinuousLinearMap.toSpanSingleton ℝ (r • y) :=
    ContinuousLinearMap.ext_ring (by simp [mul_comm])
  rwa [hclm] at hcomp

private theorem hasDerivAt_zero_unique {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [T2Space F]
    {g : ℝ → F} {y₁ y₂ : F} (h₁ : HasDerivAt g y₁ 0) (h₂ : HasDerivAt g y₂ 0) : y₁ = y₂ := by
  have hd : ∀ y, HasDerivAt g y 0 → BastianiDiff.HasDirectionalDerivAt g
      ((ContinuousLinearMap.id ℝ ℝ).smulRight y) 0 := fun y hy ↦ by
    rw [BastianiDiff.hasDirectionalDerivAt_iff]; intro s
    simpa [mul_comm] using hasDerivAt_comp_mul_const hy s
  simpa using DFunLike.congr_fun ((hd y₁ h₁).unique (hd y₂ h₂)) 1

/-- On a Hausdorff space `F`, if `t ↦ f (x + t • v)` has derivative `y` at `0`, then
`convenientDeriv f x v = y`. -/
theorem HasDerivAt.convenientDeriv {E F : Type*}
    [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] [T2Space F]
    {f : E → F} {x v : E} {y : F}
    (hf : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) y 0) :
    convenientDeriv f x v = y := by
  rw [convenientDeriv_def]
  split_ifs with h
  · exact hasDerivAt_zero_unique h.choose_spec hf
  · exact absurd ⟨y, hf⟩ h

/-- Homogeneity `convenientDeriv f x (r • v) = r • convenientDeriv f x v` for
$c^\infty$-smooth maps into Hausdorff spaces. -/
theorem convenientDeriv_smul {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [T2Space F]
    {f : E → F} {U : Set E} (hf : IsConvenientSmoothOn f U) {x : E} (hx : x ∈ U)
    (r : ℝ) (v : E) :
    convenientDeriv f x (r • v) = r • convenientDeriv f x v :=
  HasDerivAt.convenientDeriv (by
    simpa [smul_smul, mul_comm] using
      hasDerivAt_comp_mul_const (hasDerivAt_convenientDeriv hf hx v) r)

private theorem hasDerivAt_add_tvs {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    {g₁ g₂ : ℝ → F} {y₁ y₂ : F} (h₁ : HasDerivAt g₁ y₁ 0) (h₂ : HasDerivAt g₂ y₂ 0) :
    HasDerivAt (fun t ↦ g₁ t + g₂ t) (y₁ + y₂) 0 := by
  rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleOTVS] at h₁ h₂ ⊢
  refine (h₁.add h₂).congr_left fun t ↦ ?_
  simp only [Pi.add_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_add]
  abel

/-- Additivity of directional derivatives `convenientDeriv (f + g) x v = convenientDeriv f x v +
convenientDeriv g x v` for $c^\infty$-smooth maps into Hausdorff spaces. -/
theorem convenientDeriv_add {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [T2Space F]
    {f g : E → F} {U : Set E} (hf : IsConvenientSmoothOn f U) (hg : IsConvenientSmoothOn g U)
    {x : E} (hx : x ∈ U) (v : E) :
    convenientDeriv (fun y ↦ f y + g y) x v = convenientDeriv f x v + convenientDeriv g x v :=
  HasDerivAt.convenientDeriv
    (hasDerivAt_add_tvs (hasDerivAt_convenientDeriv hf hx v) (hasDerivAt_convenientDeriv hg hx v))

end SmoothMapContinuityAndBridges

end ConvenientSmoothMaps

/-! ### Open-cover gluing for Bastiani $C^m$ maps -/

section OpenCoverGluing

universe u v

private theorem mem_closure_zero_add_mem_open {E : Type*} [AddCommGroup E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] {z y : E} {U : Set E}
    (hz : z ∈ closure ({0} : Set E)) (hU : IsOpen U) : y + z ∈ U ↔ y ∈ U := by
  refine ⟨fun hyz ↦ ?_, fun hy ↦ ?_⟩
  · obtain ⟨w, hwW, hw0⟩ := mem_closure_iff.mp hz {w : E | y + w ∈ U}
      ((continuous_const.add continuous_id).isOpen_preimage U hU) hyz
    rw [mem_singleton_iff] at hw0; subst hw0; simpa using hwW
  · obtain ⟨w, hwW, hw0⟩ := mem_closure_iff.mp hz {w : E | y + z - w ∈ U}
      ((continuous_const.sub continuous_id).isOpen_preimage U hU) (by simpa using hy)
    rw [mem_singleton_iff] at hw0; subst hw0; simpa using hwW

private theorem continuousOn_iff_of_sub_mem_closure_zero {X E : Type*} [TopologicalSpace X]
    [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    {g₁ g₂ : X → E} {s : Set X} (hsub : ∀ x, g₁ x - g₂ x ∈ closure ({0} : Set E)) :
    ContinuousOn g₁ s ↔ ContinuousOn g₂ s := by
  simp only [continuousOn_iff_continuous_domRestrict, continuous_def]
  refine forall₂_congr fun U hU ↦ ?_
  rw [show (s.domRestrict g₁) ⁻¹' U = (s.domRestrict g₂) ⁻¹' U by
    ext ⟨x, _⟩; simp only [mem_preimage, Set.domRestrict_apply]
    rw [show g₁ x = g₂ x + (g₁ x - g₂ x) from (add_sub_cancel (g₂ x) (g₁ x)).symm]
    exact mem_closure_zero_add_mem_open (hsub x) hU]

private theorem hasDirectionalDerivAt_iff_of_sub_mem_closure_zero {E₀ E : Type*}
    [AddCommGroup E₀] [Module ℝ E₀] [TopologicalSpace E₀]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] {g₁ g₂ : E₀ → E} {df : E₀ →L[ℝ] E} {x : E₀}
    (hsub : ∀ y, g₁ y - g₂ y ∈ closure ({0} : Set E)) :
    BastianiDiff.HasDirectionalDerivAt g₁ df x ↔ BastianiDiff.HasDirectionalDerivAt g₂ df x := by
  simp only [BastianiDiff.hasDirectionalDerivAt_iff_tendsto]
  refine forall_congr' fun v ↦ ?_
  simp only [(nhds_basis_opens (df v)).tendsto_right_iff]
  refine forall₂_congr fun U ⟨_, hU_open⟩ ↦ ?_
  have heq : (fun t : ℝ ↦ t⁻¹ • (g₁ (x + t • v) - g₁ x)) ⁻¹' U =
      (fun t : ℝ ↦ t⁻¹ • (g₂ (x + t • v) - g₂ x)) ⁻¹' U := by
    ext t; simp only [mem_preimage]
    have hsmul : ∀ u ∈ closure ({0} : Set E), t⁻¹ • u ∈ closure ({0} : Set E) := fun u hu ↦ by
      simpa using image_closure_subset_closure_image (continuous_const_smul t⁻¹)
        (mem_image_of_mem (fun z : E ↦ t⁻¹ • z) hu)
    have hprod : (t⁻¹ • (g₁ (x + t • v) - g₂ (x + t • v)), t⁻¹ • (g₁ x - g₂ x)) ∈
        closure (({0} : Set E) ×ˢ ({0} : Set E)) := by
      rw [closure_prod_eq]; exact ⟨hsmul _ (hsub _), hsmul _ (hsub x)⟩
    have hcl : t⁻¹ • (g₁ (x + t • v) - g₂ (x + t • v)) - t⁻¹ • (g₁ x - g₂ x) ∈
        closure ({0} : Set E) := by
      simpa using image_closure_subset_closure_image continuous_sub
        (mem_image_of_mem (fun p : E × E ↦ p.1 - p.2) hprod)
    rw [show t⁻¹ • (g₁ (x + t • v) - g₁ x) = t⁻¹ • (g₂ (x + t • v) - g₂ x) +
      (t⁻¹ • (g₁ (x + t • v) - g₂ (x + t • v)) - t⁻¹ • (g₁ x - g₂ x)) by
        rw [← smul_sub, ← smul_add]; congr 1; abel]
    exact mem_closure_zero_add_mem_open hcl hU_open
  change (fun t : ℝ ↦ t⁻¹ • (g₁ (x + t • v) - g₁ x)) ⁻¹' U ∈ 𝓝[≠] 0 ↔
    (fun t : ℝ ↦ t⁻¹ • (g₂ (x + t • v) - g₂ x)) ⁻¹' U ∈ 𝓝[≠] 0
  rw [heq]

private theorem contDiffOnNat_iff_of_sub_mem_closure_zero {E : Type u}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] {m : ℕ} :
    ∀ {E₀ : Type v} [AddCommGroup E₀] [Module ℝ E₀] [TopologicalSpace E₀]
      {g₁ g₂ : E₀ → E} {s : Set E₀},
      (∀ y, g₁ y - g₂ y ∈ closure ({0} : Set E)) →
        (BastianiDiff.ContDiffOnNat m g₁ s ↔ BastianiDiff.ContDiffOnNat m g₂ s) := by
  induction m with
  | zero =>
    intro E₀ _ _ _ g₁ g₂ s hsub; simp only [BastianiDiff.contDiffOnNat_zero]
    exact continuousOn_iff_of_sub_mem_closure_zero hsub
  | succ m _ =>
    intro E₀ _ _ _ g₁ g₂ s hsub; simp only [BastianiDiff.contDiffOnNat_succ]
    exact and_congr (continuousOn_iff_of_sub_mem_closure_zero hsub)
      (exists_congr fun _ ↦ and_congr
        (forall₂_congr fun _ _ ↦ hasDirectionalDerivAt_iff_of_sub_mem_closure_zero hsub) Iff.rfl)

/-- Open-cover gluing for Bastiani $C^m$ maps on open sets in locally convex spaces. -/
theorem bastiani_contDiffOnNat_of_open_cover_general {E : Type u}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] {m : ℕ} :
    ∀ {E₁ : Type v} [AddCommGroup E₁] [Module ℝ E₁] [TopologicalSpace E₁]
      [IsTopologicalAddGroup E₁] [ContinuousSMul ℝ E₁] {γ : E₁ → E} {u : Set E₁}, IsOpen u →
      (∀ t ∈ u, ∃ v, IsOpen v ∧ t ∈ v ∧ BastianiDiff.ContDiffOnNat m γ (u ∩ v)) →
        BastianiDiff.ContDiffOnNat m γ u := by
  induction m with
  | zero =>
    intro E₁ _ _ _ _ _ γ u hu hloc
    rw [BastianiDiff.contDiffOnNat_zero, continuousOn_iff_continuous_domRestrict,
      continuous_iff_continuousAt]
    intro ⟨t, ht⟩; obtain ⟨v, hv_open, htv, hγ_uv⟩ := hloc t ht
    exact ((BastianiDiff.contDiffOnNat_zero.mp hγ_uv).continuousAt
      ((hu.inter hv_open).mem_nhds ⟨ht, htv⟩)).comp continuousAt_subtype_val
  | succ m ih =>
    intro E₁ _ _ _ _ _ γ u hu hloc
    have hcont : ContinuousOn γ u := by
      rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
      intro ⟨t, ht⟩; obtain ⟨v, hv_open, htv, hγ_uv⟩ := hloc t ht
      exact ((BastianiDiff.contDiffOnNat_succ.mp hγ_uv).1.continuousAt
        ((hu.inter hv_open).mem_nhds ⟨ht, htv⟩)).comp continuousAt_subtype_val
    classical
    have hex : ∀ t : E₁, t ∈ u →
        ∃ (v : Set E₁) (dγt : E₁ → E₁ →L[ℝ] E), IsOpen v ∧ t ∈ v ∧
          (∀ s ∈ u ∩ v, BastianiDiff.HasDirectionalDerivAt γ (dγt s) s) ∧
          BastianiDiff.ContDiffOnNat m (fun p : E₁ × E₁ ↦ dγt p.1 p.2)
            ((u ∩ v) ×ˢ Set.univ) := by
      intro t ht; obtain ⟨v, hv_open, htv, hγ_uv⟩ := hloc t ht
      obtain ⟨_, dγt, hdγt, hst⟩ := BastianiDiff.contDiffOnNat_succ.mp hγ_uv
      exact ⟨v, dγt, hv_open, htv, hdγt, hst⟩
    let dγ : E₁ → E₁ →L[ℝ] E := fun t ↦
      if ht : t ∈ u then (hex t ht).choose_spec.choose t else 0
    have hdγ_at : ∀ {t : E₁} (ht : t ∈ u), BastianiDiff.HasDirectionalDerivAt γ (dγ t) t := by
      intro t ht; have hv_spec := (hex t ht).choose_spec.choose_spec
      rw [show dγ t = (hex t ht).choose_spec.choose t by simp [dγ, ht]]
      exact hv_spec.2.2.1 t ⟨ht, hv_spec.2.1⟩
    rw [BastianiDiff.contDiffOnNat_succ]
    refine ⟨hcont, dγ, fun t ht ↦ hdγ_at ht, ih (hu.prod isOpen_univ) fun p hp ↦ ?_⟩
    obtain ⟨v, dγt, hv_open, hp1v, hdγt, hst⟩ := hex p.1 hp.1
    refine ⟨v ×ˢ Set.univ, hv_open.prod isOpen_univ, ⟨hp1v, trivial⟩, ?_⟩
    rw [show (u ×ˢ (Set.univ : Set E₁)) ∩ (v ×ˢ (Set.univ : Set E₁)) =
      (u ∩ v) ×ˢ (Set.univ : Set E₁) by ext ⟨a, b⟩; simp]
    let g₁ : E₁ × E₁ → E := fun q ↦ if hq : q.1 ∈ u ∩ v then dγ q.1 q.2 else dγt q.1 q.2
    have hsub_cl : ∀ q : E₁ × E₁, g₁ q - dγt q.1 q.2 ∈ closure ({0} : Set E) := fun q ↦ by
      by_cases hq : q.1 ∈ u ∩ v
      · simp only [g₁, hq, ↓reduceDIte]
        have ht1 := BastianiDiff.hasDirectionalDerivAt_iff_tendsto.mp (hdγ_at hq.1) q.2
        have ht2 := BastianiDiff.hasDirectionalDerivAt_iff_tendsto.mp (hdγt q.1 hq) q.2
        have hdiff : Tendsto (fun _ : ℝ ↦ (0 : E)) (𝓝[≠] 0)
            (𝓝 ((dγ q.1) q.2 - (dγt q.1) q.2)) := by
          simpa [sub_self] using ht1.sub ht2
        exact mem_closure_of_tendsto hdiff (Eventually.of_forall fun _ ↦ mem_singleton 0)
      · have hq' : ¬ (q.1 ∈ u ∧ q.1 ∈ v) := hq
        rw [show g₁ q - dγt q.1 q.2 = 0 by simp [g₁, hq']]
        exact subset_closure (mem_singleton 0)
    exact BastianiDiff.contDiffOn_nat_iff.mp
      ((BastianiDiff.contDiffOn_nat_iff.mpr
        ((contDiffOnNat_iff_of_sub_mem_closure_zero hsub_cl).mpr hst)).congr
        ((hu.inter hv_open).prod isOpen_univ) fun q hq ↦ by simp [g₁, hq.1.1, hq.1.2])

end OpenCoverGluing

end ConvenientCalculus
