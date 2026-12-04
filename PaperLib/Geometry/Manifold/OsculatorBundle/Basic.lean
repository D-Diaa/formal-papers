module

public import PaperLib.Geometry.Manifold.JetBundle.HigherOrder

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The 2-Osculator Bundle: Definition, Charts, Transitions, and Smooth Manifold Structure

Reusable geometric infrastructure for the 2-osculator bundle $(\mathrm{Osc}^2(M), \pi, M)$ of a
smooth manifold $M$ modeled on $(E, I)$, formed by quotienting smooth curves
$\rho : \mathbb{R} \to M$ by second-order contact at $0 \in \mathbb{R}$
(`Manifold.HasCurveContact`):

1. **Bundle and projection**: `PaperLib.Manifold.osc2Setoid`, `PaperLib.Manifold.Osc2`,
   `PaperLib.Manifold.Osc2.mkCurve`, `PaperLib.Manifold.Osc2.proj`, and
   `PaperLib.Manifold.Osc2.Fiber`.
2. **Chart coordinates, polynomial curve representatives, and transitions**:
   `PaperLib.Manifold.Osc2.chartCoordOn`, `PaperLib.Manifold.Osc2.chartCoord`,
   `PaperLib.Manifold.Osc2.polyCurve`, `PaperLib.Manifold.Osc2.chartPartialEquiv`,
   `PaperLib.Manifold.osc2Transition`, `PaperLib.Manifold.Osc2.chartCoord_transition`,
   `PaperLib.Manifold.Osc2.two_smul_chartCoord_transition_snd_snd`, and
   `PaperLib.Manifold.contDiffOn_osc2Transition`.
3. **Smooth manifold structure on `Osc2 I M`**:
   `PaperLib.Manifold.Osc2.instTopologicalSpaceOsc2`,
   `PaperLib.Manifold.Osc2.chartOpenPartialHomeomorph`,
   `PaperLib.Manifold.Osc2.instChartedSpaceOsc2`, `PaperLib.Manifold.Osc2.instIsManifoldOsc2`,
   `PaperLib.Manifold.Osc2.finrank_model`, and `PaperLib.Manifold.Osc2.contMDiff_proj`.

Functorial pushforwards, block Jacobians, immersions, the canonical 2-tangent structure, and
concrete witnesses are developed in `PaperLib.Geometry.Manifold.OsculatorBundle.Functor`.

## Main declarations

- `PaperLib.Manifold.osc2Setoid`, `PaperLib.Manifold.Osc2`, `PaperLib.Manifold.Osc2.mkCurve`,
  `PaperLib.Manifold.Osc2.mkCurve_eq_iff`, `PaperLib.Manifold.Osc2.mkCurve_surjective`,
  `PaperLib.Manifold.Osc2.proj`, `PaperLib.Manifold.Osc2.proj_mkCurve`,
  `PaperLib.Manifold.Osc2.proj_surjective`, `PaperLib.Manifold.Osc2.Fiber`,
  `PaperLib.Manifold.Osc2.eq_at_zero_of_hasCurveContact`.
- `PaperLib.Manifold.osc2Transition`, `PaperLib.Manifold.osc2Transition_eq_fderiv_snd`,
  `PaperLib.Manifold.coordTriple_comp_eq_osc2Transition`,
  `PaperLib.Manifold.contDiffOn_osc2Transition`.
- `PaperLib.Manifold.Osc2.polyCurve`, `PaperLib.Manifold.Osc2.chartCoord`,
  `PaperLib.Manifold.Osc2.chartCoordOn`, `PaperLib.Manifold.Osc2.chartPartialEquiv`,
  `PaperLib.Manifold.Osc2.chartCoord_transition`,
  `PaperLib.Manifold.Osc2.two_smul_chartCoord_transition_snd_snd`.
- `PaperLib.Manifold.Osc2.instTopologicalSpaceOsc2`,
  `PaperLib.Manifold.Osc2.chartOpenPartialHomeomorph`,
  `PaperLib.Manifold.Osc2.instChartedSpaceOsc2`, `PaperLib.Manifold.Osc2.instIsManifoldOsc2`,
  `PaperLib.Manifold.Osc2.chartAt_eq`, `PaperLib.Manifold.Osc2.extChartAt_eq`,
  `PaperLib.Manifold.Osc2.finrank_model`, `PaperLib.Manifold.Osc2.continuous_proj`,
  `PaperLib.Manifold.Osc2.contMDiff_proj`.
-/

public section

open Filter Function Module Set Topology
open scoped ContDiff Manifold Topology

open Manifold

namespace PaperLib.Manifold

/-! ### 1. The 2-osculator bundle `(Osc2 I M, Osc2.proj, M)` -/

section BundleDefinition

/-- Setoid of second-order contact at `0` on smooth curves `C^∞⟮𝓘(ℝ, ℝ), ℝ; I, M⟯`. -/
@[expose]
def osc2Setoid {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :
    Setoid C^∞⟮𝓘(ℝ, ℝ), ℝ; I, M⟯ where
  r ρ₁ ρ₂ := HasCurveContact I 2 ρ₁ ρ₂
  iseqv := hasCurveContact_equivalence I 2

/-- Defining formula for `PaperLib.Manifold.osc2Setoid`. -/
theorem osc2Setoid_def {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] (ρ₁ ρ₂ : C^∞⟮𝓘(ℝ, ℝ), ℝ; I, M⟯) :
    (osc2Setoid I M).r ρ₁ ρ₂ ↔ HasCurveContact I 2 ρ₁ ρ₂ := Iff.rfl

/-- The 2-osculator bundle `Osc2 I M` of a manifold `M`, consisting of equivalence classes of
smooth curves `ℝ → M` under second-order contact at `0 ∈ ℝ`. -/
@[ext]
structure Osc2 {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] where
  /-- Constructor wrapping a `Quotient (osc2Setoid I M)`. -/
  mk ::
  /-- Underlying equivalence class of smooth curves in `Quotient (osc2Setoid I M)`. -/
  toQuotient : Quotient (osc2Setoid I M)

namespace Osc2

section BasicConstructors

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Equivalence class in `Osc2 I M` represented by a smooth curve `ρ : C^∞⟮𝓘(ℝ, ℝ), ℝ; I, M⟯`. -/
@[expose]
def mkCurve (ρ : C^∞⟮𝓘(ℝ, ℝ), ℝ; I, M⟯) : Osc2 I M :=
  ⟨Quotient.mk (osc2Setoid I M) ρ⟩

/-- Defining formula for `PaperLib.Manifold.Osc2.mkCurve`. -/
theorem mkCurve_def (ρ : C^∞⟮𝓘(ℝ, ℝ), ℝ; I, M⟯) :
    (mkCurve ρ).toQuotient = Quotient.mk (osc2Setoid I M) ρ := rfl

/-- Two smooth curves determine the same element of `Osc2 I M` iff they have second-order
contact at `0`. -/
@[simp, grind =]
theorem mkCurve_eq_iff (ρ₁ ρ₂ : C^∞⟮𝓘(ℝ, ℝ), ℝ; I, M⟯) :
    (mkCurve ρ₁ : Osc2 I M) = mkCurve ρ₂ ↔ HasCurveContact I 2 ρ₁ ρ₂ := by
  rw [Osc2.ext_iff, mkCurve_def, mkCurve_def, Quotient.eq]
  rfl

/-- Every element of `Osc2 I M` is represented by a smooth curve `ρ : C^∞⟮𝓘(ℝ, ℝ), ℝ; I, M⟯`. -/
theorem mkCurve_surjective : Function.Surjective (mkCurve (I := I) (M := M)) := by
  rintro ⟨q⟩
  refine Quotient.inductionOn q fun ρ ↦ ⟨ρ, rfl⟩

/-- Induction principle on `Osc2 I M` reducing properties to curve representatives `mkCurve ρ`. -/
protected theorem ind {P : Osc2 I M → Prop} (h : ∀ ρ, P (mkCurve ρ)) (u : Osc2 I M) : P u := by
  obtain ⟨ρ, rfl⟩ := mkCurve_surjective u
  exact h ρ

end BasicConstructors

section Projection

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Two curves with `r`-th order contact at `0` on a finite-dimensional Hausdorff smooth manifold
share the same basepoint `ρ₁ 0 = ρ₂ 0`. -/
theorem eq_at_zero_of_hasCurveContact {r : ℕ} {ρ₁ ρ₂ : ℝ → M}
    (h : HasCurveContact I r ρ₁ ρ₂) : ρ₁ 0 = ρ₂ 0 := by
  by_contra hne
  have hU : ({ρ₂ 0}ᶜ : Set M) ∈ 𝓝 (ρ₁ 0) :=
    isOpen_compl_singleton.mem_nhds (by simpa using hne)
  obtain ⟨b, hb_sub, -⟩ := (SmoothBumpFunction.nhds_basis_support (I := I) hU).mem_iff.mp hU
  have hk := (hasCurveContact_def I r ρ₁ ρ₂).mp h b b.contMDiff 0 (Nat.zero_le r)
  simp only [iteratedDeriv_zero, Pi.sub_apply, Function.comp_apply, sub_eq_zero] at hk
  have hb1 : b (ρ₁ 0) = 1 := b.eq_one
  have hnot : ρ₂ 0 ∉ support b := fun hm ↦ (hb_sub (subset_tsupport b hm)) rfl
  have hb2 : b (ρ₂ 0) = 0 := Function.notMem_support.mp hnot
  linarith

/-- Bundle projection `Osc2 I M → M` sending `⟦ρ⟧ ↦ ρ 0`. -/
@[expose]
noncomputable def proj (u : Osc2 I M) : M :=
  Quotient.lift (fun ρ : C^∞⟮𝓘(ℝ, ℝ), ℝ; I, M⟯ ↦ ρ 0)
    (fun _ _ h ↦ eq_at_zero_of_hasCurveContact h) u.toQuotient

/-- Defining formula for `PaperLib.Manifold.Osc2.proj`. -/
theorem proj_def (u : Osc2 I M) :
    u.proj = Quotient.lift (fun ρ : C^∞⟮𝓘(ℝ, ℝ), ℝ; I, M⟯ ↦ ρ 0)
      (fun _ _ h ↦ eq_at_zero_of_hasCurveContact h) u.toQuotient := rfl

@[simp, grind =]
theorem proj_mkCurve (ρ : C^∞⟮𝓘(ℝ, ℝ), ℝ; I, M⟯) :
    (mkCurve ρ).proj = ρ 0 := rfl

/-- The bundle projection `Osc2.proj : Osc2 I M → M` is surjective. -/
theorem proj_surjective : Function.Surjective (proj (I := I) (M := M)) := fun x ↦
  ⟨mkCurve ⟨fun _ ↦ x, contMDiff_const⟩, rfl⟩

variable (I M) in
/-- The fiber of `Osc2 I M` over `x₀ : M`. -/
@[expose]
def Fiber (x₀ : M) : Type _ :=
  { u : Osc2 I M // u.proj = x₀ }

/-- Defining formula for `PaperLib.Manifold.Osc2.Fiber`. -/
theorem fiber_def (x₀ : M) : Fiber I M x₀ = { u : Osc2 I M // u.proj = x₀ } := rfl

end Projection

end Osc2

end BundleDefinition

/-! ### 2. Chart coordinates, polynomial representatives, and transition law -/

section TransitionsAndCalculus

/-- Transition formula `(1.3)` for 2-osculator coordinates under a smooth map `τ : E → F`:
`(p, v₁, v₂) ↦ (τ p, Dτ(p) v₁, (1 / 2) • D(x ↦ Dτ(x) v₁)(p) v₁ + Dτ(p) v₂)`. -/
@[expose]
noncomputable def osc2Transition {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (τ : E → F) (p v₁ v₂ : E) : F × F × F :=
  (τ p, fderiv ℝ τ p v₁,
    (1 / 2 : ℝ) • fderiv ℝ (fun x ↦ fderiv ℝ τ x v₁) p v₁ + fderiv ℝ τ p v₂)

/-- Defining formula for `PaperLib.Manifold.osc2Transition`. -/
theorem osc2Transition_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (τ : E → F) (p v₁ v₂ : E) :
    osc2Transition τ p v₁ v₂ =
      (τ p, fderiv ℝ τ p v₁,
        (1 / 2 : ℝ) • fderiv ℝ (fun x ↦ fderiv ℝ τ x v₁) p v₁ + fderiv ℝ τ p v₂) := rfl

/-- When `τ` is `C^2` at `p`, `osc2Transition τ p v₁ v₂` rewrites the directional derivative
`fderiv ℝ (fun x ↦ fderiv ℝ τ x v₁) p v₁` as the second Fréchet derivative
`fderiv ℝ (fderiv ℝ τ) p v₁ v₁`. -/
theorem osc2Transition_eq_fderiv_snd {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {τ : E → F} {p : E} (hτ : ContDiffAt ℝ 2 τ p) (v₁ v₂ : E) :
    osc2Transition τ p v₁ v₂ =
      (τ p, fderiv ℝ τ p v₁,
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ τ) p v₁ v₁ + fderiv ℝ τ p v₂) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ τ) p :=
    (hτ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hclm := hd.hasFDerivAt.clm_apply (hasFDerivAt_const v₁ p)
  have hfd : fderiv ℝ (fun x ↦ fderiv ℝ τ x v₁) p v₁ = fderiv ℝ (fderiv ℝ τ) p v₁ v₁ := by
    rw [hclm.fderiv]
    simp
  rw [osc2Transition_def, hfd]

/-- Second-order Taylor jet transformation of `Φ ∘ γ` at `0` under `osc2Transition Φ`. -/
theorem coordTriple_comp_eq_osc2Transition {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : E → F} {γ : ℝ → E} (hΦ : ContDiffAt ℝ 2 Φ (γ 0)) (hγ : ContDiffAt ℝ 2 γ 0) :
    (Φ (γ 0), deriv (Φ ∘ γ) 0, (1 / 2 : ℝ) • iteratedDeriv 2 (Φ ∘ γ) 0) =
      osc2Transition Φ (γ 0) (deriv γ 0) ((1 / 2 : ℝ) • iteratedDeriv 2 γ 0) := by
  rw [osc2Transition_eq_fderiv_snd hΦ]
  have hΦ1 : DifferentiableAt ℝ Φ (γ 0) := hΦ.differentiableAt two_ne_zero
  have hγ1 : DifferentiableAt ℝ γ 0 := hγ.differentiableAt two_ne_zero
  have hd1 : deriv (Φ ∘ γ) 0 = fderiv ℝ Φ (γ 0) (deriv γ 0) :=
    (hΦ1.hasFDerivAt.comp_hasDerivAt 0 hγ1.hasDerivAt).deriv
  have hΦ_nhds : ∀ᶠ x in 𝓝 (γ 0), ContDiffAt ℝ 2 Φ x := by
    obtain ⟨U, hU, hΦU⟩ := hΦ.contDiffOn (m := 2) le_rfl (by simp)
    filter_upwards [interior_mem_nhds.mpr hU] with x hx
    exact (hΦU x (interior_subset hx)).contDiffAt (mem_interior_iff_mem_nhds.mp hx)
  have hγ_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 γ t := by
    obtain ⟨V, hV, hγV⟩ := hγ.contDiffOn (m := 2) le_rfl (by simp)
    filter_upwards [interior_mem_nhds.mpr hV] with t ht
    exact (hγV t (interior_subset ht)).contDiffAt (mem_interior_iff_mem_nhds.mp ht)
  have hev_deriv : deriv (Φ ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ fderiv ℝ Φ (γ t) (deriv γ t) := by
    filter_upwards [hγ1.continuousAt.eventually hΦ_nhds, hγ_nhds] with t hΦt hγt
    exact ((hΦt.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt t
      (hγt.differentiableAt two_ne_zero).hasDerivAt).deriv
  have hd_fΦ : DifferentiableAt ℝ (fderiv ℝ Φ) (γ 0) :=
    (hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd_dγ : DifferentiableAt ℝ (deriv γ) 0 :=
    (hγ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd2_apply : HasDerivAt (fun t ↦ fderiv ℝ Φ (γ t) (deriv γ t))
      (fderiv ℝ (fderiv ℝ Φ) (γ 0) (deriv γ 0) (deriv γ 0) +
        fderiv ℝ Φ (γ 0) (deriv (deriv γ) 0)) 0 := by
    have hL : HasDerivAt (fun t ↦ fderiv ℝ Φ (γ t))
        (fderiv ℝ (fderiv ℝ Φ) (γ 0) (deriv γ 0)) 0 :=
      hd_fΦ.hasFDerivAt.comp_hasDerivAt 0 hγ1.hasDerivAt
    simpa using hL.clm_apply hd_dγ.hasDerivAt
  have hd2 : iteratedDeriv 2 (Φ ∘ γ) 0 =
      fderiv ℝ (fderiv ℝ Φ) (γ 0) (deriv γ 0) (deriv γ 0) +
        fderiv ℝ Φ (γ 0) (iteratedDeriv 2 γ 0) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev_deriv.deriv_eq, hd2_apply.deriv,
      ← iteratedDeriv_one, ← iteratedDeriv_succ]
  refine Prod.ext rfl (Prod.ext hd1 ?_)
  rw [hd2, smul_add, map_smul]

/-- On an open set `s` where `τ : E → F` is smooth, the 2-osculator transition map
`(p, v₁, v₂) ↦ osc2Transition τ p v₁ v₂` is smooth on `s ×ˢ Set.univ ×ˢ Set.univ`. -/
theorem contDiffOn_osc2Transition {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} (hs : IsOpen s) {τ : E → F} (hτ : ContDiffOn ℝ ∞ τ s) :
    ContDiffOn ℝ ∞ (fun q : E × E × E ↦ osc2Transition τ q.1 q.2.1 q.2.2)
      (s ×ˢ (Set.univ : Set E) ×ˢ (Set.univ : Set E)) := by
  let W : Set (E × E × E) := s ×ˢ Set.univ ×ˢ Set.univ
  have hτ1 : ContDiffOn ℝ ∞ (fderiv ℝ τ) s := by
    have hw := hτ.fderivWithin hs.uniqueDiffOn (m := ∞) (by simp)
    exact hw.congr fun x hx ↦ (fderivWithin_of_isOpen hs hx).symm
  have hτ2 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ τ)) s := by
    have hw := hτ1.fderivWithin hs.uniqueDiffOn (m := ∞) (by simp)
    exact hw.congr fun x hx ↦ (fderivWithin_of_isOpen hs hx).symm
  have hfst : ContDiffOn ℝ ∞ (fun q : E × E × E ↦ q.1) W := contDiff_fst.contDiffOn
  have hv₁ : ContDiffOn ℝ ∞ (fun q : E × E × E ↦ q.2.1) W :=
    (contDiff_fst.comp contDiff_snd).contDiffOn
  have hv₂ : ContDiffOn ℝ ∞ (fun q : E × E × E ↦ q.2.2) W :=
    (contDiff_snd.comp contDiff_snd).contDiffOn
  have hmaps : MapsTo (fun q : E × E × E ↦ q.1) W s := fun _ hq ↦ hq.1
  have hc0 : ContDiffOn ℝ ∞ (fun q : E × E × E ↦ τ q.1) W := hτ.comp hfst hmaps
  have hc1 : ContDiffOn ℝ ∞ (fun q : E × E × E ↦ fderiv ℝ τ q.1 q.2.1) W :=
    (hτ1.comp hfst hmaps).clm_apply hv₁
  have hc2a : ContDiffOn ℝ ∞ (fun q : E × E × E ↦ fderiv ℝ (fderiv ℝ τ) q.1 q.2.1 q.2.1) W :=
    ((hτ2.comp hfst hmaps).clm_apply hv₁).clm_apply hv₁
  have hc2b : ContDiffOn ℝ ∞ (fun q : E × E × E ↦ fderiv ℝ τ q.1 q.2.2) W :=
    (hτ1.comp hfst hmaps).clm_apply hv₂
  have hc2 : ContDiffOn ℝ ∞
      (fun q : E × E × E ↦ (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ τ) q.1 q.2.1 q.2.1 +
        fderiv ℝ τ q.1 q.2.2) W :=
    (contDiffOn_const.smul hc2a).add hc2b
  refine (hc0.prodMk (hc1.prodMk hc2)).congr fun q hq ↦ ?_
  have hq2 : ContDiffAt ℝ 2 τ q.1 := (hτ.contDiffAt (hs.mem_nhds hq.1)).of_le (by simp)
  exact osc2Transition_eq_fderiv_snd hq2 q.2.1 q.2.2

end TransitionsAndCalculus

namespace Osc2

section PolyCurveSection

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

/-- Auxiliary polynomial-in-chart curve on `M` constructed via `ContDiffBump (0 : ℝ)` with
prescribed Taylor 2-jet `(p, v₁, v₂)` in `e.extend I`. -/
noncomputable def polyCurve {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) {p : E} (hp : p ∈ (e.extend I).target)
    (v₁ v₂ : E) : C^∞⟮𝓘(ℝ, ℝ), ℝ; I, M⟯ := by
  let poly : ℝ → E := fun t ↦ p + t • v₁ + (t ^ 2) • v₂
  have hpoly_cont : Continuous poly :=
    (continuous_const.add (continuous_id.smul continuous_const)).add
      ((continuous_pow 2).smul continuous_const)
  have hU : poly ⁻¹' (e.extend I).target ∈ 𝓝 (0 : ℝ) :=
    hpoly_cont.continuousAt.preimage_mem_nhds
      ((e.isOpen_extend_target (I := I)).mem_nhds (by simpa [poly] using hp))
  let δ : ℝ := (Metric.mem_nhds_iff.mp hU).choose
  have hδ : 0 < δ ∧ Metric.ball (0 : ℝ) δ ⊆ poly ⁻¹' (e.extend I).target :=
    (Metric.mem_nhds_iff.mp hU).choose_spec
  have hδ0 : 0 < δ := hδ.1
  let c : ContDiffBump (0 : ℝ) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  let γ : ℝ → E := fun t ↦ poly (c t * t)
  have hγ_mem : ∀ t : ℝ, γ t ∈ (e.extend I).target := fun t ↦ by
    by_cases ht : |t| < δ / 2
    · have hct : c t * t ∈ Metric.ball (0 : ℝ) δ := by
        have hc_le : |c t| ≤ 1 := abs_le.mpr ⟨by linarith [c.nonneg (x := t)], c.le_one⟩
        have hmul : |c t * t| ≤ 1 * (δ / 2) := by
          rw [abs_mul]
          exact mul_le_mul hc_le ht.le (abs_nonneg t) zero_le_one
        rw [Metric.mem_ball, Real.dist_eq, sub_zero]
        linarith
      exact hδ.2 hct
    · have hc0 : c t = 0 := by
        apply c.zero_of_le_dist
        rw [Real.dist_eq, sub_zero]
        exact le_of_not_gt ht
      simpa [γ, poly, hc0] using hp
  have hpoly_cd : ContDiff ℝ ∞ poly :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).add
      ((contDiff_id.pow 2).smul contDiff_const)
  have hγ_cd : ContDiff ℝ ∞ γ := hpoly_cd.comp (c.contDiff.mul contDiff_id)
  refine ⟨fun t ↦ (e.extend I).symm (γ t), fun t ↦ ?_⟩
  have hsymm : ContMDiffAt 𝓘(ℝ, E) I ∞ (e.extend I).symm (γ t) := by
    have hon : ContMDiffOn 𝓘(ℝ, E) I ∞ (e.extend I).symm (e.extend I).target := by
      rw [e.extend_target']
      exact contMDiffOn_extend_symm he
    exact hon.contMDiffAt ((e.isOpen_extend_target (I := I)).mem_nhds (hγ_mem t))
  exact hsymm.comp t hγ_cd.contMDiff.contMDiffAt

@[simp, grind =]
theorem polyCurve_zero {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) {p : E} (hp : p ∈ (e.extend I).target)
    (v₁ v₂ : E) :
    polyCurve he hp v₁ v₂ 0 = (e.extend I).symm p := by
  simp [polyCurve]

/-- Near `0`, `e.extend I ∘ polyCurve he hp v₁ v₂` agrees with `t ↦ p + t • v₁ + (t ^ 2) • v₂`. -/
theorem extend_comp_polyCurve_eventuallyEq {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) {p : E} (hp : p ∈ (e.extend I).target)
    (v₁ v₂ : E) :
    (e.extend I ∘ polyCurve he hp v₁ v₂) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ p + t • v₁ + (t ^ 2) • v₂ := by
  let poly : ℝ → E := fun t ↦ p + t • v₁ + (t ^ 2) • v₂
  have hpoly_cont : Continuous poly :=
    (continuous_const.add (continuous_id.smul continuous_const)).add
      ((continuous_pow 2).smul continuous_const)
  have hU : poly ⁻¹' (e.extend I).target ∈ 𝓝 (0 : ℝ) :=
    hpoly_cont.continuousAt.preimage_mem_nhds
      ((e.isOpen_extend_target (I := I)).mem_nhds (by simpa [poly] using hp))
  let δ : ℝ := (Metric.mem_nhds_iff.mp hU).choose
  have hδ : 0 < δ ∧ Metric.ball (0 : ℝ) δ ⊆ poly ⁻¹' (e.extend I).target :=
    (Metric.mem_nhds_iff.mp hU).choose_spec
  have hδ0 : 0 < δ := hδ.1
  let c : ContDiffBump (0 : ℝ) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  filter_upwards [c.eventuallyEq_one] with t ht
  have ht1 : c t = 1 := ht
  have hmem : p + (c t * t) • v₁ + ((c t * t) ^ 2) • v₂ ∈ (e.extend I).target := by
    by_cases hlt : |t| < δ / 2
    · have hct : c t * t ∈ Metric.ball (0 : ℝ) δ := by
        rw [ht1, one_mul, Metric.mem_ball, Real.dist_eq, sub_zero]
        linarith
      exact hδ.2 hct
    · have hc0 : c t = 0 := by
        apply c.zero_of_le_dist
        rw [Real.dist_eq, sub_zero]
        exact le_of_not_gt hlt
      simpa [poly, hc0] using hp
  change (e.extend I) ((e.extend I).symm (p + (c t * t) • v₁ + ((c t * t) ^ 2) • v₂)) = _
  rw [(e.extend I).right_inv hmem, ht1, one_mul]

end PolyCurveSection

section ChartCoordinates

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Local chart coordinates `(1.2)` on `Osc2 I M`: for `e ∈ IsManifold.maximalAtlas I ∞ M` and
`u.proj ∈ e.source`, returns `(e.extend I (ρ 0), deriv (e.extend I ∘ ρ) 0,
(1 / 2) • iteratedDeriv 2 (e.extend I ∘ ρ) 0)`, and `0` outside the chart domain. -/
noncomputable def chartCoord (e : OpenPartialHomeomorph M H) (u : Osc2 I M) : E × E × E := by
  classical
  exact Quotient.lift
    (fun ρ : C^∞⟮𝓘(ℝ, ℝ), ℝ; I, M⟯ ↦
      if e ∈ IsManifold.maximalAtlas I ∞ M ∧ ρ 0 ∈ e.source then
        (e.extend I (ρ 0), deriv (e.extend I ∘ ρ) 0,
          (1 / 2 : ℝ) • iteratedDeriv 2 (e.extend I ∘ ρ) 0)
      else 0)
    (fun ρ₁ ρ₂ h ↦ by
      have h0 : ρ₁ 0 = ρ₂ 0 := eq_at_zero_of_hasCurveContact h
      by_cases hc : e ∈ IsManifold.maximalAtlas I ∞ M ∧ ρ₁ 0 ∈ e.source
      · have hc2 : e ∈ IsManifold.maximalAtlas I ∞ M ∧ ρ₂ 0 ∈ e.source := ⟨hc.1, h0 ▸ hc.2⟩
        simp only [hc, hc2]
        have hd := (hasCurveContact_iff_extend ρ₁.contMDiff ρ₂.contMDiff hc.1 hc.2).mp h
        have hd1 := hd.2 1 (by norm_num)
        have hd2 := hd.2 2 (by norm_num)
        rw [iteratedDeriv_one, iteratedDeriv_one] at hd1
        rw [hd.1, hd1, hd2]
      · have hc2 : ¬ (e ∈ IsManifold.maximalAtlas I ∞ M ∧ ρ₂ 0 ∈ e.source) := fun h' ↦
          hc ⟨h'.1, h0.symm ▸ h'.2⟩
        simp only [hc, hc2, ite_false])
    u.toQuotient

/-- Evaluation of `Osc2.chartCoord` on a curve representative `mkCurve ρ` inside a maximal-atlas
chart `e` (`ρ 0 ∈ e.source`). -/
@[simp, grind =]
theorem chartCoord_mkCurve {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) {ρ : C^∞⟮𝓘(ℝ, ℝ), ℝ; I, M⟯}
    (hρ : ρ 0 ∈ e.source) :
    chartCoord e (mkCurve ρ) =
      (e.extend I (ρ 0), deriv (e.extend I ∘ ρ) 0,
        (1 / 2 : ℝ) • iteratedDeriv 2 (e.extend I ∘ ρ) 0) := by
  classical
  change (if e ∈ IsManifold.maximalAtlas I ∞ M ∧ ρ 0 ∈ e.source then _ else 0) = _
  simp only [he, hρ, and_self, ↓reduceIte]

/-- Outside `e.source`, `Osc2.chartCoord` takes the guarded default value `0`. -/
theorem chartCoord_eq_zero_of_notMem {e : OpenPartialHomeomorph M H} {u : Osc2 I M}
    (hu : u.proj ∉ e.source) : chartCoord e u = 0 := by
  classical
  induction u using Osc2.ind with
  | h ρ =>
    change (if e ∈ IsManifold.maximalAtlas I ∞ M ∧ ρ 0 ∈ e.source then _ else 0) = 0
    have hneg : ¬ (e ∈ IsManifold.maximalAtlas I ∞ M ∧ ρ 0 ∈ e.source) := fun h' ↦ hu h'.2
    simp only [hneg, ↓reduceIte]

/-- First coordinate of `chartCoord e u` equals `e.extend I u.proj` when `u.proj ∈ e.source`. -/
theorem chartCoord_fst_eq {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) {u : Osc2 I M} (hu : u.proj ∈ e.source) :
    (chartCoord e u).1 = e.extend I u.proj := by
  induction u using Osc2.ind with
  | h ρ => rw [chartCoord_mkCurve he hu]; rfl

/-- Restricted chart coordinate map on the chart domain `{ u : Osc2 I M // u.proj ∈ e.source }`. -/
@[expose]
noncomputable def chartCoordOn (e : OpenPartialHomeomorph M H)
    (u : { u : Osc2 I M // u.proj ∈ e.source }) : E × E × E :=
  chartCoord e u.1

/-- Defining formula for `PaperLib.Manifold.Osc2.chartCoordOn`. -/
theorem chartCoordOn_def (e : OpenPartialHomeomorph M H)
    (u : { u : Osc2 I M // u.proj ∈ e.source }) :
    chartCoordOn e u = chartCoord e u.1 := rfl

@[simp, grind =]
theorem chartCoordOn_mkCurve (e : OpenPartialHomeomorph M H)
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) {ρ : C^∞⟮𝓘(ℝ, ℝ), ℝ; I, M⟯}
    (hρ : (mkCurve ρ).proj ∈ e.source) :
    chartCoordOn e ⟨mkCurve ρ, hρ⟩ =
      (e.extend I (ρ 0), deriv (e.extend I ∘ ρ) 0,
        (1 / 2 : ℝ) • iteratedDeriv 2 (e.extend I ∘ ρ) 0) :=
  chartCoord_mkCurve he hρ

/-- The chart coordinates of `mkCurve (polyCurve he hp v₁ v₂)` recover `(p, v₁, v₂)`. -/
@[simp, grind =]
theorem chartCoord_mkCurve_polyCurve {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) {p : E} (hp : p ∈ (e.extend I).target)
    (v₁ v₂ : E) :
    chartCoord e (mkCurve (polyCurve he hp v₁ v₂)) = (p, v₁, v₂) := by
  have h0_src : polyCurve he hp v₁ v₂ 0 ∈ e.source := by
    rw [polyCurve_zero, ← e.extend_source (I := I)]
    exact (e.extend I).map_target hp
  rw [chartCoord_mkCurve he h0_src]
  have hev := extend_comp_polyCurve_eventuallyEq he hp v₁ v₂
  have hp0 : e.extend I (polyCurve he hp v₁ v₂ 0) = p := by
    rw [polyCurve_zero, (e.extend I).right_inv hp]
  let poly : ℝ → E := fun t ↦ p + t • v₁ + (t ^ 2) • v₂
  have hderiv1 : deriv poly = fun t : ℝ ↦ v₁ + (2 * t) • v₂ := by
    ext t
    have h1 : HasDerivAt (fun s : ℝ ↦ p + s • v₁) (0 + (1 : ℝ) • v₁) t :=
      (hasDerivAt_const t p).add ((hasDerivAt_id' t).smul_const v₁)
    rw [zero_add, one_smul] at h1
    have h2 : HasDerivAt (fun s : ℝ ↦ (s ^ 2) • v₂) ((2 * t) • v₂) t := by
      simpa using ((hasDerivAt_pow 2 t).smul_const v₂)
    exact (h1.add h2).deriv
  have hd1 : deriv (e.extend I ∘ polyCurve he hp v₁ v₂) 0 = v₁ := by
    rw [hev.deriv_eq, hderiv1]
    simp
  have hd2 : iteratedDeriv 2 (e.extend I ∘ polyCurve he hp v₁ v₂) 0 = (2 : ℝ) • v₂ := by
    rw [(hev.iteratedDeriv 2).eq_of_nhds, iteratedDeriv_succ, iteratedDeriv_one, hderiv1]
    have h2 : HasDerivAt (fun t : ℝ ↦ v₁ + (2 * t) • v₂) (0 + (2 : ℝ) • v₂) 0 :=
      (hasDerivAt_const (0 : ℝ) v₁).add
        ((by simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2 :
          HasDerivAt (fun t : ℝ ↦ 2 * t) 2 0).smul_const v₂)
    rw [zero_add] at h2
    exact h2.deriv
  refine Prod.ext hp0 (Prod.ext hd1 ?_)
  rw [hd2, smul_smul]
  norm_num

/-- Bijection (`PartialEquiv`) from `Osc2.proj ⁻¹' e.source` onto
`(e.extend I).target ×ˢ Set.univ ×ˢ Set.univ` given by `Osc2.chartCoord e` and `Osc2.polyCurve`. -/
@[expose]
noncomputable def chartPartialEquiv {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) :
    PartialEquiv (Osc2 I M) (E × E × E) where
  toFun := chartCoord e
  invFun q := by
    classical
    exact if hq : q.1 ∈ (e.extend I).target then
      mkCurve (polyCurve he hq q.2.1 q.2.2)
    else
      mkCurve (⟨fun _ ↦ (e.extend I).symm 0, contMDiff_const⟩ : C^∞⟮𝓘(ℝ, ℝ), ℝ; I, M⟯)
  source := proj ⁻¹' e.source
  target := (e.extend I).target ×ˢ (Set.univ : Set E) ×ˢ (Set.univ : Set E)
  map_source' u hu := by
    induction u using Osc2.ind with
    | h ρ =>
      have hρ : ρ 0 ∈ e.source := hu
      rw [chartCoord_mkCurve he hρ]
      exact ⟨(e.extend I).map_source (by rwa [e.extend_source]), trivial, trivial⟩
  map_target' q hq := by
    classical
    have hq1 : q.1 ∈ (e.extend I).target := hq.1
    change proj (if hq' : q.1 ∈ (e.extend I).target then _ else _) ∈ e.source
    rw [dite_eq_left_of_eq_true (eq_true hq1), proj_mkCurve, polyCurve_zero,
      ← e.extend_source (I := I)]
    exact (e.extend I).map_target hq1
  left_inv' u hu := by
    classical
    induction u using Osc2.ind with
    | h ρ =>
      have hρ : ρ 0 ∈ e.source := hu
      rw [chartCoord_mkCurve he hρ]
      have hp : e.extend I (ρ 0) ∈ (e.extend I).target :=
        (e.extend I).map_source (by rwa [e.extend_source])
      change (if hq' : e.extend I (ρ 0) ∈ (e.extend I).target then _ else _) = mkCurve ρ
      rw [dite_eq_left_of_eq_true (eq_true hp), mkCurve_eq_iff]
      refine (hasCurveContact_iff_extend (polyCurve he hp _ _).contMDiff ρ.contMDiff he ?_).mpr
        ⟨?_, fun k hk ↦ ?_⟩
      · rw [polyCurve_zero, ← e.extend_source (I := I)]
        exact (e.extend I).map_target hp
      · rw [polyCurve_zero, e.extend_left_inv hρ]
      · have hev_coord := chartCoord_mkCurve_polyCurve he hp
          (deriv (e.extend I ∘ ρ) 0) ((1 / 2 : ℝ) • iteratedDeriv 2 (e.extend I ∘ ρ) 0)
        rw [chartCoord_mkCurve he (by
          rw [polyCurve_zero, ← e.extend_source (I := I)]
          exact (e.extend I).map_target hp)] at hev_coord
        rcases Prod.ext_iff.mp hev_coord with ⟨h0', h12'⟩
        rcases Prod.ext_iff.mp h12' with ⟨h1', h2'⟩
        have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases hk_cases with rfl | rfl | rfl
        · simpa [iteratedDeriv_zero] using h0'
        · simpa [iteratedDeriv_one] using h1'
        · have h2'' := congrArg (fun x : E ↦ (2 : ℝ) • x) h2'
          simp only [smul_smul] at h2''
          norm_num at h2''
          exact h2''
  right_inv' q hq := by
    classical
    have hq1 : q.1 ∈ (e.extend I).target := hq.1
    change chartCoord e (if hq' : q.1 ∈ (e.extend I).target then _ else _) = q
    rw [dite_eq_left_of_eq_true (eq_true hq1), chartCoord_mkCurve_polyCurve]

@[simp, grind =]
theorem chartPartialEquiv_apply {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) (u : Osc2 I M) :
    chartPartialEquiv he u = chartCoord e u := rfl

@[simp, grind =]
theorem chartPartialEquiv_source {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) :
    (chartPartialEquiv he).source = proj ⁻¹' e.source := rfl

@[simp, grind =]
theorem chartPartialEquiv_target {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) :
    (chartPartialEquiv he).target = (e.extend I).target ×ˢ Set.univ ×ˢ Set.univ := rfl

theorem chartPartialEquiv_symm_apply {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) {q : E × E × E}
    (hq : q.1 ∈ (e.extend I).target) :
    (chartPartialEquiv he).symm q = mkCurve (polyCurve he hq q.2.1 q.2.2) := by
  classical
  change (if hq' : q.1 ∈ (e.extend I).target then _ else _) = _
  rw [dite_eq_left_of_eq_true (eq_true hq)]

/-- Coordinate transformation law `(1.3)` between any two maximal-atlas charts `e₁` and `e₂`
containing `u.proj`: `chartCoord e₂ u = osc2Transition (e₂.extend I ∘ (e₁.extend I).symm) p v₁ v₂`
where `(p, v₁, v₂) = chartCoord e₁ u`. -/
theorem chartCoord_transition {e₁ e₂ : OpenPartialHomeomorph M H}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I ∞ M) (he₂ : e₂ ∈ IsManifold.maximalAtlas I ∞ M)
    {u : Osc2 I M} (hu₁ : u.proj ∈ e₁.source) (hu₂ : u.proj ∈ e₂.source) :
    chartCoord e₂ u =
      osc2Transition (e₂.extend I ∘ (e₁.extend I).symm)
        (chartCoord e₁ u).1 (chartCoord e₁ u).2.1 (chartCoord e₁ u).2.2 := by
  induction u using Osc2.ind with
  | h ρ =>
    have hρ₁ : ρ 0 ∈ e₁.source := hu₁
    have hρ₂ : ρ 0 ∈ e₂.source := hu₂
    rw [chartCoord_mkCurve he₂ hρ₂, chartCoord_mkCurve he₁ hρ₁]
    let Φ : E → E := e₂.extend I ∘ (e₁.extend I).symm
    let γ : ℝ → E := e₁.extend I ∘ ρ
    have hΦ_cd : ContDiffAt ℝ 2 Φ (γ 0) :=
      (contDiffAt_writtenInExtend (contMDiffAt_id (x := ρ 0)) he₁ hρ₁ he₂ hρ₂).of_le (by simp)
    have hγ_cd : ContDiffAt ℝ 2 γ 0 :=
      (contMDiffAt_iff_contDiffAt.mp ((e₁.contMDiffAt_extend he₁ hρ₁).comp 0
        (ρ.contMDiff 0))).of_le (by simp)
    have hsrc : ∀ᶠ t in 𝓝 (0 : ℝ), ρ t ∈ e₁.source :=
      ρ.contMDiff.continuous.continuousAt.preimage_mem_nhds (e₁.open_source.mem_nhds hρ₁)
    have hev : (e₂.extend I ∘ ρ) =ᶠ[𝓝 (0 : ℝ)] Φ ∘ γ := by
      filter_upwards [hsrc] with t ht
      simp only [Function.comp_apply, Φ, γ, e₁.extend_left_inv ht]
    have h0_eq : e₂.extend I (ρ 0) = Φ (γ 0) := by
      simp only [Function.comp_apply, Φ, γ, e₁.extend_left_inv hρ₁]
    rw [h0_eq, hev.deriv_eq, (hev.iteratedDeriv 2).eq_of_nhds]
    exact coordTriple_comp_eq_osc2Transition hΦ_cd hγ_cd

/-- Exact `2 • ...` form of the second-order transformation law `(1.3)`. -/
theorem two_smul_chartCoord_transition_snd_snd {e₁ e₂ : OpenPartialHomeomorph M H}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I ∞ M) (he₂ : e₂ ∈ IsManifold.maximalAtlas I ∞ M)
    {u : Osc2 I M} (hu₁ : u.proj ∈ e₁.source) (hu₂ : u.proj ∈ e₂.source) :
    (2 : ℝ) • (chartCoord e₂ u).2.2 =
      fderiv ℝ (fun x ↦ fderiv ℝ (e₂.extend I ∘ (e₁.extend I).symm) x (chartCoord e₁ u).2.1)
        (chartCoord e₁ u).1 (chartCoord e₁ u).2.1 +
      (2 : ℝ) • fderiv ℝ (e₂.extend I ∘ (e₁.extend I).symm)
        (chartCoord e₁ u).1 (chartCoord e₁ u).2.2 := by
  rw [chartCoord_transition he₁ he₂ hu₁ hu₂, osc2Transition_def, smul_add, smul_smul]
  norm_num

end ChartCoordinates

end Osc2

/-! ### 3. TopologicalSpace, ChartedSpace, and IsManifold instances on `Osc2 I M` -/

section ManifoldInstances

section TopologyInstance

namespace Osc2

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Canonical manifold topology on `Osc2 I M` induced by the coordinate bijections
`chartPartialEquiv`. -/
noncomputable instance instTopologicalSpaceOsc2 : TopologicalSpace (Osc2 I M) where
  IsOpen s := ∀ x₀ : M, IsOpen
    ((chartPartialEquiv (IsManifold.chart_mem_maximalAtlas (I := I) (n := ∞) x₀)).symm ⁻¹' s ∩
      ((chartAt H x₀).extend I).target ×ˢ (Set.univ : Set E) ×ˢ (Set.univ : Set E))
  isOpen_univ x₀ := by
    rw [preimage_univ, univ_inter]
    exact ((chartAt H x₀).isOpen_extend_target (I := I)).prod (isOpen_univ.prod isOpen_univ)
  isOpen_inter s t hs ht x₀ := by
    have heq :
        (chartPartialEquiv (IsManifold.chart_mem_maximalAtlas (I := I) (n := ∞) x₀)).symm ⁻¹'
            (s ∩ t) ∩ ((chartAt H x₀).extend I).target ×ˢ Set.univ ×ˢ Set.univ =
          ((chartPartialEquiv (IsManifold.chart_mem_maximalAtlas (I := I) (n := ∞) x₀)).symm ⁻¹'
              s ∩ ((chartAt H x₀).extend I).target ×ˢ Set.univ ×ˢ Set.univ) ∩
            ((chartPartialEquiv (IsManifold.chart_mem_maximalAtlas (I := I) (n := ∞) x₀)).symm ⁻¹'
              t ∩ ((chartAt H x₀).extend I).target ×ˢ Set.univ ×ˢ Set.univ) := by
      ext q; simp [and_assoc, and_left_comm]
    rw [heq]
    exact (hs x₀).inter (ht x₀)
  isOpen_sUnion S hS x₀ := by
    have heq :
        (chartPartialEquiv (IsManifold.chart_mem_maximalAtlas (I := I) (n := ∞) x₀)).symm ⁻¹'
            (⋃₀ S) ∩ ((chartAt H x₀).extend I).target ×ˢ Set.univ ×ˢ Set.univ =
          ⋃ s ∈ S,
            (chartPartialEquiv (IsManifold.chart_mem_maximalAtlas (I := I) (n := ∞) x₀)).symm ⁻¹'
              s ∩ ((chartAt H x₀).extend I).target ×ˢ Set.univ ×ˢ Set.univ := by
      ext q; simp only [mem_inter_iff, mem_preimage, mem_sUnion, mem_iUnion]; tauto
    rw [heq]
    exact isOpen_biUnion fun s hs ↦ hS s hs x₀

end Osc2

end TopologyInstance

section ChartOpenHelpers

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

/-- For an open set `U ⊆ M` and a maximal-atlas chart `e₁`, `(e₁.extend I).target ∩
(e₁.extend I).symm ⁻¹' U` is open in `E`. -/
theorem Osc2.isOpen_inter_preimage_extend_symm
    {e₁ : OpenPartialHomeomorph M H} (he₁ : e₁ ∈ IsManifold.maximalAtlas I ∞ M)
    {U : Set M} (hU : IsOpen U) :
    IsOpen ((e₁.extend I).target ∩ (e₁.extend I).symm ⁻¹' U) := by
  have hsymm : ContMDiffOn 𝓘(ℝ, E) I ∞ (e₁.extend I).symm (e₁.extend I).target := by
    rw [e₁.extend_target']
    exact contMDiffOn_extend_symm he₁
  exact hsymm.continuousOn.isOpen_inter_preimage (e₁.isOpen_extend_target (I := I)) hU

private theorem Osc2.contDiffOn_extend_comp_extend_symm
    {e₁ e₂ : OpenPartialHomeomorph M H}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I ∞ M) (he₂ : e₂ ∈ IsManifold.maximalAtlas I ∞ M) :
    ContDiffOn ℝ ∞ (e₂.extend I ∘ (e₁.extend I).symm)
      ((e₁.extend I).target ∩ (e₁.extend I).symm ⁻¹' e₂.source) := by
  intro p hp
  have hp_src : (e₁.extend I).symm p ∈ e₁.source := by
    rw [← e₁.extend_source (I := I)]
    exact (e₁.extend I).map_target hp.1
  have hp_eq : e₁.extend I ((e₁.extend I).symm p) = p := (e₁.extend I).right_inv hp.1
  have hcd := contDiffAt_writtenInExtend (contMDiffAt_id (x := (e₁.extend I).symm p))
    he₁ hp_src he₂ hp.2
  rw [hp_eq] at hcd
  exact hcd.contDiffWithinAt

end ChartOpenHelpers

namespace Osc2

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem chartPartialEquiv_symm_mem_source_iff
    {e₁ e₂ : OpenPartialHomeomorph M H} (he₁ : e₁ ∈ IsManifold.maximalAtlas I ∞ M)
    (q : E × E × E) :
    q ∈ (chartPartialEquiv he₁).symm ⁻¹' (proj ⁻¹' e₂.source) ∩ (chartPartialEquiv he₁).target ↔
      q.1 ∈ (e₁.extend I).target ∩ (e₁.extend I).symm ⁻¹' e₂.source := by
  constructor
  · rintro ⟨hmem, hq⟩
    have hq1 : q.1 ∈ (e₁.extend I).target := hq.1
    rw [mem_preimage, mem_preimage, chartPartialEquiv_symm_apply he₁ hq1, proj_mkCurve,
      polyCurve_zero] at hmem
    exact ⟨hq1, hmem⟩
  · rintro ⟨hq1, hq2⟩
    refine ⟨?_, hq1, trivial, trivial⟩
    rw [mem_preimage, mem_preimage, chartPartialEquiv_symm_apply he₁ hq1, proj_mkCurve,
      polyCurve_zero]
    exact hq2

private theorem chartPartialEquiv_comp_symm_eq
    {e₁ e₂ : OpenPartialHomeomorph M H} (he₁ : e₁ ∈ IsManifold.maximalAtlas I ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I ∞ M) {q : E × E × E}
    (hq1 : q.1 ∈ (e₁.extend I).target) (hq2 : (e₁.extend I).symm q.1 ∈ e₂.source) :
    chartPartialEquiv he₂ ((chartPartialEquiv he₁).symm q) =
      osc2Transition (e₂.extend I ∘ (e₁.extend I).symm) q.1 q.2.1 q.2.2 := by
  have hu : (chartPartialEquiv he₁).symm q ∈ (chartPartialEquiv he₁).source :=
    (chartPartialEquiv he₁).map_target ⟨hq1, trivial, trivial⟩
  have hproj1 : ((chartPartialEquiv he₁).symm q).proj ∈ e₁.source := hu
  have hproj2 : ((chartPartialEquiv he₁).symm q).proj ∈ e₂.source := by
    rw [chartPartialEquiv_symm_apply he₁ hq1, proj_mkCurve, polyCurve_zero]
    exact hq2
  rw [chartPartialEquiv_apply, chartCoord_transition he₁ he₂ hproj1 hproj2,
    ← chartPartialEquiv_apply he₁, (chartPartialEquiv he₁).right_inv ⟨hq1, trivial, trivial⟩]

/-- Openness of `(chartPartialEquiv he).source` in `instTopologicalSpaceOsc2`. -/
theorem isOpen_chartPartialEquiv_source {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) :
    IsOpen (chartPartialEquiv he).source := fun x₀ ↦ by
  have he₀ := IsManifold.chart_mem_maximalAtlas (I := I) (n := ∞) x₀
  have heq :
      (chartPartialEquiv he₀).symm ⁻¹' (chartPartialEquiv he).source ∩
          ((chartAt H x₀).extend I).target ×ˢ Set.univ ×ˢ Set.univ =
        (((chartAt H x₀).extend I).target ∩
          ((chartAt H x₀).extend I).symm ⁻¹' e.source) ×ˢ Set.univ ×ˢ Set.univ := by
    ext q
    rw [chartPartialEquiv_source, ← chartPartialEquiv_target he₀,
      chartPartialEquiv_symm_mem_source_iff he₀]
    simp
  rw [heq]
  exact (isOpen_inter_preimage_extend_symm he₀ e.open_source).prod (isOpen_univ.prod isOpen_univ)

/-- Every `chartPartialEquiv he` (`he ∈ IsManifold.maximalAtlas I ∞ M`) is an
`OpenPartialHomeomorph (Osc2 I M) (E × E × E)` with respect to `instTopologicalSpaceOsc2`. -/
@[expose]
noncomputable def chartOpenPartialHomeomorph {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) :
    OpenPartialHomeomorph (Osc2 I M) (E × E × E) where
  toPartialEquiv := chartPartialEquiv he
  open_source := isOpen_chartPartialEquiv_source he
  open_target := by
    rw [chartPartialEquiv_target]
    exact (e.isOpen_extend_target (I := I)).prod (isOpen_univ.prod isOpen_univ)
  continuousOn_toFun := by
    rw [continuousOn_open_iff (isOpen_chartPartialEquiv_source he)]
    intro U hU x₀
    have he₀ := IsManifold.chart_mem_maximalAtlas (I := I) (n := ∞) x₀
    let s₀ := ((chartAt H x₀).extend I).target ∩ ((chartAt H x₀).extend I).symm ⁻¹' e.source
    have hs₀ : IsOpen s₀ := isOpen_inter_preimage_extend_symm he₀ e.open_source
    let W₀ : Set (E × E × E) := s₀ ×ˢ Set.univ ×ˢ Set.univ
    have hW₀ : IsOpen W₀ := hs₀.prod (isOpen_univ.prod isOpen_univ)
    let Φ := (chartAt H x₀).extend I
    have hcont : ContinuousOn
        (fun q : E × E × E ↦ osc2Transition (e.extend I ∘ Φ.symm) q.1 q.2.1 q.2.2) W₀ :=
      (contDiffOn_osc2Transition hs₀ (contDiffOn_extend_comp_extend_symm he₀ he)).continuousOn
    have heq :
        (chartPartialEquiv he₀).symm ⁻¹'
              ((chartPartialEquiv he).source ∩ chartPartialEquiv he ⁻¹' U) ∩
            ((chartAt H x₀).extend I).target ×ˢ Set.univ ×ˢ Set.univ =
          W₀ ∩ (fun q : E × E × E ↦
            osc2Transition (e.extend I ∘ Φ.symm) q.1 q.2.1 q.2.2) ⁻¹' U := by
      ext q
      constructor
      · rintro ⟨⟨hsrc, hU_mem⟩, hq_tgt⟩
        have hmem := (chartPartialEquiv_symm_mem_source_iff he₀ q).mp ⟨hsrc, hq_tgt⟩
        refine ⟨⟨hmem, trivial, trivial⟩, ?_⟩
        rw [mem_preimage, ← chartPartialEquiv_comp_symm_eq he₀ he hmem.1 hmem.2]
        exact hU_mem
      · rintro ⟨⟨hmem, -, -⟩, hU_mem⟩
        have hmem' := (chartPartialEquiv_symm_mem_source_iff he₀ q).mpr hmem
        refine ⟨⟨hmem'.1, ?_⟩, hmem'.2⟩
        rw [mem_preimage] at hU_mem
        change (chartPartialEquiv he) ((chartPartialEquiv he₀).symm q) ∈ U
        rw [chartPartialEquiv_comp_symm_eq he₀ he hmem.1 hmem.2]
        exact hU_mem
    rw [heq]
    exact hcont.isOpen_inter_preimage hW₀ hU
  continuousOn_invFun := by
    have hopen_tgt : IsOpen (chartPartialEquiv he).target := by
      rw [chartPartialEquiv_target]
      exact (e.isOpen_extend_target (I := I)).prod (isOpen_univ.prod isOpen_univ)
    rw [continuousOn_open_iff hopen_tgt]
    intro s hs
    rw [isOpen_iff_mem_nhds]
    intro q ⟨hq_tgt, hqs⟩
    have hq1 : q.1 ∈ (e.extend I).target := hq_tgt.1
    let u := (chartPartialEquiv he).symm q
    let x₀ := u.proj
    have he₀ := IsManifold.chart_mem_maximalAtlas (I := I) (n := ∞) x₀
    let s₀ := (e.extend I).target ∩ (e.extend I).symm ⁻¹' (chartAt H x₀).source
    have hs₀ : IsOpen s₀ := isOpen_inter_preimage_extend_symm he (chartAt H x₀).open_source
    let W : Set (E × E × E) := s₀ ×ˢ Set.univ ×ˢ Set.univ
    have hW : IsOpen W := hs₀.prod (isOpen_univ.prod isOpen_univ)
    have hqW : q ∈ W := by
      refine ⟨⟨hq1, ?_⟩, trivial, trivial⟩
      change (e.extend I).symm q.1 ∈ (chartAt H x₀).source
      rw [← polyCurve_zero he hq1 q.2.1 q.2.2, ← proj_mkCurve,
        ← chartPartialEquiv_symm_apply he hq1]
      exact mem_chart_source H x₀
    let T : E × E × E → E × E × E := fun q' ↦
      osc2Transition ((chartAt H x₀).extend I ∘ (e.extend I).symm) q'.1 q'.2.1 q'.2.2
    have hT_cont : ContinuousOn T W :=
      (contDiffOn_osc2Transition hs₀ (contDiffOn_extend_comp_extend_symm he he₀)).continuousOn
    let V : Set (E × E × E) :=
      (chartPartialEquiv he₀).symm ⁻¹' s ∩
        ((chartAt H x₀).extend I).target ×ˢ Set.univ ×ˢ Set.univ
    have hV_open : IsOpen V := hs x₀
    have hW_sub :
        W ∩ T ⁻¹' V ⊆ (chartPartialEquiv he).target ∩ (chartPartialEquiv he).symm ⁻¹' s := by
      intro q' ⟨hq'W, hq'V⟩
      have hq'1 : q'.1 ∈ (e.extend I).target := hq'W.1.1
      have hq'2 : (e.extend I).symm q'.1 ∈ (chartAt H x₀).source := hq'W.1.2
      have hTeq : T q' = chartPartialEquiv he₀ ((chartPartialEquiv he).symm q') :=
        (chartPartialEquiv_comp_symm_eq he he₀ hq'1 hq'2).symm
      have hu' : (chartPartialEquiv he).symm q' ∈ (chartPartialEquiv he₀).source := by
        rw [chartPartialEquiv_source, mem_preimage, chartPartialEquiv_symm_apply he hq'1,
          proj_mkCurve, polyCurve_zero]
        exact hq'2
      have hsymm_eq : (chartPartialEquiv he₀).symm (T q') = (chartPartialEquiv he).symm q' := by
        rw [hTeq, (chartPartialEquiv he₀).left_inv hu']
      refine ⟨⟨hq'1, trivial, trivial⟩, ?_⟩
      rw [mem_preimage, ← hsymm_eq]
      exact hq'V.1
    have hq_in : q ∈ W ∩ T ⁻¹' V := by
      refine ⟨hqW, ?_⟩
      have hq2 : (e.extend I).symm q.1 ∈ (chartAt H x₀).source := hqW.1.2
      have hTeq : T q = chartPartialEquiv he₀ u :=
        (chartPartialEquiv_comp_symm_eq he he₀ hq1 hq2).symm
      have hu_src : u ∈ (chartPartialEquiv he₀).source := by
        rw [chartPartialEquiv_source]
        exact mem_chart_source H x₀
      refine ⟨?_, ?_⟩
      · rw [mem_preimage, hTeq, (chartPartialEquiv he₀).left_inv hu_src]
        exact hqs
      · rw [hTeq]
        exact (chartPartialEquiv he₀).map_source hu_src
    exact mem_of_superset ((hT_cont.isOpen_inter_preimage hW hV_open).mem_nhds hq_in) hW_sub

@[simp, grind =]
theorem chartOpenPartialHomeomorph_toPartialEquiv {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) :
    (chartOpenPartialHomeomorph he).toPartialEquiv = chartPartialEquiv he := rfl

@[simp, grind =]
theorem chartOpenPartialHomeomorph_apply {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) (u : Osc2 I M) :
    chartOpenPartialHomeomorph he u = chartCoord e u := rfl

@[simp, grind =]
theorem chartOpenPartialHomeomorph_source {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) :
    (chartOpenPartialHomeomorph he).source = proj ⁻¹' e.source := rfl

@[simp, grind =]
theorem chartOpenPartialHomeomorph_target {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) :
    (chartOpenPartialHomeomorph he).target = (e.extend I).target ×ˢ Set.univ ×ˢ Set.univ := rfl

/-- Canonical `ChartedSpace (E × E × E)` structure on `Osc2 I M`. -/
noncomputable instance instChartedSpaceOsc2 : ChartedSpace (E × E × E) (Osc2 I M) where
  atlas := Set.range fun (p : { e : OpenPartialHomeomorph M H //
      e ∈ IsManifold.maximalAtlas I ∞ M }) ↦ chartOpenPartialHomeomorph p.2
  chartAt u := chartOpenPartialHomeomorph (IsManifold.chart_mem_maximalAtlas u.proj)
  mem_chart_source u := by
    change u.proj ∈ (chartAt H u.proj).source
    exact mem_chart_source H u.proj
  chart_mem_atlas u := ⟨⟨chartAt H u.proj, IsManifold.chart_mem_maximalAtlas u.proj⟩, rfl⟩

/-- Preferred chart on `Osc2 I M` at `u` is `chartOpenPartialHomeomorph` of `chartAt H u.proj`. -/
theorem chartAt_eq (u : Osc2 I M) :
    chartAt (E × E × E) u =
      chartOpenPartialHomeomorph (IsManifold.chart_mem_maximalAtlas (I := I) (n := ∞) u.proj) :=
  rfl

/-- Extended chart on `Osc2 I M` at `u` agrees with `chartPartialEquiv`. -/
theorem extChartAt_eq (u : Osc2 I M) :
    extChartAt 𝓘(ℝ, E × E × E) u =
      chartPartialEquiv (IsManifold.chart_mem_maximalAtlas (I := I) (n := ∞) u.proj) := by
  refine PartialEquiv.ext (fun v ↦ ?_) (fun v ↦ ?_) ?_
  · simp [extChartAt, OpenPartialHomeomorph.extend, chartAt_eq]
  · simp [extChartAt, OpenPartialHomeomorph.extend, chartAt_eq]
  · simp [extChartAt, OpenPartialHomeomorph.extend, chartAt_eq]

/-- Smooth (`C^∞`) manifold instance on `Osc2 I M` modeled on `𝓘(ℝ, E × E × E)`. -/
noncomputable instance instIsManifoldOsc2 :
    IsManifold 𝓘(ℝ, E × E × E) ∞ (Osc2 I M) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨⟨e₁, he₁⟩, rfl⟩ ⟨⟨e₂, he₂⟩, rfl⟩
  let c₁ := chartOpenPartialHomeomorph he₁
  let c₂ := chartOpenPartialHomeomorph he₂
  let s₁₂ : Set E := (e₁.extend I).target ∩ (e₁.extend I).symm ⁻¹' e₂.source
  have hs₁₂ : IsOpen s₁₂ := isOpen_inter_preimage_extend_symm he₁ e₂.open_source
  have hsrc : 𝓘(ℝ, E × E × E).symm ⁻¹' (c₁.symm ≫ₕ c₂).source ∩
      Set.range 𝓘(ℝ, E × E × E) = s₁₂ ×ˢ Set.univ ×ˢ Set.univ := by
    ext q
    simp only [modelWithCornersSelf_coe_symm, preimage_id_eq, id_eq, ModelWithCorners.range_eq_univ,
      inter_univ, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      mem_inter_iff, mem_preimage, mem_prod, mem_univ, and_true]
    rw [chartOpenPartialHomeomorph_target, chartOpenPartialHomeomorph_source]
    constructor
    · rintro ⟨⟨hq1, -, -⟩, hq2⟩
      exact (chartPartialEquiv_symm_mem_source_iff he₁ q).mp ⟨hq2, hq1, trivial, trivial⟩
    · intro hq
      have hq' := (chartPartialEquiv_symm_mem_source_iff he₁ q).mpr hq
      exact ⟨⟨hq.1, trivial, trivial⟩, hq'.1⟩
  rw [hsrc]
  have htr : ContDiffOn ℝ ∞ (fun q : E × E × E ↦
      osc2Transition (e₂.extend I ∘ (e₁.extend I).symm) q.1 q.2.1 q.2.2)
      (s₁₂ ×ˢ Set.univ ×ˢ Set.univ) :=
    contDiffOn_osc2Transition hs₁₂ (contDiffOn_extend_comp_extend_symm he₁ he₂)
  refine htr.congr fun q hq ↦ ?_
  simp only [Function.comp_apply, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_eq,
    OpenPartialHomeomorph.trans_apply]
  change chartPartialEquiv he₂ ((chartPartialEquiv he₁).symm q) = _
  exact chartPartialEquiv_comp_symm_eq he₁ he₂ hq.1.1 hq.1.2

/-- Every `chartOpenPartialHomeomorph he` belongs to the maximal atlas of `Osc2 I M`. -/
theorem chartOpenPartialHomeomorph_mem_maximalAtlas {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) :
    chartOpenPartialHomeomorph he ∈
      IsManifold.maximalAtlas 𝓘(ℝ, E × E × E) ∞ (Osc2 I M) :=
  IsManifold.subset_maximalAtlas ⟨⟨e, he⟩, rfl⟩

/-- The dimension of the model vector space `E × E × E` of `Osc2 I M` is `3 * finrank ℝ E`. -/
theorem finrank_model : Module.finrank ℝ (E × E × E) = 3 * Module.finrank ℝ E := by
  rw [Module.finrank_prod, Module.finrank_prod]
  ring

/-- The bundle projection `Osc2.proj : Osc2 I M → M` is continuous. -/
theorem continuous_proj : Continuous (proj (I := I) (M := M)) := by
  rw [continuous_def]
  intro U hU x₀
  have he₀ := IsManifold.chart_mem_maximalAtlas (I := I) (n := ∞) x₀
  have heq :
      (chartPartialEquiv he₀).symm ⁻¹' (proj ⁻¹' U) ∩
          ((chartAt H x₀).extend I).target ×ˢ Set.univ ×ˢ Set.univ =
        (((chartAt H x₀).extend I).target ∩
          ((chartAt H x₀).extend I).symm ⁻¹' U) ×ˢ Set.univ ×ˢ Set.univ := by
    ext q
    constructor
    · rintro ⟨hqU, hq_tgt⟩
      have hq1 : q.1 ∈ ((chartAt H x₀).extend I).target := hq_tgt.1
      rw [mem_preimage, mem_preimage, chartPartialEquiv_symm_apply he₀ hq1, proj_mkCurve,
        polyCurve_zero] at hqU
      exact ⟨⟨hq1, hqU⟩, trivial, trivial⟩
    · rintro ⟨⟨hq1, hq2⟩, -, -⟩
      refine ⟨?_, hq1, trivial, trivial⟩
      rw [mem_preimage, mem_preimage, chartPartialEquiv_symm_apply he₀ hq1, proj_mkCurve,
        polyCurve_zero]
      exact hq2
  rw [heq]
  exact (isOpen_inter_preimage_extend_symm he₀ hU).prod (isOpen_univ.prod isOpen_univ)

/-- The bundle projection `Osc2.proj : Osc2 I M → M` is `C^∞`. -/
theorem contMDiff_proj : ContMDiff 𝓘(ℝ, E × E × E) I ∞ (proj (I := I) (M := M)) := by
  intro u
  rw [contMDiffAt_iff]
  refine ⟨continuous_proj.continuousAt, ?_⟩
  let e₀ := chartAt H u.proj
  have he₀ := IsManifold.chart_mem_maximalAtlas (I := I) (n := ∞) u.proj
  let q₀ := extChartAt 𝓘(ℝ, E × E × E) u u
  have hq₀ : q₀ ∈ (e₀.extend I).target ×ˢ (Set.univ : Set E) ×ˢ Set.univ := by
    change chartPartialEquiv he₀ u ∈ (chartPartialEquiv he₀).target
    exact (chartPartialEquiv he₀).map_source (mem_chart_source H u.proj)
  have hopen : IsOpen ((e₀.extend I).target ×ˢ (Set.univ : Set E) ×ˢ (Set.univ : Set E)) :=
    (e₀.isOpen_extend_target (I := I)).prod (isOpen_univ.prod isOpen_univ)
  have hev : (extChartAt I u.proj ∘ proj ∘ (extChartAt 𝓘(ℝ, E × E × E) u).symm) =ᶠ[𝓝 q₀]
      Prod.fst := by
    filter_upwards [hopen.mem_nhds hq₀] with q hq
    have hq1 : q.1 ∈ (e₀.extend I).target := hq.1
    rw [Function.comp_apply, Function.comp_apply, extChartAt_eq u,
      chartPartialEquiv_symm_apply he₀ hq1, proj_mkCurve, polyCurve_zero]
    exact (e₀.extend I).right_inv hq1
  exact (contDiffAt_fst.congr_of_eventuallyEq hev).contDiffWithinAt

end Osc2

end ManifoldInstances

end PaperLib.Manifold
