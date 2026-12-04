/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.MeasurableRiemann.Basic
public import PaperLib.Dynamics.Teichmuller.BorderedCharacterSpace
public import PaperLib.Dynamics.Teichmuller.ExtremalLength
public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.Basic
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Distance

import PaperLib.Analysis.Complex.Fuchsian.FunnelAnnulus

/-!
# Teichmüller Space, Moduli Quotients, Beltrami Dilatation, and Kerckhoff Distortion

Complex surface atlases, Teichmüller and coarse moduli quotients ($\mathcal{T}(S_0)$,
$\mathcal{M}(S_0)$, and bordered hyperbolic moduli $\mathcal{M}_{g,n}^{\mathrm{hyp}}(L)$),
$(0, 3)$ hyperbolic moduli bijection, the Beltrami–dilatation dictionary, the genus-$1$ modular
Teichmüller–Poincaré isometry, and the Kerckhoff extremal-length distortion bridge under standard
Lean axioms.

## Main definitions

- `PaperLib.Complex.ComplexSurfaceAtlas`, `PaperLib.Complex.ComplexSurfaceAtlas.pushChartedSpace`,
  `PaperLib.Complex.IsHolomorphicMap`, `PaperLib.Complex.IsBiholomorphicHomeomorph`,
  `PaperLib.Complex.teichmullerSetoid`, `PaperLib.Complex.TeichmullerSpace`,
  `PaperLib.Complex.moduliSetoid`, `PaperLib.Complex.ModuliSpace`,
  `PaperLib.Complex.instMulActionMappingClassGroupTeichmullerSpace`,
  `PaperLib.Complex.teichmullerModuliEquiv`
- `PaperLib.Teichmuller.BorderedHyperbolicModuli`, `PaperLib.Teichmuller.cuspedPantsModuliPoint`,
  `PaperLib.Teichmuller.borderedHyperbolicModuliZeroThreeEquiv`
- `PaperLib.Complex.torusBeltramiCoeff`

## Main results

- `PaperLib.Complex.ComplexSurfaceAtlas.isManifold_pushChartedSpace`,
  `PaperLib.Complex.IsHolomorphicMap.id`, `PaperLib.Complex.IsHolomorphicMap.comp`,
  `PaperLib.Complex.IsBiholomorphicHomeomorph.refl`,
  `PaperLib.Complex.IsBiholomorphicHomeomorph.symm`,
  `PaperLib.Complex.IsBiholomorphicHomeomorph.trans`,
  `PaperLib.Complex.isBiholomorphicHomeomorph_smul`,
  `PaperLib.Complex.IsBiholomorphicHomeomorph.smul_congr`,
  `PaperLib.Complex.mappingClassGroup_smul_teichmuller_mk`
- `PaperLib.Teichmuller.instNonemptyBorderedHyperbolicModuliZeroThree`,
  `PaperLib.Teichmuller.orbit_borderedCharacterSpace_zero_three_eq_singleton`,
  `PaperLib.Teichmuller.subsingleton_range_moduli_of_zero_three`
- `PaperLib.Complex.strictMonoOn_maximalDilatation`,
  `PaperLib.Complex.half_log_maximalDilatation_eq_artanh`,
  `PaperLib.Complex.tanh_half_log_maximalDilatation`,
  `PaperLib.Complex.norm_torusBeltramiCoeff_eq_tanh_half_dist`,
  `PaperLib.Complex.norm_torusBeltramiCoeff_lt_one`,
  `PaperLib.Complex.isGlobalBeltramiCoeff_torusBeltramiCoeff`,
  `PaperLib.Complex.affineBeltramiMap_torusBeltramiCoeff_apply`,
  `PaperLib.Complex.affineBeltramiHomeomorph_torusBeltramiCoeff_apply`,
  `PaperLib.Complex.affineBeltramiMap_torusBeltramiCoeff_lattice`,
  `PaperLib.Complex.isNormalizedPlanarBeltramiSolution_torusBeltramiHomeomorph`,
  `PaperLib.Complex.half_log_maximalDilatation_torusBeltramiCoeff`,
  `PaperLib.Complex.half_log_maximalDilatation_torusBeltramiCoeff_eq_cayley`,
  `PaperLib.Complex.essentialCurve_ext_ratio_bounds_of_kerckhoffDist`

## References

- Lars V. Ahlfors, *Lectures on Quasiconformal Mappings*, 2nd ed., University Lecture Series,
  Vol. 38, American Mathematical Society, 2006 (`ISBN 978-0-8218-3644-6`).
- Frederick P. Gardiner and Nikola Lakic, *Quasiconformal Teichmüller Theory*, Mathematical
  Surveys and Monographs, Vol. 76, American Mathematical Society, 2000 (`ISBN 978-0-8218-1983-8`).
- Benson Farb and Dan Margalit, *A Primer on Mapping Class Groups*, Princeton Mathematical Series,
  Vol. 49, Princeton University Press, 2012 (`ISBN 978-0-691-14794-9`).
- Steven P. Kerckhoff, *The asymptotic geometry of Teichmüller space*, Topology 19 (1980), no. 1,
  23–41 (`doi:10.1016/0040-9383(80)90029-4`).
-/

public section
noncomputable section

open Set UpperHalfPlane
open scoped ContDiff Manifold
open scoped UpperHalfPlane

namespace PaperLib

/-! ### 1. Complex Surface Atlases, Teichmüller Space $\mathcal{T}(S_0)$, and Moduli Spaces -/

namespace Complex

/-- A complex-analytic ($C^\omega$ over $\mathbb{C}$) atlas on `S₀`, bundling a
`ChartedSpace ℂ S₀` structure together with `IsManifold 𝓘(ℂ) ω S₀`. -/
@[ext] structure ComplexSurfaceAtlas (S₀ : Type*) [TopologicalSpace S₀] : Type _ where
  /-- Underlying complex `1`-manifold charted structure on `S₀`. -/
  toChartedSpace : ChartedSpace ℂ S₀
  /-- Complex-analytic ($C^\omega$ over `ℂ`) compatibility of `toChartedSpace`. -/
  isManifold : @IsManifold ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) ω S₀ _ toChartedSpace

namespace ComplexSurfaceAtlas

/-- Pushforward of a `ChartedSpace ℂ S₀` along a self-homeomorphism `f : S₀ ≃ₜ S₀`. -/
@[expose, instance_reducible] def pushChartedSpace {S₀ : Type*} [TopologicalSpace S₀]
    (f : S₀ ≃ₜ S₀) (c : ChartedSpace ℂ S₀) : ChartedSpace ℂ S₀ where
  atlas := (fun e ↦ f.symm.toOpenPartialHomeomorph.trans e) '' c.atlas
  chartAt x := f.symm.toOpenPartialHomeomorph.trans (c.chartAt (f.symm x))
  mem_chart_source x := by simp [c.mem_chart_source (f.symm x)]
  chart_mem_atlas x := ⟨c.chartAt (f.symm x), c.chart_mem_atlas (f.symm x), rfl⟩

/-- Atlas of a pushed-forward `ChartedSpace`. -/
@[simp] theorem pushChartedSpace_atlas {S₀ : Type*} [TopologicalSpace S₀]
    (f : S₀ ≃ₜ S₀) (c : ChartedSpace ℂ S₀) :
    (pushChartedSpace f c).atlas =
      (fun e ↦ f.symm.toOpenPartialHomeomorph.trans e) '' c.atlas := rfl

/-- Preferred chart of a pushed-forward `ChartedSpace` at `x`. -/
@[simp] theorem pushChartedSpace_chartAt {S₀ : Type*} [TopologicalSpace S₀]
    (f : S₀ ≃ₜ S₀) (c : ChartedSpace ℂ S₀) (x : S₀) :
    (pushChartedSpace f c).chartAt x =
      f.symm.toOpenPartialHomeomorph.trans (c.chartAt (f.symm x)) := rfl

/-- Pushing forward a complex-analytic atlas along `f : S₀ ≃ₜ S₀` preserves
`IsManifold 𝓘(ℂ) ω`. -/
theorem isManifold_pushChartedSpace {S₀ : Type*} [TopologicalSpace S₀] (f : S₀ ≃ₜ S₀)
    (c : ComplexSurfaceAtlas S₀) :
    @IsManifold ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) ω S₀ _ (pushChartedSpace f c.toChartedSpace) := by
  let _ : ChartedSpace ℂ S₀ := pushChartedSpace f c.toChartedSpace
  refine { compatible := ?_ }
  rintro _ _ ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, rfl⟩
  have heq : (f.symm.toOpenPartialHomeomorph.trans e₁).symm.trans
      (f.symm.toOpenPartialHomeomorph.trans e₂) = e₁.symm.trans e₂ := by ext z <;> simp
  rw [heq]
  exact c.isManifold.toHasGroupoid.compatible he₁ he₂

end ComplexSurfaceAtlas

section BiholomorphicAndActions
variable {S₀ : Type*} [TopologicalSpace S₀]

/-- Complex-analytic regularity ($C^\omega$ over `ℂ`) of `f : S₁ → S₂` from atlas `c₁` to
`c₂`. -/
def IsHolomorphicMap {S₁ S₂ : Type*} [TopologicalSpace S₁] [TopologicalSpace S₂]
    (c₁ : ComplexSurfaceAtlas S₁) (c₂ : ComplexSurfaceAtlas S₂) (f : S₁ → S₂) : Prop :=
  let _ : ChartedSpace ℂ S₁ := c₁.toChartedSpace
  let _ : ChartedSpace ℂ S₂ := c₂.toChartedSpace
  ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f

/-- Definitional unfolding of `PaperLib.Complex.IsHolomorphicMap`. -/
theorem isHolomorphicMap_def {S₁ S₂ : Type*} [TopologicalSpace S₁] [TopologicalSpace S₂]
    (c₁ : ComplexSurfaceAtlas S₁) (c₂ : ComplexSurfaceAtlas S₂) (f : S₁ → S₂) :
    IsHolomorphicMap c₁ c₂ f = (let _ : ChartedSpace ℂ S₁ := c₁.toChartedSpace
      let _ : ChartedSpace ℂ S₂ := c₂.toChartedSpace; ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f) := by rfl

/-- The identity map is holomorphic with respect to any complex surface atlas `c`. -/
theorem IsHolomorphicMap.id (c : ComplexSurfaceAtlas S₀) :
    IsHolomorphicMap c c (fun x : S₀ ↦ x) := by
  rw [isHolomorphicMap_def]
  let _ : ChartedSpace ℂ S₀ := c.toChartedSpace
  exact contMDiff_id

/-- Composition of holomorphic maps between complex surface atlases is holomorphic. -/
theorem IsHolomorphicMap.comp {S₁ S₂ S₃ : Type*}
    [TopologicalSpace S₁] [TopologicalSpace S₂] [TopologicalSpace S₃]
    {c₁ : ComplexSurfaceAtlas S₁} {c₂ : ComplexSurfaceAtlas S₂} {c₃ : ComplexSurfaceAtlas S₃}
    {f : S₁ → S₂} {g : S₂ → S₃} (hf : IsHolomorphicMap c₁ c₂ f)
    (hg : IsHolomorphicMap c₂ c₃ g) :
    IsHolomorphicMap c₁ c₃ (g ∘ f) := by
  rw [isHolomorphicMap_def] at hf hg ⊢
  let _ : ChartedSpace ℂ S₁ := c₁.toChartedSpace
  let _ : ChartedSpace ℂ S₂ := c₂.toChartedSpace
  let _ : ChartedSpace ℂ S₃ := c₃.toChartedSpace
  exact hg.comp hf

/-- `f : S₀ ≃ₜ S₀` is biholomorphic from `c₁` to `c₂` if `f` and `f.symm` are $C^\omega$
maps. -/
def IsBiholomorphicHomeomorph (c₁ c₂ : ComplexSurfaceAtlas S₀) (f : S₀ ≃ₜ S₀) : Prop :=
  IsHolomorphicMap c₁ c₂ f ∧ IsHolomorphicMap c₂ c₁ f.symm

/-- Definitional unfolding of `PaperLib.Complex.IsBiholomorphicHomeomorph`. -/
theorem isBiholomorphicHomeomorph_def (c₁ c₂ : ComplexSurfaceAtlas S₀) (f : S₀ ≃ₜ S₀) :
    IsBiholomorphicHomeomorph c₁ c₂ f =
      (IsHolomorphicMap c₁ c₂ f ∧ IsHolomorphicMap c₂ c₁ f.symm) := by rfl

/-- The identity homeomorphism `1 = Homeomorph.refl S₀` is biholomorphic on any atlas `c`. -/
theorem IsBiholomorphicHomeomorph.refl (c : ComplexSurfaceAtlas S₀) :
    IsBiholomorphicHomeomorph c c 1 := ⟨IsHolomorphicMap.id c, IsHolomorphicMap.id c⟩

/-- Symmetry of `IsBiholomorphicHomeomorph` under `f ↦ f⁻¹` (`f.symm`). -/
theorem IsBiholomorphicHomeomorph.symm {c₁ c₂ : ComplexSurfaceAtlas S₀} {f : S₀ ≃ₜ S₀}
    (hf : IsBiholomorphicHomeomorph c₁ c₂ f) : IsBiholomorphicHomeomorph c₂ c₁ f⁻¹ := ⟨hf.2, hf.1⟩

/-- Composition of biholomorphic homeomorphisms under group multiplication `g * f` (`f.trans g`). -/
theorem IsBiholomorphicHomeomorph.trans {c₁ c₂ c₃ : ComplexSurfaceAtlas S₀} {f g : S₀ ≃ₜ S₀}
    (hf : IsBiholomorphicHomeomorph c₁ c₂ f) (hg : IsBiholomorphicHomeomorph c₂ c₃ g) :
    IsBiholomorphicHomeomorph c₁ c₃ (g * f) := by
  change IsHolomorphicMap c₁ c₃ (⇑g ∘ ⇑f) ∧ IsHolomorphicMap c₃ c₁ (⇑f.symm ∘ ⇑g.symm)
  exact ⟨hf.1.comp hg.1, hg.2.comp hf.2⟩

/-- Canonical left action of `S₀ ≃ₜ S₀` on `ComplexSurfaceAtlas S₀` by chart pushforward. -/
instance instMulActionHomeomorphComplexSurfaceAtlas :
    MulAction (S₀ ≃ₜ S₀) (ComplexSurfaceAtlas S₀) where
  smul f c := ⟨ComplexSurfaceAtlas.pushChartedSpace f c.toChartedSpace,
    ComplexSurfaceAtlas.isManifold_pushChartedSpace f c⟩
  one_smul c := by
    apply ComplexSurfaceAtlas.ext
    refine ChartedSpace.ext ?_ (funext fun x ↦
      OpenPartialHomeomorph.refl_trans (c.toChartedSpace.chartAt x))
    ext e
    change (∃ e₀ ∈ c.toChartedSpace.atlas,
      (Homeomorph.refl S₀).symm.toOpenPartialHomeomorph.trans e₀ = e) ↔
        e ∈ c.toChartedSpace.atlas
    simp
  mul_smul f g c := by
    have hsymm : (f * g).symm.toOpenPartialHomeomorph =
        f.symm.toOpenPartialHomeomorph.trans g.symm.toOpenPartialHomeomorph :=
      OpenPartialHomeomorph.ext _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) (by simp)
    apply ComplexSurfaceAtlas.ext
    refine ChartedSpace.ext ?_ (funext fun x ↦ by
      change (f * g).symm.toOpenPartialHomeomorph.trans
          (c.toChartedSpace.chartAt ((f * g).symm x)) =
        f.symm.toOpenPartialHomeomorph.trans (g.symm.toOpenPartialHomeomorph.trans
          (c.toChartedSpace.chartAt (g.symm (f.symm x))))
      rw [hsymm, OpenPartialHomeomorph.trans_assoc]
      rfl)
    ext e
    change (∃ e₀ ∈ c.toChartedSpace.atlas, (f * g).symm.toOpenPartialHomeomorph.trans e₀ = e) ↔
      ∃ e₁ ∈ (fun e₀ ↦ g.symm.toOpenPartialHomeomorph.trans e₀) '' c.toChartedSpace.atlas,
        f.symm.toOpenPartialHomeomorph.trans e₁ = e
    simp only [mem_image, exists_exists_and_eq_and]
    exact exists_congr fun e₀ ↦ and_congr_right fun _ ↦ by
      rw [hsymm, OpenPartialHomeomorph.trans_assoc]

/-- Underlying charted space of `f • c`. -/
@[simp] theorem smul_toChartedSpace (f : S₀ ≃ₜ S₀) (c : ComplexSurfaceAtlas S₀) :
    (f • c).toChartedSpace = ComplexSurfaceAtlas.pushChartedSpace f c.toChartedSpace := rfl

private lemma isHolomorphicMap_homeomorph_push {S₁ S₂ : Type*}
    [TopologicalSpace S₁] [TopologicalSpace S₂]
    (c₁ : ComplexSurfaceAtlas S₁) (c₂ : ComplexSurfaceAtlas S₂) (f : S₁ ≃ₜ S₂)
    (hchart : ∀ x : S₁,
      c₂.toChartedSpace.chartAt (f x) =
        f.symm.toOpenPartialHomeomorph.trans (c₁.toChartedSpace.chartAt x)) :
    IsHolomorphicMap c₁ c₂ f := by
  rw [isHolomorphicMap_def]
  dsimp only
  let _ : ChartedSpace ℂ S₁ := c₁.toChartedSpace
  let _ : ChartedSpace ℂ S₂ := c₂.toChartedSpace
  intro x
  rw [← contMDiffWithinAt_univ, contMDiffWithinAt_iff']
  refine ⟨f.continuous.continuousWithinAt, contDiffWithinAt_id.congr (fun z hz ↦ ?_) ?_⟩
  · have hz' : z ∈ (c₁.toChartedSpace.chartAt x).target := by simpa [extChartAt] using hz.1
    change c₂.toChartedSpace.chartAt (f x) (f ((c₁.toChartedSpace.chartAt x).symm z)) = z
    rw [hchart x]
    simp [(c₁.toChartedSpace.chartAt x).right_inv hz']
  · change c₂.toChartedSpace.chartAt (f x) (f ((c₁.toChartedSpace.chartAt x).symm
        (c₁.toChartedSpace.chartAt x x))) = c₁.toChartedSpace.chartAt x x
    rw [hchart x]
    simp [(c₁.toChartedSpace.chartAt x).left_inv (c₁.toChartedSpace.mem_chart_source x)]

private lemma contMDiff_to_smul (c : ComplexSurfaceAtlas S₀) (f : S₀ ≃ₜ S₀) :
    IsHolomorphicMap c (f • c) f :=
  isHolomorphicMap_homeomorph_push c (f • c) f fun x ↦ by
    change f.symm.toOpenPartialHomeomorph.trans (c.toChartedSpace.chartAt (f.symm (f x))) = _
    rw [f.symm_apply_apply]

/-- Every `f : S₀ ≃ₜ S₀` is tautologically a biholomorphism from `c` to `f • c`. -/
theorem isBiholomorphicHomeomorph_smul (c : ComplexSurfaceAtlas S₀) (f : S₀ ≃ₜ S₀) :
    IsBiholomorphicHomeomorph c (f • c) f := by
  refine ⟨contMDiff_to_smul c f, ?_⟩
  have h := contMDiff_to_smul (f • c) f⁻¹
  rwa [inv_smul_smul] at h

/-- Equivariant transport of `IsBiholomorphicHomeomorph` along `f, g : S₀ ≃ₜ S₀`. -/
theorem IsBiholomorphicHomeomorph.smul_congr {c₁ c₂ : ComplexSurfaceAtlas S₀} {h : S₀ ≃ₜ S₀}
    (hh : IsBiholomorphicHomeomorph c₁ c₂ h) (f g : S₀ ≃ₜ S₀) :
    IsBiholomorphicHomeomorph (f • c₁) (g • c₂) (g * h * f⁻¹) :=
  ((isBiholomorphicHomeomorph_smul c₁ f).symm.trans hh).trans
    (isBiholomorphicHomeomorph_smul c₂ g)

end BiholomorphicAndActions

/-- Teichmüller equivalence relation on `ComplexSurfaceAtlas S₀` via biholomorphisms in
`Homeomorph.isotopyIdentitySubgroup S₀`. -/
@[expose] def teichmullerSetoid (S₀ : Type*) [TopologicalSpace S₀] :
    Setoid (ComplexSurfaceAtlas S₀) where
  r c₁ c₂ := ∃ f ∈ Homeomorph.isotopyIdentitySubgroup S₀, IsBiholomorphicHomeomorph c₁ c₂ f
  iseqv :=
    { refl := fun c ↦ ⟨1, (Homeomorph.isotopyIdentitySubgroup S₀).one_mem, .refl c⟩
      symm := fun ⟨f, hf, hbi⟩ ↦
        ⟨f⁻¹, (Homeomorph.isotopyIdentitySubgroup S₀).inv_mem hf, hbi.symm⟩
      trans := fun ⟨f, hf, hbi₁⟩ ⟨g, hg, hbi₂⟩ ↦
        ⟨g * f, (Homeomorph.isotopyIdentitySubgroup S₀).mul_mem hg hf, hbi₁.trans hbi₂⟩ }

/-- Relation characterization for `PaperLib.Complex.teichmullerSetoid`. -/
theorem teichmullerSetoid_rel_iff {S₀ : Type*} [TopologicalSpace S₀]
    {c₁ c₂ : ComplexSurfaceAtlas S₀} :
    (teichmullerSetoid S₀).r c₁ c₂ ↔
      ∃ f ∈ Homeomorph.isotopyIdentitySubgroup S₀, IsBiholomorphicHomeomorph c₁ c₂ f := Iff.rfl

/-- **Teichmüller space** $\mathcal{T}(S_0)$ of marked complex structures on `S₀`. -/
abbrev TeichmullerSpace (S₀ : Type*) [TopologicalSpace S₀] : Type _ :=
  Quotient (teichmullerSetoid S₀)

/-- Coarse biholomorphism setoid on `ComplexSurfaceAtlas S₀`. -/
@[expose] def moduliSetoid (S₀ : Type*) [TopologicalSpace S₀] :
    Setoid (ComplexSurfaceAtlas S₀) where
  r c₁ c₂ := ∃ f : S₀ ≃ₜ S₀, IsBiholomorphicHomeomorph c₁ c₂ f
  iseqv :=
    { refl := fun c ↦ ⟨1, .refl c⟩, symm := fun ⟨f, hbi⟩ ↦ ⟨f⁻¹, hbi.symm⟩
      trans := fun ⟨f, hbi₁⟩ ⟨g, hbi₂⟩ ↦ ⟨g * f, hbi₁.trans hbi₂⟩ }

/-- Relation characterization for `PaperLib.Complex.moduliSetoid`. -/
theorem moduliSetoid_rel_iff {S₀ : Type*} [TopologicalSpace S₀] {c₁ c₂ : ComplexSurfaceAtlas S₀} :
    (moduliSetoid S₀).r c₁ c₂ ↔ ∃ f : S₀ ≃ₜ S₀, IsBiholomorphicHomeomorph c₁ c₂ f := Iff.rfl

/-- **Coarse moduli space** $\mathcal{M}(S_0)$ of complex surface atlases on `S₀`. -/
abbrev ModuliSpace (S₀ : Type*) [TopologicalSpace S₀] : Type _ := Quotient (moduliSetoid S₀)

/-- Canonical action of `Homeomorph.MappingClassGroup S₀` on `TeichmullerSpace S₀`, well-defined
by normality of `Homeomorph.isotopyIdentitySubgroup S₀`. -/
instance instMulActionMappingClassGroupTeichmullerSpace {S₀ : Type*} [TopologicalSpace S₀] :
    MulAction (Homeomorph.MappingClassGroup S₀) (TeichmullerSpace S₀) where
  smul m q :=
    Quotient.liftOn₂ m q (fun f c ↦ Quotient.mk (teichmullerSetoid S₀) (f • c))
      fun f c₁ g c₂ hfg hrel_c ↦ Quotient.sound <| teichmullerSetoid_rel_iff.mpr <| by
        obtain ⟨h, hh_mem, hh_bi⟩ := teichmullerSetoid_rel_iff.mp hrel_c
        have hrel : f⁻¹ * g ∈ Homeomorph.isotopyIdentitySubgroup S₀ :=
          QuotientGroup.leftRel_apply.mp hfg
        have hgf : g * f⁻¹ ∈ Homeomorph.isotopyIdentitySubgroup S₀ := by
          simpa [mul_assoc] using (Homeomorph.instNormalIsotopyIdentitySubgroup S₀).conj_mem _
            hrel f
        have hghg : g * h * g⁻¹ ∈ Homeomorph.isotopyIdentitySubgroup S₀ :=
          (Homeomorph.instNormalIsotopyIdentitySubgroup S₀).conj_mem h hh_mem g
        refine ⟨g * h * f⁻¹, ?_, hh_bi.smul_congr f g⟩
        have hdecomp : g * h * f⁻¹ = (g * h * g⁻¹) * (g * f⁻¹) := by group
        rw [hdecomp]
        exact (Homeomorph.isotopyIdentitySubgroup S₀).mul_mem hghg hgf
  one_smul q := by
    induction q using Quotient.inductionOn with | _ c =>
    change Quotient.mk (teichmullerSetoid S₀) ((1 : S₀ ≃ₜ S₀) • c) = _
    rw [one_smul]
  mul_smul m₁ m₂ q := by
    induction m₁ using Quotient.inductionOn with | _ f₁ =>
    induction m₂ using Quotient.inductionOn with | _ f₂ =>
    induction q using Quotient.inductionOn with | _ c =>
    change Quotient.mk (teichmullerSetoid S₀) ((f₁ * f₂) • c) =
      Quotient.mk (teichmullerSetoid S₀) (f₁ • (f₂ • c))
    rw [mul_smul]

/-- Action of a mapping class `[f]` on a marked complex surface `[c]` in `TeichmullerSpace S₀`. -/
@[simp, grind =] theorem mappingClassGroup_smul_teichmuller_mk {S₀ : Type*} [TopologicalSpace S₀]
    (f : S₀ ≃ₜ S₀) (c : ComplexSurfaceAtlas S₀) :
    Homeomorph.MappingClassGroup.mk f • Quotient.mk (teichmullerSetoid S₀) c =
      Quotient.mk (teichmullerSetoid S₀) (f • c) := by
  rw [Homeomorph.MappingClassGroup.mk_def]
  rfl

/-- Canonical bijection $\mathcal{T}(S_0) / \mathrm{Mod}^\pm(S_0) \simeq \mathcal{M}(S_0)$
identifying the mapping-class orbit quotient of Teichmüller space with the coarse moduli
space. -/
def teichmullerModuliEquiv (S₀ : Type*) [TopologicalSpace S₀] :
    MulAction.orbitRel.Quotient (Homeomorph.MappingClassGroup S₀) (TeichmullerSpace S₀) ≃
      ModuliSpace S₀ where
  toFun := Quotient.lift
    (Quotient.lift (fun c ↦ Quotient.mk (moduliSetoid S₀) c) fun _ _ hrel ↦ by
      obtain ⟨f, _, hf⟩ := teichmullerSetoid_rel_iff.mp hrel
      exact Quotient.sound (moduliSetoid_rel_iff.mpr ⟨f, hf⟩))
    (by
      intro q₁ q₂ h
      obtain ⟨m, hm⟩ := h
      dsimp only at hm
      subst hm
      obtain ⟨f, rfl⟩ := Homeomorph.MappingClassGroup.mk_surjective S₀ m
      induction q₂ using Quotient.inductionOn with | _ c =>
      rw [mappingClassGroup_smul_teichmuller_mk]
      exact (Quotient.sound
        (moduliSetoid_rel_iff.mpr ⟨f, isBiholomorphicHomeomorph_smul c f⟩)).symm)
  invFun := Quotient.lift (fun c ↦ Quotient.mk _ (Quotient.mk (teichmullerSetoid S₀) c))
    (by
      intro c₁ c₂ hrel
      obtain ⟨f, hf⟩ := moduliSetoid_rel_iff.mp hrel
      apply Quotient.sound
      refine ⟨Homeomorph.MappingClassGroup.mk f⁻¹, ?_⟩
      change Homeomorph.MappingClassGroup.mk f⁻¹ • Quotient.mk (teichmullerSetoid S₀) c₂ = _
      rw [mappingClassGroup_smul_teichmuller_mk]
      refine Quotient.sound (teichmullerSetoid_rel_iff.mpr
        ⟨1, (Homeomorph.isotopyIdentitySubgroup S₀).one_mem, ?_⟩)
      simpa using (isBiholomorphicHomeomorph_smul c₂ f⁻¹).symm.trans hf.symm)
  left_inv q := by
    induction q using Quotient.inductionOn with | _ t =>
    induction t using Quotient.inductionOn with | _ c => rfl
  right_inv m := by induction m using Quotient.inductionOn with | _ c => rfl

/-- Evaluation of `teichmullerModuliEquiv` on the orbit of a marked atlas `[c]`. -/
@[simp] theorem teichmullerModuliEquiv_mk_mk {S₀ : Type*} [TopologicalSpace S₀]
    (c : ComplexSurfaceAtlas S₀) :
    teichmullerModuliEquiv S₀ (Quotient.mk _ (Quotient.mk (teichmullerSetoid S₀) c)) =
      Quotient.mk (moduliSetoid S₀) c := by rfl

/-- Evaluation of `(teichmullerModuliEquiv S₀).symm` on a coarse moduli class `[c]`. -/
@[simp] theorem teichmullerModuliEquiv_symm_mk {S₀ : Type*} [TopologicalSpace S₀]
    (c : ComplexSurfaceAtlas S₀) :
    (teichmullerModuliEquiv S₀).symm (Quotient.mk (moduliSetoid S₀) c) =
      Quotient.mk _ (Quotient.mk (teichmullerSetoid S₀) c) := by rfl

/-- Standard complex surface atlas on $\mathbb{C}$. -/
instance instNonemptyTeichmullerSpaceComplex : Nonempty (TeichmullerSpace ℂ) :=
  ⟨Quotient.mk _ ⟨chartedSpaceSelf ℂ, inferInstance⟩⟩

/-- Standard complex surface atlas on the upper half-plane $\mathbb{H}$. -/
instance instNonemptyTeichmullerSpaceUpperHalfPlane : Nonempty (TeichmullerSpace ℍ) :=
  ⟨Quotient.mk _ ⟨inferInstance, inferInstance⟩⟩

/-- Standard complex surface atlas on every marked complex one-torus $\mathbb{B}_\tau$. -/
instance instNonemptyTeichmullerSpaceMarkedComplexTorus (τ : ℍ) :
    Nonempty (TeichmullerSpace (_root_.Complex.MarkedComplexTorus τ)) :=
  ⟨Quotient.mk _ ⟨inferInstance, inferInstance⟩⟩

end Complex

namespace Teichmuller
open _root_.Fuchsian

/-- The **bordered hyperbolic moduli space** $\mathcal{M}_{g,n}^{\mathrm{hyp}}(L) =
\mathcal{F}_{g,n}(L) / \mathrm{PMod}_{g,n}$. -/
abbrev BorderedHyperbolicModuli (g n : ℕ) (L : Fin n → ℝ) : Type _ :=
  MulAction.orbitRel.Quotient (PureMappingClassGroup g n) (BorderedCharacterSpace g n L)

/-- Distinguished moduli point of the three-cusped pair of pants $\mathbb{H} / \Gamma(2)$. -/
@[expose] def cuspedPantsModuliPoint : BorderedHyperbolicModuli 0 3 ![0, 0, 0] :=
  Quotient.mk _ ⟨Quotient.mk _ cuspedPantsRep, isBorderedFuchsianRep_cuspedPantsRep⟩

/-- `BorderedHyperbolicModuli 0 3 ![0, 0, 0]` is nonempty, witnessed by
`cuspedPantsModuliPoint`. -/
instance instNonemptyBorderedHyperbolicModuliZeroThree :
    Nonempty (BorderedHyperbolicModuli 0 3 ![0, 0, 0]) := ⟨cuspedPantsModuliPoint⟩

/-- By Nielsen's theorem, every pure mapping class orbit in `BorderedCharacterSpace 0 3 L` is
a singleton. -/
theorem orbit_borderedCharacterSpace_zero_three_eq_singleton (L : Fin 3 → ℝ)
    (x : BorderedCharacterSpace 0 3 L) :
    MulAction.orbit (PureMappingClassGroup 0 3) x = {x} := by
  ext y
  simp only [MulAction.mem_orbit_iff, mem_singleton_iff]
  exact ⟨fun ⟨γ, hγ⟩ ↦ by rw [Subsingleton.elim γ 1, one_smul] at hγ; exact hγ.symm,
    fun hy ↦ ⟨1, by rw [hy, one_smul]⟩⟩

/-- At `(0, 3)`, triviality of `PureMappingClassGroup 0 3` identifies
`BorderedHyperbolicModuli 0 3` bijectively with `BorderedCharacterSpace 0 3`. -/
def borderedHyperbolicModuliZeroThreeEquiv (L : Fin 3 → ℝ) :
    BorderedHyperbolicModuli 0 3 L ≃ BorderedCharacterSpace 0 3 L where
  toFun := Quotient.lift id fun x y ⟨γ, hγ⟩ ↦ by
    dsimp only at hγ
    rw [Subsingleton.elim γ 1, one_smul] at hγ
    exact hγ.symm
  invFun := Quotient.mk _
  left_inv q := by induction q using Quotient.inductionOn with | _ x => rfl
  right_inv _ := rfl

/-- Evaluation of `borderedHyperbolicModuliZeroThreeEquiv` on an orbit class `[x]`. -/
@[simp] theorem borderedHyperbolicModuliZeroThreeEquiv_mk (L : Fin 3 → ℝ)
    (x : BorderedCharacterSpace 0 3 L) :
    borderedHyperbolicModuliZeroThreeEquiv L (Quotient.mk _ x) = x := by rfl

/-- Evaluation of `(borderedHyperbolicModuliZeroThreeEquiv L).symm` on `x`. -/
@[simp] theorem borderedHyperbolicModuliZeroThreeEquiv_symm_apply (L : Fin 3 → ℝ)
    (x : BorderedCharacterSpace 0 3 L) :
    (borderedHyperbolicModuliZeroThreeEquiv L).symm x = Quotient.mk _ x := by rfl

/-- On the $0$-dimensional Fenchel--Nielsen Teichmüller cell at `(0, 3)`, the moduli projection
of any holonomy chart `hol` has `Subsingleton` range. -/
theorem subsingleton_range_moduli_of_zero_three (L : Fin 3 → ℝ)
    (hol : FenchelNielsenSpace (moduliComplexDim 0 3) →
      BorderedCharacterSpace 0 3 L) :
    (Set.range fun x ↦ (Quotient.mk _ (hol x) : BorderedHyperbolicModuli 0 3 L)).Subsingleton := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  have hsub : Subsingleton (FenchelNielsenSpace (moduliComplexDim 0 3)) := by
    rw [moduliComplexDim_zero_three]
    infer_instance
  rw [Subsingleton.elim x y]

end Teichmuller

/-! ### 2. Beltrami Dilatation Bijection, Genus-$1$ Modular Distance, and Kerckhoff Bridge -/

namespace Complex
section BeltramiAndGenusOne

/-- Strict monotonicity of `Complex.maximalDilatation` on $[0, 1)$. -/
theorem strictMonoOn_maximalDilatation :
    StrictMonoOn _root_.Complex.maximalDilatation (Set.Ico 0 1) :=
  Real.strictMonoOn_one_add_div_one_sub.mono fun _ hx ↦ ⟨by linarith [hx.1], hx.2⟩

/-- Pointwise Teichmüller distance $\frac{1}{2} \log K_{\mathrm{dil}}(k) = \mathrm{artanh}(k)$ on
$(-1, 1)$. -/
theorem half_log_maximalDilatation_eq_artanh {k : ℝ} (hk₀ : -1 < k) (hk₁ : k < 1) :
    (1 / 2) * Real.log (_root_.Complex.maximalDilatation k) = Real.artanh k := by
  rw [_root_.Complex.maximalDilatation_def]
  exact (Real.artanh_eq_half_log ⟨hk₀.le, hk₁.le⟩).symm

/-- Exact hyperbolic-tangent inversion $\tanh(\frac{1}{2} \log K_{\mathrm{dil}}(k)) = k$ on
$[0, 1)$. -/
theorem tanh_half_log_maximalDilatation {k : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k < 1) :
    Real.tanh ((1 / 2) * Real.log (_root_.Complex.maximalDilatation k)) = k := by
  rw [half_log_maximalDilatation_eq_artanh (by linarith) hk₁,
    Real.tanh_artanh ⟨by linarith, hk₁⟩]

/-- Constant Beltrami coefficient $\mu(\tau_1, \tau_2) = (\tau_1 - \tau_2) / (\tau_2 -
\overline{\tau_1})$ of the `(0, 1)`-normalized real-linear map sending $\tau_1 \mapsto \tau_2$
between marked complex one-tori $\mathbb{B}_{\tau_1}$ and $\mathbb{B}_{\tau_2}$. -/
def torusBeltramiCoeff (τ₁ τ₂ : ℍ) : ℂ := ((τ₁ : ℂ) - (τ₂ : ℂ)) / ((τ₂ : ℂ) - star (τ₁ : ℂ))

/-- Definitional formula for `PaperLib.Complex.torusBeltramiCoeff`. -/
theorem torusBeltramiCoeff_def (τ₁ τ₂ : ℍ) :
    torusBeltramiCoeff τ₁ τ₂ = ((τ₁ : ℂ) - (τ₂ : ℂ)) / ((τ₂ : ℂ) - star (τ₁ : ℂ)) := by rfl

/-- The torus Beltrami coefficient from `τ` to itself is zero. -/
@[simp, grind =] theorem torusBeltramiCoeff_self (τ : ℍ) : torusBeltramiCoeff τ τ = 0 := by
  simp [torusBeltramiCoeff_def]

/-- Squared-norm gap $\|\tau_2 - \overline{\tau_1}\|^2 - \|\tau_2 - \tau_1\|^2 =
4\,\mathrm{Im}\,\tau_1 \cdot \mathrm{Im}\,\tau_2$. -/
theorem norm_sq_sub_conj_sub_norm_sq (τ₁ τ₂ : ℍ) :
    ‖(τ₂ : ℂ) - star (τ₁ : ℂ)‖ ^ 2 - ‖(τ₂ : ℂ) - (τ₁ : ℂ)‖ ^ 2 = 4 * τ₁.im * τ₂.im := by
  simp only [_root_.Complex.sq_norm, _root_.Complex.normSq_apply, _root_.Complex.star_def,
    _root_.Complex.sub_re, _root_.Complex.sub_im, _root_.Complex.conj_re,
    _root_.Complex.conj_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  ring

/-- Modulus identity $\|\mu(\tau_1, \tau_2)\| = \tanh(\mathrm{dist}_{\mathbb{H}}(\tau_1,
\tau_2) / 2)$. -/
theorem norm_torusBeltramiCoeff_eq_tanh_half_dist (τ₁ τ₂ : ℍ) :
    ‖torusBeltramiCoeff τ₁ τ₂‖ = Real.tanh (dist τ₁ τ₂ / 2) := by
  rw [torusBeltramiCoeff_def, norm_div, norm_sub_rev (τ₁ : ℂ) (τ₂ : ℂ),
    ← _root_.Complex.dist_eq, ← _root_.Complex.dist_eq, _root_.Complex.star_def,
    UpperHalfPlane.dist_comm τ₁ τ₂, UpperHalfPlane.tanh_half_dist]

/-- Strict sub-unit Beltrami bound $\|\mu(\tau_1, \tau_2)\| < 1$ for all $\tau_1, \tau_2 \in
\mathbb{H}$. -/
theorem norm_torusBeltramiCoeff_lt_one (τ₁ τ₂ : ℍ) : ‖torusBeltramiCoeff τ₁ τ₂‖ < 1 := by
  have hgap := norm_sq_sub_conj_sub_norm_sq τ₁ τ₂
  have him : 0 < 4 * τ₁.im * τ₂.im := by positivity
  have hden : 0 < ‖(τ₂ : ℂ) - star (τ₁ : ℂ)‖ := by
    nlinarith [sq_nonneg ‖(τ₂ : ℂ) - (τ₁ : ℂ)‖, norm_nonneg ((τ₂ : ℂ) - star (τ₁ : ℂ))]
  rw [torusBeltramiCoeff_def, norm_div, norm_sub_rev (τ₁ : ℂ) (τ₂ : ℂ), div_lt_one hden,
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
  linarith

/-- The constant function `fun _ ↦ torusBeltramiCoeff τ₁ τ₂` is a global Beltrami
coefficient. -/
theorem isGlobalBeltramiCoeff_torusBeltramiCoeff (τ₁ τ₂ : ℍ) :
    _root_.Complex.IsGlobalBeltramiCoeff ‖torusBeltramiCoeff τ₁ τ₂‖
      (fun _ : ℂ ↦ torusBeltramiCoeff τ₁ τ₂) :=
  _root_.Complex.isGlobalBeltramiCoeff_const
    ⟨norm_nonneg _, norm_torusBeltramiCoeff_lt_one τ₁ τ₂⟩ le_rfl

/-- `affineBeltramiMap (torusBeltramiCoeff τ₁ τ₂)` sends `(τ₁ : ℂ)` to `(τ₂ : ℂ)`. -/
@[simp, grind =] theorem affineBeltramiMap_torusBeltramiCoeff_apply (τ₁ τ₂ : ℍ) :
    _root_.Complex.affineBeltramiMap (torusBeltramiCoeff τ₁ τ₂) (τ₁ : ℂ) = (τ₂ : ℂ) := by
  have hden : (τ₂ : ℂ) - star (τ₁ : ℂ) ≠ 0 := fun h ↦ by
    have him := congrArg _root_.Complex.im h
    simp only [_root_.Complex.sub_im, _root_.Complex.star_def, _root_.Complex.conj_im,
      UpperHalfPlane.coe_im, _root_.Complex.zero_im] at him
    linarith [τ₁.im_pos, τ₂.im_pos]
  have hsub : (τ₁ : ℂ) - star (τ₁ : ℂ) ≠ 0 := fun h ↦ by
    have him := congrArg _root_.Complex.im h
    simp only [_root_.Complex.sub_im, _root_.Complex.star_def, _root_.Complex.conj_im,
      UpperHalfPlane.coe_im, _root_.Complex.zero_im] at him
    linarith [τ₁.im_pos]
  rw [_root_.Complex.affineBeltramiMap_apply, torusBeltramiCoeff_def, ← _root_.Complex.star_def]
  field_simp [hden]
  rw [div_eq_iff (show (τ₂ : ℂ) - star (τ₁ : ℂ) + ((τ₁ : ℂ) - (τ₂ : ℂ)) ≠ 0 by
    simpa [sub_add_sub_cancel'] using hsub)]
  ring

/-- `affineBeltramiHomeomorph` at `torusBeltramiCoeff τ₁ τ₂` maps `(τ₁ : ℂ) ↦ (τ₂ : ℂ)`. -/
@[grind =] theorem affineBeltramiHomeomorph_torusBeltramiCoeff_apply (τ₁ τ₂ : ℍ) :
    _root_.Complex.affineBeltramiHomeomorph (torusBeltramiCoeff τ₁ τ₂)
      (norm_torusBeltramiCoeff_lt_one τ₁ τ₂) (τ₁ : ℂ) = (τ₂ : ℂ) := by
  rw [_root_.Complex.affineBeltramiHomeomorph_apply, affineBeltramiMap_torusBeltramiCoeff_apply]

/-- `affineBeltramiMap (torusBeltramiCoeff τ₁ τ₂)` maps `ℤ + ℤ τ₁` onto `ℤ + ℤ τ₂`. -/
theorem affineBeltramiMap_torusBeltramiCoeff_lattice (τ₁ τ₂ : ℍ) (m n : ℤ) :
    _root_.Complex.affineBeltramiMap (torusBeltramiCoeff τ₁ τ₂)
      ((m : ℂ) + (n : ℂ) * (τ₁ : ℂ)) = (m : ℂ) + (n : ℂ) * (τ₂ : ℂ) := by
  have h1c : 1 + torusBeltramiCoeff τ₁ τ₂ ≠ 0 := fun h ↦ by
    have h1 := norm_torusBeltramiCoeff_lt_one τ₁ τ₂
    rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at h1
    exact lt_irrefl 1 h1
  calc _root_.Complex.affineBeltramiMap (torusBeltramiCoeff τ₁ τ₂)
        ((m : ℂ) + (n : ℂ) * (τ₁ : ℂ))
      = (m : ℂ) * _root_.Complex.affineBeltramiMap (torusBeltramiCoeff τ₁ τ₂) 1 +
          (n : ℂ) * _root_.Complex.affineBeltramiMap (torusBeltramiCoeff τ₁ τ₂) (τ₁ : ℂ) := by
        simp only [_root_.Complex.affineBeltramiMap_apply, map_add, map_mul, map_intCast,
          map_one, mul_one]
        field_simp [h1c]
        ring
    _ = (m : ℂ) + (n : ℂ) * (τ₂ : ℂ) := by
        rw [affineBeltramiMap_torusBeltramiCoeff_apply, _root_.Complex.affineBeltramiMap_apply,
          map_one, mul_one, div_self h1c, mul_one]

/-- `affineBeltramiHomeomorph` at `torusBeltramiCoeff τ₁ τ₂` is a `(0, 1)`-normalized planar
Beltrami solution fixing `0` and `1` and sending `(τ₁ : ℂ) ↦ (τ₂ : ℂ)`. -/
theorem isNormalizedPlanarBeltramiSolution_torusBeltramiHomeomorph (τ₁ τ₂ : ℍ) :
    _root_.Complex.IsNormalizedPlanarBeltramiSolution ‖torusBeltramiCoeff τ₁ τ₂‖
      (fun _ : ℂ ↦ torusBeltramiCoeff τ₁ τ₂)
      (_root_.Complex.affineBeltramiHomeomorph (torusBeltramiCoeff τ₁ τ₂)
        (norm_torusBeltramiCoeff_lt_one τ₁ τ₂)) :=
  _root_.Complex.isNormalizedPlanarBeltramiSolution_affineBeltramiHomeomorph
    ⟨norm_nonneg _, norm_torusBeltramiCoeff_lt_one τ₁ τ₂⟩ le_rfl

/-- **Exact genus-$1$ Teichmüller--hyperbolic metric identity**: $\frac{1}{2} \log
K_{\mathrm{dil}}(\|\mu(\tau_1, \tau_2)\|) = \frac{1}{2}\,\mathrm{dist}_{\mathbb{H}}(\tau_1,
\tau_2)$. -/
theorem half_log_maximalDilatation_torusBeltramiCoeff (τ₁ τ₂ : ℍ) :
    (1 / 2) * Real.log (_root_.Complex.maximalDilatation ‖torusBeltramiCoeff τ₁ τ₂‖) =
      (1 / 2) * dist τ₁ τ₂ := by
  have hk₀ : -1 < ‖torusBeltramiCoeff τ₁ τ₂‖ := by
    linarith [norm_nonneg (torusBeltramiCoeff τ₁ τ₂)]
  rw [half_log_maximalDilatation_eq_artanh hk₀ (norm_torusBeltramiCoeff_lt_one τ₁ τ₂),
    norm_torusBeltramiCoeff_eq_tanh_half_dist, Real.artanh_tanh]
  ring

/-- **Cayley unit-disc form of the genus-$1$ Teichmüller distance**: under $\mathcal{C}(\tau) =
(\tau - i) / (\tau + i)$, the genus-$1$ Teichmüller distance equals `TauCeti.hyperbolicDist`. -/
theorem half_log_maximalDilatation_torusBeltramiCoeff_eq_cayley (τ₁ τ₂ : ℍ) :
    (1 / 2) * Real.log (_root_.Complex.maximalDilatation ‖torusBeltramiCoeff τ₁ τ₂‖) =
      TauCeti.hyperbolicDist
        (_root_.Complex.cayleyBiholomorphBallUpperHalfPlane.symm τ₁ : ℂ)
        (_root_.Complex.cayleyBiholomorphBallUpperHalfPlane.symm τ₂ : ℂ) := by
  rw [half_log_maximalDilatation_torusBeltramiCoeff,
    _root_.Fuchsian.dist_upperHalfPlane_eq_two_mul_hyperbolicDist_cayley,
    _root_.Complex.cayleyBiholomorphBallUpperHalfPlane_symm_apply,
    _root_.Complex.cayleyBiholomorphBallUpperHalfPlane_symm_apply]
  ring

/-- **Kerckhoff extremal-length distortion bridge on `EssentialCurveClass S₀`**: every curve
class $\alpha$ obeys $e^{-2 d_K(x, y)} \le \mathrm{Ext}_y(\alpha) / \mathrm{Ext}_x(\alpha) \le
e^{2 d_K(x, y)}$. -/
theorem essentialCurve_ext_ratio_bounds_of_kerckhoffDist {S₀ X : Type*} [TopologicalSpace S₀]
    [Nonempty (_root_.TopologicalSpace.EssentialCurveClass S₀)]
    {ext : X → _root_.TopologicalSpace.EssentialCurveClass S₀ → ℝ} {x y : X}
    (hx : ∀ α, 0 < ext x α) (hy : ∀ α, 0 < ext y α)
    (hbdd : BddAbove (Set.range fun α ↦ _root_.Dynamics.kerckhoffRatio ext x y α))
    (α : _root_.TopologicalSpace.EssentialCurveClass S₀) :
    Real.exp (-(2 * _root_.Dynamics.kerckhoffDist ext x y)) ≤ ext y α / ext x α ∧
      ext y α / ext x α ≤ Real.exp (2 * _root_.Dynamics.kerckhoffDist ext x y) := by
  refine ⟨?_, ?_⟩
  · have hlo := _root_.Dynamics.exp_neg_two_mul_kerckhoffDist_le_ext hy hx
      (_root_.Dynamics.bddAbove_kerckhoffRatio_symm hbdd) α
    rw [_root_.Dynamics.kerckhoffDist_symm ext y x] at hlo
    exact (le_div_iff₀ (hx α)).mpr hlo
  · have hhi := _root_.Dynamics.ext_le_exp_two_mul_kerckhoffDist hy hx
      (_root_.Dynamics.bddAbove_kerckhoffRatio_symm hbdd) α
    rw [_root_.Dynamics.kerckhoffDist_symm ext y x] at hhi
    exact (div_le_iff₀ (hx α)).mpr hhi

end BeltramiAndGenusOne
end Complex

end PaperLib

end
