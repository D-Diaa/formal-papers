module

public import PaperLib.LowDimTopology.ThreeManifold.SolidTorusNeighborhood.Automorphism
public import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
public import TauCeti.LowDimTopology.DehnSurgery.Uniqueness
public import TauCeti.Topology.Circle.TorusHomotopy
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.Topology.Homotopy.Homotopic.Translation

/-!
# Framing-Change Calculus on Solid-Torus Neighborhoods

Boundary-homology, slope-coordinate, slope-value, and filling-slope transformation calculus for
solid-torus neighborhoods `IsSolidTorusNeighborhood f Φ` in Hausdorff spaces `X` across equal knot
exteriors, meridian rotations `rotateDisc`, meridian twists `twist`, disc conjugation `conjDisc`,
and longitudinal circle inversion `invCircle`.

## Main declarations

* `TauCeti.IsSolidTorusNeighborhood.exteriorFrontierCongr`,
  `TauCeti.IsSolidTorusNeighborhood.boundaryHomologyCongr`,
  `TauCeti.IsSolidTorusNeighborhood.boundarySlopeCongr`
* `TauCeti.IsSolidTorusNeighborhood.torusMatrix_one_zero_eq_zero_of_apply`,
  `TauCeti.IsSolidTorusNeighborhood.coord_boundaryHomologyCongr_of_apply`,
  `TauCeti.IsSolidTorusNeighborhood.value_of_apply`,
  `TauCeti.IsSolidTorusNeighborhood.boundarySlopeCongr_meridian_of_apply`,
  `TauCeti.IsSolidTorusNeighborhood.boundarySlopeCongr_fillingSlope_of_apply`
* `TauCeti.IsSolidTorusNeighborhood.coord_comp_rotateDisc`,
  `TauCeti.IsSolidTorusNeighborhood.value_comp_rotateDisc`,
  `TauCeti.IsSolidTorusNeighborhood.fillingSlope_comp_rotateDisc`,
  `TauCeti.IsSolidTorusNeighborhood.coord_comp_twist`,
  `TauCeti.IsSolidTorusNeighborhood.value_comp_twist`,
  `TauCeti.IsSolidTorusNeighborhood.fillingSlope_comp_twist`,
  `TauCeti.IsSolidTorusNeighborhood.coord_comp_conjDisc`,
  `TauCeti.IsSolidTorusNeighborhood.value_comp_conjDisc`,
  `TauCeti.IsSolidTorusNeighborhood.coord_comp_invCircle`,
  `TauCeti.IsSolidTorusNeighborhood.value_comp_invCircle`,
  `TauCeti.IsSolidTorusNeighborhood.coord_comp_conjDisc_comp_invCircle`,
  `TauCeti.IsSolidTorusNeighborhood.value_comp_conjDisc_comp_invCircle`,
  `TauCeti.IsSolidTorusNeighborhood.boundarySlopeCongr_comp_conjDisc_comp_invCircle_eq_iff`,
  `TauCeti.IsSolidTorusNeighborhood.fillingSlope_comp_conjDisc_comp_invCircle`
-/

public section

noncomputable section

open CategoryTheory Metric Set Function Topology
open ContinuousMap (singularHomologyMap singularHomologyMap_comp singularHomologyMap_eq_of_homotopic
  singularHomologyMap_torusClass)
open scoped OnePoint Matrix

namespace TauCeti

local notation "𝕋²" => Circle × Circle

/-! ### 1. Boundary-torus homology and slope transport across equal knot exteriors -/

/-- Equal `knotExterior`s yield equal complements of the open-solid-torus images. -/
theorem compl_image_eq_of_knotExterior_eq {X : Type*} {Φ Φ' : SolidTorus → X}
    (hext : knotExterior (Φ := Φ') = knotExterior (Φ := Φ)) :
    (Φ' '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1})ᶜ = (Φ '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1})ᶜ := by
  ext x; simpa only [mem_compl_iff, ← mem_knotExterior] using Set.ext_iff.mp hext x

/-- Combining disc conjugation with longitudinal inversion leaves `knotExterior` unchanged. -/
@[grind =] theorem knotExterior_comp_conjDisc_comp_invCircle {X : Type*} (Φ : SolidTorus → X) :
    knotExterior (Φ := (Φ ∘ SolidTorus.conjDisc) ∘ PaperLib.LowDimTopology.SolidTorus.invCircle) =
      knotExterior (Φ := Φ) :=
  (PaperLib.LowDimTopology.knotExterior_comp_invCircle (Φ ∘ SolidTorus.conjDisc)).trans
    (PaperLib.LowDimTopology.knotExterior_comp_conjDisc Φ)

/-- Solid-torus neighbourhoods in a Hausdorff space with equal knot exteriors have equal ranges. -/
theorem IsSolidTorusNeighborhood.range_eq_of_knotExterior_eq {X : Type*} [TopologicalSpace X]
    [T2Space X] {f f' : Circle → X} {Φ Φ' : SolidTorus → X} (h : IsSolidTorusNeighborhood f Φ)
    (h' : IsSolidTorusNeighborhood f' Φ') (hext : knotExterior (Φ := Φ') = knotExterior (Φ := Φ)) :
    range Φ' = range Φ := by
  have hb : range (Φ' ∘ SolidTorus.boundaryInclusion) = range (Φ ∘ SolidTorus.boundaryInclusion) :=
    by rw [← h'.exterior_frontier, ← h.exterior_frontier, hext]
  rw [← compl_inj_iff, ← knotExterior_sdiff_range, ← knotExterior_sdiff_range, hext, hb]

namespace IsSolidTorusNeighborhood

section EqualExterior

variable {X : Type} [TopologicalSpace X] [T2Space X] {f f' : Circle → X} {Φ Φ' : SolidTorus → X}
  (h : IsSolidTorusNeighborhood f Φ)

/-- Identity-induced homeomorphism between the boundary-torus carriers of `h'` and `h`. -/
def exteriorFrontierCongr (h' : IsSolidTorusNeighborhood f' Φ')
    (hext : knotExterior (Φ := Φ') = knotExterior (Φ := Φ)) :
    h'.framedBoundaryTorus.torus.carrier ≃ₜ h.framedBoundaryTorus.torus.carrier :=
  Homeomorph.setCongr (congrArg frontier (compl_image_eq_of_knotExterior_eq hext))

/-- Definitional unfolding of `TauCeti.IsSolidTorusNeighborhood.exteriorFrontierCongr`. -/
theorem exteriorFrontierCongr_def (h' : IsSolidTorusNeighborhood f' Φ')
    (hext : knotExterior (Φ := Φ') = knotExterior (Φ := Φ)) : h.exteriorFrontierCongr h' hext =
      Homeomorph.setCongr (congrArg frontier (compl_image_eq_of_knotExterior_eq hext)) := (rfl)

/-- `exteriorFrontierCongr` acts as `Subtype.val` on underlying ambient points of `X`. -/
theorem coe_exteriorFrontierCongr_apply (h' : IsSolidTorusNeighborhood f' Φ')
    (hext : knotExterior (Φ := Φ') = knotExterior (Φ := Φ))
    (x : h'.framedBoundaryTorus.torus.carrier) :
    Subtype.val (p := (· ∈ frontier (Φ '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1})ᶜ))
        (h.exteriorFrontierCongr h' hext x) =
      Subtype.val (p := (· ∈ frontier (Φ' '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1})ᶜ)) x := (rfl)

/-- `exteriorFrontierCongr` for `h` with itself along `rfl` is `Homeomorph.refl`. -/
@[simp, grind =] theorem exteriorFrontierCongr_refl :
    h.exteriorFrontierCongr h rfl = Homeomorph.refl _ := by ext1 _; rfl

/-- The inverse of `h.exteriorFrontierCongr h' hext` is `h'.exteriorFrontierCongr h hext.symm`. -/
@[grind =] theorem exteriorFrontierCongr_symm (h' : IsSolidTorusNeighborhood f' Φ')
    (hext : knotExterior (Φ := Φ') = knotExterior (Φ := Φ)) :
    (h.exteriorFrontierCongr h' hext).symm = h'.exteriorFrontierCongr h hext.symm := by ext1 _; rfl

/-- `ℤ`-linear isomorphism `H₁(∂E'; ℤ) ≃ₗ[ℤ] H₁(∂E; ℤ)` induced by `exteriorFrontierCongr`. -/
def boundaryHomologyCongr (h' : IsSolidTorusNeighborhood f' Φ')
    (hext : knotExterior (Φ := Φ') = knotExterior (Φ := Φ)) :
    h'.framedBoundaryTorus.H ≃ₗ[ℤ] h.framedBoundaryTorus.H :=
  (HomologicalComplex.homologyMapIso ((singularChains ℤ).mapIso
    (TopCat.isoOfHomeo (h.exteriorFrontierCongr h' hext))) 1).toLinearEquiv

/-- Definitional unfolding of `TauCeti.IsSolidTorusNeighborhood.boundaryHomologyCongr`. -/
theorem boundaryHomologyCongr_def (h' : IsSolidTorusNeighborhood f' Φ')
    (hext : knotExterior (Φ := Φ') = knotExterior (Φ := Φ)) : h.boundaryHomologyCongr h' hext =
      (HomologicalComplex.homologyMapIso ((singularChains ℤ).mapIso
        (TopCat.isoOfHomeo (h.exteriorFrontierCongr h' hext))) 1).toLinearEquiv := (rfl)

/-- Evaluating `boundaryHomologyCongr` gives the degree-one singular homology map induced by
`exteriorFrontierCongr`. -/
theorem boundaryHomologyCongr_apply (h' : IsSolidTorusNeighborhood f' Φ')
    (hext : knotExterior (Φ := Φ') = knotExterior (Φ := Φ)) (x : h'.framedBoundaryTorus.H) :
    h.boundaryHomologyCongr h' hext x = singularHomologyMap ℤ 1 (h.exteriorFrontierCongr h' hext :
      C(h'.framedBoundaryTorus.torus.carrier, h.framedBoundaryTorus.torus.carrier)) x := (rfl)

/-- `boundaryHomologyCongr` for `h` with itself along `rfl` is `LinearEquiv.refl`. -/
@[simp, grind =] theorem boundaryHomologyCongr_refl :
    h.boundaryHomologyCongr h rfl = LinearEquiv.refl ℤ h.framedBoundaryTorus.H := by
  ext x; exact ContinuousMap.singularHomologyMap_id (k := ℤ) (n := 1)
    (x : ((singularChains ℤ).obj
      (TopCat.of ↥(frontier (Φ '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1})ᶜ))).homology 1)

/-- The inverse of `h.boundaryHomologyCongr h' hext` is `h'.boundaryHomologyCongr h hext.symm`. -/
@[grind =] theorem boundaryHomologyCongr_symm (h' : IsSolidTorusNeighborhood f' Φ')
    (hext : knotExterior (Φ := Φ') = knotExterior (Φ := Φ)) :
    (h.boundaryHomologyCongr h' hext).symm = h'.boundaryHomologyCongr h hext.symm := by
  ext x; apply (h.boundaryHomologyCongr h' hext).injective; rw [LinearEquiv.apply_symm_apply]
  let g₁ : C(frontier (Φ' '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1})ᶜ,
      frontier (Φ '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1})ᶜ) :=
    Homeomorph.setCongr (congrArg frontier (compl_image_eq_of_knotExterior_eq hext))
  let g₂ : C(frontier (Φ '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1})ᶜ,
      frontier (Φ' '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1})ᶜ) :=
    Homeomorph.setCongr (congrArg frontier (compl_image_eq_of_knotExterior_eq hext.symm))
  let x₀ : ((singularChains ℤ).obj
      (TopCat.of ↥(frontier (Φ '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1})ᶜ))).homology 1 := x
  exact ((singularHomologyMap_comp (k := ℤ) (n := 1) g₁ g₂ x₀).symm.trans <|
    (congrArg (singularHomologyMap ℤ 1 · x₀) (ContinuousMap.ext fun _ ↦ rfl)).trans
      (ContinuousMap.singularHomologyMap_id x₀)).symm

/-- Basis-free slope equivalence `Slope H₁(∂E'; ℤ) ≃ Slope H₁(∂E; ℤ)` on equal exteriors. -/
def boundarySlopeCongr (h' : IsSolidTorusNeighborhood f' Φ')
    (hext : knotExterior (Φ := Φ') = knotExterior (Φ := Φ)) :
    Slope h'.framedBoundaryTorus.H ≃ Slope h.framedBoundaryTorus.H :=
  Slope.congr (h.boundaryHomologyCongr h' hext)

/-- Definitional unfolding of `TauCeti.IsSolidTorusNeighborhood.boundarySlopeCongr`. -/
theorem boundarySlopeCongr_def (h' : IsSolidTorusNeighborhood f' Φ')
    (hext : knotExterior (Φ := Φ') = knotExterior (Φ := Φ)) :
    h.boundarySlopeCongr h' hext = Slope.congr (h.boundaryHomologyCongr h' hext) := (rfl)

/-- Evaluating `boundarySlopeCongr` on `Slope.mk v hv` applies `boundaryHomologyCongr` to `v`. -/
@[simp, grind =] theorem boundarySlopeCongr_mk (h' : IsSolidTorusNeighborhood f' Φ')
    (hext : knotExterior (Φ := Φ') = knotExterior (Φ := Φ))
    (v : h'.framedBoundaryTorus.H) (hv : IsPrimitive v) :
    h.boundarySlopeCongr h' hext (Slope.mk v hv) = Slope.mk (h.boundaryHomologyCongr h' hext v)
      ((h.boundaryHomologyCongr h' hext).isPrimitive_iff.mpr hv) := Slope.congr_mk _ v hv

/-- `boundarySlopeCongr` for `h` with itself along `rfl` is `Equiv.refl`. -/
@[simp, grind =] theorem boundarySlopeCongr_refl :
    h.boundarySlopeCongr h rfl = Equiv.refl _ := by
  ext s; induction s using Slope.induction_on with | h v hv => simp

/-- The inverse of `h.boundarySlopeCongr h' hext` is `h'.boundarySlopeCongr h hext.symm`. -/
@[grind =] theorem boundarySlopeCongr_symm (h' : IsSolidTorusNeighborhood f' Φ')
    (hext : knotExterior (Φ := Φ') = knotExterior (Φ := Φ)) :
    (h.boundarySlopeCongr h' hext).symm = h'.boundarySlopeCongr h hext.symm := by
  rw [boundarySlopeCongr_def, boundarySlopeCongr_def, Slope.congr_symm, boundaryHomologyCongr_symm]

private theorem torusHomeomorph_matrix_eq (ψ : 𝕋² ≃ₜ 𝕋²) :
    ∃ A : GL (Fin 2) ℤ, (ψ : C(𝕋², 𝕋²)).Homotopic A.torusHomeomorph ∧
      (A : Matrix (Fin 2) (Fin 2) ℤ) = (ψ : C(𝕋², 𝕋²)).torusMatrix := by
  obtain ⟨A, hA, -⟩ := ψ.existsUnique_homotopic_torusHomeomorph
  have h1 := ContinuousMap.homotopic_iff_torusMatrix_eq.mp hA
  rw [Matrix.GeneralLinearGroup.toContinuousMap_torusHomeomorph,
    ContinuousMap.torusMatrix_torusContinuousMap] at h1; exact ⟨A, hA, h1.symm⟩

/-- Any torus homeomorphism `ψ` intertwining `Φ'` and `Φ` with equal knot exterior satisfies
`ψ.torusMatrix 1 0 = 0`, since `Φ⁻¹ ∘ Φ'` extends `ψ` across the meridian discs of `SolidTorus`. -/
theorem torusMatrix_one_zero_eq_zero_of_apply (h : IsSolidTorusNeighborhood f Φ)
    (h' : IsSolidTorusNeighborhood f' Φ') (hext : knotExterior (Φ := Φ') = knotExterior (Φ := Φ))
    {ψ : 𝕋² ≃ₜ 𝕋²}
    (hψ : ∀ q, Φ' (SolidTorus.boundaryInclusion q) = Φ (SolidTorus.boundaryInclusion (ψ q))) :
    (ψ : C(𝕋², 𝕋²)).torusMatrix 1 0 = 0 := by
  obtain ⟨A, hA, hAM⟩ := torusHomeomorph_matrix_eq ψ
  have hfull := h.range_eq_of_knotExterior_eq h' hext
  let eV : SolidTorus ≃ₜ SolidTorus := h'.isEmbedding.toHomeomorph.trans
    ((Homeomorph.setCongr hfull).trans h.isEmbedding.toHomeomorph.symm)
  have heV (q : 𝕋²) : eV (SolidTorus.boundaryInclusion q) = SolidTorus.boundaryInclusion (ψ q) := by
    apply h.isEmbedding.injective
    have hval := congrArg Subtype.val (h.isEmbedding.toHomeomorph.apply_symm_apply
      ⟨Φ' (SolidTorus.boundaryInclusion q), hfull ▸ mem_range_self _⟩)
    rw [IsEmbedding.toHomeomorph_apply_coe] at hval; exact hval.trans (hψ q)
  obtain ⟨K⟩ := (ContinuousMap.Homotopic.refl (ContinuousMap.snd : C(𝕋², Circle))).comp hA
  let γ₀ : Path (1 : Circle) 1 :=
    { toFun t := Circle.exp (2 * Real.pi * t) ^ A 1 0, continuous_toFun := by fun_prop,
      source' := by simp, target' := by simp [Circle.exp_two_pi] }
  let y := PaperLib.LowDimTopology.SolidTorus.sndProj (eV (SolidTorus.boundaryInclusion (1, 1)))
  have hdegA := Circle.degree_eq_of_sub_eq γ₀ (θ := fun t ↦ (A 1 0 : ℝ) * (2 * Real.pi * t))
    (by fun_prop) (fun t ↦ by simp [γ₀, Circle.exp_intCast_mul]) (n := A 1 0) (by simp)
  have hdeg1 := Circle.degree_eq_of_homotopy
    ((torusCurve 1 0).map ((ContinuousMap.snd : C(𝕋², Circle)).comp ψ).continuous) (Path.refl y)
    ((PaperLib.LowDimTopology.SolidTorus.sndProj.comp (eV : C(SolidTorus, SolidTorus))).comp
      (PaperLib.LowDimTopology.SolidTorus.meridianDiskHomotopy 1).toContinuousMap)
    (fun t ↦ by
      change PaperLib.LowDimTopology.SolidTorus.sndProj
        (eV ((PaperLib.LowDimTopology.SolidTorus.meridianDiskHomotopy 1) (0, t))) = _
      rw [(PaperLib.LowDimTopology.SolidTorus.meridianDiskHomotopy 1).apply_zero t]
      have hloop : (Circle.expLoop t, (1 : Circle)) = torusCurve 1 0 t := by
        rw [torusCurve_apply, Circle.expLoop_apply]; simp
      change PaperLib.LowDimTopology.SolidTorus.sndProj
        (eV (SolidTorus.boundaryInclusion (Circle.expLoop t, 1))) = _
      rw [hloop, heV, PaperLib.LowDimTopology.SolidTorus.sndProj_apply,
        SolidTorus.boundaryInclusion_snd]; rfl)
    (fun t ↦ by
      change PaperLib.LowDimTopology.SolidTorus.sndProj
        (eV ((PaperLib.LowDimTopology.SolidTorus.meridianDiskHomotopy 1) (1, t))) = y
      rw [(PaperLib.LowDimTopology.SolidTorus.meridianDiskHomotopy 1).apply_one t]; rfl)
    (fun s ↦ by
      change PaperLib.LowDimTopology.SolidTorus.sndProj
          (eV ((PaperLib.LowDimTopology.SolidTorus.meridianDiskHomotopy 1) (s, 0))) =
        PaperLib.LowDimTopology.SolidTorus.sndProj
          (eV ((PaperLib.LowDimTopology.SolidTorus.meridianDiskHomotopy 1) (s, 1)))
      rw [(PaperLib.LowDimTopology.SolidTorus.meridianDiskHomotopy 1).source s,
        (PaperLib.LowDimTopology.SolidTorus.meridianDiskHomotopy 1).target s])
  have hdeg2 := Circle.degree_eq_of_homotopy
    ((torusCurve 1 0).map ((ContinuousMap.snd : C(𝕋², Circle)).comp ψ).continuous) γ₀
    (K.toContinuousMap.comp ⟨fun x ↦ (x.1, torusCurve 1 0 x.2), by fun_prop⟩)
    (fun t ↦ by simp) (fun t ↦ by simp [γ₀, torusCurve_apply]) (fun s ↦ by
      change K (s, torusCurve 1 0 0) = K (s, torusCurve 1 0 1)
      rw [(torusCurve 1 0).source, (torusCurve 1 0).target])
  rw [Circle.degree_refl] at hdeg1
  exact (congrFun (congrFun hAM 1) 0) ▸ (hdegA.symm.trans (hdeg2.symm.trans hdeg1))

private theorem boundaryHomologyCongr_torusCurveClass_of_apply (h' : IsSolidTorusNeighborhood f' Φ')
    (hext : knotExterior (Φ := Φ') = knotExterior (Φ := Φ)) {ψ : 𝕋² ≃ₜ 𝕋²}
    (hψ : ∀ q, Φ' (SolidTorus.boundaryInclusion q) = Φ (SolidTorus.boundaryInclusion (ψ q)))
    (p q : ℤ) : h.boundaryHomologyCongr h' hext
        (FramedBoundaryTorus.torusCurveClass h'.exteriorFrontierHomeomorph p q) =
      FramedBoundaryTorus.torusCurveClass h.exteriorFrontierHomeomorph
        ((ψ : C(𝕋², 𝕋²)).torusMatrix 0 0 * p + (ψ : C(𝕋², 𝕋²)).torusMatrix 0 1 * q)
        ((ψ : C(𝕋², 𝕋²)).torusMatrix 1 0 * p + (ψ : C(𝕋², 𝕋²)).torusMatrix 1 1 * q) := by
  obtain ⟨A, hA, hAM⟩ := torusHomeomorph_matrix_eq ψ
  let g₁ : C(frontier (Φ' '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1})ᶜ,
      frontier (Φ '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1})ᶜ) :=
    Homeomorph.setCongr (congrArg frontier (compl_image_eq_of_knotExterior_eq hext))
  let e' : C(𝕋², frontier (Φ' '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1})ᶜ) :=
    h'.exteriorFrontierHomeomorph
  let e : C(𝕋², frontier (Φ '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1})ᶜ) := h.exteriorFrontierHomeomorph
  have hcomp : g₁.comp e' = e.comp (ψ : C(𝕋², 𝕋²)) :=
    ContinuousMap.ext fun q ↦ Subtype.ext <| (h'.coe_exteriorFrontierHomeomorph_apply q).trans
      ((hψ q).trans (h.coe_exteriorFrontierHomeomorph_apply (ψ q)).symm)
  have hhom : (g₁.comp e').Homotopic (e.comp (A.torusHomeomorph : C(𝕋², 𝕋²))) := by
    rw [hcomp]; exact (ContinuousMap.Homotopic.refl e).comp hA
  have hmap₁ : h.boundaryHomologyCongr h' hext
      (FramedBoundaryTorus.torusCurveClass h'.exteriorFrontierHomeomorph p q) =
      singularHomologyMap ℤ 1 g₁ (singularHomologyMap ℤ 1 e' (torusClass p q)) := by
    rw [FramedBoundaryTorus.torusCurveClass_eq_singularHomologyMap]; rfl
  have hmap₂ : singularHomologyMap ℤ 1 g₁ (singularHomologyMap ℤ 1 e' (torusClass p q)) =
      singularHomologyMap ℤ 1 (e.comp (A.torusHomeomorph : C(𝕋², 𝕋²))) (torusClass p q) := by
    rw [← singularHomologyMap_comp, singularHomologyMap_eq_of_homotopic ℤ 1 hhom]
  refine (hmap₁.trans hmap₂).trans ?_
  rw [singularHomologyMap_torusClass, FramedBoundaryTorus.torusCurveClass_def, ← hAM]
  exact congrArg _ (HurewiczOne.loopClass_eq_of_apply_eq _ _ fun t ↦ by
    change h.exteriorFrontierHomeomorph (A.torusHomeomorph (torusCurve p q t)) = _
    rw [A.torusHomeomorph_torusCurve p q t]; rfl)

/-- **Master meridian transport formula.** `basis 0` maps to `ψ.torusMatrix 0 0 • basis 0`. -/
theorem boundaryHomologyCongr_basis_zero_of_apply (h' : IsSolidTorusNeighborhood f' Φ')
    (hext : knotExterior (Φ := Φ') = knotExterior (Φ := Φ)) {ψ : 𝕋² ≃ₜ 𝕋²}
    (hψ : ∀ q, Φ' (SolidTorus.boundaryInclusion q) = Φ (SolidTorus.boundaryInclusion (ψ q))) :
    h.boundaryHomologyCongr h' hext (h'.framedBoundaryTorus.basis 0) =
      (ψ : C(𝕋², 𝕋²)).torusMatrix 0 0 • h.framedBoundaryTorus.basis 0 := by
  have hM10 := h.torusMatrix_one_zero_eq_zero_of_apply h' hext hψ
  apply h.framedBoundaryTorus.coord.injective
  rw [FramedBoundaryTorus.ofHomeomorph_basis_zero,
    h.boundaryHomologyCongr_torusCurveClass_of_apply h' hext hψ 1 0,
    FramedBoundaryTorus.coord_torusCurveClass, map_zsmul, FramedBoundaryTorus.coord_basis_zero]
  ext <;> simp [hM10]

/-- **Master longitude transport formula** for `boundaryHomologyCongr` on `basis 1`. -/
theorem boundaryHomologyCongr_basis_one_of_apply (h' : IsSolidTorusNeighborhood f' Φ')
    (hext : knotExterior (Φ := Φ') = knotExterior (Φ := Φ)) {ψ : 𝕋² ≃ₜ 𝕋²}
    (hψ : ∀ q, Φ' (SolidTorus.boundaryInclusion q) = Φ (SolidTorus.boundaryInclusion (ψ q))) :
    h.boundaryHomologyCongr h' hext (h'.framedBoundaryTorus.basis 1) =
      (ψ : C(𝕋², 𝕋²)).torusMatrix 0 1 • h.framedBoundaryTorus.basis 0 +
      (ψ : C(𝕋², 𝕋²)).torusMatrix 1 1 • h.framedBoundaryTorus.basis 1 := by
  apply h.framedBoundaryTorus.coord.injective
  rw [FramedBoundaryTorus.ofHomeomorph_basis_one,
    h.boundaryHomologyCongr_torusCurveClass_of_apply h' hext hψ 0 1,
    FramedBoundaryTorus.coord_torusCurveClass, map_add, map_zsmul, map_zsmul,
    FramedBoundaryTorus.coord_basis_zero, FramedBoundaryTorus.coord_basis_one]; ext <;> simp

/-- **Master coordinate transformation formula** for `boundaryHomologyCongr` via `torusMatrix`. -/
theorem coord_boundaryHomologyCongr_of_apply (h' : IsSolidTorusNeighborhood f' Φ')
    (hext : knotExterior (Φ := Φ') = knotExterior (Φ := Φ)) {ψ : 𝕋² ≃ₜ 𝕋²}
    (hψ : ∀ q, Φ' (SolidTorus.boundaryInclusion q) = Φ (SolidTorus.boundaryInclusion (ψ q)))
    (x : h'.framedBoundaryTorus.H) :
    h.framedBoundaryTorus.coord (h.boundaryHomologyCongr h' hext x) =
      ((ψ : C(𝕋², 𝕋²)).torusMatrix 0 0 * (h'.framedBoundaryTorus.coord x).1 +
        (ψ : C(𝕋², 𝕋²)).torusMatrix 0 1 * (h'.framedBoundaryTorus.coord x).2,
       (ψ : C(𝕋², 𝕋²)).torusMatrix 1 1 * (h'.framedBoundaryTorus.coord x).2) := by
  conv_lhs => rw [← h'.framedBoundaryTorus.coord.symm_apply_apply x]
  rw [FramedBoundaryTorus.coord_symm_apply, map_add, map_zsmul, map_zsmul,
    h.boundaryHomologyCongr_basis_zero_of_apply h' hext hψ,
    h.boundaryHomologyCongr_basis_one_of_apply h' hext hψ]
  simp only [map_add, map_zsmul, FramedBoundaryTorus.coord_basis_zero,
    FramedBoundaryTorus.coord_basis_one]; ext <;> simp <;> ring

private theorem coord_boundaryHomologyCongr_symm_of_apply (h' : IsSolidTorusNeighborhood f' Φ')
    (hext : knotExterior (Φ := Φ') = knotExterior (Φ := Φ)) {ψ : 𝕋² ≃ₜ 𝕋²}
    (hψ : ∀ q, Φ' (SolidTorus.boundaryInclusion q) = Φ (SolidTorus.boundaryInclusion (ψ q)))
    (y : h.framedBoundaryTorus.H) :
    h'.framedBoundaryTorus.coord ((h.boundaryHomologyCongr h' hext).symm y) =
      ((ψ.symm : C(𝕋², 𝕋²)).torusMatrix 0 0 * (h.framedBoundaryTorus.coord y).1 +
        (ψ.symm : C(𝕋², 𝕋²)).torusMatrix 0 1 * (h.framedBoundaryTorus.coord y).2,
       (ψ.symm : C(𝕋², 𝕋²)).torusMatrix 1 1 * (h.framedBoundaryTorus.coord y).2) := by
  rw [boundaryHomologyCongr_symm]
  exact h'.coord_boundaryHomologyCongr_of_apply h hext.symm
    (fun q ↦ by rw [hψ (ψ.symm q), ψ.apply_symm_apply]) y

private theorem diagonal_units_of_torusMatrix_one_zero_eq_zero {ψ : 𝕋² ≃ₜ 𝕋²}
    (h0 : (ψ : C(𝕋², 𝕋²)).torusMatrix 1 0 = 0) :
    ((ψ : C(𝕋², 𝕋²)).torusMatrix 0 0 = 1 ∨ (ψ : C(𝕋², 𝕋²)).torusMatrix 0 0 = -1) ∧
    ((ψ : C(𝕋², 𝕋²)).torusMatrix 1 1 = 1 ∨ (ψ : C(𝕋², 𝕋²)).torusMatrix 1 1 = -1) := by
  obtain ⟨A, -, hAM⟩ := torusHomeomorph_matrix_eq ψ
  have hA10 : A 1 0 = 0 := (congrFun (congrFun hAM 1) 0).trans h0
  have hcol := A.isCoprime_col 0; have hrow := A.isCoprime_row 1
  rw [hA10, isCoprime_zero_right, Int.isUnit_iff] at hcol
  rw [hA10, isCoprime_zero_left, Int.isUnit_iff] at hrow
  exact ⟨(congrFun (congrFun hAM 0) 0) ▸ hcol, (congrFun (congrFun hAM 1) 1) ▸ hrow⟩

private theorem slopeValue_upperTriangular_eq (ε δ k p q : ℤ) (hδ : δ = 1 ∨ δ = -1) :
    slopeValue (ε * p + k * q, δ * q) =
      (slopeValue (p, q)).map fun r : ℚ ↦ ((ε * δ : ℤ) : ℚ) * r + ((k * δ : ℤ) : ℚ) := by
  have hδ0 : δ ≠ 0 := by rcases hδ with rfl | rfl <;> decide
  have hδsq : (δ : ℚ) * (δ : ℚ) = 1 := by rcases hδ with rfl | rfl <;> norm_num
  by_cases hq : q = 0
  · simp [hq]
  · have hδq : δ * q ≠ 0 := mul_ne_zero hδ0 hq
    have hqQ : (q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq
    rw [slopeValue_of_snd_ne_zero (v := (ε * p + k * q, δ * q)) hδq,
      slopeValue_of_snd_ne_zero (v := (p, q)) hq, OnePoint.map_some]; congr 1; push_cast
    calc ((ε : ℚ) * p + k * q) / (δ * q)
        = (((ε : ℚ) * p + k * q) * δ) / (((δ : ℚ) * δ) * q) := by
          have := mul_div_mul_right ((ε : ℚ) * p + k * q) ((δ : ℚ) * q) (Int.cast_ne_zero.mpr hδ0)
          simpa [mul_right_comm] using this.symm
      _ = (ε : ℚ) * δ * (p / q) + k * δ := by rw [hδsq, one_mul]; field_simp [hqQ]

/-- **Master slope-value transformation formula** under `ψ.symm.torusMatrix`. -/
theorem value_of_apply (h' : IsSolidTorusNeighborhood f' Φ')
    (hext : knotExterior (Φ := Φ') = knotExterior (Φ := Φ)) {ψ : 𝕋² ≃ₜ 𝕋²}
    (hψ : ∀ q, Φ' (SolidTorus.boundaryInclusion q) = Φ (SolidTorus.boundaryInclusion (ψ q)))
    (s : Slope h.framedBoundaryTorus.H) :
    h'.framedBoundaryTorus.value ((h.boundarySlopeCongr h' hext).symm s) =
      (h.framedBoundaryTorus.value s).map (fun r : ℚ ↦
        (((ψ.symm : C(𝕋², 𝕋²)).torusMatrix 0 0 * (ψ.symm : C(𝕋², 𝕋²)).torusMatrix 1 1 : ℤ) : ℚ) *
          r +
        (((ψ.symm : C(𝕋², 𝕋²)).torusMatrix 0 1 * (ψ.symm : C(𝕋², 𝕋²)).torusMatrix 1 1 : ℤ) : ℚ)) :=
  by
  obtain ⟨-, hN11⟩ := diagonal_units_of_torusMatrix_one_zero_eq_zero
    (h'.torusMatrix_one_zero_eq_zero_of_apply h hext.symm
      fun q ↦ by rw [hψ (ψ.symm q), ψ.apply_symm_apply])
  induction s using Slope.induction_on with | h y hy =>
    rw [boundarySlopeCongr_symm, boundarySlopeCongr_mk, FramedBoundaryTorus.value_mk,
      FramedBoundaryTorus.value_mk, ← boundaryHomologyCongr_symm h h' hext,
      h.coord_boundaryHomologyCongr_symm_of_apply h' hext hψ y]
    exact slopeValue_upperTriangular_eq _ _ _
      (h.framedBoundaryTorus.coord y).1 (h.framedBoundaryTorus.coord y).2 hN11

/-- **Meridian slope invariance** across solid-torus neighbourhoods with equal knot exterior. -/
theorem boundarySlopeCongr_meridian_of_apply (h' : IsSolidTorusNeighborhood f' Φ')
    (hext : knotExterior (Φ := Φ') = knotExterior (Φ := Φ)) {ψ : 𝕋² ≃ₜ 𝕋²}
    (hψ : ∀ q, Φ' (SolidTorus.boundaryInclusion q) = Φ (SolidTorus.boundaryInclusion (ψ q))) :
    h.boundarySlopeCongr h' hext h'.framedBoundaryTorus.meridian = h.framedBoundaryTorus.meridian :=
  by
  apply (h.boundarySlopeCongr h' hext).symm.injective; rw [Equiv.symm_apply_apply]
  apply h'.framedBoundaryTorus.slopeEquiv.injective
  rw [FramedBoundaryTorus.slopeEquiv_apply, FramedBoundaryTorus.slopeEquiv_apply,
    h.value_of_apply h' hext hψ, FramedBoundaryTorus.value_meridian,
    FramedBoundaryTorus.value_meridian]; rfl

private theorem boundarySlopeCongr_longitude_of_apply (h' : IsSolidTorusNeighborhood f' Φ')
    (hext : knotExterior (Φ := Φ') = knotExterior (Φ := Φ)) {ψ : 𝕋² ≃ₜ 𝕋²}
    (hψ : ∀ q, Φ' (SolidTorus.boundaryInclusion q) = Φ (SolidTorus.boundaryInclusion (ψ q)))
    (h01 : (ψ.symm : C(𝕋², 𝕋²)).torusMatrix 0 1 = 0) :
    h.boundarySlopeCongr h' hext h'.framedBoundaryTorus.longitude =
      h.framedBoundaryTorus.longitude := by
  apply (h.boundarySlopeCongr h' hext).symm.injective; rw [Equiv.symm_apply_apply]
  apply h'.framedBoundaryTorus.slopeEquiv.injective
  rw [FramedBoundaryTorus.slopeEquiv_apply, FramedBoundaryTorus.slopeEquiv_apply,
    h.value_of_apply h' hext hψ, FramedBoundaryTorus.value_longitude,
    FramedBoundaryTorus.value_longitude, h01]; simp

/-- **Master filling-slope transport**: `h'.fillingSlope g` maps to `h.fillingSlope (g.trans ψ)`. -/
theorem boundarySlopeCongr_fillingSlope_of_apply (h' : IsSolidTorusNeighborhood f' Φ')
    (hext : knotExterior (Φ := Φ') = knotExterior (Φ := Φ)) {ψ : 𝕋² ≃ₜ 𝕋²}
    (hψ : ∀ q, Φ' (SolidTorus.boundaryInclusion q) = Φ (SolidTorus.boundaryInclusion (ψ q)))
    (g : 𝕋² ≃ₜ 𝕋²) :
    h.boundarySlopeCongr h' hext (h'.fillingSlope g) = h.fillingSlope (g.trans ψ) := by
  obtain ⟨A, hA, -⟩ := torusHomeomorph_matrix_eq g
  obtain ⟨B, hB, hBM⟩ := torusHomeomorph_matrix_eq ψ
  have hAB : (((g.trans ψ : 𝕋² ≃ₜ 𝕋²) : C(𝕋², 𝕋²))).Homotopic
      ((B * A).torusHomeomorph : C(𝕋², 𝕋²)) := by
    rw [Matrix.GeneralLinearGroup.torusHomeomorph_mul]; exact hB.comp hA
  rw [h'.fillingSlope_eq_of_homotopic hA, h.fillingSlope_eq_of_homotopic hAB,
    h'.fillingSlope_torusHomeomorph, h.fillingSlope_torusHomeomorph, boundarySlopeCongr_mk]
  refine Slope.mk_eq_mk _ _ (Or.inl ?_)
  rw [h.boundaryHomologyCongr_torusCurveClass_of_apply h' hext hψ, ← hBM]
  congr 1 <;> simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]

end EqualExterior

/-! ### 2. Coordinate, slope-value, and filling-slope transformation laws -/

section SymmetryMatrices

private def rotateTorusHomeomorph (α : Circle) : 𝕋² ≃ₜ 𝕋² :=
  (Homeomorph.mulLeft α).prodCongr (Homeomorph.refl Circle)

private theorem homotopic_id_rotateTorusHomeomorph (α : Circle) :
    (ContinuousMap.id 𝕋²).Homotopic (rotateTorusHomeomorph α : C(𝕋², 𝕋²)) := by
  have hmul : (ContinuousMap.id Circle).Homotopic (ContinuousMap.mulLeft α) := by
    simpa [ContinuousMap.mulLeft, ContinuousMap.mulRight, mul_comm] using
      (PathConnectedSpace.joined (1 : Circle) α).homotopic_id_mulRight
  exact hmul.prodMap (ContinuousMap.Homotopic.refl (ContinuousMap.id Circle))

private theorem torusMatrix_rotateTorusHomeomorph (α : Circle) :
    (rotateTorusHomeomorph α : C(𝕋², 𝕋²)).torusMatrix = 1 := by
  rw [← ContinuousMap.torusMatrix_id]
  exact ContinuousMap.homotopic_iff_torusMatrix_eq.mp (homotopic_id_rotateTorusHomeomorph α).symm

private theorem symm_rotateTorusHomeomorph (α : Circle) :
    (rotateTorusHomeomorph α).symm = rotateTorusHomeomorph α⁻¹ := by ext1 _; rfl

private theorem rotateDisc_intertwine {X : Type*} (Φ : SolidTorus → X) (α : Circle) (q : 𝕋²) :
    (Φ ∘ PaperLib.LowDimTopology.SolidTorus.rotateDisc α) (SolidTorus.boundaryInclusion q) =
      Φ (SolidTorus.boundaryInclusion (rotateTorusHomeomorph α q)) := by
  simp only [Function.comp_apply,
    PaperLib.LowDimTopology.SolidTorus.rotateDisc_boundaryInclusion]; rfl

private theorem twist_intertwine {X : Type*} (Φ : SolidTorus → X) (n : ℤ) (q : 𝕋²) :
    (Φ ∘ SolidTorus.twist n) (SolidTorus.boundaryInclusion q) = Φ (SolidTorus.boundaryInclusion
      ((Matrix.GeneralLinearGroup.transvection 0 1 (by decide) n).torusHomeomorph q)) := by
  simp only [Function.comp_apply, SolidTorus.twist_boundaryInclusion]; congr 2; ext <;>
    simp [Matrix.GeneralLinearGroup.torusHomeomorph_apply, Matrix.GeneralLinearGroup.transvection,
      Matrix.transvection]

private theorem torusMatrix_transvection_apply (n : ℤ) :
    let M := (((Matrix.GeneralLinearGroup.transvection 0 1 (by decide) n).torusHomeomorph :
      C(𝕋², 𝕋²))).torusMatrix
    M 0 0 = 1 ∧ M 0 1 = n ∧ M 1 0 = 0 ∧ M 1 1 = 1 := by
  dsimp only; rw [Matrix.GeneralLinearGroup.toContinuousMap_torusHomeomorph,
    ContinuousMap.torusMatrix_torusContinuousMap]
  simp [Matrix.GeneralLinearGroup.transvection, Matrix.transvection]

private theorem torusMatrix_symm_transvection_apply (n : ℤ) :
    let N := ((((Matrix.GeneralLinearGroup.transvection 0 1 (by decide) n).torusHomeomorph.symm :
      C(𝕋², 𝕋²)))).torusMatrix
    N 0 0 = 1 ∧ N 0 1 = -n ∧ N 1 0 = 0 ∧ N 1 1 = 1 := by
  have hsymm : (Matrix.GeneralLinearGroup.transvection 0 1 (by decide) n).torusHomeomorph.symm =
      (Matrix.GeneralLinearGroup.transvection 0 1 (by decide) (-n)).torusHomeomorph := by
    rw [Matrix.GeneralLinearGroup.symm_torusHomeomorph]
    refine congrArg Matrix.GeneralLinearGroup.torusHomeomorph (inv_eq_of_mul_eq_one_right ?_)
    ext i j; fin_cases i <;> fin_cases j <;> simp [Units.val_mul, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.GeneralLinearGroup.transvection, Matrix.transvection]
  dsimp only; rw [hsymm]; exact torusMatrix_transvection_apply (-n)

private def diagTorusHomeomorph (ε δ : ℤˣ) : 𝕋² ≃ₜ 𝕋² :=
  (PaperLib.LowDimTopology.SolidTorus.meridianParabolicElement ε δ 0).torusHomeomorph

private theorem symm_diagTorusHomeomorph (ε δ : ℤˣ) :
    (diagTorusHomeomorph ε δ).symm = diagTorusHomeomorph ε δ := by
  rw [diagTorusHomeomorph, Matrix.GeneralLinearGroup.symm_torusHomeomorph]
  refine congrArg Matrix.GeneralLinearGroup.torusHomeomorph (Units.ext ?_)
  rw [PaperLib.LowDimTopology.SolidTorus.coe_meridianParabolicElement_inv,
    PaperLib.LowDimTopology.SolidTorus.coe_meridianParabolicElement, mul_zero]

private theorem torusMatrix_diagTorusHomeomorph (ε δ : ℤˣ) :
    (diagTorusHomeomorph ε δ : C(𝕋², 𝕋²)).torusMatrix =
      Matrix.of ![![(ε : ℤ), 0], ![0, (δ : ℤ)]] := by
  rw [diagTorusHomeomorph, Matrix.GeneralLinearGroup.toContinuousMap_torusHomeomorph,
    ContinuousMap.torusMatrix_torusContinuousMap,
    PaperLib.LowDimTopology.SolidTorus.coe_meridianParabolicElement]

private theorem conjDisc_intertwine {X : Type*} (Φ : SolidTorus → X) (q : 𝕋²) :
    (Φ ∘ SolidTorus.conjDisc) (SolidTorus.boundaryInclusion q) =
      Φ (SolidTorus.boundaryInclusion (diagTorusHomeomorph (-1) 1 q)) :=
  congrArg Φ (Prod.ext (Subtype.ext (by simp [diagTorusHomeomorph, ← Circle.coe_inv_eq_conj]))
    (by simp [diagTorusHomeomorph]))

private theorem invCircle_intertwine {X : Type*} (Φ : SolidTorus → X) (q : 𝕋²) :
    (Φ ∘ PaperLib.LowDimTopology.SolidTorus.invCircle) (SolidTorus.boundaryInclusion q) =
      Φ (SolidTorus.boundaryInclusion (diagTorusHomeomorph 1 (-1) q)) := by
  simp only [Function.comp_apply, PaperLib.LowDimTopology.SolidTorus.invCircle_boundaryInclusion]
  congr 2; ext <;> simp [diagTorusHomeomorph]

private theorem conjDisc_invCircle_intertwine {X : Type*} (Φ : SolidTorus → X) (q : 𝕋²) :
    ((Φ ∘ SolidTorus.conjDisc) ∘ PaperLib.LowDimTopology.SolidTorus.invCircle)
        (SolidTorus.boundaryInclusion q) =
      Φ (SolidTorus.boundaryInclusion (diagTorusHomeomorph (-1) (-1) q)) := by
  simp only [Function.comp_apply, PaperLib.LowDimTopology.SolidTorus.invCircle_boundaryInclusion]
  refine (conjDisc_intertwine Φ (q.1, q.2⁻¹)).trans ?_; congr 2; ext <;> simp [diagTorusHomeomorph]

end SymmetryMatrices

section CoordinateLaws

variable {X : Type} [TopologicalSpace X] [T2Space X] {f : Circle → X} {Φ : SolidTorus → X}
  (h : IsSolidTorusNeighborhood f Φ)

/-- Meridian-disc rotation preserves the meridian basis vector `basis 0`. -/
@[simp, grind =] theorem boundaryHomologyCongr_comp_rotateDisc_basis_zero (α : Circle) :
    h.boundaryHomologyCongr
        (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_rotateDisc h α)
        (PaperLib.LowDimTopology.knotExterior_comp_rotateDisc Φ α)
        ((PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_rotateDisc
          h α).framedBoundaryTorus.basis 0) =
      h.framedBoundaryTorus.basis 0 := by
  simp [h.boundaryHomologyCongr_basis_zero_of_apply _ _ (rotateDisc_intertwine Φ α),
    torusMatrix_rotateTorusHomeomorph]

/-- Meridian-disc rotation preserves the longitude basis vector `basis 1`. -/
@[simp, grind =] theorem boundaryHomologyCongr_comp_rotateDisc_basis_one (α : Circle) :
    h.boundaryHomologyCongr
        (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_rotateDisc h α)
        (PaperLib.LowDimTopology.knotExterior_comp_rotateDisc Φ α)
        ((PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_rotateDisc
          h α).framedBoundaryTorus.basis 1) =
      h.framedBoundaryTorus.basis 1 := by
  simp [h.boundaryHomologyCongr_basis_one_of_apply _ _ (rotateDisc_intertwine Φ α),
    torusMatrix_rotateTorusHomeomorph]

/-- Rotating the meridian discs by `α : Circle` leaves `(μ, λ)`-coordinates invariant. -/
@[simp, grind =] theorem coord_comp_rotateDisc (α : Circle) (x : h.framedBoundaryTorus.H) :
    (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_rotateDisc
        h α).framedBoundaryTorus.coord
        ((h.boundaryHomologyCongr
          (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_rotateDisc h α)
          (PaperLib.LowDimTopology.knotExterior_comp_rotateDisc Φ α)).symm x) =
      h.framedBoundaryTorus.coord x := by
  rw [h.coord_boundaryHomologyCongr_symm_of_apply _ _ (rotateDisc_intertwine Φ α)]
  simp [symm_rotateTorusHomeomorph, torusMatrix_rotateTorusHomeomorph]

/-- Meridian-disc rotation preserves the meridian slope. -/
@[simp, grind =] theorem boundarySlopeCongr_comp_rotateDisc_meridian (α : Circle) :
    h.boundarySlopeCongr
        (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_rotateDisc h α)
        (PaperLib.LowDimTopology.knotExterior_comp_rotateDisc Φ α)
        (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_rotateDisc
          h α).framedBoundaryTorus.meridian =
      h.framedBoundaryTorus.meridian :=
  h.boundarySlopeCongr_meridian_of_apply _ _ (rotateDisc_intertwine Φ α)

/-- Meridian-disc rotation preserves the longitude slope. -/
@[simp, grind =] theorem boundarySlopeCongr_comp_rotateDisc_longitude (α : Circle) :
    h.boundarySlopeCongr
        (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_rotateDisc h α)
        (PaperLib.LowDimTopology.knotExterior_comp_rotateDisc Φ α)
        (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_rotateDisc
          h α).framedBoundaryTorus.longitude =
      h.framedBoundaryTorus.longitude :=
  h.boundarySlopeCongr_longitude_of_apply _ _ (rotateDisc_intertwine Φ α)
    (by simp [symm_rotateTorusHomeomorph, torusMatrix_rotateTorusHomeomorph])

/-- Rotating the meridian discs leaves every slope value invariant. -/
@[simp, grind =] theorem value_comp_rotateDisc (α : Circle) (s : Slope h.framedBoundaryTorus.H) :
    (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_rotateDisc
        h α).framedBoundaryTorus.value
        ((h.boundarySlopeCongr
          (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_rotateDisc h α)
          (PaperLib.LowDimTopology.knotExterior_comp_rotateDisc Φ α)).symm s) =
      h.framedBoundaryTorus.value s := by
  rw [h.value_of_apply _ _ (rotateDisc_intertwine Φ α)]
  rcases h.framedBoundaryTorus.value s with _ | r; · rfl
  refine congrArg some ?_
  simp [symm_rotateTorusHomeomorph, torusMatrix_rotateTorusHomeomorph,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]

/-- Rotating the meridian discs leaves the filling slope of every boundary gluing `g` invariant. -/
@[simp, grind =] theorem fillingSlope_comp_rotateDisc (α : Circle) (g : 𝕋² ≃ₜ 𝕋²) :
    h.boundarySlopeCongr
        (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_rotateDisc h α)
        (PaperLib.LowDimTopology.knotExterior_comp_rotateDisc Φ α)
        ((PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_rotateDisc h α).fillingSlope g) =
      h.fillingSlope g := by
  rw [h.boundarySlopeCongr_fillingSlope_of_apply _ _ (rotateDisc_intertwine Φ α)]
  refine h.fillingSlope_eq_of_homotopic ?_
  change ((rotateTorusHomeomorph α : C(𝕋², 𝕋²)).comp (g : C(𝕋², 𝕋²))).Homotopic (g : C(𝕋², 𝕋²))
  simpa using (homotopic_id_rotateTorusHomeomorph α).symm.comp
    (ContinuousMap.Homotopic.refl (g : C(𝕋², 𝕋²)))

/-- Twisting by `n` preserves the meridian basis vector `basis 0`. -/
@[simp, grind =] theorem boundaryHomologyCongr_comp_twist_basis_zero (n : ℤ) :
    h.boundaryHomologyCongr (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_twist h n)
        (PaperLib.LowDimTopology.knotExterior_comp_twist Φ n)
        ((PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_twist
          h n).framedBoundaryTorus.basis 0) =
      h.framedBoundaryTorus.basis 0 := by
  obtain ⟨h00, -, -, -⟩ := torusMatrix_transvection_apply n
  rw [h.boundaryHomologyCongr_basis_zero_of_apply _ _ (twist_intertwine Φ n), h00, one_zsmul]

/-- Twisting by `n` sends the longitude `basis 1` to `basis 1 + n • basis 0`. -/
@[simp, grind =] theorem boundaryHomologyCongr_comp_twist_basis_one (n : ℤ) :
    h.boundaryHomologyCongr (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_twist h n)
        (PaperLib.LowDimTopology.knotExterior_comp_twist Φ n)
        ((PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_twist
          h n).framedBoundaryTorus.basis 1) =
      h.framedBoundaryTorus.basis 1 + n • h.framedBoundaryTorus.basis 0 := by
  obtain ⟨-, h01, -, h11⟩ := torusMatrix_transvection_apply n
  rw [h.boundaryHomologyCongr_basis_one_of_apply _ _ (twist_intertwine Φ n), h01, h11, one_zsmul,
    add_comm]

/-- Twisting by `n` transforms `(μ, λ)`-coordinates by `(p, q) ↦ (p - n q, q)`. -/
@[simp, grind =] theorem coord_comp_twist (n : ℤ) (x : h.framedBoundaryTorus.H) :
    (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_twist h n).framedBoundaryTorus.coord
        ((h.boundaryHomologyCongr
          (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_twist h n)
          (PaperLib.LowDimTopology.knotExterior_comp_twist Φ n)).symm x) =
      ((h.framedBoundaryTorus.coord x).1 - n * (h.framedBoundaryTorus.coord x).2,
       (h.framedBoundaryTorus.coord x).2) := by
  obtain ⟨h00, h01, -, h11⟩ := torusMatrix_symm_transvection_apply n
  rw [h.coord_boundaryHomologyCongr_symm_of_apply _ _ (twist_intertwine Φ n) x, h00, h01, h11]
  ext <;> ring

/-- Geometric `comp_twist n` agrees in coordinates with `shiftLongitude n`. -/
theorem coord_comp_twist_eq_coord_shiftLongitude (n : ℤ) (x : h.framedBoundaryTorus.H) :
    (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_twist h n).framedBoundaryTorus.coord
        ((h.boundaryHomologyCongr
          (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_twist h n)
          (PaperLib.LowDimTopology.knotExterior_comp_twist Φ n)).symm x) =
      (h.framedBoundaryTorus.shiftLongitude n).coord x := by
  rw [coord_comp_twist, FramedBoundaryTorus.coord_shiftLongitude]

/-- Twisting by `n` preserves the meridian slope. -/
@[simp, grind =] theorem boundarySlopeCongr_comp_twist_meridian (n : ℤ) :
    h.boundarySlopeCongr (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_twist h n)
        (PaperLib.LowDimTopology.knotExterior_comp_twist Φ n)
        (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_twist
          h n).framedBoundaryTorus.meridian =
      h.framedBoundaryTorus.meridian :=
  h.boundarySlopeCongr_meridian_of_apply _ _ (twist_intertwine Φ n)

/-- Twisting by `n` lowers every finite slope value by `n` and keeps `∞` fixed. -/
theorem value_comp_twist (n : ℤ) (s : Slope h.framedBoundaryTorus.H) :
    (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_twist h n).framedBoundaryTorus.value
        ((h.boundarySlopeCongr
          (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_twist h n)
          (PaperLib.LowDimTopology.knotExterior_comp_twist Φ n)).symm s) =
      (h.framedBoundaryTorus.value s).map (· - (n : ℚ)) := by
  obtain ⟨h00, h01, -, h11⟩ := torusMatrix_symm_transvection_apply n
  rw [h.value_of_apply _ _ (twist_intertwine Φ n), h00, h01, h11]
  rcases h.framedBoundaryTorus.value s with _ | r; · rfl
  exact congrArg some (by push_cast; ring)

/-- Geometric `comp_twist n` agrees on slope values with `shiftLongitude n`. -/
theorem value_comp_twist_eq_value_shiftLongitude (n : ℤ) (s : Slope h.framedBoundaryTorus.H) :
    (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_twist h n).framedBoundaryTorus.value
        ((h.boundarySlopeCongr
          (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_twist h n)
          (PaperLib.LowDimTopology.knotExterior_comp_twist Φ n)).symm s) =
      (h.framedBoundaryTorus.shiftLongitude n).value s := by
  rw [value_comp_twist, FramedBoundaryTorus.value_shiftLongitude]

/-- Under `comp_twist n`, `fillingSlope g` transforms by right-transvection on the torus. -/
theorem fillingSlope_comp_twist (n : ℤ) (g : 𝕋² ≃ₜ 𝕋²) :
    h.boundarySlopeCongr (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_twist h n)
        (PaperLib.LowDimTopology.knotExterior_comp_twist Φ n)
        ((PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_twist h n).fillingSlope g) =
      h.fillingSlope
        (g.trans (Matrix.GeneralLinearGroup.transvection 0 1 (by decide) n).torusHomeomorph) :=
  h.boundarySlopeCongr_fillingSlope_of_apply _ _ (twist_intertwine Φ n) g

/-- Meridian-disc conjugation negates the meridian basis vector `basis 0`. -/
@[simp, grind =] theorem boundaryHomologyCongr_comp_conjDisc_basis_zero :
    h.boundaryHomologyCongr h.comp_conjDisc (PaperLib.LowDimTopology.knotExterior_comp_conjDisc Φ)
      (h.comp_conjDisc.framedBoundaryTorus.basis 0) = -h.framedBoundaryTorus.basis 0 := by
  rw [h.boundaryHomologyCongr_basis_zero_of_apply _ _ (conjDisc_intertwine Φ)]
  simp [torusMatrix_diagTorusHomeomorph]

/-- Meridian-disc conjugation preserves the longitude basis vector `basis 1`. -/
@[simp, grind =] theorem boundaryHomologyCongr_comp_conjDisc_basis_one :
    h.boundaryHomologyCongr h.comp_conjDisc (PaperLib.LowDimTopology.knotExterior_comp_conjDisc Φ)
      (h.comp_conjDisc.framedBoundaryTorus.basis 1) = h.framedBoundaryTorus.basis 1 := by
  rw [h.boundaryHomologyCongr_basis_one_of_apply _ _ (conjDisc_intertwine Φ)]
  simp [torusMatrix_diagTorusHomeomorph]

/-- Meridian-disc conjugation negates the first coordinate: `(p, q) ↦ (-p, q)`. -/
@[simp, grind =] theorem coord_comp_conjDisc (x : h.framedBoundaryTorus.H) :
    h.comp_conjDisc.framedBoundaryTorus.coord ((h.boundaryHomologyCongr h.comp_conjDisc
      (PaperLib.LowDimTopology.knotExterior_comp_conjDisc Φ)).symm x) =
      (-(h.framedBoundaryTorus.coord x).1, (h.framedBoundaryTorus.coord x).2) := by
  simp [h.coord_boundaryHomologyCongr_symm_of_apply _ _ (conjDisc_intertwine Φ),
    symm_diagTorusHomeomorph, torusMatrix_diagTorusHomeomorph]

/-- Meridian-disc conjugation preserves the meridian slope. -/
@[simp, grind =] theorem boundarySlopeCongr_comp_conjDisc_meridian :
    h.boundarySlopeCongr h.comp_conjDisc (PaperLib.LowDimTopology.knotExterior_comp_conjDisc Φ)
      h.comp_conjDisc.framedBoundaryTorus.meridian = h.framedBoundaryTorus.meridian :=
  h.boundarySlopeCongr_meridian_of_apply _ _ (conjDisc_intertwine Φ)

/-- Meridian-disc conjugation preserves the longitude slope. -/
@[simp, grind =] theorem boundarySlopeCongr_comp_conjDisc_longitude :
    h.boundarySlopeCongr h.comp_conjDisc (PaperLib.LowDimTopology.knotExterior_comp_conjDisc Φ)
      h.comp_conjDisc.framedBoundaryTorus.longitude = h.framedBoundaryTorus.longitude :=
  h.boundarySlopeCongr_longitude_of_apply _ _ (conjDisc_intertwine Φ)
    (by simp [symm_diagTorusHomeomorph, torusMatrix_diagTorusHomeomorph])

/-- Meridian-disc conjugation negates every finite slope value and keeps `∞` fixed. -/
@[simp, grind =] theorem value_comp_conjDisc (s : Slope h.framedBoundaryTorus.H) :
    h.comp_conjDisc.framedBoundaryTorus.value ((h.boundarySlopeCongr h.comp_conjDisc
      (PaperLib.LowDimTopology.knotExterior_comp_conjDisc Φ)).symm s) =
      (h.framedBoundaryTorus.value s).map (- ·) := by
  rw [h.value_of_apply _ _ (conjDisc_intertwine Φ)]
  simp [symm_diagTorusHomeomorph, torusMatrix_diagTorusHomeomorph]

/-- Longitudinal inversion preserves the meridian basis vector `basis 0`. -/
@[simp, grind =] theorem boundaryHomologyCongr_comp_invCircle_basis_zero :
    h.boundaryHomologyCongr
        (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle h)
        (PaperLib.LowDimTopology.knotExterior_comp_invCircle Φ)
        ((PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle
          h).framedBoundaryTorus.basis 0) =
      h.framedBoundaryTorus.basis 0 := by
  rw [h.boundaryHomologyCongr_basis_zero_of_apply _ _ (invCircle_intertwine Φ)]
  simp [torusMatrix_diagTorusHomeomorph]

/-- Longitudinal inversion negates the longitude basis vector `basis 1`. -/
@[simp, grind =] theorem boundaryHomologyCongr_comp_invCircle_basis_one :
    h.boundaryHomologyCongr
        (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle h)
        (PaperLib.LowDimTopology.knotExterior_comp_invCircle Φ)
        ((PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle
          h).framedBoundaryTorus.basis 1) =
      -h.framedBoundaryTorus.basis 1 := by
  rw [h.boundaryHomologyCongr_basis_one_of_apply _ _ (invCircle_intertwine Φ)]
  simp [torusMatrix_diagTorusHomeomorph]

/-- Longitudinal inversion negates the second coordinate: `(p, q) ↦ (p, -q)`. -/
@[simp, grind =] theorem coord_comp_invCircle (x : h.framedBoundaryTorus.H) :
    (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle h).framedBoundaryTorus.coord
        ((h.boundaryHomologyCongr
          (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle h)
          (PaperLib.LowDimTopology.knotExterior_comp_invCircle Φ)).symm x) =
      ((h.framedBoundaryTorus.coord x).1, -(h.framedBoundaryTorus.coord x).2) := by
  rw [h.coord_boundaryHomologyCongr_symm_of_apply _ _ (invCircle_intertwine Φ)]
  simp [symm_diagTorusHomeomorph, torusMatrix_diagTorusHomeomorph]

/-- Longitudinal inversion preserves the meridian slope. -/
@[simp, grind =] theorem boundarySlopeCongr_comp_invCircle_meridian :
    h.boundarySlopeCongr
        (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle h)
        (PaperLib.LowDimTopology.knotExterior_comp_invCircle Φ)
        (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle
          h).framedBoundaryTorus.meridian =
      h.framedBoundaryTorus.meridian :=
  h.boundarySlopeCongr_meridian_of_apply _ _ (invCircle_intertwine Φ)

/-- Longitudinal inversion preserves the longitude slope. -/
@[simp, grind =] theorem boundarySlopeCongr_comp_invCircle_longitude :
    h.boundarySlopeCongr
        (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle h)
        (PaperLib.LowDimTopology.knotExterior_comp_invCircle Φ)
        (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle
          h).framedBoundaryTorus.longitude =
      h.framedBoundaryTorus.longitude :=
  h.boundarySlopeCongr_longitude_of_apply _ _ (invCircle_intertwine Φ)
    (by simp [symm_diagTorusHomeomorph, torusMatrix_diagTorusHomeomorph])

/-- Longitudinal inversion negates every finite slope value and keeps `∞` fixed. -/
@[simp, grind =] theorem value_comp_invCircle (s : Slope h.framedBoundaryTorus.H) :
    (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle h).framedBoundaryTorus.value
        ((h.boundarySlopeCongr
          (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle h)
          (PaperLib.LowDimTopology.knotExterior_comp_invCircle Φ)).symm s) =
      (h.framedBoundaryTorus.value s).map (- ·) := by
  rw [h.value_of_apply _ _ (invCircle_intertwine Φ)]
  simp [symm_diagTorusHomeomorph, torusMatrix_diagTorusHomeomorph]

/-- Combining disc conjugation with longitudinal inversion negates `basis 0`. -/
@[simp, grind =] theorem boundaryHomologyCongr_comp_conjDisc_comp_invCircle_basis_zero :
    h.boundaryHomologyCongr
        (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle h.comp_conjDisc)
        (knotExterior_comp_conjDisc_comp_invCircle Φ)
        ((PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle
          h.comp_conjDisc).framedBoundaryTorus.basis 0) =
      -h.framedBoundaryTorus.basis 0 := by
  simp [h.boundaryHomologyCongr_basis_zero_of_apply _ _ (conjDisc_invCircle_intertwine Φ),
    torusMatrix_diagTorusHomeomorph]

/-- Combining disc conjugation with longitudinal inversion negates `basis 1`. -/
@[simp, grind =] theorem boundaryHomologyCongr_comp_conjDisc_comp_invCircle_basis_one :
    h.boundaryHomologyCongr
        (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle h.comp_conjDisc)
        (knotExterior_comp_conjDisc_comp_invCircle Φ)
        ((PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle
          h.comp_conjDisc).framedBoundaryTorus.basis 1) =
      -h.framedBoundaryTorus.basis 1 := by
  simp [h.boundaryHomologyCongr_basis_one_of_apply _ _ (conjDisc_invCircle_intertwine Φ),
    torusMatrix_diagTorusHomeomorph]

/-- Combining disc conjugation with longitudinal inversion negates both coordinates. -/
@[simp, grind =] theorem coord_comp_conjDisc_comp_invCircle (x : h.framedBoundaryTorus.H) :
    (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle
        h.comp_conjDisc).framedBoundaryTorus.coord
        ((h.boundaryHomologyCongr
          (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle h.comp_conjDisc)
          (knotExterior_comp_conjDisc_comp_invCircle Φ)).symm x) =
      (-(h.framedBoundaryTorus.coord x).1, -(h.framedBoundaryTorus.coord x).2) := by
  rw [h.coord_boundaryHomologyCongr_symm_of_apply _ _ (conjDisc_invCircle_intertwine Φ)]
  simp [symm_diagTorusHomeomorph, torusMatrix_diagTorusHomeomorph]

/-- Combining disc conjugation with longitudinal inversion leaves EVERY slope value invariant. -/
@[simp, grind =] theorem value_comp_conjDisc_comp_invCircle (s : Slope h.framedBoundaryTorus.H) :
    (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle
        h.comp_conjDisc).framedBoundaryTorus.value
        ((h.boundarySlopeCongr
          (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle h.comp_conjDisc)
          (knotExterior_comp_conjDisc_comp_invCircle Φ)).symm s) =
      h.framedBoundaryTorus.value s := by
  rw [h.value_of_apply _ _ (conjDisc_invCircle_intertwine Φ)]
  rcases h.framedBoundaryTorus.value s with _ | r; · rfl
  refine congrArg some ?_; simp [symm_diagTorusHomeomorph, torusMatrix_diagTorusHomeomorph]

/-- Combining disc conjugation with longitudinal inversion preserves the meridian slope. -/
@[simp, grind =] theorem boundarySlopeCongr_comp_conjDisc_comp_invCircle_meridian :
    h.boundarySlopeCongr
        (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle h.comp_conjDisc)
        (knotExterior_comp_conjDisc_comp_invCircle Φ)
        (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle
          h.comp_conjDisc).framedBoundaryTorus.meridian =
      h.framedBoundaryTorus.meridian :=
  h.boundarySlopeCongr_meridian_of_apply _ _ (conjDisc_invCircle_intertwine Φ)

/-- Combining disc conjugation with longitudinal inversion preserves the longitude slope. -/
@[simp, grind =] theorem boundarySlopeCongr_comp_conjDisc_comp_invCircle_longitude :
    h.boundarySlopeCongr
        (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle h.comp_conjDisc)
        (knotExterior_comp_conjDisc_comp_invCircle Φ)
        (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle
          h.comp_conjDisc).framedBoundaryTorus.longitude =
      h.framedBoundaryTorus.longitude :=
  h.boundarySlopeCongr_longitude_of_apply _ _ (conjDisc_invCircle_intertwine Φ)
    (by simp [symm_diagTorusHomeomorph, torusMatrix_diagTorusHomeomorph])

/-- Combining disc conjugation with longitudinal inversion preserves every slope `s`. -/
theorem boundarySlopeCongr_comp_conjDisc_comp_invCircle_eq_iff
    (s : Slope
      (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle
        h.comp_conjDisc).framedBoundaryTorus.H)
    (t : Slope h.framedBoundaryTorus.H) :
    h.boundarySlopeCongr
        (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle h.comp_conjDisc)
        (knotExterior_comp_conjDisc_comp_invCircle Φ) s = t ↔
      (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle
        h.comp_conjDisc).framedBoundaryTorus.value s =
        h.framedBoundaryTorus.value t := by
  rw [← Equiv.eq_symm_apply,
    ← (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle
      h.comp_conjDisc).framedBoundaryTorus.slopeEquiv.injective.eq_iff,
    FramedBoundaryTorus.slopeEquiv_apply, FramedBoundaryTorus.slopeEquiv_apply,
    h.value_comp_conjDisc_comp_invCircle]

/-- Combining disc conjugation with longitudinal inversion fixes `slopeEquiv.symm v`. -/
theorem slopeEquiv_symm_comp_conjDisc_comp_invCircle (v : OnePoint ℚ) :
    h.boundarySlopeCongr
        (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle h.comp_conjDisc)
        (knotExterior_comp_conjDisc_comp_invCircle Φ)
        ((PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle
          h.comp_conjDisc).framedBoundaryTorus.slopeEquiv.symm v) =
      h.framedBoundaryTorus.slopeEquiv.symm v := by
  rw [h.boundarySlopeCongr_comp_conjDisc_comp_invCircle_eq_iff,
    ← FramedBoundaryTorus.slopeEquiv_apply, ← FramedBoundaryTorus.slopeEquiv_apply,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Combining disc conjugation with longitudinal inversion fixes `fillingSlope g` for every `g`. -/
@[simp, grind =] theorem fillingSlope_comp_conjDisc_comp_invCircle (g : 𝕋² ≃ₜ 𝕋²) :
    h.boundarySlopeCongr
        (PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle h.comp_conjDisc)
        (knotExterior_comp_conjDisc_comp_invCircle Φ)
        ((PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle
          h.comp_conjDisc).fillingSlope g) =
      h.fillingSlope g := by
  obtain ⟨A, hA, -⟩ := torusHomeomorph_matrix_eq g
  rw [(PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle
        h.comp_conjDisc).fillingSlope_eq_of_homotopic hA,
    h.fillingSlope_eq_of_homotopic hA,
    h.boundarySlopeCongr_fillingSlope_of_apply _ _ (conjDisc_invCircle_intertwine Φ),
    diagTorusHomeomorph, ← Matrix.GeneralLinearGroup.torusHomeomorph_mul,
    h.fillingSlope_torusHomeomorph_eq_iff]
  right; simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]

end CoordinateLaws

end IsSolidTorusNeighborhood

end TauCeti
